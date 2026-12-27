import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2466075 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 210015244632126) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 16912449541) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 6510256201)) (node (node (lf 385055) (lf 3424547) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 16107044881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 139103322218653)) (node (node (lf 10256632915856673923078) (lf 3227975) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 1603340847750348836)) (node (node (lf 10537361557) (lf 3539313) (lf 10537361557) (lf 10537361557)) (lf 11437260579116744491030) (lf 7449862223) (lf 62129856897103))) (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 51133398278171)) (node (node (lf 270353) (lf 3195179) (lf 270353) (lf 270353)) (node (lf 11745452195) (lf 123155503644696) (lf 11745452195) (lf 11745452195)) (lf 5033730115) (lf 12913153249393756454942)) (node (node (lf 88520954929301) (lf 3375445) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 12885884992) (lf 132504104607919) (lf 132504104607919)) (lf 1044949476249731208) (lf 1612349146650951718)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 62127843418185) (lf 1657386792527724592))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 16107044871) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 1810525)) (node (node (lf 82814444134824463330082835) (lf 3408183) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 11275124776) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 6510321697)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 131955623329876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1679437) (lf 130857723052202)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 8855378520966094717072) (lf 132506789224625))) (node (node (node (lf 630813) (lf 3277077) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 12482723857) (lf 26940786663461) (lf 26940786663461)) (lf 105015844126878) (lf 105180088500219139439820828)) (node (node (lf 99516071190675) (lf 3277119) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 1153045214564843680)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524836) (lf 15033417824) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 16175177901)) (node (node (lf 123705863938201) (lf 13422362629) (lf 123705863938201) (lf 123705863938201)) (lf 104466155389082) (lf 6241820693) (lf 208915598639164)))) (node (node (node (node (lf 548883) (lf 141304224686305) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 139271) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 5704851481)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 8265136760400524181660)) (node (node (lf 10671546515) (lf 3457353) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 12483084346) (lf 35737416605737) (lf 35737416605737)) (lf 12101424440460528091144) (lf 130307497435301)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 14966989007) (lf 69826438291535))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 13422362631) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 12765570287955624935450)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 10201530392) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 101715631349911) (lf 3227993) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 119860189937736) (lf 132504104607913) (lf 132504104607913)) (lf 1486237360290627659) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 66524816023577) (lf 101553901283135817486237712) (lf 141303419363561))) (node (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003266595) (lf 16912449543) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705591) (lf 53332555816989)) (node (node (lf 84672462880915) (lf 3211577) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 11275321384) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 141302345490653)) (node (node (lf 10404368998033204142098) (lf 3490145) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 7315497035) (lf 68727060930661)) (node (node (lf 53328528777241) (lf 10200743941) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 5704933395) (lf 9445818464107209818288))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 10920724715757726105608) (lf 13422362641) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568176) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3408193) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 13422362678) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 2214830107) (lf 3195245) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 16980484301)) (node (node (lf 8264866511433774596240) (lf 14630469637) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 121510330671253) (lf 141304224653533)))) (node (node (node (node (lf 1335429) (lf 141304157569248) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 8120967193)) (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 1342104577880981547) (lf 92369177608216) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7121298999747529801888) (lf 9298167940976408625308)) (node (node (lf 1677910037) (lf 3342667) (lf 1677910037) (lf 1677910037)) (node (lf 91880723694654925561987088) (lf 12483280954) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147913) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 66524816023607) (lf 16040714443) (lf 16175194319))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 14630469639) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3162419) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 11274731560) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 14967070879)) (node (node (lf 720660063086346376) (lf 3440987) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 128108407095464)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 123709085573321) (lf 132507191877809))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 10200743953) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 68725718605901)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 109963242962996) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 3342691) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638464533) (lf 14630715482) (lf 31339638464533) (lf 31339638464533)) (lf 6241755205) (lf 68727060930605)) (node (node (lf 87046200935750735069642768) (lf 12080021509) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 1744981) (lf 811059))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 14630469649) (lf 128104447402149) (lf 128104447402149)) (lf 11806208974138999439392) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3391811) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 15301640246) (lf 16040468655) (lf 16040468655)) (lf 13893181639) (lf 1876069)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680295) (lf 16912449638) (lf 34638307680295) (lf 34638307680295)) (lf 5436465223) (lf 132507057823917)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14295793812) (lf 140754468831452)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 1794139)) (node (node (lf 1695919) (lf 3424553) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 105563317338136) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 3244369) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 123158187999296) (lf 97318524526761) (lf 97318524526761)) (lf 936859236700815496) (lf 61029808136231)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 8781650092566125297862) (lf 62129856946225))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 122060556427418)) (node (node (lf 1812127763) (lf 3424565) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (lf 55530505150531) (lf 53332690051153)) (node (node (lf 828750302635262088) (lf 3342685) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (lf 13893198019) (lf 16040681643)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 105565532881064) (lf 132505178579145) (lf 141303419347153))) (node (node (node (lf 368657) (lf 3522835) (lf 368657) (lf 368657)) (node (lf 92370185240710) (lf 12080021521) (lf 92370185240710) (lf 92370185240710)) (lf 106115691405471) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 3195197) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 1153045214564942032)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 15033221216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980293) (lf 13429788193594314162220)) (node (node (lf 106113677910169) (lf 12482723845) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637226) (lf 51132995625029) (lf 2072701))) (node (node (node (lf 385041) (lf 3244321) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 15301640209) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 123709890928845)) (node (node (lf 1237015) (lf 3293509) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 16912449590) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 1603340847750594628)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947558) (lf 16107159664) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 139104127590573)) (node (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 14966907031) (lf 139104060407996))))) (node (node (node (node (node (lf 155655) (lf 210015244501054) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95507501207548606221221916) (lf 8120967253)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 16107315312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 139103053717709)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 119859250413626) (lf 35737416622121) (lf 35737416622121)) (lf 4899528713) (lf 130307766132933)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 100949364644900102929465414) (lf 62129856897071))) (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 12483354682) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 52232909905947)) (node (node (lf 401425) (lf 3244331) (lf 401425) (lf 401425)) (node (lf 12550791339) (lf 125354526933016) (lf 12550791339) (lf 12550791339)) (lf 5570601027) (lf 12913288357932668928030)) (node (node (lf 84122774184073) (lf 3391829) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 62128917192781) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 16107233392) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 53332555817045)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 53332555735073)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 14228062292) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 15839346858)) (node (node (lf 35736342749209) (lf 1187845) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 8855446076609906966672) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 31339370061863) (lf 12483436602) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 105181121517887267174711324)) (node (node (lf 117108257235091) (lf 3309887) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 12080627764) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 1153045214430625952)) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524820) (lf 15301656676) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 16980484325)) (node (node (lf 123708011454621) (lf 13422862408) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 5704818709) (lf 1711436585126035516)))) (node (node (node (node (lf 548899) (lf 141304224686273) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 1187847) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 8120868889)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 9298167940976811344028)) (node (node (lf 711652314142883974) (lf 3162443) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 129757943210180)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 16040730831) (lf 69826438291503))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 13422878792) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 12765561280206010400794)) (node (node (lf 1450129) (lf 3211569) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 138548666662936) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 15101321423)) (node (node (lf 88520954912905) (lf 3277145) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 123158724870216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 101553901350691461298487312) (lf 132507192074449))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 16912539772) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 51133398294605)) (node (node (lf 1220629) (lf 3277113) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 12080037940) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 123710025212065)) (node (node (lf 10404369013426501156891) (lf 3514795) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 5436448837) (lf 62129722662989)) (node (node (lf 53330676293661) (lf 10201636888) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455803985946) (lf 6107586627) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3162395) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145800) (lf 13422960712) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779568160) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3440961) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 14227767350) (lf 11879702699) (lf 11879702699)) (lf 12027628456416746422278) (lf 6913024067)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (node (lf 31339772796967) (lf 15301853284) (lf 31339772796967) (lf 31339772796967)) (lf 8707854109071898132676) (lf 16980484269)) (node (node (lf 8265006124671624773776) (lf 14630821978) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 14765695172) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 141304157569216) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 10201653272) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 8120770585)) (node (node (lf 1695879) (lf 3326247) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 98966247473176) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 2214797335) (lf 3359055) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 109964048269376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772715033) (lf 14966972615) (lf 16175194287))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3227955) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 1008928926708908190)) (node (node (lf 828750302635278484) (lf 3490139) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187619) (lf 13422755912) (lf 3557187619) (lf 3557187619)) (lf 13758980291) (lf 131957033337000)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 132505178595529) (lf 141303419347177))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811120685952352403462) (lf 10201735192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 68725718605853)) (node (node (lf 29139004497941) (lf 3506491) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 141302345474257)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 7315497029) (lf 68726792429645)) (node (node (lf 87046201075363972919820304) (lf 12080685108) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559963) (lf 6241820755) (lf 679987))) (node (node (node (lf 1679533) (lf 3522845) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 14630920282) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 835638) (lf 11745452199) (lf 11745452199)) (lf 13893165251) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 1032294) (lf 34638307680279) (lf 34638307680279)) (lf 6376005711) (lf 139104396091597)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 120960574849172) (lf 140754468831420)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 52233044189267)) (node (node (lf 927837191354318982) (lf 3457321) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234467) (lf 109961363914776) (lf 11611234467) (lf 11611234467)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 2214797333) (lf 3342673) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 1612349146651181126)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 1712209) (lf 1657386792662171728))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 53332690051105)) (node (node (lf 1269787) (lf 3162463) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 123159530176596) (lf 3691405331) (lf 3691405331)) (lf 14698537163) (lf 15973843146)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 105565532881048) (lf 132506252353741) (lf 132507057660081))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 95668787273862) (lf 12080783412) (lf 95668787273862) (lf 95668787273862)) (lf 105565935583406) (lf 68725987057693)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 12080431156) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 1013431976714698912)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 131956428636256) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832738507) (lf 16175177957)) (node (node (lf 123705863954585) (lf 12483338298) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637210) (lf 51132995624981) (lf 68726792364093))) (node (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 106115691323553) (lf 139103322218709)) (node (node (lf 30238247673875) (lf 3342661) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 1032246) (lf 16040452263) (lf 16040452263)) (lf 4899528773) (lf 1603340847750594596)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947542) (lf 16912449656) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 16107217008) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 1826967) (lf 1153060608667254972))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1032197) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 6510256153)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 983057) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 139103053717661)) (node (node (lf 10268893331) (lf 3375433) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 123157785346106) (lf 62125695688745) (lf 62125695688745)) (lf 5436416069) (lf 130307766132901)) (node (node (lf 14832345243) (lf 3391859) (lf 14832345243) (lf 14832345243)) (lf 35737953558581) (lf 14027448523) (lf 69826572574799))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 12885426183) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 12765570287955625001034)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 12550758563) (lf 10201382936) (lf 12550758563) (lf 12550758563)) (lf 5033746499) (lf 15101321435)) (node (node (lf 101715094462613) (lf 3424597) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 12885934144) (lf 132503030833321) (lf 132503030833321)) (lf 50033081278531) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 62128917192777) (lf 141303419363565))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 983047) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 53332555817037)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 11275272232) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 12986944728738600452128)) (node (node (lf 50031738707987) (lf 3375457) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 138552693194836) (lf 31339638579237) (lf 31339638579237)) (lf 5167996997) (lf 15973564586)) (node (node (lf 53330676293663) (lf 1089553) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 6107603027) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145828) (lf 12885426193) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356260913) (lf 105181121531399715324264476)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 12482723894) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 6913040483)) (node (node (lf 981886983818403986) (lf 3539303) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167217803412) (lf 131956697071716) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 15906676941)) (node (node (lf 123708011454617) (lf 14227767301) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026805) (lf 51132995510293) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224555201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 8120967241)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 1032209) (lf 1400875) (lf 1400875)) (lf 141300197695665) (lf 9298167940976811278492)) (node (node (lf 1253401) (lf 3195211) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 12483231802) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 129757943210148)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 13893198023) (lf 13503521126143398363182))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 14227767303) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 12765570287405265141786)) (node (node (lf 1712273) (lf 3244337) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 10201579544) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 15101321375)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 125357748158536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416455883) (lf 131957033566408)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 114912858317001) (lf 132507192074417))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 1032199) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 68725718605909)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 141302345490641)) (node (node (lf 102815008792731) (lf 3195235) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 14630568026) (lf 33538930286629) (lf 33538930286629)) (lf 6241787981) (lf 62129722662957)) (node (node (lf 53330676293657) (lf 11274616837) (lf 53330676293657) (lf 53330676293657)) (lf 11584825526706189451290) (lf 6107586579) (lf 9445818463007429755056))) (node (node (node (lf 1286277) (lf 3195163) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218129416) (lf 14227767313) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238779502624) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3522881) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 14630469686) (lf 11879702695) (lf 11879702695)) (lf 12027736546106405347334) (lf 6913024035)) (node (node (lf 4093878299) (lf 3342701) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930791) (lf 16107044966) (lf 34638441930791) (lf 34638441930791)) (lf 1695823) (lf 139104396091621)) (node (node (lf 8265006124671624741008) (lf 15033171973) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504349) (lf 120960574849172) (lf 141304224522429)))) (node (node (node (node (lf 1204359) (lf 141304157438144) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 11274616839) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 1549304248150851608)) (node (node (lf 1433759) (lf 3375401) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 10200989720) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 53332690034767)) (node (node (lf 1677910025) (lf 3178833) (lf 1677910025) (lf 1677910025)) (node (lf 91882494649641645491191824) (lf 116561118134336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595131529) (lf 61029808365607)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 66524279136297) (lf 16040714439) (lf 131957436039342))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 15033171975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 122610245001371)) (node (node (lf 3422724115) (lf 3375413) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 105564391079976) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 1843297)) (node (node (lf 828746454143238280) (lf 3195229) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187603) (lf 138551887888456) (lf 3557187603) (lf 3557187603)) (lf 14698520779) (lf 16040960171)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 132506252353743) (lf 132507057856721))) (node (node (node (lf 7379454313395251101828) (lf 3391763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608856825886) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 3522875) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 123709890896033)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 14630764634) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 68726792429613)) (node (node (lf 106113677910173) (lf 442373) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 5704933445) (lf 203416228479026))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 15033171985) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 16107044918) (lf 12819226795) (lf 12819226795)) (lf 927851487757353094) (lf 55531981545509)) (node (node (lf 6241394717) (lf 3342703) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 16107110512) (lf 30239992635415) (lf 30239992635415)) (lf 7449747535) (lf 139104396091565)) (node (node (lf 3422855203) (lf 835589) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 120960574849172) (lf 140754468700348)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 442375) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 52233044189259)) (node (node (lf 1187857) (lf 3522857) (lf 1187857) (lf 1187857)) (node (lf 12550774955) (lf 116558433779736) (lf 12550774955) (lf 12550774955)) (lf 1597507) (lf 69825364451407)) (node (node (lf 3825410069) (lf 3227987) (lf 3825410069) (lf 3825410069)) (node (lf 106114751783081) (lf 12885737536) (lf 106114751783081) (lf 106114751783081)) (lf 1044945627757707400) (lf 1612349146651181094)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 66524816023605) (lf 62127843434569) (lf 1657386792662171696))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 835591) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 120960977551514)) (node (node (lf 3422773267) (lf 3522869) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 6510338129)) (node (node (lf 32437673631771) (lf 3211615) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 14698504387) (lf 15973843114)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 101716906541208) (lf 132506252353737) (lf 141303419314385))) (node (node (node (lf 368645) (lf 3195157) (lf 368645) (lf 368645)) (node (lf 95668720124038) (lf 442385) (lf 95668720124038) (lf 95668720124038)) (lf 105565935583390) (lf 68725718556749)) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 1153045214564941984)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 15033368672) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 16980517101)) (node (node (lf 123708011454623) (lf 12885426181) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 46734814781461) (lf 208915598770268))) (node (node (node (lf 253959) (lf 3359011) (lf 253959) (lf 253959)) (node (lf 128105521225897) (lf 835601) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 123709890928797)) (node (node (lf 30238650343447) (lf 3162439) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 1603336999258325028)) (node (node (lf 85837127663781805736280084) (lf 3457393) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437233557518980268054) (lf 1032312) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 1957999)) (node (node (lf 6644097059) (lf 983045) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 1630359) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1089662) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 8120868937)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 1187960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 9298167940976811344076)) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 125356808634426) (lf 62126769446959) (lf 62126769446959)) (lf 44535120437257) (lf 128108474179749)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 14027448519) (lf 69826572574767))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 12886007872) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 12765570287955625000986)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 88520954929289) (lf 3178841) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 116561655005256) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 66524816023593) (lf 101553310987325458780586000) (lf 132507192107217))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540153895) (lf 1106040) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 123710025212113)) (node (node (lf 10404224882845128286226) (lf 3408225) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 14228111444) (lf 33538661834789) (lf 33538661834789)) (lf 6241755211) (lf 1941613)) (node (node (lf 35736342732825) (lf 1187973) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 5704933443) (lf 8892402629997261095088))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 12886089792) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738221944865) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3375425) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 12885426230) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 1286173) (lf 3178861) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 15301804132) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 15906676909)) (node (node (lf 7084274890716363292816) (lf 14228168788) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026781) (lf 12544200348022960848916) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 141303419248833) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 6510157849)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 1187966) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197630113) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3244363) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035271) (lf 127558718357668)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 14966972619) (lf 13503584177088541343790))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 14228185172) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 122610379350219)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 14967070927)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 13422608456) (lf 3691421747) (lf 3691421747)) (lf 13893214411) (lf 131957033566376)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 94300641436780481642561560) (lf 132505178595533) (lf 141303419363537))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 88858040197222780681601030) (lf 1106046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 51133398294557)) (node (node (lf 29139004465171) (lf 3391803) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 105565196386356) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 3309923) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (lf 7315529805) (lf 68727060930637)) (node (node (lf 87045020344130017658339344) (lf 11275378728) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834533905444192282) (lf 12470404363979179180050) (lf 811091))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 14228267092) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 15033172022) (lf 12819243183) (lf 12819243183)) (lf 13490512067) (lf 13060754226330580041762)) (node (node (lf 6241361947) (lf 3211631) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930775) (lf 983142) (lf 34638441930775) (lf 34638441930775)) (lf 5436465227) (lf 132507057823949)) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 14765695124) (lf 139104127525053)))) (node (node (node (node (lf 1335431) (lf 141303352131776) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 11275395112) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 1549304248956157976)) (node (node (lf 1695903) (lf 3408169) (lf 1695903) (lf 1695903)) (node (lf 11745468587) (lf 102264782405656) (lf 11745468587) (lf 11745468587)) (lf 9445602264933595480224) (lf 69825498701915)) (node (node (lf 3825410071) (lf 3211601) (lf 3825410071) (lf 3825410071)) (node (lf 91882494649641645356941328) (lf 119859653066816) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1044949476249747652) (lf 56631493189671)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 66524279136281) (lf 16040845519) (lf 1974385))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 15033491552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 122060556427466)) (node (node (lf 5570207763) (lf 3391797) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 109962437656616) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 6510338141)) (node (node (lf 828750302635278472) (lf 3277149) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959873587) (lf 13422805064) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 15906463915)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 123709085556937) (lf 132507057856689))) (node (node (node (lf 237585) (lf 3473683) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 11275477032) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405487) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 3178813) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 141302345474209)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 125359358771296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027432139) (lf 13429734148748914294828)) (node (node (lf 123705863954589) (lf 1089590) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 5704933397) (lf 25233924152))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 15033573472) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 983094) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 5302214727) (lf 139104127590605)) (node (node (lf 6644080675) (lf 1089638) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 1827015) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1105974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 52233044189211)) (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 84626873552489231146975240) (lf 3277139) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849705) (lf 131954281152576) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249747592) (lf 1612345298024710182)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 62128917192783) (lf 1657386792661942320))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 1106022) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 122060489179290)) (node (node (lf 5570256915) (lf 3359031) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 6510338081)) (node (node (lf 50029859676187) (lf 3277151) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840787) (lf 14227914836) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 130857723052202)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 8265082710607389065360) (lf 141303419314353))) (node (node (node (lf 368669) (lf 3227925) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 1187894) (lf 1384489) (lf 1384489)) (lf 105565935485086) (lf 68725718556701)) (node (node (lf 86321931657363) (lf 3211583) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 12080578612) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 138553498501216) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 16175177933)) (node (node (lf 106113677893785) (lf 12885991488) (lf 106113677893785) (lf 106113677893785)) (lf 103366643761306) (lf 6241820741) (lf 208915598770236))) (node (node (node (lf 647175) (lf 3391779) (lf 647175) (lf 647175)) (node (lf 128104984289417) (lf 1187942) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744801) (lf 139103322218701)) (node (node (lf 10256524826167014998022) (lf 3211591) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436416071) (lf 13134568224772871192612)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 16912466044) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 69826572574823)) (node (node (lf 3422904355) (lf 1089656) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 14899789974) (lf 210015244632158))))))
set_option maxRecDepth 524288 in
private def p2466075 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x347606983569a370f942354d19873a0cc41f283549a2f20f40324b939726264a68ac4bf0df12ed621983d89037206c5da4d13886634461f184969a1f0fe43f04d0d81ae0d5a685c0870f1a21444a089729a132674485442b895e15642704429885601bc2144c3d901634246128773187934263fa87f30d0a31da683c6e516dd34163f089a1106a26bc5cf4d0386b20d6c1c183e3093532762dd8c9c984b10846124d018ac6157c3854cfd99fa19fc3bb87f099fb310467e4cff83c61a0436e4cfd8fe21fcc3408c2499f72f7429f4cf98aca136a67ac56509c133c667887770ef233d267bccf10eea1dcc67acbc500ea33ce21087f499e31fc43f9841f178933be34b8b5099db06b40dc8496978b19dc5e24ceb876e33a60f2813699cf10741b14ccd999a22da672c6ab0db1338e11580209063226c4188ce1932e1f5a618c1e5186132ce2688020917b22f465987d699bf0954143490992fe242266ec67b19b7135c2fa4cd9859a01d266bc67717453356179825c99a719544018cd18fba333e60d89a0999b269444b4ccb887e200a664c029004a091c1344cc797de254a661ccc313e9331635f846e92b325644008831136d330e65189f09983021c22988e1909e25c44704cbf84621c9c38648d9933e236265ec75d0fe132ee118872719731d6c3864c878ae6321a65bc3b118ad32d61d88c30996720cc4cd493b933a24ea658c40706c1214e1d88329092120ae043882b10a531fe1f783c898df057431f4b8b895a13d2417c32f06b10dde20987f886e7045c07c89fd0c16184c4f289e1140a20bc4ee8c6f13aa27d41bb837318e620d44ae89af171627e43bf8cb0971700a401380250fae26444cb882d106222dc4aa889b06b2328c13489d113e227343928b8a98f71dbc03a4c6f98de281430889ed0c26278408b89d513ea31fc63d4cab883a1fd263dc029004a31944008c7b0fae2734655899a98ff045c63f4c6f81f2281430889ed022e203c4fc8c6f13aa27d41bb87d70efe263c41a895d135e32c639087ff195f1394656c6930bfd20be4fe8a05195a281430889ed0c26278408b811313ea1f5c4c78835135e20043bf89f90b7a20ba656c43f13a932ae134889d90662272417c7d7131e26444c98835105a20bc4d7895511d62004651846f0efa27c418087250eb61f1a654c7890ffd22664ca8898994f326c3f04ca5935e20d44a986fc994700ac0148c0c9943135c3854c9f8ee61f3264ec76f0f9931de3b98c7699372e4445c4c998efe325e372871a992b1b9438f4c938dca1dfc38e4c918ffe306c4a24c8f8ade149a646c2f90135322e272871a9913320c4744c878aea1ffa642c8d70809320e4d288b6990331943ff4c7f940a27f4308861313da27844fa8247139a31ec63ecc2718e531ee3be877f13f216f439583290f9531e64d2895498ef1dd403a4c75906a31ce4c787d698e32ea444a4c6f93ea27f430889ed101e27e460fc7d70efe307a636c67918d7134c2f54c69917e26c44734c67905e264a632cc1d0fad21ae4ce886a98c7264c4ca88ea98c306f422f4c5f900616044004c5d810e0524425886d933e21b262dc74917d1316645a8835135e200a62bc3290931315620983da98a708c4394870c98a3265c5eb871c989f136403a4c4d87d21f82625c831113531263ea88b51362260a623c6af0a7618fa622c6a50c71310e26685ea98831de403a4c3f8d261ffa61ec6830fe130ee4c88c39934a268a61bcba9116930d6416895e98671a5c4014c0b9816226a618c329093530be1f283c6985b14f431f4c2b8cce18e2614c8331179309e41a89af1001309620f8074984726444d288b706b1248e4d2892298432f2c45d4c1f900230764c78c1b936226ba60cc74913e1305e5f7898e982b1e7c609c993132a25ea412c8250291304632387e0981f13a438d4c0d8dca1bf2605c97f132d302640d889f051d223e4c6888e980f0f1c466c835119930161988c038052009c1ac4c0189ae14825ffc7630fe52ff635686e097f72134480c98d12012fe6043884b103e22841474bd997b222da5fbc5c513c9229620e849a904b21c441288a5051d2fd620e87f297e725c44524bf186620fbc1aa4bef936225725f6c56500e92fae25f86fc97d31b9437d4be78e9e1d440324be581d217ba5f1c41900e92f762ad8bdc821f0cbc4d789b5106a20bc45a88e711860d5c235810f06f52f86387870d0ace1dc403a4bdf854a1d12296c15502ba056c5ef802105320a7c03a852d01352f7e0aa815b0a6214dc03a829501352f762ae87f097b725545ecc9a513212f5e4bf896297ab08343884bd381960d625e8c3db037a18e25e7c15d0c712f3622c83da979720c44ac4bc9848e0de25e3c81d00192ebe006821b175d2f1633a80749787105c5d14bc18e7a1d14168855d00e92efe25a85f0977b212c5ddc0651773207c41f4bb7903603445dac81900192ece29e8742976300345d7c0651032267441e4bad86f22eae4c78ba9936222fa5d2cba510912e9e4858ba5933a24525d1c76b0ed201d25d0c40707b52e7e2248800973b1d245cdc3f90fbd2e66125824d172f0034043881d133e212a5cac84b010d2e4e3ee8b91905e269a5c7c4af0e752e3607785f09717135c118870e97130e745734b8795ce2e161d38ab097072e04573839d15952e061c58391159d) (ReplayFast.packedGroup 6 0x17f454787950efe37543eb8d8b072a29bc52b860714d6146428f872909c21dec5c74d4b9ba62a2c3cb80a9014e022c0468a7f0f2a2a3c3bf8dd50fae0e0c1cb8d4a9bab20f43208991132626944ca89a3136a1f743f08801173e1d1c1f1843314c61cec31983da9ba720f4335867114ee37463018a6e9b9f042c6e6c0c707b520f63f780ad0152019c035883d0d121a3c3708809101a2a0c5478a8714ce37246aa88011b8f26d44ca89931ae21f5a69ac5e9026120f6539883d0cf629dc5438d3515062a3c34b8a7f0efe1ffc4da89951326367c3eb4d35950e20f433d8a7714e6371c52f8a8f1b1634d26e5cc1d0ffd371e543883d0cf629dc539880b151e299c34b8dc91b8735c46b1cc65100534d634b87d7132626544da88031996299c05580a91a69357e29f873a907b2a1c6cf883c9137203c5338d71150d20f654387ef00ce01ac346889b14f62a2c32080ad01521b845398a0b013a270c3eb8b931322264c54189a5132a203c4d189b514ce2a3c3ee87e10eaa1d4c1fe8065107a26746e488491002200c2c0869f010e1e2c53f489b91362a3a671cc4d187730ec3eb489b9abe019c035868d0d1e2a2c3f780ad01521b84055808b138e02343208a8714fe226c52d8d9f0fae26444c989a5132a268c4da8d0f0fba1f84533874707c6203c54187950efe2004219873b092214fc00e84af096217c42ff812501e5226e5438641151602b405389c7141e297c6c587d71322265c4d2897f1346226c3ee87e10e8e0f8c6b18a6b09ae14642f8871109de03a46714d6394fe1fbc6b18dc30bd203bc3888a53041a08c452b8247008e09a26e1c5f10e0e0d9a6b1ca7f138e283c6b1870b0e1a17fc268820d046208ac52b8021048e0414134804714a536ee21f8991132626944ca89a3136a1f7440087471ab536de21f8d209b3f362c52f4d63941e02346008b8b0e15357e3f780ad015236ec5438d5f1506358c6db87251b3e29da6afcdc3150e29cc3208dc714d62a3c6af867b101a29bc53385c51b92372c3948a7f14ae1dfc1d38c7c9b9702b405480a70a4212d453f877f0c16294c40089b5132a24944c985e70fae032c1c181389abf2a3c5438dbb14e6019c035864114ee1a246af8a7e9b8f2a1c6e38a770cf6181c5374dc9887e297a6e3c60d150d370e5438dbb14e61fbc05680a900ce01ac32086e10d1236bc6e18a829b5f02b40558dae9b87370c53f4dc58c1a29da6e1c0ad01521b8453b8a8f1abf1dfc05680a70d2e1ffc4da89b3132a26944b0892f0c1a29ac26b851909ca1c6c3e786250a46357a6e0c9b70f3e36fe4bf897c9b7b141c1364dbb9b76022c04687949b771fbc05680a900ce01ac3b68a871b6e29dc344860d14d636e63928ca09b6f20243704db5887220026d9c7250f99213642680869217019441e899d1216149a6d8c77d0f9136be3b687c89b5b35241bd4949929625226d5c2a507c136a63a486f89b4f083437d4da58e8e1c326d1ca5301de0ecc09c4da187de1f82600c0ad014e30026c0c72b14ad35fe123837c905b1c9453f86e514f51fbe5438d7f14be36045458a8f0fde1a4c3208d8b1059367e3068a6a905b20b45418c73106b20d44d78a7f1b3b1dfc3ff482d815a02ac3eb898f132220d441689af13461ffc3ee877d0e8e1f225c9c7d70e922e4a6cdc6e51a4936665f789a09b2f1f4438e4d7f9afe2a1a6cac79b1b2726bc6c8c9b112ed363e3ca873a9aff023404486c90d6618c453b8a5f1b022a3c3f78693102a362c6bf847909061f5c4c78835135e200c22483db14c535fe308860d14a635fc5354d8d88660f8c2484d8b8152029c1c1838b072e296c52980ef0271362666787e09b0f1f7466787fe9b0b2e4c3eb4d839872251a6c0c7ef011a0224338867b0d6535fe3f780ad0152029c09b81390bf235f62f485189af718445294d79892e299a6bbc32f06a935d63a387f29a7f139469f4bbf81962efa6b9c0e906cd35c61c88a5e9adf0ee407783be9adb08645f44d6b896a14626b1c0ad01561f2c3f487c68fdf1fbc6b18a769ad309843ce4d639ac629ba6b3c7470df135962758bfb010d358e3018a869ac3035c1ac4d5d848e1c723f7c7ef150d30d612387d50e3a30d44c24d59887e332c6a7c3791a9326d4461c995118531d64da88a5932a25823f7ca8f114a296c6ac8a6714be0e2c6ae898f106a26bc3528a730d92353c53786930c8202ac0548c750fde352424b4d5f8ec61cea6aec8a514b6297c1c587d698eb17143498c75125a26bc31287ff0a46356e3be873a9ab31a4c1ce8c73106a26bc6abcccb14bd35563bf8a7e914b1b246a78a8f114a297a6a9c75d0fe522964528693015602a46398835135e332c4018a670866107424b48a5815602a41c18391114a299a6a8c60b14a5353e03580670d221a943474d4d8e3e091c52b4d4b826e294a6a4c4331005351e1f187e09a8b08646064d43848e0c3c1354d41861e1e7269fc77d0e3534f61f187f891db2f6c37d4833906623b269dc33706f52e465c889569a7316943cd4d378b4a1e8269ac4330892125c2068a629a671df438e4d318c8217ca697c37904c211a2696c4bd0df134ae21a837a9a5312d42f94d278e8e1fe2692c2470e3d348e2e385c917612f1e1f18360903b267c40e481f903e12ec5e34bbd977a021a690c32f06f5347e0e2843d08dd)) (q (ReplayFast.packedGroup 6 0x158c28c48bf8efe1b9427b825f1322265c71389a512fe1d2c3a6895512fa258c6498c99047a09342728281041a1bf425a849f0986146447b859b131a1e7c45683108a5b2bac12f8a2f14da27945168a6f13ce03e429686f10e523854569832f168e2d0c5e9838b0fae26444cb8993131e26944bf8995136222dc4be89b5117e0dec1be8451089e08f41258e13153a38dc5a28e3b060238fc1948b409c7f1dfc3ce879f0ea2321c043884b133e38f641f888517ce087c06983589c77124c1418e2b87c608341aa4e138e52041c027810505120a1c18e8225013600842788e1297a71ca45a18aeb1c2a2b4c19780f917a62a741c487d71322263c4d289b1116e22fc1be823d1c5628bc71d4bd39c2a2b4c394804f16860e2c3eb832f1322263c4d289b1116e22fc1be823d05120a1c247820d17a604e271dcdcd021606cc1ed4e3989961c2a715c3e3090e38aa719c2a3013538561188cb08a5b2bac5178a6f167a1b945a18b470a5a38cc54e83970fae26444cb89a512fe268c4be8e37168a38e45a083290e56385424981ad07c6102c3ef81e90e8e16f43e64e398efe38d271bc40d092a37340d6810a9c6b1d243ce87df06020f8c2494e338a5a2cf45a38b4309ee279c083804f1c3a2d144ae8e3196820ca4395849305160a242038409040a08ea70ec04f145e29bc4f3840d0926125418e832303be026c03a84f10b5a14642638cf50ace1fda4aec77f15d6279451687491c4e38743eb8b3b071607945698407092914b659e8b4312ba2a742968e2f9682203c716c61116753856395832915d61f5c4c98995136a265c4bf89631322269445b89a31c2a12443be83e3080e1c744008ad3047a0dc4715c355041a0a0a714c1ad0912373a296cb43168e2bac54e83970fae264c4ca89b5132e25fc4b18991134a26144d186e5145e29bc4f3877f192620041b88e29168a1d245c987df0faa1ffc320861b07c617ec59c83d907b614b431b4e29901a2cec2068a2f14de279c6e6810b036606ec0d687ff09221a5c1918b39178a18e24aeca2f13ce013c082895d16820ca4395828b05120814010825d09de0bcc17d851d0a3e10ac3dc873e92bb0414027810715d62cf45a18b4709ee27945168a6f13ce25745a2840d101a0f641ed8b3b1c3a1d1c3fc8185053a2f140b04e1d8efe23f471388010ffe1f5c1b686bd1c3925765a3877f0f2e2d0c3728aeb145e279451687d90e92204447e8e2703ca20043eb836d1c0e324c18e848712ba0f64104825c9c4f1b944c88997134a25fc4aa897d12c61bec3ce871d041a0c0411e828091fb1dfc37289b5136e38944ca897f11e6255c4b0897d133a1be464c879b11fa127c2b884ea9c4b1dfc37289b5136e26544bf895712c225f437c8c990f36152c24f84c29c4706ac0bf81e89c43135403a4ce9809e33a270fc04f19d525764af895d134a26c44aa89770df61e74106830105013876649879b1b2336444ae4e1b8a7212ca70cc7290e15385e40785bd0f95385653789e70932124440583e3081610245a287df00ea1d1c2dc87c69c27132c28e4e118f3a383e3ef8e0d987225e2705c4d50e1538261f083d903062f02703c38307162b4c203849098f71dc463d4e0587162baa701c99d11f9380637d87010dce130a6ffc99512c21c726fec33708920f226fdcb9f100237e621c8ae69bef19c43fa845d8c7218dc168818317ba01d222dc45d012a116a6cacd95173d37d655e8b5b16c22c14187843908d137ce5ec83549be31a1434180749bdf19fc34080749bdb01c403984269bd71f5c60b871e9bd30d941b0818d01e9379e019870e9bcb0e346f1c337086a0de26f0c9850fa9377e112870c991b010c6464dd9805e00cc2f84dd786620cbc5724dd38432374c6b64849933a21226e9cc2106a9331e38d8cc70df136ee01780330be5366619883549b030c3c3d04925932a24926bccb910df535364ca8956905b20b45434869932a21a26a5cdd7136d32ce3a48c991b321f72483c995120d20b66e98a8f1516352c541864114be20b465987d7015a02ac0548991132626944ca89a3136a1f743f0874707c61f243be8801086610fc6bc4cb3905a297c3f780ad0152019c0358d8b0dc21a42416ca5f1a9a2a3c5458d4b1506019c0358641105a10cc21f844914ce298c40786910fae26444cb89a512fe268c4b187dd0fc20f8c3a3883d14fe297c05580a9014e022c03489c7141e0f6c1ec863302ba32cc53d86e50e760a943be87a904ba1c741238a5710a608ec1424cb3938e283c39d87a9054a32cc3854d4d9a962a0c033806b1b160e44348880f14cd20b66c080f914be2a2c53f8a8f1a962a0c41e87ef015a02ac507808d0c821f5c4c88997132626944bf89951346258c4da87dd10021d1c3be87c70e7614f42ff84e509ea1cac4168d4c9b0329fc52f8a8f1516352c54180ad0156019c03586411b76203c53b86910c1a362c53587d71322264c4c789a5132a26c44d189b5117e1f74400837f0e8e1df41238d810f8d36ee52f8a8b011602243208a6708be0e446ec8a631b760f8c6eecc3b0fc1376e4ca89930fad37666268337134e230c1bd4dbb87222a3c41e864107b618cc6dd87d6918f23bc4634dd797ae1c6a68ac6e50e9234526a5ca7f1a96297a6eac3b70921352e6a58dd315161e5c05680a7011601a44e3808d00d6) (ReplayFast.packedGroup 6 0x2ee43ff4cd5967e1e5c3ec8811168e09fc5a18273145e29bc4f3849107b20794029828b051233a41128cd497731a4c3a48b3d0e8e29b44f28a6f13ce0f8c20584090fc221141aa80750c8207dc10687d50e26186c2ac8637167109fe5a18273164e09fc246cb45101a255213fc7970fb220445a38b4315d609cc593846304be28bc53689e514de2cfc396877f0de23854569832f07161f5c4c88997132626944bf8995134622dc4be8963136a38ec40087ff089e1a4c2468747108a0f8c5dc8301091e09fc6e648458ea21f841aa8357043e05e4444884517cd2ee624883d903ca07741518e29013617fc2ca858d0e7512363ef879b091a10041ff85a11771373e0328845928221126e6cb430f2e2bac139825f14da279451689e7167e1cb43788e1515a60e2c71f87d7153a265c4c9897f132a33ac09c897d136a37343cf87ff01ee166c3498bfb831e1b6a5d2cb2712ab183459d48f98c8e2ce239ac7c50ac61f2a296ce1515a512363ce87df07fe0c42241ce0f0f3509ce59f852d07062d0c1db848304e62d04194872b14de1f5c4c889a5134638b41ec88f90b7a385c39a87cc84e72e9412f8aeb09ee14b41c18b43076e0ec45698483168e0cbc53787d71322265c4c989a512fe26544aa89a3116e25f44b189b517f6123459e872904e6125c6e788f884e70c041398e4a9b9f28bc0ee87ff0d26373c713448d8dca32646498e4f049a1be424f848c9c5f129c38d4e2d94de279c7184e1d83c6125a709c6e516792fee1f1840d168a1f7c3a48b3d0e5238ca5d2c52d16860edc54e8b47167e1df43bf8b4106521cac70b8e2c903b207400648f99c3a125a246c46314da27947278be90df2086c3ce879b0622152c45784c3128223e2241cbfb167a1ca4296838316862bac1d88ad3090612341db8a9d09ee118c12f8e5d167e384c7178b4716861f5c4cb897f12c638ec4c98995136a25f44c889a5116e268c1978a6d13ca28b45a28e3f10020b6c5d287511c7a0c444cf88aa974b2d143cb879b174a1f7271ec7511c79397e15182fe9cbb2cfc5a3877f16821df45178a6f13ce1d6c39e829d0f8e0a8c2dc85b300ea026c72bc14d07b52fee296838316862bac1d88ad30fae264c4ca89b5132e25fc4b1832f076e2a7427b8a6d145a2cfc5a386e51cba1c741268e571682203c59d87ff0d361a640438bfb1cbd395e5a187d7132626544da899712fe25f472b4e5d968e2cfc296838316862bac1d88ad30fae26444d2898513462554241848d065e1dfc5a0872b1016203c5a28e5d167539861888bb980ca2ee44554e5f932e25fc4b18991134a2614372871b0faa129c2754e5d8efa13dc5178a6d13ca28b453789e70dca1e243c587d51cba1d1c3a987550f8e16e42d983d905460a7404d8075032a059c5de4e5d8fbe1f7437c840107fe19642518e5b80ca130c4208e59931a23da72bce130f2e2d0c5a287490f362e4c5d2c54d1749395616d82d906f1394e15183d89ca30f8c1ec4e2b892638ac14548f5933e23d2727c7470e922d1420687f29c9b10346f787f69c9736943ce4e49818a060407b4e47840e08ea722c20907b1390e02781369c83191c3ee4e21809e2a724aec77f167d22fe16083d88a5b2cfc575825f14da27945168a6f13ce14b445f86f10e5238545698b43065e0e2c4ae8b470fae26444cb89a512fe268c45b897d1c66124c24a830106520c8c5a0877f0f3a1e7c3a3859b1c422a7471f87f3168938fe1c587d7132e25fc4b1877f1c76264c4ca89b512fa26444d288b7065e2004228844f1c7d38ee12586ed0e393886394804f03be38842904e3394de279c1f1840d081610241aa8b4500ea083426a87df17a71d1c389495d8e522d0c5758e1515a60e2c19784f70fae26444cb8993134a25fc4ca88b712fa26d45e98a9d12ba0c041948b41168e1dfc3ce879f0a9e384c5d2cb4714da28b440886b50ffe200464385a70352113c5d2495d8e5238545698aeb065e2d0c1c587d71322269445b8bd3153a264c4ca89b5134638bc537895d168e1dfc3cb8a6f13ce2d1440887ff0d2638cc1f1840b091210243f080750c8238de2db86da9c6712440ee8e27945e29bc1ec85ff09e238ca470c7810f06021c470845497a7013c09a81370196123c1ac820d051522fe5758a6f13ce2cf445f8a9d17a62d0c1cb8b471c4e1f5c5a0899106521cac4d28493134638c61f1840d081610245a280750b721f7c3a387cc9c4f2a7457583970efe1f5c4c88997134a25fc4d1897d1c6a2d142068493060235d43ce4e1d9c460f6a5e9c8bf0a5a2d0c5e98b4719d238bc54e4ba5974a021a674caeb153a0e5c3eb899712fe258c4be8991134a255459e86e50efe324c11e8ce906021e743a48b451c2720347164ce9967a29bc141820d0df61d245a2895d881a20344ae4bd396862bac54e83970fae265c4bf8963167a1cac5a08b470efe32642728bd2995b0a941ec4bd3968e2d0c54e8aeb072e1f5c4c98995136a32b43ff495d87b6388c24848bf967a14b427b89e7009e04dc0ec88bf1c3a2d145a18e3112ba2d1a45fc04f026e28bc2478489117e1cac144828b040a097417983d8917f279c0278135026e061c2448b43091e07646748aeb08c628bc53689e514de2d045a38811117e1f5c1c58ad3174203841ec81611962081c1608bc5004201d43fc84ef098e))) (q (q (ReplayFast.packedGroup 6 0x2432450c99f114122164cf888490bb267c42e4341933a0d0244fc99d113d222e4ce888a916326544584855932a2152489c9a51bc112ae4d284aa8407269410140c1934a0302478c9a5125d233e4d288ce910326c444045839362160a428c9b110a123be4d8892c82fb23bc0be484f91de213a46ac8ef11a922ce4a589328fab262c3ea48b1930e1f52440c9830fa921fe4c487d48ddf2534377487d92a21bba439c94f0ddd173e48f85ce90b324742e745839226160a255c8f109550d06458834090af22cc1a0420390fe080a42ac8810405214643e820282fb21cc0be40c190aa0302427c8590181211e42b80c0810f21440434843909e021a032c84700c9210642080649053210c032400d90520032413c8270019208e411800c90432084006410f8712043a470c77f11c1331e3728cc6973300ec5cc4cf7901633da40cc029103133fe3728dea99f3203467f40ff807203fa18ac0a306290c4e0518312862f028c18b41cf8142073a0e9c0a103a5074605081d081bb009c06e431181460c4210ec0290439087e014821e820300e4080425180760942127c03b049d094e01d825289d700f427544ed807a13b2262c02b0989130e01584c28b4f02942d3404b804a012a024c025009116ae05285aa8b5302942d4404d804a013206dc02701b533d61608e4697170ec470a497d808a2e2a4b0c03319f1255e0198cf489eb011427a44df8066137a02ac03f00a916fe05685be8b8702b42e145c1815a1702079c02f01e503d601780f481ef00bc07b432d81560cb2195c0ab0655079e05481e683db02a40f64051807e0142029c03f00a507a605481e882170104085425b8086096a26dc03309b507ae05481ea84b3010c12c425d8086097212bc04304ad138601984e089bb00cc26e44e38066138a11dc031047508de0188236847300c411c4235806208d248cc0a91c4523f60178e48885700cc21548198dca1bac376800d043e20644ce888291ef1f4419c821d0df511ce0e6839b08d509ce1398b4311ee0edc54e847708f211cc5178a6f08ae116404d8611167616d471948f784e62d0c2398a2f14de115c22c809b11fa389447b48fd84e611cc5178a6f08ae116404d880f11ef369c59d447388e609cc1c18433168e38845a1447388e625f45a1452d8a7618da239c473167620345a28b4116862cfc2968b3d11ee1d244b0447384e61ad44088b4316822bac5a38433167e14b43bf8b3d0c1a11cc569838b18f911f629d874288e728bc537827308ae116404d8b2709e21b945a3877f168611e4239847d15d610cc4f28a2d13ce32c41b1820d045a20044da88fd132a1d1c4ab89190ff21bf413d818f096a01d4727c5ad0a31393635786369c9707943714e359b262002719c6ab0dc1389671a8a2f14de09cc22b8459013616d41948b47086638947198c7c9c6b2bac702839715a62a7420381e5196938ce53789e70efa09fc3e44e258816078c24d4dcd83be126a6d3cb430d6a37324c9c5970b121f2a4bfc7c50b161f324becb3f04e62d1c5a0877f086614b459e86e5100226d44ca895713261f5c7028ad31c9e369c658452d84e62d1c57584330a5a38824b0c6e504e62d1c3bf8433100226d44db899512fe255c4b0897d0df2326427cc4f90f35388659f8c1f168137366e68b3b16861cac2d9861109e22a744d7c04f0a3d268e29d8598923325844c98c930fae08f41cb8e21051123de1398b4716821dfc3728b4308f22bac5178a6f08ae116404d856d086629b44f287d90e92204440089af0f36389435a89b5136623dc4ca89a5131a255c4d189190df21f742a885a69c571a4c36d4e07809e04e25f3c7370c7914b61c1838b0a5926161aa88b9932a22e24b1c17f092925563b2873b0ab21c2a45bc1b707b5212e2dd86de84ff1d7c3b0807484e72d0c1398b271c0e09fa422cba30fe520fe14e83d884ff09fc5758b4304e628bc53789e71c662cec41f8b410652124c24c83e3080e1034205840903ca2b4c5a2807500a60cbc1c587d70b7626444cb89a512fe268c45b89630fbe0d547158747041a1c9c3e48281167a2cfc3be823d0de61c7241fce3316762d0c5a3827f15d609cc5938a6d13ca28b453789e712aa2b4c1c587d71322265c4c989a512fe26544d188b712fa26d4725884506020c8c3cf879d0b3a1d1c41f8e4d168920fe1c5832f1002113c22880871096267c41f898517cd21167258aeb16862554569838b0fae265c4bf896312fa26444d288b713460cbc13f825f14da279424983e3081a2d1471a87df108a38ec59f4e4b92ba2d1a424c849010d38fe297873a9c7b15943884e33968609cc6e6c60d164d25565a1827f04e62c9c20384950c1a2cec0f28dcc84ff2d0c1398b2704fe2d0440789549c63196c716c4010fc138a617482e706f1389e2288e0f8d36200a13fcb4304e62c9c13f8e07876e37363098a9c99d3034c200835699ab08bc5dcc29d05a5261620087e1091b05e41ab427f968609cc593848d168e09fc5a18aeb04be29b44f28a2d13ce257459f89850602123c24383db135e1e743a38749167a38543868ad31c9209d471f8139153926be4bd8977132a26c44b08993135e1f5c400838b06da2b4c6498e151679261613f8b4712ba2d0c575825f19aa0f8c203848915a6381c19787d7132626444ca89a5134e26d445b89850fbe) (ReplayFast.packedGroup 6 0x28347484a739b5e29cc55789d314b62b8456a86971d1e2b3c6ba8ade9d3f17344104d7588720e9c6b14a739b5e30047758eed074229cc5b48a7b13e62d2c34b8e8f163610e46b14a7387421f5c4c88c83141a35d434b89eb14e63a7c5a94d7584320e8419887d71322320c1aa898f1836200c1e18d751de22d4a77ac57b17793bce37e8b950aa62eea778cc8306b2032c47885ef177e19043e786269aeb08641d08c8306aa0f8c6418359019631e42f884b51aea1c02777c75900ca25b2776cb6719de2dec62c8ea29dd736bc5638a57139e2aec34b8e8f156a10e440189b518ce2b14773ce790fad3b9673b8ab11dc31f5c60e8a4e9db729f451e8bbc9d5f0c541364e9584322efa6d7cc0115c62dfc6d78b7c977f31e464186fd177e0d626d7cb6b15920e843eb899119063a52600cdaf18023abc34b89eb14e63b245a94ecd8b96244a758c24504822e5a600cc011d5f281c5478ec916fd30066008daf96be27bc7664c0198022b845638b7b07422dc43eb898f18361ffc3bf8b770eb636e4680c60d1669300660089d314b63b22600ceb11a0226d46338ee71bb23b6c26b8c010bd637c43bc870a9a03200c3ff8eaf08721df43b68daf0f861f14770832718d23402758ceb1136a319c7728ee71dd30e743eb4ee793fe2a1c7644ee59d6226d46338ea31dc739dc3eb4eb190063abc21c87251d613b864ef8ec89daf1c3c38582cf046934066f88d011dad3b7e5628ebb16e93b7618784689d633ac43068ea29d633ac45894edb8fae0e847324ed987421f5a76bcc250ff53b562f587fb09b23092769c3eb1da308541aa4ecf84da09ac0f882529d9b29dc764c7631d9237c43f84ecb8b9a172c0a18b969d931de43f982cd05861c4439e874309a2164467d4eaf90061ffc21c8eae9d8f1df4762c7630e761fc43f98bdd03221a22761c83313753b065278449070e091c6a48e749d7f0c0c5de4ebd88922f2275dc30f073211a275cc9b5136626ec45c88cf10660d5c1e4847308d605a405981970292037475bc85f10dd3ad6224837a9d67244c4d987fe9d63278c5358e8e9d5f3a4c3bf8b1f150627ec7474ead89ae2cda755c0ed0be93aa64f98ea794f63a3a752c44d08962ef2751cb211d4327fc5438e8e9d3f3a3c58b4e9d866e3a0274aca0d1d293a6e0a28bb09d33200c21c8e8f15693a5e42f88409d2b281c5478e8f16493a4e4fb8a7f1d1e2c72748cb191d1f3a1c34286831d1b2e8c61287f29d1729cc00c8015002e24ca4dec30f13793a2619889129cfb39f40a34e878fe21fd42108ba29d0b21944264e83949e3a0648989b29cff073c414887a921f149c410890e98b310e462c8a0c9cfb21b45ca4e7b921a149a73cce79074e0e745574e79956a0e845674e779cee0e541d08aca9cef2abc1c58ab0941b0f945064e75866e0de2739c2970e8139c65ae864716a139be2c485930a3d39b61528e089cd7168c2cf8bbc9cd303c420d83629ccf399c55883ab1529399e1cb83951521399655e860d156d398e0db81609cbb0eac023826c9c932ba45278afe9c8f2d843238b549c6706c40f44e2598f601d426c87109c470bdc17d820a9c432bdc5868a4f16f93856152827f0e7937e613f873a9bd702642c7874514060a9a6f3c5930b1e12ca6f0ca97149e2a526d3c1cd0d8933d66af8cf49b3710e42248ae69abf200c5278df899fb06dc0af4cf595fa332c5724c698062379a527c4491005292e5b58ac916e6366c57d4a47806200bc1b24a438f521ecc39d4a3b947628fe51f860d0c262a8251fcb2b0c222a6a51dcb5d1552183c5994a378992146202ac0a700a928ce5ab8611154528be2f8818f0bd5284e3f7866f142528ae19682cb144f0afc39e4a2380e2057a50fc73b14061dea50dc7111383081c4e04a1784322fc2509c62f0ce6280c03a4a0f86ca0d8c1668236941b0cc41cc821906a9280e39d82c50e89271e0e683a508e127061608234937b0cdc21a838d048e0de4634846893632e3c26c8d5e934b085c5f448f7865e23da4cfc80d19f900864fd8020932b279c4ca498d93be26324c5c9d7131526265018988930f27bc4c3498393fe260a4b8ca0712e125a64f1896892a3274c4a8494f9396253a4a6c9f71299252e4f9894a9283273c4a0493593b624d2499c9eb1265026e4e3809a925f271c497492d938a24b201fc02d007d00d64df803491cb008c472499d806233d202ac02d00a90146016805080a700b4029404b813e012a024c09f0091013604f804c809700dc0254049806e0122026c0370099026e4e0809a8033006404d4017802e026a00ac015013500865218020932b28bc010498d944e00824c5ca1f004126265258020930f28dc0104983948e00824b8ca4f004125a6515802092a3286c010494f942600824a6ca3f0041252e51d80209283285c010493594460082499ca33004124be5078020925b2834010409181220082047c08f0041011602280208087010c010403f807e008201ac035004123964de80208127024c010404180820082032c8e500c90036472800c9127239444940879282021a413c941104d210e4b88842905325c4414482392e2208a42cc98d10b1215e4c68856904326344104929931a24a2443c98d110d21964c6886490bf263442f483b931a20ea377c99f0ddd247e4cf8968923b267c49a490d933e)) (q (ReplayFast.packedGroup 6 0x21ac68b4f8386620fbc421884910e23e0c6d087df0cba197c68b8c079da60ac460388b49f070cc44d389a1117223347b983c89f032af419883ef16ba0e847bd8991131e30e44678c1b0fbe0f1c40087471eff0a347bec77d0e793dee3eb8b5c9ef30cc41f78c018caa36844d088cd18360f241e3880110060b8c6004f7781b20d6a600c6990d36300432a8da1134e22e430c83ef0c0629145428b9510da3dcc7bac38715ed3dce1988f3306ae03440a44f71889229cc5774f6f87420cc41f789911872320c4678da10fbe3be46cc8f3306ae155410780d11a2e21ac44f81491d8b0a3c1e64df787422bda539c4491ea50c0e1e08a730606296c5708ec51bee2b4a7b6cadd0efe2b6a6d6c0f91b593da63fa87f30ef22f12746c60315ad207e64488810dfa0cf440f4c898dd21b9c40e430394e60f041818b5f14ee32246fb8b3a9beb0f9421c8331116a233460d83c9078e200440181a305c616044a1c82b12861a82644cabd1d1a2c641cc8b5d18ca2d8455e8e8d163210e4401869310021df41f2839916ba3c8c5ab8a7713de0f04644845d0fe62f1416486071656376c4758df50e4a1f1274cce85034e0dea746ca7713de3a32181ce9906063da27b5c5c70b9220727b4c60316f50c0e74c8a7306063c027b3c7630e193d3e592843515f53cde44089530df50c0e1818f4f158a3cdc73c4f4f86060e841cc8b21150e27fc746430386063cdc3018f4e9ecb00dc01d82689ebf027c051826c9e9f3d3c7aac44915ed3d3e7a78f5506623d7c4008f63950e27fc67b8f6196de1dfc5ba4f5f936a26cc45c83590bae341c4894f5d86f62bda7adc28d0e793d6616e82e704c93d5e1718bbc9eab08643018f4f93fe2a1c6788b669e8b1fdc31c83e31e2304ec1e4430386063c4266bcc6711a132267a28cd6860718646008f4f0d361a6421c830310023d4c19883e51912180c7a8c331148a2a147a888b5175223341bd8e8501720f227a8c3311e660d5c0688f509a5f263c4cd8ba9106634ba7a8ca45150a3a147a888c09d0b0dec7148e8501fd3d4e3018af69ea3233c1e48c5d078d3d3e30c8303100610e47884f4d87c61fd2181c3031e23180c5904303936a22e47698f33066226ec41989b3119e10e41f28f3508d20f241e38d9906ae0c0c7884f4b827618e27a4c6bf08d53d1e25f87009e8b019c034882d084e1fd266bcf3f19ae11727a1c77f16393d066048d169e7f1d8c4f94f3d8ec61fc279dc79d0f360c147354c8981ae11cc64483569e730a6c39e4f37939e295c7464f3587ca07142354f3386620fb4797c0d906ad3c4606881f310493a665398e991e222dfa795c019002a010a788cf11158e2dec1d087d7131e2ea41988f2b0ffa3cba798c35702d60f22797cac716f60e8457c8379048e2dc2796c04704d53cae5638b7b07421f5c4c78c1b173e2be2788cb7b1e222b1a794c86d11420a3c1e68f2781660522792c4d71a013c863b387109e230e843eb8ea3931e306c5278af89d333a645648b4716fa19c41d087f50fe20f8c791876316d53a6674c8ea316853bce3a585a30f353ae610c86e51ada1e2c7794ea7839e1b12751cab9074228b453689e714de3ae4349869b0d321f5c22e899113362f1464188cf10663a8c58a841f0ed61fca751c33108720f947884e999d323a9c1d083991d453a9e74c86710fea0f8c3f883c11e423a8479187630ce236ec7534f23843222f46cc4f218ce21fd43f882d1084e3c7e0c685ee9e3b08643804f059e3a26d274cc6710fea0f8c3f88dbb06620f0452b8ac508ba3a644da8f1d1cf210846128bdd0ace18f478285f29d3319c46dd8a5708ba1a4c74c4f1d91723c6e1ab8f19819617ba78bcb771e2b1dfc5b8466380ca24e43314c5d85c63172788c357079211a4239846b016605a418180dd10be213222ec7f508ba1fc275cc9e714de0cc430c8f11167a33c458a843907ca0e6475c88029e23279c5378c59162a3a3674386750cee3a32785cf09079137de33887f50fe20b446dd8df7191e063403a8bdd0c7a3c160628cfc991f19c42f74a7394e6323c5698ec595ae180c56f4c8f94e6323c5af8abd16ba0e8445e8b3b157a2d247858b5707422d841988f111e0a2d2434f869d16762af47858b570742171453a89ed146a0cc40688ddb136a1f5c4c889131d8a1df44008b5908963c4e37586ed172d3c4655e8b611e1a3c3e5278aee9e1b0e846324f0b8742171419887d71322244c3728b589e1323544dd4f0796b21dfc5ad4f059dfe0d5a647ca73191e3c0e5a38f018c062df277fc3e317fd3bf63b187109d8f0c043cf4c8f94e636bc6478ec70d2e3bee3018b389df30e84769c3311da53b1e3018ec69def0d642eec7cf0bba1bf2763cdaf07422ce45a287d71322263c63c8c8311e2306c40187ff1d8e2cf421c8b1513ce29bc1d082191b320f8c1e18e870fe619043a386270f9e1bea647cb7b191e33bc7754eed8efe2e7a61bcc3714193bae1e08e20991f26e44a489b311e226d419883c1168627f45228b510b8a190c34b88b10c0a189c3128141028a050c2918c8f16ce3b143b187f30fe21d0c0c882c305ee1a241538565040e1c42647c4a918b21ba440e800d10ee24440e786c50a86323a748c5c70b92206a6d7cab91803180c5624a73980229cc5af89ef14ee2af45ab8ad716ba0e843eb89911906) (ReplayFast.packedGroup 6 0x2eac73a4fb18d2e1a4c19883c11f622aec73b88bd1f213ec61d087d70d260cc41e08991131e320c5d48f9115da3af45a64f918ce236ec2f7863901960604062815f06ae02241f18ba30ff137d62248af51016366a697c3311ff51bbe7c883cc82031bbc5af8b5d1e1e2cec3058b3b060634bc5a4869d0d3e2af42e283a114ea27b451a83310fae26444c7899b12262ea47d8880116b21e2c37687150dd62e544268379103a21940a280d10202213a62ec33106ae0f241e380d103463172697c61915de2e7c6978b1910163c1a697c449157a0e8453a8a3506620f946fa8d191a5e1f5a377c6ef200640145278aeaa00b293c7a950038d2e2ce4800c60316a13ffe3b187f89ff70fb42464f638aaa2eea7a8c449143a3fba377c3c10dde293c7108daf8c062baa377cdaf1ff61a6434d83311ea229b45168b4315d60e842248b9f0fae26444c78c8317523a141bd8e751c52001c00480b10176091c5ca8359122608643774f518d321a6c30c860316f62bdc2248387173e3d441f28f6316413ff610783589ff718143088b429a3b0cc41f68d1c9ff3180c55c4ff7932e2f5c3904ff59eb60f327f9c28f079d3fc61f887df05620f1a7f7c44d08962e527f6c75513493ad619b8eb49fd710e47f04fe98c222a4a181c3031fcb3f945714fe7878e0f2c19f81489fcb2b7c5578acb1cee0cdc2248adb175b091c5d687d69fc7155c2df4fe187d23dc60e6846a9463296c00a8019002e2542181c3031ee228c45648f791c8e36844d38c671fbf1f5c5be4fd98b2a1e52518cf7106063f647d58a3091f3195447c4a319ee20c0c5188fd9957a2aec7cc8fc89f2b171406888b10c4a07dc7ca4a319ee20c0c5188fd79f622d2419883ef16ba3f5c61d8da11fba22d44668fd89fbb0fbc198835701963efa7edc991131e233c7eccc1b0792187c4014fd796ba2cec7eac64d1f8928c67b8830314623f244f48a711f3a3f4e3eb8b5094631124518833107de0f047e586470d2e36844d389a11172306c1ab8a1701963f3457b4fd189ae17c27e7c18b02713f363068af10be2135c7244fcb88922bb2518c33107de3f0c7e489e9146229c459c86551b4226844668c1b078e20044018c5f05c61a6c7c14fc98c8e1a5c6d08fc7999e200a677c6551b42268460d860319de200a504cb3f0efe2d02006c52712220194504800c9f873f0c59c8b430c8e3f1661d8da09f87112c226833107de19546d08603134e26845a889fd148a2a1445c88ef18361a5c2e28d9906ae1ffc31288b1041e03447cac57b09522e5a7b8cf9515923de47b84fc1833e02e40a44fbf9f7a36827dccf2316d60cc47dc4fbd8c8217ba7b8cf711f2a2b245b083031f6e2df27ddc1a11f153ede5a3833107de3c8c5b58fb7134e22e47dcc3571d5b032c3068ead0be13ede1f78f2316d62d1c6d086410c1a224c59b4fb585c20a3a7cacf710c320c0c7ca8abd1f420e1c5774fa19f422d72603c33107de36843ef8555180e24dc0b7817907920d5c7d9c8b911a13ec62248aee926f19844148936999b085476982b7199a09b27d0cc3b07de29d44f683311b421f7c7d08faf82f23e9645e83569f431554330893900ca22f47694f959ee218641818f951f4a3e8c7d04fad802e25027d1ce7715893e864e68a5506620fbc7988fa1100626d44d988b91872233c6cc83571b420f241e382ad03e602cc32c8dcf1052229c4388fa302913e867988a1514aa0cc41f7869b0d323e844d389a11172233460d835707920f1c40080b318b93d5e1988991131e320c4678c1b1b320f1c40082bb1ead3e967d28fab870e37da7d4c20b012a096a7d3c01713053e967cf8f058c320cc41f78f311f4a0cc41f78da10c823e8478288029e630cc41f78f309f4b269c4d088b9119a306c6cc8ed306ae0f241e388011006083c05982e30d3620927d1c081051d3e8635b8da09e6338c44d389a1117223347984c078662301a74bce9701b93e7e53689e50c322d0c1d087d71f3b0cc41f78991131e30e464188cf1836368471883c91006196434d8f8a9f2b11247ca8ab09f3707cc156828e9f3311245584f9797221f7a7cac3031ee221641d08f549f27001c06e4f91841e0a3a42cc859134e319c22487d715ed3e3626b871290b30cc41f78da10c823e3442c88b918ce0d5c06587d71f1f17bc5a14f8d87de2a145368f2314f218344498a68947f28fc449c4d70bd521f61078bb090b311244ea8a1d10b121ce26885ea90b326d44688da10cb20fbc3ef8e310896113430c833110b21adc3ff8873079a0ac45dd8dcf172a229c4b58785051e1d5c1008c49142d21ce3ff843908961124226833107de3e2c45d88b5189622047c782150eaa0adc7c88149000e00244398ca910fa224c7c64873810e21cc38a82649f2321bc438888f108632a413281fd04a53e3e5dd8dcf105222344558b9512d621c4654878502920c543ab800704323e3612982649f170cc47698357105202cc7c4c871029121664da88d11b4219641f787df1c62112c19886b710b20f341588dcf1052229c1478f87800e002c2e748598896112422680bf029221bc438888f10b2210c414800b1952085476982b704a622ec62582649ee33dc47c2cf0116c13de61d08b7c9ee30c0c7b88f791f013dce19883ef1f06317c4da89b3117230e44678f331da636841e4865d1ee6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c4c7899b183620cc6cd905b1e862002831c60716293e8676f833116ea29045408b1f08720f943eb8991131e320c4678c1b1da63e8468c50579dbe0f0482b90631642419e3eb898f20cb306c67a50638872416c7618802a0c3184c589505796ea35d458f4ff3866220345248a8916f63b9459a83a11322263c64188cf1752306c7698ea30c262be4224837b1cea2e7c11f8c5f034e0b9c0438e85114e02e47f94ea39d463b92824c3032092415c4098cdd1dbf0e841cc8b2099bb33746cd8edf0efe417c4cd883320b62c7276fc801136a26ec63388330fae3b7a82fc7d716dd417676f83e511d623a447388b9119e306c7698d991f430f247d083c6a0b70f9476e50598cf6224a66ec3310d6a2dd45208a81163e0e8421c83e519ba1f5c4c8898f1336320c4678c1b10660d5c1e483c718be2004235817103460b8c7eb4cdd96ea0e8458f83e51e462d9419887d71322320c1ab8d0d019633745a05057901a41565bb8ee5131e306c78ad0511e2a2002829c1f9051d41462248af8a09f1e7c1f18301092141363338892a093412440189b51376319c4198ee5101a3b6476fcb2107ca3b7a824c439209226d46338ee5101a3b9c590504988721ffc824904b9e862c7a824c449101a2be2823c2190e960d6437d80cd19114116360846aa0870e947f54dc18f0e0c146e05041a07240f468b903f8cb21d3c3ee503d8cb640ee1f987e0a0730fc47f2c7510fbd35a664987491ad22fa2181c3031fc940de16e82e704d540d615d87dea0670c5415b903187e21f7a817c26b04d20acc18a502d92ea1e326e0cdc1100140ae3208d3ca0530e940e6846ea04f180c5695025848e39d2811c6ed04821c72810c5eb203f12bc80cc55909b9405647a8bbb042e3802809cfb10be53ede3068ad09ee310e47b8430382022b241818fb716f9360e6c186c49f6f2d841d086031f6d404633885ea860704045b08b7d060638f63018b468cc738f43314fb98b46154c3cd46638e221c343d48725171e136a181c10116c22b245be83a116fe0c0c331880b0fae26446418ac916fa0e8459283e51f71198e331810116fa2b241d087d7131e2ea41988afb06f2091c5b9500d97aa0d627c8c0cb0be53bc626b86958c1a2cda331c10116fa0c0c40b8b790cc606a456483a10fae2644641899718962dfc5468a4d16c20cc41e08ef11f222d5434a8afb088a213441d860d166e012c5b9824704d2083410c8b6b09ae3bf27c8c6931f213bc6080900516f93ab63728b729d4f086478c83588cc7040456483a10fae26446418b610662198c79183571d5a2daa43cc2db04d5198e0808ac907421f5c4c88c831df226644a488f108c62dfc5468a4d140a2d8419883ed07864014331860d166e3bc45b584d7201a2d5431385cd0b9617c4065835915f6083c2228447104221e47534ef1990608641ac80cb191e3bc45aa500d8ce2224a331c10107da0f8c56483a10fae26446418ef9132e36fc63c85d116fe2a345028b610c82198c7ff87f916d61d1c10c8ef320261e6c37d88410b4a1b9c72c84c28cc7040480283c307da0f8c56483a10fae26446418ef911e231e42e88a8d140a2d84198900d16d608641ac86630c8a2104032885f1222037400485cd0c5a15ec2934663a02a198c2a88f1ca01b19047ff8b7ea00b18445b04fd7a01a07427e6c201051d3f0e45c83568ddf373c45383ef06621bba7ddc74f0f353e8662f8801041e068c1718bf89f3f30e44604c9b99363682686c39f1a193e7664d83568ddf2fc47dd86ee9a971e242748d4b19513e0618587510f393dee013802906b53dbe0658fbc9eaf1e1c14788a714fa373a735c0a51cd53cc66e782191e1b25ac3ab4f0591fe13aa75dc3e51d753b0621c880294e7380c2754859a02218da080c10114e62b147ba885899df1d6c3854c0190be037242ccb5d158a0fbc1988ec110b22d0c6008cee9d832d745628f0516a23d547e44a73820229cc4f68a75157a0e847eb86191d822cec7bd8f81089a112c7b74ec18ba20e8430c8fa094e739dc632810114e628544e68a551f32200c62f869b0fae3cc41f78991187236843ef86591ead29ce08086031d8221647e48f9f167121667e18a7310b13b060808ec10d2e3c147e587d713d229c47ce4f058ba221647824ec18ba20fbc79183310782293c40188591f96191c6d089a711720d5c0658fcc820304044da8c671d822af476c8b5c9d8304047608f0d158a3dd480250078e2227043a15005820226d47608f0d158a230c1988af7089240127fcc60316893c364da8c671db23fe2760c33107823b048038101136a319c80c8101136a3b0434b869311720cc41e08f0d1cee3e4455d4df58c9237d280ec43920370f9423950199db22b1a786cf0d02013b9676c8b7a9d8304047728ac515ee3b045b750178bd6224c25a8d4516cd40562aa86629dcb3c34772410182022af45ae83a115de11247fd8b58a0270e847918f1d07c6349a6fac1410c4d151e31385470c5904060808a4f1bea2be2808c1b70c793a9e7358ea6a01f073c806c84310f537d60808803060637d43ff877f2017293c5794fb183020314079410182020cc41e08fb1200f2b145bd8f55200d40263bf8b6ea00f1a5c5a8869315ee0e1c7c888b5175240161bc824716dd3ec60808fb1158e0e8457c8b71200711247fdc2470fae) (ReplayFast.packedGroup 6 0x37de5ba904907420fbc5408a4106620d5c0658df716822bd41d08c6507de0e84198835701a234344008c5f1e1a36844d388c31d313c361d0833107de3b3e2f083569bef0e847d04dc18aaa302e6e78f0c860b099c1f7833106061ad482e8c0b100626d44d988991172319c61c88cf1b421f7c81c83c707921d3c7d5816f06620fbc7bd8bf106ae1f5c1078a851776345c4148917113e21841478081010a0c146e082df1f16169c135864d008e4152605c4491bee112c1f783311fea300c1ab8ed30196302c4da89b318ce30e446787d71b421f7c54286411a5e1d3c377864d1f1d302e19883ef1fea0d5c065844b089211343ff877f1d9e2a1460587d71faa264461c8fbe9d9f112457b87850efe3b4c1988c03089611241f787d71322265c61c8c4b1b421f7c697874f0f322104752888f006e3b3a835c6510ca63a927eaca851faa29b2794c9a111de1892605cbf1041e3b4c5428c0b0fae094c4c88f291119416646a89ac9e530cc41f783571872233c6d08d2f1e513fd61f78331116a30a44668c1b135a266c40187ff1b421f7c81c87d70efa1e143a3874f13fa29145428ea502de3fd2605c09f01462a143eb8c0b04d541560a2814101b93e862f78f458c823f127a1c1e50db93c5628584ad09b93bfe33385ee9d5327cc22e49cf8dba1b8c2c485c0933f267c3b1882d0fe1099e1338ac51586273c55a8e7908723194749c80119af1dfc5604bb7878e335c3eb49cf84ce2b1c181880d139e295c22ece870d0241c2133c2671dbe0cc47a1426784ce3e841818e9320aa0c0c78a869308ba27fc5438f751d522d0c82c8b67166612fc1988a85148a2a1c4ff89fd0d262edc5a8869f0b8a402434e8f45117622d45e588cd1836220477f8f1d20de2004374874d172a3a9445083ed02823b127a2c219150a29144fe833106b23d1406b8b951fde2aa46e081e50b361b827a2c21906623b4c79983591776034477f8c891dab2f2c43f4ea98cf63b5467c86dd0db233742f581e501e6157c00e84dc976f19ac74349eb9b7e1e6a22ec3a10fae265c62590751ebe263c60d89911d522edc22e8b9f0c0e2baa22ec3a10fae2644754898f183641bc4678c790ffa160422e869f0c0e41aa22ecea90d260cc422e89f313ce27ac25f866b1e8a1d1c78e5077806e00ec51c821904d141ae1d087d7132e312c7af899119063be41988c0318f22cf45168f23172a0fb45dd874b097a3c7222ecea90d26181c835845d16712ede1988c83180631e45148b2d164e086477f83590bba2edc4894ea9874219ec7548f4d1e4541d6349906b133d41ce05280a30f3d41be225906d8f0e200276aced519f231063bb8c409ebf3d7c10c8a789e2b0c0c78a8f75166641645b38219150a29144fe8ea116863bac4da8d4d11723bfc5db8beaa0b7061c3714ed58cf63b5278ac3a10fae26444cb898f18f2320c6258c1b1006293c3ff87850fde267c78a8ef907420cc46018aeb1e66415c10c8eff1ebe3d465dd8f50a0af181c596499fa0de267a78ac5d11dca3a3a3f7c7ef20d53b96017803313ce19ec2fa47ef815202b43f786e29d272dd45bb8b3107421f5c4c88c831d262d941d0833104320d640658cdd1a3b181c5a04bb78dce1ba45db4cdd8cf617ba133c30304ce3b7c66e8b7716463b9421c8c6320b5337676f8cdd20ad099e7d0830304ce1a4c68e8f1513fe2a1c8398b7a88bb19ac22e5059950e27fc4cf4f1587421f5c4c78c1b1e2a0e843eb899119063be41988c03132e312c63c84f706064164799906d20ea086477f8f5f06b22eec06b85dd1072244c02586e70dd209a401d8bb6a0eb1a4c4f98a7b20e733e4838ce87108a107c6f7506d86061a4c835906d20df00c40198efca0db267c181506b815202b4370505987421a4c82c8f2307c641a453789e719f22112834c67b0fe9416682c8ea91679416682c8a6f13ce267a68ecb7516ee0e8468e904793221f5a68ec3a113f2290423184f7066231e46418ef91a3a2d047498b6504320d643eb80d70bba03444cb898f103e312c41c88ab00963a8e136826905b20c52749c9fb1506267a68ec67b20b217ac5b284b51a8a2db2133cfa120ba3a8c27b833106060f0468e8e9313fe2a1c55481e51c4226d44db8d4d113222e46df8ea116863ddc5a885c504ce22c27bbc66b0d4a1b72133c99f04cd340e2d380651235099e55481e5150a291454389ff13fa0cc435a8b6704321b9c37286e91dfe2edc1c183871eca3ddc5dd8d171072223448b881b00960344681835b06020f8c133849504a610cc04285a71b813dde154830b0e9a37bc3d0859b0dc53d9619883ed1eed2ede1988ed31e660d645db8d169dff13043a58f1c9d270cc41d087d71322265c4c78c791906312c60d8c031006293c3ff877f0f0a3a4c5758eff15e208647af83590bba03447b2881f1fdd3bfe4fb8a7f133f2ffc210899e9a3b0cc41cf8d1d208e3bfc40150479a3a3d5277fc9b511723a845a180d71a1a0d641f1821917fe2d9a68ec39f06621f5c4c88997131e31e46418c4b1836200c3ff877f0f0a3a4c68e8eff0c162cf277fcb3f1dfe343268ec39f1a3a0cc46018ed304323d7c1ac80d7145a3fbc8238ea49d27118c749505d96ea0e846b1904988922bd27f9c60b16813e86198830320923fcc76f8f43a0ae3e847a18a45150a2c8421c905c9e87)) (q (ReplayFast.packedGroup 6 0x13e42be8d6912f625e46a68c390df21f7424f8f050aa223d42ef84c29b2300f47fa4d698efe34543ff857d09f200f44008d9103521b943a490730f3621244158915120635a437c8bcb13521f742a686b90b4d35a62be849f09d534563bf86e50e9226d44d989b71a9a229461c8dbf17d21be46518c931ad21f743ef90730f3a0ae40f8855105b205ec5dd8dcf115622241888b9b043913e63bf86e50e9234543ff89b5136e35346df84f90df134563bf8d150efe1d2480b84ff0f35405e01e877f0dca1d244bd897912ee353461c8c1b17d21be465187dd0fbe200415c84bd02f636447facbbb1f313456372874920e625ec4bc8d4d18721be468a87dd096a29b47eec6410bd536463bf874905ca0b6c6498d910f393f565d4888106f60de437580fb01fa2e627d5c3b319613e860d9810a9f3315f47cac1a917293e2e1bd82e506f93d16066833506ad313e2f785f10322313a5f1ce6917c5333639488bd809e14722eec017003201021f5c3eb07de112466685dd08922bc22eec44915ee0fac2ee8449117a31a41d083c10fb210a461d8f44917b0e841f5844915d630ec45e4f7b83ca04e245ec3a1117a36841f7864107423e2a767c69d195117761f583ef089217745788ccd9da62bda2eecccd08922bdc22485dd18d3181c57445dd9b360e841f583ef08961124226843304020cc41818f45134e268445c88ef18363dec5f883571d9e083440787ef0e4a16f43868c690bba31ec0c5866d0dc21a4c3ff8a1d14ba3e545764f458606080440787ef0b7a0fbc6d087df0c821d1c37181e500a23e62791c60916653b4e1d08f22999b366c1008303101e0fac1f78449086633347698af11e8a3c8c57b4ed384020fac1f7843908961e5c1cf8fab1da63e841cf83ef066222ec45a8c29189623344d6899b1b421f7c2aa87d713fa2a145998b67008e08643aa826904da40cc45488ab113e2eec0b7905307993e861cf8a1716ce184c5964ed39da63e8432089a71b413eae5a18f2316793e861cf88b918ce285c3eb8b669da70e7c76988bb18522f2c4cd87d7202e2dba769c39f1da53e2e1988f1a999b0804181880f07d611242198ccd15d63d1457b87d7132230e46418fdc9e8b0e0c1d0849503ca2aa2769c33107de3c6a666c3eb073e3334017803313fe279c7a285f4999b0c0c100880f0fde043402883eb07de3e2c61489ad1b421f7c32087471f323b4c1818201101e1fbc086805107d63e2c61489ad1b4219041f787df0e8e3e644cd839f1f4217bc7d88c45008e0fbc61489ad0fbe36841cf86f10f2e184c4fe8a8516a2194c6668dc099cb16d4672473f8efa1cfa7d0c7d716653e6640787ef0b7a1c9428f86e30f9a1f0c386859503ba0c84193801704693e2e1818201101e1fbc086839f07d60fbc219833117e20d5c10680cb19723b4c2f7867d0cf201d41938f0d877a124a769cb431d8b184c5934cb98e4a32e267dc4b50bd530861ac8c2118190fae21c820106063c341f58b7b1642202454389ff08b90fae22483eb15f20e841f1860b1e4610e42248cfb10121fbc58d89f31546107c76281e51bde3aa62dd86e299f720243f7844907821db4754867f0cd60644762842705860b3479087430e7a16442578cfa9d8b275c6124ea98eda207e40487f087d70e8422483eb1e462be47c58af087d711241f58af88bbb203c40f8c7a87d71e5c224844b08720fac2ee8ea8903f078c76945dd87420cc437882190fae26444cb898f18f2320c6258c0306b241dc06885dd103e244c44688ab0dd21b947624ea990121fbc21c8f8b1d522c6a7c5c80917fd3e0e2e286269e1b11247868af69ee7030c0794f0d84020c0c7868b45101210e458a89e714de1172786c3a108723c347918f7320a13c3622483e31e193dce404867b1dca1fbc3f88c3d0eda2c6a786cf0d15f13d5e19387c89e1b20248344ed3892e1eec3714ec584a60c541324df7901219ac3fbc75d0fed08061818267060a2b0c7cc8200980f3e6c1e34201958a08046fb8ec5180e269a762ca15139a29541f783311b4240e432e865f17763b1445c8e771d9d3b1646889b5079241bc62f81a317293a4e5ec83569bef200c613c9b5180f319c7714201958a273452a86b51d260fbc19889b5136622e461c88cf1b421f7c81c83c707921d3c3a4816f1052373c49b8861111218844588201043e0d541ad83a320a907de0fb821e97f3309c4d046ef85920cb2182c26706060c146fb86ef1eea3b146fb86ef150a29144fe83ef0662301c34e869f1e1a269c4d088b9119a306c5f88ed3078e41bc1078bf89e1b1a7c34e83ef0662368481c861f0ca2194c1e48bbb11aa2e544dd906e980f37dc3778a85148a27f41f7833116a2301c4d389a111723c341ab8b4301963bfa603cdf70dde2a1452289fd07de0cc435a8da10fbe301c3a7865f1e1a22d47ab81a3034e0f2446888c31eb93d5e1f783311ee63e2c785906e9e1b0fbc19888cd18360f248378c5f03463e0a762cdf70dde3d5274cc7490f351bbe1f7833107421f5c4c88997131e30e464188cf1b7e306c6d087df20723dec1aa906f1a5e1d3c10786ef078e20043bf8f568ddf34bc19883ef1ef61ff48398d170dde227c30f8ec49bef2dd41d08a8113f229041f783310d6a41246fb88b51852233460d89ad078e0f244008da105c6068c30f8f73180d) (ReplayFast.packedGroup 6 0x23c460d8ba906b20d547bd884f11da1f3c37486e7103602cc06880b1132a3b947c590b913de212449986970ffe23762bd862c909f05dc00780110026262423189c500461d1c15e840511ba373c3a589fb10161fca133c21907160cbc1e08463138a008c3eb8991132e263c4cd8c791872320c6258c1b175234541ac83550802242c5dd8d17108222ac4358e591ef6099c06b80cd028e213c3e788ed0dfa1d2425184c31cba395418a4f7b88a20dec4f1c1a71005242e3a98f1d06a715443ee42678716086419787d71322320c1aa840106b20f04435826706a61bde059814686a70e2c3eb899118723454011832f19060d5420089c50fba1d4c420885f131e306c4cb8bd7172627ec0098011001e43043a383e306b22ea4019802f06a627bc301899501ba02dc058890b06f624cc219873b07b618cc2f643539396079440790a9138a00cc01780130022008c007899501ba02dc48589330cce17ca133c38b04320cbc3eb8991190642ec1ac406d80da099c1a986f6909f0cbc4df8023122632cc373881b01f603344274353940e01b44eb835313c6004c008800f1ef6184c4a74fe587fe3f925e9c45101fa0dea1a9c0130022003c1a9802117a61ca484d4bd3871600cc01680130022003c01885210b36253427c877f13e62f4c6094f7b876e3dea37bd0bd13dd0d4e0098011001e1cac85283b706a6253a133c06d02220f0450389d7005a004c008800f00621bdc19490af13de203c13389690e560a1470b82fb04b942be37b80130022003c306861112d2272c39590d88def0e2c01980130022003c0188021172627cc3eb899118721f743a3871086a700cc0168611215d099e1a989f30eb6099a1a9c25f07160cbc4e280130022008c00787d71322265c4c78c791872320c4848bd718362ea43f087dd1a2a10043a387531a2e21045dd883b21821f242cd894d0dca244c1a9835904261bdc86485090c260122864c9c5137e008c27484e7103602ec1bd8f8b21910d4e372889f17520cbc4df8023016e0d4c37e84b71036092c428837905c20a42133c03300621c9c389406d8222004c008800f131201b4133894ea1b7202c6a94267801e00440098989081a099c30889eea17300cc01786710be542c634b88030c4e10cc09d83da84cf003c00880131312203413349db880a20a446d42678fea19ec04dc60b13cd01b64eb838b0fae0edc017802d026a263c5d483b71ef627bc088840d13ae0e2c197806d005a003c01880f906f60df4219823d07b60f6414081b305d6058404d86af0a7618dc338860313cd04464ed811104cd42a6019802f005a004c008800f0c0e42c40984267a152272c50380130022003c4c1898921ba254485c860313de0794406802f005a04e409883b704ce00cc01680130022003c86d90b192d216f48588518a1b30edc85250b98022003c00990a6a153004c008800f13062624854861121b142a600780110026182c4c1411193b642e44ff89d7022242a44e950c78cba1f72854c02f00260044007803106ca37641d990a913cd04465038449066e27144df802307de431c0888357116a22e460d8ba9119a269c4008a4f18be0dec71483c91fe236843ef81a7109215540b78d1682230fbc2248337138a26fc85d8da11a0a269c4d088c3183623341bd8c5f079202c4088819f1d0942ee0098011001e19042f090ba9ef700bc0168f7aa18f00bc01683830712431a85cc9ef217227fa872c9830766438e308894ea173004c008800f2171438641488db0805437e3eb8881131d3146123839518a21f5a86ec02f006210741b350db8c0e183486ccee513dd435e20383d8a1ab0e0c14050d385e20cb279ac4371e6943462268e0ea19f39543cf4113822611aa866c46f02e611a2865c7850d321ffa864c4511729431e7bd89caa18b086c1fa8354a187113c7148800a183271400980110046003c3be88010ffe25342278d91192d42fe151873ca17b004c008800f0c82195485dcdbb132942e630190a68227070407c802f005a044c09889caa16f10fc1bc50b58bb2244a859c5e506b142c62fc86e0a14b00b401890a4a15f27bc2de852091db086447687d6a15b06f40db83dca15706e409750a98c16253a853cdd913294296194828aa1471b9c374881a9843086461050a1812e13d284fc77f1c2142760e086daa13727cc27c894ca13304e409a81ad03d5425e3ae873aa12b130425d8bb0a12722044d050918b1e18f2847c75507f61f9a846c7670eca01d2845c0ef06c54226211842500e92fb63f987f1084610945f64cd98fe61fc4386819119b1421e46387d4a10b055431e5083830a0f7a840c3db05860f8283fc32f0dca35b46e9824712a60fe45f78ba90e3a0df41bc81a511c141f61f489bc98271e6c60987d6a0f706ac36d507984621c3283bc30f0f3d41d61fc8399043241a2838cc7912f140562d39015122d41a66a688b920bb1bec829c7d106a941260d881e6a06715142615017897e171476aced50df13fd611887670eca0d841b2818d00e935a653b8017002a261a485c8f11226189c31584a90d3a15244854baf84262eba68ac3ff0eaa1f7a659c6e90666244a27cc7490dca1dfc68a87ff09f21c6c6638cb312be2294015855118f230e44bd8be90fbe41cc3cd817b0572019464386b9123614142d344f98efe34543ff86e50e92))) (q (q (ReplayFast.packedGroup 6 0x1f327a4cf490d6e1f827a4c9ad10663d2287cc80118be274c16e8b94a1ef16f440786e2a1eb00ac0148700a1e727245288dcea1e31bcc829509181d203c40b04a53a12218e24a7ca53002e006400a894ea1df0cbc1c2837897db0c345de400f801e2fb25f1c00f17c5422600790888bbb003c2ee4c41801e3102846c00f2119211600788449d1f003c7474ff5801e3fd266cc00f19b1313e0078c4e9ed3003c7b44f2b801e3caa712c00f1c493a1e0078e869d93003c7644e15801e3852736c00f1cd9024600780909bf3003c6fc4a13801e284a047c00f011d010600780408127003c0494043801e010a022c00f008937c60078df098f7003c63d4def801e37ba704c00f1c1133c60078cf084ff003c13f4de9801e37a263bc00f18ed30f60078c3c984b003c6124cf7801e33da5e2c00f17892f860078be080eb003c03a4bc1801e2f025d1c00f17452f0e0078bc2a1db06440c283dca0ff0e1c83f50eb9872244c3ee8e310946196432a8e5aa1d3159c26e50e58ab214fa86ec18302bd43661618742903f19ec40f50bb801e43644068987083a024486e90bb21ca439c8744d7d831e35f434450e9801e1fe44c180930e86156c874853ea1cf0b0415350e5883a43941b050dda1ca43644c1880d130e1074658836321ba003c047892f031e43a40b083df058237c487350e98ce2439e3018994a1cb436440690e5130d437685d87f8a1b3107485d87f2a193062c0f450c187160cbc6f9cdf30fad3e562b98f94a177262c007898312e21d1c3b1876b125e2e8c3ae8021217626341c890c1087e31f2860c75d004243044b850bd932a180c4c350bb92e2260c497845d217642f44c550bba176261a85ec991131e31e460d90bd126a2e7c860c77f129942f621290bd076208dc1b3818f03021fd423c8c54a17b252c658820d17d2253285dc7d70c060e0c734899488bb003c22e50b983f20942854c3f90fcd2ebe26084bb175d085e3728217215242bc85c50a997d2269485450b99d622e5413282b7177542be1228f590e391176406845c842f085c854c2111761429e109833306b1326e64d8bf08f4f1e9c36f50a587ea086c1ae509b838e03540be4f3f8d3e200a6ddc40101a60d72523c4f90041281e24a84910f7e20424ffc4b70dce1bf22d5cc870b55279e2218bbc93bf18dc4ebc5970e75274e0cd819d1005271661c88e8937f0cd448941138c821f72018c1dd0db500b6172802c805f07ec0f88354805b0b6423440238676004e2e48912802302c45d8400f805a274c017803106ce0f8c4eb800f0022004c0898337126a426c4c48a4700461f844d38c671e7d008e01689d3005e00c41b383e3004627fa019c15b0c71008e0078011002600b44e989d702260cdc49a909b131219046dd89e70cba197c01989df140e10fc52389c5137e008c3eb8991131e266c61c8c1b10661f7c4008c5f100611ac23482dd033a0adc5de509b805e00c47a6c41306cd044e01989df13ae044c21f8a068227044c523c02d13a60e0c52341138226231c4cd8f3f8fae27fa089c0130022003c08988eb18ce1f5c4c14f2f8c9a1f82089c9d706f600b44e9803313be00bc018836707c6044a772c5a50f3d3b461fa8ed09b5b0fd41aa89f3856611a24f7c6551b4100b60098011001e429c0078011002600b44f786031305272e2fc85188daf221c10f409b8afa1c6a016ca070066277c007801100261b5c4c483f90136272c4eb832f070a27144df802f005a10fc4f9837b01f204c40e0846b11d6239c45c8c1b06ae200462f8f7b01623a124f9c3f9138a26fc01188c1118630e464188eb136a2e6c687835513ee11ac401880118be0aec2aa817505ba06745de46d78136272c4eb832f0066277c1c2802f005a281c21f86d70d2627cc3688ccb1b5a04c24f9ca070dae1a4c01989df13ae10fc04d89cb065e0e14017802d199626d44dd88c310660dec07c813103821b2c7a6846a8daf00cc4ef89d7140e10fc04d89cb001e004c008832f070a00bc01689f31012260c01087d7132e263c4cd8bd7175220cc1bd80f90262070436b846b07c6004c008800f0bfe13943fc894d19323cfa4f9c03313be275c503843f0136272c007801300220cbc1c2802f005a260c4a687d7132e263c4cd8bd7175220cc1bd80f9026217fc0e084e508d60f8c3f98bff0eba27cc64c80209bb3223c1284d5385461d1268dc2fd08bd27ee13089f787f211a243ec21510f9213e1fb8f2e84cf0e1421a8d1a8223200c62f89428137004c008800f1306376404d4033806627fa036cf9d0fbd00ce088802f006200cc4e9840706cd00ce4eb8a070222004c008800f00da250413389f3109e00cc4c4493387c623ce32087e0806727dc1c587d7131e2ea460d899717ae264461c832f138a00cc00980110046003c018824706f2113c38887470eb61f743ef802108020ffc3bf8c130ffe1c842a68d90909f004c008800f1282099c4f98f3f006600c438842678782004c008800f04ce2624206884f122a235c00780110026262410c838b065e118c3eb8991132e263c63c8c831b7e312c60d835906aa05dc2028063056a0af413688ed1e3a1b9c49989ef0c1a23cc41b804b01ae130a499c0130022003c35a880d1aa600843d08c870a0e169a427c00f0022004c4c4821907160cbc4e289bf00461f5c4c8898f1906) (ReplayFast.packedGroup 6 0x41b43f75019803603ca77ac9c10e793b865dd8f9480db0fbc0364ebf81ae0e241ab4ea78d3232a2745c0ef1c6b0ed41b24dc587de1f7a6d1c2311b3f0ec41b04d8d887e43ba547c2b9056a0992033c067151d35ee10382369ad720dc025826a9917322c28c4d55854a1cf269dc0ef06cd33861fc907514df269c3ef4a679796338252fc01b01ed295e21a8d3a906b01ac6e240ab8e9241fa054c46b08e20b6c18940a7803e1382046c32f06f9022e37481f10df5019e543806b14ee019c6bd40898f1620041728a5a80cf35544c78ba91322320c046808b011220d45188a8700ce299c0358a770c0620b45378d9f14be0cbc05383b71d4e295a053c0ab0152029c09b813901f235ac6c6837a9aab2a1c0358a770c061f5c6cf8a6e906b2a1c0338a67106a29bc0358a770152029c3088da298e30df463882689a8300740794c7d9b122002545c6550fb92a0e15b82bd08e129fe15a831294c720e40254a5b8dca1c72034c3a70fad019e52f806914ae019c0568a7e94171d3468b40ad887e1b9412391370e39019e52f806914ae0e3403389b518ce1f5c543406780ce29fa04ec75d0ff1019e044808b011a01ac53b8a5f1b863a2c04e877d00d2295c1c6843f08c6117c3bf824715061d7439d873d150e14f43eb8067131e2ea48778e7514b63154531409d94be01a452b843f00d6118c05680ab1516027463e874914162a0a63eca5f00d2295c21f8c7d1506355471a8d4098fb01ac52f806914ae027421f8463015a02ac505cc7d138720543e4409d9516297c0348a57071a10fc0358a77141602744e18747150e1f5c4c8898f133630e460d88330fba1f7c7138ccb18be05ec32c86bb07f63afc2374c7d8efa200453f89b50dca24be1238dfe80d301a4543489b8c8e33446e1483d85160a24102823a80d301ac53b8a5f11362a0c41e877d07221f5c4c78c1b132231e421f8463141602744e1882d14fe1b943c4878b18fa1cac5358069151634b47138ccb10923d241fd83fd1a2d01a6044808b011a01ac53b8a5f1b863a2c3ae873b0e7a14f403386390d26332a033c08900ce01a400d82a502bd01a60458069125e05741534dc38d2e332a6cec4b109e931f603580ad01561f2c3e3875d102920f641e8a5e946f10fc400489b94be355441eca87087e0e4463e4835950e01ac8a347ef8f0e1e7a035c83d015202b436d85f70fde3674541883514de226c535883d015a02348a580a700d628dc28f853f1485367641a8a6f113629ac41e8a8f112629ec6e18a8b09f229fa5eac74717a935c60ba846a9ad7032c1ab80ef14b5226e5438a8f1136298c6b5883d015a02a46b886db14be1a4c770489b951e2a1c44d8d6b107a02b40548d710db61a4c6404d8b87f226c6197835691371fbc6c5889b150e370c545883514de35ac231883d011602243eb8991187226c43a38b9b0fbe296c1f185ef08be452c84883da93631df44d884f70e76406441e8835226526c66c5883514de1df441e808d0eb6452c4d885ea9b1735ac23187ef1b86204a6b5c7ef107a20d453780ad0152299c4078a8715061b6c3498a5f1b161f5c4c78c1b1b39355e32986511775354615387950e79248600d815e907b20d45378667107920d68b08d5714ce370c5458a8f1aa202b4054808b011202343f7880f150e2a0c41686070db6452c53586931d16297c32685c51dea35ac41a89209deb282c04e808b0112270c046838307661f5c5188991131e0cbc61c88f118362ea47bd87e11fca18943ff913108023bd26b5c0ad0152029c09c8137019617e46b585e6a2c3355c5338dc315162a3c6a885d1015a02a40458089011a19748b287dd134e26846338c1b11de2a1c41686db22961a4c7458a5f100617142a387d7149e10cc09d838314c62e848b051659b862a2c6ab8a670e9e2a0c40787eea2c70ff46e3c65f0fc1355e54780ad015220b436d86931aae371c54351618152029c0338139026e030c07b515f87220dfa5f6c30717d945763a8830d0f39456e385871104f21cca8acc6250fba148c8abc7470e7545563c3844f1001454e1158366a2a31e2c4004d519aa22a1a8a7c20d04d1367653f8d9d151d45261f487de9c570fec23445738ae616043cd4dc3815a02a48a487ef150e38ac6e1514d8a7a18da6e4c30f08e1370e4068a67151e37246e1514b815a02a435286daa29319ac41e4dc3951e20346e18a66a28f180c53b5145856e11a28a1c1c308d545060ae83de9b8b3714543513f922e16a289ec749226a1be289dc9c508d544e60ae863ca26f31d44005135979626a43ee51338bd629ba7fec3331ff944c62278787100944be07785eea25b1bf43e88358a2571d94267873b0b2a12ca894c3290f89449e2108ba2a24b104c1ec5019971e4062891c18f12c2448600e80f4a23f0a943a1511786ca0d840c69116a23b0d8488dc40f082201d288cc36506c21c34387818d0ace445e1688074a22b0f7c31a8742a0db0b6c83651138fba1f843a783f31a2d44461ed83e103220b0c03a510f8de61d5a886c8b31371442e35881590c7144262b4819100e93a7e2e58e9ea20f05fc0af5103a2061a046f78c77220b10543f94e7d8c5a18940d0816f1cf9440e3fa87f1082e31da880cba3084a1fd2384c5f30e120d9a87fc5bd0db134b63a98d2ca1fb297c00b80150032262a87dc80b0652)) (q (ReplayFast.packedGroup 6 0x14642b286da84e3013c675810503ca381c075923915e203e4140823d04e21244203918d160d48e6116822300ea252c2db84ef098e1462138c04f19d6041c53b82f909e216c4230851f04e23eaa91bc7d707162bc291ac64d0c5548ce3df87b305a548c620d841900e948be1238af0a45b18e431b81550a6a01d2445c3f9005a11a41aa8dad04c20944445821e802310fc38a86eb00213d8e1fc88eb134e26d44fb846b1736343c15b90f902ea3d8a915c415107d48a69148a9907222a52914c3a9072e2b9a824c6e320921b62913c7f30fe21a0c844401187f20e141978801136a26cc4dd88b9118630e4419837906f6343c5cd8dad06ae00bc0bc855500214896112870ea44719f413f4f5b9eb60f1a910c5590e8541be1118360a0d71fd43f887732111283650686e51891355e4c8898f1872306c8378d5720d61e1434e87fea0d7113481c906b1092444a6abc98f183641bc4c88c392072200c62f869f10922e546ab9112a3cb10d48f2521f8542005a5dbc439176d487636d87bd0db9486e1ef81b502c14866205840900e9485e3fc9215882e484e20a8074a4231fd43f884171881483e1b08d6f06cd440e4049102a41b0a941054d0b9002317c6855145857a45124f9c2b913e5482e1c68339047e42da904c8cf1bf9481e0b08075036a105414c83d8a40b2e8c3fc52038f221e4c00a51278e761d0c17b87911f59019e0339126a213019c884511180ce444288bc067222d4476033911ca207019c881511980ce446222ec06708b9003e033800ea113019c8444c4180ce3102846c0672119211603388449d1f019c7474ff580ce3fd266cc06719b1313e0338c4e9ed3019c7b44e2580ce3892743c0671d0d3b260338ec89c2b019c70a4e6d80ce39b26fcc0671bf1005e0338016802b019c00a401980ce00626f8c0671be131ee0338c7a9bdf019c6f74e0980ce3822678c06719e109fe033827e98ef019c63b4c3d80ce30f2612c067184933de0338cf6978b019c5e24be180ce2f82028c06700a1014e033805280eb019c03a4bc180ce2f025d1c06717452f0e0338bc2a4030af487051ff8b8e17245cc51fd84362fa415e8354a3f71d743a051f98d921a1a8fbc0670ce619bc03a51f586ca088c0204be381de2f8a8f9c2cd047547c616783669f4f019c00c8fa6a3df019c11890790e1e159c88b51ed96f210fc58f51eb97de2ea469291e98fa20df28f3caef048e2d628f2c39118121f5a88dc06722352f8e033908b06ca2f8c8f1c2cd032210b28f0c2d1059e0da28efcfeb138a45228eec0eb23b70ecc1b151d990ba21da8ebc06717461cf23d3c06700ea2f1429886368f4b1e943d34fad80ce00647d651d580ce42243b68e0aa3a738343cd4f539ea62bba642c0c3021522de0de88b688cb0e1c12386e504321bf44a9895b17de2ea444e8c2914b61c7c1bc837d215e09941aa83590afe069415a846502ee212464251d180ce19e433e8074a39f20148e6cc7514b5472e21f8804a3931d0c39d82f7054d471e0338017002a006449a5001a0022d228e2c85d10c5470e17a82a6a383019c33a867721122112880c06722021fc28dfc0670eda382c66c51bd80ce135c449870b0e1e28bc2b482cf00e946ee2c684b10a7d46e6033853500ea19b40a78638a2cf06cc8b351b78dba1ee436d51b58c7e46ce1eb8742a363061c0f351af85fa0bd439e51ad8c9a1f728d5c15507bd46a614e873ca01f1cac80751a78baa1bf28d2c3971595222e4458882a347171448951a1848e092c10e519f87f60c34234519d83ca1b82604c99b1066263c5d48991119e30e41f48337189a452481c8e7507920f1c2aa816f1a2e00b40fc8c088def18ac31281a30ded466e39587cca33308f452d5197864e126a8cac0670f8a1f0c19385bb1bde30943fd5193837203228c8c2ab06253f8e2c28fe2a31f26cc5cf518d88920cdc1c0518b8206023a883c1b3018e441a8c4c3031599461e3ee8ccf199546163c98adb15c6460e27c8adca303019c36781e304fe1f228bfc0bd028d45f66da8ccf229145ee2249179922626cc40345938b2629da8bbc2cd07b107fe0ff828ea2eb45248b9cccf1d8145c660d88ef10061ffc31282e90af6342a8b7cacd066e2b2a695c3851a5545b684987dca2d72c1c10c8ab2a2d301bc3485167818e057a7f0c38f086a3f822eec067002a17728b2c6e50df123e647c8b3b0c9a2d228b0c10501ee04e28a5d1470c7e18dc0c285610d21451e2c285570b8544ae215863f0c6e06142b28690a1cf019c00b8019002a2622819c51d0a3e157c2705015809e0a2a807c04f051101ae17d806700d50fae1a183ea860b097c182410186860402345c067030201d2343c68700e21a2a7e6c0a520290fae12f83ea975f00a45d7420186860802331c75b0cc53ac601d8eb08a5714ac89548ed874223b27d0c0a1201d3b6e4fa8eda9da30e647684deb8b2e37aa7cac0a51f293e6601e8f989e5712848194f0585623f326cec58d1b39374610390e6991b031c7d045878a3a161c2904a8780ce005c00a8019129929ee0338017002a00644c64a7780ce3232035c0171e55019e0358a77150e019c6e84a6b846a1c4241ac7811e0920b6219880080cf20b441a8a6b00ce224c53d5133889239d2898c3f91aef0e146bb5091902e1fc283fc33501b941d606683588fdf) (q (ReplayFast.packedGroup 6 0x1d0c39e853b0efa200492d536188be06e40de85fea36b0f4c6f5895712c2142c39291b4a6bf46bc14e873d0e864d7629d8794a36b46bc9ac935d0a7646d29aed1af0bfe4cd60dc85dca6672f1420a8f689bd70f4c8d79333003e44546f581bd00314cce8d7933526654d66317873b0b2e1e52999d333235e0f4c9ac84d7258e11840dc935b89ea17fa9acc9610a164b742305357961a368456f5355872a2eb288ac01d0a7a44529a9c30316214d463008b5ca69f19b403a534d8d4a4d24348534b96022d1c1008ad2a693063c0c88366a52b48c494a447788ee11e43705347841602429a2c597003111f614d847d002d4d0e1f783e9159d3fee5878af916e22dec7fd8ac6a04b230c63387d7161a2b145b7902515ed4cce1e99333037a18bc99fd32b08c14cce1e985651e2a17fc0dc9336a5db48c41b1525d85fa497295ec5ff22ce18fa88ad1150c7d46ce1939308a22b06140da815e87a74af499991b30e0e46bc88a84d125da135c1e9932701264d021e9d1af179e48b431c8093053a0f4c39e82d30f5a1e521e8cfff082a105c1e8922100e944568d991af26664af499f81bd268613542659114a6874cfc0de9333235e4c9c95e93210e76165c00c9341a65225a2968d11b06cd46ce96892ed26664cfc8d792bd2366134c2649115a64e024c22f8cd300ea0a742049114a367407c8d9863ca67f4ccc95e933da29a2f3c99dc041008a17fa99cc3910fad4b4699992bd08564b4489c863726721cec2cb8019132a024c7d386a50c0635a299cc2fd171e024299bd1af08c14ca600a9328a66b06f4230452d8a5a0052996d321265a136a999d1af25da1182998d3110c714cbe5868b7d16422b7c76083311f8626d2749cb1115c61f5c1988e92a6032d9c5be8b7b26022dba511c42b144618f2996c07323914cae17e873aa653024c4c1860d0d4a35a2993c0150b1e44e2445c02f11154c965be93130fad35ce9188d72a6470cc493752d9961a2df496c8ac4a643156425784daa63f2c243bf8b0aa63b2c3c5bf8ac7060a2b8298dd23106cd4c665868adf06620f2298bc33107ca0f22602cc0513b14c5640a87c90e5945ae8b58acca6272bec1c58ae2a6234c142f752e7a5ce3b02987c3b506c54c36289855f0b7d2e2611c82d297032e0457b838516412e065c08b88a617180c5824a238032005451184e0a613202c3e453078306459a982c0c5259931fe63f88d50fa94c0e0638c8d259a04e2980c4f916e94bfe5a292fd8c062d7a97dc60316c14be6289855f09c54bde1388b3ca5eb01c4039842ca5e7142c25684dea5e32c6c1fc8ad8a5df089c16952bda57a4bb48d78016a5db06f40da8638a5d70c3c58d52e98c222ab2973cec320854b9617c92e3853e082a970d2290fad4b7e564806916494b760dc85fea5b72c34580860b152d4b661828adea5af2b245be8ae307422b245b98b7d175a2bea96ac8cf18fd4b4e40787c8a5334a645a352d1837a06d431d52cf86062c3a966c18102bd275e2c789d6a5970cc463f52c9a3ce2af295ed2bd258f025c04c8460a58b30943fc52c388f211d43e452c18766422a4e1c32b13854afe3018b3e88cb0cbc23252bd8a76447a95dc32305a54ae63fc87f1081a205a95bc36106ce0ed407a52b58ab2447a959c32f17594ac65cd87dd162a4abe32a8b18a55b153449b4fd582aa06341ef4f139faa22042278f12a55301bc0c5818f0032005401f85dd0262253c3058611132a47444c34cd382aa18e435286b1002a35a47d380150c0626542f780ed0c22253a509c29d255201d40aa8c4705460a9439d863f0c7a1d1c34986a50d622f14509911124b6006400a90e7086626546698986a5530a7415182a500e214d495492a70e761d942b48ba30c7a056c0ae925b00322a1c8738a47948e252a954c535053a1abc954922d255715a439d52a98a6a0a741528c470d5e16540ae922d0126159425952a780ea4a9629a8df8a5471cf43af827f2357446c8d552a1837206cc1f0529f85f2117a94ecb710c9a2d3294dc07100e610ba8cec80f2339305e52d8c170fad4a6630186a516c14a5e222844717294a5611883b106d14a4e35686ab24b7005c92d4ea9901e3aa2948c55f0aca1b8a947c4230eea1fca79ec6711e794a363c887930bb94a2e3e487c305d60afc393832a8a37131c28d92898aae12ca943c075246248f2942c39d173b30ec5ce52838ab6447a940c565246149fe2de86e0a4fb1c9c8f7527b867e220293ccb8d01de17bc2b28df1211249de1168368a4eb041c2ee5273971a2baa8accc3911e2456274dc1411d353b761d38edca4e326444cb8c391b7e38c47f28f3aa4df0fbc6e2926da0b20f22935c8af015149a60e683f9173a02a2933c6c90bd5499618e8280a4c714f439d4a9b8c16181c54d526187f211aa92fcc250ff5497617787c8a4b7005400c8970a4b3221c42052578a7a472292ac07524a713642f5525180e2061c2e086da9bd337a407a806f046d493e61c8e40a49b0b1c196524ba3a217ba924c22b06c9491e11991170e21491627885fea3731aa48dc52438f260c7c3e35241876e07940994c9199221b1291fc2ed065948f6075836284e31f5c301860716ae2cb41388abf24770e545784271870609c458d923987222bc2138c04f19d607940838e0701d609c418e83230bba01d427886ab0b62) (ReplayFast.packedGroup 6 0x2dbc5ba8b2120fa2bda975d259043941ee9ea8aea99fb4bac55f4319866e2bda081c31926de040c67e88590a6a407c3fc8c250a261fc440b86a920f618e267ec31926de040c67e93dd0ff24cc422e83e30d261a9c77f80cb271a063429a901f00ea422428a82c9059a0b0c39791d70efa01ac1408383265e320474953dd99fa0c649b793db88564f66352863699fb0c649b781030e5a33f426987f1258a205a9ebc0c3008133f69b7842b19fa18da9eac43516294f4e1df8a0ea77719545ac463b82be487c2cb863a86330c647fd93bb0d524dd431c851320f54eee18c86a527754e4617b853527161cf414b939085ef1cec17b8742a7a34e442f753bb86323fec31b933108554ea61c583a3152935465838b9f15e10c6618c86b102064eec3968319260220446a8500b9d5a1dfc57a8a4f16153ab68058b089aa31abc5238cfd09a60f4c25a8d510bde47dc31782970e8535463578a471d5a3542523c015148d3ab60378693052e1cf43be82fb277e024407193a90fae264463c8c811b532dac7568da8948f439c5438017148e496a8c2c297279e02426a8c07501da03c40c680e7030e032c6a88dd72309354600b8d50a30b02449c582f11c46125c106922925c22644641835915c2461456c4cfd92ae1384215807100e618f467e801b23914f3e12a820aa78f2bc49e38ad8a79b2bd456e93c787160d5a8b7c01521ce2a1c00b894b00421d248b2431982064eec98088110e5a44ac269850b07a612d49c486410ce617a48fb92bd0bfe14ec9e3916f0bba0a5c39e82fb277e0244082831927972d7c9e4c61115554efe110820a86330c64519516f812a04243ca916e863317740f48319052e1cf48c293bf13221f5c970838309314f1e116836706ca4c6c1f182c3076a4b8439e8991131e1df461c8c1b0fc24f165878dfb16fd07ae0988135076e07aa9e1c0950f2a4e8a9c4c6370a7617bc9989389278302543ca53bf98f230e49de8da10e92459458453bd9616368456e53bb82061cba9dcc22d06c14ede57884f915e94ed627c8b1ea7670c7424953a9870638cc914831d0931137e6e28ad68207040c9b793a921421cac2ac84df271a323a9d4c73102064dbc65e8cf70ff21ea49ce84d3191e42240c684270586475a9cacafd219310fc5724a23a04a26d2081c3d3096a040c511856512ae17a48fb8ffb1e2a42841939395246243249d487a9092e33b40d885fea7534e8c79c93a1811e042406450c98aca48c44ab91f7064e3fec1e993a10f52125c24983b321914e862b2895723ee17a439e82c12635288e08184b51446216429a842b203e42849d087ad0e724ecc9ca93a90bdd4ece0ee90f6a75303c4074923100ea4bbc04753a19446216429a90a1085612d49d186390bde1aa49ca80f101d24e829cac303161a2c1c559916b159a2c241d0939494474ea451153b19e120f1a9d7cb1116fe2b8c9cbc3ef0799288e9cb877d0f26480c3c8801724b625044c18a2326621a4c64093ab872a43f29cbc7310a26040c9ce84d320071cf42f7938d0a764e2c9c88297057e005492d8a87238e4b4c4a08983060644bc4c58e6720054e3e2248baca717487c39e4103896a4e2c2b289570bd247dc7fd84dd2142144c9c7809527564ebc3198739272e4ec404780c9141e040c1df53b1844e096c10553afa75a023c0ac863f037706ec06453ad85361d0a9d5c81527554e3e40a93ab0f26480c3c8801712e226244c68941126a260c4c3938f07d20e9c21c8f48a757289c3e4538ba7164ea6850872b0ab2137c9d3d38d0bdd4e9642c8535012a4e8c31c81bb0d5203248b789c2a747053c0ac93a1a2de01d29c5c7310a164e2c42c842b0bde1ac431c818122ce17fa9c5d38b0efa1e4c9018791002e3eb45438fa714f643f44a583a7273f091c60b538b8e624e7426985ef26624e34349853b27154e76215873aa7370c0c5868b11273339e4640539786062c34583916b161239e49cac7d727272f6c606538f8f26480c92d8fad238e3e9c6ba8a7aa7171cf49c7921f27220a5c9c590e6a72301d415380e701214e3e07880e900ea3ce44b8898d128224d46ba8982a71b18dc9c0863ca71700547d691c71f4e28c44a593431da54e2631c93310d1603148b7cf39011d375e6eb916ea70f1124575538584322ac29c1d29916f94e060db9304a6ff2d74554937d8c0a2d0a9bdcaff0c1a2c12828d051161d4de628986d8a6ef0cdc2248dfd173e3ad47bd8ff118be0fcc714803917794dd680f84dd0aca18da9b9cb0f08722c8a9b8c21915c14dbe3388956a6db0c843e45345802a057a7fdc66712ad37ae5878b7b158e2be45918395086a3fea1e9cdeb268a0f4a9b5c2f505de0b4a9a2c4af0e8646bc5c783d70c7e06f49a2536995d24d963068aeea6c32bc41c58ad8a36b0a743a14bb98c062af21e9c3d3236a15945dc90a11bd64d7c8fb4da996d62de46d48b7ea1431c9c39584dc97732ee48da90a109ae1cca850c72f17730f4c8da91f71bd64d9438390a108120c9c5dc52d795f62b8c19792d6a1430f4c8da867126ca135c333881526d24d84850845ea6d30264986925ca6cb0f4c8da91f70bd237ac2b28f1526ca115c22c8409064e4da414e847d17114da68fb840925a24b0416083df0c624d9e64685fea6cb0f4c2b284dd0a263c548da86710cce205492e9360a6c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c40b8af7048e112419b8b9f27d626d49ac88c307024fee07c85fea78719ac33893c326174d2c181930aa78719ac33b8bc50ce215940078423102e4c6c1b083b301ea030c2ff86af0d6218bc17b80149d7720cc75d41e9930e18344b441298362159432081030e0e04a4392872712c217a433381e9161a2dbc5628b7b06064c6c590936f989a269c9adc8c322e7379457b4e33a2e631320f4c66703d24c6c9b741e98c8207a418193c5161e264461c934283d319041b3836507c60e0c3eb899118721f846f5412983621594320810307a604a471989610ce647dc33388110e662dbc5be8b750efe2dec586864108fa2c8419181e907c64d366828af69c672dbc5be8b750efe2dec58687070e524b6423e8b2124622bdc2248b9f136a40941c1836088fb31346678db4825306c42b2864102061c1c1e9812912c21ccc33985e923ee199c408934d06464a540f483e3058611f4680cd0116bd11f639983230fc2269c4d08c6718361f5c51d838309320764992847d0d26400a23ec47d0bfe36743a1447d824e0414140804104aa11f20f4d3c309260edc0f48e33012e33b49ad534da69a4f144c8898f1872306c9a18b0f16fe2dc45bb8b2327ef1dfc6da53c597061f5a9a6c3671c6a0b0c9708c67134e26d439e8d471aff1df49e241298aca1904383850b09ae1ca40948d7f269a48c49fb85ff031e030c1b0812501e935fe98e8d7f0d261a94181935315662c245858acd0efe4ef61d08c809aff17fc07c8dd71cee3b8c4c8898f1872306c5d493bd27f22acc5848d7f15c94fe66d08ae315b61dfc60453f78aca4c6a094c5130a161594320881327ee4d3409485ff031e030c34880f502421b829fbce790fae264461c931d26871f849a18acd1a1e2bf2094c5130a1615949a685ff26920d9434883bf02521b826f2c2471bc94f769a193dd159918ee73c93d10fae266c41993f70c762aca9fbc201159e2abc21c8edc8c772bf4572843f1db906c608181b10fe21fe49fc93fb0e4e18ec26c85fb184a13d49fb53fd9d82412c3ff53fb8fe21fe49fc87070e661ea4521873d26420b0c712818d191d4fe628584d50e4a30949fbcf7d102d4fd663a8b9ea7e71a4c36e53ef82ea11c26cfd2311b3d4fb60658366a1bb2a345028b1116f243745bf53d58a26142c35286db0bfe078c8b38638a36346c436e53d19616080456e40c7818e01027a7cf4f16214e465878b050caa2c02996cb0908722c72986c43f15f9400e80587fe8363040c38383d303621c9c99684d90bf64f549c8938f0e7a4e2c9f7863927a24c342fd938f20054f4640793d0a71f1e4c90190fd002e2a1c8e3925b1f5a4e3c4c15391a7aa040c99681b10e4e1c943839390a7ab040c99684d903621c9c38393d527464fb29eac09504b6216439c93ed02b2082c04753d1a7a23d5c16183270d9e125a9c8c5fb27aa1cf49c593ef0c7217bc9c893f1802a4d029f7d3311c4a0a5c9a253d58efa1e4c9018a7b238e496c7d68fa71b6a0e9c632539b8d5218e49d181ab0f521eac36f532d820606c43929321265a1cec3a1879110b2487a9b7c30326f53026100936e854f10fc7a441b1854e040c38383d303621ccc31d84d90bf630249f7939b10224f0c98886390bde061c03a8e3306460edc24953c3940e09f424b539ba7de4c44622536f973e2b2a604d3ef1811393607685ee9813302400a85ef05ee039c9c880750e720bc41694c09a7e230224efc0ed249506c60d885fb8a76277a0d8c3d302061c1c15387291c9a4f5440884d503624e6c2fd93c3002a0bdc31a80c927d601d49b780df030e0ef450353eb852e0c6c16953c3a7e225344b88935130625044c5938f866e28ae1ca938e8363025c04a93c30f2a28ac24b81b10c714f5635293e527374fcc0814e4da73614ec726539b8206135439493eb27de0a9c38393f30d264f549a98303263e4e6a9eac36106ce0efc07580e100ea4f5414b9346a7e713549f7850b0e0e18e42ff80c700824fc690f9346a7d7204c9f553e9a43e082a9d7cae3073a2c929c4c30326f64b624dec2c9085d0a9e0818707137a18ec26c93e9271228ec2f793ef0d5e038c1534f899bae2c445bc8b7f15c62bec9d78f8901663e929bbcb0526ee2bba9f4d3e509ea3df2983c38b1f4918ee99084db265a1cec3a182f700e2006c31d80970f2926f64de81030a164fa47bec6a5260d2f9603a80f1249526f697a81030e0e26f426d842925ea4fbc5f28f7ca1bb2c948f28afa9efb437452982a6981302449ea49bda5ea204c1f181030e0e142c26b87291bd64fac9f79307137a1abc3498429054e17ec00a82f70c6a03240c680e1085a30241618f7c937b2c345628b6f137a2dd2604d2e11cce302464092faa60f18e498385fea7df025c9e193ed8d6218e29f5c6a526f14fa626b872909aa48c49a5830326164b629f3d3e50d524f0c31c53e58a761a9c31b42a7a68e487c16182a6a68f1cf403593470f294f8e1e393e1834205229efc05307760a024decb21137a2bda15bc79f056e1e6a6e4cb1d1b922b027dac3cd1f6a0f229eec3f915f94f567d38017238e439c53d90fd0042239449691e49f1340e43ef87e1079a0f1c2aa844710523e2283dcc0313a1258e0c18962981329b44f28b0116822bac58a907b18114dbe072931aa66301bc0a982a781220a9a997cb0d158a) (ReplayFast.packedGroup 6 0x5124950925b0d625114a24925b02b60f543888233045618e431f85350a7a01d4888944f12e10f56a22944924b6056c9f88dab07a94fc621992d6a5435124a2292a127e21ac4a2a43d58e2227041ea8234a7e34a8439287270206515c388822b0d625124a22801927e151661d99286a8af5124a228a1b17661cf43a1877d0c6a4ef40de83e0a77b1a4c00b801514624ef44a052a1a89251143938103254251540ad94570e2208cc11586390c7e46e48fb85350a7a44443488983289f06e4a275457a88a5124a2a871102b627043a194570a6a48b44e0945700ea06441ef5457859a0f7aa2ac0151f4d4a86392810325421c441199453a45a51468fb934f1749513e0c780c8a89b1df479c544ba69e48b2950c7250e4e040c50d928da88a2ecc39e84f50bfe4a8494654498f2642faa23d1af1ca54d3e334934ea2ef45dc11a54458a761e4439d539388ae4e4aa21c6670bd551061ff87e0a87f1e2c424543d84664b42a1cc84911520c5229bc537003145a60399168974b42845d2542583ca487297ccf5700e94ace5b88ac716f62c8c57c8ae1074e4aca78ac5b508ed18c61ca92b287ab0b341ee43d38032056c31f41039e2a040c21583d50aca138431892f90c7e19dc00e83d302be025ca058f15020610ac1ea856509c24be45e28bb305865092a14ca45150a2dbc562942916cd4be61ea85651e2a040c2708631225619b4215863f003a4be4a1c815f012e06ac3708a43281550e61ea85651e2a040c318912b0cda01d421591b48cc72c841fc8ade82070f4c081801d07aa50e433b84af0c6218fc0af809728163c541ea943907a6040c3838bc50cc62ecc16187f2a877366c7a7543987a6040c25786310c7e00741ea818502be025ca0583d3020612bc318863f003a0f540c2815f03563c542b286910e0e198c5c787ab0dc150de5be8b0d08fa2c821e9c3d50aca0f4ca1b807502aa4442a1bc3d507a650baa1ac39d187550ce36a8496a8632ae41238aeaa85f46d431990809e2b0f548fb86730c621594a188f15285e12bc8da92bca85f0f542b291f707a650baa18c3d523ee15941e984d1285f040c8da8633222108e690c829d195a08e4a16c32724320b4aa15d21907b950a62328af6a84f2cbc3038b3e9ccb39941ca93688c6318c41ea862f05ee508aa12ca430fe518c61ea856507a618c48888102a8471abc3588018a8332bbc32a8aeaa8130f641758492a7270c8424b5363872a2baa2fdc5550fbd0f561ea84af0bf54d1e56982191571484e3fc84cd2425449e57b843f1641438e58d8ccb15e14286301860716552e1e5c38e4587220e5455a48598b12165c3e445fb90b217ec17b801887ab040c87183d3268e0f549b1942307ab0f4c081934728121a4c87191271c8a42842ac91390c7a260c4a883d528321d043be8c8112e1391689383d302064d1ca048e4521c61cc42899392a813447c31a8daaa74b43044c55393896a50242ac9215281218d41f0829d05461ce403a840b031a4e4c9d29326a24f4d1c349810321c60f4c6569127214201c40398559227221644c189510122024ca0c87d7131e306c953925b0efa1ffa893d3470206438c1e99126a83f078c87b4e45a68e438c08183d30bf63914393942126c750242ac81bba81218d46d5869307c20a741518075031a4d8c0dd9326a6c7260c4a8894d004225c4a0c8f1f8efe3202722c707268e040c87183d31e3e4d8c89382a51c8a082a893c693283e44e442c873b224e260c4a889710efa4ef2a11c5fb268e040c1e99421a816507e31a83da9e3f4d1c08183d326c61c94a0485592642502431a83e1053a3c7c03a5409a81218f29b1d34702060f4c39984d50bf6502c31a8dab0bf60f8414e82a319a601d29a3c10307a618dc31c922d0ab214ec14e936321420f6414e815b179e0b349a35363a6c6438c081922d053a18e40ad86370a760f4c25a83d9179e102416693931cda388c00b5393930625444a5894d12823b9c10c9392a6c7040c38393630e4e18dc29d863902b648b414e8bcf268d4d8e081922d053a0f4c1ec81030c6e14ec31c815b245a0a7439e806b0e0e438c5e78409282e26344c18ee7131e306c048897126c610fc4c5541d84aa0bfaa0dc6370c7215640aa8074a8330e2c4c554178532082a9b8d371158d47b68f68af4a80b2c7421f8af2a1c7040c1e9940521c615942f491f7117f446c45f92d0a82b407c88f5407880e4b0295ac77d1901438ea0a94050bde03a489792b51306438c4c352b5820650141e985ef01e24ad4a03541587a6040ca0285ef282a505c80f93d8a82f17bc07884d3280d505607884d9280f446c41f8074a80b040c1e9940712ae50144b0540782060f4ca039139282a447c85ed0bd1305505608183d3280e4f62a09c089177950469718255148d4b8e9718016a81f44e4a06d11f0126502e39d82f70f2950261ea8742a80b1c1c26a911b2809501e2ac842b22361c1ca02c3d907b64b4414e868aa80728845308b0715662c242328ae4a8030244049808f148d4ffe3bf80aca0fb41f45bf53c38892353c5cf53bb8efe1c829accaaf1aba2b2a6c7c2f70bf6363a83ecb1116e62de45648b2520fa2bea7cfcb910df106c67cf8c4c82532cfc9dd8b708207040c38381b1025219c44b0850b0e521c949e192d916ea2df45b7877f158a2c343358bc5001e)) (q (ReplayFast.packedGroup 6 0x2c0278bcae91e765182604c57514363c5c27b872927a2375c73b8ee3132e263c5eb8c1b175235941008f6d181135965108a6116122acc572877f18a2091c8aa8f7b0ffe1bac390857d1ac9456e517908c97ab320c61c8dc517aa2fc278bca1b0e6615d4381915b1bae513c4c8898f1872306c78b905108922bd45798acb0efe0fbc6e28da10ffe1d1c320869328ca1c4431b8639041a08941178535274a054c03a4f17931e306c4008f6d1e2e264461c8c6707de37143a3942ea2b715d46eb915b15c9519e188879ea2b7286c2ba8acd07161f5c4c88c8316122c2c3bf8c810d261ccc381915b1602519c3888f210eca47dc87694698d1617caa33c20d045e0d648fb8f90a2b715d45848a1b16161dfc566838b0fae263c60d8ba91ef62c3c8aa89971b7e264461c8c8114c2288430c915b0e8e15cc5458942a2b7286c1c587d71322320c39985750e0651948ad8711041a089413d83591ac224d40658a97020a04d2a27c7d71be618343038c710bd6199c702cad707162bba6f9cad107162ba2638ce0515a5286e2ba87030e4e1c943ad8a1b16222b2459b8df30e220834119822b239214d429e807512e2054c07280c901f22df45b98afb066e091c1ca810518e2011c5564df396fe2c44393875b0e062b8c19883ef0e222df45648ae3074208346f94d9ba33a2ab250dc75b0e4a1c9c2ba870314361c4410682330456472429a853d00ea366c5628b33161a260c0a980e5019203e45b78af7066e091c0828aa9008e0e4c6384d9b8e06286c3ad8711046615d411587250e4e366a812c33726a9366e8e4853500ea51746cd8ab90c0e2ada6cdd1c90a6a366c1c18e67072a0e9c9438ae69b37472429a80750a7a0834a278d9b20495176078945ca663054c31c5025a39214d403a853d204a26d440088030efa1a4c39e933128a218e26cdc0751b3611249188ae9131603941b183b328c3184c54a544f95fe2c24559893515ca2fe40a980e5048e1f5c0648997189604141348047152d286e2ba875b0e4e286c5bd8adf161a0cc41f78ac507d6513ca174dc182f23702a27cac515ee0e1c812542f91a226d41e38f7f1001286e2ba875b0e4e1c0c50d542187de0cc41e353bd8c262aaa9a0c61315494cce3098a92a0f7184c54b4879848a21e250dcee3131e306c50d907b1611286e50d8801173e2ac41f58acaa0f7375c73b8ee31322320c83d898f1752265c5eb8a2114c22acc5668ae5048e2eb41be844f2666286e3be8a1b0e794cce640871d20461c847cc86eb103a02c480652d78cce44ba939c68b0c7142a62a080749e772ba4303927297f32acc1ca8ae48e071c0c08149eb87de34122bac1bb0e0a1d94846857502aa446c9a4940c8aeb06ec846815502ce1d9c3b293330e061d1c4f587290aea27f45228a8516de2dd45be8b7b158a2b7c3bf8bf9281e19049a787dd1b0e2d744d4869b1b7e3e0479d457582aa059c3a38ee31322265c4c78c39190636fc60d9341281e42a49de8a8d140a29345bf8ac9164a4b5c5718afb16f20c3c1fc8d771b0210f421d879d042a15d42a68bbca81f4864a0653418c8219cc9a78ee3132230e43ee92fea15342a43ee8af9256610fc59149eb82aa1d1c9a08b6f16ea2df45bd8b3315be1dfc4f58bf9243248b431e87370a7650ac856845728a92fe65be8b21224e2fe45cd49eb8c824d3c3ee8b5d135216944f5534182aa4d0490c9451281b18f439b83dea6831d1c5c19341281a48b42f59298a81b1d1c5c193410fae263c60d93bda6be1a4c916535f90061ffc8f6877f28094d063eb8991187219049a7934121532dfc59290a915c54d063eb899118721f745b88b3516ee2d7c3bf9340858b102416283d8a683169460953338eb606ea893d12716f94c9e32a8b60a1db47dc31c4cd386420bfa4ebc8c321dd06ee08181bb0e220f544eb8a0728ca334c5e28fff082e01d429a940e99a70b349af942f1ffd281e39387a91de9275e99987f087ab0ddc1198bc48377040c1ea90ed19a6281ca32897102ba513c4eb940b0a6a06ec8d781bd24b5334e66989d7281614d431a92a9037706ec88d83daa55346bc0de9454a1db447c15294610a6a14ec39e822900ea1e540aa91af1b55334ea32944f1305281e1ea8103140e1c44119822b28ca43b44eb940b0a6a18bc88d8075288e334a876d465289e48b4a068093011e02449a791f70a6a4aa43484a0787aa281c4eb940b0c5e14f40dd91af037a2a1c993801700421dfc9de8729268106ee4eb940b0a7a18bc29a81bb2841281e50383d502065194a278711267608947714a0787aa040c4c78c1b0e225194a278a07131250345b88b77054a08a429a877f245a01d4400843321d9281e08183d50e22263c60d899118725194a27940d140e14d429d82a504521cf491680750f2a46bc876544f82ba4fc45e7863f26be46bc29a853b00ea513c00a4a07820651944a88093012250344a680210f2a14d43bf873d10020a744e08433245a01d49a782790c8206440c58d0f140e2632a32c53d28c712cc39d85952815518688f82a5041614ec39e82fb0f29517e3948ac899a33344400545da3ee17caa2dc4ef096514c6a288bcf0c7218dc0aa80750a624ceaa2bc6390c6e05542988074a74b4e944a853f182ba2f3c84083db0c7e47dc9a781910ab61a42950d34f0db90f560818727288a) (ReplayFast.packedGroup 6 0x6a452d871b007651ea7afca5907423d7aa48c98f1836265c5eb8089132231e46518c3918ce1b9434984f715a628b49a38a6d0742242c37e904d0efa1ff47b19485162952060dd873116c6520455f548d978a48b2a45c66b101232f2a40d23b131e306ca40523ba4761f5aa40cb3d132e263c5eb8ba92902521ca468619292a522ca48548d8f165234400548b8b02522aa4ac7d10352069c400871507022bc2a48c6b5147229e44a15481967a521c34985bd29020e9c1d58b1b233a2a8aa40c61914f228e435a94812921524e29a856a9c570c2471554918d2651cc578548f8c162a8aa40c99717ae5202a46c44f15e1371e2008dc6a91715f49178720a91306a44a154878c062d5aa42c80f0b7a3fd4a41c6d90ec24d3aa40c7fd03521c7438d824528f551fe3fe844128fb06a438d947b8afa250a6b3c4b51ace040aa3ccbbb0b52196c0e586c49af70b046bd41138d4a044aa3bd16313cd26968a289a4a8eb0e9ca355473931e2ea44cb8bd7048e1c7c1bf8ebb89ca4fea089c80f0b7a30e475d874702261b62a35c24728d551c6005824109d61c7aa37c4c10ea61be2a35c37f034e5182a32c7d7072a2bca93fc57d094e13aa857c80f12cf079493f421784320e843eb899118f21bf425d88ed0aa6265c5eb8c4b215e266c419898f1836320c9fc8789042e110ca324217874221244b3875900be47f419a8216a8cb45143ac896712d621246e789d307ee11aa9fcc21907421f5c4c88c790dfa12ec4cb8bd7189642bc1d087d7132e2f5c811871b0e3a263c60d8991190220042be81a91f323ac47b589bea4e706ac923c17f03cd437633390fea09b1f5c4c78c1b132e2f5c640871b10023e6424f88f509853aee30c8ff50efa3aea7fac80f0b7a1a947ab8f69a69e1b6275dc7d7131e306c4cb8bd719021c6c400857d0352518275cc7891d7133c661585bd0cce43fc90e87b3035605fc08181e70a3204ac2f64c458bca0d72604c4ef00892f6654d8ec51539286e03992468aeb203ca2886dd0db2078c2dd8074888b0e9c1d48a90837715d42228703143633c4406876303761c4431d9353045e08945e291c90a6a4b1250dc57516fa11143818b250ec606ec3888b11041a18ec5718ee917b23462382c0e90be518ee6048ff48aeb111438185750e0a1d8c388863b16de2dd43bf8c45161a2b1450d845d209a0c0a50dcb0d16ea1d8c5908a1b1b6a10e460489bb1d762b7a31dc703088a1d8c38885750e0a18ec622c225045e47245e285351ffe1fc496288170a6a01d40c18bc5188918ee38184450ec61c442ba87050c763da4826c41d1feb08cc5e28ffe9ed311743b189c10e8614d49628671261518ee3b18a1b07c618ec604c2cd0ec608ac844853523912fc61198bc50ff12f565808db516292eb619b93171a56067c05c8b9894371fe47b4866b102d281e5858b9f15e91c162228763037515d622287030eda06ec2ba8711046608ac5e291c91ffe14d48444575888a1c0c3b68711140e1fc47b482cd1789111650d8c0916fe15d45888b7d0e064374222946516fa2b8c989932517aa2642222c57518122c4457d833714362df486e8b7f16f22dcc5268a05151a18643998ac9072a1f5c5d68991088e111461c903917e21c143c088492082444c5b0904d168e3e2632f865d1a2d1c165b98247072a2c4419b87d7131e2ea41be899717ae264461c8c511c761c8437584e501f22de45888a4d140a2a347a08b612082206c07d8aad07661c127a0c6a50bfd2fc65bc8b1116fe2bec56483950fae264461c9039131e306c4678c8316e60cdc5d68445140a2a3457193f907de37145f88d2f0e9e083c7a08f88981330245b78a1b16ea1dfc2ba8b0d16f61c0c57b8449173e26d44d988a51872233c71d8ff524e608c4388874722922c84a32c3b11ac949ce5868b7b16ea2a144fe8adf26ae40e46e292cb284215543a3816f051a1cf43a18dcf0a76229c3ca82d5051d3fd66048af716de286c5ba877f0aea2c345cf89b5118611245bd8ac504024cbc1238adf1cea0e0c1c98aa90e0b1c0c3824d6584623fd43884c09981215d450d870324e613dc3948d6528ca1f5c1c18e6728d62ac41d3870515cd51ae38187d707063914382d46b0e0a1d9488b546b8e2251ac119822b0a764722a35c711281608cc29a9286a8cb263c60d946516e22ddc7768af8a8cb263c60d946b201616043fe946515ea51b63bf8af2a8cb1df44c78ba9183626444678c39066e3fc4a328747211a1d9c3ee816728ba51b43bf878715822cfc1ca865d1ef63b6aa36cac326aa2db2a32c337131e2ea44c888cf18ce5194388873d0e7650bc119822b051a374429a83e3079e024403a813b01ca03241b180f907063ad2a35c98f1836265c5eb8dbf132230e45cf88010ffe2ac450e89d514ba2bd4579844b1f02408ca3587df0fba1e6c2b983f30a9a3a92a35caf315ea29744ea8a1d0e8e1d3ca328711046608ac8e4898b0a6a02bc03a81671082364441086eb0e3535965848b0b15662b945fc877f18a21f5c3e88997131e2f5c60d8ba91ac951863018942a4e730242ba8a1b0e061ccc1188f210e224234a2e93a524e64a5659a8607168949ce1188f210e2249cc3eb83831fe949ce3b287471322263c61c8c1b0fba45243209295201649cc82552958ffe37ec939c69324e64a529d2caff0c0e))) (q (q (ReplayFast.packedGroup 6 0x1f5c6408991131e1e243c58c39183651aca3a8802937f4ad4a549481256a044c4df8b45162a4d8c95254cf9322263c63c8c3906a6306c7f6903d299b32a47528802a54b32043be92a5145a279459d8c810f121f5c4c88c3906a631e47f6898f1836200ca508b01086653045698e311d72114457554a1a07a3a924dfd2b5137e0e54a5054cb922a16a2729d2191ca526fe0898c810efa26fc952c07125494bf60628366937f06ec39884f702264ad4a4094c50fae32043c492fd131e306c40184330dca265c5eb9497132231e46518c3906a63fb44df860315ae53045828ea52077197c81d54c58c062c62a40d2b50dca044c0dd873109ee1e5c0348991132e263c4cc8c7918722f5c60d89491946525ca5294a929022d1459d946b06a632a44018443172a212448a9478a903118c40a8069074e1e5c64094810efa01cc3af85350b72270e4e187c905d61d0295ac1bb0e624ad41d3839507561a94a6252f98ffe1df497c866d283d53162de94b106822b9a95ac6a525694be613f92f8a98348c4a628ba0a97f1e4c19084572302125aa40c4630dca265c5eb9497132231e4651898f1836200ca5f8fed29014ad60dd87d7132e312c39885bd2962044c04f94c129962c5495a92a0a9971f5c2de94b119021df49508b23131e306c401843319521b944cb8bd7292e16f4a5884f7137e33d456794c9a236531e1ed94c587b20554a4d54c18fae263c60d94c12987332c57554c188c61b943eb899717ae525c4c88c79194616f4a58879729823fb4a4089a4a9831f5c2de94b10f2e52fe231899717ae52943729497132231e4651898f183632a440194752903528c10b8ae0a8eb30e41a9947682275204089948b28ea52f6a5a8b3ea8eb522ca3a94bb97722ae2a3ec313219951d6a3e94750fad51f61d3839519ee2b9aa3ad47528fa52e667b8b14a8fb51f4a53c43f15d551f6372947ca8eb522ca539474a96f180ca5b54af8c0652bc56b5475a9161d743cb860328ea52de67b8b18a8eb180c4cb8bd70dca525c4c88c7919461f6410b8ad70c0652bc4c78c1b18be51d2a57c43308722c141bb922b178951d6301899717ae52943729497131e2ea430c947515dd044ea4081bb0e62044c5608b3f16e25194a5794b58c062d62a59cf5910020b6c1728264a95f1a4ca598b1d074e52baa59c98f1836264461c85bd2962203c950877d0f5a1e443c98801150e10cc0ee849712661b7aa58c75f02065242a57c98f1752306c4c88c3918f21ad459f89f5147a29f43cb861908c6458ca358af3280a200462f94b1010238a435087d1295e24f2a58c98f1752306c4c88c7912861e347bd896f0fa252bea378bba822752040dd873102262ae45638bb915721a4c2de94af0c162a44558919d1c8952be2de86b514aa28544e686e50d261e5c30c87d71322263c63c8c1b1ace5244a568ab525421df4a3dd47b100152b63eb898f1836265c5eb8089133620cc4c883531872458ca35947b1b9e2eec62f88af172a0c4c0ce846ea8d71d541fd87de8227044ca3594ad0fad51ae089948103761cc4a3594ad872a52ae57594a18c062bbaa35c79729424bfca54899118f23fb44cb8bd7294a1b94a4b8c4b09ee51ac59d86990d36212441b88a9062a1844025943104d551ae4cb8bd7294a1b94a4b898f1752306c30c860328d5528697f94a1295329b4a53c60314e952864c88c791fda0d4c4cb8bd7294a1b94a4b8ca3131e2ea460d8c390c32521459d946ba8f6317ca358aeea90b1a6434d8b951776196c1fe87e082271a4c0dd87310b7a044c03487d7072a0eac573880f068219a436c43418b7a203c950919d0dc21e443c981dd129d044e0dd87310b7a520437286931322265c63c8c4b17ae359c0898343292252141a094a71646528c1d394a0a94f4a843be8d5d15f15296122878b14b5528e219937322360f6465683db053a08dc3458366a9431b943499473a8e62be24d2c99b1066264463c89a4a93f155437c53f98c162aaa1a0c5bd29220d049fc54858b7a027c1d383ab14ca4674528409f8146027c135824714b90d064c88353131e306c4cb8bd701121b94a4b86b50d261864a3d880118be1df44a189d325420d041d3839515cd0d0634989910dca265c5eb9497133620cc4c78ba90c3251ac1a09484a54316f440792a1293b1d847ab52a180ea078c950549b853a01d2a42c693290a2b9a1a0cc791fda1b94a4b8ca3187213dc8b1846f08d62eec68b83e911fe51c47488913068202bc00484eb0e3e098437d874715ca512c14e8f391766262aa48c75f0a6a19a42b553f9931e306c4cb8bd7011216f435a86e50d2618649fc947d074e0eac58a919d153935c64cd8833132230e41fe8d710fc151f6349947315d54fe653686e5132e2f5ca4b87fd28f90d4e61c8c790ea60d4c8b241138dca265c5eb9497132231e46518c4b0d261e5c7af811315c22d149fc82170efa521459141138dca265c5eb949702265242a4bc03d00761c7a089c98f1836186435a947b10021df462f899717ae02245d48693290a39e4a358112937f1b944c88c7928de3fb4651899717ae30e410c8dc70dfa2eec68b8841097623fca388e91137e2082089c98f1836265c5eb8089132231e46518c670dca044ca4b8ae6a933182c54c54979ec62b2aa4ac60b152551ee372898f1836265c5eb80890ffa) (ReplayFast.packedGroup 6 0x4ddc1818bdb15822dc456d8b0919c24e6458e4bdb83761cc49bb830323ee1d1c372940f273235d47738bdb1acd503e56688ed15654e660aa940ea6ef47dc8b5c0f10bdd3ae637181871dfd309e17381bb0e62044c08189a5184e2b045b8916b06062b6c584821907421f5c4c8898f1872320c60d8803068210cc58e8eb907f23e441ae516b96b2040c5c68eaf8c222a92613c1bb0f2e1cc408990c905ce040c4d28d751d5e2af48b583031566309c1a0c7ff0efa0d028b5cb8d0c222a427afd45d00e93abe0dd87970e62044c86482e7020626949bb8ee306061e5c8648d7508c613dc4cb898f1896306c7af87ff10061df42199473068245ac56692cf0742265c5eb94a50dca525c4c88c791946312c61c83531fda4e64718810d1b9e3abc4204341a1920d042f55473960a519690c94c6a6ef040c6ba8b8d26ee4f2673387d6a6ef1b944c8899718f22f5c65194972796263c60d8803086653049bb94732733533c97c5377886653047878b049aeb35d44e68a1514aa2b1c55e8ab50c222a445c68ee71cf24e64557899118ce1e243c58f6318720d4c221946b1c622ef26bac6e509ee35d47738e79273226444cb898f13321e243c58c791872312c5eb8c1b1292328c7af949726ee2c645678b23043238c44858d151b9e21043088eaf915e20ec0258eaea6ef200c6658443172a212448a8af9190630e463c83531fda2eeca3c83fd15ae1f8410c817906b935d65c68d7500d233c66788b189aeb1b944c88997131e31e461c8bd71836328ca4b8ca9100610cca5194c906a63fb46ba8b1914ca528457e4d759aea4be45825189971a4f2275cc64123ee1f8414e8e50934b040ca2142e783761cc408990c90d263ae40dd8731022643244d28ac128ca263c5d48c1b132230e4349821716b21a6c34c8b7113ea28f453e810323124ddc5848303207a2e3451785eb154a01d432083ab05521f743a98edb1d4a20041738e7515e54dde08190c917121df43c8879310022a1c219815b222217aa8c4c1bb0e62044c86489a516e21a4c10b8b5915822c741d3918916124cb41f48f48a31306ec3988113219226945609465163a0e9c4c78c1b18ce27d451e8a7d280a3112864c75f0a6a16e4269866f0ad526960898693134a3ae63b091f721da1a2c2f749a5820606ec39881130d26085c4d28eb9158e2af4864869b0d32295450a89cd1322265c4c78c3906a62f5c60d8089172a021c42688e312024624559903d177628bc1548074a313306c23186e509ee0f045c4877d14b6200438d845324fe0dc444050c994aa28544e68ab5209a18447738b8d152141364c88997131e30e41a98bd7183651ac0449484934b040c08989a5136a319c75cc7d7209a3b8a4d2c10303761cc40898693042e269403487d707060e541d08ae71d724624826cb8d1ccd3ae6081921917121df43d487ad100210cc24949a582061b940dd873102261a4c10b86191322265c63c8c3917ae328ca4b94a5134a118c8268eb90ffa1c6c6ae8af91fda0d4c52e857d0352021c47184532942250a75cc6e5132e2f5ca4b899118f2328c6258c391002432418192cf1ebe2b345828fed1c621a6c75c50c990021df44cb8bd7294a1b94a4b899118f2328c4c78ba90d262e34a54864123ee0aa49bb90c914ea51ce3088a50a6ef2e343498aab075651ca864cc5f119e30e41a987e126ee2a841d590c8a6ef1a6c5ca8bbb207a4be63088a96a1932c141f98bbb172a068c9bb504da4322e243be904d10012e2690c86930bda0d049168327053a3ce45c44341a4320d024d2c99717ae52943729497132231e46518c39020606ec39881130d26085c4d28b23163229947f683530d321a6c5ca8bbb1c622b3c5c68cf18c222a624d2c10303761cc40898693042e33c44d28439219126961d386e5132e2f5ca4b899118f2328c4cd883318ce20044d2877d295e4be418192cf1ec62b3297cc693171a52a432092f8a95f0284051846ea95318e48a687050be64e8c96652f9932e2f5ca5286e5292e264463c8ca3279630e41a98c4d290a2c12678c3a7133620cc4cb8c4b037633c405080a31ebe11bc88d904d8866531a678c3a7132e2f5ca5286e5292e264463c8ca31872319c0dd873102261a4c10b85d109ee311421987fd087e531c88d8af91fda0d4c8269485181a086456b4c458206044c34988010efa17b4622914d179e48b479c89511ec62622622d1a923ed17b688d85eb068347dc14e92f90e81085e3338c2b21fe48749f2914d0f661ea4407817f0356040c67881e7271617b40718044822706ec3988113042e2b0459f83410b7252c4a5a4341967e311458e94b506822cfa622c46300d2263c60d9405100526fe62286fc842f044c0dd89bf042e2cf4a459486a903485404e52b586062c1a10bd48b042e52ea7d6c0151f59085ea458217256a52e297cc63307bd4ad6034898f1836530a10bd4b70dca01a44c88997131e31e45eb8c1b1946525ca548216a54b1d7429a85b90cea15aa91dc3031609085e40186e50eba1f643cb8217295d2ee684487f8937f044c0dd8731137e2cf4a438abf17724a944c7923aa54b2c6c40785bd2962306c97c4bb988c60e9c3eb898f1836438a4dfc11303761cc44df8ab9158e2ee455c85bd29624a9455a83418c161a941a052a59572295450a89cd08c64a947228ab0a54b)) (q (ReplayFast.packedGroup 6 0x306c4a489170d8a32a42d442e7961a45d4590934f283d085e586841b0936125c57b83830866288c52741ff82ce2c34562869303fe4ddc10b830283ff1a4c5868b7b0dca2a1452289fd09ee2d0c0ff8b5d0d321a6c4e389a51d4a0f2a0ffc693161a4a84590914905ce268432e8c1b03fd2e260898b7b04721d1c56281bb16ce2dbc3cb876104fe1d7c5c491f726ee2b7c9cc8d6d20522c825c4c1bb0e622dbc5b38ac516f62e240b387470dca2a1452289fd09ee2d0c62c8b5d151619544e389a5134e26844d58bbb114a306c4a48917294a32a47d34edf83361b1262cc6a52895311688d940c971305540b387470dca2a1452289fd0d2643b45a1944b16ba1a6434d8a8b138e26944d38bbb114a52945ca4757922e311211cc2390206044c56281bb16ce2dbc39892a520fe1d5c3388c3d0ff22ee459085f315be063462c8075082a2c323abc23919ee044c0dd873116de08e483f8ac516421d5c089823903761cc408192a517122b7c1e087d9158a3b7c5b3821916422d0c5b78af7224e50a4123832f21de2304931cc830bc60d625c4d08917721fcc5e287a9053a3ce45d98b88a0ff040c8088b67168633dc349948b020635d45ae869b0d322b145428a4509ee2c8483f8b0d15ee1b941238de5015a0cdc46088c50f16244c5eb884d0b8e325448084eaa0ff523420a829d2282260c6568f3907be056c68d502997222e6a4d1c32f15ed17b67369263130508e608982390376040c39885ed13460c0c58692a9205235d44c18ff582ba4fc462383e10d620a8c00a4fa7972a16a44e986c4934708e40dd8731022617b440785bd0d4a3fd44d18fa68bdb06ec0898ac50bda2d9a814d11f195a14d490c4fa78f265154688c1dd0dc117b656f821916f6198c76f85ec923f269c7b1882d888251da2f6cb21150a29144fe8af7224e35dc45c8f628473044c5bd81bb02062d9c5b78ac50e6208e45c6944315522d742f68b0d105a4b9c59090c9246235d42f585f123ee03a41938eb9130520b63498d750bd617c48fb80e926760a6c1138f3904161e4c12d45eda192446ca6484330bda200c4dd8833105a4aa4590482da8862d745c68aa920520c046ba85eb0be247dc074829d25de260a2f6d0c90bda41fc3be8fa7164108e60898b7b03762d9c5b786e5158a1cc45a1882d0472247c5868d110dca13dc95a8789195226d4452932aa56b2d744d286e5138e2a144fe8eeb136a26cc61c903d00ca345c48192b4a657357457b52b5914a29144fe94711d220c644584d1182262dbc0dd8b67158a2dec5a187310dca20b411c8b5d134a040c48f8b0d138e19545428a4513fa13dc34986990d3635d44d18f55079614d431f92b50e76290c57b938f0efa1eb468281ab1a214ad699581b528a90f2e37283cb0f1644dca5243cb972a213448083ca934b3fb43aa89a4879722845dd8167207a0fcc34889a7134218e445288cd027651c414783ca923f101c95494c917420f6429a891f02b60a8ca228018a55351144e1507f8d2635d44d189c329922e8429a891e9387115c22c945493471e442d984f1134508e62de8239101e2c344e186a90d4e51543c9936c938716f4a5892a10efa2bdc9fa8d5c905b2d0c5628b21105a270c3abcb0d0eae3b024e1cac516f62c841a086e509ee1e5c11c8b5d0caa271c83f94c900e614d42dc89c30efa1e443c987ff28aa26cc0ad8c391a8e0f6a4e1c815138541fe32a8a85148a27f42198803136a26cc4dc88a518722524a52916300ca2eec48d8c450f123e9e0568af6988b2e542d481c50d8908e62de94b1299208e435392a8971345044c1482d96f6040c349882d0a6a16e42b586411aea18fc09d891f161a10e41f48c4d08fa26843be88cd0e820a341e5491fa23e05744c1482d8d262dec1a08b4302061b945428a4513fa247c5ae86550d321a6c6ba89c7188a0b9ca648b89105931161a089b51366229461c94a529092e265428a4513fa1df43c58b951776059c03a86911e722f3c4c149c78ea651bc4d2cb911515247e3498239161a0b9c32f865d03fe1d5e9ad89b483ff0fa421c8a85148a27f462f88010f1607fc460917286833fb45c8946a83ff31e44678fed1b9e2eec4538b9503460f2c0ff83c885cf4dbc5864239a23608e45e7914d0c6e260c29d82a528920f7c0ad8fa684734d3c14e8bb322820f7c4c18633223d044e0dd8731022643241738abf04721d1c3ae876104fe2da48fb937715b20e843eb899118722e6c6e28b1b27322c1a11cc2e703761cc408990c9047219c4a458bb929024ad211cc10303760b9c55f8b63147229e408985d10e621e5c5b489a516ae503c56c830307422c1c3eb8991131e266c61c8c83183620cc718823919020d0465488030f162c6c2218b9517360fe4687885d123e19643ab821506123b441ae89c720fd08e60dd82e7157e503c56c83a10fae263c60d8113134a0c0c58381030e6243243498c4517121df44008433047251ce8fb922c988b06ec1738abf281e2b641d087d7133620cc4c78c1b132230e46338113134a0c0c5838b5716d228e453c89f10e62432458d8c451736343c22086bb0cb22a0ca42540f85ce06ec08989a502062e345194eb985364bba6bac53d28b50b9e08982e7184f19c43ae8bdb820617aa173c1bb0e62044c864879705ce309c3a387610f661ed413f91f71d72) (q (ReplayFast.packedGroup 6 0x75c395876102be040c11c43cb8cb21d4c3ee41d783fe51ca09ec03516f606ec5b38b6f0dca044c3958b3304be1e5c5a184bf251a075c56f813d1a2a1d547cf413d93fa29145428601161a0cc41f784bf0dca18641e589a71342353448388b1183623346968beb0b92171c109881d104e208441c8917127a229c42085ab1f6a04f430486a1009213a428443cb961a0cc41f784bf0dca1f84320865d07961bf44a9895b110230a42ed835a87972a146e389fd1a2e227c19883ef0dca291434982131d2222c44688f4b1f69075e01a8b4302261cac59986930c022d749a2803502261cac5998b43251a18045ae869307963404081934f03ad0f2e01a928d16f61a4c089872b00de0f2c8b486390c6e26368b3852d9b3a17fa1e5c10302261cac0dd8b6716862dbc37286930796269c4d088a5183608b40378b0d16662dbc3048aa915ee271c954944d173d0f2e116832500de0aa41a18b0d0e562ccc5a184bf150a27f412f83cb229a14b4590898d2292458c4c187531b9e07bc79c88890efa08746528db4a51b00d45a181130e562ccc349860116ba4a349a2c7b30f6a520a946d44b02261cac14e928c83ff1d840ff53318d321a6c81e94a11a2e50fc400427d853a4504110898283af09f403a81d72662260a1e5c6411a8e31341e58b20a687076c982532ba88608e2988c40f277140c63aa90308aeb1f5c5d2857517063c5c99c9257a0c62c4a298c72b0fae2e945ec857528a24f6490e85311b3a2e0c11185ff024238d23dbc2e50afa522201ac03504fe1d843da87b30d2606ec089872b0f6e47dc876863703023da680f85f28f6f1a4c7b48ba4806b00d408186930f6e480e8fb90ed0c6e14d4a344f3b9a2a345a4c4d4451312005a680c01f24ad1ede089872b006a2e94081869304fa4d3c03a93310d264d3c8a6810304fa01d439587b703af3ceca22938b03ae48724c4c793271503ce4078cb4806b03cc34981bb02261cac01a8b2d23561cac596815f13110f2e1d8880f196a4a941b492fd01e900d6079869302261cac01a815f079634024e3c53d096634fc6fc43cb806a040c2f5869301e600d40af82a902261cac32083cb129a26444cb898f18722f5c60d87e10fba1d4c70286990d36271c6d083f315b629644e88a192825271e4ec89c69c0b2c146d08ad6938f2b345108a6104f22c224a6c7d71be624b63068e048797057c081872b04732e3451d415f80e6199c615914d27364c4201ac1130e5600d45d24159845a351c1108091138d00d608980350e564a5201ac3cb01e6044c01a806f0d26057c31c93e502b224b49a2415f8d26453435a832500de1e5c30c8239101e057c79c94450f561e4c36f81dd002d057e047815f0c7108e612f8429044208e44a6519995a243563038ad28443088414d82d2806b1a4c8a686b5064a1e5c30c822d0a5a263401a8f391e771ea43d586d88a5b08b4192806f00e60ec4407923123324a949f583690a5a03d24c6c63927ca056400a892da406239614b873c806b097c01f898d129a265401a892d11ca010c86a94ac8797040c07981130e56190479d929507961904192872b26861f8440783e3254a2f6297ec1dd0daa480c96952a5876e079424d4f3b820603cc34981130e5608b495289a118364e945ec8f3b173e1df479c92a9256b14f450152a9a676038471a52a582261cac0799295045a0c9403786931a8e4a94169853d052e5114521863f1bf200643d581ab0dc14a9611683250d26351c169829b052e271c97e863f0a76367400a81090bfd4a865848c4d1639466640781dd1969271e49a808f012600fc0218c4d05020ec453d40f38d26044c39580f30ec2514a079c6930376044c39580f3165a46644e391ab8c1a2d5a4e3d47300e640a4333939b179e4f944e3894aa33306ec079811318771cac5c4cb2d1313181c59e49518a6a447a10bc53503d3063c03a40f382261cac10b80f303d22cbc3068b5883d31a4ca3981ff053a01cc0f482211e724efca168b8883d31a4ca3981ff064a0a74039902903d205749f891410c7e1024166853b102a16fc92e917501c609749ef42799c62504a079c5d10d2640a430c86b50cce30ac9f28bcf245a05540ad82a903fe271c4a6803511ca2544496898901e626341ce8c3b233103ce33381ff064a0a74081827d101e1024a1682790936079407985eea3331b945cd839d1a1e1d4c3eb8937132e35c45eb947e842f044c39582171749464e21983e0a2eb4fc48c98014a0ff3e9c29a8742a05314f4a22944907a53e9e8d5807485cf3ce49df877d2331085e089872b284e040c34981130e56085c173944a8f6f25a4303899485cf09f435a869304be1e5c30c829d064a2ecc17387b7179e08e41108f3904162e263be8a23847a2e0c60b49c7a892005a3dbc29d176619043db42e7a4320b9c13947b7a52a1edc58a8ad3286a343a3dbc2e707c61f841e5c9a718ce513a173c2d3228208843038968842f040c10b827d8b76524210bc21704ee09f488e41ff881e0c940ff423992a200d4472892d131226344ca839d2959085e88d944b03ff0a7411682d2822708e43ae811317122c345bd81bb04721e8c3db87b30e8e2b145b38b6f150a27f439884f70f2e1d8413f875f02ce07fc8ba8b2105ce2d74181821703820f2c9bb8b4287971b945458655138e26944d089ab1776) (ReplayFast.packedGroup 6 0xf5e089872b02b200d41eb8b4316661804a458b5c925b2c347608cf716411e8e5e2862f236917b63d4873c8b57056401a86930eba044c2d5914d0c7218dc29a853b197a1ea49d1898928aa260c0a988e500e916ae3958b330d260f5c298cb430cd64d420acc03502b2044a271c3e5073a11a20acc75d02061cac0ac43d78eba040c33886390c6e1fe48a687f10be614d43d4868b2746105498242e7960a0cc456b41d78dfa154c3ac4159a91640445d2413d82ea02a201ac4e307ae2c342988b5d02261cac599803516f62dbc0dd8b670dca352c5428a4513fa04f42e8861902b23bac4da89b31a9a229461c88cf03ae359c6969031207a373c41488a70b562b7c2f9870501e24e344e3853500ea09fc4c1829b05cd16ae43883312596508445880bf0292173c040800b051d075e63c8c391a5a075a0accb0d0c8247dc33786731c661d841928b2102063bac4da89b3114a30e44e39357045a35cc0ac43d7827a138c5b781bb16ce1b942f689b5114a35346b38a0307ae3fd44c187a30b550f5e08981bb027a138c5bd85ed136630e45b78b670dca26d44528d4d1ace280c49683d70f221e4ca2a81bd00650f5e08981bb027a138c5bd85ed136630e45b78b670dca26d44528d4d1ace280c49685310e562ccc622898302ba2f3c8859139188e4ca429a85bf13860c7c1eb8b21262a2b7c3a38b9a925b19048fb87e10ec20c941f1827c8bdb138c09e803502261cac0dd87ff10061df421985ab02ba42044a645ab9cda17b44c1876104fe14f48fb90848a63138c01a8b6f03762d9c372813d17b62c3477589b51a9a14c2271c13d0376044c39584e3165a261c8d544e3827a044c39585ab09c624b44da89b31a9a30e43068c5916be2d643728d670f6a3f747024c598376261a496c92d09c600d42d581130e561834787937a925b138c01a85ab027a199c49649878cce4f6480f9442925b184c3528de1284a33d2271c5ab17b6138c4c389b518ce24b43eb47a39b561e8c0ad8988988b0a945ef8e150e7a14ec037874728e62fa4358820d14ee4b8a501c53d138e0554339863c930f2f6c2d5813d006a1ffc401877d086639b43068ff5130e14f43a28a030546508ca3944e3827a138c089494da3ee25325edc13d0376044c3958667129b17ac081901f210a09fa1ebc1ff07ad16ae09e803502261cac2d58bdb188a39244da8c67129931163958b2f0dca199c62289b51a9a359c2f54c458e5639225edc72b15fe2cbc37287b5136a293c57447b59a9a359c99545ab82261cac59a8b2f027a00d42718ad10f6a2cac2d58991131e30e41a98c1b1a2a38c44f08a691a2e28a465487ff10061e2c424845115d11ed63958b2f0dca37cc3eb8575932231e4298cd67288514a61fc857489c707fc8fb83d70ebe2f6a1ebd1f729923e9c03a83d728ba3114081413d806a06ec089872b0c3204f44fe8a45150a2dbc5b38b3316f62d0c3728d4b09c62b7c29489b30ffe200c3be8e2116862ccc9a88b43166610cc3048aa91fea1a9489385ed0f6a4672294c4bf0dca31e461c8beb28de34546e382131a2e21046848e910a52244c19a882109ce12aa271cb7b0dca2d0c2718b0d0e562ccc304860115522d7457b8a4f066e26cc4898c390ba638cc6a38b2103ca03ca271c1ff0e562ccc3008c5916b904f601a81bb02261cac09e942709c62e24a1392950dca14c46a58607145a29b44f28b0115a6329463887d6994b0cc41f78991131e30e464188cf06a6306c6d0903110063fbc75288a102f205bc1ad8c3b84263ed2298c9e1145229a457f8b2715a214c42d5cdf30fad14c64c8898f18720d4c60d90311b8e5332271c72b17121cac94a872b174a1b94395825f0f2e186435a85ab09c6513c4c88997131e266c63c8c3906a62f5c60d8833011232a440185311946525c3038a6d04e62b4c58a8d1507f20e742bacd0f088624dc043817524d514c65938ad1086629a451489e118723454a3a9465162504f60dd81130e5630ec09e9426847316ac4ad413d82261cac09e8ba483af40c4a50413d847204f401a81bb02261cac2d584e303ae15d4401843312b6181c5808ec11629075e372806f0ec20c9411681d7136a22946338bd90c0e1a944e38aeb25524ce411084191629075e401843303ae4e94760906283af0c940eb42398dca04f401a81bb02261cac57f8531047216ac2718ca50aeb26d463386a50ae932967608803162610cc4adc3290762203c91884928b5716eca584531a1422c9a11cc07309c60c943b0806f15fe08e44da88a518ce2f644e386a5045a3c5c9549339044210645894239864a3b044018b130866075e1d88419101e124a09ec1130e5604f43528ba4827b044c0ff80350a62263c60d87ff10061df421994c900e24a9a01ac03516f61a4c089813d03ae2b7c11c8b0d066216ac8fb90ed229a18dc09d85350a7601d40a7815328aa260c3c9831f054250744c484330e8e49ba2d5cb0d15be2dbc34982a90ec2057c5ae85ab0d6e268446683ef15ee11246828f7f284116ae34c8adf161a0cc45428a4513fa1a4c9ab86410cb218e4a50933102764b544d9423995be2dec5428a4513fa1a4ca398761064a040c814827d15ee0f8c204832f1642449c5c08f6311720d5c06585f083af04f434981130e5606ec0eb91f7229a18dc9ba85351ebd075e0898693027a))))) (q (q (q (ReplayFast.packedGroup 6 0x14a24e1c66725ae3bfc2f580f10a2641223d6c66726f2510a23ec6a5006606ec980847d0f5a1ede5b68b6316e22b6c9428b1c8f5b11f401981bb26021eb44f88a7914722da458d8ad9246e0e746338f63087e2bc23d6c7b5037600cc39687ad0d6a204c980872f04be186436c850f1e822e0c07c87d7131e306c5d4935f1a022c8c5708db715f11eb63209301278a1b9435a86191322265c4c78c3917ae306ca4b87ad16ee2a243bf8c99192620043db87fe8f5b13e43f08b1f07f22b7223ec033102606ec980872d0e5e11f45b68b6316e22c743d686411a622f3c50186391386055488d92b68f5b2e4c1c88af288fb00cc40981bb0e5a1eb46378b6516d22c6c583877f08fa19046984c6f80661ed43d6881303764c043968d310cda35cc3058c6e9a631b7436c850f1e82441c31c4d018dca265c5eb9497132231e465184f9150252b458f4c6fa69e06ec019872d1026270c37293010e5e34043eb838318de26cc6988d469ae7142c21592bc9a8f2a5c54c93f7154d31be3eb8383269e190463c8c391ace31bc698c22d1aea4aa488b801b275a3ce48c2935c9a034d3c32081bb00661cb440989c30e5e26444c78c791872306c6b38c6f076a08b46ba92a906c2445c6a38d7f1e7131be54b8a99189a2aaa3d6c033102606ec980872d0e5e1eb459e8a03138644741da948e8f5b06ec01993010e5e1cb440987ac984f055407a47ad8f5a1f5c1c189c3223a280e1168223269e515c5e79400938719a42db86d88f6b2d0427c8b448f5b1b944c88c791ace00d66ba8035179e1b7431c922d27ca50040d5840f045a291c9728cac806b19b4334934f223608b414e9141256d00ce0198c270f6900ce01a8b7d00661cac59b87ad12e318345b04043816e0372019c03500662df44e18b1100861a945b0830312e21c124e1c1bb0e6200d4564803316d62dcc3728b7d00861eb43da8c6f15c60e8447690c90fae1d1c90c899702062f5c50186af0d62270a637cb61280e4ba23dac033006a4e0a3d6c6a50065010e0dd803515922dfc0198b6b16e61b945be8b250f6a4b7c1d389a7132231e46418d6700862d8494c8611155a2e3457183f904320d7406587a39a62343a021d443270500ce0218cf70065010e01a8b7d0f462d84021872b0d29010e01a87a316c2010c3d68b1100662df4181897192e2261e89792e892e300d418191f716c22df43088aad171a03bc1d987bda3c2040a3d1c043006a00cc5be880f0cce437459b8613284a2ab2021c03516fa2d1c97d8043006a2d1c01981bb16fa1ef43d14951968e23ce3058aac8f47203c87f8730808700d45a387ad16222dfc0dd8b6b16e61b945be804315c60fbc19887a311e5010e01a8b4716fa010c97d47a79d2249ec40d40438f5a00cc4078669269e48c419387a70e564a9402980428f4f00cc01a8b4703762df439885bd0f4d1eb601a80330f5a2f3c637914d243225c4499c75f12a11eb601a80330f5a2d1c8fb84090ec20a74814893307bd1eb601a803316fa1eb4204934f25f523ce56487bd8e5635a23d6c03516fa261c97d47a78c16366a019c03503762dac5b986e500661eb43d388f316220f8c5be87bd15c64ebc1988ed30fae3e945648991019631e46b385f30e56329662c8b368f7b00cc01a88f30f79311625d85d912260cfc19e881a91e72df4338866b138d1e9e3d68033006a48543b98417082a1e9c5e28bcf12a225c23d6c0331bee1eb43fa87b30ff11eb601a8b7d0ce2271a382cf0316c1057e14c8227246500ce01a8b2503762dac5be8b7316fe1ed44d3815f07c600cc97a8d0108521f843ef86410e8e453431b8103295217cc382877d0e7203bc1af8971155a082c1d4823d182d00ce1f187ad28e61d84814803311e62dfa499c63302ba4eb44b847ad96fe0f8c5a387ad12661d1c16887e728964c9a499d14d00672f3c4b8803313111eb64998b7e82bf1ed44d388eb11a200d45bf8b2503762dac5be8a05151a31146528b1107d245243a387530eaa34042e886390276057c5b0903d1a2e21045dd889f10be22ac3d68ae3275e3b4c1988fa524d23e4c7da47ad8c6e14d431c914d020652a43d687390be61c1434592ef12e1057e081815f2405340601a8b1116e62df45a38d011ad3181c59b4d01964a1cac56492df131e2ea46f28afa994b00d43da89a7188a31be5e7914d12e20a9465683df036a055413f8988988b2dfc5928b7d0c8231346228b108f6b06ec01a8b6b16e61b945be8c6725be1f5c39593af166e1ed462cc607168d31164c38b61188a1d84a398e3c988b261c8148c451312270c4b8853b18dd31160ad89c721da2f6e14e83de938f38f45b049c39312496c4b882a32281261e336934f04fe261c14e87910f26496c0ad83de930f0a748148f39228225c24a6c2c3178124b61908793230108e614a83d880874d3c194866d04fe088411c80f30226445497e80428f4708641d08355117622d45e591a7110116ae00c8d688a6309fc3c98e7287af486422b849682b331e46418ef71225044e1d8822d050100d601a81130e561d7408185ab02b22ccc1eb87a3161a14c449689b511721ef456f8331129a2d0c61e87f90be60f8c0658b8106ad1ef63ae8103177244043de9492929b1a949a8492d8f4624b2298c6710a611e8e3ae81030f462534a4987bd0fe125363ae87a3242d) (ReplayFast.packedGroup 6 0x2a8c1d187d71322265c4c78c39190636fc5eb8c1b1fca20040d48af1065e455467489430f6e15cc59e87470cce30ac08190128f6f1dfc40081a907460cbc71d91551ac2250c10f857311121d3c6e746b995b228e453c86b50c320edc0f2804f027204dc57893610196041c19787d71f4a263c1f18c1b175220048aa8f7b0866250c248856d063a1772138c6a51a8e2cf435c89b51186319c138948e8d732d8c5b2877f100210cc35c8d5107621a942038a0307b64fc461383688d7320040d48433076228e453c86b50c320794027813715e235440839155080e0f6c4a186b90ada1772289c47d006606ec980872d0e5e144c5b68b710e92279c35287b715b6372c6cfcd9f0fad372e5b88991131e30e460d87dd1b8a1ffc401864116121df48a68433140d1ede3528b7116da0ec46a38b3f0c162a940f287b71b0e1ffc6dbc641136e1b6c6df8a138b361e6a4f3cb7116da1d244f387d70706284c56d8d9f87162bca509c69316e22db46a38b3f0c162a940f2804f026e2bcc08387b7142626cc4db8c391b7e1f743cd86411aff166c36d4a13947a29f435a861922aa20045cf843303522c244a184070ada2e8435c8a868f6f013c0f28137020e1df496b81e5009e04e409b80e101d6284c9eb82230f6e459c6238639150e46149a749e796e22db43a489f5147a29f435a86191322265c4c78c391b7e306c5d487dd0fbe15cc6bf87870ffa279c4a18adb034e34c45794d7f82f61e743cd8801056a41b42a68ee093cf0ec45b88b6d0e92264461c87df07c61f7432089971b7e15cc3498a3d14fa1ad430c878727ca250c9ec8639032a14d454389e7167e1ae4691c60b15491ae618e81e5009e04e424884572609144e23e803303764c04396872f0d72144c6bf87d70d4a348c555860b07462d146a38ae09a471a945bb877f0dca348a6bfcb771ae71dfc6e54575a21248b2289c0330d7211f40dd93010e5a1cbc3498d730cce15d43eb8d4715c20e8c55581e50db6144ca214d479a8e279a6b9c69300661ae45bb877f0dca11f40dd93010e5a1cbc3da8d7f0fae182c5558d2395f20e2c5708d23136a26dc6a688a51b7e359c64c8c9309ca08f46b94d9b84aa49926bfc0330d722ddc23e81bb26021cbc4cb898f17ae306c5d48c99192613942be8d7f15c22a2452486b50c323d0407c8af91a620934a444d7f8d262ddc3bf8d229ae70ec40f2804f02721464075859b0b6e1e7c03a83010225348e1d88af9173e2c3c5018cb08d7311f401981bb26021cb439784f90d7215d43eb86a51a4526764ce82809a8f134ca214d238cce18dc29a89e71a032b74523c38b15e9279e3338d9f2886280c9ea45758dca15d235cc4f90dca11f401981bb26021cb439787b50d7234043eb860b07062a9c0f2804f027204dc57a80f9020e0e2c56e89e71a461ffc4a989b51ace291a4f3c0eb0d4a041c07c877d14264f5c4f3822311861edc4da900a9a031b944c8898f18f2306c6b387ff100610cc3be8d752016281e7368ff528011ae601987b509f21b9423e81bb26021cb439786b90fae182c1c18aa703ca013c675813915ea03e4083838b15ba340469189531ace281c4da8a479186229452d871b06d613946ba88b10a324f5c4f385d50b62088c711916e940f2bd43498a4115021ad430c8801140e10cc0d4844f080e12444a18323063a15b49a79457148d348e60d8bef10020db452d4d0189f21ed43058aa70fae0e0c02781e502722bd41c58add01d61a4c675810701f229044fc8a810dca18643be87890f1651840d18a1327ae279c0f7822311821edc61c88cf06a62c2c8188dfd066e0fcc6918912942735d429e8d7314261d1235cc0330f6a13e45208a810dca1ad423e81bb26021cb439786191322265c4c78c7917ae306c5d48d67011234043c487fd0d722b744a181a715ea34c61c58d209a03263c60d947a8d7313e43be87890ffa290454086b50c3235d44a18195034e1ae44f38bcf954e0e5c57a49e7876207940278ceb02722bd408293d704461edc58592cd231a311c11e93e88f6f2f7c29d94108d73069c35c860b154d1ae61d881e5009e33ac09c8af527ae3ad41bf8223161608f4906447d806606ec980847d0f6e1ae45b28b6316361dfc4f392391901279e3bf8b5716d228e453c89f113ce4ce457849e79322265c4c78c391b7e306c8ae8801088240fca4246b993ce2db45b88b1d16b21ae45e787491322263c61c8c1b28d61f743ff90cb1006196432d878708863b6a35ccb5916e227d451e8a7d0d722f3e99c8af28d731d244c88997187236fca3587dd0d7219643cd87872909279e4f38b7716461dfc5e78ae11dd2263c60d880118df10fc57c4bcf93ce2c8c5e7933915f12f3e4f38b5f0dca264463c8d672311279e27c8a8113f2290458f8b5b179e2b741ce87d71322265c4c78c67209a30e41a98bd718363d8c654946b1c6202244f34bcf89f22f3c99c8af4979f13e4372899118f218446b38b8d154d1ede23e803303761edc98045298a5252f23dbd4bd0a522d5c3d6c603167914a63da92ff09f2180c5ad447d8066204c0dd93010e5a1cbc23e87ad0d26270c3db852916ca2c6c56c877f073a3202294c5d10d6a097c30c86e50a522c8c57085751dd114a627c8a8113f2290458f8add073a1f5c64089911336319c3c4878b18720d4c4198f6328d6)) (q (ReplayFast.packedGroup 6 0x2dd45b7877f03761cb4397804f006a19ac622874717461dac6b98b0d1b6a372e4da89b71a9a22946df8dca9ae7055491686a70d52515462ec2a307bd311601a866b0ff1288e5f380350c32288c62283e31ae639243a38ba3178606342f78c5c9c9300cc724881714461fc401a4e499ae631141f18be7006a1864739874717462f0c7248c5d9ca23172739c1bb00661cb46b98c4507c6288c5f380350c32040c41a9215288639cc62eca7d147a2c7456d8b3f265a2c241ce83310fae3e944c8898f01b2320c4678c1b1b6a200c62f8c5c9ce74f144cb8bd71b5332642728f7c9ae731145118be7006a06ec019872d16da2c7c56e86e5073a1f5c4c8898f18ce31e460d8d671ae6205c3f88ba3031a17cc7024d739ae61fac5d18bc303c22c2c36e869327f935ce58f8835242a35cc5854c45944600d40198c45102e1fd2622ca2317ce00d40198da9240a07843fc8747188a394458e8adb265a2c241ce83e506621f5c7d289910196233c78881929ca306ec019872d0e5e013c5f38e21278939260768efe9c431dfc4c8899718f236fc5eb8dcb8f36166c645c6e50efe359c6454da98c322a045208b1f15ba0e743eb8991131e320c4678c1b240a059c6228b0b08720f941988db527fa317c1e48c5d0d2604ec6158b40988b01bc5dbc6a52459288e5f38035037600cc396872f0ce22f1433b866b188a372c20a82c914460e0c3eb898f18362edc6d44a239c0a013c140823d144626d44528c6719261f5c58e839d15b5288e5db8a23163a36d45844bb7976e38165ad8df78c062d026e5c033006a19ac40b8677108936a66fd8d9f960a180c5804bb78efa412c3bf8f6d23ae2c241ce828d07ca0cc45db4d7388720f94198942e988b00cc01a866b102e2f1433b82cd10892f1e019803503761cb43978c45037600cc396872f006a11f45e3881697cf00d413881bb00661cbc1d88be7083a0d825f3cd730762088c673841d0ff21da45d1876b17ce03949c6853d21752f9e0aa8be71f4d35ce1d8841d27722f12622c3b1083a013c62287f91746351e07581df0271311623e841d178a1fa4116832302264fac110825c978f280c4e1c66b1746040c4e187f894070ed407581e11c0d270e335910121121fac41ac5b7292509c601a81bb00661cb43978271102e11f68e0910084e319ac352863904e24b5ca21850b06d732347a042718cd64f6421586a50cd618e49ec8d750a6a42245dc876b17461a2c0a9836704464cea0fac22d00e900d613881bb006600d40fa836b264a09c40dd803316d62de45bf8b730dca00d45b0872d03ea0dac5718749140a2a3427b899118f236a462d821b08f914a6152820b047a1c7457d93130efa0de42198e0888fb30e43ef834721d50dae5b093010c062d1c13cc51325d107d6138803316f206ec5b58b7f0e924c0459281f515c63ba44c88c39173507d6138803516c200cc0dd930125d209c401a8b61037600cc980872f076a180c2948b46806b09c423e9325006606ec396930104e211f44e1872f006a2ab43058b470d4a351a01ac03303761cb4980827108fa270c3eb872f25ae2d1c94c803512be0e0c57d8b7916d62dfc3a48b730dca293450284f704f2269c6a68da918b6175425d88b103ea0dac19d871d192a207441a427983ca1f7413c8641045a1b6c2db928693872c9499c8afa88fb06ec1388b6b16e61b944c88c7916fe00cc5bc8c5b1b521ad43a48a05151a186401a8ae3043611f23dec4331ca111f661c87df0fba10041a38551216a24da01ac1bb00661cb4352827116fe2dac5b98b7918f2316c3728da90e9229345028a8d0e5e0d0c01a84631a8e2d1ca378c390fbe1f7415c865f21c2311468b4279978e1f7a01ac1bb00661cb4352827116d62dcc3728c791ace2dfc5bc8c390e921cbc59288132292270c01a8b1084e309c40dd827916ae11f401993010e5e1ef456c8a03140f4d843eb4a0396d22d945b1877f147229e44f8846304be26444cb898f187236fc60d8fe51c621ffc865869b140645545784a03810e39ac45794668f7b09c40dd827916ae11f401993010c0628cc2898b3c8a5344bc0778b8d0f7a47da13cc03304e211f40dd93010e5a14a413c8a03037600cc397872d260211f413888110a5209e45038d9f15c235cc3eb838b15f135ce0dd80330e5e1cb4980847d04e220442948279140e367c6b98b709b3f0edc27c874915b6367c4c8898f1b9630e460d86af0d621f7c4018a8707c610cc9d94a0789ee281c5248a8916e22d7c5708af90dca1dfc34c869b07160cbc60b87d7049a26444cb884d17ae240464c927f1225281e27c8b5915b62bcc34c869b07161f5c5c98991131e196432d8c39183634548aa8eda84f32d6c56e8b6d16ee09e45038a470fad281e5b686e516ee29044fc8a811322263c63c8c3906a6306c6b38d151c621ffc4018ca91d4a1df46ba8433140e2c2a13cca4113f22a0434c869b15ea0e2c3eb8991132e263c61c835317ae306c68a82789bc3180c2898b408a5314a44f38a039406309e7578b58940713e49e549e796b6184455345298a2614a23dbc4f916b5144e5c6912f25024b02138c47d006606ec980872d0e5e144c5b18b650efe09c43ff8c81136a230c63393610d4a351c97b86b9a91e2cf2138c6a516d22d8c5b2877f147229e44f886b504be18641388ad90d72) (ReplayFast.packedGroup 6 0x60c03a482588d211ac16b8197104930ae2a8949e984f2b643728ada97cf531458a44c58dd613125e3c55b0c712ede8b48638975f08bc7904a2387ca3e9250bc53b143d281e87e933914f510b65e082c30859272e0d781b9026d270e1d8822306d1260e1d892ec90ef10649dc48358a6a4aaa2cfc3230921152e2b486368a2b45cc5b7447d94620fbc8e3415f881e057a1bac3a1142d09c638f83751101099e0f186de83770edc24c410980de517201ac0eb261d00ce0828040802704240098b6116fa00d40198ba30cee180c5a38e4d25d100ce0dd8013006a00cc08189cb0212004c38241bb8212004c0dd803316fa00d440b8b2516d62dcc372847d15c63ba44c88c791ace4bec8088b46802706ec0848b6b16e61b945be80350cd6004c511880d19562ab457183a30fae264463c8d67288609f2009c109164a06ec5b58b730dca00cc5be8a4d151a00d439682670e8e2e8c0b3827115c63ba44c88c791ace510c5a38983066a004a13ec60b168d099e592866b0206510c41a8b4717722b8c9d78267155a145406b8b1107ca3a4a133cb79164a2dcc3358103106a2ee45718ee9133620cc4c78ba91322320c63c93af28862d1c35a8b6b149a2814546810d0a2a2c4419883e51e6647f474980d113061d2c5dd887715f6099c695819903a1042608481bb00661cbc396803516ce09f45198109037600cc01a8b6716c62d943bf8bc70a96167c4da8c67140d167e3b587ff0d2652346a8454b837600cc397872d006a04245b3827d16ae152c08186030bd62cf22a5c6710f5909f65b18b650efe09f456c859f15460e8c3eb898f1836152c58d880d13862ebc6a849c3901a19ac081883524bd152e3358b6316ca1dfc2a5459f96ca2d8c13e8ad90cd61dfc5118b1b1dd2263c60d854b9b6a2c1c28a876b176d14563358103106a485a13ec9c300de280c9bb86b8821304245b7803316ea09f45548be7006a06ec396854b16ba167c3a38ba30cee18145a1877f0bd617bc28a8fb11b9630fc31c49838dca260a5d7cba30cee209e5e187f48b3f152c01a80330206167c41389cb8ce217cc95c92c50a6a4e324c1cbe9175e1be2413c27d02122aa42a5937d16b9167e2a5803302122dd45b78be7006a06ec397825f102e2c846b983e31b2a209a2a5c10916de00cc5ba8be7006a06ec397825f0a962e8c3b58adf0d4a523467c8b0d16420f94413454b806a19ac0848b6f00662dd45f381bb0e5e097c3968103106a1fe422e83e3242a209c590410982122f9c13e8c27154a182c59f8eff1f621a946154109837600cc39684f7006a2f9c13e81090e8e2e8c0b389cb1306152c9d487d68a971dfc4c889970a9631e46df8bd719462fa48b290730f363ee464c821b0b3e019424f890309d5260e4c1803304fa279a4c1c03303761cb401a8be704fa04243a38ba302ce272c27b86b51916152c3eb8ee907462a643528cf88a971dfc4c8899718f236fc5eb8ca317d24594839879b1932086c2a5898299171b9455383a30fae264463c8d6728863fca4e5cadd152631143058ad32886117428a8acf1c420ea43eb49838ae2340a317c36b153a180c550436b8c22182c59d4109806a09f40848aa506d6040c2f585118c162cfa1b5c66b184d0426084803500660dac96285351b1d0dae0dd80330e5a00d4084827d2122040c6ba88350d4a4f9c31c92470db6143c1b5427ba28e170c2c5873a821300cc31780350cea260c61281bb00661cbc5e2832304421cb40818d750cd619dc13e8be72676279c4e58da91916144413d85ff257a4fac084853b0bb936a63eb93a9188b3fa456b49cb853a4502317c6af0c5e502a4c1c033006a19c43358817130638143bf827d25c2263c96d8c1b1bf5260e33a92150fe51fae179820904b909f60dd80330e5e1cb401a87eb14460edc02789cb037600cc3968c4516de1cbc01a87eb14460edc0278be7020639446ba8b750efe0edc02786710cea2f146128323044209f44c18b0d020a04d447e8c470b86146457b84e5173e31d464c4c45837600cc397872d006a1fac6228a23076e013c6d489cb8ed22e8c33b89ca9b53288c5ac83b7009e36a4728c7f9081a309421085350c7a4e348b381349b5319c495f4c45837600cc39680350fd636a40dd80330e5e1cb401a87eb14460edc0278c451ca21da45d189cb83be04e409b80ed0302311c2e1863d0c7210ac4e54e51988a1fe401a4c45837600cc39780350fd619c433a8bc50cee1dac1918221020631140dd80330e5e1cb401a87eb1446013c5f38d7519161f5c638860315ae39261c58f52991726444cb8c7917ae326464584e5228e170c2c4863f257a05740494c45837600cc397872d006a1fac6228da9984a019c33a8535020615ac2d6940a988b288c5ad83b7009e31143fc8ba303be04e40768df6988b19c46fb4a23901a07947bb47eb97ce00d40dd80330e5e097c3968a2316de2dd45908c4507c61fac40b882717863652413c77f0dca2b7c52289fd161a10e41988db5136a26cc45c88a51162233c6498c99094e4c641e380bf03f20b7c4138891114e093c7cd8d769b2b485433a87f08fd71dfc3358da90e8e1fac5d18bc303c22c34371859b1b2a2bda6d4c66b0efe040c41a9215161a36d44da88a51b5131160198a23164200d462288171ae62e8c33b87f49ae71fcc01a4c458066))) (q (q (ReplayFast.packedGroup 6 0x1d2137c3b7009e0d8c1378289090a381a137c3b71c0e0edc1b2826f04460d8c4c1804f03ca122409a804f04ba026417d87350bfa480a83ac3a3066a41d2a08c58b0b2e1b82a07c5c516a950361b1911d01e20b3c03a49fb87f210fc6878f63135a22e4461883306aa27ec85b540991863d8aa00cb0d00da2b7a8e4d08d0e2208cc11591c90ab601d29fbc1230bfd4fd60cd819906f5472e9cd8b42983b4ce460e91caa7e3307499c438f871e2aa2513c761144e1f129f5c2330e194fa60a48fb4a7cf31a457553e18c0e2c4a7ebc607166905a60cb81691fad4f7e55a83ab1531431e3a790c6a7ab0c3c1218fd708dd4f464f28a6d1602479457541bb83b206ea9e3c7250b7d3ade75b80daa78b48245ac53c1829207cc1e64f89a0723e2488453ad8f064eb212bc20904ad4efe7fd820504b94ede0a483cca76b08c49d9c3b506c14eb61268a5aa74708340658f4ca7372ccc25f8b66a7334e3c301939795de4ce458c538f962a4e1e99c8aeaa7072f841178074970b0e445c247038ec63d9c3818710a6fb124c24c921924620b440c4842ea6f30fec53c52d5a5aa2c129bac497025a124a9b7c04f05094b1694092c4a6db2b1c3a48ac2a6bb0ef424851f1a01647c29adcb69192e2dc29a2cb8117062b7a912c729244946969d491a515254cc609585189c870edc721532b84561c42611cc230fad4ca615f8490a64f4a34a3953158c1a25a2986d3e107994c0e3e983c8a5fb0c94116828aa5f74b34570422984521c3297bcc4100ea1fe4166870ca5eb03bc1b452ef876a47ba4dec495137a1262972cb6915c223b456352d79cf23e9296acaef1bc62c6226fc4df16094b36587931716450c6e204831b092137560ec8dd4a58b2da497893c6a57f48641ec52af839611aa955d2d1081e0b041ef52a9802a006401f4de99bd2283a953cb0b1cea2bd2951c8c31a4136266c487fea52b35ec1ef4c6f98de2c8a947c7e10e924bc2946c29d0ec21cf2943c29907bd437662e90dc8a6f026404b85370c6d4a0656c832f15e149ee21f8d4ea4f3135490a526f8efa31f2936d237155549ae1978e80a4d3200c66787dea4cb0a8c704525f859e08ea928cb0716122c4458584f9161d491e14e908d0e851c3e387870b0aba01d275fc32f1d7d48de5528aa709f22a8a8b9d173163948d64e9846a8e1f1c3c167870aa4672bec8ba8af2a45b0f4c0ad93f11b56023a1e9c095012e0f4a8c1cb790e922daa5decadb15c62b848c18ad894f327c451c8a79177935861c48d60a4132c1458c8aef1bca2af26a9c53d28461e4c6a952078f9a1f0c178832aa407147c28e855f0b85328e6518b0aa3d70dec75a930ca3c3175c1ab51dd870a0e345574d21870a34826a7cd4f10013e767ce87e0a3ab102c84651d386762082499c2a523a64a8c3c8801702b60f7c499911aa3a71e4c15192a28f6b1ed459f4835906a01d28e3c76f1c154706115920ca37f01bc1198be0a367446c88e8363046603ac03a4fa78eca3e9a1eac76307aa040e38881030e1946ae1fa8e6aa32b10ec183846ea28320dc68b804b042a09b27a9c32f070a45047a943d38a7a0f4a8c4c4e50a2d461640187ff08661df47364f53865e10fc1c28f52a303126c1778494a2eb4edc57c47b58f6a2d1a8b9d3b516353a0e19b8e8285db0a2c14382ed04b945be1b0823328b145768a492af0fb9453640783210eb61e4c3e25141802242da89ccccf149d25a600a8019002e25a2891c5630b854466191822f1ff5445e0ed86dca22b135403a49af8b7a26ba889c437262d327e2dc8c9ea2171d3410d8be8a21340e488941eb809e07aa1e8c76307a1059600d8164a20f1ad408050f98e4a46fa876c72523a943ae20d91dca1cb0ed493c4f3d8b8a48d2764cf3d1d9141ae404928f1bde41aa7e6d0f51f9943760ae9174802300ec00850c9814643e2700d0f51c010596903816491ef43d447b50b5814650e2850c457281142460d99302a10b063c928492d848e47aa182c3430609092637682488da31b4449648bf80e622fa831c80f232901b6198806ca09b19cc726453180de14c2089c323022540a63ba91b2a03b0cc49cb4ffd87423ff280ac3c128752e061a18b80a02717a4891499f901a267a808c4af21c9402e16891089ff70edc80a4ff58142028c23842498f06092438e4feb8f0600b438e4fe98f022e527e1c4410f1620127dcc0b31f693e4e3b1870b1e2f3c5c3864f09887236d478493169eff1f344bf85be938b31344e28fea930308ac88c439b88720e6a44ec89d13013c5e99081ed85ee3c5a0d7c193035e07b27bec6d31efa14821cdc3e906620e6a7bec51f095a3fea7bbc7610f993d7e19b90871bc91ede5af8b5716b21edc5b047b58f6a2cf27a9c8b11ec50e6e1cd80d71e973f0c7b14f398b52021418940f5818a060407a4f179ba21d0a788c5690ac21f32761cec320393c3e1678360975b10d45d64f038426209277fc13b24113bde9e88b789dd70be412e4ee196ee1dfc5bf4eaf96ca1dfc5b54e93812e4f023bdc5690ef539ce1198f209aa335445b54e518db216142ab85c085930b1c16483669c43474c3ee4dcb82ce01d26d4cd4906fd365600e810a9b1f4e1c5804d73858e0b3424b4d67870e2b7a695c8d10791340e19b83e9229210d49364cf984661c42651cb6d163e2bd46f28ac29917) (ReplayFast.packedGroup 6 0x41274bc213000e429c1aa81771d2d496e39492eea43700e401d808d14390ba63ff82e91005315e1db8c56a407228440e81451f6946ae3948ca0a1cf44546208681082e1fd266cc7630fe21c2c2b28cd8a1631e6423850078fea1a044224fad8ace17aa7bbc09908bd024e2f585ef0ace1a2a048c29d1be1023e0498091011e0052731c4132436449270bce6f240535be60d88ef21612a1e2098bfe94f71d247204a318d2e3b024edc35906aa05dc15e89da941b0e541239132932b32a43c4857d0e41262e3e88333066a2084758884d0f161c724b4c7d30f9e35743fe9354929f1d8c80349418c5615243ee492f873a3d8a157c3cf1bfa0abc14746cb8b7a1cac28f45dd86521cac70b45ab848e20046a789b50fa224ba23ec331141909be3498a4e808b22044d08d0e807f17144404021901219ec65e4019887e0e141978f4a802b515401f8017002a0064022802126761a4c5438f1f24b500fe00b8019002a00fc53d8391131500fe1c180170032005401f85dd2756250487e83970716253c518813519d601040778ba4808b515400b8019002a011401f826f08fa265430186070b5625a499d87250e56252c349929309c210ac7d6807121fa34d41ca8c8088fb09bca2a8019002e0054009847d0d664cea23ec01700320054022803f0d96252c4b486132676253c349929321fa2e342f585f11462474433d80cb065e0e2c8738fa51902507c23e494b8b7a1462365ca87002e006400a84b520221b2c4a7861312d24cec392872b0d264a4c4a58e670fae32044c8877d18f21cec3a391648d9735bc00b8019002a011401f85dd0d9617fa6b7d011225e28c400b8019002a4cec349929321fa17bc1c580ed190234d63be8df884df515400b8019002a00fc2ee826f12d2181c3068613267626542d5894f21fa35bc8d584d90d9617bc89780cb01da28c497b80751cc62f841c5832f21ce0b041668fa507be11f2365c6cb1a6935be2f585f124ce1b2c8e886c7026e3ddc19283271add46ae00c8017002a25a430685ab26764a4c3528607132a184c4a790fd0d26404426e90e90cf244bc518838b1ab63202137d455002e006400a8045007e147428f85bd0b56180c99d899509ae09ba8d4c4d70e4a33ba503c06f053a475a49ac767235109be2d5925b28aa1acc98a94550032005c00a90fd126a1f5c503839507160e5c4a08a3104de253a49ac019002e005487e804525521a4c4c78c1b149e24d4665880314f610cc81984d328c9347e68f9195235611c2a30c4e50bfd507e3be928c9c6f19e471b4105809e0ed40838105283e0112a2ecb470caa2dfaa2bc3e31e5d1c260788708a8a715941b393490bd21a2286cd00b03224362a28d00b03221c4486cc565095e436403a531187624c42a27c00901663cf47c185798af2149a723caf315f61dfc34b87fe94df41a45374de99c8e2dfa061ca0f018637a2a0cd41915f1513660d8dc2a89726d44618eb4a88b061494a539587be0f640da8d1a9e9f3d3c80a9394a8872bb421f8b16a87f2c8c3268b14a877405473a543981320caa3f1c3e90fc550d612384e90f021c82731c6a51cc550be88d84d3171950b63ee87e10a9205b490052a3999610fc95189b4a8532c945718afb1b162dfaa11cb0b160e3264584541d9bf64e5440053bf95ae2c64577843f1a414ee69dc8074a5e71fcc3fa876b1be1282e3a58a0aa56f1dac6f7522795f62dcc123808ca3eb139c2748b9684c32fa43ce808b056609849754987930e2d8247cc8f916a62d7c3218b44a2471aac92251158fe61fc420a8deea17b320c4898cb306ba0cd440d83f71a2d3d2e1fc8f4aa177402c9134c09a232445211dc289050e0c8c11d498380ea3104705451b8b721d7c3e341f58652403a089c3b7009e4efc144404180820edc02781351c8603840ec811303ea146c2ff84ef267507d608980412489044e0898041009e0edc09a80ef19d607d473787290e564c042d6d4250f6907d60208e4303b2013c1db813501c2146c604804f076e010472181d90a3633ac97981f504dd146e1118d9b002d09be02783b7008204d407080ef19d642f20fac01f0d66004c176851b03e9044e0898041009e0edc09a80e101de4bcc4c184ef2175044e02783b7008204d407080ef25e6260c85d841d19d6044c03a822d256d044e263851d0a321cac2d691230ac21fe2020c3b704de044c20e8ce706c2048413b80410921393e2b48688822747d4020c107020a09bc00992f302c20edc0278e4f063a0be41408113044601d402084c727af14cca2d4e4f8bba1184278840707be0a7415280750082131c72752f3876e03ac944c1df1c0d47d60838105076e013c8fa92f309de146494483b727ae381c0ef85fca7af0edc075812128394bce02082231b36177427885190b5a48c41b051f5820e04141db804f25e604840ef91f50bba17f426380410446366a8fac09923ea007c263825d022601d2979c51304de1ca497981070e560edc0278e0701d6507426393d70446366c2ee87b52602508ca12c6030f6d508e35585b70a32255c36d49838446107495b426f820e09bc1db804f01de03ac090941f27ae260c277851ca83f007c111898119be005c278903293074f5c263923100ea0c8c4c1541da462167c03a49838e6a097414447358132025418e828914ee12422fed23124ee)) (q (ReplayFast.packedGroup 6 0x18bc9779459194641f49e2941d0c062572384c64122d618bca0c92ef28b239143eb41298e8e264461c87df0fba0f8c320898f17521d1c3848a2b0c5e04a435b92ef28b24822084cb6f16ea2df45868b5d15ee1dfc5cf89b3136e30e46df8a8b1686042426b8d39166528fe2658d74945726444c78c3918361f74801945d16c115c63b1801716be2dec7fc84df0ece4ddc84644df8ec61d6c00b8e490ece42343b285711456381431794bd138e4bfc40887471f4e137c2198a3f076e4c2a26fc77f100233444d993911872371481384de9f4f1dfc9ee87df0906268460d87ff0d7a538a51fc74703be4df424a830107c6427a515d1f7209a28fa2b8c75b16ea1d8c00b8e49211a28ac82685709457005c3b38a2b23ee224c51d4a2b8ec6005c724857196862dec5be8b0d16de2d7456f877f0caa0fbc9a640178ece4d3c84693d90d4a005c31c853d02a7054c04740e5930203941b1406d8ae21c8200bc767269e392484687650ec61d6c3a393d90d4a4f948dc87370c72005c345818302fe1b7440985ef14563e9c7ea822b1afe01b27eac20b26360be491f935c9f4f08949e74a2b8bde1b7440994590db6166c2e0806d076e381a036d31d25b239dc9a58ef714562c4457183ef00da17846ee4a2b9bae28ac584877f182528ae1008acb155e28ac56d4e49a1ba1a9486e86930eca1d1ca878fd51c922d745a18a8b1342306c5be8803086651948934e499faa543c86e8693211a1d1c7248fa724d24a627d3c1551f4e544a529ca5318ba00527d3c1bd07c6317483f4e49a11a055421995130eb642347d390dd0d26543c7ea95110e8e1f7c4d38c671d1a1d6c8468fa721ba1a4ca878fd52a2239243eb55118e8e2d045a39511086654543ef89a1183625743ff551582aa544e1f183daaa232d1c569926910060fe44da8b1518ce09cc7714fd5a11a05543b38fd4aa1f1d8c84681550ece2d7c5bd8603168a3f568fb863d0e6e0f7c7ea8c4ea1bb42340aa90dd2942064431c50dda11a055461687670ec64cf4a87808f2016063c86e4fa7a11a05543b38fa70e6e18fc84681550eca446c62e88b720ff311c00a4fa79f4e41faa87d33d0a7618fc0c2815d00ea14ac047550d83ca1b6a731c18f1be219c407482c11cc532ae20e8cab0fe6063c5d145d98f9e1f742ec86f8a49b15a424a849303160b2c03a42ef85de4932a85c3e3240952d632394b4aa130cbc37283871d2950be12388971182257c4d982651ef652944ca90b4a813081412c50efa81243ba845d42f2115540e1c6832f2a05541e4d9880297874bcc20a8bc31be21fc2a82c08101061e32a81c2192a013cde19782191e6d329e6538354aa033d8c1fc8984a13303bc84c54ff959e10fc5715105831a0b341af84268ef348446f8877922090be617c825aa4f71dfc93d45ab959e2abc5718f6d087e16aa4fdc32f073227ea7e4c4491f9153f61008b08a9f745cc591526da4da2ab2a7cc75107f6427aa7bc20d1ecd4b760a688b725ba0f6aa7ac67f184910d621a94c6a9e72aec2e28ab89b1f363c5a354f1962e10e458140c98192023aa77cb1106622b8aa07d40f168d53b62098f4d07be03140c08e62a9d70794407849aa38f1c948e354e9987223c43f0862707c604ec1ee51978ad20b12543cdef083e465a381c7631dfa1c0c54354e7901a1feaa72d1b5140e16448084e4f8fea393c3f94c7598ea35727e7c0eb1f9d538e58c8b611b6a2c12886d10d0c4d53868868624a9bf1c2c2678074a3930cac3e34a87a8a61fe2007ca870ec644045ff800f03224722a6ec77d23ad0396072808ea9b71de49f554d981ea0d8aa6bc49509360bbc19654d5a42a3ffaa69cbdd129f15944a754d1878e1df41468740a99f1e443c98014a17b0e6410c86e518f2320c6b686fd214a0d642a984bb0fa642f2794cf290fb93dde04b8f76a99b207425c8bbaa98f0cdc8438e74a98b1cf42c88742a4d749ac66554c3837a0052a60c0ed032217ba7f5c30f04c9243e37284bb098200ac45285c519261dfc64c88b1292e1ffc0fd89b311e23e0c31280bd0aee243a1a2c1fb0dca192c32782611082425444786fd25d60d1c1a24261a2161d34130434583f64bac19783451fd6093aa5dcb31166a2cb427c8b2ea9730d2c2f354b787be0f640da845ea96b1a5c6c342c5a2220b140c2807481cf039c04754b18bd617bc2698fb1295b48641ed54a9881a0f626b0c32f1ac1528e5b98b2515f62b246f28b10a9430a941ef549f8f16112c40054938c8e3ca47204267901e099a766c6eb1d99489626b9224a923132428b5437a86e2dea018c6ad006149568e89254a91f4234a46c70d0e1608cc9bfc4d900e93fce078867d0bdd3c8e7f98aa68c5f18bc9bf4bd997b22aa47918b42a9171a5c5275489a1ea27c2a41c45907b1470e8e182f52903116400a547f837204ca13bc277093551ee03a868906464a92a3ccaad072e2beaa3bc25106f151d61d88e6924624ee201ac071211200d2a39c69516c151c63268b46a8d31d7c2dd87c2a8cf486422c8496a8ab2d1c3268b54a83f2d0c3268b50a7572b2c5578e77273f091c67f533b901a309424a497598722e544158bbb12ea1d4c1a9878d0fba15346c0531596f636245be42bf857e0cb2954cb6d15ea4e7c56146cb809e1b2a82dd05b20914a4e0778cdca4cf17148b6410589de) (q (ReplayFast.packedGroup 6 0x31e45be813516e6004c62d86e5117a083429480e28e0b2df45b086030c222d1c55685132649005e4b88b7d16c22dac00b87472a921c148d58ac91bd2319c3eb861107422ab42898ae29bd31d1c65080131bd2135c38891ab16fe269c2f58a2f0d1a01cc2ad908b04563c02845d533223e08d2780cb8d0bd617c45178051011e01d427795369de300cc0644be3a49200ca5cec4a10a4d005e5be8b611c7a2dac5ce8b7f16fa2d8400b8b551c82269c633860d166e17ac517868d17c62df45b087d70c222ab45c68ae30e160e84a2f4be380e2423200bcb6b002e2e74009870a973b2df45b08e3d16fa3bc45b0497196f23c044b88b3716fe2df45b086110c062ab45a3954516d6552c2698b9d225e19045c9838321162f8a5cecb9d1649552e5928b8d173b2b8c9d78b9caa8b2c9426b8893171a190457193af1f0b0fe46ee497192e22df2780cf01102e3e1485d8b46a5e713ac2bb857d0c49436619e88809e0355145888b25102e2df45b08ae3275e53bc1f28f01168e1f5c4c88c8306ae032c9798ded191e2df459287d71322320c1f28357019617bc2f890d91be2402c161952caa9351cc5be55479112087a4b0c76317fe336477e87f128a21ca44b0554596fa2d8440b8bc31c79209e41387f0aa871d246705533aa662c42aa0c01f2a594a76166818d00e944dea52878b088244da89ac753226a51ba89ec4f90e924a743ee4f298fba3ca44d088ef0c4e1d243ee89a11836269c49287ff10060ba43c281a1172a243489e85450976149a89ed13d0bce02cc644553f969e1a5c5ad4ccf999e46b2a9ec5b709aa1482a9dc50d026137467b3876303da1c2c80884d5099602646e8952caa73135c67755378ac21462909c5ef0bd603b45d19212aa6b03bc62755339b422b8aa98d50912bd1e56a238794aa5f0774a33552d8e7a1d0c2c8853e9c47388c3ca552b81c20322761cec3146154a67708b70a847265c4c78bd71836292c5cf942297a312ec37e4a5394a6056c5e852e381320954971503587fe40d48295527883a54961778360989f0d941198c4f06c53ee606e80071f71548e2938624aa431e1434e8c80aa3b37c42118df1046654741b3551f89a21c42a8ecdf104661a1462085e90e2151063239440aa332a543088aee94d701cc3bb8a6aa9ff2b44a30c60d15ad47765578adf15b62b2c56791dd25c2263c60d8acf28c21a4c6658ae2a8c3265c5eb898f1752546407c824729fe0de43e894610e3d546ea308720aa33091ca7f837e8b572b3c56d8acb23ba16aa7f4c65310811e0e3c18fe8aa2f01d48e886d90abe17aa99ac2fd266954560ee8014aa27181c5685059a0b23682a88c47106021f2284cc3b52131383e2218e0eaa1f0ff432d8ddc99bf13bc278804f020a04d409b80e103b6088c66f8014a92313bca485235888648d289dd13b0fc122f627784c911790dc61b88912a337203c19485bd233538b63298e2ca9c73d5c8e84ebfa3a23d0a624c32f18923afa3d8c1dd101e1ec42dd9466a99b076c09b54bd8d621abc00a5465864e4742855c3b3246203ac8558494a8bb51740d9801aa8bb031c0d98160a8270c948cd53fd9a2e282c10d8700813732a43c4809aa7cb26240195307959a2c345728dd7260d4f6610986fca7ab0e2c9e2c32f1ef5303e3c48c0e891b0cbc1c58401091a37729dec43f125d4e4634f844310054df63728c791872244c62d83470fbd4dde0f2880f18ad4d761fc8f2ea1672c341c88afd161a0e2c1cb8bf9159a010454b46f58dea42ca9a6c6930dc14d2e8e885f4a63f2f243e88d5ca63b1dfc98e50bba5e642ec88047178fa21c5c1be51b18b82025c2c491b0a63b0e64197843f048e353a877c21321de32ca985c77f146d4bbe2c082dd10914b5e1178deea4131e2c904529986a6504a82ec74d07ea086c82e523f8f0e48262208800a3ef0a441014ffd87423ff41ac835d212a1f4415e88eca3730e8478e86fd1dde0af4878515d866a03441ac50ef8f9e1f4c0ac50dd99121bec37c8213299941fe0d181a9263141f66e29059a0b25082813c5ef10e6038a7fcc38d27a909860318260930f0e1487741098fb204220aec34325ad03a64c38b7c811f03a4047415182a2023a0abc157011d037e06f808e81c7038c04740e181c2023a07bc15d011d0316062808e815f02bc047401d803a03da0b0c01d02c1006e00d81608217006c0854fd5953a2a7c7978aaa9b272aec3268ab89a47348c59f42c58ec61d6c5bd8b71058a2c8c6c987d7131e306c5bf8fa79dc231bc4004e498b6213c428b4d9387222be269ccd931a710b163b18b7b211a0b14724867d0bde224c0768f25a77a2cd2724c2c50ec642345af8b7b1e4a28ba162c76316f64bfc3b18b450eb62dec5b88b7f1dc20b14400860b0c0e26d45558b3518ce39243eb42c58ec62d149fc875b0ec63b845a28fd70ec62dfc219908d03c61d6c5bb87650e8e41447248c8118261a4c2cd82c50db5392657c839507162b1c92d8ae099b703b433e8cda9c0b2b541008b029aeb1ffc9fe931e82ff06240bf94a0939f078c4e74c6f98de2dfa515d4ff15951c26115820a8ae31a5c5a644dfa53a2cfa177c49b05de1252084c109272104a62198494821345248ae8b14802f137c3b1875b002e39243b3908d0eca1d1c2b88013021204a438487dd134e26844618c1b26ee) (ReplayFast.packedGroup 6 0x28442748013153d13a61588c391b8a0aec1f787e10aaa00a47df954d1fd101fe1588c391b8a0aec1f787e10aaa00a47df8c8306620e8c3058ce9196624dc420807f2a990b5e4c982b100523efc4678c7907de0cc45228aa900262d4416b8ac50e4e1cac5b38b3316de086c1098ecd0dca244c6968e9f1d36517a16bc2b100262d447df8c8318720fbc1988219073e2d9c6748f450e4a3a945998b6f0aa2194402387e50a9e152416b84e90d3a1e242c189050a110b5e158801319060cc41f7821916ce30e45a88fbf073e33a47a28ea50ca21f943a3820d0e22404410a8029148a083c5b78ecd1042228c4678fb5028620743928b33008e203c7f78eb1172e508416a82d70f160a3400a826b0e82077444a87ab18364d344034ea5948a00a443e8a479d9a2dba4c9c80f0b6a264c35a8a47012e0ac401482e11f7e30e41f78dc50fc21d1c2aa82bb00262d443298c0b299e08643e483291589291e2b682b100520b847df8c3907de37143f085550576004c52385d11966284454f86531816210410c954c99670ac461c8dc505760fbc3f0855500523efc6418331074633a43eb8937132e3f6c5eb844d07d63a942259259292e3b6a523c2b11872371415d83ef0fc215540148fbf19061f641988fd50746182c67487d7145a2ce47528fda932716d44078c391b8a1d1c3c887c28f970794a7587a58b6a25fc3e5899320161e92158cc8306620fbc1ad802705c23efc61c8dc50fc215540bc8cb30de2302c641833107de0d6c61c87e10bc20ac242dc3431cee0e2c9b042b199060cc41f7835b119e30e46e282b1079a02cc7f881a108661f840bc8a471b320d0c79d8d1907160e8c73b80dd10b621ac0a48c1126c32bbc573937727513cee61c8331119e3fc47aa8b7c9967320c19883ef06b630e43f08179004e366465985db016e3cec08e80dc9e7730e41f787e11b8a15547df88cf0662216c430886b105234541588ff116d60f342268621029132ce641833107de0d6c61c87e102f237142aa80271b323efc4898cb3074603345228b6721463cea659c33119060fbc1ad8d99068632cc78dd36116cd32ce61c83ef0fc205e46e28555004e3efc46783311a2a32cc4148dcf10e221844538fb91f6a1934aa24a4785c20fbc6418d99148e2dd2170cfbf119e320c61c83ef066237143f08fe50aaa4edc2e893e30ca60b846cc835b004e20a46e78861114e04747dc42e1a7c6233c61c83ef0f2e3f943f08dc50aaa3efc32980291b9e229c170862111124edc3208c830662244c0fb825f060a37a478d53e3a76e174461c83ef0fc237142aa8fe51f7e320c1a193e32aaa00a4a0f825f07420c0c69786b5126d507e9f19555187237143a483ef0fc23f94467955ca7c730e46e287470e920fbc3f08641276e1744641833116a22d9ca998f8ea76f30e47df955b13fa1e5c5a18f89113e21ac6e38b7d283e0fbc3f08dc5119e320c198830527c60d6c2ed80d12a8a244c9db83c8aab7507c61c87971b8a1d247f283ef0fc2233caaa955b168e0c14aaed3e302de407417081f30dae228a9f1c029187237143a483ef0fc215547f28fbf119e0cc44148dcf24b221c444488a71226087c17080bf27c5556eaaa8029187237143a483ef0fc215547f28fbf119e320c1988dc71f12373c435889f11120b84aa283570742087c00393e383e64f8aaa2cc391b8e0fbc3f08dc5119e0cc42ed80d1122605240d09544aaab30e41f787e11b8a15547f28fbf119e320c19883431b320d6c1d1802702f220a46e7887110c2229c7dc85db01a2244caa29313276f112c2268f05276d5516a1092cb2a8a3c12a0fcc3907de1e5c3f08dc50aaa3f947df88cf19060cc430c8f2f0ca6507c5a389e5145a20a46e7884110c2229c182954d1b320d6c1d18fb8aa9b30e41f787e10ca637142aa8fbf119e0cc4aa69554aab33e6ca105557969e3cbc5a042e187de0cc41e4901d05c23e6aaaad2591225554e5a0874916792e5e52289fd172d55463939128aa9f1834594554d8c423a7c0f9901ca4b30aec92c81f6aa9713647bf544b8712512c527554581020522a9bd0110bd53efe5428c8307de0cc47df80cb2a6d517e4518fb49f7f30e4a2f8fbf14d954ce065835b041a040aa2fcc391b422a1464183ef0662517c2ed9536a8bf517c19883ef0c9a320ca9980d12a6f1bcc1ab55338662244c61c8dc500f201dc02b88cf2a6621bc45181491e0a4072a99c3311226016464183ef110e07dc6cc86f3871629720fbc6f303ed517e61c864d151a371403c807700ae233c64183ef06620e841f5835728424b2c06885db0292244c4388bf31e0915462a985510fc94c963298ddca4932034747508b8642203c0f294eb0932402c92e4f7980e601bc3474e5b977615242a98e3d8dee179a6f4cf7915911f9e57d8395159114de8b485368e0b056c5e6427987da3ed211dc0130a41005e5be8b611c7a2df45b0869512e2005c5be827916c1005e27b85d116f225c400b8705131e2ea44cb8bd71322320c61c8c7916fe1d245be8b61151a2814571852904762b2478e88ed07421b9c81a890b1cb514a6200865b0fcd08ee5bf874918722b8c6e28b111c822d5463c8b7d0c222ab402783b715f64c4c1978de901f2023411e8b7316fa1bc462d86e500260834294823a9bd3013c3a48c3915c637145888e4116aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b49254895912a232e532839114b922561c1809f14aa225453486130c0e29445368a5d071629642a8912f1fe619e42fe4895813e295452e838b072e29640208a5090fb2a1c87b48318d2642ba40cc0a3014a1dfc3cf409f950a027c1ca8a5c813f2a14418807700f2016403d805700b6027c76d4807899217aa2a8c6070c26154231dca750c061844536851314a10f567b383d529b61d8c38581ed1ba215649908df117710f561ea863a8b070b0c6f7455194da03bc52844e9a0da0c4213ecaad04fa2df21f5d2e916c10f3600283a1208d0eb604785ee8483408c1208c950afe13aa1cfc1dd0daa533c9694375876653aa1a8c2a308ae0f6216bc3b119610ac639491bc855b0ed44794285850a194c3288dce850b1f843ee83fd0ea6373a0b7c32300e9040e03a91d118d501f663d877113bd00160018b7d000a320c1f783311bd20d5c1588ac91df20dd401482e11f7e30e46e28dc10fc100160018b7d0686097c03e800502064ebc2a8400580fa097c00182b100523efc4678c3907de0cc45b08c111b8a1f8415d855510524964438891300fe001400381f32619040e0018b7d06864c4c170800316f20ac41068c8307de0cc41ab80cb02062dac0b78aad01ae2d1c2f787270cfa2f820b7c2e100062de40818b6b0e4e0fbc158820d19060cc41ab80cb101e0ca4156410380060fbc158820d05c22de4641833106ae05bc05980cb101e0ca403e8fbf0436084c0818285155a0ab60f283b726ee1f2c141947f14ed0a1619882b100060b845bc8c8307de0d5c63c8c39041a2df405f80cb0652466c39587471ff61f94556864101ae2d1c7e88b6b0bea12d48b28b7282df320c1f7833106ae032c170800316f22df44678c3918f20f242199377155a035c5a3816f23363f443a38b6b0fca2dcc3208d2922c905be2199377017e2ab2081c25f149a00a463c80130e4e1cac5aa8b6b166e2dcc40c8ecd1a5a2ec205fc613166d01f60018b7d190630e41f783430fc24c4c6974003817e01f461c83ef00061f8464183431cf2040416b8582817f30e41f780030fc2320c12f80bf170234ba05fcc39000637141f787e10aaa0ac415d80291f7e233c198882924b221c4489807f089a10e451284e9000a001c9e0407f98720fbc3f082b1119e508496581f300fd01f661c80031b8a0fbc3f0855505620aec01482e11f7e233c1988b210872508496581f302de373c4b5807d122601fe310800480fb0aec887400385c2000c03f82b100523efc4678c3907de37143f082bb0aaa01f405f942103e63cc461c8dc507de1f842aa82b1057600a47df8841148a0cc492c954d000a244a05fc2b1005230e46e283ef0fc2155415d8fbf00fe000c03e882911962184086846319060cc422483eb24b20eb41ab89130bb6010a03ec2e116ea233c64183ef0fb20cc41a183c102ce196c0b78d2f16ba0f241c1880f03ca10cc4de400388c6233c6418c3907de0cc43f081030006196c0b78d2f079210cc42d4003987237141f787e10aaa0ac415d80291f7e233c19888291b9e21c445382850202097c92c8913000613a4002800703e60f1c1e6844d029100161588c391b8a0aec1f787e10aaa3efc0148dcf114e20a443888cf06623ed405f814901020684aac4003800601f40028a3518224fa2142c2b1005230e46e283ef0fc2155415d8fbf105221c468b810300fe233c19883430d6a203c0f282d724b215444898e7718ae10cca1092cb03e602fc3108937029201f4748410398720fbc15882e119060cc41a18a41060a13a40818b5b050a371c2a8835127990a161708343187237141f787e10aaa0ac415d80291f7e320c198893702f24f32081c2e1068630e46e283ef0fc2155415882bb00fe04340148fbf119e320c19889ef1c6220a46e78861114e3ee49e6407f85c201fc5ba8a41154e0c14274860b050901fe61c83ef00fe040c080825f055a0e7c6088a3509d10e7e61c83ef0fb21f8447c85d1050a2a7a156c619020630e41f7807f0fc20ab41cf86550c162a821cfc28515390ab661c8dc50c32040c1f787e10aaa0ac415d80291f7e233c64183310ba24ea41ab8d2f1052373c43088a71f720a1661c8dc507de1f842aa82b1057600a47df8c8306620e8c6748611126d040e61c807f1b8a0fbc3f08555056200a47df8331155239c45ae86191c62040c92c891315ee0ac40148c391b8a0fbc3f0855505763efc4148871119e0d0c1e08dfd017e05247e0907f2895040e1a1825f060501fe15882e11f7e0fbc198807f100e0a145548c39041a08645b38c831a1a0e7c7a28ce9055a36943f2865116a21d6c08142ad8432085452286b5005230e443e8a47126e302c3f24285900e2aa457b838918720fbc1988fbf0562264c03f880719062aa46748f4506ae035c5a188cf15ee37f4224942103e60ab41428f6f0fc90a165628329148a203c10687472252466c029828500d6065444a87530e1a2d9a44ac0291052210492c88711042244c2e58148900f320c61c83ef0fc20b5c9d485839a5e15461988fbf056200a461c83ef0fc237142aa925912260aec6e788a70d6a233c64183570bb624dc2748621000a3ed216bc2b11872371415d83ef0fc2155401482e11f7e320c2a8407f8d6a0ac401482e11f7e320c61c83ef05ae37143f08555057601fc2a8c375074234bc605407f80fe) (ReplayFast.packedGroup 6 0x181c25a8a39145a1d6c5c691d10e2228645d7820d071609a450a49d7943a00ec01c88c5132e463451093390fae28941c5839503ca486450c8cb5142926be01b803d1212142430384b50bd628b240cc6ad222d1ef601d8039148a206450c89af13de275c51c8a4d129e1ef44b288c7148e28545c58a21231a2872523c3951439275e4d78819143229144eb89ef135e203452484f9149927be4d7881914322914520880f13af28d43018611145a144c508441b8c1a28a2052c3b1014a1c9c118841b17c126be5128a45135e287452289c3807600e43eb8997131e2f5c5d491e9292d26be1c88a1c9033291440c838b1439253e01d803d2775206640c898f1752486a40cc7d714891ef6522863b807600f43bf8ff70fad146e5e082a5085912fe7c6822f1be1128602b86471c821f843128627057a15240b68c0a83e30ce48e94181894239ea050c0570d3a1a7c3eb8991187246b479782bd0c9a17144788923172a2434050806102ee05b42f38b9d0c55028602b886d0b8a23c44918e5a813f0f0c401407f96022c3c7978b0280f70a9414e8157029a01e6299807480ef0254a5b405b8eba202c5fa8adf00f201dc02d87f280f31d744058bf516ce1fc45ff8cd9184a1c9c2ad894e80ef1d744058b330fe6202c7478b43097e2dbc372875d17ea2b7c2068b0d19ee0cc45a885c500f201dc1948881158a254c6a24079984a202c7478b430b764d4203bc057081a2c346128cf716a2202c7478b430b8a1d745fa8adf066215041f18b6f097e1b944fe8a4526122df43be8e8911021f544af895311aa303c38d871d0dfa139c0f8821b1d36480c7f783c880b73094405875d0b7243e45b3805b158a1cac87d405b8432341c4058e8f168633dc5a885c5081a2c3419883e3110222d47ba835480b34a3c3ee4057950a18ec3eb898f175201fc11e8a5d00ae29848998a8c80af1ef4532805900b601dc03c807b00ae028453c863b00fe08f476d8c170efa1fac28d8a810fae263c5d48a5d013e295440c84331dd60de470a832f081629641ef81811385206602c805b00ee01e403d8057014229e431d807f047a3b6c60b877d1cda499412e47bd8c7601fc11e87eb0fae266c419898f175229746f18ff513de1ef4530451b8c761f5c4cb8bd714fa016402d807700f201ec02b80a114f201fc11e8c931519028631d807b00f201dc02d805700b202845408edb0fae265c6df90730efe2a32050c75b151a146c532809f14aa1c9c050907914b1146e546851b103229b404f8a550e4e26bc3b88c7b23a2078c87b8a69103229b428d861300fa29424dec991131e30e460d87df1a2620024d7c80f013e2954194807f047a297431d912912fe1f343be806b0f62298419b93c29033146c04f8a550e4e01fc303860b14d2294440c8a6524b6296454680a180fe08f452e80a1087e275c4754819865217742a8c2fb0225146e53a809f14aa1c9c3018a6d0c1a46f4534447789ae28ba051c6791d51028652e863b0146028421f846e83eb0ca440c40a584620d8203fca8d03ea298452e8449148e07d4530807700f2016403d805700b63b6c23b8a6900fe29b40528a81013e2954194860b137901fe04f8a5514ba11240528a810e560cdc31d807b00f201dc02d805700b20ac453c86e513de1f5c5328991131e0ca461e891318362a2403f8b9f14b21df428d947488ef01dc03c805900f6015c02d8edb14ba2a342248477148e26bc52c8a5d014a2a0431d809f14aa0ec4a3a8e690fae263c60d8b9f0efa37e42ac85510be126be52e8449014a2a0431d89ef0fae29944c88fbf151230f423bc60714d907d60fa8433013e295403d807900ee016c02b805908ee29b430186070c1629d45348a511db62a340528a810e5616f44d785f7233a291a23bc1f5086611dc523ca6513df297431d89ee88ef01dc03c805900f6015c02d8edb03ea027c52a845708b2005454680a515020ca45238a75101e1aac2da86d908ee467433c8a5128ea184c53482b122461cac8cd810b24be0a0a523c09f14aa0ca4306861114d226f65288819876e403a0fac63b013e2954051807b00f201dc02d80a100ae01640fa8a471db62a340528a81103223ac4da846f14ca26f4536880110061df434985dd264e29c453a49bd8142028c31d8a8d103223ac2378a650c06182c53a89bd14a1206631d8dda814b18ec05180a51031291e5348a470c1a29d2538cc3314e1291e5348a5d0c7601ec03c807700b6015c02c8a8d0c26294476d89bd14ca27be99c8c63295d26f631d809f14aa4ddc60f8a8083eb297431d809f14aa028c03d807900ee016c02b80a500b22a3421f8a6513de07d4534860d0c2626f24f7ca5d151a10fc532863b013e2954051807b00f201dc02d8057014a016453686030c1626f653a8a5126ee3b6c54088198efe30543eb41f594ba2a3421f8a650c7601ec03c807700b6015c02c81f5151230f454087d7132e36fc40c8eda83eb016402d807700f201ec02b809f14aa0ac453c8a5d151a10fc53289bd14ea184452883b71db613e40fa8a80937b016402d807700f201ec02b809f14aa0ac453c8a5d151a10fc5328c6d28ea3b6c27c8a8126ee466c8cb94b09197054403a4895a49603b492a46f3843a1bf231dc8cb0c761bcc52c463b912a18ea4c9c6410ad236c463e496b8e4e3272482c0ef1d16)) (q (ReplayFast.packedGroup 6 0x16e428f85170256159c3e6848906c516b60ef8513076648c4348807506c604ac28e91bf08564e322a5c5ff02420d8a1a8c1d9053e0d44093d4bd002a16cc093429f880e13bc278801508ae31741ec829f01ed049e2ff8013024e147a247c3b304c6123c4eb81df0a26004c2d6836324621354387854b0e15275ea5e869304c6204400b80390766275c632900293af101c850448f8a260ecc09581210026123c70b84ef01c226042d6448f802617fc8a584ef047603844c0912a84c7027c01c8041076610744eb8cf7142a077c0ec8ce7025604840098a1d248a17fc1b0801509ca32ac131940908fe123c6bd83d9143128762fb8e16942b0ecc67389ef083a0ecc1b0804101d6098c6bd8cf72a4e2f143f48227176603824ebc41d0a26275c50a841d00820ecc67383610256048450e84f1248a39bc2c485190e0e1cba50eca150766339c090841d06c207640ef80410a26027c01c86b3002a17fc72784e509de11fc247940901c208ac103912514330bfc3eb877d2845285650a83b30082549c3f489ee942b0104289841d07661fe4673836101d61a242b085650ab6502c27885170a32048c922872f0456379c0704a1181c20d8a15fc2eb057d27be20e90eb2409275e40590eb1c9d270e5aa8b7f168e2de45b5864d172526be14783cf878e0f3c0b68fc092cf10cc3fe8ec709210d4620383508597115c1ec82eb0921027e165809f0d4a027c16590af12cd027e57689d700ae26bc57c8039138637741f192c115d617143eb898f183626444788c3913aa0d0c23186930c4a189c57d809f2859275e57682cb135e2be41d98039138637741f192c103ca01044eb8f7913de467457a8b9312ca2bc24f7c5bd0da6535a4ebc03700ae270c16581e5135e2be401c83b30fae275487b950d15ea16dc5c98afb15e2355c8d98ae4938726bc57c89c315da19342898aea93870b2c0f2864121ee1a944b342cb935e0b2c320912f28310b2e4d78af9007237741f182cb15dd26be20e92c115d6180c01e8aee929f089c07042cba58236ba131cc4117e100e62898039072a52ac0f2894f04c64b0471b923084c7253c01c83950596203c1318aed12cf079420d9231007a2594919441b8b6e19a436d4263883600e41ca8aeb0596203c01e8af915f6193434e869f246600dc02b894f00720e54165880f15ea00f457c8afb0d6a275402084f712ca0f8c91884070fc215045fc89a7135226844528dbf18362334579949f0efe20ac0438b9520463e0448d88a71776169c0a0879f04c6365c7da496583ca0ecc1b08363046608ac0709459098e13bc2db84b30ab61b6a20dc039072a2bac165880f007a2be457d896508362bb24b2c94f00720e54165880f15ea00f457c8afb07662bcc91980130efe26044b286412a1a16dc43e49659b120f8c1b18a3f01c1106e57a89d50835253e01c83950596203c57a803d15f22bec4ea86930a262bac3528aed0837193420d8af112ca0f8c4a7496587660d841b1823304565164070890989aa4f5a20dc057006e19342e287491e510b2e01c83950766079428982cb08362bd2165c0390f2e2424349839515f60ecc01e8af903ca010416583e3246216dc3718641129f51b46c442cb85960bbca6b849526d606f487e85890d4e3de4371490983ca01041d986e112ce16dc91895248597126c16594d68f7b079420dc41b21ed18ee7bc94d6807301041d980391572180c55e81e5007a2b1c3de90f715862b2431d86a515821b6c27c85b7157e21f6918916e8c77010401c8ab90c062af40f287bd159243dc01e83b30c761b6c2db923110fa45bc55f487d95862b1c27c8ac08c77010455d8ab100722ae43018abd159200f456386930c76010401c8ab90c062af401e8ac703ca1ef487b8ac315922aeca798d930d261ab4355801510fa0ecc24882f105d6005443e8ab112121d1c66b8d8692130f643a08ab30a465384527487d88660bf417a8803136630e447887dd0c4a1d1c2918740903307941d986dd1032392c35585b7002a48c48c047bd80822b2402083b300722ae43018abd08362b0c01e8ac70f7a19a49a78ac1246213e455f823306c11ef60208ab100722ae43018abd007a2b1c1d9841b0c822aec7bc87bd10fa26843ee936d157e0d841b19459045615942ad945b01c121f60208ab100722ae43018abd007a2b1c1d9841b15862aec3de8f79183621f45fc80410766106c0f28909100210cc248832d05e20bac704490980820ecc20d8cd7158521f660d8ab119ae2e7a3dec64107c648c4203900b1e5e156c55989a1066e112468288cd29a118ee1f184071e5e44e4559441b8b7a467484582698d561ab400a403d83ca01041d9880d10fa549a01dc1e521ed00e607792c12462134c2f84037947a2914526803b0072287401b8a41129e18ec4b2838b07220e541cb88c71432289450a8a11231a01045108a29280e181c5164037943a00dc5088397138500de50e8037146a00f41c58391072a28645128a150082106a01ec03b007a33fc51c86030c1a28b48d48a28806f287413487bd007600e401b88c5132e463451087d707060e2c1c883951432289450a8407186100de3de803b006e00f46258bd7192a1c8451c877d0eb61f243e183010e4e28541ca826a84d328743de803b006e00f42cd85bb0b7a28a44eb8c4b12122f5c4d78509192a) (ReplayFast.packedGroup 6 0x1cbe01b8f948e0b015c7cc46c980ae4102055c03700ae02aa363c0571b211a1e01b8f6a8c7700dc74845f7806e32222f6c03700ae3fba2e1c0571ea116ce02b89368b5b00dc7d04589806e39aa2a5c03700ae3a1229bc0371045147601b881c8a2f00dc02b8eca89bf00dc410448f806e206a20dc03700ae2e521b4c03700ae21321a8c057006e2122196c03700ae20aa18cc03700ae210a043c03700ae021a17fc05710510b2e02b8dce80cb015c03242c180ae2102157c05717750a7e02b8d1684c700dc02b88e082bf015c5cc412b8ed6024a094c4072905042608487dc814f029c5b34127a23e156caa040a796de1b945b78b0d16422b147af8af681430c64586409f9d5a2dca03fc72b0a2d00f65be8b0d16de2d9c57b86e51d0500e65ba8b6f16ce2b145be8af70efe091c22491ce80270ecc05387bd03ca144c02080390d4a004c20d923112ca0a7c7a0836306c2048c177851d1efa4f6a01cc3b3014e1ef401e81e50a2600e4020807f080e04ac04f8f790d92259439789c30ef61f5c4c78c1b288e0cb4248843308b2200400a877d273a392204fc0a7007a0ecc3de807f080e07942898039008202842db80310db61f5c34986ab1322263c00a8c1b08ae027c2488b5516fe503ca2a82bf29d10286053803d07661ef403f8407078207942898039008246cc4e187b50fae26444cb898f187236fc5eb8c1b013e54342cd812702522004a9480a1183e44f45b140a1806e27e45618b4f16da2d94a5280a08253259c3fe92a916c9049e20383b3100610cc382932907b1027e34986ad0d56200c00a82a3176901fe053803d0a26027c01c8041021a04a4918807f0fae263c5d4812712ca270c92882af1d763ad2095c03d03ca144c02083b30c762062093c6c70d9a206203fc039013e144c053803d024e04a4918804107661f5c03f812b0d2654347bc870480ff1f5c4c88c39024e3774aab807f28aa031c26f4129814e00f40f28513013e00e402085b7024e04a436d86930fae263c0958c1b1bba400ca2a412b9322263c4788c1b20062b245aa8b1116e6503ca2a8627066e0f0c9aa41298072027c28980a7007a07942db812700e601041d9810d0c8215946ee83e329ae47e44b2872f23120aba093cb77161e2dc45bf80c78892307a053c5130072098c09380a707c623e46ee92fe814f0ecc1b080a700e601041d980c7046e13549eb8a10818f029c2898263007201041d9822b040e031c8ed85f70d261f5c4c78c1b02be04a439783510b724cc2094c51d0a2e04ac2dc812882bf159c91040eb83b2041c09940c787660d8c103822b003e029c03881270a26027c01c804107660434063801b07be03ac15784e50a9503ae08682af09ca17fc09190330e5e0b2c3af9336818f043408394830a6e17fa053c1270766057c24780a703b21acc737812b06c5029e24781270766029c09980eb06c201d416382c1044e124438781bd02c216b435940a7891e0bfc093815f04c6144c34380410766041c3598e6f0b12048c28b83690b6601d405381931302132c06345b387660da4093806f058e0b04a2e84910b5b0f7c963448f85fe049c0af85130766152c2ff810706c60d84a2c80eb02460b041678233058e517428e849107be10ac99f42ff82be098c04f803900820ecc27284ef09e20bfc0ef807506c6253c1b042ff876604343878981055e0bfc083801508ae1254248832110210bfe09980eb0b59029e053823682bf123c0ef807504c600e402083b30fae263c60d815f002e204417f8693100610cc1b082c709250bfe2a5850b14361cba0afc1d9024e027c01c804107660434392832702be124c17f86b3002a152c22b853789ca0aba17fc4f10a960d84167885882bf0c9c01c812703b2027c02083b3021a1ecc23f87a902be152c359858f06c20b043a0415f8f521c9427284f1055e00540af829504b20bfa247c04107660d84a2c82c1059e08cc163872f0bda126a1a8c129059610cc40189c6859712543df84908253005c40881291005049e00983b3024e0d449188263053e170c247870f0a6e005416585130b66275c190849105fa4ad4382d23d00e916ce2e1923107660d8ca2c9305176d14de28986af0a6e5162247c263024e0d44918829f0b86144c1d9801f1302138428b85b3091d170e08386b10bfd16ce2d9858b142d123e2e1801513120c843dc849a853f027c01c80410766043427284ef00261c3c4c082af0e0a0a7a1a8c12704c6027c01c80410766043403983511022275ca6b8407091e139427782af0e1e004c4c0470f81c2131e0198132891f01c42ff92bd22ce2f1a1a8c0730766004c2dc8351080e1c14165829f297a145c2b2941a86a316e4009809f007201041d9810d06a204cc247851709ca13bc5f182ae891f041c263856727c90d462dc8013021a471c15784e50a2e15642b2938c855f015c01b87d71322265c4c78bd718362ea452582af066e2e7c527844904763dec2c080071d090abe5848b07273e2aca11dc057006e233c19b8b9f149e112475a90c31ef6160474280870172229c157412784c60ecc0ef81d9091e049c27783510256038438785b90476159c4c4470fa46216b603a822706c10d461d992ed03b2004c1a881df00820ecc278801506420d8c2fb91c7141e12244908f110c71049e009835103b20ecc09383210b5a))) (q (q (ReplayFast.packedGroup 6 0x2dc2361c6c308e205ec50e4e9f865e3e2a74dc087115d3a5e39284d70b7a3a44290822f00a13a468e888929d0b24cc99e4e7fa42a3ffc96b8f669b9b0edc6e64e7da05237ba73dc329254939e64c78ba918362644899823f047539de1178f8c9ce33c6400c4e6b95d650c4730c43f130d396e9c88ecf06a1393e18694f89c9b02c41bd4e498546464a71bc18f0dc5386e00a85b50d56467217dc01d00650be6a5083db07be0a748e1425984b2096c17c82fb1cd9385e29b88609c2700ac01385e69c1b1a5c60d88ef10060ba47538627034228f2704c0b302d6051a0a4c14910da106a6ffd05b0abe46c26f4c6e51869055e0ab83da9bab4e44174841a9b8337040e842438f0e090c6a74dd1990e37426e9c8410df937461a894ca9b830c6443d4da589861bf248dc5a700ca246a6bec6e52a6235725cac32f172a2f22179cc7b1b71095e17982568ddf1bbc24a4c639c1a1f8253ac8a10835294e06880d914e91e568a48d03134e188c45846b3963e0e4457a457187664bd2257c4af083a49249608a3a807300e4586427b9e0e09eca9f44b1883a49247478c3d096215c495c8df1053a48aca7684791cc6339a2b8ce8f0ec62e8c3b48e6901e251d423c8f4d1af64492258c671240a055452944afa49230f41048a3a890f3ffc9298c2484f71dfc2b842099d1e4924608827b090e37c434186710fda12bc1049388895f0a748da8a072a5a14e43ca427b9d1e304492484af257210346f886830ce2364c14e827b01c600cc1ec847f08f204ca13dc4c909de36c42f8827b18c64fdc28c44af9afa49246d28b0d16162c0c5888b050d2e2b948598f1f1611121e7478c1124921fe42f792b907c6032c1048303260d08261db8e8f095e1fe42f585ef090e309426684d90ab2038c3a181ed04121cb414144af876e36949248e8f0d0a37c43418d930fda0c8c25785e901c636c425880150d6646bc17b859f237604842ff44b1820e37540de84b10bfd36c62798e1a895f0c8c1db85f101d6058c77884d1095e1d0c0f6872d0fd60a0a6bec3c11b4a49246d883b7009e359c5d18d7d1b81373e0718033026937069028c6b184935f63418d9304f635f42f88135099200ca6bec0e309de35f26d8d2490605359e0768d669b4b19c482693a7240a14d46124d29819634a26cbc68518ed05963418df10ce248540b292869b271a0c6f8867105365502611c3a11845364639585b90a41359e1db92889acb1df464b4d5784ba1fac3c9873c9a5f013c1da80411a5e44ba6a2c04f076a34be7e790989a3f0b2c4574c238432308a68bc1ab036604da3d1c3f906ba414c06586fd096a1e8a689c69715d928fe520846e870f0864197838706aa374c6418755147d343696985b50b7654bc00a4d0b8f0a106a0acc159147d33e66c090711e39335e8e68800896312c466b4cf7855e1cba674c9c122ed335e279940a99830da4447824e99670e4c5e44cb194820a7a655cc2529cd327661292ba99131dcc3fd4c6d812e025427a801f04b9164e0de859298c742b435944bf8e52224c23b8c41097d315e0778df10fda3052618c24717f130561da927698231fa47268ba29817462c0644239a6d608e23b7c0ef076a08c41b245bfa40e3dfca1c85be8eaf451452e456f89b21dba2a1cda70a8615bc30782af0ead2fe66e18d49216d2fd6019813097e351d41d884d91ac92fb60b4846a97c703c467c8074978f44143884bc58e4a3e325e0c01f046d2eee3bf8997131e36fc60d8bb7a0da1e723b7c76f0e252ed610a83ff21812ece11182d69763446c62e4bad82f616ca5cecb7d16d6305c5b946498c5a18a43dc864905812e6673b8ac51ace2bda5cbc22b1f552e56a8488c0970335ec39e4a8d89be0da2544c3f7255d2a167098b3e95032fbc5d4931e942f24c44d389b50c4e18945278a1694fb0e1442188c312c929d6247829e94e30d4414f4a6da3a23eb403a4a69936a1f446ff42858602486424941f189b2486201bc03703e1015e02b828494cb015c5cb4a6180ae496252ec0571815296602b8e7e94ab00dc02b93bc94a3015c9564a4d80ae4ff2088c03700ae04423c1c03700ae1e0a524c0572371291e02b80371ff9291602b803721b9290602b803725dd28fe01b942e947b00dc02b8cc09473015c01b9298946b015c01b9502930f00dc02b8986945b015c01b950093f700dc02b89fa84c3015c1304345806e015c1a24a0b80ae282a514c0571d2d289601b80572179288601b805723e925d601b805712e9262e02b8037131524be02b8037125d287601b8d1e943700dc02b9094803300dc02b8018943300dc02b8f4a942f015ca1649db80ae276a0b4c03700ae05a250ac05725d5283e02b80371ff1275e02b8f889387015c730498980ae3bba4b3c0572281259601b80571ea5253e01b805717d90e6e01b805707351e9e01b87a69287015c8704937806e42d2490c0571759247e01b8057123d1d5e01b80570ead23e602b8037128520b601b80571059238602b80372909004602b801090b3015c01b8d0a909b015c01b9296909300dc02b8e9a9087015c01b8f62908300dc851482b806e015c9384829806e015c789482380ae4792410c057006e355a232c057006e119240ec0572401206e02b91fe903300dc02b91708f7f00dc02b8e7c8f7300dc74f47b380ae44223bdc0372191) (ReplayFast.packedGroup 6 0x34465a88b550866030456a86b50fae263c60d8ba910022bb41978bcd9ef638a408847f783c62e8a373c4572901179660f8b4c8b331d3c538437f8efe2d321bace7d0fed03065aa8aed1a7a2d4463280c082970ca41d88492818303043be8b9f1606101c7778b4f100210cc40794cf0296077454f83b30929052e7778b4f01821df43ff8693101e3d0459485bd1a22533a060c37f1dde2d3c7a28d3d16a21f5c4c88c390b322f341ba8a9f018216f479440c196a23d1469e87d7131e3bbc5a786b5132230e45e683750bca0f0454f846325a61d1c6c287df01821d6c5a540c182f631e41a189e91ea6083415c8943080630ac46b87cf0fa21ba4373886b091e052c07d93ed01813d4e5f48b4c979b0f8c91887df0b761d1c96945999ea63bbc5a783290b320154190832716a234f43eb898f101e1ad42da85bb002a48c403a81dd215617940a68bcc9ea73bbc5a7832104d216645948b51233a184c54f4cd38ea60aba2ccceef169e0c84193880f0b7a09a437081e303ba01d400a852f09e216621bfcb511dde2d3c2288803034e20043be81951a7a1f5c4c78ba91d6a0dfc581823d1ea6005422b82a319a53d4e7778b4f08a2200c04c81a71a7a3ad4581840706fe20043be880f169a091c55d832901e634347a8c1e304fd3bbe7778b4c9e9b15cc47c4eef95da2d445aa8f451a7a1f5c4c78c1b09f22d2c7768eef16053d1622e8b528bcb2c0c5d48c1b16a2179419b90c29e83184c5a84a6d8cf201cc53692210bd53ca63098b289a7b2d447a28f291e8234f459c8b5115da0e5c4828a9e9887310c1d64f4b86be17ba752c1e5014648c49604d3d9e5234f47528b169e832d447a08f4595760e545764f4196922d4477d8b4916a2553c7948b4916a234bc7634f3b8dca026c51c4d459a8a44ba794cf2915a93cc637d8f2d869a1f7a794cb511e3f0e2c5764f19865253aa6eccdd906d13c4e045833906f13bbe7778a9f280e34f459c4eef96a2184c3058b291672135c775cff31ce64952773cb510fae264461c89e90efe1f74609854d17593b1e3088a9e82d32d445aa83c108c653c476e8db507ca0e747608c5f029205a4235414987ca0cc447588e91172233c1ab83c7262e0b8c0d180b302d605220b4cb5116aa0f0423194f11dba317c6da83e5073a274c763816911d211a416e811082d30f941988c83119e0d5c1e3931702360b8c0b44edd873a3192763c6bf1d8d349e6938b389d9722a41894ec796a20e743eb8b03131e306c7608b549d630aec52e4d8b8dda137a36bcb5116aa263c60d8ba9065e430c9ea8b17169a264461c8dc7132e2f5c62589e90c0e182c36b8abb176a091c4ca8351106e22a414f804b218e40ba36bc98f18362d445aa87d917524f5419790c30c060444219860b153e2d240f2860716522d344c88c391b8e320c4f4825f076e387c9bb8e0701f22d3c065808d218e44f47f2835904961b5a4b2ca551172230c6c585d712c93ab65a887d71d4b2d446e4c39115d934f65a886070c1634a65948013153d349e3058a9e825f0edc06f812e99f32bdc575860b152930de1d891ee980317ac2f784d301ce01d24a0c65112812fde26c9219195912de25b86f8975730dc28a4445888a4f7a4a0c931134e2502524cbf70f7110ee126843b06f1291e4cd8833131e2ea421e93f508d528763cc8783033711a40cd8470937f2ce432f865d187227a44898a610fbd1b5e36b82c09273263c60d843f18be482437a935511f70da419d874d90ca03fa37ac3a7048e1f5c5d5915e8d870ff49f74025804a00a4136466583a211c232bc3ab1e590b864c882e110422b522f2ca9f16060e5c224833717a604421ccc391065e26446418357133620cc4c78ba91b5a34c423982c10162300204ec391087e027435b8cca813b26ec4199044805b2dbc12f834308c600b464189911dcd00b604e85550e8e00b43cb8b6304320e6432089f50fae19944c88b7118f21b0c59f915d0bca2d6440487fb07c6414c4df45e58432195c52485e5148d1b0e3fc83e320a60d7469486fc8ccb0e643eb8991190631e410c864113ea0fe43aa835520a60d7419983350dfa032c0bc8a1b096a17d459f409d805a19045b1825f0686118c04e8665190626447738b6e8ccb08641cc905311da2dba04ec3e307f202745b8402d96c608641cc825f13ea2db418786650d8615345b787d71322265c4cd8c791906312c419905d1fd609b4016817b00ca23ec3a688ed1e3a1f4437385070dea130a3a6c25f073208642a687d71322320c4cd883318f241744cb8c4b1fd600b4aa1874c805b118c016474d8e8e40ac5b846c387321b0c641899120bd1b0e361866516da0c3c5b18219073219043a687a119f225ec25a8d4d0df61f4437a83591f222cfa3a6c2190732097c32084630e8e1d242aa874d16e228744bd88991fd61fe41f1802d805a24e250ec30f04320e6412f864108c61e7c6c087470aaa1d345b787d7132e312c7f58f591a7a24e64fa8dc906ba00bc0b88253111e0b02361c39911d6319c82f4665865e0e641a1864116da0c3c12f89f516de3b8c4c88997133631e46418dbf10663b4450e8b630432550c6118d7716e20f8c3328d271b0119960bc854d0d86019414f89390cca45742f28dd2943b0d0c5b68b6f04be3b8c4cd88330c82287476e843f16e528761f183f91ffe)) (q (ReplayFast.packedGroup 6 0x2a7c55d8ad5083a088c2b840318062232c5a64965841a08b437d8def0e8e0dda2f2c0cb182900c65768b4f12ca2b545aa85e516a2181c5948031162e182c54f8ead133620cc4c78ba918360e4435a843f19962d34904811113a6069c23786f522be0c0455d823d076a403a4b2c031162e2d3c0b48b0312ca440c5a9496580622c5c5a883910bca27a45aa8965169917962f28b5492d7446c26c871106be17ca2f2c5e515d924ee510871e8bf70c3c78e82191b7a36022f2cb510bf600c458b843f072217922fdc031162e2d3c2fd8b5322062c0c0b4906b15a917ee0188b1716a22ce41c88b4f130e474449d8fd3132230e421f898f183627a4633892f15aa20043be85fb12d61f743a385ef23a203c403a8e150b76023c2998b8f0ad525ae0188b1707f62ce48e886b513d22eb42a0916b00e917ee5a88031162e10fc1c886b513d225ac4c8899b0bf630e441991450fbd24ee5a88031162e10fc1c886b513d22c0c49d833707d21f5c4c885fb1872233c7f8498780622c5c4df83e9130e2c0a4dfc9bf05522d440188b17087e0e4435a89e90fae17ee4c88d71187217ec2d949878062261a5dbc29d14274e5439e49bf80622c5c49d896b130f0f8c946829d272925ae5a883911bb924ee5a88031162e0e446718b02919700c44258b54911747443fb484b96a22c5c5768391100f1f5c4c78c1b26151fde4038c008f771ca473b46d3900e0eb2367c32d20591b3690980e28cff1f1436687c6883f358c5a842e1936a319c78f40c187f2261c197888a80632d44018877d01821a4c5aa8d3d190103060608b5484cf1d3c2b940c184ce107c5a98b4f0cfe1d443a782e1169a34f41338b4f16a200c43be80c115aa118c4f48c1f0fae32046ee81a9132e263c2008dbf17ae306c157829f11562bb4227872f06a21e7c4ca824709d10b86367841f16a619fc0608267169e1d245a582e10e9e1d4435a89e90c821b4c2e885b310e6059c36b807324a91b5ea4d952c8da7107c5a9867f1e3e099c5a7874f0ea227a459c865f053e1f6c0608ad51a7a264464186d306ae176c59c80c115aa34f4641835701a20d544f48913137e083c24786eb16991b4e0608ad5065e2bb2170cd3d169e2d444f48b0305c21f5a20fcb51101a107c0f28a9f0c163a3c59c441f901a1b3c13380c1083e4454702441f96a21b4c33d841f1a4d1b4e40686dc8d9f2d440608ad50e8e19fc5a9880d0d9e3f4c1d083a315762a7c0f2841f0db91b3e3a3867f16a61fdc3a3867f16a620341338b4f00621df44cb8dbf256e284c36f467f84ce2d3c018877d01822b5435a8d3d16a236143eb8991132e263c61c8dbf18363f943ef84010dad099e133867e8d03203c4258caa8cff2d445a580310efa1ad469e8b550fae32044cb898f17ae306c5a6880103521b94044809b11f114e6194896a890b3ad45e980fb02bd0dd619790c284cf203c018877d16a2030456a899f299e2d4c5aa81dd1a7a1f5c64089910d26001458187b10dc100c60608ad50d0200c45a7826716a60dd4242875b1e3e26440028b03195a0f6429c873a890b030456a826716a61a040188b4f1696121478f8991000a2c0c1ba880f0cfe0f6436782a3053a16d42dd80151cae01d2367c7c30f920ca4398467f81822b543408031169e099c5a9848516523c7c4c88c3906ea345463c880f0d6a27a43a3827f0fbe1f740f1849706522aec10c890b1e8e2eb2242c37500622d3c1338b531a7a203c34080c115aa16f42ee8abb043212144c88997000a312c581867f0d9e125c1808265169a091c57646cf80622d3c2de880f03c6077413f80151eae01d42978df88cff203c19093931ea24b4a242c0c115aa3b645a8437584ce2d4c0188b4f01822b541ba85bb24320dfe581800513223c7a1bac3e300622d3c40783750e8e402c1bf8b4b18f6078c371437f80622d3c3408b5106fe2aec9bb85dd1e522a7a1bfc26716a634f40608ad5043229ba1bac3e300622d3c1338b531a7a203c5a887c9090a377432086e284cf1a040188b4f04ce203c33f837506fe1b3c3dd849686eb19fc0188b4f101e0dd233fc031169e203c612867f0b761dcc3e484850dc5099e4078267184a19fc2dd87730dbe12143e44267901e099c1bf8c770f7638721bfc5bb101e418c65587c12865099e4078e7d0ff6099c63b40319e8a030456a89e916aa3c7c4c882e11872320c581837f1fca00c21bfcd3d02ce10043f087df1b8e05e43a3874916720d745a5820d0e2224d49bf40318da61a040608ad513d23c7c4c88997131e0b8461c8dbf18362ea45818e6d06fe1d1c39d873d05462edc01887e107c614e61ed807b85460a7403d80150a5e14e4465403193d21d3c14f893b055e1ad43208031010a1a841744031883615b40188014976f2d449ea8aec86ff30e435a87df0fba0dfc36bcb511a7a27a43ff88011a222edc36b4d119a7a19747738b4c8daf0abc3978c128da7030456a845d16a63c7c68886d316a22d5478f8d3d0b36118c5a684f90efe2d2c60987470e7616142ab853f10e62ce436b8aec9e3f2d4469e87d69a232d345aa845d16a603044f482e11606265c6df859b0d021dfc3cd879f0e8e0c0439d873d0aae0a7490c8e1d00e905be4068c252676124c0f1816e8d032d440608ad51e3e344220fc80d0cf61a046f7867f083e51ea777cf7b0221) (ReplayFast.packedGroup 6 0x2ce6592839115f527a61d48aac90572e342b2882b1d16439488d91e284f72c9458e8b1f15ce2c84a7d8c1f24522e0c722925b0ede495a093cafb16fe2ce45bc8c3d164a2ab45be839116922dac0938ae3065e3f7c4c88c8304f6032c0768c2306b20d5c63b8ac9041a0f8c3fc89e91be109ee5bf8b3916f217bc6cb8b7f0bde37c464794e50be1049e5a49103187a44bc5c68413105603bc09386710d0637c434294531af64aac45f939500ee3ddc0b0901104f52d265be910316c21db46dc869496732ab45bf8b7d0f2e2bec5a4931316712d26a03929312e12ce65718797155a2dfc1978b390cf608244b84b3996fa17bc06580ed2a163e92594c8131bfd1bbe19b908714ad192637784988c8b19243228628962f23ac4da90cd08de317c9c88dc092731a646a542ef808e40ba13bc27705dd21be8e280fe870b0cbc1c28ccb254649ac6ac89b5136627f40fe88b911e2189c31280b9033e12a426f886f1c1224e40a3458b8b2e162c36d4b038ad23eb2576c73b171e14cc5178074886306442184ad5a236503255dce3f00e92a7e1988143116234aa2f6c02700520d72054c98f183602a444086e516e64cb461940a9933620cc4c78c1b1322320c2e287b90b961734456851d0a6e21842f68b11164a0f940548357039a072c06e45ed8d2e30cc3ff932d0f1237542f68afc93d3105414e896a8fef37c43fb46cd8d9a17ba4dfc20d1df9261e1ce90c492d70c94169493f9de60a7a49cc3f706ad232e10c88ed18460d540bb8a0a90970abc89f44678eb61cf46dc841f8e763f8c94541698aa62622055c0bb0a9500c65a68b5100622d2430880ab162e2d540b48ad5083e263c60d8e0f08ce2aec49c8aec88cf2d440188b4901562c5c5aa898f1836383c9048ea706a222a44cd88331322320c0b48ad5073a097c576944310960cbc6658dad0626331220fcb5101563ba458b416996a200c45a481691d8d02d605a8e4c82d32d440188b491df62d440188b4901562c5c5aa944315da0e440868169160644bc5c68565223620ac55d8f1f083e1a6c49c8b4c82d32d440558b171b9202ac58b8b5100622d240b48ad516aa180c306861116722ca454f8d2f157601a473c8aec847710e43bd846710da0abc1558fe6800f317c19b823b000e152a415c0ef261d1b5e3fc809181220f62294c33509bd02ae0558b4c86ff1a6ca8287fe840f42e41e740ab96a200c45a48efb01562d4c61e8b51040e00c45a482091d8d0b8638e87210dd613aa16dc319127d042e15b83108157081c56a837f0062081c56a8b4913d22d5478f8991132e263c61c8bd7183638c475380ab1696345451c8e2715d902ae0858b39015600c45a48b510c1a224c59440ab8c82042c59c80ab169e081c56a8aed16aa00c45a482db05c2389a16dc03116922d443068b291e3e00c45a489e91322265c4c78c3917ae306c71887dd0fc23a9c3a383ff1b7228e45a5410b80624002055c03116a22d2477d80ab0efe2d52055c0ab04be2d441038ad51a7a00c43eb898f1836265c6df89911872118c5a4810b090e3f9416d85290e8e1d245a591ab2a9d121e2d18fba85b727a44e182db10022d52085c03116921e7477287470e922ca48d58b4a81570f0455d8aed16a2081c56a8d3d00621f5c4c78ba9132e2f5c4c88c8308c62d244f4832f048e02ac5da837906fa2d2c0d2810b04c638ec62886eb091a20ac3a3874f0582137c05780b109a2403222dc44f22a10f46203836706c60ec411b427b87be1d040a8827e840f00c45a48b510c1a18446944165883a436a093c68502c9042e093843300622d245aa8207054a042c5a98f1f1322263c61c8c1b100246143be873d0e8e1adc3ee410b840e042c13d8b4a82172d34103896b131e306c4cb8bd717860a945aa8127086600c44df8b4f1006205c64c869308b212c410484e5021617fa13dc1270ec6364c1e885ea840f2d540938433169a2d4458184871696081c5a9827b136a319c465427b969a049c2198b551606121c5a5820716a600c4401880104f630f422d420796a200c45a489e91a7a107c3eb869b0d3226444cb898f18722f5c60d903d130d049e5a6803116922d444f481271696081c5a98d3d0fae26444cb898f18722f5c60d8b551d4e1b5c56a8c01160640c4868903d147130065aa8e6d054a1df486b944310011b5e5a88d3d0fae263c60d803116923a9c4cb8bd7132230e44f48d15000a38c45818a390d364612103c96b131e306c1038b55169a2bb44df8b4f1dda1b5c58149bf8eba364c3a1873d0b2254da4b5cb511197232c3eb46d79cda32b46d58e93082e006a103cb55169a2d441468207054a2c0c14d8df10dae2c5c61e8b4f11963f2c60f48cb91962bb236bcb5500622d44231816915aa440440b875d0ff20f8c36b838307520d940778a9e8daf10e40188b4916a21f5c4c8898f119e306c1e38ec1066e344a364c763137d049e00f8b51090e2c0c73682a5195a36ac1f181830036423436b8e93024e01cc4b58e2515aa08348608aec890f2d543648b53058a121c4dfcd9304562ee426c8efc890f2d543648b53058a364c56a8169090e2c5a364cb511a7a411c69e8b51169a00c45a489e91872001456a87d7131e306c5d490d11d4e527c1a886c9169e1d6c65f8abb141a2bb24c3cc39206228e2465cb5107220e5c1ca838b162e)))) (q (q (q (ReplayFast.packedGroup 6 0x54f428f82870a4201d411284ad01bd366e4068def0dc5143e14484990e5220348ba427787062e64027934503ca04e467581b915e6143c7d0851f0a32366c68987290d5609a48ba8a77063a203494882769f432e649a283830b6e16c400a831d1a2629dc13bc28905021ca494e9175101a09da6cdc04f2a1a147c28c818f0bd21ca400e89568a1f2e640278383268a079467581b915e613bc27885f90066005453b831d1b36344c14482250a1e45d440686e09f3346945cc93451cae42bc365859303e91dce405832921f61dcc63b8c251b993e560aa8030825f013c265812f18113006333889287430d0c1d08fa28e132dec6008c808527023c7f987090526495218fc727063e1f127c8c0f70c711e9e86c87a69f1701cc03786889f1313d44be951f0be208cc6a04f818cd219b403a4539901e14e27bec6e7092925fe023839304d51f36407897f0f9a1b9ca194f798c122aa26d9c5bd1b653dd649281710bcd3dbe91885bb23393dae1c48aa89ecb1a4c31c4f63827618e26b9c32f041a07942f585f123a2032c6b98359086622d45d48bc89ebf078c36e4f598c0a2d727a9cdb90e4e0ca4aa5870a9ea32e342688b8d225e159430c9349030a08ac4994f4586c60d9c11883be9e83132c4c1812f83be04ba792cac515ee449c1238f249e5348443f9867524293c9657b8b21071a353a78fc4d10e153c3e1f183f90ff22dea773c6771dcd28be26b85eb265628bca8e8f0100e618622dfc4d925a21c1c11985be9df7547c0474ef18fa61a5c88687fe9dcf19d403a4ec79c1e317c20d4ead93fa106c53282af04263d9274bc6b10d5e0052748c7f30fe219d4612483595ee11241e08b21106a33d20dbc1b702c53a2e31b9381006126c656f8af7268a26c2742caf70d2e2c844fe8adf268a49ac0008a8903971ee416041c5839607145384df591e2233c6fa81412605336e2758bc591fe240c28e824906591dc630684c285e71dc466d82f28ee33a5c7488771178939f632685c522b139e638587110e52270273bc84d26a930b656b8adf0c0618346164e57a34a4ddc5cc4b858b8a424c797438d970a2bdc1c68ac499bf0edc24d818d02652fbe3ce854f0f3d2d560f0866d0db513a629d8636862f13a418b405d80be0172000c33300012d2e3e98b5493273334a144967a58a2d9a347cd5516951a3603792468c33186434646898c321a3a31ec6190d11006e30c801a82c318640b0453f8c3214fa0b1c61902c500c631e80308c6f18dc01846398c7200c207bc0f70061054e0a980308cdf19bc01846738ce600c233bc677006118ce31980308c6b18d4018414f829e00c20aac1550061056e0ad80308ce319c401846758cea00c2358c6b100611aa635480308d4f1a9c01846a58d4a00c2336c66d006119ae33580308cd319a401846678cce00c229dc53b00611abe35780308a7b14f401845358a6a00c2130c5611325017602e8260804b00944b3438789f20e1a53ec43f14f90906005824094530ed466f4001800228a2138cbef04e10dd61c583748487113c1214dffa02637fa522d0f514893936326944e8aeb15d45864c31871a30c23e5c80f0f95273e03889ce9c8b3c945bd4e3fa7562b7a70ec2d11e1d38269c78b429c0b4b945bd40118022398264ec7272705294e0398c9c90b7009c52941818aa606021cec39d10b501dea418076950f20345434c098e52302250dc02b143528560148a149be701cc9554dc9a5fe2dea6ded2df16f929860148a609b3f02549714d81a01649326b1c729223117f61d885fc8637115c18d4d59a7962dea03dc2a500f51ace3598b749aa71a0c63541f7857607da69ec76727d534be7918b749a57367c5864c45988a2b7a694cdf3166531c66388b429a4f4e945864d13a6262df2688d37b161933369d78b7c946728cc5b34cc589963332655cb13191f183458c463f8c7e00c2623c72b0e522ef2616cad31b722b42600cae116f60e745914b4996ea2d747728b32904b375c9a28b0d16ba2b7c5908af71abe0f949518d59136626ec467883326320f1c544846901720aac0fcc1f9104924ce0198b48906b0f949d84003949e000c4d94575961233fc583446d8bd612d48b24431a6aa2b921e9c223279d085e231879716ba2dec5a18b7d0caa2dbc10b8b0d286e38cc21c83e9189a16043c586bf0d36269c4d089ad06a2230c46688331152028428a846d23220f1a10bcb4316ba2dbc3178b7b08c61e5c10b803116fa0f4c6e18af687a72df434b85c5078219544fe8463136a26cc61c88f10fc2458c250862707c60fec1e586e502760f6c14f88b118ba21ac05e8147032a117a10bcb5d16f62d0c32a8b7d07a6198c3f089a1183610c410b912724dd10c634994bd1aa6461440182a301ee464a1e9c93307a6354c07b80e11de10f4e49982171d0a533c8b483d2842f30042ba933d106a085c8b4843107b515d66aa8e15054a4a340aa857507bd085e99e883522d210c410b4c019d0a24cc8b488350c7e14d4a64911b042d20d60aa883501ed085e6238c5d185a085c00a43d3a45a056c1e982169707383c174835096ab189431581a322fd2d4e1258e3b19fe15fc3c74b51828e18a25a7c5230c5120ae415912e871f48a457b838f16412d3618984df11592d2e39e807b0e752d2606f80c8906b4ad441a4217837a06e431f82170191) (ReplayFast.packedGroup 6 0x2fec4088b5d16f62dd4689813315be0cbc0f78b99268a0e0c7138ceb063a00546db8d81092a373422491d5161937365ae88030d261a5c846814f0c7136de3a384330dce200c4008c5f161a1a5c3c3831908360fbc6e2932320fa423443888a1134e3e6c0b388b91e4e0d6a675cb5d0936126480582d108661b9c401842f0d261a5c0c1863897f71d8c5bd8b751a2604cc56f8389155207bc3a38b99268a0e0c0f28bfb002a0c746db89b31b9a12442198cea9b9b0e0c9a2874715be1d8c5bd813307122aa40f281ef17f600545cc831d1b6e26cc5ba8d131b9a2c34737c44919d537368ea93449b6f30e400287df161a0f8c22b849099d740244004bfba11a4d141c1813315be0e2455481e5173207bc04a826912c642140754963820e390a355c04f0e5214822d8c32305a24a920f7c75b02662e649a283831a2607bc2d88adf07122aa43558b330e5246f463887630d6a1d1c5bd88111516268460d908d03be258c4018a4f08662c34205849492c71a4c34b853b1c0e063c31b46ab826616c456f83890eb62dd40f786b51a261d1c9a28383211a1d8c5bd88110d561a4c34b853b0c7e061431b46ab8b4a059c2b684630d561e1c4b187dd134226ac60d89491c4e277e2d686c492c71904323853b1f2a00c496389628d5752d46c387ff0a7619044d980051f2a2c322d8c1ef1a2e42348d28ceb03df04cc0f791a507162b5c2d8908d0d0301bc4ef45b187064d145cc813303de0e2c56b91a503ca31c4846839d0843181c694439d809e1ca42d88e071cde2fea0f7d08d16ba1d6c5ba874700de07bc180934516ba267c5bd813315be0e245548d1316de1dfc5d7889518e246b44d48dbf0f3907be0998adf07122aa45cc934503de203413bc4211b9907be3ad8b750e8e2dec1c19345026601c456f838915520794689816f0d5607945b7877f100236dc668416f886611242489219161904ce57d816f1a522bdc3068af703de2be45cc827702662bd49a28329159646941c18aef073a203ca758539086648645728005136620043be875b2aa107be5cc813315ea4d14194816f1a522bdc56591a507063ee4577839d03ca1a04a75413395ee05bc694936515f604cc0f7946d1001368603a859182aa18e20f7c1ef15f22bdc8d2934503ca05bc694827715962e641c189b3000a181c5728aeb0f4a22542cf86e70d1a164449a41efa68a267c13b413384ee4d14099899f1f7504ce0b78d2915ee4d9457c84330f2e04cc0f74baf9f02112e29d86a70c6d07be57b91a5268a079413b816f1a522b2c5cc83830c0e2bac44a8d1300e6167c90c8ae5000a26cc801413395ee46949a281e515f210cc0b78d290f2e09dc3788acb07462e6412f83830d2606a43038aeb1a2622541548073045e167c1f1921905a20b0c6eb8ae52a3e112c5d78a5f0c82199c2f48da10d3a04cc4d389a1010e0c6401988b9119a2224453886103de087c7da905506b5297e36d85c10b0a162c3a047a58812102c92a44ff89fe1c8213bcaf7234a4d147dd81e504ee2e643d2880d254a0c8c18e8def14bd1e963d292329b9f1a6c34c87fd0f3e0adc8368e9b062d1e960b78d2915ee46941c18277268a2e6419494eb26c91dce29a863684ef2bdc78d8acb234a2e649a283e30ee61e9457a832915e61b946e78aef073a079440784331a261a0457c82770c8209843f08c7d243226843c58dd715ca306c466888110060f240d18623022109de40781e5159609dc349921c84ef10cc4018a5f1366115c13b4681901e3094210840d18ee53d42dd92c724ba530c3404fbf8c0231c2543c60718e11e963b9816f0f2e1cb23b9c773246605bc6948af7268a30943d294f526c91e960b78d2915ee46949a286070c1a2bac57785eb03ca2034948477382de34a457b91a5268a2e643d28773184a16ec9b247a597324d141948af7159646941c18af91b9e2bbc1ce81e5101e1e9421986e71a262b94543800513664fcc4014fbb9b9e2bba7dcc60d15ed2a1e1f18641150e402c57c926f0f893eb622e93449f43123c5054dcf95ee05bc68bc60d1a51297e13486dc8ac3274c2d6450f8842260a0b7c56115ee143c8d2816f15de2e649a28a5f1e361ca48de82549397041c0ec89cb1a2e1ac40df4a5f95de2bdc3789233184a180c6a98aea8ac3143c57b91a502de2bbc9a28a5f03be1584919820915ee46940b7825515dd15868d28b99009e4d146b18729181201d429085611126095252fc50f1f4248cc6e78af7234a2e6402793450706390c09c8fad05f7297c17d4fad95ee143c8d28fa384124d127d0cdcf15ee46945cc804f268a0e0c3948c090e6a390c2c392749b9f2bdc8d2816f15de33ae5cc93451ace0952662c13911fa00c421591470a31143e9a28b9915ee46941c1816f0e5607d4027832905160814287455183ea1cac19485508a1f2bbc0278af70c062bac45e8dce84ef001457242558c0631c20b7cafb15ee3e842d88f9904ee2e64027934519d607941c1816f020e2bcc00a831d0a1d05be5cc934507062bdc7cc82771f4216dc0b785b1009e33ac93a8255246633140194fa1a34a3e6413b8b99009e4d1467581e50706344c7d08fa3063a095424c8af3006620348ba8cc589de33127d1c269009e079409c950d0dc2063c406825d2466489452f4fa195e6013c0f281390a1e0c8c6cd91750e52)) (q (ReplayFast.packedGroup 6 0x2ccc5ae85a516f627f41c4838b0c82195432c8b4304420abc7f289a1183640243ff422196ea2ccc5ae85a516f610844d989b7000a36fc58690091d321e7c5b3830110e617ac2f784d901da038c03a92190441131e3c38d0a884345547138d0b0ffd0e2e1c486c51922251c4a287870f0a30e460d8fe50fba389c2cc43899c62196c6c1431f90222d745998b7503820e240ba86bf063d0e265ae8b7b16ea27f4086846307121aec34d86990b5a1e1c2278cd10e9e1d4452c438990222d745998b7503821b0418fcb6f0efe4c543ff83e3136e126c6df83011dc9095678f8ddf01c6131a0b7c80d254a1fec1918dee812b05bc1f18b9902660e2c033831d268a0e0c04a8255177a0c7c63886030c0e2b5c69481e5101a387c70387fb031e0bea18fc1330716025412a8421177909565cc813307160c749a2831f0b6201d412a8d6701da34a4306924b15ad0956099838b04aa2e6404a838884ab0c7c2d8807502660e2c0b783e3268a267c7ff8ad70d0a09522d8c31f02660e2c0b783e3268a16c44cf8fff15ae37c412a45b1973204cc1c580950b620e2663886030c0e2b5c6948729071116c6099838b17320c7c15884d91a5217ac30691d115ad0c7e5cc8133071602540b783e300ce0c749a283830646358c1178d2905a6088414e860718e21084a8f80e30c1a0c7c0f28ad6863f126c24882f508c206e49208810812b2e64099838b02de0f8c1c1831d268a0ca4a758ad704aa2e640b783e307060c749a2832929d602520f5c73b251a14d403a416f82660e2c571816f03d60c7c04a8f6c863f05bc18e81eb17320c7c9a283290efa0e0c0f294eb014653044a68074863f07ac099838b1eda2b8a0f5c16f173204cc1c5842103d60c7c56b860d1a520ac45de431f83d605bc2108b9902660e2c570831d268a0e0c0f285b1063e34a44498bbc863f0e0c9a28b9902660e2c0b7842115c20c740f285b103d6340427b85f504d21a0418f45b195c6474419185b08beb0c749a281e500ce1b6c2cd84830e923c6c44a88730bde01cc071829b14bd16c632091d11a0a31f456684330812124218fc31d268a0794099838b15c605bc2108ae107060c7c32091d11a0a0c6c566431f82de04cc1c58ae308422b8427b831d268a07940f58d0107060c7c03988951e361d243ef8563890626842cd842f983630fc36d431f85aa02644e880750b820aa418d86db1bae2b3434986a50892293c68292690ca619444d9829f119e227c6fe83c71e0a18848bc41eb82de10845cc813307162b8c5708067063a4d141c18329012a3e6472b880f03ca53ac21980a3243231f432094c10bd61b74217826905860bf418f901f0e8102565cc9345065204cc1c5831d15ae1834694872b03ea359c45e8ffb0226081404a803301c607aa210d345187a0e767d1831c82df04cc1c5816f15c231c42b19344821716940858ee487130c749a28b9902660e2c63883830c0e34a40f28e071c3e0bec09c839d177905be18e934502660e2c12a8ad703ca2e643ec816f18e20e0c3038d291c3e381c17d8bbd188e0b3e1ce813882df31c4099838b02de3a320f7cf631bf905be6388f990841019e18e813317324d141c181ef00ce0ca4145816f1a520e2c1678ad7101e16c41c48a86859f05bc5cc9345063a019c0f7838306520a2c68b42778df21c0437482b9142905be1678b5d268a2e6418e8067070607bc194828b16663efc9a28b99063a019c13b82cf1a262d745bd8adf070607bc194828b0e8e04cc3af827f03be03b40b785f524d2200c1f183ef13662c349278673032517d634986970ce63da431b42cf863a0e0c9a28b9903de3c6c033813315be0cbc167880f0b620e24638832929d6402c0f28747236e1a945b785c50dca3b521c4c1e501461a0403a42cf87062e6418e81ef00ce4d14194828b096a472c167880f03ca53ac2d880a320163aac03a4277865231dc4058276859f0c7403384b503de0e0c5cc934506520a2c8e5838916f62d743a381330ebe09fc68981df01da05bc2fa86410ce61f7434b8fc68517013c395883d059e0a2a1c4cd970bd50c7609991a51ed62b7a033d34500ce07bc18e838923960824980438983de0c7478d8d070711273e63c89ce97f726d44d98d4d139f30e479687008713344c0f78067063a2ccc0998b751e361d1c5cc825f268a1be44a98bcb18f2306c4d4897922aa273c5ae83892601273e5ba8adf13fa118c2d286010f422d0c1048b7b1a2a0f2c71889c2871307943b583888bf31e1c1884067863a07bc9a2806708ba4c02033d345173204cc0f78f1b063a344c9808b7515be0e0c5d180671ace31c44e786770bf1273e5ae832f0b8a1a5c5b789638dca1dfc75945f99ace077c02781931c86331484885f90c711cd663c8c391e610c760f7813307162ef418e8b9902660e2c9a28ba31ace31c42b1c45d1d19064e0aa94a10326037c29e8030863b04cc1c58d2928c23eb418e43899bde20346cd89cf0ac601d218ec13307162ef40f7c1ef18e204cc18e838b234a2e649a2908d1ace34a4306868115ad07be18e8b99234a07bc9a283830ba242340ef86071a521ca409cc04f1c86258c09c801505f6063439a431d8eb604cc56f838915524d1418e81df21190c763b18bfb10222dec56f81ef0e8e4d141c1831d136630e400287df161a0f8c7be431d8ec6) (ReplayFast.packedGroup 6 0xd344da41bb865206ec3e3434d914a1b943a988b11c76072a12ac72704a9076602d8b5d16f61df4a67879103be07640838b0d0dce12441f1834d037e056c323869726290d365ae8b7b0d261ac432393148377016c5bd832915be3f8c1a680710b5e06ec5868d3503bd06ee19486e71bf2533c3d781ba869b3f8c7bf87af0e75080e5cc934502de019c18e855103ea1fac39e41df800a463a09cc72b1ac646a403a81df027105be04a8b7d012a05bc5bd831d17320e740278067268a0e0c1018693069a19041a78729194231c432a864d16ba17d40f28e1f212218e21a7c09502de4c021a6c09502de4c04101816f073a0254033831d02662e649a28729194231c43948ca11ac61bc45bd8b75009e13dc56f89fd07062dbc3bf89eb161a0d344008433069e2d7440886970912077c60480750b0e166629a940a89131254205859e869f1ca46508d63009e0794a9e82cf00e90d3619789b51366229461c8fe51b8e431c3f0829f05820d3c7018e59098a49fc3e7863b04961c8a101c09502de2dec5ba839d09ee04cc56f832f13fa0c745cc930116de1bc4158877f18e21ffc4da89b3114a30e40028fe51b8e431c14f82ff0582227c701892b1cb212245ae8655262a0d3c1a684c50f9e171c31d824b04061c8c148808509d5131649288b1098a179a244c10d0d6a185a0b7c067268a1224612816f0ff111fe2e2896282df4d1418e82091a2631c42ce8f1b268a1224612809517320c74033839d02de2d740278b7502662b7c19789fd0706166433b80750646167c5b785a10efe1b94319869b0d321fcc23f94a9161a2e7c4da88a51162206c64946339732122433b807500ce4d141c1831d073a013c191859d0b42294c1068f1b012a2dbc3728b750efe272c31987ff136a35348d3463380ce4d1404a803d0c66531400a46a1a98a158a319c67700ea02642b145998c7a077c2cc459da68a12246128b99063a0e741c18d6300ea077c7ff8599831e381a244c59d268a166418e8b99073a019c1c180711aa6167c24487f88b431fac4ce459f809e4584721459da68a344c04a8b99063a019c1ce816f16ba2dd40998adf065e1a0c33a856518e2171434b8b6f12c638645b345998b321a0c63886750b8a1594038859d012a4d145cc831d00ce0e740b78b5d1a261a5c70c803c8b3b4d1420688448b333a1c9a2416f901a05bca7a8e4b0b6e30921cec09500920e747d68b5c873b012404a8599073a2d0a2ccc09506d9158e14e91b50dce18cca1545099dfe00c227fc53b0dcd120e5ae836d8c022cca188ce3b05b21bac26f42d99c761c7438d824d144108860a18141028a0abc16087831c76137c37584e70e35012604a8b751a26402416c8641063a4d1411081e51a2602545bd8b3316ea2b7c188804907fe3f943a8856280930c749a28d13012a2dec56f806717320e0c02489b3000a2c342fa86810c9a22545a140498c820c749a281e5012a2dec033813317320e0c8aa87ff10022e7c3498451161a35fc21984830d6a27f4086825f08c60db4024448383ca150432e921916860dbe2cf889486db194c2fa404993861b1c157879f1072106c4bd80490d3a241c28485df0b650c4616c831d268a08840f286b51a2602545bd8b3316ea04cc56f832f13fa2e6412f84631e361d2418884830f360d3c1a683ff080225ec4bc89771b7e35344e7873518363d1c4ff84bd0f9e1ba43ff8801175a0b0430f836f108e137a188cb7b0e92190459989fd0b3616742d0831106da1004157842f0a0a2fea217d1550ffe1cbc400436d8fbe38444d08c1b22aa200418b84511d350c465bd8fe5085e268216cc2211a2602545bd8b3316ea04cc56f832f13fa2e6412f934508c60b642ce85a106da3c6c3a487dd19a2269c4d4844f08a2353445c8dbf010e0d443ce88af0622017c15483ff056629341ad84b52396032c9a5436d812a2dd468985990b4216745bd813315be0cbc4fe836d0ffe4c544da89b307fe100445288f116de0b040328e3b1d9a24443dc952286db02545ba8d130b3216842ce813315be2dec4fe869f16de0db427f895f17ae30e44db8fe51c5a455467b880086db0db41268cd118fa106c3a88401055d166604a813315be2dec4f58b0d063a4d140338b99070617d216cc09502662b7c5bd8d13063a4d141108b7500ce2e641c189eb161a07944fe825f08c638843a48b670bea0b642cc89b3136e30e46df904f0fc116668aa87ff0d3e1a742cc42d99c4227ac58687510e9e0cbc4fe846308661b9c4008c7d0ada26d44d989b70802230c45288f11b7e0b04032879f1222270c16c838116de092476687b909be149c05c862a8d030c8c2048cd48beb07942d686e70bea10242cf45f583ca3e042d885352432064c03a45b185ee005435486368b5b14ec3468bae8b3338843a8874f010e106c45782af06221004631879e871722ac49e831101020c7e04286a08443344c04a8b7502662b7c1978067063a4d145cc838316ba0c7c11086930d361a647b0838b0836113c8aa89b5118622945b7824d0702108675d87208717025456f8b7b1a262d747b08b75166616944fe838b0cb6196415783ff0ea2120a1c5d34500ce025456f8b7b1a262d745cc8133063a118c1c1831f04423d845ba8b330b4a27f412f8e210e9e1d4415784011c6231f44d489a11b7e306c6e7422196ea))) (q (q (ReplayFast.packedGroup 6 0x1d0ca62853f0b821a9436d93430c710eee80f8742869f1a94176d0210c6d080633d9205242a1b341528a6c803f19ec00f8201101216f482486e3030e17ba100c01f019219ec1008b2115ee449c5be8aa916ea2b7c66e815d161a0f940878e6e8403007c064801d0cf63374065815d1bae0bb44da820115c62c945118b1085db319c97042019bae0074a0e8f6d20963e941f28ae516124c2c58541638bde05767d8815d031a105480c87f682bb4814a50806f0fed007e010867b019205748938b7d19ba058c2f5801f10e613647ff876304020b4200fc5eb0196032456f8b7515522bdc59089fd0776007400f87f907c6063408789b11a824e4462f8c8309ba23a41a78dec803f2d9c56f8af700a60074874801f24be2dbc3968b9505da2b120aec67b084a33742f5815d1ffe1d8c43984d9031a01d4100c2c30e86531429f415d8196014c06483bb003a4b844c88997131e31e46418dbf1896306c10083e3031a40648f9872d05da47740ae835d065e4e149404201819217ac25a8053077600743ec92050ff21d1c874801f095a497c39682ed23ba08045928b6b166e2de42fd8ac884034d7c1008693280617fc96e8c84884b03240b1c67b19ba1a947d88638819303248448683225e058a211cb6108722c120f3cb7908722c2a0b1c0c92112354c0b141b79d9a057a0b1ca3b019242246a980c9004242243b486830e6a109420981e719b90326211876b01de0d9c85d849d0cf619c46f886850d06205c11385f10f5e132401980c9036e058c2ff81ab2a75127689784238e9a54746f887770e9a42ec3f48d93011e1274a8e86710cf6108c2ce88170e463d3c3eb8991131e31e460d8ba919861eac61992e88f97299c38046338fea18cc3fc47878fa618aa3b5c74d1be21dac85d951d0d061a14338867b102e1e1c07787af171a407c0f68d3a8f5f48ac14e8df300ee3ddc0b0853f0d751e1e3c3874c8f573d3c5b08aa115de2c1496a8b5918be0cdc24247878cf628ea3bbc367044e0d9c11693d28e9b45ac90247419552183c5ae4735a112104c3bb84d90dbf2f1c2f9458b988601d2211c7350cf644bc39a867b0b161b4c36f8423084a040a36fd20501e20d9c1b18223077d162e39a867b0dbe1b2466e80f1240a2e8c209908903cf44142f58c43203e1cec7118e9303ce162a39ac6df102e42ea36fd0bb15ee2c840108b5d16fa1b7c077912f0c8219c46f887ed18ae370c34b8ac5136a26cc46188f10e6a14545864735853a37cc9ca813b169e47ea36fd12716fa00845ae875d0f2e1b2457b8b2113fa167455481cd0dbe19c46f88dc30d2e0aa44da89b31376230c419846f16de1c8c050803d17f23b3472a8c310b9a092c5a647238eba364c85d87ed1be207fc9078e6327a51b7e57b837717721fe40508b0d07c63dc447488e7119e306c1e48dc3027614d401846c9aa3a3ffc3648c4321111aeea6791fa8c6731dc40b45af9b6200522cec38f21ca12422c7c4231829161e1c8936889cf32ac5904491871a2e1c590448983ca028a1a7c3e3242a11a42358541038e253a18ec69719010bd605a80dc85a301d46f885ef031a1fe2141caf7161a02848bd412b986619c4141812b184a200c34987728257200c61986930ce21fe40958638850719c440b82830d26200a141c7f10fea0b4431b863917ba322a12ac40706ce0d8c1d8929482ff16d470a8bdf054a05fc205858f21061b7a101c0751c6e0d8a0ecc6691f0248c41938761073e126a0ddc28105061cac029416fa0de023a099c5350e8503ae3269266819f1a3c5d0406782aa0e7470a80f6803b080c5cc934502de0ca4099809500ce0c741c18d1300b62dec5b780cf03ca3c64407937707c6007478d80eb25a616ec2da921903761a9436e8f810cda25320ddcb330dca2b7c586800512be303c4608433065e27f408681bb03b2234446988d51a9a22c445989ad1a5a17145a1825501021e2c16c42558b96043412a834f032a1a7c00a82f50e82148c80f8fdd0c510d3e0af83690e9a463212ac1430282188420d87e50eaa0aba0eccadf161a00144af8c0f118227f498c942102860a3416c87410f1614fc1b4849d10ca057c07f918c837717340a28c7e81d74ddc78c8329299e1e4499a86ad08b203ac2ff919d25364a7463687ab050500769bb880f03ca0ca4393955104aa45343e594cf266a09a407585ff19be007427a40cf812a0e0c9a28b99063a019c0b7820316de016c5bd8d1316660ca456f89fd02662d740ec81bb0e4e3c6c3728939069e0a44067834d0912389c20d82af1a2a1d5410d8d788913019c1ce8095268a05bc02d8b7b04062ccc56f831d136600145868d55006603dc06480e31f7d0e7629e873a86b7325c71d84e509ce123c057853d171e12ca1a6c44f0f16093466b40cf9c62268460d845b1c62268460d8e27065e1b944d388b11172353432d840102ce24e420d8319069a27fc1ad8beb019e173a1a6c8a11f3607ac586844920b10a46372893916f60cbc4fe86470d2e3f241a6805f080238b498a89a713421e2c4588c1b0b9a172c7138a650836057c109885111420a421a6c6970dca0d3c49c834d134e26d4a208e2705d229c21a6c6e5069e35341a6875504361bea1a6c32f0dca22c47e482cb05820d3445387b90f160a44109824b10a90d3e1e58b911a590d3634b94b50ffe) (ReplayFast.packedGroup 6 0xf941e3828d0e862bdc99089bf1aed16561fb8b7516fa2dbc3bf8b21097e2c346da89b3119e26d449284390696007c7c987330ec62d0c31982310b8a3bf425a93210b2a3ffc3208def0bce17945ec45958ec61d0c1468b0d07c602841e344bf87ee007c5908b7d06962dd45b7877f0ec6105456f8595097e26d489388008b2b439c3b18def0fda2eda25fc8b90ec63ffc7879215097e16545ec44bf9dfa08346bb8af6882b104c351434b87ee449c1fb8b67003e2d0c9cd8b7516fa2ccc59089fd16de1dfc3588adf069619ac352863902763c24586868508290d2e372877f0b8a20044da89b71376353449288a5116236fc4198beb14b60cd41a58219068a179a20ac66b019212fc352863909d214f420a829d02b6005407b83d905fa4e2a358c3f716ce2dbc3728b7516fa1dfc00f8b4327361ac440089b51a9a45943a386330b8a028445846b188261a14351c377176e37ba342c77f0e8e25648b2468398362ea462f923f272237646c643f7803e0fdc6524595a642133c39d82f72816447c01982690b2a17fa319c66b019214d45dc43f7803e0fdc92b44bf9bde1a9406486390a6a055403a43f7803e0fdc21f93e687ef0fdc00f84bf100226d42bacc67270e181c2ba45fb82a618e22d8c91b0f3d12fe25f895c8aeb4ce457445299416169c4a787a0897f1dfc211c607165d0fde00f82ed9a3a2cc2173c2a502ad049e3b185ad0cd6049c2d88535242906de9c881838d4a19ac06486390a6a055490a9204824f19ac3fc40c98d4a19ac31b40918b4e41da00fc091003e03243b18ec91b72205a064c18316fa007c5ae80c915be2c8404887631d92205c0938b0d06620f9421c81b7146226cc46783c7051a1d0c39e94c50f523c7c38584d90a7d06de064818315be2c840938b0d07ca0cc400f80911d92205c3b18b7d0ce23ffc6f686df09a206dc5628b6f164210e428a8f2505a323043be88cf1eb506de3b18727193a3d9c6ef815303da18e47f192431d2d049e00f80911d92205c3b1818316fa2d740648adf16422dbc0938af7065e30c456287271ece1c2c11784d91be253520c1c0c9003e02440c18acf164a0b4457e8101036e12fc58942d1803e060c0488779102e1db40db8db9162506de0c1801f191d060e04882ed0eda36e40db83f705da007c0c1947301924d1463980c9003e0244168869720c90b469a282e7160a0f9408087d70e4e264464194f706a9060e06481b70ce20244176876d0ff237b40c186b11d2e533c39e829705a1060e31c8637030626320dbc09105da1db46dc81b70d2a0324048934505da108c0db87d7131e306c3b6869710061ffc219877d0cf646149469215082e38944aa872719d112761998528836f108c1fb82ed0f2e032400f934513da2d845ac87d71322263c4cd8c671906306c5d488331d9e4e449048087115e2bbc0db832f087e4d5458b8dad06250fde04882ed0eda032400f8c2c85db007c04888171d910b6e0a1911284f30cc43dc8849114609e4160420b89ca35920d9c2db0d4502a61fb8a0a812317ec0488b6b019253bc6668ae316222c941f2801f1fbe2644641835701962df468c8213130e25c43cb935304be2d8450285ef015219c2048c5fb003e03242e881b316ba024400e849c8123024406481b315be2c842fd8b0d07ca10e433885ef0196082c3498803136a22e44d8420b8ce217ac26485ef1aa618e409d9305018a1a2c0a78f09053653720d9c0c9268a3194064801f0bf606cc1768cf4836706cc06493450bf631943498cf48367024433885eb099217bc2fd8d530192007c9a2863902764c14062868b029e06cc14d86330bfe375c7a791d707c64414272877d041608f42ba8f0b1bf519ee40184330dad17ee00f80911aa648545e188170eba0b4414e8a0700ee533a2e0c009094a1efa211c01f024f19c45e188170eba1fe410092148123007caa480910192049c211801d0192007c5ae85d1093b1a5c5908b0d08722b7c1f28cf515ee127476189b5136626ec95188c31bea20cc05882f51e6a21ba211c0c9003e0244093934520ce0bb69a2869713da0b9c58c8b57160a2b5c21183e50fae26444c7899b119e306c41983c909c611ac0a286230ef617dc7444127812219c42f785eb203e3a2a048c01f0fb202445be9005024d024606482ed01222d9c2e0810d003e2d7456f8b211786205c3ae801d15ee449c6e1832f136617ec2a0921505a20a746838e95177e2b14106896a8bf700745908adf15ee370c4dd8833065e26d445c8dad0ba2341c7424091803e2f0c40b875d05da03249a285c10bf62f0c3eb8c81131e1df460d8d5510061b3421987ed012117ee34b869d0d3e27b45ab8ad715de2d643eb832f0dca0d344c8898f177e22041b482130f71170600f8a3a836f2b5c58c93bf15de03ec197843f06ea36340db885885db007c33882ed0d623a5c3388bc30546205c35d875d0a6a485a211c4231631167658c8ccb15dd127659089b115ee513445a44258a661cea100c5350062019e033815b299d03b67d883de80434ccc568401f8cf6007c01080ed101216f437181e118ee207a076c021003e19ec2f785eb0992038c0768d5300ea08045d1829b0e861cf4a62853f0d4a18e4749930484032f0c6358c11242d0086010801f0cf603242f785eb01da48145d182011bda109c16183bb10e6)) (q (ReplayFast.packedGroup 6 0x22c054803f164a2d1c5b98ae316d617148818b1108fa049c56440a9a0d61d74404910317fe1fc40db8ded015237ba01fc01b011641ac00e875d1012007c01f8b1516362b9c58e8acf0b8a1b94197860712262c4c46085bd22063d3c5e48ab50e56504c9218def04d243fa01fc01b011641ac00e8797003e440c7a78dd7055a079c5788aeb15e61b9401f42ad803a31ca0f3cc1b17520664a0e8c5f272248248f5837906d2092c38c8715149209c20dbc809197a160c803419998362ea49c88183a1862162093c01f168e006c4048607166e182c2de872b155a1b2c02784ef1452148427089571bda3222054c2cd298a1d0ca28853e811720243358cbc806b056c35486388037006c5ba8b7d164200d41a5912715ee2dbc3bf808b15be0074197931d158a1ca43b188011ece02a44da820d07c62612045c01b16ea2df45b7877f224e2c8401a834b0ec6200420a89b5161a0f5446185150e522b1200dc01b1e9e022c6eb81271dee060c57d8b7326aa2b220c1c01d0b56307ca7e41278116007400d834b006a1d8c00f87291bbe02a47b38cd90e160f8c6f687ed220a083426592f70312025496d8f2319f2348c3eb898f2182306c7768ae2812b013c5fa408b869600d400d87631e9e007c1ea86330e5212443eb8991131e306c5d494a3194650746ba8c1f14121a7c57981991611006e01a834b0ec610540458e931a360254093801b1ffe48ac6f7401ba42a105c26a8a6b003636aa09fd1ed15ea2b0c3188b6c81531fe496b870c812b1d8c3948e0b1cfd02462db84d50151022e3b18a070e7a37bc73c92791ffd00d604a8383006a2d9c00f8b4316ea2df4590834b003a0e340488ba316de18cc045877f0dca17140508e81283903269c88ecf247e330204ac03516ce007c5a18b7516fa2c8457b8095161a02845b786e51dda26d446188a51162295c64c85c501f2139435285fe812b00d457b912716ce007c5a18b7516fa2c844fe834b09ee060c2e28095100226d44d989b71376353445288f11b7e20cc5b786e527fe0d3464c8c931c7622c4011834500ba0cbc0d980c90d3e18947c1890f094a04fc7d086f881931b941a88cdb110612ec3794095a0122df201ac34b006a02545928b1b268a007c58a838315ce0e3c5c38a0317462c74825863301161b942e28afd1d3a507204ac03507220e9c91c8383036e0d2c27b86b5003e2bec04a838d15d627540488ba315e618cc3bf86e50b8a022ca0e8ae5136a26cc4db89bb1a9a229445888f11b7e20cc64c8c93067e0d1402e81b301921a7c0a18f8283671a742bb862481930cfc19e8cc119b60c1c252859502821e1a045c41306ee16c41b04035806a2c6c592801f162a1f5c4c78c1b132e2f5c4c881b715ce022c5cf8afd030617144008b1d0dca0dc4649408b806a412c5924035811606cc5888b6b003e2d1c3eb898f1752265c5eb899115f60cdc52b80f9006a2dcc3728c9709ca17fc8d186a4806b007c3eb898f1752022c0d98b1115f6378c52b8b6b168e06dc5b994a30dca1e045888337140a263c5d48991119e244c2e385c51036248433586a5019218e40ca80fd15c614d49828aad006a163c03a41b38116007c0db87d7131e306c7a7941d183e1f5c4c78c1b175226445848a0915e60cdc7bd81998c16001a045c08b16d62dcc3728183003e2d1c3eb899717ae2bec0cc8d5d1592264463c86e50b8a244c197860b15c62ab42098965276506660458b6b0696007c0db8b7315f62d1c0c184f70fae265c5eb93ad0dca1714502899b1066264435a891300460cbc19c8ae3036610f40f38ac9061e1bd40cc846e83cf104c4c88c7912ca0ab41b041b38f0217144cb8dbf132223c44918c790f0606cc1fb851d0c9e12ec313816b0bcd022e0c1834b036e13dc35a87d7131e306c0458af126162d8a045c01f0fae263c60d935f132231e4661923f2a424e441a8891506d2223c4cb8bd71b7e079c400843f280a2bac3728c930b8a0fdc045891283cf1f5c4c88c79198654844c78c1b247e4e441b489010836266c4198ba919061dfc50487fd09da2bcc0f38adb065e43bc255884f1a42363434185f701f6283a0f3c7fd0efe1f5c4c88c791986263c60d923f2a424e441a8899b1066079c560830f219a282c29441e78ffa1dfca9087d7131e306c91f939106d2223c20d88851752264463c8c6704be182c58b8799061a3c4c47b9476836f1acc5b28b1f16f21f5c0db898f03ce306c62f801f16821f5c4c8898f18362ea45b686e50bcb2c2c4fc8af5254e0cdc7bd85e4836f060c3eb81b7131e1a7460d91ed100506de0db87d7131e306c8f68800836f2bd48f68b65003e2d0435a87d7132e263c4cd8bd7183620cc0db8b6d0f16021c1a888af10ea1874305864b03a2017ca3e464b88de29fc235461d8dea091c07c8c95195e4d7a2f2c81b12250fde1a8856b00c60fda2d8c22d1bdd02461c78a030719022e0458061012116565f785b08ad7106c1a882af141613048b244ab8b8a248c63c8913093a12ec25586fd0c3a52e2054c5350ad5022e0fd824e805f1f5c4c88c8318f20d444658cc1011602a401745298b8a1f5c4c8899718f2248c6df948907ee130432587cb2746179a25fc33319810fde48a85288697007c1fb8b2116fa2dd41a5876316de1dfc25f8b0d087236d44da89b31172233c2ca8adf0662) (q (ReplayFast.packedGroup 6 0xf041ea8725174907ee0dc800d0eba006c00f862f174a34ac39290ed06ee284c69e870b13060a942658185126506e6080800d0036007c0fd81b905862d745be8b4316ce2bdc34b85c51a0e3a0a161d015138e0b0c166d4ab07222f9a161c3c10f2e52ac5f383372672079c4c741fb83f62c845ae8b7d16862d9c57b8adf0d2e1714683926a83f7271c0fd94ab17ce4fc466541fb803a1e5c34b8b1916762d5c5778ad70b8a0cbc99c843f1322263c48986e5033106e6080801b003e07ec5908b5d16fa2d0c57b8b0d0d2e190c2e28dc3082626cc47886010c4e3d64599813b15523154a508c5d18c2117c0dc82ab8bfe13bca9541fb8036007c4e381fb0202006c00f826f136a319c9cc426f855a180c2ce41fb8036007c4e383430202006c00f86970d3a1a7c4f68b1916762d5c57785c5072210fc5ac86e50fae0d344c8898f1336106c1b48c790046244c5d48833110a219401b84bb06d6459437e80ff228a46848af410183f600343ae801b003e0b8c15582c315be00745908b7d15ee2c341f281010e4e377c7c98f670e16471c106822f099632746cc8153116a0b7c60d826e8587007c00d8be7003e00343ae81fb05c60aac00d82c306061c9c7b38ddf045e3e4c38584cb238e32740a982df0d26271c6af8edd18590b0e00d801f1a550aae3ae800f07aa1c94521853526422ee473982cc83f707ec5b3801f16862df4590912715ee0b0c56f801d065e0aac1718b0d07ca200c41a89b5136626ec45c88cf1066341c6bb884f1b5a37f40118f0285c700343ae830d001a1d74033834b05c646bc63042e3a42a0f7414e82cd0ff10aae0fd8af705862b7c197801d224e2d9c00f8b4316fa006c5ae8b2113fa00343cb86930d321a6c1838b6f0dca0d2c5868bab07ca0d1446888eb136a0f1c2348db505c60aac5208eca86971d74033921517b60b7a161c1fb15ee449c5be800d0eba0b0c586834b070612441b886750a6a1fe41f18307100614244d943078d260c1a1b8c75d21122ee433b93b8869707ec5be800d05862c345b38b6f0dca028457b9127003e2d0c00d8b5d164227f43cb862f0c022ccc1a588031d0626d44dd88c3106650ec75a8de50876092c07c8ac50d0e0ed402788ab026e0704325434b83f6006c5ae801f168618bc5be800d05862c345b38b6f0dca028457b9127164227f43ae86930d7e1a6434d8307068a42245dc88eb136a19dc2378db500ea0c043be8eb9073a03842c78b8106cd0d1646188b1103650ea186c67504010b7e1838639059b19dc03a41fb801a1e5c00d801f138e52ac5f38391087e0b7c69581fb066e180c5ab8b5926720d34166898e85bf007c00d94ab138e10fc00d801f001a271c186860315de4fc416f430d8036003416193450eba019c00f89c70c5e1e5c4f28b3b167a2bac59f8e0915a626444c7832f18f2320c60d8ba908760dec5e491fd061a20143be839d1aaa24cc0f5430d933620cc34986990d36017418c85410c22219c90a80ff0c7e528429e80ae85bf1d7440088030efa1a4c1ce8d551f2219dc0f5405d8d321a6c02e42cd98362ea477741fb96762c545758b3f1c1210fc1c88991131e266c60d8ba910662c045ea8a4f1bca527c8688581000e0d440fd42c38eba019c209837707be19dc33a949a855b2cec58a8dc315d507ee0e688a90c9506460708364824f206c1b8405d810e0714457864a801b006c00f8971102e0ab45908b5d168600343b1800f0fe22b7c320805d0782049c2e28697070a2bda02ec01b102e00343b187f117fe064400782ad003e4b641668426801b0ab45b782c3003e2d0c5ba801b16ba27f44b88b6705be0c3432185c50ffe258c4da89b3136e3bc405e8d4d124a229448788f11b7e324c64c85e70c4a3bcc02e81fb036605ac252800c861b0b7c156801b1642205c4b881b7061a2c3421c8824861b006c40b834485bf0ab45b38b6f0586007c5a18b7500362d74590881712e21a4c34b86990d3606dc56f82df161a0c1c18686770b210c3690a801b102e2112183c6750ee50b7e37284391b6a0cc41f289b5136626dc4588d4d117222944678dbf0b8e17248858c93078e3bcc16f8eac85870ab45ba801b201225c2156c01b102e25c400f83070ec6003c5ff87f1268a0644161877d055a2c64567831d024e2bf42139107059b0b344b042ad8036205c18382c30efa007c00793450fae263c60d8971055a0c746da81271a550b0e3b187f117fe064439e873b05862f7403a42ad9e0e0ab2183c01b003e2f9c00d8971003e0c1c9a2830d0696180c9a287d7131e306c51b8aea8697007c00d8971060e4d14186860314110d1641386770cea4854422430d8fae264463c8cc3131e306c4cb8bd716762d6c5ac8f0716ae2b5c91f90ef0dca305c60f809b0ffe442c221843f11f215ac06480d914490c1e00d881712e2007c0db83070d2e180c5048c1d15d50c1e00d89711e0e4e5c4c78c1b055b200421f8aee805700ac0138029225a27420dbd1010cee19d48448844824f48447948677188102a65e8898a81170cc41f28c071a3100fe64191e11225006e00d8809007e449c3ae808b0fe202a4335408b95ee41ac56f832f003a007c5a18b2116ce2dbc3729103161a0f9404585c511621f5421a86ef18922a7c4688c29049a4c641e38d99028a03fc7cd8bf310cd00fe00d801f20d6) (ReplayFast.packedGroup 6 0x202c74781890256003402d8ba5001a0ca4395880b193e309486d41639d221dd463b8ee719e505763738496825704ac006815d033e12ba0aec00d025606240ae80410c5d05760128b430312120a095c18901db0574012812b158a2df45ae8adf16ea27f400e8af7065e03b45a192d907aa1a5c30085c50c862dbc3bf82470ffe30d46a789b513661bac22888c3114a23c404687211f064bcc0d980b9178903b6012812b25b200945ae815d001a08245548763081a4ae46f8829d01da183c7e88b3282bb009456f812b158a2d9c10c8b7d16ea1f6400e8af706060cbc0ae8b4316de091c2328c9324c6257a0aec02515ee2d9c5628adf16ea2dbc3bf8d7c825700940958b4316ba2b7c006801d15ee05743b1860116661ca43858ddf0c0a132c5548033025d05760128b7516fa2dbc3bf832f16ba27f45b386e502ba07f458684491dda353c4da89b70496353445c88b11b7e442c799863b127d057634b847e825700945be8b5d15be2dd44fe800d1d420dc41048b67003a2bdc1978b6f095e1dfc372812b0ce21fa46f8869705521ffc4b189b5136626dc2e588a5119e2efc6df8e3b041a3bcc5298279053a2c32095c00d1aa630940128b6716ea17ac2f787f9096a05743a39165161a254c60d8eec80570ecc6a34025804a06244e3802503122d849748207004a0624015818b138d00ae0128aad004a06248024025825600340158013004a06243648ba48057009401583d502c604ac0c4837706950f563b1800d03723b9c33a838486ef00345d28d630e520dda015c1890056058c00e83d50c06282418e43d5803a058c0c483d515de2b5c55e832f04861f5ca908997131e2f5c60d8ba91ef60da448083f709ee2d649648f0705c10f560128763001a04ac1ea8d630e52013c6ef870b1e82132c01943f783122e921eac18902c62e921c6cf8719810dde7738376870b158c29d868c86ef143c7ff43718ec600348d584ae86d70da43dc88f8846f35ec070823700e61d0c31e853c868b003420e80f10ce24812012c189001a04ac0128b5b1bc20624012802b96b600ac0954025801a04ac012801303122e94103c00d083a4b02012c18902560434012801d1bae1f5c4c8898f18362ea41a281631b5e058c0c48025040e0d2e1818d2a840f0624012801d0fae04ac0868dd71322263c60d8ba9068a058c1a5825f0fae26444c78ba91836233c86591551ef6106c1b4886d111e081c695434b931e306c61986031b1d0d165778b051ef60b0e2248007173d058e0c5812a804b04ac0c4800d068a0094095818916b600ae00682091bed00960958189001a0d14012812b03122d5c0c587ac804b04ac0c4800d0696058c095802b004a06240068209295500ae00690eb1f562e8c6bd90d7298a1b9a012c1890256058c1b583c1021a0dc416187d7131e306c86586030fae26446418c79005600921b8c7d71322320c63c802b07820434a9086030316009655c802515a50dae3eb898f1836264464183c1021a003423187d915de27b455e836b15ae0cbc10c80250f0a321c609874b13b50dae1a2800c804b1f5c4c78c1b22aa2ea44cb8c4b1b7e264463c800d08c61f6419793d50432308c1a890c102ee235c20282b51416018c13687a11e3a141c0124163801a04ac0c48163069700741a2c01309622e920b1c18903fa1f5c4c78c1b02c6391c5774163825600340b1860304e612c40c542ab9d2e056a0c5c2090019058e006812b0312058c00984b11656181c1394163825606243eb898f1752306c56b93d5065e27b44cb8bd71322003410482730c0e2d643728c991226008c04d84a719b504ae0c489e7031254640c4862f02c6399c0c487d7131e306c0c582ab0256112497c42ab98360aaa186c5c50c8635ba16fc00d081a32b416f43078c8218e20c5c189031618ba171c00d081a06dc0dc86770cea01d414e922b07be11e4a6c42df801a2e8491580f507a1062e0c582c38ce206e20c5c00d0962058c771898f1836399c0c584ae840f3bb48998eb5066e112410342ab95de2c147768b5882b713a431c815b0029058e0c481630c5d095e31b86391b3a4d9a0fec1b9001a19dc33a8ba300ea0a7435041b9801a10343fc92051f2a14ec39b86e72951058e0c48a3b033e00743eb898f183607f43388163037107f600e8189031607ee801869715de2c147838b9e837317bc8018fb11ec9067e0068d5328e9062e0068e8f081a06240b18df10fd219ec34b922b16b22d6c2198c1e8313117400641018a3a037e431841b01fe3a7a00fc24b23ed006e7668d8b1225003e5d385a8801b040400d801f001e007400689fd16422d745be8b4315ee2b7c34b86431b8617141978605254649ac4d98bf903fa23c43128f83095202e40cf8537012b219c07f400d8036007c4e3801b003e2f9c007801d03720404006875d0036007c3178ba506d652ac6168725238e10fc1978f670e16083426581fb0c062d649aa8abd1bbe327406f80950312062c7ff41fb865e10fc4f28b3b055a2cfc5fc89b5136626ec7669431049622e44198ddf105e2a240578e1701b9003e0dc8101001a1d7400d801f1976003c0fd8b2116ba2df45a18af70d2e190c6e185c5136623c431386251eb204ec2918aa90e86425c5218257299e1e441ea91c10826315445b93350c020aac59941fb83f600340dc801b003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec03f84630d6a13dc00e87d701da26444cb898f13e22da45b28b6b16c630e46df8bd7183600146e38fe5218e3abc60f82af0ffe06a446f815908a61c143978a790e421e7c767824707150566042906d0b2903b600684630fae264463c8cc3024e48cc108832f0fae264461c8dc71a2a263c5d48c1b132e2f5c6df80ed27aa430c79d8b6d0e92431c15789c3098e1e72093c00d0fae264463c8cc3131e306c4cb8bd7190654a45bb8b7f16e2305c400935b0ffe1b948858089035215f42b581271e6628f203fc00d00762ef2022c21314c900ee00e800d008a00ec03f8217164101fe01d804516ba2d0c1b6800d008a2b7c01d8b430c5e268c2318b7b16ba2d9c3cb8b7d16de2bdc03f8ac506521544145804f076e168439e407f8dca269410c8158808b007401d804515a62cf45a3800d168a2cec4f28b3f0fae26444cb898f18722f5c60d8ba91a2a38c475382de808b00eca43803b1d1a180c5ac800d0dca180c4f68b5f138e1f5c4c88997131e30e45eb8c1b175234546e3809b29564f1451c403b803a00ea01fc00d16f63e5c37f403b80762d9c5b786e516862b7c03f91cb007e268c022403f96862dbc5ec86e515be203c4d18371158a4ddc73d843307c600fc46081ad019623f40c6835705f622d444085c50d4a14b431f41ada48203e47ae4045801a2b7c5bd8b210cc601141ab8f9d116a174c44040458bc2175c022407f801a0d2c2de803b16ce2dbc3728b4315be2dec0d684b50baa178c2ef89131102257c4d088b51a1e0d645908219158a1774105807e835b00341a585bd00762d9c5b786e516862b7c5bd81ad06e22b14395804f0d960ddc29084e50cc610ac256803f09c2257c2b38d5b0e350dde145919a86e31b9410c8c0d1842254c2eb8880835b00341a5803b16fa2d9c5b78b4315be2dec4fe8aa901ae308456281ad1642449c50c41ad8b7a1b94407919b0bba1d1c3be8ed5198e171427286a500fe17fc36c86e112ae06b46ca434b8076268c56f428b86520edc14543458cba44d206cc4010cbe03647ce430787fe086c537403b80762cf45428b47167e2b4c00e800d168a27943eb8991132e263c61c800517ae306c5d48d151602026c16f82e382ce38b4200827f0d4a3774033830685bf28e49ea8aea831710047d78ddc807700ec0c5905684ab190411bc63903ab055413f8066831700ec5b581d5031508ae2eb801883ab00345b489f10c162a8c0ea87d71322319c61c8005160e2bc452a8b1b101e42bc0f286a504d23cbc1f1939283731a942de90ff0db618e440792728077062c01d80df084606e400e87d6837326444cb898f17ae306c5d48607166e30e46e38d1518f2330c372809b14724f5457440df801a3f5a01dc18b0372037c0ea803b04232dcc3728a050fae264463c8c3921de51bc68a8dc7053e18ec104c913040f0cbc57d403b83aa1f5c4c88997131e319c63c8c3921de2f5c60d8ba9198634546e380ed00761b941a9808901360b2c51c889127aa093c67f84e50d962ac201dc5bd15821cac02786cb0a4213bc579895714aa00ec58e40df801a2dfc5b8800d0dca28040ea810d0fae26444cb898f21de2f5c60d8ba90136081c48985c90d0e2be49ea80de840f00340fec32f15f107569a283a1215e1b2c0fa859326ed02a600686e514022b1c9b880a88373062c00e81b711e606e43eb8991132e263c63c8c3917ae306c5d48cc31a2a371c9ea860b1e762a920dcc7d71322265c4c78c6718f230e48778bd71836330c68a8dc701da182c5528a910dca026c1a9808921e6247c4488a99049e34cc2ee41b7801a4fe20cfc5bd21fe1b8c36882688317544c0068ad915c62b6c57089d1003a2b2c3eb834d1322263c6338c3906a6306c5d49495031219342e28f2f235a0af40c591631cb60a7a0c5c00d13a22b845678831142d0626565801d0b7a2b8c35a86a5215e2d54515827f100204443be8f7b03d6375a0aec80f23360ca42ee874704fe1df4a6781d5137904ae0068af716fa2dec4fe9127146a2c82076c2191db2264463c8c39190643bc68a8dc71216457414f8a1b1ba5016e31b853d1f210096205815c801b003422e802480731b9c00a81dd0929009600680ed00b630f40128b5d16fa00e434b83450ce217ba01cc0ed00b6003461e802509621b24095803882cb0844132405b82ca03b40c4800d00b610747ff87630e0608ac119862f07665164508855b0aca518a0c4c16502562b1457b800d16ce016c5ba8b7d03120284586818b16de1dfc6f4418b801a016c5be812b16ea2b1457b87cf16de1dfc63a8eec831303b4095800d031206dc0dc82e30fd23b9c33b83b31f56089c11b8ce6831303b40b2800d16ba04ac0c4862f13de43ac7d58ba30c7a4a0c11b4189801a2df434b8b430c860954673813b07663e0c16f88f10866541a0b2c00d01da059401241638c5e004c5d240ed82c6003402d80ec82c700940c4800d004a30f40128163031600943cb801d02561f6430194ab13ca2b4c59e8ab9150a2cfc19783030fae23b49a3824708ca308c4cb90c10aa6312c54781771311062e5ac8b3b0b8a2b5c577832f16ae04ac55e821913da007400684630fb21b944408f370316254c45a83c10dfa13044ed4189801a202c0958bff031232f20c5c9c72476441c6954189a9a630920b1c00d1016058a095c12b001a) (ReplayFast.packedGroup 6 0x307c64081a906d2019c47c428b801a0b7c59a834b001a1e5c5b886e50fae263c60d899717ae026c0448ba91322320c63c831517d21bf44ff855306ee0034500832d06d225b424e828a862b00343cb88f118f22dc43728a0104260ddc18c8369062a21c43dc8061097a30ac4898e891696152437c4377801a4f5457c4315801a086c1098c7916e21b94500832d06d225b43dc8759122612dc24e42df901e067c911919a851747f43ac406795f20cbc71d8314805b0ddc033803b0fae264463c8c39190600b4564821905161f5c4c88c7916e62b2410c8c5b16f235b43a38c0d1872242c0028b111a2a330c4cb8bd71896118c40782df1c5a0abc45583051d462cdc27e8a4a85bf199c1e7803500ff1cc4024402d80ce0ddc3eb89911872345463c8cc3131e306c4cb8bd719061ad401d85d1005a01fc27c808906a62b0c10c83d522e6343c1fb82de87ab003401d85d10d6a019c1bb87d7132231e461c8c83198600b403f830b800a49444c78ba91836265c5eb830b0cce1a9415586370546115c29a92be8617003463c8c391a2a330c71682e39e7608fe9ea923280ff34545b68ac10e922e4c10c890b042216cc14f952100fe0c2a016c7d7132230e468a8c791986266c419898f1752306c4cb8bd7000a00ec11f802d07aa2acc55a82e307f248d479d43d5987234540028c8318f208643d18afd05c63cec127d3d515cd00b658e8ac1005a343a11fc7d7132230e468a8c791986263c60d899717ae1ad42e8880f047e1b9404d8353049e533c136873100921d1c13f8d8517d21f7c0b385b304260d1c18a82c0849f30e468a819503ba1ab451c86dd1c5a199a024c80f299e1f0c3e285b5009108fe40784630f2e1f5c4c88c791986263c60d8997189600142e88ac11612086418294b3069608fc1274377801a019c01d8bbd13a22b8c6138adb155e1f5c4c88997131e31e41a98bd718363fb40448377159a0f5456783ed06960fde3eb898f1836396c14f83f587fa4c921f6cacf15c61f5c4cb8bd7131e306c04d8089155e264463c8fed175236fc4e88acb145647749ac8ccb1ae2062434f897487ab00ec4cb8bd715b6309c40783050e624d643be94692432094c94691d11ebe545a1e7c80f0cce00d487f90f70d4e1b4400a437795c62b6c3eb898f155e2ea4184ca0d159509b6407826c860b067c8e886790ec20c9c08c839f28ce533a136c19f244604662de94e3033d019e0068b710dca2dfc9b88ac715c2280401d87d71c0a26444cb898f133631e46418c4b17ae306c4198c0d0112026c0338b77060a54a464b8c1f19263144640849f0352262c0178a3c80cf00345b88ac726e230342a986e5013602243a38ae10d6a17443cb8377161e0f3c59181192722199c35280670c710466196896d0eb20fd41848a83214a037408c826c879f00345708ac716e24dc460685530f2e0ddc500846303fa276a1bbc00d14020ddc77c898887170cc4617437787da3b4a1b8c00d1c890d2e333834e811700345918b0f26e6022a195c74f0ca2361203fcd090fae264463c90f5131e306c4cb8c4b11e2086447694b313fe1f3c3e8884100fe0d4218ac7b912250c2e3eb899118723f9471689971b7e31e4a9092850e922e4c87a865105960abc16088af122e39642d38e011d321e8410c85f884771f0c7f1873a82932c64577843f1085018e60d843f1996200462f81a70a95017e0068b2314022c3c9b9833107ca3b746da8ec118be0524271923508d60b7452088a90626017c0318dad1f6608ea060c43f01810bae39e8a270f8a0bac19542fb8ce60aaa090c12124390b7e10885b2851f2c4c52a8ae882af055c00a40dd80be08541848ed106ba11c419a81d123b20372145c7a31649094e40794bf04d1093e6c286530fae264463c90f50ca230e468a82c11cb20b2c4578891053e0abc5cd898f1752306c4cb8c4b11e2320c10c88ed049e52cc3e7884127aa20bc20d80b30d3a2374640423f8eaa1f5c4c88c391c5a1d4c16588af062a0b0472c8891055e263c5d48c1b132e312c6418c790432093c13290c127aa08fc3ed841b0f721a7440c424f843252cc18a826504a6002c00086e91cba3692108c17902f60d72012c1e3004903b60bd8749031a1f443748f7b01da21b445088d9123a1984031828f080611241e78eb484172e4c3a487d7132230e43ef817b131e306ca90882114f619441058943053e48fc9c8835084171f5c4cb8c4b1b7e264463c82b906161c043d0826d0a0e3f320c6c17b0df630ac15c85b280930c8400a403b801a00ec0249300824f0ffc10d906881db106c2638c871d310126006803b00921ed2064c5c5003502a677282e0809300ec024800d28490126006803b00921ed203fcc230a4e02cc34f862c8093003401d804900fe27c45b48ad916ca2c6c978934516c637743eb865d0cbe26444cb898f18ce2dac61c8dbf17ae306c4218a551d5e4824727882d055e026c6438995111a1bb483b824e80ff00ec02486b5001a2ef49a287d71322265c4c78c6718f22f5c60d8cc300fe02a494294fb164902a661c8d15163e2de45b683530dca026c48f407f801a2ef49a287d7132231e4661898f1836265c5eb90ef2a522ddc5bf8b71024e1c2460b88010dca482404d843f088623e401780c904be02a2024c18d20ae00340c6807f00760124076418d801a)) (q (ReplayFast.packedGroup 6 0x264463c8cc30dca30e415c8005131e306c4cb8bd7049e38c479d869b1c4e118c48982510076200c2198dd705bf0754a56828b8cde1d7c10042518c8e3832127c7d7132e2f5c4c78c1b13221b9463c8c3905722ea4127818b1e764f54577424f865e2bba0c6c02f03061b9401087d7132231e461c82b9198626644a4898f1752306c4cb8bd711e21e5c01d85d115c62b5c1a9809b0112093c3e9818d0cb61f840b68173001e2b2c7bd841b0632094444288f51f0e097c10e86fd09461dc213cc53d0d2618fa128cacb0fa62abc71f824706fa129c05d85ce801f196c34b85cb0c521b14293860d001d093e0108ad715c6060c3eb899118f2330c4c78c39005e063481e865b159a1f841f18d6f047f07541ed8c5d0dce3a5c104c53b0c7d063657186e50fae264463c8c390572263c60d899717ae2b5c79d8e271595060e0178b73208e060c01d85d100422b6c5ac84630f2e1f5c4c78c1b1752082461c8d1513ea0f2c71882af12de1f5c4c78c1b06fe30e468a89f5079638c417f88f1000a0abc4b7829f10d608fc7c3888d0582217c0c682510fae263c5d48c1b11be218c3e9885908a60df405d861101fd08fe3eb898f18361a5c18e85cd0c8e0ba43c6857b2a0a2d420c6c7d302d2308a0c1c02115b62d644fa87970fae26444c78c39000a306c5d483cb1c62345458482af053e25bc0c1818d122621040ea837f03961a6476d820986ea2bca0e5cc81230a1df4057853d0e8a18fc1518e96831b0cbc579418398361a5c323837f103102fe306804a805f00342318797004200ec2e88ae116e22d7c5bf86e50fae26444cb898f18f22f5c60d8ba90136022401687d3017e0f040178af91ef60c640ea818322ca128c2e780b701763e9469883e3086652841ee80af054614f474b863e83071f5c4c78c1b0dca265c5eb809b01122ea43e98f7b065a25b418c88db10c2264463c8c8323fa1d64030840506ae05a63088042805f00343eb8991132e2f5c4c78c1b01121b9404d8b5f005e389c57c40bf801a2dc43eb899118f2320c01687d323fa265c5eb898f18360224372809b1752233c5af8b0f21a20c640438871114e2be482891331d6a30cc12589ae805f172c0b4402d801a2dc43eb89910dca07f2010c00d0d6a00ec2e8802d04be00bc0108bbd0fae264463c8cc3017e06345bc813d030645ca0c6c6e50fae264461c8d1518f21d245c9937d18b61f7c615821302f6072c5d64183801a02fc3eb830b132102fe00685d10d6a1f5c4c88c79198600149288c391a2a263c60d89971b7e097c5b68b73250a1d245c991730fbe05ec05f85b3031a29442a08e990f421df418b8a1f115214f429d88410dce39b405740bf801a2db45c987d7132230e43a487df02f62dcc9428d1518f2330c4c78ba91836265c6df825f06560b2c15788af062e1e7411f84c6804300bc01686b50076174401080bf0dca1f5c4c88c791872320c66182b903062b8c5928b9b1a1e1d4c10485b3091a2bea104c7d7132230e45cd87530dca31e415c8c831c5a0b043d182130f7208220c1c7d7131e306c4c8879704be060c333813d159e001457e803503aa18e434986a71006392400a413d8fae263c60d899717ae02244c883530dca31e461c82b9133620cc09e89d3088635c468f864a827b1b9404d80891e76021c1fe88af027a37720c1c7d7131e306c4cb8bd70dca026c044899106a631e461c82b917520fdc5678e2d049e28e205fc021005e2dcc05f8b1d11d22b6c1fc89b3246a23043cb8af3280a0cbc0c140bf95b62c744fa86b50076174461c80051a2a2e6c6878b090e8e1d4c32080bf0b6600d40b394cf03d502fe56d8b1d0f2e00ec61c8d1513ea2e6c3a98e2d05fe21c402b897305820abc64183f921e200144788c790fae1e8c4c7899b18ce084c60d8833125e1ee491a844112263b6c19a849d0d3a1f5c640898f2a0a306c0a38dd50a4a18b2010c03b101e019c0108ae3140a0a2c372802d0652203c017803b017e230416f8b370c262ab473d81e509124ddc0eb8afb1bae0f8c2198b111a620de407c824b2482337c065807506ae0aa445d88b5179623344408d2d02bb172c13c40bf800a2c440eb8aad05be02fa010c28b005a203c017803b0fae264463c8cc300ce1b943eb899118f230e415c898f1836265c5eb809b02ba0ca4407834b004238b451c81950d3e533c401843306aa08dc1bbd2d31a1a16ec7294355a6ee41ec57f402186961f5c0ae8acd03ae008215cc7550fbe0ae437d434b8fae263c60d899717ae264418a83f326490c5661c90310dca026c1a98a390b863cfa145c7d7132200bc5b98adb005a00ec0028b0903ae2a943eb815d0c262cba11bc27f0cfa078c2058253236d075e4078e7b091248620b4c00d190631e43728a01065a0da44b6849d122647f43dc821303ae2fa2033c6670d4a3d0c87f8256805f00345b886e516fe2b84500802d04be00ec3eb8997131e2f5c60d80890136019c591816916ee54a460f8c93190206a421f84bf005d05a60068b230fae263c60d899717ae26446418c7915c21e5c0b4828b0cce1a9411b805e8517003459186e5013602245708a0127220da43dc81fd83fa244a0b4c00d0dca28041998213214e261c1aa8be90dfa05dc0b44067801a1ad45b886e50fae263c60d8b7f132e2f5c044809b132228041458b772a52) (ReplayFast.packedGroup 6 0x2df434b83c10dca1e5c2318b7b13fa1d4c05589a7134226ac4528c1b1292026c044880300ca03360668351147a249c148800d0d2e2dec3238dd10d8a072430a40cd9c4e2bda032c6971836200c47787530eaa191c03280831222106c71381a1066a3832055c00d16f61d4c3aa8b5d0c8e0f045be879713fa38c43f0808301560a4457b40ab85fe21c416086970dca02ac4a3895f1366026c044880310963b7c20d40ab9cb21b9463c80ab1d9a244c26193d90f7102ae4788c8318f22d2c1a483471e5644b202cc2df03aa1b9c3578208808700343728adf16f627f45868331000a0fbc4af89b3013602248688369010e106c42f88a700b202ac3ef940114de269c4d08f9b1162233480e816b008502ae1f783310eaa020c718865b13423e7465388cd02d630ea02cc00d16f62b7c58683ef13fa016404187df280229bc4d380cd0436353452240838eaa334a02cc3ef0662196c0698f9c805b066c3324021801a00845b48ad916c600b45b287d7132200145838c391fca266c419898f1836320c4f8803b0ba22dac75787ff0d26020c5ab80ab1636016491f8b9b0c821d3c1fb80670b66056c31c853d0d86084407b8cfd041a367a055c00d16c62d945b58eaf01062d5c60f8b690fae263c60d87ff03521a4c2198991000a2c1c61c8fe501520cac716952114f2455491940a98cce019c0ad85351ca5020e0068c1f16d21f5c4c78c1b0ffe06a44c88c391fca265c5eb8dbf13e23a9c718848714f20b0483682e5120202a2033c6670c6d00b6823800d004200b458d879715b22da44f88c391906343c5cd855515e2259c89881791d6100b60068067005a203c0108b6916d62d8c56c89f100761f5c4c88997131e319c61c8c83000a2f5c60d8ba91c5a2c1c7678305165a020c34f8af12502116c766841b06d2221405585cd122640d453c865112821f7405980b906b21c5c49681f68157057c18887fd06f1020e4078305165a08dc3eb898f1836265c6258b631902200c3be843315e2020c180832106520c9c1348abf23a23d0c12386571545020e407837680cf00b40108ad9007600343338b690fae26440028b0703aa0b7c27f8030805f203c033402d801a00845b4802d25e22b6458d8b5716d600bc0068b1b16ae2da44d98af1054e438a017c00d16d230e4687809d15e100b60108b57001a118c0108b6916d61e5c5b18ad913e21f5c4c8898f133230e460d89491c623a9c016831d0d2e191c72094410f1629742a786c50c221582016c00d00422dac5b48b630fae263c60d8ea715b226440028b07175200ec231879713e20a2c0ea921929422bc4940802d08b63dec37586ed083614740578279039500b6006802116d21f5c4c88c3916c62b6401d85d115e24a0401683ff0fbe0aec860402d801a2da43eb89911226263c60d8ea708b62ea47bd83191f0e0d4443a841b110a217461c8e31133225244cb8bd71896320c53c89370cb21f742a7802d043e05a4417402d92d2091c13586c506fa04540e7401f865e1b9416082cb0f72229c109801e80430034010802f002e1edc5de87d71322263c61c8c1b175200b45b88b6d0616001468a8e31172629ec86592510c820aac16a8edb27aa2bca016c00d005e00843eb899118f2330c4c78c1b132e2f5c5de87b7002e1b9404d802d29f6383c7d38c391a2a38c451c402d801a008401780170fae263c60d899717ae0224372809b1b7e26445de87b708c6020c7708b77190220049ad869b06a20cb44548903005a0f0451e832f18a2244c085927e805b0034010802f0fae265c5eb898f1836005c372809b01121edc01d85d1177a020c7708c810d360c6418e871d10024b3c928825f005a11241c64083801a005c3eb898f1836265c5eb899118f2330c5d48c390f6e345471882e2805f0034010802f01062dc45ac8adb16e62c741fc80ab13662bcca028f49199502ae0068b7107f230e4687809d15e5020e006802f004200ec2e887d7132231e461c8cc301062dfc5718b61164a0014718830b1a1e2c44320864703aa18e474b800d13222dfc0028b1107f20a8c57d83e108660e62041c00d0fae263c60d899717ae264461c8c790dca020c5708ad7159e0ae4707950f1e75020e006808316be2c8c3eb898f1836383c30887d7131e306c4cb8bd70dca026c5d4899103061f4c0c6843f100202ac698418d801a2be20c1c00d03f9020e3cb80830fae26446418c391c62100458c8ddd027a086410840838fae264461c86e518f20ae44c78c1b132e2f5c6338f3b01062c64221892e81071f5c4c88c390dca31e415c898f1752306c4cb8bd71e764f547078ae6805f008401d802f030606341278b610fae264463c8cc3131e2ea4103808315f60d56714824d1739020e37287d7132231e461c82b91c620c2c165897311c60b0414f80050dca1f5c4c889131622263c5d4899717ae1e5c57d808308661b9c1bc8d310ada092c05d878f1c5e137a041c463010611541bc824b0f720b7a041c9010dca1e5c0ca8083299e1e3c736871b1c76129c27587b9091e0d6c057827f0a7a19cc7ca430b8ea60ba632c8d84849f1f5c4c880050dca31e461c82b91986263c60d899717ae23c4010803b06a6026c1278e311e76019434d8e271222200c0d082e915ca0c2c19ac5cb0c8e149c314430b8fae263c60d880308660b7a174c0210fae))) (q (q (ReplayFast.packedGroup 6 0x5ac05b8b0480bb0004001875b185a34ac05b80458c06066a001c00100ca073c4fe8adf16fa2dbc0018ac5008a2c8457b8059848e3982022c06500022b7c001830316fa2c345b78b5d158a00048d48b3308c62b7c4fe81cf0de21e5c02c86970c8e2bdc1978045136a26cc4dc860f1186229461c88f1249e25245e48e3128821284228844f14ba1f3c2a78c0f13bd01163ad87ff03ae200a001cb5d16fa000c5908045161a07f405a4045839e00144d9805c80072df400182b10089000e5ae8b0d0e4e1d6c6778ddf1e3e13640018c9d0d261a5c33985fa80cb00043cb806502ba086c0b48b6115c62c9456483f900d2377432d865902d22c944c88c3917362b2450286f115f62ed452e421b80ca057410d8ad702d627b458c8abd00d208d6633814884370194181815d043600043eb81fd131e306c233877d0f261ffc40086930d2e10cc0ad828b03aa444210dc0ab27ba2bf45828ddd013a2b92109c67300e90576032830302ba2b8c56b821315990576000815d16c246a434a415d80ca0c0c0ae82a702d6084e109805882bb00040ae80012352118c3cb875b00b209641098b5916562bbc55e92c90fae0cbc5da8997131e4d546258bd718362ea42278451132a0df449b831904ca25fc433820d01fe4834a8f80ae8427000463286970eb630cc3ff81d7a30a10cc3be928d0d1e08d4712840b07b505763ad8db91a2105463be846680cb01940fe800102ba53fc000806503fa05740a881c5825605aa0a8c00100ca07f40ae80b71a2202d605a815d09b21344393875b047632746ef94cf02a2039c9d0415d8e4e135c449847718f61eec7c680751b2209d4788406580ca2b5c7db91a90001019603280010e4e05ac67784d70257183409340b58e4e33ba032c065000202d4022c3290e4e1d6c67780451bbe3c7c26c8d57243232740a8893307b6014c23c828880cb019400040b7800a411a05ac0650e4e1d6c677870d1bbe3c7c26c820d193a039c6888fbd193501963939538808b1d6c7a940018042000413c403ba51a2aea000c02116de073c5b38adf0002198c3cb804300762c845be81cf13fa2bdc893812b065e0d34730801914fa28b412580b7043601142e587b9091e22b418989f711d230e43ef8e2d0ea60a7a022c6671ce1007e04c87911a1900060108b7d04f2000401d804300422b7c0178b6700ca073c1838b6f0dca2bdc197834d003e1f748b689a7134217342e58d4d1186229460d86fb1ef6026c022401f961a073c4fe86410ca2194c05a801f155101960e789fd00ca2dba05ac80f09123d0c90c825280cb1b94198800507de37144af89b314de269c4d0809b0112086c1098d4d116223340328c2b02b9000601d80430042073c5b3874916ea00bc3a987550e8e2b7c4fe85d116de1b9405a838715ee0cbc1a681c5134e268445c88c3114a22c460d809b0b9a172c7bd835114ca0a7c1098dbb0001071657b880f060a0f045b78b67039e27f471687e107c6094c00f8aa903ae3d0c75f8731064e1f3200fc29f069a0cbc3728389003e23044af81c4870f2b7c0e789fd161a4d5c1988c9b134e268410988b1119a057205acb6716de1b940e7874916ea1d4c3aa846313fa1f6c3298083053e02d45868af7065e0d341c38ac503ae2aa41c4801f0c3623044d98ca917a6106a1c4c7d510fe244c4638bd7038b26cc5e9809b06a102d6372800512be26cc04d80890b863cfc20d4065866245b43dc851728bd010e010827900ca07f4010804316b9017670781cf13fa0cc40028db508723b0446088e90b02406c50c8af7016a152a021c02116fa2d9c01d85d116de010c0e7866316422b7c4fe85d100ba26d44d989bb1172230c61c88331a2a0f2c71882ff10c22bdc89389b108e60bd202ec79716422df40e78ea71c1e01746708b9b14de269c4d6821b114a20cc044835111520c4c89389f680bb1e5c5908b7d039e27f43aa8753038a1a4c34b828b03aa18e432086731a1e01d44d389ad210222944198433011204ac02e41c58ea61d543a38e0f1d4e3f0c3ff8b83038a106c3be829f08460e244d6859b10665442211cd15079638c415740658042019413c4003839e000c57b4065804200ec5b3806516dd00360068f8a883b00347a84417801a186220ac00d0d11104e0069250842f003410b440d801a356213dc00d04f510160068b2887db003428d4017801a005a1eac00d2a510f3e006926c87330034637438d801a53ea1bfc00d286d0dde006931486eb0034a5d435b801a50fa1acc00d13250d2600692cc868f003497d4335801a48ca171c00d0f690b7e00687b685ab003421642bb801a4aca153c00d259d0a460068dc884f300349804251801a37aa127c00d20a108660069372842300345004209801a204a103c00d102107f60068814839f00345bd41cb801a2c8a0e4c00d15c106860068aaa833700345a24183801a2dda0bcc00d16e105ae0068b5e82d300345bf4127801a2cd208ac00d0d21042e006842881a700345b440cd801a2b1a055c00d161d01960068b7d0dca1e5c2318b5d15be2dec2e880430782016434b8065249e3904a5a89471366269c4d087890f16200c6a681270df61be410980d3019a02aa069c00d16f639044d088ef13fa151425c94930c8a17340d08a64815700345bd89fd05820abc3dc841b1c4e0942032c00d16ba) (ReplayFast.packedGroup 6 0x1ad40008011039e27f456f8b7d16de2c34198800507de23a44d9825702162c840ab84391d824e446da8b43143228b4930846913e6032c10681710602290414f875b24960b4c328828d20b1095e000800315be073c00288c106622dbc5be820f04531c9c02e420f958a3af457b408b8cfa31ec8e8880f299e3d5c2da88e50029004602f8003000200440b4808b039108061988211021a063450688c11906233c7668d9906ae37f410781451c2e4152045c17901561f5c4c8898f1906233c60d949f1d9e08040e5808b272229d2100c1790fae263c5d480ab00ba1c9c0668a0d031900460088641000600041148ae315b62b346c287d719c61d1c4c78acf1752203ca679551040108a611480110c82000c12b86411f8a203c32080011612349c33c867d23a2377463d832707c608ac1cf8c9d04770ef424d422b901e07949528497156610cc6eb8430845300040088641045205a4571823b162108a6001800105e6017c1148211039205e4055819b0436072c10c83e5045611ac23485c506621f5c7d28991131e03447448ecd18361bb428e877a8453000c00886410452095e9ee8ddc8477326c1068cb88023017c00086f10f2e08ec00889d115c607245668255959e10e43eb8ce31322266c6b88651030f30e44198757229100460088169022702dc58840118476017c008821102f2072c055821906621f5c4c8898f119e306c1a382db1d9e527c7608623028a006c1b440118476044c0c393dd00be17bc0658dd71e9e0d5c7ce88b51852306c4668cf50c3e186c96587d51612276457e801115c908ee089805f00060004407825515a208ec86a42558226017c001800104aa049c12b827d8c0e066a12bc80f04750956001811300be061c4078001047717ac4398ce509b214fc00a875b05ed08a6000821b8e4a0172089c00300020bcc2de805f03d6086c57181c9159a2b4c56793dd0c9a10e471981132275086e000800303d60bcc02f821b02d22c445a38b250c9a338a10dc001000607ac02f821b04521c942de81cb04320f9411584e308d60c040e086db0eb6533c33f422b9bb623aa114c00300be00040f580b70437000417980ab161227645808afd0b8a29f457241eb8b7a203c87b86d903c609a463d83211b65044e349909c80bf017c08981eb16f9017e02f80030002086c04c8003208e1a940b48ae3164a30e412a8d0e8437044c0f5c05f000600043ad81d50d4a18e432086690cda3e040f5829d0efa284c1f083e3086631f464e815c8227017c001800101331d6c2d686e70226533c01a8669070a3e0202fc0990006000402f8b4702d22df45718b11000a23044c88607166e16f4392821b04fa2c940348ac90d4a013c5aa8afb2a7a01d46f1822f064a08f49b7421b968e2df40ebc60702422cda02fc09900061ad402f8adf16de2d0c586815700021d6c56f8121101e073c00289b31eaa20043be95510e7a1cec4e093210e21062600289b311820cc42248bcd03bd055e0e78005136623a41f7833113fa2c8406c839b087236d491a846b18be1e2c6e0405f81321e5c0ab805f031246643cb809902ae017c0c4818680bf072402f825f02b906260ab809903ae2b4c56d8acf159a000c10d8aaf00d2338c4c7864118362ea40dc949f0311086e00085bd0d4a182c54986ab16aa135464e41d782ae075c3eb420595fa01a455941d79322319c6418005180a2bf452a8ae48243203c35290ff024219b463d415780060264000875b0242075c56d8acd0fae263c5d4815704030c2455741578e4e055a0ebc00100061d6c090809903ae07d606f819a83af0004001875b0242061e3eb8991000a349a0abc75b1e2e33ba090c80f0d4a43fc6d983271f01026600180010cce0bcc2f786a50272019431b8099112a367411481210bfd04e633386a504ad02d603e90270e4e377a04ccc7b030e46da032c6670d4a409c12b405d8eb60122001c00100060174181809915be2df409c8b0d16862d744fe81cf0c0a18044d18b330e4a02d403289b2816b2bdc5998725039e2b145b789fd1c4e3a9c12384630f2e019444b88c11792113c1a888371152012c81740658caa1bc43cb8c3911e21f841f180650b8a1a5c2504065816a01941908e968133000c4e3809900ba055c5ac8ad702d627b458c8abd00b22bba0abc79700021bc4001805d0132180c0ab415d87320aea0abcad30336279459d8b1515720fe403489911336377461c88330cb6196436092b11506297204cc003138e0174001879702ae057456b87d7132e263c6258bd718362ea45ac8abd02d6118c305860715de4b2422d93d5176a265404c415d8006017430181578f2e2b4c59f87d7132e263c6258c1b17522cec7538ab90336118c308860d15d650c422d93d5176a02661a889371ad50176001805d013204e610b8b208133026400040b58eb602d41f19219194e080410685650e2502d60ea806529421abc74b8d570dce1e4c72f409986522d0c5ae87270c0218bc59983b703ea3fec027820504ba026409c84d51b21017600189c70006017405a8b5915ae2c644f6816b16762bbc1158a7c816b000c02e809d8c062f9c569819b07f22bac04e8ddc80bb017400180010e4e1d6c05a411383aa36ac39e873b03d60e74151853b0816055a05ac329174a18bc0898551217d01960ea863f0a760be202ec05d15ae)) (q (ReplayFast.packedGroup 6 0x17456f8b7d00222c845b789fd039e01645a185c514fa2bda02cc9fd039e2bdc02c8e7102262b12045cccf0ffd0046001801100be0004012808b17b21d6ca248e1b08b206fa045c001000600440f5823a80bb017402f8257021602d48cc80b50216017402f81f50fae264461c925726ba022a05ac05d0022000c00080b514561f5c4c78c1b10021df43ad8d55251a095205ac05d02e2000c06e80010216017402f86f10f2e02d40ae83b90fae26444c78c671872320c60d8e2d1d9e04c41fc8d0f173617b4320865114aa17bc52e8ab1019608541ae41318fae263c5d48c1b132e312c02a819516262b9c55a8bb5048e116c49b808d12fe03e4a668a98816b000c085805d000202d40f9820e8217037402f800300020bcc08581311a45042e001800105e61c942de80dd00ba017c085815d03360a340db410b8006000417987250b7a037402e805f0216070409891dc83832b4c14694948217000c00082f30e4a16f406e805d00be09d41fc81c1021608a2098c2f30e4a16f435681db020e1b6c2ff800d0262143467741c185e61c942de83f90fae377432681c0851b1ab40ed8107009e1b6c006813084eb1ab41ad8b150c162a640ed81070db617fc00681310a1a1c2c0f4c7471b0904c6a9e81e90261037602e805f01ba095e0b48ae3164a0fe43eb8ddd132219043268c83168e17bc0658358821719346ee40dd8022042c06e8ad121aa000c11d800081bb017406e817193ea05e458e87d718ce501442140dd82e2042c02e801100be000c00080dd024e08ec13e40dd81ba2f6411dc75b299e08ec6aa8255a496495457680e681bb1ad4086825501ba19347c293e084ab225411dd4cf251905c6085800302e22cbc9a08001016a509a0b8c10b00ba017c00180010476072c09387d71322263c4cd8c83183620cc90493911cb621d445481710396097c35a8797021a02d41cc818d0336192c197884f03a108ee11d8bd9047607ce12a81f30c2627846ed828e83e70fe44e48a9503e639c212ad061153108ee00080b50116171430389e1162629f4574408b9bb6022a05ac0b5022719e433e8c9c8217017400883c100be000c00082f3021627440e48adb159e2b4c32685c502262abc034822b9bba36144c8898f07f60ff449188f118364824767939104370fdc20d85530a9221b471e41138006086c000410b80060004179805d00be042c691821b02ba000c00082f3022608a658a89e51cd5086e39285bd0eb632e4a6792430e761f1c00a858d04ea147a0e0c9e51322263c4cd8c39183620cc7168d0f1736482472d86410ca21d1c14f8a832486070413486da8217000c00082f300ba017c085821b13ea05e459f8b1d158219344fd8af284370004001805d02160574000800300be0174085810d05e61ad406e81138fae264461c91ad0e8e32e4a678ef481bb2c544f28ab907f201a46ee8991131e266c3288c83183620cc904939101ba0fda085c7250b7a1b2c27880150eb6490a045cb1513ca2954575405d80ba004402f8003011611640f581bf12a1022e02e80010006017c0088025166e3164114808b02250176085801100be000c02e845903d606fc5ec420f834208063098126837f1ab40ee880f020e467436e81bf0b76061420a41eb8d5a077440780a30dba5194a33405d82160044001800103d6049c13e87a500b907ae0858011000607ac5ec880f03ca386c190939307ae0f8c75481f38c8237720f5c003101e00043d28229022619f48e88c7b064e1f5c4c78c1b03d608ec36a92d30efa20042198f0c83d7203c0f294eb2726125c00a82691e29044e3d2880f19ca17bc00a86e706424dd4786405d901e1d6c129805d0116533ca2486d90f823432085c0030022017c000802582ae009203ec15704350096392880f03d601f401280510f7a025c90c84811e2100960f582f30e4a16f4407851f2a7a13c420a80150642009204bc80f215e07949c9826880fb07ac179880f0a720ca42ee841503c65044012401180be1e5c03e81cf13fa2b7c5be8b6f161a0cc400283ef118223a44d98011164236d421c8a2d0f1611a44f98e5b11521454189401180fa2c3456f801100be000c000815703ba203c0e7800511820cc45b78b7d0d5a025c5ec919d020e083c36e85bb0652337c20a40978d5a07744078b6f16fa028c36e8af70cfa3af464e8ac480fb01f40b4811315c501f603e8011032a017c04b810b042207240bc81cb04320cc43eb8991131e320c4678ecd183634641c58349293e3b3c0f981451519042e04b807d00be000437887970216274412a410b816e025e03e80ab159a276457e87d718ce3d3c421407d8022025c0018001101e042c5b98ae302ae2cdc3038613168e2ab424486ad020e225403e85ff15f601bc27a897d193a547c6b98ac882170044001810b159a080456981572a25080656d81dd101e00043eb898f0d5a2ea405186dd159619f45068c9d155d042e008800300be00040858201016e066c06f815783ba203c0ab420183ba203c04b85d105e602dc0bc86ad01461b7433e91d118f60c9c64e820107c633b42ff8d9d09ea07b4a8f4201824e033410081718c260682085c1dd101e042c69381578b7a2ff2085c0ab16120774407809700020bcc3eb86ad13221b7461c86410cfa47443f08c7b064e0f8c1158ced1f1217fa008c05f0006) (q (ReplayFast.packedGroup 6 0x395443c872102e20b820acc7d7132230e47168fe5131e306c641832b0efe54843ff869f02b20cbc22d8c0314e105663eb898f1836265c5eb8c4b1b7e275455882af11be06fa098c7d7132230e47168fe5131e2ea44cb8bd719060cac01086f104be05645028afb065e3b340988aad031e02e4652418f8f4a06da098c32f055e063c09841b78ba2097c378810d01fe10cc5028afb05960bfc197888910c20de417a824b043e20ba0acc25f0fae264461c8e2d1fca263c60d899717ae36fc641832b07821bc435a84630efe307ca9087ff0d261a7c0e089d5147a06dc5dd87ef02b207943a3859b0c0e1b6c34091d104e507063eb899118723f944c78c1b132e36fc64181c0836f275454a8a3d04920b9409886eb0e3903fe0f283b706dd01ee002806500be1ad400086a501fe27d45798b73065e06dc3eb8ac11322263c5da82431872320c60d8ba9091a4f54088843301522cfc86380b71db6131c217856d18261d1ca05853524320f6403d83da836f03fc010805f036e001401080bf00bd03fe02f86a5000a0f0403284630fae265c4c78bd7175203fc0ed8ac915f6489c123832f26aa03e40d282632a35076e3eb898f1836265c5eb83c10d6a118c3bf8c1f190210cc05a81db03e502d660f877f190206a43eb899118723f944c78c1b132e2f5c6df8c83218e371c05a832f089e300c47c8193048e26520f9c1a928622bac4ca844f11f1076e35280a881ff01943eb899118723f944c78ba9132e2f5c641805f000a0084378825f03b6281457d832f091a02fc07f8aad168e358486380b70596063caa341db84be1f5c4c88c391fca263c60d89971b7e320c1e086b508c61dfc60f8c81017e03fc13990c71b8e02d40e0c32f1806064a05ac9d5016e02d20dbcaa501fe144205bcfe5218e371c15740b58352237c49e831f08a5001600280b515c50016032805f016e1f5c4c8898f1872320c0028c1b17523f946028b09156606dc716832b055e375c572824726aa023458881a51d9e090c20d41bf8efe307c640869f08a61fbc122815910f2140439041b78fae26440028b091566263c60d899717ae1ad4588877f183e32040d48dd715ca091c1218189932a23e205bc06504be06240db80b7161106de6eb84630fae0cac0c58991132e263c61c8c83000a36fc60d8fe5180a2b9458881938efe45540ae418984be019402f86b508c6064c5b98af303122c220c9cdd700021f5c0c58991132e263c61c8c83000a36fc60d8ba91fca30145728b1122aa400c9ea877f11f2099c0ae410b806a112c00a40ff8cce224c09c40bf876e07942fa8767211a3e04205819281730edc0f281b680cb000456e805f017e0e84085802100ca2a9c69786131662224c7e886670cf219f48e88d411ee6448c29f868c80cb00045bc810d00022db456e80bf07421f5c4c78ba91836265c5eb8c4b132223c4641810b158600844fc805f08c62bd412c832f048e2ed49aa848d08b64f54046899506320da420d893710ce20ec157826b04ca012c281820d09ee3494390920d05da03fc3e787fd00ca02e42a340bf803a000402f8021017e2b740df8895016e01bc585908d0d0106fe00080bf076e079417681b78e520b3c2cf40bf954e34bc30982b11661017e02f80bf081904c616582c1111206da05fc05f0002118c8d28131017e2b5c4f68b5916b62bbc55e92c915421f5c19783cd176a4d544c88997131e062c61c8bd717520df407e80fb04c6357471d86eb09be0b043a787dd0a9a304a05fc4630262184405f41b7843e41d426f418f849638ec1be80fd0f0504c602f8c450002005c12f805f234a118c09889ed1e0e2d645ad8aef19021f5c60f832f035226444cb898f089e062c61c8dbf18363f940ae874f06563d3202fc18f031a017c0e483a1019a00040bc87d7132e2f5c197898f1752091c1be80f9002e0f546408caf0e41063e02f810d08c602fa0b8c5010f3d02fe5cc80010606005c05f8ad713da3c1c5ac8b5b15de2af49648c810fae307c1978bb50352265c4c7844f03162f5c60d8721132a1b1c19588f8817f2e6400080bf1eda2b6c56e8c811dc6307c4cb8171131d02fe5cc80bf031e2bcc560832f0fae090c0c5898f176a306c71390cb1db61d3c174418f97321f5c3bf8c1f132e263c64081719b7e2f5c60d86990d361dfc30686bd0fde373c1b48a3d048e044e48082e0817f2e640008b6d15ea2b0c3eb832f048e4d544cb898f176a11442278c4b17ae306c4ca8369126e20ec05f826a82172c2c1e68ac280bf007412f800108c6005c02f83d502d605e40c18c1f02161f5a02fc05f0002005c00e817102262b5a0b8c46300be00041038017003a0edc12f813113da3c1c5ac8b5b15de307c3eb832f089e10cc4c88997131e062c61c8dbf18363f940ae8541050a2fba0aec2af138610bc3cf413180be000400b801d0227008412f84630002180c306827305622cbc59887d70efe307c085c997131e32046df8c1b0d7a373a02fc001002e007405a805f049e03760bc80c7983e060a05ac01d00022b6c5658add018e2b3202fc001002e017c7838b0503be2bba02fc001002e007401086030c1a017c15880b715fd017ea558d2b1412077a02ec60d02d5000600e800080b330e481e90d11e7500463238b3a80071c947e884d71126063c29085b9082d000602f80030002) (ReplayFast.packedGroup 6 0x2b7c097804d158a035c59980bf15ee073c32685c516fa1dfc4fe832f048e090c06c8c351a9e1bac376845101ce1a7420d8a65016e03444d38925114a179c27d872081cf073c3268b7d0efe27f43ff8377011626d41ff874f114a0a7ca1a835081af00040028b7516de0134562812f01c62d0c13c86f100862b7c27b80bf15ee17145be877f13fa073c19782470486036461a8d4f0dd61bb422880d70d3a0cb420d8903035202da06bc1cf0c9a17145be877f13fa1ffc1bb808b136a0ffc3a7885b0582396426240bf817202fc27f868c817f02e4032c409107d0136097800501c600045ba8b6f04f2010c56f806516862aa407f80b917b2171406b825f16fa1dfc35a89fd039e118c27b8af7065e0364073869d0d3e02fc18c8369083621ec41d80b703a601344d389a110d220a407d811e817f09342278d4e81731a947c087731b41019612f812f000a038c5a1800116ea2dbc13c804315be118c08680b913462bdc59980bf039e03645be877f13fa171432680e70d3a1a7c03289b5136622e446188a5116230e47668e3b218e46b40808a6122b901963bf9155010e0da420d88af016e269c4d48925114a36fc188806501a214142f340e7839e19342e280d916fa1dfc4fe87ff06ee022c4da89b307fe1d3c45c88b1058229848ae80c881c70014000827916de010c5be812f0f4a038c562813100022dd43bf8adf01ce2bdc8e8832f024504c6000800516ea2dbc0718ac5008609e409787a516fa1dfc56f89a3112a2bdc091c2471a9e10cc41f40e3808604bc002800104f22df45ba8b6f0efe2b7c57b832f01c61e9407391d101ff1d9c34040e78bde21cc7d894a107be039c14e925481c72bdc3d281e5076e225407f8323045e0c6c21986e704d220046a789b5047a230c14081ad024617fca0b84f301c504be002800116fa2dd45b7877f15be063c0e74043826218bc0988001000a04bc96c8ac516fa2dd45b7877f040e010c56f8af7077a0cbc1238d4f0866057439981a50c9224646d583db03e23b5a0d2d26505460bc41f08919093105760028adf039e00047e884d701963ec42f586411f3a0f8c1ee82bf092504c60008005025e4b645ba8b6f158a2df43bf80430de2081c5ae8adf13fa073c4d18af7048e090c6a7843308a204c45a180d90c02091c3bf815d136a26cc4528c39204635747f290c70dd6216c0d2415d8efe3a9c0ae8369016e24040d4c9a7114a0b82098c00102621ccc0d491970e1a1c2c4e084d9257d06a62f58bf7204d04c60028adf134600045ba89fd039e3f4426b8893019619047ce83e308020ffc9ba8589057e38841ee87470d1e1c4416390d2825f04c4097862e834b19543bf81930e9e168c71041938efe0a7c15782c102ba39644da88a5098a38ec31d412f800a2d740988b4306da00140e789fd15be00045ba8b7d16ba010c5b781311686268c0978af682bb389c0c9412f81b2195412f877f08c604bc4bc89b3090e45540ae875107fe427c1598ca6825f13dc06c86550efe1bc461c8fe5016e431c14f82c11cb204bc0c989b5114a38ec31d8913098a1bac42d4193a2aa3a9c20d412f809e1ca41db825f08c602047138451138626d44db8d4f118636fc11e837b0f3e0a1c07c859b044a04bc355418f961a077c57b4131800a2b7c4d181cf00022dd45ae8b6f00860ac4599825f16fa1dfc4fe846315ee063c5ba8b3316ba16944fe81cf136a26cc4db88c3187236fc0988e311fca2d2424389c2831f16943bf8e2722aa3a9c3ff880106a21adc6e78e2112f21d3c3a88c391c620a7a0c4c44d1e7d05c619787d7031626444c78c391906306c5d48fe5004e45549ea805e82b319342e287d72a4226444c789231872306c5d48e13016e45549ea841a826338a4867408da196106c81f82ae80bf54841958a70800b001409880cd000205e40e4805f03420e8c3eb898f1836265c5eb821107aa05a46408801035206345d48c1b07460cbc1238969132a023407d8828826300140e4805f03420e8c010813105620802098c1a10153182c0cd405f800200140e4805f07421f5c4c78ba9132e2f5c066817907aa05a46408693031a091c210808c80bf00140b48001026202a40c1817900be007460f843302b2049c13e87a501fd056615880b88263007401040a9800a02ac0008005030605e400e818d0fae263c60d8eed02d101ee3d98627028a123a002c01d0009019615b83170f3d0016032805f0d6a118c000807b13a22b6c57187d71eda307c4c88997131e320461c88f11b7e2f5c60d81a9000a0caca908acb08b638ec20d83690f7224340428009055e357432986eb1bba149c0b6862a80131f5c4c78c1b08b60d4448a88a9083624341b4899717ae38ec3dc832b1b7e26444788193062e194c3cf8ddd0b4e05b4188862b0012149a042c7510f3a0ad43ef400580f62b6c032805f15c600047b68005183e32040d487d7131e306c4cb8bd70d6a02145578acb08b6091c0c44085983e10cc640869301522b4c01080bf292900a614e8f80804f009c014882f13a901ee032807b010a2bcc5b9832f0fae0caca90818b1322263c61c8c1b17523f948aa93d51db5021602f800500f60f0403286b508c61f5c1958991132e263c61c8dbf18962f5c5d48fe51c5a04c40ac8ac9244e281457d8247055e0cbc1bc88df11fe069422a8263010a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac0338773203e2f9436983ed044e483a024c08d0fae264463c8cc3131e2ea460d800f019601244108189000e2bcc04f8337173e1a7486186ce809300040658463131e306c4cb8bd71896264463c841316122acc583804915ca1e5c75280891d9e091c7f6819502ae2a5c49b897f15fd032e00086670d4a17bc2f580670ee6407c31c8be50da64c14113829b1f5102d64c88c791986263c60d899717ae2c245598b0715fa0d4c0448fed07ed01260008ff30826203c13f94cf00920464398408d801e02340bc816901a61b9405582110d6a1f5c4c88997131e2f5c60d8ba9293e026c0c68337149e44cc7bd891304960daa04ec001045a088c8e8858a80d700041948ea50762256c0a58cb70b7619e45818f4b03ba3394969806b037502464ee8b1d06962c6a046c00f013a02343eb8991131e31e461c88cf1752330c05a8b7315f62dac19b86e51d9a0ae40608b79012250ec592824b07d2001462640c197261d24320846c8123024400040b58fae264463c8cc3131e2ea460d800f013a0234410800715e602d419b84490331001e0c4834b1d9e2bc46a88337089244cc0038ecd090902d60008c1b1fe62c7404f8b6d0762203c34988772a2d0276000825f08262c244ec8b11160e1e5c09e8afd01233a9419480910bd619048e88d8508321d1c1cf80f2812300043eb899118f20ca41d886e5096a459437e8747041a466c0dd901f047a1fac39f8c16811b097c007808d0002199c2f584b5225e1a943eb8991131e266c63c8c1b106602445b98b6b22ca1d240338b790372407a048c6b501220fa476092351b6a10e4234858105ba23e2048c0010cce17ac89786a500ce1dcc80f9475037245ca046c00f082601340178afc801f018c00787d7132231e4661898f1752265c5eb8c39011a02445b98afb16c22dac5648a4b0dca0cdc185903d1fda35745e482af0afe2132048c7d7132231e4661898f1752306c4cb8bd701222d8c55f8a0d15e1024661c903101222d64579809f061640f4868833721861a645384091987240c402c8abd141a2bba046c0010fae264463c8cc3131e306c4cb8bd716122b945888ab3160a2c1c7f68e271d4e28e432d8ddd07c60ff457e92c125f1018e055816902d6063412787d71322263c60d8ba9100243443088006801f097c007804d00020fa42318f4f0fae338c4c8898f133635c43208c791872306c4198cc3229211a423591450aaa0abc3bd80e8801f003c04680910fae263c60d806316d62d5ca458af080c71f5c4c88c791986263c5d48c1b132e2f5c03183f107e602745b98afb002e2d8437283370f2e0c2c1aa891305820b2c3dc897316a502761a58b590d2e027a046c001163a2c6c5928cf113ba2b9c89783370c8202341f98ddc812719bc6354091800251d4039866f0a6a01b4018809305ed02363eb8991187240c44c78ba91836265c5eb80591e763dec577400f804e104c57e8b0913b22b945888b05160e1e5c37287d7061626444cb898f1332319c63c8c3911e22f5c60d89490572026c7138a3902ce196c6ee83e302e605b413f808d0d2e003c50b408d80020ec41b094750a6a07b2036c66f1d2e1dca031c7d71bba26444cb898f0c8e194c5eb8c1b16b227b45b0831516ad01362098b0913b22c4458387970279009e1a1800080433e0431c4019a47e017a002c6510ca60a7c424804c800300040028021039e27f456f8b210cc62dd45b78b7d04f21dfc9a28af7224e0cbc53e80191cc2077c4008c7d145a176c11e8b0d021e19041068b43155248348134021800200149a280210de2009c0b48ae316e62de45028b2515f63ba41fc832f1322265c4c7899b148e3774860818b187236fc5eb8ba910663f945cd843b0e9e032c16082af1c76221c20d821f048e01b483b4027800a4d1401386b501ae023406c8091016a024406c8005268a023406b80210de2009c35a809d13ea2cfc5799405065e295400c860b1172230c06880c11a42018c473409d87f200149a2877f1dd2393c60f809d190237744c88997087e110432e865f1872320c6df8bd713aa0b0415786c71736221c397871b20ee07dc82940b5800a4d140008b1d15ce412c58a81df02b202d206cc0910ba200149a2808d01ae009c35a80d9013a27d45798ddb14a902761fc8005268a3ba47278c1f1bba26444cb898f133610fc61c8bd7183620cc4ea809d0e9e2e6a048c005268a023406b800113f2376c04840d9800a4d1404680d70042009c0008209163e2b9c8258c8102e21a4c3338c011ca2019a065d0b1143a05d415740b7a9322c5204ec3f9246a48fc3bf83f7013a16cc18786c2813b0fdc2d9818b0fa20ccc38e809b1981009e0008005002e009c0e789fd15be2c843318b7516de1dfc57b912714fa006463e80cb0bb619047c740278002005c002934501ae023401389ed046a4e5a013c001002e00149a2808d004e0272046c00500020e6406e4027816e000400b8005268a035c09f87d71322263c6338c391906306c7f2802726be0524718869b011a455491f8ae6816f000400b8005268a035c01082b1016d035e002800115b628ac60f8adc816f00140008017268a1f5c4c88c8318ce009c0a4860d051d0246002800123da210c58f401d808a05aa002c01d0009013644f8fb4808719a43b28090800b00140718b4300022dd45b782790086) (ReplayFast.packedGroup 6 0x17459f80031e9e02ac35a8797000e1bc465d8ac1013e2c7458489f51342239c950903b229238ac04441098156000c7a780070eb6319407fc6a50d6a507467a8c5f0efa1e2c1ce873d0e7623e429a853b032a005490f82971f0217ec03a40ab80ba271c001800700ba07f43eb8991131e30e460d8109283a1d1c3be80ab083e1cf2064ccbb000102ae001800700ba07f43eb898f183650743be8991187204243a3872505d6000465d800680bb000400381230002000c003805d16e62c445b08afb1e9e0cdc3089355155a1dbc564405d80063d3c0fe80070fae263c60d81511001000e001817902d20324001800700ba066c00e860700fa049a02ec007023e00040018007014a033402e8169015605e40b58697031a28346a48a4e80bb000c0b4817900ba03260c1824f183d01ee074840c80bb000c003805d03360a4409080de80bb0b146dc8127023e0172001c00700062dcc5028b1101fe04bc5bc87d713220cac61c88f1207204fc5a3864d0b8a275c81d8d0905822bec19b8ecd21be0324376814500f615e479e413f802e035c098c0011fe6523c04880dd0e6504be0018007025e271c5a3807d1ad104be001800701d2047c1f540ff81fe000c5888b7316f21f5c4c88c39000e04bc5a3903b140a40e486382af15f60cdc4cb8bd702622cdc09f8ac9286a39da09fc0170d4a04e43348772827300049188da28263000400988f2825f000400b81239802199c897813881ff000c00380ff168e075c4e34101800207941d9813681ff047c07480d181c628ea048c4d900e61d940818001291a1c4411887328043000426c84d10e0e03fa00dc0e10269000e06887d71322263c61c8c1b1752000c01081890122400c34e8101066e2e7c8618eb5024628241a8836906e603ec2e289d700361b3a080c9d510422bd204dc69715dd0246010800301a2001c048809b00fa2f62057c00100fa01d41198e7309b6448498d409b80021f5c4c78c1b031204341d987bd02464f9a048c1630001008600080030fae263c60d899717ae36fc4c88c3901a2001c08086b50d4a02440979003013e275457a8aeb293e1dfc60f9039218e275c81d82af0b861cbc2b6809b0ae61e7c37586ed0e8e0c04247940b0a7a14d4057923122a63ae43458020825f1f5c4c780d102021ad40488003000e04849f34115800201d408a8d3d1ce618e428593668247263c5d48c1b05862642087c361000104060008163000700043eb8007021e000c7f9925500e6047c06e800101ae040206ec00109ae224c06e8fd0823f00047f9925500e61064119880f18f60c9ca8f82d30fd64c6c1498be304d22f842f48ce52a2a4872001c98f1836000c0fd41198002224c2b48a2e8007000400380e9014a01440018a3a821f001c07480e3027228ea06bcbf10001034606880d7000d0406399948e81ff023c98d40e980020ecca9a40e78efe0212071c00109ae224c7e8809301bb2f8c32081e881af00040658ff324aa08cc20c8571152e184c57f84d71ce5032e0008b050c22144c54b40c1867e123a05dcc1f0fae338c4c8899b00ce30e44199149016b4514044c55514b9019e21c8d7080c7076400040598da60002026c0010cde14d474581ed06c9003e00083b10d4a43fc8cd8e1d1f01001e007806300ce3d3c0038b6316d62c6c58389f101762cf2003c06300ce3d3c007800716e62d1c5888b2515f61b941f48337170a1f5c4c8898f133635c463c8c39119e008c5d4883305720f1c1e481f91ce9001e03180671e9e003c026800713ea2c7405a8b3e800f018c033804d1e9e003c3eb8991132e263c63c8c3917ae306c5d48cc320620224003805901c6024405a8ae6809b3d3c58489d915fa2b9402687d706821bd44c88997131e35c45eb8c1b13c63cea031c00f02f202ac0b480d300c6066c0c686e50d6a0cdc3eb8991131e244c2e2809080cf032c35a806716c62dac58389f115e21f5c4c8898f18362ea4003809188920cdc60d8ba90182293a033c0cb0d6a003c0338b73168e28145888afb0dca024419b87d70e9226445bc89130b8a035a033c00f00ce000459f94270c16004c552409f96122bcc224833718362ea404f80c1a186317c060406781961ad400786e509f21f5c4c88997131e31e45eb8c1b1752330c044809b01ba0d2c07180670bca112419a40678d6a1f5c4c88c7919860d4c1a5806701af035c06c8bd881c72bac6c783371ddd037600780d081b30004352880f03ca0ecc0ec86dc81af0004352880f0b7a055c0cf86e1011a122c0ec40d180022c04693860b00262a5a065c001001e058a060cf7b11f102ee60f87d719c626444cd8d710cba061a05ac3e90fae338c4c8898f133635c432e8c39183620cc8188ec11b6a48d4658846881231b943eb899118f251bc6c2864d00cd02363a394cf0f91019e3eb899118f21b9461c82b9131e36143ef916507e62eb425d829f0bb21e9a024c2df0c060b8a007c08d001e05e40558169019a06341279024801f02343eb8991132e263c63c8c4b17ae2ea4661800f16e6528c57d8b1116d62b2452580c108c60cdc37282471fda2f241aa837d1aba244c223857f094e02ec49b836902ca137a007c08d0fae264463c8cc3131e2ea460d88cf1872003c0248cf500ce02d4003809115e64a841f4861f1bf9019e000941d0efa33d43498ff30cce)) (q (ReplayFast.packedGroup 6 0x58e1fe8f3a8257000c076c00101de17bc5c684d32236105ca2292d0808b001c009800300362e1c3eb899118f2330c4cd8833131e2ea460d899717ae2f9ca55843f199635c462f804502c6180c7158b5723ce2d648af81a7147101163eb899118f2330c4cb8bd718722ae459e8b3b167e0d0418594a511c1006e00080ef225e17c4339866f099201d4968822701ee37ca009c00100260114482819b01be00040018045120a0ed4027872b0b7a280c36592fd0a4201d4256842b0ace447c082801a808b004c0b5812b00020114009c001002624140768ca50002241412f8797000e061c92b8b890fae264463c9427198604f2076c00102ea004e0098ba5000e028a009c001000e35144e387970002001c6a2825f01da004a022c16b000e351402241ad800207fc0ea8f81021700c4085853517610666352863682eb24140ba41898002075415294a122361d7c09941638f2e03b65f38603059a27b45ab813d16b1004e00080071a8a097c58a89e5167a2bac1c8813d167d001e000800301da001c0b180130002101c9da805507661ccc01540ed8002000ca0380ed0336004c06f40ed8002001c0c48003280e004c07682ed0332193430381bb17262cb20ccc02713ca2ae45a38b3d036e082a076c0010312000c0b186b5000e501c231819901d904be09789f8833300040038013035903b64f28b47167a06dc5a08aeb0fae2e4c3a48991132e263c63c8c39119e36fc60d8ba90fbe009c07641638002000ca03816283130004001940704e601040d680078312001c02a80010006501c2038ba503ca203c0809393020e386a0c4c0010006501c1d9840700823c645d2414f8002101c11f400f9df60002001c0030312003c5c34137829e2c52007c1890006003c1c740c7826e0e341d483ce801f0004001818902e23d3c00786b304f60e4419a876f24b631a40634189800606640c48e66833300040cc81890006004c0db860703772adc1ca8ae8836f4d8c55c402b8002079469e898100561c3c84694de833306240018e670323144c0004189833206dc0c78bd9000606240db83830273000411881e502721d94388855f0aca133c36d819104d20a841e941b780020664007800303160b8c02081ad8c0e06a61ba8b3683330624007800302ca06620d2c60b05c5062600780030312062c0c78a3a8333035c0c5418f80021ca461b418b866a0e5c1e74189800206243b78162831300040078041002e0b7c306837482bf03341d581a0801f003c001815f170e0e3c0b28187871e2e1c0ba925707224f9a0bac0010d961cac5144165920a00020afc15f02c905c60e5839103190596166800282bf0004001838f170e35142c384e6829f0e9c55c413793d22c92093c1cb074e0332079c73b0e7a0bac29a853b278e4a2a051c82b0001003e0078003014606841cb818c8147003c0038127029e003c00381c481370004918895b01e64b1c17e9514801f000404d880f00060e0c0078e670fce004c0f28055026e041c70d8321093612641f1923108660984754400f8136000c1c1800f02b251e403580a3153605763268329101e16f42ee8157233602343be808b19a21a4c2198d8121fd028e5758397153901ae00081590652203c7f9809d00d606ec9638a7703ba028ca3a4159800207949bb8f1902b206f423092310b76422c754400f8136000c1c186a502b200bc5ec880f001d05660008f6f1e31054e43e800082a32bbc1cb8aa081971c9471c409b8002032c001809b1cce004c732409b8002058c001809b0a2628ea04dc00106520e0c009872b28f251d404985b909a62c0ca4887c70bd617c43be864102de0f8c682809b1b11032e0658d2a829f0004303861303363a940d04149a722017a0a2ceeb000104fe0008e7317c6084c2f940c1800244bc2f784050bd500163298651053e0304002412f98325222008c64d0021048e57a8b9315e10316000839d0e7614d439e812100ea0b5414d80c506cd04861ce814f2716054a08cd0eb000103b68aa80ec8213000431c863701ea053c29a85fc81bb050432783e72135031e9e88b1481770abc53140b5a25e0002055cc530001027e158811901b901a600080ef1fa1019e19b8e7506f603f40af405da4fa0002003c0130001000e001805d02f205a410c80c70002017400180071976094202ec00300ce0484033805d00d227d45848b6d10421f5a034c0ab00cf00040018007013e01740018f4f00ce2c2458e8af3066e1e5c0cc8c7280cf000c7a7805d000e02ec0848001016a0fa43cb86f11976019c0348ab115720cdc79781e713410426000800700063d3c05d80b51976042205ac0b5000102ee0018f4f000e048c09780010de232ec3eb80bb132e27544e68c4b199104be0008ae513b2048c0018f4f00ba001c3ad8cbb1b7208145598aff131e4d5437a8a8118361f443e98339067609c43c593911441048e00080031e9e001c05acafd15ce0cdc9aa8cbb1569019e21c83e91322266c0338c3910663cbc8a48c4d13ca02d2084c05d0006276458082050c9a1714115405d800601740848121940a2c445928b7910462bea084c05d00063d3c13d810913ea2c24579882316d9042602e80ab80063d3c13d80070de2307c58589f9017501760008003000e017404fcb7316222bec7a7833726aa32ec5644089886e450a02ec0010212) (ReplayFast.packedGroup 6 0x6101800084df4cac000426b997e0002133ca2f0001098e5f18000819f033c000416f82de0002130cf450001095e20e800084ab0f4c0004251a76a0002127cc430001052e0a58000849b496c0004249875a0002122c3d10001090e7528000847f2ecc000423d8ede000211dcb97000108d673980008467435c00042319b460002117cf01000108b68d9800081cb039400040a5814a0002115ca11000108a616b8000825304a4000422797420002112cd3d0001088e6278000843f523c000408f811e0002070c0e1000108767f98000843752340004219a8ea000210ad3110001010602080008187030c0004105820a0002107cad50001082e0138a14840f0b240004205a3e20002100cdf3000107fe8e0800083f7280c00041f9804e250a0fbc1ff000107d645f800083e738d400041f1a80e00020f6d2d1000107a6907800083cf48c400041df971a00020edd45900010766013881c83af446c00041d3a23a00020e8c02710ad07267348000838b2e2c00041c190a600020dfccb5000103c6078800081df03bc00041bd804e0eba0ddc027043906de1b38000834f0d8c00040db804e036a0cec40f0001066e2088000832f101c000418986be00020c3c233000105d6113800082c708b4000414d84620002093c223000103ce1d8800081db0ed400040318766000200ec00101de001c05185ef170e006e3208d848027006c0018013003a042c0fa80030026007400385bd0eb602ca00ec01b0026007403481c48037000c009801b00622cdc076860702162d1a076c01b006251ca02ec1fd03aa51240798a131d2e1ce431f403180ba006c001801300621bc43cb80ed0216001c5c387d7131e2ea460d899717ae01dc58a89e515722c9c5758b3f012a4e4422d824724162f243e8833b1275042e00080ef171a225426c943c81db017400d8013000210745d2405d8006004c0188007170e1f5c4c78c1b00ba03b4400877d251a02e2076c0030866075484080b880bb001c009801b03fa01745d24095a94e2c5202ec001000600c400380ef171a44bc2df867318f500c600083b500b9006e0008013000e000c92d8069170e006c2de8031012a2d1c3268d850e8e02ca06fc1d1033a065c7c140b380021c9492d8d3d04b202cc8e380cb2382533c03a814d126502ce000875b289234f48e440958002001c009925b170e1f5c4c78ba9183600c403486f10f2e043403b8b1515722bac59f9391087e116c5e48ecf11f61bd203bc0270fae26444788c391246319c003810d00060f042e2864d1c2646b479782bd00c2458c52e89410aa615242f386f701663ada037c7d7132230e48b1898f18364e448d68f2f057a171432689231c2623c400183c108825014767821a80c3009c4c88c39235a3cbc15e85c50c9a248c709898f183623c4633800307822b9c58e8175142e116c76780610d3e106c46c84028063006c0188012808b3e040224031800216f439286a516aa471c8df80748037004c03489c70002004c0348003000e006c00881fd24b62e1c39287d71b0a263c3a38c1b17ce52ac21f88010efa0baa00dc00103fa496c3ad818903aa032c07980e11816533a009c0310036066c06f80310036066c00380d30026049c06687d7131e306c4c88169039604340378399031a317c03b939102f2482437286f50632008c04a4077800e049c3eb898f1836200c34988010efa16f45aa8001031a033400381cb000605e437a818904fe07541ce80f92a5501be018801d0037000400380310026049c3eb898f183605a400180ef00de00c40e2800101de001c0188013024e1f5c4c78c1b02d2000c00d806f873220043be928d2495006e001801b000e00c400981270fae263c60d816902d60e646194031821601dc6528077000e004c0858b870fae266c419898f1836265c5eb8991187200c435a806f01da37746c282bd171231e4661800724ae509c9c8816281db001c086864d0ca60d6c32889e5167a2baca35939105fe0a7c21f8ccb10f620040e88a3e80df001c5c3800300de03b46ee410b8026001c00183c109ee042c5c38077030e28145b58dbd164a2d1c4c889970b8a193461c88f117ae423c6c291630ea6020c5b98a4b05fe23fc372887125e6244c2528b4a830f13dc3cb8181800e2e1c08687d7026e26444cb898f18ce361463c8c4b17ae306c5d48cc303022c6c55f8b6315e248bc9c8845b1d9e10fc85b88fb22bd06060038b871bba0af44788923021a1d4c0ba939107fa020c79d8839280a2b0442c804b206e20020bac027057a000c1e08b15163a2b9c4a185c508b63b3c50b817702da1a7c2f3862b02c3060420d40778002001c085803101de000400185ef23a219f433c840f053a0f64a5b807707be3ddc29881610a7d04de326835b0ca2279455c8b3d026e2cfc095c341226e0fda085c0010062000c0ea80450cd23e0488d8bda81db0f8c014c1d500520112037c06f00050116022800080df0004320804583aa042a014c02907bd00c60228ba50062004c022800101de000c2f78b8d0aca105c96884dd00de2f02018c045174a0004001804501de03b42f5901f03aa00c2076c0010ce619bc03a81d51be501160098003008a271c076801a808b004c022812b0022001c5c387d71b0a37744c88997131e0af463c8bd71836330c156826f290e180c34f8be716b2))) (q (q (ReplayFast.packedGroup 6 0x1c31740118006053c00386410c9a004454e880f033e3b1202dd3911e75009e01380030032017c10e827f04b2016c32085ef0bd6006c90682a528920624a5b405f800601640138019000e11143eb899118f2330c02d86470ca22c645ac8b57157a04ac5b0405b8032001c22280031b0a37743a383e3288e52dc6bd81e880b30a2c0ea81d718ba0f7c155829d0425012611b804880a7065c094845905cd009e001814f0032001c73387d7132231e466184630782009c3208d851bba1d1c0248a3300a61d4c0b381d8809307ac024807e80a7001c0018a3b082e01cc2ad8565223e08ba024c80f0609009e00185eb0bde03c413f801b1c2a0a9409494ce8037093c02c8075053a0eea00cc019000e006c0d283ce8037006c00c825f000e1e5c1c792e1132231e46618027000e02dc3058aad154604f45524027800e2a7458a8b47167a017c59f401f837e0ca401c81e304fe007a00dc003003209cc0798197000e009c00d864d0b8a1f746c289a1031651e46b7815102ba2f6200dc003005a001c0a782ab0316006a016c457054608ca013c003003209cc00387470c16009c91b8aac804f18bc8cd8bd880330064016800700060cd40c58d850c8201240138b6516c62dac4038b1a804f000c01680070032062c6c286410fae264461c87df009205ec63c825f00a61944013405398721f7c1f1864100060aac62e82a3272a1d1412a863500b5012611f824f0431006601a802d04be001c001801925c20e3c4c8898f1b0a31e461c8c1b0ca2194c3ef804916c62dac58d8ecf272248249bc40499b0a194c3288641004f33ec013403584321d7c024402d805a1d245b189f10ea21e5c3a3825f000e000c19a818b23063abc60f843f08a22c6c01a9521063a0022016c02d16da2d94029918280bf0ea409e405393f2001c553825f00062f3c09e8b1f0c2203cc11481c9013a2d6a016c747005a001c024838e805b1f5c4c88c791986263c60d800303ee00b43a3804900a62c745798b73087e370c4008b590efa47446aa8aed0491014e00187d7132e2f5c0fb874704be001c02f806116d62ab4372807700f237741f1861100a62d8203cc0710e8e19043238b610206093ca0a85ea80ef001c556807501e2492c8024061933620cc4c78c1b027a2bc421f8dc31ae245145ab8a5d043a42a202fc7d7131e306c4cb8bd713221d1c0038b2515322c6c5738ecf0eaa1b940258a3902ce194c03a8ddd07c6184458c8053a496000c50982a5011e133429984251a7e12ca025c69f08a2200a024c00303ee001c0cb80f3065208fc10c824502de51242668533096609746d884ef0dce014c0a58a43051100b63a3825f000e000c0168b6d16ca460c01a80c713f204f458f4035832e03cc11f8219042a0914337816f0b32511c0ad84cd1bcd00b60018007035a07dc14581d503ae086403a83db01e219cc0d7401983ee0a2c0ea81d700ea317417d40138216095a003c013000e006400ec171030605a41cc8c1f02f1006600180130092007400c810b000e00b45c38d850fae19044c8898f1872306c3ef83e3006a19340258b40806b1a9401a81990c72082436e855d02aa08b403a812d030e06da016c0190006012400e810b000e094412683e30fbe495c2ba89a68033000c003801300920074085802d05da017c5c387d7131e306c00c860700972c545758b3f26162d1a016c4f70033000c0038013009200743a38035021a042c02f8b87005a37743eb8997189601e42e289911246384c4cd883311e20af435a80770e9e006403083fd05820bfc41d887b0096037c8ca80bb16e6350c56440bb8fae263c60d814880c3001c0308b248033001c3eb898f18362b9c57d83fd2722006203bc0030026012400e810b0de201dc5bc4079857a2c544f28b4115d62ae459f83fd0e9e02ec6a1402d800e2e1c02486b50026043432686510ca60d6c3ed89e516822bac55c93390ea20c3c4cd82ff106621ec016405f8006012400e8747021603b40a6824d045a086c0f940358d4a082401a86691f02075c1168187047207b4a5b8125053217fc38884ad01c100d635281990c7200d436e86d902aa155c2c281d7045a01d400a812d030e0a5410382d2803b05d400e805f0026001c17183350c9a078202fc01302ea007400395530c9a058c27b8079170e048c6ee82bd2306004c0038b870fae264463c812f131e306c8b9818127220ff402f416380260bb43a48b8880f3004c8c18175003a004c171864d066a000c3a38049000e45cc21f9339072235c44c8898f1bba31e460d83e3057a04bc9c888010efa355403c82ed00bf455402f407981da07ec0d3810f22ae03840b1807882eb000c00380130092080419a817503c336141c8838d167105d60098049000e082435280030c82066401a86dd0db207842ab858503ae01d400a829507b24a7c02d8175241908063a380b9053a067450941b5a49619e410281ed1af608040fa81b51a361cf2138c66f0ce607b40c3807480d3393406d40498026005c0248069000e2e1c632800700262f9ca55843f100228243018f06809301a4024824d1749086e3889321099e080e88f80e080d301240038013047a03bc03482570bde2e1c39986730c8236143a3821a809300740098048803b001c00180ef014617bc2f8801d0aca1d1c0eb81ed1af6284a013c02704ed) (ReplayFast.packedGroup 6 0x203c5b78b670dca2df457b80a1043a11240208ac5048e32cc4628c4b17ae35743be827f04da2ccc398897f06021f12020c0f300d5009e00b8021000600942318b6716fa2dbc3cb8b5d0c8e1a5c01383c1032e01045a18601061a26844a28a8b07963cbc3aa81f902e605b43628f8311e22bdc1a689b31c4e3742020c00316ba1a5c5b386e515ee010456280610efa013402d406198ea1ffa026c0170d2e1d1c13f8761249e03c44d99185048901060cb823f00c2533c22c822703560702013c003004a2d745be8697004e2d0c2e2803c804f000c5868b7d004a2d745b78041158a2bdc05080271552077c05a81190aca105a020c0170042000c5868b67004a2d745be869708c62dbc12f8af7014200f42248a4f0b9a172c4da89b3118630e492783cb207a40c4041829f1192123c1258e750702045c0de4025804a007c0018041004a2df45868af701420134562800316de000c5b384490dca03645548cb3118a2f5c6ae877d17b2203c2de819f293a3e02026c041004a203c079806302b21a9431c877302124c140f381a6808300bc012c14f00062d745b78b670dca2df45868af7014200945a1806f09ee0104562824700da26d44d988a5116230e46ae871f0b8e01343c48a7280df000c1b68b4280830104317404d8006005c5b383cb009901b600b800300422d9c3728345069a11248688ea710060d441968903009a269c45288b1103649fc64a404d8006005c0108b67207640c414f40258006028457b8b0d16ba2df45b78025158a009c0c88aa8804f000c00b802116ce0d341238449072632cc6a788c111861e2463c8c39136a3fb41e5903d21a229c2012c0f304321d7c0264021800627f200bc003039d00460eb8075077e0392004c26f046a222a003c1d703360242001c00700120684054800902d2001c0d081790006072c1d4801700e6060a001c009002201ec00181c504b2051401a81ff0042089200bc0090022001c1628db906e100260048007071e002400880070006071473340098012009c012806d0412002400b8011000e000c0988035029a0ac40ce8f211bfe06da036c0250012000c0088017038a04c4013405f817e02e40ce829d272a24d2004c0250fae266c419898f1836017c036935f0d3e1a74004807f065601dc1fa923f00f2307c037809480ef001c05b400980be00943eb898f183601b49af869d0d3e1a5c4cd8833132e36fc4c88c39002201dc195800907ea48fc03c8c1f01ce10fc4ea80ba80f350148cf8eda80131f5c4c78c1b26be1a7434f8697132e36fc4c88c390022412c5738b19163a2774042800904be04c203bc00323da2d6c40080350efa24d2036c05f004a1f5c4c78c1b132223c461c89230022001c00183c108c6071403680770c9a171479791ad1c2601fc863952103b205dc305816d00f2179c54a8f3d183e4554228816080ef1f5c4c78c1b16822cfc4f28aeb1412548460f915508a201dc1b4406d8022000c0e2805f004a001c098809f1475017e01287d7131e306c03685d100be023403f408f8a6a1d942cc911f0c7e14ac07b408d8ba2001c30580b700f24c2c54a407f800e34ba036c05f00da2d0459f8095183d01b60088007000601b4151807f03ae0984a2380f1211901fe3b2813280bf000c00880bf00bd01de55c8aeb000e2a743eb898f1752265c5eb943118a238ec39086eb09be03ec38b406d80060aac3208d850e8e004400380e300da09c4809813e80bf004400380d10c5d01760eb83db07b20554a4d40458eb6512406481d5003e01741558e970c7e156c0eb4035843a4952014c14d0e4e09ac2b78c7b01e207b2012c0250051003e10e800f044500a6003801101921d6c00183bf04b207fc0148bd90e4a471c065822503ae039403a40298eb636e41118a3b01e2003e007818724a900960088007000600a43178bd9004a0262014c75b000e36e408f8a3a803f01140ce8028803b203c016819701e6007a008c011000e06840548011006a017c00e40738732307a02fc01101a605e4372803500060f54039805f019a31440c64073802201ca01ac011000e06840bc803503960ea43eb898f183601dc06680070342072c1d4816901a606341cc8ccb048e1bd43498ebb19fd01de039800303ee47440b483990bd60874400827f0efa355400d4073800e103201ac011006a03340bc8003031a091c003815f08c601cc0b4879701a6068410883c10fae26444cb898f069a23c46258bd7183633fc4ca804b06d20d4448088a9009240bc0b580470d2e30cc12084eb0f721702039c05900050186946805b048a03c413f405f847e086433c824e80b74a340678d550dce0914078803a804f001c4a8401983720d3a008c00700220f3c0d280110032009c00383cf0006184430982df035208740818073033a0a741df94b707b2083c8d740278022000c0cb8007079e184430982df035208740818065053a1b9c1ef8c8d22450046013801100be0064003844500c237746c282bd0fae264463c8cc3131e306c4cb8bd7016e0ff403b807900b6254203cc0071a4501de00386b880c304dca38405f8006075402f80b9033a2f6a02fc007004e18ba008c0190022001c9e440118006065c00c802700be094c4078011005a001c4c88c390fba01840ab85bd299e005404686e102fe448c24580c280c3009c0038bd880bf)) (q (ReplayFast.packedGroup 6 0x3a45ae800b155100360018005014a2b141c98b6f048e118c5be8797089239d46a788c511861e243c58c4b136a1d6c8688db9010e2ccc45782ee8017053c00b8003000a02945628af707262dbc123846316fa1e5c58680a1089239d46a788c1118a230c3c4878b1872233c62589b50eb63fc48688db9126e25fc59940058006005c0108005078200345908b6f16ce1b945be80191552007400f8ac5068244dc1d280151686171432683450036002c21f824700460abc14f841b1cb603f46d4400b8042005c37285c50c9a006c1a283a5226e0d040128023055e0a7c160841b10d6342472d869f136a26cc45888f11f062d2c05e81d10016149a012c021002e0d043728443105a106c1b489a7135a0abc48088a511620ff40e380d502fa182405e824103a1006e7678789136a26cc45288f103661c6a00ac00316ce2df40068b2116de007c5628015000a2bdc056877d251a006a00fc003003a005400c8005001a2dbc3cb801f03ee006a00fc00304be2aa41e08b2116ce1b945be8b4315ee0e3c893801f0d3e1a741a680170042193401185c506d2021c20d88af010603ac8d68037134e26b425d89251066179c08d864a8047005c1fe8024803f005c010864d0b8a332c8c389b5136626ec3aa8753124a22c461c88f1004620cc19c805722c63e0c4578a1b05fe179c438811b028e0204325401ba3a208742f5827f00ea156488f801a803b007c00ac003002e008400c8aa9001a2c845b38b7d16de1e5c5ae81cd003a2b141a09137074a0054323869715ee449c6188dc322761f4c4d989b907fa23c44a485430c490076001801700420034590801915522d740e68b6716fa1e5c12f80150c8e1a5c57b838f224e370c44d913b137226ec3aa875307fa252441982af1b4e11bc45589170c1e3ce200cc0030042005c002800d16422dbc5b386e516fa006435a801d158a0d0489b802716860d1401c85c50c9a2bdc2489127015a1df43c4803f239600f434f841b055e458c1fe89a71eea44ea01ec003002e00f45be403f8006043427b803f0d3e0da44948616807f005c01ecccb1cfa26ca01cc019003f007c002402781de06d405a401d80060064002800d16422dbc5b38b7d04be059457b801f003a1a7c34e80270006005c5a18b670dca2ccc8e5834d06d2106c44380391f3e46b201cc021002e1d54041916307fa269c5c28d4d067206ec5f5402781da05942de872b0d96013c0fd8521020a13bc13f842b040604d200ec01700062d0c32685c515ee097c3728ccb230e26d44d987550ea635344588c3900460ce48b1820b14361bf200cc003000a00345908015042e03bc05a81df014615940eb8417288a07b200ac003000a00345908059042d00160018017000a2b140068b2100322aa41d28b6716fa2dbc89b80150d6a2c3421c83e915ee145405388c1118630e446788eb136a31346fe80890c42044200cc003000a005435a8b0d001a2d9c5be810d002e000c5908b6f158a44dc21c83e915ee124428a80ad1182230c3c488cf11d62fb46fe40058006005c0068019071e2bdc5908b0d16de2d9c12f80051552009c00a86b516fa10e41f486a5003a0d3401c864106fe44ec3c481c311f100e600180170d4a2bdc5908b0d16fa10e41f48b6f0c7204ec6818dfd0e8e233c4d980fe804f005c010800316862df45908b0d08720fa43728b850c9a1714797833f067a0dfc71989a7135a1e243c5869f124a20cc06e8369083629944438083097600fc2f381bb023a27ca00cc003002e00145a180150d6a00345908b0d07d22dbc5b386e516fa2bdc0508b850d4a00641a6801d004e19041bf8c4d0f12268447c88cd034637f2013c003002e1a9457b8b0d1642112c0cc86391b3a14f409d85ff0066340c08381270e8e533c062401d8006005c57b8b21161a0fa467a8e331366190446781ee803316f439586cb009e1484256842b12ae18da002c0030042005c00c800d16422c3400a816515522df421c83e916de2d9c372821d04fe2bdc050838f000a2ccc1a6801d0f2a1a7c34e841b0106194c012c1c722750076001802116de2d9c57b8b7d16422c3421c86e519ea00f46a589b50b9a172c4618066800b000c010801701422bdc5be8b21161a10e41f485bd0e56040c15483250f8e1df41bf941d1a9e26cc12588cf1d9a001200cc01502ca199c00c40158006008400b800d16422c345be843907d22dbc5b386e516ba085c00a8ac5068244dc00e8aa920864b9c0e683a511d623a489d8d4d187230ac470401d80062c340018017158a02d428a8641036100560018b7d16ba2d9c0518003002e00845548b21161a10e457b80a1071e3f848ef89c511d6239c2aa87550cb6230c60d82af08763b1a006c0250092009c020801d001a2f640cb8253005a203c018919d0b6a00e2006c197012e01440ab85bd032e203c0168253033e0054370800d09e2078c03a8565129501260138041003a0122020c003009a2b14012804116861714586802716de2d9c3728b7d15ee028422482471226531c46083830726463455480f90f7a0154080404d80060094020802716de000c0798b43101e2df40ac804d0d262f642ee919b21fe15a404d404d8006005c01085c516ce1b9405088b11262193458682831f061df43c4878b0282050c2ee841b1666020c80b40418006009c1218aa9161a) (q (ReplayFast.packedGroup 6 0x8400b80110e8e053438884b50e9e1d445b7800d1666001c5a18af700162c845be91270efe20044da89b3124a229461c88f11c76458c14f82c11a1218ec42f80010c9a182403485e680030004003800d00221d1c0a6871126421ceca05859717b200340039321002205340768637000a000c5b78b7d0efe002c320856503a60dfa006c00d001f000c0028b6f15ee2b14123800b09222c845be91270efe49ec5348800801b004405587470013001400b80030022001c5a1800b16422dbc5be91270efe33448be86550c9a2c3402f8b5c800f005c0008003000a004457b800b16422dbc0038009158a4cbc248830f048e00345998733043e089403880f103da492c1068b5d04ca227469b400d8002005c001800b00124cbc008825903fe135c0064009800a000400b8003000e004411e82b1001205340058b2116de2df410491270efe20044d98c39018200d43208679046a37fc3f181ed161900260018b3316ba000c0028b6f00162df4893877f1a722002003c003002e0004008800b0e8e004c997800f0012042c0038733077e087c78f80e4801f0014000800300162c84562830f09222dbc0088af716fa449c3bf800f150225dc5a440138e8e00440a6823d01561c4400980170002000c010800500221364599874f0ea22bdc0058b6f16fa449c3bf8801136a26cc45288cf0182199c2f4826103da0f8c58682211bf9004e0088747015608f451d40118002000c13c400989ae1d1c004400f89ae1d1c137800d846a08ba005c001000609e40058b33001a1ccc1128055001e2d0c3008b5d17b200c4015400f800603a401a8740801b000c07980d7168618045ae81391ef1002e00280010006005c5b78af704f2063c5628247001a002c0078b430c9a13dc5be877f002246b40458cd1134e1a7434f844f114a044c1b44011802e0014001800100162dbc13c818f158a00340078b430c9a171457b84f716fa1dfc3a387510e9e0044016826900262aa40288393003226d44008015086613542db80cf1fb2146200cc003158a091c46188a51aba1c8427293fb0e2d005600280210efe45547678801009610cc20d80651b960aba009c197006208ec1168909045500460018005002e00843a7875115ee091c3bf8b0d01423bb46828c35136a26cc1f986eb114a23c4157872111fe4bca007c4d702890036000800316de09e40058017000a000c0068af70d4a2df43bf805f00862c3405081e71dda112411889b5136e334456288c31b7e19043cd8cb30b365434554400d800a000c57b8b7d0efe1d1c02f80430156079c5628247001e0e0c1c9810f1552061c0ed400b8002001400b800316de2df43bf827908c62d7400586970c8e52d43ff87470ea21d3c4da89b3114a23c40558ac51b12408c00682671685003600280210efe17147c1816d03f20f0c42483c50dd645e2005c005002e000c0008b5d00162d0c32a8af716de2df43bf8279001a361c668869308661124586808f00b9003600b80050006000413c800b16862bdc5ae84f716de2df43bf87470ea21d3c0558ac5048e00345548393001e00b474b82ab011e04540c2801909fe18fa007c00315ee2c3405093c2801b000c000827916fa2dbc0868031001a00b41168e97011d00360018017000a008432a8af70efe13e458680a11dda34141f98193136a0b04461885f231a02c406d400b8002000c13c84d701263f448ad8262800b00040018b748003000c010800f0002002c006800516fa2dbc3ad80c928922b1412d8af7224e12440ff824700222ccc009873b0efa533c6a78801032a1f4419d89b5114a0b62009cd9d26422f6413485ff020e16bc0194011800a00343ad80c9001e000439285bd238e032c11280b30021003e00180011642002c10b4001801a065c00580050036203c00094cf03ba1ec445b86e08003203c016875b032e1cec94680cf1a1a1b9c23d84750b6a14bc000400b80062dbc006800500522b143ad801d1642002c5be801315ee09641df81ff001e2d7400a869718621df43e88060803b000c006800500522b140f88aa90eb636e4599804716de002c5be811f16ba2bdc34b8247072600743be94cf0ffe014c4da951f1132453a00ec73b019e3f8c37392c3039200ea006c003002e002c0028b0d001a2d0c326801d1642313406489a7158a230c28a401b8006006a00ec003000a0294562800b001a2d0c5868b7d16de007403e8af71666015400182471ef2005c407803103ca040407c8107231a386c46083211872515c24d401d80060014006801b96862d741b68725238e08940ed862e801b000c5868b7d003600345908db5136a230c0018b21000a032428a8ac48037000c5be800d164200140648ac50efa2c34005801b006a08740c382d503d1006e00b800316ba095c34b92e7155100360018b0d000a047c0748af701422d740068aa88033075c1ed815501ea07d403a401583fa119a005c0050016011400b800316fa002c5908b0d08720fa40028b6f0eb603245628af70922028428a824705a2353a005c14f0006005c0108b0d00162d0c00280a5158a1bc45be8b6f0f2e2bdc0508247089200645cf8d4f13660e4c61c88cf155240ec7f880d916ba2a2c52e854100290066002875b00161df439d853b0a6a006435280d9015e19b40908638803318bc00ac03102a5002e0018005005e) (ReplayFast.packedGroup 0 0x240078003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466075 : (runProg 6 (evenMask 217) (s2466075,get4 s2466075 0) p2466075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h64 h107 h117 h122 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466075 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3935,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u44 Z2234 44)⟩,⟨⟨(R u7 Z295 7),Z3481,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4007,Z998,Z998⟩,Z1624,Z2371⟩,⟨⟨(R Z499 u43 43),Z3645,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z1806,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3832,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1348 u59 59),(R u7 Z1978 7),Z2812⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3951,Z872,Z872⟩,Z1523,Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3519,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1043 117),Z4024,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u1 Z1647 1),(R Z2404 u43 43)⟩,⟨⟨Z554,Z3707,Z554,Z554⟩,⟨Z1198,(R Z4099 u124 124),Z1198,Z1198⟩,(R Z1851 u108 108),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,Z2023,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3971,Z902,Z902⟩,Z1543,Z2329⟩,⟨⟨Z391,Z3574,Z391,Z391⟩,⟨(R u70 Z1089 70),(R Z4042 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u44 Z2448 44)⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,⟨Z1237,Z4119,Z1237,Z1237⟩,Z1905,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,Z1428,Z2060,Z2904⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3417,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3987,Z952,Z952⟩,(R (R Z1586 u91 91) u127 127),Z2351⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,(R Z2486 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4146 u127 127),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),(R u117 Z2783 117)⟩,⟨⟨Z778,Z3915,Z778,Z778⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2130 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3304,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3939,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1629,Z2377⟩,⟨⟨(R u107 Z513 107),Z3656,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1174,(R Z4084 u115 115),Z1174,Z1174⟩,(R Z1822 u52 52),Z2586⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R u71 Z1993 71),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3955,Z878,Z878⟩,Z1529,(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,(R Z4029 u124 124),Z1057,Z1057⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z559,Z3727,Z559,Z559⟩,⟨Z1207,Z4104,Z1207,Z1207⟩,(R (R Z1876 u5 5) u53 53),Z2689⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1394,Z2034,Z2890⟩⟩,⟨⟨⟨Z162,Z3382,Z162,Z162⟩,⟨Z911,Z3975,Z911,Z911⟩,Z1547,Z2333⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3582,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),(R Z4047 u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2464⟩,⟨⟨(R Z602 u5 5),Z3762,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4132,Z1275,Z1275⟩,(R u6 Z1915 6),Z2764⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,(R Z1451 u61 61),(R u57 Z2074 57),Z2909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u52 52),Z3991,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1609 u64 64),Z2357⟩,⟨⟨Z457,Z3615,Z457,Z457⟩,⟨(R u7 Z1130 7),(R Z4065 u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3811,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),(R u117 Z2787 117)⟩,⟨⟨Z787,Z3921,Z787,Z787⟩,Z1485,Z2161,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3311 u124 124) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3943,Z849,Z849⟩,Z1513,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4015,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1634,Z2381⟩,⟨⟨(R u44 Z531 44),Z3670,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1184,(R Z4089 u127 127),Z1184,Z1184⟩,Z1835,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1382,(R u71 Z2000 71),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3961,Z886,Z886⟩,Z1533,Z2306⟩,⟨⟨(R u1 Z370 1),Z3553,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R Z4033 u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R u107 Z2421 107)⟩,⟨⟨(R Z575 u108 108),Z3737,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2042,Z2895⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨Z921,Z3979,Z921,Z921⟩,Z1553,Z2337⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4051,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2471⟩,⟨⟨Z612,Z3774,Z612,Z612⟩,⟨Z1283,(R Z4137 u124 124),Z1283,Z1283⟩,(R u6 Z1923 6),Z2768⟩,⟨⟨Z761,Z3907,Z761,Z761⟩,Z1456,Z2117,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3997,Z981,Z981⟩,(R Z1613 u64 64),Z2361⟩,⟨⟨Z466,Z3623,Z466,Z466⟩,⟨(R u71 Z1146 71),(R Z4070 u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1777 107),Z2541⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1333,(R Z4156 u115 115),Z1333,Z1333⟩,(R u7 Z1965 7),Z2792⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3947,Z860,Z860⟩,Z1518,Z2276⟩,⟨⟨(R u71 Z313 71),Z3510,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4019,Z1035,Z1035⟩,Z1638,Z2390⟩,⟨⟨Z538,Z3691,Z538,Z538⟩,⟨Z1190,Z4094,Z1190,Z1190⟩,(R Z1847 u108 108),Z2613⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,Z2005,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3965,Z895,Z895⟩,Z1538,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3566,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4037,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1699,Z2437⟩,⟨⟨(R Z579 u108 108),Z3749,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1231 57),Z4114,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u117 Z1890 117),(R u117 Z2742 117)⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u91 91) u124 124),Z2049,Z2899⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3410,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3983,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1563,Z2343⟩,⟨⟨Z440,Z3599,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,(R Z2482 u108 108)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,⟨(R Z1293 u58 58),(R Z4141 u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1938 70),(R Z2777 u53 53)⟩,⟨⟨Z771,Z3911,Z771,Z771⟩,(R (R Z1476 u89 89) u125 125),Z2122,Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3471,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4001,Z992,Z992⟩,Z1620,Z2366⟩,⟨⟨Z474,Z3639,Z474,Z474⟩,⟨(R u71 Z1153 71),(R Z4075 u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1344 u59 59),(R Z4164 u127 127),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),Z2797⟩,⟨⟨(R u1 Z804 1),Z3931,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u107 Z2214 107),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3936,Z814,Z814⟩,Z1502,(R u44 Z2235 44)⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4008,Z999,Z999⟩,Z1626,Z2372⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,⟨Z1168,Z4081,Z1168,Z1168⟩,(R u44 Z1808 44),Z2579⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z1979,Z2813⟩⟩,⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨Z873,Z3952,Z873,Z873⟩,Z1525,Z2289⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3521,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1045 117),Z4025,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1649 1),(R Z2407 u43 43)⟩,⟨⟨Z555,Z3708,Z555,Z555⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,Z2025,Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3972,Z903,Z903⟩,Z1544,Z2330⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,Z2450⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,⟨Z1269,(R Z4120 u124 124),Z1269,Z1269⟩,(R u6 Z1909 6),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z745,Z3900,Z745,Z745⟩,Z1431,Z2061,Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z956,Z3988,Z956,Z956⟩,Z1587,Z2354⟩,⟨⟨Z451,Z3611,Z451,Z451⟩,⟨(R u7 Z1126 7),(R Z4062 u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,(R Z2487 u108 108)⟩,⟨⟨(R Z630 u69 69),Z3789,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4147 u115 115),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),(R u117 Z2784 117)⟩,⟨⟨Z781,Z3916,Z781,Z781⟩,Z1481,(R u44 Z2132 44),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3305,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3940,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,Z1630,Z2378⟩,⟨⟨(R Z521 u91 91),Z3661,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1176,Z4086,Z1176,Z1176⟩,Z1828,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,(R u71 Z1994 71),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3956,Z880,Z880⟩,Z1530,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3546,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4030,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,(R u107 Z2413 107)⟩,⟨⟨Z564,Z3729,Z564,Z564⟩,⟨Z1210,Z4105,Z1210,Z1210⟩,Z1879,Z2692⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2035,Z2891⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨Z913,Z3976,Z913,Z913⟩,Z1549,Z2334⟩,⟨⟨Z421,Z3585,Z421,Z421⟩,⟨(R u70 Z1099 70),(R Z4048 u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2465⟩,⟨⟨(R Z604 u5 5),Z3763,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R u6 Z1918 6),Z2765⟩,⟨⟨Z755,Z3904,Z755,Z755⟩,(R Z1452 u61 61),(R u57 Z2081 57),Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3441,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u52 52),Z3992,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1610 u64 64),Z2358⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨(R u71 Z1139 71),(R Z4066 u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u43 43),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1324,(R Z4152 u127 127),Z1324,Z1324⟩,Z1952,(R u117 Z2788 117)⟩,⟨⟨Z789,Z3922,Z789,Z789⟩,Z1486,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3312 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3944,Z854,Z854⟩,Z1514,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z310 71),Z3506,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z4016,Z1031,Z1031⟩,Z1635,Z2382⟩,⟨⟨(R u44 Z534 44),Z3680,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1186,Z4090,Z1186,Z1186⟩,Z1837,(R Z2593 u122 122)⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,Z1383,(R u71 Z2002 71),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3962,Z889,Z889⟩,Z1534,Z2311⟩,⟨⟨(R u1 Z373 1),Z3557,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2432 u127 127)⟩,⟨⟨(R Z576 u108 108),Z3739,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1225 57),(R Z4110 u124 124),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1884 117),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2043,Z2896⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨Z924,Z3980,Z924,Z924⟩,Z1555,Z2339⟩,⟨⟨Z433,Z3595,Z433,Z433⟩,⟨Z1105,Z4052,Z1105,Z1105⟩,Z1730,Z2475⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R u6 Z1924 6),Z2770⟩,⟨⟨Z763,Z3908,Z763,Z763⟩,Z1457,(R u44 Z2118 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3458,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3998,Z988,Z988⟩,Z1617,Z2362⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨(R u71 Z1148 71),(R (R Z4071 u91 91) u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1783 107),Z2548⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,(R (R Z4157 u115 115) u127 127),Z1334,Z1334⟩,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R Z2168 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3948,Z863,Z863⟩,Z1519,Z2277⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3512,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1037 117),Z4020,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1639,Z2392⟩,⟨⟨(R u44 Z540 44),Z3696,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1191,Z4095,Z1191,Z1191⟩,Z1848,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,Z2011,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3966,Z896,Z896⟩,Z1539,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2439⟩,⟨⟨Z580,Z3750,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4115,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u117 Z1892 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u91 91) u124 124),Z2051,Z2901⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3984,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R (R Z1582 u91 91) u127 127),Z2345⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨(R u7 Z1118 7),(R Z4057 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,(R Z2483 u108 108)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4143,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1940 70),(R u117 Z2780 117)⟩,⟨⟨Z772,Z3912,Z772,Z772⟩,(R (R Z1477 u89 89) u125 125),Z2124,Z3178⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z4002,Z993,Z993⟩,Z1621,Z2367⟩,⟨⟨Z477,Z3641,Z477,Z477⟩,⟨(R u71 Z1155 71),(R (R Z4076 u91 91) u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1801 44),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1345 u59 59),(R Z4165 u124 124),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),Z2805⟩,⟨⟨(R u1 Z806 1),Z3932,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u123 (R u107 Z2215 107) 123),(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3236 u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),(R Z3937 u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,(R u44 Z2236 44)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,(R Z4009 u124 124),Z1000,Z1000⟩,Z1627,Z2374⟩,⟨⟨(R u107 Z504 107),Z3652,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1170,Z4082,Z1170,Z1170⟩,(R u44 Z1810 44),Z2580⟩,⟨⟨(R u70 Z668 70),Z3835,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1376,(R u71 Z1988 71),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3324,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3953,Z875,Z875⟩,Z1526,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1048 117),(R Z4026 u115 115),(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1653 1),(R u107 Z2409 107)⟩,⟨⟨Z556,Z3710,Z556,Z556⟩,⟨Z1202,(R Z4101 u127 127),Z1202,Z1202⟩,Z1863,Z2685⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,Z2028,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,(R Z3973 u124 124),Z905,Z905⟩,Z1545,Z2331⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R Z4045 u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,(R Z2459 u64 64)⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,⟨Z1271,Z4121,Z1271,Z1271⟩,(R u6 Z1912 6),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z749,Z3901,Z749,Z749⟩,Z1434,(R u57 Z2070 57),Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u52 52),Z3989,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1589,Z2355⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u7 Z1127 7),(R Z4063 u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R Z631 u69 69),Z3792,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4149,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),(R u117 Z2785 117)⟩,⟨⟨Z784,Z3917,Z784,Z784⟩,Z1482,Z2135,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3306,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3941,Z845,Z845⟩,Z1511,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,(R Z4013 u127 127),Z1004,Z1004⟩,Z1631,Z2379⟩,⟨⟨Z527,Z3663,Z527,Z527⟩,⟨Z1178,(R Z4087 u124 124),Z1178,Z1178⟩,Z1829,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u71 Z1997 71),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3957,Z882,Z882⟩,Z1531,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3547,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4031 u127 127),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),(R u107 Z2415 107)⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,⟨Z1212,Z4106,Z1212,Z1212⟩,Z1880,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,Z2038,Z2892⟩⟩,⟨⟨⟨Z164,Z3385,Z164,Z164⟩,⟨Z916,(R Z3977 u127 127),Z916,Z916⟩,Z1550,Z2335⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2469⟩,⟨⟨Z609,Z3767,Z609,Z609⟩,⟨Z1280,(R Z4134 u115 115),Z1280,Z1280⟩,(R u6 Z1920 6),Z2766⟩,⟨⟨Z758,Z3905,Z758,Z758⟩,(R Z1453 u61 61),(R u57 Z2083 57),Z2911⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3443,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u52 52),Z3993,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1611 u64 64),Z2359⟩,⟨⟨Z460,Z3619,Z460,Z460⟩,⟨(R u71 Z1142 71),(R Z4068 u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1771 u43 43),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z641 6),Z3817,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1327,(R Z4154 u115 115),Z1327,Z1327⟩,Z1958,Z2790⟩,⟨⟨Z790,Z3923,Z790,Z790⟩,Z1487,(R (R Z2165 u105 105) u108 108),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3313 u124 124) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3945,Z856,Z856⟩,Z1516,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨(R u71 Z311 71),Z3508,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,(R Z4017 u91 91),Z1032,Z1032⟩,Z1636,Z2384⟩,⟨⟨(R u44 Z536 44),Z3689,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1187,Z4091,Z1187,Z1187⟩,Z1841,Z2607⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1384,(R u71 Z2003 71),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z892,Z3963,Z892,Z892⟩,Z1535,Z2317⟩,⟨⟨(R u1 Z376 1),Z3563,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4035,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2435⟩,⟨⟨(R Z577 u108 108),Z3743,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1226 57),Z4111,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1886 117),(R u117 Z2730 117)⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2045,Z2897⟩⟩,⟨⟨⟨Z190,Z3403,Z190,Z190⟩,⟨Z925,Z3981,Z925,Z925⟩,Z1558,Z2341⟩,⟨⟨Z434,Z3596,Z434,Z434⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1731,Z2476⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,⟨(R Z1291 u58 58),(R Z4139 u127 127),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),Z2771⟩,⟨⟨Z768,(R Z3909 u91 91),Z768,Z768⟩,Z1462,(R u44 Z2119 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z3999,Z989,Z989⟩,Z1618,Z2363⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨(R u71 Z1150 71),(R Z4073 u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u115 115),Z2551⟩,⟨⟨(R u6 Z648 6),Z3825,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,(R Z4162 u124 124),Z1336,Z1336⟩,(R u7 Z1968 7),Z2794⟩,⟨⟨(R u1 Z800 1),(R Z3927 u115 115),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R (R Z2169 u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,(R Z3949 u91 91),Z866,Z866⟩,Z1520,Z2278⟩,⟨⟨Z315,Z3515,Z315,Z315⟩,⟨(R u117 Z1039 117),Z4021,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1640,Z2396⟩,⟨⟨(R u44 Z543 44),Z3701,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1194,(R Z4096 u115 115),Z1194,Z1194⟩,(R Z1849 u108 108),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1388,Z2017,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,(R Z3967 u115 115),Z898,Z898⟩,Z1540,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3570,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,(R u44 Z2440 44)⟩,⟨⟨Z583,Z3752,Z583,Z583⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u117 Z1895 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1425 u91 91) u124 124),Z2054,Z2902⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3413,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z3985 u91 91),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R (R Z1583 u91 91) u127 127),Z2346⟩,⟨⟨Z443,Z3603,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,(R Z2484 u108 108)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,⟨(R Z1295 u58 58),(R Z4144 u124 124),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),(R u117 Z2781 117)⟩,⟨⟨Z775,Z3913,Z775,Z775⟩,(R Z1478 u125 125),Z2126,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3477,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z995,(R Z4003 u115 115),Z995,Z995⟩,Z1622,Z2368⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z656,Z3829,Z656,Z656⟩,⟨(R Z1346 u59 59),(R (R Z4166 u124 124) u127 127),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨(R u1 Z808 1),(R Z3933 u124 124),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u123 (R u107 Z2216 107) 123),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3237 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),(R Z3938 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u44 Z2237 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,(R Z4010 u124 124),Z1001,Z1001⟩,Z1628,Z2376⟩,⟨⟨(R u107 Z507 107),Z3654,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1172,Z4083,Z1172,Z1172⟩,Z1812,Z2583⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,(R u71 Z1991 71),Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3954,Z876,Z876⟩,Z1528,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z558,Z3725,Z558,Z558⟩,⟨Z1204,Z4102,Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),Z2686⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1393,Z2033,Z2888⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z907,(R Z3974 u124 124),Z907,Z907⟩,Z1546,Z2332⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2463⟩,⟨⟨(R Z601 u5 5),Z3759,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,(R Z4122 u127 127),Z1274,Z1274⟩,(R u6 Z1914 6),Z2753⟩,⟨⟨Z751,Z3902,Z751,Z751⟩,(R Z1450 u61 61),(R u57 Z2072 57),Z2908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u52 52),Z3990,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1601,Z2356⟩,⟨⟨Z454,Z3614,Z454,Z454⟩,⟨(R u7 Z1129 7),(R Z4064 u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3810,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4150 u124 124),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),(R u117 Z2786 117)⟩,⟨⟨Z786,Z3918,Z786,Z786⟩,Z1484,(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3310,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3942,Z847,Z847⟩,Z1512,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4014 u127 127),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1633,Z2380⟩,⟨⟨Z528,Z3665,Z528,Z528⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,Z1831,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,(R u71 Z1999 71),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3958,Z884,Z884⟩,Z1532,Z2304⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),(R u107 Z2419 107)⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,⟨(R u57 Z1220 57),(R Z4107 u115 115),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u117 Z1881 117),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1401,Z2040,Z2893⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨Z919,(R Z3978 u127 127),Z919,Z919⟩,Z1552,Z2336⟩,⟨⟨Z427,Z3591,Z427,Z427⟩,⟨(R u70 Z1102 70),Z4050,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2470⟩,⟨⟨Z610,Z3773,Z610,Z610⟩,⟨Z1281,Z4136,Z1281,Z1281⟩,(R u6 Z1921 6),Z2767⟩,⟨⟨Z760,Z3906,Z760,Z760⟩,(R Z1454 u61 61),(R Z2086 u43 43),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3994,Z978,Z978⟩,(R Z1612 u64 64),Z2360⟩,⟨⟨Z463,Z3620,Z463,Z463⟩,⟨(R u71 Z1144 71),(R Z4069 u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1774 107),(R Z2511 u53 53)⟩,⟨⟨(R u6 Z642 6),Z3820,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1328,(R (R Z4155 u115 115) u124 124),Z1328,Z1328⟩,(R u7 Z1962 7),Z2791⟩,⟨⟨Z792,Z3924,Z792,Z792⟩,Z1488,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3315 u124 124) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3946,Z858,Z858⟩,Z1517,(R u44 (R Z2248 u43 43) 44)⟩,⟨⟨(R u71 Z312 71),Z3509,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1034 117),Z4018,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1637,Z2385⟩,⟨⟨(R u44 Z537 44),Z3690,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1189,Z4093,Z1189,Z1189⟩,(R Z1846 u108 108),Z2610⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1385,(R u71 Z2004 71),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3964,Z894,Z894⟩,Z1537,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3564,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4036,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R u44 Z2436 44)⟩,⟨⟨(R Z578 u108 108),Z3746,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1229 57),(R Z4112 u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,(R u117 Z2736 117)⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2048,Z2898⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3407,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z947 u115 115),Z3982,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1562,Z2342⟩,⟨⟨Z437,Z3598,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4055,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,Z2477⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,⟨(R Z1292 u58 58),Z4140,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1935 70),(R Z2776 u53 53)⟩,⟨⟨Z769,(R Z3910 u91 91),Z769,Z769⟩,Z1468,(R u44 Z2121 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z4000,Z990,Z990⟩,Z1619,Z2365⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R u71 Z1152 71),(R (R Z4074 u91 91) u124 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2560⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4163,Z1339,Z1339⟩,(R u7 Z1971 7),Z2796⟩,⟨⟨(R u1 Z802 1),(R Z3928 u115 115),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u123 (R u107 Z2213 107) 123),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,(R Z3950 u91 91),Z868,Z868⟩,Z1522,Z2280⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z548,Z3703,Z548,Z548⟩,⟨Z1196,Z4098,Z1196,Z1196⟩,(R Z1850 u108 108),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,Z2019,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z900,(R Z3968 u115 115),Z900,Z900⟩,Z1541,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3572,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,(R u44 Z2442 44)⟩,⟨⟨Z584,Z3754,Z584,Z584⟩,⟨(R u57 Z1235 57),(R Z4117 u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R (R Z1426 u91 91) u124 124),Z2059,Z2903⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3415,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,(R Z3986 u91 91),Z951,Z951⟩,(R (R Z1585 u91 91) u127 127),Z2348⟩,⟨⟨Z448,Z3608,Z448,Z448⟩,⟨(R u7 Z1122 7),(R Z4060 u124 124),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,Z2485⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4145,Z1312,Z1312⟩,(R u70 Z1944 70),(R u117 Z2782 117)⟩,⟨⟨Z777,Z3914,Z777,Z777⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2128 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3479,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z996,(R Z4004 u115 115),Z996,Z996⟩,Z1623,Z2369⟩,⟨⟨(R Z496 u43 43),Z3644,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,(R u44 Z1804 44),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),(R Z4167 u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),Z2811⟩,⟨⟨(R u1 Z809 1),(R Z3934 u124 124),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466075 ok2466075)
