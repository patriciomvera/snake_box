import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072801) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 12765570287955625000986)) (node (node (lf 647185) (lf 3260711) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3473749) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959873587) (lf 13422690376) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 8121016421)) (node (node (lf 4093878299) (lf 3408255) (lf 4093878299) (lf 4093878299)) (lf 12416622745) (lf 51132995624981) (lf 62129856929895))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 53332555816989)) (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3375457) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608667668) (lf 125358687682646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 8121098281)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 52232641470535) (lf 140203773485231))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 14362484822) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 139103322218715)) (node (node (lf 3422740499) (lf 3178813) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (lf 119310502125705) (lf 15101321433)) (node (node (lf 10330428900450345582600) (lf 3457387) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11437260579666835849238) (lf 126458870415456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 122060220711062) (lf 25233924152))) (node (node (node (lf 368669) (lf 3522841) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3408201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 139653412798566) (lf 31339638497305) (lf 31339638497305)) (lf 123709085573325) (lf 68726792429613)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 136903762026649) (lf 210015244632126)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 12819325103) (lf 122610379350171)) (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 100066832859176) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 140202833862875)) (node (node (lf 47832446984211) (lf 3408215) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 7584145481)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 1531274456545656852) (lf 69826572574823))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 11275477032) (lf 56628540153895) (lf 56628540153895)) (lf 12819341497) (lf 68725718605853)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 109963242962996) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 9371954918370892693662)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167217803412) (lf 136353804124246) (lf 101167217803412) (lf 101167217803412)) (lf 5302214727) (lf 13282196226605524254760)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 1144045712696983726))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 15033573472) (lf 127005875364007) (lf 127005875364007)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 1892581)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465954168998) (lf 138553498501216) (lf 104465954168998) (lf 104465954168998)) (lf 16040845519) (lf 1941613)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 119311441764505) (lf 208915598770268))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 828759099802173576) (lf 98966247473176) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 128655343566906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308765289750265880) (lf 139653681234026) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1008921229322190992) (lf 130307900350669)) (node (node (lf 10699336765825203077155) (lf 12080701492) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 12685058205) (lf 136903761928345) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 12819292319) (lf 999920078253801626)) (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 117659019165736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 84023517546408279781031942) (lf 3391835) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538930286629) (lf 126458065109076) (lf 33538930286629) (lf 33538930286629)) (lf 14027432133) (lf 6912811049)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 121510330671253) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 12215001142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564857) (lf 68725987057741)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 123157382692916) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 53332690051105)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 125358956118106) (lf 31339772796951) (lf 31339772796951)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 12617996332616565440534) (lf 7584211053))) (node (node (node (lf 6198790635083801870468) (lf 3162391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 972891882211803272) (lf 1925351)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465886920854) (lf 15301738596) (lf 104465886920854) (lf 104465886920854)) (lf 62127843434569) (lf 62129722712109)) (node (node (lf 53328528793625) (lf 16643981317) (lf 53328528793625) (lf 53328528793625)) (lf 11658617006051033448476) (lf 136903762043081) (lf 1711436585126035516))) (node (node (node (lf 1417349) (lf 3326241) (lf 1417349) (lf 1417349)) (node (lf 32438613270563) (lf 116558433779736) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 69825498701903)) (node (node (lf 117110136316053) (lf 3457359) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 139650460008506) (lf 11879702701) (lf 11879702701)) (lf 1053955576194228418) (lf 7449927719)) (node (node (lf 120407194820755) (lf 3391869) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 139104127590605)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 9150593986187708924056) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 1810525)) (node (node (lf 1433735) (lf 3244337) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 126455112319016) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 140202699612367)) (node (node (lf 100615985504407) (lf 3277149) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 8121000009)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 118761551593620) (lf 110620845065368920025317422))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 13422960712) (lf 100616656707747) (lf 100616656707747)) (lf 1548465) (lf 105180088500219139439820828)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 12080513076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120437257) (lf 12986944728738600452128)) (node (node (lf 10330320810210796666888) (lf 3228009) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (lf 14027448519) (lf 1630363545428901930)) (node (node (lf 6375858207) (lf 14630469637) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 122060287959238) (lf 13577312605488510795824))) (node (node (node (lf 368657) (lf 3375385) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 1187952) (lf 92919941079177) (lf 92919941079177)) (lf 1663171) (lf 8265136760400524181660)) (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 139650191573046) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 1925283)) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136309) (lf 128658296356966) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 10805829785) (lf 17046683653) (lf 10805829785) (lf 10805829785)) (lf 12685107357) (lf 136904298930389) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 125354526933016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 15503777959)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 6107586627) (lf 1067481769849749676)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 51133398278219) (lf 2089209))))) (node (node (node (node (node (lf 286725) (lf 2040033) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 15033171975) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 12765570287955624935450)) (node (node (lf 253959) (lf 3309863) (lf 253959) (lf 253959)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 30238650343447) (lf 3490133) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405347) (lf 136352864600136) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 6913040457)) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (lf 16711622837) (lf 1531274456545771588) (lf 69826572574827))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 51133398294605)) (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 8265145767599913156766)) (node (node (lf 118209782145171) (lf 3408225) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 126458199326806) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 7583899689)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576115739) (lf 52232641470487) (lf 140203773452495))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 14630469649) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 123709890977949)) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 119310502109321) (lf 15101321425)) (node (node (lf 88520954929301) (lf 3178861) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579116744491030) (lf 128657893703776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040714443) (lf 16040943787)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 123709622509781) (lf 16711884985))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (node (lf 828759099802173604) (lf 17046683665) (lf 828759099802173604) (lf 828759099802173604)) (lf 46734412161093) (lf 53332690034775)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 15906676933)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 15704391786) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 110016382146554406048989228)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 136904298930377) (lf 210015244501054)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 12819325087) (lf 121510733373595)) (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (lf 13758980293) (lf 7584145449)) (node (node (lf 4093878293) (lf 57349) (lf 4093878293) (lf 4093878293)) (lf 12416524441) (lf 121510599237829) (lf 69826572574799))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 12080021521) (lf 30239724199971) (lf 30239724199971)) (lf 12819341489) (lf 53332555767885)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 116560312827956) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 7896026202252887867526) (lf 3391845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 6375989323) (lf 1925227)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 1076488969238724782))) (node (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 15301640209) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 10403111059) (lf 3309887) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (lf 936859236700815496) (lf 1925349)) (node (node (lf 119309428007049) (lf 3309935) (lf 119309428007049) (lf 119309428007049)) (node (lf 104465954168982) (lf 139653010145376) (lf 104465954168982) (lf 104465954168982)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 123709622509769) (lf 208915598770236))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 828759099802157192) (lf 100065759117336) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 12483166266) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 16643981424) (lf 12416639157) (lf 12416639157)) (lf 5839167571) (lf 130307900350637)) (node (node (lf 11208532131) (lf 12214255623) (lf 11208532131) (lf 11208532131)) (lf 16980091061) (lf 8265118743802991411352) (lf 17114718431)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 917511) (lf 125905692598437) (lf 125905692598437)) (lf 17114325175) (lf 122060556427418)) (node (node (lf 1433745) (lf 3457325) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3440987) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286613) (lf 128657088397396) (lf 33538930286613) (lf 33538930286613)) (lf 14832771277) (lf 8121098341)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 120960776315076) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564849) (lf 68725987057693)) (node (node (lf 1712273) (lf 3178809) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 125356405981236) (lf 12684992677) (lf 12684992677)) (lf 4899528773) (lf 53332689952801)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638441930775) (lf 126458467762266) (lf 34638441930775) (lf 34638441930775)) (lf 7449862223) (lf 1630363545496281162)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 122610110881991) (lf 62129856946257))) (node (node (node (lf 7379382255801213173892) (lf 3211543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751782949) (lf 15704342545) (lf 2751782949) (lf 2751782949)) (lf 1614019) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 12214730806) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 1892547)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 62128917192783) (lf 68726792478821)) (node (node (lf 53328528777241) (lf 16644087928) (lf 53328528777241) (lf 53328528777241)) (lf 11658900734477227884572) (lf 119311441666201) (lf 16980484317))) (node (node (node (lf 1679493) (lf 3457315) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 117657945423896) (lf 58827831877675) (lf 58827831877675)) (lf 125907571876035) (lf 69825498701855)) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 116561655005256) (lf 11879702697) (lf 11879702697)) (lf 1679437) (lf 1612349146650951718)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639145) (lf 139654620758136) (lf 12416639145) (lf 12416639145)) (lf 6107619411) (lf 139104127590573)) (node (node (lf 1368227) (lf 13422362631) (lf 1368227) (lf 1368227)) (lf 139100905971869) (lf 1794139) (lf 17114833145)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 53332555817045)) (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 128654135607336) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 140202699612319)) (node (node (lf 118208171548823) (lf 3342685) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 8120999977)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 120960574849172) (lf 140203773485287))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 14227767313) (lf 127004935774371) (lf 127004935774371)) (lf 1548449) (lf 105181121531399715726917660)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 10330428900450345598996) (lf 3359083) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437260579666835947558) (lf 138553095848026) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122060287959190) (lf 679987))) (node (node (node (lf 630801) (lf 3408153) (lf 630801) (lf 630801)) (node (lf 97318121824393) (lf 16643981329) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 50033081278531) (lf 1053968771944300706)) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772715033) (lf 15435956326) (lf 31339772715033) (lf 31339772715033)) (lf 101553310987325458780586000) (lf 68727060930637)) (node (node (lf 10805813401) (lf 17046741118) (lf 10805813401) (lf 10805813401)) (lf 16980091067) (lf 123709622493337) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 126454038577176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 69825364451407)) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 131407143297191)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 6107586579) (lf 1135037413930401964)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 51133398278171) (lf 2089185))))) (node (node (node (node (node (lf 155655) (lf 139654890193120) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732412989545260630046) (lf 12765561280206010400794)) (node (node (lf 385031) (lf 3408169) (lf 385031) (lf 385031)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 43435608825923) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 6913040425)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 1531274456545771540) (lf 62129856929871))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 68725718605909)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023044291) (lf 9371954918371161194654)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524836) (lf 128657222615126) (lf 103366442524836) (lf 103366442524836)) (lf 6376005711) (lf 8120770601)) (node (node (lf 1302559) (lf 12214255621) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 47834326425623) (lf 140203773452463))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 5570256915) (lf 3309885) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (lf 119311039013001) (lf 15101305049)) (node (node (lf 119307280507029) (lf 3309933) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 15033303136) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 15772246187)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 119311441764553) (lf 16711876792))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (node (lf 792726454291169416) (lf 17046839422) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042054213) (lf 53332690034767)) (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688749) (lf 125356808634426) (lf 62125695688749) (lf 62125695688749)) (lf 120410416455883) (lf 15906676901)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 136355146301546) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 110016824881924623227781164)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 123709622395033) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 17114325179) (lf 122610245001371)) (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834057990211) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3490135) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579221) (lf 123159530176596) (lf 31339638579221) (lf 31339638579221)) (lf 14832738507) (lf 8121016393)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 16711622825) (lf 121510599237781) (lf 69826572574767))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 12080783412) (lf 56628540137507) (lf 56628540137507)) (lf 1564861) (lf 68725987057749)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 117659824472116) (lf 15906218155) (lf 15906218155)) (lf 8486466154191170060422) (lf 1843297)) (node (node (lf 7896026205551489900678) (lf 3424613) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 139652339056726) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 61030211084363)) (node (node (lf 6375612447) (lf 13422362629) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 1144045712696787118))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 15302008932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 972888033719779464) (lf 1876163)) (node (node (lf 6789122479188201341064) (lf 3375473) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167352037526) (lf 126459138850916) (lf 101167352037526) (lf 101167352037526)) (lf 1712209) (lf 68727060930667)) (node (node (lf 8191210140627843104918) (lf 917509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 136904298930391) (lf 208915598639164))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 69825498701911)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124826914660876304) (lf 136351925076026) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129207314800843) (lf 1892455)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107974313) (lf 16912449648) (lf 101717107974313) (lf 101717107974313)) (lf 6107603027) (lf 139104127639757)) (node (node (lf 11476967587) (lf 12214919222) (lf 11476967587) (lf 11476967587)) (lf 16980091053) (lf 9150593986187843240088) (lf 17114718399)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 1106032) (lf 125906229469349) (lf 125906229469349)) (lf 17114325167) (lf 120960977551514)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 100615582834835) (lf 3490139) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 14227996756) (lf 31339638464533) (lf 31339638464533)) (lf 15906513101) (lf 7584129097)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 990910679573102740) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 12483436602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1564833) (lf 68725718556749)) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 126455917625396) (lf 15906218149) (lf 15906218149)) (lf 5436416071) (lf 1585320401457348688)) (node (node (lf 31338296188951) (lf 3457383) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772698647) (lf 128657491050586) (lf 31339772698647) (lf 31339772698647)) (lf 100949364644900102929465414) (lf 1630363545496281130)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 122610110881943) (lf 7584211025))) (node (node (node (lf 7379454313395251101828) (lf 3227927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825541157) (lf 15704662122) (lf 3825541157) (lf 3825541157)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (lf 50032947060803) (lf 1892515)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 10625473221738958618640) (lf 16912449541) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685107381) (lf 136903762043033) (lf 16980484285))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 119856968712216) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 52232909938767)) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 117661166649416) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 16040911047)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 139654889193596) (lf 12416639129) (lf 12416639129)) (lf 5839151171) (lf 1135037413930598604)) (node (node (lf 1400995) (lf 13422878792) (lf 1400995) (lf 1400995)) (lf 1564735) (lf 52233044189259) (lf 2089213)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 53332555817037)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 11275206696) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363446580124630417428) (lf 119861129461846) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 6778593321)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 990910679573102740) (lf 131407411994799))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 14228267092) (lf 100617059377319) (lf 100617059377319)) (lf 1450145) (lf 123709890978005)) (node (node (lf 5570207763) (lf 3506491) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 138550545711156) (lf 3288719403) (lf 3288719403)) (lf 119310502125765) (lf 1585320401323032608)) (node (node (lf 10330428896601853558792) (lf 3391851) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579666835947542) (lf 139652607492186) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040730831) (lf 15906726091)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 118761685827734) (lf 24830951474))) (node (node (node (lf 237573) (lf 3424537) (lf 237573) (lf 237573)) (node (lf 97318121808009) (lf 16644186232) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 1876069)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 136354877866086) (lf 66524279136297) (lf 66524279136297)) (lf 101553901283135817486237712) (lf 68727060930605)) (node (node (lf 15100813465) (lf 1187975) (lf 15100813465) (lf 15100813465)) (lf 103916399665325) (lf 136903762026697) (lf 69826438225983))) (node (node (node (lf 253969) (lf 3211559) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 130857387475110)) (node (node (lf 2214830107) (lf 3359103) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 1744981) (lf 1135037413527748780)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 50033349713947) (lf 16980582625))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 12819325111) (lf 12765570287405265141786)) (node (node (lf 647175) (lf 3457321) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 98967321215016) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 123710025195727)) (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840803) (lf 139651399532616) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 8121098343)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 1531270608053633044) (lf 62129856929839))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 11274616849) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 9371954918371161129118)) (node (node (lf 6715326495144419672198) (lf 3490145) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103366442524820) (lf 14362214486) (lf 103366442524820) (lf 103366442524820)) (lf 7449747535) (lf 13282196221107966115880)) (node (node (lf 2214846491) (lf 12214902838) (lf 2214846491) (lf 2214846491)) (lf 32439015923739) (lf 1540282755446358086) (lf 1144045712696983758))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 15033171985) (lf 127005875298467) (lf 127005875298467)) (lf 5570601027) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3162431) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 117659958689846) (lf 7449468971) (lf 7449468971)) (lf 972891882211819716) (lf 8302034753247350751392)) (node (node (lf 119307280507017) (lf 3342701) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 136903762043093) (lf 2072701))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828755251310133384) (lf 92369177608216) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 99516339626131) (lf 3539273) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 15369543845)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279021593) (lf 138554169589866) (lf 66524279021593) (lf 66524279021593)) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 12685058221) (lf 136904298930329) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 12819292335) (lf 122060556427466)) (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 116559507521576) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 140202833862871)) (node (node (lf 84023517438318590189256710) (lf 3359067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834773) (lf 125358553464916) (lf 33538661834773) (lf 33538661834773)) (lf 15906480331) (lf 8121016361)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 16711622809) (lf 119311307415701) (lf 69826438324327))) (node (node (node (lf 1122437) (lf 3326217) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 12214255633) (lf 56628540203047) (lf 56628540203047)) (lf 12819308721) (lf 53332555767837)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 119858847760436) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 53332690051153)) (node (node (lf 7896026205551422750854) (lf 3457381) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 2080595991) (lf 13422862408) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 1540282755446259734) (lf 1144045712428351662))) (node (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (lf 972891882211819656) (lf 1876131)) (node (node (lf 7969822190145161576596) (lf 3408241) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412361) (lf 62129722712141)) (node (node (lf 1318945) (lf 1089648) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 123709622509721) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3277089) (lf 1286277) (lf 1286277)) (node (lf 25841543503907) (lf 109961363914776) (lf 25841543503907) (lf 25841543503907)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (lf 129207314768067) (lf 7449927751)) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107974297) (lf 17046683760) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 139104127639725)) (node (node (lf 1351843) (lf 12482723847) (lf 1351843) (lf 1351843)) (lf 16980091037) (lf 9150593986187843141784) (lf 17114587327)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 17114325151) (lf 122060489179290)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 118207768879251) (lf 3178845) (lf 118207768879251) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 136353669906516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738501) (lf 7584129065)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 120960776315028) (lf 69826438291503))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 13422362641) (lf 96218610196643) (lf 96218610196643)) (lf 1548473) (lf 68725718556701)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 128654940913716) (lf 15906349229) (lf 15906349229)) (lf 5436416069) (lf 1585320401457348640)) (node (node (lf 31338296188949) (lf 3178857) (lf 31338296188949) (lf 31338296188949)) (node (lf 34638307680279) (lf 14630649946) (lf 34638307680279) (lf 34638307680279)) (lf 14027448523) (lf 1630362445917274154)) (node (node (lf 6375596055) (lf 14362386518) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 122609976533143) (lf 7584210993))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 917521) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630403) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 138550679928886) (lf 12819226795) (lf 12819226795)) (lf 58829040083011) (lf 1925315)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 139653278580836) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 10625756950164884652048) (lf 16912523388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12685107373) (lf 123709622493385) (lf 16980353213))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 123155503644696) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 69825364451415)) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 797232803100295312) (lf 119860189937736) (lf 797232803100295312) (lf 797232803100295312)) (lf 5167996997) (lf 16040911015)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622839) (lf 5839151123) (lf 1135037413930598572)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 52233044189211) (lf 17114800353)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 68725987057755)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 140202699579551)) (node (node (lf 100615985488019) (lf 3342687) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464594523139899412) (lf 123159664394326) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 8121098313)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 33539064422427) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 855787295642878112) (lf 123709890977997)) (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (lf 110514274869385) (lf 15101321437)) (node (node (lf 10330428900450345598984) (lf 3441003) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11437233557518980268054) (lf 125359358771296) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13893198023) (lf 15906726059)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 999917878962077846) (lf 2039929))) (node (node (node (lf 368645) (lf 3490073) (lf 368645) (lf 368645)) (node (lf 101716168319113) (lf 16912449553) (lf 101716168319113) (lf 101716168319113)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 83417800140907063963435012) (lf 3375433) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 138553901154406) (lf 66524279136281) (lf 66524279136281)) (lf 114912858317001) (lf 68726792429645)) (node (node (lf 8264866511433774596240) (lf 10200743943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 119311307448473) (lf 210015244632158))) (node (node (node (lf 385041) (lf 3227943) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 10201464856) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 3424597) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 7584145509)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 12416622761) (lf 51132995625029) (lf 1957999)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 12765570287955625001034) (lf 2072825))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc19b89d1005600a460b89d107ea055c3db8bab13b20fec61f4bab87ea073c0ab8bab13722fa41cc8c3f972e26a25d5c993131a1a5430986170b8207343f884550a1a14fc5d584f0987b258461ac97312e12fa63fa87c113aa258430f887d903a25c43e647b780ba264400089bd03ae21ac404886302c20fec3fd89d8800726d443e89d1000604d40d780fd00ba00044c58be9134a0444428885310aa2024406881110d62254432884102c21edc0b148a58b8e1f12442c37b186d1ede02f805d132200ac0148027114a267461a89c503ae1fe44ec8667187a268417d831d11362274413881d12fa22143f482570f6e0b041754c3d8ff227644c9898d132200ac013898b17c230bc12484110146147c253808f0b7a171c4d88be511f623f4413881d12fa22143f482c104ad30d64ce805f132200ac01480270dda1fe44ec8c35137a199c61e89a105f60c7444d889d104e20744be88850fd2095c3c4879705d530f61bb898d17c230bc16d824d03d630ee2168324986b00ac01485cd186a30e61b887c4914b0dec45289c5186f09041a648a580ba2644015802913161fe44ec81d70cce30dc4d082fb063a226c413897d0fd21e544524c37932626344c8898b17c230bc11e84110146147c04787970fd225f441388fb17ca26c45eb85c70a8a16f25f2c02d00522f9261ac9a1186a0bec18e4c359136209c4be87e10f1227325f4cc35134230dc4ce83830f8a17445f44c37986a2684016802917fe1fe42e685c713b226f44d887ff139a2754316858911f623fc413881f12fa25d43f087b10f9130d6015802905f20c7419d8c23973e226a60cc40d172d21f64da8003026a06bc07e805d0002262c43e89a50222214c406886502c2306461189c49867199c3f14c318cc216ea611cc2317cd30be1b5834a9847090460489a105f6308a614c5c30d1e16ea611c02b005209046114c218e1e267243ec87d17cf2f9c4ce4bed9322262c3e0895f104e25f43f187e10a66229243ec02d005221f43dd82f9060226844d48bed138a0dfc1ea8c21131a00941928327042a082407589c10046129438c8be313592fb61bf83d517bf1c045f889c090fb0cec11acc29114d000e09a81af01fa08d45ef810717da26944ce822300ba000c000898b07ea0b24118887d101a21940b083a307320d3c1bd89d1005630244d08c2d98260c625f6c0fd046a2f7c08389a5133a088c5f689d1184b0dec1a64bed81fa06bc09a823517be041c4d2899d184a088c02e89910002262c604835113420bec4d4816117da1074432851f13b2203441f87c1011e257c1658c1a984b04d411a8bdf020e3092615cc0b0fc130a64138c2792be1f02612c9a5133a088c07e802b0052308e6048c16983b18f430948a58f2e023a412c82511492f7e4da8235133a03f460e89d1184627145ef89ad0d92270438a89cc98470e343e285d1139a1c244d64c219362161c60fcc1111f9307660c89c50d92270438989cc9837209c4be87e098331c1c4e64c179342305618e8c13913a304640e8c0f92c21f02606c3ed00f5302e5fc87c098130db41a64c079046240a497c587120324bc4a98900980b0c74601c9031252228a600c97311f92ffe1c387c497fb0dfc5fdc21504c52fe64af8bf792fe25f25f8c21506492fae34a85c090ff187c3e6423581fa08d408389a517ce2744111837706990c5e4ae887e846b08d41118135035e03f402e89910002262c4da8be713a22fac4d2811117c2214c42a89a1101a2044432884102c20bec5ee889b104e22dc5f8808f05920c5c1d44bf1934a088c5f38bf113a12fae5f389d101fa08a45f589c497cf1c3c5f389c497eb0ea45f9c827116d2fb65f6835097e3147c4c9898d06ee0d3c208840f01452fb64c9898d083610640514bdd85f622060158029063920564d683a789422f8a1cfc47b09a10c5e1e387ff13a908d611a870b139908d60d782c317ba0e7c1d38223026a03f402e802b0052000c000898b138a2fb44d2823510fa2204406881510ca215c0b181110ae62f9c4e88be113420c5c44d8955904e25543de4bef921625944c14bed938a03f408389b517ce27445f5cbdf17d326b439189cc97cf1c6c36489c091b7257446d4be58ada161a5f1c5c50b792f065e0889c97c30dc41a64bdf894217442de4bdd80be0174001800102c209e4434888f9292223a5edc2fb078e0c625ecc3e700f52f5e2e385ba97ab0af413c4bd3888a13dc270846b17a323a44b588d0979f1e942a380a2979b1d2c39a4bcb8ea61cca5e4c96f127725fc49d4bc78a860b7c0514bc58daa008a5e1c50f055a01ea5e0c97312c12efe0858109172124d64a98934977b033c2c24bbb82ea184a5dcc10706792ede2328582976b2ebc4834bb38a92183a5d8c81d113a0c6a5d7c82711f52eb6325807a97571e843cf80a2975320fc5d3c067174b20344194807900e003a5d1c00f00ce201c4b588309743257c5cfc97f114d2e763b7876d00f52e6e2768b998d32183a5cbc3d507712e561fd87e0972712842dc4b91845a08bc5c7c00f011e202c4b6883e971b20fc0474b8b8f922e2640f8974970f0de40a94b85823a16f25c1c0f10b312e0655a870715712dfe588870716292de65bc8b7d96a62dee5ae86ff16d52de65bc8b4d0e0e2d425bcc7010e262d6a5bbc0310192064c0bb809100f5) (q (ReplayFast.packedGroup 6 0x200c3ff87f9191a26f44ea89d9139a26a433682fb078e30fc18f89b1113a177440e89ad124632162ac86ba916f240c62483f510061ffc3fc89bd13aa27644e6866d110a25f441389210d761adc2ac862d135a17744d8400391be041c00180fd116e317e40189bc916f269464287c30ffe1fe464689d513b226a445b89a1185e0fd462f8884990b31ec4d248b780560bec1e38bdb1136209c45b83ab18f30fd41a548df936a237c09a89030b9a171c2e889bd136226b401680290ffe27544e6862d0ab232142c44c0991fa25cc491490386a61f12471c89f0756207c45d48e1889e12aa46fc9b501fa00b4014802711be17342e385d1137a26c44d687ff13aa23844e648df981226d407e802d0052200c3ff89bd13aa237c4d8862d0b12240c41188a30f8a00ac0148377070626944d083370639237e4e687f913b2200c4de898d005a009c5eb85bd0cc2120c2a28c79135a156425d88df11c6209c40f897d124a1ad430c8593089e12ac3ef8783192b1b444e44c798b7a128463c89c498ab1e543ef4c09936a03f40168029004e200c3ff87f9137a27544ec89cd1812171c2e889b1135a238631685590b1223f440e88e1124612ec35a84830cc21702604c02d0052009c60489ad0ab231544d8862d0b1223f440e88e1124612ec35a84830cc216fa62ac559005a009c5eb85bd0cc2120c25d8c5511bd3026016802b005230244d8862d0b12240c41188a30f8a0ddc1c189a51342324e17c831c98132f5c5f18661094227143c487e31306207c4998c7b18122692648c175077d31e63858c7898f70ddc3e24c0997c6120c63d86f2901b0c8419acb890f99000e00180fd066a041c4d28c09101a2742622c413185d2f7e216824117be2712604c335020e269407e8c0907ea31125c4cb89113d302660487f913b130fe3168c3f189d323e5c488fe9813000c19a8c0906a6200c3ff89bd13aa273433687e312fa209c49086bb0d6e156431689ad18c626c2604c029004e050442c882712fa3022646c407069531d620e83b89813200c3fc89bd13b2221633687e28fcb12ec4d643358fca0cd400180fd101b2034432c35306ce0d944ce89a11812090461789c5085a2f7a406c029004e31d23f2c05d035e00044c58335065e0444429880d10ca058c0b0800301fa27443f283f5073231244d0885b06c2267444289c510061ffc3fc89bd13aa27644e686670c3e1e2435b8c8b8fbe32265fb892090b700ac014802702820c84408cc6710b51f964e8805d035e00044c58335065e0444429880d10ca058c42a88111082000c3f24c8785b6028a642c8ff0d7a320e40f89248fcb26444c588030ffe1fe44de89d513b22734333861f0d6e2484413897d0fca32063c5878d011d30fe48187cd104625e25d7cbaf12f90cd64da8003035e269419a8333187d31fe33886bb18fb149c3ef4c3f8052009c61f8c7513a1319e4b9889c987f01744c88029004e00044c588030ff226f44ec840107f60584432880d107e023c3388c3f12fa209c42c814092571a142dd439592e624aa19ac003035e00a40138c67066a050442c885f104e208c4be896918fa26f463f89d90ff20e5263fc05d132200044c587e30fc219c433382cb18c931f6401839498f72f8c25089c5045231e64ce8c77871a1f12633c00301fa00a40138c6713b21fe44e8835f18eb1f040a08c7392d231c6494885e98cf00b40148c6706b60d5c1af899d1342274440187ff137a27544e68c71136218b42c488fb11fa23fc413881d103e25f449189750fc21af43d987c898e3171c5ff4c67805a00a4013814110b2216c42f8827103a208c453897d11fa25a46334c6f8f1e1bca636c4770b2531ae40f896290c725ac4314c698fc614cc3f04c678fc60cec3e086610f7627442c38bd7136131960478163107e316e4b68864872b1f044e84003835e03f409a8003020e0e5262bc3db07710e564d28c57137a0e541fa841313b219b462d89d10ffe27543f18c5f92fa209c44d88fb06ee101c4d4842d139a00ac5ed8c4f134226c45f0832518be267439189ad18c717743e24c5f848208544e286ff1381316e3368c5a872b26941ca8c4513a10e564d289bd072a055c62f89a918c30d2c21b83b898bf27543e08961103a22740158bdb185e26821cac05d132200ac014800113161fd43e089d9139a257c4b0866d104e20744be889d0fc61f7c166878b011e20fc617880d1342219418e8321072a058262bc05d1322000435681d710d6202441e886302c2315c0b14c5b8f822fe43f14c5798ae200c4e84c5798b6315a62ec5a70a621f7a62dc99113161fec3e089d9139a257c33b83fd104e023c4be8c598f161f7a62bc7fb0f8227644af867718ab209c4be87e298a7095c4ce4c5187c20ee2627c02d0052312a626c47d00f5312e2b5858698930dc41a54c479042221a621c69309da185a1d1c77300f5000e00183f501fa0e8c62189a5188b0ddc1a54c4387ea04d40d7815700ba264401580290002262c19b87f913b20fec20089a902c22e5c431886513422024406831d10d620fc44d81d7011e209c338897d187d31063168588987f1f7c3c589cc982f209c4be87de8f6f21944b688528747000c1fa89b5026a06bc07e805d005600a4000898b13a21edc4d28111185e214c4d0880d10ca05841d18c1497570dcc1a547b781fa) (ReplayFast.packedGroup 6 0xc7267fc5590d6933f619d8cfb930633e64b288aa926725944994cf7823a054a67acced00da01a432f86850cb922be4868929115d33ce00e801f0db533c6484897312ad33be2b5848b08ca169c5da8582978b27744cb86d3178933b604a809100da01a435f86a90fea197a641cc8312c520864108cbc99d720544af4ce9819e036c1938a2c99cf041c2d54ce5899e28e2671c8fb020e209c48385aa901315ac2c146df8dbe2022611cc2306791b7e52a8a590e961fcc36f8a6099bb0dec64d480999ba178c52485dd147a2954532866d10122964670c7830fbd20262b580b3015a25f44c18827103e23ec485880899b7120c2654cd387ea1f8a497cca714b924060678cd319b629846538a5d0dbf1b7c4978a49120218b46704901920229043e48975103e23fc65e8ce1947a337e2ee8cdd94721c5452c4cbd8ad61612480c92f1492171c65e8a3d0dc218b44808588925f17344978a4099b729643ff871314b933663ff8a5c99af13c430b4cd399a6295266acc130641334e3a58a5899a31e0c65dc66d0fbd32d62b5862d0fa21612497c5e30bb228e451e856b08ca24bc37047d1991e1f4236fc6df14ba32d41c68383145208045164cb583ee32d4514871714b132d605880ad04d51b7e36f881d12c207dc05880ad0e3632d451446df997628a436f871b14b9333e2ba8806999b18b43e44ccb8e921f62664c7530f9523f62b7857117451b7e65d8a29040228b447e81f70dbe1f0c6648a410ba2332a664ccc9147a1774665c71d147133262b58587019e0ca2663c3010f7932ee0fb80b1015a32ec52e87c304d532f62e885c71472119451e4cbb997a29440fb80b1015a0994111824104d60d4c51887c112be209c4538cbb0dba01b44cb838b144a041c52087191472171466384530901202e4b6880a998f02cc05684a1099532ee1a98cba97532ea40474cc5890616b265dc33f05f232ea661c107067d32f647e8cbc99831ce439a84fb09c132fe06b831a997b07dc05880ad0e021c0c36f826b14ba28e41c385dd0ba217a45168a3d14822894625c0db189532ee1bf8a2c906320c40334cb98f9a30f661e87c0996f2e2c4b14cb584d60d4c3e04cb38ad632c606d8584995f0d943e04cad8fc20fd41db48098b4e161c241845b0995201e40488069957122c2d34ca98d8a197a652cca512d1329e3898a58994b301c2c2494b81b60c6a3ccc08f0f32211448e894a994709cc13b86010bfe056c0af84df09b22e8a474c96b11d13286228850b09010d160f583450651327e3e6896f104e25f45ca4c9d86e6326e1208268981b0fbc6064c9986e60d2264bcb530e2a2de42508b02992b1c8c3858b0309422d72640cc7d15f2173457a4c7d8ba2178c58f4c5f8a2e120260acc1518be2a3438b8afa98bf1c8c38a8a96982b30545a84c53935e1c4438e8c41938e1b244e14c3f86c201240a04c21965a171c58d4c1596021c7454e4c1198222bf438e8a9898231c0c3828a8c975b19345d64bed871607740a94be987d60c9a5f3c23704cd2f8e4aa88fa97bf198c35b499387f622124c8c2230699239641389070b4d23263e4889d97ee25ba02ec9d11192317c44e800113321ffc3fc805c919327440008999136a17543e2889d80020e3c4cc4887891619b4442886597de169a411c965121520865da85a6902b25fc483405d93aa27644e6866d00ba1f123f7cbaf0fbd01762f085e9136226b4627862d0ab223fc64186b4800717543e2400181fa000c4e88001020e2694432805c8fcb023c20288431292232202ec001020e269400189d1020a03f402e89d908261f941a5405d8052009c3e0896112d22074411889d10be050402e89a117ba26a464687e586e62f9a02ec7c112ce2084443895f104e25f402e89910056009c4c58c2f06d60fd41a687e30fc22214111867f03ae21ac404883d0fde023c4e282c10482314a000c0fd000627444da80010fca26941b28c11005a00ac014889d11fa2f7418e89a90f7632342c38373136220544ce47e5800627441b286b3805600a417c8c148003000c4e887e5134a03f44d08c2f06d60d34000836717be2672000c00313a21f944d280fd134226d4617841313b20fd402e89910052009c000898b0f82257c4b0896712d2209c40e8821104625f447e88e510be1f8c0a081b70d6604440eb885190a225ac43548158e1e1c9440a498d8a4a31f23f7cbed07ea0d2c1b68c208fcb000c4e889b501fa1f944ea87f5100227644de89cd06be1fbc3e04815902a27123f7c029004e257c4b0896712d2209c40e8821104625f447e88e510be050435987df0f121e0c64a89c48fcb000c4e8835f134203f44c9898d0052009c3e0896112d2207441188fd10be05040e787e513b21fec4de89cd11be26c438f89ad0b8a2f8c24e85bb09421fbc34a869f138a26e4051870f17d226741e0837f123f0bcc21f48df805a00a462048b787aa0c923f2c0270052000c4e8835f0f8225a4411885f0282259c41088e512be209c4be810301fa01744c8802d131622dc4de81d710d62734404883d11be1f843ef8401011e30c429785250b961f9246fc9911316320245bc7db00061f1c35688048d6700b401480270cc21acc3588589136216ec2e085c509061f92423c91f1037023c40d88468007237c08389a501fa000c09a8353005600a448188b71342))) (q (ReplayFast.packedGroup 6 0xa241db4d75877235ac21f4d73893216f26b8c6950fe135ae0dd819103bd359e30c8d269acb35c458483730692090458889f9191a359c58b87f9163608e44d987ff1ad6359458a8b19004626043c486ff019625cc587893d0d962c4c3a6873504da0efa6b5cb150dfe35aa6b8c3730692359c58b82411adf2c446818d6d95e61c2458a4d6b8d9a2c3a6b4c5731615359e1b9834904822dfa5f8c3d517e11dde047883d10511dd63ba80790eed23664b588d89acb200c3fc8b15161a2c6c65d88850f120fd45888d6384820d226b0c30107f60eaa6afc24706a1357603b80750ef1356e3e08ceb0b5d350e4ba89250c66350c3e64d5988061a043f146578cae195403d425f84be13426abc66b0d76148c2d34d55886e10b41a44d5386520c940ce80f69aa3104408c834a92af255c3de4c878086321a6a7c031006a16625dbc56d176d3536408831a9a970bec17c8ac09a93171c2cb4cf19432028a663ccc719e2339a41ec96b107934fe22884f09a232ce42ee8af699d31ef467885a699cb00c401a859a99bf10343f84ca9811e0434421894910ad329e17d8318971710741a840698ffe01a2532c2f9177101a60348a5892fb232465d49018ea61f22034cd110b3e01a46a5890114a21c246538a38920301a45288d4b0bba1c2451c40698da201a240ec759103923fe4b288fe903b1194320c583073f2e2c47f406994aa20743208d11073e18640348a3d0c7a1fe45248a6114b21d34532866d11923382034ca55103a190403680690afa3522320cd11073e02cc05686190c82191c5248a3d0ad61fcc5328a590f0619b43ef898312fa25944bf890b1242169c67f848319c92076688839f103a34fc3648a4d120232a436f839f0c8e28f405780ad0fae1f0c0a68ce9144932a6036806919521b2466f8a4c925b25944964d3f812a01b45e286d11a7921764b2885c9a2334fc52e87ff1a21352e034806d1a93200c32f4d119a7e29744018d109a8f1eec2c24d11948234fc52e806900da197c2e38d109a8b17145c94d43830e1ada6a0c0eb064d34fe66c8a589a7b007c0658cd69a771efc4024d398da234de3658b789a6b1d141df4cd98e0e1c4c66c4d31842a0982690c7590f9124be23285888cbb0e2c21f439f873e293432e892e994f02cc05689dd012a133c2688471095d19763ff806900da196c32e839f194e2932362c7c91a6225d21cfc06900da348432d839f0cbb200c52e439f8d8a348403680690cba0e7c52c4d3192ca242c2d3439f8e3e0e7c51c4d219002348451c86c500d201b41cf86589a431ffc6988a5c873f02cc056839e92a3254c4a84927891633fc68985a68d8b1b144934cdb8f12122c43287de908321040474927948a01a403686590cb6249c2f08a5d0bbe34d2493ca490c32336c52e85dd0b8e28e452087f314ca198c2b98a590ab21ad4492892712ca24a448589870b4e33842458d2099b7336c3fa8a6499b7162c30c8cdb0b8a34d66988a3899b7292433387bf148217bc2b98cdb12ca24944c18d3499b702cc056890b19b6169a69ac6670d6a1f7c3da8a589a67023c421894910de0752698c71f14b134be3f18cfb067934b649286bc9a5724a44934cd999b22942693c74d0f91349600f817519ad342e5e4873499b31b245264a358ae6339a19ac3350631209e4b787cc903f344c35b481d9a1620743fc8a5c903b29644138a61103a289451a8963103e25d430c8d2a946b02c405687c106be0d9c692481d903a296466c80af015a03c41c081550bbe28d240ec619104e29845168d2712c220744b88a591a571f24389874d149a1b2c52a4d29878e1f32693ca59016202b43e0835906c634965188a290e0e32745284d2381fa033268dc3c10f99344e40a8920904f209c66c80950122191c32886a29a17209c66c809501221aa431e86aa946b1c7c51c48279a16344c66c86610c32025404886bf0d4e182451a8a5d0b8e209a4a6c97d12fe2532413ca6514c229643e28383086210dc5168d2312fa209c4b78d1b0f99348e3ef8ce10f12348652a86d114a134463e2838d14b228a4385872314a2341c51c4a359a16025404886bf0d4e18246888a3114ca33643308d211a4610c421b87c112be209c4be87e307f628d2691ccd91a2228c46908d0b1a26298453286610c321f0405880af12be2584413881d12fa25c43f187cd07ea0f0421f4d21815e02b41a9835906be28b451285c901e20552688cd1114b1347e44e87cc9a3b22743ef4d1b878e28d61dc8a349a23346c52e8cd90e3e28e4688870714a1346e66c8d198b8e31ea68bc6b70f9a345661a89229a27336404a80910c8e19443534d11874e048c5e24d0b8d1e01a403686950fea196a684c1570c0133b6075832a99b301b40348ced19b21a3c34a865899b3336452c4cf58e860efa66cc6bf19da29245328cf50cc2186466c8a311a1228e46858a5d1a221c1c3648a509a2329946768cf50d7e292430c8cd9146219846848a391a1629743898a4c9a1f1e243ef4d0b8ba2341c6858a509a1b1bfc5264d0b8f8a0dec3858a289a1333fc490882712fa34246708a549a131b2c38a8a4c99b329943308cd914a21ffc52e871f14721284684895f104e25f43ef87830da22952684c0b3015a1f041af84cf0ba62892683c0b3015a341625085d1099d340e2e887c499b31c1c66c4d0181b6) (q (ReplayFast.packedGroup 6 0x12a026c0a50099012e01b804a809b00dc026401b8036028a00cc0190145005e00b80a280472854011496d93fa008a4b5c9f9004525964f6802292bb2874011495b940a008a4acca190045255e510802292a72844011494993ea008a49cc9e9004524a64f08022923b283401149159412008a488c9e50045243e4f88022921b280401148cd93ba008a04cc0990045025e04b8022808b011401140438086008a01fc03f0045026e04d8022808301040114067919a019a007c8cd001d21c64668870905f2334417408f923a023a40bc91d102d20de4a488369033252440c48139292204a407c95d101d23c64ae893890f3257443c485592ba2152426c95d109920b64ae882c91d725b4475488b92da222a43bc96d10ed212e4b6884a918f25ac463488992d6222241dc9651075233e4b98956917f25cc48848b992e622e2449c97f121d21ce46788be90c3233c430484592522452421c929121914d64a98534854b254c15241e992a607a23dec95b0f7920ee4ac87bc8a6b23c429a42a591260a920f4c87303d1023e422808e906f210c04740679076019a41ac83500cd206641b8066801f20640074817902e003a409c813001d203e407800e9aa31c1c52c89cf0e1e2a7410a870d160211ec3668a150d9e008c075859b0656068437582b70a3601ea1a0c35f06812efe01c8bbe972300ec5c84d3f8f822d1a630c41d18c1217e1c8885e992b0dd46a84bcf8e423252359c3590d650bae0228bce821f00e408740a981520baa176c0a905d9075605381d483af029c0eb40e180520382174c0a905d108160158204822300e4088410d80720432119c03b046508c601d8230892700f42494495807a1252235c02d08d52f4e0168bd288d300b4234446d805a11b22adc0ab0ab5012e013804a8abb02ac2ae404d804e013206fc02901bd317e1548d9a97e30e0c45b4bd586fe2fc2470c04511c115a601a8c5e895f011425744a9808a12a2256c045095912ae02284aa80ab00fc02a4567816615a217bc0b30acd03d601880f481ef00c407b40f9806203e214ac0b105ed014601f805080a700fc02941df852a2f52057c0af03bd049e020812682530104094412d808204b2095c0410255092e021824a825f010409740fb806203ea110c0330441093e021824e849b010c1264481806a120223fc03508fd087e019821e843700cc10d421d8066087210cc033043133160578d6a994300c46ce49078a1634fa453c03519410d0608387c112be25fc453890706820cf411187bb198a1bf25e3c20904220a325d9c04f02a5258e4b189651306221249ec94d0fc11dde49e86c90eed25c619d8cfb0fc11dde58a8777162e22ae3898b0e8eef24f43648803161a1ddc2068b1b162a10c43ff8b19080e2b1449e89f9147a102420580a3161e1d64455890b8e2a2bca455c3f51a062c243368885130626044b289731156242c4b887c90c32187c58587c5093e0fd44fc8a3d0bd229c40838ce70f760d0c11186fd178e2eca49ec93d16221ddc2188407158a103458d83f5162a1e243f0898312ca22ac37f8b0f17e21f145558ddd0e122bca6eec2f91a0617a45848a7106ae2ee26edcc890d7525064a989409bb309642654dd788021f826eac04f02a93746109826a9b83302c65d48b192be2fdc67047779b821ddc21c82f505e622c26e0c77708722c5417a82f316221bfc6ca8b0e9b6f37045794d658d922c4244fc965113d1dde6b287771b472c5c6c8cdd1162935d633b8b0a9acb1ddc49ecb7f162d20fe4b9893c8eef2c543bb8af30e121c5441f47778ffe2c641c68803147a1ddc6c38d7507820f545558d911a062c223bbc7f916362c543ff8b19071a200c5868db71a062c2465d898112e625c43bb83c10f961d346d14777871a2fc45558d0316123594562843f039e1dda6dbcdb7162937063868719107f373c58848339b8a1e44047883f12da20cc6e087570eaa019a6e9c6d1162136263e08d8912c136de6e98db71635374e3fc8b1716fe37463898dcf8d922c3a6e6c1c50771372e068813a9b930a0c1db483d907a023a6e3c2ad051937163198dc3879e1f326e0c7cb0f920f3c1e6863100cd36fe16682cb067536f62018dbb8ce61f8a06bc0d7079e0c6a6dcc18d063536de3c487831b422c4241cc067123a20e26dac6770ae6169a6d9c19f0d8d36c63a687ca9b5f187c5854dad85f2041c1ab833f115e16ba6d5cc3512110ce619c813a9b5333846d3c89d1a4d22c636886d51161202e405800e9b4b187c6934da38d962c4a5d2c2e900ce2e9444b48d592ba2352469c96d11a536863688b129b3f259448585aa9b3b03240c980f89b3707b410f4d99809e05326cbc1f1076d365636586cf11630a341db485f809e17a40a948598c3e1f223bbc2f90962094451d89b113ee1fe440187c516362c5458685e914e2041c1ab8777067e088c1348047098204fc42f8929130e32ec3bf87890dfa2c423bbc1070cda229c458897f119e248442c89890d7604fc65d8d590aa601343c687769b27041c5384d919aca2b1417c8b0f1b0e2c545388759020e0d5c3e5897512ca227c4558319067e07dc11182629b1f2fbc6734d8d809e13426c5c89d0f9536264b989710f95361e2f487c49b0b1dfc3f84d8385aa0efa6c0c7490dd535fe2b286c69afb07dc1354d7b8cce35e63c787de9aef) (ReplayFast.packedGroup 6 0x31a44c18981113e30d445c8e751c6e34a41d586351d56218c4184eb185f60f1c41b883d10d23ac469487cb0c6a18dc4188bf59c6e0a6c5fa889a9d630bec4ba896f113e2fcc75583aa9d5f037418f4ead8baa391a755c2fb1cea0c6c754c0d502c53a9e18f858503f23a2262ec57101aa1612432c67f18b912e633f886518a904e6544837713c6267451387bf05f63a0441e8b8d108222cc62d885506d2036c658831f0b1232f42b88e89152204440f283ad02c6340c0e98a8d0d7a12e409c4ea58cda38e45484ea386c60bec1e3896112be30d46338d29063616044aa4ea187ea19b471c8b289d0319c47404e9f9bd21ad274ecab90f122ad222fcab70f062ae2069c83d171a39740698e891949034e06c80d31062117c4054e9b8cda39e274cc78f16853a5e5a2878316853a2e72e8cb11d1315bc2b8880a9d0702fc0884e13907a2e34420880f1062397422f4c7f87fe384a618c8a913020cf43f180fd1861311e3e0896118ce38dc73a89691a56257c5fb81f91d223a2c1ff83fd0fba02a2433c56b16590b2e08e82c18ba612842de4257848e129c73940a99d06075463f404b85f61f044b08c67063a036c06a8e371cea22044b48d2b12be2fdc4b38c4711721f843f186730ce20b04744883d171a20a443588951062316c72e81d502c61af41d785550aae079c02580a904ad0b0616082c70596095c1d781630e4a219c416804a9d2b0cf456a4e898f8225846008e889d231f044af8bf70fc619c433987e112c2319c73a88b903f200ac17d8e9100560bec3158e9391fa233a748ce871d2215bc4674e919026203c434884102c60b1c1d74e8f8b12395c23388309d1b20f45c688311cba119c2c44e8b8f8225846338e7512be2fdc60087df0fc219cc33883fd1d1320f44208b8d1062397422f880f1d0f15c406a8ca488bf15bc22f85829d0b0bec50b8a5b1d0a226c5cf8bf3067a384405f83aa9d0b0bec73a831b01aa285c52d8e111d0a22a2708c33d1b7e38440874e8591720eac63283a89d0721ac436883d1cba3a064c686b49cff2d443c18b4e9cfb0e3c1bb8a6a9cf715bc41d4e798ad616aa73bc56b107539d617d83c501ba0c6a739c01b002e010a738c31b02fe0eaa737c73509f61ce2736cc5b111609ec1d680b902c539ae3648b5e9cd3075435c4c65858e3192733c541120d398e73183aa994b32943e04e658f062e52731c873131139865a087891689397e5f18cb09cbb18bc3158ba69cb70d8c71bc2fb1c6d39663c48b9491fb07e40ff88fc920b186c2b682fb06c2036c65888fb120a224c412860107320c6a602c36101b630146584e578ade15c44034e558c5638f2729ccff14fd394608e814e9c9f198407e8bd69c9b15ec4074e4b949e282c5d44e498b92391e08e85ba9c8b15e44674e4383aa1af2720c54d0d6938fe2e485929c7b155435a4e3b86c61f0271cc11d069538de1e1831983fe0c62468c8d911a105762bd857902ba2e3a71ac377158538ce5b1855915fd38c62b58e0c91cb23944af4e2f9a561ad2716c789191633fa715cbef0fbd38a630d85849c4f0fec19e4e258f1e388e4678e2193021f7a70fcce715a538761ff83fd1751386e1808e0c9c3303f41a54e1782be2e8a70ac0ab014e1aea522ca450036005c00c890c801f11ac00788d69277224c49d8ca30e6937ee6fd81609c270ff46544e1190aa2102707ca0d1c1b233c4c048518352056c0af81d510a20432705c1d51c1320644374e07807a14a424a800f11b9381617d88ce9c072abc3318aac9c0321ac0ea4dff8ada186c35a86b7131a20dc43781d502fa06146fec6010b0a23fc4894dfb98b62e326fcc5730b5531fe35b8c7f0c562ea26fbcdf706ba0d8c5524df7950e0d645444df59bea37dc5978677163d37de333866d163937d65a58b2d0cc62cf26f9c301067537c634e869f003537be29d8545099d37b66cd84570b7937ae4e88b47142e296c5b58a810d6e1ad40e981d11bd3155c2a98ba89bcf2c945938b230f021cd26f2c0f307d20c9a6f1c1070b5d37866f08a8906ce29aa6f0c35f06ba299a6efcb4b0c3e2cf26eec1bf015d367656a8aed141a2dca6cdc045008216f26b5ca7f14f61c245374c5f839204b262bca6d141a29aa510c545095d28765a1861f166928665068ad319c22b4250ac7810e65284604a80910d5127d64fa8b630ea62d42506c3fb0fc51ebe2a487af1413027435446a5806600c419446a18d4a027c3504a058136025c3544a0188e213224fec7170e422d4a4fcc1ef06490156056805483f7318c60a41e9860208940fd8277067e07a445649f58e9a1d645a749f1953e2bb455d89d716a527b659f861f1661278658e861f163d25fe4bf89e10f9127a62cc819f0b252796091834a93c31f2c1e38ab10c3e2aba4cfc01d133d277669487c90eb22aca4ebc3c70eb226ec4e5cb890f9516962d2833e937708045ed499f81d6265e19483270566086a4bfc7c915c6187c5704023939e008a4b6c9b712d925ae4d9896a92cb269c4b2495d93ae25724adc9bf12b525664e9895892af276c4ab49539396254a4a4c9af129124e64d189389253266c494491d938e247248ac9c3122924464cf8910921f26ac487490d937624324b9c40718ad23364cb88cc807f00bc01f40a38066317a02ac02f00a90146017805080a700bc029404b814a)))) (q (q (ReplayFast.packedGroup 6 0xbec6578e5b12c225a46008c6718e22f7418e81f901a600e401b813c80bf017c54f8f2d1e6f1f7c79aca9d19c23cce3c48f3195363cbe3688a989e5b299c330866d152204742dd85d31d4b2a3438f8a9c99070fd41ba8ea480bf017c6418f2b962e3ca63908b1499073ca452d8c831c293ca63ef8c471e4f2dac67087891e4b2d943688b5c988f1f8c1fe83ff06c6396c6018e3b12c225a46338d2b17ba02a435b86b503aa21b45098557174d017e330866d00be2c5c5388b09023a16ec2e9872515e5017e02f87e1188e3a8605580a714b634b635e8c83990638ea02fc05f1d4202ac0538d2c9dab391c5404c47988e31ac71d866d16522a04330811d0b822f3c5b54c478cda198417d88bb188e0f1460183ab16e22a045948157023a184c30b85bb0b82192c22a853f0ba612ac36884f0988f17cc6238a811332277c0254c47924a19b42f98c47165226d44fd804a988f19c433986610be604742dd85d300ca285c5818b6b0f1a156441e8f2480cb0d8c71d896118ce2f74025872513e5012e1b18c470095017e750806500bd3a866358e3b1daa2a02032c66d18062a040328b2898070d8c3e08bc11ce901961fa8ebe80bf24943368c0300be01947508b2913f60d8c75d4ea18cc2396c50b8a81023a16ec1ba85d31d41396e1b18e5a9d4324941fe86710ce620f443581d50d7a3a841b18b030ab22daa750c06500be3aec7504c0387fa19b43388673180626d44fd883d1e4e2c9a791cde91c85300e791802d005227442c4836318062f72793cde91e4b21ac7214f239e46285c3908a129e470ff433886730cc23c8441e8ba710d6075435e8de90aaa29fc08e85bb0ba62c0214dc3c90f960a6c1d44f2187fe0ff45c64e278602389a78fc7e307fa0ffc3e687c90d6a3a041e4850117513c762ef8ec89e372acc3648ab49e3328b400b801b003224e278bc53118fd3c5609986b69e2713542ff4daf8c5a36ba788ceb31a513c3e4b0895f11722fdc1d585f70fc53c365a38f0b8e362cfc38786c91681380670a8e810d6e20f40c28e009e13199c74086b5171a2e9c40584f50af217fa783c61f0cce34a4782c89d0fc506be0d780bf02c53c0e61e8d289e0306c475e4c13987a34a430c8c13078e2c6c38d8b5705f60c6c067859b08f61c9458340bd817a233a5fac2fb078e34a43e5850717ea3be40c1818d07560c6c44f88ba9df318e440c89189db7304c18d49178a0e0bec1e38639122e246c43180671c6e0a6c76d889a9de700644884ee39bee0d947798a669a9b022413d484d8bc23b7470a8999106a206442688691e01308e00c895897632b547718a8091eb39c417d83c71a521f2c3188bf5000a1f8c4c18981130e217444f88b91a562204653831b07560ea40fc80b91c2a2e9c41a883911e9001669486190f7e0bec1e3866d1a9a308c0028a2f147e171c6a48c31019e2ec2611c05d1102308c4d240058ce60f1c3e58bf51a5218c473882fb1df22064002803913d621a419e8163115222e41d54d4d9a521ac433686610c320bec1e38f031e0a029451f8e491a922f5c51180cf01fa353409f4f059a521ac433686730cc20f1c3e58bf50c6239c417d8ef91032001401c803713f621a4724816313be0eac09f885d117539c617d83c71ce123d675e88f5109a224478246b38d662692782c089011606bc0d380e104f61d3435d813f00921572781c85b136a39244cc4f019d8603840b1831f035e07e42d785ab0896203a738cdc512ea25bc44f8bf31ce13bfe51d89b10be60bec1e38eff0fc6260c4c0889f19f230d445c833d1a520eac0d786311d793bfe4fb8a3b136217cc17d866d1df23bec5848c3514e217546184efd9b8a2e2406b4efb8ce219cc17d83c71df225d44b7889f17e62fdc18d83ab07521f840688c649df319c433982fb078e34a43e5863117ea2e9c41c8b8d128a3be43f089831302227c45c8ebd07553be617d83c70f260b1c3c683a90ec622ec44f89ba97eb0bec5fa4ef792f234ac35b4e3d8c6238f2776c85310da2e340ea8eec9deb1b2c54b4ef38cc219b47248a909de302dc2bb85aa9ddf2e9c7418b8c9ddb1aec6ab85230aee04342d74eeb8f1e2d72774c1ff063d3b9e0678ee584aa0c7a771c6610cda39245944ee193d627cc76fc37718c5135e1fe83ff05f60f1c33887dd10822e344078ba71cda135c3aa87329dbb171c2f08a729d0719c4740898d0c62382c35d40018052009c000813c9b970ff41fd83ff05f619c433686b1106e2e3442d886910ae2e9c14d83ad02c63a0c6e54edb875a058c06289549db32b145388ead16113b2e4ba8d290c6218641e387cb1b8a260c45d83fd07fe0bec4408ca71c6e0c6c7658ebd03f220c406789f7075a22246a4827b13f61cbc65d4ed788f61baa76ac3751d413b4e2cb8b169da31c9451b4ecf914631c409e4ecd8d962d4a765c983117634a43188dc507fa0ffc17d83c7194e38dc75e81f9174e20e41d68b8d112219c413d88330fbd3aee1fe83ff1d75356e01e80391ab6285a764c47b0b253b1e6538e371d8b07e45d14ec38aee02fc2d54ebb8f8225846338e37174e2e343388eba9d8327ac75fc3751c713af617d8e370636206405c886902c53aee4c1892510da3aec5c64e5b9826396a75dc98d03aa1aea75cc1ab0d6d3ade3688b409d6b0bec759c83b12e93aae17d83c71d62) (q (ReplayFast.packedGroup 6 0xbec47149058cda19c433986670cc20bec4ce89051bea27fc696ca9314ea39241b18e3b159225844af8c8387f63a845ca49058cda198417d890515422a0c59583631c7639242e4895f15ae2e7c1fd833d18cb03f42dd4905933a198432386130c1e055c482499d8156029c6968a26920b19b433886730cc20bec482899d13c63b8c5488a670f8239244b0895f12d22a2445c8b9f1a562e546df8d61106e0f141e1886f1e462a72482c66d0cc20bec1b18e3b12be2e7c4828c47807200ec4ef89fb067e39244f5490586c638ec4b08c6717ba25a4695895f173e20fc45c8e5b0cda19c4339866105f624143f083ab075e0f141638b8d106e2e9c43781d51e461af42aa8c05810e2c9c5808df31a8a300e1148b5a920b19b433886730cc20fec1fe87dd1e4220dc437888b09a6339417d80871e460f14653831b075a07e4067827b0b361cac2858907012a1ccc6068cca810f29fc5698e49164d00de01b805f9e1a2a52025c2fb06360eac1d480d50366319201bc2fb00be012c3f183ff07fa00dc51389e315262a7c547856d0c36021c1b2806581b6329201bc7e307fa0ffc3ef806506c200dc4d88a3b13ee2c5c5858caf1cb625844b48b1518ce34ac3c58cbf1e422e9c6f4861d0d6900de3f18905180a2ce4317862b006d019679587e300ca186c317862b137227fc5218b3906c638ec6358eba80cb1f8c1fe83ff05f6019459c8a1714b6021e2b68dff010b20ec49240659c76311c4b48d2b1c29012e33386730ce226e44ff8a4315262c2c59c80851cb638ec601804b12d20ff47908d2b106e397443781d5166e37a435e405f80be01940438f368153338454d87df0f123cba043c0a9010e3caa639c7670fb1021e3ef862f0c563c9c01bc0db06c21f8c1fe83ff05f632bc4b0896918ce34ac5ee831d1c2a00dc0438e92815302a479548e3878a36e207fc1d51bd21aea054c7df0c5e3c9c3f183fd07fe0fd450683631cb638ec4b0896918ce34ac5ee8e15015227ac6ad80fe80cb186417d86610ce619c40328a27133a278c54f8a8f0c26055c65088e314ce0d9465780db12c2319c45c831b0786397479082990fc1238e3368a9113c6267451386710ce6198447187e1053222ec63587c11b3a37da14cc3af07560a641638e5d1719238e1fd8c83151101960328f2b06c21ac406d88e3014a296c0a08c731c75238e1b086710ce6198430c85f305f602144e88a170c26055c6e587e116d61e345c68e5d0786238c71b4dcb810a285c4e8862b0c5e0d8435786710fba3c8472e83c31c6e2dac450889b11460b9c4a88bf318e2372c3dc40658cda19c433986610c320bec0328a3b13ee2c5c5388b0906c6396c71d896112be184c45c8b9f02ae328458a8d9d158a0fec5ca8df31b7e0ebc3c18225171a37ae445827a9b3b04746ce85ba80cb17cc0328deb14b61c8452b4deb8cda19c43398deb13a2285c56a83fb06aa2e5474283c31cba2e343c68b6a9bd719c417d83631cb638ec4b0895f18ce2e7c5ee8e5d1d3e0fec4f58f2080cb19b433086191bd601945118a3f023a16ec2e98ed09bd72a04594811d0c2616ec6508d9d8ba6015408e8375029a10d471c40658cda19c433085f306c6396c71d896118ce2f7472e8d9d0096277c4fd811d0b76174c0324d9d87ea3c8407fc9df1d7e27ea02fc5f30726017c07f8a0d1b3a2a245628a2f1bd6311a07fc2fb0ce619c433680ff144e26744f18a9f151e2a246fb87c107f62e54743896112be30046338b9f1c2237cc6df80db19622e3418e81e31d1103fe33886730be60bec72183611d2228ec4fb8b17158a32bc72d83fb172a25844af8c6711722e7c65f833d1be636fc07f8225171a2c5462d888b0f06058c13d83ae9d230d842f980db1e72021456a83fb1d222e52042c6710ce600dc1fe80849c8719b4338867305f6390c51d89f7162e2b141b183fb172a1f044b0895f1d432e7c708833d0187030c4674e439d4219b433886730be60bec72189d1142e2b541fd8355172a3a141e283c316d61e3441e8de910d6075435e892511fe33e462e8e109c870bec6018e3b12be2e7c7218e9f809600e401d834313d5012e1b18e3b12c2319c5ee804a9c870d8c71d896118ce2f744b48d2b18d619c433983fb07fa27ac41e8ebb15a621ac2ab8e4280bf17cc17d805f1e4a1f8c1ff83fd1bd6289c4ce89e3153e2a3c1b28caf01b625844b48a9d18ce34ac73a831b0d6a0f0c6f44deb8fc60ff41ff8361180a26c451d89f7162e32bc72d896112d22c546338d2b197e3a7a602c3610fc60ff41ff87df05f6036c79c8f2d13a2285c5b5878b1e42316c6f583c303fe38dc602889b0ae23a245f98271075a01840b14deb942e27441b080db1e7204c46f5892511fe227c74581f906393cb61b080db1e7232bc01b89691a563a02792c2fb1e4a289c4ce89e3153e2a3c1b28caf01b625844b38c0118ce25442c48e7506360f0c54e8f2d0fc21c1c3c18f309e5b19c433983fd0fba3c8441e8de9174e225428282e90f713c967928f2a997f0bec1e28cbe9e4b0d842f980db1e723cb43f080851d232dac2f9836101b63ce404287890f063c92042c0db06c219c433982fb195e00dc4b0808518ce3a4418e4f398156029c05286bd028221744924f2d87fa19c4339803716d619cc33883fd006e27f438580d38d922d7201bc0db06c2) (ReplayFast.packedGroup 6 0x38bc7a689831302261c44f8823186a22e46958d290f9618647ab8759109a277c50385e11d923c32426c3c70f961d7469486310c3237142f9857d05f63bb447a83ab109a3b9c2cb4eed878e1f2c3ae8d290c3218c46e282fb1dda3b747aa4eed87fa0fec1ff83c705f63bb47aa4de9815637a2776c5e11c2a3bb44cc8ba69eaf0bec53f85e11eab165c0678ee506353d4e03082fb030a05f418f8f51875a07e413d4f4f9dba1f127a6ca0d1cfa3d3467087df0f121f142f08a7d0da229ea7a6ca7f1e9717843e24e2f8be600dc2be857f078e0bec1b08efd1c5e260c4c08987113e30d445c8d2b17b6220418d8e371a5223d43e581f9019e034430c863107fe0ff46a48e151d7a20c41d6888904f6233c3a68a13164e15d47634e2f806e15fc2f98e2e9e93229451f4e2f8fbe28343f1857d1c5e2b4c4d28a2f13d633843c588bd113e3b2a717c37718c638bc5098f0d8e4627ca717c3610fc61f7c631857d1e1a33843c58ecb10ba227c00088bd0e4628da45ec36117b607e471b83c705f60c6c1fe83ff1dfa3c846f48f351cda18c471788bc9d970ff41ff82fb06c23bf41e3892512ea385469487cb107a3b2c318875d114620c463880009e1b0d843f187df18c62c04786889f0e2226ec79dcb5b1e571b245a84f0d94ae27341fe83ff12ea20cc0fd8ed18d962d8a2bfc0370afe1ffc550457f806e3c343ff8b1916da3b442bf86610cda2cac7958b6d0ba216e42508f3a8aff15fc5418f2b1e8f0e3c6c34f4381fa39e27a0c56b0b4d15fe4c38d2b1306227c47f89d514be286c17d836101b632fc2bf4ed19e862db476887e10f063d02768c66d16562db41fd8ed11a063caa7a2c6ff16bd3d0e5b687df19c23d063c48b670da22d7a79fce89119d1dce1be8d868313156435d818903a915fe18e87730afe20ea79ec5d117253cee3858b5e9e6b0d8465f8e37174d3cb62b9883a9e4f07445d44f258a72159a786c0371e4a3c9c796898319f23c345418f318bc23cbe1c787c49e1b2db417d83611e1a2b5c19e833b01fa041c1148b2b16be0e9c7954f0d86ee3c32796c88516561f8c33087e116da1e245af8d451e571c8c5824f278ffe00da774c2fb07863ba2792c03707f61ffc7688f0d96da1c8c6318b049e0717747644ee39a9234b430943998732183a768c3771d831ffc56b4037806e1f1c4024ebf8c5a3c0a75dc56b119d3a962b688ce8aff23f42bf85570d693a4e3648b528ee716242c3862b11f900de01b8e93153d14d6310877289b72e9c4188b8d100e1e2c26d85349c131adc35a81a903aa155c7044037806e017e54e805f1d431c1c54c405f8e261b2454b403780be00da0c4c55919fe062435d4e9f8e462c0a749ce9f1d262d7274fc70b16d53a4e5b58e91953e1b244fe405f930631ac71d4037806e017a024c049187e04fc06881108ee7056c30040378ee61f7c01b8f269d0b138c3034037806e39a65508c839906390e3878b5e99071c6c3648b54806f1dcc3ef80371e690e660e28614806f1c8401b415d9bd239a2043cec113bd00de01b8773010e05743f18a1306c60ff41ff8e3b12c225a46358c671a562f745e78e151d760e6441b886f03aa13d635d84ff0d6d0e6672187de82bb0d8c3f183fd195e396c4b0896918ce22fc6958bdd197e38543908a1319062cdc7428f21174e187435a84f50bfe180c1cc815d03f2329a742c6a10a3e315435381c90e4a2c041d38b5a9c8731543c88b630da22d6a641c7e3133a191c1b18caf12c2319c41f813105f6356c23d859b019e34b418d861507820e5c26987d918e61d2439b8b62920b15d4467408786c61dcc3f1803705f624146418721010e2cdc6ffc7c10ae6372e467896099071c8459b899d19062c9c6a28d9c9b73090c1a44d9d8e1e2d6a641ccaf12c20bec623c573119d24161b182fb0726191c3098c47195e258463389050e4204c4696859b190617bc23d8d5b8e362d42696c193019203d2641c5c51339311e390836305f60e4c53f87c112c2319c48285df13392f3e3f183fd07fe0bec1e288e31c020c6a3b9c0370ee62a7c330866d16522dac5bbc723179e2c0c2e285b88ee719b433080370ee62a845958b7716be35143928b0496ef1c3c55047738ee60d943e0896118ce19b43338661006e0bec1c98b7715262a4448285c51d492dde3b9803706ca1f044b08c670cce2ddc3908b3696ef0d9433082fb072624143368b77180b1c845934b778b8a1c844cec725160124163238ce50b26165c309860f019e064c064817708a2142c18d809f01220f042788b9d0fb11dce33686710ce6198401b82fb0ee6286c52f8aa115062cac1b18e3b1c9225844af8c8315ad1dce482866d0ce219cc333866105f61dcc6fa89ff148634b23b9c6190cda198417d83930c26183c0ab8c0506c638ec4ce8961144628fc63388b91c92172451785930b2e358428580cf16ee0f0418e87d904021dcc5254c058cc2184c0ab860f19ca19b41c98a291dc62a4453387c11c9217244b08a890b26165c45c8d6108a2142c07780e5078205dc3ec809f173a13c24cec66d0cc20bec1b18e3b12be2e7c62383631c76258463388e312be2e7c45c8e5b0cc2186430981570cda19c4339857d05f626743f083af058e2e34425888b180a1e0c13d800903f2038418e4c058e4a30124cec6610e42021e1fd808691c7))) (q (ReplayFast.packedGroup 6 0x226c4128bf712f61f7c69487cb0f1618d431b875d1c3904e601b800507f62b2c1bb8139168905761fe83ff078e0bec1b08f3501ae2f6c18d8f211df220d40fc80d10aa2203c24284da82732a5463180a98e462be2030cb8d0f0637aa002c03705f615fc3e383c7000a289c4f18061151e18b4694897512de25e447f885d113e2fcc5fb8d2b01523c1c1d583a90fc631a43f081b3058e19845c68c5b1526055c54786130c2e143432f817b18ba058a054c2fb07fe0fec1fe8a89153a02a433086670cda2a447568a6701b604e418d4061800a15fc0ae8a9d00c21f843c18f3280c30f1c030415d800a00dc1fd8a8906ee15fc0ae866d114a2a420aec3c7153a3cdc030c981186a1f2c3a687591dea2a6a002c57f006e00140308f07078e0bec0ae885b0cc219cc338866d111e18b4694897512de30d467c8bf70fc2228426b8a23147e1edc2ea83551861228601c803b13be27ec1a18ead13d5135e17d896f17e60ea416383ab12ea227c26b8837171a21a475a85711d12058c0fc8eae911f057442d866d0cc23c1c5858ed906aa39c477f485b878e1f8c4c08c351a521f2c3168b1504e31d343ac8b130d962c3a0aecf07078e0bec13887e302ba18b407f86af971234a20aec36102ba0bec77e8f07136227dc77d427186c2057417d8efd078e260c4c0889f186a22e426b80ff17b638dc69487cb07560ea458a81f90c621d3441c8ebd1122353207fc361129501861fd80610cc219b407f86af1db21edc13889df13d63ab44fd47b7944628bc7568a3e84e30fec33086670cda213417d83c71a5225d444f84d712de2fcc47f867107fe3c8462d87b701aa03740b183ad10b609c4744883a90b70bec69483c707fe037433883fd106e21bc4ba889f09ae25e46958f22909b2b4c53f8ead164d1ede26b8ea68d5f18b476c40ff878e0bec1b0815d01fe27dc31680db1a520b9e5c4831a82bb28ec31680db1e7103fe17d83611dfa199c1e380ff1a5225d44bb896f113e25045f984d717b60c6c71b884c81ff0bec1b08efd0fba19c4318862d0d5e26c41738b1480c30fec3db8e7d111e03fc4bc8d2b117a03fc4bc8d2b114225bc5fb87df12ea208c44f83fd07fe05740308ee91c020fec1fa862d158a2c54538878b1e42212c71c80e11de22c220aec0ff12f234ac450896f17ee1f7c17d83c712ea227c26b8bf310b6057447a80dd1dc923d617d83c7113e135c1fe83ff1d0634cc35b415d8fbe0bec26b83fd07fe2c54670878b1e4220dc445886f02ba3d4c3da86b890b718cc42d488f81fe25e469588a112de2fdc4ba889f1c6e223c45ec9f713be284c3168cff1b0e27ca450ca3b0c5a3bb2447c3c705f6227c18d84d7179e1f7c1fe83ff1c02216e318862d1c3a1e2c58a40ff87fa0ffc1e38d291b8a1f2c318862d136228ec4fb8b150eba387440c878b10de1f7c4c38d2b01fd1ede1fe83ff078e0bec1b08efd0f6e25d44b78979113e2fcc4498bf71a56135c5ed831b1c6e1f7c0fc80db01a228ec4fb8b1519c21e2c7908e1d1cda189c78447b785f60d8477e83fd078e34a43e586310c5a187c4d88a3b13ee2c543a6875d1c3a20e43c588910fbe260c4c0889f11721ac65ed8f011ea1062623d8598810f15d42d34005806e15fc04380051bea171c0c489e10f8906263338a4313fe26e417d83611dfa3bec1fd8c7b1591001633686730cce0f1c17d81890d62216c1aa80051ce225d44b7889f19f22fcc18d833d075602e408787b7035d216e73e866d1e9d1ac63368edd07f639f43e244d7805200ac18f41898ce6199c1e382fb06c23bf40c484d7000a25d44b7889f17e60c6c5ed8e3707560ea406881f902c621a44478bf70fc21e343c1827a89af0d8417d8efd078e0fec45e86b11a5225d44bb896f113e25045f9888106362f6c71b80d103f2135c3918ee089af19b43338f4909ad1ac63ee82fb06c23bf4098866d0ce219841e386190c621ac4357885b11ea0b9c77189fa85cf3c8470e8f3505ce1d7445089510f7123d67718a3e917b0fec17d83611dfa04c433686670cc20f1c3e183771a9e27ac4d28a2f14622b1c77186190c8a1924694807b12ea25dc4b78293113e25045f9831b17b6213606881f909ad062617d83611dfa19b43338a13139a295c5938efb0b8e0fec63d8ad2810f15fc01b884d117a27840438981186a34a430f8f4b14e9021e01b857f109a22f43f18a0d07ea062401e803913fe021c30f89fb1a5215cc4ba88230b61062647a87df0f161f8c1fe83ff19c200dc2bf884d117a27841e3897f12ea25bc4bc889f17e634ac0c48eed1e42222c35b8f531a653bb605580a70d7106264bf89791a560ff41ff861f1486318c41b8af710de06224bfc3931a5237144bf86310c3e1d744dc8a431c39278673e838f07f63c1c53a48f5806e15fc42688bd1e6229fa45ec3c705f60d8477e88f5117a260c4c0889f186a0c6c4408d29019e034430c86310c3e35244ff8a4313c23b1c2ba883a917b15f43f18a0d0fbe33843c588bd13fe3b8430f8ecb99fe345469448bd87fa0ffc17d83611dfa3b2c42e889f000238dc6f488bd0c3e3b9e6948d150d6922f652188bc9d9725d47658e2f8c3e34a247ac2fb06c23bf41e38a13139a295c59b861f1e0e34a41ff83fd12ea25bc4bc889f11262fdc695831b17b638dc06881f91e11213601b857f078e) (q (ReplayFast.packedGroup 6 0x2ca42e78a8090af175c74f459d878e2dac50989cd14ae0d8c38d8e3b1cb625844af8c3518ce2fdc69487cb0fc61f7c47185071c3a20e43c889450ec5094e4c188231cf1057654081dd1ca102f664183c71bd6094c05e815d0fc6260461a87cb0eb21d3426d836310ad136e1c9859c82bb0fd41fd815d06a60d8c1b08b2915aa38e4540415d87fa0f1c17d87b711020c6c71b80cf02ba260461a88b90e4234a43e58a5b0c32238c3ad874d09b61894769415d8fbe1e241c9872101a627c205ecdeb1906094c1e3815d06c60d8454081dd017a1f8c4c08c350f961d643a6885796a604363658b64817b05741b183c7017a226c4128bf712f633843e58b650eb23b3205ec3ff02ba0d8c1b08a5b142e27441aa83c705f602f458b8f0d130626044118c351a523a0c31b86351032215c772856b01aa0432786c56b05f61f7c3c58eb31e0334a4741884a9dd30bec7748f11109718dc31a8e1c817b05741b183611502296c50b89d106a60f1c17d857d10962ce47808981186a34a474186270c5220644278255063e02f40704f018ae61f7c3c58f01019e053c07e85ab121230d46948e831de13c0617d8ee91e223bc631386291c39212e1b183611502211c31e80cf01ca164c18f820116a611d42bfc6cf12b105761e382fb0f6e220418d8e3702ba13543f189831302208c61a88b90e4234a41d58a5b162e18dc31a85810c4a20c42d58863035d1356780857f0ae6212c26a8981186a1c846948625162d13563ef878b17b607e471b82fb078e0c6c4408f210e422c5c73a80d50c4a38744058d2909aa39b64b788930bfd15fe1fe8e3705f622041e3857f130230d445c87211a521f2c52d8b170c6e18d43a684da8aff3c0442587df0f1633841fe83ff17b607e471b82fb078e0c6c4408f211de224243908b171cea15fc7368d291e1321cc4bd4ef185f60f1c18d8c35117234a44718e6c8f6f0e4c44d8bf719c216763908b650d9627c20aec3c705f61ab418d80cf108e05743f18981186a34a40afc6190b2d057617d83c70636033c71b88810afa0e4c0af8981130a30d43908d29142e296c4f88b390c32238c313859d103211ec4278b03017a0574070415f87fa2f6c0fc8e3705f60f1c18d857d0fbe33843c58ef10f6e15cc0af884b1e423c063908a1690971c8452d415f9096222c13d815f075a20ec45d415f82be056c0704ef18fbe1e2c1fe83ff17b607e471b82fb078e0c6c44080d701a21edc2b98ef112de224c3908a1714b6210470e880f0c4e3c4a778c3c70f621f2a3dbc7211671094e5b58ef1164e3c0458a87b706c60f1c17d8bdb063603fc0678a7f03ba394456983fb141a260c67c82531be539461ba8e509de30d8c52b8a13078e0bec7808b150ad638ec4b0895f18ce20545fb831b01fe39e477885a70fc6283478b87de9e031c6c5a88f01104a25ec69486190e4a3b245804f0186c60f1c38d8b5105f60c6c067872503122c02423c63d0b2d1a0e42386829907320c77fc8031bd53bf63ef8ce10f122d62641cc83154220046f54efb819e161a77bc3fd1deb1e343f043a38ee20e8a4d9c031006a26cc328859c9ddb00f401c85ac9dc7019c47c4eaf85f60f1475742f78bb618f430786c709da13a417b4c83990637aa770c5d71dbb18f47644b938b962e4a641c80119062dc276cce831d6e20c4318875b0f913ade31983cb0f9937ae3588ab91bd62a1a756c55919fe38f435d86331e4d11b623688d510693a9e4928d431c7a20c2741c3c91cfb1d743e54e71904623fc73c8133197937ae38587171e3535363ef8c139306261c5e7c8ff104634ac65e8f151cf10a663ab87ca821b04342d540b786020cf47088571016e02fc14c8ca49713174c72349d7845237ca47ec59311eb1144285847e90b734b42cd46b1806e216c35848a18e2e2d5a42dcaa311ea2dcc42d8b6f06c22a141a98d871295216e551885b16ae275c5b7485b954623d45b9885b104a25ec6948aa3169618b458d861916de22842ee894a91433b244a5485b969623f458d862d1a5225e4695897505f60f1c55180ff1cea2f6c5318a1f13b2216c5c488a116dd2e2617d883a90b72a8c3168d2912ea23fc73a8e37078e0bec4bc8d2b104633e407f8a6313b22dbc42d8e091cf22cb24f0c72316dd23f647e8aa293733bdc69448fd91fa2dba4bfcd2b0d7123f647a8b73078e0bec18d80cf11fa252e3918b0691fb17740c448f596960d8c75f8c128d6300dc5ba87ff0d6122f64168834914307e447e8e570aae21ac35e81ad03a9223e2b6858290b72a145318a1f13b233fc70486b70d6a2c1c0e785570ba6206443781d503560cf456c8375023a053c067831d11fa16123dbcbc11c75121e24380868d6300dc2a8caa316e61c845b7413988f602a62e285928093191c2cb4037800a00dc3ff8b49168a012405487e10f062d0c3c48eb681530f1c4c08c350f961d343ac8b430d962cfa024c037000a1ffc5a28b49152a0fec565837702722c342a880a907f60ffc1e38a47137a280c17d836101fe228c4128c7112f634a43e586350c6e1d7441a88191c3a2154437867f03ae2c7c681804915f1154600280370ffe15445a4457f85f60f1c07f83fb0c6a18dc70e8ee901aa31fc73c455185f60f1c54a8b0d140626f4523848501fe02a653b8d870151136e41c8891078e0bec3584485878e) (ReplayFast.packedGroup 6 0x26544c78015002600444df82c312723c1c1e386b11d9e34a464f897512de227c67c8bf717e636f44428c6907560ea44b682c7171a316c79989d3071a3d341ab800313353d3618d833d02fe06ba799c6a51e650b0e79b89db1356269c1fd8301132a263c01880150026009400880331e360ca4195895906a60f043e0896112be30d445c8bf7173e1f3475b829b075236f4634833b0c6220c4161883c88530ca4214832a9d7f0d6475f4f49888a138279ccebd12193cce3568c3d1e653cde0098011002a1fe44ac8c419882008a75cc66f1d713cd608585aa9e6726fc00a801300223afc694896b0c323392796c81911860f42620c7130e0e3102793c04d02793c6e01880331e353c961e08d889e4700c401983eb06551a961a983590d4a268a78dc38306513c5e1ea83b69b770ffc6dd4f158ada161227fc4fd09fe2022789c18f031632f2786c78b0ce21f7a780c23f1dd30bcc1704ee58cc633fa76ec3c71b113b5611e840f069d32de65b87c09da710046df87e09d9f005400980110c3218b4672896a9d7b191c2cd4eb18e2a008a4e5c9cb06353aae37f891c924f15ac4934ea9806a00bc0398ea3899a3c942684e9f8ff237aa74ac56b176b339c5da8cb09cc7150430a4e5b86ce1f02728c5c30b2d38de3b5876900f5320e078832698ff123c2488b8e989b0fc41f9807a889f113c2574c1d8cd6378a60dc10715092fd615683bc85570ee415583be97b30ee41de82d71b8d2f0620e83b696ef13dc23449f19492006400b895a93130f344bdc7610f95251617e88ce92330dc41a44917870222da45dc69d0f461fc2439c1c1024d0b2619e82c9067d215e120837b04cd034606882ff0635212e2cb859903423132412cde517b1204602784cc8f6f11dc054472f8032006c020463983ba05522fbc67b18a916762de854511c1136e33d87de89af19dc59044d58ada1802242c0c701e9017e6f5806100bd0bde06d8caf17820c6a12ac1e5052e09ea0fcc2970409017e401805e83c31c4c54b405f80be2a7a0aec6c9153101866f5880300c103fe06d813c81ab22ec4c18484817b00a4013805d11023b3c4cc406199060f1c6f580bd01aa1c844e88a1714b601840f080ff02ba0d8454085cf0bb62ca458b86810cfe07e44b784d7183507e62b582fb1a523a0c31b8635174e2e347068ef681ff1c840f08a5b142e27441e382fb0cee17dc59489750b9e170c44f8a8101fe2c5a0aec72103c2296c50b89d103f225bc26a815c83f31c840f08a5b142e27441e382fb0d5a34a45fa86370c6a135444d80ff09b62a0434085cf165107861e382fb03c225d444f8857162e03fc54085e51d3d07861ff8a5b142e27441e382fb0d5a34a43e58e830eb6057478086370cfe2064594886f0b96173c0eb8b031502036c07f8811187d057642b8b1680c30354390866102ba01841b0835515022b540fc867703c107e606a872106aa2b541b08a8114b6285c33083c705f62ce47238b290d0219fc0fc896f17e62fdc1d587e102ae135c60e8b1683f32ce452d8a1713a20f1c17d8d290f963a0c30c875b0eb21d345a98b6505ee18dc40c8ba710d22e3477b82551306260444f88b9063e3aa41d5406182ba03543908a5b142e27441e382fb0b3a19ec33e85f712ea25bc44f8bf317ee2f6c71b83a91dee1f840fc80608bef19f433d83c705f634a474185f70c4e18a41d58ba710e62e344c48ef68b3b03543908a5b142e27441e382fb167216744ba896f113e135418d8b17019e211a2cec0d50e42296c50b89d1078e0bec3568d290f962fd43ad863709aa226c18d80ff019e2a040ee84db03661a040db83ab165222ec7288cf91d29136e1e382fb1d563af47318ef689ab0f1c17d8bf317ee0eac77b8c6903663ac20aec0d50e4219841fd8ad502ba0d845408e47165219dc06a872106c22a0426a896f07f62b5433082fb1672391c59484db13fa2c5c76e8e9e89ab296c50b89d1078e34a43e58e830eb21d345b284d516a618641fd8ad514b6285c4e8866105ee212c33f81e19c8e2ca20aec0d50e42296c50b89d1078e0bec1c989f102ba226c4128bf312f634a43e58e830eb61d340f084d5967219ec77841e196ca18641fd8ad507fa296c50b89d313a2198417b8637109620c433f8889165224ac2dc860f0c26048c22a815700820eb40f0827a85ef2c5c76986131dba34b40ee82f682bb1c841fd8ad50cc20f1c17d86ad0636033c26a896f0b3a19dc5948b77162e03fc0ae459d85f60c6c06783fb15aa2ce44238b1701fe2a040ee8e511652136e2b5895489ab38dc1fd8ad514b6285c4e88661078e0bec69487cb11c61d6c40c8e1d123219ec33f8639165203fc76a40d5878e0bec3568b6b1426273452b83630e3638ec72d896112be30d463388b917ee34a43e588e30a0e20e44a2876301aa12161d4872f0fc103564b08c351a520f1c3e5850718ce0d8c47188b907fe387433d8ea3122d02f664183c705f637ac05e859d0e42274452d80d50fc6260c4c08823186a22e469487cb1d060eac3ad874d030620c443184db06c22a042e785db16522c5c79681af1cf103563908a5b142e274426a8361150217942e785db16062ca458b856b01aa260c4c08823186a169c2448f0081ab12142b583fb0fbe1e2c7748f0101aa25d463f8d9e89ab1c843db8857078e0bec58b84d501fe))))) (q (q (q (ReplayFast.packedGroup 6 0x146423f490d8cee1f7a466c5df01e91a9e0ca81768333001402180411d520d340028ea90fea255c3ff89591002256c01183eb012e01040228099013625944e1890f084e06643ec8619119a34e44a98783172a260c47f882318a2243435386670b820c9c4b680cf0ae632f4673896b01e224a2656c2a9051523361f58ea90649066675483eb064a001475487ff12b20fac04c88cd056a0c9c73e8915042a0e8c14a8199087d270e0028ea90fea255c3ff89591002256c01183eb119a22dc19389c3130623fc65687d91b022f640c983a31d1d32b600280cf012e233430c819f18a224340bc83bd0552195c78a896a98a300144668bad042e353a4e1c005012e233465687d9033e3b144a98c5107ea1f843c489c298a3001462883b71d5605e2762c005119a1e0c67087e10cce0fd448683b71d570aa45d64cad9b0232b43c189529d531ffc4ac802306fe1c844884e8f9cfa24520cdc19b015d34c61bf8d309cfb1c4c0114d8180461d9c6c04e01864e0cac1c3821a9b03353c3ff89589a9f1c4c48a4cad800a02646e38cac99d7079c1194ce58cda1ad24e1c6d112391abe2d6852f0b5500ce1b984071ac500c60fe82fd063900be1b9834e802b1abc5ed4013838204a2008c67719c1001601889c3005e001400a8013002200ca671c48b18f315cc33185a698a712ac2e0403386ee25641b9871b122100be01780329883208c74d4033802a004c00889110062270c38b8022805f00c44e18005005e005400980110066099c01182411d55274e2b989d293b71e3c3f0499181fa26424e9c6770b55273e07e8c78938f19dc3f149bf8ae6198c2d549b78c5a20224d9c6ff004526be3cf86990fe124ae0eb81ad835606b43f142db86ea04746464035823a173c49540318062274c3ff803480e70b6c126407185ba093201ac071006a01cc01986eb13571b2c3bd49a7860a15c446749a38e9236224cdc1071cf1265631287cc931f15b43128584927318b469448a3850e0efa2f3c87904090ce6143841f077d07fe0ff8ec4858f1e0c3f042c38fc631a434142278cc6339a002c0150026004401889d3000a0b1a012c56d196619dc67140058026004400a80050062274c4d38f3713b600944b58ce50026004400a803317e224e44018d4f0bc224a41ab89bf0b8e26dc33681070bba26bc17c8619044e314c4884227805e0054009801100660e34133802304460ce467f40258062274c01289b280df08a42458dac804b004c00880150066001401889d317e224e41618929134e0d5c11389c30afa1f1c79b89db00de01cc356862d0cbe179c4b688a3004a25242e88ea891473cdc4ed8015002601cc00886610cce243430786cb0c2613c4439853f0b8100963168013002200540198bf112720be44ca898f004a228c5fb8b9f1b7a1f7c6df899b124630d441986cb12a5266e67f89ce914718b401a803312de36043e445e78cda3a52161c0130022005401980050062274c5f889391e6e276c4d382f9131e04c416189bf0c5a179c2ea89b70ad619b47188dbd110a10044aa88fb124238042c245e780623cbc4e94339867e2e7c49042278026004400a803113a6089c4cd83391d6226ba161c5e705850ce62f482c31d51089e4d380130022005401980050062274c5f889391e6e276c4d189c71882244411387530da2254a113c2f906ae036c100831d11362e7c081889f12ea228c6388bf7132a263c01289ab1312272c3e48227079e18b431a8819174e21bc5c681d7067231a2620c0db06ae0be44ca898f005e00540098025002200cc1c682670446008c3ac89cb079e0f344d5831d03fa31043e4897511fe3a3c2c24c418c5a26ce40189be9357005400980111136227c5cf8975067e1f2407e81070c5a18944b689bf121a173449549a38dfe273a4b1c78317991a963c8883c836f100c19e81b70fc518e605c8160846b0f3473e41038806040c19e40b78f8233ac2d6404b8cce1f8c30083f502ae0ee2018c015002600446204005934e3cdc4d5804b0c721a944cd89db002a004c008895912ba3c8c49c8359000a00c440089be80630fec4ca898f004a1f044b0895f11722fdc5cf88851b761f8463480b6800b004c00880151e4624e41ac89db07f60c04018802f12d6268c4df8005071608d419e80fd02a217243e08963136d268e0088015002625ac2ed89b28d4b0054009801112b225744d1896b0d4a26fc3288ce493470044009801512ba3c8c00a80130022256449c89db01b60d7c1fd8301132a263c0128caf12c2257c6338bf7173e0c7450687e118d20cf419d81e3036e36fc79f8b8c8d4b276c01a8031002a004c0088f23127232bc4af8bf7141a199c79c46398022004c00a804b058f1ffc4ae42c3871e18e2025c9ab1e6e269c161804b13460b1c78d89d2858f269c79b804b1346276c35283fb060226544c787c112c2257c6358c3511722fdc5cf87e1141a31a419e833b1b7e06dc0478891058d1ac631a87c8858f0c041fd829b00620054009801100660ca4195837f078224443e583a9044a035413d404b8d5a276c00a801300220b1c4018959078e0fec1808995131e00946c487c112c2257c61a8c6711722fdc694829b0fc228346348f0f11c6141c0258ef88c7300c40178638858f00c4017835306ae0d644cd89d30bce18e2161cf3713b626ac4d383fb0602) (q (ReplayFast.packedGroup 6 0x1d3455b50158396070c309501387ea2212808c49d0b71403e1af8aa48c7318142ff81b30c71403609080968ec3071c066406d8c5a19b4677856b130626044c388ff104630d46958809197a169c3e487cd19ca119c0c584910ec201b2805c981172940261fd83010685401e68e87c8a00b37ac55350038dfe2ae2800c1cb06953ffe11e8c989ffb39c435b4ffb8476099a7fcc12102e203327fbc5cd0b713fd61fd87e9919e26043f44ee99a3a2402110c1eb1dd2088214ec29d0f713fce5fb88930fc61f7c2ff82cd0a5a1e627f8c3011fcd3fbe553830115493fb628684f09fd7198c35a4fe98ad63f9e75987c89fcb2bac57286ff15cd3f8e30b860f032e05da7f0c0750cbd3f7e575875915c93f7606581769fb71c0c37f8b009fb32ae455a870915511cbe03480170e5d36be6d78b0d0c4a2cba7ebc11701f205527eac285076d3f4e28486170c1e065c7e8c5130cbd142629b85090acd3f3e45386170c1e065c28b865e9f9b08f41a44fcb85be1eaa4aec0690032006c00b895c9f9312bc7e3c4cd099e14442404fc588b613327e1c04f04d53f0616e8d809f7f04942dd4d8180d236027decdaf0f910186128806085ef0d9417b405f8fb6017a01bc30b006d29961ab8a648f5301a40c9807a8f4f1e9c05087a89c13385470448c7879e231a030c7db00c131fe01e8c7e80bf0c2c02f40378fb600da699c0a71a65392e4e28e4a9c0f11247034ed586e63b525bbc44516ed3d8629f8f609ebb1b8c7ae4cad83da32b2439c0cb10e53eee266853909a13ee60348019002e006c48e40138196004a7dbca9f04822d72643c069190d360600c8d809f6b2c645ba8e9b16553ece2c481f708b61baa7d8c47b0b353ebe1b584130691307e60f85829f5b0c044674fab87f637ca7d4c3c11f4f033c1934fa5803a083c6284fa39d6e38727d0c6670c3e1ad27cfc41d06913e7633685af17de22127cdc11d06de0d327ccc01d01e93e5e2e984d0979f25d45e78978873f18b41cf4f95878e272a7c9c0db06ae0c6a7c8c67118a93e3e078838506513e364ba8c6b195d3e2e1e387ca9f1308547c3c37f06493e162f083910f8916962d28ce69f0715ac40e4f8183da086a7bfc3e10fb13df62ef85969ef708e41a44f79803a03e27bbc3850bbe03c46ea4f75803a07ac6284f7385f20cfa7b8c41319313dbe467890892f70f244bd4f6d803e03d2362c66d0ad618b43624f699b561f22280c5070a021af27b3c1eb04353d8e135826903d6087a7b0c45509553b8e3308e2998161f7a686c2f90635341e2b98677195533663148627174d2f163f18a61836a16aa52ec2351751296631b87cc94ab18d4231858294a303f46244a4d8f1a375a082c1050d0216aa524c3731ac5219640a8bf710c929063cb87e0947b323c4c74a398eb21b7a516c625111d28a607b832a944b13bc3074a11809a0502034c06914b104de19480c718a102ce2b68e288163074435b40ad88ae12ba04ac1750779024e3af87c880db3b8c2ae406980d2336452e406b826e1ada034c0b3015a0254034806b0162293436486cb0d9a29545128a391e0617442f18a3d148212bc524856b0996116c52c806d14221fcc53080918c5a1902036c0b1149a1b243658a55144a28e405980ad0d9a025403585d1095e132c52c845b148201a47818a3d0ad6178c524806d09e2024c048860f148a186c7b086418e9a1902512c0b1149a1b24528870914b11b7e31287c88163296436e806b016602c4056806d0dfe1c5438b8a51147228a43688d070bd217745208a25147a3da426586df0df2036c1348387145901ae03480b3016202b4035806d1ece28f42c9859708a629647b18a4d08fe343436a8bc501d6133c10f86f904ca1c5c5144d0d94a229647b18d0c9ecf29647b18a4d1ece1c5451c4f6b8c5a349a7b3c06d0afa3d8c7b38f6988a612027b3c0b3015a13427b1cf6314b13d960ba86149ec71f143648a510d9e02cc05880ad01261c2451c84d10dce1c2c514837b049e09927b0c7ff14c13d7e229847e9ebb114c4e14f5b919e22a45dc4f598ae638344e34f5782aa054c063812e9eab157435d4f5381e2165a227c4cf089e13427a8c4071e9e064c5cb4f4f86d60c9a7a6c3e1076d3cfe3a587328b4b1eec2d24f398b0a0c343e04073869a01cc1a54f37803e03da799c3251e5f0f741ef807a9e4719b43ef85a70a62125277ac2bf1de93c6e3e487cd0eb60f2c4184f0f87b205b40d14ecf908a261a762c69702e2184a755c5c70b253aa628d81a100f539362bc8e4c832306440bc4dfb917e17fc26a87e30a5a06c405c817f059a20dc4208869101e058418388ce9463181c2ff81b1030637ea463c3c7079a101446388308a9f38f435a86b70a9e061c5d449659462006400b801b12c939ce38389478d922b3a3b1c067128e1d8a731ce630c2524a651280190036005c4944e3785f233a26f6c5570c5633924ebc19d01e9209659189d715bd021e2218086800b00144124c4d800a3132397c0050e5d0e8e00283a29b37001471b484b800a212a12bc00504ad36060028e728133001404c4a05800a281204bc005012d010600280408137001404d4043800a010a6a9c0051b35011600280449a9f00146f64657800a195a628c0051aa530360028c0c975b00145d64bc3800a2f0a03dc00500f52e760028b9c9387) (ReplayFast.packedGroup 6 0x45560e59154a2df21cc2df516d95a21d34569516b95da34a455d51698c8601ea8b3caf516461c245935139a2c644e43e45165963215ac59551639a52458655c8d27156d457e195832506de03da213c09f084d45761b68328a2b72b7c0838a6ca2b32b7458d805f1555455e83b8326884f02842135155813e070c4838616a2a70c0482851519e5e0caa87ad0f516dd453e4c087e0a29b2b341af8a7888a32eec228860ea297005c2a08f64a1572bb45b28b7116d642ac55d5149a0ee33b28a3c42d057144f6884856b227945163e6862d162636c458a51438b8216e42ea887298770ddc61d445f88be2afa859caed16ca2dac55d82fb0e9a42ca8a0caed16e6017c55d4825958e2094548513fa0ee0caa89ec74d164944ee5818b5d0e122daa4ccc001133144e6574874d15d544de5b4874d16dd44d68818adf19ce29b2899ce0d13b544be8978fd900be44c656d8ae70e122baa897cdeb15e12f765ee89a888a3241c228809aa25b2b641ac8abea2570dac4cb51298d26006c00b8d52a24f2bac7ca8ab8a24b2b9457691238e262baa890c385064d087610e82b8a23f005c011511d96ae2c1c38a8b6ea2372d5c5b791198e262dca887c0c9221d024658b8b71165215ac048511793ea1f2a037cb5b153a2c045698a7f00de2c9a889c9f522262d5288ac41f08420062889cb670e962db2888c7e30fc243c43c490f69fcb37ac7f2510f832605da886cb5522171c4c5b65109962a15ac5934e439c862a82876d0ed1659441e83b910586d60c92881cadf0ad62b7286bd0d7161d44064c187e2a1ff0e046414eeb9dd62d9287ec62d0b05419e1c39066a1df2c148778b6ca1f70e1c19250f996ea2cac3368b48a1b3436459050f7968219b459150f596ae43ce37f8b60a1e32dbc593866d168943be3848b5ea1db2d2c5838b1b16c218b449350eb96b6122c58050e9960e2dbc3848b60a1cf439c596409181222daa873cb4b136e2c6a048cb65162e02445a350e5965219b45a350e3953a2d4438d8b6aa1c30bd415c50df87b61f6286ecb6d16e2436e3898b54a1b319b459f50d78c5a2cfa86ac32506560e1407b505d9652417459050d395862b4c3848acea1a32aec867cab9219b1c4c5594b9197220cea865c2a3175126ce4d98914a193071c0e083bea18f0704065812ea18b2d7c3128b32a1870fdc1fc8b8ca18308541bf832c92af00644ab45a5921222a42d250bf9cc6241c30a4edb8b36033c76d50bd84123fea184c30912a91e6e3cd87f0824304842e050bb84220cb2823c5b90b76129c08d872e9c2f03c4823415b82b6385a453c8a7099542de34f90b6a17335141d3869f0d3a1cba85bc69d1b013c2e7858a94a16b1b4c04d50b3878e3e2c78483aaa163218c0b050ada15a0efa857c61b196142b616a8350a1570f1c6d850118b8a4042854c23d06a11b0611e834e8d7f1b0435f85929be3006c2518df0a09b1e8c82650a7894a0112852c351203a422a851c373186d428620383b8a13f048c8454957802e006c4ab509d8246170284dc411190e0dac207872f069942661b68d62a12f12942538017008925b600d8017003225b284ac36d186d095e12482570b81332e30c8ccaa1271c8454c50918f3e1fc2847c36d1f99423603d847d0b25422e36a86d30081314662880f700ea086a844cc3510b1421e2ed90250b2d42161248423069137c66f885c0a10712742df508196c21b245ab507f883a1fc2645cc8b0d7141f62b58ce885a30b4414a46a58f261a9283dc375191941e63128604a0ef0fa41f3807aa0eb15b430d8ca4a0e7184c307816d09d201ea838c5c70b7141be1f18dc8a0db1774835c37b0f8941a61208f70a0cf08241924ef18ffe2caa66cc983130220fc41d839b87361cd226dc96112be30d45fb8ef719b23bc43c584da9de30ffc7418ef1107a3c6a66cc95f17ee3bdc4b08c351d061f8c634867d107a2e3466c8f1aa0cb1c1c5915063877a070c0bc506187b20f5c03d43e587ca0f8c03d505f89b22ea282ec713164d416e20383488f331f846348798a0b303947be5057a0ae2a5c3878b4ca0af1c0438d8a98a0ab2d5438d8aa09d532d1c30d8b3880d301a47544f3380d23cca626c06918990e8e03483a29b3701a46cd484b80d2212a12bc06904ad00660348018802f01a400b401b80d2006a6f8c0691be1195e0348656981b01a46064bad80d22eb2175c06905d52f0e0348bc280a301a4028405380d2014a03dc06900f52e760348b9ca0a70a8c79650518ad6372e6e587c0a09f15bc2b88b90a09b127c37e504b80d2360400b801b0032011437e4cf786f233da824c0690c92191403d50478b921662822c36f0009056641a81591081410e159821ea0831b5436989588aff1b342bf503f856a0caa611c0690036308a678c0690d321a6c678503d8a32146c2cd503b9816271a797c0691e5d00160348005190540e60768381064d40de316890092231b4c36a8910a06b01a426584c70bd20142819c5b90b82174c0934ef380d2006c77950318a8640be30b8beb0c1e40b60cb8fdca0572b3c56a90298e0e2b4a813c0c7024d37360e58dcc8903007c00e848100f2087a812c0690c9e194c03d490f80d2006400b801b121d408e3a386d905ae0a2a810c7091571407e3368cdaa03b048c1a8501b803e04a280cc7a50fe13f760e08fdca02f))) (q (ReplayFast.packedGroup 6 0x1cc36b91a8a307460c56e52df8b723d8481652dd965a1e3c59252db96261e3c58d52d986aa2aea816c60f205a185a96bc21305714b5620a841718453fa63168fe89cef39dc59452d3a2124a3c55c52d18a8613c2967c07709e1457610a915ca59b191c9545123a2462b920bbc09f003e13ac0bb8616a597065403d522da45a164a964cac5154a32c453552c7975a1f5c10891c6a58b0dbc09452c3813e02743d550318a8e40c269ec0cb1a7a185c2868612a5833f8430952bfa3722ab295ec4130fe106f60de81c702a5455e1bf9156a5772d6c5a691e51a414ae68848fad15a54ade17a843ea56b146c30752b3884248bc04b52138a1a185a6f9cadd242637cc5624825904a2a441ae8ac6921f3c641e3890ea563184c2cd81c3221d4aa69548612a55f006400d89149db70be476d52298c1248a2956cfef16cd335e8bb801b19ad489691284f0a5571b6404c52a9a21e166a922c07524894a9e08b80409c13382473c52a58ad63882417c82f11ad4a8e553836514d94a8616a81f1049d38867028e20a53f177c2c9529d973a1f6294dc3f51e994a662b384c8a52f339c56c52958dfe2d1248dc5b909320dcc4f28f7b23e118ee033891b0c7509860518260a5271bfc58a52918dfe2c9a1a7c373080e0d3a7a9c5df1ea50c264188e570612201a16bc2d707714a3e17d8954a51b09f41db528b8ad62b124f8c01b13e14a2614183bca50f0dcc942cf7b250727948e5528195ea19b457c527f8156029c35e527d880e49ee83092609f4725ec7d1527987ba465293bc09b09e10a0610382810571256e4b5862d12b51d869178761002d49d610882b8a4e705cc938c2ab246d49be0ba922f18860efc34b8287002d49b6126834ea0e741248394ef3802e3bca935cc4d0fb149a641e92678d764996479855ca4c30ee41db816d24c1498e1b5849d0932426c4f29184a4c30a0c03d525f8a0a1f2252cc3cf14b1024e31880929f030aa47c0525d8c6e3c4c3e6452b8a563d222d0c52f0b42112c249522d8b36177c6964cd993023364916525b8ab22c1a92cc0eb0b35495e5758b9515a549564a08984a4a718dc31a88309707177c5c15251822a0102927d16d06ba2a743a68a9aa49b2b9c3878a8aa49748dc824885aa4932aa41ac8ac2a48f2aac1ac8ac4a48b03cc9195243878e0bec1d4524186c60d9c53451dd8c7a477291fc3c7193d48f683090a0a47745d43f0523987ae0ab41db5237a092184a913caf30c5a2be25ccd227173148d60b98018919323243f05233a092166a918c6130c1e05b4273807a846f08dc6c0522f82ea2eec15583b90c2e41248b481a10a1a197a466c59b119a164a916cc351b61308e00b8c22a2d318fc8b44c5380361cbc6294299879a0a62915c3cd0f99488600e8175177603ac9108645042e4542911d09d244548a61559048a44f13ac04d522589d6006a7f0c0791fc1488e90e85c0a443185c2868f2f243f0ee41de82d70519487636686cf0081486e1c18996a43343645ab51e1a3c2308a90bc01b02e6185a90acb0d0ab22bca909ca8f04522b12908c2110651481e8a882a9240d080602280410b7d005654e8b6d16a22bac55c8a7f04020d8400a520fa0c20eea906cadb15c62b744938ae6a3eb47d45b64f8784223e1a2a4c5490f59482e565862d158947d6582871516a93fbe8fa8b428d4f1a9c7f75209962e15ac59452079e5e0eda8e6c3d704fa4732902c9250d6d34d655c8b27162a47ec5698e9514fd18363068d34a40715ac7125201a2ea1f7a8ffc2f915a61c5c54451fda2ea3472685c74d1a1636c28fdd1e3162947e614483bea3ef0f5487f51f58c5a2c4a8f9cb5b16222d648d3864094530f5448b8a2894130284504428b85161d1a8f8c0990136025c4d951ef8dfe2b928f6c249069133f602f8ab9156a2a1c5348aa504521e241ad83fb19fa2e528f5d187217e241c8f4c09f221d479e1b8832903de265a037c06f157147968d38b10a35f46bc59551e396da18b45a251a7a34e2d7a8f0c9490e3e008a8efc1071c4d47762ed8f52a3b73604397834e9f0f41dc7c351d19432474457451d995d6017c55c51d78196010280bd0171571475687b919ea3a72bbc571862d15b943968728b7290cf219c58d51a1a3421f7a8e8cce115d5473e0779086a39b0bc415c51cb8082010c01751c995c619b456f51c786da0c928e2c4ed0d0e183a8e1c3a90362058a8e0cb2319ce29ea8dfcb2519ce29f28decb0d163e2ac46258a76a3770eb41d582c504f546e656f91af1a5146de3a68edca36b2b0c6558acea3670c0467451ada35a2b728d8ce15148d46be58f862d161146b61e38aaaa3570c0456a5135a26a2b028d4c0c70081469e3168b40a34b0d641b28a6aa3472b945ca8acca343467c3c48ad3141a2baa8cfcae7141a2b3a4d9c0171f7200644d9519d95a62ae41ac831aa3372bac6948ab8a3331d647c551978fe24644307519584220c928c9cacd0dfe2b4a8c8c543120d463e1e383aca31b16f40638d52a31716f48c4c1230db201028c3c60f038a18527f7d10f0655352e6a58feea30b0d2c1a4804104861cba8c1c3fb1589460685f8049038b0714887517f84920d428becaef07f62b5a8bdc28f05c145e647a847f0a2e183a8bbc01702ed45d68ba87890f062d628bacb5b0f1e2d8a8b9c383064d45c656683591565) (q (ReplayFast.packedGroup 6 0x46e63858a908613213445992dd07060c2498293410ee64d0c99e8b4123722d129a1c6cb22e94d061c192dd0ad61fe436591751a9a4cf45a18ae316821d341c18cd922220fd46178137042a4cfe3858a94a67b15ac3168cbb2677260c4c088ff107630d468dcd1b177935365a291fb21e2353453f53058612213445992dd07061fe49408ecb260a2b8c8e9866d266b361c90653058612213496e856b260a2d045679331860238344c95305909a1fe496e83091d964a04098856b0f124cc44c18981130e23fc4118c351a564b6c9828acaa3731c2457c4ecb95d646e45ad4309909a4b743fc8af11d960c1c3b990e8860f2d2c3168b6f14c6287c4ec8b610ad62a14365932d16d244dc97b83071a4e19044ba897712de23fc4a08cbd0e661cd406c84f7088a09cc18452dd8ff24b7458d533380e64cae216930d842a471a96ecb11162a1e245848b0d0cda1f7c4c0883f186a27dc51d89b115ba3b643658b130e9a1cd413b8cd9199f15dc66752db9d0618b433688df1d6e3822940c56b25022b9c5718aeb158229b433687891b1e1f7a940c56b25022d0456790f723822fbc4c95281a3721e249988983130e34ac718830114d62b2c905923f8cda3ff28dcc56b15a643c41808ed19c4a3b4280fc70b151d3b2e42687f915e22c6c56c830126653a7696d8b6091671fe440188b315de2d7c58c891b157922ce91f87f906ee1f14401832f0f7e3a745918b09235e2b7c5938a3f13f62c7c55691b9165a0bec1e3878912ea25bc4bc806111fe227c4998bf71a5644446dd87df1dee3a04790883d108222cc46d8ecb02621dcc1b48af51cea156469986bc9d9727ec4da8b090bd629cc25880db19620c7c2d08e8903c61bca74ed23f0ff2200c74e87731d962ad45558ab1157e2ae4554856b203d3b2e426923f10061fe474e877325ba4cac7658ae323a64c345754ecba50247945a08b5b21ee3b2c57e5281a5ba1b2c17d9175266a1c24940532b95e20bec99952dda6562b7274ec7f910064b745558ab1157e29a474e862d0cda353296ec7f910064b745738add15c6474c8818af115d629b43368cb10f121fba96ec84d0ff2200c17d932b26661b2c96e5339886609a296ed33905f645d496e9334a673479499b8a7aa5bb15ac1e382fb25ba4cdc7f78eb31b614cde6948c8f991e32ca99acb451c6232ea96eca7725ba29f2999c6cb26594cae1e38b11161a2c6c58a866d0f121f7c4c08c3526531b2c8a2523f900648fc5778b5f16322af43fc891ba602246a91fc84d0ff21b2c91f53278f124c9a96dc709160d48fe6a5923f26522b9a91fd2db247e2c8a96dd2db16224cac5a052dba6662c3458d8aab162a2c4c96d8cbb078e22746d853338ad64cb48ba8e0d266332ec997cb9515954cb65a591371fd14cae5b08acf1c62264a994cae315be440c5788ae925bb19b4712523fa35e2b1c5568b2d25ba48fa993c3011c1a2e52992c0e3064d0e261c487c4a63f0e246c3531d8722361a426c80310994c16180883aa54b120c2a684c6909b1fe44265295a63e2d7a426ca51109a3a2e59f9295168129461c1838d1fc921364268b5f16222d348f28b5b0eb24aec4ba88ff104625bc5fb89791a56294455a8ae705f647541e3889f16c2293c50589c51b763bdc0018a7b01b63a0418f8b8d040607f474551d59fd22c8a528cb5b14a21f142e8871515f929465b08a5123a92136426932292372dd459590f925492136982931d00064ba48f792930c5a213448d878913ba1bfc44e92f89237352c55c8ad314fe466c1e3835701b60b9a426c59f1fca0cbc48d884d0dfe4c0a48dc5d10b7616e448d8125093a126420789b2a63b47bc98e8b1b16de2d5c5968abf0eb20bec7f4531d924e361c949862d23de4c8494886ff0cda2ae453f919b137239c44ba5305a60a4c74991cb55263f1bfc5b653058f8a1744982531da3de4ba4949931d26424a4437f92e3263e19b44e68a5700da444490083f5144a1b641a58613019647c2990c62d25fe2c8453c90d91a994c7e8f792e925264a4437f866d139a295c036911124020fd497286d90dae0d2c8d4902d0a1a455a98ed2e91b0e249a949d293161d4c6e064819301ed15562aa8ba8977b1eec5de8326a6331c4454b52eda5da2d6a98bc01f25a2185a940cadb15ea4a0495253159bd62b9a989cbe30b054c4615a8324a61f2d7c58892bb12ea25bc4118bf714a32d045b08b2322223a6c1fa8a50a61b19b4906530b8e2a2c1a426cb1516a22c048fd884d1572466c23280db12ea23fc2c453098c26183c7b09142a60f47645b752eda5da2d42982cfdb16a24c0e3848afaa6032db43c48b74a5ff2d443c48b56a5fb146c3be52fb812e026c04c8cd6a4234964075921120914a66022809b25314be68d18b56a5ef45d43c08b68a5eb18f42ec8592a23f006488f52f3913a3332978c12d01994bbe8d48996a5db1c0c58052eb964e2c5465a8b44a55f005c95752e996ae1bfc5b751efa3de2baa493d2e915f62d445878b3f21ae43644938b20a5d31f6c94892930dfe478c58090f119dd4b9e5a88b4f167e435c5908da79b4e3342972d2e125c627045a88b0f167e435c86c8b21159a1e242b58a0d200e327c4c189870eba0f2c4118d2b19ce3822971c7db25224a4c37f89cd14ae2d148788ad300da283296fd2df0b754b861b886d923ce) (ReplayFast.packedGroup 6 0x2dcc5948b5d162e15ac576891b157612e48728b4716f204341f586cb16d6480466d8983160633e44118e9b01fa0cec1b583250d9e0854039433b96ba169c2478a5b13a22b5418083fb19ce1c2c5df833b15022a7c1a98927809e4d1a086cb170ad62d745b8885f0c5a2b541b58d1513024d64086485f8602383a16ec30712362aec5948b17168e2de43fa8b710c5a15ac5ae885f15aa104c622836b069203f468a89090b5616b4330848b257a2c0c36782dd049a08548e3804f026d217e58b8b4715da2de43fa8b710c5a15ac180895512de2dac693810c860f246c1848661060e2d045888b23156a15ac3ff8b5f0ff22d8442f8cad261d217e5738acf1c36467a183c3090cc2346c1c187ff0ff20c1c56f8add15d62bbc8e9912915e248348f7892725010c1e3ff87f9061219846cf830716922dd45b693010fbe260c4118fb501fa312437f8b550e164cac550430786121ffc3308307165a2c9c8d792910f122c8498287de860f385418486610ad6217c1838927139e32b61c193432679249e3ff931f26810c1e7fe931f060d217e70a87ff0612198474592e9124e32b442f92e52402444c9794cad9c2a1ffc74592e906121ebc504838326421bfc4e68a571a9a01b48ba911125ca1b641fa8c490dae072439791a9002604dc2a091570c2a32b428d87469c2b4b749494d9f8ffe1fe418486611b3e2cac58c8b4916ea2db49808ad722fa15ac3ef888713062c144118ce71506217c8b34d9f8ff21ffc6cf8b2d164e46bc5639291268a2c826cfc7f90612198470a92dd0ad6367c7fe8ecb0f12336c3ef8e1b15853ff68768b6e9b3f367c98f92809de30c045654d9f8ad64c7c6cf4e159d164ba49719293159a15ac9984d9f95b2331c5424d1b861219845538aad15622ae43fc8abf0f121f7c4c18981130e30d469587ff104623fc5558abd25b618b47fe4c419882260a68acc01186a346c4674c079a2a33fa5bdc215026d246e5bd866112362c5c5948b5d15da15ac603868b0d0e1a246118b7316d61e24993805f0fbe2b5476a898301fa367a603c91b23011b061bc86c09237200c48d49cf968a336c57c491b96f6198448d8a0b16822c444e28b2315ce15ac17d87f916c2381441d87bd124626044ba8c0725321ffc8d38e1516bd246e5bd866106161fe448d8b2d164e1e243ef8981186a4afc778491b8ff21984994891b139e0e3c3ff912995d6474c99a49cf95e229b43ff8ae30ad6474c4e7491ba6521fe433087ff0ad6246c9b88b4522522d2a994c7f90cc22b7458a8b0d16361e243ef8981186a1ffc9498b19078e4ca29b8c56b1e21273e6588e9511f62b045fb881506ee22144e78e78a6df32cc5425297a52e2a129b3c01700364d9a9b6c7f315dd217e2f4804f1bde1aa40e481bf10bd4dae00b801b003225229b3c01912d54d8628a856696f74d84400830916f62d4c57682fb16522c5c2b5895512de1b2c9b3536985ea084c9ad5367861642aa9b2c2b30dd52dee1848b7aa6c711e403d45258a6614943dc53618612460658b918115d94a6606e862f0b0946065a38b290ad62d747888b7116d61fd45b990e522531e247104dfb8ada37ea419c793106533663a68cd89fcb1f6c7f24f1b9d063c6a888c7db22210886110821ea0f3191c8c050398d2e44a27a8c3e920713c7e2b6907887bf0f7c7a84b91867a042c0848b909c2b385478f4dfb805237ea2a7ce150a9d1d860ba8760a38f0dac8e3522d807e4a62110c0a3044112e624884b8a40f191c9165181a30214aa4d9c01b136501861858060a3d701e490345918b2247aa89ec57d22793fae30d8feaa05f1a548174f9585f63e5297bc6ed25ed463e17d918ea297452c5dd535f8ada42ba295c6470b2513de27b852aa6bb0dac5f44f4989ee3d220c8c1bb032101a615b80689e230bec3168f10a6b70e2c7e153598cda35e29abc0b923750c263ff8308a6ab032c90e4e1fa2122c9c53f90f11c3d47068e08acea6a7143c3bc53518a7e133a9a6c6ff14f1364e6c98b08a507048c90e430990060c226b7c70b1515213667d8e26861335bc184884d0f864b7a426c309109a17442dd85b9093a1b2c69e921c9adf0c2468190ef0612213494187f91a0643a48ba8d6f0f8a1754029934d15ce47945ad8b5915fa349c4b78bf70e462e5454c91c7159d4d36184884d1ade1f142ea8d0300a64d349a491c7842a471c9a7c43904d54d363e285d51a06014c9a39349a6924d2e388870915394d26580870b15194d1e3678215266709ac13382f3049d35be1848d0321de0c2442687f91a064a0c3e285d50b3e35bc6c38b4119021c245a24d879b0e44c2941c6cb1099361e316805321d23f648ba9139078e0bec4ba896f193e227c5fb90d31ad6036c18f81f700be1f8413383f504721b349414d6f9ade0c226b6cd6d162122ce13b8cc08613200c42688b307061b3c3fc830916be2c645a48b2b16da2dd487c93010ad61f7c66d8983160a208c7da80fd1b0e2b5c9998c489b0f2c642b58ce71b0e2a0a8b3c70b15410c2642688b307061fe496e8309164646bc56f8b27165a4d1456387c5268e1dcc8b35347965a2c8c5938789163e27ec51f89b50dba17cc2f586cb09622c943a68d2712ee25bc4bc894117ee34ac399873522223a045e982771e423a2432053458f122b7c5ca9305930230d469386cb1649)))) (q (q (ReplayFast.packedGroup 6 0x198436b91f11fb618b46b987cd0f920f043a48327064a039c1088ddd00f610fc27482df20453f6e5af8fdb16a9115e02e810106121a4c2ea84569b731b2c3ff812502020c243308db91fab2ad48018ab29b733a2c8c091f50c5a35cc93d8d2923dd35ce4b7897917ee34ac8d086b524b62dba22bc6d709561b6496d412580ba040418486970d260ddc36589b3081e27946dc91ca8203017493786970d2604942e8845702024bac67989b308121f1421b838f1faa35ca8fed1fd0f914bae2e88d030d9e3d1c6b98175002e4ba621b82d6a4df017409285d108ae04047a388c6824b049487a4ba99392283c5298ba8a42f27045038a4b1751247628d877a8ec3011402085c088af01743ff84570ec2247434b85d102021b647a38d728ec317442dc85bb093a126436c8201235249bc2048760923b1a5c349926f0812005a22bc7ff0d96017422b86930d2e1b6490b44578d961ffc36c8456824b01741c6812517aa340c906412580ba0e3468181250d261a5c90687c50d9e17542da86cd123a05d400b82d7019a0f6407d52e5957a2b5c17c92e4923b2474011870912914b9655e8ad715064aae1ab8d00a42f26cc204926f23971b5c8f84de78e2a2c12093d36b1f721c24011412580ba0e346818101024a483402e838d1a064c243ff87c50d9e17540298127081210cc629c24f04d1049e02e86cf1fc248bc61281270b824aac0224c25813e02740b98097242e0a34286920e824b01743ff8101071a340c9848fe10db2049436580531bcd115e02e8101255647c49378175081610246218c52824b322402e4101880e04941bb805d1c7201441a489e5191a48740f9810108ae48342e88fcc824b01741bb8c8d024a101c4f28349184a369c7bd8d81239613ac25186170c1e05b43ff865f0a26152c36b87a6880b04741be84051c714b8e11e8268a5bb44cc2da87c485af0b5c1de52ab88b2115c95552db9aa6045c2de52bf824a1cba6b9cd53024e35ca95dc7cd0f964ab43a990d6a557450c30b4de7843e4cca612c37b1b4e379c1bd8da7184940e603388d708d5231e2dc85bb118e127481c475f8b7216ec7b0875ea52b133c26685110acd4a469838deb1ade4c5293dd2bb16bd47961c39346a3ab2cfc5a2871515f144ce5f08c87189143d69a48b5b15321c8c57e503990e63fb630b8fed0c25309634986970b6a36046124fcd899a114c7e34de78d261a5c00c90389b4f10647e64c898722000a465c6bb191235e2463c5b90b7611543afc8730c2d1016643834c82030104021834c80bb1fe402e8101073f2c849488b22820301743df810d073e2f54080439f80ba1ffc58491af0f7e04341cf8aac85cf0b9c3e6439f963e2cb43ff8b2b164627ec51f89b507262c9c3658b250e9a1c24693897512ee25bc499894117ee379c6709111058a19cc3388841011e236c465840505f2255482785a118dd040694a8a9080db2f1c7c0405d8ff201b41c187bf021a0f5419380cf02021ffc02e8253a3023a2c5a68b5b16be47943ac839f19790176080806d23023a2c1c187bf021a0f5419380cf06160e4c129862d197a23ec60088ff17ee20544918975060e1bfc3e4875f21e225d431687cd0f9239e48d8805d1a86414a183cb5725fe32ea129c7ff02024c8a036c7f9020201b43ff911304a63a2c8c091330c5a1f244b78bf71b4e4ba2036c7f902021ffc745918122661efc08688c721ea01b455a8b4d16b62b3c17c875923a901b68c9927b16a22ae452b89cd00da0c1c65d527b8f121bfc65d8ab305f238c2463ce8b07260cbc2038377191a49ec07e84f321ea18b43368e9b1212208c6008c35124a260c6a18c4f199a1f348d886b71976221482981ad059a231a899d17d02031fe408087bf021a2f54899901fa03e2c42899c7ff0f7e04340808bd507060f5419386cb1b3e033c129913322cf4cfc5a251338c5a32f447d88ff17ee25d43e491371b4f19b49004d9f96be459c5b64d1b8c5a19b43f18baf19792976276861482031fe436587ff0f7e043412981012555094e5a08b5b16c22d645af91e51b4d04063ff86cb02022ac44de8a03148e2d145a58b43169229741298aca94bb1d342b582f92266389441d8fe70806100433f89750c6a18dc52e42538ffe2d0c3df810d080e0ddc64680fd04a61984917921c84a7094c6bc410182022afc5b78b75226e1c24996862d05f21f246cf8975150a23fc65941018ad645d433687df1306260447f8823186a3bb474d8cab0b4e123c080862d228a458465e830f1c610406627866d0ad61b7455e8b671c4a0bf417c81011a362a0a955c777203f407c58a529596461c2c5935293a5d62db2940c305101d4836976920d0e2a3f6c57e520da6062d32410c56b104146069498b10a2fb4a545aa51298d364aca876c07700ea1dea7fecf2f00f605b490f4d4d9a9a01ca765c70b14cd38de7978f33064e085c076807a9c3719ac337881b11de3d243994e1585fa003a5c5cd810e5e2e2c4b24e0f85560a3268dcad70ee62c12080ccb31896040468d4d9f960e1dcc56c482f809a20bc2354d4d822a487268dc62b001d32b617c883a977f18bc0e986b6923710845df4339923605d419c4bbf82e647e404e869b2566273e277921692371b5c95546ef97a6285219dc6d70db2026a183c66d0ad61bbc71b42dd85f23f9a086c30705ba) (q (ReplayFast.packedGroup 6 0x874110859301eb177c07a53ad80a2132a9d5c07708ee2332110c69b0d3208849d4d329002e3ff600c8e7d255d088634d8699083e08849d48f2f272e0edc13e8ffca7531fe410e847724b24e9e5bc93718da64dc2110c22125614e9655b8ab91b622af22cac0e50bbe1652254c43708763d5a110c7f5083e1a6c34c86d3044213c483093a48443444c03c82210daa02640ba8c9105ae0b5416783c1086e355413184a8a74b3d949cb8098a74711dc28792070c29246e48d8c2290b7216c309539fa7224e7a9d0cccf119d3b163e48b5e843b1fe49d08b6b0ff24e84581821d1d894e869c8821d273f2bf438f8b5aa73b0dbc1a553918e0e4e426e8c2f51ba14e6e67692faa73335545e0539780320a1488a83b6a72b0d6461e51b796b22ad45af8359236d4e4e3838b58a7231c34580538f956a0f1c5af538b8e0e4cd638f8afca5631fe45bc4ec58e122d72254cdf71b12415210ec6d10d9212a434a9335043a1e8c3d28ec50c92191466b86d324b6412e0b88fec9d8b4cd425486950c1e23d49548ec524b5087699a84a90d2a35c482586d322f24ac49668619043a412299ac4a90d2a1a243d1894924b51a2634a8cde89531b44364938b0d12191432484a9266a1e8c3d28cd7271a1b4c968538da712185a9c3c71f15f54cd69c586472092186425486890439412e04f9334843b1fc43fc87752702104c20b842d086210cc369904b270e087436a809a843b00744cf821ca70f46549bd910d227225d463593870f814e2e34484a90c1e23d430992a9271305c49c25387a4921c648b853858da61b5404b53838f9244329c0c41520314ba65b68b671e7e2d52254c6990d92305497487a5047e12a437e52e98d361a64974537f9f16448a9bad0b316e11a263688688a68303ac99c5331883e48a2939c3d705e210fa344c6890d924cc434486990d36399c36a86d30d924d047b2809925d11a263648688a3c316cc197907f083a1e8c9398b8a97331b545cc46898d121fe466f87a30b664784309817326d64dd461151e1881a1a243fc8cdf0f4625242d9904923c24df60b982aa8cbb076432e537b96062dac9bcc71516a5478636a801b23c11a2636486888ea72d945a9875316e11a269b986d50d114dde83083b68d131fe4344869b0d32166c2c985ef01ca452c678936b26eb1c649575373881a48a29b8c6d501314dbe4a4934da69a11c401f804525294d362c98645245a159c24d84c6a68b40b42788fed00ee3f729a0c6451ebd4cf611f86fca67345441ee82a907794cd63f881c30da63fb2254c6d309514ace00f8175256604b45dd858d01994cc63699178843b0a4410e532d99fe2aa2995c4230fe14ca634c869b003536e660881750c2e14246dc5323802e006c01f43898bc20e22990d1870b2d4c7e4ba8c35104616946f152cf8bba2ffa22cc8f51eba1d1a07ac59b230e03d422c92ce93af275c1dd531995b63146575872315151eb662889968087011402180990dfa1b443d6530f82e6108498453038ff215a2410cb25255a2082758d2af1d624daa974c7eb2095452e36980988b67107c80c45699b1615a436a86d10b6605cc0e59308940b092437e45b39b161b4436a86d30ad22814349930f008a16cc84b817525d21f12502c8031b161b4436a86d30ad2282450281752296383c3ff842d1fc24c0a987d30f190e0b7c37e530fa61e412c37e8099262b0b54648530f8a920b646488098a61302747074d1f9a3e1f7a982cb272212169a707ce0f077d4c0e14680948ad3200c2b452f3965a2afc56c8a65150947c68f88b14a5db129c7fb527b96364dbc596521396021e0c57f4fcf9cfe2d5a4a4c17512922eea2b4cd8b0ad2028436986d50da2026c0ba8bbb0c2e14343ff8fe10cbe0a340d080949a4b1e0c92a45699b1615a43688fcf24f605d44a4d2131a4915a66c586c90da21b54369927b0c9615a42b38d25007e0114265894885bf0b7c3d652eb8f061d2c92ac73324aa1f82897cb63225e2d3a96ec49f20693f3e6c586d30daa1b247e752db871a08fc1798262a5232d545b68717154125f65a18b2516ce4ab44be528b95ea2be45808cd115fd49ee5dd8d8b0da61b5436886c923962522937c01b00321d8292dc6d30daa1d828f7c71515513f4e55982f915993f3e4a48fcf1fa647ba8f8c78316253a5e74b8b4aa3df011401f84caa3972eec3078451008a00fc28484caa3270dec6b149498daa1b4c01189150e2a2522897c71515fd434e5878b2116ae43647a050038d92362a7edc5430c2e05d46084f9386f6369a6dcc53f098d362e401805c991f323c3e44d878e6a2d8a6b9c6cd0d9e02626b6d22f18231b34367809a94a3304457d9319169927766c587e2939f45a491849b3a5162b1a22bc2f91f250c2653d934d14fd08de8c98ace824b04940b9922f23f2025a092c09d013e273a02ec7f900b904064ee919a80bb0174092810108ad04969068101024a017418486970d2619843ff90e9136643d48e8838d0f8a260c2ea889f00a647946b68a5103ee099c11b933294a3352c9728fd921a6361c5718a77078e3e4a4d9c05d02020c2434b869306ee26cc96e912e93670ddc3e285d50b6a014c76a91db1b024ce2092c05d0202049422bcd0307060e3494841258ffe1b2c092805d02020c2434b8693230226cc5288db908ae43d417986d91d16) (ReplayFast.packedGroup 6 0x5246dc80051292052407a821d08f61a9c32286cf0d9a48b20a4c00501ea087423d86a70c8e12fc6088148897f08742e285df003a4aca0a4c00501ea1b244a48cdf258612fa07ac0050ff205245b28b5301ea18263048b788d4f184c5dd816d119918263fc8b7116d616cc66f877f0f46308c0b986130c2e18642698d2717922f2a07ac7f9043a191c30980f5240d07a6210937c829307a400287f902920bbe2c58b79043a16cc66f91910f46185c91a936e82931fe40a48b7903d2191c8898619000a478417790cf234a32da177c1e90c8e44320a4c1e9000a08742ef8599256208742ef86452092337c3d1856705de10840b986171fda1154500920f20c207640a482a7087d0bbe2d982eb00324c8c26441e9800a184c0b68bbb043a1fe446680f5a7621142002c7f9000a03d40f482ef2092191410b91490afd0bbe10e847b0ff249642bf41e98ff203d40f48aed19e20aec5a38b6b142e27440028661043a2aec17786192092191c1498b710c122a047738f651371182623d85df0b3203942bf42ef8ff22d945b5821d08f6166c8c384d30fea1b245b890ab16ba08863a68977128228520f4c7f901ea33c410e800508f607a417792591ae507a63fc80f519e2107c91487f901ea33c420f8b6b16ca0874002847b1d92166c0f485df1a5a09b436482d716ba0f043c087f51a162dc207ac21d000a11ec34d869901ea41241108217097e33b403486ea897f1b3436786c91ae63ee4178c70700450bbe30486452092087499c934107ba0b5c2c682ee844303d482482930c8e186410e800508f61a6c34c8661044212fc0cd86a7002e0aec20a82f1121e1f041a9843f00d24d92487c96112d230d4695913916da275450d8b49211e2a0a353c69b0d3235cc994801912ba3c64494802312a6243c3a683651b1112fe07a8645043a001423d85df0b3203946b982ef8d361a649948019245908869b980f5843a001423d869b0d321a542cd80f524b208848c385090d92288426586cf1ae64c8a110c00501ea1a6c10e847b24b21a643648bd51ae63ee43878ef281eb001410e847b0b36033c76485df0d2a1a6469686150a121fd43648a2104420bbc07a80c7097e3b549d644bf897e1a9c383890196da2ae41e38aea8d4f4e3c57340f588f603d476442ef800a087423d859b1d92177c696861504421fd436480cf083e0bbc06382d70782318425fc4bf156e1a9c56844bf897e2ae456986a7a34a3b6a25fc4bf12c21c1c3e0859597020d6456744bf986a319c9d28db1234a343456b42ef88f607a414286cd0131088634d8699043a4ca400b93ab09e107a66488220800b08743fc800519e22dac5a98595120207a4824871716f22a7c3d2823f04220bbc25f86fc83d32404733821d08ee11c42ca87f9000a2d94678869b0d321a543308f53217e2a045bb8aed0b224c8425e8c5f0d4e2dc45a98b29168e2dac52d8a1713a21e9436a86fd1ffa088c11f8ad5153e041c1ad8cc703d24c7c6678ed898bf49ac9d78778920316543fc800519e20aec5a98b4716d62d9450b89d10cc208745c18a8118be1864824864705262dc448089791a56423e35a86b71ecb074c679c1d11bd1317e2ca80050ff249648208b788b2b1fe40028b6516a62dac3a58cf1043a165422d8c5f0c3241243238b710f921c5c5bc8975153e1e9449682ef047e1b8437e81f7097f12fc1324c5f8ff22de43fc80050b2a08742388e67217e2ddc576815715762d4c5b58cf10f4a1fd45b890ab26ea25bc1fa8bf30e2e463c54f826d1e012dde7b293b112b116563fc800516a62d945b58cf10d321a54330821d0b2a1864824864716e224044ba88230e2e2a7c5bc92d5140b1e9411f86fd09060bbc59482e1055229249ad8ad50fd7378c54045958ff200145a98b6b19e21fac3fa90ab12ea208c38b8a9f16f21e943fc8695165233c4330821d26e208fc2ca86fd1502120c6f1859b15aa031c21183508fd71fe40028b650fea1fe45a98b6b0e9633c420f8b710fd62de43fc90408fd732447b2817504da134c1dc8737078225044bb8cc8800b1fac00249d796ee2f447a446a799e602640f786a71e5e4e5a110c5930b36177c69689d6800b1a6c34c93a9140a088432386090c8a186434a93a7003a03ac0668ffd18be00141a98c0f222636327fec423211e44aa6c6cc352705281611086470d3219142b386092092186434d821d0ff23ff400b9331140a16445bc8d8d084609241a480cd06a60dcc08a917f002936368898cc305de08fc37e84bf04d244348678353276928165bc91131b1a108c124834906a60dcc5024d8da226443486787c912ea31ac3e091a50bbe36327fec69b0d324e9c9948ffc9b1b444c6c68cc39bee28163e08961186a1f2482a42218d361a649d482210d2a08743fc8a051ea64e9c92c80eb08b611dc85f859702d6032c25e807b275e31145bc91130dfa088c11f8de10f82449489f896112be07dc1ca8b9f0dc241745668a790602330a9d7d26b189a40fa9d3c7f9274d288622a8a20a6ff140c27e86b4a2ff444c3e08961186a44349bf90cc940b088410e87f9275e41648bf85910b2e12f43fa8b79140a4eca9dacedd224945fe3fc821d20b2007c00e859b018e1fd436d841522fe4ece88690cf234a303c61a9117078e44929d7c21d0ff24ebc238809927631b545bc53af8d32))) (q (q (ReplayFast.packedGroup 6 0x8fc05148cd8ad61e94330896112be20547a084830dfa092446784bf1a9522660028da28def1fd433086f711322d945b58b4716e21d3431687c912ea23fc4118cbd019e1b548a581751e86033244cc4150f4a22643e083530daa452c648817505aa0b3c8428b970d92028c6fb48998dee1e9420a866112be20547a084830daa452c98a86fc8fdb1b2460a46f7800a2c5c58a87770e422a3a353c1a9026634ca305cb270e2613c63648b20897f113434a8661000a15ac2788aeb1e561e9438d8a9d267a120c7a08909097e4ae2278c6610e421c4c36487a5152e2b9499e848319d20c0456684bf88464262226c0051b2110a659f87171529107e580871916a10fe690a8b1487bb2c3465e8b1e8573352c4b0895f186a2e7c19e8ad7154a34a456042b184824132148c4f10c2d090e211824306a1028e13180a305c1096e3cd8b7884971c6c54e421d80d240fa0a4c6d116f104ae04f84ed1fc503d620a87f080e346948078a68800b00143fc8d38800b1fec10e87f9000a03d4038812b08f6092a095c7f9025603d4002807102922de2095c0710ff2001409580f516ca2dac3fa8b710292444c9c0825b0c32191469382b112ee1dfc3d1894118461ccc269938c84b71fe492c904082571fe410e812b08f6001407a807104972de412592bd2322183c324825a8497087423b93810b220a44324858b057214243059191120e1b5427887f1209a133c214825904950ae630b93890c2e08747f19177003a41348ab824a8523465c83b8431064d04ae03880f5000a49140a4812b2562096e95e93810f461b4c37b8fed268a0d440e1917682931b2492286cf0292412432282170dd61b34034939a8293184c1ee92a882571fe45bc81490eea03d40389245043a2e0c00293811a8a096c30c90490c8a0ac43bf87a319ae0f9c20b938d09a6182c36a8609262e0a444b0812b0f8207346f0843d24e90ac692287f1086210b436989f925f648444cf425b81ea01c40029259270a4aa20a4c07101ea00143238613259a0f743239259270a4b32038c0f5000a08743fc807108f611c40a48b6b16a61bfc38b8b792702096c95e8fb70f46308c9a2915506a1096e3fc8149043a0014038847b16a62aec22d8b6516d61d2c07a87f5215625d44968b791a8a2ca49c08717153e1b8410181f712de2fcc4bb89510eea2dc457682fb168e2b5441d85770aea0fdc0ab86130c2e48dc278858b0a12464436a84cf0dfa1fc4148825b228d052610e807108f61fe45bc81490c920874038847708e203d4002938105624af43d18cd71fda4d148aa81711abe4bea158c21d000a4e0403881490c9203d423b847105621e8c66b93891fd90ac63fc821d00e211ec0a486190fea03d400284bf0b1616443f88431086a37549d94149843a01c423d87f916f200143078071120e08743fc87f523224af423d80f5173241649d9407181ea001410e87f90572052430c86492092191432382930d921b3c36692fb016a01c45ae89d1142e296c5b28b6b168e2aec5b88aed21561e043a682fb078e25d44bb896f12f2342c499895112822fcc695827504ee1ccc269861702ae032485985990b8a2ca475c8fe718fe113437988170e16220c1fb823080e3001410e82b90292191407a86c90d9e1b3415892bd25a240b42098351175601c2158c005043a0ae40a48645209203d436786490d9a4bec32382b10c2e13c47f68509098e027c80885df0b1a4bc2158c6cf0d92186406485990bbe33141fc82130dd61d2403482b1083e1a9c1a987ed087d1a9e3e08961186a44e4762857f8e0e2db220fc7f108621054127826287f337dc3e08961186a44e472143a58426098a15cc7f916f21fe415c8b5316ca2dac20f864701ea42ac38b8a9f12ee250488980050dda4e041d292bd1f6e1dfc3d187331846134c212902d005d0e963fc82b9043a00146a28b2916a62aec5b28b6b083e191c07a90ab12ea1c5c4b78bf312ee25044a88cf915da2dc45a3911320920a4c56a928f0aee15d41fb81570c2e13c42698509098e1cdc2ef83a514ca2a021fbcaed15762dac5b28a5b142e2744859918f07ea0fdc1fc82770fe2203c3bf889910820ba42a987b885731fe415c8b7889e314fc22a8fec857300142bf86170a12087420f8647270203d43ba86452092186436a82910d4e007c98b84f1257a1fc429f84bf086610b48268dd905711a9e002857f0c2e107c32286d324ed18268898c35107e1f24974457f883e191c00293812226186410e857f02e2005c06487a30b324af42ef82ef1b1a25822bfc41f0c16001407a93851fc512fe8898cc2883f00140a4821c87bb4b0c0e187f085df1f048d290ce83d30e2c5d94149a53e216a07ac00501ea052491082ef043a11ec8248645042e0f740f4841f182245449cb801b0b1a48b2177c005029203d410e92210c1e184c0b982ef00f20f7420f8c1124490bbe3679231239505263fc814916ca2d4c00287f50c11052600287f902920bbc10e847708e2183c278854319bd107e20f928c82931fe400280f516f216cc36a86d30292337c89487a3255e252473e41498c8e3dfc30792590a1e49da07ac005043a1fe407a847b0d4e186432386c9097e05245b28b6b16e22d743a68d270f0225dc4a0873309a6185c0ba857e897f1b2495e841d1fb61eac9178d728293001407a821d08f6) (ReplayFast.packedGroup 6 0x1132304d35b03d6093a226cb7f140a15ac4ea844d15a62de48f18b4506021a548a98fe726261d24630924e889b27545008b79089a4e4c9c58f6b12ea31ac3e0870720560d4c1ae835f1532249c53d45b3826a226400280a30fea04d45bf840d245e03d44ea8609168a1034002869507aa2e5c1db816d0b662de234acb6315a62ae41ac895c8c1300143fa813501462dfc206922f01ea2de422683d5172e0edc0b685b39452083c10b828c889b1134278c7c10b6640aa226c961186a1c1c4ad41358fea03d4051844d19d204d420992bd0efe1e8c2788d31164e2d145758d3d157230bc84c869517322a7453f8e5b0d9240b44b084d30c1134f617d8d3c9a6303d409a80a3257a1e8c2788ce9089a34c43168d8d227235cc4ba8aad18d638ec8348a909b1b104c84c86c903c135ce2b5872120d22a2c7888a8699e31c4c59f44f1865e33c45c5413599d211343fa813509e22b4c5938b4515d60c0469ec6c922263fa2278c71309e21fd42268ce9026a34c4364871315ca444c34d8acc9a631c4c5fdc6c9167d04d6674844d01461fd407a840d19be48bc3d18d3107aa2fec00d8019026934c66988b1f158e2c945938aad272a3daa698c6c91a6134de56983591571257631687c112c230d47b5916112ba2b4a698d1131a6e34c269cc713169d34de31687c912ea23fc6358cbd0f82433c1868fe89a632b2c5588d0d86b22572678c41302e62fec70782471aa933a63fa86c92219335e7948a8e8ddf1c243a686ee9987038c8ae4cb78daa265a630c45b18bf08543754bfb82e610841dc4bd385520a32335c215070a0c92248c4910cd52f260b683a28d2b005c6c08694973304649ce46af907a201c08486ae8cd719ac7a04b838e3e1c84546495d85f24142466c1e121c5092e1258b5083c327f40f08a9e914f1b2434cc339083e2daa1fbc71916010ce64ae937916050b4e00d80191d6103d600280f5114e362a07ac09d0142028c002869901ea2d1c5948b170fea2dc420a90190fe22dac5ae87a11f820b645b2913b1ed61d344bb8941142a134c1699399203a3f8a169cb6b082a1fc43d08b650e9a40645ae8005162e3dac4bb8941142a134c30b81570efe1cd44b78bf312a225d416980a1013a3f0456a870b153e0ce4576902f1fc640b41808273016a16ec73d84c107ee34c45bc4339813a0ce4050894901321b3c5bc4339803e233207ac0a306721e8407a43398146028419c8699170602749c080f51f963f045cc901d17921b345bc4bc981424d1412180988c1320fc974862d0c112e6600283390fea028c9c08a0501ea0b4c050809d1f822e6458a8b4516da2d6c5698b791d7e2ae45fe8bb38e1e2a725ccc00506721fd40519381140a03d416980a1013a3f045bf870712b62b3c8db871312ea2d346358bfd0f820d7454c4b83a70222625bbc6190b0925763899386921f2b6c38a8ae48b670d645c0433981460ce405089491ae6028c2d98b78919b12648194699857600142f9859f0fea229c34c8b5d021a0ce437bcb7116ca2c5c5a38a5b142e167c5b5890f01223dac3a6866b0cde25dc40d894111de3d2450a4699919a1b2c00280a30fea229c37b88cd0b3e2dfc4ae856b013a028407a8fc105a615fc3838b4515d61a643e08f110e1e0d4c55c8bfb15390e6e41f8c351ed61d344678db107362b8a4aec6cb16b60274050895b271625d463587c10e420d4c54c80f51f820b4c1318269042a013c55a8caf14f523364538b788def1bdc3fa8339114e2de44ae87070e1e2db48f18a9d119a2f544b08ab90f820d641a98da715a525765ad895b0e4225d454c8c6b0f820d4c5ea8ab506b2369c567495b96822d6c5af8f6b16b11bde45386f692a719bc79a48a781464e0234dc56b0c5a3fc234cc09d014200144b0895f25724b4c99584231f821a5469e83508d2b0d24962835085e3142445340a3800a198434a86990d36028c9b3932912da005c4f88019007e15ac02282f11b161b4401189530d924abc3fa895d12b6349c7c1864112f24dac22d8d2b17050bc634d869901464ca46788b771f72006400b82f0970739042654b77814633c434c869b00324ca400b813580461c4c36492ae814700140518135154b1b446c54a21807232a2502caeb0e0e2b9a500cb410e0e2d1209ac0a3026a34da353c62d0ad625844af896918d6300440a8d2b1a8632f47a08e791dda1ad435b85230d4d27565b6899f8e0e2d7a09ac6d101471fe434a8661000a17cc051813516ba1fd4487cb6516e22c5c5948b4716d602443a68f6b0e1225d44bb882312823d0450a86ff09222f4a09ac695026a028c44ccb230c171c1c59341358146001415d86610c1612c437b87f51132295c5098b4523f62db45ad8b790e1e2a7446689091246258473c8f410d6e1ad43e08491035204d440d8d3311f2018c2ae48cd8ad6300461a88cf197a1f3406783c1061e43045c04899a7261c1c3908b4116be469c54c8f6b12ea25e447f882318d634ac65e8e790f821adc067813301fa0d4c0e78d9914f51bde0028b7e8c17028c9cf44bf8e1a2d6a051c6950146182c59440a38fea1a5433086f71132028c5b28b6b168e2dc43a6862d0f9225d44bc88231a5633fc5819371003a3a443d2841505e608fc502917a8147226437b87a5082a23343e08353097e1b248678e3b0146078487140a385e6)) (q (ReplayFast.packedGroup 6 0x124063934c812b1bb45b2800516e62dac3c1883f1e7e134c32383990afa2f343a586610be6282435485490a3e15144eb86fd0dc208ec0fb81e5012a0fac67690b4812b2ca426986470c2a274455d920705f211c4467809b0aee416470387ea80db44344008b790cc20014090812516de2b4c5a8871b0e322a74580806d0d2e1a4c250810d05e608fc99e877f0fbe260c63587c106a60d7c134804f14fd01b60028b6f162a19845049109164e217c57583db1a1a2ae41bf8dcd116e1aa40368209012a42d20b8c33712a904963308005067207843898b57169e2b34670898318d61f041af8a79009e049434984a10ba64a52092c823161e19845908e790ad60cc441d41218c8e04845a88719160204943238ad316a21c6458082210e362a740028b6f0cc22824605817084430d7c1ac8a7f1ea62ae20b8c64723a21f8c86f83f502e20dfc45b806d1e9905c632393a324721de2090c6470cc2001419c871316ae2d3c670898318d604843e041258942171405486d5009211c48c64121959a0d7c8b88f5314f1043600d911e81eb1d543ab883481971d6c35840058ff61fe400240a3962a02364858b0e80ab210c2d6400581ea028c0468055021a1fd4065800518460494817812109de2564367808d01461fd406580f500aa04340028c23024a2fac0e3825a82570d5c1734005800a26bc3cf84ed18862e6c095816b1fc2197c95a9022824b05c40928b7882e31b2c06541258196015404680a30f36129c96a40cb80aa2d1c0028b170fea2dc4086808d16ca05c481784d301962d745b582211ed5032e364800500aa2c5c3fa8b4716e22d94051808d024a04340b8902f09ca027c5b58f6b12f234ac4bb894112ea23fc3a690311ae2104c26985b917d6147c3168aed14b6285c4e88b530dee3cfc81985d30e6e1e1c05a80cb150209dc13986130cbe05ec70981d10f6a1af20b8c08d024a015424e84a72275049604680a301ea0154611844d1ae21dfc0028b170fea0434092902f0f56134c5b28b4716e22dac7b5897712822f2c749412580aa023405180f5184611346b887ab011a028c07a8055184611346b8877f16ca2d1c0028b170fea2dc408686fb094212945b58b0326f64d147f68f6b0e9a15642dd817112ee17c485389510e461ee454f82e30716082c131410d800a015458b8b47011a03d405185f3024a41fc3bf87f516e204343168b650572147c3d1854716d62d745f58f6b0e9a04744ba8977150223fc4a0873504da2f041ea8abb01b60e6c2c442b9814603d409287f5021a0cea092c1250d961fd402a808d0146337c15c809f0f46150c2a3913b0c2e05d481942b98146337c07a82eb0f5504963fa8055011a03d415c891b18861b6409242b980aa2d4c5b2800500aa2c5c3fa8b71168e40dc4bb8941011a03d40518b6b19be1c543bf8b031796134c30b817302ea308c2a39032828f05cc7f640558d12028c0468421206235c420982b90d960ae4051808d08421a248188d71085a10c400287f5013e01545f585b905de051c2e98873204e184c30c8fe1123a2dfc19384f112c2300461a8c67227214f20a3c0a3011a1084344903105de015481784eb09ca16e45f582b91ae210cc218869b028e045c93b90f5041609aa177c6c90571015634487f50572028c0468421206235c421984350862001404f80f5093a14fc253869b1fc6185c816801d221e093c6db814d00aa2ff444c42b9814602342108689206235c43fa8005057213b45cd8fe125fa408a15ccb790842023434480a320621bbc2dc8beb01fa35c4216843107ea1fd404f86f70ba621cc81386130c320c9c1778961057230d48d29139157922ae4558b148def16e45f580050be2045c92d46ef88421bbc0464689884202340518689083a22ec37b8b788d131a2421080a30fea10346b6489989e2258461a939112b51a263fa8421013e02340518689081a48bc819841e8d13108404685470d111bde7ed907e8ddf129c5bc453d95064b9455e81f701b61bac22d858888431084365853d16f11a6e00285f125bd15fe4878aea8843028c04680f5084211346b887ab0a7b1b24051808d01ea108420f84a10242496a20fc339083d11360e381c305222faa210c01724dd0cee04680f5014625249378173261e00847f642eb811a028c07a8949067635c400282eb02e63fb430980211fc2309219dc421222a006c3b042eb8e5e0bac5f54135819e3662046c08d0d9604d20a5ce8324a63c6a09acb790da20232092c1750dae2562086c32f083a26bc0928b8a812313b430b81750675023600280f501461fd409a8b47162e2ca45b8862d011a04345768b6b01224af43d18c231b1a2aec99b8c95150102465b88b2916ca2dac3a6869b15a9023609a87f5000a17cc0a58b5d16e22d945948b17168e2dac04886f71ed602344bb894107371bfc377414b8fea028c206922f208204d600287f501ea028c09a844d08261fc43d585430a8e14f444c892702960e6c3e08353205a0d2a1cdc005014628145bf856b08261fc43bf896112be300461a857f07362d0c9569145227232f41e0836b1f4d0e6e1cd91e325a60dac68a414b91322dfc2b58b5f23e62d6c22d938b098e132c2f6814b028e0d2a493c44d026a028c20987f10fea48bc07a87ab0d2b30445bc45b38e0e2d8a226c135113204d42d987f5000a) (ReplayFast.packedGroup 6 0x187c58e4761932e031c3d646fb986e184c30a85b50a8210d237cd20b15ad1bde58f856b16191ac64338005028b1ac40a28b088ddf263c2c386e5960a11945aa46b1828a35a2354cb7526021f7a351c7c90f9a13ec34dc18120a5197e32f90268d2b0f941dc4689a32a01ea2cec5c70b3a2f5a32fc09f03922384838460995461c5c5b745bf8c3e301c42c45498ffe2dd22a3c70b16c114f610b807a864307dc190452b8afa178460d8c2089533aa458b449796a21c045ad44819b5e2cec5a4861b163111be346908288ab120c7e2444f8ffe2db2226cfcf25f110d60e4833c8857206c46e856b1cf2169c654800b092910869b49362876b44041cdc823260a1c4c869425384d2099c17a821e825f013c1c5823f022610cc21a826926b636040de81c70bbe05340978075042603e424086f9099508063898ad2825f1b2410f411382260e2c09780e31b3210ec1c59325025f08041c5804f217a04bc2f486c904a61b4c100419981c606621a3cb1916562cec30d8bde84a73a3c4ac4201876a0e6c100825301c630441a34253825e17a41c5804f04a50ed6089838b01da076c6cc439b82260e2c0278347268e10445d54347889a04ba19cc38b009e18241344201825e17a41c5804f0402038c129c42116f10806027838b025e177c2f4811316f208549a3935b1daa457c21591da825f044c0278bed068e4a5408981e9009e0e2c0a880e317da0ce4078812f07360d1c0ec846f0402011424d8455092e064400d8ed505e6120c0e780cf089e4ccc13493470a9a08441918c871f820b5403d83b50a2a1d1c5bc87f91bea0e7c7458237230215ac1298821119646cc57844978c1e3f4422742018b7e126410043478736044c84184970672013c24f84cf0abe0d1a24bc0a1022607a40ec838b009e125c83584a9087a419c62944978226013c1c5815101c61a521cdc04f1bde013c1c5811303d207642378bed07360cf2237c20917ce00621cdc04f0716044c0a880e31a9d0cf635180050d5104be19e8113009e0e2c0a880e301e20ce4097819909361ffc1cd804f0716044c0a880e301e20ce4097819903d2076424b801b05e64d6a19ec04f0716044c0a880e301e20ce40978199067a0d1e03d821105ea4d6a19ec46f09990ce61c580ed05df076c6ea42eb828a0d1c2c241458ada15ac58e414399e22d12097c20907d64352089c113028a0e2c027812f013e046c08c81d9268e3ddc0a180211f91050e0a2838b025e07646ea80ed0236044c027809f067a02b4266412f822605141c5804f025e375419c81430e5e127424b82ef003a0454127843d04d1050e0a2833902260e2c02782f326b609a4104823d05d6045c24c85b70ec104be08981450716013c07880e301da050c29591a9067a133424b84990e5e04bc17992e28a57008410486cf17ce0064177849d1f8d0cf68d4846f20ee01ec17a833c822705141c5804f217a08fc089872f093e0ce426680f1235211cc7e641138716013c85e81450226071c0ec80971baa126c07684cf099a144483b84e1a56e01ea11fc23f05e609a20a2c14509c20e2c2f285e909e32fa440244e1828a0e2c27884e1065913c62f485d30bbe179410a852b07820fac00280fd21ba13c44ba88230a7a150c3898b39165226fc5a34543966e2d144df8b268a7b2cc459f89bf164114ae0a2912089e336bc3e644e188724d6a226c5e916f110868ae9346873708545bc43479b5e186c59d433d867609a421f8347049d0cee050809d05e609a4643843e86730e2c0278dd5099e13340ed8511066341dc85d807a85d7093c050809d05d50bbe020812f041208e413342eb895e007c09742278e262dba110c3271e6603cc15a807a824b15cc11340d395da3e5455d406d8e262d5a024c06d04422b545b88049162e2dac56a80d3024a00145b98b6b0cc22d9467089871a5626144a88983126633e444f8801168e1e0c52d8a1713a20be43648b5d0e1639dc54f86970d26308c15d82f305d62a041ab8457020634041e0829f177e37a41778ccb0d690bbe6f486b50f7218ac5d242eb8ba6013c1c5929504d2120c11186f2824b2aec1f586c916ba1c2c7c48a9e809300145b98b6b0cc22d946708983104633e444f8b71024a2aec17c804901a617142ef8b2915020d5c0818ce7020e378c2bb82c91ee611ec75e80cf14b6274418e86c903c631fc5ae40d396d62c0c38480d28573088c37e40498c8e14ac0249079217e437c0c983a2844301b41108ad30572257c3e0835306b20d7c1ae8ab914fe2a7436782150d924ccc5ad804f27210ae60028b6f0cc22fdc3649200844301b4110806d0e421c1c15c83eb0d923e2454c42df8e3e1c1c3648afc85731c1c15c86610d922d6445884f08573001412dc6c916c106ae0d581a9067908863838e6a824b191c090c3eb0fb21b3437286cf19da066204ac70716c101b60368b7110022d940028b7316d61e0c5a9866119c2260441f8bcd04da3cfc4c2895113061d2c56a8a1713a217cc5a38b790dda025458b8715134e27f40f081210d2e1a4c64b8c2305764cf49b882df19222bb4180885f04e609dc73d8e89101e225c47682e90f72154c2ab84e082432c5c41189d1165215ac7a0883b0606381a04acb5316ca00145b98b6b0cc233844c08983104624b456a833903c21c5404a8b6b06721a4c2e283a70daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd945338191000a37ac5458a9d0e0e2a6483d8115122106465438d8d1c722a545498a910cc62a1c6c68c95124a363c55087f51bd62a2c1ed8a930cc62a744b982d1039e064435b8c850192186430d8a8d1efa2a3a6c7c975124a187c35b87cd1a52073c1e082d1151532564118e19137d273e54383531bee0d944008aa1153a1fec551805f1516363453381dd05a20f041eb83d9192a41ec1a481151b1e05e46c88a9b1b6225bc5fb8ce10cc2273c04b82471d4136466c886d7230936468b491c49b1f0efc0f882d5049a1b4470742d1887e0b4415383b685a30b441a44d8d8826101c551805f151533ce35b8cf30d6936065568e030cda001455f48af820e0d6c67388af1c4d31066208cd09aff041c00c4915922a16e26b9cecf0c0135c636782189adb03b41b7832681cf039c04b494d929a33826b4c53d0649015602a87bc97cb37d467f48e186e63232451c5170b311bbe20c88a28dcb186c59e469b924a248c47f8c350dde3ea44ca40d9a6060e4c1c687ff1a061a6c5ea8003134228ac5578ab9157a2aa4534856d0cce33fc492892311fe30d42c28a550f92265406c90528d371ffc1c6930307261a6c5808af7160a2aa457d856d07aa049c1938975019e23fc377469b91c235a434d8cff1caa46c44e68b6d1aa623fc4ba8d430f92414c4ca469b8ada249449188ff186a22fc3728bb717ca29543e489950c02292c34d48e18fb6199c47086f49a9f353c5804d699a7a2cda669ccd307710b4e5ad8afd05a62d326a9cb01176e2d426a7cafb0dfe2bf269ec715166134c63c4890c99e305144674bb595622c7c5da8a768d3f1a7c00d4ced8cce401a074c0e9012d33a61ed83b697770be49554a25944a2eec04b46a98d522d7a66fcb1b161a2c2c1fc8fa0947b28f436f4ccb86e201cc04e81c7049a2462648c7f916950a2614483bc98c3187c7368858882f2b2c5068ae2882b105c20a801a8ca7409484640f381e6194c2cb4c09950a1e0c53e4bd9a14e129c00d83d5081605bc1dc4bc78f922dd23e8caf90cce2c1a37acb57167e199c59846898e2a2db22f8cb6d166e2c542f6c98f0c4a1f42254c40b003501ae1bf806b03331b4c36a819917d10ed607b87c107371c4c057cad301370d7c53f406b815e1b441f5837f13f21f4c40087f50ffe308c5f483250d92033c98d82b50da62f649a991a9230e428c1a086610136260c4c388ff18d634ac03584a916723c5458b406b81ee1c4c4558b3714fe01ac5a243418b8216ec25085f0815f1b44057425d8e2603de8a687c0815f02bc1f5837f0d924c443bc40af80f20d04050876d0daa0a343b885150a1e146403b880118461ffc2f687d30fea0fac1bf8be9064a4c6c07b8bd9018e428c057868904ba13421a0cc230ffe1dc43b685150a1e146403c88010bda1fd43e983eb06fe306c63084d1098e120c5f483252636082412c825d07362f6430a828f0dea37d460482e107ea0ed41a0439b80362f1c1de83991bea30241cd898323a2089c2264c6198361ffc1bf8053217a08fc146868987d62fa498d83bd230e1a22629c78316d530965988713166d308e21385190a36496404cc6d5013130861bf934e9837426c84c40998da6025e04b80988d13107c6044341950a2b641a08b2c884f0dfc6f290770d11026e8e8911a8133026c04c801a815f027c213843f100202ba608c9fb147e26d45958b2d15be2c9c26d8b1c98132dcc5408b3915aa2bb459486770ae6363c5064bfd82ce18525f7c1dd0bca07a25f6cb1b0c4a2cf25f5cb170c4a2ce25f3c67716752f7e5b88d1f16e52e6e598871715252e6634e869f09424cf400d4b8b854e0a52564cc0b1419291656f8301158d28a61b78e3893e3175c76449d58cce36f44d7c95d0a9d168e5fb8b9f141a168c713496d8ada3f9a4b5c9c717de274a4b2d0491ea5202e4058e890886161a158c423084a0ac400d495d8fbe0b343f1495b95b2243456349598a32164a4abc371064d25262c985970a321ea2494c3e120c63d3248acdef25291cbe5fb889300950b4e67f8c09176d049e3ac8858821b4dfc2c140c386ba08a47d54045880e0d42021c5730cee28c42d3844909c500fe0618e1080473a0469986b68037043400b8c230e261c1c95786c91f7100664e986771c55005e00b880313e1005e3fc8019002e006c011895700863ee43c481270d5a255c00b801900360b4c9b5804312da19b4022803f0fbe260c94a88ff104617a439789151252339c4b24915824e25b400c801b002e011401f856b12d6177494a472f8e5e36045f08f190d5a006400d8017008a00fc3b99295125217744b58d8b26be2912169c019002e006c01182d30e123ee2169c019002e006c01186c90e2a2452093c9490ba2006400d8017024e25242e880170d920b4a4a4c01b002e00646a949278efe1bf2328c5d70ca23b2248dc5990a2e3522487c64f1afd223e58d862d16e91b96372888f1675242e1c18919185e091c3b048ed9bf61f7a470caf70e2a2cda465d09f212901ae2b6861b0f8201ac2c248bb819e03c42c28b1a91630dfc93c48999486001453140bb986a30042b689950f92160c151818b0a0a206442780bb01be0c3c46740bb8176233a44bc66d0cc62b640028ac890cf35242cc847d0cb5210e2ec8846904301d432d47eb96ea199c59d47ad9bbe2dd23d5cb1f1656) (q (ReplayFast.packedGroup 6 0x3c3a0c3c187031e1ada25fc4a7080a229a253cb01080a12fc5b541b5836a32a2202c7ff080a3cc46c58b371e8e2c045ad89d712123734593848b1a0e31e42538b6e93af30042028f311b162cdc58a8b6d0c4a15b40988a57139a02ec2c24963800a2cda456c61f19d921464288aea8b6f18042ff817f088a2e8a253c7f7168910167988dcd0ff2200c8788b45080a300449188fb11fe2dbc593813114262c54884844f102a3a6c5fb8d430c5a22144ae88650d6e06d469943f387e60c9a202c38f1e961ffc5b68dcd10062d145938b15136e1b245a884651e8e2c02160cb15166e2db45a2861f14ae273460080bb05d5045e160811721150df61be85d51c8e2e1425385b7039610122dbc9e5214e16dc6af4897a092164c2cb90bf08ee1ea242bcb411d322d2a37dc38d011a02f43e285dd24191be63848715169916962448eac8ad323d44838537009e4d42261c5c718ed02f604687ff000a3e1463b85c70bba176402980bd070e444c10f832307820f5488e91f509861f2c4b78bf72516474438a90f0898743645668ae507f62772191cd410131087e64d8433213102f60468f8518ee1774029838d04a609040468c770bba3e14029838d04a6088c00280bd04d607dc88e85c7000a1ffc88985d90bba36dc19184c30e2a29bc57a8ac325160d5c10f44c394f23f3c59090d9159a0d5c3ef821f820e087a191ca7f16a243c45938b0115a60d5c6d685a509660e5437040bd811a31dc2ee8f8500a60e3412982230ffe0b8c8fa8005064617746db80bd0bba38441ab84c2817b17642ee80bd23a9131657c8715167d02f62e387ff222617642ee87bf1c2202f4261ca7914de1c5453f40bd800a0be405e84c31ee6041c71544c3915222b467c8c3512a2260c9458dbd098615643dc87151f9d130e5098a5716c643c441987de8647177488e42538daa094a063c37b018d087e67d8f7281472b2c44b8ac6811b0234644808d1e8e1ffc0468d8b100600142b480a30132045485140a3a23a47d48898e131c22028c7158fe90ad63a5c5718b45168633645ca40fb86f6340c36a8053018f215c64d82af043d02366898d8b071a0c8c40180c70986023413592db00a6006c34b8f3c811b0e3400e808d1b16087c03a80fb1a06014c11f8ff90035031e191838d1a2600740468d8b000a15a43ff80c70482428c13187c50026087c7f086fa89870c8c1c68d13003a02346c587ff0d26129c79e92ed213a450c029826b2582087a191c38d1a2600740468d8b000a15a43ff82f3100610cc6b180c71a060c8c88e805323ea384400d909704a61a4c2e09143044603f43098619227225d467c90090afd0c8e34b8322818f031c5778a83098a2b5a191c01f013e412a063cd4b0986444c8d680c7078e2ac47f48aac818f29b455391d32206397a046cd8b0132200c00e8e411b161ffc8898387000a15a41918e01018e42540468b1b16962bc456c8b75223a0c0468184c19fd22cb2046cd8b1c8200741918e01018e42541c380050ad21ffc260808d15d22b8c5758ae515de474c3c18ee90e2a19b456d8d0315bd13061c387ff15ae1be45698ad115962b3470887831a062b1c44b8ee8811b362c720801d064638040639095019e13040fb80b50ffe444c1c386ed000a15a42f9808d0962340c5f9892d11fe208c70f8c2112c62a0c262d0f90989258e4c0883f186a0fec88992e70f9246bc7f7878312c6349466c86e104ee1bdc2b5802d1c0e29c460e89d698430fec5ca82c723e24ab465e8b2497e725d44c191d1172a43e48f88ccd1d2d02363ff911323ea02344ba89830f922e548fd87831fdd02363ff91f5222600142b491d517e6260461a87c9199a02348fd4bf3a3aa23fc1fd844d172a47c4316858908ca377c58043238ffe00146c584c122260e1c2b483c1064610e421690990986340c88e805323ea09a43e5822312ea25bc67c8bf31c2215fc6b0900902ae348a261d11309862d2c57886b115b22dd44478ff08987444c61084c321e130868e889831302208c61a9135222e2a0c56b84c5a2ca331c59544c3a1f21f2c4b78bf7098619b474b932f15c5130e5638b2515be46bc3c18c9e898339046c58bff0ffe1dd48898387000a15a487d813706520f0484a80cf2636067403d880318424b6c216843b00a613042628d03098632d4721866121f207343e5801b12ea139447f851d0a9618643bf83dd119219b456383fb15bd390e88992930eea390c8e884d3130626044c3851d11fe30d4695861907ba445c35b8b19150639c45954cb596362d2c5968cb516e9390e8e88981186a20fc88b92e90f062d9a720c079042241dc87d4e2b95ea2c8438a8b269c273844180857e9c232b345698e038e2a2b0a6fdcad321e2442442f4ddf858e44ba689c0991b151aee35d8d1319cd37663848af69b9b0e3c0014a6794fe1c8c5334db987f63c1a6c8cd9116851e7e3cf87a1003536de55c91ef156536466c88b128dcb1b9458d4da3a6be15b45f14d9194fa2cd49af8ab69b1f29ec5998b41215e2ad26c6c4dd20bd325642e813e990b2bdc2b68af2939f2a4c2b68a8e92232cb42b98b3c8573460c58d40cd819a025a08fc4830571010608f804089af135c59847fd8ffa2b8a428c5730cc6187c4dc8d2912ea25bc4118893137e214430042d1a3da0d24123828c8323273c1a98df7150e) (ReplayFast.packedGroup 6 0x29b45718aeb2262362c5708ae70ff2340c5788adf1bea304c69847fd8c4a186c3fe8aee99db048c2ce456788f64d842b386eb00f235c265acae7196a2a2c3858aea8d871b0c6434cb5871a32d2661c61f26d932d66319130932335e44c18823126616bc4c88c6e99574574654c6cf0d9a025a64fc59d0b31207e331881f19c5326e3318625179e049a361cae715d63cc456e8d8b0d861fe457846c395c21e2433387df1306260447f8c35117e1ffc0d3c1a715dd16de5fb8d588a0b17445ff80511a0a128448a86c31fed069e4d4856d0c3616143e6818b0b061f242828a33054620c443189ef0c0202e42db8161034e1adc491894520a5321e4018ae28083091c0204c438f82258461a863524be06ea610c12715d506b633981ad0d6d02c633980b08177300405d898e8467220c119420184022b32514c6d30daa46a24f2cf8b1e12490a2faca150bea1f22357c5cf1c8d16de01485b681b31ab406c42eb8afa0baa20fc59f0d5d05d60b7930881d71efc20f409781d6025a0b4c169012d05be0b780968247048c04b40e581ca025a071c0e3012d03e60ba80968193032404b40b5816a025a00fc01f01f105e600f8178803b00740bc4129803a04a2212c37d01f7232c36480fa8847108c212834b13ca4872212c425190d108e05082571f4a31140918137012e0854369824c84af28a408e8f9b084a108c6f890b704ae1b3c1268cc3012d2ece5d98b5a983f29ec5f9c70714fd2e8e3838bb2970f158c24e84c686430c845b649f9809e2e1a3f5cb3b1692198c59545238a462a12354c7eb0d51258e59b89299bb22cca472c7091585017e557805f15c1234e2028a7e8a4729bc53b85231ca5223e067898e804b18940124851a3722c8a357d1c1236a16ac655810714dd157654a86671525148e53b866714e913d64478b4a892318b4658448d95e22c6c5428aa3157e0d8406d8f9482d705ac04b43218e0e2dc2168c70716e50aa63908a8a854f2a1c3878ab4852315ac47287c0849705d436b809683ff15ac43241bb8ad6307a0dac7d90dd60f04190417783ba1794363414d829a2ae40bb83eb064a1f645b581b516a22de438d806b153906d65b58215153a1c3c08a4177829a2ae41f5832516d620040bb8657232a085c1254177962a053455c8be90c32033c5b587bb168a351c65288fb18022fdc449892302ee1fd45b74177829a2ae45f483eb064a06d4575830115a6067c30c8b6b0f7636ec74081770376085c10a8bad00f62a7459b84f306ce1c94333853512ba2e420ddcb6b16a22de438d8d63153905de575830115a62fa40cf83eb064a0fd42089013081e30cc3f1910f00362c9c59b866118862eb40bb92c713f20a4410b92ef0b8106d630c80cf16d61eec40087f5168a2dbc0da840715a606ec58a8ca506ba0d7c54e8a7f17aa044c20f41bb833e195c32380eb055224a20dac6190f7633a45cb82a902ae2eb432b8b37162a199c6fe414d96d61eec52b8a1305f60be417f8aeb15a60f6c203897319d2055c40087f5168a2dbc0a6861903fe0a9c13e843f039e06ec662801b026238e428f8b2721e21adc492892110462fdc2d5895d036a1f8a0ffc6190f762eb432b8b37162a199c26a891311fe31ac79c414d85f62bac17c8ad30fea2dbc4008b45080e33a41ed8b6b0fb205343b38b510e362a740198b78829b0ab43a4826d05f22b4c5b182d116b645d46c3893f128231ac4c28caf26b229fc71c8b268133167c356866312c643c2017c59f097e177c8848b15096204c404c896112be25a460088151a5600bc5698953029a001459b86630c363fac63c8cbd0d6e13fc291855d030a075443888f8829b12fc2ef8b150132257c40a8c21005e2b4c084859f2212254c5d180fd12d234ac5cf8bf712c2319c600885109621ab40988a57142627345b790f1141a3d04575849109ea2ae417c929911e6186c3158b3703fe0e2c02788a71722355c24681cf03aa0534435886d019e1abc4698587006211aa5c8ca57142634cc93448a7880236fc3f341ff8c322ae457583db0b3e442458a840514ae284c4e68a9d03fe033c45387d90746438a0ffc31d0b0e021c0ff48f39e82202435b86b5010e0754291886b11b2125227ac40516d6044c1c08a9d17d2033c0768ca50c323dfc1d18d5a8923167c35690f1005e2b4c04c895f097e177c58a840516d620547a0910912a62e8c4b48d2b173e258460084b10262124424784f51572044c5d944f58b3e1ab48788b6f14ae284c4e682f925322e44200883d1a6623cc27a8f54805f12fc2ef8b150132257c40a8c2101fa25a46958bf712c221442cf91090d5a0dd45f9811315721fd45b790f1202600bc1208b5b1af22d8c7028aeb07b625cc6508d99039e076c35b861925393086356859f1d36150c0028b6e983b0d340f9807297e72a742028bf316d5026625f840516d602640898a9d17e71c6c3878f3a822b1b245ad4099957212fc2028b6b1c762a742cf86ad0bbe21443fa90f10f822e8c569835322122fcc08a8099243a2de25f9cb6f080a323457582fb186e2d6c7688b7890a312fc2ef8b15080a2dac356859f02622db45f98005166e0b04331890912c239e43e080fd06a62e8c5698c45191a214455c4bf38d5a10144024ba3880a2dac1ae8359153a044c55c46a792be1a9c5fb895c93af0a8c70548a783b6))) (q (ReplayFast.packedGroup 6 0x101452b89cd14262ae400a89011dce26e48368d1f0a4e07440e98b010f2e155239ec28b0c32191c36b86d10db210142e3812323162f5c2a28697226612ac836801485171b5c145873d2642461c2ee859b207a11fa145c9e10da200145b787af051641b497091d88f5f1b640028b6f080a3aac2cd9187012e46a427691d910b60cf41bd900085171b4436c800511ea11fc8bc8ced00f21ebc504828a8c1b1b5c30649e1a5ea210c2ec86d9000a2dbc99084ef11ea025c83691d88ddf4c045af460d8db2289407c86ef0c2a398c00d90150c19273e2e8911d135f1b2487448e9878e115a3f3ca890e462b0a3e8cacb16963a5c5ca45d580061f341e0917322c5148623685c70b9a01742e887ec88db39247208e010b8e17342ea85d10a42299c2e385d10baa17347008e410a4227842368b6f162a199c3e888ff131e35c40678957078226544bc8d2b096e1ad23e8c92512ea260c3e687c9054626ba236c5c70ba217542e68e011c8214844f0846d0e462a8a236c5590cce3e84492892311fe30d445f87cd0f92049c151875b08da1c8c4e7446d878200b430085ff030211143e88a3b08d91f469af898f019e255c3918a868a432c043e88b07151a32145798a6f0a421f9c492892311fe30d49af898f0f9a2aa40678df08a432bcc6428b010c8214823f3c7e711fe4d7c4c78aa9019e255c1e0899512de2fdc4498ce10e2e2f423f3c91312ea349c0938bd08a4327844f98b010fa226b451b8b07190a2bcc537858311f6300447f8bf71126248c4ba8d4309aa17fc35a80b10f9a1f2406585210f660a8c41887e710c623a470e84e3001605824f0c9e11bf9394e3918a8e93c315b42c188fb180223fc5fb892312ea148c3e687c9054626bc4f08aa2935f02c43338cff142627344d74e498ba2391e5498b371c871c8c57b4bd18cce17fc7d08cff26fe1114290846b17a2138a720c5cd168a167c7208c809c03171c2e885cd0f8e47ec70892271c0218b4720c723152938467088daf00ba38ae36480bc9c2336bc368805c9c03489c6feca8f0e462c526f8c3c112ad377e3c18f3e9bb3176c593811d0d3a392476a868d0035212e6e383ba8cf30ca410b884b064d0386070800926ad19d633a86791081159e23d85dd09a2133429c85669b9b092c30a4dc382420fc632b83f10cae085c654832a9b7f187c9154db79bd6361e98180029ae32cdc469935f157135be36a80969abf18a441a4d5ba3fe20ea6abc5731eb5350670385b09a4b000c3ed8efe95b70ddc56d8c8c9a4725d44c18dbd1065344e30f8d078ae63f9a34fc15709a91a763488fbe873b145c7af415181ca05420c3c6630c3e25844af8969186a205469587cd0546061a0d4c69d0d3d061e45f85730b56061c35b927f119e18040d480c110620e748584d058c52370a67dc40b02e60ee229fc5450a7e183a661c7c117f22432643c6970d26006a628ccfb132502ee31280ba8e5b1cb42ff4bc59bd6000a56dc6d30245245618188ce8f9f0de408e8c368d87091c3699250891311dc2cc43df8d022f12159c40f0822006a0f8c3d507be0dac2038c8d069207041dd82d503e22f4c45b41c18566070400e42b3a3ae07040bc404392be20544b088bf0ae6010c761800b1d0908ae1ac82f9036d000e40187f915e20acc3ff8aef04561f3c7ef87c912f234ac4ba8003158212243b98a6d15ba2b8c63d85d1247e2b7a001c003122a456c56f8aeb05662b7436187f910062bc45718c41190d245600186c3091215fe2e884a11006245463b805089131f3c2bf400389121f3c5728aeb071e0acc56e822b1e8e000c56d8f8315bd1f3e36486c285671ffc36186c9056516962ee847b099a134424f856685672bac57787cf05661b0c628838d0f8a1fe463185d90b8e2bc456d805304a609042d24c5195ca1c5c54547cf9e8e3e1498c42b387061b0c6318adb15d6200c5718559056608ac3e78a8b17fe171c56f87f915e23394336892117ee1b448e847cf98c6330c56d42b386e2318c3e782b30b1e2ffc98c42b38d860dc46318c5100a61f3c19383291872171c62c821f0566086c65ac47d20ed1f3e3e78c518bc230e23e7c6c306e2318c56d8c390b8e1f3c62c859b012e32d4361824118a1330e3918aea996b0dc41a48be1038e406a62cc371048e31623e7c6c306e2318c56d8aeb0bb22b8c2ac85c715be08ac2c6832706520f0415990490cae2b8457786630d6a248c61a87cf0d923f7a64ec6d50da6025a62cc34917c227be0e381288457200c115429d8db2025a115caeb15c60a7457889ef045618c424449ef8c6612263ff8aee853b2b8c0028cc315c108ae115829d1516316456e86191e061c5c572429da63208ae62c8add0d860e347c28c6300a608ac64e824108660d22115c6c3071a318c7c287ff15de2b6c2618adf14da2b8c4d48a3313de2b048ad8cb50ab219b465d8983130226144c38cf9104630d44a88d2b090e16bc2d584890f7615dc14e88351d5a203c200822b06850a763ae829d0f951696560915b15be2b8c3368a6d135228cc4f78aa71a960d5c6828cbb130626044c38cf9104630d469582c90b5e08d42d24d058d8632d63c18c878da22ba262cc57d190e1ab43ff91d28ffb19fc62c46c3996a2b746c58ae10ffa1b0a5d7ccb3175e34c2361c80315d62b9c361838d1add1b0e65a8add0d86) (q (ReplayFast.packedGroup 6 0x2ffc0c2896f14c6276450f811f0f5a2f5400189cf122237d449d438f870e0e3c681911c871f1bec59e811f16d206144bb894116de2d5c5e6896f112625d4411838f0a922dbc3e3930b17fe24445968b3d14c6276450f92cf263a178c27a8df519464a5c0198002871f2cb45b08709160e2ffc96787ff263a178c58d8b75150a326c5a541859006061458d838f08be26bc246cc6307060e34028856688bf2dbc3ff8b7516962d5c0938b3d0df61c5c551438f96de0e3c5518f4712950e3e0c28f85163506165b488030ffe2d2c5b78f6b16e9047e401804180820e3c06c87f9165901063fc80d90efe183422f85210082047c56c913713b20614258838f0dda0e3463186b10a0a38ac59e411f8482292437e849f05650106290811f008206163fc8e96823f03643fc91368083036408f860d071e117c29085430a4e1f1c3c387851dbe1ac43fc8a1f14c613d45e38b1b12ea25e432088ff104634ac22d8cbd019e155498185a50cde20dc43780410a9a1af40c281d50262123462c86c9243501061bb903525ba126c15991ed06920d2c020801a8b4b0ddc35a854d206a4b7424182b31c3216a22aac5550f6a3faa2a1c60d01b2150c00286c90c123f3a2a1c52108be183406c85550a861fe456c45558ff22cf22a1c7f90ae612c437689d90a090ac615890988a431ffc06c87f916e9141633188591a2631844ba83050606208c70385a688cb025c193444f8daa1b4c04b8cb6871f18342278465071e0e342bf8c1488cb340c22fc44f01b21fe488e444f8c1a1b7437680d90ff242021cec5c71a920e742cc43199732351208fc55501b3169422780d5823e47c42d288d30fb6036422f80db16c60c6456982f901aa4c0c4dc856d17c6263a06ac8d306ae0be406d87c70006240489388e907f6227c06a4319823e47c42d288d30fb6036422f80db0f8e45d418c91d912021b2488986fb0be10c661bb811f23e2169446987db01b2117c06d9175260600cc64689b901fa1f14236898f164e23ec40a89d281b345d436485a511a60c6456980d9164e041c08f91f10f8e444c23293031372274c6d586de88cb1f6c00188031bf503662d287db1f9e0c64185811f23e210148ba85052426119429086fb070e1f144dc85cd1c0215b474b931301b2384a290c5a5080a45d42828c14863345d43ed8c390632232c2904319823e074c1b891f10b4a10148ba877f164e31642a186fd0482479c3b080cf18920fd468d83188a87169408f8b2703a61f1c88991f109061b1418cc8031689047e8ba86c90b4a101408f91750632200c1c189e11046150c5698c6300a6087c60a45438b4a234c5939175020e150c51ec6d30d921b5437d8097132d27868ba811f070616943ed8803063243c44c189e123a2283e1ea832293c31f6c2d2917510060c6487889830fc60fd474b811f0706318c90989251c7a25d4202805316c61e443c98a57139a284c1978c2f043e31640e98fcf25de3e8c80d81a50fc9074e3649174823f169446987db22ea200c74b8319164e43c45b18a57139a284c22f811f15a627844928975130620cc0588dbb0c3e2bac59b86c903a527862d291751426273452b88d316c61f6c4018e9706322c9c878845f023e2b4c4f08c631046283c24185af1b6a03f459b8c8d1c564762507d1750efe1bf436482411829047e3bf8d2306ae047a4f0c8d314ae2734509877f06a60ddc5698d23023f041c67c88231ee6047c2d743198fb645d44018e970b4a2d8c3c8879311a6101452b89cd142622942e384c306a60ddc1c18a9d15a615fc22f8d2305f2484c44f8cf901ae040c419883d12f230d46958c310fba38f441883cd063116964f087c5071e16924f0c5a522ea17a490987150d9239fa2d2c7830b4a200c5a145a58fb61e0c3ff8b670f161e348ba8a0f08be16944918921186a2fdc6e282350f621f247c587cb0c62000c1e08ba90daa36f4568837715b6323400990a08b4b1e0c3ff8b670fb6283c22f8c090d5a1e2c3c691750b4a47c495680db141202c45928a3d084a2b4417c835705ce27841e783cd0eb62ea251ed1750f061ffc5b387db181216948f88a0f08be036c54d836113c21b244fa49e1947a3e546c38b348b4b1f6c507878314ce2a6c02885a50e2e3f3a2d2c78315361ab48ba85a513c1299e35687830ffe2d9c8ba838d0986318c5928e3319ca38ac50e4a0f8fb630243c187ff16ce45d45338e3313c22a6c5078fa11c562cd2507c7830fb630248ba8a6700a60e0c4f08a9b043e2b44492892110462fdc50784c3164a19b409291d1166a2f5437d4a0f8f06294c3c68a0f0f161ffc5b387db181245d453380530706278454d821f15a224845fb8dbd107a248c61a87c506161ab44e491f1255a17ac76c80d90005299e1c187c50d5a1e0c3ff8b670ba2177459291f1255a15ac5048d15124528263368ce50d6e1ecc738897519992786391921293732cdc3c18b3490b7186c6a947af8ae60d5c17c8f5a8f2f033c90d473d8c3e1f243338c068c1b18348ba873d0ff24bda39ec7f916c118368ba85558ff22dba293c7f916d10a2e64e91e683a7005437d8b51080e0ddc1a481f303a61b4c8f680f91c1d074e54e870516b5005600a81d18c1a191493e4015800a0a2c30c863d0c8e41243228b4505261b445ad873d21e200547c392e0802b2db45758b6f11a6) (ReplayFast.packedGroup 6 0x319c17d888117b60c6c4718ef9019e03d4722859710f2176c320800713be2344102464191720bec32088ce8deb285c4e88b8e8c8317ec72681e5231d09ee61a83c70c8221fc5a283c7186a1f34002827b132227b2320cc35000a0f1c3e6827b13da2cdc6d886cb166909ee0028c35078e3e2c3ac8b4510fe2cda0c2c6f50fee00dc0c28c351f1619043ac8b3f1c5e2cc201bc185006e001413d46f5830a00dc13dcb57186a46645b74185806e1f1c13d86f5000a1b246c585d90d960612426cc47163d1bd613d8037186a0f1c3e3884d167a1bd44ca85d91635213661a83c70fee21343e689919b621b2c50e484d8fee30d4320cb451c5e2cda13dc03718ce30d41e387c705f61f141a98f8b0f9a0c6c30c80cf0d921b2c2cb8d8b0c8212043a687f716dd00de401803681130d5c4268a0c806f26e449d88b918ce30d41e38f8b0f9a141c01b86dd233226246649117168a234c4e6887f0c662cdc41c8819002a22444348ad31ac20fec1ab924317b6034412a808902c500de61a83c7006e2cfc5a28db10d962d0a01bc9bb006e1b2c4dc8c35078e1f3430c839310fe141413d896305f6319c7c587490b22166c45c916d1ac2055c85f427b93721f6c282839306160ddc13d8b5b23b2130c8788b2721d61b2c4c88b6284f70f1c61a89b91b6209ec4e7c6cb16b109ee28286cb0e122bfa01bcc35078e1f6c3e6863310fe26e449d88b9169a27045a892ff1b6208d476c803710c6222413d906d0e12353a13dc3c707262b348d18d6107f6260c0d7924319f24024116822f04f526ee61a83c70d921b4488b49b9986a26bc6c58803137226ec49c8bfa9377200c61a91990f8e47ec69449b9935e30d44dc9199162926e66e78d8a935f30d41e387c70f9a25f64018480929708143ac8a1327422c9a49dcc3514ae0f1c7c58db10eb2294c3658a4a8b23033c18f81f70dd61b2c2c849199006296a488ca4b0d92293a485c581119d23461b083c701a226ec65f8ec7140e1c3c264c6c91415130600289fe888f111c46742d188d6234424a425b96de001412d8b572232096c00284c905a20e34631911c85a300145b782d115b2132412d8b5716364c0c5788c7706021ffc5ba875910062d2c38a8b070ba21302480d04924520aac4398bd691d311c47b6859885a3096c00284c90df62a9412d800509922dbc5ab906d2615096e00285a9000a0b4412d48a181f20ef244ec70716dd0b461688b6e8f6b1b246a6405d8d920172228c4511cce18523d6c30f1a8d1e5e2a986650d691d86112833e8823171470b80a90b3227a4028809700f6126420846f58f5a1f345ba45d5834206745fe84ef019914fe072859889af0dcc76a834b190e0acc29f85c0893f17a42f840d981b2444c9738ee912f910a626b8a79159a266c5904129900604a21c7c6ff0eb243143e441eb9d161bd444e86670dfe2cca094c1f10ffe0e0c681838f0f8a17a42148d8b23020c240a2849f025224640f58c48893f37d41cf8e8b046e339c4848c0105d61b643cb44298706340c368838f899203640f887ff07060e3c7a380510baa4c0c00187b50cc243e42148981172a028c62c890b22561d84159842d26362f8424f83251ece0bc47f086108f6b132406c87b513024a44214c83f186a444c06c92e725761f241e092ad235e47ec8b98bcd019e0e5c21487171a362a3a3dac7df09911aae1fa890a8bab13240f8911301b237d4240900725210e3e6c58df5222612048fe917c83e313243ff86cb1e8e0e3c1c18d030d9e400c0a286c9100612046fa9201130626044118c350d56332c0f88073203603f48d485ab0baa2caa355cdf5090205146cf9201130626044118c351c3e349c8df8ad0871f1aac364838e8abb2c546d48b12871f1ffc6cf87ff100612043658f47099203642ae8b1516262c2c1c78b0c8abb03643da87df0aba227415f86670e162cca44ecb370cce2d123dac983130223fc61a8d911a4e35c45a2402591a62c5459b8ad3004a2c9a355d3031dfe000a33ccd4b19f919be44e86de8c832cd43128b128c1b159423c84d08c1335d458445f19012116c35a92a51e8117364c38d2b1306208c47f8809189e37b40438c5d1c2a38c2264c4c90b531b2c15e44c98c122d5a208c513099107ae7ba876082530e0c20881eb203604a20f5c383069a01cc0f58c3a825304a497745a781e219e22d2c0030aab0f1c1734549819e255a2a3c0e50b2d150e97f8b4c8a570edc20d84190035117e050809d0d550e3e3a688ac857f459c5a042bd8ffe200c0c2cb6916de2dd43a6838f157e06144bc8d2b12ee25044a8897511fe047c5a5845f160e156439187b9154631dc29584f519fe273c58d8b4b14c6287c59690e71bea3fac9818e1b00060af415f89e48a57117c08f818512ee25445b48b6f16ea1d34583872315462d2c3848b6118ee15643dc82e3071e2afc4ba8cf91f0a2a140298cdd15b20be42958357067e088c1c6826888bf0e3c55f818512de117c5518543098641b42828ad90df60be448889548a87117c551838f157e06144ba88ff09ea4c7493d8527871a340a22fcb6f0e2e117c5ab45059e8e12321c7cb6f071e2a8c450838f1546117e5b786c90a8d0e3e1c3838f08be141463190028a0b26bc1c7445f871e2ffc28287ff08bd14165b785e30d923a7222fcb6916de2dd43a68b3d071e)))) (q (q (ReplayFast.packedGroup 6 0x1fe5f38b2a80fb10e4134826b0476410a02dc12715f501660d49046804f015c01388bd0099015e02c805700b601f403f80810bce296c0428e4b04aa290c6c582eb014a28dc770827a814b095452185e714b602146c582eb25ea116c42180cf0bb20af40c28a3f00fa01fc02c808100ae016c72580a5014e02ac24584bb11ce2184481814085d7021412a8899030a28fc03e807f00b2020402b805b1c96291c32091b112422fdc65d878914ad095615e825514be061451f807d00fe0164040805700b6021472585e714b6129c51380a7015617cc2b98891148e190435d861f0d7228bc4928923103e23fc61a8a3720da28ec3e6935f05d60f042a48a2a857b179c52d82bd030a28fc2f38a5b010a288c18d8d8b148621e453186771476095452f862500fa01fc02c808100ae016c72584a7144e029c0558feb103e249451b88ff104617a402789b708aa3d0218dc5e714b6129c513839100fa01fc02c808100ae016c0428e4b14ae1c246318a3684f7485c37f8a56830b129c51385e714b60e3452b85e714b601f403f80590102015c02d80851c96340c3848a36810b21ec3ed84a7144e179c52d825514be09ec51f808514562ffc52b8185148e0c6c320892117ee33843fb41858bce296c2538a27010a28ac52b8bff010201fc03e805b00ae01642f186c9146e1c5490b40858bce296c40185e714b6129c5138085145e09ec51f887b148e22241fa9192810b09ec51f825514be21ec3ed84a7144e179c52d80a5014e0e340428f8510061f14511831b020e0d5c64a8924810b09ec51f825514be21ec2f38a5b147602145219303146606144c089930579021613d8a3f0ad60be42f38a5b0156200c52380851fd522462f3891884f7179c52d88910ba228dc52b871504f522462f38a5b094e31dc51342558bce0952444c0a7015619046ed888490f7298c43cc5e70ff2296a427cbd90b81211e2e2847b13d11fde3688a528d3707741b985e517de013c6ea93690232183403d819d033e0cec00d85631bde05da320c6630cda2262314c2150b51179e52b87130e0e2442108c0f11f1e084484345a987d644122c8c6672401129e03e807f00b2020402b805b094e392c3858a568b03036c61f45078ada1a6a26bc4710b25129e52b871704f50c6e5238a63236249fc3368e01147d0af64018a4684f71b2452542558ffe296a113c9ff121a27ea0c6cef505d1060e1138b5681c30dfc45b40d180f6409463640c58b522d5c5b782bd0da243ca01ad1c70d924d1a014c27b0052001c5b7402b8bb6173c9044007800e06140148b6a800f30d41e380d1018a00a463382fb0616284c12a8b3701c22d14015857d14b2001c18a88cf233a00d4884402b80522d1459b8a13072609ec1859307186a3e2c1e387cd0a0e03141508749005624ec45c8c6705f62c5477c85db031a060c8ce918f1bb2079418d8b510b22211a18dc2a1005622e461a8cc92376233c44885770aea205a070c02900c2284c12a8b370f8e0e4c13d830b260e30d47c583c70f9a141c30c80c505420344098802b127622e463382fb0d5a24e46e291fb103220d441c8831109e21e4448831b03fa33244a580e1233a047426b431b8e9207dc5a88ed70d92129a068c0c5005600a40c2893b1172319c61a83c705f62dac5098a7f00c23e2c3e6825506ca0bdc06b80d10542141c40c88351df20c6c4348879195e3324102895f03ca2fdc1d68dbb02c50c6e61a8f8b078e1f3428380c5054200ac014893b1172319c17d836501ae206441c8ef90ec621a44488caf03fa46ec4af816317ee36ea003c2fb127603140158c35078e1f347c58507119e0a8441c88910d5a22e4633831b0b023be412a85fb000e27dc3fb91ba84ab031461a8f8b05420f1c3e68507005624ec3208d5e818b00a41e38c67194e06145b5836514fe0bec18f8c350f9a186406780c513762c52062c5970bbe12fa014c185127622e46338c35078e1f1c17d830b07263e2c3e68db1046a141c3ac80c50afa179c3148255194e0c7c01488191072213c44880e106ca21ea12ac5e7117230d41e38db1046a1f347c58507127618a40158839112209542fd8e048bcf03142be8c35078e09ec3e68f8b0a0e08d449d8c67061622244c8802b0bce09441b18deb11c61ab477c45e79112264461a8f8b0eb20f1c3e682351b6222e42f3488987260c2c3e38c35030a3e2c3ac887b9d9a42aa062cc35030a21ec13d8b1714b22dcc46883c70f9a319c17d8061018a242c18f487b91a230d413d8f8b0eb208d41e38db10f9a22e44c88889163601842f3c0c50306463c12a81e50bce2232062c02b186a3e2c3ac83c70f9a141c11a8db1127622e417d8819107221a443d8891119e081412a80c5141522264c8802b186a3e2c3ac83c70f9a141c11a8db1127622e463382fb14b2052c41c8863111221ec12a89e106360d8c1028009141707948e149e1986a0f1c3e689bb85f6242a4c8cc35078e1f347c58507046a36c449d88b918ce0bec653831f06ca00a40c688191072213c448890b01c1234661a83c7030a1f347c58507046a36c449d88b918ce0bec2f989950c522fac4d889f7103220e441a884f11221904653831f06ca0382320cc35078e19043e64255878e0bec1d5918f058a095213dc7fb04f51fde61a8f8b0afa1d5c1e38cc90f9a186428386ad1276) (q (ReplayFast.packedGroup 6 0x2c2458680ab0cda264c3f191d307ea1b6412583b8834f069c0cc8fa7235e1f044af81ff17ee35644b08c01189e15ac40a858720a20c048e9825b0d96083212dc95d0cc21b64512420d80ae00e4182830310822e340b8880b08c2434a0d3c7c112d234ac635895f0c3202ac0ccc7c112c230045de814f8072015c3e0895f173e2fdc4b08c35180206dc769814f163e2d244de81ff18861f343e4925d2195053e02b80390f82257c5fb8b9f1da606dc4b48d2b12c23a044208b8d10aa41444da8a91119e15c4744810f0ec102ae5fb8b09161a2c642db866d0045029e113835d0092010c04883eb0f8225844af8c0117ee029c0558619175a053c0cc8b09161a264c56e419997ee0fac1c08bbd034e0fec0cc9110834f414456f414f922e0a0c10686d7114102ae1f58f512539029e11380490f82257c1ae8091014e2c945898b430ad619b405540a78226089c02180490f8225a4695895f173e2fdc4b0883f07d60d7404881310962053c05381a70802100c14a8f0b19a2096a14acb27168a43c458a81ff0c5618bc5c841a7858e43c43f1414f80ae00e42f987bb0dee44240db8ed319a23c343c182c71cca2c2440d83f5220615bc47783b704da3302053c227009202443e0895f17ee25846008381014e033c5f440a7994a0f7458a8cd11611024669d8b6f02262a8c1c0870b03322d82011c03912ba350c011404b95c22b740d38ae2808701241ae8227022612c40488df5070204c40a287c112c2257c60088bf17ee34ec1f58043122e2fa406780ed014e053c30c804b07b9053e3ec83a30fc63e0494d404b994a012c58540a796961b9445d40438f8225a4695895f102a258445f8c01028a37d40218aa316962cf43728b1b165a2bc429a89530e1e23ca021c03900ae25a4695895f17ee2b243f187df12ba105c5758ae115be2b74201878b0f06206c6f688ef008502461c087bf01e213c2024c35d044e044c25881dd0bca0124400814f00f213cc2b280a702ee198422f829505d60e0418587c112be02445fb839307aa39a421f82c307ea1f8c5f642c38f82258461a8c010585029e400814f0aca13cc02485e503ba0d74113811307020c2c25887bf0c32193c28b87c112c202446008c350726131c24180a705871f343e4825b0376335a12dcc05152106ee02b8c4f06d9053e2f2907721fe01240ee835d044e12c41c087c112c230d40488e370306053c5848b1d164e2cac51c8b20829f1f044af81451156309433b80aa8123257c5fb8961186a300460881bb012203f40a780cf04b60ae44e38b0a84b72e7c5fb8c4f03fe096c570898f15dd096e01c80571ab20c045068ed30cee01fc41e814b166d06ee02b8c3513b22cf45ba8b1b16de2bc43128995019606ec741871306020f2c2239038812320545cf8e2713a62b82024d1dd0d5a0d7411381130f82257c5fb8b9f00920b0c12d8d59148a06da024c1dd009217941c88113044e0d7435691dd063641dc40084290036158c36386190f82258461a8c01070238dc22a80cf01222cac65e8b1888ab0cb40a78f81218e0ef2048c61900361f2404889f4885341dc0d28cfb05871f044af845500ae00e45cf8bf70be60c042148ed307f60b0a214c30116364144596439180920d74113838103ba179418d907708524774356811307222c6c5968491a2a62bc21c8c05700720e0483b842905761f044af8b9f17ee17cc22a830107f606dc161c2c30b4625520d7c3a9075e06040d7404986ba089c3df86610d0e1a2c00d8391009220045ba8ac915de0f542048287076d0e461c086870d16006c0ee866106ba089c08983910f8225844af8c3517ee283424883c107aa1f2c7ef86cb23a11246214845595161c84575442988120edc167843e87231efc089855086db3c4c829435d82260db45444227844e0d741b6c71b0e1e251c566431b8aca18fc36342eb81e243fc1f39086857b1a34348801a844f089c148c11305210576383815c85231b2454c87071539089e0898a970e262a72041c5df01e243fc2449076807b1b444fa4039844e284c01c8713142d00ee1b9909f186d00e64018a0300762054148803913f500ee40187f914060af44f98a1f0076279c1c18c6305d627da01dca0300761ffc02b89f711f60a444fd856b2532287c336892112de020c4c5803d143618b44db86c5092233943e686b709fa275a175c29113f619b401e8f411046260c49087ff1426286c31686c519761ecc672403b852227ec5018a1f0cda0af44f9803b007a17747988c7b13be36b44f54039807200f42d789bf0cda0baa113c227140d0af615e8a1285d7130450f429194260a444f182bd0a4e27ca15ec2270e2a281a148c2270e2e281a13dcf470afd089e264827b044e278c3858a12844f089c4fd87ff14361fe450f86ed098627dc6c589ff0c4a200c1c68a031426340c3338e2d13e5089e1138a1f0ff209ee50b87071425095676b82130cad089e01e825513fe15cc01c86770b62208c4c1859f044e1e245094255942609543838a1684ab1bb46c582550bb218f450986ff0e12281c76489f284ab001450f8a030cda095441189831a1e284a12ac005143e280c3368039007a16ba0c2c6cf0d9a14fa0b8c303250102ae40a8e7917ee05c43f140a796e22cac58c8b7500fe0a42052c36d212a28a419340859b022ac2040c1270851) (ReplayFast.packedGroup 6 0x1e2c175405f80be178c5cd8b368be323fc41185f0906303f462045e38ffe20c44be85e28b3b3aac2ce8d489063017c5988b37071a1c54419480b8daa202a2f1c8390bc6200c59745e38bc62c2c41889791a562cdc356838d0ff220cc4528be490671efc68887c48bc72cdc2f18a75106a4c7457b45e390721fe44198aaf107a2bdc5ff85d1163a178c597805f166237d459b8759179e1f2241ecb37106b017c69e483380be2cc406d883515ee24bc3ff8833167520d641a88398ffe2cea41ac8331966149c58e483391fe25d4418c05f1662348459b405f8dba1fe43ff8803018a2cec59b8b2f10662c2c240805f106a0e345ea8aaf106212c47a38d0314ea2c746fa8cb30b9a1f7c6008923141120de3648b32906b20cc59b87f9152607c4721405f80be20d441b80358706340c6448053006920de02f8383106a340c72348358ffe200c419848116761fe40628df5106204a47c483c11a3e1b2c08f405f80061ffc401883309022c2c5978b3b0ff203145578d29135e25d44b78909130223fc02f8b1d1bea05146598e9b1326257443283df18ba193a02fcb3700be31dc36485d11251017e3fc805f018920ce401850510631b244b147b58d9e1ed2410c0a1013a0cf21f9c19f07e5207e45f89088cbf3034870459d8cbe167240dc8db059d20661fd80028a7328347278e26899b048c03940ad88f6133426885390159205e3fc80c48fd71fac27142558272211c1d18254902701e4410480f812e165a04cc099164d202e063906d00a5201e65a859a8fef1f4c12a47eb91d60baa3f2cf85071a318c02986c9238e479212fc47b0a36144c12f8ed68a7b14f48834701842a3b5a228c0ef034510a607c84508837047c3f242638d9a1b3c071420781420dcc159891e8397106c00d418f93b227143c789c882eb081c17a8262828f063c21440f78e0203da010c7eb028e00840b9809d02ea072c707417582e605d23f5c6d7028d106e20d8e0e8bab30f4155439996ca2adc1ac8ad0855727d43e4414782e6051c0bad23708160aaa0a3c1470396072491485d50731051e0b9809f028e072c1df81f502e91f966298b648bab05cc1dc82ab09d247e42ea807a8f671b3436788a08f33469461646218eae1d541064607968e2ca48728663000a2ce229fc6070c0614fc310824a8f2737dc54f92d915a917c669585f08d53208c4c186a88047178453b82f90c3e008a3b1c2f9004715cc7ac88cf1076100c48489231302049401147618a0a07c21aec35d10d11c6e5568573155d19e633c80028def1c5c5a64683922625d44c186010bfe283434146f586360832372ca990dfe2a5a0b8cb23166635fc53d4039807205c202bc0570de91b1602b87628d77015c70546758072015c33a45cd8072173205dc05701751ae602b80391b191a9601c80570fc91a8e01c89d48d2300e4679468d8072015c476442b8072015c215468380ae1a8a0a5c057029503d602b80f48c9f015c51046418072333a007c039001d18ee02b8ba48c67015c31d45e780ae3cb22d8c05700721a0a2d1c05700721e622c3c0570072430a0adc03900ae056a2bfc03900ae1a9226dc0570072136a0acc057007205622a8c057209d153e01c80571fe5152601c8057146114fe01c8e4c8a6b00e42a7453380ae3a9a27ec0571db113c602b8c7e899300e474444c18072395a25dc0571cb9129e02b80391d19117e01c80571e41115602b80391c3910a602b8ef8882f00e402b8eee875700e46994391807237a21b6c039102d0d7601c8812866f00e4407431b8072201a175c03900ae2e32167c03900ae2102161c057007220f2160c03900ae206a14ac03900ae20da047c03900ae023a148c0571031096e02b883880cf015c033424b80ae20d2113c057174d083602b883083df015c01c8832837700e402b8ca2834f17949d64199869a27bc1a4414fa04a394206fd1ab15d902ae8cf8b6081232dcc576885f15a9012e79b91a88087010c089804b01071b2414887211b39012e08b9056807f015c01c8301172a28341fd8e27036e14cc01f404983de038c366821a8087010c3fa822706ba010c0418113070204c43fd87c112d234ac4b088bf186a3004002848105820124048804b07aa30642068157076e029c21f81cf0d6e2c3426a8b2e814f0b3c5c5409180ae1f044b08c35000a12040a2830b0fd602444da8b09163a2c7c65289951f7a062c065905281231f044b08c3518020014240830b01221f343e480cb037502465858663161901261808cf112c1010e021804912ca0f9c87f404980ae00e4021804906ba089c0898381026212c404880a70f8225844af896918022fdc5cf8d2b034e02ac8d792ad1ab2037c7699051161a2c64668866d1b8218cc31887910d4a34cc93340dfa55a46bc40a8bf70f7621940a78b0d01be2d220a7c7bb0cda221419b85aa81bf015c01c830506061eec6ac81310616313c3168637029e100419b883d171a16b442480df1015053e02b8039060a1eec098830b0fc21e4c352885710921b2406f820d0b0d02ae3e089691a56257c4b08c3518d602ac0a7830103320f041ea87cd15dd069e3e089691a56258461a8c6b12be069c1e0907707aa13a412580ab0f9a053c1808aee84971f044b088b90c32474c18083fb15920eac33081570c21069e3e089691a56257c5fb8c6b034e))) (q (ReplayFast.packedGroup 6 0x12dc7d0417f811a260c47f83470ada43f2046c347018a199c012808d02c3031405cc6cb240102363648024810302e40bf8160804b0094046805f05ba02045618acd0e062b3a040c347018a199c2b6862d098a260c4c0898711fe30d445f8d2b0f920aac3e685ff0c0213ec3958181054602045db89ad04b6231441d885f05f20f42262c347018a199c2b6862d0fc628341fa8003098a23ec47f889312ea141e30087cd02ae141a262c0c5068e199c3ef862d0989141e1e083b8898b199c169878910b50b761a3808d00be009426286ed018a199c2b6862d00b6127c3ef895d0e560b74283885b15a623ec6de854e8a0f18b43e687c905461e2c09380cb159a2acc6de8dc5242d0b7606286670c5a13142b6897512f223fc695885b19fe2b0c57d8aa90eb20b72262c0c50cce15b4316830b0706016c3f183f50a0e13144b78979112634ac3008cff02ae2b0c5cb8818898b049c26245078cce15b4316885b139a2b4c47f8682898b031431687c70f9a1f241518afb13822b3428386a280b718b44c18981130e23fc61a8d2b10b633fc02d449f823e3474155408d804a03142be93030006023424f8aa5023e495c5ca8e02893f15f41a3862d130230d455282aa811b15f46c583470c5a02344c08391986a08a636882aa811b15f49818d8b0da21132040cafb138233fc362402581020d1c012808c81b3137c01c408d818a15f46c5805f0cce18b40f88129046e3f5417c808d0262101437283550dee1bfc3c48229200e270468f87df12e21d743ad83cf130e100420186bb072225fa046c23705f215b43168e5f0611020613d8081018a021406c4081804a15f40f840258102149c1a380c50afa0234981805f0cce009406cc6d1068e18b42be87c701b102062938347018a15f4046930300be199c04080250c5a08dc3b1839e811b02040128347018a15f400189b91302127c2628667011a017a262c0c504f6468224fc3470102031449c897511fe15f44dc898112462424185862d010a28344d992c9093e2b1a040c0250afa023498e8025068e03143e3857d00be199c1c68d0301021f8c1fa8521098a34d45348aad19362aca290c0c50cce000c62b8a0d15a62b3464d8ac6898b2e5c1ea931b22e502062be89831302208c61a80811c3d00962588347018a15f41f3838d0ba202143648d8b028a00941eec62d0d9647f4900933b202d00962be8d8b0dba031431680250d9647f4900874d0b9a2c921a3c3dd098a15f43fc81f1263a2d14364834687bb3a2c5a28b3f0eb213142be85211b5e1d8463e85e914ee0f746478ab087bb2d1459f87590afa14846d784c50ec2174463e85e90ee62b2c1b88c590f9225d447f83dd019e255c4cb842d21311dce53b80851ed2266a3b0c52100be15b42be8daf168a2cfc2628761010a1c5c54a8bff20d62b2c7a38bb48ec309ec2624521800a03142be85210989017602e805e8be300d405e44c5968a13142be85f10d13400c02f45f18be22d12212c4250bd641aa2f8c6250ada2be42f8881d17f50d1e6488a77168215f46c5805f0c4a1f6c73085f103e20f9c1a38c7d010a2ebc68f8ab107823e221a3c59f18ee0d1c64045f195f20d1e3848b40843f0f2c22a407f8d120d1c5aa8b6d00fe09ec7a2407f843e01fc3fc8b750d120d1c290d303011a04a4692407f8ff22dd4595821f22ca2db43448b19068e2d5402f807f0ec2200c1c68b4909021bfc5af877315ae1a344cd8a830a4217a42f887de8d1b24244118c01130620242c284610d191dce10f8b190ff22dd43688c3710622d9a2f8c9830be2261a3b0c347252114863688520811b362c368808c8d132c141a3868916a91b9e4c682c324c9087e5b6834716aa1b9c550838d18c6379a063c38d043e031a377cc511c4d1b9e5b683470e2e2d52354c55b00ce23e21a3c3470d9243ba1a3c7f9068e17441f343478d921fe45ba8b2b0d521dcc54183771006318c3778b4921f2362c58c87df06da260c4c38e711a560d1a354cf4715ae2cac3fc8a83020e200c5a483e70bba362c3548fb487cf200c63b876086db1864781848080e7457403941f396e22d945b58b5d0f02342a042c08503e61fe402e8df483e707cc40b4085810a1fe46fa80c503e60e0c654917306520f9c373923283e721ec43c4085810a1fe46fa4085810a0e3443d86fb18c63e140298dd10cc2492c91b847508fa01ec367816a810b0014062887b11120db404280051bd6000c0f980a306aa0be443d80c5107a198487b878f045225c41fa870521b21b3c42041f3800a03143308377080e416c0f9888b049a0b541df83b701f20f5c8249230911721ec444c6c910f321e486c487b8ff2031436590d90fb61b4487b86ff21e121e642b86ff21ee1f6c6fa80bd0e2e0db2430c88b05d5215e04c8b448beb1d3449f89750be921260ca81c090870c6c43a48418d9a03e4938436d952a20e4548423386da08ca41ecb43164a20e63368663018a001402f48358ffe1b2c34c44d181de0bba035c3eb00d61f621bcd0e521e21c4c90c41498d961ffc0a4433d88f60612177c38b05dd0abe1bc9251069909a6027837902a2006c11e826900f611dc26885130b2506fe08c89f882a3013c1bc81bf00f63eec2388269047249440a8426984ce0abc13441bf88ee157c26841539bde10d419e81bf02a520ce731833c8bc7) (q (ReplayFast.packedGroup 6 0x45ca0a2c4a914ba19148249061251100d60a2803503a20ddc0a28c63028a22940a280350fce0dec30486cf0d921b3460e87c5235220242c58428901300d40a286cf0d9a03e42cd864524791f9e2ec87c48c1300d43ff807f010a051400280c50042182436a86d301f21f9c1fa8419002e398c30c8f0505551f9e8f68e0e8c1329441bdc4071f260dec01a8f7b1c1e03e436686fa806b1fe401a85478ffe01fa0fdc5e10a8d01067c2880a806b051440181fb06ee323407e80350d96010463187c700be03143e285c70032021458f8b23164e1eac7168af4806b0ddc64681fb1006017c06281eb1d16187c01a860913ea47f2304c6d7231100d61bb8c8d080e03141978393073e127c2b986d7006a25bc3e683c11aee475c85042219e5e08820fdc6c9028a00cc1bb81fa828b202436c8377191a0514240c6d724a105163ff807f004a0ddc64693030fce1fe40628609028a017c1978393002642841e08803090200d441347e790121dcc1bb86d10fcd20263fc87ff00fe2024062930300be200c40783771a05203e0128b0d16262bcc58a874d0e79202698187ff100601fc01280c50c1212042ae47ef8dae1cfc0b483bc8fcf1b6436b84cc8ee71ffc03f80250eed1d863fa852d0cce1bde02f866107b61f645e486128deb000c576452d818a2dca26cc4df09b21bd2278c657096d08c627882ff0a59003611881e7001a3302362c36f189a35b46b442638b8a0622039c6cf0d92098c928836f00e51aae24e801a8aaf155c10646a38fb21a261db82830cad1a0e17f833683df07bc33882ea83df25844af8c3517ee07bc3ef462387ea29222f5c0a7087d168640d85a086571004520421b87aa0cac193837f043517a630c85930901179e1b5834889af065400e44b789ae12da2b3c4d7101d14ae295854390920efa299c83f0e7114b62bb88ce8a4f0be47694507949a0baa254c409095109a60d581d682973bdc161814a837f177c268826903b206fa02fc05f1672141c59b430d91fe20ec1868cbc868f08541a3418b8316179a291c849076d14860148c0e8a0f1c1c41b8c24885f2d840028b3284cb0be46e5420b8476082c262842f04c913ee4ba896f19f22fdc3f192f2898b082c7fd44b78b26165c23b80e900f511b62cd847d08ea418493086cf085110ae569838f15aa1c4c7398acc87a317741f3438f871e2b4c1e8842b00a22a24236880318c60e0c2b38717159911b656987e708572b4c760842b159a380c0128ac5071a318a215c6c9071e2b3c1c68c6311ca2b4a1eec47508510f46798838f958a0094760437da0522b3a19ec5df06790dc67528b16868f098c194421984323b5a16ec2f9059106d62cd80cf03690b4e3fd8b6084b72d7c5a08f8d10b106c626c86230bfd06b64b48d2b12be2fdc0d6417f84263b5a0b0cab701b629f207dc6d50da6038c65b401f803e4a9a012c8030049023644984d480b725d46a182351c1100963fc8024806b2fdc44987e30fbe25742ff8601036214b43524025804a0d1c2be862d006a021404680fb1b16017c0a2825b00b605844c0817f186a22fc2834161868e009401a8085011a03ec12d816100b715f46c5814500be0314197862d1faa0e7c02d849f09620b4c4ae82dd12ea25bc47f882310ca35c49af83df1a6210aa16ec62d0f9a24e41e08003076e35dc1bb8c8d20b60a1c1dc824d263a004a169c57d1b1603143e3862d1306260447f8c351ae20e3c2e6425b818a00d407d857d1b16023404283470f8e18b41fa9111130626044c388ff186a34ac6b8838f19fe096c7ea85cd073d096e062803501f60fd48888025080e05fa114c9871a5633fc57a85cd155105fe4c08c35011a0d1c31686cb227103ee1a3862d018a00d404280fa81ab426421680a4811b023401a8025068e18b406a8983130223fc61a87c90f9a0f044ab80cf0b0a1b4489e40d5806a023404280c50fbe1b4406a40b18bd61f12046c57d011a04a487a408d8afa00d46c58145018a00941b8830b010a0d1c1ee857d1b16017c01a8085068e18b41cf805b263a0c246098347073e15f46c5814500be021401280c50c5a444465d83f5189203f474d868d0a85016e3168d4f00b60b4c6778306806b00941a380c50afa18b404683710162362c02f866702fe340c01a8d4f05a638b43818b5082ff362c2368c3881f71b44364849e816300941be808d11961b4436489f5023e00941a380c50c5a15f435588c8811b00941a3862d0afa02c407d897512f223fc695817f06fa09ec6db808d018905fe07d896f17ee25d447f80b1004a0d1c062857d1b16017c6b8856d0cce08a46878d8e81f702c4012817f01f608a616d8bc482ff0d1c31686c9045103ee1a380c50c5a15f43e683c1004a362c02f856d0cce43d40f88fd506123f949af88fb2142224c68440b1804a0d1c062857d0c5a0dec681817f0f921f341518c8901f6362c02f866701622bf45808aa914de1e243f7935e81630d1c062857d1b16017c333856d0c5a096c4e68b5b11a635c447d8c0111fe2fdc49185331f22257405882c284b733fc49288ff1c5a363a0bfcc8912f234ac4ba88ff018a15f407d8d8b011b017c6b885230cce4d7c99640258afa009434483470c5a03140468981186a1f24333856d117e17fc27d87cd054618040c089871a56009436e817f005a111403388d708d6) (ReplayFast.packedGroup 6 0x141423680cf00023cc46b54001904633e444f885d05f204c408383570002378c20f833f063a092c225857703c60cda0d0c7ff00fe005c04b80e510061fe406280852402260461a80cd046a05bc4c18cf9113e008401a838f05f21b9441d8f3106aa15dc2ba83091102041c125833f044a0cda011c12b0c32200c3ff807f002e025c07287f9018a02149008981186a05bc4c18cf9019a00d41c783f509522994011805f1cc60ecc1d887b31e620c22095c8030ffe01fc00b809701ca1fe406280852402260461a816f130e34ac24f8cff1b52141457f402390061ffc03f8017012e03943fc80c5010a48044c08c3502de261c69580cd006a0e3c0d08da50c3e008c1f38ee515fd00863b98803019a0c2c04b801718ee17842ee80530ffe0e343fc80c50256008437d8dd10d9e41241ee90490b360a7492540cd90061ffc3fc801703f62fc4066821503421bec02f40cd870603343e2416f804a005c9818b1302de2c2a066c07f004a039406691810bba3052066c7f9019a17740f841ed83da2f4a0fdc07f004a03947ea8aab0a0a3f620f5c86104f107464848ce2812f074404b80e503d6174452841eb8ffe025c072807f004a460440180970ff2068402f8f31002e00d40f588c7112e1a4c64383d704fa12a41db41eb81ca00d42ce875f12021a4c25441a1802e047c03f89f501ca06820e8c7ff00fe039404b8803002e27d408f86fb00be1fe40d0c1d10189025e04b8773028a025c072901e82df2c546d28b0c819b039487a40978d9a1b3c0b785c7002e025c8d48597019a01d40d0921e819b025c8d480cd0b8e1ffc4018866819b025c95391a90b8e165c01a87c50862240204bc16f0b8e03945eb85bd019a151404b80e90956318c23d87ff0d7e07ac00283d083d73b24409865b04be027c10c416f8b8e039436780c923ae098c64f40e58d92039400b89f50a8d039636487ff0436200c0f5816f01ca005c03f808503f617741bd8005112e03147a386d500f201d424f80511d4623a430c842886f7086c401807f010a07ac00b811f02de00d402f87f9018a127c3ef88ad0f5627b44c18ab10ae6356a14ecd2d1065086e0b7827b182907ee0b78c1483d703941ea8383064505c63fc852c82df03940b78387141d05be364816e8257005c03f8085023e1f7c4c08c3500be04ac5928b270f56349a095c03502560e3a0b7c0e5071a229401a87f9018a005c3ff807f1006021408f87df130230d43e28f85071e02f4155805f02561eaa072c0e5028b00942a340e581ca09ec57987771bf9039601a838f0eee03945849303151e005c589805f162a1c5c5878f4703e2200c53887f3161a049403f8dab1b4903965798777151e1b2438e8b0e802f005c3ff807f004a1ddc54780e50d961c1458740e5802e1ffc03f80251ba5005e07280170efe051436c81eb0dae05a407c816f0e861e7c1db817103f60f5c81241fb8c320f040628df503f6195468f807e83f70f9432d41718db207ac36b80c90d96166c2cb85dd08fe01e410d86d90dae07ec0f580c90b2e177402980e501f2005c0b7879f018a05143a183b7006a1b44365877f071e410c3e1817126664d220f5c017028a33d2096c7d70cae0a0c1dd412b825a0062072c017028a1b6407286d702d233d2072c6d9002e0514072807b0a7633d436b80c881cb05141eb8dc8813f146c4ac4017828a1b640f5837b050e0a0c01a86d70d961b443a2839d0772027c0fd80e50b26165c25b8f5f0a2246a42ce84ad0ff210ec2c5854b039a005a072c7ff0bb2171c03f887b0db207ac1bd805f0da200d436b809f03f60e74365838f0256033414e87f9018a03941cf812d8bb2041c0118a6881cb17642e3807f10f6017c01a80e5071d04ae2ec85c700fe21ec0a286d903d60dec02f86d1006a1b5c04f81fb073a1b2c1c780fd025a07243f88b9701cb04ac30f87ab15620be422c409f828a0e741dc86d90da21b2c36b81eb06f60a0c30c81a10cae409403d809f01ca033429d84350fe204ae062807f10f600d402f8145071e2e5c09544598ae63dbc2d5412b9d160e7c3b18fd481cb07ac0a286d90506195c03f839d077218641e086d10d961b5c01a80e5071d027e0a286d903d60a0c32b807f073a0ee40d0807b0c320f0436886cb0dae00d41c7809f08b20396067829d01ca3f5418482f9025511662c680cc873b07ac36c86d10e8a1b5c1bd8287050605a4064816f00f6006c29d8459204a145c28985990bba0e7222cc6d90da21b5c06481eb050605a403d853b050e05bc00d874506f6165c2cd85d90bba14441cec4ad0a961fe4350437b850e0a0c01090732092006c2a08dcc83d7051436c81eb0dae03241df41eb83d60dec28d850d0e8d0dee0a2937683d7165c2cd85dd0d9611620a2c1450db21b4436b80f900be1b2c0b491d701920ec41fa8035071e1ffc254840d22e60dec0628fd503d60e7a1bdc5c71a920e7429d846f0cb507ae17c8f58828b1b640a241d1915a3a2a0a2c6d7085a00d41c7840d018a051420584a903a20fd436583bd0da20a0c39f874506f6033407e8f31025a053c7ea830903d60be41ab8d2e8b1b14ec09685e1114607ea29dc5c712350dee02f83f501d246a4072807b06f614ec2a2858f204a16348c686a08b1f14742c7918d0b17200c350437b97ae3f5418487af073d074636b83d5053a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5a042c001157501fe0008a8080df00045ae405d80022d4a020c00116f100de6fc857301823b0c3de88450c0100962cb859b0b8a270a002c041083a0014012809d006e0d4412182d504920edc1df86db032a05e201bc0250142010420e80050a560b5416c82851f3e41fc1a98037024616d4347845300ba17a42ea80411ee2415202ec0010082009400280a1083a14ac16a8037214a0b6483f868f04da017c5b88b650ea62d745a3885912ee250439a878116d500de01280050142107429582d920fe1fec4104025800a107402e803703ea009201bce0f006e148a02ec8e100020104466405380022332020c41d00820d4402e8d9717820b54029804111c1017620e8041086e0d2a029c6c90499010620e80050082150c1db4041800a1074367803705aa4d546aa83b8806f383c14680750381009686483b709ae0efa00bc0010641005663c855a8007177c0564001802a1b440018001023e01bc02f87ff0ff201fc88988ad0189000e3648014800300543648037004a200c0208b1f002a0e2453b805d0962014c000838f18b2031c045400180de017c0428001002e000a045c037004a0a2c00a406f80de00540128037070628f2037c6d1002b00545ad8037004a017403787e50e462a62037c01500ba1be45ad401580ba1c4400a88d30e12017200ac05d269601bc3768037004a1f9400a839f008300dc1c188a5004900563768037004a1f943fc80c51006017400080030ae6122c02f86fb1d161c2400a838f07f60102037c06f0dda00dc0128383114a009401b8a910fca0e7a042c037004a200c1c188a5010901be01b88030706017400080030b3e122c3fc80c500de0fd41fd838f069603f42d688231306021440180c500ba336c5a28703018a1bb405c830680df01742cf880300de2d140428cda80df221c02e4041820e3e72012c7ff0082101403f806f004a2c3c38a805c80df010420287ff00fe009402e87091ac901060a287bf02e2151c401805d162a2c34020805f04e21cf2020cd8b00ba2c5401b8041154a17c47294041900600dc1c1805d096202c201bc8030ffe1fe40628041006e0004001807f004a2aac58a8029130201bc0428ce11b4101be000800300fe01040128aab0052248c45482fb161a017425883f90ff2031401b806f191210947088a71071e1af41ab8e2702661692037c04100fe00943fc81288083025c03780370002000c0458f850ff201043ff8803018a0e3c6a5807f07f6021427d87e30da2445c4c088cf017a0f1c38d40978ff2200c0008003098637aa037c6c9006f01bc00280c51b16200c04b806f019a0174042803720422ad201bc0050ffe01fc0628d8b00ba000400180371302468436586f9002903360378005018a362c401809700de001406687ff00fe031400080031562021401b89812401033603787ff00fe0014062805d0962000400180cd24023f6401b8980819b01bc00280c50d5a362c00080851e62229426183770cf101be0a2806f019a03942a3412980024562072caab0ff20004001802912461ab402e84b119bd03363ff80cd00fe01bc02f805d01ca1c2402e800100062ae4593802903a1039602f806f0c3e01740008003156a2c8c5ad802912463b92066cd1900de1ab43fc80c50b8e017c0008003071e1ffc03f8db918ee4012037c1450f7e01bc4018b0d02e2025e2e3800100061f6c63b8efe80df017c00080030ffe200c3fc807f15622d0458f8b45018a00a44c08d3080bb01bc02e814515e501763fc806f018a025c066838f03e2000400183fb10063d1c1c687ff1a0601fc0128b091b2625ac02e40cd900603141bb86c90ffe340c6c5836d00fe37d401286cb0ab9025e03780e5012e033406a8128825709046aa40cd8ffe01fc0128803161a033458480c50002000c5558deb005209044c090131931039603780cd071e1ffc03f8025161e200c037802513622c24062800100060fec1808085161a264c4c18981125a33e44118c3511723adc14d8093049608347a388d514e2364c58a85af19ce40243ac844b0c8211a40f186e0819b09ec04bc7ff00fe00948c0406f812e1fe40378af5018a03341c188a4819b01bc57a88a50002000c55487ff00fe00a44c088a900de2bd41a985391c6901be037809710062be204bc5dd0f8a0e341c1808b8002000c4018e9e80df01bc1bb8c630ffe01bc04580971f0a1b5402986c9018d025e3f6808ba1ea2bf403f806f0002000c5808d4f0ff232ac0628aa90f1200a44c08cba80df3cc41c7808b00de1ab4000800318c61fe41c18dea80df0e3c0458001000620e43df8a8d14de041c1ad806f00be15cc457817080df0004037800281170004001830110720e346318a6f160226b4083809700be00143ff80c500fe0fec3f18f9d1306260467c8823186a22e480485ab0aee15d427e8eb710c62364320822d03ce12541d7808b02c5025e0008003137e208c4c187f913260312037c0050dde031201ac15b0041008e002805e804314fc30e8602802f15cc6634001812e200c01080e5002e2144000933f1681005e40187ff00fe005c04b80e50ff203140429201130230d40b78021019a0c2c01a8405153a01bc5ad8705091a2d42000c8030ffe01fc3fc8017012e039406280852402260461a80cd1b8a05bc4c18035071e08d409586190c62008c30f805f0342) (q (ReplayFast.packedGroup 6 0x38a187c3e1064e0c940cbd31b03d905162e2847b01521b3c4f483f1082201e4263408d85f21bd400280c680931d443a7820c806f0dbc02e808d0a9600dc06382f9010a0dbc02e808d122e085c1c083d5064e2f540244037828a022c046836f00ba047c066874905b6089401b80230a5a065c05e862d05b602741ba830f26b2121e364806e861f1eec4c1898111fe30d468a85850f9a0c3c0424197804614b416d809d00ba0f6c3ec861908da03143628ce1010a08a425885cc806f0514045811f0c3600dc4b987f502ae14b420d8542806f047c0a2808b0c36023416d8225013a0cbc09887bb01ca02f4002852d017624244918981006e39e44ae8e8107be193a0a2c08d0f760dbc02e811f019a03943a484d9028a121c8fb808505f20bf417f80c705b60274112850d0fb202f400287570c3e065a286c36f00ba023426c848723ee021417c80c705b608940a2811f07820f6c05e80050c3e14b436480010431051626c836f00ba02340a284878dea037c17d8375010a320c0788806828b008c29684d9011a04c408f874923ee021417c82fd05fe031c0a282db080e14344c18981104630d424390df0179121e04e836f00ba047c06680e51b8a0cf431080b9090e0c6a26cc08d06de017426c849f0ab647dc04283f305f2031a2adc6f501be411417d808489b302341b7805d09b2152e37a80df05f601cc04244d98c3202343dd836f00ba033407291f7010a0be417e82ff018e0b6c04e82250a9625cc05e80050eae065e19e81970172188426c831b0bfe207c243454b811a47dc04282f9018e0b6c112809d0c321eec06681570c0222fc4c0854b0fea14b400880c48a97055c30c836f00ba047c00286c90a5a00042a1408d811a031c1b7805d01be0be40428bd50a8f048c36480c50e1601ba046c08d09c313bc05e44cd8d921b3426644759a5a166c23a86cf01f1125626984b687e7101c24f849520c248f403d8545076d065e05e87bb1a0a0f3c4b7821911261cb2046c36f00ba1d2404686f505f602143fa852d06d60fac08f87d9083618641f883f3011614f45de846d11f6199c60b408d80fe047c1ed840712e61f641db8157032e331430c87f50a5a106c2a1808d08da13842f5408d87b61fd429687d912e6065c0ab8407076e0dac042808d0a8b09fc0bc45438f76199c6b987de82f31b3407c408d8c321eec32b807b011611b46588667011a23ea071c46d00f500760bc801d01c507b61de82d703d914fe63482ea8a77047c333856d1c4914e61d7873902ae134c14e452b84ea09dc02b452788b2103c00d43ad878a08321b0c36100fd0da607284c9098222d41068bbf06d239d21b7c6dd06dd008645f883f004217f42fd8034804322fc45c83ad0e6209dc01044a58b92170469684a51add071625b81c500bd148e733890723d212b2288c5df18d9143608f80cd013a4d6403786d50da603e47078821095914163dd85fd075d00d639c85ff04ee15e401a44fb89f62c9a27ecb83133a2a7227dcb250e9a2caa1b7c0cd018a1d2c02e40fb8daa1b4c1b79251186e03ea277c0cd0e9a0312276c32109d71b240ad44e98d920c82273c30b06ca0dc40148a8289cb45d43f444d7902a2fdc2b5866d197a21941ef895d09760baa07dc6c901f50f4615e86ae85db19dc1e8418d831a0bb2268c66d0d4d01ce3668072898f17cc32d44c38be6196200ec5f3003905e62f9817880bf185402f44b78c1e017a256c61300bd03e607c805e82d705ac02f44ab89d6017a24fc64500bd1256324805e891b193402f416782ce017a0b6c16d00bd05ce0b9805e88ff191c02f446f89ce017a236c64b00bd116634b805e88a71a2c02f444f8d0e017a225c68500bd10a6321805e884b18fc02f441f8c7a017a20ec4ed00bd103e349805e880b139402f43f989de017a1f3c4e900bd0f7601180c087a315cc34643c986b2149a03ec43700f90efe8ce80c4843f0f2410f425f84be3b220a8c5df02a104061c981008777448c37a43b1904a0272068c5d701a106c62b681b0873f01e432f40ad8d9202b20d3c1a7098d00b650286f4801f00b4007439d881e3ffa1ccc5df09a10e3e364844e871b172c5c343898bae243a198c37f06610e1e2049272870b0e141a343838d6603921bec6550f6d080610080c686f722ac04543799402047a1bbd10d01790dc695186f486db492405c4355a2e201721a8d24701150d26896852c86833c2c08f433f96fe022a190cb81010906460c88122860f11cc40842d58c22017a14ec61700bd0a6e38480b885170314037870b02450a1608e86c084fb2db44cf80bc81ef03dc3e0827b86fa0d7c53d427986920dac1b98dea800f2834003898080030004775427180020dc2126c001073109260008792848700041bc42258002181a0f9c00103e5037e00080de843700041a040578002015a015c001005502460008090829b00040a6421980022f7a0fdc0010d31034e00080d283c300040f041f5800239da0f8c00125a90746000913a838300045be41a1800242aa0b8c00122d505be000914082c7000482e415b800243420a2c001176104ce00089fc8253000464b412380022a7a08fc001168d039600089d0819b00045b240c780022b52062c00116d503060008804817b00045b840b980022c0a058c0010bdd02760008b28812f000469f408b8002) (ReplayFast.packedGroup 6 0x16520d7ce0d19c106262ef85a682fb1c2c3838122815b107c4f8405181d205f402886c90312175c056418982fe1f044af8bf717462d845ad90f71df905fe1858363032105f636480e9051504861b28c1e81d305f43fb8fb10d9205e400186cf0d9a048407491a907461f640bf8189010a01fc1ab80c7085a2eaa0c4c35300e210b41a5417f82fa1fdc3678fb10d9a03a41d187d9078211ec37581f70242033c364817f19aa0c820bfc17d0fee1b3c7d886cd01d20e8c09086c902f2194423d80cd018a021411281b511362fdc670800c82fb078c0be81af13e203020bec6c902f2078c0d7825904be062406786cf0d9a032411e8279204a05fc15682b70e920ef413281e30d922db45ad8ab902fa449a132c2790d9205e40f181af04b209944cf427983c606bc06042658d9205e40f181af04b2107c190870704c9096630c80cd018a02f4296809d043a36a433b841e847b0d4c36786cd04be06248d480c90d9205e4056861903c6000c038834d047a096476b874900d2371c1de827912c2060213ccc3509ce1f2455e4181864232bc0c08a7a84bf078c0d785d70181087606680c5017a08946d441e388f61c04654859b043a24720d7c0230d9205e4276827d035e078c132825f0ae6182a132c6c902f2000c5ac8b5b14f61f043a6896104b630d46b389f084bf078c0d784ed04ca40a4002817d1b95078e364817909da000c13e8023019a01bc062807f013a15cc0f18005018e0be408388cf107624242fa8df883c71b240bc809d0ae601bc0be8eb3034106be364817909da000c13e8023035e15cc0f1807f06ae10ac00283711d6a06820f1c4ed06ca469453e8a7f000a1d341b88eb51f1506be04e836514e506061b28bf280071b24027800282fb0bec37a870715d505e612a847b015218641318ca90d9e1b3406485c5231a12748d485bb0cc205e413e817d0301066e2e286cf04c61b348d485bb0352463424e847b030a10540cd90a92349066e2e286cf04c61b348d485bb231a127412a847b030a02a430c80cf108e008c20a8c290352131c6ee82f30a36097c375843f03ee0f0440641818b8a1b3c13186cd235216ec8c6849d08f6061465480a90c320954423808500fe14b40118415185206a426390a91bba0bcc28d825f018e1bac21f82f906ae06020bec25504c632a42e2847b030a1b3c366918d04fa02a430c80c9093a46a42dd866102f2211c0be8ab914fe2dbc1b28023082a30a40d484c721523774179851b04be2b4c375843f05f206060fb83c1066905f613e870716c210bc55a8b5914f630a43a6825a82f345d43ef8981186a09f468f9139078212a41dc415981f212b202ac425085201ea024c173077100de1ab807e806b19842564001800213bc40080bc8043122c02a400d8fea14b2000c0010a5a13bc3fa80bc80030dbc01a874906de017401b802105160c9400680cd00de000404582e100920f6c3ec848d08da01ec10991cd073e149c136827f01ea0fd41d989db053a2604269853281eb05e41dc404986de017401b802105160c94066808b00de0b840068bd5010a0944000811f017a0124063808f880e0a3a024c0e5009226044ed8f911b7a100416082c305d623bc3108a59079e03744ba8977113e39ec41d8941063e13240f28cc0809318b43aa87570e9a03946008c35119e296431080f5044e1304478804913b63e446de840105d5012611680e51306261c4998d2b18de1ca425a84b30b121ad435e80db0ce61aea006c36f00ba00dc010828b064a0004037808b019a1bd400680c709c22e544c089a71172260c41d8e7b19f20fec08f80e5018a1d443a781811ac20ea413a827709820cdc02481590c5e05f4047418187f61d241e087d9091a11b403d8213073e09b41d781810092218c26081af045a4022047c6710aa6322a006c6f506de017401b802105160c94066800109c2022c03787490fb60b842cf832f04a2047c07280c50ea21d3c00685710ade023c6bc89831302261c44f8933117220fc6958629010a0da413b873903360fd41ff83fd03c614a4637822304f1066e29c83a9081e116429383c10566081c142819b0fb1078e160805711de22ca047c6610ce619c404789db130222e441f852b0a71023e338867301ca0fd41fe845f08aa0b0402b88eb11ba09dc660893f113e24cc384849318de088c0f185e71d5e0212006c83b119e389449f8983126219cc33889db1dee117c160808f11d612ec46e8883001a1c24637849308864c4a192c0cd00de14ec04541cb8d9e05e416b81cb0a4e488c14e849d1ec10b8604e82252405008601084e0851f4a0c5d541eb858a07aa010c36f00ba047c3a4802107b61f6430c847f018a199c3649201130e34ac14587f719fe02e2010c36f004201bc01ac6c900b9008601a86f506de01743ed80370e921bb401087d9018a1e9c1f583ed181a0fbc21684391bd611f42cd828f00fe0a4e288829a851f0214066878f0dea04c469684851f3212b414786611af22eac4c180c719f20a4a010c11f0cce03343c786ed006a1bd401b80e50e921f64062920107821d443a78e2500422602149c3fb06ae25c45dc8223013a0b8429340358dea0dbc02e80cd006e121c08f847f0cce195c14983f1010a1864072878f018a1d3c6708981117222fc41f8035119e1cc426e80210a0a0f1422a40e3891a))) (q (ReplayFast.packedGroup 6 0x1f495b415397ee07fc6ac82ea803f07742f28dd517de007c1b6802a8043008401b410b8802100c20b403784ca01c401b80848213042c0848056825f02f405c80c5023e08942df4021804204bc0fd41358ae6186c73c858501fa04d2097c12f0fea0554010812f0ff6047c0118265010a0be40628355017a049c0a9896e83a33fa404e41538046054c04e857312a9054e06281170dfe01ba097c24902aa00841a98153100204bc0e041cd8f12388a0a9c249004205540e680c506a6010408b8153049200840208117044a027408f834904ca021417c88cf03a1054e04e804f0ad615cc045847f0732177c2c98b9d02a615a425b41d1921226046708885019a0ccc5ce8e9b0732022a0e6c775034b1b440e041959fd20e5461a88cf13121f2c0498dc50aea019c18888d708d21b820aac02104bd04be08b804f03ba17945f78f57037a07240978069256e4bf2097c6c700fa159495b877c80b3013c6ea81e9098a46a424d830680430084132835909d100ae2e9804f03c6046c0aa801b003e067419d402183a204bc060812f017a0744062834904ca02141ab807f00b21d24124835303ba008400d82f3034a2604015843f07ea0652015c3530e92021409781d1017a09941ab807f03ba0164010801b04920bcc0d28981018a0d2401581f10de900ae0e8812f06921d2405e83c10f9625d40348353010a09941ab807f03ba0164010801b04920bcc0d28981018a0be41ec90611b3614541268ce10cc21b1c015883a834b30d401487cb0dea0f04204843e832b1f843c4848680430994042835700fe077409780bd03a203141a482f900b21d241248251034a082c15283c10f9625d44b78cf917ee00843b48d9b20c2065437a83fb13ca1f8c77b8e5918d2198416781cd062e03f467583428043074409783490e9202f415283c10f9625bc5fb82b700d20994042835700fe077406282f9049a1dec1638ce10a2a0ccc33081770d8e02e42e7802b013a008424342a58492099402c808506ae01fc0e88349018a04bc05e820b03ba1d241a992b7054a366c03d824d123a145428c82ad130230d40d080490dbe0cd404542ad9cca338437a866100921b1c00885cf01390a9609782ac8517012437a416584ca02141ab807f03ba30d401487c90dea18640b2804908a21b7c1a8420b89521bd4014898103e33964243412f90021d9c0e8805903e20d24132808506ae01fc1d181db07de03149b082a507ea0994042835700fe0be41248353009e03a419d83510036046c04e82250ad61394105812e83e307441a48767049a0994042835700fe0e8c0ed841b07de031417c80e500b21b74124825106a6200421f811f0fa60b8c179801b03e2156405c80e906a20a2c4c18981104639ec08d809d05c23a6c2b587270212245418d89368237046c0f1428b9cca1f7c3b086f483e31d243dc828b1279078e2e981e883a31fd405e805900460994042835700fe1d2412480c50ff6047c9b0861f10b225e469581e303a219840d482f319fe02e49ad86e904dd07463a480c506a6092402c8265010a0d5c03f81f10ff6047c0f180bd004621644bb895126c20b9417182f505e610f400d811b039a074428c826f017215646c287b883a31dec3d4879b1b320742172c749018a092402c8265010a0d5c03f81f10ff6047c0f182e5062a006c364806f063e1dec384936901710c7e3d087f0862b076432e811b056e4b2c0e642e58e920314124805904ca02141ab807f0ff6047c0f193610a3209bc152c34d017109be0278f9683c702f4011861f04ca021417c81d59a0e027202cc74903c61fd43fd826509da0d6405e835700fe031407280230a3e028408f885912f234ac18f861f01723b9404e81d50116172402c832483ab156430f885912f234ac4ba88ff12ee15b467f9299131e160c62e8a550d7a19a418a831308ba0eac0ea86bb10d60b9418d826f05490c7e13284ed06b20d5c03f82f900460cf41a8861b12d9078e36e874904ca09241a9834903c61ab40da80c5010a0be41ab807f06de02e419e8351063e1d9c1d1824d0836076c3e98271013a0894668856b188217344c18981122a03f4084862b11fe39ec6cc800f1df509c602780a1022e12742e983391baa133c6f782e31942153429b87b905aa09c44a7436f836a03141a6c709090d0a2e3b8874907f60a2c37a82e30fa61ee43b0894c863f1ab406041e384ca092418f807106b234dc558834d06de366c07481e286df01d48e7434d86a60924132831f06b22ac403881dd1a6e0d341268d9b03c60db602785630bca37546f78db2869b0d44132831f06b22ac44008abd00e20d2469b872b21da0d341b6807b123a15840bb81e286db01c4124936903c50c7e1a4826504920d4c0628085023e0d5c03f81dd063e0e8c6cd80bd049a106c364806f06da0d441a6836f00f624742b0817705350dbe3a4807905ea0a2c46492550c32189424a436d80de366c06280e905350d8e11a820c869719dc1a5434d8cc2113c1a5c6251b510cd62ed8592863f0c7c08f43258e1201ba18fc801055b01dc03a89aa85170fd41fd843f20c21bd2142c07b04fb05b4256414f883a113c25b40ef8ca603bc0a7427987ce12da00fcf79003d097e12f8d3684cb06d4063425f8e260d5212cc707159d08f60b6805e83c71c7c1b641b59a6e1c1c38983550d92) (q (ReplayFast.packedGroup 6 0xfd4351400b859a1f7440a8bf7117e15cc6da81a510ca0b3c46d800b1e461bb40c789450461002e00584490a9106ee0b683b8825b093425684b70b9204b20cec0b11a5a06ec2c941938b2611dc0ce8d2d032509860b683a2844308844e39064849b23f425b419387ca064c5fa87d88493165c0cecd2d049206741f18f9909e1092694e8289048f01d4278412d9a5a04b2122c05305620102110cb6f138e2c9a105caeb14fe2b4c59383011aad06e60dc859683c729b40928ade838f1b4402041c3981606f648687df0cce2c7a0ddc05f1cce12b20dcc1c50a46164a0dac1fb195613f20d7cc33138e2c7a02cc32f00420fac02c87d8834b06e45304199848e06620d0c66905d5064e3bc8192832b351485c87a51731064e03d86570b2e06743ec416b818e1bd406f8ff482af200408f81570cce064a0abc11f0e5645d40b5808b000203943ef8981117e20fc39a826d032615b430d81bb0c021bd40ab83db0779064e2368193010a0fac0d087d8832711b4062806f0e560004011852d0326260441f8a1509a6017c0ab84b70cc245d439a89871a56260c44f811f02d6022c27981950dea437c0d0c7710081065645c80e504e609dc702806106d213041d68d608327008c08f80c50a5a11b4395806f26b2338491d809d0cc20fd425b850f08de437c3ec86f507d610dc7328deb250a031a0b5c06f018a19541494167823e35ec29641658d92195428881fa826b1cac062852d0836334471089830dea20ec38b82f9024600cc0634025986611fc0128c0d07b60fbc3f187e1110a198425b84ad0a160f9c7ee85930b3645d42528154804b00943f1409f88fe1f6494e876d02da08f42a084a90d290096619847f0fb2198433684b7095a009409a8155013e1b2491d409f88fe12b425b8d5d11ea2f0c2c9859b0b92027c6968f4d1fba129491d415590ae0b1c592413588fe4a746398193025b23d42cd402588fe1f6425684b7025a4a74639876f083a0fe439d8167032605ac4a4801b0b36009425e9111048a1bf2096c4d324761b246a290d910ae4bac592409f88fe0fd404f87e30cc212dc25681c3221e166c2858c0d1eba1f6204fc47f21be12a42048431025a02c42cb809f044234b4256854100bd04b623f8527096e12b420284ab02da08840ac83a31f32009208dc41d096d016e36c86d708c901661a98c231906048c1ad807e809318944b640378052402a010c265036a021417c8037018a082c01080bd009214b4011805906a215b4312805b022e01bc37f805d1fce1b2c00040a183b2046a02dc02106a6092401b820b036a012429680590ff6047c01180bd06a21894062808501ca04c404e822500b6263c18987cd1a2e30d40e789090269016e47d8c0111fe2054491805a80b306d4024852d0416092404887fb00b1024636580e880b306d4024852d004202f401b820b018a099404282f906aa1d641308023017a047c30f81d4809306d401080bd041612c4132808505f2039401b824906a60284000841b00b20d540e08117013a0124045807d023e32ec0ca898080fb177c1cc8117009e07740aa8bee809306d401b82490416008402c81c1022e02740508001049a02f4062804f04ca021417c835301220d2c7f4883b023e25d40ee85e5038e06847ab807d009101660da80a1083600041268021017a031401b82490416013c132808505f20d4c9b480e906a201646d48ce10c5a18944c0811f186a07742f2860d025a06847ab807b20c2102c0b24059a6d2013c0d2809d044a0d2c2b581dd0bca183402c8dd51eae01ec03781bd033a4c9c14541a58962021417c80e5022e174c03781a5023e07746ea802b033e078a0d2cf6b0c5a19cc338897511923f9c2a8893308021684637412d83ba0154015c2710055028636581b5034902462b582610139008601080a1181a1f640da80370416200408f80910fea0d2423f86670c320ab40628265010a0be4130809d0ae63d6441d81af10be0fd448986f51a1204b2130c117008102463fa834906a20ab41aa80a1036a092401b820b10020314132808505f20d4c15b803704160ab40488117036a0702048c2490142123403d82f50fb60ab460680370042082c400804f036a03141a9809d044a15ac0d782810da2024413082e18dae03e41de42b78c32047c333856d098607340ed819f00de366408b80fd013a0bb44df42ad814230340da8249006e00841058801023e12c40628085026209941a986dd26d20cf43fa807b06a20d240bd81db0fb21864246819f0cce37546cc85d301fa02744df85cd1046072490240a181421b2415b41af84ca06d404282f9035e0932130d2a104c1078e2e9804f1fae078a050c1b500de0ab43fa8349049200dc010820b1002099404282f906a60adc19e87d906a21b2c21c843b049a0ce417080a100550ade1568079049200dc010820b009e0d4c7b184390fb10ab63fa8349036a082c400811f018a099404282f90c32195423685130a2e0d442b68667055a073403742ad836a047c3338351006e092402781170d92132c04e835509060bb47a042a58c5e18ac1e982911185097e05c87150189082e0da80b9018a1c2424381fa817f02fc30241f185ea0f5c14192d683d31e342f141c9949a36f43ef878b0755071e02781170bca06f47ab405983ba179402c41559eae07240e3838900f6) (ReplayFast.packedGroup 6 0x1f3c02040ff80a6002c07f83eb014a010207fc053100200245a28a7f157232bc4af8bf70016010407f80990c461f8a07fc03b001503ae08981fa8013014c005800907d61c4c05281608153101c674400980162004004871301522b946f5804106ea09040fd804f04a502a63838b4d014300cc0294061823a01840508ed50d5501862e98b848013002c197880101521c4c59f8a7915662c3c0048ae500a600cc0204009995e25a4638895f17ee25846338c0106ca036c4e080611dee36ec65f82fb1e1a0bac16182cf05ee340443b882910aa0f0c10292170976135c00485890222118c79340a990021c4c59f8a79156632bc4af8bf701d62d3c67086610cce436423f812d015212dc808890681d71c4c005880101fe37ac57289731a5a03aa07fc71314f220045598caf12be2fdc00586d1106a2d3407f878921b21f7a07fc0ff0b8a1b6415984f1093a01d4474918a81ff0dcc2e292851ef6091c47440eb92e6101c1ed8d7720de195c94e859b106a11c40b4400b801603ac07f81431002002c010824906a9050e00580ff16a2050c02183f6828703fc0a48ad307b6002c0108ab905f2050c58a9051164e092624b8243822e07ea0a1cab900a620045a28b510716050c23f87d90486146438c877916020bd415a8fc2848711fc71f8593005f00bc593414385f201040fd81171bfe2c9a07fc00b01d60524389800b00422d3c40081310f82257c5fb8ce121b21c7c1a6816081d7010c07540818a4e046a005c00b00a5016e2b6861b0e5d002e400800b0102016c0e383b512be2fdc8e883510cc2199c07f885724ae012c8ba40ff838e016c1da895f17ee1c4c226404b80d61b5410d848d08da012c198405b81020dfc1f5880100161ddc45b830f17d20824067931b172e0b5c1fa840b204e016c2b680ff0cce198433b8b1f109e280207fc7e31306010447f8b7700d50206400800b00420bcc3e0896112be2fdc5cf81c7010247441a8844d0ce619c4455871301fd02060e3800b100200843e089691a56257c5cf8bf712c2319c60082f307261ddc0a182490ce619c407f8081048503fe633802116a22b4c55c8a7f05f2036c46783c900620c4a040d0cd1002002c01087c112c23004633895f17ee2e7c4b48d2b038e0e4c3bb81430492198407584b1010231c441f80ff008105863838b4c81ff0084250821b01fa21cc14e84d305e2011c0b08ddf01fe29e20b0ca7d02c204f2124c2f3004208f45a88ad316c62ae453f82f9114e036c17b81031a022efc3ef829f0f22129a11ec2f300421f1c6708ad114fa2adc17c88a705ee34045df829f03630a94348408180421f044b48d2b12be2fdc4b088bf0102050c333861b19c225740d8831082e70a7c152411b823612b40b9801a810300843e0895f17ee25840a1861b0cce06b418a80810fbe316c0f442238e3e4a2a0b1c59f1592198418340f7896e12b47b0916e80b7016c1ed848d08da2e7403d828305ea0a04170405b87b61f6494e823d083a1d042548ce8801707ec005816308fe016c0dc85c50446260c635824900d603da124c0210f81088e40091d106a2028c1ab91c880b7058c23f800b03f6200402d80210f82257c5fb83590446092438990d88493016c01087c112be2fdc36891a0844717143688597234234b401a4163801607ec0b1818f0032016e1f5837f00b5063e1be842682c7002c40080210f82257c5fb81c7013f474433383508017002c458865700d60102005c1fb1002008404f800b08fe437c0c7815b0f82257c40a8b9f17ee058c5698b2714fe215c0838f731bc648043ef8223035f120c49341638f82257c5fb825d1a71002e40080210f82257c5fb8961072612c412481bd035e056c74b800b02c5092601087c112be2fdc1ed8041074e3514439866119a5063e2e281930b2d027e1ed818f08fe027c13e929c831f200401087c112be2fdc0fd818f035e0fd41ed86a30db21a243f7929c831f0f6c40085c504921f4c0c786d10cce28021accad3168a2bac1abc3fb00490d56569885715922baa1a8c7d115c506469208190869b29e408b8afa86931c7c38387c115fa1a6c0c0434387d63e2219cca9b1cca2a2219ac2f9119d0cce6708ddf0cc2125212ecce1058e19841fa84b724724d4a00cc09b003209744af8bf70666474433b8b2486671e0c199420ba14628a42cb409b95a6026c10543339cca256a00ccaf115d22b0456f915b0f060062105cb6f15a62bac1fd820a863f30040408c5d06b906ae33481ab0d6d0b4642982eb021e0b72086c61b0f2e160c3318c791dca021c08682d0834319940d0431b96221c3c5474317848a03aa18ac6670ada25844af8969035a300445f8bf70a9e34ac08685830bfe25742fb84450fd50c4e26482ea821b18ac08640818ada300404041cb8d9e1b3494180f90396056429384192159072e3eb81ca834b06944674081917e161404084d486231ad40d686e6860f25844af8bf7173e389c01f80fd0262086a0e4c1c90d6d0bce1c189a085db313c4da42e582e6114c25642e396222ad417b8a7a859b2c5455c82f714fd0ade8ba8c2a855b112c94185ba852713fc35442718aca11e4138428b8a0618ca144c44b0b710416045809d0ad60412138c3e70a390996250933d057a2e4a126c16d00f508c61d187d503750416082807e834b0bf4341418f8fc6)))) (q (q (ReplayFast.packedGroup 6 0x2c5a28ab9162a2b4c3e0896112be25a46338bf7173e34ac6de83c9007e025c30c80e31d0e3a04167885501662a7407f84b100c619b408786c918063dca031ce810d6a1adc3738063075503fe0058009004a028c58a8ad310022d1455c80210f8225844af8bf70162319c4b48d2b173e0f24098803f012e038c27e80b3a6d2027a04bcb4515a636f409890df012e0e8c740817b07561bdc35b403f95a62bac4c9803e812f2ae456982f9168a273401087c707260f6c86f83a303b605b40d180cf077e05cc18e400b8016002402dc72102b9002e0058021014602c401280091002016c0a4936901c6025c60591d10cc219b405985d3095a12dc650850905de108413740b3958e2c947328ade812f02c4012800902924da4071804f0716002c01083db21be0e8c3e081db02da25844af833b0346319c5fb80cf01662b4455b8c9303ee09ac13384331b2e212a02dc00b004202c4012800910022d0c02d936901c6025c4af8bf706a2437c059c2c707ea08c2051c025001202c423f8f1d014613f2058c0250012200405980b1168a2c54333856d00162d8c07f8375029a389408a40ff8c3615b43338ab9139a008456987c115920be44b081ad122a391418f40b1804a002407f80b106ea1ed2086c707212503fe059802500121b74400800b0162074c07f86670fbe260c4c388ff104634ac16f86c9009e199c3838b110ada186c08686b71646073c2e98cf681ff1b241bc40b18016002401080b10042002c01288011d2e070c500811701fd02c63e0895f17ee02c2017c5c9005d02ce051802500120cf427e405b900203fa012c0091002009402d8b4501660fac31485a906d6083c10b814d0222038c6e186c9099a31cc5ad8099221238945b1411180b629fc0048025016618a454e836726ba033c4008b4520ea370c58a40b380b6009400480b3022204b605491d88223016c0888b15016620045a28a7f157232bc4af8bf712c220fc6338365139a009400483730d9605345b181d3059a34043f087df053e215c33886c903962bac65f83971cde1152059c80100b62d1453f8ab9195e257c5fb812d0011016e0128009100204e402d862926ba16a41b5931b041e085c05980e30d92133402f84ad0a8210d441082b324d902ce012813900b64d7400480cf0c52200436583410cce050c3ef872113062a3c47f80b282871e0c3908a9a80b720040128009028637ac02d80a90d9200b2054c973015205b41d190df0a8a038a02dc8010272050c0c887c112be37ac15483db06821c8402d8a8e8287002c4008139004a00240e986c902860de4190802d05f60cfc0aa8365195e0bdc15b896112be0f0c1e2839718ce20fc5fb8bdd1e1a11543838e6f16b105563838a7a8293027c004414386e60f6c2038973198a081c95b8d94827300246e181118016002409c80a3032204448ba8ee308fe12b4696859b0dc605a2051c0090016028a09cc1390cce002c00481d30fbe260c63587c10d92060209cc00b001220041a080a381d2027e364939e804b002440080a315a62d1453f835f004a2c543e0895f17ee205470f800b02722ae404f814315d6052492b409f87d62fdc02d809e827320045a2835f0f82257c5fb8b631b7a25a46958b9f12c220fc6338c01162a273400486dd08ae2eec1e48139172a05260b1917482730a7c06d935f0f8e0a946588c5d1d0216242b782c3059e0b044608943066e23bc1e981e51e92018c3b28736804b00246e180a3100200245a28a7f157232bc4af8bf706b200941ed83f5027211fc3ec81bb074504e653f8ab9195e257c5fb812d8d9602c636485908147002440080a31bc202c43e0895f17ee04e4005812d02861b2492687210671050e1f5830f08620ee4118931b21be47ac071412d8d9204b209cc139100202c40518de10f822584633895f17ee2e7c4b48d2b1bd6002c0a4866102860024088924d02c218643e9831b054e37843e0896118ce300412c815501b63ecc5dd41559d9629ea0a4cce1047a2c4a09cc80101460d02058c0091b86028c6f08009001604e40a487c117f202c20a4c6c900a20c82058c139001620040518de10f8202c44af8815029211fc0ce8596829306f474b878318122b440928b248273028c004814308fe04e427e41438222002c0518de11002302c096c591057d028e004834304a2002436e88010f8e008409682f3001605243e0896112be3004633883f17ee06bc0a186670cda19cc33880a31b022c945398b0902aa1004732878301b6115c5dd82c305820a7c43a88ef054a08142c481e509ee1ce20d7c0210f8225846338c0105e62b2c53b8e9715622c7c8de8b0d0386036c22b8bbb197a3c4c14f828a8293002c400812d0042002407487c112be2fdc111412d80420024005812d022245d40a487c112be2fdc2c881430cc203d43838acf172a2b9a07ac16101ea084c0714169896e1f642858c0c81eb0f6c0b087d301c61b3c17a91cd049e03d421883a482c30f6c25682610fb1050e01087c112d234ac4af8b9f17ee25846338142829304440048255273d050e8e88a19047a1dda096c80106f20446364800881ff1c7c57c400b8d9600260048b5101fe002c38c8b010226014a005c0530012002c07f8375029a20040888041164e2d1404c8ab900660904575812d162a442483e81af1c4104b60df84be8223) (q (ReplayFast.packedGroup 6 0x25846238b2680d730f442c406180022db2025c0610382012c01080a30002018404580bd00d6047c02580210c5a0284029404b80020184035811f0116017405e80c50eb218b43e4897511fe0214025802326be01fc38a80b90152031c17c811703a102a602580a3a0d2014a025c00100c214b402e80bd018a1d64035808b023e18b43e489791a5625bc5fb8975113e23fc38a80b9010a039402980a1018e0be46de8a4d007e012c08b807f01b62eec7408203094d012e00080bd0116047c316822500960722050c0010a5a00ec368821c80d71fec0354097808e2552035c0610a5a022c042805d018a014c0fd8097130201ac4ba896f0146002404e856b014232b406340a38002014c02e80bd018a1d642b680a1018e0be402440a180664a3c37a406b800202f43ac80e514b2466436f806b0dea0024019809d018e35643fe8506812f000405e8759186a00a436f86f5001200cc04e80c70ad60cd2035c9890196089a030c04106f60004030806b16aa435c5598097004205fc1b2803314f20eec3e78101164225d42b5830c812f00045aa90d70f820e444b0406b812e01ac010817f04823dc4046406b800201ac030809707ba1c4c4e68b450f8241d44b0809f81b602ea04cc0010181025e3898ab880c30dec3fd804103f600040ad808d00c22d545a88b57012e2b347e9803f0f8200045aa89c112c2257c61a8bf7173e08d40658a4d0456089c0a9921703d22c843ef867b0011025e0008b550f82258401480a115c90236000802102fe0d9401982410da21b543698a49055e0fd454284e714fe30248a7406182b61f044b08c3500c200240358625038e0aaa035c00106ed018e01d805280c3018410087131a1a2c9a030c7c112c2016401480530e2600cc57540598002442a025c001017a047c31682251d2a0272023c00105f6023201fc3cf0c6e03741734031823a3b541e8402b8f820bcc05d8960801b112c2dd400988962e4a000c009001a00042a3400d80a60006004800d000200ac004809d0062022c2b5803f019a106c02384870056002440080c7044a05ac7128bd505f20212023c0090002121c00480010c52021401f80cd0062022c36e802b013a011c40086770fb6031408f81670e12186c2e64047801200043148085007e106c015809d0062022c2b58801044a02a471086f4807f1b2c00040318002002404880b900c6121a000c0090382002402e802b013a039406286ed1002047c01887f5048200cc29686f50da2000406681fb0836334425889810daa1b4c64c90a3107e02d41fa80fd1bbe1cd47ce82771c0d00c6004800d0012017440080310da20004066803f0962031c08f802b013a031420d8cd1130626044968cf9104620fc6ef8735008e0e2c02781650bbe0e64751807b08b60bd46be86e0808f00ac112811f0dda0274072807f020e339c0928de30aee11fc703806b00b2079c7b98084807f0024063802b044a0274006808b0ad6047c06287db188204d40838085022601fa018c00904be0172015c02b07d63e24018802b031e07ea018c041001200ac1bf81c70fea200408f80c500ba14b420d808b0e2a02e4089830f0dea01fc06680e50076031c06f8e65130626044c3883b107e34ac2b68bcd009609d4139806b0cc218645df8690805720043fa80310012002c04280c500561b240378047011600fc030829a807f002406683730dba0944296841b0002047c06280e5007e1bd417d8097130626044c2889f107620fc4a8873504ee09d413984c110ea225410282e91d5e155c3dc40978fc20fd43669284812b01bc062808981220a6a015c031001214b4005841b019a000404280c50042031c17c80470d9201bc03180b901120e2c0ab85d326d201ec0ed82ef033e00aa044c00900de022c06382f90dba094429680c501ca01fc04486f507f639944b88983130208b444f883b107e13045dd873510ea07e2044c009023e14b404580c705f201fc6d180c501ca1f1c1c980f50cc2149c67082bb130626044c3889f107e34ac5dd84570e6a2efc14b81b080c7002438480c4808f002401880c5012202e419286c90063018c018403f86e60f6c20389731b4e3dec6748cc5256e0a32018c009018a017400580cd007e1c5405c80850042010400480c705f2022c02e82510a5a047c06280e50dda045c36a84a100fe036c6d180470cc2149c67082bb267a0b643698983011202d444f8cf91cf61bd401882331f5502262048ce8808f128410d80fd10e60a7426982f11bbe011c49f885d027900fe01f80638076010201fc0410486002402e800b0a5a106c0668001010a00fc23f81fb0b8a165c0c981b8807f002403f80c705f214b408f80c50cce33844c18981130e20ec41f8d2b179a1ccc13685f919fe02e41be83a7181a03f44398089077a1bd2012c6cb0081002e36581c680131fd4004800b16de1b2404a400b830600260048025001601cc012800b00860522005c0250012200405880a300160dd401f8b45029a1b2c5b1812d013e1b240308b5b01324424712403f801602c40048801007e260c63580a900c637ac5538e3b1515018e00480250162028c005803f013e02a44c086c900c61c1c016832105f6018475d8b2280c71c1c588403f900200240058149004a1b2436581d30fbe19845c4870721ed002e05180b1004a04c400488010042) (ReplayFast.packedGroup 6 0x24ac2c0813b15fa03f42e5800c817f08d40658a59044d02de190809f0a422b9a04fc707005d021e172814f003501c62e1841f13e20ab4077402f96b62e8c55c8003005e00841b28a7f00cf01c4020402f84a2273455c8b5b00061ab405087c10dba25844af8969180230d40148bf7102a31c457580bf14fe00bc3bb80db013e29640118b6f00ce023c59391091966310c6258619010e1c34235882f11ae0504438892a810f11042478087016e198407e815904720d3a033cab9139a1f044b0809f00462dbc61a8a7f01421b7456982f900ce1c343e0896118ce2eec4af8bf7173e08ac19582f9186a296406d896918e2259c49a80ff18aa1e542978dcb0ae215bc379822d1086081207fc295059e21bc4168269142103de20f89f1273d03be2e1841f01ed02fe55c87c112c200bc05f8ad305f2233c8848003005e4e7c00fc38b003d02fe050800300e31a6c9cf402f805e0282015c68107fe1f8a009c44b03ba107c07782e50d8e12dc1c385370035000e01680031766424c015800386f202fc04c802309da000c00980710142048453d80ff0e9a273a090c707017f026401184ed0006004c03880a116b627345698a7f0f8225844af809f102a0494593870d02a9019e1e687cb05421e62009c01300c304345d9401389da000c090801306f100161b98da7000a104c08581a92121004e030809909da008c001861f00ce1f044b08c350052349c3e683c1002602fc573401391c2004c63a40bf81421b2c2d9406781420264209828e80c3028404c8023168a187c3e08961186a466c36580048007000c5d99093000600ae0be8bb2800700b41bc800307260264276802300c20084050861f00560bcc3e0896112d230d46958d0510b236fc3e68da50f2e1d6c033829111de21a405f802f0eed02fe3e08961117e30042b690750f5a160c31c844709c500be048939e80570264011861f000613b40308021014204c45ad89cd15a60be43e0802b12c2257c4b48777186a2e7c40a8d2b005e341442c8dbf0f9a06ac0488b0119c62c9c05f82bb059206a463240bf8c3e14d433281a1075614041134003813213b43ed80610262000c500859f1a9613b401180210c3e0bcc3e0813d12c2257c4b48c35117e00a45cf8d2b1a0a36fc8cd8da5158206ac3cb875b1c8a019c11388ef05d60b4427182c90af602fa0aacb0103362c52030c38b01321f6c27684131ef605540018005090241ea001c003005b02cc3838060800701049cf8a0100061ac419f8f110059055e5728c2115c50556209838b1c71054e126923c82a349041b08084829b416c361907a829303f45d541478d9a071425691a90a820acc5d54143893212741599286827b1f0476e896121122b8a032c62500c904e633787de813f300404f898e826b15b43128c430f8240ec25c8961043e21f2007c56b180220fc4678c4b19661ccc17e82ff0a061114007412f986a20fc3e487330c321252096c70f0e1a2a3207bc44b01ed047636580cc82370f346c4411995fa1c9454c404585b6101c36783f30d9a4a0c0ac8475008a360c29341178bae00cc1b9803b04161bd46b1809d083e0bec1fa8f5880d701ac203810b09464a1a08ac407076d04460d985fe812f026401180a1023e021402e80bb00960314093896f00a607ec0208195013a15cc3688096800f02ec1e3800713ba188c063410f8afe375c161410b91c20e7495f4001800204ba080c00109f50016000800481ff000412d40f5800207ca071c00109e9005e000801681bb000410c40c18002474a05ec00115ad02ee00080bc816b000454140b380022d7a058c00116a902a60008774814300f40204081883e020408d83e7050e4dda040c41f096d01f64fa8c35107e341415582990e66189c12584df0bf20692035c5c3073a028201ec6d1000200f4011806b16aa01f459f861f0ba901ae389803d0046018403e8b4500d6071c4fa407d8ff600f601e806d007a012c03e80810da21c4c59f8b4f1f9e1c7c6e08afb164202c41d385c5015236a2040c6d118160004025803d01021c4c7e78b4f2226107c6708661096e134c3e08961107e1cca058c6611a8a4362040c03d010201f43898b3f0c3e199c6d486d1169d020604081fa81430af42dc4081809600f403e87130da2175c5a78fcf19862c846a284a10da61b54330918d02be36a203ec00121b600f65b78b5100a601f486780a100c22d14058803d0f822734376896112be30d40148bf7173e26240498dc50f922bac113861900662b4c6de83c903de168c5b183f501021e741438f0081632d144e68857164e1f046e0896112be25a46358c3500522fdc40a8d2b1a8626240498aeb0fc62574106803315a616dc08582c30a62378a050c0a1001207ea050c9cd00c2012c356857d164e1f044b0895f072a30d441f802917ee2e7c4c48aeb006600f456987c90f960be4115814709f2140c0fd804f14fe2ee405086d116c502865e586e10e6e1e440fe81ea80fb2d445b780a10f81013e025838b07322fbc027807d047e04640a8801a814301848678961186a262468289691a56257c5cf8bf70052014c05089cd15d62d14019861f0cce024c569895d044e08ac74082ea815328a40af40a192c230d44c48d0512be2e7c5fb8029107e273457581fb0066080417c83c9045602840e3826516c61dfc35c8bca8143))) (q (q (ReplayFast.packedGroup 6 0x143fd80030d92001a001c0030a5a001c002801f00420214025801302a2003c0914013803e008400383530006004c0a6816e8027000c025852d000e001400f8021010a003e08b81fa800f00143fd800300de031414d8003000e0214002801f02a2048c00980810116027403780c50a5a1e240208021065e009c37a800f00aa19dc018402780de02742b584b901ca02ec17d8029121226041ef80368027000c00f800702a2048c03780c50a5a1e24020829b003e00840018005010a02ec04a8091004e1bd40458625078e03743308012800f000c03780c505360014001806f018a010400f80210d3605f2002c0050d92001400f80210146000c05d80c500ba1d6400f8021000a0214296803b044a00fc0a881230066001c37a403f83f6000c02e804b003e008406281bf007b1c5c091403b800a07ec00f8021000600ec1658151024500160208003007a047c05d80230c3e001404e85730d9600fa002c01f004200f42098353000601140458e390006047c05d80230c3e007c010808500fe05449af812311fe00144ba8170808b000c03780c50536000c00f804108f617140488123030a054201ec00300de047c062852d03821e2437f803d0116011404e822500ca32ea022c003018a0a6c001811f017600f4045862d018a14b43c4801f0042021402286f502de0f1c0a180dd0cc2488a022c01f0042000c16d8151011e048a01ec003018a00f438480b90006021419e86cb00a100f600180c50a5a007c0108045011205ba00fc01f0ff600f43648096807b007c3fd8003003e008c05d811f0c3e00f4045856d009a00fe0428047017500f600f8023000602ec08f861f007a021401f809d0ae60134023c4ef008e3f9a026c6cb007900fe001806f018a1b2c3858709024605e405c403d803e1fec04b401f803e1b2400f8099000614b404280e5017607ec01e803f019a106c03e8981121a1f7c04e8661172500fe368801e807b000c07280bb018a078402580990a5a007c04281fb022e031c356805d009e01fc17c871502661bb4004841f0da20274066841b020e00f43fe8d59021e0ccc414886b127e013442e889f19f2035c134813e807b0be44c1898119f220ec41f890505ba3dcc2bb8bcd03ce08ca00fc0030a5a031405d81c1011a022c00f809d007a0d2c08e403d80060314037829b00060214062852d011a022c00f803d00de070404c80bb00f613bc066803f001e05f201fc06f013a15ac07280bb05f200fc46781f51fce38944c089750c6a1a0433f810f06c5003e00180cd017613bc258808b013a15ac062806f0f121b74356808501ca031c34d807f001e12e4484894f130204143f086a51dea0b143dc80f50e6a0f3c1e6893f11fe0a4a03dc003010a0314296808d0116007c01e86f500de070404c805502f901c6212809e80ab01c402a809f20c201ec0b682d7010d027e3b48270807b027407280bb05f600a44c0802b0ffa00de0a581f512e9007e00180c500de007c0be40318176189429687df01ba26041e088bf0d3e428200fc0310006023404580c500de070404c80850176007c03f803d09de033414d80db04a2167c29687890d5a039405d8095006e031c22582f9025e00fc04f89cb115224c44a78981079a040c3ef85b10a4a14bc0c6863b18de225431a822d09823f9a01ec08b00e200f414d80378ada14b43c480e50176025406382f9006e19ec33e809f05d63acc05f409f845e10044b840958216101c1c68473250d00f6225805504f20a1200fc003011a03140378099003e0a6a01bc56d039a14b2018c003011a022c29680c500de1e2404c8085017605bc37a8029006e260406387df0fc200c41b9866107ea01fc94280db007a034c30c862509de0fe425b408d800601bc062817d0103000c04a81c080e31dac0f84065813a02ec316852d018a021403284b10451011600180c50f12047c05d86cb09de22b402240658c5a173201ec2fb0aa9000e00187fb00c9000e01e84eb000500f601e808d000501ae36481fa80cf21643e48625161900f601e800280cb000c03280210079019604c84ed000641a40bf803d8d9200f2017cac709a22b12009c5cb028616e2001c02d013e000c0098021156a05fc1b2806714f5009e2e581430511004e1908003013e0b4c0138013013e2c8c33b8e2922ea1b2c0504027800600bc050809f004e2b3c17c8081085e004c59180651c521a0433f806b00e2392c3ae811a810300fc58880ad271501c60508c4301ee2c42035cc0b149901969a1842e804f00bc0868003014202dc04f842f080e4d0c0098b23005e38a4330868100ca0d244b08c35046a009c52c83cf162236c40408b5880cb13cc621906102a62c4408a841f04fe1b340ac402784a2101c4e286ad052221bc0eb938b0e3e1a6c0138a7b195e25a46388149027d004e017809f2126000c0178013013e4e2c05080911622007c0328a7a802700bc086806b013e2b3c17c802316c22714050802f00061ab4128801300e229ec1718b1101b60f3c657896112be25a461a8bf718e202fc415886d1256050438f804c8027027c05b80a1005e000c1c585cf0026007c99a406b816e0284017800305b6027c53d80ef00ca2c44035810c80cb15b403240ef85b629ec3fd8b61138a1ab40388b11195e036c4b0895f12d230d45fb8c71011e296405f8a9910da) (ReplayFast.packedGroup 6 0xa032c2b10005017e070800280b732ac00140598646000a02ac113000501468ae8002809f4bbc001404da20e000a025d0770005011e7d28002808b04dc00140439bca000a01fcbd5000500ee45b8002806f31140014035985e000a018c36b000500be1938002805b0f540014029842a000a00fc209000500761bf800280270e1400140078006004c00283d50cd600d400340138026014a00bc00307020f540118c19081a3c5c7c080a7065a10fc07681d90039001e364803e800b001400f80070052016c00b401f8006001c00f800300e600a600380528033011c0014007800a001c01480190d9209ec38380ae8053000c0028353068e004a00cc005000e004c1cd914c802703ac00140078006001c0028353188a004c00c8b7b00060c5c0034019800632ac00390690081004e001800720d2044c9cf400780261b2400280070032043400b40198006001c00c801f808613f200cc00300e6004a00bca7f06ce2a72009c053000f00140038013002e02bc36487132299005e0018007022601aa009c013000f001400b801f00824e7c001821506a6010c7c480191f4a001c1e090770d9a0ca423c80c9019e01143a4850f00d217b402f401f8006005c04c8005005209ec6a8801e805308440014017802e000c014804122ba033c986907707824e7c23c80450e92143c03481c50bda0cfa014c003008202440da40218006171464e8489084d007e11b835f0611005e00b80b2803302f41af80b4802703540014007958a0d7c5384005800a1b2400380590161003e7c48002800f001436481fb000e1b240024007800a001c00980230da227d4007401380a6001c00487fb000a1b444fa819500461f044b08c35085621640ab83011099003e3fd800e801309140014007800a00dc01780190f8225844b48c3518e2266400380090c4a1b241554009963600c456e4007803200bc01b8005003e1b243e0895f17ee113400480070d5a448c0098b2d1636124456c401380421c4c0094009800a0024016401f800a1b24002802f0f82258461a9117078200a40294019805e00dc00286c9003e012c01d809b003201b201dc0030d92171464e85970b32145c01d404b80060dac1c7812b0645007e00180050d9202642eb841f01e6007c068805300060dfc11d81748077109c029402780a6000c60d8427080a11dc2af849f0a39004e53f802715a5001e3e0896918e226644af8bf70776004c00340378006001407d80428063136c58a402f8da20012007c00f0f81004e3e08961002600bc56c86b11f5900be013802f159500b63e08961186a001415580e30182058c9054029814a000a009c7c112be2e7c5fb8961186a2cb458f8b21158e29144bd8dbb01263adc1fd8ed3044e14fa003ca8514ee29ac4c98a72800b00143fd8006800b00b49cf8003008200dc003802300261f044b0895f12d2300461a881518e2019c4cc800515c62c342b68995131e0f040678f4f1de2233a002cc35180212c436e80230c3e21fc15180051d6e00a4018875b049623543838c01159e2c44180856d0b06111c2354031962a2b4c2b68fac8053000c011836b1f5e311421180fd0051004e1bc80410f82258400380310006001c011861f006e30d442c887f0e920a8c38081450f82257c4b48b9f102a31c4695801313323adc01d875b0f2e089c0c38ac70b0e0ec201dc857164e2b4c51a8a7e8063000c0118c45195603f401887c112c2257c61a881510b226fc3658100806f00b401b939e800b26a45758add0196001201bc003070200ec00380230086311401b80fd0f8225844af8c01186a205402583790053000c43f89bf078200a4584404b8312000a01dc03b20ad011e7d78c45000603c41a2912a8077000c1c28040806f095c00140358106000a009cac103c62b8a007c961186a019a003c02d000e22745b04007940a001c009800f0f82257c01d8bf707f60882007c0130132001c5028041006a1f044b08c01001e136c5ad8b27026a2c5201ac00306d6379429e807901a206d2009c0990d5a001c5028041002603dc01b80470d9600d41e0939f08f2268c0224047800641dc0128034806f1f044b0895f180230d45fb8b9f0042003c01b802b03fe052c5ad8ad301862a7201ac041140a004c0018f89056e2ecc1fd82588027000c04c804106d6004c023807700ea0fa42148d6d1e9e3e943d480e70f82257c5fb803507f2071201ac0352401011e0018041000e026429e939f084a004c038856522ea011c3a4850f1dc6000c16a817726363c947a740478aca11e4212851d080a11bc25781a7008b317c0014013800602b40da400f85da26c2003ca050082001c9cf8045067e189404c800f0f8225844af803b186a2fdc5cf8b951f561f243d886f116b5003e00185cb0d3a498c94185bc800f167c5028041273e011400380470d5a309c00790290025011e001833f06f21f04316896112be25a465c81ad180230d45fb8d2b0782237c7408f8902962eca003c007013101160018ca904c500fe09681188077269426d8ad2806f2c4415c8df2806305140014029911e3d3a013c7c11742477a010c00f158d007e00185d70acd003e1fd830117ee2e7c0078a0c80272b9c56783fb06022fdc5cf80ab001f3b4c634800e800b00144ca818b131d003e0db85b0800f000c2e5869d24c60a22002c30b0007)) (q (ReplayFast.packedGroup 5 0x3c00b80070006003c0328413006a00c400c81990da6013a007c1fb000e000c250801f0daa1e8c3d281a900361704369900c801b002c0338025000e007401d800500220184009805d0efe1e143c3800d011615b431282ab12ea25bc47f882311261c5405c8009018e007c04e81d506060c140108461021200e40078056804300ec0028011145a022a00fc067000a000c00380530daa04a43698b990b8246a43f8842d086200ba007c6751a82003a006c77f0006001c00e805303f61fec032831900190046011800780061b24005800500ce007401d802500c214b400380110836007c04581390cf6031c31288c9080219f416786df12ee250402e8f3f01b2012200fc0030d92009a003c0030d92014c00280210dea000c005802d00be007c00381ec804f000c00280210dea01640294021801600ec030801d00ce0014012800300ba0044063852d083639941fd898119b223249758c35107e13e488b897b179a0f2c10682770c82130404e808b03f60084029401180061b2403380050006017400880330079004600186c9000a000c37a802700c6002c002803b004a019c296841b013a00442b98cd8804f009c3648002804f001437a8027011600a4005800500ce00ec0308025003a14b420d809d0ad633643fe802b058e052c4ba8977107625041d087348053018c001402783f6002c00180a9004d0096005800501990076005803b000a13ba009c6ed0005003e01d86250ada044478f4003800a01bc00180250082004c0078067000a0a6a007c023001e019a009c067000a01bc0208031000600dc0be802900b6004c02240178ff6003600280c7013a0174011811f0002005c006805500fd005e033803b000a027402e8759018e008c08f861f001a075403f801701bd0036033803b024e36ac0924003800a019c037829b000a019c03781c1001a000c012800f82fa001401d84ef007e03a406f80490115000e033803b000a003404c806f0a5a1e240e0802509de0334001808b0c4a0d2c464809d07ea4a0c01a40038062010c001807901a100360028067013201bc29681c1015a022c006809d0ad6003c066801d018e011c37a803f02f9011e01d80670f12336472c401d800a019c0e0809900de05f401880ad007e00a40098051009a011c98d8425028d003e033800500de07040078098801b02b42e5804b0052004c00e80450019012e0be8066801f01c4025800f02f9019e00280c480c30014072403b8176001603086c900a6019c00240078da603e2002c01d00d2001401680070076065c01740698da20182033c06700c30104002803f00c1019e0028059805a007402c40038a7a) (ReplayFast.packedGroup 2 0x30d92001c00e80050022002400787fb00010026003800b00760014012801300c2019c00e8011001e0274006805d0962002406380170116189402482ab06020c0c182897512ee23fc4118951128200845e68f3f08c2119c26e8e070072223447b81df002a1ee200bc01d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h120 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u96 Z3306 96) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3962,Z860,Z860⟩,Z1552,(R Z2299 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3503,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1744,Z2401⟩,⟨⟨Z478,Z3712,Z478,Z478⟩,⟨(R u57 Z1229 57),(R Z4109 u120 120),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),(R u52 Z2649 52)⟩,⟨⟨(R u6 Z641 6),Z3882,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1413 96),Z2124,Z2807⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3978,Z897,Z897⟩,Z1576,Z2333⟩,⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2429⟩,⟨⟨Z513,Z3758,Z513,Z513⟩,⟨(R Z1295 u58 58),Z4125,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,Z2181,Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3996,Z933,Z933⟩,Z1640,Z2358⟩,⟨⟨(R u1 Z382 1),Z3598,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4063,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1834,(R u128 Z2467 128)⟩,⟨⟨(R Z553 u44 44),Z3806,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1347 u59 59),Z4141,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3439,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z4012,Z998,Z998⟩,Z1701,Z2382⟩,⟨⟨Z443,Z3653,Z443,Z443⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,(R Z1874 u5 5),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4157,Z1389,Z1389⟩,Z2039,Z2771⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,Z1514,Z2265,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3966,Z873,Z873⟩,(R u96 Z1562 96),Z2306⟩,⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4033,Z1048,Z1048⟩,Z1751,Z2411⟩,⟨⟨Z490,Z3718,Z490,Z490⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),(R u52 Z2653 52)⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,(R (R Z2143 u44 44) u58 58),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3982,Z907,Z907⟩,(R u96 Z1614 96),Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4051,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2433⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨(R (R Z1319 u89 89) u122 122),Z4129,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1971 7),(R u52 Z2673 52)⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R Z2192 u44 44),(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z161,Z3412,Z161,Z161⟩,⟨Z942,Z4000,Z942,Z942⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨(R u65 Z399 65),Z3610,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,⟨(R (R Z1370 u89 89) u123 123),Z4145,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1002 u116 116),Z4016,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1715,Z2386⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R Z1184 u32 32),Z4085,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1886,Z2586⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨(R Z1400 u32 32),Z4161,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R Z2061 u120 120),Z2785⟩,⟨⟨(R Z814 u49 49),Z3948,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u96 Z1519 96),Z2269,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3970,Z882,Z882⟩,(R u96 Z1566 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4038,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,Z2415⟩,⟨⟨Z500,Z3735,Z500,Z500⟩,⟨Z1280,Z4117,Z1280,Z1280⟩,(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2161,Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3986,Z919,Z919⟩,(R u128 (R u96 Z1620 96) 128),Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4055,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,Z2439⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,⟨Z1325,Z4133,Z1325,Z1325⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R Z2196 u59 59),(R u52 Z2860 52)⟩⟩,⟨⟨⟨Z188,Z3422,Z188,Z188⟩,⟨Z951,Z4004,Z951,Z951⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1851 u116 116),(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4149 u120 120),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2017,Z2757⟩,⟨⟨Z746,Z3933,Z746,Z746⟩,(R Z1502 u32 32),Z2257,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3475,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1009,Z4021,Z1009,Z1009⟩,Z1721,Z2390⟩,⟨⟨Z463,Z3684,Z463,Z463⟩,⟨(R u96 Z1191 96),Z4089,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1901 u69 69),(R u52 Z2601 52)⟩,⟨⟨Z619,Z3874,Z619,Z619⟩,⟨Z1405,Z4165,Z1405,Z1405⟩,(R u57 Z2074 57),Z2796⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,Z2275,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3974,Z892,Z892⟩,Z1571,Z2329⟩,⟨⟨(R u71 Z309 71),Z3547,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4042,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,Z2422⟩,⟨⟨Z506,Z3746,Z506,Z506⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R (R Z2167 u105 105) u122 122),Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3992,Z926,Z926⟩,(R u128 (R u96 Z1628 96) 128),Z2351⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,(R Z4059 u120 120),Z1105,Z1105⟩,Z1812,(R Z2459 u64 64)⟩,⟨⟨(R Z549 u44 44),Z3795,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1339,Z4137,Z1339,Z1339⟩,(R u71 Z1991 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u7 Z706 7),Z3921,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3432,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,(R Z4008 u120 120),Z980,Z980⟩,(R u113 (R u65 Z1685 65) 113),Z2377⟩,⟨⟨Z434,Z3642,Z434,Z434⟩,⟨(R u71 Z1152 71),Z4076,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z583,Z3837,Z583,Z583⟩,⟨Z1379,Z4153,Z1379,Z1379⟩,Z2028,Z2764⟩,⟨⟨(R u96 Z771 96),Z3937,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1510 96),Z2261,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4025,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2395⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨(R u57 Z1220 57),Z4105,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),(R u113 Z2636 113)⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,(R u57 Z2081 57),(R Z2802 u120 120)⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,Z1546,Z2281,(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R u96 Z3309 96) 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3963,Z863,Z863⟩,Z1553,(R Z2300 u61 61)⟩,⟨⟨(R u7 Z292 7),Z3505,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1746,Z2404⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,⟨(R u57 Z1231 57),Z4110,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z642 6),Z3883,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1414 96),(R (R Z2138 u44 44) u58 58),Z2808⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1578,Z2334⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2430⟩,⟨⟨Z516,Z3759,Z516,Z516⟩,⟨Z1312,Z4126,Z1312,Z1312⟩,(R u7 Z1965 7),(R u52 Z2666 52)⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,Z1440,Z2183,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3997,Z935,Z935⟩,(R u1 Z1644 1),Z2359⟩,⟨⟨(R u1 Z383 1),Z3602,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1840,(R u128 Z2469 128)⟩,⟨⟨Z554,Z3810,Z554,Z554⟩,⟨(R Z1348 u59 59),Z4142,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2000 71),(R u113 Z2739 113)⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,Z2250,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u116 116),Z4013,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1704,Z2383⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,⟨Z1163,Z4082,Z1163,Z1163⟩,(R Z1875 u5 5),(R u113 Z2573 113)⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,(R Z4158 u120 120),Z1390,Z1390⟩,Z2042,Z2776⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2266,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3967,Z875,Z875⟩,(R u96 Z1563 96),Z2311⟩,⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2412⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨Z1269,Z4114,Z1269,Z1269⟩,(R u70 Z1938 70),(R u52 Z2654 52)⟩,⟨⟨(R u6 Z650 6),Z3895,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1418 96),Z2154,Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3983,Z909,Z909⟩,(R u96 Z1615 96),Z2340⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4052,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2434⟩,⟨⟨Z524,Z3776,Z524,Z524⟩,⟨(R (R Z1320 u89 89) u122 122),Z4130,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),(R Z2855 u120 120)⟩⟩,⟨⟨⟨Z163,Z3413,Z163,Z163⟩,⟨Z945,Z4001,Z945,Z945⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨(R u65 Z405 65),Z3611,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4069,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1848 u116 116),(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z573,Z3824,Z573,Z573⟩,⟨(R (R Z1371 u89 89) u123 123),Z4146,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2005,Z2754⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2254,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1003 u116 116),Z4017,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1716,Z2387⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨(R Z1187 u32 32),(R Z4086 u120 120),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1889,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,⟨(R u96 Z1402 96),(R Z4162 u120 120),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u65 Z821 65),Z3949,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1520 96),Z2271,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z3971 u120 120),Z884,Z884⟩,(R u96 Z1567 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3531,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1768,Z2419⟩,⟨⟨Z501,Z3737,Z501,Z501⟩,⟨Z1281,Z4118,Z1281,Z1281⟩,(R u70 Z1946 70),(R u52 Z2658 52)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3987,Z921,Z921⟩,(R u128 (R u96 Z1622 96) 128),Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3581,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4056,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1802 52),Z2444⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,⟨Z1328,Z4134,Z1328,Z1328⟩,(R u7 Z1978 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2201,Z2862⟩⟩,⟨⟨⟨Z189,Z3424,Z189,Z189⟩,⟨(R u52 Z955 52),Z4005,(R u52 Z955 52),(R u52 Z955 52)⟩,(R u113 (R u65 Z1676 65) 113),Z2368⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,⟨(R u71 Z1146 71),(R Z4073 u120 120),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2019,Z2758⟩,⟨⟨Z752,Z3934,Z752,Z752⟩,(R Z1505 u32 32),Z2258,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3483,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z4022,Z1013,Z1013⟩,Z1722,Z2392⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,⟨(R u96 Z1194 96),Z4102,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1905,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,⟨(R u96 Z1406 96),Z4166,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2076 57),Z2797⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3955,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1526,Z2276,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3975,Z894,Z894⟩,Z1572,Z2330⟩,⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4043,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,Z2424⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,(R (R Z2168 u105 105) u122 122),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3993,Z928,Z928⟩,(R u128 (R u96 Z1629 96) 128),Z2353⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4060,Z1110,Z1110⟩,(R Z1821 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3801,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1344 u59 59),Z4138,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3433,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z983,Z4009,Z983,Z983⟩,Z1693,Z2379⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1863,(R u113 Z2537 113)⟩,⟨⟨Z590,Z3840,Z590,Z590⟩,⟨Z1383,(R Z4154 u120 120),Z1383,Z1383⟩,Z2033,Z2767⟩,⟨⟨(R u96 Z777 96),Z3938,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1511 96),Z2262,Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4026,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2396⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2639⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,Z1410,(R u57 Z2083 57),(R Z2803 u120 120)⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1547,Z2283,(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3311 u120 120) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3964,Z868,Z868⟩,(R Z1555 u32 32),(R Z2301 u61 61)⟩,⟨⟨(R u7 Z293 7),Z3509,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1747,Z2409⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2140 u44 44) u58 58),Z2809⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z900,Z3980,Z900,Z900⟩,Z1579,Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z4048,Z1079,Z1079⟩,Z1786,Z2431⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨(R (R Z1317 u89 89) u122 122),Z4127,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1967 7),(R u52 Z2667 52)⟩,⟨⟨Z686,Z3909,Z686,Z686⟩,Z1442,Z2185,Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3998,Z937,Z937⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨(R u1 Z386 1),Z3603,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4066,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1843,(R u128 Z2473 128)⟩,⟨⟨Z557,Z3816,Z557,Z557⟩,⟨Z1356,(R Z4143 u120 120),Z1356,Z1356⟩,(R u71 Z2002 71),(R u113 Z2745 113)⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2251,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1000 u116 116),Z4014,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1707,Z2384⟩,⟨⟨Z451,Z3656,Z451,Z451⟩,⟨Z1167,Z4083,Z1167,Z1167⟩,Z1880,(R u113 Z2574 113)⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,⟨Z1391,Z4159,Z1391,Z1391⟩,Z2048,Z2779⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2267,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z3968,Z876,Z876⟩,(R u96 Z1564 96),Z2317⟩,⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1757,Z2413⟩,⟨⟨Z495,Z3722,Z495,Z495⟩,⟨Z1272,Z4115,Z1272,Z1272⟩,(R u70 Z1940 70),(R u52 Z2655 52)⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1419 96),Z2156,Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3984,Z913,Z913⟩,(R u128 (R u96 Z1617 96) 128),Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4053,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1796,Z2435⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4131,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2703⟩,⟨⟨(R u7 Z695 7),Z3915,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59),(R Z2856 u120 120)⟩⟩,⟨⟨⟨Z164,Z3415,Z164,Z164⟩,⟨Z947,Z4002,Z947,Z947⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3613,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1849 u116 116),(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z574,Z3826,Z574,Z574⟩,⟨(R (R Z1372 u89 89) u123 123),Z4147,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2011,Z2755⟩,⟨⟨Z735,(R Z3931 u120 120),Z735,Z735⟩,Z1499,Z2255,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1718,Z2388⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨(R Z1189 u32 32),Z4087,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1892,Z2594⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,⟨Z1403,(R Z4163 u120 120),Z1403,Z1403⟩,(R u57 Z2070 57),Z2787⟩,⟨⟨(R u65 Z824 65),Z3950,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1522 96),Z2272,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z3972 u120 120),Z886,Z886⟩,(R u96 Z1569 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,Z2420⟩,⟨⟨Z503,Z3739,Z503,Z503⟩,⟨Z1283,(R Z4119 u120 120),Z1283,Z1283⟩,(R u70 Z1947 70),(R u52 Z2659 52)⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,(R Z2165 u105 105),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3988,Z924,Z924⟩,(R u128 (R u96 Z1623 96) 128),Z2346⟩,⟨⟨Z368,Z3582,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4057,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u52 Z1805 52),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z533,Z3789,Z533,Z533⟩,⟨Z1330,Z4135,Z1330,Z1330⟩,Z1979,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1475 u89 89),Z2203,(R u52 Z2865 52)⟩⟩,⟨⟨⟨Z190,Z3425,Z190,Z190⟩,⟨(R u52 Z966 52),Z4006,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨(R u71 Z1148 71),Z4074,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1857,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,⟨Z1377,Z4151,Z1377,Z1377⟩,Z2022,Z2761⟩,⟨⟨(R Z760 u32 32),Z3935,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1508 96),Z2259,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4023,Z1019,Z1019⟩,Z1727,Z2393⟩,⟨⟨Z468,Z3690,Z468,Z468⟩,⟨(R u96 Z1200 96),Z4103,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1909 6),(R u113 Z2632 113)⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,⟨(R u96 Z1407 96),Z4167,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2078 57),(R Z2800 u120 120)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3956,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1534,Z2278,(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3976,Z895,Z895⟩,Z1573,Z2331⟩,⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),(R Z4044 u120 120),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,Z2425⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,⟨(R Z1293 u58 58),Z4123,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u52 Z2663 52)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R Z2169 u122 122),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3994,Z929,Z929⟩,(R u128 (R u96 Z1633 96) 128),Z2356⟩,⟨⟨(R u1 Z377 1),Z3595,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4061,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1827,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3803,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1345 u59 59),Z4139,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1994 71),(R u113 Z2732 113)⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3434,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z989,Z4010,Z989,Z989⟩,Z1695,Z2380⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2541⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨Z1384,Z4155,Z1384,Z1384⟩,Z2034,Z2768⟩,⟨⟨(R u96 Z784 96),Z3942,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1512,Z2263,Z3231⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3500,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,Z1736,Z2398⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z635 6),Z3880,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,Z2117,(R Z2805 u120 120)⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,Z1549,Z2294,(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3965,Z872,Z872⟩,(R u96 Z1561 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z294 7),Z3512,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,Z4032,Z1045,Z1045⟩,Z1748,Z2410⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨(R u57 Z1234 57),Z4112,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R u52 Z2652 52)⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R Z2141 u44 44) u58 58),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3981,Z903,Z903⟩,Z1586,Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2432⟩,⟨⟨Z521,Z3762,Z521,Z521⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4128 u120 120),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u52 Z2671 52)⟩,⟨⟨(R u7 Z688 7),Z3910,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1445,(R (R Z2191 u44 44) u59 59),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z939,Z3999,Z939,Z939⟩,(R u1 Z1649 1),Z2361⟩,⟨⟨(R u65 Z396 65),Z3606,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z4067,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1846 u116 116),Z2483⟩,⟨⟨Z562,Z3817,Z562,Z562⟩,⟨Z1365,Z4144,Z1365,Z1365⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,Z2252,Z3158⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1001 u116 116),Z4015,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1710,Z2385⟩,⟨⟨Z453,Z3660,Z453,Z453⟩,⟨Z1176,Z4084,Z1176,Z1176⟩,Z1883,(R u113 Z2577 113)⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,⟨Z1395,Z4160,Z1395,Z1395⟩,(R Z2060 u120 120),Z2784⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1518 96),Z2268,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3969,Z880,Z880⟩,(R u96 Z1565 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4037,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,Z2414⟩,⟨⟨Z496,Z3733,Z496,Z496⟩,⟨Z1275,Z4116,Z1275,Z1275⟩,(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1420 96),Z2158,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3359,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3985,Z916,Z916⟩,(R u96 Z1618 96),Z2342⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4054,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,Z2437⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨(R u7 Z697 7),Z3916,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R (R Z2195 u44 44) u59 59),(R Z2857 u120 120)⟩⟩,⟨⟨⟨Z187,Z3417,Z187,Z187⟩,⟨Z950,Z4003,Z950,Z950⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4071,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1850 u116 116),(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z576,Z3827,Z576,Z576⟩,⟨(R Z1373 u123 123),Z4148,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2016,Z2756⟩,⟨⟨Z739,(R Z3932 u120 120),Z739,Z739⟩,Z1500,Z2256,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3472,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1005,Z4020,Z1005,Z1005⟩,Z1720,Z2389⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨Z1190,Z4088,Z1190,Z1190⟩,Z1895,(R u52 Z2600 52)⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨Z1404,(R Z4164 u120 120),Z1404,Z1404⟩,(R u57 Z2072 57),Z2788⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3951,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u96 Z1523 96),Z2274,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3973,Z889,Z889⟩,(R u96 Z1570 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2421⟩,⟨⟨Z504,Z3742,Z504,Z504⟩,⟨Z1290,Z4120,Z1290,Z1290⟩,(R u70 Z1949 70),(R u52 Z2660 52)⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R (R Z2166 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3991,Z925,Z925⟩,(R u128 (R u96 Z1626 96) 128),Z2348⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4058,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u52 Z1811 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z539,Z3793,Z539,Z539⟩,⟨Z1334,(R Z4136 u120 120),Z1334,Z1334⟩,(R u71 Z1988 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u7 Z704 7),Z3920,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),Z2214,(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,(R Z4007 u120 120),Z972,Z972⟩,(R u113 (R u65 Z1682 65) 113),Z2374⟩,⟨⟨Z433,Z3641,Z433,Z433⟩,⟨(R u71 Z1150 71),Z4075,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1858,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,⟨Z1378,Z4152,Z1378,Z1378⟩,Z2025,Z2762⟩,⟨⟨(R Z763 u32 32),Z3936,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1509 96),Z2260,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4024,Z1022,Z1022⟩,Z1730,Z2394⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,⟨(R Z1212 u120 120),Z4104,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1912 6),(R u113 Z2633 113)⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1408 96),(R u57 Z2080 57),(R Z2801 u120 120)⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1545,Z2280,(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3977,Z896,Z896⟩,Z1575,Z2332⟩,⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2427⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,⟨(R Z1294 u58 58),Z4124,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u52 Z2664 52)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1436,Z2170,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3995,Z931,Z931⟩,(R u96 Z1634 96),Z2357⟩,⟨⟨(R u1 Z379 1),Z3596,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4062,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1829,(R u128 Z2464 128)⟩,⟨⟨(R Z552 u44 44),Z3805,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1346 u59 59),Z4140,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1997 71),(R u113 Z2733 113)⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3437,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z991,Z4011,Z991,Z991⟩,Z1698,Z2381⟩,⟨⟨Z442,Z3652,Z442,Z442⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R u52 Z2557 52)⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,⟨Z1385,Z4156,Z1385,Z1385⟩,Z2038,Z2770⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1513,Z2264,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3501,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,(R Z4028 u120 120),Z1035,Z1035⟩,Z1742,Z2399⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),(R u52 Z2648 52)⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1412 96),Z2122,Z2806⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,Z1550,(R Z2297 u61 61),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
