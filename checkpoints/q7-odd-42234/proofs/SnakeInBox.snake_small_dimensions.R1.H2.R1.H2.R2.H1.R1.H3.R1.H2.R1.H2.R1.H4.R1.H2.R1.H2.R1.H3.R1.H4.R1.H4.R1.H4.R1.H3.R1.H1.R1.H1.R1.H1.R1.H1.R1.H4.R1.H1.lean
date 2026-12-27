import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224751857) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 128654940913716) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 105180088500219139439820828)) (node (node (lf 810733705035423890) (lf 3211553) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820822) (lf 7449862223) (lf 66528037642313)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 1540278906820018198) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 138550948364346) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 3506473) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 128658296356966) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 14832345243) (lf 3391829) (lf 14832345243) (lf 14832345243)) (lf 35737953542169) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 123709622509721) (lf 13577312605488242360368))) (node (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 3359031) (lf 88520954929301) (lf 88520954929301)) (lf 1080969475564863656) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 1080987069898653896) (lf 7181262891)) (node (node (lf 99517145063587) (lf 119856968712216) (lf 99517145063587) (lf 99517145063587)) (lf 105565935583390) (lf 9150593986187843141784) (lf 679987))) (node (node (node (lf 46731190542357) (lf 3326229) (lf 46731190542357) (lf 46731190542357)) (node (lf 499757) (lf 136353669906516) (lf 499757) (lf 499757)) (lf 56630687948871) (lf 1585320401457348640)) (node (node (lf 7969822186296669536392) (lf 3408193) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 14027432139) (lf 62129454243941)) (node (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (lf 12819325083) (lf 1531270608053633044) (lf 7584129069)) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 141300197744801) (lf 53332555817045) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1474612) (lf 57727649128485) (lf 57727649128485)) (lf 6644342851) (lf 139103322218715)) (node (node (lf 1237015) (lf 3457315) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 57729259986953) (lf 8302034753247350751392)) (node (node (lf 1286173) (lf 3539273) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14966989007) (lf 132506789404901)) (node (node (lf 1008911880453079192) (lf 3391859) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557187765) (lf 122609976533143) (lf 132507192058063))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 117660629778496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 9298167940976811344028)) (node (node (lf 117658348617879) (lf 3260715) (lf 117658348617879) (lf 117658348617879)) (node (lf 11216124835161333678124) (lf 1884262) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 7969930299079227113608) (lf 6778806341)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 12396716473473078771788) (lf 136905372803273)) (node (node (lf 24741763391523) (lf 3391869) (lf 24741763391523) (lf 24741763391523)) (lf 1564735) (lf 123709622493385) (lf 132507191877809))) (node (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 128656283091016) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284611965122) (lf 123710025162911)) (node (node (lf 88520954929289) (lf 3506487) (lf 88520954929289) (lf 88520954929289)) (lf 3557187603) (lf 1053955576194228418) (lf 13208337187768711561254)) (node (node (lf 10805829787) (lf 3440993) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764072) (lf 5704933395) (lf 130857655943338)) (node (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260897) (lf 52233044189259) (lf 206716307046456))) (node (node (node (lf 10182981046451145187346) (lf 3375385) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686309) (lf 123159664394326) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 14832771277) (lf 66528037642343)) (node (node (lf 53328528777241) (lf 3506535) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 119311307415701) (lf 8389435437)) (node (node (lf 6912532515) (lf 136350717116456) (lf 6912532515) (lf 6912532515)) (lf 106115557105825) (lf 51133398294605) (lf 2072763)))) (node (node (node (node (lf 40134926082057) (lf 141303956119745) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 117660227125306) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 2080579607) (lf 3227941) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077023240) (lf 9445746396616225063072)) (node (node (lf 4093911069) (lf 3359055) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 14966972615) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 999917878962077846) (lf 1080995317913600174))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 1826911)) (node (node (lf 13745439023113) (lf 3244337) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 1917034) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 13134550210374361710628)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 123709085556937) (lf 9150666052579048063144)) (node (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 119311307448473) (lf 1153054011731804368))) (node (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 1638472) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 1008928926440472734)) (node (node (lf 119309428007063) (lf 3440955) (lf 119309428007063) (lf 119309428007063)) (lf 3959840803) (lf 5167996997) (lf 128108608413863)) (node (node (lf 10671579287) (lf 3539297) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 6107586627) (lf 7584178221)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238511067168) (lf 12765570287955625000986) (lf 141303956185305))) (node (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524820) (lf 5436465227) (lf 66527500754985)) (node (node (lf 10625756950164884652056) (lf 3309933) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 33539064504349) (lf 118761551593620) (lf 62129856929895)) (node (node (lf 127004935774371) (lf 105565196386356) (lf 127004935774371) (lf 127004935774371)) (lf 141300197695665) (lf 68725718605853) (lf 138554170359994)))) (node (node (node (node (lf 11275534473) (lf 1157563658807279808) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222823) (lf 126456320278586) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 139103322218709)) (node (node (lf 5838659603) (lf 3375401) (lf 5838659603) (lf 5838659603)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 110514274869385) (lf 6778806307)) (node (node (lf 6241624093) (lf 3244369) (lf 6241624093) (lf 6241624093)) (lf 3825541145) (lf 53331750412365) (lf 136904835915945)) (node (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 136903762043093) (lf 7584211025))) (node (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 138551351017536) (lf 58827831861283) (lf 58827831861283)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 10330428900450345598996) (lf 3424565) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912544936) (lf 138555109113976) (lf 864788446912544936) (lf 864788446912544936)) (lf 58829979607107) (lf 127558718357668)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 1008921229322191048) (lf 7449960547)) (node (node (lf 10773132750418941878306) (lf 102264782405656) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11732417495893935505438) (lf 136904298930329) (lf 9445818464106941382832))) (node (node (node (lf 46730922074131) (lf 3490067) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 119309428007061) (lf 3211583) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 663629) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051498) (lf 51132995624981) (lf 8389484621)) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 14967087323) (lf 140754200363224))) (node (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (lf 127008023109831) (lf 141302345474265)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (lf 3825524759) (lf 5302214727) (lf 62129454227497)) (node (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 47834326425623) (lf 62129856897071)) (node (node (lf 126455515504802) (lf 119858847760436) (lf 126455515504802) (lf 126455515504802)) (lf 9445602264933595545760) (lf 68725987057741) (lf 17249050845))))) (node (node (node (node (node (lf 548883) (lf 141304224751841) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 131953475846196) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 954848893111279762) (lf 3244321) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 837756402579759250) (lf 3424585) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396146674166186006) (lf 100949364644900102929465414) (lf 66528037642281)) (node (node (lf 864779649745649816) (lf 3482023) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570810909) (lf 1540282755446259734) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 1523770) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 118208171548823) (lf 3522857) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 131956831289446) (lf 62126769446957) (lf 62126769446957)) (lf 114912455598217) (lf 7181459491)) (node (node (lf 10805813397) (lf 3424597) (lf 10805813397) (lf 10805813397)) (lf 66524816023605) (lf 62128917192781) (lf 136904835899593)) (node (node (lf 11476983971) (lf 3187075) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 136903762043081) (lf 132507192074417))) (node (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 84122774184073) (lf 3408183) (lf 84122774184073) (lf 84122774184073)) (lf 434227) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 5839167571) (lf 61030076801099)) (node (node (lf 125905424130211) (lf 123155503644696) (lf 125905424130211) (lf 125905424130211)) (lf 105015844126878) (lf 9150593986187708924056) (lf 203416228479026))) (node (node (node (lf 46732801155093) (lf 3211543) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 12027664488512367419458) (lf 12986944728738600452128)) (node (node (lf 7969822190145161576584) (lf 3440961) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 13758980293) (lf 66527500755045)) (node (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 1531274456545656852) (lf 8389533773)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 53332555817037) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 105565599039546) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 17044108140563) (lf 3522851) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819226795) (lf 128657893703776) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077023300) (lf 9445746397716005191840)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (lf 4362543157) (lf 16040730831) (lf 136904835916005)) (node (node (lf 1008911880453062808) (lf 3424627) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187757) (lf 122060287959238) (lf 132507192058031))) (node (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 117658348609682) (lf 3309867) (lf 117658348609682) (lf 117658348609682)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 6778806309)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 114912858317001) (lf 136905372803241)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 82814444134824463330082835) (lf 3162383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 131954818023496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878649893058) (lf 122610245099727)) (node (node (lf 101715631349911) (lf 3522871) (lf 101715631349911) (lf 101715631349911)) (lf 483379) (lf 1053962173398221003) (lf 13208364209916567142438)) (node (node (lf 10805829783) (lf 3473761) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764056) (lf 6107619411) (lf 7584178277)) (node (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (lf 35738356162593) (lf 51133398278219) (lf 25233924152))) (node (node (node (lf 10182981059645553156114) (lf 3408153) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12685025453) (lf 125358687682646) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 50029859659795) (lf 3457347) (lf 50029859659795) (lf 50029859659795)) (lf 101716973625493) (lf 14832738501) (lf 62129454243913)) (node (node (lf 53330676293661) (lf 3539303) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026781) (lf 121510330671253) (lf 13429734147099646853164)) (node (node (lf 6912598055) (lf 138549740404776) (lf 6912598055) (lf 6912598055)) (lf 141300197728433) (lf 68725718605909) (lf 1925339)))) (node (node (node (node (lf 145138219417609) (lf 141303419248833) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678565896) (lf 119859250413626) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97322144410151951708749891) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3309861) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 1835104) (lf 16040583343) (lf 16040583343)) (lf 12101532530700077006856) (lf 6913040483)) (node (node (lf 6241394717) (lf 3457359) (lf 6241394717) (lf 6241394717)) (lf 4362543145) (lf 16040714439) (lf 132506789404873)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 122060220711062) (lf 1080995317645164718))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 128655746220096) (lf 58827831877675) (lf 58827831877675)) (lf 11953940565911115702338) (lf 53332690034775)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 132505178579145) (lf 8855486620552901755048)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 136903762026649) (lf 1153054011731804336))) (node (node (node (lf 84672462880915) (lf 3293455) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 1004422578034032798)) (node (node (lf 88520954912905) (lf 3522875) (lf 88520954912905) (lf 88520954912905)) (lf 3959840787) (lf 630859) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3309923) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 6107586579) (lf 8389484645)) (node (node (lf 810742502202319010) (lf 102265856147496) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208974138999439392) (lf 12765570287955624935450) (lf 141303956185273))) (node (node (node (lf 99516339626131) (lf 3522841) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 5436465223) (lf 57731273269289)) (node (node (lf 10625756967207516225564) (lf 3342701) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860085) (lf 120960574849172) (lf 62129856929871)) (node (node (lf 127005338443943) (lf 109963242962996) (lf 127005338443943) (lf 127005338443943)) (lf 141300197630113) (lf 53332555767885) (lf 2072701)))) (node (node (node (node (lf 13423018121) (lf 1157561459784024256) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 123709890928797)) (node (node (lf 5838725143) (lf 3408169) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 136354743648356) (lf 62125695688745) (lf 62125695688745)) (lf 119311039013063) (lf 7181492323)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (lf 8120639529) (lf 53331750412361) (lf 128108608430249)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 119311441764505) (lf 7584210993))) (node (node (node (lf 1543675923) (lf 3178761) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 1572928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 53332690001951)) (node (node (lf 10330428896601853558792) (lf 3473717) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1080961229026328744) (lf 2031736) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12175256455500821782594) (lf 15369535652)) (node (node (lf 2080595991) (lf 3440987) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 1080978823360118984) (lf 7449960523)) (node (node (lf 10773348923201055662114) (lf 105563317338136) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691405487) (lf 136903761928345) (lf 1153054011328954544))) (node (node (node (lf 29139004465171) (lf 3178773) (lf 29139004465171) (lf 29139004465171)) (node (lf 401453) (lf 126458065109076) (lf 401453) (lf 401453)) (lf 56630687899719) (lf 53332689952801)) (node (node (lf 6789122479188201341064) (lf 3277119) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 6241755205) (lf 127558852591782)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051482) (lf 46734814781461) (lf 8389484589)) (node (node (lf 25841275035683) (lf 117659019165736) (lf 25841275035683) (lf 25841275035683)) (lf 106115691389105) (lf 14832853147) (lf 140754200363192))) (node (node (node (lf 117108525703317) (lf 3440927) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 123709890961569)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 6375989323) (lf 66527500738633)) (node (node (lf 106113677893785) (lf 3375473) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 52232641372183) (lf 61030076833871)) (node (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 68725987057693) (lf 16980353213))))) (node (node (node (node (node (lf 548899) (lf 141304224751809) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 136351522422836) (lf 57727112241161) (lf 57727112241161)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 954862087519248530) (lf 3277089) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819243183) (lf 1785946) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 981871590655615122) (lf 3457353) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973103722518) (lf 14027448523) (lf 62129453998121)) (node (node (lf 1008894837821505688) (lf 3506545) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 95507501207548606221221916) (lf 122610110881991) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 109964048269376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 9298167940976811344076)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 136354877866086) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 106993846205060452603936802)) (node (node (lf 12684894365) (lf 3473749) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 62128917192777) (lf 136904835899561)) (node (node (lf 93469629776035) (lf 3219847) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 119311441666201) (lf 141303419363537))) (node (node (node (lf 3422740499) (lf 3260685) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 125908377215173) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 3424567) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 129207314768067) (lf 13208364209916567371846)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 6107603027) (lf 58830516477995)) (node (node (lf 99517413499043) (lf 125354526933016) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 1794139) (lf 2039929))) (node (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 1736788) (lf 11611234469) (lf 11611234469)) (lf 12027736546106405347394) (lf 1585320401457250336)) (node (node (lf 7969822190145161560200) (lf 3506497) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 14832738507) (lf 57731273498697)) (node (node (lf 53330676293663) (lf 3424615) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 121510599237829) (lf 8389533741)) (node (node (lf 6912548903) (lf 128654135607336) (lf 6912548903) (lf 6912548903)) (lf 106115557171361) (lf 68725987057755) (lf 2072811)))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 109963645616186) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 1677910035) (lf 3178789) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (lf 12101424440460528091144) (lf 9445746397716005126304)) (node (node (lf 6241361947) (lf 3260747) (lf 6241361947) (lf 6241361947)) (lf 3825639465) (lf 13893198023) (lf 128108608659657)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 122060287959190) (lf 131407411994831))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 7047258181)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 132505178595529) (lf 132506789159081)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244527) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 136352864600136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276696404162) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3359035) (lf 119307817394327) (lf 119307817394327)) (lf 417827) (lf 1679437) (lf 131407277777095)) (node (node (lf 12819112095) (lf 3490145) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 5839151171) (lf 8389533803)) (node (node (lf 125905692598437) (lf 138548666662936) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568176) (lf 51133398278171) (lf 206716307046456))) (node (node (node (lf 86321931657363) (lf 3424537) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 123710025212065)) (node (node (lf 50031738740763) (lf 3490115) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 990906280989769924) (lf 62129454243881)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 120960776315076) (lf 13429788193594112835628)) (node (node (lf 10847144907794660253730) (lf 1376296) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 141300197728417) (lf 51133398294557) (lf 1925307)))) (node (node (node (node (lf 145140366901257) (lf 1157563659344281824) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 5838675991) (lf 3227943) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 7181475939)) (node (node (lf 4093878293) (lf 3178833) (lf 4093878293) (lf 4093878293)) (lf 4362543129) (lf 16040845519) (lf 132506789404841)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 123709622509781) (lf 1076488969238724782))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 58827026554915) (lf 131954281152576) (lf 58827026554915) (lf 58827026554915)) (lf 112713432342723) (lf 53332690034767)) (node (node (lf 31338296188949) (lf 3375413) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607917) (lf 138554572243056) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 15571132612)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 132506252353741) (lf 9150666052579047833768)) (node (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 136904298930377) (lf 1085498367650955440))) (node (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 368683) (lf 119860995244116) (lf 368683) (lf 368683)) (lf 56629748359235) (lf 1843297)) (node (node (lf 101715631349909) (lf 3277117) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 5436448837) (lf 130857454854342)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 102157552558725185994768402) (lf 7181475917)) (node (node (lf 1026915284316102818) (lf 105564391079976) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691421881) (lf 12765561280206010400794) (lf 141303956054201))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 3342661) (lf 87421711769747) (lf 87421711769747)) (lf 103366241058964) (lf 6376005711) (lf 66528037642341)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 990910679573102740) (lf 62129856929839)) (node (node (lf 127005338427555) (lf 116560312827956) (lf 127005338427555) (lf 127005338427555)) (lf 7121298999747529801888) (lf 68725987057749) (lf 8389369917)))) (node (node (node (node (lf 13423149193) (lf 3162371) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222821) (lf 131953878499386) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 139103322218701)) (node (node (lf 10256777031044749778962) (lf 3424553) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446959) (lf 138553766936676) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 6913024067)) (node (node (lf 10537361557) (lf 3342675) (lf 10537361557) (lf 10537361557)) (lf 8120639513) (lf 62127843434569) (lf 136905372803301)) (node (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 123709622509769) (lf 7584161873))) (node (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 96218878664867) (lf 116561655005256) (lf 96218878664867) (lf 96218878664867)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 3506485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080969475564880044) (lf 2064508) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 4228112411) (lf 3490139) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 1080987069898670284) (lf 7181459531)) (node (node (lf 10773348927599370608674) (lf 109961363914776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115691405471) (lf 8265118743802991411352) (lf 811091))) (node (node (node (lf 46732801122323) (lf 3227925) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 56630151012419) (lf 53332555735073)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 630853) (lf 130857387475110)) (node (node (lf 8191210140627843104918) (lf 3506533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 1531274456545771588) (lf 8389533797)) (node (node (lf 2751782947) (lf 119858042454056) (lf 2751782947) (lf 2751782947)) (lf 106115691389089) (lf 999920078253801626) (lf 140754200232120))) (node (node (node (lf 117110136316053) (lf 3522847) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 141302345474257)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 6375989319) (lf 66527500738601)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311917) (lf 1540282755446358086) (lf 61030076833839)) (node (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 68725718556749) (lf 141304224522429))))) (node (node (node (node (node (lf 141841429446674) (lf 141304224686305) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786647049) (lf 138550545711156) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 123709890977997)) (node (node (lf 954862087519273109) (lf 3359011) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 981886983952629915) (lf 3490121) (lf 981886983952629915) (lf 981886983952629915)) (lf 1396149972701069334) (lf 14027448519) (lf 66527500509225)) (node (node (lf 1008911880453079196) (lf 3359091) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 95509714830349899919622172) (lf 119311441649815) (lf 132507192090799))) (node (node (node (lf 13691617436) (lf 3260675) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123428) (lf 116561118134336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 86871620378770) (lf 3244331) (lf 86871620378770) (lf 86871620378770)) (node (lf 11216124826914795126824) (lf 138553901154406) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 12396716465226540220488) (lf 128108474212521)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 136903762043033) (lf 141303419363505))) (node (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 119307280507029) (lf 3473719) (lf 119307280507029) (lf 119307280507029)) (lf 3557187619) (lf 981897982156300482) (lf 13208364209916567371814)) (node (node (lf 86441664369572614550798358) (lf 3408225) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 864792845361676440) (lf 5704933443) (lf 13355938164155175485482)) (node (node (lf 125905692565667) (lf 126454038577176) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260913) (lf 52233044189267) (lf 25233924200))) (node (node (node (lf 10182836931263069331474) (lf 3277079) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 12027736550504854511682) (lf 1585320401323032608)) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 14027432133) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3457383) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 121510599237781) (lf 8389435469)) (node (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728441) (lf 53332555816989) (lf 2072795)))) (node (node (node (node (lf 13020446866) (lf 141303956250817) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826474012186542088) (lf 116560715481146) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 3195173) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (lf 12101532526851584983048) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 3342667) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 16040714443) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 118761685827734) (lf 131407411994799))) (node (node (node (lf 148439304618014) (lf 3416479) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 9298167940976408625308)) (node (node (lf 18143619768341) (lf 3211569) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 138554169589866) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 132506252353743) (lf 136904835670185)) (node (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 136903762026697) (lf 132506789224625))) (node (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 1026937276964839618) (lf 1008928926708908190)) (node (node (lf 119307280507017) (lf 3391803) (lf 119307280507017) (lf 119307280507017)) (lf 417811) (lf 5436448843) (lf 131407277777063)) (node (node (lf 14966595743) (lf 3514795) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 5839151123) (lf 7584178253)) (node (node (lf 125906229469349) (lf 1245208) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568160) (lf 12765570287955625001034) (lf 206716307046456))) (node (node (node (lf 99516071190675) (lf 3473689) (lf 99516071190675) (lf 99516071190675)) (node (lf 846773498580123812) (lf 128657222615126) (lf 846773498580123812) (lf 846773498580123812)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (lf 103366442524836) (lf 1695823) (lf 66527500755017)) (node (node (lf 10625612834976808796184) (lf 3457387) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064504365) (lf 120960776315028) (lf 1957999)) (node (node (lf 96218610196643) (lf 102266661453876) (lf 96218610196643) (lf 96218610196643)) (lf 106115288670369) (lf 68725718605901) (lf 1794235)))) (node (node (node (node (lf 110512261243017) (lf 1157563659344150720) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 123709890928845)) (node (node (lf 2080563219) (lf 3309863) (lf 2080563219) (lf 2080563219)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 6778806339)) (node (node (lf 6241361941) (lf 3211601) (lf 6241361941) (lf 6241361941)) (lf 8120705081) (lf 1712209) (lf 136904835915977)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 119311441764553) (lf 1974385))) (node (node (node (lf 13825851550) (lf 3547567) (lf 13825851550) (lf 13825851550)) (node (lf 58827831894059) (lf 136352327729216) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 31338296188937) (lf 3391797) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607913) (lf 1966192) (lf 132504104607913) (lf 132504104607913)) (lf 58829979639883) (lf 15571132580)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 132506252353737) (lf 1925227)) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 123709622395033) (lf 1153054011731607728))) (node (node (node (lf 29138736029715) (lf 3391763) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 119307817394325) (lf 3162431) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 6241787981) (lf 130857454854310)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 1744981) (lf 7181475885)) (node (node (lf 1026919682631049378) (lf 109962437656616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691421857) (lf 12765570287405265141786) (lf 136904835801273))) (node (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 1753174) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 7449747535) (lf 62129454227529)) (node (node (lf 123705863954585) (lf 3309935) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 1761367) (lf 62129856897103)) (node (node (lf 95668787273890) (lf 117659824472116) (lf 95668787273890) (lf 95668787273890)) (lf 9445602264933595545776) (lf 53332555767837) (lf 208915598639164)))) (node (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289445) (lf 136351925076026) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 3457321) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 1867876) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (lf 35737953542185) (lf 62128917192783) (lf 132506789388489)) (node (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 136904298930391) (lf 7583965233))) (node (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 10330428900450345582600) (lf 3522869) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1080969475564880040) (lf 120410416455883) (lf 1892455)) (node (node (lf 6375596059) (lf 3277149) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 1080987069898670280) (lf 7181459499)) (node (node (lf 95119098552483) (lf 116558433779736) (lf 95119098552483) (lf 95119098552483)) (lf 105565935583406) (lf 9150562459341049888920) (lf 811059))) (node (node (node (lf 29139004497941) (lf 3277077) (lf 29139004497941) (lf 29139004497941)) (node (lf 368677) (lf 131955623329876) (lf 368677) (lf 368677)) (lf 56630687883331) (lf 1585320401457348688)) (node (node (lf 7969822190145161576596) (lf 3375425) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 761933) (lf 1908841)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (lf 11584834533905444192282) (lf 1531274456545771540) (lf 7584129101)) (node (node (lf 56627600613411) (lf 123156577386536) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744825) (lf 1810525) (lf 136904768684216))) (node (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 1035945575865442498) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103820838) (lf 7449731143) (lf 57731139051561)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 1540282755446358038) (lf 13503521126143666798638)) (node (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 68725718556701) (lf 140754468700348))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24825e1cbc3133132e61b287f6906b20d44938ad697f72fec56b4cb7836a0b9265ac2a5042132ce04a816d0afe32c64958839128a1982652c543194932be0b68660995b0cc46544cab97f22652654c7070f99329e16182de994b018c56b891f012a20e4495857e9947150c2ae4ca18a4a327e319865e993b02542bf4c238df6308c58e4c9b86761f6a56bc5430abd239e3e18ad70f9920de41b88e6993320e44c38c7a992f0b2c1804c958dc61f1a649c45b0d91324617f81fd0799323e03e82f4991b153440f4c8b812a32261d58300990f20243ff4c858bbe10742b94c8383ca1b22640c5470a922bb2573cae7060131fe38888010fb531f646089b310d131ee16587c298f3160424280ba98ef059c02f80b8904326944104c7582d62106420802e98e711442c04c71812a1602637c25d04ae0f4a269c2c3060112ee3a384d3097525864b08c6d907226543e34c6b80be0b7a5cac063172931a61b383ce98cf0c8c162836705b920fe41f801e98cb18c43464b8f86f60c8c5c74c6397121f2a630c54318bf018c2af4aef86521f2a40fc81f15dd317622d857c98b71f1c0318c59933e2d942af4c5786f61fda62ac06305bd314e11982390ba2173c07480ef18a312e425a8aec9217268c4854c4f882e138c2274c4d8a6a1eea5b3c39f16cd312e27386b498931e2c0fa86d6982711e46094c4781f21772622c4eb0891310e006847718831b54521c6db0f1607da51fcc411486167c51f4c418b4616d45344c3f89d6113a61ec78b0f7130ee52886ff153d30e61928011017d30de53b859914c918560a5815707f5184e30a8612986b0cfc0c080e2986716dc3474c3187360bc2617c59b0b1d30b63238686985711142d88aca985311cc2c74c2787560f3a612c2b707ed308e58787c69843070c35b4c1f905e251c3304c1d932e1f1a60dc3170f9130660e08c1783de08aa60acba50f8d24164c1890498271e2436a4c118c661982607c43f0d6930360e486b698172d5c4cb4c09924e1f2441a899e980f11142b84c05867a1f72601c33d0fb530065ab856297ff169c3ef4bfd933624ba5fdcaf70af92fe64d9892a97ef09b41794bf5854a084a46dc85112ea236a5f9c69b0dd2116c3624bf1839e2dd25f7c333173d2de61998b7897db18643ff4beb87120bba42ac333056e0fd2416c02f105a21525f4c37306b52f9e292866497cb0c243ee4bc5978a158a5f1c9211356251a5f0cbc312052f7e3e0856097bb1974575caeb09252f6e20a847c97b30b0c1704bd7841e228e41b88a2913b266c44e4bd595b21fda5e9cb6116392f4601384470d752b6656c88b8979f2b644914bcd8d261b225e5c95711352f2623986d4978f0a3c01b4bc59246199c5e1c83112912f0649387f7106a26ba5dfc7110fb12ef65dc88e097770cdc3ee4bb9935622da5dbc6ef0f992ed6320858c976714dc39687ba92af26ac4ab4bb195ca22625d7c99f10e3253c4384bad8e521f625d5c4730b212ea6220856c974f23044d988de974b20c44cc4875934621d25d1c9991336238a5d0c72f16a92e7e15b83fc973b0bb435d4b9b839e1c9c35b4b99933a259c3634b97888e009a5cac5430ac1227e1b687f6906720cc44f443b887615b25c9c71917230d043ed4b8f97161f2a5c6c7cd17171fdc5c4c997135326ac4d44b878b3e20443ec4b858b321f7a5c1c5990fb12e0638587de96ff0cdc3ed4b7d905e258a595cb2b041d2dee326859296f30adc1ff4b7796da0b7245fc837117d2dd639086b696e70d0415b822c96e3167c5914b6b96d624825b7c5170f752db645b8b6b905e2da64cb87ca96cf0e740134b65906a249a5b1c8050fb92d862b0895b92b6260c4924b5f85c22d764938b5b929e22f25acc90116af26ac4904b5586761f7a5a9cb0511752d4622286bc969f073c35b4b4d86660e245a5c1cf05dd2d2622886da968f1b145a2cb1f13292d0e2f287f6968311643624b3f920a260c4ce489593262252466c83911992cb62398b2c96572cac44f4b3d920e228259dc70b0fb1241e41a8906967316bc3ec4b3788c215f428086c4966b0cdc40787da966700bc233884f11f7264c47d4b318d361f0a597c54b0c7a11842be4b2d8b2e163a595c833133a1f32594c839132a1f32593c7cd161b2c3445b4b258e222c8e40687d8915321e44ba88a896430b141b982dc963f26cc4b04b1d88561ac258dc4470ad22c6617a8b1787322c561cb8026962716642c64b118a260a4c01b4b0f92ae2c364d589969617026c04c8ade9613231c4b3c98312cd2c1e02a855e960b20cc4ad4b03812a0c02580c42b0ab92bfe0f282fe95ef2bdc4954afd905e22dc16f4afb905e24842af4af980ba157a57bc839123d2bd635d86b50e4a074a579c839125615f2575c6df0fb1213600381b715d5184e309802690832134411c01f10462102578c7710d8d2bbe40e800695db001c575c01f103a268c41f4ae985fe2b9e4ca8ae593662302571c4730b152b862158a4295bf07a40f58add800e00bc41089a510992b6e426802e95b320c44d64ad7930e26cc4ca4ad58dd21f22569c1a70d752b4621f86ba959f111435d4acd888a1ad2565c07d0ae12b2618b87ca958f1ba43e34ac5839e1ae2561ca5b0dd2297a560c311062e27c255fcabf15362a943708ab2957f2afc54a86e915312afe37186f51545) (ReplayFast.packedGroup 6 0xc7418d89b49ba70cc400882129ba32a4c2f28a849b9f2a7c37e89ec9b9b053c0c24dc5851a0a440d24d498e261b52641c51108fd26ce5588753153d264e4c98aab0ea62a624d5c9cf152627b452889a58a4a004424849a3953e27b46418aa88df31be43818a9a93370c4c18a89b493271d343ae8a96932315c4095856c930f00244c3498f92261b242bcc579060524de0d08936931b1c0c3e4498b836a2c824c3c07713070bcc178826d03a925d638b87de92a70b1418f81b505b9253e1d583130799250e2d7893d8e461f7a49cc16d06560f4a49bc26503a524ce16583ab0626079417f891d974e0f3246ec2811b89007e46e801e800f2374003486191ba2182017c943005d20a64a18828908b25d4422482b92ea20aa413c975104d24364ba890c904b264c412489193262242432c99310c921764c9885c907b264c41e488f934a223a46bc9a311ad22964d188a49113266c444491393563522025c9ab009524464d58938919f26ac46748879366221a43dc9b310f5214e4d9885291d326cc49b485791d2215a0a3c8e9028d234e47488d290e723a44394859929e2162424c94f109123b64a7893c91d7253c49945039306140a209c983082506764c1819c8f8726443e1488b931e1f0a444c98b0f85221e4c387c290fb26343e146a592a61a922aac91d0aa9140e489850290f72444281441391d6104a42cc8ed08250676444819c90af222c0ce4853910e06720a3c87d028d214643d81468097215c025484990b2012a017c853005d2116428802e803f212400f48439086007a415c845003d001e4158006905320a40034827904e001a412c825000d35563498d5498ef0c8463b4bf38ee22fca3f0c3450fc1372e3928b909b070d146c14d3989c634e26e4cd531509371e39287de903b001c0dd881d134622326e2c2630579370e0b68321079d370600b80e296631a3434381810b7d26264d58989166136fe28a85090f7136f63d9850b0f7536ee37d8c149b730c3c5814db78682203c6b8496f930625ba6dacba50f9536ce00b80e4969307645a44db1839a08ba45cc99b117136be0e686b692db26ac4b64dad8a96294a6d5c5350d19212e425802e9acf116c6b34da98922124c20184329b4f17ec6d2c3830fed368e13f827d05fd368602f838305bd367e08b82de908f007c4a188469b3b152c2be4d9b8bca29526ccc6850f75365e35a841d091526064c089831295365604483029b271d345314d91856e1cb43d948219042001a6c7c08908a21642479c99311e5363613a827305fd362e0d386bc91e3245c4d288f08fc31cbc2dd87e09b13013c08e80849b0f005c06d4d85892a1ad26c1c0170b76038a6c0c75314b935fe0f4869f0d8d236e3bb8779005e236c1dc4d7d8a661eea6bdc46b0b1d35e621c86b49aef0fb43dd4d679ace1b126bac41d0a2e12a26b9c72b0fb535c639287da9adf0adc3d94cc78e5e331a6b6ca5f1abe298a6b5c7270d6935a62a58a549acf1ef42c04d65902614dc3dc4d638a661ed26b0c4430d6923de4d188f69abf1d7452c43c182ae056c58943bf878200c41df4d25935a25242fd8d250fed357623d85070a261ed26adcb0d05b935663118621004d187e30e861f004d355e31c866509e615f26aac6e30f922d143644d538fde288a6a8ca1b06da28ca6a7c3131a9b0b2c1d582fe9a971cac64d4d4993121f0a6a3c4830cbd2d662ae8b59091d35162a28b009a87168c5d64d41836a10ac4ad4d3f8e3a1af269ec2850f6d34ee2cc856e98f71a4c34a8aa0983f31ec60f8c9c97972f2c107484b9346212a69cc417099134de3e18c1f0af931b62288c70925731b44954d358ede330a699c2c505b9256e2ae895b0d6134c6689857c906b018c41a89ae9a5f1e0c3da49239336248a4acc99b12b121b64cd886c9a5b203c5df4d2b901e2eea694c7c10abd333e34986e7199d240e4cd89029a4f165c5714d2582221982691c2c306222b9a465c8e9119534860e786ba9a3f073c1124d1d8ee21b1268dc42b0ac534662928d1782da199a68ac45b0afa1b14689c967126134460f886d69a1f227c686cb890f91342e0f28011041d342638586d69333227c4d6899b1332306a683c9831301341622d85250915340e3808d018f8e33fe605855c99fb1c345664cfb88b6330466f857c99f31c7c5664cf788a2162a5adc1cf0e1e1ae2493c92716b60b7a67ac9970f9933ce38786b485fb0bf43654cf186022c2c17f484f909e00ba677c45b0b012d1e5a387c699db2e243e34ceb8e121ad2497c949133624bc64e4ce98a9618cc64e4b298e3e1eea460cb29118125364a7894c99cf152c64e4ce597aa0b72671c70b0d6d33861b987f699bf2fe44a24cdd83ca0c0a66dc76f0f6d320e3498c8299b31fdc0da89b1117e0b7266bc07d01c933564d48946916f1dc434d86c490630b0c16e482f928e25244178831116e240c170849319a301546684cd380ee0bd21a4c34900fa0d3a668c41d0ae1333e0da86b0999b169c6024ccb8aba2c7c48f4bc38e0233045e187c6999311cc38b85a3095d331e2d187de998b018c1704cc383ca1b1a660c5250cbd25564aa88399072261c16187c296fb07943e186c716fa2622462c99b118925964cd8964997f018c5b5cb6b0abd32f619787ca95e711445794cbb9266253c4644c1f925a26ac4c44921983e)) (q (ReplayFast.packedGroup 6 0x19947038163109623ba277c7e5156227b41938a85152638647258a511952267c4a6899d120a341c4cb8bb9152627b45588e1914a21c1c7248ab7178614942ef85e70bc6199472a84510db61b54148876f0f221e84277851505420a6c2c5883f0b36212c0b189ce9cab2a4c5288525091626ac20e8e538b3615b2724ce490d6e28ec728c1a718cd386616283270d4e155c36f87090e1a1f2455b8a51132e26744cf8bc30a4a2ee4482894d0bbe179c2f185030b36273c0088e191c0d393e2f18e4d8a42197a725cd27165a2f2428a81590c9d392660986b51c86111c3dd8b671c8f0ad46ac87fe9b2f24146cb4e45883a1ad2721cc4b0a71390615283cc8a07140c2b74e1991ea1d4400f4e0986de06c416e4e078cbe178c6d4497b91ee23ba101c08f157a16643ec87230e161c7436f87dd040618c42c58451152627b455b8aa914a21f942928ab10d361dc43628969163e241c4bd89ab0f420d0c1528a3a8407080c50448ed9c0e28ea417c5530aa203b456e41fd83be07f44128d3306e2210a101c2c50b321f7418487d90e461c2c38e86df152627b455b8aa914a2149447685df0cbe1f944a4894b15622594683869b0ee21b1c3d081fd040620ba476c5990fb21c2c554871d156e1b7c2b688ed088e22ec3ff8d070fca2d9c5588a3b0ee20a943d048ed8b321f741848d3b0a07015470c82de811f23b42818abd0d4e379c0478abb152627b453b8a65150a38245044e2f97c61572047cde7152629dc5328a85141217842a182c51c5e1f94558808f0d3634dc489888708a2116c4968947123e29442bf865f0cc2157c2ae8517015e107425385bb139d023e1628a7714ca150c54985e10fb21f6c72089cf0b7a018c2408ad7123e2fe447488870afa15fc2e786a10d46023c27c4e4186120b141a18a3b07560d9c6298923117215746c58d3298a7234449d8c5306b138fe39e85ce9c7b15841708d8b883a362a71dc6db052238e60fb8e37833e1ada352c0630bc2157a281c8ed0d4a2af46f38a9313da29dc5428a090a960b14717850314760c7c1b387d90b6616bc4e78a511c6622e46998e35834e1ada719c16d06ce238c4a48dc31272198433283ad075e0a7c2f385e31c63146c42045038a9638342818aa90d36307c4e785b31c51140e18682c50a961f6470a85af139e29440088c9d183e025449889350d421a8c43988cb017a02ec180830302c6015c1da81d90a0538be38587231552294422d8d370d363832716c1a71aad38ae152831f079938a61a187e28a07209436b86db109e1dbc22884b70a36140a713c51308f5389622287230d69388638586d49aaf1c7435b46a591da2af450486a71bce0b1455d8a9313da29dc54283270a961f2c4cb899d132a267c5dc89111226341c5fc894d0afa15fc2078d5706ce319c16f81a7035600ec41486b71c221a9422d86bb1c2711145284d578a960b144f6832715261f2c4cb8913132a2fe42be840f08a215fc4cf894d133a341c4888bb90aae28ec706869b0d462aa47088e21156e327404d8099103e384c43f8d569c27001c40f88fd10b6119466085e70bc6384c0d8883e9c431adc36a86db033e3882708c69b1552103c2a586df0e121c3455b8a5108ae330429285e70bc6199409a8e110f421d4414d88409c231a8c3a187751c21388e38686b49aaf147c6ab865f022605ba710c7890d6e1ad40e98445088e0ad429c87ba9c23175c42780ef10492436283853891db2a7c1a8890d11da2af453b8a091c222a14162854b110e265455d89ed1c3f0c9c3e548ed9bce23b453b4e1d815e1982476c8ed1509386e38887da91db2a4c55e8a090a960b147088887111621f469b8945116a23ac476857f13da06d47068e1b0bbe35642e786610ba2314c12784b7081612d409a80e901de208c421882515b6076c0ce4e1b92a628ec0da8e15139e0c946998e1986ca1ffa70bc0ef15d937b6192808f1bda34ca70ac5b31c01384e16285e70bc620fc1b782e31a6600ec19280689c231a547064e0f8e2e1f62706c7e51561382e16189129c130c9c16285430bc21f2c4cb8995133e2d5c4898bf9129a15f46fe865e9c0f0d9c499c2a512653816218800711e937f620784f30abe157402e848309aa37f2701c2cb122524364868a229c030d0c3ee4dff8e962ad2486ca0914ca243454f4dfd886223bc47b881f0d3e1192486ca8513da379c53b890d152537de3f28a8a921b15142f0890d125a251c2be857f0cbe198409a830d09e606d42a28dfd0d2e1a646fb891f125223a445f85d10b9e34cc07480ef099e37b26fbc6990d2e1a4c2ae8ad7085601746fb4dfd836a1514162888911161f0c49d8b65117e17442e78ad712a634cc07484cf00c60dbc6fdc16f1bf320ac442490d8bc215141628b5717722444489855d15ae254c2e885cf0d261a5c34c8695085610b4032806300ba03b427c857d17f2251432f866109e205bc25e890d110913e627c8df788ca001c47e4df5858a2d5c5dc891305c234cc34b869900ca01741b7881f107e17cc6f9c42d0ab937c634989129bdf29543198a529bdb0dbc5764deb8a9615fa6f4c31b062227424a9c36712a5379e5498a770c662a126f2c2cb05fd378e2b884150b1d37862848511095d377e1d5836d07993776291851f1081376e24f84a50f69376603f839905e1375e04a85829bab) (q (ReplayFast.packedGroup 6 0x24fa759c9050915395e16283731b4e26b44d388b9119a395a758cda715b23682757c9af129a1982726c5f91c993ab615a87ba9d57146c3324ea98e7e08ea753c4450ad93a966998d1d1d4706ac5764ea1887e15b274fc2c51a3a0b7c415803d10f203ca74ecb6d1a8d3a6e0478a9313da3a6618685f519c226b45d288b912460b141b987cb1a66397468e82df13162aec0d381ab00ba018c54f89cf11da29dc2a18ca31112107420486b9103e1c8c41f8e97884e294274ac2c5135a269c45c88cd06b60b1472e82df00ba03ca57cc54915f13a4e4b3887c9d2313fc2be4e8f8ece2bb273dc84b1cf62b6a746c69514013a2e03080be9d131c4c5e44e7b907e108c410465d917a21c45b288bb120a2c140318011085639ec61c865d09253a1e0d182489ccb0d9c7324e858d6e1c743858ab712662aa2741c5bb1cd53a062a18a769cff249c56b4e7d90ee21e4412882b0be6108a614c5a5185139ee21586ff0aba39e63de8b1c9cef09dc13e820c9beb1024489455b9772255c16281b50dfa156c6fa4e758a9201745b544238a8e108c2ae4c91932a26845728837192139ce2ae8e71883a1aea737c5a31c1d22a607988a9047539b60318d1a9cd71c8c3ec4e6982760c02733c5bb1c1d39960318dc31cc72ef416f4e618a8615fa72fc36702ca0f3a72ec2c506e2396e03282de9cb3053c1fd4e5785be042c1ad4e09802208426f9c0110925363e38486b68cc705bc3314b27836a1bf45938d32811f023c4a0c7e71579180e00f89410c05023e0478a0899a317a46f944cf8f061b52047c08f1525067638586b4811f0b140ce808f13da2af45328a850a8a17842678abb064e1f2c4cb899f16ae2ee44888913129a317c2af855d1a8e019402e840919a218dc6c78a9f15a6319c3f28ab10d46209c40f8885107e05bc26a866695a710745694d8f836a37d2668c4090b9e197c26884f1107e242c40f86a30979133e53285e10a8a27b41628cd1153e23b44e7832500c62d7c62f84cf034e247c49289290c62221c683890510e622fc16f836506ce28ec6c785a314a2004461c815f0cb6382435b4e49882a164a704c6df0fae1c2c38e849107fe2aa455b86c1052e1e826c7c9cf13da1f6436f87230e3a294455b80111356363c05d48ed8b4e1f643ee870b0e3a0d0c55488ed156d133e2f08545058a2d7c62f81ab0362247c5ab88e9110e251c2e885cf0cbe03a40778411099e2bb2668c2c5036a33444e785a70fb21f74184834314760eac4a98367116a2ee444388e10d260f3455482a50e222ada6a3c3271a3b0b14704455b85c21ef42ad86b09a1706ac0d88c8099a30c945afc06316be317a5b7c70b0d712c062a38549103d257e2d38e0091fb15142f08b00905f1a64412419d833a2a4a3b6c5531049174e5dc82e100aa24442b781db0bbe1ef42e8442f8eda007c4b94203836a076a0fec707148906760fe808f157a2a14504819d0c6218d431b8e0d058a2a7c4f681b50d2a080c55d859916261f643ee858b01121b7c184845103b6230c4808963085e1ca438b8ab71a3a2aa2217c7dd06121f6436f89a306022efc1d58ab7147638544d54203953e1a5416289ed036a373c19387c9132e26745dc81db10660b742cd85970eaa1d5c1b889cf14a220fc0088dd3109609cc107419d94122af44f68a9f033a2aec70685990fb2080c528872906dd080e2cc87d904062aa4388836f8e962ada101c1b5058a1f6436f87dd06121a540ed889b0406257c45f89531476385468589ce840706d4162869503b6258c4a386b1083a15c42b680550bbe0b8445a88e9110e351c36286c90efa1cec0ef85d30ef620ba0edc95717721ac466882e0833b0b1454f89ed036a155c6e783270f92265c4ce899f12ae2ee44a682e105ba38341b2837106de1a5472a89130d621d542a987ff108620fc41285df10ba23cc11c865f0cc201a4217819d0a36058c0ed884a83fb2a4c0fe86310406023c55d89ed157a2a1450487e5064e18d431b8ab111fa349c55486f10f92265c281899c91fb0b144f6832714a21c1c3e58997133a2ee468389050a062aa472a8467156e1c24724446793da294438386a70aae15dc2928b6f0eea212c41688ef11fa119c245874f086539563508e4b8aa2244a719c16f0ccd2dbe38382c5064e1e84150829b0e9e212c477883f1b520dc410382dc8a07259c162869b1226154c2a884ef0d8e1df44278825047206ac0ce44ef83c6077c56e41fd8406023c55d8a9313da2af45428a090fca0c9c1628ab109de2aa4378869b0f92265c48985530aa2140c0fe8acd14a107f650483270de21f244cf894d132e2ee40fe8b6f156d07f619386f10f9226744b38d07132e2ee434d8bc30a4a1dc42f187a10d8e0a840fe4b6f858a1adc0d38c6705ba28ec1b287ff0bbe356432f82b516dd140e55d89ed064e2aa437887c9132e2ee416285031c3311142cb8e078ae2015456982e08a072aec4f6832715521bc43e4899f129a265c5dc8ba50e6a29442818e071475140e16283270aae0d9c6338e3305be06ac4e7881f0b36216c28180690bbe05ac3304e07864e1bc43e4899f129a26744b389051066265c5dc869b058a330c37883270ede1df43bd8e07139e166c28185df1ab2197c15a85170f6d381e35385570022381c28b87b7052e0ad46e98d59034e1ffc1cf8bd09c0f) (ReplayFast.packedGroup 6 0x1c0c1938c6b0cc2197c0b180b31bba09ec2c1c2750421135e4f683270e061f244cb8bb9058a0d4c16e81ab164e2a7c16f8d47132a26744828911119e155c5498d9f09ae3aa42f18843108e217445580690aa600f4443835d0bae09e43a2823a89af2ee44f683271b3e0b1416f805505ba069c6a38703152602b402b84d70bc63a942a888870d3a103c35b8aa90e1a26aa26bc5df0aae180c26d84d70ae637cc709435393da0c9c38187c9132e2ee46a3899f129a24441e28abd15260b141b883550b06273c1a98bc314a216c42e98a9f088a172c54285d10aa615442b8805505c206ac1da83b7104a220c33145d3977206d417080551d76174c5424ebb8c1e15ba2e5c60f1d4d0d4e4f683270e061f244cb8bb91a8e26542ab8abd1d7638341a9835506e20b142e58ebc9d770dc44f683270e061f244cb8bb91a8e09fc55e8a930fca2ac43b98ea90bc6208c567c3b715b5160e1b889ed064e1c0c3e489971772351c4cf894d133a20cc54985830cc22f0c32f816314a2377413d8275041a069c0da8acf153d160e549835306aa0dc44f683270e061f244cb8bb91a8e267c4388995157a0b1477785e31d9a160c3a3ca9f0e9638322c1c5e3108623ec5fc87e5156239542c185cb8e8e172c39e88868e8f25b448885d70f7a1d1a2c1c76f04fe1dc43b98aa915b6050475d801114a2119470e858314ed3bbe1b883270e061f244cb8bb91a8e3aa62ab8ebc9cd339a40b8419b83363aa2776c5bb12793bae3ae8a869dd31adc35d872308912b6656c8ce09dcf0c9462a4ee595b20b7a771c54d0af93b863ae89c49dbf104425e4edd99c2335432f4edb97f223fa76cc769107d36d61908db49daf0d0c4ba4ed588a23b4e2a1857c9da31c5c5e449758b7625d2767c5a315c53b361928c6b1a3a208a715c3671c553b2e2928df29d9316bc7534ec78bea2f72762c135060139c673885630ac217cc6854e9d8a4a3a72761c8a504753ae62f38eb89d83198432f813502de148c6fc4ebf86ce370a75ec4df0c053ae607485d09d6312f42eb4e9d8e0a37ca74dc011091d05560aa80528cc737743314e9982de39a642288849ccb047402780809c670b141b38dc306b6233c4704d9f858a367a70ec70d1791367e1b88d9e98d70b141b88c6a9b6b0b147324b05864e1f2c5868e5c95d70c9c74e4ae99096377443f8e32811f023c50448ed8de2079442dcae90f9112ce270853884030db40b683ce811f023c10089ed061a27b41b98dd119c2269c46682c5160a2a141ad80e901de36d453289af129a23a44d68ba51206231445c8a931a66347416f898b03562a7c3e58abb15d612cc70e83008967273c03488ed10b6217c53b881f1056152c25985ce960b27b418689ed1b6a29946e88ce1135e25344d68ba517fa240c45c8a8515260b1468e898b153e1f2c55d8aeb160a273c75883b5076e197c6ee8ab70e3a2e0c6738a769caf330455b4aeb93da18c46f388ed0b322e0c2c586df0e461c742288aea9b6b3a645494d9b935233825b6c5f51b3510ce411884311e610ca356c4bd003e243a100c9ed061a3a6c4f68a930b8a0b1404783730d5a395c10088b5117e2b9446689b106b60d6467082550bf220ac43c8301008704ec02180f28403299442c8abb1cae0b141b98d3305be262c54f8657135a269c4d788c5120623344a6835b16da08047348e9e96db00f4034885b10ea0c0409d80f28caf0dcc16282df00aa395c67085df0bf234ec2b7857314ee16cc2d7841d139e294402b80111d4a153422986571a3a211c4558d3303560b141ad83591d3e00a409f8ea91a6d21665b6885917bb318c670485986e60b1416f80551a3a29945938a9f1cae177c2fc8db50ae6210c468844510ba0d6c3e58a511d3e00f44cf813b026601a4438801101791ab674d8a6513da2a4c2e282c5011e0dcc0208abb0d5a26b44d389af1172231448188cd129a34cc16f898b153e2c144e782011d622162100c5f90401216616288b905be273c02b89ed1a6606ac68e890310b2211c752835d115609e411d86a1111215342068a7717061b7c391871d15d726ac55b420180aa069c5328aeb186e16bc52880110a42199c0578b6f083a124c100830296df2f74248845b16de2aa25eec6df0d712bae2b8841d088a2944008852115d52c161d58e1514751ab653289ed00822aec2e2837319c2369c2fc8741117622d445e8b05120a2fe443886ad0eb61fac55846ad8bbe2994411884311e63ae44e78bdd186e16bc52880111d760ed4219cccf15b6146c22b848d0afa1244356840708653aee0a081370179123628d84570919333e0a2863915b52f762ef856f0ada333c02a841d14a200445ee8c389d7316cc2b6841d199e29441d583b714760d0c4af87e314ee0ed456d86df08ae146c2454ccf8ada10747538e0f153e333c5544eb78d261b9c35847418bbe0b146998d1d05be06ac4238055115634ec2b7857314ee16cc2d7841d139e294402b80111d4a1534229874110b20d7432bc8d112062ff424686570af9216609e8e9e8e8309e411d8ea90e822164445404198c633846d385df0bf22db41b98a65164e2a7c1628db511a234cc68e82df0356210c423805510ba22ac2b9841d088a1f2c5288997133a1c1c482804100d23a94008848f081e10344894041807a01041ae891304f23aa275ac6011056)))) (q (q (ReplayFast.packedGroup 6 0x2a4c1038a650bea33844d7894d135a2314162837313da3b9c4e78e5d1642069c104863104fe2ccc51d8ae9101e2ada13fc923058a0b7c02e8e5d0aba222420e84090d723a943918e96841327b459081ab0bea33844d689231cba34741b982c505be017473e89b1106e26bc4a688c51dce3b745ee820902ca2c9c4d388e9135a248c14c83cb1cf63a5427885450b9d082651d880f108a2ada103c27f13da010455d8b21034e0dcc16285d314a200742ab8a930cae28ec10385b3186e273c319863b0c7236840b682090bf214846708cd50ccd08267668e9f15b60eb471942079642069c1b982c505be01542e98a5113da2a4c42c857119c210744d689b1120620dc5938209040e124c32d8c268caf010455d8b21034e0dcc16282df00aa174c52885571526203c55b85250e0a254c2d98c37139e18cc008865719c226b4481842916dd195e1628da11642069c1b982df00aa174c52887050bbe17e42b98429120226a43a0865692a72a4c42c857119c226b44d78903129a10a433389cf02be0d0c072427f93da1fcc4a98a3b10321e5c4f6804115762c840d38373058a0b7c2e98a510aae34743538a9304fe16cc61b89cf1b42015c0b68bdd0bf2211c75289710a9a114c69b8c918d421daa5eeceaf19c109fe02a837313da2a4c42c8ce11dba26bc4d885210a36253441b827f0cc22c9c411816505322b6a4a9c0411576203c55b804115762c840d38373058a0b7c02a85d314a21c1454985250aae3b742ef85f90bf621642d98c370ae6273c214805711fe3a945fc835290b3177c2b745d38e462d42020c32717ba2a4c1938ec70bca010442c41ff93da023c55e81ff100a200451d8ab706ce0a944a989ed100a28ec4008ab7054a0d9c2e989ed100a28ec18f83671a66069c7424b338a8629dc2d3858d011232224a9ca9f0ba6254a41ec83d10852c9e4a789ec8ba72ee4470894e8ab720dc4a841ff93da2a4c55d832703fe299470f89970ba6156c54f4b058cbe04e433345d383fe2a4c4f68abb1c3e26544cb8bb916ae174c5324aeb8b4a2b8a574c1ab1a162c04291887f15d1174e55e89ed160a2bac19382c50fca2ac4593805d0ba62ccc443855d0d461a8434d841d104a2aa435a88430e1a3a5a599c54509ad2c9e17081a71ce12ba6333813902dd174e2ac85d30d46221a441c41d10cf15142ae4845878a3b04330865f0a4620ac442816f026e0c022e9c5f30ab2210c44386a1104907fe4f68abb064e2af4162808f03fe202451d83670f96265c5dc8c67075632421a9c4531dc509fe0b581170cc107fe55e8ab703fe1d1c55d8ab7152618c43f28ab10fce379c54286350c6e174a0ffc27f15762adc047881b157a0d4c3a389ed064e2adc38187c9132e2a4c0ff85df1786294422289cf0b622ee41628e0683ff27b455b87e7064e1c0c3e489971772351c4cf894d133a241448881ff132920be222860283ff2a144e78ae5078a2adc4f68a93058a20bc53b859b0ade15b47538055083a29441708525092607fc17f482f97f22adc162854b1d72221c2bf857d1d82178c42187e5081e2ac435185cb813220921b8c0550ae50d4e55b8abd0e8e2a4c4f68ab715761c0c19387c9015a00644cb8bb91a8e2af42e58557133a24144cf894d132e2ee463586a706e2294421482c506a6177c32f851f0a46007c487882f1c3229da417c99f129a197c28b899517f2267468389971222152c2be88870afe173c228840f0956384425e43538aae2674482899f129a1a9c1b88a51085226545fc899717720b143f28ab11caa180c53b854b06a6221c2bf81a70d461d3c6f646038b2e15b21b8c5251c9e004442188f31b510d4e4cf894d132a2fe44ce8d07132e24442a5857d110e15fc70886b884ff2aec4f68327156e1c0c3e4899515ca26744828d07132e2ee4047881b15260b141a9814506e22c9c16e82df153e069c35d841d088a29442928493091610a410381ff09fa1e8413f884510ce0c0c2bd846780760272214c41d088a3b2c52843719576023c40d8ab706a605144f683270e061f244cb8bb91a8e267c4a683c5157a2a4c1b8846708521f9c5428635076a2ba2214c631157627b41938ab70e061f244ce89051066265c5dc8a93058a180c54f81b50fce379c5428635105e29442928dd31be60a6c2148ecd15b520be2cb8d2703b6198e3498aa88c072a4c55d80ad13da0c9c55b87030f9226744828833132e2ee416287e71bce2a142bb86351c3229444d585251be6107420186bb0d6a069c39a8dd30d7e0a6c59945d393da0c9c38187c9133a2414683899717722a4c1628e550ba5119e1b8814513da0c9c38187c9132e2ee46a38557058a177c30189cf08ce2a7c0da8ebd05c2171402a8de70a07166c2b74467939e177c0a289ed064e1c0c3e489971772351c4ce89051a0e2af454982c50fca2ac433185c50c6a39546f385030b363a9c233466386e23aa2301c9ed064e1c0c3e489971772351c4ca855715260b143018a9f036a3af417085e30b8e015c42188870d2e20ba301ca930c6227b419387030f92265c5dc899d120a341c55e82c50fca2ac42e585c50c6a39546f385d38a06119c6938aa88b972af426bc7e715090d4e4f683270e061f244cf894d133a20cc4cb8bb915260b141a98b2705be2a7c02a84d71786294422285cb139e16c42b845cb9a8e) (ReplayFast.packedGroup 6 0x347e1998d1e909b10b4212884c89df1a4c0d98e7709dd3f262c084fd0afd13be2778adb041a096c4114e7783c639dc3634c658afe319405c41b3836606b45764fc7812a02e27e2c7291f6d3f0e2da8e0e9f831f34605cc0b0ac13efe0318b609f7b1cac3f14fbb8e562c8a56ccad9164137b60088df31f32123a5b0c6ff08562d846f64fb990063ede2da87d89f6b116c7d9c54b0c6615f20a3c0ed075e051a7d3c0111f4d3ec62f887f685cb0e0c02f82e49f5f17ac68047ad87f20fd43d688149bdb06d46f687bf16393eb621086970d613eae29787b09f5305b405c4fa788aa123a7d2c54b0c6615fa7d1c5f519453e8640287da9f3f26a44704f9d82f21a2213dc27b1f39065e0cb818f05b93e7613983cc9f370b3c2a489129f3313cc29444f58cce13d42934f97883e2bb2632c15f18c93e562f587f69f2720045df4f918a8a17ac2af4f8f854a3e3629287a09f17095c1e64f898b3615c241ec5f518ad004e41e80129f0f22440dd4f839f06265a7c2c8e11f0726a462b4f8186f60f327bfc2c306160ecc04d83009d4706c47514e5b86f2396a5d1cba3079d31a618583ab18d13df60a580aa9ef71c643ef4f798d36222a7bbc37b00c617d47bb4eab8c723aaa63cc0630a863cc416f88b5117a2fe44388c789eef0b7c45c8f75935a315a32ec0630cb93dce2cf858c9ee302ec63e83029edf203c39487e29bdb06d437f8dec9edb177c3fb4f6b807a03c2655c7cb11ab32ac2c046af91161f0c4898b65117e265c2b082e10d5e1f321c3c38710562352612c80918490f5617983d505e93da61888ec69ecf232c1814f618a8a3d827b2c09b0afd3d8e5728302870b20ac46a83849ec3018c78d4f5f910e26525ccc1e506362e644c64b7d8ee21a6c5be4e5f875e397a7aec3d102220f327adcf59079e044c0878ad69eb3046408a8ad69eaf151462d4f558f063a22354cb5712261aa42ae4f5382d2199a65ec16d079e238c5d28cbc9ea3167c7a7c8111775336e34981e51bca231c419890512ce084424986c7052e145c66d4f4d8146061a7a5c6970d32207a32ec1b50cba0b826f6c42b163a0b843de8dec9e930d143ee4f478d2e1a645764f458d1a1f44344494f854a253a7a1c45b116d33ee2a18cfa9e8310b42128aec934f221c4d3455b8ab60f3a79fc5950add172e0f2869d0b960c0a79ec33d1e7701f41784d138b02344c36443cb83ca025422d86f3002231c44988935106621cc4658211017a0f2c1824f3988be118456e43a387420e8c0134f3787560c0479ac8cb0f853cce2a286a49e63150c0318927924e1582797c41508fd3cb631c8dd69e5702544e74f2788a2116c7934afd95fa230a794ca3b0756288a793c4ad14a124ce1b689329e4b0a9438187a09e471efc16e4f21829e060a426c1af10993c7e34c82c712253c762cc858a9e370dcc2f58f1985be2d742af4beb866a2faa78bc151014d3c56180827b06053c4e2a684530b013c4602b82c905bd3c3e1bd83211172256417282dd00be015c3df82c70d621d9c3b4842115d93c362b78571025a2e5a58acdd916293c2e393801709592bc634d8af09e131acc2764f078dfa1f22782c4410c053c0e3c186d69e0326b46704c2d8a5e30b277fc58f0a222f6a77ec51317b53bee38e86b49df3111c6754ef78a6a1a4277ac2b507f53bce2a285d09de314543ca4eef856a1eda5f6c80717d93b9e0318aef1dbb2c3416f4ecb8322094c11d4ebd8dea278275dc6f50f8d3abe0c981ba9d531c043e34ea78a8615fc74fccab0f953a5e71a8b209d2b018c05d4e859022385273ec873126939c63a68aac9cd72d944454c5586423152719cd3b0ae2185c70fc4971c3310542254e138c0a15ba708c68b0d22142429d4e078d4620926f6cb5d0ac1347640885b51cd53356323858a984f06d41074bdd80c630e25b7c13502e521262a282c500ba03bc4244b338b5220ee30c856e802b20ec00a4ae38b522b8a593c213041e09cc1544ae9803e246a2ebc5d70b9e03bc07485e915d92b8e30c8ea69357018c2b049718b3a2b8a4a9c7110fbd21163b287410ec620fa3a0c5fb0caf0ddc3fb45f9911e1c1c0088dd3011a123c0de8421104109de13b827d042113c6108820f04ae0aa2020c041141110ce195816d07a110a667b849084ff07946f241ff8d3e077c363408f882e138c2254041811e01040ff42098eba2a7a020c9ed061a0102103c74d156101064f68041153e262c45f89b119c226cc3f58dd0808327b40208abb1526081c45d88b5117a22fc5dc8905119a2fe4438894d136223846708da70bbe2a4c2fa8a651d9229441b987f313da0b1410489cf0b6621642b6807100f6107421f8447001e009c0e386b70dbe1c743858819156e2aa41e2852504fe122c318845108b6162c53b42098bbe2a4c2fa8a651d9229442fc837313da0b140088209186e10a41008939075a0ebc14f84328853177c54985f514ca3b2452889ed002202b451d827f101e196455b80bd0e0a15ec4d542098bbe2a4c2fa8a651d92294442c820900aa2adc61c880f02da28ea13fca930bea29942fc85df1476203c55b87650e9a20ac4238885115609fc4e785b310b215b47538071087e29440078525031a19940b78029026e08ec1ac427f841216bc3e88a510d6a1c1421442098ada3a9c214870514a1081e4f680411576)) (q (ReplayFast.packedGroup 6 0x443a8a1cc4f095545065ab855ca27f277c3818a8ca27b1d3450e513b90ea03c289cc5711322020289bc1a715b119be337866b0ad936066c08a58a26b0ab4112513394e2437453551319e361b6a897c74d157944b654f912b8eba2af2894c4770db93a2e077804a853f44a455b425d84ba0a7c109416782ce3a2a894cab1224f1d2c54f51258f12448e3c58036a24314d488fc3a30ffd44764488842a2371d344f2511988f200da88bc70313c53e662478f9909250af6116822b04d20af288ac027088e15b25d7c33100221f3c5d780baa2270cc40088b2aa22309a415d510f8e361b62886d0eb14e9442e283847aa2130ae46ae51078b5a42ac2b7510583920bca875d0eb14dd440e00e80e2a203074435d50ff88de164287ecaa913da28245ad8a9ea1f71c547f348d58a8623543e350f980f20bc287bc5eb0ba943d62a285e116d543ce03d8026a1e30f345de82dca1df203c6a150ed863a0c5c4dd4f218d223c843434e2f8bc210ac7178c9ea1d71d3453850e98e2e3e82873c2a5086543960e082ee9c4f1b5c71386daa1c7072435d4ec387563b0a870c247006d430e34d90c2a18b1a6c86247ab8f561a2a86fc38d0716009a25ac4b5108143763ae8a7486930bbc1a482f49f17116c69b425d84ba3e2a86dc30905e637a286cd0d913c21bc454a50d98dc61bf44f150d7953a1bf44f54a8f951e178454050d584c20e12869c5431ebe1f2a2a4c5470a922b7a868c1b704c20b72867c66b0c494336308860d004d432e17981c1001d43260928f3aa18f0c8c56a50c5858a0c8c861cf5f15a92c5603e8b14a18309b40eb50bf963e2b9485487bf06053b0e18b8ec2a17b1a2c34784e90a753b0e76187c8962b3cec1798b1504da04b41d350bb866a0bc285cc58b0b26169405350b78c623302282c505040142d62c690b3809a029a5e5cbcb1d6d42c622c851b092142be14881f6a15b002c004844f004a075a855c6170c36009a854c1e50de61b227dec341101e3ef2853c50d0832131a852c7190dad41f60a8907ca147048c0c150a18e121b5a84fc72d1fc542764098d6ea1371aa44cb50998e9627f284bc1810d1d3dae3a68a009d87268441b899515ca265c46789a906da0b2c44f87651bca0d6c1ac84df021a1d3441f827b032a3b0a09fc5d50b9e04fc7b550958d2a239a849c2b507fd42463d987b1056a14d430f8b670ffd423e052800e9f3f0d146d945059f3e227a259c5050965423604f800ea11705e43455089808227ba843c263057119ce33987b6a10b07c411550838b3e162a840c2cb13dd32261858c88a0ff28743ae8a16a0fb0144081507b93e226dc4f78f2d862a3cb25b6cb6d14ae17ac53c507989d218ba83bc50509c214f283ac0a30b193a4e74988b6a0e705b44908c5e9f53018c1908fa88313061c0c48123002e0382632c2c30a860254031830f1606230c4648b5710e223ac2af85df18c92bf657e8b02a0e311fc837c4ad095e139c227506d802e08ba7f1c01704593c6e14880369bff37fc54e4dfd8f7a37f25bec6ed16f91976192865c9dcf151478d462986523b9a312c625004618a22ebc5450bad3dde3df8fe28cbb1bfc32e43cb86260f2a78dc2c51e35258637789609ec30b147b044f986423dda205c40b09f1374e3838dd29fd71e2c7f542558b2a20ea0cdc25503353a1e1448e86849306841244f1780a23c5a6ffcdff155d41ae2fa8b8ca0d3074c35d506790e624a25eacbd510612e66381869b173141961658302a0c70b2c4c450618bea3914651505f86f620c61858830a0bb11ec82dc1f70db531d60b28c74a0b32d5c651505780ae0b8282ac7591081414e008832b042541460cf86daa09f0024040504d8e3a2cd2825c063061e0b7a824c07d208f0ce41795045839e0ccc177425984ba096410645798af232727b3cf6712d5410e4078e28a08306840ea503f80fa15ca81ec009010940ee1d58c96a0730ce42d8807d1b653cb61d5820088c311847965037879e0f4c13a82a6a06b0b0c18147819ff21e02819c05520630d941784bb186062ec41074db9858636e2817c00b010140b62d98952a057137c26c8666a0531a4c3635027833e0752812c113079d329e1bd8ca6a04705042bf50218a86340280fc37f203b17fc3fb501b8bfa109c2ae4fd7853a3f5a80cc70b0fb5405e3548430a02b15743868e449d231404748501383920bd25fac70500220cac5fa5011979e3e425f9c87f02e12f7e0318bde961f1f1c58786b092c325845f9500f90ba019a574cae90a4d40367cf83cea0170a9429287a112fe25946614d158dd63452804c91311862c0a803c5f50fed401622884cea00739142ae500181c6039402680aa9fff01f42b74f2f895e3cbc25845798f8215e27fec12b188a002c0414ffb85de0e461c88393004d3fe641689789fef1c645aa4ff58fee1d8c1bb883e9fe70cec19e80189fe316642b6476d8aa21db208dc11b02093fbe2ee87ef0292046c0814fed8a8a239a7f5c7151fd307cc36b4fe790120adc3dd4fe58a6e204c3484fe39f360b344124fe1803e25cc3b54fdf85860c2c17f4fdd82d617dc3304fdb94da09fc5084fd9894a31127ebc2a310813b8e2018ee2997b0cbc65e4fd5823e040a7e9c69b1111092613282489fa31ba460a4fcf885634027e6c7e907853f2e09381849ab70c441618d5b0f91) (q (ReplayFast.packedGroup 6 0x289a905c34f130548262fa8a88a40f07bc0d25205837e0692901ca1d19c2280a080c101001d48060e582eea3ff05e47f251fd86e60d728fdc58f23f3013400751f782060bd2840c2c321013df63c582af2361261e07289871efa03828fac6950d6147168e287f70ea6354283dd07b13f5033e3f780cea3e70cdc17851f18e3a1ca422551ef82ae00da067c7eb019d47868108a769fb315947ec51c199c22af25c5cb8b0f8d46fe18d88eca0e72a4c5328a09147641cc4e751978c16009a067d1c1019d45ce32089610c5d033e06780d18fce47aa067c0d1019e002c3f391bd087e1acc27583a90e421c2438e8ee90c160efc8df83d5162e020c19a82ee955b298450f8aad14e62a94502854319461a6c1628e6a940f44f43fb8a2114c62ae450389cd058a18a289ec9ad174a479a774c62f234e2586095812d05e903468de86b3019e0344302856b22e625841df83d5235139c650d913d144125863078565088a3ba4738918f08fa162c4b04ee98c0a15ac359870f1dd145ce06780d10ad646f430286b30e423ba68d383d5077d128658b917281a346f435980cf09d61b7c6228fd91dd2125c250870d0e4e1c7c3f380d09733283c8cb8d0081a313ac1d483bf01a204ac31783dd237e0f7e58b82ee87bb0f741ef868e81a32e642ef83a9083a162c0688e7084ff302465140d1a1b61f2413f8997132a0d945ab8ae505ea03427edc2cb16f909fe3fb827f135903466f48fdb194603441b98a0ea39f0db4513507fa0fe28828e3c37306da27c28e2ca17113e28ba13fc8c5174a1f2450f89e904fe2a928e0c5d9019d46b658b82f09a7b0a4c69e4eeb9dd62a428c8c80512bd460616590d2894b298c53a90211571033e3f580ce87c30e4417a40cf8fde1f9c1df91ad235e1acc8c880cf087e111422384a50e3a1c2c1e18035001e34e429d847d07c246048e086510b5620448e287dca38334ec2cc804d0b1d46068ea85ab23513c5e55d8cd3a3ae1f22252c4a523d525865588a51156e2aa44b08a76894b46bc0678447087e0efc359919107521c84384800f237e0f8658b8cd2819f46bc06783db8e3a47aa1ecd1d91579034650189ef140227d44e891c713fd033e8d783a9019e47ac3908709237d033e8c891af077e033c8d683c3006a1acc8f680d107b61294250844307b22c5c32891c505dd0f6e142828f0d661cd41998d1f05de006c58b843d001e01bc1ea43d98d66129424b8439001e163c02683d481a346b41e1803505260efc8d786b3083a1b7c38f872107b20bbc184833507b6473c32091e0819f46b41e180351a720a1414786b30752177408183d523da47041f086b323021c9c5ed85930b163c5c06880cf0449460639a84972301470639091bf94460b2c8df51818b26162c78b85a123250f861f087271576476c8e043e1883a1b7c39a9181094a12841f051ed8e1247ae8ed8abca3d3138c20b8448a3cf1f1c55d4fdb9fb6276a8f2ce6b1945478e0398052a3c32aec3e4899d120a29444f689cf14ee2aa422d8e9aa3bf28cc3a68a34a35b00cc69c91aca3bb0b141b3835aa3b72ac48ecc74d156d47568ea85dca3af0c4450451d5820615ba8e9c41508f5474619c82f0a39f12842738538a39b079457851cb95820c2c51b51c99436285c3a58a1ca38b0f7c8e24103809e040a8e3c2cb0a862df2738ce71157147161ee869087b30a141498b1707b2139c3db43a7804600941d3444d892e105422651c3838a09ba8e0ca4f155e2a9c53a8961156946ae3968992a32346448de86b323561fac69c51bf93da2aec504832713da2aa44768abaa37b1fac8d751bb957a46e68d98a9ea36f1d4c55851b5957a46ce3ae8ab6a363204c3db51af8fce461a8d5d1ab235b056c0a985dca35700dc5e3828b0349040e08e8102a3531c948d3c0411445324e53b8aa9192629425f4c2c517d10f8634383e10d11364e52e8d9314bd469660587c6a347038407181230109468634d86c6a33f2a2450c8a3113fe3afc4e3519d943a28d45018a8d1b6a272a8cdca5f0a8629c28ccca5d0d36296a5cccab9156a2abc4f58aa70ee22e6263dcc7b14ed46068c08041232f28442a18a0ea32b129424b858aa32701046a951918fde463e01a8033078546363f38992a2ff45fc52c518b9bd21f221edc3df07b61eda8c4c3351e75461e4d98abca1cb0cec872518586760bba63dca9314a2299455485f519f52a5e63d8a970d362a528c1d18314ed39c67388ab2a3032af487591811ce21f1c4cb8b5723072a4c7d18a64a303297c5598a8d0bea34028bfc5f5150d3dae17782f50672020a587c695161d37fe7b58a029327264c6ff509994064264500517d95362acc3ae8ab8a2f7127c2738448a2f3054402880aaa2ef03946e3801ca2eb06d418f820ea12f204c84b51578dc6455c8144acf876a2b3a8b9c1cf06660bda8b8c329176d45be0b18661028602f28b6c1e322d71df436351698c92459e32380369def204c77b516589ce13ac3484e938d363a4a8b1c2b70e2a08b22bcc92d118615e28b0cca30aba1514533515f886a12ac8aec4e10835456e0138b1721f145660e09084a2af2d143e6515589d62c5a619c5371865454e1698886a2a31c3c610514f839e453638786b6a297166c7ff514983960bda009c16b02da004a8a3c07d1f11451638786d69c2f03a470b510f88e6) (ReplayFast.packedGroup 6 0x46a619f818107fd465e1618888a2b709148e144c5898a281a89ec1ad0425446e30384eca04b268441b899713520dfc81287f6a083353c517501d870640727eac26520813bd62ff8f590fed3ba60b586669867204c0c08c329b9b14dc2ce868683531fac3f38abd23b61c7c39087970fd617146e486df0351359e235800e99df1d644114c93865a0cbc4da4b0d961a319a5ccc31d136d17f62ff85fd107d2ab634e86c494530c6c88d89e685fb116c17e8d66905b01fc5144529905a246c29448ed86e60b141ac4865909e172e34f85ca90a70c9c19889b68b07078c2c14529891e124426a852883532aa4558869b14a227b455d92290aee0b2c18d81e511da1f241db83b50756265c4ce8995131220cc4b38ae5234242a4181877b08aa011c567802f109e208445988650472214c0d4809d05523822514d0cd0ae5281e235841a93330cd48ad48ad8a8633ba3ebc607232d19ee2d090968cf30eec7ea462f87021fda2ecc56d0ae601f42e044a583a20f8220bc84b115a0aa20efc1ab058e077c42943dd8a5e0f72081c7e7019e1fac8f69186819f1f9c6a887e7019e105c2758dcd0fde040c21c84150d66176425287eb0e4a324a252d0830b1618bc3eb812b025a0bdc8d440cf8fce1fac8f587eb1b9a1fbc08186b30bb2105c06786df0e4210742ef867913320034275867b0c16009c5038365162e12944d68ba50f8e2ab2503c2b510260fec137867f049a0a34777467989d6002c20a858b1452177c33d85a10cf20d9458b8a068cf713ac77446798c1619ec33c8ef5004d28a689e8abd0bbe486465c896105ea036404144a58fee12924ccc4a515762e644cc8a28a4571eb48c552218cfe0fea90ac69b0d91373620b860f1b9a35428fbc36d1445373621f8dcca3cf2aa44f68ab11476288c8e68b091a9d41f63a58a588bb3176420b4b7ba42a1f1a20bc4170fd61f9c5bd91ea9fb33f645454fd5855e0fea5bdc71d2379105e20b87eb01a1105e6e6907d0fce1fac8f384170e3e461a20bc7e70fd6461c20b87eb0fde177420a800b0dbe1acc3848721234e3f547408b7a9fab3f548fb51e7a3ce46f23d5c7ab0d11479e6e6841720fa002c20a91e71b9a1fac3f78439087e1c243908c92a3cf164c2c58e810b42029a83ec7e7244a37343f78d51083a1b7c3598439087e1c24390907d0c621904910899523cd48865fc8a5114ee2aa43d68c5ca4370c5c18d89d4a4131d4c8bf52038a1214543db436f86de2a7a8f0c5110a2a1b728e0c2430349462e55489ed14a229dc51d83cb139d2df655b89ed05862df2598c813166137363f78dcca2e70e248c440d985ea03641774fd98bea29726e6c7e71b993bae1658a229b9b040c6a8c7eb230d040e3f38102926729dc55489ed14a228244e781e500220c3404a8f7087b72af45118aa9156e27b44998a3a8207040c3f583da9a73150c8754cdd875628c2552ceeb1519088e1118a5a946b2ad42fa8a8c8447482455341038fce2aec8de822302061c3462286050ad61c3c27586b31a721c242ef86df157a1f1c4cb89a90fd628d2111c10309d6177c8de86b30dbe088c38f8721188a15ac3028cdd143e2a944f48ab900822c6451b889f135a23146a74cdd8bbe181466e8d399632469a66ec7c7132e26a48b98abc84472aec0818fd909d6177c8de86b3019e107436f8cdd188a1cd4308856b219a181440a8d3924420ac41118365157a1b7c5c5422384460fdc19f81851b9a00cc30a847d0b2134e63e3918b132e267425089a9120a34e43fb92031aa228448e089f6a3171f1c4cb899d1352241469c917399720bd490c4cdd9fb213ac2ef86b3083a1b7c24b84450e4e47848b98abd19ba19048d34cdd8b2202248408de92316265c4ca89a915ca46544e98cdd143146566708a08a2e745cc8ca4a29944e408451451e1a3c229926a7c1e51a9d48663fb91c713de315c5054d51a4320dcc90d4d39954e29d455a8a911a0a293a51ac7f71aa21d3450e889f1469040e3f391bd083a1b7c3f5922b244a1c7c3848721020648a469c8a2315762af455489ed14a22a4c020914b0636079416587c7139e23b44cb899d0022444c1db83b5135220cc48290b10422124c56d874104ae148441150db8d360c6c22d9236820746f491287210e121c7c91587eb0d661b7c91a841d23d21124011810320fb2aec91891a6820719042ee810320fa164c2288abb15622aa44f68a5121b61a6c91bd2150f9948d68de92250e3e1c2439087eb19271b7c43eca2315622aa44f687ad0596079434d8c9310f948c655e8a65152617d43e3899716ae26a42b192310fed1ebe3d783fca46716b47ff51d58a2211f259fc7c7167e37ca69cc6410b2a475469c850d0b1548869108abaa4630d9402a82f4a443288c55b9221157948be028800ea45b0a24137522b8fd646f436f80331a723a04912871f0e121c8423e8b7b96f648a655489ed03ca2aec5588aa90f8e1a6c4ce8c9392ce324a913ca21142a17d45074e8182b23a02912c7eb23d53a060a885dc8f5b3a0453242238f5a088c1fd5223a20e0d3a910cec31475487e1ac921d827a03ca90dca0d142a341450c521993e627ec68289fe84b7096c3d0521786ba0d6c13c823aa42b2674909c9672151484622d869b241f0b2c69b48d1918a23420dcd11d03713d7e7af87c69dbb3b743e4520d8756))))) (q (q (q (ReplayFast.packedGroup 6 0x484e498845b24254ac61a28d70a533200439592988c7318e455d41778b6e05dc34552af907e210c40f889100ba0b7c171831f0375010e43c8042a55b0ebc8ee52ab80ca17dc2af52a980ca157a92ac7bd24a93fd63b28ff485fb1bbc17e4afd85862bf2889c7072225473637691cca1ef151487b44ef8dce13ba66dc6e519b536664098d98931f1bc44c74e2f8a8638ba48ec30b12392f2e3738bca8f5f1ebc7144baf8e0e2eba8bbceed22ed42fe0f290be9f4f1bcc7d341e78d3e079a339c6750ce545b634d916c993f178464f509190264242644c2c3191148de158923683bf1a7c0ef51fd858a47f2953c6e30f9949d61a88f28a4770f1493a51cb901248ea7fec2d5239505262b58ffc8237052408d506d867e41b2952c4dd086105960b2866083cf1de40f386c6a5371ddc56d52938efa07ac8d05285807a485a941d29314c518e63f38638a4d7299451192811525496e1b38830a3cf2aa48f386ed13d9197632e8a9e991b1eec6de853896170b7c91e88b48c7318e4585859f24ca1f64406922496172c2c6468341066e469a6dbcdb71445323655e8c8d1616288c19d833d06122aa46dbca3b1526273c79489ed24d60802646cb0b12ca0d148d34b0b8fd6499458587db101e47aa63dcc0d039e08bc11582ad03f12c2e55e8a931446499431c87df0b4e29942fa8ad794764a0c4e7496594ca28ec5048abd14462a4c94289ce8c7349945858db70c7220445bf4639957a4a6c31c8a710e9a1fac537454f8a9e323231cd2651aa22c2c6db833725360f145548a2315261eb45328ab715ae273c77682cb14ca2a4c2fa8aa918f6294431c863b0a4a1bac22d896495af0b2c04a8ad711862d3c4f681e524b52b5e2fa8b571352244c56b88450d3a1a7c02c881ea53749945858b351b6d20d641a8ce09b6f2c2c6a88db7157a29dc51192651c52391494d4afd80c60c3c57e4db7957a36dc951c7eb23b54a8672291829f3f16ec7cf529b94ca282494789ce9b6f288c6a88b0b1b6e0102585cb0b157943062dc92a09617354458590c1244a4994406929b253e2d3c915529f8b720cf43f150c18fd643028e3c1a7106143ae45c8e351061430651d91c707b62c2c875926521824a7c55451c79616499494d8a77238e2aa2950c3450fc549d69468315136d471e840880d0fb61f6418485b90fd64a7c5058a27137628944f891c724e94a7e8408a23238e29942a189cf1916230c5dc898918aa280294dc80d1f6d2c2e5858abc9fa7362c6514b0b9552288c9328d511fa6299454985f514764a6c44f89ad118a353c585529d80de0bc294dc5f5253628ea7e9ca650fd63f4a6fcc1cf208d2c2e5a789da92cb25944a489ad0cce1d043b2816f0ec637e24b2c54312462ff44b2888915ae160434e869f00762c2c41086cb0ef22b6a94dc89f135a248c8305299868a1f6a941d283113d3f4e8408fd3243217d45494fd3935a1eb47e98ab0a52f0cf477652959bba199a949d20d144e26fc18a8a5714a6289c4df820125232e9c6454e29902216e4714528f85960dcc1878f30a18316e49434c8b85960c5464541838296060a7dfc3251f7d366615b822d045e067c8608d9907fd4a36185830f13754a0e4d888371e5949fe513920d24fd0e9e1658f351a9d09c651d92831411013e02782f105e60e9c138528b84da009a08ec5f514c9013e027811d01054a262d39287868a1f7a583c7c1160e0bc2942c2c509f14a0e27c89ce9cdb289473689baa50328ec79489cf1b6a282293fc315040149f6349842b24ed49ee27487baa4f30104507519da33a297a932c7e724c919765048a5113da19744e752779cd615727efca0914a227b43d68d40923b24747ef5275812a31e2939c771156149c630285ab0ad949963f5926523d549be2158a50a4db09a413582f4a4cb1fac932526b974e353a4c3c07d067a16cc4c3526983b6258a3d7c80d0e521cac00e8343030216e4071868f2002055c3d74bd388560bc41778055034e2f4a933c19f001d499655e81a90e3a26ca931c6050b56040c2b652618016029a92fc26904da0fea604cc0915ad497604a925b86320c0a749c2c51d252136032884ca4b3289c4f88cc513752b9e28784c891530eac573427184da047c0134133879a0f3c13881331151495e23590b8a4ab1a7434f88211e72333c2be525386ce3b72928c14d02ae038a8cdc3332359380e8cd8e02a49f0ac41fa4c999442298c64c8a749613353c58490a895bf153c31d8ade931f2654572899d12ce265c18d81e50596263a4c5c3271315493636482fb110d3f667ec8aae9933150c64c51c5a38a45fc3a98fd8a08341044f0524b82fe1a32416c02110594926050800e871f0d941c782df058a288a582c7790f322c1456d484d80ba2132678c317076633c2916c289034607e28aad22d03f144d68a3923f22aa46220f7c1ef2269134e18884d2824b048c09282f0a48f2af4922c7ed1365490e18e89cea483259c4d1523f8b623ffa8f2ca6514ee1eb48f251539602454c40f41a98fce2af40d487eb13652d4e3588b53106139660ad8e58a47b0b144434673855e1e1c339523b873a1ffa91cd0df07760fea600d17100c630044cb52378666072c112523588b6375a32bc5ff0cad48c615b833310262c5c1fb4c818ac615740328c80a453212c76c51ed83823daa8e1c81316f1) (ReplayFast.packedGroup 6 0x28ec32a85770fd21fbc6e48abd1bce152c9c2c5e5196539f602a8dc9017239f47d2538394124c644e788c511c6370a7c2c37b054a3e141e64c6d97f231b436d53818f5a18ec53b4ec5826e3b12937ca6524de2a7a9bed28d05fd22a616588a885f71d9417d520d9b5e1f5a17dc6e9159226545fc8ae5133a259c4cb831705f53dde3ac875b108533c64ea833113750bee3b189a9203e150c4218cf11eee1efc22f82fa9cd30a940f08e6907a133c62a190d30d3a1a7c9bf802b19e1467e34a89a6a0c71c6464d4ebd91d61602738c7090da9380e20e85629b2748346c94cdd99ba467a426cb57177221342ae45fd8eca17f47fa4307859635fc556854f1d7a207c0f583b501320c1a6ffc1a303ed364e52b8a2713ea3afc4df4b0d961a1f2a64cd06d146b067c0fc4a299b2639c42a18c991c062a8c60e8a35151a2aac34d82cb1bfe4e0493b937d1451380e64c8e030e9a2a845639063132d326664c8aa69bff2aac50183111bfd4e0616587cb21a6265c4ca86a10d4626a45728bf90fee1d0431d83750eb24dfa6ffc5f50a862dac6ff82c31cea01943ac875b21a6381e42186a11c0d4dfe421883f104a3af404c8f14a6fb10745624e038f2e264a60eca97157e380c60e537b8be620fa9bcc26504953ff60e7833905dd3af6425881f01323f22559c7010e06275a54cc42710811be637c8ab31ffa2a6237cc6f91d7a27a254dc6f71566293654c86fb14951bde54d86f714992b8652b8ae1150d495e005925695371bd454d50638a86418450a9063151532665578ab50d363264563537785961aa29bac6b7039a009a17dccab05f61b2231dc63b1ec94b4e3a792d2a28741dc8a1537386d2208a9b8c70b0a1d4dbe90d87caa68b4d1452386fb15294a0e9418a0e993332644ca536d8d2a307a701ce03143941f683e8a5ea6d7483c53953358e364cd29b4d1d30d694d269a48a470e022a8a7a1ca5314be28f47a18a5aa6cf1b8c114822f03b20c243638b45254d03561fd80d507ed4d967e583faa6c743643e45361856609ba9afc71303513ff637e89e6940b3ff45608a0497330c445cc535d80aa4afa6e0c33f1b813f1e0b683151f8d4d6e0b18ddca6b3106464144db89b6135432f535788da106a9aac01909550f9e1f383ed20014d4e26d848aa6a309043a4521da43a0d729a7c7c106b54d3672187b4a69707645e653498dd21bbc5254db1856236c29a3c2b3039608ba9a2c6e30dde29129a1cb1726094d060e386b6a1db43b43e54a9b8e02291237bc6f715354cfe15883f5042e09ba718c5211c614cf615987b4a6771bec37e89d6a67307cc8a2533788da129a99ac1f30db14c1e1bd930690b316cc6e3418780aa2162093c1870246049c2b752698d260b0c85481b524d14b9e01b8f1b25cd4cce0388570959716cc19e8acb02061f7a998c5af17414a469488f2ca65742044d689b1117220dc995907aa65f3d9c3e083ca84032c0c5d38200a65b0b2c7b3532b86f60b7259cc72316714ca67b3845b0f7a31c24d2c6ed13493d9e22d81e5063202547b390a89fd31e3c7f4532788f6143a992c6b70d6a074c0128448a647200c3ec5321867a25d2972d2e50fb53126624803697c32f84660531f8f5a3efa98ec5110a2a1b5298dc28705061b5a146c289051a1b5a98cca77141236e44e74c6194ca318453b53178da61ed2720ca3b1c8227b2588c50f178e2c4436b53159ac2009a7dfca6514a228244f689cf1f7e2a7a989c6db0daa0a443c84fdf8d2a3f7a287c6db1e361b52286c50f0a1a1b52289c6d70a261b6a7f1c72f068a3f8a988c80d0e564302770cee1139924765548ab7147628244f6837b054a079448e530f8fda264a6ccc80d0e563664860801aa61b0a0c3d942ab855648e295dc34325754c2e00d822e96fb2ac45be8a08a613009457a504b8586412a770cee113954c1e161830b1dc94c160e882f49b8f0d146e35303855e1eca980c06305c54bfe1878cc49ae70d044078d72a5fb07e411652fb8e564a2297cc7bb0f620a1c15c4d7b801e029c6bd52098fee48247ec427184e2282297bc5470ac64bd600f88f5086114f625784ad09ce14f2979c33d17fd4bc650a8a57145a270c4fd836718a9223644681baa5df289c18a89bea5db1c9419d92c2a5d7288c5328a9314120b1432e40878256021a138c2c304e11af60e686bc8c2736bc30952e9882a1ad2973c28704593b9677287f69cd739ac62f52e5868616f2776c3431dd946160e79184a5c70b3c4124bfb8a862fea970c06f013e014a96fc5430bea32ca96ec1d10d6d4b6e19e92d987223fec17881d100f2009a96bc6bb02061ada31cc7c50fde18e27c6c6eb1f1920f641e8abca5ab0ec414e83d0a5a714947eb87a0955b117c55649a588b62692477c81f11de4a92968ca490de62792967c5f7259b05a43304ee99dd2208a730cfa91cfa3982943c5bb0e5e4a1a965c451094d213642682dca5930ffc14283f89f171a4c7c552c78e4a2d5249ec5b512794b163928b4ea0c32d5c83052c3839e3034960c22f04560a0c0fc52bf82da0c546458c7d1f8d092612487489f170b2c7c552bd993a32ec6454cb996ae26a44898cb9160d3ace498841d1d654aee0c085b9200136661a08d991f794ae651d8c55139d4ade1a187da9c17382c49652b5868616ec7b74c6198c2273a959cc9d139d)) (q (ReplayFast.packedGroup 6 0x6a439686df00a20cfc00b8db300aa01e4063843523f206340e081ef006e35b48be849d102a2a941fc87c70712469483f8c15132a1ef42a28547135a2a0c53f9153108912763238f6a813f014404f807d0ae248fc275919a813f0334227872f03521cb439386df00a2022419f8017013e40040af8181018230c424bcaa5092e294c5308a5512563e9224bcaa5092e2a045398a8f0c6632c47d244978f8e26545fc93a5151a43743e3899f129a26545fc899716ae23547d2845115062db47d18d750ccd027e227872f0e4e1cb436f80cd00a2022419f80170066027c0ab81751b6601e406380251572114424b849d08fe106461f8cdf0c3e35b48be88d52265337e932862507361fe41fc4c3f82ae13b40634ab982ae031c02a8ab923f210d48ae84a89573055c06381590e5e1c9c39686df011200346ed8f6b157212a428b907709d23a045528c3f0f8e265c4ca8b5717f2313c5298fa514a9313e533939f0abd30fe5308a8114e63e9466f8c9e9573376c0068089189e30fc74091ed06ca2ae2533c5450a86299a7b5c531095230fc3444ddb838221561cd8f6a889f0334028833f002e113c01980a302ea31ec81c8855001a41c242ac44f00a20cfc0ba8db3002e033405192c102ae0bb442a903918f62e848dd8c198fd2305e3f2939a889f0334028833f002e113c9cb93a3182e00dc23780ab001230c40fc822d056e46ea60bc051272e033419f8017055a41b411681c1272a02846b3444f819a014419f801700fa01bc03c80c1182e47e422784ad08d602aa60bc00d0382303460b8037015611bc837444fa3f210d458b802705624e72066c051067e005c38d93a7019a00dc2389397095e01bc2858bc90155033638d833f002e4564028809f02ae05d40078db308da01e425784ad09ce031e58b924f004d014619f801718321c6c8ac80510066401c9d08b1680a3005c19f8c190e364e9c06380cd0b4a16c42db85bb006e11c40288b17089e3aec17b444f962e1c6c9d3803708e21284055800b1862113c1ff84ab0a5a2052028cc190e36005c0288ddaa74f07cc156822ca743027c9c7800ea00f031c60c871b067e005c8ac80cd05ee4e6401b809f02ae003c1fa846d1d77085436d4ddb88e214ac2554051818e3064250871b067e005c8ac80cd0b4a16c42db85bb086a13ac007939300a230c41788c4f0e360d941c48ebb045a07cc1e183fd102a44946ed4ebb81120adc1568ab9006e4c742ee44a18942110c5ad4ab9a742401c54e8ab51d762ae2803d007135a2ff49d2875d151b29fc5468fa514e14e9653d8a871f4a29aa9d0c997132a26a45fc900714ea2a447d28a82a00f2db43fb4c19802e0cfc06393a30b6216dc2dd8c1927420bdc1b2839b200d4e8e3938c7aa00f2afc6b68aa522fa1f1c4cb89a9200e2af29d0c33f018e30640e78c3123753066066833f002e0adc396909f20da067c9ce8c19162d408619f8c309833073c2d285b1018e16dc2dd833f002e30c48dd872d0a6630640e081cf095610746189021056e1ed4116829103f1408655f91331ada2a948be899320421fac9cfcb6d0bc22a0a9ced2fd273300d401882ad045a2f1c1fa5397867e005c6d984af095a05ec2738f9f962e45240134c19867e005c7cf80a108de11ac051800f183200da7cfc33f002e3e7c116906d033e4e560fc803500624e527cfc45101124e641f98f9f272d4e6e5588a9f157630763a58c1ca733022464d9397856e0cfc6188b4f157e45f489988d51ada46241f49038a72b11fc00580aa8f1b1e344c95393813e05d46c3538f88da457a219c299075a10ca82bc3290592415a9c5c50b0a2a1a3a42cc03f022a2bb2416c82d0b5e11144c8482d80fe00845288859139e4e3c51d882d062a4e2c17a9185039227b4008856f0bbe356485590cd02422a4c0b68991087e1acc00787d900a6206404480bd10d221b44a486610cce18c46f385170b16029422890bf1552449488c9391a6361ed29c5c82d00fe0084786482da72221644e78557186e02549c78a3b062a16ac549816d14a21714416833b13da004405e886915ca322c6e4482d8fce20b408185ab1526155c61b938f10b2273c3ed938b10314e462d58a930aae30dc2cc938f147621644e7807f00462a146f3854b270a32cc55e85df07461ffc3ea82f0a71f0cdc6ec538b94a21c748268a3b02da2d3c4f6832b0022025405e886915ca2fe46458fa51b91216642c801d219301fc19e85b321920392143d38d0d6a00d4143938b0f614e3635a8dbd0f764e2e24f8e4299f7195453b8de719f53d1e2a28a84802724945ab8905128e124c009866696c306d44ad8b6100ba01947a352958b1a028c01b526b95fa3dec31c4afd86824a543f78f2914760cec5048a65068a273c511836715fa49ac53b52958676282453282c3068a273c1a08a3b06122a142a2938b15264c8c55e837b18aa22d494a8886a71729942a284f90fb149ae50482c31476273c53287ef14460d9c62a88b515ca32240448bb524d54a565aa834506820c243ec87bd14120b0c53289cf00c628ec27c8a9310062af41bd85eb1dc913e650482c31476273c532865502da13e42f08f33157a41cc5af892916ae200431b88bf106e251c55b8e5b25aa31bc94a53898e5e2d3a067ca6514ee30dc7f887df1702033a9c2c6550aee2a146f39384a70f) (q (ReplayFast.packedGroup 6 0x33604f85a50b6216ec06681ef05621c9c19f8c3107360cfc06b80d9055a0fd41dd8c1681b3035c1cd833f01b20bbc10f83f5077a305a06cc0d707360cfc06c821f1f9a0fd2158c0cd03de106404f85a50b6216ec1f382b1004e40840378ddb001e10d45628c1887cf033419f8c3120da070419f8017045a03341cd809f01ae4e640fc43df873616dc24f849b20ee0bc420d822380de003a0f7c39b0832027c2d885b70e5a1f9c6438fe709d2189a066c09f0b7616942d885b700a20cfc00b80cd00aa4e8c6c3815f04460f7c15b81ef213d0f7e55e8017067e4e8c8dc42238dbe1cb40d48aa522fa1f1c4cf894d0446298c53a8a830bc23042111cb6d1bce19820f7c2f1019a01540f7821500a20cfc6c3801727460fb408d82910f6646ea0f7c051067e361c17b83e920d903365cd8051002e0cfc066815f01b601bc04f85b10b7616942db81ef08a20f7c20c833f056e1cb484f80c720da003493341ef819a027c2d285b10b6e16ec19f81ef03b2088c15b909e84472afc6b6917d22662a942a187c7132e26545ab8bf90abe196476940cd813e16942d885b70b760cfc00b80cd08a24e8c1ef82b7213e07640f7c1ef14e629b41118a6a83df2aec0f78a5914b6088e3718c95168a2f320f7c54303de150c1118a9f192a2aa2111c99716ae157c54f86e3044507be3e38997133a2d5c4b3855f153e2f3411140cd88320f9c0668035013e16942d885b70b760cfc00b93a303dd1066028833f00f205ec6c343e7867e005c9d18031013e16942d885b70b7607be0f7811b056e0f7e55f8d6d22fa44cc55287c70a86265c5ab855f051f17d455e411b867e005c64c822c819b027c2d285b10b6e16ec19f8017019a01bc01b93a31f3e0ab408d81ef8e5a06a40f7411b806e08b478d82891ac607bc8a187ef22fa44cc3a48a28819b027c2dd811b019a06a401b8051002e0cfc06d82ad27320bb483640cd813e16942d885b70b760334393872d03dd033600b833f019a027c2d285b10b6e16ec0638c7b03dd031e19f8017268e031c013411b802e0cfc066809f0b4a16c42db85bb01ae4e8c7cf811b03de1cb406341ef954a2afc0f787c7132e0a3c5ab8c4f1bdd046e2db85a50ca216c42dd80170352031c8a1800f086a3fbc27484aa818f005c29984ab086a003a04fc051067e005c0708c3507be370402a807d00de057c0ba809f018e0f9c06684690236113c20c863903521132227c3e700a237040ba8017067e1c6c9d3803688331064226cf2f095a14f42739347004d1066393872d0e5e113208dc051002e0cfc070806f018e37040ba83e7019a11a404f815f00fa01541ef8c35001e11b420c849702361cbc227411b80a2370400b833f01c201bc61a83df00fa027c06383e702ea0334234800f08da106424b811b006e0ab42288f2f258208b463d81cb05da2f1c78d8289004e0d8c2998749152e379c8998d6d0a86483c51144978c7206a47f790791e5d11a66b3859087cf031c02890ff092e031c00b833f00a20384037807d1b820f7c1f38639035211a415880270a5612fc25884eb1fdd11a624b8051002e0cfc070807d0c7206a403783df045a41b40cf800f039611a48af8026892f0f7c00b871b08e212bc295802707e7072c158906c87cf00d40288dc102ea0cfc00b84970e5e1f841f383f321ca4bf224bc09f00a237040af8017067e0384037807d00aa30d42278497169e113224bc33f002e0adc296822d20da12bc0cf8469001d11365528abf03de113424b444f8dbe1c9c3968497154a07bc226c7c7132e26541478b5717f2313c5298a550af63eca0f7ca61150229cc5478c4f0c662482063c09f00a2005c19f80e100fa01540638de10a22142436f87270e5a1c6c39781a9095210740f7428f932e267c5ab894d189e19845b68a6283df45f46b691a50a8a2a0c53d875d14fd031e0288dc102ea005c19f80e100de30d432880cd1ace005c0288dc102ea30d406340cd838207bc01b40c78b1e194204fc017067e0144070806f00fa0f7c6ed800f073637040ba809f08d200dc15687e7018e427c1478c24818f014400b833f01c201bc03e83df1bb6003c6e0817508d200dc156846b08da031c5e383bb1a3e3f8c60b40c780a2370400b833f01c201bc03e83df1bb6003c0ba8469006e0ab4235846d08a20e6c61a87e901aa20146f380c7039e1f9454b8ab1153e41f460e8a6726d6287a063c017067e0144070806f00fa0f7c42a409f802e0cfc02880e100de01f41ef8ddb001e0e6c61a809f004e072c91b82b120da1c6c8aa409f886a12b4254872d20ee106a028c051013e44d405080a307be031c6ed800f08d642e402880cd089e1cbc0d4809f226a0f7c06380a11bb6003c235839b0146005c22680370c9e0ab440591a8889b00d428481f9095248dc21a8026818f031c226809f0146028402883df067e005c42282ad051e089491b81c1004e003c21a84c3140d21163f683c2889b113c39391aa87bf0cfc03c817b1b65031e04f80a30142014419f8017089a0f7c23584a922ba014419f80c71b6605ec7cf40c7867e01e406080c687bf003c0e081ef006e11bc254852b07bd113604f80a30142033419f8017089a03040bd8845006e3e7c21a800f038207ba422c0352196003421a81f9093b48dc013444d813e44d42278727089a107439780cd0146) (ReplayFast.packedGroup 6 0xb9c17581d524da1ecc3dd87830cee1ffc8c3447b8e2220343ec85b516e211ec53390510e22203464d8b710fb216d4620847b88f6442c3694a678e22203464d8b45188114162828a6714a52d1638884cf009e1c4440687d90b562cd494f8c9b0fb60024041918695cf3e442b08a43949e10ac54e408381060bd41d083a30a6a4be2041c2e9010604ac3ff404f809e28e60e48d8e8da71e243d8404f8e22013c36992e91c411b4e5a2804e8a0b299c6b44155887211b45ad8154831728e42f58a26814b49d46f2404f8e224b1402780a50fb205540c585af0b6a14120c5d10b08f6062c0fb85128a0b1c4496280a502aa1f64601804f1b0a16f20c5d31b187905565218e70814b2034400804f0e22003c96292dd166a0294019803102aa008c07a818b25c2055c0ac81f70dae1b6c3c18ae708f6092c35a8393092a1fc44a98c470612177c2824155814a00c4019804f0e224b1496e80270d6a110c82e40a5809e1c4496292dd166a16143698155004e1ad422180a523a51e2e01a82b88da71b5c28991228b0b39c43c4937082ab1c4400780730046200402792c50da6055419e81f7015200d4146805301f603f426387490fe1055603992c50e224b7459a82f1023e014c0aa92970151055623d80a5806a4422027c7111826013c052850f006e3c6c239931b02a9141655e8a3b1aa62a4c4e78f290a090e4e1c9836282ab1ed43d9880d1c850296962803103ed013e388800f166a1b5c36d878b08e644640528155175a013a0c5c0f523c505563248f72809f1c4435a847318264bcc96292dd166a390c97c8801009e05544a9404f814a16643ea85850892008c0c5815d01fe013a5d6c0a525e64b141df83c102b6054c3f4858d00a6167c549805506a2294455e8a3b1b9229944f689cf002205b44cd8f9116db419c05f4b458e221ad43c58b4f082a416a56ec1d918e61b6a562c7d9101a2a4a0aacd8f18260724175800f02aa143c01b84730f164c6c9a64155814a05542c64aa58dae1ed498d81f6951f1cac5aa4a8d94d62f6c01990b28a370b0c547408183ca11643bb86ca809b1664026856f0ae213ac225800b082a378c05381590b1501362cc851b0c623c74589804d2272020420a80230895146e35e8abd154a22f44a686bd0b321f7c1848341151a28ec5498a9f14a2273c504837b02da370c72686650cc20ecc1d8851b0bf648a2552c6bd0b321f7c184834100aa26aa546c05511c622e44d5ca3b1412329c55e46bd8d7a26aa50fc58f0b16056450f46bd951a1af4223843f154a34ec35b81cd0386009c55cc075001d2a966d78d588d7b2a347f886bd1ab12a3e1b38e6318d126ae4d58a8088d31fa455b8a3b152628245118f2919122e9c2344a298b3228a2546c9ab0e4a2a063f2829e94db48040134a6b8b3229aa514c959145229ae77f8b129453166450f803302b22f6c78e4a1fa166029c2b7800b0c42112a4d5c72b10022e0a4acc571227201340058b1323aa163a3fec5b326651e9654f87a51b762aea3d2c48124de299454f892311aa1e9454987fd036a06bc0db89ed0e56248453287ad0a8a2c04542926b0b4e273c0318d1b0bee4dea3fec923153e2994240926f11aa1e9454987fd1172256458e86df18761b944f68aa912421f043d68545150a1fbc9358a230b4e273c662930106120dcc495cc7f157924862b0855d00c617d44e7929915791ff63de86950aba2ac42fa88448f4b2354240926f14ca2a7c16a89590ffa1e9451d8aa91b321c444f68e29036a30ec73c8fbe91ab2a7c55b8747225521563ae88458fca2af23fec78d090249bc5328a9f078a22e44ac87fd262227b418f81b518763c8c58e47fd9172248c4e78bdf25711e96532892312b21afc34986e50c722c7454281b50a8a27b498889ab139d1e361bd8367157a19663f48a228ca33ed4542450d8fe6195451d88190e3a14342bdc5df0a5715bc2b6807100f6111c21f800f2682009a286c37b18ae43ac4d644c99552079481a44bf91fe2fe47da44ad8b564c8a255c1d1004d126e006819f1c4d125e35a87d10ffd11a651d83671d7e390494389ce889f22e48258a64889b155c2d98f2b186d106622a845915b90fce4078bac87db179c96643e796da2a0c54885e114c50f7e18882c30df63fb2158cf4b1921099678f82c70ed607be351891281b736e463e8fc681b31c643ed40d79e7a01f43fe83a3088215d2066c50d0991031e53287ad0ac1027e2368439095501be00b833f274e014415b916320da00dc0ba806f0042099413681cd267e0ffc92881570b62036c04290ad013e1b4c24d933c813f12ac3d28d4880df005c02882b7067e458c83681f100de009c0eb809f24ce10e4711409f867e01b49c9406f804a14cc0eb8443262e12aa028c33f002e014420c80cd0e364e9c8ac80d7004e027c15b916320da036401b817501b601bc063846d24cd036629987890f69027e04f85b101b2035c02880cd002e0cfc38d93a70b6e07bc0379393006e12846c3847122860ac411683df07123a1c1f3874913250f9e00b80cd0e360cfc9d381ef00de4e4c01b84a101b21e321efc33f253a07ba158c3e905e107be066833f002e1c6c8ac800f0832035c0138017019a1c6c9c740d98832035c01380cd067e005c38d9159013e07bc1ef902100de003c23684350955035e066871b07e5)))) (q (q (ReplayFast.packedGroup 6 0x30a474480a3224925ce27582f512c215ac31348f594ee1dae4e78a3b257a288a39ec05500fa157c53242b1901e16cc1a1895f256a40b43f18fbd14ee294455486df0e3a27b422d9269153d09964d48b570a8a3e542ae8261022a137441f882b003e217c47a89730e7a1dac03382d704ca0ac4489476b800600fc80b473d96ae15142ae84dd122210ac20f876b04ca019c01f803d12261cf487b426596ae157426e8af904ca207a5d6c003007a43dc77984fb89f612f25accd3b0ae2111c31544bf897e2692361c2a50dd61494008816d0cce25244a5889d1206341c65a84910d863e32562c5b321922b2c8a38fff09d618aa508ce2108ee38743858ce3033e085c99249af81062a4c3f9847b067a0cec0418711166a273c4d7857704020d449c3420194460b2c10049af935e2b1431887f308f60cec184811d009e1c4459a8a6714762a7c4f68a7702da349c5898a510112004405e8a1110d52b1608e804f0e222cd44d78a3b153e05b43308947142326a444f875314461fb455849af88f60cf44e7447b823a020c0278711166a254c63f8a1108f62b145498b591bce2af497985a30036299451d8a85139e288c2a2816d135e227a5acc04f18fe35425a2c23706b12b5e1b59372958b31fc027924688f7013c63f8a110e2204740418b3508f62b1452b8a2714c6294c97989bf02da19844a389a9113e36043f68a0e958b020c5498711166a013c08e895318fe284423d8abd147629dc97985a3139e49bc0b686611292251c49189a90aba227c2a28dc8954b40c43fb447b98fe11ec55e4a158e76173a23dca15264215dc0278c7f14221c4408e8083166a491c23d4a2da0b224b250acc7f14221c440418b35157a2a4c51d89cf25be2992508c083152640b438889530b3231fc0418b351422379c55e85c514ee28ec4c1c9cf144a260a508c9530b3240b43888c7f023a2cd453b8abd1476273c0b686611292251c43689a91f8e40cc3fb49cd950a152c9c2492b945a270c6458a1484033ca45498a3b157a29dc4e78a2313360802219cdd115790476041804f0e2210cc19d8b5518fe04742cc892b22fe0f9c3f587531fb124ae219833b12550476219833b18fe2af4388843316aa28442d9804f010645fc19d8c7f07ce1fbc91382cb166a04744e687eb1fb2467c8e2411d88661c445aa8a110b660472508c08308660cec63f8a9314222af42f28a258fde2a12508c08308662a4c388833b18fe2cd451d8abd14ee273c4c1d291144510ce2ef843314222af44c18a250bca2a142ef84331422013c6a84a258e222b124c1c711166a020c2198983144a2a4c2d785b30aae28ec4f68c37139e2944226899b02da004405e886915ca322c73e82f4944b10cc2cc85af0e22020c2ef8a11009e28940068c4103aa11d40128539154a1e0c8c34a2fa3ee28ea512ce27204e067c1348d5d1881260e21985af0b32013c3888a250faa28bc176826d1306409c545c00d1c4d28be3888b350106177c2198a11144a1f541798055157a2a4c2f285b30aae2a143f78a3b186e273c95f8a22944b10cc2d780830e222cd43ed82e9144a28ba51fc41518812896512802524da3232517c4330bbe15ca512d2f909ce323498d82b894231c4459a8c7f1002282c1d082e907464be42738572941720043ff44338866299c3f386ff94ca1b4e2f08a848867020c0278a8714ae277c38887970da6299c2bb92f30fce3e4c3f487e5138629e42d18a3f142a2a2c2a285e90bda2b8400886ff05961a544458757120e007c48d8f9884bb1b4c5338f930b4631fc184804f0fd21f9c38892f30aee020c59a843304ba277c4e18a57150e29e451f8a1515c2151400886ff0596284493b89250d2a24145459005091d10ce4dd8a2f13aa289c5158a0b144a1514165842b15ae49dc2678695146509764e78a65150a151479489ed144630ec528926f00221574492892916ae20cc4828873106e251c6f98167086609748b78e3094cf1c4436992f30032020c0278b35168a299c1f38abd147629944e78a8502da15144d7889f15e7491c51149af94ca26b44d78923129a1574333926f0a2e332256bc45108e6289400886ff08562d62533cb450e222cd436992f30fde299c55e8ad71445299e3888b350fde2d14041804f0da64bcc9138abd0bea299c51388e106da26a43f5920894cf17d493f89be9423295c570855c8da7020c5498a770da61fbc0418de70fd228442828711009e2af453289cf264249bc7d19187123e2bcc2674a118da61fbc3f4808307ce1c4459a85051bce2d1451d8cb314ed1b4e0418711166a1eb4369932114ce1f9c6f389cf142229a451692bd142928464e78de7175a28445078a0b142617846594bad9476379c95e8a7694cf1c4459a804f01061eb43699321168a299c4e74b4581062a4a533d283153e2af451d8a230bea3cb416586a911c12736534854314ad1b4e041804f0e222cd44e6833d18fe2a4c55e86d314c92736041804f0e222cd42de8f93158a273422884cf230d273694189cd0da717d423dd26f1476288c8c18bcf113d020e3888b35101a4a7c64d87d90fb616ac23d800b0da6020c388880d193611ec0068b450f06299a5a2c04f230d299e36b81f714874c6c3d949cd949e27344f58a6314ea2a74521801118e21bfc76d848e8da711ec388880d193600343ed87d9009e) (ReplayFast.packedGroup 6 0x2cea57bc7e7150a18cc2f085770aae20143918eed16fe2bdc5044c2585963cd46f2412d80f604b42b749758b660cf403e80e0920711e498e8f1c906329943f0c5b30fc1143653285b30a1a1f861a187de8a1b16cc4168a090fb2186c2868a92819f177c0678dd08da73e3c51d453d8bc2135a234c5570a521eb43f4865508d114a650487970caa14a452880db0e2e4c842d184730032309436a4529941214a4979870b0e8d14a62928a3b139e34644a48923113a240c2948a9f1a8a135a294ca09147611fc8a789ec88ff0a94382852888d311fc47a43c98c7206263698cfa81b71cbc06d8a650b5e1f7c1e48a0901b6299439785af0fb2201451d830b10021af453b8fb9068a273c04a846881b71cbc1e48a091f722a4c2ab8189068a0d0457e89cf1476168c0318a7701b602547948e610fde379a0c4c7e70aae331c3d6872f079228247dc8a93150a379c2f08189147620143f08af687931cbc19d87db07924cc453243c990060cec66383c908ff1f9c6f343c98676331c53b88031526150c2ab88050fd2288c4ba8639150a178447a85570676331c5548a770a861cbc00b85bb25da2a7c165869323ca34dc20e8f268313155c1e289750c722a146638a770e5e28247dc8a930bc23d2c3f0880105860c2c0c480890afe24b449a8bfd119625241808661079220c20c4c5bb002e1cbc8d18d8300160624019847f0a793d2e5428a930bc2155c7a5497592ea331c3f488f49ecb1f5457e4ae79292251c49189a915ce40cc7ca484d998e006a3afca3b150a273c2a2832109f1004e3af801290630c2c5ab855f17720b0c4268831153e069c39286b69ec7270c4db89cb138226f42a28cc1129a1f947354f4b950a15148394e6b938e3d2c4e44a33946228cc34d8e6a9e9b2a8c5558f4b85863de2570ca03136e27ec4f88d1913e525f657082c318be4aac4dd89c1137a272c4e389c90c6e1bac4c4897d25a53d265498a3b1a322ada570c55f0aba018c57092b1138539ae1618e6a9e7b16ac75d856f1d422ae26a7c2c325fd06165548a3b13da353c5114125824a0612797c5451f22157480d806100b23e5a796c8132495392e3f590a70e9132ce34e8e4a857b0af401892e6837f06fc65992049e5711b421b84a6852b00dc0fa90e10f1e0a5278fc6491f393c060fa8dc50dad3bfe23b8ef38b16191c76d4243804a090c1c883629db7163c60c858a9d7742ac88a4e81806e39f6324858d02961a225cbc6b70d6a07445cb4e7980fe186c2b74ddf8e1a143e98e850e94f7377c53d421f843e3aea739c3bd006d1bde37b87c69cc7087c1ff47918dae144c3c84e418b26163423985c29bbf1bd453f4dd9900a2dfa526c87f02e51bde37b8a4c94db0ccc6ec8b1714d9234673187e511a2205c38a82b71a8623443c18abb0f6a39040ec86d508a2141c29c806f1d12273c53b831d012a1f2c65589950f823d8a6a1c783004a1ed42708d4291a31c543c18abb1cc6377c46885350f69234655d8e63102628ec18b8715100e204c3f58f0303b21e0c36a8abd1476429c3f6874914463ca411882cb06da029446883589bbf204c6ef4d438fda350c3a44ddf8f061c546ef86d69ce317ac5c74e638f061c5436b8abb1cc60adc6efca3b062e0a5c0ec8ba794761f943f68abd1446377c5d380a49cc71c543c187b29c831c547814e318f06382e38a8d6e9bdf437c1de83fa9a873a1c7814a358e5616cc00d8a350459313e407895f155215dc40789cf1a86299461b8b83189e3ef45dd87dd0e3a29444f68a0912b20c2454f801103ca10740da8bca9a870b2c5548a93101e155c31c8a850a8a17846f78a091a864134528927d153d37be2f0854505960c3c7358f610d36383455e4de38aae1fcc549828f2306248c7804ddb8e224ada57bc7ad14ee318457b92b29b7729946dcc5eb1509098e13182ba9b0f15b42b7844100fe009a60ecc13183a162a6c2c47d17b6002c89c4d81833e07da6bac07d107716b441d4d6da19a48fa58acfff228e13ac58a4d698df61f1a6b3c33507360fe25cfc33f173d358e3938acc96931c144198905196a2d242474d518e46250c2228b391fe612c433e8ec89a931e6c1e94d318b3e4c8a68dc7e90fca4cc468d8d1f866e2d8a68dc6bf19c7479c55b4ad38b3211cc38b8d2710cb378429e4529a0a62b4c6f9438785c20b7408a8261070d136e26d855c85fb004429441ff8636265457281e51bca0ed41db82cb17f22cbc432898e802b265457281e5063626744b386f10d8e1efc18182ff02821a7436581ff17f220cc17e809501323ce440f80150b05337e2a5863f1ec932ee5ab8e728d5315143544cb384c608a2653c76f0e91326e2f0854516bd302e8b88063181532662a582c30622239a64ac80b0ffd324615b872d1ac92ece15b88131765321e69886ca87974cbc3de83ca98ff382c6384b738e562dca63ec711099d31ee0f2830d058602549948cbb2069313e2d783f2988f01ec0be80dc8a9b1534350891294cf299c620c33b08f530fe1a28f490fbe1cac40c4c3d8ae213ac69d4a35946a08ba5d5c59d175530d627384eb0d19309629e850b095d0a3e1478a64983b11dc2c680a181460284624800e983316240ac850e982f01842af411d823a0972562d11107e903962cc833d219201f456280e101ca20147a64c159c42304685786da97bf)) (q (ReplayFast.packedGroup 6 0xa1c54284f91525087625b84b48107087c3d780830e560874394801d172221f210fc92110fa087c4fb87e701061ca4388872b043a46444008a59147a29544ec8a530d26116c854896312d223ac7da8a570fd21f9454a90810ac920064008e149243020c3888aa890fb020c3888aa901061ca452887e901061c4410e87e50e5621f454b89ed14ee288c99689ce90fb020c388821d0f5e1fa4394872b0dbe16645148a1e8f5f299410fc9f701061ca4395821d0aae24847df887d043e020c394872b003a20048c8818106864aec2dc87af073a05647a5487d81061c4410f87e91446313c041872b0fd21b7c3f287110aae1ca443e492181061c4410f89f7043a20043f483370fca0e6c54b87ff05e2177c02a855f123e3bac443461d8c3a2d9a47ac3ab1849087e041872914a21fa4794821f11ea10ac04187110e56200451d89ed1552288c4e7899b1241087e10f88f50fd227dc3f380830e2220046668a951bce29dc5548f8b14452a5640085b9180923d63f489f701061c44395821d152a285c82082cb11ea230a4fbc7e713ee0a1a749ca7d0a8a296a66dca410a8a28f25ddc9bf0a8a27025aec0250042189c8e549f781061ca4395801d043a27dc5ae8b919722261c10f4b919002333410f4b5d81061ca4388821d0dbe1cac3f489f70fce2e4453b8599143f282c22881852482231a505c58b0b1e287c0ac90b30ae127de3f380830e521c4439588011c2a2d745c88a2913ee0cdc5dd839b05e2159c5054a299002385404187290e2208742cc8d2b14512e463e087bd0a9629044ee89c11ece29f25aec8011c2a1f9c04187290e22087416a8a2913ab29dc2a58a8491eb1f942b2ca971225087e10e8a9f01061c44554821f01061cac38887e90309087e50480830dbe1cac3948a510aca231c4b388331186255c34989d503ca42a40da830d043e083a2b2c0830e561b7c4f688c712ce20cc46189570d26079485481b522ea087e2428eb681071f9c40087d9010616642d58de70b6608743f287e909ae2a7c53b8ab11446273c2a5936c810720043ec87db0fd2087404185b9067a169c2dd929924f21f9426b8a930bc21592041c8010fb60c243f287e90fce087447a80831a960cdc532811d150a2d7410f8a1696bb04747948a511446273c93789ed155224860088cda843f1514165821e810720043ec80830b3e23d43f487e7043a2d745c8908112412d7e4fc854513e924865048a23050e28ec1b38920810723d440087db06121fa43f3821d0a0a020c5048a772102273c532926f1f7e3cc45c8878d1475020e47a88010fb216f43ed80831a960cdc91548f590021f643ed87e90fce168c7e285051bce2d7c19b88f496bf20047e287db06121fa43f3821d16be135c5048a9f152642044e789ed1d2629925afcfc50fb2168c5c88b5e9e8f00cc01887949d2706d464d4b5d843a167c975405380a6003a490ca091526299493792b916ba2482746ce8d13f92d7e2828de711e91976549865d14c915964f68a9f14ca2ac461d8fde850f3d1c532421f952e1f0c4658184843b1c7440087d91f2e3e4c38e86b704d2069c35a841d10021f9c3f287e91d261f6c184821d03a60a1c006834307c642043ff85df0aca31142d1821f1bce14147cc8f9d24ee2d7c500869b13fd3e765078a532332307a7ccc9bf1392271c34d92769f2f3e4c38e86b704d21ad440085ab0c3e1ffc74987db043a0f8c0e992f9001a45ea7c9c71d10021eec35b8c4b034e1fa474987db0fb20c249c68b710b7219dc3ff836516ce3ca48408a0905ba22d47c7cae526313de6148930c850f4e3414386b69ee7168c38b84731d9e145476d4f718302204c1ff4f6b8e3e3582073c9a912221fdc2e8836501ce0d8a1f5c7b507d61ec21cec39d0c3d3d2e0c08fe522050e761ce90929e6b0604404833507360ffc15a8f278c3e374275ec1810b6e1a42608cc110da913b60b6831509d92606650898118d92856650894712222852432c66126b6197a367c7df0fb6167c40c449f90ca162a24ac33721d1087e38e8d8f1c462efc7e1849f092a4e343d886db043e09a436781d2850f0a1c13482b89d272fc482688010e3a1f6496e8e61271a0a1c15c4e61900e187c89092f880e701cc0074dd1873632526c1cc4b25f134766c0878688eb1ad43ed83471cce3054992847523a533ee0ec878698db1c147c74625867a16e45c0455b900a372a15dc3f907fe0a1415d453f8e324a22276c55b1a31092631284ed0a7e00d428582488c473af4445457b8b562c8a03ac8450d6e069c03a89ed1446155c31189cf106228ec18f857b15b1188e51183730d6e069c03a89ed0fb22b3452882c505aa0c9416e88bb10660104286c80d10222adc5fa8a3a80eb288c2ab86b50d6e111c21f81a7039a070c013800f00ea15bc2ef8623157a2b64286830f139d2bde3ef87dd0e522062035c0bd017e00ec03547878a264da436d46cf801a002493386cf0d6d1e163c28787006d125e3f38a850a8a201457b8a930fca34743f48ab114a2288c6e589330dbe1c743858ab71552116c7498a09066e0e6c7a782ef0d66074430f8496926727b42bb8a510fb62dfc714830914120b0c4e7801100c6025449980bb1ee221a40ec8c6c95ef1f9c54286550aee155c40287e515622bdc5288dcb13da331c554869b24263ed2663c70b25ca) (q (ReplayFast.packedGroup 6 0x3ec00740f581ea003a042c0ff001d01b6036800e80e301c400740398072003a005c00b0109041600581048013002408240a78012029a361c32b0d8527764ee85eb13b127de8088f9493eb11bc2d2859093e326243788cf482cb17840b249ef8a8a17a42138d00828f2a145328a3b0bd6051a4e5ca83152218cc53a49c38fda01d24e0c725159926ee02a8f9093731ef466149b79362015441b917702be0f4a4cdc61b1e79261e0e481a48fab1a243ea868c8a1b14344e7428587fe0a141fc44c5887213124bec28f152525d62fa8c5e8f4f3dec3d38b3a92df2aec7338ed7103103f607e800e92cb303403982f089e713cc365407580ea28224a8c70313d924be2b593052199150e2a18cff0f95248621c933691ef06042db868891c31bf484a487f9da6328c330865f1dc605bc279887f11ee1192142c285222122ee18d899d132a00544b38ae517f242fc854809b0f7a1efc2e58e910ffb368c427411982220464330414b9022257a055c07d067a007486480ab01ca261c2238f3b25160bca072c0e5199902ae4ba833d0b66335c0a587fd228e02aa43ec5b30fbd080e1618693061a1b9c101486d83ca0c343738c268d4b0c4c352447596764ac43858e830b66300c23a8e370f0d1a961bd82c319b11a0638b86a481cb0cf42d38fff01ca1a0466b486b801a11dc60a47af8d7a1eba1e5ca510c722b2c00d91af0c722b2c4e78557155228ec3f392ed13da47ac1e5871d186e1f7a426c72b0fbd20f6395880f1add20062cc8a8e8f5f16645c187df0f4f0d0440c4771a24a1b620ebc1d7004a32323afc5b3068a3dea352cf73179115968c68d73231a18e435287710aca3b3c887864d224915963f786390aca1a947949081231a1c643f3801b0f4e0a5c3af830916e22a7c55e91c5135a26c449188b9106e4bc483d8f81144e17d473647a780361dc43f785650c721a94840918d0e321f9c11682290612069c5b88abd238a26b499588b924b11dc63f786390aca1a947949081231a1c643f387708ebf1fbc31c85650d4a3ca4840918d0e321f9c3af822b0ee307645b88abd238a26b44d888c5106e4df483d475fa31a1fbc31c85650d4a1c643f38215214a1e9c3f1859f12c91a962b287ef0fce1a945328a091446273c55e926f251e29da352c7e70aca1a9235cc5b516491a9631c87190fde49ac2da89648acb18e43f38c41132511a62348a928ab70ffc1fb814d1f9513e623b86d4874b04a413682ed074913b64978664896b273c5c989ed1f7e0c9438584598d6e069c0a1440185362a646f942bd97263efa151c9cf147620f45e78c5e82872a4c5328a850286273a10fc03302f2192485e421d9006264a0b3c1670bda2bec4354217957a29944e78db9243226b44918c5f1411051e1bd8bd482870b0c64d40d98e4a4a240a381430fca03620a1c00d0016168c235858b0b1e05646bd40d98d7a299404186bd0e4a34c4944855b01b218e40a392c5042e100455881430f822eec2a28b5f19b629fc5158a7900c61494375816d064208742f985f7043e21bc45d894b1f5233143328089034e18c472486b8843f1dc437585450d36259c4b78d970ea22bc422c883f12162c040ca84ba843b05b42928d19178a25244a5886d1b2e121405f41438e4a4a2435e8d310ab6020c06c8639258a2ac410b814305460af410f89cb13821dc42f0821d1ec618d44be42bd93f2178480142a382861c946989289258a270c4fd821f80c639142b041438e4a34c494492c5125222fc0a189c31c6a353c4fd414396ae251c4948873124a341c39292890d7a34c42ad808301b218e49628ab1042e087c53f8a2b138229044fc87711f5205b429286eb1a323e34332874f1b2e17dc27e81431fad087e5ab894716ca03643929289258a020c2ad8d310bc22b84735855b010603643929289258a2d5c4a38d310bc22b845b28a331e9a346452842179462271c53e8aa314b62a247498a47042e178415141478d7a036431c855b0e4a4a2469887e9057a051c8408a8925e2295c53c88b50a8a221c34d8df6828f087c0a3800e85472f8c68c421f8e4a30820a3c7252512156c06c82bd05461fa410f86bd010618e4698803901b61f945588e35028d0a8e91d928d13e1051e8408147137627c464d8a2a828f42040a38a7f1396326c5014147a10213e44718147116a22f45b284b507563374151869b16be221a0a3d08109da33140a344f9924622e425a84ed075636d40a3c14713e50af6392928925da0cec426421f8e4a4a2435e855b25de34c471a8564843b1af431c86bd0ebd085e4e38a7d15121a944ff40d98fd2156c39292891a621af410e86db229e28ec35b82170fce087c06c421d8e4a34c454980830d7a1c94698928908e61adc0d381cf09f211e4684801b057a0c243d74147a10233144f783ab0a4a05b44fc85e1043a199c31b8091028e2542276c9b724b626e210ec525210205b46628b5f13de27e450085e10cce13b44a4894712a20da41b58923122220dc2ae83d125aa109c10e8fd70c6a173a3d7ca2325021592151cbb911c20d9c72f88bd16ca22d446688b91d7e467487883cf06b227045dd89c9053a0a8c0b582390bc2314c31a8e7a8acb289c4fa8a0f06ce364c5de8d3289f31af439286b7039e4a24698821701b23e843f3821f147512d65098a0f13723ccc4f7421fa476) (ReplayFast.packedGroup 6 0x2cf465a40cb95622474592876f09f22adc1a2833d01961f9c698874b153e388436b8479142207d40188e3883eb193c01b8b1303ea4922065c5a7067a1dbc48e8ed12376032c40c8b3a96e301c406e4b25956e2ac446e8a2b8e16449a48ecab711bb49cc554486ba48226723eac70b10d51e4e53285450aba249448289cf13da3a7455b47479e9229422b2c639229e1fac2b247338d4e1f146e786e30da3234455443818702097c791467587360a14177466f93523db2336c5990e161c8c4ac462f85e6074478682f08a7701a400092848a33114c2048f130162123a263c63d0c7e213a1dfc28d210e1ed2174c1d91c6a083a160cd59074235640e882f51ab207442b586ba8557179431742958c6a178c28c865e850700948344243985216942398e1d0e1a028c2c585152261032e2d38b25019508760b6852509d906fe0f881be82a319b40a5859f02a2420c2c7864903f242cc66a41a5a05e413c8fd4151970605442cf8e3282a3167c3ee8b83029605440a48e1f004645942738f2107ca1ffc8dd41518b3e1f745c1815102962564938856d13221c6423c86cd08ee185c8558619209e0d1c26391f9043e2c4c01b82ab26a21fc20a8c14b0b3e05445c187dd16e20cec30b90ab0c321ccc0fc8e1f08ee1b442b8800f05d647040d241f98b3e420c2c78649030742cc930844b0ae105462cf814b02a2420c2c786490cd642cc79f41519006167c7a7818316aa05441ed87ed043905462cf81830fbe3bfc23c81511fe23cfc22582eb001e139c7808e8082a3167c77f8b550fbe200c73c8f4f02961814335861721562c4c22581510ae20ba4175800f216a0f0412182830fe1060e2cf814b030619bc2b8856d24e2185c853859f1cf22c4c0a890ab10061f4c7a7801b216a00cc01883c1052a1ccc23e81cb001a07e411289930f2623743a44295a156200c23b86d1001e090c0d241839006167c7a7814b1c3e1054012861709ce3cfc931800f0306191c324847d0e320b0498783bf052a1fc20c1c59f1cf23d3c58981831e89052e29d859f180a200c0a586751b8e18941ed859f180a200c5f946758a76167c602866d900646ea29dcab701961d1c8dd80cb8b3e371c29d87d90cda3bfc06586750cd642ac2c69341249119d62cf8eff1a7601ec51540cb8a76167c3ef8dc70cda3bfc77984791b262ed43ec8d31170e007499286b7126e071c160891d1cfa2c4414a87f1019619d42c480dd207a362409483628197167c2c680cb0fa92ed62cf8641176a032c06287d51c26247662286b48cdb34c45c38db88a77167c6e3853b100620443858db88a771c2c2cf8dc7003a257c48e858d0b1e191c5ed847d001a14ec701866d0d762bd413687ff1b71380e38580dd0d2204ac00586191b730f6c5f9c7ed23d514ee984853a923b28244af8ab70b3e371c36f870b01121f746dc87e9061219540568abd14762aa452889ed09920dec48e82a51186231c46283b307622ee44b388e3135602041e9884b021e2fca6dcc3db0fca479a6dac5f110851de63bc929a9b4b0a4c8f74d9782f200da6c9cc4b0a75362e52d8a5d147a1bac7a14d7b9c721e1a519c5eb1e5d15fe8318a328127152c31f80930afd353e2fd8b8c9a571b2413e86c49a1340343fb4cffa4ee157416682cf124a207c4828fa686af008c29a84eb1e410136395880125f6013209ac5991a5504666958958808b18cc2f28997132a267c4d48bf9129a1fdc13089110a9615fc08c86611226174409a8045107e0d5c89d4cdd8be2369266dc54b11cd1ea60bc88130f5214d46f74cd98a8a10ac7d7464b8c9a192c01b4cd78f6636f43ca4cd58c2e34ea664c5eb04c9331e15a90aa998b204c8928fab224a4c0c01b41ef859a07ba287c58f0b16028c28744bb89d214e2050c47708f2028211ac235097532c62db8fe498eb0ad40134c5f85960c6c4704c539c061ad20a8cc5302a20022629d22f02a20412565c5951595310632f866109b231d2582c7770f323ba45824c278e1e06a25c4c7c7171240721e3c3c7082d300e0c08813173d2f8e75690aa97c3200c7e14bd58b724c8a5e7ce3519c92f164078cc6977b16ac5924bbb9a322d244a545d399ca069c2e94b91a64202aa4cdc6b7172e07440e4899a848b2f846f941a5a4e242ac3f881c5048a06925b8c5ab1e9e3fc473c8f2109ce141a5b6c5af1c1d2d7e3858e4496930cac00888331692362c5fa42bf8ac2419c05d4283848a09bc0d28283057d2c8e38e8b22968b16cc8214afb8bca18cc6588fb495e3341c4b387a1090622da570c71f0f612b2e23c858a95331514681449f8b462e8400c8e6f19921c5c239849f0ce2420a478c43111e2149a54ac5450ba2173c5d680f1005612f2544cc4d16ce363c3ff81cd0c3d29fe32480a3175529f62ff8a7980c22daa132cb5704ca3e4252cc2c900ba0b8244bc89703d928a603d86b5088e10fc514802694ab10e49ab4a5382f21a32520c2cb104a20844278acf168928fe2398a33981a3042518c4730b3a3bca515cebb14534d040384a278b5a15bc75080708a0f14ec2838cd48557185c855866b0cda0aaa50fcb6d0abd280e1898e6893ff1a4c9b3416780c2059a4fcd3871445172e3df85ca82ab00340aa46f78f8a1bda28dc31f1f090976185851a823b003451f40ff9882097203bcc410239003e03b800e81f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af431c8a850bd62aa43d68a7714124c1c62b87630eca01944d68843118a172c8cb45e38f2e178a2bec1791bdd12e62be880d156e12e454f88032255196655b85e390aa032a2e9c6171e4115f625c8fb70e5211a2268c7e5019512e63918fb70e4612e455489ed100620444068abd14762adc15286ed0d6a389435b841d0c7229940d38a85050e17ac18981e5041a12fe8a0889a897316d425f84b9167512fe35c8ab7153e16d438b9323225512e64088a3b0b6a1c5c9918abd097228246a88a65252e273c38b8e230d6e10740e48c1508a211cc53b87ad012a1604496893516ae232c2ae8c8b0bd6372225cc5b50e2e4c8c55e881114760dec5c0830913da1ae455b82a509720b0c7948e3521e112e635c84b58fda032a256ce35028d11a606587e523750dbe2dd8b23256a28ec268837b06162a4c0418723057a0a3c5e742bd857a177c76442bd86f60c2c2e9421d8f8a25bc31c40d19022372a065cab1156e449c0688a65019616ac8f588030fd22ce459d821d1aea006c9768f4f19c508760688a65019616ac8f588030fb21c944f687e921022cec5548b3914a22ac455b8ce3239a25a474288eb139e4ca410e41899b2a29aa065c0d115622adc8978a6515622adc06587e703122aa434d846906de0af44f6436f95622aa43f380cb06de275425c436f95521a6c55b9191095a0dbc55b44ad94762aa43768a9320162942234cab103122aa434d87e71526299455b80cb139e0af44f684ad186e11a452883d91a3e0872234c46914c912b60658ab70fce2ac434d89cf057a27b45428a93097e2944234cab715620dbe7129126857b036c35e8a5114ee27546f38d14843b273c5048325100a2aa45328a77186e2e0c8e6896312d6080c4658a9f09922ce4336808914d506265328ab1156e28ac3f38ab1156e032c0c4821d13aa1ebc5c289ed06de4bcc7f98469139d087651d8a93156e0af406d87af0ebe294453b8de7043a273a1ecc3d9147511a651d8a93156e2b4c52883d98e0a1b4c5088984857b27b451d8a93156e0af45c2836f0fd24bcc7f98f29139e2b4c8738a51142223921b7cb850b320d1c3a58681153e00743ea890306de4924062856f268235621b7c5991626193c0a78a2901b90af65428a9314ee379c15e874b153e33f450482c314ee28ec4f68313054a29443c387050da626040ec897f0bce178c44e88c517fa08347bf8353035606c49bf42bd8fd22e443b541898fce20143f08b9316fe2db45c189cf13da282453b89d51bce0b0c959829f126a232c3c381d903e9034655882bd06de03441ec818908d2155c14380db155212d42564189956211a4554869b0aae0a1c5498ab70196294414f81890dd603644f684b5201628ea25ac80516fe2df2234c55715261bfc1438ab1156e032c3a58a9f08d2294432c80d90afa27b44e78bbb147620145bf84b51411196654985570dfe2a1453b8ca11292248c5af91608afb294429f919113da28ec636897f12462d7c2ae4469956e155c54986ff01b6264c16a8dd9264211a21b7cab106de155c3858639050e1c944f691eb155212e65588ab70fd23f6c51142bd8aae476c4a08abd050e0af425c829f0fd21c2c3928ce28973155c143829f0fd2288c15e8d3114ee28ec4018ab10fb62f5418489cf1dd63ca464580952012232434d88eb1552160422886d5262615fc2858c65141112b63f48ce2857b2ac455b82bd170e29dc24b9126857b2ac455b9127092e1c2c3928a7715523d445be40cb956e2ac43a680cb097229dc48e8b2512822af44ea8bd5100612b45f0857d14ca376424b82bc8afb12e455e891d17c2294459288030fb62f544e780cb14ee2adc51d857d0fd20cec511829f13da322c5a488c68afb12e451d80cb14ee2c9448e8abd17aa273c04a88030fb60c245f08a51095a299450482c318f20d9c32c44b9819629dc8ed89410196275425c829f0f4e247455b8cfd1526299437f80db092e15f416a89938fd2469a3a1ca2d1da515f623484d1a52e282225cc76f123a032c3d38481155e2a0c4e589930d4e38842288cfd14c60f9c2be8bfb125a2d5c4888ca30ba2173c268803d09721d0c70282cd1a6d284619580110e0a05b42928871120e253405f8df31a32015464247a7956e294459e89ed0e0a1e9c54980cb14ee14945088a3b15622474592876f142a273c2d987d910321d2c3f38a9f13aa379c71084510d6a3acc2be4a15956e2a4c065852514292cf63d38a511526032c55b8525142228ec48e875f139e28560b680d109db29dc4ea8de709d91e9e5288a93019629dc55b8525123a1dbc53287a70fce2a146f386ff194238bc4a48a9f17fa3b5471047a7942a2844065891d23761e9c40c84750b7928565498a5114222ac4065891d156e2c944f68a150fce2cf48dd4a1594a21eb453b8a851bce1bfc50a4b3d94760a3c40c8bbb08ea273a508cb2514220d047d091ea94232c9448e80cb053e1dbc36b8e210d6a474c01a8e3883eb497453b40cb853e1dbc592891d019647ac36b88051f4237645c18a108197247455b8b250ede032c5c2829f1c3a2e045ff859f03ea1f9c06c8a85147629945288a93139e27b42f08bba83eb2474065829f1702167c40c9018819747ac0658309123a2adc592876f1a6228ec4e78a93053e036470e8e2113da1b5c528845103b21c1400885250922) (ReplayFast.packedGroup 6 0x27b455486f3002201c45498ab70a4a124435d8909034e2f5a09ac167023204d45468d3a82cf02ec353859900e22cec5c0816701961f9425f83371031059e5c0804f1a5a0d1a09ac0bb088e10fc08c845113da273c18c859900e2052409a808323e22af43ec87df101e0d1c027882d15522d643f78db6826b05242ef841d0b3229444e78011156e032c38287ed0fca123c5118abd120224144d4894b19c21d1c50483370c5d046605d859900e22a4c52889cf13da3c742c7863102b242cc69d85710bbe107408c8ab70e0a149412241198b32163c78e8159216615c42238d3b24c227b44e7831900e2020c8f88585157a1f643ef8aa9101e0d1c6db882d072224bc5ac40bb8b3204d405d8f1d0b1e05648598c3c817704d44f68c3b153e273c18c859914a200440388a9308a2059c05d8ff10ae2188402a8abd0eba2adc08c8a3b02da1a9405f8a0910de26bc92041198b3234b408c40bb88a216645498a51139e1074275848f1a7624244828055151a21cc4a580bb017e02240b6858d147618c46968e5682cf11442cc8a9314a2273c2ef8ff11a7610745468055091e242443980bf02da28ec69680cb0fd61f94219413582ce04d42ef8e191fe1059e2cc8f1d0b1e05640c1413593da30ec4e783190b32294400880711526114409a8ab70a4a124447f8909120a2c7c439894b134611dc225857100aa02ec04490b70b1904d622889ed18762a7c2cc81351412059c1a38d2d1552268c101896282cf16644a98b851c3e256209ac083157a2a7c4f689cf063201c409a89af155236dc03ac7ed236d01c64f684b914a201c455b8083101a2af403a8bbd0b562aa437981670156273c0fa8135164628ec73c8a9f0d26085c0fc84511612491451142178a6a174a0b3c4b914a227b40388ab700ea2ef455486f301062af44068a090af61c7454f81b502ce29dc22d866f134628ec4b18bb920bd059e4f68a0900e22adc03a857b0e3a2a7c0da8bbd155216ac40684b914a21f741848167139e2564008841d03ca2f2a0b3c07500e22adc5de8aa90af61c7454f869313da06d425c8a510de616ac0418abd101a385451d837b04062d4c44d896310da12144d1407580e22adc4068075177e059c5048639050e01c455b8aa900ea12e44f68b23153e49bc0da869312aa3ada0b3ca6500e22adc0418abd0c722a142f58287155201d440684b914a227b410b8ccd1ea22c8c5f289cf14762a7c93780110d26059c67f87671db1085e0388ab7101a29940418abd0c722a142f58287097229444f68aa90de629dc0fa845b139e4a7c38e926f1996268a03ac4b914a227b42cf85b9139e01d40c6caa902971bcc0fa407593da12e452885b9139e00442cf87ad14ee29940388ab70e2201dc504931f00c60c9435a841d012a0afa038c4b914a227b43cb80cb0bc62a7c3f28abd043e204451d80710b3e16ac2dc87d10f5a29944e7918b1692249435a841d0aba17ac2bf40718f2e032c3f6850d00ea01c400687970196178c54f84b902961c2c0ce86b7188a47a42248937033e1d2462587870a261e3c740414b80ea42043cb80cb0fca288c2868a65157a087c4088a3b14120dec4f6831f00e2063425c8aa90c722a1414385eb1f2a085c28d8ee515b226b40a583ad075e017403281b112462ff453b8b2f1cf514363cb80cb0bc61f9410f881100ea1ae425fca9f0e16270a03ac071043e20443cb80cb0bc62a7c3f281c9097e1ada038c21f0f2e032c2f18a9f00e214343f580748a1b20b44cd8ebb0fa6074431786bb087e003a03aca850f2e032c2f18a9f0fca01c410f8811157a299414385eb00ea12fe38586b880eb299410f88110f2e032c2f18a9f0fca12e452889ed0d6a1adc20e81a700ea052c312866c80eb12fc28640718f2e032c2f18a9f0fca087c4f6881114760a94504831f00ea1ca43f68abd102228ec504837b21021d2c35b92d70fa62a140388c57136e3b92038c5df0bd6299421f80710add1d2e0d38f2921e11ca63cb85e3153e032c3f2821f1022067435c4075939e1e5c06587ed00e91a0653287ef00c627dc54240758f2e032c3f28abd043e204451d8a0913da0c7c511807514ca018c773857f8fd62a1203ac21f10221e5c06585e3153e1f9403a870b07b5087e25c8a510bc62a7c2bf85ab16762aa410f8a770f2e032c4f6870503ca07d44e780ab14120c343378a3b054a2e9a337c66f14a107d653b81f50f7a1f047b3466f8b5638547a789cf18f6282210fc5e3153e15fc2d58b3b15521e5c06587e5157a12e44f6814b0fba0c2436a81e51ea2087c5048959058629ac3f680892166288c1818f3f06e619bc461457f8bc62a7c2bf859f167618e454287dd06121e5c0658a650d02273c3f28abd0daa3d445048f610ddb1fb451146d596761e5c06586b98fda0f6a2bfc4b914a21a044e785e3153e27b453b87ad0d7228ec8c580950e1640645a48347126231cc2bf46b98f5a29dc25c8a5114ca1a044e785e3153e27b438281f515521c2c49941f594ee025422d81e518e2344c49a87bf119607d2340c7970196178c54f87e5097216e40a58b3b1c0219b65328abd0c722a142f58a5114ee2aa422d87ad13da1c1451d866d067a1a0435c88c316ae26a439e8aa48d731efc18981e50b962bfc1d983b1109e131c3bb8c868d0342a465c89628cdb27b451d831314ca)) (q (ReplayFast.packedGroup 6 0x33c5048075139e01c4528808113da28ec09a814b031a013c3858ab7023206264168b96829704d455e80cf14122a7c0a589af2365052e04089ed187601d44e780ab14a1033e4f68a5100ea273c00880711526020416a8325019e29943d6931f00c6052c51d816d143e1bfc3f3897c82971eb45328a7714a22a4c24b8abd12ea247c5fc80e5178a053a067c0cf0196020c55e89b30296033c065871d11322b940c4414b819e032c38e8083157a2ac44f68075139e0c9416a8a51002201c4549808114ee07d44d8890902962aa477c819d0f0e363c20e843f03b2067c0d3848d03a6082c1278269191a357440785851b4e28ec098829920a907d606780cb0e3a232c0c4c9ed00ea273c192808114ee294463d809505862aa467d8302819f211406789ed00ea273c19282d514a200440408189120224245dc88a303ea2adc38280ab0e160ba43c3418980ea273c0388a9314a2020453b89ed03122adc3828525134a07e46f9418993da294403a89cf0022020453b81890e3a355c77d8937083a111c24786f315521e0c72584ce83f32d7c55441f5819e27b403a89cf064a355c0d38b210dd9033e4f68075139e0c945288011153e30ec0da87e5157a46d43cb80cf12ba228445e8fad0426083c17282730ece1da4421884711660aa41bd8f11032e2092067ca51010229dc4f6807100ea273c54f8c3b0fca46d40c48abd019e0c940088a9310e2241c475849103ea196c22680bc83eb29440408a77031201d46eb89ce83630ae40128e4a8313114422d8c7d1551033e3f989ed153e06d461d8075139e01c45498a51010229dc0678a3b237605b41bd8f0f11c625244d687670ed224e46e18eab1b4e315c41f8823052e09d42ef84331096333c09886650ada1e1428b81030f69033e4f68a51010201d44e78a9f187646cc69680ab83ea2aa203ac071019e02ac0c48083157a469c03a8071019e02ac50489ed061a062404191a7157a0b0c54f871d168a28ec1bd86b70fde069c2198ce48313032c03880cf0156087a067c081015a01c40c48a3b019e038606587e51526294455b80e1103211d48dd40cf810229440388a93010603143888077157a25f450480cf1ee90626056808114a201c4549814f101e376c062414f94ca29dc5288a93156e032c292814f157a25f48dd80e10e1641844a38cc10fd6379a070c0e114c9053e24b87e7153e38bc54240e5955218e432840e187922aa2067ca0901022944038892325421e92062c083157a1e5c5328a77155218e45428fb5199224b205dc07d0c5d020604080a1826a2af2040c01d0176020453280e5141227b418685a7018a028451d834305622e048dc40a1803a02ec0408a6501ca01c48d383c5018a1fcc00e80bb010229940728a090b4e01c4922870b1676206448187ef1db610cc60e80a1260e193c02a814f01b9031600e80bb010229940728a0913da0c342d38a5115521bcc0628a9f04122adc0da869304060ac444d8963147621b44d1837b090a2d4a062c071003a02ec0408a6501ca469c4f68aa903ca28241868577031228ec07085df019e3fc469d80c514d5062653282b109690386161930718ae01544d68f89118a0622040c0bb14a201c44f68557026a2af44be81f90d4e020451d80e10fde0a1c1248aa90362282466692f30e3a20620d8c313260e315c1bd82c319ca01944d681ab0362248c45c888920361a749574249826a155c0408a3b13da02ec038831303f225f455e870b25e6091635b8a09034e0dec1618ce481c3020451d89ed017601c42ab8313026a07e44be8abd1446227c4d688c5030a1c2c97986b7226e2822040c071017604d40fc8abd0aae169c528801d13da0d0c4af8bff1702203c36f8aa90c722adc0658a85050e09143f68a2301c20b2c48f8081110d03862ab8abd12fa0d0c2d38b810c720a1c138895f101e032c2ae873d083a45dc07091010d7605ec924802709860922040c69f0d3a1d3448f8923163e23a44d680810eca17f43b18e17121612f487b427183924414177873d06ca2f02122c0bb12be203c0658071043f1fb48d341f993da30ec54f855700e204d44be8abd14a202ec0fc8aa90c721a4c54282871a8235145048923067a26b43fb836517a507e64f68c3b0aae01c409a897d24de461c54f8abd14a21fac14391bb14ce28243b38769061a2d820c1c7eb050d02ee05d81358106134205dc0bb026a0b5403882c30cba29944e7806313da0c644be8abd02ce1fbc25a8e2d0285059e0fc8a22826b04d405d8a6500e227b45048167050e060c19b8a51209a203c70d8a9f18762aa4627869314460e245e94183817628240b38a8500e225f45498a51139e032c3c991bb083a1fb451182cb033a27b455b8705063200440388a931552079435d8183034e11441078bb1114202244a690b70b2507e61b98ee482cf18e43f58077019504d605d807113da04d4041897d157a273c51d832b152605b45328a51002209c403b8aa90c722a141438db7143e01643f68ab10d36059c20f842703f226a44c48f95059a0df442c41f9928e258c68b84832151059e34d86f30022157493b891f12522d5c1668b1f10e6251c854929322de106209ac9cf1476294455b80cb0fca04665498abd12fa1b0c554875d153e1c2c5dd40bb939e29444f683190176046422881671552079409a8efb0307) (q (ReplayFast.packedGroup 6 0x122c4cf894d12ce265c4888bb9153e1d943a68763078a040c3fa8bc30cce13f409c8111107e210c415890b10962244442816f002202dc05989ed0fd62a1411086b70e1e2aa40f3845503761db440f84bd20ae1754077838484432ee40d381cf17b22822081cab7157a2aec5288ea9132e26a454f814725ae040c4be87f68207069c5498ab71576294475489971352051c54f81f9102a084c081899d120a1494380841d092608840d3801113da2d3c124422183f22aec4e782210493356c5044221866a2e5c1cc8f3a84272a4c55d8a511d52267448285250e022a7c55e87650ec6084c2ef87f5086625f42fa85fb10861ad435d857311e6309c0d38da913da00446ad89cf00fa2822109ca9315762944754899f129a26744828833132e26a42928701153e2af41e28bc30cce057c09c87f706ca0444421882b11e622140b7822114ca1c0435a86bb034e084c4f680111ba6124427e840084432a7c2ab8da90d6a1aec00889ed04270884731420f8f8e1f2c5638703155227b45ad91d6840310745d28201088a3aa45284201974a248c5328ea90ac61f1c3e58ac714a201543818aa913da12848eb41f9840207e455e8ab723b62af43ae87650ec6294451d8abb041e1fac109421d8e1a06a2109c97d14ca2a7c55e8a3b150a0a1c5c78a0904261b7c3818b4f13d9084e3e38b8b1a02265c1b6837f16ae244441f88431f2221d4479813f080a10c2107cabd0eba2a7c3b2876315762a4c2228cfd1ac62b3435d8aa913da1b7c0d481a7158e0cb41528a85086626744cf8b8d1a0e20cc4a6837f041a2c140f18f250a3e377431b8c40840307e455e8a3b15762adc54984810e021f1c4cb899f135225341008a9f23b6083c504821d25ae1aec5428433028e10745e1874706ca084c6f389cf14ca25cc8a5421d95261c043e3899d1066341c51d81a7039e27b419682a50da6083413e87eb157a1d943a6876315261c043e3899f129a2a142198bc3160a18dc31a8780841f2aec3e3899717722af41bd91c715761f1c4cb89a9157a0dec96b8146840346d40fcca931576083c5288ab710361fa410081f9144628ec54f87e50fce2ac4542821d049249cc1388a65043e273c1ec8d2113d909c634d87010bc215147548213168e2f0c7af899d0c6e0b441698af1053a1062124ca85153e149416a90fd065a32a43a78751132e26744ca89111a0e20cc4828f2508fe1ce439d89cf043e299437f82870426221c2ea841f05a2385a10fc2c1207d08763f38a85083a084c53282c1088e447a109c5e11531083e10087e91446206c55d8ab7152612043f381f9153e1f94558820f14ca1bfc14382131552087420e8d01229e254210ecaa91c462a7a109c6e9158e1a6c9398d01132a221c5a382d105a6100c477420f888a0b042b98b9d0ffd059631b816484171a64101c2d1110d08063f48a2314762aec5048ac10f96265c5dc8c67034e1f9455887e91412469c55d8ac1144628ec55b912703f61a9c3f38a85229a2ac41b38aa911ba1ba486390c5132e26742a985511772259c3a891a1032e20720fcc6a7150107d6415884310f22094202813e831b197c28f86ad0b9d051e21987f7157902fe0888115017d035e8ca8a22810309b4094802680eb14c422184b080e3035c06587e5010201d439180d701961adc0d380711c4a27b455e897d031a28240a389cf064a2b6437641479c4a2af439186b7034e08747768146831b01d404080d701961c8c35a84430d6e07443f5818d26424b6c4cc83da831b01c403a808101ae389453287230d6a10e422186b703a2009c0e48073157a25f420e8ab7050e157449189ad0fee0d948f988190296168c36a40d780ea020439180d7141206342d78445128620b47f984b11a7e14cc255418d8102035c5048075252e01c403a808101ae28240c68a3b009e18e41438a85010625f453287970e46120454989cf200629940b68abd16ae248c4a389ad0cc2199c80f87f70c6a0df48158ae8831b1c8c59a40d781062af403a807113da035c51d83f3256a43bc2d7830d139e29dc532897d0586018c6528e7f1bce0dcc6a940d781062af4040807500e20dec06b897d18ae26b422789cf05860dba06bc083157a0b0c15e408188d2020c8c38071043e2a7c03a80810e2e063406b8495166a46d20c6d321093e020c4d78abc81af01d4040932100e2052c06b80cb135e250206bc07100ea4c843f5814a8103020451d8a9f15521a4c03a8071152627b40f28313031a035c4e781f5030a36dc79488c5157a238c04190e7156d07d63f4924681af168c51d833d199a07d457b80d70fd20a1c100418d810228ec4f683131552079454f869300ea01c40c681f513aa07e43f4820191ea288a0fcc33d0b762bda0fac33d0c7235b403e8bf71e7506360408071029618e40c687ef0401063603a85af1552020c68d414b939e29dc51d8a931bce27544e6876b02331fa455e40cf89d212a2055c6390dfd020603a80810b46347c55e90ef2371020654f807501024ad432c4081866e2a7c554869313da1b9c03a8071139e0c640f280810b5e3dbc32c408194ee02545498337155229943d686390dfe344c6f3857916ae244c60f8b070712288a03ac07113da29440408075139e033c5048119029630ec0558189866e11ec234414b866e273c528818d0e162e040c485bc8233) (ReplayFast.packedGroup 6 0x3ddc26f88cf06e60b1415482bd12250aa6351875b05510b463908d6e8553233c72a873f05510af62e6876d032247f2154ce1706b909c612f911d04890346154827101a226a41b987f3153e01c40a3875d156e1cac2bd42a984e226a41b98a85053b3e5453242998e5609f657e87e284e346f4068c2711b3601c43928bb906e61fcc16280d10b66273c1878e9681a301c4532897d0b72034495c4271977209c43ef83091d2d09c6392807084cb00a407942499f7a1cac1a082b70b6616bc98542458d563aba110c4450b5215c2107c4071be9077e11c81de840317c45c6418d855e204c0c08d3d07f9060e5328abd0bd601143cb826482cf0094010862c81ff10c44bd846481af060c0388abd15522aec4f686f10bbe035c1b28b8c81af42ac1438a6503062aa42ef80d714ee0bc42ef812b0446009c27584e501fe281c52840ff80e22aec4f68ca9132e2d5c39e40d780e22aec4f686f118120154178404d809a2adc0058a9f0fce44aa026c0710016177c041872b157a0134532863901fe1fbc9358a091446035c2dc85bb0b4e49bc6f140d79412020c55e87ef210229944e78063061e059a026c6051526020c55e80710bbe01342d78fbd1476035c18483450676273c504816d06f61fbc7948d0881af01c42d7884c809b1814038800b009a29dc5498083157a17146b98a3b01ae0d144c140d780e235cc51d8083157a1cac2e2887d130502de378870714a2013e67e8aa88017002c05b804f128102de0d4820f00e1013e951800b155206342ef8797016e2aec0278a0925ba1f5c8668a9314ca1f2c4cb899d132a2d5c419896715ca2fc496b86b513da069c20e86f103ca0834835855d04b21ef43e08e770d8e1b248df830309fe05041e3404f801602dc0278aba816f01c413e8638809f013c16a80b701ae0a6453240d785aa013c05b8a930b8a092205bc18d0bbe1f5c3038813056a1ecc3dd8dbd0cfe1f2c4cb89a901ae1ea491c8036809f0b543f9800b031a177c51d837b009e18e41008aba809f002c5548cf904fa1adc528807113da069c55d86f31ab5002e0c685df001628ec02780b703f21c243f38abd04420912100ca09157a28ec7c187ca816f002c0278abb1476177c30480b7157a2e3c504404f80e209c403887250c262af402785df04fa0802027c0710e4a184c05b9063009e2062005c00b0fce08848a7807084432aec05b818d157a011438492dd219a1f2c4cb8b5725ae1ad48a781c9083a460c6218c1108e6311205bc7d703a24b5a005ca09058608843f3870905622aec0058605241a299405b89ec801708841588a090e12002c4e7818d0bbe0a74532806305510ac66b9807085532aec3e5899716ae314a14ec2210e120a6686686b7039a464a110c00b139e282416182210532183c86680451c4a01c43928341003636c214cca090586002c4e7818d0bbe299403187e7049f2af43f78166844318243028abd04422aec03888111725088653285c50c520dcc6e440b7957a06342ef87d71026093c15a87b30f7633143c187a90a6e2ac45118a511952265c5ab8bb915f22c8472e80b70eb2342a005c22100e22aec4f6800b156e1c0c78b899713520a643f38044853328242ef85c50c122af46708dc880170884038811123261f5c302860b1026060435a82b50d6e497c3dd8cc502ae14dc33b801d188a002c06e42218e1e088413ecdaf219908861108a0884e31f5c0e692d6844308843878613157a2aec53285c5241a2a4c124cf691b9108863878e291dae4a246b9814e831b063450481e723ae0c3c1858abb139e28ec3928e29251220c42ab86391ae63b5c0a7420f8e4a06a2100ca6525ae07340e181a7141218e457a87ef083a288c840837301ae26b449188b923064c0429f89ce83cf01c44f683271575063696b81cf030701c44f6831b157504e618d89ec82231c240d440cf85ae34a205bcb570aba244c26e8e06816b1c540d440af8a3e18d432f40a79a4e2cb40ac80a6808b2adc55e875d157a2aec55b8a9f23b602dc0578cfd15523f44566821d086633f455484450d76358c55e89ad008a165c30189910c56009409c81c9016901162198a85157a2aec5498a771bce27546928ac7127625243b2874d0ec6011434e818c816b165c8a386030ae2264400c800f004e11ac06740af816e2a7c55e91db156e1d943b181f915762a4c532897d016a25244d680af0222265c4ce8b5712ce079c0c1870d043a2aa45428287028e3e4431b855d022a210c41188f30ef208820c1ca650d6a10740c18d0083cf1b7c38189ed169e04e63f680d682231f1c3e586df0e0627b45a791d6816b2e94100820e815f2a4c55b8abb14ca25f40888b5703f22af405b87650ec6197c330879d0f32057c3e3899d132a259c57281391412079c4e792cf10ca210c47982210aba158c3e080af016a3c52110c481153e10749528e230812100c3628aa883cf26a45ab81f9157a476c05b897d153e2054028833503ce107435a86bb043a0a14109c365028d079e53291830aba158c2d2828700aa037c262816fa20a492209cca9314ca198424083c50272040c0b74111928e265c088865e82df3b046fd813709a504e657780630652265c5b58b5702064bda088c79d0f8d040e4d4901c816f2aec5498a51156e3aa44ce89050a4a1c040fc8815157a476c109841d0926)))) (q (q (ReplayFast.packedGroup 6 0x1fdc51183650fde4614542828715cd0366532807101b249bc29e8083156e2994294855d0c720a1a070c0a1018a25245fe892300e228245288a651526169c53b80e101ca1bfc8b0914f24dd028651d80a1135a04d455e897d18ad028652880710f4a012405040c594122944549810b015a169c53b80e1150a1bfc6508ab700ee0312070c63900ee0382085ca0914a201c44e7801b0aca01c4504833b14ca2a4c54282870dfe3d24041872b00ee2aa49618a9f1a8a1b94349892317a626b4109403d9552273c54985570b3216bc2268c3714a2042c4a288df116a21a447f810d007a28ec0b68c6913f1043622d89cf061e2a4c16a807103f6069c0868a3b02da3f1c63b8c6f1d560b6c9c183d307620ecc0178adb1166208c15385210dd64d4c68c410d88b6273c18782c300e20924065810d0fca2af416f83730dd904465498a850866328201ec1110aae16bc61b803d14a104464e7830f0c72050a01ec5771552273c187807106820b0c549848108b616f408588b511fe0b8416e8365021a203c15b883d007a0fda086c05515262adc29286eb0916124420e80b309da01342b9410b88b602541878ae517f240d46388f13246a118456f40b5a52227e2024c0490fe61c94532897d058602d453b80d114760dec62b830b135a33944918fd281a30ac40a740b585861fcc4be8a650e4a4a244e78063061e093c22c40498fe616bc2d185bb14ca25f43d68a77139e20d46308a23123e1fbc5fc8de7256500f61498a3480530dcc16282d51772233c068810d048a069c55d8ab7005227b40f38041131606ac16f8a9f00aa00f40248c6b1cba042c02d89cf14ca0d6c8fe80b7030216b411082791c26294400e8d8f150a03745548089196613240f283b7104a231c20c88a712ce066c3644049807a2ee41b982c50052034455d89ed13162a7c12281ab1a8e0b54020810d156e069c5ab8049016a210c3b6891305523f8205ac5c503ce0b7c02a84dd0bde136405a8a65050e157205ac1e713da088405b8a51003a363c59f89cf030216b406e808911821322024cbb901a22aec01489ed13162a7c0868ab7150a044471a8244807b034416a8abb0052010432a8bb906e60b140f382df048a27b40d58d47131604344d48a3b0fee137c08b882b1fc224fc17280490c021a84957402981a22aec16a81fb057a00a401e8ac104c900a615e81fb048a233c4d48373058a2a4c5a187f704be137c415827110f2244c14e80290002064490e403d81a22aec16a91d7021a2adc12281a7007a2dd454f403d86e609140d380d11576043455b8bb9058a0b7c5d98a5103e600f415b82bd036e06bc37d80b5027a273c19f8c03044e0ea40ec885a827b0b140688245021a2adc15e81af17720dcc16f81f3007a06dc05a81a715762ecc52886fb056e07ec056801b0f9a08a44ca81d915ca40d4048813c83e72ee41b982c505be0af40868ab701a22aec12288cf06b647f41d48231032209e41298c03139e3c440318a6505d202d45d9817f02f20ea460182b7034e294400d822f04520f941db82e314ee16540f98a9f04de3aea0f9c1d90df61f344ce899512ce2b9481a8089061a2aa40f991190b1d0c3620c8bcc816b02d43908715063e2a12174cbb905be300c4e7806314ca3c441748a85061a1c8438a831f953e2aa46598e8e861b069c5d98813056e006c6b7876f061a1adc54f430d95761a9c4ff86d113650ba640982b7157602d46de82e885c7273c04a81fb034e294400d822903b20b8a174c605139e204c15b81fb034e2ecc6b78a51003608a40ec8f1b0c8a1a2c2ca8a77012a0b8e81a88c9119623ac4d08f130f9a207c37d888c857b034455d8bb913520dcc16a87f723ae367a14ec9a906e61fdc12288cf11da2fa40c885cd005104f63b3829c809309144d483730fee137c12f883f058a0b54172891300822c041744029848a26a412f83730fee137c42388ab108622444158879119e0b140dd8753242e01240798029027a0c7a14ec82b108609c443c8825122615440794265858a09144d483730fee137c138891304be19545dc82df0ab23ad412289a904be0dcc3fb84df057a36d2122cbb906e634cc188829c821b03444678bb913520dcc16287f70e9a1d9426f82650aae04342f882451a660b8c415884710be22ac29d83291575091608688cf13520dcc068874d0eca1fdc26f85f1108e22ac18680ef0b9a224c415885f04ca155c3ae8bb9058a0b54489824503f62aec02081e7153e1c0c75282df131a103c10780550a76267411089051d362942086c2650aae26a41b987f709be1d945dc82d5053a04340fd83270082367c174c6551d69043614e82e913521d741b987f70eca1d34467810c853b034455d426581a22aec14e826514c90436192810d23fa0c340c88f87114d0c964d4875d06e61fdc26f87650e9a233c162882b108e09c443c88931156244c0dd830d00920c92132c2e913521d741b987f709be1d943a688cf17720b1480e85fd108e21d44528893061a099416f832703760004192c191243d09964d4901d06e61fdc46782c50ab2017448980f3027a0992174c37317720b548eb8d3284cb23b45f4826503350a764d4837305390af64d483730fee17c426f88cf058a0af4174431f9d9623b2186c373058a0d6c8fe82791d950ba6138891285cb26a41b987f70be2) (ReplayFast.packedGroup 6 0x46241cb910684bb16dc0c08813212e0fe4127918f02b6194a129c167057505de0c083350d1605dc75e86470a6200dc58b92c8849f14dc84b818d22d103460c08051066a202c0688674849301444f6421d962e01441cd89eb06ca1f1410e89ad174a1f1c36f8d60843b110c4ec87f70bbe17d44ee8e2313be08740c085310b6e446c34484a70c824d62122c181196108c62d8807d23122c5c117c4410ae108b63238aca8457391c6464221856e1c545444213856a187a104c71b08e6169428741f39196268487641d78a6e2b820bbc64902ed06762cb8c0683372d440e68d5883231c342398bc9094e142c76d4189859a4b8a0a8ca0f14423e54509414f812a0c0c18287c1028a32720a5cb6717d9051e30b8ef682870b042b9844707460bd209ac2b7026904f60148b68826b0cfc84f41118112134a086c5eb1945042e4098dbc81cb1bec3e640e19a7a0f0a06dc7211899036603e90490396441a068c39d1fc9032e21f821e818b10dc2b640b58f8e17842a28c5881570b043ff40a18d6a1e0c3f5874909c6429c26740838e661bd455b40778dde1f1a038c029064e33d202fc4f50cc101360bc867f0f0a46c2024c3351ee100f601e85f10bde211a01ec7f706fe1d9c4234013804e42ac5d4400b802601c401e800b01b62af42da804d156e1cbc57e893d041100f6038801301b62af40248ab713820822009c071007a004c9628a08802700f400580771022004c0388725026a2af404189cf0b72017c2564083801601dc4088a3b007a04d455e837b05aa004c0388725101a3d943678a7714ca0c843408a2321023d847988a85083a067431c4077807a01c46b8803d00e2002c39290c1139e004c03b859f14ee025409a8abd14ca2944184833b0682282451d82c306f631e201ec01314ca002c038926f007a1c64041830906760d1457e83411412273c2cf8a3b058629dc3c68f30810701c401e8719002649bc532800b01062af48968ab7101a4c446a5804d139e28246cc859f05860c3c51d8a7706f63cc2041c8030fb500f654f8013001600f453b859f009a196203bc27d00e101360058071101a0a6201ec0130c720a1c5428a9f15521a4c52886e524de2994005807108b611a4041880d26221cac6a58abd139e006c50485eb007a2e544ad891f034e2c7c9a5822a8027002c0098803157a01240658ab70b5601c40268b550eba270c54f404d8016004c4018abd00922adc03887250411004e009800b009216ac52880710fba1f6419d87250e32282454f815115521a4c53b89d508b600f2024c00b0b563eec038403d80e20d1463f89ce8027004c54f80710016181496b81c3039a3cf2009c6a72379002e0388a93007a012455b801300161d7c38c8f7b0fb2273c3d78341147620640b680db14a214943f384ec8017004c0248ab7007a2a4c0388aa9009a29dc03b8a9f0e4a270435b86b514a2070c0e6841d087e111c37580271a0a2ae4482856f1296002c6ac811080ef012406587e5009246d2026c01300922adc03887af0d7a1c94896401380922adc01e8a9300e207ec532805f150a1bfc026834500ee2aa46e38a9f0dc2028406d8b6314a249bc51d85251a8a1d8400940a180922adc01e8071009a371c896407780e201341a2803d1ef5013602689ce80bf18e438c926a809b2a4c038805f0e3202ac026405f807a01c457e87de809b01340248ab7007a01c4392872f153e29443d289490e8e1d741a08b63157901365498a6500922adc01e807114123fdc19d8ba1258e18e493782870dfe44b42ae8b6316ae251c3a34049807a2a4c03880831f7a1cac0248a6524d625f414380a105462a3c504404980e200f47de8083187e01c401e8a8f152601c401e8fbd1476273c0b68a09009201342b7805504ba354a024c071139e0b0c0418abd007a3ef451d837b06422a4c0b6804915621e5c0fd843300ee051c6848ce500be26c41d8883707a631bc1538cef115d0126038803d1f7a28ec0418abd15261fac21980a1139e01240b68a0906420dec68487ed1e5102860418071007a3ef461f4077810610cc038803d1f7a28ec55e8049260e2822024c071007a3ef4400814a807b2a4c02485570b6630dc4e7803d147601dc04180b5157901de54980490b66273c01e8a3b02da16bc5288599156e032c29287eb09d900f601e807106821c647d08abd05622adc1048077007a012403887190b5e16640ce86b7087e08547134077807a012415880cb00e20d0438c8fa1157a16bc2d9801b139e155c61b822f045a076404a807714120b0c1878303118600a43764077807a01c40e78188807b01242d785b3003601c403b8341007a0adc5b9883d052228d201ec0490b5e16cc00d8071156e032c3f28abd007a2824976820880ef01242d98077007a282203bc135157a01c402485af0b660cec5498557186e29444e78a3b02da2aa457d8a8507964a443764049952601c453280a10b4616ec06d87ad12fa01241518a0900ee18e40a5407780ee2064831404980e2028406d8abd00922a7c15891b2809301c405080db157a01249c48a088143028406285a701a1031609a801b00e2028455e80c50e4a01245a78a08818b2af40388a9f23660d0440782b70e562dcc6a5822f033e075a050ca65152601c451d80a11412031419d8949128e248c4d480e10b7a036455e897d113e)) (q (ReplayFast.packedGroup 6 0x30c068847314fe0cd40648aeb1bbe46ea061c0d700f206042d280c30c8206a42c540c3866a035c03c80c901a2030c1c4816701a619ac13c930e81a701e406880d7066a03240618389030244d42d2824900a2034c29881511e3e1a243e486310c8e265c01b83bb07ea2a1455e82871b7607fc07340d380f2034406b833501920ac406140c98b4a093a061c0d700f203440648b170186034c13c91ba82cf03440c085a5226a014419a825302ed034e2d286690ce205da061c0790302035c2d28051066a034c36f90d90552030a069c24901ae44d403c80d1157a032458b8051066a1f240bd80d30c6223dc0b3828082f705ec55e40c980f2034406b8181226a16941248051066a14c455e80c90d1218c40a887c901a605ee6dd8b8c82a3436422180c281a7265c48889ed150a288c55482871b7617441658355237d032612480d7226a01e406881810a622af401287c50b4a014419a85df09d6030c5c683650576433c13c87312596098a061c5a50dbe436460684a708d60a7203cc0d70b4a44d412480510902034c064807906ca2c5c1c484cd01861a9c221819102a201e458b80510492035c89a80d301920e240618f6b01a6035c2d28051049244d40648079162e0e24061844303220874381816f8de22a8a0a8c3e70f922e344cb8a8314c62a445108aa721ea15141658cb3122634040b7869f00763812061c3650186060c3e48997135205ec0a84183a27e29ec86b8c63168505ee165836507ce1f245c689971506298c3548a9c81872f7c1f390d90f92265c4d487f702a22a0c5318aa7153a0b2c061416f8f92265c4ca89a915ca1fdc18189eb03ca2a9a061c5451be101e619a82ef00f2009406b85a500a20cd406181d5088608bc235841b09c212a413e82f08187035c89a80d30192092402881c9033e030c0b790d9030505be2d284730b1e4784051864e8187072406b85a5049201442c5845108e6098a03cc07901ae16942c7816f01ae032411885a50146193c6f080c3217505be03c825d01ad01e606b80c90462034c2d2824900a20cd43e2845108e611ac237807902de05ec013858d018249240e282f682df0cd40b74079866a193c2c4817502b6037c1fc83f500f231d440a42a9981a10e414e42318dbe032406980d7226a09240c1c7c9132e02b43e28183150903263e280c926be08c2064c33501922c5c06982810fd64b748c34281a1f2009a0d4c0d70b4a092402883350f8a06a20b7c28105390326064816f046106a6228847308d6098c14e81a918190a76111924901bd05be06b8bdf0a661f149af80d70b4a09240288335053a037c15484a708a211ac0b78262855309240288335083a110c3f590d9152e1f241798997034e255c3588a9e853b14cc3e2935f0b4a3dac1318451095e09f6061858e81931f1406b824900a208c49af80c908a211cc235827d04460a06606826284fb0cd48d6817501ae11bc01b82af0f8a4d7c19a85331aee0bc2064d35f0b4a09f429984af0192163a13ec335162e0bc42d280c10b1d09762d2858a84630974069c7e70736035c2d29135066a08c44048b5d05e2266429987ff09d6034c6b38d3d1f9a09960ad907481a716940ba80d3018212a42c6846f0c9d08c6118839b01ae169402883350f8a30c417780d30182099401a846f13ea36046f085090a2a12a435986dd0e6109961188335186203040ba80d70b4a193c2c6423180a2035c1cd85a504920cd43f482f105de08c4132803120ea44440ad83f484cb169432792570b16088c22884730392098e86c886b0f9108c601a918f158908be11182f083ff0a0413140d783fe035c6b683972311035e0ff80d7049202b424087e714ee299454987c5078a01144be8abd0f96150c3cb8997132a267c5ab89a917f225343fb8ef52702098426e88231bf6245c02f41ff81ae092405687c503fe08c42828a85045e060c5b4422f80a227b45ae87e90fca26645118ab11ed6317c54f41ff81ae09240288481045e0e5c8c481fe845f035c1248051090208bc0ffc0ad078a09743f487cb133e25344ca8bf9132e24445ab85051bce27b45498a850dfe299453b8a231d7218ec0ff887e84bb1f14022422f8b6201f4117899881af09240288481053a034415e84cd01ae204c13282d5078a1f2c1548351157a36ec3e5899713522d5c3fb825d053209f4151429993b61c0c538425d957a299453b827d1719035e06882bd0a62009414e81810492014419a84811d7a185c06b82bb0f960e2415440d781a20af42988ebd09ca185c2ef85b7030245943478025053a09240288335053209741b287f11ed6035c36f82db0e923f541798055171a0b8a06bc33501a216dc02883eb094e1e0c641800d01ad0b8e53a8c0914c50b6e3c287a302b60ff214cc3350532034415e8531030216dc3478ebd0c2e177c124838907f20ef401b85150f621b7c178805514ee302453242bd8b6e2c5c8c4829d0302092424082bd1fca059c4cc42bd866a1f2c15482b1a5b246ea154c99714ee26a45428abd14ca2adc51185eb1f2a1d8c2a187650eba0b2c1bb820f25e90a7614e87e71866489214ec29d12810a8e4ec870314bd0a7619a86430c8a00dc95182998a6e063213ecf5921a903462db80d084930c6c12442798b6e060419a82ef05e207440e48223133210d4235853108361394344426580fa) (q (ReplayFast.packedGroup 6 0xa6424f40838106049a284d1d7024d14166e78126892b2b0c24a44f59bd212d2276c4391e1506562ee8a848267065409941b78f6a1ec415784a880db4924036400b801606da13ec00b04f913960058a0489c7002c37c41fd801607f2270c00b24150c36005830c83f3002c0fc40458016011226fc00b1c81134600588d0898b002c54d44bf8016176225cc00b16610d260058348869f002c1a744b5801627a2256c00b146d12ae005881a8697002c1a5434d80160d32254c00b102d128600585c0893f002c539449d801616fa24bc00b0b8512560058a60891f002c39a448d80162afa23fc1c1240d117e22f847f155912160f48d7f1aaa13fc3bf44838df63f3a23fcd2b0efd11ee34b869926fd0be6349854b19b6116c48982f888eb018c87a406d80da014a238cff90efd11a63e480891a45119618b8a3a88c71f2c093446185963cda22cc39b01550a562ad87fe82c70b2c0b18091076e03b418188c510a109e60d0937883ef09e40fb428790860234412413199fa26ca093c00b157503763aa884280d70f1432a804105aa267c438899515ca265c4f685c5059640ec72a8913011215142a5855313aa0a1c4108827165a218c42f8a51003a0374008816d043a0dac03540dd8112273c04e807d0b3603740988126836f1f2c4d08837133e25344cb88cf0f2e06dc0d781b513da11647948a2311a228ec1b391dd1562397c0778e5514820a5470b4459932a1164331888688b3268441b8997177215143b685510aa622c4413885f144628ec1b3903705be05b40b58068889f403c4214355807e0d52226c07d23a1001e003855488970b2441244498f96102e205899688771b1c365869d08c510de3a7883e886b1d643ad882287570c5c04888a90f9d02e60b080910171065e3ab813b8eaa20fa079c3ab06ce0b0c4cb89951772233c5728e5b1912353416f819706b6017409d80f3122621dc2a3882488670e4422386bb05da15ca218c5951d75106e44781ba84fb0bd417881cf24450316062827c881f1ecc33887b4881700a46e44409902636ac15440db856e036a1ddc3bb1ce5101e15b833307ed0fce07d83f2866f0ccc19b40bf8f96267c43880bf1a9d101621d827c88030bb42b743f5830216b40a38b1723110e1615b8f70865f0ecc56d42bf822a0e12102c69f104907b604d8301028a3a9a002ccfd0e1a12040058abb14ca28245cc83f503da1eb400241ed85861c3470e84730db60764148864b0b26022418187e71186354c0148abc800b273c53b80951412018c0058abb05862e6435f832f15ca2fe498c830306fa4acc7e48581028a213c44a88fb08ca001420181ed057e08148d243f5941233f453289cf00c6002c55d82c317321c34542828707ea0cbc5fc840114ee025456e830288031c3467e8a6500162aec161806307ea387423986db03b20a441818089197e1784549916917550fd6572832e87e70d8c125c28d04950fae0e1870f21090f9e15b8d4314d90f9634a8cda87b745bc17143d99eaa26ca1eacd8f0e12074473043cb992633c2001c00325e90f260f583b105fd0f1e4d08837132a2b941d98ec5079d0f063cd8779026f0f3409b83d2875f2dbc5d743ad8a5e14d44099231162e2de40a6817f178e12720b8c17107a50e961988e0886fb0b0c78a43738816173a1b7cef705510d8615b91a886bb060430c85ad028e472c879856e86af280403189c886ab00ec1804347806e14bc323867a868b449452180368687019c413885e86833b4c6fe8c9e867b27cc03189bc8677018c664433796962d6c2218b16865f247c45a8e3c865b298c1f38d44865709e46bd4289851237fa192c05d00ca2bb2190c829112d0be6311896305f22f3218fd2931e710c4637880150f990c3655d8a511552273c4f681e522250c2e42388b2860b11c429684ae85ef177c2a142e9a36214bc29a857d006d0b962a7883e85c7212c08f42db903e047a0c8c7c1163e2fe40c8414b99f2052a050c70901410a16341868505090af68b390b4857734842238a6c8563008c2238283209e15ca05ec0bd1096043c52642a996ce3252115ce891a4e2cb438987891831052e4048ef90e122d9c0a5822a853b1c4c29b87b08517144485a419b8e4e066a140c339229109f6007856e84f300d4018932684cf1ffc6ac82b50ab5098e03e8df884bf4be4646878b0a7109760f88a8a84a701fc8808026849f2fe47d94249874a1aea118c07b025d08be2d88574843b05b41978ba30f9d07fe2c58479217907f655d8a9f22ae2aa20eac31116ed047e3ad8759107d041e23c8477020e003c0ff90e2820f11e423b81fd043a2c44385870f020e49242c3862f0ae20d3c22386b31631041e23b81fd043a014c1b0811f0ae604842ed8106823f07f423c8477088e047c0ea421da11e054c02941fd88f207240fe83d502ae056c1e0858d0b2a363c0fc41ff801e15a40fe815702b616320fec037178e0a2c4c341d5804e074417a83e10286099c5cb92d70d9a392c3f841b9a492163208fc053023e03d417a86b3162106a60e48bea833f1efc4ca8ae5063600542e587fc832349342c04183925629a20bdcb1d04be06e20bbd33b03fa27820b3c74909ca392a0a8c7131461039e2db93548187030c2b640d7a15616a46c340d388b6486c45d87cc81a342ac79f40c386ae112a03cc0d700f2) (ReplayFast.packedGroup 6 0x29c59980ab03460e846ac41a3814e01ac2de806b014e2ccc093832304e6135a065cab1153e141458740a7814e156c03580cb015601fc0df849f004e049c19181f904561fa43fc81a326c626545728184834708ac0e5872d05664d8466b87b31b8a165c007824d08d600d401890b30afa1642053c07f019601ac0df8603093e009c2cb80c5038a029c1a482810e5a0acc9b081a3047a08a425184990f6a3bc42c5428189561ffa055c0ab19f212aa0dfc12721da032c4cf8871132a2b9402a87e9030628ec4e78fc714ed032e0358ae317da0a7a035c7e501960b046ac855b0c32049c19181bf00fa0a040bb83ab228e10743f48a930f923ca40bb899515ca28ec5588a9f1446061434a80a500d6063c58743ab8fd22ac454f8a77144627b42a58c5e837f032c1608d59037e0e8617a81c5080906fe1918127019618642ad82c103f20e846ac85670fd206fc1d58a3a837f006c5058477001e07141a48715037d101617a81cb09c10e86191812701961864139855a857b18cc53b42738f9626545fc8272854f1bec5284273939e2a4c10dcce914ed032e3f280ca81bb139c28340cb824e28ec06e80cb0fd248cc0f9c9cf14ee288c0f98c8a8197037451d81270646032c3f484bf083a086c647844d034e05dc3e7899712ae2a7c8fa8ab0843712842b78a93139e29dc9ae8a228197037409383a10196098c5288ab1155229dc4f686ef21b503768a580dd17da0a7c2ca856d04aa01fc5f68ea11d762e5c22381d106920bbc283821b1cfa182415e40dd824e452c51d832307421fa426b8f2915262a7c4e78a5114462ac434a816d0df635a4165821d132a267c4d08f5f06d60da4572894d106e02941e885b904e603743b681dd0eaa0c2c15343ab8f96265c4ce899512ce2b9454f89cf14a2288c5588aa91a9a1bec16583ab252616bc0f4898907631db442743a1815612ac5f885c7069201fc0d38b970e120c32117c07d045d09261d18395088e09242b94379880a009a117c441045d0c8e232812685030e8414043138626486c2564145830216b40a3405b956e049c5288ea9132a2fe4558854b0762051402d8773096e18f422b851d10f505160a2902280b7152c0938ea9132e1c041918adb10960b0c0f78e55104210dc1bc805b1db90d5e1aa8068865f0ec4197428b93920d5c1948fc0806700cc14542278d76052417a42258e1a11cc60841ff8a6214f458b82b5009a0ffa0bac225044e1cb400d415382ea0adc3dd8c8d173e13a40ad81530329042e38a82b71806427408591251b4a19240ff43d790120f5c8c783c30ffe12ec69e42e9a7160ba2305cd7f08321b2a0f8c5a10b49070e0e181f1044d06e62d09169052206e200bc1810b6e005a2d2d169252901be0378d908a57166c0a1870f1ab214aa276c6190b5a15b4236c4470551005e00b8db31b820fac8fc846d09d90e7e2d28db280f73aec03d80d087170e2c1c68eba8523168477f41ff8b42163209ac5a103fd046e1cf931480df04d439682b70522046c3c4806e864f0b5419384f48c13003c73c8987047a3aea141c8251231040640f8436801b00346e882830551021608080850b09080e10191528a7b14c429e80268c0f204c34684b907d22ca2109c8130a6e1c7c7b587bb04260aa2302c30b164d036e40980da8c031c24662431980220c6410843f9869a0fe22fdc5371651178e3908813056e05e46268dee8bbb2c5c29a867a81f303e40ca43a78d360e9a2edc53f0b19176620e8cea8ba7204c1b08721056e0b4400d8cd7052208a22e6cdbd1c8501b68a3843f0b36451c7ff84eb0b12258409081c900d9171e17882f5039e0d3a08ec709023a1ad2141c43d050517163908c208343151451240f79b1e1c249a081a11892009c07b8362893730440db8031010a09e41b141b7a24a06dc88c43f38e12050c26a8c2107e5087e38486b51b1e33f410f91d30936304210fc0350f12360436b41f783ca49720a1c70f1b5d032e67e826300fa032c10f82c10286140c0e486b303ee389a21bc751086d170e4048e0a84731a5411c81af03d2215a2e0c5f7182d03a648888cf1d7203a49a745bf8bd6343a2dec5970add16ee55989e70e0e292a2dcc52517ce171c33345b58bc2120a2d9c69b04f645aa2d7c69b0ef62d022d5cced1f29067e04d819e896b15144d38f9486270c5c18984b48b4f0b1458545a382fa14f4344447b8f7a11ea1a0c633068106463df81908b3f116c45d459989ca26aa2c9c5c50ca516262e2862a8b0b17143f8457d8b8a193a2bdc5c50c5915e62e286268013171400441058b8a0412265c5c5099504060808a8481fb03f454245758c1a2a122b2c611150903e607c8a848ab7183c54244c189822a122acc64d150915563228a848a83190c542453f8c822a1229ec60b150914ee3048a848a63181c54245298c0a2a12290c00d08ee304223dc7bf08f50d062f083408a3f17ac54a42f98dca0be228dc30f1d3d0c4618d8310865b17ac5d642178b8a0cb2011c023042d145e6c58a5e8a0f141c2a045158b362c52289c59b1839055638981548a1f14144d140138b52004a26ac72126e90e9626a88f0862b1c1c1d240b9862a02e2253c707167d039e07384a6816f02dc093439d90160e72037c71b00dd0c1638983048a1b1c34490409f8e1a027a285c5ad188d127e3108f048533))))) (q (q (q (ReplayFast.packedGroup 6 0x157c2ae8af91222064421181f483f3208c423832f15b6224c17f81e1037506462a28b5712222be42af882518a221dc09f409d813a062631b8ec50cc102764318adb013a0df207fccb3040a244a063c5e1015e15743198fb319423b8c06380fe82db17543a2835e82d71a6c0c841658f0642820afc50108e1002e3f2800b024d031e2f984da807f444c033400b89ae07e401f80c700161fa451d8a6515622a4c51185450bc22b24165899713122d5c55485d90ab900fe01f812680bf088c179403f94762b240058a65018e2a4c54f8ab10d2a07e44cb899d133e26845ab89111066259c4a6883709ae15142f088fd0346244c2ae855f084a00fc1618a08807f00fc5498a3b02ca17842a2879705aa017c7ee8caf0b9e094432f405f807e2a7c5498a3b0f2e0af431a805f15520c5c02a8a5102d613bc12489ed02be05b44e78339073d017e54f8a3b0f2e017c90d816b04b9017e52887970412273c0c4816d1232017a0b5c16b022a017c1e983cf122a09d4425425d94a21e5c124816d17be273a124c2490ccd06464cb8913133a259c4ca81911f3607bc18f4251896e149c0338861123509263ab8ae88467434421741f9818e07e2101c427083e080c41f422f836a151434a87cd11c2265c16382c912ae2d5c3ab86b11e8203ce2a285ed255103762a08794818f049c3f280c70aee03cc00587e91e5208bc26b8a3b14ca2ac45118aa9062e151416583a70d36262444387c313da30942308997116a234c0f482490d4e2fc4504836718ce037462a85a706b2119c119841b10c509269538a9e845f1fa479480c701e6002c26b8a3b14ca2ac45118545062e0b2c1178a9f1b1e33ac12881a7083a2824633836704b908be16583170d2a244c2308c25132e02240ec80e514a21c4c2398bab0c921dc2063c7e501e6092413980c70fd2002c5328a7715622aa434d822e84e714245f88312818f03cc12487e90016363c3848ceb034e107426b8a3b049a031a12ec927116a22f4466888716ca0d6435186a10aba08cc12dc5e9064909465f883d4818f3ca43e58a650f5a29dc5588a23132e26540f7854305962d5c5dc8e5515ca17b40638c6716060d541a1424d8a122d3c1894249801628ec5328a9f14ee2ac434a83170fd208be8c08a228277151462f40f3824e1f943f4822f150204ec00581f319c6092484085091476299455b8ab11552288c504869b21862b542a280f2849304ec5cd8a8083e7167438681f2845f2a0409d822f0a122e6c189422f824e1f9451d800b0fd23ca45588a65156e1eb453b8a230f960b2c4cb8995134215345ab81ef15ca20dc7ad903b0132040210ec53f0b1507ce2398ef2838b18c476a413b8fca04ea0dfc5451815068e2a28cd082772ac43f4800b053e2adc0d18a51024e2994754899d1a0e1c043a78a3b0ea2268441b899515ca259c4cb8bb914463ca418b82cb1a9a06fc4f6813b155216bc6bf90c31602152441f836b078d06fe18b8d4d05960a94792894f03c20f4428e8ad71d8a2b6a0d1ca51024e19543f4829f156e3aa44d08837132a2b944ce890510661dbc46e87730eea049c5118a3b1e520c5c1658d4d2076076436e914508a227b4152894f1c5607741e88f5d06d23b1450185f915b504ee093870f169e1adc7288a08824715349bf40e98bda29e2035c5bb229e4d22005c00b024d008e387825c801728ec00580e919f21fa4091800b01d204ec035802314a2288c8d38aa90e4201dc4cb8bb91c6a319a0c1c2c7089504ee03584e5001603a46c781a702461fa45868a22824701ac50440e9804607e206ec0ed2559030e2f38f528103207c09d400b80d6008c3f48a09024e28ec272908114462a7c0fc8a9308c6265c5dc8c670016135a02dc6fb07c9008e09387e900d642040118509141228ec51183670f96265c5dc82df00aa20ea011c619004616a402d88070a6e3c8434881230add016e09380230c32016c3f2882f053d016e3f2802300d6135c5718a09153e2adc5588a770dea1a5464c402380b61fa401180dd024d008e403861900d609542ca802301861ffc09480811e4206946c7852f1b09030e2ca86190ada201c061841514150376794806b0a121f2c7c7899480b7049c3f2861909ae03a402d85950ada01ac12a805500360d2c28487e9210228ec06e8e7d214642cc344858f22d2191c6c281a3030628220d1c6df0b764b9c99c4183a4a6288a02dc06b0a121f2c4ca8ae5141228ec53b805b263103a626b806b098a03a412a805500d6426428487e9239228ec840925281d313142848a09153e2ac453b86950586336a053ce991bf6368c12d406b8fca01aa041c997132a26844678ae517f220dc1e68a9f144629dc549808305960f1c1ac854b057a03a47af825108f501ae035839507461884053822f024e452c12484d7153e288c5288a7715620b2c37d854b0d2a3d7a065c7cf132a2fe45288a7708ae18f46ce40a78fca029a055c0ab1475029e03583951e520e8c1b281270646029c065849f0f9626545728183147632f44e740cb814e01ac1ca8f29074618841248365024e2a4c06589cf043a28ea065ca510df62a7a053c06b072a0e8c09380a7100e008c51d859503e502ae4e78a23191629da053c06b07461884124829e80d71f940358127014e01f42d88b33089a323c05581a70ae2107406540a780d6) (ReplayFast.packedGroup 6 0x20243968d7d00de2d9c14a404b80160e6c5f640338016013c40482b7009600cc39087e51fce016404b806f010202ba04bc00b10121732040c04f009600cc02c872100163f9c40482b71b7a0b440a591250286390c08d809680b3002c40487210fca0b44110809c8097002c404839b0666101c5bc87e9029a1ffc17781cb0c3e049402883d68067013c025803300b21f943f484d7152e02c4706812714122a7c4e78aa92102288c18786e30f9a265c5dc8913196631ac2a98757134208e404040b180160adc404833f00de002c2cd80b104ca135c3f48809231e15f41eb858b07fe2f6c3fd8e528163002c40483f707fa2d9c3fd8e530a06139c06087b71dfa30ba02cc0330096013c005880900b21f9454b806f1526049c54f8a5114ca49bc9a28ab11412049c28487cd0586265c4ab8b570eae2c743aa81af190217dc0cb8b0112250166019804b009e01643f280af80160adc39688091afa2d9c6c88cd70ffe3d1c149936480b3012c027800b1012049c5048a5114ca49bc4e78aa922e230041948063132e177c05740338096002c0278bb30162016430c859504aa15b4505803317b502c60058181067e16841ce836e80b3013c0058bb3009620240938a09153e29944e78aa900b20ca403192a70a76265c057cbb904e9027600582b71012335c7f382930a6a2d9c91082a880b328245288a6524de273c0df8aa88097013c04e805904561c5400585090fd2420415b8809024e282454f8a510df61f344cb90fb191a49ec27387ff06ca012a02cc09d009e1c5400582b71012016410484731afa2d9c04b91250f724cd42968036812f185472c84de80b3299404e81270016013c38a80591012025c7f385c3096644940a98a09153e2944558869507bd025e02c84d70a12025c54389c508ea27f204bc545012e02bc4fd85b513e502be284854505860f7c19e86ae813b013c005809d0c3243ec29a82a8813b299454f8127009e02bc0058bb300b207ec04e84d6815f042c00540a787760fea04ec5090a8a025c04e80a713e60cf416186ae814f151428486fb01ca10ac4cb895716ae07bc3aa855d07be17b40bd409d94020f7c52440979d1a1a5452486fb08560a2a02cc00b101238c2027c039024d012e5dc837105bd00e626b809713da0c6c027804b156e1c0c3e3899f129a2654572899d1066265c4888b5714ca2a0401c8a93001615142f080b51a02107404e8aa903ca1aec35a81a7091e2cac10680790542273c2e080b100b202cc18190650cce0b3429181f4813b002c1cd8a9314ca27b438180b500aa404c3e3899f129a17840578545063626545fc8ae5133a2414683899716ae1a9c1e286bf018e29dc11287e914a2288c29289ef19820b2c33386310c6e043c04e80ad014d027652889cf092e004421440979502002c04b8038809f2a0401c804b058207cc3f284d7139e2ac407689ed156e1c0c19887cf133e25344ce8967120a2a4c8e6804f14a2149400880c31be61d44248841d08061aec2b981a700aa094c8898baf099a077414340398072135a02ec43f01f900e601c80ad0fca2ac4504850915021a9c0258ab70fe601740808119234d01761618a9314ca151487a85e10f9601744cb8995133e2d5c72a81ef12262b945fc894d10420d04057809c82031f945588a0905861424540804b15262adc6b18a510e023aa44cb899d132a267c4b38ae5129a0404554891d13124a4c45b8d7f0b72154c7628418820328240258a93156e1f945408d6314a23aa44ca8bf905862ac44cb8e5512221fa4511823714ee0af42a58fa501323ae40f78100846f00e42958a808073135c02589cf1326012c5498a0915de265c5ab8f3314ca0b0c3f28ab11caa267c4a6899d12ce2a0455b8d6314a21c0429280c300722aa448e89891afe154c080403980962a4c55b87e515022824577899716ae3ccc5328d6314a2149438081fb132a0b0c5588e55133e2534572899d120a2ee428486bf0e1e33cc60786b71842107401c81a709262f6405980b10b720df418181ef064107ce005833507363cea0b6c3291d2904d642984f48097097454087e50fd2135c0258a65156e2ac45118aa90a8a1a6c37482cb1fb6244c4f6899719a603b6005809787364112025c00b10162a043f482812102282415984d704ba29942a28a230fca2ac455b81f30a1229443808fed0f9a1a843518997133a26545ab8bb9119e24444828ae501e6012c4f68d47026a08dc07683b702da134c2f4809715d904d65288ab7096e14742eb863109fa124400889cf030204d211bc101058e03bc11b83b506bd012e532870f22a2040402580390522273a025c2cb0a8a03bc046805900950b1e4278adb104a208c2f48af8856729dc0058a810fd2288c3f28ab1156e097453284d70502142450482b30f9a1c0c38089ed14a2001400bc33f002d0ace1658545132e267c5ab854d03de03cc080809910910a06540825d14ca2adc8a789ed0e060c6c3e689970502002c26b854503a237442ef8cba85033c9c0054275871e1ffa139c5451b59097630c800b04ba16542b6846d1501097626b800b0fca202c3f48a81049242041288a23156209742a58a7684bb14243e58997132a2b945fc8a09247a39543518a772632273c95983b5012a131c41280571d150946276800a8493116400542058a9623820c8c54516ae)) (q (ReplayFast.packedGroup 6 0x3ce2063caa91cee132416181e515fe330c0a082dd041a09643bd8416816b000c89680b481871db448940b78b2a02da060c5e5171d02d600180b5157a2adc26889b2816f1c5477f8783099e3fa4688911922d2423c2c640b5953e28242828003157a27b43a98ab100e21bb2058c8130e2602c429b8be2806705fc01940b38a6e1c4c1df40b18e2616a412291ff003244941828d65014f0abc01b409d8a8a03fa04bc57f136501961c185ff00ca3c62045c383171a045c76e408787023f82037c6e31551016e2ce85371b9a1a4433991688097012c3e3405980062af2027c7cb009733244cb40499026382a01cc53f12e100ce1c680a6801b1e0c409829c8017461c001c04f0016000c1cd80590072084c6e8861f056a074402482268007002c02c80030c320aa402c80390006094430c80330561000e027812700720164005821309ae1fa43f280330a1242040018a0f0a8a021c08e804b010201ba001c0030016016401c87e92102142410984d70fca00cc00680811412016c4f289d913ae278c377869b1fd9016e019803900160164109808110161fa40c0861d0c3e0ad41fd918f0752016c2d081f11a7a0a4c33490910b1a1b7c2344081823a3114675400d80b2002c001818100721fa484085090426135c3f28033001a0aa42048ef70c621684139804b00b627944eb89db2422278a02dc4d70fca2ac413989f11551012e384832a8007002c02c880b00721fa484085090426135c3f28033069a02043ff82a9009601bc0018a0f0a8a021a001c00b00b2202c01c8033069a02043ff83650fd2420428484d70fca000c4f289d113b226d42a2806300b50206005805910161fa430e861f073a0ad40bc867f01c20fda001c00b00b2202c01c87e92102142410984d70fca1a9c32a83c50ffe0aa4025806f14122ac4532854513e2271c5238707000501be02c800b00720aa429a880b0ffe1c247be87bb22d20fa4204405b8b4e249c34d809c809714d424e86071dee05e41f492030b2500e6093805900de00e4025805a80df049c54f8a09006602044f680330016016401c835d026a06d437e800b00b2202c30c87e90fca01bc50d86951e0e265c4ab8bb90d6210742b987ff00aa0d9465b406f80b20b140da800b0c32202c3ff836500de0b72040c7e5024e135c0198a9f13da28245588033064e0204532406f9772265c7834003858a018c2a28c5b0f9a17b42f48997133e2d5c5dc8e5510e215846a382e11d9a3a8c44088490006022c0b98bdc80b3016404b800b00de0924404804e80df135c0938097001601641cd8033078a00e43cb87e900de46241848a9f152627b42828e0d1446273c62f87cd0a96154c2a8899d132a267c53b883312ce2b944a68757016602c455483ed045629440088e4f03661812059c0970016152c53b8059073646244e787e9144600cc28289ed15262a7c03783090f2e0f14318863501660044528822b0b2e33dc28740b38aa2154c16580b305fe0c040f081dd01220ec2059c3b7076a2b3c20b913d104102c616581e520522bfc8b681630ef62b3c20b8821015f06b41064097824e00cc04b89ec813b17644f14097801600e440480590736016c3ff85df0fd21f9426b8033152629945588a230636151416589f11552363c384811d19d6072420e8c451822089422882bd0e8629da02dc7e90fca135c01989ed153e2994558813b1445016609380330072016400587e900b6052c67c908109ae142484489ed1c1a02dc5118aa914a21f344f8899d132a154c2a8896715ca077c41085af159e2bfa02dc7e90066016c84440879436274c4f88a1880b72a4c01c80590fca1fa484084d70a1200cc02d8d8f19d6069c20e89ed14ca2ac451185e10a8a326c04392770aba273c4cb86a10d46247c4948ca911d222fc5288d471cba29641218c51057a175a043c54516ae2ee40f78e550ac215746a3825a80b31fa484084d70a1200cc54f805914ee27b41028e0c80b301643f48a9f00664224284800b00721fa48408809006627b42828e0d144606d47838695132e26740ed8bb91066165c2cd8d3314a20d344e783651ba60a5c14a405989ae021c04b800b0a1200cc1e287f3153e29dc50489ed0a0a299478382c3036a17844cb827f00b22ee42168351070d025e04e8087007214240198a9f13da141453280971e0e17842a28f55132e49bc8a0409d8a1200e404e8737006643643cb87f30f9a265c5ab8bb9153e282453282c301e6068c119409d8066436404bca9f156228244f6822f14c9021e2848033150e277c4fd8a571bee020637e822e80df002c1cd88092312099a02dc327156227b48408a65155215144f8405984e600cc54f8a931412079c53289ed2102178484d8f068067013c01980590016013c01987211fce308440487e5056e36f416884d7012e02046be806f16ce132c3ff80af033615e4043912514aa048430a80528067013c01980b1013a016c53b409d80162ecc79a801b0139016e027800b01622ecc26b87e50a12049c54f8ab114a22824161805a8163013c0198081016229da037c00b101201ba058c033024e142402784d70fca152c0058809153e2a4c5588a09057a0b0c34a888b122623ac4cb92b30f9a01bc153409d801620241cd8b79080e0eb40bc8d3d1f990206005880907360ccc5bc84070fd205341eb800b056e) (q (ReplayFast.packedGroup 6 0x19f40da40878e12304c01b931b224a103c2894033824e06cc0038041005e00cc04380c903ce01645048a6514a217ac2a289cf1ec2316c51187070bc627b2064c64903ce05e401888130e1216840dc868b22a20202043c8130e12304c1a2403390261c2460983450b2a204c38481790c921a2c2c690ab0d6e055c92f402f824e01040d9803301b6032402c802f141101de2f58a64805f1a9c3cb8aa9147629dc528837b0a961bbc22d8077171a265c4ce8995134217bc2f88bb912ce2fe441b8b2f18ba18fc043884f15b600bc425882312ee047c1c08116810f0dec2d980871a55032601980c881e701d451d40ed8fda280206dc0330082001c5548059141228ec1bd80c914a21bbc3e48b8d132e177c2f58bb914ca16542b780550295032602c8a09147601040d98cf900eb39c453240338246010400381b3155228240198a7700ea178c4f686f10192294406ac59f0f9903262a580590a6e1c7c67c8a650bd609fc62d87cd083a273c4ca80e718662fe40e2407594ee152c02c8aa900ea294437787cd132e26744ca8b57106624144b38bf9165e317431f80c914ca17ac63081ab0b3e27b2064caa914ee294422d86550f2e03b406d89cf13da028e17e801103c609dc365407594ee152c02c871f19f2029c5328ab10bd61a6c03a8c611072247a03ac05919f229942f5871f0a6e29dc61981ab0b2614444f680e70de2107413f40339412016455481230082001c0d9807514a21bbc01983bd0342028c53289cf0bd63d5a019caa90366001c020812300ea29443778a0900b2204c0198a650bd615145db8c5b132e273c5ab8bb9030206ac1a380f320362be42ae89ed0cf2107c16183651d460b72019caa914a21bbc50488130b2a00cc064838b13da42ac0b382b51562035434d89cf03b645c433f899d1dde259c69a40db9026036c3f682b721be065c30d817f247205120cbc0db004e07342e94145856e1c8406d8813006e13542978dbf1e5903b640985ad01da06040a2801d21be06dc33c82b505d200da0aecb5706763e42090d0df07f1028e324817910261684051867b0d16057429a8121032d06863248179102616540a3868b198e37ba06ac81303023dc433c83fb006e45a41ee40c98b2a0e2c4098c2d0ade00dc1dd82af01aa0682019c59510261c8407682b703be30b4750856f006611f40d2407583ce1c7c40981af03e601d400c80c903ea437c1f1927a80eb06bc2ce8cf90e3e14dc40984af00ea11bc0cb8037055e00ca0fac8131866060433c916883e706bc2ce8cf91026036c15b8c91032e05fc9c5803283cf05e440985370c9216743474167a156165440987851dde14bc33480370482059c2c541df8b2a42ac15a80a70f761ecc6de8cd703be19fc78d829300360ff492f82290699077e85586b52682303c3dd8dbd249219a45ed859083b70d341ff41bf837e01620d7c59d0a6e204c3439169055e17ea020c041024d06ae40980db21be0d820d0c34d07ed048e02c8127037e2822088c8130e3e14dc05385fb02f2155415a853d0d1903de409853f1b9a17ec15a853c818f1bc437789d6818317145134007824e2a4c020800700b228240608a3a808301642248a08800f2a4c02c8797000e031c3e5899716ae29940208a08818f28940884007818e06cc00387091df233f4081811121be087c6078d8f18260eec72180f7035d044606391a68207028449b8d8e818f1e5c06387cb132e2d5c4d48a65028628246708a23144a3ccc02740cf83de048a063c1b3000e1c2477c84d50f96265c4ca8ae5141213440148a2321be303c6108ab907e603ec1d4811100a5001e003812680833ccc6644007800e06cc3538aa914ca0164549814314123b1c3e58e75171e288c4cb899516ae26a44b6810315ca1fdc13080cf00822ac434d811f1eee262446b890b160202742a381e905fe40d40a083b9005a1df411a40418f2e1cdc7f084dd03421572003c12703b601040038aa900b22a4c5048a3b13da0dec3788b8d0bca3722003c1db0366001c3e58aa914ee27b467c859f14a1001e5048577078a076c2ab81b30f2e2aa402c8a9313da1bc467c87c914a2265c4ce8995133e26a45dc883312ce2b944a68da703ce2ac434d85af22da132406382c316f606ac0ef898908aa011c00341eb8bca0f6a0f3c05915521bc43e489971352369c4cf894d132a2b944ce89050d4e1e5c39b857f05563f8426484d909ba393404484a7091618c44e784510b3616420edca0900b2076c0df87ed0f96265c4ce8995133e26a44b38ae5129a2aa45498ab114a2369c37782c3252616bc51281df8bca062417141db83661c8456641bf827a288a0dbd0ab0302051486f80270a1645e411841b586c6399479f41b38202049a001c003036d02160018084835f000c24d406d800601b20d1c0030b09066e0018588832f000c2bd418b800644320bdc003042d0116001804482e3000c4be416380063b820a9c0030a290536001818a8297000c2cc414380060a3a09dc00323d504de00184a8826b000c55a412580062a9a08ec003149d046e0018a9c8233000c4f5410b826e05c2080ca9f00b204040858a08822f244c59b845f0305043e6d181eb03f9042e00186e30f92265c0148af2820302d455440ed90260d840a290de814f204c3c287b10f6614bc05340e586fe0802070c2cf059a) (ReplayFast.packedGroup 6 0x15d47824009971a1794549400785aa00060938a0900b2005c00084e5000e06fc03a8a24800f036c015800109ca04040048cfd0aae005c1bd86a7000e01145288a770caa1c0475482c3171a022c6ad8995078e1d9457287631d6a336c065819303f100ae06d800109ca04040048cfd002e0dec003804514a2165438082c3171a061c76e4029956e294451187011d85005e0008a3a800b17bc2f8883f1c2e0012004c127000e000427281010d4e01645048aa9156e28ec37490c706f60b0c4ce899513420f1c5c68d5b0116341c4b38ae5106e1d941e487630012210c4118d7f11222b6c0dd81e509e63c92004cd490782044c4114005914a485a000c12700b2142400380870caa00041e280b5002e00a45048ab7139e27b43e58703132e267c4d48871001229940798b891102018c0028a508013001c55b8a09001229dc01489cf0f96265c4d48765133e21c44ca8bf9133a2414419801713da1c0c00080b5010e19541e28cfd14a21d8c01080cb19ba024c411888115b605cc14d8c391ba6015c16c8ea30a32336a014ca090052005c0048007156e29dc4f6854b131a1c0c03889970ec62d5c4d489110eca337400f882b121e21e40158a650bd63e447ca874d0a8604fc16b820f097a18f428f402b800e2adc00b89ed131a265c4d4876500521c0c3b18cdd105621e4421885d104626545fc8ae5133a20cc4888071001229dc2a580ad000202d42ab8cfd01960b0c4898cdf15b63c546c681e1013208340788ea300d2104476e87f50ba900a65048017000e2adc4f6870300e23722011c7ed0315005e5048017000202d40048007156e273c53b87cb132e26545dc8ae517f21d940028a51058602543808da106fa0084049876301962102010c57f23b5005e5048001001202d4043801703f6001c55b8a5114ee1c041618ea90116265c4ca891100522b945fc8765144600842a587630196336c0158823003e20fc487887519be2b6c78a80990e9a03c43fa8edf0ba900865ab801714a229dc01087ed0f5a2994558901b03da033a010c0170a52008c51340098a12282406d8009000202d40028a510e021f244cb802914461fb410340099412000404380b50486008406d8a510e020b0c3e487630116265c48880290eca288c00f882b121e21e40048a650a8a17ac680874d16d6083c09f84fb0a3d00261168009077600ea010ca09000e021c0008039016a168410e84770bb6492423c85a5004216ec20587c880430cfc38782ad038500262d0818119fa08b403d838b003a0eec2d28021047e00c41b18009020a48bc5b8406380c60ebc5ee401583ca265c4ca801512262b943bb819f060500ee2d0838b022d000602c8509000100b67fa85d101de207a000c00101b6039c3a680ec80030004554402b84e2356a000c02d01ce0d4408086a701b60f143748ad5132e26744ca89a9177224444b38ae50eca040c3b18cdd107e210c064890b14ee152c556818301fe430c489802b0b96000442181831056217c4238893104623640dd80c101aa0b8401d83571e2a0ee2064c0db0192039a015c54b005618fc0758eb081931fb493940c1908e210c449818321a61a7c19281bb05c100b6554808701ce040c2bb835101b60f143748ad50ec6265c4ce89951352341c419896715ca1d9466e80c113da13240f2882305860bfc46c88f902820ee446d802d1b1a160c36580c90875030656a8997135233743b2899515ca26744b38bb90ec6040435381fb10860b0c65980d1139e047c0608a64823f16841c5811e81a30b0c41186e901a2035208fc55703f61a9c05681170752211c41582c31126217c17f835703d206ec5ec41178b2a060419f924f00f5040e51280e681e71d943b1901d1045039e50480db01ce2b544cb80291445039e09e8a1881b7001c55b40d5908e210c44981bb20ae2092068c1e91afe0c0c04887788193121c3d040c18bd639d404e4087808a001e284800680cb0ddc7d840498bca295a020c71f0b2e0674222882f025612c4299819a80672a845378a4925a203544f2402fa52616bc00881ea800f0104024800700b2049c0798a08800f0104019804904e600bc0d98059024e282453b8a650bd6001c00289cf18c2294404a851b18b624a42c08873091205b2003c05914120104019804904e60b0c532812714ee01942f5812306a206cc01787090d7e001c0d5810313da2ac40438631186629443838ca91fda265c351875b0321021e4f680590586049c2f58087125a265c6f58d9d195202642288a510a6e039c20e8ca324ee247c35188e906e5021e2f582c3122238fc4894049806606cc017821f009206cc0178ef90066010400386a709aa042430d80c100b2049c5048a3b14ee273c26887cb171e0dec2a5809505862ac44cb89950bde07bc1e381d515ca2fe43ad8fc903f1012601781b31df200cc0038813009205e404381230bc60ef4090408790263be42d6808706c204b426a4087806233f43848d1d1b1d01260d9802f0066087c0178007224a0122019c1270366001c01780410066021c50487970f96265c02c815d14c9021e3848c131df233f42ca8eff010e00c432481f10b1a006c1a58157211e0fac0818d8f04f2071c85580d1004e068c09481b4810f1c246099125006e2c446248feb0206068c0438709051a4c6c7f586d71ef2363c3da81d304da)))) (q (q (ReplayFast.packedGroup 6 0x344402b409f8a7a155407c405780ae003c855926d1a5d00360008009010601e40a885370f96265c5ab800d066e006404f80010e264b747b58027162e25940bf80b1198a33ac6c7841d03920bac07a812f0bbe14f4139855d14c900360048083001a26ca058cbb30161029609880088107002406780cb014a1f2c4cb8b57010633ac068c41d2305020e3e589971352020c8e240a5819e002438984730db607643e5899515ca029451140cb801233f44d980cf0196002467e80838f96288c7948a9f14761d9c1b68083012d032e0658008819f002438980cf0f96265c0688a2301aa29dc549906114c903563e5899715262a7c53281430f5a4dda068c00100121c4c2398f551366387419b8e3a819f0004004871319fa01e40658a23139e29dc04a8a93153e26cc3e5899713521d044ca8ae520ca07643c184d10db227b43b3845103ba32ac2a78ed8819733f41ec40c59992297a053cb9b0001028e6158000813b17ac04cc5452005022e0258a5e81132874507876300dd00b622d8b2f0059018e5a7800080bb01e4000403b96ae15140f7875b146500b604980a2803b012c4df401380020cd40a9400980b2004c016800100260074004402d9552288c51d8ab70dd23b0a00ecaa914463ca416591bf17e227b200acbf10001004e02c80091552288c02e801d156e2b5437489970ec626a4488876523b61cdc0098a650bd615142fe86571216210c1658cb311ce027434f80ef005a13ec87b401395522adc56a804500ea27b4165801314ee152c00a40138002165473c8b970026022c247401d800201745118aa900121a9c3cb8bf113da1bc40318a650bd600ec409801d14ee1f34188859f0ede075c528401d93da079453285450132294400e8bb7132e26545ab8ae50aba419420e86bb0112069c0629113139d02661658a650a8a029c4f88ab080c700040048bf113da01745118aa90596018c53b809919f20fd452889cf0b3e32b204cca770a961bc454987c906223d7c4ca86c1049d018e0008aa917e227b40f282cb0de21e5c1e28063010e006402087c9237e26744ca83b5076e20cc482896715ca026483240c98ef20c1a02ec05d004102360008b17208901760008a2315520024353879717e227b437882cb00ba00ec0468a770f5a1f344cb859f131229440888ab0811b27b40f282cb0de21e5c1e280f714a200745db899d132a20cc482896715ca2bfc83283b5076e022406289cf011a444a062c00103020cd42d080e28133294455489ed03ca1bc44e7830d011b0c54046801104ae105c30584ff09ee124201dca6503ca0b2c3788a9302e21f248df8b8d133a267c1da83b706ee0dd44b3894d00763f8426c84dd0cbe34040af89b880771f244ce8967086a485401d91a080bb00045f8879700ba2aa44f681e505961bc454987c9237e26541da83b715ca2fe483280c514ee026492a898e818b2aa44f686f10f9226744828833152607941e28063002e273c528830d062a004412b90b1082d004e223802500260312063c4431ad503160008b970d76073c247405d8002204c294857f00ba01a487181c9088e2f4458d8b17056a09bc11e80c50a5e00dc2aa908a818b204c77780dd0d0d01a602e80c1018a0004223843f0d6601a2062c0010a521aec2b98253001e14d42608f0880bb0004294817f073201fc097857320260172060cb97000102d60b789e6815f031c523870713c5029e38f81e7014d022e000844504a60672043c0010b2a39e475d8025072e074440982b515a209bc9168b190c12094c8b486b70ad630b46cb87aa80eb0aec0004069801e2c62031c001066a166c05d4017800211140ce801704a5016e169881e8013016454f8009155229dc51186930dc60b2c3e489971226152c04b4057800216a40624009953e016402b8f2900122aa45328a2314761a4c371836d059612d43e48997132a268481288cf1f362b9441b87690ea60d641ad81331bc9015e54f80570caa00245548a6514461a4c37182cb0f9226cc3ae8767132e267455b8f9b122624142a2853f00b6018c528926f139e006c611807100d227b2038c001102626cc19982b7075a07fc529804680df001c7ca82bf1f2101a60d68fa7050637b2031c0010a7e204c0c083350b4207fc345405b800214fc4d988130b3a14dc0f3805b0d1e011c1f781fe80af2a7c3e5899515ca26744b38997135200245548a65008a2a4c51186930dc61d4c3cb87410ece0b2c3b4801f107e043c4898979090a2c02023c9b30f0a1eda004c059001243643e48997133a2654419896715ca2aa40c28a23153e27b4287875d078a0b2c34981e50ed22bfc08783031986244c1db84ff081a011c20b884f015e2092004c00900b1013600081cb038242ac1bc402b80020adc1fa83330b2a48c42038bef0a6a185c2008179185a46c478d8174801300ac00485951446025c3e48997132a26a44678ae515522a7c1658cb30ed21d7455b804d014a28ec0f4836d113e1d4c002404d80020fd415b80570ada42ac4d98397009a470a02bc0010dc61f244cb8957056e0ccc349841d0d6226cc0d38bb302ea023c0ec922d194e455a004c00900b100ee27f8ace8013288c04b8009005701bc54f4009953e1f244cb899515ca26744b3800906ea0ddc55480450d260b2c3cb87670ea6043c4898843108e1db44bb8484802f) (q (ReplayFast.packedGroup 6 0x294416582f8800b00045f88005003a000415b88131766006c1d6801300e100760008bf1056e0034002881300060c2403c83f5070a2c5c29885350972004e2aa8046801b000c09c8001000a1e5c001830917e2004c006802117664d1418e801c8043000400682b71026165473c804d005605d48c78bc702f2051c536400d8002300c1c2800d02b60f0c58b85350319004e0008bf1000a000c184853f001a2ecc00d8070801b00042ee8384800b000c09c8001000a2fc40068079268a1f1c4cb899d1352259c5288aa914462a4c53b8a9f08b61d0416586930d923d7c3b4876703d20b92006d2430005001600181390002288c0018bf1248602b403c800d268a1f1c4cb89a900ca00140038b5715522a7c0b8926f14ca1a4c3b48f9b0ac61d9c227400d80022fc404b40098e3e35e2002c0010b3629b47ff84eb228d000e02c8003000a00340108009001e265c4d4801314ca28bc7ca4013801215fc09d40098012001400981a3000a0084004801300061f2c4cb8995119e2b947948a231562299451d875b06da1d641658c9706b600ec4d48656807720ac0214029826e360c12f40218042000c006802880430024002803d0afe476c0008009000a0034384803700263be4013807f0aca15cc21f8a3901fa014c0668195263a30640ac9326801f000403587c8800700040078003078a00140068009229e16ec3e4899716ae26a40108a651f2a0984044803f0e6e1d3401d808a807f0004003800d000a00248a785bb0f92265c4d486570bd63e541308b570a8a26544888ab70ec63fd4485884313da294442e8d031f2232ec20f8203065a069c4128199007d00ee5258aab0076297a007c001000a016c004800d0006453c2dd87cd23b600040408073088e003c85581492685003e0008447083a26744198081001e2c6455b81a713da29444e784a70f3e374a007c001088e2c5c21f807f0ad2003c01381c922b60bbc1f883ef1c2101ce00090e30d6a1aec88090ab0ae615b4007825305d60bb426180728103000419a85ad01750086001802080e70a14784405b8006011201cca3d0e0e2762001c009001a001401c80130006068c02d406993da1c1c52840038012001438480390f96265c5ab8003006202645324003801a00e400480050e121f2c4cb8b5700261ad400180d080b71c2435a91e900b5000e00087090d6a47a460680351826304429080811c86000c04285590329016e38486b5006e204c300855502f2027c61a802680af001c3e4899716ae2e3415f8562807300240068005007200f600981a28073000477c8b170e1200dc013807f2026453c03485650ae60bc42b7843f066a03f425080530b0e3042009c709006e02847438164800b26cc8dc8039002615fc39b800d016205dc3e48997133a26544678bf9144628ec54f8a5114ee343c1b6854b0ed2082c00286970842114c1a985c9082500162f885ef107e016c0024039802615fc0068039016205dc01e8a3b0b7e299201eca0d141e336450b40398012004c2bf8737001a3ca401c81770f92265c4ca89a11352233c57288371476288c54f89ed06da1da401e82cb1bca22ac1ac827b03ba08ea01cc0010f061c5405b8f031a2213e409b87b3001e086410a82f2802746e400980090afe003401c804902ee1f344cb8b5714ca49bc0868a7680931e0c38a82b7213a350c3da890d099d00e6000800d001200e40bb8013078a15fc3e48995133e2b945fc8871009219541fa8a2314a227b453b89cf0a960b2c64e80950126004431e8baf1e2a02f2024c7c9133e25344ca8bf915ca2e942bf8a93153e179415e8d250ece288c53b876919ce198416581891bf500e6000871507cd004e2bf8013001a29942a285eb153e120c52840318bd60122009c009001a00c40bb8d0d0afe002400680310072004c0bb8797078a1f243fb8997133a09844198a9f144629444f689cf0ece0b2c1bb80111086211c4598b270d5606b40614039801a00242bf85df0bca2a4c00080310f0616541168f3f0ada023c3a482891e061b748948e1f001e139c78f90e080631c5415b80b7182634bc6a18538805300a451d400d801a04ec004808319fa00c42bf803904e601dc711841d019d00e600480830e1a11cc70e86db0f1e38e401ad14f000100c6004803500721f2c4cb8b57006229942a285eb202a26ca018c001006a0174006800913661c3419b8e230d6e110c21c81d10392009c03980fd00a6089405480311b021e4201cc0a5006b0034004857f006a00e402b8273156e020c711841d13da29943818fae810700348dc40578002003400491b90e1a28fa01cc001001a002419b91b8806b00340048cfd2371003600480cb001a020c05981a3001a002401a87cb132a2b940418039015500d60048083001a032c0598713006a26cc01bd2dd000100d600080830b6e00245ef800d019602cc02b85370e2626cc7b58ceb1b1e1434013841d039200dc13980350bbe033e3e5899716ae26a42ae87f7239e283a01ac00102fa088c344803505721ed4892908d01ea037c173812e806b00d40188592806f168c2aa8541224a4e4401b40b38a6e1c4c3c18d2f099e02cc98d81b081970004004914f136602c6268800880af0024041800d00ae04c400085370e2634bc06b826b04d20d2202bc009010633f44d980010a6e1c4c2d48f2b0f06) (ReplayFast.packedGroup 6 0x7455489cf156228ec34d901f25263e6c00082e30ef62d1c6bf845d05b500060058161076602e41e7836500aa0002011cf9506ca26ec0004019803200743e4899517f22b944ce89670042002c00a8a771552273c4f68ab122da07940fb9215029e038200cc01d001e1f244cf894d10e226744b380210016000c5328015000a00641a7802500560104011402b8b2a01bc2184025804a010c02f40239552273c4f68ab1152628ec52880e5005d003e3e4899517f22b94010800300ba003c2ab801d003e008c55489ed156229dc3d681e5029e05aa011c0030f2e0f1400787c90042017400e801f0052011c4ce89671066002c01180f714a22aa44f68ab1061a07948b685af034e1d6c18c804f082e01540488bae80472a4c010800300ba003c3cb83c50f92007400f899f129a26744b386a706a217d40118b8d0902098455489ed156207943ac91a1242a001c02b877b080605a41d2866680531f244cb89a916ae000c1a885eb0a8a3e54025886714fa005e26e8006801f0084001805d0f2e1f244ca8bf9133a259c482883314ca007c00b8a25005233e40078aa8805326545fc821a802f0084001805d003a007c532800b00321e5c043801713da01045288a9300221f244cf8871129a26744b380bf155200bc55840178042005c54980238042000c02e87c9078a294400f899d12ce20cc55489ed156200440f2916d0eb21d6c05f830b09e1007e00589ce80271514074400f801627b44e78a77005a2942005c0590026007c36f8005001e01140058029015a000c0248063049a1ad435b936f0b760a6420e84430872010c01f899700ca01c401380c502fa03ec381812f05ee2762009c01f008a00a400984e3014616ea00fc02b008a002c0018033009200d490d87c9132e26a448880530016486c00280030052003c011854b0eca1d8c3a68a6500ee007c7ca405380a601a4012804300cd01a603e90ab00fd00ae0158029007a1232015c00f0056002c0198a3b1552299417d8a76806700a455b402b80560124007800b0006028c90d80690e9a1fb40194069801e00a400589e7154629c40698a4a805701240078029000601ec01580a700d21aec02a841d0f8e265c4ce87ed16ae259c28b8d390ac1012601491b8807b4d24053800c801f012402280830486000c01e8029001600d490d800f132e244405685bb144a022c3b287630e9a01dc0428b8c809300a40248081001b003405a4081815a000c0058029008a020c512803d01161d8c3a6804924361f244cb891101022e34130808594ca151400f40818016486c0228655005202b42f585ef0be205343fa8a5f13b2125460d8765054a26844158837110a042a024c003005201140418a25007a02b404080a706ca4d24045874d0fda16ac52e401f815a2dac08a801f1086243c42e832d009101160148044810700a400187ed053d00062e3800081033ff4000407f8866000203ec27d000101ee131800080f3041c0004075a0260002039c965000101c6111800080df39e4000406d87260002035c155000101a6823800080cf0f840004007800e4352032c3910001017e7fd800080bb2d34000405b80fe0002029c07d0001014600381bc809f0bd4000404d85e20002024c00700cd011e1c4800080870744000403f83920002015c1cf000100a602c8003004200540058797015a00ac03489ed243629443e48029000a012c532803d14ee167c01f8aa88053002c01080150056010c38480370051010e000802b14a2002c010801500d2486c3e4899713da1e5c0568aa90b3e29dc0028cc900da299201fc0010e124b7403e8ef9072209f201ec0010b4201f48a3807b088e129201dc9d90de2296a015c00100422e6c00580032436028c3cb80ad144a013c532402180b2006e00e89b280170164000833500060e2400582f100aa3ff48b9801b000a01e42dd87c7132e2d5c7c88a64803b1fb4001401b8002002c19a800325b20e2417881a9044610f47fe9173015a1e5c02e8ceb015e0082005c0590002002c00e84e3000645cc1e280ad00f20014045801b1abd007602c800100160144262800322e629941e280ad000a022c00dc5eb0a8a131400183510dee1d746808997148a109c5ab89a90eca01ba005c01d0036002c00080030056006e000800322e60cd41c48051070a006c08d811d1ad2265c5ab803a80370004001917300a202b400d401d803a016201dc17b000900760008003003a00ae8b980ad00ba05dc3cb8021800a012c532401d8002000c8b98335071202b4028838500361f2c08d811d132e2d5c0bd8a248037299400e801b268900763cb804b000b2894001c003000a1192006c6e9222d00160068059000200748a7800523710076001805924860014010803b003a4d2401587c7132e26744ca8b571352259c5728bf91552288c53b87ad14ca294455b8ef5115a406c2fe87651046026c064402b800a000c015803b0612476c00085a1039e060404686bb09ce13ac21e868900be45a4123847e8077001446a4021805600140018013004100ae0028044804301d4010401d800200748224021863a058a00ec0c7162d006e02489b2800b000c002813880170c6c08c4005800a00d4268800a800b000c002846480270364000400580b20014006c139000500160019243000200145f8800d00f22aa45118a77153e))) (q (ReplayFast.packedGroup 4 0x1f2c4cb8a6519d62d5c441400f8036002400380010dbe002c0018cfd0b763be40098065009a003c1a7400d90ce045400b4009800e00d400d40078022000400381250dd21bc409a80150231001e0088001007a001c0088001001a02bc00086df0016000c01b8f6b00120194013834f00e5003600a8010800f0034000801100060174002803b0bd6151400383c506a21f2c5b58997003e01845ab89a910ce005c3fb400d8022000400c93491ac6003200cc0110002005467c80ae8027016c06040118036000408d86e3024900060008058801f000c02e87ed00250006000802108ca001e001800b00ba3752000c01d23b6001c00287c9004200044cb8b5714ca17ac2ec8866800f001c002801d00161f240108001133a20cc3538cfd001e00d48ef80e5139e27b455b8a51054a2fd43b18765002208440c7884311220142003c005003a0f1400c802500521d3400340298052297a003c7c9132e26a4005800306a22aac4e48a5d0ec6001a012c019078a00143cb802914c900660008021003a2ac48ec8003006a004e10f80470e1200dc77c802700b601d401a8c110a42092c03c80fb00d9003e00580030e12005477c8037069e0194013805b0099001e7ca8013000d000600e91db0032003c3e489a1106e267c438899d12ce265c4d480210016) (q (ReplayFast.packedGroup 3 0x2400d800700060f2c3e5899716ae02740024003801600246ea83c5000e000c1a887cb132e2d5c4d480050bd63e540068f90800f001c007800905460002003c013000e004400580091baa006c3e5899716ae26a401180048027001c008800b001237543cb800306a20f143e5899716ae26a400285eb0a8a33247c8855d1f2a018400b4011801e002401c8000800f004400086df0036001c01b8f6b004e000c032800900160d3c03580728023000436f801b000e00dc7b5802702120f14002801102a2003c139800b0012375400183510f96265c5ab89a914ca17ac2ae80171f29004600580091baa003c003801b0062) (ReplayFast.packedGroup 0 0x24e016400086df0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h63 h64 h91 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z955,Z4058,Z955,Z955⟩,Z1640,Z2351⟩,⟨⟨(R Z468 u66 66),Z3470,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2477⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1978 7),Z2664⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1499,(R (R Z2194 u44 44) u59 59),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4088,Z992,Z992⟩,Z1696,Z2372⟩,⟨⟨Z504,Z3514,Z504,Z504⟩,⟨Z1176,Z4153,Z1176,Z1176⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z668 70),Z3708,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1387,Z2022,Z2686⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2256,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,Z1730,Z2409⟩,⟨⟨Z554,Z3572,Z554,Z554⟩,(R Z1215 u72 72),Z1883,Z2606⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,(R Z2063 u72 72),(R u54 Z2710 54)⟩,⟨⟨Z873,Z4023,Z873,Z873⟩,(R (R Z1583 u91 91) u127 127),Z2274,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z434,Z3420,Z434,Z434⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4120,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1763,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z577,Z3615,Z577,Z577⟩,(R Z1293 u58 58),(R u70 Z1935 70),Z2648⟩,⟨⟨Z745,Z3784,Z745,Z745⟩,(R u125 Z1470 125),(R (R Z2141 u44 44) u58 58),(R u54 Z2766 54)⟩,⟨⟨(R u27 Z903 27),Z4041,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1623,Z2330,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R (R Z4062 u63 63) u127 127),Z964,Z964⟩,(R u1 Z1650 1),Z2358⟩,⟨⟨Z474,Z3483,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4141,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1809,Z2483⟩,⟨⟨Z633,Z3660,Z633,Z633⟩,Z1375,(R u71 Z1993 71),Z2674⟩,⟨⟨(R Z790 u72 72),Z3835,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1508,Z2214,Z2838⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4092,Z1000,Z1000⟩,Z1705,Z2378⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3522,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1187 u8 8),(R (R Z4157 u63 63) u127 127),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1847,(R u54 Z2547 54)⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R Z2035 u8 8),Z2690⟩,⟨⟨Z846,Z3874,Z846,Z846⟩,Z1534,Z2260,Z2895⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4108,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u66 66),Z2415⟩,⟨⟨Z558,Z3578,Z558,Z558⟩,(R u57 Z1226 57),(R Z1901 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3760,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1423 u91 91),(R u57 Z2074 57),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z880,Z4027,Z880,Z880⟩,Z1590,Z2278,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3432,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1095 70),Z4124,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2463⟩,⟨⟨Z590,Z3620,Z590,Z590⟩,Z1307,(R u70 Z1946 70),Z2652⟩,⟨⟨Z752,Z3791,Z752,Z752⟩,Z1483,Z2158,(R u54 Z2771 54)⟩,⟨⟨(R u27 Z913 27),Z4045,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1627,Z2334,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3309,Z161,Z161⟩,⟨Z976,Z4080,Z976,Z976⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨(R u27 Z480 27),Z3491,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4145,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1824 u44 44),Z2487⟩,⟨⟨(R u6 Z647 6),Z3680,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1379 27),(R u71 Z2002 71),Z2678⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R Z2221 u123 123),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4096,Z1004,Z1004⟩,(R Z1716 u2 2),Z2382⟩,⟨⟨Z529,Z3547,Z529,Z529⟩,⟨Z1200,(R (R Z4161 u63 63) u127 127),Z1200,Z1200⟩,Z1851,(R Z2565 u58 58)⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,Z1395,Z2048,Z2695⟩,⟨⟨Z856,Z3879,Z856,Z856⟩,(R u27 Z1539 27),Z2264,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),(R (R Z4112 u63 63) u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,(R Z2433 u127 127)⟩,⟨⟨Z563,Z3593,Z563,Z563⟩,(R u57 Z1234 57),(R u6 Z1912 6),Z2630⟩,⟨⟨(R u71 Z723 71),Z3764,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 Z2081 57),(R u54 Z2757 54)⟩,⟨⟨Z889,Z4032,Z889,Z889⟩,(R Z1612 u64 64),(R Z2299 u61 61),Z3095⟩⟩,⟨⟨⟨Z451,Z3437,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2469⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1962 7),Z2656⟩,⟨⟨(R Z761 u8 8),Z3816,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1487,(R (R Z2167 u105 105) u122 122),Z2807⟩,⟨⟨Z928,Z4050,Z928,Z928⟩,Z1631,Z2339,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3314 u127 127),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4084,Z982,Z982⟩,(R u65 Z1679 65),Z2367⟩,⟨⟨(R u27 Z490 27),Z3508,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,Z1829,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3691,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1383 27),Z2013,Z2682⟩,⟨⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,Z2252,(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z368,Z3341,Z368,Z368⟩,⟨Z1022,Z4100,Z1022,Z1022⟩,Z1722,Z2387⟩,⟨⟨(R Z550 u44 44),Z3566,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1210 u72 72),Z4165,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1869,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R Z2059 u72 72),(R u54 Z2701 54)⟩,⟨⟨(R Z866 u2 2),Z4018,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1558 u63 63),Z2268,Z2910⟩⟩,⟨⟨⟨Z425,Z3408,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2439⟩,⟨⟨Z569,Z3608,Z569,Z569⟩,Z1277,(R u54 (R u6 Z1921 6) 54),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u61 61),Z2124,(R u54 Z2761 54)⟩,⟨⟨Z898,Z4037,Z898,Z898⟩,Z1617,(R u125 Z2305 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4132,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1789,Z2473⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,(R u27 Z1330 27),(R u7 Z1971 7),Z2660⟩,⟨⟨Z775,Z3825,Z775,Z775⟩,Z1493,Z2185,Z2813⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4054,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1636,Z2343,(R u125 Z3187 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3302,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z957,Z4059,Z957,Z957⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨(R Z469 u66 66),Z3471,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2478⟩,⟨⟨(R Z627 u69 69),Z3654,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1346 27) u59 59),Z1979,Z2665⟩,⟨⟨(R Z786 u72 72),Z3830,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1500,(R (R Z2195 u44 44) u59 59),Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,(R (R Z4089 u63 63) u127 127),Z995,Z995⟩,Z1698,Z2374⟩,⟨⟨Z507,Z3515,Z507,Z507⟩,⟨Z1178,Z4154,Z1178,Z1178⟩,Z1838,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z670 70),Z3710,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1388,Z2025,Z2687⟩,⟨⟨(R u65 Z830 65),Z3866,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2257,Z2892⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1731,Z2410⟩,⟨⟨Z555,Z3574,Z555,Z555⟩,(R u57 (R u27 Z1220 27) 57),Z1884,Z2613⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,(R u57 Z2067 57),Z2712⟩,⟨⟨Z875,Z4024,Z875,Z875⟩,(R (R Z1586 u91 91) u127 127),Z2275,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z437,Z3424,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1768 u3 3),(R Z2459 u64 64)⟩,⟨⟨Z578,Z3616,Z578,Z578⟩,(R Z1294 u58 58),(R u70 Z1938 70),Z2649⟩,⟨⟨Z746,Z3786,Z746,Z746⟩,(R Z1475 u89 89),(R (R Z2143 u44 44) u58 58),(R u54 Z2767 54)⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1624,Z2331,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4077,Z972,Z972⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨Z475,Z3486,Z475,Z475⟩,⟨(R u71 Z1150 71),Z4142,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1820 u44 44),Z2484⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1376 27),(R u71 Z1994 71),Z2675⟩,⟨⟨(R Z791 u72 72),Z3837,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1509,(R (R Z2217 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,Z1707,Z2379⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3524,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,Z1848,(R u54 Z2548 54)⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,Z2038,Z2691⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,(R u27 Z1535 27),Z2261,Z2902⟩⟩,⟨⟨⟨Z391,Z3382,Z391,Z391⟩,⟨(R Z1053 u69 69),Z4109,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u66 66),Z2419⟩,⟨⟨Z559,Z3579,Z559,Z559⟩,(R u57 (R u27 Z1229 27) 57),(R Z1902 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3761,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1424 u91 91),(R u57 Z2076 57),(R u54 Z2754 54)⟩,⟨⟨Z882,Z4028,Z882,Z882⟩,Z1595,Z2281,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3433,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1097 70),Z4125,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2464⟩,⟨⟨Z593,Z3627,Z593,Z593⟩,Z1309,(R u70 Z1949 70),Z2653⟩,⟨⟨Z755,Z3792,Z755,Z755⟩,Z1484,Z2161,(R u54 Z2776 54)⟩,⟨⟨(R u27 Z916 27),Z4046,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1628,Z2335,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3310,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z977,Z4081,Z977,Z977⟩,Z1661,Z2363⟩,⟨⟨Z481,Z3495,Z481,Z481⟩,⟨(R u71 Z1156 71),(R (R Z4146 u63 63) u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1825 u44 44),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z648 6),Z3684,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1380 27),(R u71 Z2003 71),Z2679⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R (R Z2222 u105 105) u123 123),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4097,Z1013,Z1013⟩,(R Z1718 u2 2),Z2383⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,⟨Z1202,Z4162,Z1202,Z1202⟩,Z1857,Z2583⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,Z2049,Z2696⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,(R u27 Z1540 27),Z2265,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3388,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4113,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,(R Z2434 u127 127)⟩,⟨⟨Z564,Z3596,Z564,Z564⟩,(R u57 Z1235 57),(R u54 (R u6 Z1915 6) 54),Z2639⟩,⟨⟨(R u71 Z726 71),Z3773,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u57 Z2083 57),(R u54 Z2758 54)⟩,⟨⟨(R Z892 u66 66),Z4034,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1613 u64 64),(R Z2300 u61 61),Z3096⟩⟩,⟨⟨⟨Z453,Z3439,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,Z2470⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2657⟩,⟨⟨(R Z763 u8 8),Z3817,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1488,(R (R Z2168 u105 105) u122 122),Z2809⟩,⟨⟨Z931,Z4051,Z931,Z931⟩,Z1633,Z2340,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3315 u127 127),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4085,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),Z2368⟩,⟨⟨(R u27 Z493 27),Z3509,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1170,Z4150,Z1170,Z1170⟩,Z1830,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1384 27),Z2016,Z2683⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2253,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3351,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),(R (R Z4101 u63 63) u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2389⟩,⟨⟨(R Z551 u44 44),Z3568,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1212 u72 72),(R (R Z4166 u63 63) u127 127),(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1874 u5 5),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3737,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R Z2060 u72 72),(R u54 Z2703 54)⟩,⟨⟨(R Z868 u2 2),Z4019,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1562,Z2269,(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z427,Z3412,Z427,Z427⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4117,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1754,Z2444⟩,⟨⟨Z574,Z3610,Z574,Z574⟩,Z1286,(R u6 Z1923 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u61 61),Z2126,(R u54 Z2762 54)⟩,⟨⟨Z899,Z4038,Z899,Z899⟩,Z1618,(R u125 Z2312 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z460,Z3463,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),Z2474⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,(R u27 Z1336 27),(R u7 Z1973 7),Z2661⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,Z1494,Z2188,Z2818⟩,⟨⟨Z951,Z4055,Z951,Z951⟩,Z1637,Z2345,(R u125 Z3194 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,Z4060,Z961,Z961⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨(R Z472 u66 66),Z3472,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1144 71),(R (R Z4139 u63 63) u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2479⟩,⟨⟨(R Z628 u69 69),Z3656,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1988 71),Z2666⟩,⟨⟨(R Z787 u72 72),Z3831,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1502,Z2201,Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4090,Z998,Z998⟩,Z1701,Z2376⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,⟨Z1181,Z4155,Z1181,Z1181⟩,Z1839,Z2511⟩,⟨⟨(R u70 Z673 70),Z3712,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2028,Z2688⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3868,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2258,Z2893⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3376,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1733,Z2412⟩,⟨⟨Z556,Z3575,Z556,Z556⟩,(R u57 Z1223 57),Z1895,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u57 Z2070 57),Z2719⟩,⟨⟨Z876,Z4025,Z876,Z876⟩,Z1587,Z2276,Z3052⟩⟩,⟨⟨⟨Z440,Z3425,Z440,Z440⟩,⟨(R u70 Z1089 70),(R (R Z4122 u63 63) u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u3 3),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z579,Z3618,Z579,Z579⟩,(R Z1295 u58 58),(R u70 Z1940 70),Z2650⟩,⟨⟨Z749,Z3787,Z749,Z749⟩,Z1481,Z2154,(R u54 Z2768 54)⟩,⟨⟨(R u27 Z907 27),Z4043,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1625,Z2332,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z4078,Z973,Z973⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨(R u27 Z477 27),Z3488,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4143,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1821 u44 44),Z2485⟩,⟨⟨(R u6 Z642 6),Z3666,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1377 27),(R u71 Z1997 71),Z2676⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,Z1510,(R (R Z2219 u105 105) u123 123),Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3328,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4094,Z1002,Z1002⟩,Z1710,Z2380⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z1849,(R u54 Z2553 54)⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,Z2043,Z2692⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,Z1536,Z2262,Z2903⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4110,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u66 66),Z2421⟩,⟨⟨Z560,Z3589,Z560,Z560⟩,(R u57 (R u27 Z1231 27) 57),Z1905,Z2626⟩,⟨⟨(R u71 Z720 71),Z3762,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R u57 Z2078 57),(R u54 Z2755 54)⟩,⟨⟨Z884,Z4030,Z884,Z884⟩,(R Z1609 u64 64),Z2283,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z448,Z3434,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2465⟩,⟨⟨Z596,Z3629,Z596,Z596⟩,Z1312,(R Z1952 u118 118),Z2654⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,Z1485,(R (R Z2164 u105 105) u122 122),(R u54 Z2777 54)⟩,⟨⟨(R Z921 u3 3),(R (R Z4047 u63 63) u127 127),(R Z921 u3 3),(R Z921 u3 3)⟩,Z1629,Z2336,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3311 u127 127),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4082,Z978,Z978⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨(R u27 Z484 27),Z3501,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,Z1827,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z650 6),Z3689,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1381 27),(R u71 Z2004 71),Z2680⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2250,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1017,Z4098,Z1017,Z1017⟩,Z1720,Z2384⟩,⟨⟨Z539,Z3563,Z539,Z539⟩,⟨Z1204,Z4163,Z1204,Z1204⟩,Z1860,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,Z2051,Z2698⟩,⟨⟨Z860,Z4015,Z860,Z860⟩,(R u27 Z1545 27),Z2266,(R Z2908 u118 118)⟩⟩,⟨⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4114,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1749,Z2435⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,Z1269,(R u6 Z1918 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,Z2086,(R u54 Z2759 54)⟩,⟨⟨(R Z894 u66 66),Z4035,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1614,(R Z2301 u61 61),Z3097⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2471⟩,⟨⟨Z607,Z3641,Z607,Z607⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),Z2658⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,Z1490,(R Z2169 u122 122),Z2810⟩,⟨⟨Z937,Z4052,Z937,Z937⟩,Z1634,Z2341,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3317,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z988,Z4086,Z988,Z988⟩,Z1693,Z2369⟩,⟨⟨(R Z496 u3 3),Z3510,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1172,Z4151,Z1172,Z1172⟩,Z1831,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z664 70),Z3706,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1385 27),Z2017,Z2684⟩,⟨⟨Z814,Z3862,Z814,Z814⟩,Z1522,Z2254,(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1031,Z4102,Z1031,Z1031⟩,Z1725,Z2393⟩,⟨⟨(R Z552 u44 44),Z3569,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1213 u72 72),(R (R Z4167 u63 63) u127 127),(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1875 u5 5),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3739,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R Z2061 u72 72),(R u54 Z2706 54)⟩,⟨⟨(R Z870 u2 2),Z4020,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1563,Z2271,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z431,Z3415,Z431,Z431⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1758,Z2450⟩,⟨⟨Z575,Z3613,Z575,Z575⟩,(R Z1291 u58 58),(R u54 (R u6 Z1924 6) 54),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z735,Z3782,Z735,Z735⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58),(R u54 Z2764 54)⟩,⟨⟨(R u27 Z900 27),Z4039,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1619,(R Z2324 u105 105),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z463,Z3467,Z463,Z463⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),Z2475⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,(R u27 Z1339 27),(R u7 Z1976 7),Z2662⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,Z1496,(R (R Z2191 u44 44) u59 59),Z2819⟩,⟨⟨Z952,Z4056,Z952,Z952⟩,Z1638,Z2346,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3304,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z963,Z4061,Z963,Z963⟩,(R u1 Z1649 1),Z2357⟩,⟨⟨(R Z473 u66 66),Z3477,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1146 71),Z4140,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,Z2482⟩,⟨⟨(R Z630 u69 69),Z3658,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1991 71),Z2667⟩,⟨⟨(R Z789 u72 72),Z3833,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1505,Z2205,Z2836⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3323,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z999,Z4091,Z999,Z999⟩,Z1704,Z2377⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3521,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4156,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1846,Z2541⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R Z2034 u8 8),Z2689⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,Z1531,Z2259,Z2894⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4107,Z1043,Z1043⟩,Z1736,Z2413⟩,⟨⟨Z557,Z3577,Z557,Z557⟩,(R u57 Z1225 57),(R Z1900 u69 69),(R Z2616 u59 59)⟩,⟨⟨Z709,Z3759,Z709,Z709⟩,(R Z1422 u91 91),(R u57 Z2072 57),(R Z2726 u61 61)⟩,⟨⟨Z878,Z4026,Z878,Z878⟩,Z1589,Z2277,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3427,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1772 u3 3),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z580,Z3619,Z580,Z580⟩,Z1306,(R u70 Z1944 70),Z2651⟩,⟨⟨Z751,Z3789,Z751,Z751⟩,Z1482,Z2156,(R u54 Z2770 54)⟩,⟨⟨Z911,Z4044,Z911,Z911⟩,Z1626,Z2333,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3308,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z975,Z4079,Z975,Z975⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z478,Z3489,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4144,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u44 44),Z2486⟩,⟨⟨(R u6 Z644 6),Z3670,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1378 27),(R u71 Z2000 71),Z2677⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R (R Z2220 u105 105) u123 123),Z2845⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3331,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,(R Z1715 u2 2),Z2381⟩,⟨⟨Z528,Z3546,Z528,Z528⟩,⟨Z1198,Z4160,Z1198,Z1198⟩,Z1850,Z2557⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,Z1394,Z2045,Z2693⟩,⟨⟨Z854,Z3878,Z854,Z854⟩,Z1537,Z2263,Z2904⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,(R Z1744 u66 66),(R Z2432 u127 127)⟩,⟨⟨Z562,Z3591,Z562,Z562⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1909 6),Z2627⟩,⟨⟨(R u71 Z721 71),Z3763,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R u57 Z2080 57),(R u54 Z2756 54)⟩,⟨⟨Z886,(R (R Z4031 u63 63) u127 127),Z886,Z886⟩,(R Z1610 u64 64),(R Z2297 u61 61),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨Z450,Z3436,Z450,Z450⟩,⟨(R Z1105 u118 118),Z4127,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1777,Z2467⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2655⟩,⟨⟨(R Z760 u8 8),Z3806,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1486,(R (R Z2166 u105 105) u122 122),Z2806⟩,⟨⟨Z925,Z4049,Z925,Z925⟩,Z1630,Z2337,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3313 u127 127),Z187,Z187⟩,⟨Z979,Z4083,Z979,Z979⟩,(R u65 Z1673 65),Z2366⟩,⟨⟨(R u27 Z486 27),Z3505,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,Z1828,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3690,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1382 27),Z2011,Z2681⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2251,Z2859⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3339,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1019,Z4099,Z1019,Z1019⟩,Z1721,Z2386⟩,⟨⟨Z544,Z3564,Z544,Z544⟩,⟨Z1207,(R (R Z4164 u63 63) u127 127),Z1207,Z1207⟩,Z1866,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,Z2054,Z2700⟩,⟨⟨Z863,Z4016,Z863,Z863⟩,(R u27 Z1546 27),Z2267,(R Z2909 u118 118)⟩⟩,⟨⟨⟨Z424,Z3403,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4115,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2437⟩,⟨⟨Z566,Z3606,Z566,Z566⟩,Z1275,(R u6 Z1920 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,Z2117,(R u54 Z2760 54)⟩,⟨⟨(R Z896 u66 66),Z4036,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1616,(R Z2302 u61 61),Z3098⟩⟩,⟨⟨⟨Z457,Z3445,Z457,Z457⟩,⟨(R u7 Z1120 7),(R (R Z4131 u63 63) u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2472⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2659⟩,⟨⟨Z772,Z3824,Z772,Z772⟩,Z1491,Z2170,Z2812⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4053,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1635,Z2342,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3318,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z990,Z4087,Z990,Z990⟩,Z1695,Z2371⟩,⟨⟨Z501,Z3512,Z501,Z501⟩,⟨Z1174,(R (R Z4152 u63 63) u127 127),Z1174,Z1174⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1386,Z2019,Z2685⟩,⟨⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2255,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4103,Z1032,Z1032⟩,Z1727,Z2395⟩,⟨⟨(R Z553 u44 44),Z3570,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1214 u72 72),Z1880,Z2594⟩,⟨⟨(R u7 Z701 7),Z3746,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,(R Z2062 u72 72),(R u54 Z2707 54)⟩,⟨⟨Z872,Z4021,Z872,Z872⟩,(R (R Z1582 u91 91) u127 127),Z2273,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z433,Z3417,Z433,Z433⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4119,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1760,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z576,Z3614,Z576,Z576⟩,(R Z1292 u58 58),(R u54 (R u6 Z1925 6) 54),Z2647⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,(R Z1454 u61 61),(R (R Z2140 u44 44) u58 58),(R u54 Z2765 54)⟩,⟨⟨Z902,Z4040,Z902,Z902⟩,Z1620,Z2329,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z466,Z3469,Z466,Z466⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1798 u67 67),Z2476⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1977 7),Z2663⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,Z1497,(R (R Z2193 u44 44) u59 59),(R Z2830 u63 63)⟩,⟨⟨Z954,Z4057,Z954,Z954⟩,Z1639,Z2348,(R (R Z3210 u118 118) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
