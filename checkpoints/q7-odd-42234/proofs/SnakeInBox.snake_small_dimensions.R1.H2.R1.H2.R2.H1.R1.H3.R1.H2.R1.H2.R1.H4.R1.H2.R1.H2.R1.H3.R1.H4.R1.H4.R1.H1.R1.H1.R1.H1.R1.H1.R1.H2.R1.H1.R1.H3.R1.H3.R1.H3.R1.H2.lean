import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2471442 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16980599019) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 11275378728) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 6241820701)) (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 15369543875) (lf 128108474425541)) (node (node (lf 7822122132367603810436) (lf 3178813) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 138551351017536) (lf 3959857203) (lf 3959857203)) (lf 6241755211) (lf 1925227)) (node (node (lf 2214830101) (lf 3391845) (lf 2214830101) (lf 2214830101)) (lf 11511308769138242289688) (lf 1531274456545771540) (lf 925775))) (node (node (node (lf 1597587) (lf 141304224653533) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 15704563818) (lf 99517413531813) (lf 99517413531813)) (lf 483359) (lf 1135028616763637916)) (node (node (lf 401425) (lf 3490073) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 7047274567)) (node (node (lf 31337759301653) (lf 3195205) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538930286643) (lf 131956697071716) (lf 33538930286643) (lf 33538930286643)) (lf 15906480325) (lf 9224435015574619766954)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 188021991850006) (lf 132507057660081))) (node (node (node (lf 581639) (lf 141303889133760) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 12080701492) (lf 11745435815) (lf 11745435815)) (lf 1153027620096901296) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3211559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 15638143113) (lf 66527500755045)) (node (node (lf 101715094446217) (lf 3375445) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740181) (lf 999913480378728646) (lf 68727060930605)) (node (node (lf 2214846489) (lf 3473779) (lf 2214846489) (lf 2214846489)) (lf 102816351084699) (lf 12765561280206010400794) (lf 2023603))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 16107233392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161584323) (lf 1876069)) (node (node (lf 46731190542357) (lf 3162419) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333661712) (lf 105565599039546) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 120410416455883) (lf 16175145191)) (node (node (lf 120407194837147) (lf 3539291) (lf 120407194837147) (lf 120407194837147)) (lf 135252279705750) (lf 680003) (lf 132507057823949)) (node (node (lf 3422855203) (lf 3441021) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 9224371956933029675162) (lf 206716307046456)))) (node (node (node (node (lf 548871) (lf 16846250171) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 12483338298) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 68725718556701)) (node (node (lf 1433745) (lf 3195157) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 15302008932) (lf 102816082665643) (lf 102816082665643)) (lf 14295867589) (lf 130307766132933)) (node (node (lf 1677910035) (lf 3211583) (lf 1677910035) (lf 1677910035)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 7315529805) (lf 59930565173323)) (node (node (lf 6241361941) (lf 3539301) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 121510330785941) (lf 1648379043383132238))) (node (node (node (lf 73733) (lf 1153060609606910172) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 16644087928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362575921) (lf 14967062686)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 14564253893) (lf 13208337187768711561254)) (node (node (lf 31338296188949) (lf 3211591) (lf 31338296188949) (lf 31338296188949)) (node (lf 33538661834773) (lf 131956831289446) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 68727060930667)) (node (node (lf 270367) (lf 3162479) (lf 270367) (lf 270367)) (lf 136901614182553) (lf 188021991850006) (lf 1153054011597586608))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 12886007872) (lf 127005338427555) (lf 127005338427555)) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 14161191059) (lf 3408169) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (lf 1044953874094915720) (lf 66528037642341)) (node (node (lf 7969822186296669536392) (lf 3490133) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 12396716465226540220432) (lf 110016824881924623630434348)) (node (node (lf 4362346525) (lf 3375481) (lf 4362346525) (lf 4362346525)) (lf 1126003273486385306) (lf 138003676373211) (lf 1859795))) (node (node (node (lf 1417361) (lf 3227913) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 16912539772) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 59930162520133)) (node (node (lf 83418980732527781374738436) (lf 3391797) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 126456320278586) (lf 106114751783081) (lf 106114751783081)) (lf 129207314784459) (lf 15638257833)) (node (node (lf 102815008776339) (lf 3318163) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14698586323) (lf 139104127590605)) (node (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 1810525) (lf 136905775456441)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792364093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 14228168788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 121510733455517)) (node (node (lf 1695879) (lf 3211543) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 87421443301523) (lf 3408193) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 130307900334283)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 119311307415701) (lf 7584194609))) (node (node (node (lf 1122437) (lf 1153060608667254972) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208974138999439392) (lf 193520221159456)) (node (node (lf 1812111379) (lf 3244321) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (lf 14564253833) (lf 1108013067185963206)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638464533) (lf 136355146301546) (lf 31339638464533) (lf 31339638464533)) (lf 647243) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3342703) (lf 10805829787) (lf 10805829787)) (lf 4094124075) (lf 16711884953) (lf 9445818463007429755056))) (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 14630838362) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 15369789635)) (node (node (lf 14161240211) (lf 3162411) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 50032947060803) (lf 13282196226605860044900)) (node (node (lf 50029725442067) (lf 3424599) (lf 50029725442067) (lf 50029725442067)) (lf 828761849185206420) (lf 1080978823360118928) (lf 132507057873101)) (node (node (lf 106113677910169) (lf 3473785) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 121510733373595) (lf 16712130791))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 11275477032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 57731139018789)) (node (node (lf 99516339626131) (lf 3522869) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 16712016101)) (node (node (lf 837756402579759250) (lf 3473761) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 14698569875) (lf 8855504637150434525356)) (node (node (lf 15235063971) (lf 1106053) (lf 15235063971) (lf 15235063971)) (lf 95509714816837451367415836) (lf 6241869853) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 15301910628) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3375385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 16644186232) (lf 129205167022243) (lf 129205167022243)) (lf 6912860231) (lf 1062977070777794724)) (node (node (lf 711652314142883974) (lf 3522881) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466515) (lf 136354072559706) (lf 1466515) (lf 1466515)) (lf 14027432133) (lf 1126029664987136202)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (lf 106115288703129) (lf 972894631594852500) (lf 141303419347177))) (node (node (node (lf 1105927) (lf 141303956250817) (lf 1105927) (lf 1105927)) (node (lf 1324114368157466630) (lf 10201653272) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 141300197728417) (lf 6913040483)) (node (node (lf 3422740499) (lf 3457315) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 102265856147496) (lf 11611234469) (lf 11611234469)) (lf 14564237449) (lf 1108013067185733798)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363446580124630417428) (lf 138555109113976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966989007) (lf 68727060930661)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 15436144742) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 15504007331)) (node (node (lf 46730922074131) (lf 3457325) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695672361) (lf 128654940913716) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3359067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416508055) (lf 5704933443) (lf 130307900350637)) (node (node (lf 864779649611399312) (lf 3219847) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570860085) (lf 122610245001371) (lf 25233924200))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918561476612) (lf 13134550210374361710628)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855234388183685070992) (lf 126456722931776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398212802) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3195235) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 51132995624981) (lf 7584178279)) (node (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 139101174472891) (lf 68725718605901) (lf 1153058410315055288))))) (node (node (node (node (node (lf 286725) (lf 16980599003) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 12080021509) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 8389369933)) (node (node (lf 647199) (lf 3326223) (lf 647199) (lf 647199)) (node (lf 1342104577746755618) (lf 14630469649) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 7315742819)) (node (node (lf 4093911069) (lf 3424613) (lf 4093911069) (lf 4093911069)) (lf 12953526453) (lf 1531270608053633044) (lf 876647))) (node (node (node (lf 1597603) (lf 141304224653501) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 16107044869) (lf 125905692598437) (lf 125905692598437)) (lf 174826644258846) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3522841) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 6913024071)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638579237) (lf 136354743648356) (lf 31339638579237) (lf 31339638579237)) (lf 15906611405) (lf 1126029114627145898)) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 22951903254) (lf 141303419314353))) (node (node (node (lf 1122439) (lf 3162371) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12482723847) (lf 127005338443943) (lf 127005338443943)) (lf 1153027620096901280) (lf 6913024067)) (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 1044953874766020804) (lf 57731273498665)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995733) (lf 1712209) (lf 68726792429645)) (node (node (lf 4362346527) (lf 3506547) (lf 4362346527) (lf 4362346527)) (lf 846779546229620890) (lf 1558295504352788506) (lf 2056419))) (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 16643981319) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 59930430972003)) (node (node (lf 46732801155093) (lf 3277107) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 116560715481146) (lf 97318524526761) (lf 97318524526761)) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 1107986675349635222) (lf 679955) (lf 132507057823917)) (node (node (lf 6644080675) (lf 3473789) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 9224371956933029609626) (lf 141303956300009)))) (node (node (node (node (lf 286739) (lf 16846119099) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 12885426181) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472877) (lf 105181121517887267174711324)) (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 15369609413) (lf 130307766132901)) (node (node (lf 2080579607) (lf 3277119) (lf 2080579607) (lf 2080579607)) (node (lf 11289668610479358230546) (lf 131955623329876) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241755205) (lf 59930565173291)) (node (node (lf 6241624093) (lf 3359079) (lf 6241624093) (lf 6241624093)) (lf 12953526441) (lf 117112149942421) (lf 1974385))) (node (node (node (lf 172037) (lf 1153060609606910140) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 16912449541) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362575905) (lf 14966964382)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 15637995717) (lf 135805324288167)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 29140480991253) (lf 136354877866086) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 62129722712141)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (lf 9150449853405299277976) (lf 16711885013) (lf 1085497268139327664))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 14227767303) (lf 15503515811) (lf 15503515811)) (lf 1597507) (lf 106993846205060452603936802)) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874766020744) (lf 62129454227497)) (node (node (lf 7969822190145161576584) (lf 3539285) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 6936804533563976614036) (lf 14027448525) (lf 110016824881924623227781164)) (node (node (lf 4362346521) (lf 3408249) (lf 4362346521) (lf 4362346521)) (lf 9224218816401005428890) (lf 122610379350171) (lf 1859763))) (node (node (node (lf 1679505) (lf 3326217) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 10200743953) (lf 128104984289445) (lf 128104984289445)) (lf 14161633475) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849705) (lf 128655343566906) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 14295916739) (lf 139104127590573)) (node (node (lf 87650737709102135901454371) (lf 57349) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 6241869909) (lf 136905775325369)))) (node (node (node (node (lf 1204357) (lf 208915598770268) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 14630469637) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7084401006900703232156) (lf 139103053766861)) (node (node (lf 1433759) (lf 3227927) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 16107044881) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 10268893331) (lf 3440961) (lf 10268893331) (lf 10268893331)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 130307900334251)) (node (node (lf 14832345243) (lf 3178857) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 121510330671253) (lf 7584161873))) (node (node (node (lf 1220741) (lf 141304224751857) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 141300197728441) (lf 23622975520)) (node (node (lf 3422724115) (lf 3277089) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (lf 14564335813) (lf 1108013067185963174)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 647239) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3408241) (lf 10805829783) (lf 10805829783)) (lf 4094124059) (lf 136354006204568) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3293443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 6644342851) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768768688294) (lf 119858847760436) (lf 96768768688294) (lf 96768768688294)) (lf 58829979623499) (lf 13282160193960349040680)) (node (node (lf 50031738724379) (lf 3473751) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 1728595) (lf 132507057873069)) (node (node (lf 106113677893785) (lf 3506553) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 138003542139035) (lf 2040055))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 12080021521) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 59930162274341)) (node (node (lf 117108525670547) (lf 3178809) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3490145) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 981901281160872082) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 51133398294605) (lf 136904835801273)))) (node (node (node (node (lf 1335431) (lf 1711436585126035516) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 15435874309) (lf 99517413499043) (lf 99517413499043)) (lf 4362559519) (lf 1135028616763703500)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 16912449553) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106338197510) (lf 1892455)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 1126029664987136170)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 990909030104334484) (lf 132507057856689))) (node (node (node (lf 73735) (lf 141304157634800) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695665) (lf 7181475939)) (node (node (lf 5570224147) (lf 3522851) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (lf 15637979273) (lf 1108012517094375590)) (node (node (lf 119307817394327) (lf 3211601) (lf 119307817394327) (lf 119307817394327)) (lf 11363464594523139899412) (lf 13893198023) (lf 62129722662989)) (node (node (lf 14966579351) (lf 3359091) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 1558296054712647754) (lf 2056439))) (node (node (node (lf 237573) (lf 3449251) (lf 237573) (lf 237573)) (node (lf 89464347790445215167578120) (lf 15704342535) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 46731190509587) (lf 3178801) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 10404368998033204142098) (lf 3391835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16577257623) (lf 5704933395) (lf 139104127639757)) (node (node (lf 1335331) (lf 3375485) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 120410684874907) (lf 206716307046456))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 12885426193) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 13134568224772871192612)) (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 128655746220096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 16175145129)) (node (node (lf 1946378261) (lf 3228003) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 46734814781461) (lf 925803)) (node (node (lf 15235113123) (lf 10200743941) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 68725718605853) (lf 1121531562716496056))))) (node (node (node (node (node (lf 155655) (lf 16980598971) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 12080685108) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138605) (lf 8389369885)) (node (node (lf 1216014782356914182) (lf 3391763) (lf 1216014782356914182) (lf 1216014782356914182)) (node (lf 1342130966025822242) (lf 14630920282) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 125907840311491) (lf 130307497681093)) (node (node (lf 7822230220957885309060) (lf 3309885) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 7315742795)) (node (node (lf 6241394717) (lf 3457381) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 12544200348022960848916) (lf 876623))) (node (node (node (lf 873787397950718084) (lf 141304224522429) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 16107217008) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 1135028616360984732)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 105563317338136) (lf 3020251173) (lf 3020251173)) (lf 1035941177349128326) (lf 6913024039)) (node (node (lf 31338296188951) (lf 3342661) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638579221) (lf 138553766936676) (lf 31339638579221) (lf 31339638579221)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 136902151184553) (lf 188021991850006) (lf 141303419117745))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 12483354682) (lf 15503532199) (lf 15503532199)) (lf 1153027620096835744) (lf 6913024035)) (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 972891882010476680) (lf 66528037642343)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 7583965263) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 3539315) (lf 35736342732825) (lf 35736342732825)) (lf 1126003273486450858) (lf 122610379350227) (lf 2056403))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 16644104312) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 57731139264581)) (node (node (lf 46732801187861) (lf 3309875) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 120410282221763) (lf 16712016103)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 135252279607446) (lf 6107586627) (lf 139104396091597)) (node (node (lf 2886000675) (lf 3506557) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 9224362949183415074970) (lf 141303956299961)))) (node (node (node (node (lf 548883) (lf 1135045110511911098) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 12885991488) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472861) (lf 121510733455565)) (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 128108474179749)) (node (node (lf 2080563219) (lf 3309887) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 136353669906516) (lf 1482931) (lf 1482931)) (lf 7315497029) (lf 7181459531)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 121510599237829) (lf 7584194665))) (node (node (node (lf 303109) (lf 1153060609606779068) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 16912523388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362543137) (lf 23623073872)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 14564335815) (lf 128108608413863)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286629) (lf 138553901154406) (lf 33538930286629) (lf 33538930286629)) (lf 663631) (lf 62129722712109)) (node (node (lf 253979) (lf 3285391) (lf 253979) (lf 253979)) (lf 1531963) (lf 14564368537) (lf 1153054011597390000))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 14228185172) (lf 15503581351) (lf 15503581351)) (lf 4765294659) (lf 15504023779)) (node (node (lf 14161207443) (lf 3457321) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 1044953874766004360) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 3359063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571364) (lf 16174948559) (lf 132507057873125)) (node (node (lf 87045020344130017658339344) (lf 3424633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1126002723126591642) (lf 121510733439179) (lf 1728691))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 10201735192) (lf 101716705222793) (lf 101716705222793)) (lf 8338874188302428700867) (lf 55531981545509)) (node (node (lf 99516071190675) (lf 3473717) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 131953878499386) (lf 132504104607919) (lf 132504104607919)) (lf 129206509461699) (lf 16175145189)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 14295916691) (lf 9298240007368016167116)) (node (node (lf 11208532131) (lf 1105925) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 6241869901) (lf 141303956185305)))) (node (node (node (node (lf 1335429) (lf 208915598770236) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 14630821978) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 139103053766813)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 16107315312) (lf 129204361715875) (lf 129204361715875)) (lf 5302181955) (lf 1044961022799544484)) (node (node (lf 10671562903) (lf 3473729) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 128657491050586) (lf 1532083) (lf 1532083)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3309929) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 990910679573217476) (lf 7583965233))) (node (node (node (lf 1351813) (lf 141304224751809) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 1187975) (lf 56627600613411) (lf 56627600613411)) (lf 106115557105825) (lf 193520221159456)) (node (node (lf 5570207763) (lf 3293473) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 138548666662936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15638077637) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 3260747) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448523) (lf 68726792478797)) (node (node (lf 14966595743) (lf 3441009) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 1794139) (lf 811059))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 57727649128457) (lf 15301927012) (lf 57727649128457) (lf 57727649128457)) (lf 5033746499) (lf 15772475619)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 13282196226605860044840)) (node (node (lf 50031738740763) (lf 3490135) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 696403) (lf 139104127639781)) (node (node (lf 725166411895472272) (lf 3539321) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 122610245066955) (lf 2023655))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 12080783412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 13134568226422340206660)) (node (node (lf 117110136283283) (lf 3211577) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 119859653066816) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 15638241449)) (node (node (lf 981886983818403986) (lf 3514795) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119897) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 68725718605909) (lf 1153058410315186392)))) (node (node (node (node (lf 1597575) (lf 141304224768221) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 15436128358) (lf 125905692565667) (lf 125905692565667)) (lf 532539) (lf 995415378645057692)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 16912621692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893165251) (lf 7047274595)) (node (node (lf 18143619768341) (lf 3457347) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 126459138850916) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 990910679573102740) (lf 141303419347153))) (node (node (node (lf 188423) (lf 141304157634752) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 11275395112) (lf 11342766243) (lf 11342766243)) (lf 141300197630113) (lf 6778806339)) (node (node (lf 3422773267) (lf 3227941) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 116559507521576) (lf 15906218155) (lf 15906218155)) (lf 15638143185) (lf 1908841)) (node (node (lf 119309428007063) (lf 3260753) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 14966972619) (lf 62129722662957)) (node (node (lf 999887088878043286) (lf 3391859) (lf 999887088878043286) (lf 999887088878043286)) (lf 103916399648923) (lf 1558296054712647706) (lf 2023651))) (node (node (node (lf 368645) (lf 3482023) (lf 368645) (lf 368645)) (node (lf 89464347826474012186542088) (lf 15704580202) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13356277955) (lf 15772442787)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 136351522422836) (lf 62126769446953) (lf 62126769446953)) (lf 12175328519692063703115) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 3440987) (lf 87421711769747) (lf 87421711769747)) (lf 101167016493206) (lf 6107586627) (lf 139104127639725)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 9224371956933029675210) (lf 25233924152))) (node (node (node (lf 647185) (lf 3244303) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 12886089792) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 13134568226422339960868)) (node (node (lf 117110136348821) (lf 3506491) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497287824) (lf 131954281152576) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436448843) (lf 16712016041)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 51132995510293) (lf 925799)) (node (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 6241820749) (lf 9445854497302006923448))))) (node (node (node (node (node (lf 286727) (lf 16846250203) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 12482723845) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138589) (lf 68725718556749)) (node (node (lf 1302673) (lf 3178773) (lf 1302673) (lf 1302673)) (node (lf 1342130966965354539) (lf 15301640209) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 125908377182403) (lf 125909316706469)) (node (node (lf 1237015) (lf 3162431) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (lf 6241787981) (lf 7315742763)) (node (node (lf 4093878293) (lf 3506533) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 1531274456545656852) (lf 843855))) (node (node (node (lf 1089541) (lf 139104127525053) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 16643981317) (lf 125906229502117) (lf 125906229502117)) (lf 4362575929) (lf 14967062734)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 14027382981) (lf 6912794663)) (node (node (lf 18143619751945) (lf 3162439) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834789) (lf 128658296356966) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 62129722712165)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 22951804950) (lf 1153054011597586640))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 12885426183) (lf 11745419427) (lf 11745419427)) (lf 1153027619828400288) (lf 7181459523)) (node (node (lf 12013707411) (lf 3375401) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 1044949476048404616) (lf 66527500754985)) (node (node (lf 7969714099905612644488) (lf 3473749) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 7583965261) (lf 110016382146554406048989228)) (node (node (lf 2214830105) (lf 3252619) (lf 2214830105) (lf 2214830105)) (lf 1126003273486450842) (lf 122610379350219) (lf 2056371))) (node (node (node (lf 1286289) (lf 3211529) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 16912449543) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 57731139264549)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 125356808634426) (lf 132503030849709) (lf 132503030849709)) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (lf 135251876954262) (lf 6107586579) (lf 139104396091565)) (node (node (lf 6644097059) (lf 3539325) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 9224371956382669815962) (lf 136905775456473)))) (node (node (node (node (lf 548899) (lf 2072701) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 14227767301) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 139103053766869)) (node (node (lf 1433735) (lf 3162391) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 10256524826167014998022) (lf 3350935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 138552693194836) (lf 12550840499) (lf 12550840499)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 16711688377) (lf 121510599237781) (lf 7584194641))) (node (node (node (lf 565253) (lf 1139548160517701820) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362477601) (lf 23623073824)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 15638143175) (lf 127008828350631)) (node (node (lf 10330428900450345598984) (lf 3162443) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538930286613) (lf 131957099724906) (lf 33538930286613) (lf 33538930286613)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 253975) (lf 3309935) (lf 253975) (lf 253975)) (lf 4094124083) (lf 136903762026649) (lf 1153054011328954544))) (node (node (node (lf 9740061023700435124228) (lf 3260675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 14630469639) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 15772459235)) (node (node (lf 12013756563) (lf 3522857) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 66528037642281)) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 16174948557) (lf 139104396091627)) (node (node (lf 88521357631641) (lf 3449251) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 121510733439131) (lf 1126035161941164210))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 59930430971973)) (node (node (lf 117108257235091) (lf 3506485) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 136351925076026) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3440993) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023605) (lf 14698569923) (lf 9298240007368016167084)) (node (node (lf 11476967587) (lf 1089543) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 8389369947) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 208915598639164) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 15301640197) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 139103053717709)) (node (node (lf 1695919) (lf 3293463) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 16643981329) (lf 129205167055019) (lf 129205167055019)) (lf 6912794691) (lf 1062975421309026468)) (node (node (lf 10671546515) (lf 3506497) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 131956025983066) (lf 1466531) (lf 1466531)) (lf 15906480331) (lf 129207851638955)) (node (node (lf 12684894365) (lf 3342697) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 990910679573217428) (lf 13577312604388730732592))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (node (lf 1324080283297005574) (lf 10200743943) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 141300197728433) (lf 1859683)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 98967321215016) (lf 11879686315) (lf 11879686315)) (lf 15638143173) (lf 9076843046387410583718)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448519) (lf 68726792478765)) (node (node (lf 10671579287) (lf 3457393) (lf 10671579287) (lf 10671579287)) (lf 3959840795) (lf 51133398278219) (lf 679987))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 15435874311) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 15504007363)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605737) (lf 126455917625396) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 50031738707987) (lf 3539287) (lf 50031738707987) (lf 50031738707987)) (lf 12416606375) (lf 6107603027) (lf 130307900350669)) (node (node (lf 864779649745649808) (lf 3187075) (lf 864779649745649808) (lf 864779649745649808)) (lf 33539064504349) (lf 122610245066907) (lf 2039929))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 125357211287616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 16712081641)) (node (node (lf 1286173) (lf 3539297) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 51132995625029) (lf 9298240007367613317292)) (node (node (lf 15235080355) (lf 1089553) (lf 15235080355) (lf 15235080355)) (lf 106115557187741) (lf 51133398294557) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 139105067180253) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 15704342533) (lf 125906229436579) (lf 125906229436579)) (lf 532511) (lf 1135028616763703452)) (node (node (lf 270353) (lf 3473689) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15503777987) (lf 57731273482311)) (node (node (lf 13745439023113) (lf 3178821) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 1126029664986939562)) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 22951903302) (lf 141303419347121))) (node (node (node (lf 319495) (lf 141304157569216) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 12080021511) (lf 127004935774371) (lf 127004935774371)) (lf 869298094524989600) (lf 6778806307)) (node (node (lf 5570256915) (lf 3309861) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 119858042454056) (lf 11879686309) (lf 11879686309)) (lf 14564335753) (lf 62129454243941)) (node (node (lf 119307817394325) (lf 3342673) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447603) (lf 14966972615) (lf 68727060930637)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 1558296054712582170) (lf 2023635))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 16107044871) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 29139004497941) (lf 3309873) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914660876304) (lf 138550545711156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3490139) (lf 102815008792731) (lf 102815008792731)) (lf 135252279705766) (lf 745555) (lf 139104396091621)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 8191345281055680184474) (lf 206716307046456))) (node (node (node (lf 253959) (lf 3260687) (lf 253959) (lf 253959)) (node (lf 32438613270563) (lf 14227767313) (lf 32438613270563) (lf 32438613270563)) (lf 14295802051) (lf 130307766132963)) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 9150666052579048063144)) (node (node (lf 6241361947) (lf 3375461) (lf 6241361947) (lf 6241361947)) (lf 11511056563710483300376) (lf 1531274456545771588) (lf 7584145487)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 8389369941) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2471442 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd264fc3890ff132766498910993714b43194c71805a00a435e86fd18e132661cd87f8992f04c464ac8a110be274c3ee4c9393be23a2648c9df1301323e3b38078991b274c645c9751141322637b87f496871af436086c7142e2d0c4ff4c8789121652642c85b139922964eb88a4914f27344e7891280bb276445340018356041c092805d03960002641c31507f20f1a000c1bf0001320663787f918f316ac5074c478d7a099e2d587fa8003282c0a7802d005600a40008a270fa60e3c633836106ca280c17f87c70f9a0c5418b8bf5140e311c51583d9067223a4475885910b623244f08c7f088e1fdc16a826718f131fe41c8815102e288c2f485ef0e52284c50f84f10bc9311e4fa89ed106a110c22387f708160b3c13382f90dbe093a000ca0b005a00ac01487dd1396274442c885d11d22334000890914060cf41e78443088a0e2c16a8c78921330fc1c187d5088e286c61e89ff05ea311a000ca0b18fe016c0008c8102b2229c42489090845320651587dd1396216447487d713ea00b401383ad177a280c61f830d07061eec3de87d506ba286c41d8c3d13fe090417a823d0f0610fc50f8405080e0a6c5c24c7f829e31fc63e8a0318560bfc1808a0707f231aa615c02d005630aa63fc05b13e600b4015800113d620dc3ee8a2313962164474877d0f02286c04287d510f630fc4248a03114e0ce419e83af02b131f62048383088531ee1c98c7984ae27fa63bc3ff078d31d618a836098e70d2434b4c7184ba27fa637c02f005631a2636c48f00f131ae40283c698d315542c14c678fa60c341c4836098cb0f4c40b4c6390ba2332630c7b911ce27a44dd4c5f8ed601e262ec6e718b70e943fb4c598bfe161a62bc8390f02288a62ac1ef0539314e30b882898a3205c627c9cb189b277c4ee4c4b90b2277440b4c49805e00ac5e34c478efa288a622c39b0fed310e3c688129883200c2f04c0d8dfa303261fc30d07060d8261ec6c7187700b40148bc5978a09723bfc77f119930e650b8bfb844a0d3202ec1250356041c02e89ff0466016c001800113d608dc4608849114e05641db83b317f60d941c98c39144d2fee3e0835d07162fea61cc02d183e280c61bcc29066930d627885e69867127c5b54c318dfa1fda617c86111e130b617a8278984f309c4a14c2b867230a64748c2790b230964e587dc9847102c03c4c219396277c4748338983f0c341c28362983b217c4a44c1b906a1fe260cc583182f26144dc8946982b0ce4609c949182325d44774c0f93be250a606c39f0ff5302e5ca88ec9813302450b4c038c72300a604c9ed004e08941a687cb06260c4434a84810049301e39c8a16980b262c4e44c03805e00b433c8c0197461f7a5ffc9cd139e26d25fec5ef102d2fde31c86788eff26e44e8405d8466041c02e8bf70efe289a5fdc41d14151dfe3e9877f109a282c5fcc41d140d2fde35e82330d8e1b3450d8a170faa19343594bf593da009c5f9c319062e00925f8c9f3000627ac5f7c085047221f4461c9c711852fb641a8bc3871e1fda02ec233024a041c016802900ba289c3e98bc304c2232442c88e917da21345034bed977e2f9c5014bc384662f0a5f0c86311ed2f0e3e98be0909b0c541b3477f8fa60e3c1b2405d824a00b40148bdf024a06ac02d89f3000600044f5805d010a21ec43e8849109a229c46187e102b608e44e48863129a157c353859e80bb06ac5f6842f178606ac02e805b13e600044a68bcd02b6229442288db0efe0b825f6c05b000600044f582391182212445387e102b627242af8beb90c625345f4c5330b3d2f9e1808be5805a00ac19c4be3871e1fe25f0c42f06ca0e3c5054bdf84c22f165e288cc97bb1d54400882a97b716ac3fa4bd987362f5e41c87f697ab21f45e9c9c712552f4632087b8979f123434b4bcd8abe2f2e24c859e9793167c24986b70c6e1ee25e3c5570b052f1642e89d10fbd2f0e43189c90fbd2e865d088e8978310242244bbf861a1f4c1c48362977b0c041ec8334931727a44c54bbb8a3e01e25dcc6390ced2ede2028078975314545d44bb5925e275c48f4bb38d2a1a4c290876300f12ec614c8722975f1f443e7499993d226625d6c65900492eae1b3835f072a04625d4c51710512e9e3e683bd0bc12e9632987ce974726045d0c9df139526464dc899096bf2d7c0084b9f81aa16025cec1ff0d2d2e6e0cf83c6973305bc2f04b9788ea19d25cac85d13092e365c6894c97271c4c3e74b918caa1f3a5c7c84700212e36431894096e700441078b72971715c42b780249713184c03c4b8788062dba5c2c71b0e460b2428b8078970721ec5c0c06516ff21244374b7d908a03745bdc84300212de632d84f10e412dde32d865d00492dd60088b7380ca210c4eb886c96e31b2433b4b6f8eba1d6c03c4b6d861e0fcc1e34b6b8f961f045a64b698e722d9e1f1881496cb14fc3154b63893a2d86275846c96bf021442389d910f52d7643d808496b7204c5acc85b13c12d5e4dd89e913912d56231845f0e312d4e1208099014a029c5368b518722052a5a7c6c50fb52d3612286b696971b243ed4b49842e0d425a3c0fb0b312d1636287d896871234112869496832c1c3628b0a967f12342ca46bf967a2c8c59586bf16692cf659e8b1d0d8a2c8259ec6c10d922ca259dc033018a063c0b8808700f1) (ReplayFast.packedGroup 6 0x44fd85ad16a533ce64287d896a710a44848cf314060dbc5058369000227ec08389ed00a2052c0e8836106ca1f2c3e68bf516a611fc24e84c50a6a11b2679c36919e5339e186835099c727fc1b9837919ce280a5f8c4a10d6110a6214890919f2280c614810719c510a64848cf9140600044fd802d005600a41c68391141627fc3ee89c913962744431885910ba253447488cd06720cf43db8d0b0b3e06bc21486c70a662fc2685c909020e00b401580290fb6272c4e8885910ba23a4466833904ba0bfc11983669a131c943484d0780a2052a682c001072227ea681ccfb18dd340650f872f142d33fe3ee8c6f19fb303c4e54cfb92921f6c42f89d299f333c40838cf7861a0d8267ac2c500f133ce00089fb020e03ec028814899e300041c389fa987700bc0168cf1142e1b3433c8c3b0c6e08cc3594cf193da009c326848d0d621a542cc849f043e15b40124cef8d9a1b1c50b8a1b0c9a123434a8599043e15b42b5802497bf00b401486cf05ba2f7a676c3a10ff132f632a86b09213289c4848cbd0fa600044fd85b106d21fe2675c23306c533a64318cd3929a167a65ec909144e33ac3e98369020e00b40158cd3197a282c41a8a2b18ea281c18083d9067623b442e898519d132f61b58cbc99a70da46694ceb944e315c5014ce98d7a1bc43728c0899a700044fd8c3d8b621fea484ca2712121f4c00089fb072a2fe62d887f89213289c669800113f624245058839144616c461e8bf899af27844094bf98ff61b9466b4909800227ec2d887d319a61fec484831517f124263e9810712120d8a671c02d00560ce417f836099a700041ca89fa998b273c4a84cab8b621ffa63fcb8d0b3d31c64f4894c987b1f4466b4c398fa61fda25dc4bb0b39242611986bd0de21b944848c70981330f450d49099436334c50b4001820e0004513890906fa0dd41bd89ff1406282c61f830d06d21ef43ea8a1b18fe32ac1e789cb181230e261ecbf7142d2d0e33d8a169213000451389091406042c61e8ce30faa286c3ee89cb10b223a45f389f313d61e1c485c085084621fc4d6890a9213000461e8ce314161f5450d87c10f7a289c083802b00521f744e589d113a6216442e885f128623344508c6f0262283c5a18c03142e1df45118909106e3312484c1bf14160e0c1ae8233121133163ea8a1b144e20ec3c18cc5143e27fc3a687bd19cb08943778692987b0004513810719ca282c016802b004e1f744e5885911d2250c6378a0f19ce280c19c8be705fe281c63a838b06ce27fc1198c3b187a1af43668a1b142e092c326848d0d2a1a44163822899cf30fc5054bf197e2095a672c00119c7289c01580290fba274c42f88a119c3072c0984cb98c9e1f3a659c2250dde32be327874d0d2530e642c898117ee30e2654c88f13ae22b2640c86113a931e6174843e98b300bc0158c58913f0c3c1f9834c91070e5c17a843e90af021442b88828003041c000889f196523de3e987f8913f0da43e9889f18ce280c1b68a0b106a31d45158a0707b232e463c489f86d21f4c3fd8c6714060db41b88a0b13fe20e43738cd7144500060838001021623dc44f8a0b18ae280c1c787d318ea281c180802d00560ce4477885f1292320262bc10718cd227e0e5802f005600a409888991136227c431885910ba25644a188cd195e280c6548c57079e0f445158a07100a20b42f48587141e183c5098c7b8abe16f262bc3e3195123de3e98c570fe231ec0e588f698f71f4c63d88f7941620d441c88f698f71f4c633836114060c5465483d1140d315e3e98c570396282c41a8839071e23de5158a2318ea281c47b8c7b140523de016830107b22ef447388eb10c6216c47b89e10772205413e877b0e4a0d8450f87c719bf1f2c38d4c7b8fa630fa62bc029005604c444f885d119a1f4c63d8a0b10720e3c51187fb18ae1df45f88c7098f700a40158131113e2174466889d10b625bc3e9802d18ce280c65483e307a228ac5038833062a288c31984290a8a1df41b08bf118f53376653858699b7250c4ef896c99b31edc2c14cd78efa286a66ac3890ff5334e6568bf699a305bc1e64ccf8ec201e2666c4091059233e43088ce99971d343d548cb939e232a663c393192f1bf43fd4c6b9976205a000c001029e041c6358a27192e0df41ba837b13fe280c505830d187e1eec3de87d516da286c50383b318ff0da465589cb10b2250c4c089dd18fe331a664c4090699331e4fa802718de283c5fb8a17044a0d34202840700f210242478a2b0d2e1c9440a4bf7805e00b45fb4c7f98de31fa655c9f5004e32ac20387d90d7a1b043628a17144608945d94cc5805a00a41868383187e0d743ea823314361b1c12e4cc38ebe33062468690997f1d943d84c8f8eca323a63fcb43141d31ae000814f020e1f4c6338a0318d6282c1c78c7506c2281c17f87c70f9a2fd463f83b3196632a265ec6fd13fd31fe016802b106a28ac1ec833b18fe32ee5ac88ea98d7053c1b68ca9079e0ecc1f18a0714560c546354cb98bfe328c6374cb796b2251265ac6390d5132ce1b487d318ce280c1b88c3113fd32c612286b2995f1f4c5df8389046631c43fb4cad99222322655c7d918131af43608c08992f00ac0148c96995300b4015802902620cf4649889a994f251431a8ca590b625ba651c949102e217c4f24ca18dbe)) (q (ReplayFast.packedGroup 6 0x363c6c34d99996e20626c3c1ff1b0e29c41068a751b3216c45364d9994fa29c46cc80d506ee365418681070fa60d826ccc1ff19cd363e5c78a991b1e0e2453a4d95839604aa6c9cb591af1363e106839314e136265c78a991b120e941cd8a71041a29d26c4ca91171e2a646c48c390ef620e454a4d89971e2a6405480a70fda111a6c3c0a9014a09ec37c86e7152a1de45464b5996b2260a6c0c3891b112e3e1f8885913962e3a6bec6c10fb1240648087df06d20de46be49018152029435e86cd120229c26beca710152029412282709aef1af43ec4d75870611225c7c1ff171e23845384b8f815202943ec86bd120309ec1b487dc91c31b343ec43f1971e29c41068a751afa0fc46c348518bd2166a1f8ca9113ba2e3c53883f1041a29d41e78d79153a0ffc421c41d14f10fc66ba83f10b5a29b21f8cb8f14e2083453a81ff1b1e35dc54c8b8f14e21b346be83690fbe274c42f88a1041a29d406a838314fa33845c78a71041a29d46be8a911aee2a646ba86cd06d21f7c4e9885f114203546c9838314fa04244e6885b12de080c10589dd137a26044ad863b146227d404d81231b0223841f88a9d1b2a1ee4436855d8ac22dea1f8c575152228c44fa809b101e18bc319818b0a0e01944368873108a2144421890312ca00441f8860b0aba0ecc26b85c291c32a444fa809b075e0c2c470884510da24046ca83f11b2f062c3174d958c761cbc1f386751026142c0324d9386d204ac0e58d87870629f26becb8f14e2083453a81ff1b120f3c0ff8b8f14e2083453a8d751afa29b46bb8a990d9a27746c38d7a9afb03ec6734d7b9af62a426bacd7715322e3c53886cd041a29d4101820b137a26044a18a911502360c31d8a810aaa35d40ff85b31afa160406a838706a135f631d85551aea28c44fa809b0bfe180454e806510da211442183871afa0d3423a83ff002229e418487b89b2317fc4094d8f861a0d4a6c6c5590ab62dd26c3cd871b1703546734d89861a0d326c3c3cf0812360453e4d8586220c4c0124d838c761cc423b86749b030df40e587e1139a274c42d885f122622842188253026135de5c78a71041a29d44de894303fe35dc1c48a911afa35c26bfc6df10661fda6bec63b0aaa35d42c180d506a135ee54e8d798e5e20526bbcb8f14e2083453a8203041626f44a181ff152218ec51889f50136019c4fc85ab0b622a04536847708ea15546bb85810c02019443688451086004405681011aea0e241a84d77946227d404d80d901c22dd26bac2ff0f7135ce40188289ae316ac5404d6f8926131a6b6c8030bb935ae40283c49ad302ac05487250e5e1ec441b8a9c9acf18ec39386c90ce935963938a94971f353c54681ff015202941228b8e9ac727644234d61839610c25c7c6e904e921264248475171d357e0e48b83970602126aec7750f55356e15782a9086135663bc8a949aaf0e7c13d4d5581be0cda6a9c0e318d135464e487d89a9f1e0c5484d4d86de0c041e883349a9715542cf4d498dd21ac26a3c24506cd351643680649a871dec54a4d418152029c1b4843e9a7f1eac54a4d3d87c60dbc69dcd29102d34e63948b5b96b6273269bc5b114da34d62aa8d3381c61602698c3750fb934be1828b7a9833306433a4b7b908a2dea696cb5b128934ae4e98c1d0b0134a64f08d2790b627343ee4cf9902633e44ee4d2587c6205a691c0e3066d348633a8d1f96b6260a68ec0850f1222044b489ae925f275c4974d1b88be144c2484d1983da0d641a84d178ad21782629c8371a2a308c3b28c529a2b20b44158619191d342e1c58d05848a09e2611c40d1845340e28e85190d2133fe12486b299e30e2c1af4cef8a3e12425efcb890ed21dac5ef4c818c9a1a5261dcb890ece1d945efcb3d00f22f26206882c971320a4415840b16792d4e0d98444967b18545c448cd8a6a1eba214c107119a282c4848b3d13fe10a41b98c3f14052d0e204834e919b2cf44ff8909179223345018379005e00b401587dd17be272c511885911d2260419e8be706720f3c1f18a070f6a28ac402882b0e4a1d7c5a148cd967a27fc4848379000227ec016802919e2320450d8cff141e16b407d8b530fc2272c4e8885910ba2604466826105ba288c3708c3a96a7242400089fb0b5a03ec5a94c81921200044fd89ed004e1b1c6018d03142e283c24685ad01f616643e6856d0ad60d4410f802496a727b401386bd19dd23c64788c810fb52cf6484800113f62d4c2d68a0f18de250c42c89cb167a1f625fac2f508812cf6016802b1a16280c484800113f62d4c2d68a0f18de252442f88ef020e2f24682894310b2272c6888a0b18ea281c180833b079e1af41b283610882091413187cb17ea0bd459e8d1389021a525a9cd0b1a0a00044fd8051020e009c0a58149032a2d4c08180c71a1d34461b787dc9a1f041c1b04d0d97461f6267cc85919c7272c3ec4bc99212041c2148ce3121233e4507842906d2041c6858a0306de282c63a8a07060200b40158c6f0aaa25044a1894910c6216442f894d1376272c47787d906761af41ec8a2b106e288c3628a1b048a2f22685c90908520da467c8a0f18de250c42c89cb0fb21af4484800113f6041c4fa89ed004e0c3460f8d0b048a286c36086c5142e288c112835101da03dc01286511765342e11e8c1e99f310a4484810719c6) (q (ReplayFast.packedGroup 6 0x2f8c3e88dd092332e4c1e787d30ff20da41ca839314da29c40e582dd0862246448d89770c5d2e4e3c5806900d620ac3b8841d1bc629e46d487d3062a2e4c1e24dcf8fa2373a5c8ce45106a29f44198a95103a209420e8de314f236a43e983151721391e37287fa9c8b019c03586209c871ba46854e41815602a471fc7250f5538de3278ddb90121f3a311c9511bb601ac0338e370c4538f63788e2a9c77193471cc7d50d6138de7158e358db61bb45468e338efa2a52718c9dd102538be35e8e2a9bc710746f14ddb9bb62a543768dde9b93157c4e589c913be27a44ad8dc89bb72544033806b0c3a38ac36d8dd09b9337242de82ff029e0edc6ed4e2d844a29d24dbc9b9136d38ae24680ab014a1332714c14d14d9389e3ec8e2599fa15fa711c6db0d2138866ff859e9c3f0c4c3e74e1d8dda330270dc75f015602a441986eb0f61304632682250dba1a524a4c94918220cda70cc7271c2d2f0605480a707362f022b9c01f004615ca70bc63b0ced385643e8084930b1b5c3484951950a019c035861d0c4216b44c2858d0bd229b42af8951139e25bc70a4951815602944a889cd0b3e124c6bb84c69c2b157c518809b0c5e18b40e0852d010a21ec43c89d913ae24c449c8e15139627244ef89e912b625342dd859f09fa11542a4877b09b5385605480a70c5e34c40e58a7514fa384e2048e11870610fa707c1cb0c5e32943f04d7b86fa35ec538497392ea25ca706c729102535a6010816f1ad1382e3e684f116f20f042f34e098926381e08385a69c07380c5384e0587b2205a701cd0b1519380635e87db06f237f26ffcc7112d537f637d8a709bf72d2c39c8b5a9bf302ac05286bd0d9a13346fbc48d151136be05580a51b5d37d65ad87da97231dec3be8a91151a20245c84df387c637c631788171bdf31344b64ded8ff60e3c41f4deb862a0f126f2c0d51bc937a607a83529bcf10ac3174de588de16626e2cdc50f9d35461068bb890c7218c6a84de394f2378618a83c69bbf02ac05487af10421eaa6eec0ab015220cc36f87ae9bb70f1c53c4dd98e4a19d25eacbd50109375e65287d89bab072c3174dd381c60ce26e8c77d1519263e4e7898e9b9f1b943fa4dcd81c6309e61385809b97038c69587de9b9325644dd85bb0f72133c31b870d0e322a426e3c37b0fb936ae18683c690bf16c442f4d37892633a242fca8114da217c1868a7490bf0da417f8d3701c6252442f88ef066e0e3c18a8daa827b050c09e80d29b8b007c010865e9b87253c4ef89bc9b8311a423184c69b7f02ac052808b146a01ac4fc84a50922131a5d6ca3513f2195c5d64dbd829629b26ddc37b03961f743178ca5994a27326dcc3cf102d36de63f8da69b6b083419e4db3892613126d8c08b010e18aa6d7c6bd0999327e3e98c9e9b5b31c44e44dab94fa0f4453c4da9810e019c06881729b1f021c51a80cd0231216654888590cc21dec54a8d8f1b4b02ac054806b00d220cc6ae4d8f952221643bd8d9f15292e3e1e7833490b3216454849818aaa15fa42cc6f71a85211605480a5072634123f3c7e714da16c454c8a9107e21f9c53685ad01aa050c05480a5108a1af436686c114e2341454648459502155431d8a3113ea026c3ec89c91396218c42c894d128626046d385830cee360c30084750e6601944368845124e167c3c287830935216e1e7882e8fcf03541f88b8f0fce2a746c7885b153135c61cf87f690b7369440989e110b625146b88da78aaa16026d2c5ff1ae1363e03580690cc21dd4548863b1b1e366e68686769b1f02ac05486bd0d9234fa6bdc0a9014a0da46824d478d922d5e3f08ba30ced21763dc8b570fbd1f9e05480ab15220fc406a8b8f1a8e362431d87e71b1e2a146bd882d100a29e442e8a810b22022c03584f71b3625fc431894d13761f143e18a91146a27e42af859f0f72124c180846d14ea03d40128da30f062a326d1c7c30f76368612586ba9b3f02ac05487ae9b3b092c35b4d9b815202ac54883f10c76366a4c2c5ab1531217631d85570bd616044a3885d130a366e33b86bd0f5d35ee03580671af5363e08d87e71a8e022c043806b00ce27e4401882d0b1e040401080c9018a13d431585e69b13350c5484d4795222e3c06a83f11a8e350a6bdc58f0c39351e31d8833106e2a6453e837b03961f744e589d310b2217c4c088a10cee04ac20e87830d9a041c53c8a8d0faa0c546a38a70971f1f9c08d8a910e4a1cbc3938a9d152a2e3c419883714fa210c417858f0b6535a627a85e6908720144214b8f8e4a2a443938a95120302ac05487ac8fcf2a445c7872f153a1f9c1ff840914f2107453e47e7971e1f9c54c83cf023603541f8866100d2019c4fc8a7501fe0dd400f833d045e23a442c89cb0fbe2a443938a950d7a1b046b48a8d120229f25c7c7e715320f3c06a83f1171e29d41ba8c2906792e3e1e78a910c760d241a38b8f0cee26044c1885910b6272c4f08d7b081229f41bd87de971f02a405286bd0d9a09ec538486190c224623f3c3cf171e046c5488d871b121f9c3f98089146a019c4fc85ab0dfa1b9408281010686007c061824f06c5362633080ab014a022c51a806b00ce27e42d5810502020d1c01087f709221f4425284c69b0f20cc6a14b8f81aa2a4454e872f1ae215542ff8d990b010fc654883f110b2226c5c78a991b12) (ReplayFast.packedGroup 6 0x2c2474c82911d3606fc31985430f5e1eac21c8751078e063403c4c8d991a04ba4a6c5430989012e18a838b00962c344a68e8f16163a9637c87f69d231bcc3fb4e8f862a0e2c7474b778efa2c1a4a6c38b1d2122862af8b0280970e2c18a835f048a2c1c11e824118ea29345408a110efa1e0c5858b0905ea3a945688b77009634c4553404b94222a045268315071631d41af8241047a0914583877d16161e0c58482f51d4a2b443eb81070df62ddc55385b306ea274c4ba88a1139227a44a689cd139e25bc4e589df13ba169c2498eb1037e04bc319804b0a86132a758ca811422111c21f8837079e0fdc1fa8b0f102a01e43928eaf8a9e1eaa5bbc6fb062a0e2c63a835f048208f417a8ea51012044c0288e6f004a2ddc13d8099093a3a642a684c7052212041174ea590120fcc5b6843f078a032c0db818d05222ddc04c8ea500f21d4438c4ead8ede1ec2755c49d1d5312042644ea787160c541f98bfa9d4b138c2768079004a0fdc0b183c69d472c1c5408a110d7a2d0436086c7160a2af417a843f07ee0fd43b78ea180f23a7e24586909d3b08cc083835c9d372a045088447087e20dc1e783f7161e01e43a888170e3217bc2748b029d330f341e2819117093a5e1f9843e999f1c943cb476f8ec6333a3b6c76d00ee1dba6e2c0d11b89249e4eb89269d2b19dc33e863d08f13a4e403871a9d231f4c41c8b0b1d1f1df45838e8d848a0d7a745c24b06cd3a2603a80730ee13a1e2b4860f105a345c742c5dd059206445d4807886cb128435b435d86ca1f041ae4cb18faa32c2741c7dd1d0336b42d34e7f93c225bc3028817030618ba6cec6590faa367273ec6190c2e01e273dc5eb1b7539e6319852b0b3d39de219835e9ceb01d403b84129ce71b043ed8c050d5139c61a8834d03360402737c11506c139b657583d315f539ae01b86949cd326f43dc4e6784321a4a732c033006e1662731c6eb0d31302e1068c0b1aa139862f085e308d613d26efc6390c762c9a605cc0b0669370e22f84f49b3f16ac58c4cd38f72370c2cf49a9806600dc2cd49018e722a543708e4090db211c54e83c115322a34544809b13ea17a448087d9139627344ef89cf13ba25bc40b88130c5a18bc0c182b30e721cbc3a1852d00ca1e24436894393ae26a2480ca990152029435e86c90d9a2a545388d9f1a1620f2423c3c115322a2448088470d7a1b246ef8a94908f0f0454c86230c1e2a042aa80ab014a17a43ec8e27108e272423785b313d213144a688e98926167a423c6230c1e2a042aa83c1153217a43ec8e27139627344e4846f08ee11d44ef89cf13d2250c474896f129a211c2c0492b8926334a423c0d502362a3451880ab014e029404d89f50b3e168c316862f0926041c057852b034e0604263814509361ba41b48929125629c44ec89c710de222442388b100ca039c00881cd04120f7c18183349203188c3078a810aaa0f0454c8a891202397e6be8ce999d2272272dc085021e21fc4d6889492030f0454c8a890d822404431c8631299240624986230c1e0f042f48a99120216cc54486c11502155405580a51cb629f46be8e27139611bc23b89df098e250c2c080d515322a246be89cd139e25bc24c869b014e02942d1862d0c5e041c0e181451cbe0e4437f4e5f9462026c3c58e5d8a9224e443cc9d710f2021272dc6230c1e0f042f48a99120216cc5448a810aaa029c0528d7d0b46272c08389df1286160406a838d0289396618083349caf15fc60bcc170cf1240654489011501334e08385a492031b042aa8d7d1c4e272423789e91716334a1e0c3c1151a24047194bab823a369a480c9010dee377a480c9010b562eac54a83c11202392e37b8b909c172a446d9c72f102535be16e879697570f046e84b8b815602946d9490180ce01ac31243c18c460f043e689f9146a2e2c2b887d1010e092c5d5485f9ade167a1e0c6230782183c37289010caa201c3e88db10bd21f3c5f984f10bce392c70588210fea217c3fb4d8593f228d46c243c19202195431188070fa236c4033806b0c4a15a43e78bf30caa201c27885e71c960f043914ccb815602a46654e3d8b5638f272accb70afd25164e789449b4b0f043e74d879a5a15fa480c6e51caa2a443e8862300ce01ac6c387f51b1218942b4883914fa1f446d2841d0c9a29e440589009b0f361c3fa4983939e260a72ac06b1caa019c2d586249cab362470d8859151122764e7889c9ca71fe43fd86f7107d394607a834e9c9f1c5c1e64e4d8efa1dec54686551521392e04380671c892fce4fc8a3517e539260438067062a391618c81709c631934700c30d0f9d37265448da98e72204a480c3150f9d21f61d1843e903b277c718462380ce01ac30e862315122a142f489011532207454a86c91ba21a6c2af8a3101361f643c089cb139a27244ef89cf13d2256c4b7894d0c5e06a4042887d138e24ac2cf85bb08aa126a40ec81d0dc2377c72249518b3e124c265481d92a220745c8c0ab014a28d404584cb099a11fc252481d9722240454c8e45150a17a4412881d104220dc53e8dc91c012e465468e45123302ac05487830f5a1d3c54849019722391448c8801103e2a444808d42923339145c8862312a217a448c8be31529353e05480a7071e111a650c7d119412f8e05580a90f5a37743a78b939a9e2a3248cc91914fa)))) (q (q (ReplayFast.packedGroup 6 0x1b3c3ed4a65841a2ef2530c5690b32165c28f8a5d8b8e184451c807894b303d452ac351069e2946162822a93e327c44094a4d8b56391a524c30106d6083419a4a4589e211b2520c5ab147b1bc43fd4a398e320af43914a3583960ddc2184a33857208a24fccb550c9e123c279871893e317bc57249ed84162ee24f4c6c31815277e4058d6893b3200c61d49d78d82300a012ca250049271650889c4938728344e149c1945a27024dfca29137d26ee51089ba937328144dc49ad93fa26b24d0ca1d134125f650c897c92f728044bd4979941225e24baca1512e9273e3ea8e8a938f201463b409993f202624b4c9f912d1257e4fb895e808700c4021403993de00e2487c027121d014e0188052809b0274026404f813a013a026c03b0099013e01d804e813327c404c401d803a026200dc01b0131006600c8098804b298401249c5949a00924e1ca49004927065348024937f299401249bb94ba00924dcca41004926b651c802493432964012497d94aa00924bdca3d004925e6522802492eb29440124969946a00924afca330049023e0478024811b0234012404980920092023c0470049010e0218024807300e4012490f93da0092048c09100490116022802480cb243c0324011921e0042435c90f10d502164b4808490a725a442948b592d222d244bc969112d21ce4d6887290ab26b442a484f935a213a49ec9ad127924d64d68934916f271c45b484b938e212a45ec9c71179224e4e388929117271c4454869938e21a2325c9d90c95256e4ec89a09263276449848d393b2234a444c9d91111241e4eb890691a3275c468488f93ae223a46cc9cf11b125664ef8e688183277c060495593be256a47cc9df11f122ee4f488ba90ef27a443b491b93d2256243fc91b10fd23fe48d88fe9147246c451491d92ea257a472c97512a9116e4dc845a856b26e415a41eb937207aa3dcc9c50f71238e4e187b891b326fc3dc48bb93761ee245cc9c10f71192e4bc864a916f25ec325488592fa192a22dc91d08b50c2e471830a9103239418542b591b20ad20f5c8b903d521fe45d81ea90ef22dc0f540c1910a0302042c881010921ce43f808480cb21dc032487190e2019242ac87300c9004642a801090a7214c008484f909e0042425c84b00213c8e3628a95144a1af43638ac7044a123434a87c90ca22984329802501ea166c3e58353033e1a64164852300f12ec632e880917613a664048e989b8b033c6e24dcb86ea372a6b4c5711ad130ee41b8c3a99bf202466f4e738c7239ca77fc64f1dfd392e2d58e4a9a330c5c68c4f21900a20b2655c3a91955316e3798c5a9d170c5c7454eb587523ad278dc7d51e353a363ea8e8c9cdf0e347374c77861e31da718c7d51c6135463618d5099ff196467f4c83900a320a170c0a105c13c7e32a872285bf028416f41cd813e0732074c02b01d108460168210842700b4109410f807a043a11bc03f046d08e601f82388937010424d447b805e11ea23cc02f08f10136014804c8a93028c2a4404f8052013a073c02b01cd2e9e3e38ba699df20d47894bc1906a2f02665c6d71995211637388448aa300dc67744a58092129217ec0ab0aa103fe01980fe820300cc08041038066040a17cc0a905f10bde05482f6854702a417e40538086014a0ecc0a703b10a0e151828283ab029c0ea4f1d83762d9208cc04502310416019810485f702a417d4231806a08c20ebc0a703ad093e023824e96f3201c5bc4491806e1242117c035045d08ae01a822a845b00d41164229806a08a2759c0a71d653b1e0198ec69b87144c6e14d1b806e346a78dc3151d193c660cf862517a301dc20c49bd93be26f45e84f178e9e20aa78ac5390f5d3c4e4028ecc9e2313bc32a8718933b26e44ce4f0f93ba1f72786c1990c393c2e028814c9e131c542f248eb939e23aa783c2230d25266e4ef899a9dd706342214c5d8fa2317243dc7d1186121be7778785010a21ec4ec886f1dd61cdc39a80649e0b12042364f038eae3c0624586989dff1d5c38c85130d2127764ee89ca9dfb06e41e34efb8ea21d4c03c4ef996de20aa77bc29107893bd60c488169de7150c3194ef1837e18d2777c6051ddb0fac40b4eeb902a204c1f583e90c060192774c0df07d60cda773c189066d21d6032896910e93b962af859e9dc732143ed4ee18e52205276fc5ef16053b763d4851d0f5d3b6e0da84469db331344a74ed78c722c126b1cd6300213b56348848b0c492dfe0328b7f11b9337e66f83c49da71144032847910e2248e4e389229da30f3c06a83369d9f24ec490c9d912413b361fc882a99571bf46554ecb8dfa30f2764c4930b4d3b1e062818f02053b1602881449d8717a44174ec1960e3afe3be8b0a9d7b07d40f983c49d771f0c3e5864f0ca63ae614e83c49d6f124c3584eb580a216c40a54eb18bde204a756c5e90c5d27764ef89dd10293a8e15c83c49d1f0a641e249cd89021a424a6c4931299012e5408a11062a0e2c02587bd0f761f543e98b07161a3a3c35e8b410d823a8c17a8b051d4e2b447588aa71a6227344e7896f037e2a0450886330a863acc1e383f708723ab2759c1b1031a0752758c2f500a2074c13d876f04463a8274dc1bf0c653a3e02587d5160e0e2c3e98b0d0f761ef418a8a8114221f644e589cd13be273c4ee896f0efa2c2c3c182f50df6) (ReplayFast.packedGroup 6 0x3e762af85eb150e294c464894f12da168c3178107037e069c20e8af71f461f4c1c7844706e2048c3fb835d05aa1af4119825e99530c047ce8557195229bc4ff8a3b0bd63ed460789590afe18e43368ac31f2e1f447cf4fb58bd6155c4a7896d0b4618bc08381bf083a2aec7d7c7d3071e111c3fb835d06c20b3c3728fa7862e093a654c7d719513c364a7859f0b46124c08387d3071e0d843e587cd0f8e0c5c18c8d691f4e308c4168f0d08853e9e5d4846d0a42147c4144f9f86d23e7a654c557060217ac7d7894f12da167c2d1862d0c5e14ac48481a71f4e0dac1b88ca90b7a25744a28fa911b132a60d3815302ae0734654810e9f4f028c2958041041a155c7da863d0c7e3ea44a0894b123630bc2de85bb1cb2054c0ab84fd1f4d3ea631f863d0c7201046d380dd1f513ed6051820d0aae0c0446c88e30f72257460e8c2f0b7a16ec6d38a491cb2054c27e80e307aa3ece0e68fb190aa22ca7d7c5eb0aae0c046078c9312aa2564624857f1b4e29242de85bb0c7218f431f863b08ee039407180dd02aa3eac2cf8c7112d618b431785291f5b073426d893511653eae020852f1f53126c008892c9f3f1b943fb4f9d957e2c6c7ce836906e22aa45fcc7d317f13e7620e8af50aaa08345428a151506293c5098f971192253c4b6859f0b46041c21085330fa60e3c42b87f706ba24fc35e823304b20b542238441037e308c31984fb0f2a15227cbc301181e324c4ac83391cb218f431f80e501ba0f545bd8d451f2b17f47c6c4770afd3e2e7c68b0d15922c8c58c8b3915ba2bbc20e8aff060217ac1068a9714c62a645148a271f160da41c68ab301c60ce46098da69f1b3e345718a4314ee2ae45738acd15ca1b342f585570fb2272c4e489d3181e255463889731b4e16f42dd85a30c5a039406e8f9e9f1b3e342128f9506d20e343ee89cb1392274c6078c9312aa31c44b984211f2e0c045f38fa915822af45378a3b157e157c7ce4fa99926303c7d48b0514fe292c5818aa7041a157c2cf833912b214cc06b8f998c7a3e627d4cfa901c60ce41068b110bd6369a7d4ca3714d63e8c5544fa787aa2dd27cacf95161a289c5148a991592298c54b8b2316322bbc59c8add083a3e2c57f4fa5915a07327c5c41d0602155c2f5820d08423e2c1b88fa312de25b44a28cc511b225542c0859f0c7a18fc2de80b10a662d7a7d1c5570bd618b4317852d10e622cc0e6817903023e862de8581128a25727c5cfa112de25b447589551f1639627d0c421060218b4317852d037e2d742218931079e308c72c84fb11ce246c45d85bb0c7a18ec26d4f959f2a2b8c5218a7715722b9c57286cd0bd6155c3ec89cb1392274c607895518e225cc2c085bd0b76168c316862f030202c47cfc1ab02b214a47cdc05d16b93e567c68f951f362b2c5608abd156e2afc180855f0bd628ec50089ff14e229bc2108f9d0fb21af43648ac71f3e25bc4a288d90cca15fa7cfc62d0c5e150c0df87a7088610346474f9d8bd6272c4e98c0f12aa25644b985810b7a16ec31e863f0c5a02c42948b5e9f370dcc5688ad515a61b342f585570fb2272c4e489d3181e255463889730b7a05547cb4f959f1a1f744e589c913a6303c649895518e225cc2108f9706022f9c7ca8ac1157a29bc51d8abf0abe167c2f585bb0b462564299857f0b02113c0578f998c7e2d7a7cbcad1147e29cc56985eb0aae167c2c0862f0b7a168c2998181016204745ae888901cd3e563ee89c90842274c4b98c71139625541808f95160a294c5438b110abe167c2f589590b7614cc31684590e1a13f45ae893109b53e563ee89cb19262f9c18089c90842274c4b98c7113a2318c366820d066a0f3c1eb83d5088611040df82d504b20984119803f013a0d740838f9116063e4e2af85a29f2318bc64d85fd17053e367c68f8f9f1e0de41b78ab69f1f2aec1b98ace9f1b1f744e58c9312aa10745798abb159e2bdc57a85550602083419a85eb1f170ecc2de4a4987a229227c4c5ef16313e1e29c853f09953e1655d86cb15f93e0e14c8e989f03289c5318a97166a2acc317862d038e07047bfc5470a8a2e0a7becc4f1af13dee07e8407069d3de60dc81729eef06d40ea4f758ede01e47b9c48f0d2d3dc614c8efb0e353dbe77d87189edb121c00b8f691b6218443b78f6b8dda1a427b4c47f0b353d9e04b853d1ecb1c8c51c829a9ec71b843584f618d9a383a7afc53f0a7a11b27aec1cb0c613d6e29f84a49eb317bc58a4f57837205c27aac7e715113d4e6ef8f518e5e19d27a7c63b0ce93ce679c8b2f0e5e2c82735c0351cd53d36049862a9e9700d401983509e931974314c3110f9d189e31480950c4d3d1e048808d0c553d163cc87189e8715ac32d87ce9e8306ec08c4f3f8cae1ac279ec6cb0d9e2c8a79dc34f06aa0c441154f398e521ce458f4f3794522a6403c4f358ad2193c24384f10b361c6451c85e50eae2cea797c65b0cba00924f8c9f11e5e204a799c599033a1652798c3130ada1f3a52ecdb10c1a2972797c81507b217bc5694f2d856e1c6a795c5ef12e93ca622f84831815296600f831314b13c9e70288130e722b52792c6b3095e1aea745c3d90e722994734ccbb102935a6022804706b931de01a803306a930ee02480470d75302e38c8a390eed300e0f9835e93f3193c4fc871b0d2e28ce0f78a3294d3)) (q (ReplayFast.packedGroup 6 0x1dec594875f0dd6314c34887bb091e1fd4611858d1061330e7fd90050dd6330a7fdc7d30efa400c36c8bda9213157c18087d70aea334c4ac88bb11c6124c4a7896d11ce24742d189091fa207fc7ff8ffb2002400c3be9005965e2bf454a8a251f75400e50e8a8d15f23eec59350018ebe12347314ffb8ef61e0c7fd8b289fff193436c8ffd8fa21ac27fdc75f1c361bac7318693006e1f0c3268c5315f107ae2ba8b8f0cc207ac58d8adf16722b2c2af830106e61f744e58c9312aa0a044ac41eb83d63f7c53a8a051f762b647fd877b15b53fee5028a751f762b647f9875f18a61f0c6604ff38ef61e0c56d86d715ad22de496849a83d707ac45b8a0114e218dc20e8abb1f762b14320877b15862b1c36b8cc2916f22dc0f54fef81f2167245bcff312aa324c3d986370cc210747f78373116e28545428af51f761f7458a89c90c821dec6388b13162e167c36b8fcb8faa3ada45bc57505030dcc5f3841d08421ecc3ee89c913a631c44b9859f0b463f0c02084570d4614cc7e88e1504023f2c45b41eb860207ac5648abf0abe334c4ac849313961f6435e86a11c762b0a0f5c3011fe625642af85610ac6284c5278a83142a2a1458c83730fba2744210841d15ea3eec58a877b0f061e1458b8b131c2a1b5c32687d510961acc1008281046607aa7f9c9cb083a3fc47f7caff1f9a1dec3c18b3516563f3e3af86d7195319346604b8f875a32a45c78b2515aa2c447e78b2314322a2420e8af70fa60e3c7dd87f7163e1dec3c18b210dbe2c727e7c55f06022a1c5298a191582285c54485751fe2272c4e489d3192625544ac8c7112e6167c2d1853308ae06bc20e8e1515ee3f447dd8201163e3f2e425870d1f9d2e3e1d68ca90aea3f2c5c78b1b15be2ce45158acb0abe3fc4106841d1fe53f8633b8b5d0e622e025c7cb8f156e280c51f8a7315ba2b4c366855f1fc21f644e589c912aa256463883070612167c2d18533035e0edc70a85c308aa212a5c7c301171e3fbc5098a4f1506285455f8a851632083420e83730d9a3fc457a89cb1f7632446498b150cee0cd47fcc7850e621ccc1eb8ff788422e0a7f7c3010abe238c47288bb13923fbc5648d7d0fba1f6466985a315860da435e8493020e1f543588ff58f960d827f7c3010abe22ec4e48575041a3fc451383010abe1074471891d11ca22ec473896b1fde334a7f8c3730fb92e3e31d8b8f142a2a1458a8fbb1fb3107457a4b8f8c762e3c5388a011fb12e3e3d98575041a10745c78aff14163fd27e6ca2915323eec5984b8f883a083431d87b3060215d47fb8fcd192625547f88fbb014e02a454c844506e62e3a7f8c02714520dcc3ee89c91fe2274a7e6c4210c7a18e43d9894f12da3f342cf4ff79662287c7fac3730fba3fce4e589c913a6324c4aa8ff198e225cc2cf8fef9fa2168a7e5cfcb142a2a1458d841d15ea3fb67dd8fe916293fae3e9838f1b3e1fe25bfcb7f05c13fa63bd8783162e1f4c1c78b131fcf1b7c3fb4fab8fa63eaa7f2c7d30ff20e3c1ca8aa49fc71f4c2d78faa9f973f2c56f8a75140a107456787d3071e3eec3fb8ad90ef61e0c56d86df15ad3f8653a8a050c762b647dd8fdf883a2b3a7edc15716e93f2e2af83011f962b2c5388a011fb6238c47285a3020e107455d87d3071e0d847dd87c7158a314c7eec77b158d3f6e5008a710c763f665628fbb1faf107455d4f8b8b5e3e2a7e5c20d0602157c3eb85751f9622ec4718cd312d6239c472891d1492168c4848fd09fab222c4384fd1835e3f0c020853310e621e444688b31faa16f431781531fa13f5618085f10bda35141ea833b1cb202bc1b880e89f9718e47e58b2d083a1f445808fd3871e29327e5c63f0c7a0834180855f0aea3f2c64989551fa61f4c2de815302ae0ecc19d8e5900560da41b887f901d216bc4438a3716f53f4e2f48a490c7608343e98fc115f6200441683cf1cb20da41b887f90b5e2a927e8c3b3039a0dc472c4fcf816e170a7e6cfc31f8d3f2e2af894f0b46167c4b68fc3035e3f2631e86391f8f01042998fc597aa126a7e1c0a3013e18ca7e0c7d31f7f0e3c7dec5ab0ff13eee4008f9d0c32185c7dccb6f184620aa7dbca85003a006400d89749f570e543fc4f9f860225627c5c3a70ff132a67c58ca915c6281c5218a7715ce2b3457285eb0aae3eac60789550afe369c2de85bb08ea039406e8f9f18e225ac31781a90a623e6e7cd81589f3f167c2d18f9f035625640ac8303109622a27d5cae315ca155c2f58a771486253c4b6859f0b4618b4317852b034e215c439892d127e22ac7d785bd12ba25142bf8fab08ee1df42a44faf834e02dc0bc81589f572b8c57285570bd615fc23a849a9e1b0e543fb4ca999522b4456a8a03147e29cc56985eb0aae3c3460789550afe16f42dd847502aa055c1db853116ba256431f8d629f3f18e431f8faa9e1b2b442ab85eb129e25b42d1862f020e06fc20e8faf159d32a61808ca9160a2c3c20e8af31606157c5258a7f141e28445408f0d12aa256431e863f0c762c247ce85e90b7a16ec0aa81571ac614c45ae4f9d900220a4416840d16dd3c36581855f14222a047864ca9860232a450b8ac114a62a1c58885eb0abe3e74607895512b215fc6d385bd0b76114c07180dd02aa13fc7cf859f0a5e11ec48f892716f63ed6322849a9f3f31c44b5841d1f45) (q (ReplayFast.packedGroup 6 0x41be2aa85a2a0b3155446c4fb99f722b127c2c30107ae3a1e0728336851707ac7438f8505153fe600e8019008d0a2e5878acb16723fe4592828b0d7a1b1c596864d0faa1234815c6b3201f1a5434881ed201d0a2e5878acb06e61f7421089cb192641144e9897313a2318c4db88f90b6a107454d8a67060241b41458335066e080406a906f20b22ccc327907116ba1e1c3c08b2d20562cda838c05d11a60a141dc80b102b54166587856920b21844834859aa0df108454d8a6702ee06240bd818120b20ee431882850a5a234c5ae428b88420f3c1eb828aa0db15a45658a9d145a07fc19c80d520da2ccc403864f14661c8c38d84e90eb21a3c03c86110b3541b654d8a670ef61e0c3c28b37165a21e436b864d0faa236c35982e104660962145c28b0f0e1e043c28b2d166e2ccc835c64d20571d34815428b96022c3c5158a9b14ce16d45ae8b8105164194599864f20d21a5c392874d12ce2cdc0df8547088a0b543cb5069891a2c3a832ca2d0ef61e0c82c8b37165a03cc32686d70faa1acc34a824b090e011a145c4fb16022c3c2b4828b16a712342cd428b8ad22a74516861100f24164599864f0eb23a4c15b828b051e2d4c4038a3896a72a742e884ef09e2270418c8b52a0b32a74516877b0f062cdc59690538ede40b6326902b8dae1a4a7fccb390ad20dcc3ee89cb192641144e98973192228ac54d8a6706020eb410686cd11e20ce47fc83d701aa2ccc8158807165a1f5432a87cf062e0c644e084f10e3228e43918725053619f4126846f0d661aec25785989f0b3e148294fe1841a18e48168d509f9b18ec7f04b5380322d4c0694f858ad2183c4d490591f0a0dcc1b58a991f9a2bfa7c2d0591006183c41683cf105215a44d483ad083a3e1483288f120d22f7c3aa875f1b1141a62b4860f13522a247dd89d920cf2c7c3bd8b2091e3083436688f11cb141962b4860f13522a647e6cfcd13b2418e3bd8b349f0b200c307882d10520b243928569135229f457f84131d0a06440cd85e50b3614f42378dc30fba1d543a789cb15ee3e14830cc9120bf083433e50598c1e15a44d48a71083a2aec7dd89d91fbb3f745624e8783d63a1c82c505d966e416e3be8b2ca0b32c3c20e8fc11601259e5158a9b0c5e18cc283806512ce182a743ce8720a53a16401882d10523a142f05057883a2bca829ca111502200c20e8af313b22c2c3bd8b091f733e7430986151f713a1e1d690531d0d415629e8dc2a0a7200c307882d10520b241d680671a9e104a743c8030c1e20b441482c90ad226a47439051033601e45d485e5018a3d5a828c5690c1e413e2d58596a09b1b6c640504b8aae1f744e58c0f12aa15fc2de85bb02aa13fc2988b82a09308347cb50478c0217f45c0504586e640161809004a0870ce4820c7b30af619e281fc5ed170140f6229847aa07708041048d8ca07317ac2ab830106e2038c69989411296246c61785bd07660cda81bc371182b038c60a8d32a06b15642ad8b7aa0672bdc36c8af88acf159c4255031883a2bda817c20d0c7235443c3902d8cf22d742868b80a057324410686391aa21df433c850d1f8640a63a48065134d3fe6106863b06e61f6c4e58c91192619dc7fc8e58a04f2a2c52b8b82a04b0b8413050238aca2562810c1cd0c69407e11a8b5ea03b193c80dc74d1c3940665958ff11585405e23790118d2a1a44807c2c7045140161ea8ff384120cd27f4c26104be077411c4fcb924e247a69bc2dd14692e3e4008755171e39f44144b8f8ed6193c400882b05761c6a0f5cb8f03d634dc5878b1b15be299c54d8acb0aaa17ac210841d1602330c59c83730fba272c4e98c0f12e616040718fa29a6f3fa47f990071a6e2b643bd841d0f062b6c5678ad70ebe1ea432687d5202d34de7f48ff3200e34dc5818abf16322c542aa83730f061f7458989c90c9a31c47e5859e9a6f157c69b8421083a1a6c3c1900b158a296c5478b31200a17ac363900ea00b2b147f88b309a6f157c20e90050ef64044326901b0bd6406469b875f0f4e1a442a1846f0c5a336c2bf4d37958e1f541b98d36a033193457f90191669406e3268af3161640663ea875f0f52405e359869305e6092c11450119656402c5618b2906e617ac3af87a70fba150c4e989730c5940165628b31164e0dcc32687d51a6f1f743588d3713913fce8088ff3200a2b62808c30120221af45818b190aaa1f644e589c912b231c42cf86a3200a2c4c58a86d720271dec58b50118d7a157c8098421083a1a6c3c190052016296c54790111661404e35e8421083a401436d9012a02b2c243bd8b0aa027157c595900b1516295c808c7d90bd6403e4e98dcb12e63e8a802c64f10021d5438c882910562ea48024fe98de23fa4806c41d17862b3a805cb0720071e0c5844fe9a00e400c58a8fe91fb1400e80390030f062f0c804c41d15f5401e32788010eaa20a441586910a3e40160cf861ca007157c8008dcf0b6240144a78c0f083a2f0c8015005a002157c2cf84931ffd400e5528ffb15e5400620e8bc315f13fee07189098bd616020f5cb8f03d624243788bc31fdb1074580490992123f7c661c6f117871f4c5e1490992123f645428a151fd924264848fd7140229c47dd8ac50f062b0c36c87d11785242620e89090c6e330c7fd86d90fa22f6a7fdc9090c8218dc50e8a8d15f2) (ReplayFast.packedGroup 6 0x107484b50bb8b623c343fe88d90d7a410285cc5ff1c0a27944b989e1198a23ac4a2842106020f645f28e591f0a401419b820101ba15542d18fc3007a11c285bc41d0842203c1d690b714de28ec5648abb0bfe38144f089e5190a25cc3ee8d3106d242d285bc41d0842203c1d685ff1c0a27944b990a706d20dcc1b88a63152e2bfc85ac62f0c5a06fc2968443088e21e416088ad082e05dc0e650a78bfe38144f2897313c23214475894508420c041ec8e591f0a40145f28337040203743ee8a63152e11c66a7828b90f211c45ae41eb83d60a2c8538adea1673dfc31650b18fa21aea857c63b15b142b656d90ab8efa2b5a854c803105a20ac3b58b3ca14f29d4502841d159e276479b90a595b6428e3bd8ad881b721e45ae9047213e309c2bf847708ea351406d8d629f2f21e45ae90471f2e427c6134f9781c20364238cd4508e2358a786c63f0c7a358a5fcc7d31e190cc62aa88ba851707ac145833115962fe455a8f971fd942868238d33213f15642ad8d629f2f3e5c59c8bc30dca1bdc82e509d8efa2cda84dc46f0d29426632786929f2f038c1b88a2b1536299c18083ad1a62272c4e98c931f2e25cc7c29005066e0ce459283cf07a20804580842120f63e443c387850f0206fc5968b33166e111432687d5100e0bcc176874d0dae1c6c359909583e60a6a824c4211cb52fe6565904906e62ce41b48bf8a0933fb45659095167241241068cc31649412684c90491cb142664738c711536299c18085550b3e22ec21084570a661a8c7e250499596425459c83cf0aaa0e9c212811b14562a6c533844108860b547f28bc302761af4378835d164a08cc82488c904b142567f68a2b15361f744e58c93200a1094533811b1f0a274c4b9909e86630a2c19881ea9f73039406e8d4510e22dec4348235009a097279bd07d16de2e225f1c9491b4d0cc61988be31e6e2b247dc8f8e9e6f2f8c198837306d62bfc54c8a2920fa27645c48b3516de1dec5984be386620c045f184251f72426c79b87dd139627444e98c9318c625cc5f28f85200a0ce4071909d212a426484fc42120e741cc0e68f90a13b0c046498be50d9a423c7cb803b007e0972847c09d0142098279bc421153228a479b878113b22cd279bd09b211e2a5c5318a27060221e40428e1516ba23144d78f3711da239c4778c6318e230742aa859f117618fc31e8fa91096411c06e86658b0622ec31d863f0c72199411c878905b2096279bca97153228a451383011f0a401472c83391a8a0f3c07184fb15660e34221844103a63cdc1618b88a1371094180802d041a0804104908f0fba272c4e98c0f192625cc7c29095213210847c89073039a038c83d852d0f0e1e1431685fd207621d4442c9590b06114c442507b8fba272c607907aa133200c4f78a3117be294a84ac80313ee026c5ef8a86a123114c4ac508f900628a454c8bdf1645421e3ee89cb181e309c2c3903508ee351283fc87916ba351482384770b0d41ee43c8e1516ba3514823847120ee212a5f1c33117c63f5a7cbcc9319220c0410686cd20863e5a83bc55b01ba309a238c55908e215fa5f1c8030602108420e8aff14fa29ec5238a0b0fba272c4e98c91192625cc7c290051f2241cc0e680e317c60cdc83b83cf105941ce45688af10f2411c6a7c52d0c592f8e5058a4714f6038c19c8201210d0cc68398d4f06d60dc419890989713200c5c44331a0e60dc41b58331212e29b2198c30120e60dc41b5833120fe2f8c83d897f130e31c44b984210aaa167c7e188bb0d46420622b8fc6a0ff200c41588290816423a198c80303fe08341988be3105620a42aa840b0bd22cf46d380371432250434b8637117541ee392907d20f619dc8408b6f20fe377a847cb3d2103425c4fe4d4fa0e642448479073212a2f8c6a79073212a1c944018301213620b41e78e5913d223b45ca909d21023e7284ecbc30d7a19dc3728ddea13741cc84a85e9104e15541c78443088206fc161862f167a25b401389ef13ee412284ac803105620a41e785e91cb223b447388ef18c631c44b9838f17861af431781bf088e0b5412c823306ba424e083906ea11f0eb4401909320e6424484a841d2136185484e908f15ed4276401882d079e39644738c7120e6107453d84210e4a0c044f485550b3e22ec31e8fc6a13728346478b6f2105425640183ad105620a41e785e90c2a396420988ef05420b044b98421083a425484ccaa5212f16c47f250959416291c53d862f0c5a071c2a18f7f0f5a2bf2848c80303fe08348488be3105620a420583c1167a00dc50c86991cc61b64512877d143942461048201041a00b44019090a127019c03483c1082620b2848c3010fa6107453d8a4715ee40cc3fb8395154a421c847c7550ebe420a843c82b10520f3c2f49086a0672bdc81986eb211b1df457e508781c60cdc4778c1d12e634cc2c3862f0c5a40d40e385051a892f8e844908715122f8c3aa8d88a1171dec548508994321d543af8a210ef62892843d07d10062f7c4ec8b6f20cd42163bd8b1ea1072bec3bd8afca103287483fc6e5178541f64018615179141ee36586c320f627644fe8a1d0b62328283dcab1165241e62d88dcea0ef1c9430a8a0d167a2dbc647876b15f62bf457b863b041a1b2c33b50758cba0a3c74950739fae3ee65008a7110062764563877b1f71))))) (q (q (q (ReplayFast.packedGroup 6 0x82419d90d901d2221c4478879021e14cc2d350c1970243b45ae47fd883a2bcc53f8a0f0d4a10841ec8e051dde2054301872521822e045ae8a7f141e21bc3fe50c18e8a1d045828b0b1f171bac5e14f358f062caa615c6b31d260b3c179824b053529060f583ad212e07941b98b0d06e22acc20e8aff152e298c1b4842106020f64407899511d629044f28973216a17a42d68373161a15a4615820d067603542cb4a4186d20dcc1b88a409d3b082419d4c2b86e62c342b48b3f164529061d683d9102a1c9470286030bd23bbc5868995198a23ac5598a9714c6289c210830110de2cc461585ad148130ae106874506762e0442a8b5d111a14cc07480af0b4d29064038b0d0ad22a645148b2321be193c79a80f901de165474989bf091e0a3c03c4995956615a454b8a631532289c20e84210b6a0c041ec83ad11f6278473f90bf1c0a205486085e90c061c944378b8116620a9c3a2880707722c8c0a7815b0c9e3cd468b85e5015a3a4c29e89bf03e60a541ae8115003523de1c788f683cb079446046d18fa629020f2c41d03ca027c04e80a114f629fc1c787d30fee3e2c35e8a6b1f8625bc44e88cb025e3a7412f41e5883a16d40f2889d11961b44093803d007600fc523812f071e1f4c0df84470fee0b5435e825e824f0f6418088eb066e3ba472c820114ca40145f288cb0fae108487089db13ca2f844b98127218a35141dc88d121ca21e2093c41d08420c041ec86031a9e18bc316808516ba049c7bf88c511be26546159070a1c30f6418088eb1dd229948028be50842381440a86031a8a21d443c89a510de1e043a346d191d60f6418083370fae10742da90eb13ca25cc35290e121d627944b989db17c223ac802830117ca107421086d121db353c29686031f6618ca368c3d911d639641008a6506020cdc8028be5119621cc0428e1516ba223445988c511be26544348b8120e203a40e68603016a18d446c8f7f0c820b8402686d0a1d70f644758e5904020c0419b900517ca10742108e051dde205430190c51a8a2e0442a88d1115e22340e680e9000a02d443c88d9219a0ee447e897319354336385828483cb16d447d896f13c2435c47688e711de318c6388c8b219a079486ec041007a169a0f2c1e5200300ac01480010259079663883d9102a38143018eef084216d4437864b0a5a1e1c29987810c66107421083d90fa6079410482ad0b4e041c091825704c208cc35e836720021f2c35941e58602351443a8871114a237c4d282e10e8e08342d3859f0212048c2b0815b04ae212c0f283b88ffb2bcc58487d3071e1ff2325c42110e62d74455864a8ffb1e1c3c08b071616195436f86b10f4e12b43fe50cd883a4334352ca4714961a9451b50cd8b6a435c4768c6311ce2784702860307b2205477788fb083a108486090bf219a192c4fd8a0b0d4b1f4c7c5464b9c0a180c1ec88151dde10841808b8110de08241538745055a0ee40ad80bf0016003445d864b0d3a1a9412c50cd8b6a283c86650d793c2381430183d9102a3bbc47d842106022f9472c9005218a080486b48c19182278464290dd0fba2a5a86ec8c113c223ac4f2897313b62f8464288cb21b943a62468698a1cf12342cc50e58f0a0a12871c52d0c6143761ec8301066e4374870c605030218ba86ec7dd07b239641008a6506020cdc80285b521c217a486e50e194c61074210830107b2353c439808516ba22cc46288df132a41c4317877b039a049c615c78305c21b46368823904bd230670285e9185623044758c8521b9437e58685690b2d437618083d9066e035453287dd161a2c8c2b48b52a1b703a486cc0b5015e168a615c30107b22a5c53f88f10ad22a1c3ee89cb19260cdc06a8b5291830c0461588c1005600a40008be511de322c09648c191f6381430183d9102a3bbc21085b5060223040038a630fba272c6499005218a435e43a83b911ae1c1c14248c187b220543928e050c063bbc21085b521a623b44738c2f18c627543ee886f166223043a2874116462cd480cc64f1d2628cc3768692918323ec392841d084216d41808b8110aa2d74455878720321954749827d0772056c46080bf1175434e47d8e050c063bbc210830107b2396480290c5040221d41dc88d710de0a12864c41d08424322615c30121aa434c6158a26a1ab010401e8e8314c5434e702860307b2205477785b52199434611987d5219f195435950cd91f610742108301218242fc5c09005054e239c1dc8c7102b6432e2b180b70b4543263ee89cb192640145c090be83cf079c11c48c1970221d442a88c111ba2d744d288ab0f0e1e040ad82e10e8e002c1068663218f08e412c50c58602401419b8855016222ac0ad50bf92de22bc85f8b5ca18730a482250c192de22ac4528873115a42fe29681cd0c6542f60d4862ea1770c047c2833701ba056a85cc201213d42de2ad80dd0b01425e0f590b7083a10841ec85ff1c0a27844f2894511d625cc85c9097147629bc3eb8d4f10f223cc69a8380a12f1074180833701c6425c54f50b98bfe38144f2897313c223ac20e842106020f6485c836906e242f455287d3217e083419d80dd1416291c53d89831a9e42ec5ae50bfa0662fe285ed0b906e217fc70289e512e62784475841d08420c041ec8d4f217a29ac51b8879115a330c555820d067603940e6862ea17b) (ReplayFast.packedGroup 6 0x6fc56b8ad915b6195440381a1079e20543928e930576105c0c88d170c56024c0dd89cf05350686403865514ea281422282ed05e6444c2d38107139e0a6c7498f1f1df613c40b0808d01e606827f2c421102e204c3168d4f07b614245c14fb595aa2b6c80c8ad8979f2b741d98ad10ad229cc51f8ab7101e0eb45508bcf13c22794642897308421074567838d0fb242d436685e915aa3e662d68b3e979f0ecc5688a73147e280c7cc86030c0a108420e90bf17020f6c40a87250e8a1cdc56a8ad90c9e3a4c5198bce9f332b741d98ad114e628fc5018ab7102e204c63283db07ba1c942108c2b1987375c7f24c2b8d7a1b343638ad519522b5a1d9cab718562b4c6618add15a6155c2ff8a73147e280c1d68421083a2b3c8888ad51d4227c440b82b321f60f741d98b810b7a2d7448d896b1a9d3a864f089db123616f42dd8157076e14c47cc88d8998729cc51f8a031986155c2ff837d0fba309c4e580e1189a412c1ed881699871074567842114e628fc5508fa3071a25b46268ea09857445456e8ab71f6a442461589e113c627944b985ff1a9e25141bb8acf06d229cc51f8a0308422d748878cc30c5e0f6c56a81bf0252082c3a284470b020b5484f827f056930ae88a8c2b15b9442688a8add0bfe203c1d68421083a30ac4f28973221144567da8369156e3e3c1bc837d0bfe29cc51f880f075a108475089e512e642d2750c421154217fc5398a3f1406205c40983cf07b60f7439284430882074c750896f1fc93a8653a8a05190a1f6435e86cd0d8e1b3c56a8ad715b619341798ea0a2232f0c37586d921593ed67da911115b9444e53a8019003a006c4dc51118bfe29cc51f8ab7101e0eb4210841d159e0e3c61589e113c6279446589732212353c70a8879118624e4317862d037e110c22383cf05aa443c8888cc315a94446031820b0e8a0ad42a4827f0d961df4863510f8bfe18bc0e3862d147e29cc5018f7f15b61bdc8065109959e0e3c5398a3f216930ae20e8acf071e1f4c21085ff14e628fc50183ad102e204c1e783db07ba1c9422090fb17022d743c387850f022b5c56c8adb0dbe195461550fb8e861cfc56a8f8b15b53ed62ff87dd1396274c6268973102e204c6a783db07ba3ed27f2cd4f10f24304456850920413ed62ff8a73147e280c2108b5d17023eb6284862c9dbf047431741e583ca0eb40f5880f024e3b7c5378a3b157e17bc7028421083a27844f28abb128a33144b98fad157a3ed45648fe3153e18bc0928f929f6b2aec51d8a6f06d20dd485a4fad86d2155c69990b49dbf049c1b8836b06d207940f58edf1fca049c1b9837103d60794210830116323e245138a63152e38144f089db198a246c2af88d90b7616f4298845902ae2d7470a90491ac62f4c7da85a89dbf10841d6880f0d4a38144f089db13ca246c4b98edf1f5a29fc52590b515e53eb64a284210602155c46c85bb0b7a14c4386845902a615fc317862d0a0a3eb276fca4f150642d457a46a58bfe3b7a093c1e5060207ac1ec812714de27fc51d8abf0bde381421089e113b627944758cc5190a246c4b98e59066e1f7456486a5157a3f8c54f8feb8c5e04747c946a58aae037446c85bb03c643ea238c48d1901049e0f281eb08e2107488487d7024e30bc4f38e050bde3fac57a412788e2442420e842106020f645f28e59200a0cdc10081270bde38144f089db13ca331448d89730d4a425c06b8fc30c5e442c08e80410b4d1a9670289e512e615d435290d79f86353c3178fa590f206047d24127949e2a0c86b8fe3024e2aa2884c41d08420c041ec880f075a349c2f78e0513c2276c4f288eb190a246c4b98be51cb2401419b82010fba298c54b9109221b425c06b910b9a9e18b45ae8b811ac613f42b285baa2132bfc54b8a631566441e1c690b4a1a706640a64d27963234a45418a4f142630a469390d288e31074880847116062bcc2f78e0513c223ac5328b0517861b643758ec088e30c041ec85ff1c0a27844ed89e511d6246c4b98be51cb23e1480283370402037423885570b762364298870d08b2440c882c4fd0c59440e26d893700ca28bc008447181ba17fc70289e512e627844a28421149e2a0c2385101a14e2c0c58690ff8bde43f66948e04a1f714c422c8b5ea1f318e436186789f7b1f4c7de50f7803625ea87ac01b137d43be2a48632a12f3bbc65d8ee89f833f5407441e5a12e07ac20e81e5157a2aec8778fc1159143ce4f290f192e618ba877c5b50ffa0da41ba841d157628ec5378421101e0eb487089e113ca331464289730fb242d4301860521cb4394875cc9b0a6607342d3859f115a158c447810ea1cb1074210887310ae22cc49f81cd0c661e4c2a450e187b2381440a86030e4a3bbc51d89ff14de21bc56290bf17021d043a28ac720322b0285fc891217e2d7466290df8a6643162d3859f0176043a3feca3b13fe29bc20e842106020f643fe87dd1396313464988f91c0a3bbc40a8e59066e180c15880d7170221546a2887516ba22ac46889a510de1e040ad874714830ee410382848ffb28ec4ff8a6f07b21f744e589d3189a324c4b98e051dde205472c8603056243020f2d09703d6079452087fd06e23f9620e85ab1fc91ff60f2837106d210745798a7f141e1a94210830107b2203c1d687fd13c227944758cc512e642d430186052182)) (q (ReplayFast.packedGroup 6 0x32f27d1c41d1986107408d8ee70b36144c22f8d3113a625cc7e183731396324c6aa8be7139231c464881eb08420c042468e210a4e14cc64d84f50b4e047419b8339079e0834417874f1641388604289af1c423e8c590820d1fc23f343c44fa386e620dc4428af7105e0f3c4784e218d9a38845904ee7831e031407f4e218d8e1b3435e8837110a2bdc6548af883cb0dcc0f28dcd91f61f720f2c37321aa079436787db1396274c649897317ce4114615c781083a108461541e586e6107418083ad03ca1f744e58c930b5a3292457c41d08420c041eb88af21ae0cda615cc2b10e622bc45990189987297c41b8a46994b15a4401860f135216542cb8d170bba03540c780c502e2117c2898337012a021c1e784f516de20ba457c3011dcd221641b875f0e9e2bdc57d8453841a1b347e6427f8602068413f8421083a22145658a6f14762afc5648abd1576155c2f58837158e1dec3c08fbf1262114c1ba8dcc910b107421088af06e222145878a0f14fe292c5868b0315e634c441b81eb1396274c5858c9312e61e046aa8fbf17023dfc2f6862c910b40e46528b190c0217f444248af883a22bc5878a0f14fe292c5868b0315e60dcc41b8b0b0d9e1e043ed8fbf1396274c6498973208a330c2f8903e9987292c53f8a0f185710843c0887311661074180901921ae0f5c19b48af915e17ac30085fd1426293c5418b1906e63fc464290c8915f10742108301115e2ce458c8a63152e2bfc41b8b350ef61e047df893108a7155c7d1896f12da251446c89550afe16ec22984ff09b522be7f888af11f7274c332c9731f8509fe18081a10b6a23ec210841d04fe2b2c53789ff14762b2455e8abb0c0220dc563878116ba01748238c2b06ea34c45d0866498571dec562877d158619543ea8a6f084228ec3c08873116610740e685550f1a1f6435e87930d6218cc2498e208f1b1df421089cb1392256463890368ccb0f5418087dd1cb242ec4e582a511f20ee213fc41d084217a4661837104fe2c3c5408a11141e29fc5258b0d15e6200c69881eb106e272c58590151922324c36787811aaa2d745c084fb0a1e142c61182b520be2c1215ac755105d09fe1b8841d084216d418086010bfa038c4428b39144e298c54b8aff106e2cd43bd87810efa2cc45ae8e15010a2cac02e9047118626bc32a83d504120b6480288ed11ce23bc6318be1183a09fc1dc82b502b61e3400590c684ff298c513827d04fe3a4c84f87550cca2c8a442c0e306e210841808d3103d6272c4e98c0f192625cc5f383391f8608341008c2b10ea02043c3878520762212661c41d08420c046618b0f141e29fc5258b0d15e60dcc41b8b0b0d9e1e043ed88731396274c4598c9312e6411480c8ee787ae3b9a80cc1cd1efe18ca661c41d084216d4180860120322ce45138a63152e2bfc41b8b350ef61e043be8b3116ba2cac32a805d208e0f54104855520e60cec06e815b2092168c4a788f912b20ee4786827d198541ce3be842111ce31c445d9037a102167a80cc41d08420dcc0f58ff11396274c649897317ce3f0c86a907291f716d418081a111f6108420e9019159629bc4ff8a3b15922af455d83751a62038c41b89cb13a62b1c64989731f0a0cdc31683d51efd406620e842106e232945878a0f14fe292c5868af31a6207ac41b89cb13a62c2c64989731aaa42ca652c371083a108418080e3194a406459c8a2714c62bfc41b8b350f023efc02e90b507aa0824802903711ce156c84f8be104fe0ee402f815aa16b298c513837101c6329408d8f8112de251447590a12097080419c501986e2038c6528d311856274c4b98d4ea01b1d5434b4d5586020f5c6aa4cc39d261d545914ca58146027c04e8635026222744b74c2b81c60dc41808d3103d6272c4e98c0f1926322c5f3833904023e5c01e803b025923ee0d088fb159629bc5388a0114762af4210841d157620dc563877b0f021df45628879194a2b0a47dc1a1084210746158b0f1502284453f8a4b161a2bcc1b988371616405436787810efa1f6c43c8b07190a22b432a88fa9857330c54b8c2b1f85330e20e8421115e2ce45148a9914c62bfc41b8b350ef61e043be8b3110f22cac652c8ad0caa23ec4a28cc5216e2f3e824906e91f70c0447d896f0c5e07340bb83d702f22dbc1dc827d1d2522be20e842106e607ac5e78ff11396274c649897317ce41cc317862d14ce291c0e68837115e297c2a38b80985732947f84bcf86e61f745d08f84876720dc51241eb86e6430a0f2cab5154a20dc55841a183d607940d083b315a617bc5398a3f14060eb48068421083a2b3c8888ad50abe3a844f8881721f60f745e743b387662b4455b8add15a617bc40783ad0842107461589e113ca32144b98417159e29cc51f9107154130ae569841d08422b742f78a73147e280c1d689f1102e1c9415983dd1856330c1be87db194a3f92661cadd14e628fc5018cc29f7f10845ae41a183ca07ac7df81a0979f29cc51f8a030e8a1ce45e74fbf87662b4420e87d31f7e2b3a7dac74513d92f3e5c08adb16ba1b7c3c38ad6882f0df43ee41a183ca2b740f583ad07662b445398a3f14062adc5e7837d0fba272c4e489d3190a313463889731cfe108420e8acf1fca17a430181a116ba2e041ed88150e4a1d1439b87411f690686407852719361e1c29987850f02) (q (ReplayFast.packedGroup 6 0x2f844b98421152e298c54c8a290602435c6a7862f06763efc43c81ff0402082410688d3115a2c8c0e6817702f20ee4142878320a62caa4cac7fd03420794407883d159223041b883690c0a180c2108575152e298c513842507b20c044ca90bf11d633144448b810412436c19d48c19592230454b8a63144e2b2421283d906023c7458c8f891c0a10844f089db13ca23ac48d8973177a0cdc8028201221a435a693cd631f7d1ff63fe837506e628ec53781a103ca203c41d878b107a10946938abf0bde3da2693c37306ea28ec537878b1a4e3da670289e512e610846a7862d0c5e21e44568939039a01842a44d27884228ec53786030c0a43844f089e5198a32144b990e50fb11ff60f28d270ffa43fc55f47fd8b6a1ff2693c1e51a4e2302792c5ff21f9230688090a71181349e69381e49e3b15d44604d278aea230487f8d269c431a5c5198720994b28cc3494ba58ae20c643e74a858dae19343af8692911f17c44474a61966218ec5914a5d8c5e18b40d381cd0a8e3ec24b3c3170cba1f3a47fc3171749223e0a985bc8a0316f428085c284ff115c24d41e584fe15d40d083ad083a07945648b39144e28a454c8a63152e2bfc41b8b350ef61df45988b2b0caa223c4578b190abe23fc4b34a1581d20034057849b0b5127e608785a892cf1e042af8fbf126222243bd830112ce41cc03183d504120cec074800d02ae436426d894f12aa170a47fc801060205dc2f883d702a62dbc2de871b12c209f447f83b892cf157c210887311663efc20e9019170225bc4b685ed198a25542de85a302ae4122457c7d50caa20042b4860f0f1a1f3c18c8317194a30ea447c3ad0342107457f8837166a1df4595877b16622a645148ac9023607ac3c68b1906e22cd454b83010abe22bc4479073200922be18090731aa9223e2af811b14c62a5c59a87811f7e1df45138421170217b47c0896f198a40dc46c478d8faa195440085690c1e1f3c2ee8319062e13c461d41eb8c4e1f5432a88010ad2183c3e78319062e30ec27887231472179414d8ee7049a3c9453041e584fe15d40f28a67153628ac565878d1c420dcc54d8a67083a10843ee81eb139627244e98c9318e225cc4578967039a22b444790df10f11e360f28acb034220ec13f85750f1a27e45428b1a93f32b2c1b98d311396324c6aa857513a625cc0f585b512ce272463889d118c632445158a9b14ce1074210830113f20dcc6498d5519222a745158a2d1536299c21083010faa2974599878508a63efc59286d70c9a1ac424985a7023a412c50a4a5d8faa15a440386550f9e0c6418b8c3b09e217743088f6e8f1b189c0f28acb06e634c44e58c931aaa27446318c9103d6046c0d0883b14562a6c533841d084209fc2ba83010f1a27e659686c70f0640bc5998b250e9a193c834906d0d2d1e362b48373153a28ac5168a9b14ce1f543c68b3313f2114c59286d70c9a3db435986b10496093429f8f471e3a3fe418c81b901a5114e3c2845293f3035419c81ff041a4194592478d8faa15a451688070caa29743e78319062e27042788f6904a73b9c2f241e5883a09fc18081a1075a07945378abb106e2b1c3bd877d158a2b0c40087d50caa40841298abf0f1a1f6435e86c90d622b04250875513f1408631386550faa20042b4860f0f9e0c6418b897b194b3d9c278862b185706e42f2478d8abe1e32129c8010ad2183c2ee8d170f9e13c4067831712f5079613f81a103ca094c6158ca49fa33dfc8104ca5834209fc0f28253194938861b9841d08423fc44e589d3190a324c4b988af219217b43178d4f1987073443988b2994b1074661837308423fc44e589c913a632146498c7112e62f9c4578fc3219243ac43988b3039a0a0631985070c5d094e20e825319860a0431348858a1618b21d8c24d0d750a0630788031a62274c4b989c918e2272c6498373083a0c0414085330f0a326c2d3811d066e0ce41e7820d105e0ec441b874f15f50ec659782b516410a0669889d312e63f0c7df860f100615a41b98d311396324c6aa8be7139231c44cd8c9103d6046c20e842106023884246859b01aa3b9c19b83390bca0f3c1d88201099e20bc15a8a150e4a22142d18b2f0f661c3a129c3731a62272c6498be713a625cc64589c918e227444db81eb0d9e1dec3c0877d0c4e43547e18c931aaa10847df8f7f170218b4287879719223f0c6498d551f7e15a4307830104a60354140859684a7324c19c820104a604b450ac1091ac615844ac84570b3d0a062b4860f2076166a0f2c373083a09fc2ba83010342079450a8c2b194a1f742af89cb1392274c4ac8c9312aa31c44b9828117ce167c2d1820d1fa130ae1b990d50d9e1f6c4e589d3192625cc8228fc317ce30aa7e4c4cf0e31285620e81a1142a32942ba8a849f47091c1af4ca595ea20dc58b4a859a62274c4b98fc3139231c44e5895519261084180855f12b2167c7e48280942b0dcc69889cb192635545f389d312e632440f5878b0d9e1dec3c0884121aa3f0c2108f7f1f7e18b45c085e90bda142c27d850f142a2a1458a905f1846200415a8b1083cb0dcc18083ad0ad2200c30785dd1a2e079408d8d3103d6272c4e98c91192625cc5f38d55194a3b9c2cd8fa30d9e1dec3c0877d21aa40ee2378fc308423dfc7df862d1702143c25484b7091a417c58e8b1f0faa) (ReplayFast.packedGroup 6 0x10945398a3f140a0eb43bd84210efa1e0456c8ad7115e18bc5698cc30abe223a3c6c17903d6272c64881a115ba2adc8028ad50d9a40f441b8adb084a15d45398a3f140628141d6877b08421df43c08ad916ba2b5c457901912422b4c283878f0be21e320f5c17903422b7455b900515aa1b3481e883715b615d45398a3f1406046c0f589d312e6353c4e58c910c5a18bc7df85470f1e071c490878da07e2e020f5c9cb192205e40d08add156e401456a86cd207a20dc56d857514e628fc53a8a03140a0eb43bd84210efa1e0456c8b5d15ae24840f5878d15a617c42f68b810e7a40fe1058e94a07b05e47ef501982f22adc36787d913a625cc51f9018a00b05e480281a0a03318cc2108781030a429a802c41d159e20dc56d877b0efa2b6456b875519531b6c6544fd19bde18c2750d0f31c0930ae2ab857e945b07240c4862e942b15a4307859684cf200415a41e983d243320f2c5b1147905e60f281a1145a05e41338abd0bfe38144f08cc5083a2aec3e98839158e1dec3be8ac515861954372903f0d61099e0bc81e50342107455d8839158e107455d838f0efa3a745614179945a07940d0826702f127c665d8e0482f30f641808421083a05e45798a0b14f6291c2ff8e0513c227944a288eb12e63a844f4c3711a4505e641c8178916732ec19b417993e20e3c85989e913ca25cc83889e1198a23ac20e842102f2017c61590d7084217fc58587810efa3efc42b8889125a03a42b18a1482f327a44f2897320e2276c18083d913c223ac80c8be1130640140bc88b300c2039419d8201041a3f446a78fbe9fa32514490909f11b240f42c248b386020f644759019083a10848768cc30c5d05e61809019083a10845858aa70fa61dec3c08fbf10e6234c49088b31fa201840bc86310b621e4c3c78a3d160a083474a50058c0a4012838ca7f0bfe42e2802c6030bfe3fdc3c08b0a93d30f647028eef13d127c621083d906020dc484b89f113c2276c4f288eb17c2246c4b99019177a0cdc802820101c6035c53f8a4b16161dec3c08fbf1fee41c42fc910a93e30c041b8909707b238144f4c8150c0617fc5078a7f14962c2c3a087811fed099e516880f03ca06844f8883f04ce107455287d30b5e0e54325c6f70ff5099e1808371212e0f64210841d141629ec523826715ea17bc70289e113b62794475891b12e60cdc5de900501ae0804885426786e2192c3e9830106e2425c4f48266a0e715842cf49e9883a291c53d8a0b07b20c0436f903313d22be2325c569083a29f450683d906021fc43f7864b066e2ef453280d503fe2bdc2cb861117661934327906995f23db63c18afa8c9716d420e8a4714f62834505842111da239c6178c6317c2279c437864b15f61e1c4038f6d15f14066015802d0675311e3e987fa93e328b483489f1008200f452785ef1c0a157c4f08cc50b5127c6839877d0f0210843bd81e5145a41a40d09019071e10941ec830113e227844ed89e511d62f8448d89732102311c85c8fbf11a624c485d8179198542ee31885470abe23642dd845909b542e6051809f0c6142062f78c4693e30eb47028eef13e2180c2f7874114262a0c7fb50738342079451690191072297c55883a720e541a60f281a1145a41a484050b581463dfa840c839071e4204859ca3714be1df43e98e4714ad05e602f8301030205e419d83b904020a12840c38f107242042da877b0f021df462350a79f86330c3194c47884215d41ec83010b563a7450d8a8b0fa63efc43c8a3d1242311c58e820d0e7241b44f089db130623ac5f08e950cee0cec03180610c7e41c2840cab120e71f4c2d787fb0d7a2a4c51184210aea0c047238a3d16522c843c3820d0c723efc43c892120da27844c188d91aa219e42b0874308f141b61ec8e051dde205430187451a8941a60f28a2d0342406641c830106e2425c3e9838f0b56293451e906914be4062834ce8b20cb1df458e501987b20c045118a9316522c844f4c78713d23efc3a1874517013e060a4814b032a075a516ca2d0342079456588351fad28b60f281a11f0240645168feca0a70e9c824c7d11c8d40fe2498d4aa0771bc434a4a2d90722cdc3bd838f0efa2ccc59686550fa62a7451686e50d621acc24f84a1049609344e090399ff20c6408b8360a03320d441990191fa610745798af520721df43e98aa515f240de1ca8e46a033200c80c4e478b62391a80cd0191fa540be18c83171385406620e87d30ef61df457d8af90caa1b9435986b10496127c5d289c29f033e047f681e51f0240640d05021923625aa80cc83911832cdc1c788c09fa7107457e4f8183423e040f24fb1899a1a44264851d1f1314dc17e4f818fa620cc41a841d141a2bf43bd8afb0efa200457c8a4d1edb19543e987ef0d660d5c12587cf1e8615b40234f698fa23f4a74ec7d1149930ae18083d51d3923063e9877d149a2cb2456c5ab167d1ff661585dc83cb06840f2880f107a10943fe8ac911820dc44568b0d0bfe38144f2897313c223ac4a283d9152e298c513830108423a8686b8d4f0676160485c8fbe915b1ff40f281a1101e2a5c5318a2710760c044568b191f12381421089db1236157c45d85bb1d4218dc3868b2320362cc278ec6ed132b1d3434848ad8ffa2b240f281a1101e20f44608371107610941ec89951c0a27844ed89e511d6)))) (q (q (ReplayFast.packedGroup 6 0x46660a681490366075a8c6cc150026005400b917f13823b2c2d58a112332463450e85e90f82005c00a80131c8e1b944d687f7106a20945068c77232226e28ccc7c11066465e37b87f6a32b1d3c38c4c158026005400b917f13823b2c3e69173182a20cc3f887ef232700dc01880711f1313247c484cca323072c69a918b99b618ba60aca110aaa0da42f482ff0f96005c00a8013072a26b48c587f31cd6286418689b9182a0e4c106897aa31f0c34502518d802e0054009916ea3171f0400b801500261fd437b91898dca461e01291858efa26828c1c7c10f960d5c3f986b6a3031b94359517f9d9601b4038880f0f9a18948b9c5ab1cc945be3be8024a0771aa4085901e9d971f3400b8015002626a4508855522de270476589c3002a004c00b830d13720c5450483d90bfe155481d82ff22e540ee1c78315141200540098017061a1f0401880350fee20e401281a10efa44c450e4ecb862a282400a8013002e0c344dc8a110bfe1f0463289e1128a23ac69989fd072a40ec50c8a491d9628028bec0e522f711dc8bcc47516e940ee3e58037006a40ea8bbc7250e721a5c50c51758bfe205a8b9c017002a004c37886e51432268431c881722e322ec4ed516f862a28248b7841d141945be00a8013002e0c344dc8315141220d45e186fd02f145b629e85e4a2d71d141f2881a9c2f083c70b516998e2168a8b3c7590eae01e28b2c3a122c703ec1a75161879e0d4a8afc6f70999457623385370949456e24b849916bd4566207841100f12eee4158829081e10445dd4cf5905620a4349819f19e9455e2ab8ffaa2ab278440a515388ba12928a8c7bb0f820f1c1e682bb0831453e1e382bb079945361128692a2970f8c1b5820d2293260c47591478cee45163da8334a28713fc23c51418f8e3b3289fc63f060623625b9c20716e544f61f4913b8e8a205289cc63f0606256289bc38906bd44d61cc889ea267195c32c89baa26309141c98276a25f035c18283369f1720e47c54c6d8b2e16640cf8c6c976f3dec5db4f658f8e1f2c7b2512d8d9a1f6a895c01b003a0112478c37311e144a658e91278f062c7a892c033006e1672891c6c70fb544862378594a23f1e0c583511d891e261288dc5570b79446606180fea22f038c6988ba197420cda152c1df054a0a1288ac6c9158144460f18212a21f1554886c5a3221736b43ee51099146255a883c2c105f13e5e2aa80dd1f2d44062fc85fb1fed43fe4ed891b0b7543f660e88e29a470db469150fb8aaa2af2876c2c9082543ae3658e19841a3862872c77b21c31df459350df88de03542c14c5f8ed2317a86dd08f041a2a1a86bc41d15fd435631d88ba9df3200477c50cd808200f42d250c980ca24fa5becb7d1a89431e23b873b20bd430e31d90bf8e4e19d285dc37306d62bfa76fc8af160d06860d0817902463b7c41c8fdea16740fc84b8d45214f180c39f8812a12f1814840c3dd102d3e8e18b8fa29dbf06840f3880f107e05e456d8edf024541c64918870a07f0f6c81cc74110292eae6628945175641ba7e3c46f13013b7e1c787d314ea28143bd877d15b22b5c32a86e50d661ac4125824d093e128481c80469bdf251466289731b4e3b7c83742a99bde204a091c1e7101e05e40d0883d10762adc7e38421084a2b745398a3f1406048c1be8aa10fb2272c4e98c85189a25cc73f8fe50bd2180c2ff85ef21822b4456983db0b5a15a440a8b3f0e8a2b52091c4210f16109456e8a73147e1f6c4e589d1139231346318c71024640fc3c388791c2a219446d8893009a41c412f825d05520b82838c6a7218940fe55084210f1610945398a3f14062b5c83888791c2a219446d88c3009a3fa4170805f00c640fa838c7d50dc229d450285270f0a2b6432a86b31ec6092c126849f18763fe418c8e6e82471f6c4e98973139631346428a73147e280c73f8fe50c0617fc56881230f061e1c56c8ff707b62054392874515aa4016376864f1981048e5018a730fb6274c4b98a3f190a39fc4e58c4d1fca180c4e48c7113a2318c3c58ad70dc21f5481f8c9b0f0a14cc8028ad90caa1acc11985a7024609741548b7ea07f108442b8ff713620f6c3c490198e6e2052802cc9b0f0a14cc56c86550d6608cc2d3812304bd3f1e55b8add0d8e2b5c3ea86cd15aa193435e8a73147e280c50286b31ec6092c126849f094230ec8898319022e0d841b487dd1396274c6428c4d12e639fc7f285ff15a2123480841e782f2068456f81e7106a3f7a7cbc10f0b4507ae36c869283cf05e456e8adf03d62b4455b81a103ce3e3c1be883715b61b3c3ec89c918e229cc51f84210efa1e04652ce15112641bc862810f001a3f1a0f3c17915ba2b7c0f58ad1156e06843ee89cb13a227246488c0f18c631c4652841d159e20dc56d86cf084229cc51f8a03156e1df43c08f971f7e385456a88931186079c2aa90c5208e15fc2268fc6994b05e456e8adf03d62b440d08fdf15be20dc6528ada9f2f1dec3be8ad9115e2b5a652cab70d9e1f744e9897313a2318c4e58c0f192229cc51f8a030ef610843be878115b22d7470a8ad7118622bc56a81e71f2e411c101863f0c5a1e3c33b41e785b21cf4105825903ce19da457c65510021d5436d878d994a1c6a0f5c17915ba2adc8028ad50d9a1f640bc81a1207a20dc56d89cb13a625544b981eb0f1a) (ReplayFast.packedGroup 6 0xd46be8a1d244a28041228d7704ed489682688e114310c8e1b48127006600d4912922906d200540098017006a049c019834b13720dcc5008c0f1922413450c89f713de009c746922d13421ed43db830506060c8c19286c1177219e42c0850f08ea17fc300884b138221c45fa873d004948a61b48017002a004c91589b906e6280491489c107f22824180922da09a28640938017002a004c74689a10c7215544ac522b879e005c00a8013238a45d44e05229879e45d2913c5550b494896506836f24470d445025221902a46766268910a09b467450e8035006e413290fc06d0026175c7bc521d860a256290dc24f06cd46763be8a2524364674735521b8c9e39aa90cc3cf07f2396450452178bd2204a90ac6f50d314036327900ca33b00dc01a919ca427049c019803524230ffc1a9520f8bea205a906c83319413f567ea80e6a417155c2fa85809fe70f7c7f95209879e0f1a903c5ff1c0948162ff8d24a4070a5c1e65201917a084a8ffcc4d1a4947f6168871a9d0f0f8474351fb900a20ba8fcc63d109547de37387faa3eb0f8c07185ff23e9252607189491a6947d619b88eb13c234928f9c06d006e00cc0388599224a15a431051f18f7a1fd263bc3a7002e005400985b123de00948c9877d18ed47be41c86f70ffd47b63c28878a3d7247c432804d01c611e28f4c8371055479e3a1905f23cb142c409503987d240e28e9c7dd1e5736b42d247b9802e005400991d31e5519c647187b912b2307461789cb0b060ce433887dea3c700dc019860f23c315a42cd51df8b7a47760a783c6a3b7038c4fb80271b96160c0c5850b23b30fbc42a890297eb20dc5fa51d78e8647563038812a3a7005c00a80130bfe3ba42b489c4a3a314c48e7c44f09b1473642a890307d9472e027812ca39322ec4e451c5824e00cc01a91c388120d4a5abc3f30789079e37a8694824f005c00a8013061a0c545048b57101e049c01287cb03ce1df450e91c18dd232c28bbc375222d421e0c581871b4d30561dd829a96af004c00b8015138245dc00b8015002630544df8b57210e33e28d4c3d91e1d4686120835c96b72d6c3ee5177802e00540098127004a1f2c01b803522ed463e107914187be0cd2093c017002a004c0939141138220dc8d45141901e049c00b8015002630544df883d231e45043ec83692341463e84389cb189a205c18a8a0907b2463a8dad1b50c5d46f62778098a35f0a5c38d50878f9a3ba600b8015002617a42ff89a9138939ae3c18a20824f049c8d44b57802e00540098c15137e1f2c35e8e6b14321b043668a1d19622802093d1af06d2005c00a8013182a26fc17f87cd0f9627dc4f78037004e00d409389a914222d5c4e087dd139627246078c4d1926471434b8a19237a28041cb83a3137226b489e80e31dd20ce48e182070c0e421a8deca19002e00540098c15137e0da43ee89c91396324c6078c9105fe1b348de88bb2376470430486070c7e18f41b482ff13ee27bc01388110e8a19ac3348d45066a160c5bd8a0501b20e644fe51bb989a46ec40951bd802e00540098c15137e1b343ee89cb192631346078c9105fe472c40988170e8a1d0c8e486730af646f28e4c7b313ee27bc01385870cf2061c8e451cb8f6627dc4f780270c0e18242bb86750cf21d148e4c2031b19471600b801500261f2c01b8035238a286434a874d0dae28848e3c7831341471600b8015002630544df89c106d21c9478787dd13963134409818b0c0e27246498c0f19220bfc8e1897b0d9a47028e1c36913ee27bc00b8015004e004c1cb83a3137226b489e80e31a8a0ce41039035117619b42c151c185fe463c8dfd05f041a46e62be833896af049c00b8015002630544df91af0f8e333441489b90e4a1d7c3a78a1914420e2c4bd83318d9a2d5a093c5e9002e005400991af06d20bfc8a089cb139231340938a112372286419889c1102615548dd51bd8672463a8ddcc0f12b219a42bf433f867219cc2c34331802e00540098c15137e46bc1b491411392049c50887c705fe0cc441583cf067e26e41c6911713590cc62f483692282272c62691b91432272417f874f144218ec19851b98f9600dc00b8015002600d434b87250ebe204c4e05141802e00540098c1521131f744df4127802e005400991af05fe46e44e0860f12ea049c844874f144218ec2af88ba824f005c00a801306d21f1c4159141067e28244dc838b024d46e62f48017002a004c60a89bf235e0da43e58037006a1f744e589d3190a31344b98813102e1c94159869714321d0c2f491b793ee27bc013862f1a9e39fc8dac1a9170545fe20e917e96af0dcc106863b16ad46be00b8015002630544df91a9061a26e48d78373140246c637d919ea35f46c437d80150026005c18691aea367219c02651b1861a46a48cf8017002a004c8d7c9b9024e45fa8cfc031006a467a8d0c017002a004c60a89bf0f9600c401a86bd1cd6286436691a0a35b1b341068b56a35706e41e451a9941a0c548d3c41d1411469608391a3837e05128d0ca01233f0bd413d519d8e9a1a5a8cdc6b3059e0bda8c6c63d0c7e2dea8bfc31512f13b2e0378031006a09dc13d82cf05f539a6734833698ef1b9450e4c158f821f340368037006600c400b801500263b2c2f4917f138230548c687f90b3220d44128a11141a31dc4dc919113fa)) (q (ReplayFast.packedGroup 6 0x27845c6ccc520dd0d2e00b8015002625ec8268a191292009436591a50e720c8c09389f70066009c01a87e11bf63c3c4e583cf031632446268c93069626e489e91e7235a417c03287b50c7a24948df84789293005c00a8013129225ea504d1fd049d25268d28323209a28644a488ed13a22e348e28a08971b46946758017002a004c63a9225020e28a463b8b8d135925263c591a519d610941918127002e0054009894918ee26fc91187dd12f2272c91d8c4d06be26e41198b7e92931e2c8d28ceb084a0c8c0938017002a004c4d6894912f231d41af810704662e344df92251396313491d8b7f137148ee0938033006a0fcc1a54b7fa09a28643668c63172a27dc013820d23ce44f47778b7f04b12e3600b8015002648b48f789b90b5628442ff906f171a34d24a4d1a519d60c8c00b80150026488c514922d23de26e42d5830107b228442ff8948a44746948268a1906461f744e58c93238b29949168a04a34b005c00a8013234a27028cfc031002e00540098035233d469600b8015002633ac8d2922f137e0c8c91d87dca34b33ac00a8013002e47149238a290dfa20d43fc85b1034246944bc922318e9491e35e83230fc248ee4e48c712475490e08c8360a47700540098017024e0d840838f9320de25d491ad1e3138948ce221843f0f4620ea911c06f002a004c08c80930366093c22386df05f14696093835ea33f09dc122919f230d46162a182d50f553ef64f78027060a0c0c5bd4ecb884a06841f74ceb941a005c00a8013246a26fc9118ceb004a3b2c4bd8323209a286436487e113a226dc8c28fbd05ba413450c86c9006e00c400b80150026131c2a187970e4e1df44dd8cbd14393ef67de8a110aaa005c00a8013246a26fc67580250646413450c86c90fc246144e48c71024e491a8c2c017002a004c6d6c7d5230933ae037806d246648b420991a52466282450680150026005c91689b907a20c0491a89bf209a28647de8a110646049c675922506c20d7c4e58c9314920cdc50080e30482490c4fe4ceba446005c00a8013246a26fc7de8a11064600dc018854d098e124c25089a10aaa1f746d68ceaa4673ef45088017002a004c91a89bf06461f744e48c710aaa48cc8d29223024e48ec923c4931a1e169291dca11006e00cc01884c90b6648ec91bd093028933ae191904d1432049c2d28e73020e33aa8d2cfbd14220c8c00b8015002648d44df87dd13a625cc4e48c711396313460785550f7600d40938033069626e49118a0d006e00c490291a51382167c2f48493105a20bc3ce84c6a467488c00b8015002648d44df8fbd14220c8c093806f00da00dc018803524661ef43dd87d51e961f744d08419139627244e98555181e31c44b9878313761d3c38d8297246e41bc2cf810709260d74263824f0f4a09ea91bc0150026005c0938f4b13723ef450888290bd24692919cfbd14220c8c00b8015002648d44df87dd139231c49195223824e00cc01a92372445490e08a8098a46f0c8c00b8015002648d44df86bd0fc2274463189cb192632447de8a11141a48dc51292430df62802922cc93181e27dc4f780270b06161c3db90350a1e3a1c6a252438d7a413450c89f713de005c00a80270026083437089a11aa243e423b847524720c141818b7b1096490419e83df07c221c2920d04d143211d423b820d13ee27bc01380e323d63ee41568260a473413450c820d13ee27bc01383391fe6038c7dc52378646005c00a8013246a26fc35e87e113a2318c8268a19141a049c3c5923712f61bfc10682dd0faa0964119835ea46f005c00a8013247246128fac5ff23e948d691a89fd0b6248da91acfbd1422005c00a8013245a26e4506832301c6072c91a812b2213442483752358fa6049c68752298dca131a8fad1f50f6e34ca8d2c033006234d4837862f234a27f27deca0d002e0054009922d137248d491489ad1f7a072c920883313821ee46f95241802e00540098a0d246a3ef491489ad0fa6072c41f91e312ea490431785e90b564492920c55f024e25bc6628d0f0b4548fe20f8b82a46b005c0098015137e48d44d68a0d024e00dc019923f1b7617a42cd87bf06c148fe91a922d247b041c8268a19002a004c00b89b9141a0c8c093806f00da1f7408c8f41139627240db8c4d18e23e4c4ba91e3138210641f18d791376201c68b83c70bd23814504523b824e04ec1b0523780da00cc0189198a46b01b401980310b5a4662191c017002a004c191923713410c8e1b48017002a004c19189c5246a26fc91689b906e6280491cc1271d1948de00b801500260c8c4e29235137e0da491689b906ea27f48268a191afa274c4b985ad0026005c00a8323138a48d44df8369245a26e41ba89fd006600c40a69125037e3ab291ac369002e0054009922d137248a44d6836d138616ac47b883523e548a6036803300623f8c2d7814d029206cc8f9883503ad0c8e19189e1198a32149148a2906d21f4c919c1272463424c1b0522b8bfe2602191c0150026005c1b48323145248b44dc922b12f60dac1b889c318ee27f2915c32314520da40938017002a004c74686fd134248ac8b7522f906a1fda915c369233e48ac506522d824e3d2a915c7d3024e005c00a80131e961fdc4dc8833240a2702898c031006a1b9c8984323a4520c8c4e5522986d248968268a190062) (q (ReplayFast.packedGroup 6 0x38c2aa85830646038c8268a19038a08345268911113610941a5831f023609441d589f713de005c00a8027002611dc23a8bcb067223b45ca8d350bd218046a28bcd0fe21ee40e585eb138204c409589750212200c5bd882d105218fc1e787250862095433b4bcd81c6413450c8323038a083401b8a1d084a0d2c18f811b04a20eac23b8475002e004c00a86e517960ce44768b95149a23245e68a2523ea48344e04bcda09a28641068037143a1f541918017002a004c16e86cb1c3209644dd8233219d2f2e4fb80270f6e3ef42c086011a8929368268a1913ee009c6078c9306720cf43db83e10b06280623b8dac838b0c8c50088511396274c64581c490a3005c00a801306960e4c4df83230fb90716071904d1432303c64981c506723a1c103885108ee11d45e54851981e31a201bc34b0646413450c8017002a004c5268a0d10a209441c98391070a26fc4d689b91afa272c4e98c0f1926322c01b8a1101c626a40e283390026005c00a834b10a20e144dc8a4d141a0e4c4df8391135a00dc508904d14320c8c1288d7d1396303c4e98c8b1926038c4d481c51d0e32443608639040e2f349228674979b413450c89f7004e11dc5c08867009e33820e2c0e3209a28644fb80270f6e160c23b84751f7a21946a2804f038a04c25e5c9f713de009c6a28b8116f6219c08491ca93530f7c107833c806f004c00b8015179625d41a58851072226b45268a0d0396413450c8393137e35f44e98973139231c41c28127006e00c491e855f1b76167c31985e90926150c263826913521efc1b34bcba09a286400b801500260d2c4288393137e35f44e58c4d070a26e45268a0d0ad2478c4e08ee91a4921460098017002a214474089c50ad225d48268a1912f60d2c5e58389137208341ca89ad0aa61b0c5268a0d064627dc4f780370062009c0e58ef1179a3e4c2cf81090216124c24b901f1cca16ac4b784c911961bdc12c82dd00493bc60098017002a214474089c50ad225d41a58bcb072a26b45268a0d03960e244dc87c512f6413450c894f198a32444b78d510c5e1c942f485ef224a27043f888289d03005c009801506962f2c1ca89ad071226e4428855312f6293450683231d013a2e0838366979721442a9904d1432005c00a8013137e35f44e889c918e22f2c4e9897318c629341918037006600c42cf85a30926125c0838e8b138a15a44ba8ef313fa16b489284c5028e17a42a18ef09de7413450c8017002a004c4df897b0d8628344fb89ef004e36ec08581090be217b480f8f4b17053a2e00b8013002a413450c89bf1afa272463888510aa6167c24989d312e6274463189cb192229345068037006215d474589ad0b66072c4a6cef30989214600b8015002625ec5268a0d209a286401b803110a215d42aa907122e626fc6be89cb1392274c6488c7112e63a2c4d685b30396167c4a68632a2e721442aa8017002a004c4bd8a4d141a0d2c1918389072a26e44d68e8181c6072c740894f12da39961a580370062167c31984930a8613143f984c690a3005c00a8013138a45cc0098017002a27145268017002a004c4df8a0d006e00cc73285ad135a21446dd5071a09a28643618a4d141a0d2c1918017002a004c4648c6313a21f845148389072a26e44d680e31d013a2e8268a19002e0054009897b0d862934506863906960c8c1ca8387137e26e46be91ad041a272c87c8c931d153d2e16b820b04b13a2e740850d08ea49047de92389d03413450c820d1922324c6a890f9067a0ce415983e11cd7413450c89f7004e14346d6c4751f7a3512675d04d1432005c00a801314ca1cbc4bc880913752dfe00b8015002627048f18a1101c60ce419e87b70602476a526d04d1432005c00a801306960e3c4df8d7d139231c44e5838313720e344d689f713de009c52689750abe3e4c89c859f021604248ad4a4da09a286400b801500260d2c1c789bf1afa27241c189b9071a26b41c5897b041a18e419191ad13961e1c64890f90a1a274c6458c71192631344fb8027149a2dfc08581a90b4e41bc095849718ef11e406f9070949b413450c8017002a004c4df8639137225ec8d6820d0d822dfc3be8a4c96ff413450c8017002a004c159913d067a27040719234949b27dc4f78b5d12b61e0c8268a19041a43e428680271fc21d244a4c3eb01be0cf21a5c017002600541a587d51342413450c87d3137e35f44e98973139631346488c850d82049c7a589b919d625245268a25106e46c44e087b912f644f48f391b6949b005c00980151b5a0d2a4a4c017002600541a587d51342413450c87d3137e35f44e58c931922049c7a589b90f7633ac19189491382293450091b122dd29368268a19041a354439292191055252600b8013002a0d2c3ea89a1209a28643e989bf1afa272c64881271e9626e43dd87bd19d61df451291b112f635445268725020e25241ae4a4d8696005c00980150faa26848268a190fa626fc6be89cb189a27440938f4b137233ac2128323149a1df45bf4a4d802a004c00b834b0faa26843538017002600543ea89a1209a28643e989bf1d0235f24a4c017002600544d08a091cd50d2e6758017002a004c1a5919f0df61ba48c3434ba34a413450c8323002e0054009897b1292009439c877d143a0d2c514922d149a26e45088e8b12f231d408385ff1026) (ReplayFast.packedGroup 6 0x1f54093806d00e200d41e38173012a045427983670466096416e8a250e321c943a78b67138100d61e7904d1432005c00a8013069600c44fe8395137e0e1c4dc839112f60c8c10686cd0fc2272c64983350f6a46b439287b7067a02cc4ba838d141a35344bc8809006e287432a895513ee27bc038841f0e32133c27985bb0b86149c0c48f9a8067004c00b8015209a28641a5803113fa0e1c4dc839112f608341c68a0d072a26fc19186cd0fc2272c6498d4d12f2202401b8a1d0caa049c036807100663de41e383cf066a1ed48d687250e3214f42794033802e0054009834b006227f41ca89bf209a28641c389b9072225ec106838d141a0c8c36687e11396324c6a68979139231c44e88c63192200dc50e87d5024e01bc0368033079e106419e833523c61ed450891ad0cf2424c0728e6b06ce08cc7a54033901219543ea8127078e487c3e74031869600c45028383141a047c0188a05024e00cc01a91610026005400b89c106460d2c0188a05071226fc8268a19070a25ec36687e1139631346bc89bb102a00dc50e8655069600c4502838507061f548268a1900de1c9439c8a250dc2466c1918017002a004c1a58031140a0e244df904d14320e144bd86cd0fc2274c4b98383141a00dc50e86e10f56150c0e587b90c6909563a281c587ca205208fd213234d00c601b8a1d0646413450c8017002a004c0e289c5023e083c428891313c20ecc50683df04ea288431d873304aa26fc0188d470049095600b8015002644c412a43b3a09a28641078037143a1f541a58323002e0054009838f071626fc4bd86cd0fc2272c4e88c9318c641144bc83b3227a27021d9c12700da004c8f183f9190605cc0db81b106ce08cc12c82d505b20ecc222485186960c8c8268a19002e00540098c8510a2270c1c7838b137e44b44bd4851990a3314475904d1432047c1078013002e005401b8a1d06460f7c19a87b70fba28a4898897b05ae072c51a891712e6399208fc013002e00540e289c5023600dc50e8323023e21444e08a01190a42240098017002a27145bf85ab0dca464a500c11f04ea2f2a018c275002e00540098a01079e0f44018897884eb244c01b8a1d0faa049c13a8ceb06ce004c00a8017023607144e288511382109418f8037143a0d2c0378245049a0eac17b8bcd144a1d3c36f88330f5133ae0098017002a07144e28037143a046c42889c1100219548f18071023202542798ceb14522f348ca8a2499d7041c0098017002a478c4ba83230fba2724670cc711f2509d60098017002a07144e28127006e28743ea811b10a22704400896f084a0c7c1a583cf07a225e413a83ab048a0d9c1e38c69836e046213ac013002e00544e2880104ea0d2a5e5c96f0026005c00a81c5138a046c08f885113820d2c5e583cf07a225e4402803104eb072c31785e9224a1fc441640318026005400b811b038a271442889c1100a109418f834b209a01bc03883ab00621dc4420882a806300dc50e8245024e01bc0188015006a1b8c13a82eb1d712f2e5108013002e00545e5877b00492f3600b8015002644c469b897a9797004c00b8015038a271408d811f10a2270401b8a1d14022dfe2d5920c9403244c08d8425063e00dc50e834b064600c401a83ab048a1b8c13a82d51ac12146212831f006e28741a58851140227845b34a018646005c00a8013190a422440785ab23e523b6365914a90a3203c8268a19002e005400987250e721cbc51289bb0caa214444dc6e31961214632a87d500de0eac36f8cbd0d66093417b87ab095a47ca08fc013002e00548268a19006e28743ea834b0646270c1c7838b137e25ec366820d0fc2272c4e889c91922303c6268c9312aa318c44d833d066a39643da87b712f219dc39288511af21ce44dd8a250caa1b84359823322d2047c12e4851802a005c00989c313820fe4428489b8646005c00a80130696270c1c789bf209a28641c5897b0d9a1f844e58c93192208340e289f7004e226c19c80df01ae23b43d986770cf2143476948ed8646005c00a80130696270c1c789bf209a28641c5897b0d9a1f844e5831f11da25648268a1913de009c31f863d10a6241476548ed8646005c00a801306960e3c4df904d14320e2c4bd86cd0fc2272c4aa8c93189a32441068037143a27dc4f7802711da19dc31f863d23ce2dd2476c013002e00548268a1914ca25e41e781270e4a20443978ceb13760f1c1e28655029e0a5c38c84cf0b8225d40b691bc91370f3c1918017002a004c1a589c3071e26fc8268a19071625ec36687e1139625546498c0f1922083401b8a1d0faa049c4fb80270f6a1edc18086770cf225e4392850d10a2204439c872f19d60fac51289bb078e0f146a28655029e0a5c7de844f0b823d8c4ba84a102da0262428c015002e004c09389c116fe20144ba882f0bd2477a0e2d04d14320d2c1918017002a004c07181c513860e3c1c589bf12f61b3410687e1139632446078c9306720cf43da87b7060219dc2c082b31022476a0e2c0e3209a28641918017002a004c0e283df1352324c48889cb10a209564bd82d71469071621280e3209a286418f811b06960c8c4fb8017002a009c00981c504a208341d58255128e252c5ca8c2f14920ce419e89790f6a0f3c1f083e313822014500904d143219e433d86cb0e4a2894419882a84ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dca91ec639224219e491e869b041a29c49118b90a48b212c0d78e14a4832a246be89c918e2272c6078087011618ac6b69241248a448408d8d7d13a625cc4e58c91190a1b0431c8a310136022404389f5011619d433c87250562491c7db9249153a1df473f8743249f1e1c926c065170224fc5ae924b835243ba924c80300d201ac4178d1716760ffc77352479afa272463889cb0c7228c404d89f50abe3e4c4ac859f021604240f0915a9adb0224043808b00d62a042aa859f171611bc2488d1b0afe11842ff85eb153a35b47db52459512165c920cd7d139231c4518809b13ea154c2b6856b1776168c4b4810b0212076c8ad51b59462026c4fa8d7d1396274c6428c4d12e639fc40987870e8a1d0c8da523d94ea48ee07d8596a47319e43da8338a46b132c8a984cca45b119438c522588de2e2a911c77d0df62a5274bc0a9014e3a5a62ac38300e6487c0c7819516da0f0c21f8809059a31541a6521f87060d3a90cc2f50f51413636e904ca42710345b751fd8fa61be48f9c3930fed478e1ff830f0789476e40b89e1128a321446c91cb8b020c943ee51c5804204028dfc80905321c828d7c351069a066c8d751bd861e0d348dbc3fb07fa01e28d8c3110ca60d441a686930d2a066c29091af859201e28d3d06f0aaa06bc2cf85331a3946962cf85330935467e36487d8a337204c40b873f07ba351281dc7bb0f820f1c1e6819f057601e24c5c98b18e2167c2d387870f6615842b1903a83c70ac419580651a8a25644d3866b03c61d1c3238b7aa327194c34b517f8a46067c03c45678aca159a8b9c30f22c545b60c68172a2cf17742ef880b036206340b8516192aa16ec88d8531035a02c40bd88731c2a2d74455884b1e1a05641838958a2bb1f644e589d31c4e25544b984772236353c31681ad1cb94566200882a9f37170c2dd81ad02fe3e6a898c805105a20a42018c8ea25720045b784111059449641688310f8a1f1c854c59b0d1e0d4a850c98311d6451433c508984861aca839c3d907d2241e21189071a8941c641b82f50f6141363718776a08300bc016867ca03f1f5435986b1093e092c0244ff980ca269c3a34fbd96962e8c6b34fbb81ea03f40b94f9d8ad245b468b4f9181ca3de466d8da6926b136c49a88aa935b29b400d801d003226b27c1c5470bfa18b27bcc1c90c0218ba7bac7cd0f7e0d7a7b8c4cd22ba13227b7c19b01fd3d1e1a880c91a293cde22690729777154c2cf401380262eea5dbc013176d3bee00991589df3004c8954c5f8026317a779c01322cd3bc60098ef89dd3004c7dd4cf5802633d2636c01318d93a160098e849da7004c8544ed180263cda5c4c01317113b2e0098ff89d73004c7ba4e9980263e725c7c013171d3a060098f709cfb004c7c1408f8026023a738c0131e8d39ae0098f6e811b004c0464045802601126b4c0131ad102460098090808f004c02340498026012261dc013187539960098e7c8edf004c3b74e1980263a626d6c0131df534560098e7099d7004c68a4c8f8026323a629c01318a52f7e0098bde9847004c61149d98026276259ec01316792ece0098bb280f3004c03c4b8580262e125b7c01316dd2e1e0098b86982b038c0e58031135204c48508867009d2f363e387cd1b62179a5e5c19f03260f225bfc5ad01fd2df68e487d896e716b40a34a4d8a2613ca514c2bb1829289616082fa940b004c3e087cb008e012435e86c51409287650e80250f821f2c3dc4a21832205c250ec01312d21f1c629917f1385286620e897894231ce45dc4a0d85720a6a3dcc0130f71281635b89a094030ae41a949fd8f8e0d3a4fbc0250ef626ea4f8c36906b927be009874f004a011c024877d1342214632a87d50d751ee63be8c3b13410ece1a78353073e08aa1a5c013008a011c5df43238026011c022838306b9049e1f1881a823f11dc23a8b728133183c2b4882f1da2166a038c013008e012435e86c11342195435a403780da01c45dc89ed006d01c680f8b5d04b20ab45c0406f8216168a036c20b006f080c5ba40358aaa160c106803108ea0ce419e87b5060a421c33b884b056621c2019c38b1e3500c610383030671009e1c5835c802f33f42c1401593e22ef2009d04d143227dc4f78017002a009c0098323069600c44fe8395070e0e441c689bf137225ec506820d0d9a1f844e589c9192225546388033144218ec8d6872f0e66270401a89c523c625d47c9855f0e0a06bc2e185bb02fe114a01acc91209a286433c8a4d2082039473589588067004c00b8015209a28641a5803113fa0e1c4dc839112f608341c68a0d072a26fc19186cd0fc2272c6498d4d12f220246268c91006e2874093806f00da00cc01a80710e4a3c4413a809902da047c1e389c523c6106213ac8090caa46ba08fc037143a00c44fe801700260054191834b071a28341ca89bf209a28641c8897b0d9a1f844e58c93070e26e41068d4d12f2274c4b989d118c61f5409389f713de009c0d1811502da0d9c1e381bd04660f3c0df8f4b067a03947c84071a09a2864366820d13ee27bc00b8015004e004c5b386770cfa27043da863f0c7a478c7f98335067228441f0847716f900d60098017002a413450c834b006227f41c389b9072225ec106838d141a0e544df83230d9a1f844e58c931a9a25e44048037143a19544e88c63189a) (ReplayFast.packedGroup 6 0x272c54089bd091a166c06280f52226475e18083cd14f145e61b4837506fa29d4538904b844a3ee637a827a90ff155c2fa864f15221a1454c87cb015602a43ee8c27139603540718c4d14ea483c4098e0d079e1c9454a83530d061eaa0f1c6851532203c044808701162a2492b92590caa197432d8a8d12d235f405689cb189a21fc1b4925b2226412c54091d70d0a2a646be89cb189a44f46498c0f22f2038c0f14a118e86204a0f1c685153235f44e58c0f1926313489e917901ca15544e88c631462026c4fa81e308ea047c5088fb914e1078e0728c910c6e28c404d89f50cea19e439c81e2a2f31554518809b13ea00c46d385830c12181c8bc504b81160224043925b2226496432e904b0d0a2a645448655151a35f44e58c4d101e495c43f8369227a27246388c930cb625a40568db10f921f0c2cd80d5018a00c468b8fb724ba1d0c92fc5f910254976626855f0b3e28c404d89f5092e2dec7778d44a0972a243428a9924b219545468d7d1396324440792570c6e02ac054904aa4b72a243428a9924b219545468d7d1396303c648865b0cba25a440792570f9218dc05580a924b610cc2cd904b88de19d425b87250e7234fa219c65b0cba25a45448685153219545468d7d1396303c92d887f189a36c440787cb0f921f0c05580a90112021c034806701162a0492e822b06a60f3c9078fb70bba412c3888415086620543d68739152949763428a991afa272c607925b189a36c440787cb0112021c034806701160e5c50881ff06a60f3c20a904b241e3eda825c7c90f862e62508c685153235f44e58c910c6e02ac0548a1090ff2a243428a990caa2a346be89cb181e324432d865d12d21f2c31b80ab015221fc825925b06a207fc508ca111b362a5439286fb0f55496e6d887c90f860224043808b01aa031407a85e11502482c7db504b9b621f2c3e487c30112021c0458a5914aa2a0406a80c52416412a43fca890d0a2a6432a8a8d1afa272c6498c9113aa196c32e8969015a1c043e587c90f7a18dc044808700d2022c889822f24b61ce43a18745152a4974538824f06e62994106867908de3bd443f84751502166c061836290ff27d404d8871146221fc11a884a9deb324c62683eb1dea0cf243fca31013627d44388d4510962344181828710fd497605480a50df609ea92dc685153219545468d7d13a226444e58c4d1922196c32e8969015a36c43e487c30c6e28c405480a50136022404389f50116204c6cd86751aa2083c103846f0a1629c413882330d5211345bd8d450c1217ec5408fb70b3603142f05259901e495c5448685153218dc54883f10e5e366a92bca890d0a2a643bac0ab01521af436486c1152a2a343ba87aaa4ab1f2c3de838b06c12e4e326864f1725494e38285baa4831a14864c58b15311dd6034806b0caa19343ba4ddd8302372686485489ab324ec2a44d219c1a2a443278dc8825304a431748598e723482342c85915121934546864f15221bc405580a50ca2022c25284c70d0a37746ac4d878e52361a6f1c5f51025377605580a90f5521666f185ab10b2393454a86610156029403592510dee49026aec0ab015201a40358ddd1ab949066df8469098d48f61e7833c90b3195442c4de39bc6393454a4de3a47a20cc41c87c907824904540859724a6378c5d65253a482392c5404de394fa1f0c0348067018a03d420c8de2a48302ac052806b0aea49049288e4d22be2a52928c463092149262ee8fb6a48f05bc2f252418de2193432880ab014a022c25284caa47b48f454a877d1b9e2a3291ec7bd1911412e2f08fb69c571b6c7154e29862a20247a187cf0ada25a26dec30320950c2e427830a9adb11bc3484d0988de342440946b98f7a1ae2356c7d50f9d162e2c58a8d146202ac05289f51ada2a2471486bd0dd21b843ec8a71152a272c4e48c9118e21ab42d385a309261ecc2b185610f02131424d846f125219e41018d628d5b162c5468d6d1c521af43ec89c918e2272c6498c910dd229c405380a5020e1ab41b4837d1b791ab60838a8d151248f453680a5014e051c06a814b0dd229c435e80ab0112021c04586ad070e1314889846f041a48e291ec107151a1b8454a86e914e21af454480ab014a01ac08581090d5a13142379241247a12442cf844b1462026c3c08fc48d5b1f54356849f17e60d9a920c6e1152a1dec54886e914e21af4237847f09561f5432a8a31013627d43c086bb16ba092c78689690cea19e439c820d153a29d44008f30a47b28c404d89f50f66158433c878104062d7a714c58b1ada2a245468a31015602a4052809b13ea01ac26584cd0926117423784911c521f744e589c9192231c42cf85a70f66158c2b08107035e1f545f98367048a29c436686750cf21c9410187ab1ac62a543c08b5c9c5302a405380a50112021c04583691af629b40a5814d018603ec4b4824b222609e41b98a709adb162c54680ab014e029436d8e2b09961334540849308de15546a5894f11ca303c4e985830fba03541b48d7b1c51162e05580a51ada2724638858b24822a042aa859f092648f4265458b9512162c2f48847236a2a72920c69b172248f63768e329adb1f645c5c69b0156029404586bd2469162e5448d7d139231c44e58c0f1922022c043862b0d8249045368d6d247a029c05285531776168c5c581070b16)) (q (ReplayFast.packedGroup 6 0x20049364f7f9cba3dfc54690378fa640da40ec5550bfe20742cf4f7f9cba02ac052808b0d361df454a85b10dee457c8a984ca9c97324c19e4e33951a392c7194e5d95323dfc54686c10fb2274c4b987870efa2a5421287831522499c4e88c63139231c42c5928f252218cc20f8a3101363972948c6c11462026c4fa81c90396070c70a88791126351486286a70df629c41bc8f4aa51f1b043ec89d312e60a040e58a6d0b5a2a042aa85fd251b11dc713528b855a0acc21851b58a1e142431a51b3870e0d327bfca9904d21f644ea886113a625cc4e58c911462026c4fa858b25162a543c091b30236072c1bd8dbb0b6618cc2ba85470f2a1e3c218818b083e46d47bf8921055e3a528d9c58b04d21f644e98973139231c44e88c630faa026404d89f514da16b454085551ef23e0c2cf84930d621aec374823314e20de416e8f4b04be2e048d9528b9532162c13484250dc22a6405580a90f56499c3928a9107e24a2631d8d9a84d3026435e86cd04d14a1e115834c815f02bc19b5285846207f2941c36d23e94a062b48fb6a4ff0c3489b4e418e722a5436f8e40a4fb1cbc31d8d790cee49ee1e781ff069949e62f78db2a4ef07b4115527586f244b2939c315061a49c60d08a78a4df1cf46a249198efa2a544198918a4db49a43e7526b8dee1eba934c5710ade25a2117c27b04f207b41175267815602a43d787ab0e9e20f2932c74f10513ca62438f28a4c728c404d890aa4c306bc2d1525d879e0da4787481d903a253a621cc0f128a272c4f08c430fb1496e2aa8e26a4b30f9c92bc609102d040e05380a500ce05340a580c3020549261ca87faa48320246d54fa786c23e9c1ae52258ade1f3a911c3e50e823c3a8edc38b1d19475e2b8816f101617828daca310136107c5ae5179843e0d4a88bc7390d9233e27eacd251f8b32dc9054f5587a62052726c10106a537f627885dc975b1554638859f0b4628c404d863908ae1e040d78fc497270b74218485f88c21f3a342c803105d09a66588a70813349043428a99172609a454686551eaa37f45368e4d152a2eb43ee89c918e201ac04c9251150202ac05285550dc2217a5d6c269151a495c5d64e4d84d22a3432a8b9315120fc45488685153218dc3648e0b8e4e366a6fec0990d0a046c2d94daf86a2030c68a4cd986ea445c0718cd89a730704317426981161a6c2348b9315121a1454c86c101322a043ec89c918e2155403592510156029426382691717041c2d147e7906e3332234c469094909a613487e694eb03b40a247e78f961ef41b342698d3602240fb9223049d051e1b3826906c102669208b93013211bc3428a99151218dc25b85ad14da051c54883f10e221b045468d7b0fba272c648867b0e4a02ac054877b1a7d1c463ec8ba30cf1051e3428a991726026425b846f151218dc05580a90caa2a346be86c11396324433a87251c9a34fa04cc0870112022c04c8fb7028e2a745c988470f92166c54485950fce197432d896901ea444c0778a6d0d0a2a641ba80d50caa2a346be89cb192600c44e48c71015a28c404d89f50abe01bc8ad859e8133051c54e8b93108e1f242cd8a890b2a1f9c32e865b12d203bc53686851532022c044808701ea444c1ba8655151a35f44e58c93018a1f2c3e185e50e221c5c8eb809890db183c31147758156029424684c6886726045404147828e1dd4219806b00ce203c31247758d3619344364433828e022c546843315121944252864f15221a1454c85e90156029424684c70d7a1bb43ec8d39152910ce3428a99028e17a48da41e382de0f2a0a3c1e30d0a2a644078433150229d454487750d0a2a6468687c903c610cc540859514ea2a24231846f028e18dc0448087011619e433a87390e5e2a5454886550cba25a407a9113172208346fe4a758f922cfa219c14701aa078c6d8868515321f243e18089010e022c03584330c9a193c3288a8d09ea17747db8b8b10fe482a219c1e30bfe15d40a380d50d0a2a6403592511b5e10cc2c0887f981e338a219c6851532051c6d881e30bfe01ac2ba9251151236bc67989e10f921f0c04480870116155c4098fb70e5e178454884331d8d051e0f1868515321f2c3e4863700d6165c54085ff028e29b443f836906ea0df453a8a71069e0d441e781ff044a2a249288daf102e10cc4f08a9113063486397867690ff051c5368db103c61f242cb8a810bfe1a1454c87c30112021c045806b0aaa1f7461389cb01c6303c6268a750afe34847058a951faa45e4327887f09ea49228bcc1e31faa11bc05580a51b5e10cc32f86e109993f5623780ab014a11a42624147814e078c3e48597150217fc052814d028e0da40838fd49c17194c32e8e0b15113f563428a990fba272c607855523a648944c041e39b621f243e18089010e022c03581e30c9e194432984f512d217747db917914da3f5454080ef16a53f56536855f0ca2194c4b480ad0c9e2a443428a990c9a2a3404d89f50bea476c92b87dd184e272c6078c4d137a260490788130a1a421c19487371fa9495e05380a506d2044c0a251db8bea1a1454c86370112021c04580d501da482c61391131282476c19088baa2f3078c3428a99015202948bc80870112022c3e187c91b6201ac0f1864f0ca213d42ee8fb70abe1a1454c864d151a194c4b48069053a2a443e587dd10fe) (q (ReplayFast.packedGroup 6 0x5e46fb41e7813636140bc8a89167608940f3859106a249741a941e782f22a2459d82250132079a04dc1791512121c59d8099013608940f3409b82f22a24243856b0136166c2ca802100ce2dfa04dc1791512121c04d8b3b01321bd434a8b910b5a29b4716921713c232146984bbb844a355a3bac3d91029026e59d817915121b7404c809b0112021c4fa808b1c7a38ac2468775153216b434a8c11092629b40ff91131af634c44e589c9189a3bd4638881316ce3c3c2d38603035e41ca59dc17915120224043808b00d629c45e686bd1c922a348a98a990d9e2a546fc848d0eea332c2d68493093e29b427a8417139627246268c7110262eec2f485ef0b363edc59d8db10bb92cee0438069011601ac405862b1676177a724c17915121b1c708ce3d15312f365e68bf397e62a32155c2af055609625f9c179151202643be8783091a2a5478e8a90979b454c54c81791512203c04c806900d6241c9318e1117e60c5c724830d090e2f34114901109e21a5c36b8772920f241c67c4e118faa2a6404c80a9014e1f3c9358a7902461f644e58c4d102a3d541e78e1114f9498e04480870116498a935c089010e022c40592639f6e47e62f78cf8a2a705e471e8a88a28f1b643e887faa27707bc115506d87fe20ba7f0c5ad0b2d3e962f485ff120e2a04705c0fb0b35380e14c871a9acb0f8c8a5915498ef08f41af4bad873a16b407d8f0a923332446499146920f0224043808b0bfe17bc9408a8092030b7c2184449803e11220fac01f03ea11260f68d1483bb18fc0ee867687e303548f042698d9218ec70541799c0609a44e58c930116022404383f12226112454c809b13ea2eb45368375120e29c410681790f661edc8d68711066a0ce46e982b30a1a114463b4847924a11e20bcc847151a022c044808707e2444c4838a7108922a645d68a6d06ea05e454e89190f6a24048d6491993ea026c2248a990116022404383f122262eb4536837504d2272c6268179153a44f47778c91120e29c48f38871227208346498a310672256406b91f882f3211c2248a990116022404383f12226241c0bc8a7914e208345d68a6d06ea09a44e48c711396324c48c8a7d146227d41fc8fa50672035c6b291ad0c7a3c3449491a49f4b246453e84491532022c044808707e2444c483817914f20fe45388bad14da0dd43da8d652359211e0458089010e0fc4889890702f229e453882691396324448c8a7d0cc235443928fa5153a211c1fc91fa9f4b09a44e58c910116022404383f12226241c5388d51041a43e42868bad14da274c4b98c4d1462026c4fa8eef227a1df4032893f0f0e454c7f0490784d2272c626808b0112021c1f89113123229f4518809b13ea241c2108fa52276498c54e887920d9498e1c580a9014e1df42238837152944ee546891914fa432605480a51c853e9605480a50f0e2a343c08d0b0dc62a52483c08b0112021c1f8911304d2274c4b989cb189a246404d89f514f23e9454e8eef227a43240418d4f0c06241a864c4491532022c044808707e2444c5d68a6d04d2272c6268fa5153a44f477789d312e6246453e8a31013627d489d90c90e86469e0328b81127e2d748a9c1c121dd43261ba90c8a277112454c808b0112021c1f8911306ea2a7448c8a7d0e72432678783cf1d2d3e9648c8a7d07f23a5e05480a71c670e2c21f4bad9c662a0413489c918e2022c044808707e2444c48c855520de2fac5d681af0602498a5d6c55504d2272463889cb1462026c4ac86390c762eb48d34e338b5a38ca1f8c4491532029c0528fa515020fc44e587d90fba35f435e8369151a35ec53680fb1c2716b40a643f1923229f47d28a811c262a7404c8a310136022404389f50116313486485ef0c0618147db856907063a5c1868a791c060fc440387cf0faa2a343c38ff722430f6c89d4e0388922a6448c8a7d0152029435e86cd0d82380a1f8ce13153a2a44397863b1f4a2a040438089011643242f78fb70ad217a464884491532366c33a83f122414326626891914fa384c54e8817079e0e0c48c8a7d0152029c21f4fa5923229f47d283831d2d3e967098a9d0bfe29e4518809b13ea09a44e589d3189a25cc84b8fe484d3112454c87d91afa09a45464e13923229f405480a71c253dfe1cc830d22c539761c183549c6711248644d658cc2211c392882f1062200441b8d651521357601080fe889311245408d5d1c65390641a88f69abb112454089191ed229f2224c9191462026c6ae8a8d08922a7472085ff102627844f2894512e6369c3178d4f217a2eac7d244499aba2a3448c8a7d106a31745e080a9014e0e3c22483f924e136fe1c786f71871357648c8a7d015602a43be8a95107249aa6a1c7f106c1246672e8425123238cc42292730b561f4c33080991d3a1b946e783890d66407c0d0824b0ada29e43e78e29100a357441f49199efe29b40e58e5d0fa60264044808701162a046df92731a860e2488981a1232229e42ff85eb153a3edc48c8805151a1f3c3728571203d36fe05580a9108a1bf4546877d12322a5454e87ab0bfe1c94154862e9a872a047bf8a6d0396397433092731b7e1b948a98a911aba350a6dfc7d3010e2a343be8a950dee36fc933c0212485454e2aa87d301320224043808b0dca1ac435984930496167c662896f0c5e17fc2f58a9d1f6e) (ReplayFast.packedGroup 6 0x21c035911307a229e418a809901362a7440287cf079e05e4544806924d2188c6f5826705392a36420882c90b705e4544809910b529d64888a34946302640bc8a8903fe216a4fac1db0af2022c044808700d6444c06e8123146227d40e1859f1f2e124c4488d9d1ac6125c546485b9b121a4a0f3c08b0112021c035911302f22a240ff868f10b5026e04d872503ce2a0404c817915121a4c0ff8a7514da17fc0458089010e01ac8898123178234f454c4bc182f22a2453ec7d3167529d6091808b0112021c035911307c60db4071833d182647d2219c5b1188d048e0918a9914fa0e3c219484587f23c82219c43314fa048c54c8179151201ac3788f8b17861f4c54a88350342079454e8a791c5a0c5463a8a911b1e38da219c1791512048c54c884514f9048e0bc8a89024629c437a843312d32a046c481e6886729f40918a7102f22a2437a8969153a10cc54a90c91ba125a62ff8969139631346dc8e9692d3026c392817915121bd405580a9014a1f741b48279048a2a345a28d3e824737dc0918a9d12d2272c6078bf292d3022c044808700d63fc488941e782f22a2404c8cc0824737dc1288a7d08662a540f3812314f1162e642806b0bd2332a091c06b0fae048a219c0ab015237bc41b87b083cf29f41fc8df701160224043806b22260dcc36787db1396303c6e8908b02f22a2404c8d5704ce1a4465485e908de10ca035c58b03ce2a645e08a7100d60de453e406b82f22a244b4821f1bee01aa4b4ca7502f22a244b484811bee38a253ac1e71532162c5e08a7106fa29b41b480a7014a044c53a406b8b160c341b4817915120264034806b069a1a4c2048def1aae1dca5e0c58b06d205e454480a9014a412a0f3c17915121bc478e8a7d17822a745f9894118e205e45448e3d1502162c1b4855503ce1bc405580a50112391c2cf906f0926041c26384cb090216c46c28f6b1f49391e0bc8a891c7a2a042c5836903ce29c43e88e4714da0ddc53e906f10db041c61f458b82f22a2404c886d14fa162c71e8bc10de22a0454e8bf30aaa2504638859f1f72124c7fe4fb982f22a242c5886d14fa2f0454e86f117e625046388e3d150241bc083809901361c94349821f03ce02247d2c24f177d162e2c58df782f238d4544458b953221b453e81791512162c714848d09022a046fb85b31b0a15544b483990fba087c67e8fc69c5305e454480991b121a426fbca99150221b453e80a7014a162c3ee85b313920e640768c71246d2fce04d872502f22a2404c86911f721234540486d82f22a2404c8f1d1532437c2468bf310da2a7404d87250d221a5c35e86f50dda087c3f08a71152a272c4ea82dd1c5a31344308a911c5229e41e98c65146a3e94536486d82f22a242468a99084a02644368d890d221a5c35e86f50dda37dc3f08a71152a29b44ea82dd0396218421883cf108220c26c4cdef1aae36225f9c7d517e5437e0bc8a891c6a437a8a9c30d06bd437e78e8a99150202ac05380a50fba15544e589c9181e31c42c5906f0b66167c08383870926131c86f81449f8f05e454480990d2a437c1a84f1d861a05e45448e3d0fa60e2454081e514da072c7b58f1d12de33149184fb982f22a2404c809b0bfe1c946b689809ed7007c10f8d149e3b02640448087011618bc2ff85eb153a3edc401926c9cd303542c3485b90b60cd2724c31b0f9d38be417882b078221026afc1c31abd38b6394809a9c57425c7fb4e138bde18b2708c335067a37e618280e89bef05e4544821f01f6166c2b6856b12d1355e0bc8a890e4a1d546ab40ff803e03fa6f7c17915121c943af8d569af70c346d783609aaf026c54e4ccb8116022404391131396303c85b89c918e2026c54e89811996040c54a4cd783da1a52081c46f12de05e45448099146201a44fa8f830ef63cdc548847b0eaa247c34b810316f6076c1144ccb9396303c4c0846f02f22a2404c875f1ed5040e0bc8a8901321bd4348409b81362a042ff810319962a646ab8a9519ae05e45448945190a26043ec8b4508de1b3c5468c1114e1355e04d8a810bfe05e454480ab014a204c40e89e1092625143768fc7098d35064098d2d93c237bc4f24ccb99962784662810301362a045c8d09318cd206e1c4834c8207026c04480870116444c5c88369103634b453e836d020534b604d8a810bfe204c40d809b1a5a2a02081ca6d0b62040a696c9e1198a0da43e98d2d034229e48498c749a5b05e454488459f162a544228dd090370da40458089010e444c04d8a810bfe02ac05380a515320dcc1ba8a7114da34b440d89e1128a33142aa8da71302035423781451256131a40dc36f14fa026c54085ff10360f3c6a04d2d82f21bd45444ccb813636445404b919722026c5408bbb8bfe34b25c8c09b150217fc66b8b911532022c04480872226026c54085ff198a34d46d38a6d01aa2eea5e6c7d30f9d2eee54080a7014a0e5491b4b9181362a045adc5ff16b52dfe1ec8e6896770e540f2409b82f22a2404d8e1083cf05e454486f3015202945dd409b813629b40458089010e079c8898d311396313459d881516ce0f3c74b8a7c81372cec1c881791512026c59d8b91043225a40778b7e97232cec0bc8a89015202941c88fb896ff029c0528e12920f03ec1ce835083cf05e454481e71c5e241c3ec89cb189a2dfc90b859496ff)))) (q (q (ReplayFast.packedGroup 6 0x1d9477d52bd891e4aee10f8696a203272c6268781084240fc880887923350a5614a801aa5731f3410d840f06a54aa695c840f08224aa295cc7cd0f8a0d4c95c858918be20ba95cc7cd01fa0d4a95bc3f707ea01e295ac6db014d4ace41792b188064abe2008078a55b20b4414840318bd4aae2698b82a5531f2403c8f7398be3dca953c07908024a9614683c4a54749ac32d865d12f54a869508ac10d8e2c72950c6c10d9a2b0a94fcb250d9a2b2a909c5eb1631019e0339212a2ff019c8bf503b80ce40ea8d7c067235d46f603391bca263019c89851b180ce46c2009c06700252ede0338bb69df7019c77d4c5f80ce317a779c0671de53bc60338ef09dd3019c7744cf580ce33d2636c06718d93a160338e849da7019c7694b8980ce2e2275cc0671d713a660338e98971f019c5c74e8180ce3a0273ec0671cf939ae0338e6a8037019c00d401980ce006200ec067003939960338e648edf019c3b74e1980ce38626d6c0671b5933ae0338cea991f019c6474c5380ce314a5efc06717bd308e0338c2293b3019c4ec4b3d80ce2cf25d9c0671765014e033805280f3019c03c4b8580ce2e125b7c06716dd2e1e0338b86a53b0acc8e651c98aaa47243ee529b8d82083c5dc82b306694a6637084a10c3d4a5e033808b0032007400d92958092187a949c6390d8219d2948c0670c22183403c528f8f9a15ac2b68351042e0112940c0fb032e06648b187cd0b2d49ce1c3923181f648c2690c63b1a4149c60338efb105649b61638352a1eb019c00e90f4a4d7201c38c52699ac62e0418189f4a4c7019c7328772a4bb019c112914d0d2a14848d752378f7a1efc59f51b780ce46da918c06722c60d445db9217858a47de0cf8414a3eb0b2416383549dff200477f51e381ee0e6479d51bf8fb2274c4b989cb189a15542ff8eef0c5e372c6a781a914d946b63168a2d1b9145762ff8db2a2b7195c32c897aa287019c37284c7098616c4029513380ce2dbc38d50f780ce007487b512b832637ba88ec319003e2efc1c480c314a9437e033801b003200744bc50c980ce184c30a8efb1de1431e033912b105142560ce834e9da3019c41a8ed0a117019c3af8e9f19e92cfe033848d167e1a4434a8f330a460b1c03c50738fa247da825c53b08ca13ca813c02309da0a727f9c7d10dce1aca7e3c31d063626e27dcc02102313ed636085eb0aae1df48ae4def836e37ba7d2c6d70d653e5e36d86b29ec3059c1e54f5385221c6a7a8c6c115ad2f0637d8bc090bb18ec42e426d80ce09b40294f2987523c2a790c1a115993c763be8ada9e230adc17b4ef9848233c2765cbab0c5d3a5e11f82769c8f09343594e3d8f062b6271ac2c50789347648d85bb0a623472717c63b1ea138b628a84f49c53155470dd1711025385e573820d1571383e03986249bef2bb439c8ae69bdf032c0b84dd180ce006477c4db19b2a179c2ee81930a3618926cac5350a220bf26c7cd1b0bce17740c9851f0c4936260e5918b1a653616120835e9aaf038c1b68d949a7f066c20c4ccb87260f340f9824e9987019c00d801d00322702634c4c9099614642484c378e4a1c6479c4c1388de13225f9c05104f52f0602882788117019c0454a9d808e01141b348ed91da2b0a544c3e315112a6618f8a80952b0de47b04a918e023d4a35cc7331c2d1ad6033818f00f1187e35c86b48c37186c03a861e94bb3f0c52e4a8987d641ca540c251034101b6016806c823f00b408f4a798082456a53ac31f034129c61b991ac94db027c6614a3188c63ca2514ca1b204d28361bd8e0e93eb0dac7f949ed8ec244724b4c6cb218d254636189ec90b71b0c7da4843900a478a311c65d237d162e4038f1087830e2c8d042b5889e450a0f4c2a703d107e6168909483cf07e4514417983de2832091c6552265040e2648537099902ae033801b003200744d040a980ce006c00c801d1385029e5f8809a814b032c634409b80ce006400e801b1875026656482451655022e00d8eca811317fc043cc510fc101ae8378b0e80d308a434b406782f22a2471a812301160224043806b2226019c1b7836d15322f04536406782f22a240538a991c7a2a0405580a50aaa01a4638806712a101a60bc8a89014e2a6471e8a810aaa022c044808700d6444c5e08a6d01c61f4c5188099015602944a088e70b060cf42378623098e007c011901f0949019e09181791512026c54e80a71532386c54a808b0112021c03591131c7a2a045e08a6d0fa60f04212809900d2019c638884301521fc46d8877b20de464454881070bd6355c15a8fb70d26104c5d38e3714f20d8a054c12302f22a2404d8a9d014e2a6470d8a9501160224043806b222638f45408bc114da038c3e983c114621fdc4168393079e29c419e82dd192629d2053c9690246022c044808700d6444c518809b153a029c052806910b6079c3db83050fba272c4e489d5190a303c6498c7110c202a454a858b067a03540718a6d212605141c88a7104520b7421889f5020615fa53cc1ed24d102a605580a91bde1eaa0f3c85b0246026c54e81791512026453c8a951bde1a4423787dd1396303c649884303ce17a44c04a7981160224043806b222628c461b858b8f16026c54e812301160224043806b22260f4453c8805079e1f5c21287dd108238bc41687250b15188e091808b0112) (ReplayFast.packedGroup 6 0xe6c1a754559016514e18a8bcca8930c3ca2450c38e522bf26b3d41321862c145868b0b1ace2c22861d413282a496c59890c31669505e5918b310c76505aa28d3bf282619d4a0a544f862a1ab2a26c2910e41512e2a0801ca8930c6c11654238f961974a11540d861e5032a23d25b138951165988b2b0ef22cd2a21c5c724d550ee2f49431061a4e9ca1a8841287551066328af2a87f0d341aa8313020150ee864862497bf20d45ef53fda8764ff4409543d8aaa2c3aa1dce051c1b2b6c7068ad8a8730d4c1a68387020150de5868aef16622cac56e85551302190418090fca86b06740cf8352a8670e14673535fa5d24d7aa18d3bd285f068457193a31c4d4e9e18693a6a85b2b8c53a8ad0a8570e1c6735427937e25f4a1389c0a8530c349f65427a22e0092a12c3d907a62b3aa11c0d3011950865738c6515ed507e974834ea83b20fc64f541ba5d2487a944c1a115d62b9c5788aef27ea1cbc9444d0d803a006c00c89bb12fa1cbc6868f4ea8330c5c18c8090a81f505c67193bf281d505e5918b3910b22cd2a0acb0524b62c8aa09c987172a30744e887d913022c32a08cb0f24b62ce2a07cc91189a204c85f540da36e0d4a9f4c56927d2178286bd0d715dd502e41794098802100c2458078a80f202c5cc93f70bb9501600c853d248f202c2b89246a65f2bbc5988b39166a4cbc56e4de9862637a25dbc30d07062edc1a654039f1e1f6aa00c0f101a54ffe80089faa7fb2bac3948aeca7f727044e29381137d4fe61f1808897cf2f9c50353f79b86117c04853f59c2e2b329f9caeb27e31dec57653ef9c7a2b5a9f6c38314a94fae3978f0e91ef20e447b53e9a7a64f9e25b8596a7cb27444f187d91eaa2bfa9f1c39d069d4f669ec880b0bca05bc73853e1803200929efc04506c14f763f187cea7b70c345a153d98ae239c29ebc56f0ae202429eaca21105d4f4e06293b09b0f2c3459c85551b0d4f462b78571011d42fe5928b33217e2cda9e7cf3910294f3659593cb8efa2cd29e4c07500ee10529e3caf707c62b529e2c21b05954f0e16e8af6a77f3ce49df8b24a7830a4c0fe53bf96661c9c59b53bd95922a0457745df8bbe1f142f153bb94ea2bc455c8ae7272e2baa9dcc1a1276f2ba49dac77d15d94ece18b93a701fa086c03c53b1831e05c29d7c1a115e14eb65928b371ace2cca00bc0170fb14eae2aa8b0aa753200c611882ea74f4ba49d2c38306994e8e2aa8ae2a7431f64598539f8bfe2c129cecddf273719e45488ad9041a2b129ccc39922c54e5e3978a70a72b1e0c58e4f359e6a2cc29c9c2f7272320f43d651bfa5da46fa9c7c39f25854e361cf834ca71719645d753898ef62c9a9c3cb29270b1e0c5974ddf9bbe2c7c3208b1ca7072ccc3c18b2c9b0f2cd45988d8716194e062ff8e2686632cbc5638b21166a0cc456d53738cb2086c9b9537f905e20a41fc8840a6fb08f40fe537b966609a45925379869a0d4c1ce8100a6ef17fc2bf53758c761c429b9c1fd0d571aac3e75371966e4dbe3bd8b32a6db43ac55e4d878bfe361a9b5cb6726d3204c2ff8af28f73100c03c41238f721df43bd812313414d9e1b48362a6cb01e42748e6aa6c70c3c405871b0ea236b47b0d1b71ec14d860db83cc8e3f2cb42fa8b128e3b1c7c3e1871c9d0320247404dfd900e15bc6fe4b998ae22e629afc225072e0d529aec7391b354d6e1748446a6b30bd43718278a6af2cf42058615190605b49aac441088a0e340ea5353881e1d9c4155211861e48429a8c5691f3a370c2f24c298b3603546148336a69f11f4263851108d94d3603c92e925e53a5e10b8e96a6971bbc92e5349861222ea9a3c7cb06a14d161108354a687193436e86b29fb7054c7ed534193c2457299fcd1b098d4ad632692b4a67b044c1d5533b86320c5c50e53398c9a1b6c59f533783720c541e68efd05760a7299ac31701194cce4528158a6630e341ae532f87b23b82619c6e9186509c61748270a65b04541ae532b89e249aa994c38b25dd4c9e6118830a64b1ebc3d382c305ed4c8e45e8870a6430f3c5fe531f861a0e14746531d861a0e14977531b8ca2497298cc6cf15854c5e0ce8100a62b09e413b82bf05f54c4e18683851b094c462478594a61f196432b8044a61b3454080930b80e608aa984c6b3049a029a983c2bf05f14c1610f8350a607089c8d78696a6032bcc5718b0700662af297fc55519a54bf616782f8903f148c40f883525fa11142208199074e01e415e8eb307914bf6291881f058601e40c98bcb078e0b3418d82f90e9e0a7297dc3a50882110c177819900f14be640092f78e3e1c640fd829aa5eb0e3463a4f2b8aaa3cac3ec52f381ee0d3a978c3ff20da0d3c07b8c8ea5df09143ea8362a5db17fc9768817084e1f744e989731bcd4bb62ff89e113ca32144b992eb8fba10b431747a38f461e6416552e9880e101403c52e5a5ca1782973c5691a2e4b962ee816709d201e2971c7c50f921c8c51c81f8a5c315bc2b889a0a5bf16c467652dd872a0e4c02952db9012100477b52d98dfa16ac1c987faa5af2abc1bd8afaa5ab3dd495fc23d008d33ae67592bf25a720ac41486171df54b4640287cea59f10243e087bb069a20ac66682c70a461dc2966c7d10dca48ba965c2190d294b2641a8ee8a58f0e2474e52c5989a2ff2961c21706994b064168829257f)) (q (ReplayFast.packedGroup 6 0x51de244865d20ea510c749807903f24f3482e859701fa009ca39c7d913963134a46841d159a37dc5b34f279432174c50086e9096e4fb4a3688070d7a18ac04b84ef0e321c743e5865d02f20a6c15d8f270b2651ea793d3cd20ba165c1a985e91e4d51b640385510922346c03a807728ed509e38e809705354fb650c85d314021ba44038d8f091212dc35e93e90bd2164c94893ed279a3c9c82e53ed844250ca5b9cb7302920e8c0eb53e9a8e6165a793c7d9139631349d68f27222e2b9a9d6caed1c0a2b6a0b5c16b01194cd618c9334a6e71ce43ba4a018ba6286423786ff275a4fa42f4859325221bfc32a88070d7a4fb49b9942706263a4c15d8a00a7d3174c50c86ff096e4eb4244846f0d7a4fa49f6859701ea03f4738907500f14fb69d781a1277a2b9c55c93f5159a2bb46fb867d06e62e8c53453e98ba6201c2f08a190dfe12dc9d6859727d203140db89cf01194eb632a93eca6ef346c38c45d3943211bc95f85d2a17f4efc85f52bf8ad2154c35e93bf1b0e359c3ec89cb1922303c9d6939f1e9e4ddc58445d3943211bc35e85d3257e17a4374940f9bbe503a95fd47f257e12dc6d153f384420d3295fd47f096e1ba42cb93f3083a52343dd87c728da33c406192bea91b423457c547f88de1af4374945da02a4dc46ef85ff281d42fe6c3940f0fb2272c64890bf0cea4e7a2e9ca1908de1af425b947f0ba6368c2f48593252251740d093af15ce2bac576863b10b1517635e86ff26e6503ca1386370faa3cc29b9c31126e6086ca484da3a8ba4d44a3885968ba75214a3f84ab096e1bfca4685930ba6368aa48c2bb06a5368e3dd87c70f861aec6d18a59291f0d64069548d8b2e03d46d1c7bb0f86368c61d548583424fcaa3fc46f0d7a486e9b88d67183317fc80a4a1998322864a3094750df6486aa3ac8070f9215a49328d1b1e89486e60c86e1096e201c50c946113b220bc97c8489142a3beca3d94730336104c2779075057644cc3de87cb0c56024c0dd921aa5f3518440384911a3601dc2ee87fd28ea4be250ccc1914321f242b493ed9a3649aa50cc46f0d7a2864a3f86fb0dc2520c37d8c190a3e1544948859320ea521474987cb27d9521615c93a6a78b03f407a92e900f24f14046547f9832201ca3f87fd0dc212dc27486fb1a3611bc35e8597290603f407a9484a90706845778ae715724fd45668ae906e6520aa45c3d9077151d604b862a9433306450c851f0aa2164c94886fb096a51d2a44c65d051e1c82a3ad475107a521c83a87ad011a0adc7498117284551d641e90750f5a0adc15f82e705823a4c38e87cb09de0d4ca3a4a198df62862686c8070ffa13a404994871a2e06ec0698d0d2725521e0b0816b290b343403c5479836e05ac1b381f301194cf61b3835f267a011250ccc190dc212dca3c84890b2e11bc35e8a1903422bbc5738ab927ea2ba47c794838fb652065d190f8a8ff306440384b728f2165ca3d84ef0c564fa2a3ed0df083a02a2a3ad4751985286607e80f500f241d450c89c2a8f71774a3885e4a8f3201c2488d1b00ea01dc2ee94778bca06e47228def0e321c743de81f906cd51d600c90f721be43d4889897d284a23c2a39c8070bc24fa435a80c51a1b41d40464c1988de1af468685530f7e1f143e685690ae2154424884b51a361b8437d8c1928df2764a35d0090f0651a65749395883a2be260cc07700ea30649ca53e586c20d7c02282471ba130666ef8e7125124f941b0835f1a32402c06a946f16462cc459c872f18314e562f181711bde024ca3593929a1b3434a309395096e1b8437d86bd28c251cc4ec946921ad51ce4019351142a51c60dc93d2a8d35184401846f0922346c27d85e5037218ac29387d913a625cc4ec900928ce1e0c9ba8a8b14ae286c5838ac315d22be41058f791fed4e564019468a6834d041b483551f1d4d06a3887da9a1b4e5435e9341096e12d437086fb08de51cc24493e528ea3434944927324754f969f28aef21ae0e0c0d053e59bbe4eec9f2547588de34349448a591ce23d041ae81ed06a2164c07e8f5726a14f961b487db1396324489493ef07064f9480454738aa2124468d85e500ea01dc7ab8def0372007c3158097049e4e4c1ae838325114d069ca86bd096e1b8437d85c90f761f1c2379341251248ec1c3836106be044c023900b1a32035479a946f8aaa005a9a0c5c90f7611bc9a084890b2e4a24a3790d70fb251c64e58c912012519c9f2c78315222cb29a0c46f25124f945918b3116722c34a0c9340a7cb377c894871103fe35ec1b4838327c951b63dd87c7028d4e569ca946d0df6363c244846f0d7a343494492e9070651742c9834ea8db4e5435e87c728da147c2a885930df6506c944546da72a1eeca3686bd096e1bec2448597251251be3dd8c3f276603d4022546d8d7a124468d80750df6177c6f7946b987e4a22a34c5dd28ba346aa33d03115cd4e5635e86e127293fb67f68af0a72b435c3ec938308de272c648900915224e52804d00915d54f969f29382a8cb1e0c5995463841a2b7aa30c60f0aa151762ee93e9012a370aa0cc983190a2a449d04d0da8320c5c18c89bf011e023468689c0a7cb51749f2945f96462c149cf925aa8bb2cc4736808916114f963978a91172a27449f287d915dd516e1069374a8b3508440b8db31cd943968729386a8af) (q (ReplayFast.packedGroup 6 0x11bc35e8ddf28ba517ca31939d12fe261c45d8c1d295652441938d92a8c7518c56554278ad244d468d87c908de1af4935921aa57f051c40586e126fe44d42b485510dd21b8468d8571028e11bc35e92bf0c4641864df89b912fa2704012897b0fb21ce483089caa7f71dec59b51358db644d2959d4af16151de63e687c90ef144d62b481471016122c9598681028e1af437685710aa611bc89a93faa38f52b43ec51358f9a39f48724ea3851a01e26c3c299079915460a3880b061e15446c3851f0b264a448db8ea32819361e25b8d86a17f0c3c1f99398a0eb2bdc3978afa9b47123ca064d878aa2051c6c386e1028e15442b4859701ea03f4187880b091246dc03c83c505220a344fb4d878ad2165c07a80fd061e202c24491b700f20f14148828d0d77471c4dd4551828e202c35d851f0aa246dc6d5816f1b451f8e1a9814306991de600d823b22691aee0a387e3248e202c836846f0d7a41d424880750d761bdc37291870c4642fc1e78ddf277e361c33a8b9513c64f3c5968b370ef22cca85fc30f078a07bc7224e4d8bfe2c226c3cb1d16421de458f46bba0ea124403b80750956051c3f19247101641b4187846f1c9a1b84374883b284e188c35d8d8707e60f1414982f9088211141cc81d49b0f4efc35e946d1b0e42fc3ec863b1396303ca55546d96462c945828ac115ee0de45ad46bb8cb2202c0b694a1079a07cc35d5427937e27144be802513824fa62ff91169c9b41d40a384b50fc61af4a1386fb1c99364e6c98a909c9b202c836846f248e124427d93810c4601dc03a93e91c9a202c836946d29921f242ee94790c555326405906d28da20f41879479003644d416787aca8f3025c9c9546d81264e4aa2fd45d0cf21c44a098b0d0bfe2ce2a2ed45f16494e064df89c512f62684047897d0072257c4e08091011a18e43ec85ff2702272c38885590ab6303c626806d0b0e061c40b5427a0ea051c405906d0fc6491c23786bd230e188ca2e53e99bbe0c3c40581ff045607bc1e283cf07e644a433c8b9513a2278c9e087831af22cb29e0cb3115f649d456242478036091c89ad3c10035393618783f3226a393283ac1470fc6491c6d1c68d061e202c24591b71b56059ca1c47e3861e202c2898d1b236e1a341e28dab281a05bc35a8291051a4fda0a3c089298241d44019461105220bc3f187ed0fde20d40a38e75092215a450a8da328f64fa429e862b266a06ec1b04147a0ea200ca609461011220bc2088efb0a2620a441987e30dca051c63391371bde179497190e4a0eb02243729074a83b51e408c507581121bdc83a4f4d812e3d326e2c5dd0bca1ff47ab862b003e509c6e253c58f8e051a83ac0890dfa4ee4a0e946d0912022437e94c107364ba452c90750b264a441aa821b230d41d6a0e946d09124ba4044839b096e15a42cb923b20ea03f4a5f80790f8e0d3415c82bf087e4f140ea541d81121bf49dc8089096e507283ad46d091212dc2b4859701fa01e407a93e920ea39c2a63c24d06bd53169f68360a8db0224a6086e50dee124403a8d1b0aa253143de87c30f9217742f2946d1b8a3d5aa62cd1b24d64392a61d27727920d32a60c6f1011152fe2b4947b26a2370c9e9c09527a552f6186838919ce1f3c0f88a54a977155472b54b9a8622c1aa57c5ff166d50c62ff8b2c9c8b0d4c1a683a10201051e3e685e50ffa3912044c6bd028e1a34a5780890dea1bb430785e908de50c4401851f00264e9c42054b7981e2602a12c817284a2b346928ae0a8ff5094a3f8acca96b0c4c4df54b3822a3742771c9e11f1e3b8aa57c1470112200c41494af105d4cee3ea933b0f9d52c620e948ca95f122c3768c23108104d61af813506cd52b64e58c0f29561e0c596922b160d52ae599922b161152a60458dd106b9529e5768a7515b552965758a7515b1528e0658044a9431efc3dd87fca93f2bc42ff8ae2a8f306ec0db85de8bc71ff43df94790bc60d9aa4dc18d1c8909be919826f08890b9617282ca852b0a547495499808a011c01345e38376178aa4bc80709de1c629fcc30d070a0d32044c089028e1a3423786bd091a1bd424593f9274e50b49d785ff28614fe6a4b81a1285a4ebc9de8f8f159a4fe45705497861a0d341b4949a8113525c0a383cf0d7a123437a848b25d250b40d093bd275e2ae456683730111525e0a3846f0d7a123437a90d70fb2272c6079497293252761bc841d1571526e86b94998fc2272c6079497083a2bc49768ae2a92f2bcc9158b00a92b06b40ad54778f9a1efc1b3808b28ee011aa49caa7157a34dc5794b9395f22e4c5614285850a0ee2a48d22b15a151fe1f18ae097cb2f945014eeb83223baa9c0d0f50036330c9c089c4a8ef1f343df824706cd51ce0398165011e0a6a9e1c0e3002d084699182109433005c0c48e268ba74f0c5604147943215a468d87c9028e200c38c85d2a5f321044144ba197421f6a50cc5d3028e51844018a1925f2122441493a910814fb60618044a6ef0e148d045d3943243940a39461100628643748829105e21042049484828f174c40381470f9215a49bb4f27872e0d42500c24105a5051e2e98a190d7a280437484b727da51b42448f27037606d40dc94771ce251fca3987bd0f96051aa39d3cd20ba20eca218e9305760adc222859701ea51caa3fc09300f20a6c07994231d25) (ReplayFast.packedGroup 6 0x36961e282cd08810b9695b82e500f12e9e1768444852b1bdc137c24708be15bc23786bd04de37f42ee88031b4a091c22f856f04de177440180231bfa501c23786bd0dda11f423f86e10df6520c5d390d70fb2272c64882952011343617a8e32852b519c7178fec84df091c22f856f00420a5413788030bca1ff49ea426f848e11bc35e826f100e34346d2c48108fe486a686c26f100e0a5412386e128d61af4237880709021b8437d948308fe11f45d3cddf28be07fc9d34a218f761f1c77c426f848e117c2b785e5052a118c38c947b0ffa11bc35e8481174e09bc9b893bf077a1f644e58c91189a20547368f4f28cd09be0108f57031a01cc510802304de08ac72e948484df20ec1374ba7848e0a5422f84630e3212042b785e500423d5c0c680730ffa2884a3d802308de1af45d386e10df608ac9a090d687631f541d84ba78d7a48cc37086fb0706520a54ec77b29490a56123847d05291c5e568820d15790a56123880b08be15bc2f28167052a4abc41746ab8e2e1e8a14ac2470d560a524fbd1b707891c5ea2483c48d57202c231856f289d0ef68318b3085cb0a241724295852a091c22f846310161c648724295848e117c231880b0e321b8479a846f0d7a11fc8e342658512099416542938a721eb2123c6ab048e051c4058551052a0a4c1de8b990bba501c5d387171a3612dc2cb94531ede1ef4a1347178d02514a35dc6810f9d0ef60a3880b048e1aac149829520aa17941de86bb27161c5c87246bba0aa1aec4fb4293852a1aac123814710160a4ca0392bf06364a92149c80b20aa1ff437b89f706363af41e2829303f6006c29f90b121c927de82a924723111aee36f86ba852b1aac123814710162a744fb8b990bba17840b683bf09de343432e82949a1b1bdc6d28e9293ef2a740a38d0d13ee100c20080790a264f624fbc717153a051c686824713ee491ca368da58caa461a4fbc9f7028e091c40585510a2617647278d1b256e12dc2cb83bb033645443e74a9d848e051c4058a9d25ca0a4466f4a9d8e2e051c4058e8f0d56091c54e92470bca461c3e886551b4a1c8254ec80b0bb20f1c372831d230d27de37886aa8e2f1bdc355c9f7048e051c40593810e2e1aaca2d8e4f0bca0efc38e46ab8d561c5c0a389f72702343454e8e4f248e461a54ec9f70e2e051c9c08d0d02451c5e37d8717028e27dc9c08d0d20c21aac12385510d7a12d454e4d0d9016188c2ec8d86953b34343de87cb1c9e491c54e4e4f8f96202c2ec8e4e9a1b11bca3685131a364ac4a3685d910160eec1e68291052e01e41fb819b13423434a02471793ee051c4058e8f0df61c5a747c31b1d1d1c5e83089f7028e202c2a8846f0d7a51e431b87cb078a0f1c38b816f254626fc4dc897d041a1c42a3cd38113ee051c405926b0bb20f1ca3ac31d1ce1516ea3685132831048e405926b0bb20f1c3e0831d0245418637689f728b6091c3409381028e202c93585d9078e361c3e09060a8b71bb4a2d43bb87763a4aa36c80b0bca0efc390545b8d024e044fb8247028e122ca0cc80b24d61764a0c8d878636361aa0cd497101641843e083cd052201e40cd939d9ce218ac0dd80d2a70327dc3558247028e202c97293810df60a444058b991d2619748c35381a70215444fb81471016091c97282910d5611bc35e8cdf10162e645d383f51342197473e49a1937e26e44be89a112f6500c1069480a703051c4fb880b048e4b9414886811d2527de9c086fb13ee051c40586ab273a154435e882f08de0fe479a9403139632446ef912927de19e41068ac327231e0c56249f7a7021bec9ce8551028e202c123939120aa17940b386ab13ee0c6c6ef846f0d7a516c1e2828d00f21224a2f945d295a518ca0c87d913c22cc48ae8b0ca8b711bc1e7946d1b2744a4a2d8b311b262ce2a36c80b20aa17940b3846f07ea01e424483cf1bbe517ca2e94ad28c61f646c98b30a7234e040a389f70636091c40592bf096a0a341e2840105820fd49c8545ba806272c6488ddf22524e6ca318678a84f07dc09a539d8dda4e0635590e4a57f202c2ee85e10a26059c03c49f78d56091c0a3940720aa1aee92386ba93e3011402389f08d57051c40586ab0b1609d437089f706360a6400d916982da0f324fbc6ab0caa091c0a3880b13ee45a432a87c1105e4b6c38c84030a2601e24fbc6e90d561b6c0a38655048e202c2a8846f0d7a12dc4fb91690f8249ac74985131a36176414880790b2e066c1e3516990164186091831d0f9d048e091802493ef202c5cc90608d571b84123814710164afc9a8816f13ee196418d880b26a2059c2448079051a0f1416286ab22d14afe36d814708de1af4405937f243545a614681fc8bc71f0418d8c3a848f051c3df87cd0ad215c42f18d1b048e188c54e4247848e1bdc89ac6e521c9178e378824685a74e2459442478ae215a43e681471016154423786bd226a124425a8d1b095601dc95f938105a651d437d823126ce091c0b683cd03e6178a123cf350fb227243e687bf0aa6202c12385410bae0f340f98e8b22d1091e3e687c9048d4d9e4df89b912fa25eca2d89ba85a7051c405937f2701099613282d29f7b26fc023804512fa00944dd93671f794e0695f8569226a124427d8d1b0ae2051c23786bd284e1bec9ce862327014e7689a92bf284e15a42a886fb0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2e34586ed279942c60848a789dc716b45a3468ba1ea42c477186ed0d7a1a2c3ec51c7822601128a8c30d0d2e0d443de86510ca65312345d0e520ba193c4e58c4d061a1a24345932b0d2e1c6c38c8227043e05e42748079011e52c4078941a8d171c9434587571eaa4e9ca4650f59dc61bb49db50c38d161d5c8d74b478ad22d1a858cee30dda1bd40d086f521613ef67de8e92a163529c831c77d15d12e766498c4d0eea2ef43928b9ca0c302344e1808f070652a270fc5711c3d2e662b480fd17313ef60f98a089e8b0dcc1be8aa08d131a240094ee38d7a048c392868b0dda2de43ab8ef302ce3d1418a8f570dea3ef477183cf279a500c4e58c4d102a41727dec16717353d5e95b8de09e8b059c18791b7286a3b8e1e587150bca1f341e34ed98e2a0f2a72ec3f5057a0f1271ad2911a2d383e76c8d24824702240918b790c9e1a5c1dd8b3d04ce100c03c84e924d50eee32782c50776099a2edc4011679078e18e81e28bb341b41138b3c82472de432786ed0bb649ac27885d90baa13a46c394190245176e5bc864f0dda383c93585db1b0e15bc2b891869c1f1bb45bc864f1ace383c7194d67863a359a719d32b230d383e14c8e9297334a442cd429582de0a545cc4d6782de2e648a783c70bce4a440cf85150c492de637690e496c72d8c04849a187324d323d1c01921e91aae14b8e928d1b38d411444eb87d2406225ad14f252112ae168835c846b0804181823510ed0b96275801c85c701dc707429fa86a50e214ac5e70a2a46dc6d5426597d628a2123c6510ca601120b8c7831661022600986e50111051e2b7801d02da179a044c013048e05c4307851f04ca1ba43708089028e2cf42f4846f0d7a359c5bc82b9287509963468089848e05c43078b3d1006004c28f85e908de1af40448d1b24a251343708d6682e3004c12385e902e2201c36d846f0d7a1b848a84171852a02240b881470ade11fc6c74171848e0a54132856925220a7c2e8914f20c61f2c0b8429f84ca15a40098295011211bc2f3816f053e513c3de87cb08c6195432c8fbc853f1b8400942658112091c28f8e3282e30a4472e40898db6004e7718013052a0224123851f05ca12442b786fd0dee346c40185e70c2a49440b88def24d6319ca4241718112091c28f82e5092215bc0098ee310064944a29401381120b9468d82470a3e49442f4846f0d7a004c9358d66802702241728d1b048e147c248856f052a3b8c40185e700421854132817101262cf492885e900262de415d8f4480271bec248802308de1af46ef829f28260b8c0098efb0f4607fc33c941485c750bca1b426581120b9468d82470a3e12442b782951dc6200c2f38b3d096a12ac200816d0d561bfc2a0801d05c60992355c08905ca346c123851f092215bc14a8ee31006179c0b68b3d080212d425586fb105626843554ee39eae1bdc771880721c93d5e04482e5048e17a423786bd1dc6201c6ef94510112091c28f82e50df63b8c4038ddf10161f1c23786bd0c4a4a24a2f81ff28693b8e123851f01120b94719c4910ade0a546c74e0d95fe0f8c56e42e585ca1a3624094c08aa3202c3e685cf229d0b9637886ed10161a343408089052a091c28f85e90aa22cf430a84011da6210417284ab096a0eec7068481101611bc35e89df1c6515464058089052a091c28f85e908de1af42a8807902ce067c5e583c70f9a0c6c18e85e727ee13c42778297011a3b8a2a8c80b0d020a5412384ab096a0eec2a88e0d8a8217342e890628aa3091c34086ed09020eec2a886f500e60224405868d052a147c2f4846f0d7a277ca088e0d05ca38ce771816d1c660232771d0f50036511a706d4451dc6205c4098e0d1b260f8c8614d9395b2349457d4089811211fc0a34089848e022487292911b260a445bc40898dee02224fbd40d061e0ae44fb4089848e183c2f4846f0d7a0224246847f028e503c6c9c80b25220eec3e5865d229e05bc8c343bb9016513414883ba93430a24a2540899342202c23f8088934311fc7ab82470c1e12349488569052a11bc35e81470aa21bec830906302de268418d828d078a0f3c6c950638bce38cc8a7831d27ed418694882911cba1f2c32e914f02de26827abc47f091a091c948851f08de1af40a385510df64adc35d8315078e0f140b7828d26cd1aee95b82911d1e08b435d4e5d90164a4439083bb8ba2453c1dd83c88d770bcc95b82ca8b8b4adc1e44295a0c21aec12385cb0b92171414a8b3d1cba118c37e944321625214009830d27b92e2641a8b88852b418435d82470b92147c8318f4d1eae1244928862500461bf40399443053a2f2c14a4e5d848e172c2e48e5d028d418637b86bb848e3d5c35d90610bd211bc35e90631acd1aee12386bb167a41842e585c90dc242c4a375189861a50e2858c315229d1aee83086bb048e17a423786bd216212048a8d3bf282e33e49b850b1848e3d5c83086bb0bd211bc35e941109025174a0986e1152252b49d0506389021aea628cc510fb1418635d82470b922d527a2cf4510553d5e23f86bb848e051c28f85cb207617242e28f5709221aec37686db063a0c6c8c34f578b9617249488e5d9c6651d48a74e3386360a341e6429580461f4c372824f24fe4ee2137c7d324fd091e123845f08c649ac1378295226938be7178f4f15b138be7a7905f1589) (ReplayFast.packedGroup 6 0x2b9aa0bd43728cd00de3a78089264e1e2c35e8037157a1f644e589d3192225cca0b50f7803243daa0bca6f147627fc31c88070f0e036c2f485fd0c022a5492681a105422ae403c8403105d00de3a780890d7a00da6eec63914e20de493a89cb1922324c19a89f521f20f84286902892a317a459e85810c5e18b41508ddc806f4c9c01b9417083a50dc5714037a64e00dc3ec89d312e63f0c31c87d9139627444e98c91192626444b993a112a100de31c9275139627444e98c91181e318c4c8897317ee4e847e18036a64f1d3c274854f0c2614924a8c78717ee18e43a788070f16036c2f485fd0c022a54926895104160acc87c857d288e20dc99354479f1e0cf456740db8c5e18b40d488791272152423b85090ce900de3c386390e9e203c380878b083a107c01b80db288e13a4a24c54f0a49511e4038a95159a50de18a87b9a8364b6c3dc4a959df620ba06dc87910ca0de42f48b3d0c5e2a54150842f009a036c1018260a72f048c3c586bd272e285c5438a53160a2c949cf87d91396274c6428e7f189a25cc6c888170f0e18b41598509249950be351859ea837201ca1753978f161af49cb89ff147629bc55e8acb0fb2272c4e98c851cfe31348f289731b221e1ca07c74524994e5e35e93971baf375c7e153978f161af49cb8a4b161e283c3ec93dd9396274c6428c9123ca25cc73f885b249d4e6e3c38ff6a72f1af43ec939b06fa0dcca0d863907da201c35e89cb13a2274c6428c91189a26444b98bf727424f7403a807709f64d943de865d0cb64e5c5808adf156a27040898c3ea7bb4e6c1b9836928360fb43c587870d7a27444c886392742274c4b989cb1922201ca1b8b0115be4f749748af12466503c21081bf288b21e4a1dc633287324e42a4543793a2264431c93a1139632445fb89d312e6313464291e5272d4e6ea0d86390d7a1f6c4e589d113921e1c648899118e22fdc9d0939aa1031824840541b8c72048c1f6878b0d7a49d44e589d113a63244626899112e62fdc9d08fc328362c3c12a91e50f0e107c5ae887912724f52a0dc425107a49d43c5941b00ee1d44274854f284f4e4c3d682cd0e394f669748807061e4f645b6541b884a18e44e889912742272c6488bf70e02509c42d941aa85f0f1c9ecc3c502ce4f62a13c42513a2264431c93a1139632445fb87010f0e5064a0dd411006e2b7aa0ccc4d23ca4e02a0bc9d915e550561508748a827274c4b989cb1922072c8da86350a0a4a4a522c65b148950464038fed061e46dc1e28e8f078e0a4411586b506a5503e587847728224fde2878674a7bb4ba41868c55078a4f661488078a3cb3134648874323ca4a4a9d0c041007e1aa292bca7306e6436a77ac4e90a4933ae2868812934b0fac92b43ed82461e2c35e89a507da2c7c56293a11dea4f64401860f18a633ac57d8799083a41b457553d9a7b22cca77acac50d7a4f043ed836906fa2abc1868ee31dea458a9eccb270f0e287c52d8a8f1396274c6428c91189a25cc42d8e7f249a28463018a109bb31af42378dd900254f565c085490c0a072431853a1958a2c9c58f8ddf2742276457d841d15d60c3c1ff8843138e059c0b7943922770ae489d53a18fb22c245998787143e296c547831f1396274c6428c91189a25cc42d936727024e5a9cdd06f239215540d780b90b3e021453c890d060e108a9cbcd910bfe39fc7f2929d102d4e0692c923ea6e318248438816a6cf11dc3a1867487db269409186bd0f062b0c58e923d07da0a7c596523d8d7a338a1f6ca1b14ae2a2c18f8c91189a34845488db31af2082c285818b10aa240c6a2878523da3fdc20f83ec853f27644019469061a0ffc42189c702de059c647906d167a183c15c829ea08b3244626927c9f9b0c341c1927c9deb4ba42908012934b048c6ef878b0d7a3bd44078fcd151e296c50f8b1f164e2b645628a71041a0dcc39287db0112272c6488c930cf248f42868b0908ea00dc57d8837134a0a848228b3d15d634be1fc8830934b0dcc3a4899f134a21d40728dbd1a5e0ce201bc20d06e61f6c4e58c910cf211d4538850d13a2318c6498787083e0dcc43c899f0e92017c94d8305006d3f360918ef51bbe1af43c18ac315ae2c74538820d06e61c9439987db0112272c649923d160e276456b8ac306e62c741068fcca47b200c30791e1105e035491e4fcd95f21f6c4e58c931922286c52b8a8b0f0a107c7e680e507c20cf277ad3830246377c35e8ef50aea4d9c5478a1f163e2b645628a7106e61d143a187db139627246488c4d18e24e6c77780651e6e211a77acddf26ce2a3c52d8a1f163e2b645628b0906e629c410687db0e8a1d0c4e58c91273611d48e48303060a3bd45ba53679bbe1e0c5618ad7272e2c729a0c20d1a414c0e5c0878716b94b961be8aaea57f01dc98152af86f20dec54f52a595d22de63c18aea8247048c4038b78a54713a49d4527f81ea4782345d2a32549048e37693cd0dea1a243458b790eaa193c34b86ed02461af493f8425255e28cc39084e9275217a459e860f05421f64a53942d139627244e981a1181e31c44b98a07159a4e8c2c08dcb20de039452e52af88124a961138b3d04cd49fe3aa927f058a2cf497c52a38eaa193c77d84e90e314a2659e882ea4ff210476941238d16048c376875521c9486e30486071a8943d62f381931de5)) (q (ReplayFast.packedGroup 6 0x410c4ac5427803e040201bc6fb006d50561958016830b061448054118e8a366c157881498ef0c5c63b53dd9fbe2b329ecc31527434adca0d53978656160a715d1211c554e4e35c8b59227936362c3857f01ca363206dc75301b54d5e2b48594a64f0fec110830f06994b9e4098775293d48f689e8d44842b085414782ca9eef2ba46328af89ec35104571479b89d2188a1f8c80724790a4e403817109d21c820b8c30f1ec201e206dc3fb05e20a4411082ca806f0a4c06d8767167a1e6401b913102e10a4e01b8f35006e0a4c5778b390246036c3cd87990e4a2b245918b2b152e289c3c586bd0ea636b40bb841d15fe06847bb81bf25ce0fc458652e78c7236442ff895b07da27945c08973127618c43c385489eef101c6ba4293806e3cd401b8b3901b61c94564812316462cac3c587531b5a4b9c1f88add1eee35441498afea5cf048c5958b2315922ce40bb87250c722a5c5318a270d7a2c346c885ff12b60fb44f28b8112e624ec3c3939682e32bbc20e89d915fd036e01b8b2b01b605c27b7cb3d05e64d5a4dfcf790c5a2e0429586bb92763dba06dc0db13b200dc57f92e701b60224993943681b700dc06d8f3485272d645b340db806e036c9de82930246036c35d93a0852700dc06d93a1100e022457f841d15de0c544df8f4d052618ac0b68efd229e4a4420c819b23c10a4e41e84ef0a9a0a4c38e82b7272526fe2b488071ace39f44df93d58cb64caa9d0c03701b62b7459c812316462cac31c8ac9152e298c513878b0d7a2c342ff895b07da4e844a28cc50aaa41bc2cf90b7227e06bc53c4df9900e37e273ec65d063639f29d0c96f13c23bbc3c38065170224fc9cbcb5d0a92495e0d486309bf3188c74784e9256d0a7e4f0938081b700dc04480db281e3b8c6fc8aef083a2bfc974830d07063dec919834f03aa06cc9d98093053d37e6a07941681b700dc59c812316462cac56486bd161a495c6fc8aef0f161e1c1f6863912b617fc54b8a63144e38ac4f089e5130625cc06d43ed90b61d141f64df9900e0c3c1f9941716da0f142748df902da0a5c32d94970039495e57f925725cf10745775257a82e01dc274854f107a509a7b7cb5d0a92070c3184df98c4605bc4df495b8e864d9c1f6cb591b21017e42d8b5904a900de09186bd07da00dc02f8ac112b61c943a787531b5a2c941f88ad506e61f6c4e58c4d16ce1dd457b8f7715cd256e02f812307da00dca07880712b6183c54a944b288d256e091805f15822c745298a87006e15d41f687010f161af45928f6f15aa06841b98ae70fb6272c4ea8c4d1926218477786bb0f0e2bdc20f8b5d16ce0f8c692888912b6180c3a3820905ae27d419e8a351bf148f694892e69edf017c09183ed006e2c940448b1d14a62a1c50b940f0d7a1f644e589d3190a31344b98f6f1cfe1e1ca0b8ae71fca17a430191e11c562edc9d982a104553dbe091805f07da00dca078af7083a505c573405f87da00dca078569100e017c3078c530e9e02244178a950b2a47842d68ee707563dbc620801f0186479e7a6829f849e0d7202fc3ed006e503c3c586bd053e1c943a98dad07e2068402f8ac3165a2b5c5748d651eee2be202fc12307e2068439286bd0c72479c7bb805f28062e8c6ec51e7959a29c455c4f77900e059c1fb8de087e34a442b48b9901fa4f9a14fc12307da00dca0786bd0112479c5618b2d053e068456b8ae9041a0dcc3ed89cb189a324c35d8af928a20f8c1f8833c853f2cb450d8a571516022435e923d1dc63134556837d0fb6274c64289731cfe505c57494691fca0c341c192e90bd248cc7bd8f77053d479e35e81230f160fb401b940f0112017c8f38acb24ae068435d8ab8a4af29bc51d89ff1afa272c4e98c851cfe47944b98787249a0a845cc8078a3cf1af4091878b07da00dca07808923ce1f643c5940f00be274463192570d764ebc4e889910c724e844e58c9117ee4f7235dd40f100e4adca0d93970d763a3c3e5831d25ce49ac2788e70a3cf1af4044805f0fb24ba431c87010d7a272c4e889d3192226444b98bf727421e1c9ec91e715362bc47df830d07062edc4ad92331ef607fc0df807917720a04a0a51e793a625cc7e193dc80bf017c4ff8a3b14de2b2c55d945b153e3b8ca018ab71bbb272c3c38c4d23ca107c12a8eef1705017e31c857528220684a018f8f139627444e989d50f0e32446268c63132225cc4308bf724ae4e8402f8acf16023bbc8f3913d2499017e6498c910c721c0420f8b5d10f222244ad893927aa2bc456f946314e243e46ee83150a1a0c14a0d8749079e017c16b89a928bb28d407453d59922479442d93d4a8233b8c3ec8639139627446488c4d13222fdc9d087872822505c8f2885b28ba29ec7158ae0a8bb107453b8aa328b735f46dd89cb13a618143018c4d12e61e1c12a924ca8a317a4948881705220f3c66f5417861e46dca0d540f8ea213a42a784890c1a14929d8c2a100f14e5e40386bb25210a7e4038d171bfa49fc8f09487276100de1f68123006e2c749cb874f01124c9c14f81a1286e2ba29cbcb2d160e286c52b8a8b0f161af43ec94311396274c6428c4d12e639fc6c88d4f0e86503a01bc12307da4e5c3a78089264e00dca0b544ba5621d3c403882e92a31f644e989731396303c2f48e270c5a14143c38950a82f2764a0b54478342) (q (ReplayFast.packedGroup 6 0x2dbc0bb8c7114ae2a2c44287b30c7a5282442cad7155a0dd435e87810fb6274c4b989cb1922286c52b88031a8e376433a820f23c23b9c68b8f9d0c56068c85a8885145125365b783751652286c52b8a8b1006038c0188dc515d22e1c0b38de08ab700dc2ad90e48d0b165c9ab8ee726a1156e3be8037032e4f8c009804f0e4a2dbc85686390d7a19c44018a931446297c5588d31139627246cd8c9118e2081c6ec92930ab615a48f08ee70336345c7ce85e51e6e1e1c315871523562bb47cf85631a4d156e3928ab11b36083c69889cb19260dd452f8a2315262dbc0bb8803101e2c2c2ad8477023e0eb45c38875225e20b44828841084a0fba338cb3d0eba4392027c03721ca004c9f181971006048c01b86ff04a21af43388ad7155a0dd43ed89cb13a6303c6498c8b009e25349d486849b8b0dd418084211aaa1e048bb8dd3055e41ea342caf91082107441892b115d1013e55683751436295c54585e90c1e2cf458382a101c6372c0188587213e40d423b88671a8a013c0e381308ce3065c4018123006e1a14338894d80ea01dc274926b0f7a1f249bf8dc48ce300dc0cb86852752200c97c455b9526288c52f8adb15622c2c5768d3106ea038c18089cb0ce2410c5d08c0f0ab2156c103820f07ae212c08f88710bfa161a342c63900264f8c0cb8123006e1bfc35e85e90c1e184c59e868518460bbc3be894c8d0b21043428ef58efa521a5eacd950e312a363db8dd2929b1f644e58c0f15b62c2c85b894c94bb2b341ba8aa292a30a440f1494d9526297c56d8ab116160dd469880e31b96272c3db8c0f1926410c2c381ff023e0b2c6aa829115d91a163098803256220aa009c013021906060dd862a821b00dc9e64013824600dc37f8197151a04341698b2914ae2a2c1d1842502361af400984bd0b5a12dc3ec8b07139627244e98555181e31c44b985a30302041c3428b6f03a63b1406a801708ea1e048d281af17a91a1677a93a880272ca41d1842500a2046c35e87d9139627244e98c91181e31c44b981810d0a004c6ec8b6f0f66074c2d1810702951a169ab8b0720de1554083859f0296124c0df894c8303286c2f4860f167a2c1c150906f1b4e18bc0c08a5c821b1df401b81230dfe065c9f18a8d270a0e8c401810d07f2308c033861309d2022429284bd24d61f24414947b08723c2a086cadb14be288c54986390d7a1e1c92685ad0fb22c2c9d589cb139225446488c0f18e23e5483786850e4a2dbc6cd929302ee083c08f8b81021a2d72926c78715b6297c5118a930c720e8c02886bd29821a143928b6f02ee074c0a680f916161f646cd89cb13a6083c6488973252611dc92654c18d7a17a43078b0b0fb227244e98c7112e6424c0a581bf0c5d2a3601b8a8d21c935ce3098828951b065c54694c11ae62e1c3be9468a87f15a47f04d73806e2104a1f8d73032d5306546943f032e00dc4208d73170e521aa57c4e925612a36a1f8197100600dc54654ad96de20baa1fc197006e2cf4a1f84012821524657c836f15ad5046a08948795fa520e20e8aeca87f00dc0cb88410c2a3bc2a08d48d0efa107457453e3832e048c01b86ff27c65044a1f90e5072e1024a438397042e52442b7857106454f8e01b819702461bfca0893e321c95046a088037032e3cd442090c8a823065c09180370dfe1af4a0894ad1bbe10244019483105e4fe439281ff1b3552b60cb94110812048c01b86ff072e200c35e93e3287e20bc39294ad03fe521e1a687cd290d52b63ec89c918e2272c6488d9b17721ecc31e8a8b14ae2ca45568781294346940378bd4a90f10241a683550622521aa48d3db290f200c204882f0eb62dbc3ae8f0901e251ec27883229e13059c7848170a87f0e5c204860f167a1854110943ea7c710244019483061a4f8aa41c613167a51b611093a6a823065c09180370dfe21048648803282220b41ff946aa7c720bc9f180f716dd50463098b3d1df64b5611093f8a193200c86490c684e347d49484197806e048ca2d8037279a1af413881970fb2272c4e4905b189a31c43be87391516286c56b878110263bbc89e86031a8a28a449381af0b46169c2b0849a832f00dc9e686bd032e1f62919c56928de03ec771946d2521065e09180370dfe065c1cb86bd279a09c44e58c4d20b61df439c92d51516295c50d90e50f02204c40a88070c060f3c715923315d23acc6d552d58efa1ce4a4188130ad2493e2f4946e84e32a4c5118a5f166e2ca431c87d91396274c6428c4d23ca25cc73f9411249d08ee11d82709bbb15bc2b892d483fb0a640fe4197806e048c9e681971bba516e8328b209bbb1af46ee8b29165a2be43ec87391396313412a88130f02180c302841f1451377684e86bd0efa2a4c5118a5f15fa516c56d836f1bba1f6aa2dc6bd0fb21df452f8a23152618e44e58c9128b637647718ab0832f00dc09193cd032e520e5948b1d165a2c1ca189116832f065ca0cc77d1641065e35e81971d7d2fde32e81fc832f1df452f87d913961e1c6488bf7189a18e4a46877d15262cdca089418832b06540cb834ea9032a8c5528c65156951e605a80e8a8eb156c073546f8b5a48eaa36d1f50025517e81a934916f50a4e11581f103de0a4a3ccc82d0f3220baa28c31b0795512e18088baa8830a241e254378ece102c4184e4b9c96272a821cc911926) (ReplayFast.packedGroup 6 0x3dd6328869098731f4c5ebc3890fed2e4668d84c308ca14ec25247e98926150c26142e38bce0b8c28a91f7212a1892314cbd70c522e44a34838907261fa2314cbd70c5220fc1a08c3897230e6c1d293b88c5318a45eb8b2d160e2c74a5c8b290e7252844f08945198a27944b98b9115ae2ba41808a1b0aaa38a42cf8d4f1f5118a65eb909d17ae18a49dc8341225616c40288c3d0f7e1eec7ba512b9d7e17fc9da877d15b62ac49d68ea1175627827bacd8f1b621332314cbd71eea18a43e98d15061a43944038dfd1e920d842f080cb230d18a61868f751a2a1f4c5eb82e30c52439440392e31e924f541b093ed22561454a0f4f75868210ca5ebcf7517ae51a47f6838929ce17fc1c981a129de3c827bacbd728d22f5c7f68f7517ae0d0462394e70bfe16c4a338639271253bc5664f7597ae3dd4a3451f5a9ea0d3c1a893c929993dd65eb91f506821f4c3fd85b11a2a3dd4926c80729b13dd618685e10f9e53d49a3834f297a08849264d15861a15c42b78f7529ba34525ebc38f0fa60d045eb47ff90720d045ec839b0f7e1eec3ff85e10bba53e4a7b92bea9f353d44a694f7a5d2145c2a787a6a9eb03140c78100a57f253409f8442a3eb47d441c92bf28d153ce1d487faa9e30bfc3db8b9f973e0d3aa77d4e7140e29dc57893a315ce2b84a1289e1083e2514662913f216e53a653c859ea57f47d441c94e90bd2539c1a094ef0fa61fec1c4839303424afc79054efa3ea20e4a7483410fa64922a74c5e929ce1fc42d894ef15c22a8c8c894e927b953be2f494e729d2519c31c93899fbe0c049c454e985c647dc186834f033a04040618c66a9cf415c57154e3a84a4a0e65b9282a7134e24a0ecb0123222ad29c4d42520b227828fac34123ea17a461c8bf907120e4c995c1a11e422b8c95fcae123222a8a8fac34117854546291851b0f613b8e203819d12990d0600986f100261bf4771834120fb1df47dec1a115d13eae2d88faa9dc7004c37e834100261bdca534e33a1fa15fa1a0c0130dfa0d02666c68310062e2441a839b20fa102466692cf167a4b7c64fc2c723ea327c1a64bd5a0de2c225dbc77b15d50d060098341176e1a0c8724bb780260d0486487ef13df200c18694df0f9215c42b794e913de1d6ca7191ae8d07200c4199353167a4b021a0c3410de2004a1a0c68315d2004c1a08bd515ad0d0600986fd0d0653845948bb706824e2264fc0c702012ede3418bb715ae1a0c574801317ab1bf453a4bb78d065384594938929c21a0c0098fbd14b32cb458394a113c233145c8468380261bf4a7086830fd31df4a5346298a461dda1a1c6530c510d06a7085690026201c1a08089091211fc3bb82c9058e37a48c383111e921fa48d74341a9c2201c00985ab0ad23b8c2ca859900a6183494880f506821ef43e087e906860d348d782bb17aa4cac39084c509de12921a1c2c7043638ca1a0c5690b3203d42ca9291100e3d248c3865b1e8613c499583410686179c16187f91d6610fc41f4683a9ce15a400987d307120c3452c86890de6291433f92bf252201e493f85950fda16bc3418415069a087c1b0804509ca5072341c569061a0e2495f92910b2a16bc93f8a4500f21a0c10f86970a2e2eda341c30d07121f4ca78467f8d0619fc8a84a598026539ca70830d07121f4c2b494ef0eda02242d592d91dc616542cc8c9f14b2183441f93b329e30d8408c9137861a1f4c049824f226d53be2b488070dfa537a9f0c01b27c1539e00986f129cd3dae1888f6a9f7b193c40386f30d121f4c1c4830d1c02430c2b8856f0d2e3ef410f8045177d53b69f68a54a9d70afc1608352a9d30c343e988071f7a44da6ecc0191bb1362e0ff8d8aa9cf538400986fd25c61df49c252e3a5c620fca72c8070fa6537c1c492df0ae215bc6bd8f7503da461a971c39b100e1f4ca6f85710ade461c9718d7b29c707b47ba52e38ade15c418687d3073639bc9f284ef061a1f4c9719136a9c31bdc00954df8fa6536aa6ec1ed008d4f9618693e4a9b70e247a4830d297a1f3c1b0865b27d953663c19008976f3f8c5db860d283a319a67dccfb1b4d35ce3b48d72a257177489585e6a9132cf42e6875d291138a62ff8e28a9af1dac10e8696a9ab2bcc5678dd31549534e5718acd15c2355c55154d183962abaa19c2252865533e5858afd15b6355c55854cd858a064403c53f78a164fdaa65cb3d104a4b5287ac4f11bfa43d49ea4a3989de28e2a64cb8505761052a62d4211026205c6fb873907a62bf2a60c397042e0d52a0fc397283d52865948b1d297236a2a3dc38b266a0d7a9f1c2ef087d4be65878d3515bd359e2b88d66a527193ca4b52738bfe2c1a926c19108294746186927295233244626899b152144be1b98a649bb3006c00e897c952336cc5488d790e5e3484017850b079e062c15783c51a8a09f449791d10e1d372e2e584b49b8b478452a835104364a42693ce4d16652e66a2c949f273e39343978f5522ba2bca522c073173125363e0834e910b15bc522467181f250fa091c73b1a8a00c419c90350ce6160a01bd47b23c1004e09180370026516a2adc7b71d0d013e31c804e832f2dbc30a8803021b2e1c416401380260432027cbb9023e19d2009c03721ca065c2ad8037009e1af49f180130ce22b5c55683750fb6272c64989c916521c943c0894d160e)))) (q (q (ReplayFast.packedGroup 6 0x3c563be8ab09db70c7c72ac6f7034220e41d282f51e2a3b6c3154ddd8c720c7c6ee8ae7276a124484d4ddda96218e418f8ddd092220cc8fe94469bbb0c7c0d086f91d6a0c7ca338e551fd922e65ef8ed11bbd0b4e45c8a57160e286c5748555060251a47cf88d911c625b44f08c1d29360b4ca188fe516590b4e76889d905a522e66ee91f111724ed28f9c7d323e522e6a5f91f10602155418f94bd17be2e2441a872511722e543e991f320fa2c846a88ac6a97b52f484e54bf9d7e47c64ec90df27462b8ca4f91f123de2a8a8f8cd33128231c445d87d3071e41bc17f8d0ea3df0e9c2d891eea1bf0c7c86f4dbf907236fa86fc83923fa06827b2c019003a532a6eed473063e47c4a668ddd15da3ad483e4ddd95c62b8457694bf15e2200c9d1831f154636242f4907d0fa63d341c98ddd29ae437c29e8c770bca02941b08f652549535e0dd87fd06c24cd427892a4a99b47c4a584eb58b62014437e8f870c5606ec0da8eb4a997006c4e251f38dfa47ca8f8d4bf23e22bc4570883329963eac55154cb95c620cc8c885e924ca4a928f8d4bf063e3fb40d087ff906647f2248c8330dd612448f887fe9d5b25cc756404fa16e013aa63c51d05f952fe407831f297e527c84d94eea97f415ca5ec5552191334e2b0849719a5522e177822317e551ce1368b0d15de2cac1a0831f291618dc31c864116462cc4a3994a10eaa35a40d086910916088c59e93a8a943298c5138b390bfe0f6432286430c72205c4f089e5128a25cc91590b716f6247c316850508f5522e1368b0d15de522ca394cbf8a9e32faa4dc0e50c021602a45cb2b29131df42aa90c91672276459a547384da435a4dfc041137d45862ab9160a35b00ac8d6519ba07e466a784c8071e112dce0288b72a54f1f4ca5e4681803e4a9a33fc6810cfd178e18e85e2904f2014413481f903e33ba845c6ed21153e462038f90a847202c6b353e58cb6508a6d0c7d51b41431e40090c698ab0ff462a4fe59f863f92091c73d024530561b68c14937f3f0c4df51618056458201acc6f0069469e7e191a69883027c62051ad9f8646b2784cf0900f12dce2d68b72a6ff1b346b24e95a0823a52953d2a702e94cde402937ea5e30e0c9f245e38f96178a938c093266d209e18792f0903f209c40f51e380ee49c27c8c07323c5372e3008f908b9317246e5468b900e1a2a5b1d3d716c5051e4058146a0c3024483049f780ee27daa26c593297d508e3e49422a6cb201c9b2535d8d924d72a1bc5eb0c592dfe1808b7ea00f2e3c8034a39900e28e24a8c80912a150164009488a7b72024a2653c98faa531a0b8c80b02e108d63228234a75b059ca39538f8602522a9c4d40523ad4d6e188938ea4cb20049324da18cb236829abc64d1f2d4cae1c5935aa4c7148c9315133900244ca6dec3731b7931561868c549d0319747405305906e50da96cc65329ad4afe307935683c7202c0f14bdf90062f7a747c8091d1d361e4048d86a5270e0c9ed524d86224c128fbc7d325b1409e04b9026a0db201483651cf89fe473a4f6c64d13d945fe0d8949a9f8f0c3c7e3516d836245b2526c45f149945c6164917ea1930c042ff91711c092fce1d18bf2a13303943008da69deb027c05084309ad31d5484c4c41838653a25c8c1c30c5d27be35191c885c71d3494942db81620a12136cd6904da0b8c401834105b643248d889ef074216c45c887fb167a209441087bd0f820d3415c8e9293df0b6c1a082e31ad246c4864880307120c3468a89ef299631042ee94f509d23bec1a742db84da0d0416d843327710b6e1718d691da209b4a438ef515d2286c52b8a8b160e2be456b82db155946c6401864f0eaa1a2c3494433875210ca769c7d31da52e462d887fb0f7e17746ca8b909ad335a4171883528d5461ea7a8c40a257145c3b850f58ef62c22769c395187935ce3c18af89ad30d043e98c390fee0e4c0d092a484db0b8c401834110661a0c4ec826d24ca17a48fe8bf9265509b6171883306821f4c3fa826d092320cc4018ed30ebe20a42488b3c84db0b8c419834117f2200c1368615167a323c41588cd85821ea2248c2c1058a1ec42598e6284db20cc40188291d0a20b464787650f7e15bc0c887f70922177c73088cd0a7614d413684c68fff200c6b9875f19e918a628b869085c718a41718d690ffe2cee3e98b3b07361f4c68a8f2921c93ea611293f88abb158c2ae4f29900e193c7004ed5843e46c23ffc3410c520b8c6b4839b17b21ffc3de8ee30ede3b5273cc51f0d2135a617186291f164edc1718629071e3e2c3e981a11bba4394403864f21ea1f3c5d283171ad1348ea5c8aad188f381465b8d3497c716c479447a589661ec220dc0e3128a23ac6a98fa906790b8e1718fec85b70f4418085550396038c1b68d2317c6106c47388ef192631c44b989111cf210c45ae82db208d0b8ea3483410f4a0b8c2d883a1188d0b8e3d287d307120c3468a91f505c61f0c89542e385c61782895cd15249a38023d2c6290682426c0d087a5107e1f4c8f9509b95c6527c5708acd232229f455147a58c520d040d08e550b620ea40288cab0ff61ef43df87bb29b21d3487a92930d26129411184cb0f4a3a4c0fc8bc09cab415c2ff909b2712193c3a687b30d2211bc72a509b8bfe4e243209008a12b0e840f24fa983fe426a72ace552849) (ReplayFast.packedGroup 6 0x1e22ecc3ff061e202c1c4834d0bb2317c0b38daa8f37202c32787550bb21aae34b80890d2512462e883c887771e6c433849115ae2be42aa87d704da0eec59694b91a4a276c5f5884889231f5c136879b0776219c2488b01159e29ec50585550cc2202c3c1948d20662bec327874d05c6310435587190e362f7c054846f129e068c52c922b0b3e02b44a086a314f20c0c45d449190ce1f5c136879b0922202c3c3884927de42b4327874d05c6310435587190e36444c5aa8a591f8e15c43e98e36909317fc2aa8d25232227844f28945198a25cc85b90cd20de2e447e18e5a89231f5c136879b0776202c84e93830c9e1d3417186ab0e321c6c4248cc28777124487287550c9e202c3788d690d22122c1dd92b125113afe8a7829c9d6b1f4c72ac31506bd332e089824698831bac4ca48678fae09b43cd8b070efa219a5c9c41f2169049e626812690cf2c2c40590030c9e1d3417186ab0e321c6c7b2884994b215c4a29479b909242b4424945b0f362124a4648658c02071e0e3862e8f3731043eb826d0f36332c72a8ac30d960b74106836b1b962a2c52b8a1b0aaa3ad4489896f1f061dec59387811d7e3c6433b897f130e26246388c1d119e30bc1308865009a038c03789a920fd2196561836b1516295c50d886510ce21e45c081c307be2e4a78cc73d0f1e28a40e186329d7f202c31b8e7d25c2514a75ac6cb05ba08341b585551306251446588eb198a25a401a82610b3e0374071804d10ca219c8c69269089a19e272ac7d704da10cc55687b9020e23b63e988ec99971df43cd48ed862a0e4c1b047b9a212355a3cdc8ed10921f5c1368b290f062cbc40587d3062a4b6c3dc8ddd167a1d6c274879b248e0092219c6fd086531064248ec08bb7202c41485db105523b642490ad10921f5c13683ad11da41724e0c5b10dfa53ca4dcc4f1028d23b641f8ec128b617fc4e08af9165246446928739155a278465588ec90931f5c136880b109220cc89886130c2a4ac4647882a90931f5c136880b1372212462093ee909326e44248b0f012e02543eb826d0fa60c5472a85e927122e349c148499372332c2aa884915ee4e7c692919113c22aac4a28cc52456167c23786f70a9a16c424984c29093149c3c587d704da0eb44244b8d901613bc6ee8bb1012121262aa85ff13822be469289e1128a44fc42449c18bfe270485e81af171a25ba665c9b90fae09b44058b072006310627787d3062a2ec46ee8091248e05bc78c83c693731f5c136880b137218ac7a681b90376270e3e9831506c2332c1b349c198821e1c5238a7b121526e63eb826d101627049f787d3062a508c73e8ddd137127064e18b0f165a1f5c136880b0fa60c5472a85e923ae1e0c5998e7d1bba270272ac7d3199a50724e1ce550aaa270c57b939f1b12349455589e113ca251466289732456167c316846f0dee16c43f449c38aaa1e2c3eb826d13862be4a5c8d2513c2276c4a2913f17d6212685b884893871e2c4e14ccd872a30f24e1c6391016333462094231cfa270c3e983151bb931062ff85551a4a27844f28945198a44fc4b98c59216e31043174e558fae09b44058b0720061f4c18a8ddd284639f44e24ddd8cb6489261ec6f7187934261ca864b8b62192a666c5550bfe1e1c6668303060a3db4424c5ff0aaa34944f089e5128a33144b98f95245631bc8668fc310921aea666c8bb0f06276c6c94b3b811637441b34a5989e20a6404646898dee30e2169c7bf0bc909b6169826d161a2cac56e85550026296431b86390c822c8c598868916722f7c4a7942e94b309b457782d315ba29640098ccd167627648d890e496772c342aa8b2b167217fc1c18ed51db6253c8378783020e1df4598835d166a201c327874d16762822666cb0d16562c8c6668b3913b24f2a666c5550f0e298c54b8a270bfe1df42108879127233344a7896d0b3e18b4350895b0a9133366078c4d1f2a38aa5efc5ff181e3134684922a9677089437a86951daa497424094b494b309b486b46898eaa1a2c8d886890d2d2656327899484db0b4c6ee826d15ae2f7c6df8b3b14b109b672a8dbf16762f7c1368ccd1d6a4b8c8724ccd97be0c343e9826d1e9a0e6c68a90e5100e4b8c7a487cf18ce196c0dd8dd127da02946d7853d283e17940bc85230e392f7e5ef8ed1199939561368acd1caa3c726eed4691d7e18dc16986390c823f7c5668ae715d6201c3e983891bba38027efcebf0c720b4c8f88fdf254640c437891b128d54a8e31c883f206249ae3788c38a3e318e431b826d1e9a3f7c81886eb07120c341378ed524ba093a75fd46905a63afc56693b507122b8c9d1868315e2527c8d0cc67020e41bc84dcedb129d3afe16990571d7e52c2618c39f18613ca679494de9db7303c62689591b7253c275fc26d1d7e1a0c9ee4ebf9e9a3f7c63381bb1ba214e47f68c6704de0c343e983890aaa041c37b87fb0b62168c6d7894f03da31341278d9104c638fa325c7d30c9537760f28d149a474c4ca6f42d385a62bbc5958b0d28e6377431b86390c822c8c5988d2329421d549359443254537761698aef161a2caca448d2385a6435a45cc39123410b4ea3982d31bba2ba469188b92729348e6ee8b0715d20c7c5968fbd1d6a348a6eec6391bba22e475f8ae70efa3e2c5764ebf9bba3b6c18f81a11d7e3ad484e85ff188e)) (q (ReplayFast.packedGroup 6 0x1cbc59c43fb861e50341fd82b9079550be0e58aaaa83b119479f540b8cae1f3a9c5c317271550260528366a80f0dac54f4b478c9e2cfa42cc6cb10b109c62d78569247603ec1d082710b5e0e845a380890ff530362d58c0ca7a31bc45ed53cb87263a32986d30d14a94e563928691277d4e261d090489ce3524c58545d78a360bf204dc1710bae195432c86570f96026c4058f4d1ce205bc75f5363849a187a989c093011a0c7475f52e399fe006a968c2b705394a5e31592958a7e1ac22ebc09b101605c43e894550f9a175c94a83cd03e6460294ad45502e21f443728146a453204c40b8739278d3afe75f83cca2d30b3c3594ffd85a21aca6d8c9830cf60cac46c4d8f85221d4c38d4bd180ea2f425f8c28d0795176e3728170828f15bc2b88e608137026c2ed942302e21b7c3e88d8f17e2051a6c7c657049319640239294828f05c436f87d1028e0c6c12441478bb6508c0b886df10161f44730856f1b62363c23281470bce059c3598625059e148c28d87aa9cc3011c02486b69b63202c2ee86b108ca01226c7c1710dbe3ff26b3c4a122852d862518b6093bf127c35847798a7636822f1c83510890b9618d938a8137202c0b8809b05ca1f2c32b8659012205bc6b391d7229e2cf2172c09b012e02540b887d10dca029a0cbc097012a15bc17285dc8137026c4058171032e508c2f187c90cae19646c78db10092010c91445e3832e508c0b887d10dca1ac424f85e322d1065e04d81711cc2065c32b86590caa1de4309946105fa277c02491428ef305c432a86590cae1f2440591d70bba501c0248d952285065e4058171032e05c43e891d70dca1de43e6856f22d330ec124c80b0d6609240f99169252d2e3630992b1167a18544058b6f05222e32730cbbb02e11de640587cf0bba1de42f14bbb87263c6a3cdcd4b16091de623286b0813705c404d94230db2193480f4629893e1204442409b82e21f4404d8095012e4ad22a8c53b0d61065e59e8551289d026e0b886d90c9a1f4404d86290f36065a314c6d90c9a1f443148b3d23e2154424085e325a118a6405862902ce317c248d40b0d21065e40581970eaa35a4730882514661244390409b8c9a202c5dd8e610c5205b40b3809b18be1de43488e49280d39863aa826728121a42314c5df1cc2144c3144d8587263612668c80b19a14b8624584c28ef3024c04b93d104321de2951c6510ca602425b1cb6309020242944c7d3198d334618e8cd0a5070bdc15b82c1078940ee3df880b20761782935d1f10d22145c03c4f159e2a2ab2912c56f27ae0114a3b51f18d2a0b1c34849b9812602544dc477780ea01cc3bb51a1943e296c5478b82a213285c5298a8717053a961d288391d49435e5578783155940ce1759031848209e2801c5ff1baa52027efc7cb06cd39263298e488bb720cc2ed91310c2a323a78cc5ff1e313f1e3978ad89ecb205c40a8d270e5e4e7a78cd2831a493c265ac867a9e0f132c264851905f904160ce81049d230e4c7484e2d8bce38b42f04db78992118c6344d85862a3612691c82f0a4a4ac25ddc615167a317c7834bb1858a08c20cbc1970bb52e3624893da9677121434848b39166205a4dfd0fd1a651a0e41c8bc282e31a0c6df817092a33b0458e8b29165a52e439c8bbb1b4d207e97d881e8d0743940b88ed11d8241743eb826d084a0eb43e98315071e31d49d0810709f617fc837894f198a303c626896f1cfe31bc6c888171f8618bc94e81a915110eee27793d70bc90c2e1d381e4852b08949c6417182e2402c1dd89510d0605c42aa8b3b052a1e2c6ef87d704da0c3c1d68389171a0e2489485551bbe0c7c4df94650bfe38a44098edb13c2253c4a290cd18de48ac6d3847501aa02cc52a81db06152cee0b8900b0aaa25441dd839f0d060a540b88ddf16762e3659694b923412cee1dd829502e225443c58683073e26fc8948ddf28ca17fc40989e1130625146d380d519ce07fc33b86a1103926fe89485551bbe4e0c39787430e8a17fc57d8a1f1db6253c4b689bf0b3d25460b890e483c744ec42141718fae09b41dd817103c6197414c936283c70eec14a87d704da202c78c87bd0f92536c78c83bb02e20a5432d87c90f7a1f5c136830f10162544691839f0cb6078c9a393ed18cd078e59d8019101605bc3e484ef0bce14e437c839f0cb60c3c5c681e3069e1c4c9f687ab04c62efa5c6cb3b0032202c0b784ef0bce14e49c486f922e21eac131826e9677045c6334951971a023c0468b3a869715546db4171852a1f5c13683bb02e21ef43e4865b0cba0a4c41f8c3129c90a4e1ff829312a20d2a149cb3d20da1d6c7844171852a1f5c13683bb1e320a647b2883f02e253943eb826d061e202c9c683fd170905c63eb826d07760a5478c8299042e086c14981710a2e2ec27b2c29910853c663eb826d1e320eea7adcf5f0c553c66405830f0fa62e946ee834a8ee701d403987728bb3193c187821f03f90a561dd82950bb1332e03982271765330e3b08e9e852b1bac3eb826d061e202c1c487d31daa330c3e4865119963c64112868700a60d8405282471b560a548db8f5b0a9e131a78cd1bd0ec2122c7314ccb8dd60e2476a8cc30fa60c3c665836099871f4c1c4830f1016514c5d283610ade01122ecc7d704da0eec2ec8a59907e49aa433c30f236e46f41a7822701ee) (q (ReplayFast.packedGroup 6 0x36dc17780790a961384266846f0a3e122c8b393cd0d7e3b042a980169b6f3c2c08880510746052407d8171002603b421a827917e607b4023822504424f5c24e8db7269e01e2785c43500a21ba425084cb0a9601e411082ef17e5390e94484390222341c0df80510746052407680fb01aa390c74b8cf91dbb4a8c18694809d2f0e8c02882f50a9a09e45f984cb03da12740234cf98d7e33e2721c6bd19f333e472187d899f32c34909918b08791ade08880510746052407d80d50d6e3e1c29f85390d7a1bec37486fd002613142378cf89c87272c4e98c0f12e610f431786a5161d33e69e68ec1002e155c5898be38efa2c5a35bc1111a0e0744315423b842e08ec00d443980a20e8c088814901da03ec21a84390646341c0e886b7093a2eb61e0801c8d6f01441d18111029203b407d843508720c8c20486b728da01e235bc47d0992131437d854b1b2a531c28d86b696e7148c30e4435874603dc135c1d31e1504ce8c4826b087d04461868435022204cc37e86fb0d7a041c5d64435886a0e8c07d928f0b32507c28f946e8d6f20bc3e187c508d910f62aa8b730b0110e610b831108124de2099c115086a0e8c0288133087a1adc6e8849d022610e235bc3a300a233e2099c4350746014407680f702662f8c9f686b7099212746e88cf985d240c25f1c02308711ade9f6847d0d6d044621a83a300a21ba474b930f02223744250843d099203ec9f684811b6e32c2088c6e90746014474b8435022207440468f0b093e03dc26584c90a321ade97493e300f110d61d180510b6204dc2d684350dd23a5c67c86b7012a467c1e7840925d23b745f146b780a20e8c21a86e9261e04dc1ad8dd109424d149748e4306aa098c35b87cb283d4d1621a86e900a23b748ba530f84860ba413c4be3820e0444046930f093e4d3c263856f0a9e2f8a8cfc137086a1ba41ad83a300a23a5c09d835518f23744088808d261e10fc24f82630d6d45d62508f2b8a96131a76ec4350dd20e8c0288e9708fa471a67cd35f091630425f1cbe319f22c9459b919f167133e6352865f13c2331467c8d71222e3e4c58c4d719f262c5a67ccf9316212f8e4e589c9189a31c432f8f931635197e3528816886b0e8c09b94330b5a16c408384350cbe0d541e784090d7e3b049e687d9139627246268c7122ea01aa32fc1070b6216b421a822517c510d609d83a300a20bd437d8bc117e607b4112843f25d2101c21a854f1b82197c655cdad0f5510d610b82250b5a04dc2d881070226011423e8be300a21bec2a78435098d2f8e35f8bad9d824f343ec89c918e241ba5b9c6a50bd62c6a21ec3a300a23c2c26584c903a61464974934500f110d61ad83a300a210d413c830d1cde044c1208dd1093a10e221ac493020e2dcc21e8be308692dce083835b1ae210d618682f529021afc9e68f2b1d824e6421a8bac8873011410b823d04ed0d6e1d180510f7a1efc3e0894d06a2507c10b835b04f20ba421a8145022a37440898045093a4d3a1adc3a300a210e41ad814488730e8c3e0835104c607fc4a68407080a0fcca0f8b430f7a49740e8843919560d6c5b987d503f21eec3de8b851dba4f34760937b0bfe33e2a9ac7c50f86127c9a755338f8e3a32a98c375060a035c19c4e238c9a388aa97c1ff0e3218dc33c552d8166061c5ba52818de216ac91b414d81fa0e842d79281029954ae34884b30f4d1e963d28690aa53102441a882a9aff1f446bf4f679ece18aaa93c30f069e46f407e9525858e01e2a91c7c10f9635225bfcaef16fe2b72a90c80328993cb632686dd073a49743e086b08ea71d4c79687a8aa3f089c34953e1803a4f8260fcdd10116307aa8ec15b0509546e36e914c9377007400c801b1375546655d837d1549475639f91d4a86b1b9c6b84e45a86a3912a8bc16d1c591d8e3b187aaaa2b193436b86b0aa272bb45738af1293e445a90dc15b03be0ee28cdd03f2436466a67cd3bf0d7e33e2a88c15b0771543e32c8a54aa1b0ae414e550b8932352aa84c30d2a114d0e1229342aa130454a505227808200f491354d9808200f479551159e7a2cd4a6c8b209e7b3cf488a8ac89f4b19347d255079766088c03c533f9b2a4cfa60fd113183e43daa82c03d1cb5540e32a86e7211154065768b4515d153f62ff8555139627244e98c85181e31c44b98e7f1b4e352c83790cd0c5a18bc29594fca9ff069c72d54fd834e047453653eb95c2512c5674a919afa272c3608a9091e32c345848b0527d62c3a1e8c3d111e143b641690ed105153ee95087daa9f30afc3d554f79afa34c455554f3894e1eaaa77c2d1078940ce1c88051206553a653990db14dd28061758a00a9cb014491a54d98d9a2b1a2e9cb2115562b042e98a3515ed35865518d6115c149b68b8926ca5971bd496554d7965a2b5c8d48ae8a3e31b6c32691f09a0f0e8c6835193843e464a610cc210fb5473e59b8adb07b22bb25dac2b5176a473aa66c50b0a0a18b2a65cb330c762c92a5fc49f08d952f656d86c915a952d673a882e87e3363c1f84cd38c86334aa50c38706c1524e178822104f552262a187aa843b194c10e8692a9030e7492e50ed9d1243b2a3bcb2515be29c456554738c9a15446e186910ee649aaa32cb370d922c929bdd37b166d518628b882ea8ab195c5b0801c943b0c6c50e487d83a221f2a21cb311646) (ReplayFast.packedGroup 6 0x1f4c66a51f5861a26825d1c56b090e166c8b8869692a31b343ef8ba31a41251e1cb9326832f14e40cb40b3989a303c2ab920f102615fc15981870a1a351442a8065111a24944d380b301ce0ca44a3895112b102ce00680b3237611ea4a3cc0f0afe143485b894716f54556058911a9aff45248aa4bd9871229469c486df0fa22f6473085df1afe3a74528831f242629ec5238a0b154a2bdc57991f50c5e21945d589e11026205c7f287432539484e36f87d117b239842ef8d7f1d3a2944909862f0396107455192d3263e4a8a969c24b1d694a8e186926fa316319a909ce9d1cc2177c8fac96d189a0c3440b83cf069a3a341378c6703da462a528cab516022c3c0e5830d0c5e25bc4a28cc51b4e01ac6a580d5020e124c673834f263a367452845df87123a749c483891afe346404d830d0dbe1f442f48e6117b247d468a916723121b7c2f487d107120c346bf8d1901362f648fa8d1522ce39842f085df0f86201c909836304964c34010823b00ee530a909c30d071239848c5919f849609ba8c5ca5501864c328c4c30d071209bc633824b29da00847a05167aa664bbc2f085e50a7a06028b2c8091f9143ce5738af11af22baa74fcb1116361cbc58a4e619cc21b7c1c48ed49cc3193436f8e610042407a450c5551141398636f864d0fa2398474f83130f9e03346334f2d95c620745784e9f8c9a1b7c3e88e610f8a43cc74f81171e593a7e32686df19961dbc74f8078a1e71b7c32687d11cc20e2432683130dbe1f449e480a6a0630ff41e14f2d86260574a004d3fa29e34fc1e34d179016345a50ec805256228741e34bf186362fc2795d3f300f1094e50a860f1006094a785c73b24dd3b7611380789d2f1d7c70e4a1d863a287273bc5990f9215b480f8f709c8712342d588ad0b3a1f2406a86951b8307fc19e4db7841a1b2c39c9148991320e464441c78be2071a6c5c7bb105d35d65908b291526297c7da8b169a331a9458d85eb161d341e56a8b1119f3155c676c5eb1b11304e649895922720cf41828b9596f60f846a24951a31a191c3a34947a2720c0c3a3864912b11f8e8b892d2896f124c60944398fa627044a88661061a0e543e98439003e008c25b91651fc603ec1a894dd1cee20fa25bc023003e2cdc2f7830d072a1f4c58584b701aa0d44a6e835e896f369c4a08c710fc510e6330843912a22cdc2f784b7061a0e543e9811b0abe288c52f8a5501aa03ec0768b0b27be369c2258941123616ec2de8da7128e2e544a08c71069641bc865852f0356043c44889311e1a4d9c26d4951896e2cbc18683950fa6198421985b119da20d44a88afc980b035452a4bada2ca03ec4128efb091216723f1c30d072a319c137810720de2c2c07d87e292a310745768e7d25b60ffc94347e39a32295225bc7012712439221cc7d30d7a16c466a43239b16160a11dc55109e904fe24f81338902131a088c07918be3a7a023c111263a341c11d85ad008e102421c84b7095e04cc96a8078826710241d18133168653044fe8313064611f428a9460826703b409f8409074604ca23ec7cb0f9a11b221cc047081208ec08883a308720c343f1826306b910e602392931a0e2fcc11080790746014413c8047081208ec076813f29ba31e45d6835a85d303b4191404782220e8c02380d51d8a06fca19823b0b5a16c417486bd0df6004c21c87d913a625cc23e86b7961e2c6c2f5862e88fb1a943174439966a2c3458c8b3916461ce490990f31d6110d631c8d9a86b711f400e849d1e550ba602380d506b6044461f404782220e8c02882e9037e05140768435044a1bd476a8277061a4c6c0234435822201441d182e9037e0514076823b0b5a16c421c84930d6e341c1d182f50df62f0421a8bf30046537221cc23b0b5a16c41d1895085d308ec2d685b1074610e424982e9286625464a882f5178208cc6028b0d167217fc1a54c0599f22c1458386c11afa301465a4cf98aaa33e42aa8d4b129e303c2c094b90bfe1b045924cf98fb2272c4e889c9181e264463885810f3632d4a5c49518d7e3b049e687d9139214666388d4a85d308ec21c84ad095212bc24985b107460144076813f05d214644a882170692012424e801d175a09e417a883b08852eb6131887c92a316c42d683a300a209dc5f9823305ea1afc9e687d912a227444e4899118e232d43cd4519844a3b5434a8dc1009110e667c84391b6e03b428c86f51db9146611d8db7027e03b468385ad0b620e8c0288519175a09e45f981ed069210d441d8d749b6f08ec2d685b1022250cc28c835b187d341e08883a301ee074c7624cf982220e8c67c86f5061a495492e4cf9822201441d181d1028a08ec2d685b10a322eb45f9834910f92eb617a86b78d7e3b049e687d90aaa25444e58c0f0b0217fc84e45198df6004c67c42e9822201441d1814505d231e41a48bf288730e8c08883c1295110d61d18051292601e41d1805105ea153c5e084c708fa011a11dc111074601440a484351a0e035407d81bf08721adc11d8db7175a05c400985189b6f08ec35b81111a0e074402883a3029203ec3748f2d261e00746344bad975a146691a84c91e0e1464a498078975b1bd437d86fd19f108ee0888d0700a20e8c0a480ed0d6e074411d8bad00911ade78586b700a20e8c088814901da03ec06a8d07086a390c0b880131d2e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2aa5cc49f08fe130aa54c6930d22089c247807888e315b42b5808d043e11c2a4cc77b155d524e38c827509c60062a3ec2c704554f7e36e93de9e8f1f347a35401a8022c42a36c6550a2e412c3585461a082285a6cccb37162e2c2c90585f51b3150ee3e0834c85d31f2c32b865905d22d0aa0fc571281f15bc04654018d922c5a9efc64d24b930ee3e58311062630ea9ebc8351889023e5888b1504d22c5a046c08d011d02461cb8f7b25d23caa047c091011e00629d6c5110e314de632a807500ee1d443d5851126f14dee40381610bc94de638c935f0e3a1eec0fc90ce8247062c0914faf8faa091437190ce94732c342fa8b188b17193c2778097012a201c2c584a114721c8c95a87571f5e1f049d081f8a6cb12847b145078a0e35ba9afc655101239aa9adcb110d962afa9a7cb250d962b2a998cb1715b62ac459b81cb0bde37ca978c7fb25ba3e1a95fcb050d922c2a95cc2b705f149fe3e285950b2e122407e8078a3b32be43638abaa2e7272c4aa9252a227155c70d50f7a52251ba7e0c207001600c419a81871f8142c61c293271cca41b2830cd63213e11342c1503b83f21c8a7bac91b13b51c2638485ba806f4a4401b4de98dea3302630c64f0eaa200441486911037147c67a47f187262b123c8c79108611f9618f8af715e608342aa8c6129a91626732858925710ece1d9881b0fca418418783ff0ada03d46f4834f044e1fc47328596903720141ff830f138a206a149c7e50042007c04d85692226475c923927f052641521d9c7e5003e0c3c1ff8805138e03144fb83b292fb0e241a747e5938a0c3c1ff88050fca206e1c4834f29ea36aa3f2c7e520da41841ff881b18be1da407e952724221fc4347859c9037206c3f2906d20c220cc18783ff108616ac4be80790ee203f414c83b292fb41844e285210a3a4afc4be8053135a1fbc26649758b564afa40dc7e520da0ffc03b89748fcb41844e2830f07fe201441083c50fca399415c881a8fcb39140f782b920763dd40ce90b1069e19443f787e510bf217c3484f75a076040403c834f0766147c3f78f74a0c343dc83051138c1e026a87bc3ff100a20ac41685230f460c3c00f90b100f236ac06291e2a16301cc0ce83b2a0c30ffc402882b105a148c3d1830f078a0af473280791c8a06740f783b2a0770244047808d12f537662738718938b1f4c18783ff07420d3c07680f722e6026c4028361022a05cc6d549bb9b4e2c0a4d6c30f07fe078c1a6497d861e0ffc402839f26b64fcc1a7952701ea03f43ad8dab02e6024c14e884292f316ac2ca49758712549a4afc91b23bd243e4b687f992aa477a3d1c3ff100a20ac4168c5f032636aa1a2c8012a5102ae39c8eb080e31b349a040498c0e00e639a8812803b200478b401b86720cd40c382b323b1006600c801d003600e405580490116187c1a289bb0ef601c21a2c019003a006c01c80ab0092022c42840718dc24f8201cc01d0032006c01c80a9083a25e44bd87a30f0626ec3fc834500e225f23fcc08b003a006400d8dd1007202a420e8979062a0d9c3de878313761eec3be93e11b1e38649b28075275a18ac81d4043a99a15fa01cc01b003a006401c89c512f61e8c02190f70d8e1f644e48c711396324c212895f121e374404590612662444c4d68f4501c636f4887855500de42c46a5403992ea25ec3d1804321ee1b1c3ec89c918e2272c212801d003600644af890f00723744045934f25e21e1c9989061135a444c037935912b218e43fc8dd8a6b30c0c1828b5ea5e3007400c801b008643dc6e8808b25e2444c4268a9912f14d3e4ba897b0f46010c87b86c70fb2272463884970b3d25d63be93e1008643dc3c189bb084a007400d801920c2444c2af8a9912ea25e4a0793d89c431d543278e208b8317042818812a2df157c7cd859f08aa136a021c97b0f46010c8b780a928fa274c4b9801d003600644af80391ba2022c18a841f06ce0d743ea8391015626b43c3877d039621e4140943aa2df007400d801929313ede6a78a6d0c5d32264728c2d93a635f25dfc94522ad28162d58c8892f7006400d801d0fa637440458bbf222652a41c98a75109a25e2021c01d00360064021808b0fba1f641b486bd140a02a47db837906de02ac4bd91130d8209dc1128dd8940b1f6435e8369003a006c00c8043011628140558b450d8e4f84616897a940b0da400e801b0032010c6e8808b22de25ec9ac8025140a4bba8b7c01d00323fc488987d525e13ede3ee837906de1f5460f4faf8db6187a3fcc091011a023c3ea80ab22de123437689950f0626ea1a2c01d062a006400d864f101201246e8808b06ba0d9c3fc885101561df49f0874d0e32293427989950d2e01d4377817304520d141e340719f6e157c1d687010032006c00e895f0072012404580710fb23ebc4e589c90bda25546388beb1f263b940d78b5d126221440558639092e256426d80b91f353ebe7db87d91392274c4b98c711396255400c801b003a257c01c8d4f0c5e06a45ae805d1f26157c7d785bc80e3007400d801900e13d4e039829122653c5e41b8f168ff31eec3de87591ea50f261e487f8a68b0e7c52843c98ff61be441f43c387921f1c1e1531b861a4972986c0e10b014b4e186839b04de30fc125918aa54711d48b050a98f821efc07e90a8a3d310243af91e8a427) (ReplayFast.packedGroup 6 0x2ab23d8cd510d8625fc4c3898918e2246c45d8c8b119e0c0c18293ff29d2167c2d18a7900de06ac2de8aa88f5f362455647a59a0e2c1208bc4b3191e064c3e988330fee1fd40ce87a5095a1eba022c11700891e968c18f630c3e3cfc3e4948f049115064198bd6896720cc414882b033e12cc4668078896720cc3d242c190661bac3af84b30a821f0c414882b033e0b0403c87a58a361e9a2a0c75f0dd620cc34886250f7615043fa4625903620a22a0c6eb0ebe20cca9544b38ebe1bac41987b10966340c67a87bb0f4a1fd2259c75f0dd620cc3d887bd0f861fd4414882b22a2067c03c84b3058a398a29cc6ed1985065eab28197157e2adc1ba836f1f1e29bc51d83ad062a157c29c8d6b159617bc2a0896d116a18ba2a0cc4d12aa205c2de83cf029e0f0a29ccf8f06d22adc1ba8a9f062a065c55f85390a821f549e48e6f25ea0d7c00c810704963e4c4f888e50946274c6bb8f3e8a830da455b8375153e0c5429c8ac30c4a150414c93908a83065c5b08ab706ea2a7c1b4854113e1189614b93908a832b0c127835d022a189c00c854d093a1e0c2a084ed158914e600f81130a71065e55b8375153e0da40d08ab9062a065c00f811319a214e61ae836105a254da0cbcf8f03422ae41b48315101616d45b086250a7237841e2816702da2a445b18ac51cba4f247b782f3051a00644f8922528aa02240cb87aa9cbb1e0c5614a91862a29bc6478e5d1b5a1dbc5658ac5158218ec7b78a9115853dbe3ea93c906be092c14e45398c4a3e3c55b81a115720dd44058b610fae0f3c1fb92b707f22b2c7b7856921f614e440a89e113ca32144b987d90c661af42a184370a2e1dbc2ee87fd254218ac3ea915b0a7e3d8a21bc7ab086e1e9a29cc7250a7213a428984e5158a02343978ac113da194c00986908a731c942b4880b0bba17943fe862b0a720efc292871d091e4e86562872f158143ee55b83751f1e068455c83f915960dbc5378a3b116b06a4211890d112e22d404281cd0a6639fc66290c49edf29bc51d8abd21f617fc40b89e113b64e844f246259f1e2adc0d08ab906ea2d845378a3b0bd23dbc5658625079e4adc40b860d13c2276c4f28abd21f64e864a28cc517d625cc85b906f29fe18ba312cf8f156e068455c831510163f745b08f6f159628ec6f083c50b9e28cc312851f0c1a2af48df86bd0d324a848ad944e8c4b3e3c0d08ab910160c541e28a331bc2059c7ee8b611ede2b2c2f483690c4a01e49d082f3051a2b1421f89f1037e18bc4b68c4d1b661e0c5608ac30c9a45b624386969fbb148c8b894ec9edf20dc7b74b61956e0dd454f8f8f06d245b40d08ab916c22b2c1fc8c8302ce05bcab38fdcaad31dec562556796de2d8e74793d513e12d861b48f8f156e0dd454f916d03422ae418a8ac70efa2b0c3ea93c91cde4bd41af80190226092c8ad89f1244a2d845b185ff08fe2af25b1d11716c62b028b6d16d062a55960d08ab8a2db2afc55b8ac72aca25bcab38acb03422ae41fc8abf19060be40df916d0c5e034406285e90bd63f8455e556793c225bc2f7862f102e38140df83cf05f22ae2ab2ccc5190a3e4c5a28107158655363ea836085f30c5421f82f900e60adc1e183c50f76202c73792f5022605ca17cc31505f24bf4166835f0f760f12a9bc7d5049d2e5601889a9172a0cf2356c6550d5952b640094ac9dc70c44aa64b73905a2dcc4154e99882254da1a2c83508123a641a28ef10eba3b8aab1c64f26354e562379394a1a703dc8694cb9900232e242fc113048e217c04652f38de242543de87c12aaa552420892f28aa31c642a88a4caac3194c11449858c9a2612aafc31106260232aaec0f72ab70e1c1a755598902127c2d984c8aaaf03c404655558ed6547aaa9d2710c5539262b98e48aaa33b741a6554f893e3ffaaa6c7c706261c6422f808ca5e70e849794ee3833a0e6c7718c311e75552e5d4851f1c4155263788110aa8f247447e431d863a0232996c391265946768ce8430aa8b16ac5a3501f93520ce4018833d060a0f848bd4c1386d6083436186391922324c6a8867913520ce428684750f6e304a66cc01f203d048e69889cb1926303c07183750d921cf4aa2801719b21edc091554581c60dd401886732a620cf40c5917aaa871f4437483932a8320fc3fb4fe78fa23f9a239cd6308e62e02a9fc7c50f921c6a279c71b0e46145c27952fb8a3e1662901c809240547ce16e86cb04b1461e1d38c1a96d70e2468a8e31254e46248c3490f96d64bba30dc09b0c3647cc412883325f60ecc40285e9114210cca9d953f15e62c0c4878aa6aa7f54fc5dd948caa7f362455883931e3654f63be8aacaa7722845508ad3159e243e0e5862f062a243aa9cc515209524d65c8862d02b214a449a4d079556341c57b4e918fa63a42027cc91181e013aa9bce89105554a65698af51b122aa297dc09b0c360fe467788350a464bea40fd2b7106a207aa93c61102e153b61e38e5d032601e2079c0f3011935ae1fc8d6aa3af37f48eb808ca4873b1c69f4fc587123b5411291370fa60c3492141379f8a378a061ced5061a339c1b0813701864fb46d78247090e1a52a6ec64d19021a4c29091ae83ab06540ea4c358ade30d2a28c80905325142a6ac5ef21ff43fc75854c39d26412c38e50238c86408aa60c56d0ad602343e492cb891a)) (q (ReplayFast.packedGroup 6 0x1f4c8fb93b910160c54a298cf51e5e4e1a138c569074e43dc13880fb080a253242dc345259d10e653e8b2110b610e456d485ba06e10cc18f85b109660e9c3e98c1b0b6a046c9dc831518ea33d408393871012216c7a18e7d0119216e585906f12ae253a259c5b1251212ca411d17d067912ce4118adb0966203c53e8b21072a1f4c5638afd206e2ca442d8b1708c605c242dc20d06d60f8c3618a9314be288c2f78d250ed627844ed87b706060c144c188eb2296428448d885b067a1d0c4e2c5bd0b7605ec2278b74904729f459083950fa616c481b8cd5104610e458b4823a46605c2259cb37206e271456d882302e22c5c5858afd16521e1c6e585eb0b6240dc594811b1526297c51187d3072a331c53e87fb158e2c8435e820d0c7252ec23b847509661524a1b896d22c2304a4e2cafd138a520a411c31f0b6240dc3e983951fc6331ca53831519ea4e1c18a88050fa63d0c0468cd10532208c1e24cf582260d82668cf2f1c06023264fc80518d610045c38e65105131ae41686191de131761ca8e9c987732a424688211fde317a5c4d053107d2d360838f929693104479d4a1581061e224abcb0b162e2cdc2f78a9314be288c60780b308791dae63583348d6b455c58546af8ad24a442ca859726a2122435a45db81f64662231c5ab1ca50ea60e48632862747dc06742c3891246da149c0cf0b562852124c7cb1ca21a1211fc80b2a2d051e1d4904882031f2c74640cf819e05c418c93ca819f033c0b886850dce1f4424f8b4c819f05c434286e70fa2023411f86b281970a4c0658b3d02020b0c20780cf04420e7c9c6835506264c5a067c29302e21b9408080530526032c59e80cf0586103c124811702e21f44401830d0f9e1a149539189223a53d4357933f0bcd033e0658613167a0a4c0b887d110061b64326876b0d2208740a387cf08c6033c11dc45d0d61033e0a3823b011a033c2f344639e9a4a5400c86b108ba4cd2161c2c3022e0a4c04d9487176e118c161829302e210741c98e8d186640ba161c0cb0c262cf45c4883518460b0c1c784408a2f1b64aaa42498f9a15bc2b88e4504360232065c0cb02030a4c81b817081970a4c0b8810112ae09243e88021187615c400f838918ce462c0659166849309240808571052605c440185170bca1ff42ee80cf0196176a50ac39320e5176e3e886e50c56350c97845178bb60a4c04d81010042045c0b888030a2e13d429d94850dce25d6122861e8a2f145ca5a495782020a4c0b887d11006255a124c101052605c43e888030492255e3268ba48493200c414882d059204042b88e850bb6045c14981710fa2026c876912b0ee250d43fe85210a3a09222edc1010ae20a4c0b88803171220d44168e8518462ea4290851d0ffa3174124cd670c55064641a8bc28203092414981710d0a04040c886d919b1064636c86850fa2200c0a387fd252e1772080c117052605c434282490136200c08085db1d1220bc0c885e50ade02344ab94848bb70a4c04d8117020205c434282490bb65212342c6570cb202322edc29302e21b9c04d93c50fa2200c3e78957028d04061248117052605c43e8809b100625d408093c50bb62854342497580ea3a2454a4685811a15bca0545db90060a4c5b5817084930a4c0b887d10136200c342882f1712176c124807509ca39d4080808d187625d450ac39f169125d614981710fa2176c12488030d0a20bc04d8b8916d639d22edc2930bb51a1608b829302e21f44401851704921b9c36c87711d120b2441687ef193e118e08b829301365212124d41d049208ea209c19b058a0d242094293852625d4a90905085270a4c23185ab0d09118e08b88030ad2118c17290e488c7200c30785690b5e165450a80ef011a118ca2946858c1e15a44018684998722d4732876b22b12f6e1b58b6907c636dc4f04bd78d4a3f525b1cf750b792d865b08aa5280e2a825b0cb6106e20db455d4b61959e0ddc55b4a91956a34cc58749f195e634cc5524957847e3fca451c8a3161123368ab855721f922d640292ac91472abc58a915715b121ae5568b131ff62b5a419cae515c62a8c8ab8acc9037135495541178dee045a3ffc30111c51f961b0835f1e82007c12747b1803204547d344b386d624ec49f8b8110d60b5c02682611192303c64990b724d10b3e5898557160d0b0603b80730c3a4c1208bc11710661eec3fa85ab1066045c3dd87f7072a20cc08b87bb0fee0e2408b87bb10661fdc400880510060b048fe8369071e511c2a087e4822f0b0441984b30e9e323c08b9131258220b41e7840d0ffe1f4c3fb87f506d20b3c2d894470a821ec40d08acd27462b8c70b8a771486281c55187b901c60424085833d11ce23bc63888bb17d630746a5830320c22d723f2c7b103422b345718ae519f22a8a3d8cacf15762b8418087e48a831e9431d8a7515d50b3e41987d317b504f657a841d15c9034e069808c822f20cc8fe854109661d9c59e8e651142045c647819d032620cc3e88fe7241a2f641c782f7059e0b348b4861f17961f243e586570492124c069813d020e167c4ab88a30342534a3d2d0af15a9045e41987d30fee0e4c08b85418fa612cc3a782c11bbe150441987f706d21d9c7328b3d22e217a43928bc317f21e94a9d8f208f4b1e94450881b0f622aec54f91911579206e5838af92322) (q (ReplayFast.packedGroup 6 0x23cc2c58aa100a20da412887d5048a0dfc84484252629162e31482510c9e371c567858b0faa0914844947b183d19c63aa802513461d643ab864f0ce24ebc8268cb08ce31d543a687d7107600944d18ef30e4a4b9c4f08c8511fe527c5718d3d16b61f647f88ae114ba1af43388ab891ff00943aa81a10eae1d64826864f196119c60e9864f0faa0914995932d014d00963aa874d13461d647798725004a19c45e78a5f15262cdc5768adb239e2c2c9598775060227844f29177128a33144b990b70842353c47f4bcf8e4a2f3c3be8aad15ae0dd4a6b4bcf8e4a046c3be8ae9160e2cb452b8a8b28622b5c6c889e1128a331485b8781179d23fe72d906e8ce34a4447f905b20c642ac3ba89e1190a19c45a28d31155923fe59b8aed15b61dd44f08c851a6219c455840258e9a268c40387590c9e365c59a81710ad233a43e988ff174a00926cbcd97134609b26cbc7592522365c3be8b2a9b2f15a44564343868602326bac3691aea4c6c5634d7586f20df457e91f5156121fe507887f18dd05960b2808c9a0f3b54679d557069d33a62b4880709e2121c01b4cc98c5202325a1c55519d21f7247fc7d311fd268e4d18ef30eae0c540b388071cfa2d0ca0d819f07752d0e0b38807062a480c00c8efd033e0f3438a937b248e503a4d1cef302ce361c4038ef302ce30d43aa9423011924ce2aa8bea90bf155471287dc863b0c6c18e43c1905e1a641e78dc085d3217c56d83c105fe10241a681ff1686035459a87b512662c2c17489cb181e304c2f58b17100620bc39289a31b362c8410f826718be03c4012856f1c6243924d1cb3513461af459a821f044a317c56380f701e21b1c02980252ab22ca2174cb3505fe217c56d8409069a1f643ee86bd1992089c1128ac706fa1b1c5588b292aba0ba40884cc9966a268e59086bf0d9a4c7c563493390be2b6c17f8409069a2d0c59a939901ea2ac449987d90fba1af41be8ac7042e089401286bf093e092471c493390be2b6c20482ff07822d0c07e94ad12661af487282491346317ca5449a385fe3322499cb3510be2b6c20482ff168603f41e0834d03fe1ed44998b17100620bc3928c5f1b362c82499c9cb12aa2cd442f8adb08120bfc1e08b4301fa52b4597834d03fe1edc3da90e51266170c3828d9b1642317c6544933829e0edc4e38aec87830bfc42f8adb08120d340ff8b43101e2cd43db87b514be288c2f4893315da0c2418383c10c2e3994307939927e603d49d982a1044e2c5c5588ac7004a2c841be844b0d9a1f744258d9b0e22268c28691730e910f0658582ff10be2b6c5a185e901aa2cd43db8c13184e2504607891b12da272c3ec885f15b60bfc5a18409069a24cc576819d0bd22cd421287b70842353c6648227044a2cf403c8ac7162e13ec1be888f0781332659a8b210d7e1b347468ac6926703544994cc79cca0ae44214c138f6e1602499c8050bd21edc17f8d6b16da0ae40a78b3d1cca2c5c7d08b0a90bf2cd43db82ff1526297c180830515da0fe46418d6b029e217c2f48933056e0a2421f81bf03623acc00c811b0a4e18bc4b78cc51826168a499c5e90f6e2cf47328b171616446c4ae8945190a472a42fc2ff06022bb4641814f1ad620141fc830506062cd43db87b514be288c417872510be1c043aa875b16de4f6474782971642057c0b18b17011a29c400c844b158e149c425803312661afc679895d0a03170c28084da90bf0af417f8b2f1ede21763c18b288aef1ecc40985770ce91a16366885c87832a4c52f8a6d2889091e14090ee822716b45858113139231c4837810713a625cc4e58d0727560e34123804715b6352c013824516521e0c59783c115da0fe46418ec71d8a06fc0e9862f0bd252b21e0c6a31f3d091e1c683a70b5a2c2c08989c918e241bc0838d070782091c59a86850faa331a342cb0b0d0a130459487831aea2cbc401835d16de2822342cb2916160c5c3c18d75165e2dbc1ae8df903da3324a5344c18f7a3fd2123c3c1071a044c4e98973139231c44e58c0f1a0e16b45858c5f0982091c3de87c30f96194c42f8360898316b458583a70db6004c2608b171ae217ac0838da70c5e03548d143c19a0e0f04295c0f725250f0608989d312e6272463889cb181e341c2d68b0b02362a4c52f8adb07822c5c6b885eb286e3b9485b862f0a5653fa1e0d4a702ce320a123cc5f02221a4403b846f130217a42f593a9162d044e68383a7166a1f643ee86bd06d2044c023830d08122b1caae834d0d9a1b1c5908b290c9a089c0884113874e2cd468387dd06d21f6435e8adb1fe22b1c1e087bd0faa2ca435f948b022210340e981131d8a0674133938482270e9c089824687830e9c59a8ff1158e014468387dd06d21f6435e83c1022a044c1238245261e1a141b293e0848f1af459486bf0f06091c5978d690eaa0864348848101190f0635e83a718ea0f046a18b290d7e1e0c597864f100235a43aa8d7782f21c6a6a1c24506b9341e2d692b3166e4eac58583a7166a109408d8a9314be20eca7e87d90fba0da468389db12d6205c31783cf037e110a683cc7117d6352c83781af0d42329267ac2b31f65334607d9292998f31d461f94a69837060c6cb4c13835e396a5bac30f1bb5255e732875d051e54fa259c0fb285510e64049452874f40dc25983a708722c5c0b8856904e2) (ReplayFast.packedGroup 6 0x2e4e1ef8b92a00724f47fa8c5d15c53fee0f682289feb17a42ba85eb293e2b947f9c93d206e2dae49e80cb0dca0c6457088030aea1f445518ecf16d62b343dc81071fe6273ca0f4ff38caa3fbe1b2849f1e7d3b3e2b693ca927b418c49e8aed14fa3fbc0b88ae515c6045c57885f5127a155c5518f8b15c236247678acc9fdf47dc49e8a7d0b563f5424686f100a6484c26684c90a6e0bf43ce846919810bf624694c705fa330434c80772ac13f5694093d09bcb4c6ca198ed518d7194404649c586da2d9c9458b828fc731ac3f190c6927b4edc49e87d3140a24f42d587d3276e045c7ea93b715d224f408b8ae10fa62bc457386c300be37944e28ae49bcb4edc574893d022e2bc42b48de529c2484a6f2cae115ce017c3618251140e29dc5218acd27ea51fc6b2836b0e863f9c47590a11bca0cf27f3c9e11dde1e1c91f4fd595720f261c983c8938b27147d3c38908c527161288af10bde2b845738a7714862b349fa947f284a35941b5876b13c2276c3a187b7060a0c0c47590a11236271419e493d95c605c457285571f4e2a8c2f58fd515c23624566893d28213f563e98ae9071e1df45768839232d3e9e5748fa7072a1f4c61e94109f8b16c48c34fa7a3de4ed27d0c5af0ff53dd608b94109ca3081c72891389edf4fdc9464f41848a1f542b683669e77557c1a94ecf8aea2f640b88ae5127b155c08b8af10bde1e2c5038a7717b22ba449e8941181e251448d896d13c239fc2dd862d102e204c28185290566372249ec11715e2155c2f7857f0dee1e2c49e8f3b13b6279448d89730b7618b4a66844f0a5211ec76785489e772b9c57885570bde15fc237920b063e281c53b8a43102e204c15981870e4a1434032929d0d22249421287bd0ca6194423d9095015a003c8019021138924f608b8af10aae17bc2bf920b0aea1e2c5038a771b7e3e5423a8ae1127a36cc92c916b1a8a22944978b5112aa25b43c391ac96a3155c2de85bb22aa056404184da927b2b8c2fa85570f1627844ed89e5128a246c4b9920b0afe11dc2de85bb016205ec5a8862d02b214a42a4893d11553cc6954821f02e93cbe393863b1a8d3b4630480e181c2309a763c24b008933ae3ee89cb189a181c675885e809301249c04e85a3ca2e0a73ac73d07be083c8a28b709cc70dbc5b4cb4b189e2da272ec1cb193507360d481cc8167303c059920a9cb70c1406e83389ca31ecc3db904288e73c3433b8675040e11ca722c47f0b2938e632b865927d9389677994a89c3f1f143e18481297d385e06a920a9bf3089c24589a082bb01140ae80d29bb70e2ca994dc18496365e0ba87ce938b00ac4e2437f901e0dfa42dc11710b510f62ba843c9733203c5cc4d7581ea4cf2696c02b2a5900de2b4803684a715a41294d1582d24c4a674c30d2ab9207e40f85e2999315a487b4c33861e40c260fc5691a292f3e18a9202974b5014a0f456d986603d218cced1019505d62b5831881eb0c5c0ba408d81ea02320b1c163011905760ae808c82d305a404640eb81d60232077c0ef011903b6076808c82df05bc04640c7818e0232068c0d101190326064808c863315b404640c5818a02320bac31901190336066808c815b02b40464021804205d20b9c02102e5007e00f81728233007c08c4b899db6272a5a8c5eb172123fe3aa874d20b909b60288b5083cb051c3aa874d0e4a03c413681e511fd268e1d3857091ff20fc74841e5874a1f4c47f88f303ca54f247fcd1920ba204c6968ec090d70c7471b426d81e21bcca60954481e309b4078413795a629d457240f18eaa1d3482e80f10e9a42b407881470e9a1c9453e88ff10d61df45588b1701c604da435c2cf1626378c4f0894510d523fe3a68ec091e70e9c55847eb90d62c1a338cb0103962ad22b8d33115f909b653e86f10b5612340298f712a8903c618687d30eaa1d6477987570e9a0e2486191af04da4ba44d0834f01e23f12136c3892a81051e3ac8ef3134600940a3857102e2549c2b48a4501fa09b434785970f821fac1a84571828e0094403864f0fa21b6470f857107363b546644571804a051c36c87550e9a15be41f8c38828f009440381471c621f542b8856f011a0d0e1259356828f1d543a6905d00260094327830d0eaa1d344d187591de61d5c39281470686272c626881510260f3c2f4867106fe42a4136437f86fe527a338c74d1de6268c012864f028e1c943aa87570eb2004c18683431396313440a83cf10760e0c314c19508850dfe7aa936886871f743ec83691aea1b3c92e86c5158509b6403864f0ad233a47988342828f09b42468a44804b193c01281470ad21d644d18ce906cb201c3ea8ba512ce02320a3c75513460dfc0a3836516722bbc56e8b0d156617fc62343658eaa268c1b293af0c9e1c943aa89a3028e009436c8365100e19c4a4f8ae3159a2a8c40980e313c2251469985870aa618a2338c365034118a69c590168b1717fc69943658e9a1d54012864f0eb2268c36c87d106ca540c4bd86290fa20914a3d9542828f0dfc01287550e9a268c0a393bd171241e21b2c80709de40ec1b2414786fe00943aa874d0eae1d6482682510d36193c0a3862900a21f541c880992112029ca3d931486ff00943aa874d13461d643ab87250c9e19c456d8adf159a28fc5688a73034236445ad904d13c23214210878110f2)))) (q (q (ReplayFast.packedGroup 6 0x274c4b98b89963e1cd439b8a87142e3ce43c58e7f00ca351449f8b890a5a15225c4ca8714a62c7c31981c123d90bb600c82ed0f512d363448b1f0e8a4682344c7370e5e4422044d3bf06d21a2461d8cf3061a02243ea8e6f187e4f241af80190496471c32b9364811302246b0944325421f644e589c9181e31c45a68d5f10fe53642aa893324c236c48438d9522512d360448d6128864a843ec89c918e20da43448c3b19e62e2418684b322c60f3c2028dc524ee15a41b18b4d1d3d2e2618687bf1712458c1e78dc58fb2272c626924f102d2e266ef8d5f0aaa1f645c489cb102236c66268f649b2b1cbc3a28a8f1d0a2c9a5c4cb890fb1358661d868923de4efa679c0890d1230ec9df93a119e630126afcb090e5e2c12044cc3b0d124efc565808915be33ce1b991ef288502265998c3b0d120da49df872523de510c94f830d0fb227246388783165a1f541b0835f020e092c7c9806b0b4e471c58d80fb09263cfc0448dc498771a241b493bf19e62b2c61d8b0099e71a241b493bf274233cc61d8af699e74e843448369277e1cbc57d8c3b86f2192ca2146898d124e845b5837720ea1a245b593a106fa510c6df93be980b3f1c56a468995962ad41be944306e22b7c9df8377160220e43444b6b955e1cbc5554a438dc215343d3493d927a06dc00f493da94606dc0b948338c5a18bc2848d5e9037200462946698dba004a2efcc4d1349145e3ec8c4f13490c66103867884a719b48dc403784a60c6457880370a2e0a4c6fb881313ca25cc4f0893d206e2a8c7658ae2863324f481b8aa304a62b8c01b85df15ca032c18c8b6b100e2b845d286ad061a206a2efc5df04a62b8c49e90371546155c2da851715ce19a41498aed006e281c53b8a4306d20e241c78393159a4fd44198ae11572038c4a586cb185e407c72b45df84a62b8c2ab893d206e2a8c37287d1245e2b8428b893d04a62b8c01b81cb1b1218bc566896f061a0e248cf8945279630142c0451784a62b8c01b893d0c9a29f455185df187620d428b881b15c130ee53e8aa3127a1b945e18c3b15c12f5e0718bd699432f7c4b645df95e229f4551893d0c9a1b941298ae3006e29dc52193a317be253c4b6862f00de353c2ef4c5d8dca1f446f68dce9877094c57180371872206e8c88acc8f3b051c9ea83648cd324f43348ae70f6618dc1298ae3006e1a6c53b8a4314fa2a8c40d85170f3a2b3228bc6d90a2e0c341c495491daa1044aa78cf29037094c571866915ce29f45518293127a1b643d9863714ee290c578881b159a30e441f842517be253c5f4806f1215206e1298ae30cd22b9c53e8aa30f6600dc49e869b14ee290c3cec79d1a6519a649e86691d9e2ae2334c63d0c7e1ecc1298ae3006e24f434d8a0714ee290c3ce85810cd225bc4b58cc517d641bc86c92448cd3094c57180370f6624f431b863b15d609445218a770d361e742c0881b0cd211bc31e87d10c5a150c8a18493093e352c79680f5129e20043e7916115ca2e947f9479d8f6625046078c7117d625b43ce481b8f6615fc4a08c0f18e225b46a7879da0de06bc3178ca50bbf072c48543579302303c4b6862c85270a4c5518357127a1b7c3e8924886af16c45518293927a1b7c149868315c10a4e08b8af104a62b8c01b893d084a2f64a718acc84a716ac8fb8c5d127a0a4c029825319421234654879d22bd0a4e62e91f700a624f412985df1e11094e8fb8c5d0bbe24f41ab8ae50ad20a4c4f38fef01960d942d584f104a50a4e1ab8ae50ad2177c9fa8c5d00a62ae45738aa3159a40c4570836d127a30bc6ca8af1187651fc576833d0dbe03542d58e7708de11fc14983658caa0d921abc5df27ea31740298ab9159a2b9c551903115c20db46d8823306ae233c61788611b2a47cc5788fef28fe25244ed83350f6e246c62e8aa30bbe2b348188ae106da00dc49e869b140e29dc5218d6105ae107c2dd881b1a390d5e49e824b02ea177c55c8acd15ce1f444c489e71fde045c57690eb15d6195440087cf06ae3a726d8c5df159a24f46d8898913ce3fbc08b8aed21d62bac32a893d0fa246027f7d03115c2177c56680371a4a2bc26d8c5df159a3174551903115c20db401b893d0fa230bc6ca8af1187651fc576833d066a451436f90cf01aa1edc575872f103227846d885ab08de39da6cacc5d20622b8408b8d9515d93c2636c85ab091a132426684a105f9317662e893c98772f6c5784979a07616bc61d45dfa58e24f22a0c24b06bd08ee7a4808c806f3fd4571900315da045c57885ef15ca15a42f48979127a400c57686df1fea2b8c3418ae1047617a42ef811715e217bc57280370f8e4f2c3e885691fde11bc456829395d62bc4a3f8ae70a8243cc9fa872f1e1108ee8018aed022e2bc42f78ae51fea2b8c2b4893d0bbe2b342f486370c9a1954573829315d61cbc9fa8b6713c216ac4c1859508de19ea01bc5690dbe1f443e780f5047601cc01b845f12f108ee2b493c508be47842ca85af1ab900de11d8036a07716ac6e75003a0062b847fa8ae320633da449e50039fea2b8c8018d9523ee2ae26cacaa3039610943c585ab127a1f4437287f5107e3a7412883892062150c6ca863304a625bc3bd8ae5198a2bac2af86551d6e167a818c93d1d3a0e242d587d10dca1fd441f94b9290a1954400933b205f05d480bc24b0d65) (ReplayFast.packedGroup 6 0x420c1cd87fb0ef6064459985ab202a349c2aa8b9312de25b44a28c4d1db652ac6c8863727292e4e316862f0f1e2eac4f08d908fe3064489a8425107e1fc461c90a48fe31dec3f88ac50322109441f8b3317b63c648338fd520291fc60c88425107e1dec87287d1226a09443f887f6832337cc8fb91350ef6032c0c890831be64394716949929a237b45478a1f14b61e0434d8ac500a60b741bb85ab2426429478490670d962fbc489896f146a18cc0e38b9297df08342af88cb198a44fc12c8c1b17dd38b687287d1226a37cc70bc3951f4137ce87290371be5383e2498ee49be7032c6f690150aae0644841877b293217ac6c490a5076640220c8d135032137b658b877b16290c8e6488c0f064619e22edcaf50bde2c020a6c3a10b5e05342ed4ddd900e1f4c18a8ddd0ad2201c3e9843912ce475c0b78e4f0bc9373e23a86789b931f342ca4d058dd234126e2c4090885345e20f91ec896b026c2b4880b28a62bf41d387cb1a2e371425a4d1791e6072c68b85e91be5345e18f83a71dce026c2b4904e896b1f2c04d8569101612d468b8f9d0bca166c0c0862b27ca370a25ac80b09693716405831f101e36c67738d3e98db00dc1c98a7497472e8c1138c6d0b320d3c243955e97470d445d1835485b703a400582da85fb123437885ab099a132429b82fc9ac3202c04d87d10ad21f3a6afcffd1e221eaa4bec30d12f92e8e3e58ba32abd3406732840f1a0131ae3298c6a9a0318647328c5f044e34041a987cb22da557a680ce65044e186462f85930d2e4b646354b718e7a2dc2034c0770ed201a261dc80b0799301668c881697af19643e746958d2a1a643e186530ca21dbc1fb8163078d2ebe58b88f322ae2b6a5b5c5fb10e1271639c8f548df32ebc064ca551e8e032498591c48b1b2aa40718b02887729d456742d58caa0c5421c880904ea05d431182990ef200649b089ce85271f4c502416b901e3ce429f944302d634245b5416b8df241d4407853f28863ce45eb8d5f039610ec2d586f71a020a4c8fb921327420224602816b0a861e0c3198a5b151e2c7c4b7896d12ee08344758c4d10c21e1c4a4841f138905ae407853f28863ce45eb8d5f0df241d48fb86f70b56484c0d08037180a0f8c08d80532742072c0368725099648d4249858d0f563a7c16a8569101628d40b58ead122d2f5e37c9075101e14fca21806d0aea05c474f85570bea377c5eb81cb180a18bc4b683891db5306e2af806e816717d405947ad88620b543d64b89873a176a5a6c3e70c0a021a532c38722c51be6407853f288636fc79c45a181de052229fc43b00da34041498f390f1614fc3ec89d3190a25cc73f87871f862d3489481a90e8a3724319453f887614ee3609126834f17bc4e589c913a631346388973102e0acc4aa855f0b46306c31790b912b216f40d380b91a8a0ed499945198bf63bb221dc06d1ac10ec62f4808685db0f3c8ee42e590da3e4a149c7430e6a2c7a0b5c53f0a7617720a1c6e312e902ee3ea824d1fbe0ec2036c7d51e721c9437082ed00da290c9b2854d0f5602ec407883d0876130205dcf3900da15342508725148636c43708bd9107240dc602907516d6014c78c84cb0b56357a036c06d1e72127c3ea86e11e7d01b679c86e100da02ec9b18018817702ec5b5880f028630140b582932886203c6d88089274234c44e58c9318761cbc5328aea85273ce437c829282d73ce43708d9d0faa34543e186b082873ce43708d9d01ea0bb44078db101122f64a21814307061f744e58c0f02d605a468a880b1d3e1f14069808d1c2e357a0b5c9cb189a51644089075101e1074879414381ea0bb4aa640bb9e721b846ce80f51b6202ec076838714a902ee79c82ed01761b846ce80f5101e1f54602836106ce0e341ca824d2886006483a880f1a22272c69e8c4d0bde2e6474f80ef02ea05ac06940bb81ea1f541b086e11b3a03d43ea8367049a00640b48d150f8a034c0a1814101de31a2036c0f5092601b4176880f1b6202249d087d5206e046c40794430fba272c4e48c85192631c45a18e7f0b4e167c01e80bb085206bc087856106c222441c388891ac630140748dbc80db124c4078db101124e845b582e528861f744e489d3190a31c4645897327fe2d0c73f85a70b3e2e247e1803d01761ecc2b087450e861b340368065108e1c42172c7d51e72203c5ec8c050df200dc28c8a0520ea163474f856910160b940b795531c5916362af85ef1c1e167a28ccd5f0aaa162c28c894085db203c6d880891e721b842c684930942127c17690751b9e02946e2944317b23014083880f03021be401b8ded1d3e157c2f78e0f0b4137b604d880b0ad238b26e7c7d5022a4b8c8e342ed8b1a127c2508493101e36c40448f390dc21c9417694431b8b041c74142ed81ea1f5441c838f05da3b1c1af458d9e721b843ea8d9d0b1a3cfc022458d9e721b846ce8db10faa1c944078f630c3e3cfc31b87c30f9638e41268359238e528ca87801900a63afc602854d098e132c3d58dc520ea0bdc03b92511d3a1634a218f9d1a7a17bc74f4dc58d064eeca214db1901e1c9479c8db10ada09143ea889b0cb2195c02283669b6336541c58393048a4a64370801905d620f43d44d958ada3a326b0cb1d0e5e2c9a37cca751e721be4392841d20ea20e490c4cf3834200da61dc7dd190a)) (q (ReplayFast.packedGroup 6 0xc0435580d5066e0dd4535836f14f6016402a807d00ae01ec33491090676081c0ff8369225e29bc3eb8f9d14fe28bc4f988f9189a1dd440b8d790e4a14fc39c866b1526256417a8dcd150616e42b388d5050937369ea8ec701de08f413946ab989a0f643558bfd15052e7639c8e988d573e7453f8c4d07b2205c2f48fa11b9919a63eb8f9d14fe324c62683d906020eb45ce8a830ad21dd440b87250bd229d433486ab16a53e861ba943f14d51aae06a833b03fe1aac34c87c30c9e51325cec55f189a1dd418089590c6e3e7453f87251f423e7453f848d17393e861b98de914dd3e7662692069eb319ac888445188a242427aac5fb010d3cfe1e780869e7311fc6ae85989e5b0e440524ee384ea0062763c6e3002515162a2862c9d5b0c349d24e998fb22ffe5ff87969c171b6c0094dc59e6234047054d999062449468fc0fd18bd31ce798848d1a02166c63580fd18be31cc4184c7f89363f2c23c47e390021f8a297c52f0b7531b631f8307117531761228272821b2024086882897df21c4425844f0b752f36a0f819f03364dec27880d294b31f549e494b306c1228e077859890b7197438d4859858a066c03c471f81ea2f32224c803283e05bc2f294af078d0b3e1a282cf0dca15ba167c34503ca05c442d8ec10ef641743be82cf0e3e2b0c5898a1b1516295c58e873910b2112242dd48d083a00dc1878ec102e22c5c2ab8b29164218e459b87d30712343c451478d8e86347c9b344498efa1ce438f8812868b0e6c0f284490d7a1b940b883451d8234643c6870120ba216c52f8a2315262b1c59088f3162e2ca41f685570c72256c76d896d1a72071c981485ba0ca05c43be8739059e2b0c5898a1b1516295c4098859a1fe276c48d879d8b7a1ce440989e1128a1e040d68b5d12621e7427f847509b51e7642c858501623c323c6d13508910d161cd8409106a0d1442d8fc518da1e343e38e9916e51e362048dc5069a0754049930688931f4c0f2839b0ff616c4186826f0892319a0f2c06d004a079420dc64f0de20e6c76a841b01e21a4c34882270916120477192e91b3201e220dc6f1061a0e6ca6e8227228e106c5f784ad1ffd106e378839b1daa122c24092e91d5a01e20f2c0250de207943e89053071e33cc4048c750f1a02943ab8f5683cb1bc4078878d101233ca012c06d14b23b1c37881e502e200943ce8e23283e36742548c5c83cb29640f2903d006d0796763864f0fa629f452c86f108720c5440485730f1a404439281e51de611bc2408163015a2f3c05381a3078e0f3c7ff849311422d8463f841b15be2b4c2fa85708837228420d4c7f961e20544f08cc50b3d106e63f881513c2331420d8a6b156216a43c0950498ff2ad463f8d528f1b193c3c64a599d8e2962776c48b09993b1e3788ec71dda20140368f118c9e35a43aa8f0994661c6a3f4c98108de18b43f48d4a9ddb33cc763c3b30de23b1c3de864d27ae5042763c6f12aaa55242088d8125e6087c763954f0fa60c341c4913724cd3b1e3789555043e55242088eadaaae25f2526c64f100235a43aa87190d22293404b8d769d07193c3788ced0eaa3302727c809062a36c473b4e2d89261322411c20d06d60f8c6928d650ed627843a28305060623ac41190a0858703ec8b182c30b311126224918a974703ec5d14d99aaae515a6b8c0d512f904be0e58377025d359e40484391c0605d237cc389061a467c37c4ceda5023f54676830b107d33b67ea86d1107e0e6c1d2805305f93386085810916bd31b641a839b081211025f7c38f0fa2450c6b3849f01ea4f241af83611d8e006225ac7d1096a4d5a2b8cd4b296e253a25ac5ab267212340ba81ed19010c4e046834e81771f2c32c8657011a543a036c4b500da0c4c59b88f3019637b489a90e50fa22fb4841841d15da20140e5862f12de25b46628955062a35c42af8ee5020e16f424989cf029e02ec75f44b580da23cc1898b37019637b489a90e50fa22fb484184b5214a107457681cb165e1e145498a2314be17c42f68d17127235141ef8bbb158e0b5c51a891712e643ba25ad135096a16ac90944b5a26a43943e8806d06262cdc5f69083096a0ecc7e98036896b42940368313166e032c6f690150aae33b44794313896a405403688f30ae24294071880f21ca1f445f794a7239e4d0c9df83131b312fbe5f7838f096a405403688f30ae2429407190e50fa2026c63a8ded020e482c670894097df12d480a806d11e615c485280e3210610741f18aed013637b42ab85f5241e27844a28580914717d484d8f928ae312d42b8913507120c3403683a721ca467c451861f048a49ba451c4b50ae2203c9df9015092620722b8d135101e15bc87287d1226a193472383891daa15c461f8045014d1fc69f68c3e8ae3553c87244b5a1ca12d47b49082896b12d48528425101e44d42b744b5884a203c03683a721ca1f4489a831f0ae220fc25a8c6d0fed01b687287d1226a1fc43fd839500d91fc62d8806c8323195c32c808c80db52643bd8191166643943e887f121062fbc8528e2d12de25b44a28c4d114601b44098775102a3d6401b83cf10160e3c71ccc75014a3782036c77b03222ccc8728725195201b2451cb331a4e228c04d93fc9c5b1dec0c88b33293238b480a8d27172538b60c890e51be716ac62e4befa93244d487287d10fe2) (q (ReplayFast.packedGroup 6 0x1d064528a930d96198440082510142028c3ed89d113a627544db8c6312e621843cb94e90e4a1d0441785e92171097e4528a930d961dd432a80a1013a0de45a589d118c6097c11988a78faa1aca452c77504a2045c54b86cd0a2220dc53d879186f21dd4050809d0fb6274463190d104bd144632a88010e9e1c6c38c87a90f4e1d4c166851105ee308c78b47758f2222943ba83690db61954128837906fa0dcc53d8a6b14e610247c8830d069a44ec89948a59536015c02c807b00fa015436d91090dca2a5c4528739114d229635e80a101462292453c6e115251dd63ba87918dca2a5a3bac05700b201ec03e80550db6442435e8251117a274463194e9211e07fc18686e11526229c1a987750f220d3245ec05700b201ec03e80550db644b488448a7879e028405188a714f610245ce8a9a914f2d2c4538ef4915311fc2cc48a58dc23a64549479181aa1af404e809f01461f7c4e889d3136e322c0988a6b073229ec3708d6f15251dd606a86bd013a027c39286730fbe272c4e98c0f191604c43708a6b152603ec39c8a7f1536161c4008ec28e83027c1e784090f2229ea385cee516351aae2cd846f2a5d190e8e380d2870318e49ae42a78c9e547a142c30d243d084eaaf809083d30e5c44f415b8c9e051c7058cc0817f1f445ec883f286902d662683d9102e1814626877507b2205c28780b5056200b433488f9060221544388875115622f446b8a7504a227cc4ac82a702b602fc00581e8817f02d4626877505620f6440b850f0cd200b443a88d710e222f442a88ab11f20c041098d79017e0a12153c00500fe001c1098bfd1af254720f4c421243505fe1c58c5c82b702d4626877505620f6440b850f005a19a46e68b6a816b324c18083d9067600ac72c817f0cd223e46268775102e143c0c481e90cc202d415388551ff222ac446838106ea256438583b9035a02c445f815a87030c0435580b50cd205fc62683d9102e1dd42878c93067600ac0f4866103120a9c7fc89bd0e4a10741c08ab301c632a45864381823631341ec88170eea143c6498301067600ac0c48669054e2e0447a83811cb10a9e1ec8c4d102e17fc649830107b20cec47c8c4d0eea0a9c1dc80b1035a205c0c48e590c860dd40748887114a2ff40ad46438d56190c586438195320e02321c741189a1dd439281e90d561cdc8028b3085b7011400c40b583d2324c18083d90676313440b81890eea1c943a08e590d5619a447c8579016a0b6c39b82a7077206b42dc815b1152222c074837506e22cc45868b191592193c7638cc085b702d42bc8553031217a428780d50056215444680e906ea2d4c58641e999260c041ec833b189a205c0c487750a1e1d040158e590d5619a40b581e90af202d416d80e906ea0dc45318b23159244f47d7939b16550b6e62683d9102e1dd4287866911f20c04443888d114a215415383b9084216e40ad41e999260c041ec833b189a205c0c487750a1e00ac72c86ab0cd225640f4837501ae298c591918d247907a61808959189a1dd40b5870119260f6419d88170312143c3a0802b1cb205fc355866911f20c7c16d8b2314a63fe41b982a7032e3ebc1dc8b1d01621914321884f10a622ac44688d703d222fe90780e885b731341ec881703121dd4287802b0cd223e4180913d2272215443a88ab111a235c16d82850bea3f2a3a0cc9306020f6419d802b1cb205fc355866911f2313459a8a5f0eea205c1ba850f031222fc0b58b210e821c0442a88751a8a223446b82db0af2037451748bf82fe0f646498e590d562cd41ba8ab106020cec626880f102e17a41d6831f294e03541b492b31fc21f243df87cd02ea0864601937c82ff1aac33488f9192631341ec880f06020c7c1d6878b0eea205c77090390e4a143c39c88d10aea05fc2fd88bf1cb20cec015885510ea223446b82db06ea0dc49978b2311aa2b2245fc17f11f231341ec8ee12072205c3ba850f0cd217ec016887511ae3f142dc88bf0602256454c8f5882ff0c7c5408a391f8e31343ba873907b2205c81c8ee111f205fa51cc3ad063e203c62686ab0f161dd4392873911a24cbc59193bd11ab193c6f448d1989a19a435588d5144e2c348cd88d1114a269451c83d9102e1dd447c8c9306022a647e98fa10675235651c8c4d0eea1ce481c83d91dc2205c47c8fc7153205fe7e9817f271e3f140ef920111a93f4e0168c4d0eea0f6440b850f20723b8433488f90602215443a89f31156235c4ac8fc5017f02fca4a4fcb989a269406e94949f8f31341ec88170eea143c81c8ee10cd223e464983011cb20cec1ba802b0312215443a88ab111a235c16d8fa18af203744ac81e9884207a4a884a39989a0f6435588170eea143c81c8ee10cd223e464983010b6a483c2fd8a39141e292c42a887510e2223446b8a991b9a396419d837505b5373662683d9102e17ec3ba850f0cd223e41808dcd1f413f16152938e9f4327cc4ac4b5f94c6289c5af49bd937a2caa7cec6ef05ea0e2c13d4dcd8b72159c0ef938e945f46344ac4741a27a1d0459049f385624c8c7ac471f9f162bd2355c6ab23ee29d2355cc4d240e19ac0b8831f075a3b3ca16466b989a203c68c8e048cd319a420e8a7a8cd33e7453f8669152e313486f8a9307b22ff43ba8ee115061c9439c8a8f0ad2201c543864f27aa1c7a334cc9307b2) (ReplayFast.packedGroup 6 0xda41bc834f080e29ea12fc07103fe028404e83731fe207ae4e88c6304ae08cc7d2407180ae01f402c805500f6079c8d0825f14e607ac54b845d153601c42328a8680e30dcc10686cd00e232b4847446580ae01f402c805500f6079c8d081eb152e097c539837308ba2a6c2328a930dae40b46408725091a2d6c53f44658142028c367872908c9117612f8a7303d62a5c1b9805700fa016402a807b03ce468422e86bd0cd22a4c36d852a88bb1174549866986e6015c03e805900aa01ec5429109041a1b34452445d86e6015c03e805900aa01ec0f391a10d9e1174295c07d00f6016402a80572212436c65690ea88bb193429541eb83d62a6c08b8a9303ce0d920f5c25f03ce29cc02b807d00b2015403d91a103d6106c53d82a914fe1f44502806c855317fc15490b888370f8c1b592211de907ae03e807b00b2015439286890c9a07aa12fc25f152e079c1b28bd915250d963c5806c84bf015c02c807b00fa015420d91090d9a079c1b28a9b04be4684470829b13a60f3c645834d01aa027404f836902620e1c535441b86ca2a6c12f80d500ae01f402c805500f6079c8d0809d013e193420d94dd06d21f7429589d31526322c5d9813101ee29aa20dc0a101461af436b8a930e523a621b2c41b04be035402b807d00b2015403d809d013e0d9488488e113a627546458861026229ac8d983cf08123bd453d441b86d20de41a6840914f50d9632680d5013a027c3ee89d3191604c453580f718be1b6c349425f86ca29ac1be825f1536470c1a98a7b079e103c2088ef51226321489687e1150e1af4326811084bf0d94535837d03ce1f744e58c4d00ae01f402c805500f646841a983cf1e1e3b84392825f02d50d961b28a7b06f21f744ea88611dea0f3c1c3835486cb0e641a8429b9efa1f6212fd02d1525079e12f8a9b04a2079c14d83650836375c54b441b8142028c5ec8a931f8625c44db87970e72106c543436586ca117454b436585361dd40f386550d9e1b345498a870e9a0c3429c8e23205a0a9c97480790902087caab921e85371dd412f81e71536195453d829b152e0de43348a870a562a4c3a68995205a11bc10f84811c3a29fc42f85f51506507c1b2452b8142028c367852b14d207fc4e88693136e333a334ca7b05362a5c3668790853729ec12f81e715361954050807d00f6016402a80a300ae2f64549845d0536442439c8797136631344e280ab14ee2a0c1878d608537097c54d81e70eea2f6432a829a88bb097c54d81e70eea2f6454986550d962a1c14dce8314fe17fc65090b883cf097c54d80a100fa01ec02c80550146015c0f38a930536442439c86cb0f2e097c54d8a7303ce2a4c02b805900f601f402a829b221208343458a970fa21b2c050809d136a26cc465866921b6096c53b83690466395214dc8d104be2a6c53987750caa028404f872305360f3c22e869305761c9477986b303f20fdc53d881506d64672391c1e71526234453987750caa028405187d10d262a5c39283730d9e11965ff8a6885370a6c22ec8d114e61dd432a82510d26051ca3688bf0e450a6e3ba86550d6619543ba8ffd11a207cc14d88091bc21954358845d1de6058c0af84a30031117640486990e321174289816f20950a6e0f9829b0eb21a4a0f3c8d103ce41ac54341e783ce29cc128866108ca1f4454b86cd06e623d43bf94e888cb097c54d8775219e08cc46a891514f60f8c232491584be2a6c3ba90cf04662354464866914ee0c544048c6313a219546f088f5152e35841c7883918ea23e6775893c88cb318c48a836b1de9079e23288d114e61dd432a807d00f6016402a805720d644243ea88f91ffa079a47cc2bb0eea1f5486781f90eea097c54d83cf0faa433c11988d518c627444648c4d0caa23d454b8d6115062054907872505aa29fa47ac37322591196539825f15361dd432a807d00f6016402a80570aa2442423288f521a2235247ac8c90cd2386453b446580ae016403d807d00aa1dd42a8910904be2a6c3e087c7197a433c78f846504660c7446a8a77016a232246ac20d0142027412b836b06e60dc453d8a9723de29aa468c7750caa094451988d1045a08c40f68077058e530c30f45518e9a15444ca48d184a228cc539877511a223544ca8a9291ab29cc1288a3311a207fc3ba86550d162a5c3e8902a91a31a3c12886550e3622fe4048a7514ed1a2e1b9852a8aa3195438d8e930e3a1eec289904b197914ae367868b14d1097e3ba865504be2a1c6b4875518c207fc348846f0a5629ec41a8837152e2a4c3678551117b29cc1b988a58fb61a2e3bf908e8aa310243458267150617a46808a7f0aae389a295c25f150e19543ba87550d2211bc128852b152e0de42a8874120da17a4680885f14fd1d066b4868b14991546128877504be2a1c32a87551ad22004784452b90023c443e886550eaa1a4440091b10aa1097e3ba825f152e1f445f68a7b0a560da41bb87fb0b6229aa295c77504be2a5c3e88bed14f614ac1d9841d14ed14ae3ba825f152e1f445f68a7b114a2a4c36586611002195412880a1014629cca7488c918c6232c6498915136a292477a879714ee0f3c3928f53105e1ac438c8b3d2a71097e12f8a7b0cc2200432a82510e820da41be837314d629cc295830d0faa4a4c2048b6f295a1f3c07d834d174a44ec30e85150e41))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc51b417d807600f40e58c8d0fb9051e1cb868b01031bbc11292e900271d847804009970a0a64a644007a1d2088c732400585c6051c527855f002600f402085a9129e23946078c4d13a61e0c52d800514c61b1436386c114be28ec529864f0e9a453470e8a3f1496001c53386e7106e1f741b78a46800f157c01e80410bea474c905832f102d00160208147149e157c01e85a90f06253c4aa8c4d01020024003800513d61df452f811714ce17bc2dd85bd0d523ac440b87450e8605f488146a9828e293c2af803d008216a43be8a5f022e299c3c1894f12aa31344f5887c85c7051c527855f007e00f44f5804105c6299c2d4894f12a631344aa8991196a1aa4320877d10fb01542f78eb1102e16ec2de82b30a0605f47fc42e385c6298c08b877d14bd0b8e0a38a4f0abe228a0a3c03d0082229453185a711ca274c3ec88a514c6010401e85a711ca274c6be8a530f06296c0a3864f0efa297c17180130d8e28ec8a68a3f0fba34c46888369146e291c02882f51f3a40cc00c81d1022a21f4762853910b1229634d817100264374662896f0f06296c3be8a5f114a28dc3418a47083a072c01b862f0bd23772452c7d31c2d004e0098a630efa1bdc52f40138d361f5c0098a4f0abe1af4451c8632199225e3e486530ca2228a064c3890f9a0322422d18b06c11e5e02a859f0696253c2f98c91181e324c01a4791aa522c0a3bfc9552235144614c829102d2057c2738078896f1d3c4008117106e199456e882b184620dc3a781170a9e1b9c59184b71656144456486fb20e11b9e400864f2115144628888371dd20fe41e78055022e2bbc1068301161a155445d8f9f11ce253c4f4833b0f0e037483781af2a091996204882a896f20dc25b4511906e045c31c863b16562cc425bc6e10e9e486428840a3962e045c58c409fa096302a038c6071f1900a602a802900762e0a02ac055152e1b9c0388a830efe05c2038c4b70cca2a6c02a8a9700e229bc04f80a30b6a17bc318896f12da251462691f714fe205c8ab843d079e35c453944b780aa2a5c3738a6b0f2205c45418a7f0cca2a6c0388a6f014650dc4b78945198a1bf42d88051245612dc6a5479180aa2a5c3bfc07123ee29ba332c055152e045c33246e78efe1e443738a7e8f23015474e8a968dcf01c45378055152e1dfc373809f01461554319896f198a41bc2cf81070926243a3bfc07114de01541c98a968eeb0fe478b47239a02166c24784871df63cea365cc6b0b3519a617a86688d171bd4112834d0f96344caaf466987462f0203ec3f90f761f044228fdd105501ee0b1807880b30d7c796836680ab23ec02a87dc80af0e1437a8de480ab19a453d836f14e601f403d8059013e015405180570c6625bc64286cb14521f6435e868a8d9701c498f8a6e8d1719a453d809f014618cc4b78c8506de29cc1b4807114de1e0c6be8a8f2ac62a1a334c6690ccb19945494689844a07aa334c66914e60dd45358689153620dc0388a6f05ea0da403e807b00b2027c02a80a300ae18cc4b78c850fb21af40288d05145235f4543875f0f511a263348a73013e028c3198375084a01c4537807d00f6016402a805712de25b46628c85016a29dc01984231452243444b87d90d424312334c07114de19a498f8a8a8cd301c453783690cd22a6c18687d700fa01ec02c809f00aa028c02b86890bde17fc5418a7f1d8e37948848d7d13a625cc319468986d201c453790b912de25b46428c4d1afa205c54383cf17f519a62048bf48ccb01c4537877b0efa2a3c545864b8caa4702232c56d23b5117637a931a8553241c10b8174813b03d423f8dc880e3027454b807b00ae01f402a805900e228a43638dd683d70c3420493a4813b01ec02b807d00aa01640388a29013a2a6c08b877d15250276038809d152601ec02b807d00aa01643be8a28813b02746df8a7a813b02741b483770c9629aa04ec09d14e601c412881eb1dea0f3c1e98a7704b70c3c6c0897d04de319c0f6824f226e4fb416883c50786202c0c7817283d7199448b40c38fa60e240619212813b01ec02b807d00aa01640388a2904a20c7c1b583e31dea244c465809d22121b0ca74409d87c60dac77a8911189a244c475880f00e234942f486eb1c8605c468c4071813a094403887cb0f8e1f340d0944f14ed079e24080f4813b0c34038c05700fa016402a807b03ce468422e805700b201ec03e805503d644241548a970d9a01c40ff88bd013a2a6c0f582a9152e01c40ff805700b201ec03e805522121b34452837906fa29ec535929313b2035407d8a8314fe02863ec85eb0aae34aa04ec05700b201ec03e805503d644241548a970d9a01c40ff81e72342028404e8d211312233c847825b06d208cc20dc7d506bd0aa60f3805700b201ec03e805503d6442403881ff2342119433486cb1526045c54d86890552045c54d883917b229ec20d8a72855340ec1548a7e8cd3015c03e805900aa01ec8d0908f119232446908a9b0a57045c036446586d21f440f582511d3a4124535837106ee29cc9698a7a83d707ac36d8e3a83d707ac02b807d00b2015403d81e7234211763bd8a9283d71f5436d80710c9a09440f58a971cc21acc80781ed0d1e129ca7c822884bf1b6c25a41eb8c9a01c429c849f03fe028404e825f14e6089c10f80792aae11740f587dc88bb) (ReplayFast.packedGroup 6 0x32562098696991b1bb48744c799baa2aaa62ec5ad0b39311632e8720982b2b4c4218ae4877b01b41de4c0b8ca2194c0764c03a1ca2ffe3ea934297fb0e2c63c4bfba9822d4a009c225070a004c8de49b98ec21a623feca1b0f06287a164c21703d108fe5fd823f0ad2202c4dc84f10cb61ff4948829127b60b248d54bfb847e008c0b6809310160c5475f4bf78f821f2c24f8f62979b4a846fa45c982d6204a1a3c16d0126202c8a783c71d7e2f3420c423f82da08fc4058e35063a453a11fc23f063a15a440581bb0b922f143fe423f8ad2202c18e8095047e17243fe84f500ea05b461d8d1503e64d4477e81bb0b3616545fb834706b92fde2d680fe97df2ce46bc8b22978b202c0b683c7229e13a46c38bcd00f10b8e14c8bf6858b03d4162821b070e0b8a5e0c7370e6a228a5d2c5c30b7e159c2f88870973b3104599412f92de04ba5cac7c10f7e48ec85f80fb25f648c25c1d13b0e352e0642588a896f70d241a3827a909f213c4554b6b9dae2c1a5afc6f1200d2d7645f88a2967b21e44514797a56e1102002c0050f2d015602a8b5e953701547fc4a9780aa3eca549c00500aa2fba059c00500aa02ca547c00500aa3382419c00500aa20ca545c00500aa345a411c055000a208a239c055000a11ca485c00500aa242a544c055000a3a12543c055000a3f9a024c00500aa0122541c00520c1048e002805502452a0602a8f0a809f001402a804e94ff01547e04a7b80aa00145ca4a79800a01546964a77800a01548b04a7380aa00149ac4a6f80aa00148b74a6d800a01546524a6b800a01548bd401b80aa006a108c0550421299e02a919a94c70154a82455d800a157252fc0552051296e002945e94af01540028e2a94a701548e64a4f800a015460a429f800a015414f46bb800a015435d4a4b800a469a524c00500aa4e02523c055000a363251fc00500aa3f6a51dc005231928e6002805523d928de02a8005220128be02a929c93e7001402a8d1c93d700148df49e980aa00147da49d9800a01547cd4567800a159a4e2c0551511262e02a8005131500d600280550069047e0028055023d26f602a90b2936b015453c49b3800a427a4c4c005206925d602a904692e300147864953800a015483d491780aa001483f4915800a01547df490f80aa00147fb48fb800a015486048f5800a29b2145c00500aa0a2a46ac005216923460028fe488a70154002845290a700144294011800a0042427c005109d233e0028d629097001442548bf800a2dea45ec00500aa2d72454c00500aa385243cc055000a21e242bc00500aa215a439c00500aa21ca042c00500aa021242ac05510a921d602a887480cb0154032487180aa21c2452c0551701228e02a8d4490df0154002886e91332b0c3be8ac690c749846ff90bc8f1b015400287870bea1e0c20f8857126e1e341a58d4b0ae24a8c4a7478d80aa001431c85f50d42125c3c684db21fe16ec3a2891d13ca4e021bfc37f10251f465778b4315c51e768e293ec8dcf0e5c34545a987e64902282c6c716511176aaf82e381da0d3a0bec2cd257104be0028e7f1f6d01fe02a8c6f00fd04b655e86cf161501fe843929c8083155c2f58c26807b015400285f50aae1ce487f881313b6246c3bd879c8077557c3e685ad01f622a2002c12f025a01fc531800514ae00ec51b837d0b5100ee097830d05c600ec533803d008212cc53283cf058a3324527855f0b4a4b144a7412f825a05f4523807f14c6001452b8a3f06e6119451d412d825e01fc3ee8a62807f557c683403b85c6001452b803b195200ec3af875514be1dec52d403b94a605f452382e300fe298c01d803f14760df41b98a3719a228fa01fc07f14c605f452382e3000a295c6ed8c5314be437436488628077294c0968a3f00fe298c01f803b08ba28ec366820d1789117603f8a6302fa291c171800514ae376c6298a5f169604be09789c8825b01fc531803b007a117451b850501aa3254096450582fa4a4c523445d82fa291c66882e282fb01fc531817d14760de488590dc82fb001452b856d08ba12840be8a37072229620bec07f02fa298a22ec00514ae1ba44ba417d86f605f2171c07f14c6117451b82e31476001452b85051a624c7c51f445d88ba14163e88a4a88bb0b8c51d8a4b00fe298c0028a570a0a297ca6c87dd0d92294c22e8465148d11760028a570c9a0da403f8a6306de117451f4505800a295c1718a3b0dc601fc53180510fba141452382f51a1514160028a570dc601fc531836f147e091498e9033253252ca171c07f14c60b8c35e86cd0d9e294c52f85050dce27243ee46e78dce292a3e8c9c90dcf31c491346a98faa39bc984439b8c9a0e6a282c00514ae193403f8a6306fa0dcc1bc8a37147e291c1cdc30d0a72332c4d042e3949601fca6c8a6280ff01fc097cc7121b901fe0978a47000a295c37287d100fe28fc1cd8c451d3a1aa4525407f825e291c0028a570dca1f441718bed00aa292c4a08555293604bc4b589db00fe27ac0208a670bfe48ac40e858b0c5a205c317850519e91aa6020812f148e25ac41c883514be299c2ff881d0f1e18b2171c0051ed2295a097c899000a295c01d803d05c628fc9c48a37025e16a698f8a3a85c70b8c5258899000a295c01e8d57206e28da171c899000a295c37287d1007600f48fb8e171476)) (q (ReplayFast.packedGroup 6 0x2c3c8c881a11a32026c57847f78ade1adc5808a7d156a1bc43e98e9d0fee2c3c41f8e6115be21968c88d1901363fb235bc38f1f16119474e81e48adf15bc7c5905c8adf2c0453e8ab5165a1bc4338886b0b5605c458788a10d6e21946c4896f15be25142b789810f0611bc5ce486b960229f455a86f10fa6394c66a92dd15be11a40b88b0f232221962f48d19028316ac0a0485b83da093a423d1070885117e328845f0d210c4618891788ec31d8473c483580f24ba40ce89fc904703740728b5c903f05c42b488070fa63ca20f1d2c910360c3c0f1933725b639920f1c30f0eaa2dbc3ad80fd0122078c908426b81f209aa3ebc41d15451ee672587da8f231ed418183050cf2004442346818c2e3994307880525621a045f8471f891a225c70e428f9cca2004147885a8b430dcc2d0426b874609aa37cc18d01a51b9e028839d21a62e22335c4a10a9a132a2d0c6cd041a3082185c1b1036e052a13cc0510722040c00c824104f201e424484cd0a361652136c11504d9040e0288391061601e4081847f04f208f48e385a084f309dc15f8278861712242a584cc836b3e1c0c0862b036a052a064c3e525163c3a004c65d0011030e3e9838f18ea23e46f040a3814600dc7ec80c9162e00d41498b028147032458b803516061f4c50287d70192028c58d80c316222c5c01a8b0306162afc57a866b15a608341b583e30dce2c5474f8d090c7635e46b2805313c21af44c188eb1b3e19ec19e846f01aa39da373c80915ea1f5c06480a3163619ac56983e301862c4458b803516060c2c55f87d314260c542d584630dee0e5496e8aa91c9e072c2378df10c061b9c58986551cfa365a373c3e306d60834361805f21422a1a335c7d70192028c01a8b030b631f4c7d3458d907e40ea064c0c90efa2c4c3c580351be62c0a1b2c7811179032601a8b030fa61f5c1b28835019200dc2c68d9f1931163618581a086cb030c1858035160619ac1b2839f08670c541d988050fa6195416a8d970eba092c14c9284873f1df458940c98fae207a01ac57506162afc0618b11142600d458986c3073e2c6c68c877d162e1e0c37b8683162a04f457a8e7d1012208c569921329be16c4064439f97f22c4a01ac5751142030c588830b157e1f4c3eb86e5206e10cc1b4838f07122bd4569879103420e7c2c6820d0bfa346401b810701460c549ad8367046647cc4648c91181e324c01a4433a06e1b942ba87d30fee0e7c083843317da31d4335caf5083a00da219c8a1061634641d2883f17b21e421d2c7d3107231d41a28cf2873f2aa42ba88a101862c44509906f129e33146078c4d12de3e54432839f163634646c8858b11a237545178816873f2aa42ba830b01861f4c3eb80a317da1dec57a8b150f72195440086f915a50c2e7678b1317f247dc68c830b16060e4c3e987d71b3e325a185c30b08662aa2185c30b15a64c7c1858ad3073e2c6c1d98037022e1f4c618883529610e7e1858ad301862c441cf8b13268a2c5c39c8d40873f0c2c56987d30aea22841cf80c3162218e43be8edb162e25b47528dd515e90c2e3e986fd06162c6c33583a5245d19ae18f811b0aea2284a94430b9a6a1f4c4a289e106163a946928af48617030c5888da9162d030e3e9871f01862bd441a883916362c5c4358b031a3219ac3738ea715a60c2c55489799a6a303c4b68b928dcf1c7c0618af510d620e40f2466b8cd61c7c0618af510d620e41a286f10dce08949748f0300d919ae01b871f01862bd441a886b1a322c0c58d8ad31c0a19ac4f089db129e25144508d3520de2fac93090b714c521ae38f80c315ea20d441c8cec8d1b4b74234425f8ca6341a061ca7d018503c637885ab08d1030e061825f01e2030a17eca330d1903c64bc82fd1626068401b8c390c9e03c46b342fd884a1c7c17e883f0dd61f4c3eb8d9f19a9030e212871f05fa20fc554897916361f4c5818f19083a2b4c01b8bd9061e2c4c061821f071244dc1b08fb9019a21ac61cc7831629030e37580c292f325e456987d313822aa417e8b1b23ee3c6458149798fa6270455482fd16360e7c606868b1a320f3c0e58df085fb109417e83b302790bf65fc8b131d9e2fe45898117084a009417e897900a52fe63eb877d01451c7e748871f1636045c677471f9d221c7c67747f5819a21aa38fc6eb17f230e45548ad30fa61bac3fa871f15ea1f5c78c8d9f16051c7e2128c5b0e3e2c5a62dc7d318b61e2c677cfd503c9207e58c85e38bc633bc291881e9ac723546b7447d88fa0c725abc30f16ad35862b98f489aaf0674208834e846f22a446182369a8b1b5c2a84d2d81fe166a447c88f2042071a695c1b3087d34760f685369a2f2f4c4544bad80ca249229bc31706bd132604691371f7111a624684c9099a14dc2348f71167d26e64dc84da915b1f4c2d592df00762eb20a0c48d0da222b43788f710b3a53040a04d13835a16f2003c6f50c32317c0034d0b82ea166a2c4c58902e9341e32891c709812f5e1888bd69a0b0c345324ba381f62e8c926817499eb03ec1ce85ad00a251bc947814899c3195ca5f4cd18c2e1d942449448999f323c4188e6505e611024dcc931117914a624789b889fb3d7427e8529114a1aea0a0c14100a52ece0398763057e2eca664c4932a2932b63778ca9870a3792652cedd274d32863e492bb02e9) (q (ReplayFast.packedGroup 6 0x1740ac40c38fa60e3c061836106be0fdc49e8d87179e093a0d2cf911cd5033e5d6847a80b735b42bf4035834a36fc0d28035019e028c20e803700b60e2412d831f0bfe107c22c896d0c5e353c21588a9241e222c06844598aae17fc62689551db6204c2e485bb0c6e1c948b2425b97b20c7c2ff841d006e107c12d83cf241e27940688973110e353c43c425b862a0a5412d40d18aae27844ed89e5128a246c4b985810b7a37547bc80b101cd016e2ff8035019e028c20e8557034a016c22c866101a234944f089db128a246c20f85bb0b7a14c44548873124622ac2b7866b0b09034620e8037062a1f4c9f78e7d0e9a31043278e3710121c6c5aa80d1052e03344e1445980b600d40d285ff08b2280c56a8ad7092a49645088255103b2294385c787047d12564f289731baa3424550445980b617fc01a80cf0146107401b83150aae06946c4849510121bdc76990d680b717fc01a80cf0146107401b83150aae06943c5869b08b2107c3858d25092a276c404891b13e605ac2dd85bd0e1a135c26a8e1b117a0c14181805d119e016c0ac470b88b21a6c2ff80cf0146155c0d2878b15aa1c2c6ea896d12d631346d989f28e1740dc5504459883a00dc18a93cb0c9a069436f87d32a2a3e94249824b201e129c5d98229205a1c9440e40cf834a15d40674035834a15d422c8035019f05c404d8bd9006e033c0d04459941606943c585ff0aae1c2c1d68865123610842dd85bd0a62055c1db88bd11761c3422c89f30c8a233a432c5ff1282276c40b9425079e0c34432470b8aae17fc01b824d062a25044ed8817079e1c2c567886587122e7a385c5ff0aea25042ab81a50fa633344f8424d9236093224ac5570bfe203c69289e113b6251448d841f0b7616f48ef8531029e2f4443c88bd229e247c02e893100f215bc0bb858502b2113c27f830508f6435426d447792361e1c2de81ad121509362dd85bd035a14c448541a5892a06942ba81711142028c856806d049a27844ed8945198a2fac5d7915724c20e963be8a6c849b17fc3e98813102e481c6928725079e00dca468cdf062a2024747838f18ea395414b83c7049e270405241a58dca15d42ff84950e16203c12681e508ee33cc05188a113460eb491489e113b627944a2891b12e610f44c085bb0b7a18bc2a294cd089e05ec05881a50ef624d45d588f4849b093432a806c849b15d424a870b071e2194125824d0fa62f0c1d280a713be0112432ceb519e51c2e3e9880f0726091443d883f0de715b46784495892a4c7c4078575059d12564078575059e0e2438586f3092a4c6a385c57502e2228405185ff18ce041c837809f28b51a0e2378e688cd7113c27f847a8adf02c40bd8158896b14b431844958c9e4392085c68b1822122c97440058fa615bc55a810b13820012085c10b287900162b78005021612545ec8adf0d362c3c25a8b2514ea2bc404d80a31a32027c9308be914d915be2b78b01000a042c24a8bd915be2194587456f9b7e001224ac10b161e05c40518557096a2c9468c849515be027c62b806a892b042c58781711a32028c2ab84b5164a2cb431c87d3063e125456594630d86395c23a856f03422bc404f806b072a0c54687456f961e28ac55a8a9101c626fc4a0834b18e212640378a72892b042c58781711a32028c2ab84b5164a027c0358107000a1bdc3e9839306c20c543418fec800b042c00284778136033c1678cf2800b042ca1e8b37161e12d459280a3000a1bf468c877d165a027c38583c989260f2204fc94f181e26042c0847514ed001682e810b059e2b7c587809f156a038c56584b5164a028ca1e8b37269e0dc400284930dca0f2204fc09f166e414c82d409f9602042c25a87d3083a2bc482e806d1d9e0c5473e88090dca195416783c91c8e127c04f80a717a210e60b483c687931f4c65e806c85c711dc2f98980847f107c45e40b78aae26044a08c711236107c7c985bd016e298a098c23d05c5042e2d584b5164a042c59688c10f1615bc55a8a2b0fa623dc580867107922b2c3618377026208fc4b7896b1196262c3c38783083e1a9c59988bd0dee3d2c4698cd515be3fb41d68315101239f47a180ad050e08d44da423f8ade230447b87d3079219c431985430ade014c565810b165a230425a8b250fa61bdc8af8cd508de518c87c4131930e25cc47c410b918215bc55a84b5164a1f4c36f91f700a616ac502866b1d3a2c04338836907122b7ca31810b01aa08fc2cb81310bd243c44c3423f8fa61f2481741318ade47dc02984b5164a230436f85ab0fa6281455a866b160219c474e836907122b7ca31841d15e2042c06a8e7708de037c51584390b2e17a433d862f0e4a25dc16a88611666107c9458731025728e4451410b8f1629f420e8af1062a28ac095810702160a044b7896b11d6331419c80310f6e2fac2cf89cf06ce2a3c249824d089632f47b180190f863452085ca7d0256042c0848107026210745788315145614b41b38633049a25bc00c88eb198a08fc19e89a914f61c2c1f08495005129f644e896f11f3107c31982810a5b14b443c9438887312d431b84392995230682e88c10b1921ae23c86788fef1f4c2d58c968d6f07dca77824e8adf15bc1ca87d308c515be3e98e170dca16bc47b905c896b15bc37884b50fee0e2456f83930ade1adc5808a7d156a) (ReplayFast.packedGroup 6 0x1d147398639114621c424b855d2692212a15fc0a3163202043ee89cb189a0e0c15f8285079e4ba440b84890bd2166c3df8d1d02e90afe0ff80a3163202043ee89cb189a0e0c1868abf06920afc9d981ed043e13ec5888951162a284c747835f15ca1f5484b89a316250afe1a4811b07060c347bd808d057e31ac65282270a7206cc98392fd01263ee41ae42bf823609b611582bf03670e0c186843f03aa06cc0498cf706ba1f5442d417f90f2299a040c26d01462c640408abf06fa0de40bf8b110d9a060c5818279a9fa1f620c1cabf01462c6458886cd061a2bd45548a13217e4e6457292e909f61f644e589d3190a31344b98e7f2242108447d417f81462c640408abf06f22bd41be8aa904da0da40bf83cf030609e44bb8b0284f317fc6284183957e028c1cd8b1882ff09b40518b1901022afc186837d15520da4407834f14ca0354581843d19fa105a040c26d03062c4411280a3163205fc4078d1906d20c349fc83cf01022bd41bd8aa9130e24d4a404081844a4fe41e7830d01462c648ed8081102e2c4c58b89e1190a2d120c1c36901462c640c186c11b2a2c4a0c1c0a302fe2c0c58c87d9139631346c88739162e1d0c3a280a302fe2c0c58c87d9139631348ae8b1513a625cc4078d191426205c7d78b130f0e13f42968a89030618d20bfc26d01460da458c838115520dec57a830d00ae02445888279162e1bec17a854f02fe07fc6ca8b130c721b0471f8d9a8ad73acc686429b8f0e2a220bfc0a3163209b41c08aa906f62bd4186809104f22c5c2a782f50df6122402b8b1106d23c9c1a6827302fe0f3c11e8b13011a1b046be829b13962c54626875109ce205c2f4852484f3028c58c826d07022aa41bd8af5061a024427d8057162215d4509878b04f22b94a0087d90e72445c4e586051922313481f881510e20f3c49193f903fe3a521c0c047058716b43738cf484f309b41b4830f04f22aa42d682a9058509e6136836901462c641bd8af51d4e227c78d8b1103fe0e04589426d81462c64569836f06e60dd455f8aa90d3e2bd42d6826b04da1e7c58b81030dd20e7a081c5ad04d609b43cf805104f2040c2b58f0708ca12923cfc5ad0df61e7a136c1d104d90cb633b832d10291a7e58180a316320dcc55f836f15ea228434f8b1300662b9405a90c9139618dc3ec86bd19611a7e4508b03101e34640518b1913863314642893d0fb21a7c2cf49c381462c644f08817065e0c846d38941181e22ec4e5869d0fb124f64a288d9064a369a42fc6f5044a261c98d441781462c6455f84171552197c1bc837315ea2b4c3ec839b8d7a1b3c3638b1707362c4a32fc0a30fba2c622acc18714a50cce40283c5079a100c49e40cf8aea0c9c19986a5139631344d28c93181e284c40985810b0e0cfc2ac850d019d15e632f89cb1926396c2bc881101462c644e58c4d134a303c4e48a130aaa26046758da710e20ca445d84510c8b191442545799396324c72d865f189a26944e48c710aea284c40b833d066a181c4e1857901c60c0c4488823092e49844fc465f939631342ba83e90cbd049e303836f10be1f74286812713951dce3ee89c917d633ac59e4471874603ac0a241fd863607f21accb0f161a34f4579413f97fe04fa0adc3c3078e1eec1ac413f8db61934246813f061a0c5c808413f8faa1b6c3268cc1027e1d343b7875f08e212348f887cf02b6404407e8a450b3620340c98c3306b33ff414e415b8faa04fc1258fa4827f1b6c3268471167e16b4029848d23e2330409f815b18be39942cd8cd901e5056e36d864d08e22cfc2d68053027e12346408cc102b60c3410f87731c4a03f42cd917103260d3c0698359114d04fe238848d0db61934660813f297e14d4a6347738db61234640821f08e247c43268cc124c61dcc2cd926b297e02320adc6db0c9a11c459f85ad091a47c46408cc11ff64044519802302b6498c3b98d2c82b71b6c3268471167e16ac0ad86b30c3e1eec25084f288e31efca60848d23e21b6c64084711ff64d5a5cfc65325952e760ba85950b2e122407980789737274c4b984fd1727353c4854449863a1122097cc8509fa04ba5c4cf310e4616445bacc6b0d2d084e17a937901222fdc10947099396255462685ef1d621c240d34b55846e32d22e0c5f90b812a466928cbb152123de20e878511ed2a461f1876b002a0cf43db83030b7a16ec0bd853111ed23464b789e11cfe18b4409881711a214245174a87861a1ab253ec65516e91c7e2d6871e94ef123c6e24a7380ba15ba4f8c3692636277e95795188b8325744f085c09387270c2fc85f5141e22924e1ca131606181c45249bf814a0f0a2a8c64d1abe1542283c73f0a0d268e8908787121d261e605934692ef16b45d149358d7a31421e0c59b01aa0f023cfc103206600622f9c4d30be616ea27ec9d312e642f2221c43f0f3e110a102c23f1112017469289e512e6276c48d89e111d6107c1f188f700160c0c0ac8337066a16fc074820509f923e63c38785164d23de69289db1236107c1f1823f115201742b385bd0ade23da43dcdb10b2e21ec2cc48f79166232e18281589183088c874487b8a3e18840c98b9a8073180c01c4865883e1e1c43c466b95b2038c557406f98e2246c4c5878700de16ec24b89b8892b196432b80ed2a1d11666878f9284b7246c5f5823f0b7a)))) (q (q (ReplayFast.packedGroup 6 0x180c7d6881286cb04dc58d808f15a6028c58c8081019e2c4c3ee89cb189a40e477780b515ca274c4b989d118c6284c1b281a909fa0a043198d19006621c43c98795157e21a4461813f1fd22c445d6804c86cb028c09b8b1b163202043ee808f15a6272c62690391dde274c4b98a1306ca235445286030c5915e64e58c4d10dd04de0518b19011e2b4c09b8373157e033c2328b12826f028c58c808f15a610943ee89c918e204dc3db83010a7f4984288cbeb121504de0518b19019e2c4c3ee89c90a222c5c3bd8b151002195409b83f9062a320c1e28e8f00f61c640518b190a222c5c0678b13011e2b4c3ee89c9026e00cc55f877b162a200418a83f9078a0a5c6418c7114261c943aa8b6f1622057c2d08a71003243643d9852712e2498445e4137962e1dec58a8c71019e2c4c0478137048a214470480268a23033c589808f0a222c0c62987c7100a476c09b451181462c640678b130faa2d0c2498511162a472431d9515162114460678b13011e200432a8faf0e9e46540d08da10e362b9403d8c82882f01ec8ca40cf819e2c6c20b8be307f2201478b8c38882f105c588863901462c64360808f15a62b9418085111142028c5be8b188a231e0c58a80cf1636206c5f14417819e2c6c0478ae503421bd45268c388737314c3e18e96819f028c58c808f15a6284c3be86191396274c62689731dde1e1c0678b11142244f4160ca8903ab22940d4893b21dd033e0678b030efa2c5c376848d132a30e20c1c5ad167d033e0518b19011e2b4c04087dd139617fc6268813102e0fa406780a3163202043ee808f0af22b4a085c3f3061e0d4c1a783970455023e1608b1b03062f441608183011e2c5c0518b191636020408587db190a0c7c2128416811f060c1608b1b011e2c547d7839a83070c341c182c116360c7c2128a1316261a7c28889cb190a31343c3853f0efa23440c18b170c06051c5888a5715ca242c1f98bb30346075444142c18582023c58a801d162e20044de89c918e21df45898a870faa154c43685a2811f023c5fb82c18d3e042c58b88370812028c58c8383263e2afc49e86cd05822c4432691e90ebe2fe629c883510612fde047869f063e109458d853f17a34c7c0c1408f81462c645e88b110fb2272c6488c4d011e3f3458d408f81462c645e88b110fb2274c4b9863b0e0210240f581ff011e366c41b8725106217a431781bf18f92f46380831f084a2f4458d853f1bda32b40c14bd1937a2724638877b0f062c5c58986d70c9a3f3c3ea86b1114223a25e1cd1709352ece1f9830f0102203c0518b19073242fc1a78b031a32035467d49cf8c061cd46fa469f9626028c58c869f0d8a2c5a34fc0a316322c4c36086c70d3e2c4200ec409003926f605187d916311a061c191528c33028c58c80810fb90e7e51c8b14851f028c58c828f163602043ee89c9027a154c1cf8b14851f028c58c87c50aa604f458a901318a62bd41cf89c9051d0e7e63887830b462c4c18bc107139d0aa630c8680851f1f746888ad30f9a028c58c837906f62afc1548aa8827b0c5c58980a31632284c09e8b110d820a3c58d80810fb6272c62687871cfa2b948908421212e2a22147c28f17660c5c32e839f162e1d3c38d428f862e2c4c5d9829915ca107457a8c5317c504f65e88bb3062e04f458d88ff137a0a3c10f8a95091e40324decb9f034104f60518b19010204f44e58bc30fb504f61d68317162619745098c4d016a2b4c10f84210f0e21e44de8b170e9a1a5c24793a702792ece18b8b130cba028c58c8a131002202458d8ae501022ecc5e187db1396313484b84210f0e21e44de8b1717ee2c4410f874d0d2e123c9d38fd897ef31345f8d12115112f0e18b8b1301462c6449e86c1157e2e7c5884bb390022c6c04080a3163220245728ad3175f02d461243179766197401187d5062e273c125810706be0da45e18b1b175e2f4673e8ae49787028c58c933b0aa644325d7c36901462c643ee89cb016a2ebc5694bb381462c643e387bb1002202458d8ae501021f744e580b504962b4c1af8baf87063f625d6c7dd1396324c626913d041a228ca988a3b26b92e8e0d7906e973b01241f2901896eb369c4d485830a1611d4451884b060a3a1a59fc1751c8a2e72460c6f51181299e1c389c729ea4842522c56312b1270e1c6831514b1031e0ba8075091e166c6ae8ee7018e0f1a4d1c8a1184d144604080a30fb62c6203dc2970522144400c84e3204e01ea4c3c297052220240d1801909c6409c03d8f568a3b14749d649518a724ba249ec0a316321b1c3668b13126b04fc58848fb85ea0e5c220479f8e862292085c78b01462c6408594008dcf53d46f0410b81462c643678abf072e042a34fc147157d14fe0518b1901021f74642880f082f284c68c88d08737028c58c808103061f744e58c4d11420e6c6dc80a3163202040c18b030fba272c607839b0b020354142439b83061a9215fc93324c205fa0c1c383084a0afc554897703050afe0518b1901021f744e58c4d07060c3415f834d19ce4e9c1e78489102a205c39285e9073602345ba872501462c64588853f0e72139ca248b1687371c940518b1901021f744e58c4d0706227c5729097274e13ec4e48a13073614dc3de87d50d2e2c4c4d18b108737076c392808101462c645098233049607dc58986971622) (ReplayFast.packedGroup 6 0xcce14a809b062a0ccc75a8297049d12e68378b0688d720141d9829501360c543e98e4916be3c4465c864f0eaa1fbc36c8a0906c6033423584611c410a5614a880f0c362eec04d865f021a4a243f68805062a1f4c47684b91972392447f864f139a033225cc2950fa6270447680a50c362eec32f810d25121fb42f188050766045c6c28393062a31dc96d83c705f608bc9588b87097212fc2a58d2312f6139c022454b900a20bc20092b1144a08bc2a584e30972348a14ac393062a3a3400280350096026c68c8295160a283c579803907260c543e98b070d4e284440b916b07ce2072353c9e1198a1162352c3e31be21e1c0e4842d04090a567488315000a00d40258af3052a026c1c987d31a3220fc6f881cb187a2a9a14ac035079e0f8c14a8ad08d1f00ac016833c8cbf045c8724433977610ca269c46f0a49105e01b8aee873f31ac040428f89ae134c5ae41dd9cca2cfa051c36f231d020e1e792b1086213ec0e488a28103166c391848f0d1e2a52034c8a51ab100e60518b1900722bd40408ad300d22c6c69e80a3163200e457a808115a60dbc0348b1b03ba2c540418b1116d22c5c3528ae5101220f450986050c06197c4e58c4d16ce095420f8725114621e43c38b130caa3ebc13a8d8f05ee1b843d441dd81022b4c0348b1b00722bd40518b191426039e1b787dd083e15e2041c64f0d4a2b94404808115a601a458d8083051e407458b877d289e2c4a034c0a3163200e457a808115a60dbc35280e7139627246488c93083e0e7c5898787117a234c0348639082e1c040ee86a70606081c43b929b050d1e5632e8e028d4f028c58c803915ea020456980e703ba284c4e5841f073e2c4c034863906de39cc11bc9b5060a29120eec4170e02028c58c839f162601a4360803915ea020456980e71392107c3c388a91126274c4b98c711396324c648880f14261df435381dd046e262c86241dd8d8218e41b783030062081c0ee929b145a1c4430cc50d14bd105e1cf8c39162501a6588839f162602043528ae5100a1e0c3be8b15162e0c5473e874f0c9e1c6c8ca807b078e4ac42898eff0dde01a21cfc08115a6039c4e48c710d4a2b9440287d5073e2c44326944f0aa6167c24986db0d610e7e01c8af501462c640408ad301ce272420f89cb1926303c1b78a13073e443c2aa8933227221e44548b7511260374071810e873f028c58c803915ea020456980e70d4a2b9418a841f13a625cc4e58c91100a203c5098b03051e513c35686590cae2c541cf877b0f0a24e44b183a900c613ec0308453143a2afca518f408753152431683a90c15039e0518b190072344457a408180722bd40408aa90396028c58c837b1426107c0738b1b0fba274c4ea8c8512e621841d8cc9b05a303240dbc8791cfe0a0445140e781020c7c3528ae5100a30544e380a501ce1ef43ea8b130f061df458a8b171cfa105a073c6a515ca271c18f8c1507fe201401c8081061e028c0738367070a3af4168824f036e53d40c8828f289d06de4e38805242227dc89d829d0f46193403d91951081039e1a7836129ea06dc7dd40818d4a2b9418780a3163200e457a838701022afc1bc80e710ce186458d8795051e299407d893d091e0f3c1d8859a8f2b028c58c8619163600e457a92ed160518661c386a515ca039c433803915ea028c58c8081157e0de418783ff0ed229dc1a7906d160603542f489a281cf02041c386a515ca26b40408abf00722bd40518b19162249d44e58c4d19221b341c386a515ca0c3c18f8b1b01ce03ec93e8a551cfa2c52040c31f01462c6430c822516221e5458d80810fba272c626838101cf039c58d47958c3208945888039070e1a94572830f014620141ff8ce9069e299406a8b731082209c2f487951396303c4dd479581461e5458c4619870e1a94572884b13c2321430c8b1b07fe4fe2425c6a515ca0c3c483884b0699039e68c80e7102d212e3528ae5079e0ffc6028b1a8f2b35f498f8b128f270c3477d8ce91e551b2e1c3830d1df633a4aa846a580723f62343cc6b0d0e368a34fc7c91a02123c365466d8ca61ef48e394a084c31b3c130443d8f6619b400b40e78236028c58c8b0300722bd450980810d4a1f741f283e71396303c62688130e8621c444580e70afe51d42c340e7823602040518b1900722bd43ee89cb189a204c1f28a1307ce1d0c438888b1146303c40784750d3e002c073843c8d3f31344098743131246ec53c8c26851f0a3c0ba44eba99a11e21b2c82f079e30a209ec65122d9033e64f8821019d04de41780cf99be0a44732408f860a212a041c80f01462c6401c8af51a3234f201cc0a3026e2c6c58c80810fba272c626808f15a6033c7778a13162a00e42758065127e0d944e989730af2020c92540cf811e2b4c09b8b1b01462c6404080cf0fba272c6268a130e023bbc1b2869f027a20541f48875135e28544e2413d826e1e4c68c808f15a62c6c0518b190102033c58987dd1396313409e913d126904f60478ad3026e2c6c0518b190102033c58987dd139602d457288090caa1c9438c87931a3204f438d89870d3e31347778425142621d448684228f27033c589808f15a604dc58d80a3163202043ee89cb016a2b9462688090caa204c40b8725079e1c6438d829900f6378234fc1371636028c58c80810fba272c4e98973189a)) (q (ReplayFast.packedGroup 6 0x9143794005806a1f4c1c78a050b5628f474e8e41019600e40368005074d01b606580350b560e3c3e98a3d004a00dc3fb8e9d03420c34502822d004614dc0f681f703e64e9c03b83610232025403684f3013649fa065c0350b560e3c3e98025006e1fdc74e81a1061a1fec13883411e9a1f92002c005004a00dc2af85ef0efa1e0450d8b1d0e7202ac4ed80bf923616f448a8157076e25c470d4035804a00dc05f8035296102fe0128037083a009401b80bf1d9e10ea01ac025006e02fc0d08117000a00d4012803723ee415a05fc7d3017e0e8461e824c817f02fc0a68038817f03c405f87d302e2032c7d3414d8fa616d40a685ab19aa1bdc126c0bf004a50420a6c0f10a56053207bd42f15ed03c601280bf01e205c407b8f75029b001468c8035004a00dc5798c6513ca25cc6ea8aa681e303dc05f87d3181a014c0788389029a08b43e487c50a6e07b40f98ce71b0203f45c2414d829a1f4c606838929b62004231414d8b561bc45a340f78fa642543e989c1074202fc3e9881f029a200445680f729b635845b787c9141209ba0a6c025006e00140a6803520ad03de03980f7169107965d285ed0b7d02fe05f8117049a1b6432695552426044420883890d160792126d2c7004a00dc82b86e50596093401c85eb27122bdc555824f1ba90b2e1268039258e22842f586e5022e027c1e4859e85471f2c24a429390021ab2126d389071202fc60f824c817f4b1c5ec80bf059d09360658803150d08b618687d314aa13241b0414d8fa6385c2d78025029a03ec259897d242e12ea0fec02519e507ee32d871883cb16ac0f2414183de543209bc5eb15e5030e40481368137148c28a871c804b1f4c18a80250186202c2b4809b1e8637744b381412521026e061809b004a0e5440581fd062a1f4c2b487cf03f607dca048c3a83fb026c1c48395004a16ac061856910161abc0398f39062a05060b7914e8137026c06180cb062a202c01287d30ad21f3c2d58e9d0d5e01dc2318e55256e1ada082c19f0831030e0618005004a045c0a08105086601b2082c0c3000a04140a08025062a178c1d9811723ee16ac11681dd0cbe1004402875d05220b2ca2082a28283030c0028805004a1f4c18a81051b2e193436885ab0de21a32082c0c3000a009418a82a9020a04fc0a04105804a47dc0828025062a030c00282a90766045c0368169176208c403994ac82d319740fe41519cfa4392082c0c3049639f432f80048187030c0128293018600e42f787d3071e31d42128025062a0eb4036855f10123d0c12689db102e0f3c74794a31bc1030e061880f00720094082948d107e17bc7f18f15039618bc4b7896d198a31347c98d25020e319c8564105820a009418a83ad02d234240a84295989a3ac20a8c16b007215d42f7881302a227840838cc51f2600e20a8c16b0fa6319c1b083931d6227844ed89e511d625cc0a84169804a05a440782951ace1f2440487d3062a1bdc2d58e1710f50a566d6802510121f4c18a8f431cfa365c0b18713079905a640785b100490416407802519da030c01286eb0da216ac34640c3804a04fc0128f69004a0c543e981690dbe030c40490cf0caa3702061c0390186041475889e512e6276c4f088eb004a1f4c0b486df1c2e47dc2ba83ad02a3246c5b085ef02a2157c12641518bde05446ea8aa082a317bc1f1868f15220a545608b1f0abe054214ac5ef041a081c5628a9f038e23da102c31510121ab20b4c025101e1632082d2c70049030e012872505aa05aa04dd1f7004b026c1d68105000a00d40618025160e05a4568877d06d505a601282050fa6026c0b4880906660a5418a8389226e33dc7dc87f523150dae0028035160e283c01c8d190d4900960828005018610943e9809b02d2202401a88a10e020a5401c869b0caa00943c58bd91b1e1b7c5688e470d620bdc9bc904b0e321c945b389db083e34644f94025884a001401a8abd16160dac1c48ad117b60094582436b8dca10943e99540840b0e548248395020a1f4c61e8201800a00d476040c3813605a44048105000a00d414a831515e6080406188391d8108060828005006a2bcc1c790490fa60414002803515e60e3c63a809b02d220244508039075a02946f083cf1a3209344ed881682d30eb404d8295020a001401a88a116122af450780391a3240540b4815115a22f648054169806a093457989db1f1617220a8c77b1a4a0dac4ed891b0f0a08142de85bb152208fc0a884d70402233a082c52b013622842f183b3022e00e408281691da611845858afd11e633e456d446196ee17aca4690ad0efa1eba199c57312cd05a6082809b0bc6201418a87d30d5a19542b98627206e201418a8e470d62029c24f8169019a0f1c0de840303b1093e08b896f198a0f2477241058dca093c32e81050fde0ccc2604105849e196c32e87c9100a0ecc04d83151f560434082846129460f1c201810d01363bc41e78295049e1f2432e865b076611ac08b8fab020a118408385e91142178c01c84671226174c738809f0b45119e08b8945113a1fac3be94ce88c30434402831501a6064c5b78ef10c3a0efc5d4871c849f0a5404d8805062a1f4c3e7857308c20d843f7810d100a0c541b38a09049e2dbc14b8bca88c3026c2b98117019a119c2308333072a1fcc96e87ef1f72131408680950bad) (q (ReplayFast.packedGroup 6 0x348a165c2cb087105c640481708baf1bbca8340819a0202022e9c5570be510d636084348b8f0e645ca45b18056208a009c6ed0025057607a815c8997113463f400180022a3a263c655014d11260178a6a842300b41084427aa02105a1fdc07707f50fc63ec839487770e1c3c9431baabe19b2098c31b026109ae2d6826a869720048ca434790121dd205dc64d01750c2e3ea8e4685db0e1498d42d38dea522a154c6fb20650a9e4048d8e84ef20243ca4241873a217a03dc29900f507f618d82a883af1d6415341b592ae05d20cbc87f0871063695f839282971934a8d4149a97a0e3a0a2d49106d504cea328394822b297420b40eba5ae0f22054d29f0729026e4eb8438812b2d041c9408b832e10ea036cf8f06d205241b7806d1b2a2be2036c14906de3e3c03686fb211901b67c7814906de0dd455283690266090411e806d020e04546e891c7093a014434d908d0a9a131c0a5848111ca30b457b406d82920dbc846806d02920dbc7c78375154a01441b480951f0216b45798133047a153404585b10bfe026c23784c70926352c1a5894f065e312a04dc5b10bfe155471386a10ae1022e2a6836f06ea2a940288369011635f457b809b0902122c26080f52a0e0d840da80eb0f7e1be2045c369012a3e042d68af30aaa272c4e48c0f18e2352c24984c708de26042c185e9026e03541928039028a22ec40181d7031a19041dd8afa80db04cc7c78241011605241b7908d1f1e04cc11e814906de0dd4552806d015207f44e540a99afa1f640548af683fb16c41b48c4d12aa02d45708315068e0d8401c85db0f76157c40b82ed0b7904ce0a4836f1f1e0dd4552836906ba07f4819805104ee1a6c08381151ba215340a588e513a604cc6be8af68267014410c91c7093a04ca0a5d06f029616b457941fd80a22bf498a8b45012e22e44e4810718e241bc2d38af3092616b478341499f1e0da4567837b15423654a4881491e39073e2f3803880db3e3c1b4836f06ea2a9408a806d1a862be2036c69b06de0dd4552811501263e3c1b4806d0b5a2bcc2aa81cf15ee18e46be89e9139600e47cf8ae10f062bec26082d2839f1bbc3c18afb132a122c3778d690432265432781152a0e073c0dac48101d63b12036c6fb2066014403681b515ee35f44e489d318e225cc0a585430a9a18cc00c81bf022a0c2c0de414b80a21bec0fe84cb012a124c7038f8082932b3c1b48f8f029252440a580510df606d49ee880507e22b5413789cb1392274c6078c7112e61e0c56c874f084e2b4422481fd099a025423f8f810f2a471a224c8050a86153c31692b11d85109e2ba89e91a961fa401c84930bd237f463443f187e238f20a5ce3d0b5a2b442aa8acf1f1e1bec819836910024f741f88ad504de1b044f489cb139200e46078c7120de041c169865d0cb605bc0a5844885a70c543a78801292e00640b68bc506c22e3416943f18e9e200402886fb0c9e35a44ca8539043212049589507238e20bc07581990289052656785b1029216b41f8414982924f721f8d2ed15a105262e38809159e16c47c780510df60da40da92ed15a2109c21681491be2196c13883f10071052640480f506d239f48e3814901de490a2e3cad90f065242080c6e3020232c22d9c71f091a16b4a608f330edd16c656f839506de2c022d7c783079116ae0e5837b0c664614218458d86be0e0c1c581a0800b001479a4359800a0d622a5c005222914ae0028bee80ab001402a44f3800a1f42264c00514c10ba600282e8898b00145bf44bf800a23c225dc0051e790cc60028330892b0014a21447d800a3832235c005279911a600293c088cf00146ba4463800a4ef2230c005266d02660028098888f001485d43ab800a0eaa21dc005159110e60028a268867001457f4411800a21021e8c0050b650f260028b308767001459a43a7800a20ea1d0c00510790e560028b3887270014586438f800a2b721c4c00515650dae0028b2a868b00145914341800a1bfa167c0050d7d03460028b39161a17fc513824f083a105c068803905aa0f94167807509f613a4451935f10ca2caa199c41f10f10b562aa85ff102e37c44f089db0396070c4a28cc517d616042d190d914c50b3e0028425282e3832068c5550bfe1c043c5841f01a227cc4ed896b1bce205a068c0050bfe107420b83151cfa20242aa8a270f0e1c2c3c6884911122c8c068864f0e9a205c0b89208859700bc50b8a1b141e1b0492d42718bde2b7a137c7dd1afa0dbc56a424f87ce07246f8424d8e860a54a6a896d2209091e7c9855f0172432c471891d0b7908b60028b3915e22c941e88aca84033d3497b41fd8df653920fbc31d087105c638d807b0e31053642b89b08297507c2f4925b1b4e11bc06a814b186a0c74069414ba83e171c2cf8493110a11f40694117800a397c59c40f1852e2802065c671048d02a60028aff0d7a0e446ca8af90d8a2bf41c88d9515f2130404d8481091603d41b087bf2a0e03ac0ae409b932a3db2036c0511b2a40cc04d823d00da3e040a584c1012a073c91a854f2a0d01b608a806c8137014413b835d265a0864036c0a91d56471a01bc5ad08d100d66808d98804b211c2234005800a00940fe8035004a36fc1a24025804a00d43e986fd1d4a2fb41004025806a0e3c966802514a24c7c1674025806a009401b87d30342) (ReplayFast.packedGroup 6 0x5d495e8ca4819b1f2418f8395071210e41c983d1019a1b5c5ef88d112da3b2a066cf6b0e4a1f2467280530f7e33dc06684810dda3dc2411c72505fe20741c187b50872051c029880307263dac4118ca525d205dc62a828529e22f0420b955712820c1c2258a5a90470f44376881f8a9e3bb2401c383100520761c185ef0bfe0e4c2b488039ef63294247859b18d63872147c7e50e460e5437f80c5068a0f241c78301082e200c14785ef0bfe0e4c4058f57100f27b43d7428f90061c8c1c78301082e1f941ca86ff071210943db80c5068a0f2414788071a660e4c4058f57101b27b4002480b8ad23b9c5a948078872201a401c723071e1f941ca83890f6e03141a283c9087217a440183930b16201e607894512da278469c886e900717a41c78301082e0e2421282ff0e4a0a3c3fdc60d0c224adc7ab8079078a0ae4146813d02dd0a3e182830306020e5439b87b708721fec14785bb12aa25b469c8b928fcb1f0c39183950dfe03141a28803071e25443f248038f860f241ca87370dfe0e243db80c5068a10e4392830106060c1420b86bf0bde1fec14785bb12ba25146998e1d07251fee1ca87b70a32276c48d92528fcb03141a282ff07060d3410f82850e460e5437f83c908721fec20b8309060e1f940bb95571782112c45f47e58f861f923fdc7c318aa1f9629c8ca48e470bfc062834507921c9424a841706020e3c20487230fca20c43fbc8370feb1dec1d947e58f7607ac10f9293070634046ab91c527da33da391c495082e0c041c783b90779125640283f9105620dc1de419d82de173c32887ce818b1c9433084950e46067420b8805018a20dc7664665878a39546d284411d7a4b420a9c61300f103160ce8661092a1c941e487310e66054c06286648127024c0a083c4818b0bfc20b866107921f943fa838f20da0ffc1c38843138e064c1a6834f227605040f783bb012603140b986128feb10cc3db8439083e1e1443c88a32936303c4b68f788fcb10cc20f85750f6e0bfc20b866108720e243c6838f1b1225d43c288bc8f1b0ffc42189c729ea0d3c1a9838522751d665338d7a8ccb054c1e486650bd6155c31d88d912ba494a332c66102a60f2439184950e661cc431d84390e4a155446c896f0cca10cc20f8f7902551c1e41b8d2e833b1c941e487310e66198424a872302a6067431d80050faa1c1c1c7855511c623948378107083a30fc21947078e661cc431d84390f0a15543ff8c1d2936243a332c83707c31b4441588290c26308a1ebc37107110ee641b8664833b0f240ce800486c71804986419d8cc218ec3c987d506020e3c3db82ff0aea10e441b8409050a0e0c0f58665106223ec36885e9033a1d6430e894f00ee49dc849836282a71984391849507921c941c983e1106e314c4028417077220c473282f302a60c041eb41538cc21c8c1f08393092a20dc39283c9077220c473282f302a60f5e1c783830881054e3308723092a0f841e483b90726314c40284170e661cc421c815307ae1e144874153906e1c9441885e918a6201420b86d10e661cc421c87850e0e1e34aa3815287730e4c6298805082e1b44399873108720f3c204838f06021e14383815311fa24743f2415382a60ee23f2c7850e661cc43c685f1121d0f86330849507260f843f287748fe7122477d47ef8bba51c401c47eda0aa370c9e985e08fd716b464347d3862a1f4a3f2c3150c1e15a436887d3800a513c32c865702de1f4675f8f4d0bc11ec618a83ff14c91ebe3c1836a838707240e18b3c87c30f2439987310e4e0f8438284330872107c51c88a30be207242df895512da12d21f0c3c90e0a001433084950f26105c21987230e661cc43938439029e107c4e38a39071e040446d88a30be207241f0817b0abe16ec4ae896111d621843cacdb5120104061c78369088e040421d4793875a1dd23c6c7850e0a16fc0a9c15502a62cf23bac4330ebb107420b475992aa1d6426b85ba8eb325544ac911b060e28fa391c3c907661c9c1a2471399b63752384c6590cae0c341c391c725de0a8a37fc3c90e520eca37ec39516862c3a37ccd95156d1bde2af89cb0e121cd414a46f3863e0dd408a80b515691bc663885551b4e2fac930897511790a8e32682a288370c3420d46eb8faa1502372c55516f9000e18180028dbf1edc2dd424f8c0a093a2a8c6d70aa1094e3da82528be720242f9417184ee05c2040cf3101010c6e328831a8c43201466145b58b6a1882313c5b5101918762da861c804316d4010401f8b6a007a0b9c5b502e515ce2da857289ef16d427b44f98b6a13e22f2c5b50c4d00e62f280388bbb177401c45e18bc200e20b7c16f007105960b280388c1b183401c46118c2200e230ac615007117462e8803882c3058401c45cb8b9600e20b3c167007105b60b680388bab175401c45cf8b9e00e22e6c5cd0071183e307803889cb139401c46138c2600e2277c4ef00711386270803889e313c401c44e989d200e236cd41f007115a62b480388da3200c01c46bf901600e235bc80700711abe3c582ce8d5300ac54946a78bea2d42126c6030499027e2af809e8007000c53f45518e9a1542239d04108e50be61c682f88d1b203c7b2468b9422295a109c6fb042519b637086a88cbf0dbc73a461b871a1ec22f9c6552925179ea8984168bc751dc1ca45db900a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd635b8719054e1f9627480788fa7522431642c78cea19f431f82af042109ee02886fb045e0b1c13d432d99223134196476389e200e2221c76f03a60fdc221476189de1c623acc5ef025d1d2e27485dc8e6f103408846e58d8a1b9239ac16700711ca62af9261234a2fa468b4713827e0da41be897715591c1e18f837301151c0e1ba8f14806f1bd409f8051006d1bfe95883c685d71bbc17587a88dbb1afc0b785e08d0f1b5c32687d51136545494194f28c4b1f5498445cb870e219a2c2c245004d02c605885848a9311bc4c24413905e104c2cd42199baa10ca066c53919964d32063c5bb204218ba062c0c5018e0f240668393000a15241c78219068a1c942e5846f1c45172e2aa85ca84330d1439285e90bfe17ac1ca86d1105e20a42048411205a087c10c45b5861e20141ff906d078e1d840c9861c8a930f243fa80c50792031c06685b50c4a105c21d878b072615541ab8687128225ac473949b0a9218b485e852c8a931e2c21c87250bd217fc1ca85490e0e27d421946878e0622ea312ca750b6b03141a280050c9a1c9436e85b50dfe0e5434886870866104431288050eb91a1e23280048c431204088847183a611c22e5c7031c6516d60628345000a14d6326889a84871b74326824305d6187c3d584a70d2113d62e5816f23f6194459d92b088bf1bbc24386bf09ea059c0b7865108be1a442eb851f0bb913d637785e1039e1854309845f09ea01e429a82f10ec5146e35f88b51056184c95845138ca23c1210ec48b09024ba401f8ca483df40b436b821d03de4b8c03c815f0785121e3298e66883319442438690835704fc872419d8d7e1f4a0bbc6ef02ed052e2b4944e818f031c066c0c5068a04fc00240c783560e240668433018e10ec1bb81cb018a0e4c0a5838f0342038c20c819d0a12143c2868cdc88330ac4159928b193a0cf20cec19d0f1610cc78c87b7087215243008d88833b10cc78c8395082e1edc392874b08c1052e06680c5068a052c37f84110a360e520a5c0c5068a06ac1c980cd08660e240e587b70e4a052c10f80050c9a1b5c348846f033a0e541d085ff0f4e15fc2a18ca6833b1edc0ce85eb0da2086636c8e30833b1c4c2bf414b818a0d140d580cd0f6e0f243768393086610e439286990d2611bc3de814b072a10cc20e8759082d052e39b87350bfe0672063c1ab0712033421987b7018a0d141e484390e4a052c37f87370e6a1bbc06383931e3217fc1c782250d3211bc0cec57f181e25144b689e11a9e2922063c0c5068a052c37f86ef0e4a144c0638177844a33943438698818f03141a2814b0dfe144c37780cd101e094421981ab07121edc17f83c90e4a0e3c23e8303060a0db46468219044605dc20c8079091e1a443de87c3078e031c2da819c82ef05d439a87370e520e240e5843902ee2f0443a88bf11be112c48080f302c6244c0698cc51715144e20b8301195a0e3a0a5c0cd018a0d1439283950296144c20b8301071e08947988d0127f22e249888efa8a2718842088c8d0792088c73291fb100e4ac20a5c0c5072a033421981ab0712072c3db834508721c941c9814b071e0c041b680e3082e144c0ff874b08c247ec3c583cf25620cf427d88ef19263074488949b251615220a9c61502a5144e1c78393071210cc28992b123f61d2e2f48d888a27362440285e90bd6118437786990d26121428987c90ca605bc01c414b818a0d14392814b000906ae0d58393019a03141a287250e3e16b424686ff0822225c1ca86211bd231cc231472b94ee1b2a1e6c16f0799146e3d187748357046c28d81ab071e03141ca80cd08660d141e48725083a1dec20b83b3000a0c6c365906d0dae1d820d5c0c5072a03342198345079210e43928dcb03561cac1d983570e96107c296474b860a0c0420b872d100a18b42f4882f2562001432685388e5b1edc4b7896b198a2fac930845c86af1424287850d06ad1cae396872b114506ae06681ab0865168e5f583328a9301944d3874a8a37033421983c90872093c0d58bc0892b152431641ab95160f22066c0c5068a033428d8495082e06ac1ca83930bfe0c041c7838d0612046c3db87b51db6253c4b684211a9e11763db8a630b4506ae20b8301071e0e3418383090726046c21c8409252607ac36580d5043e117422588cf112206ac36c84e50c261c8e36887ee83571edc2f58da7128231c448d906f0b7a06ac0874495819a03141a283c90e4a125439183950dfe1e0c1b589c30faa19349b247238d7e0fe43fb882a892b1c9424a851b072617ac066811b0f6e1ed41e48439072a1ca4059894f12da091c8378d4f24c2298a28dc0cd018a0d1439287230ff6146c8fd87e48a3703141a280cd0e461fec1fc92b70a360e523fdc2ff082e0c041c6838f22c603ec974924d091e342a391c0cd05fe03141a287250e46183c306880d0d7e1fea406c41723a20c041c74723819a03141a287250e46105c180838f1a020c6c1ca8e1d0dfd1c8e06680c5068a1c943918c830fcb0e5438f86fe8e470f242da877b100a314c1d945b5832603141a283950b6a146e40686fe851f1f0c70e40cd884a0bfc062834507921c9439183950dfe1f941478383103a17a428d80cd1c621eba28dc3831ef6329428d8e1d0cff0e0c635867f086e0a1240ec383072a109417f8725103a208c3e480cd1ef6) (ReplayFast.packedGroup 6 0x126c3518958815b02b427c85e5193e10443a780211cfa0c5406192db2562100c4128183037a0772056c0cf068a0f24010838f086610e440283ad083e00141de8785117a22a418a944f0cae196444980ff015a157c27b894f01f31f547728f930926041c087814306c2046c1d540cf851e008403685e50b1e327c067841101f2063c3a791fb2562100c0dec4890a9e07640de859a8b1f1f744e48c71139625541d685930b1d13de4aa913909ee27622c9cc7112aa157c772926117d622a45e98455234a1a6c35191290ffa44e411b4455801a11544ec458f95b21e0c3c2855f0e5200342c745918c7208da2c7c4d713b10a3e18a80fe81f320142d687eb0b2e4ac407c828e81ff13e430788050042163c958840309121fac2cd8ee701fe1f422c7c60f100a0a3c2c4c167078d13e63078805193e10443a791fb09be4ac227bc4d7119d100631782810c15033e7328401019d138632d8dd889bf13a44118038876f0e446ca43179cfa0ef217dc64d289d06f6400882f08064ac4773859122322f3c2ed84e303790ae62b481751f260c5c0a8418f831e165c0dace7d02e9063e773818f0336100407f81dc831f52b4a28807303b900d617d859a804300d477d861706ee00d477d86170d3e0ffc0c78021036a0ae45058af7154a2b843ee84210abe272c4e48c6d17d6255463888bd1dca3e4c084800112e2115445d83b70b850ae60da80351df613ec1ff83cf031e00843ee89cb1392274c4ea895518e225cc43087d709be1c0415c44dfa8d6103c37087650b5506d601a8efb0912185c1ff86d10ad2166c3f784e909ca02340da946a85730ae41cfc5331dc90d2e30b86d10ad208ec1cf85968573107c20e88bd12623e4c0848a6e847715a42708596806b00840c784df1a0200d4400830d0b121ab473292d529f6272c4aa87e31042183c2f484110abe16ec267871d06960ae43de823a89bf00d4400882f0e9e10443f144a9980219f20fec7791e3d00d668280351cca183c2f481fd031e0084186926d29d61f744e48c711dca12a426f946b09261f0c3dd8f63081d12a68f1841109f251ac37089d312e61f4a01ac1fd09ee00d43e187c50f7620142cb859b09523d8ca35403583fa13dc01a818f105e1e643928767061a0d4c1a781ff070a51f493b81f1114e377c9508d9b225113de01a8411105a20c43e287c71d12166c1a984892a490bee01c90550bc10a3e41682fb105d07f60c78021006a13dc3078e650c2e16242c9858f25aa014c14781fd0fba2724638946b0dc238b477241fd831e00d427b85e90c1e399496a86170b12164c2c78053051e008440281fd011a13e43f086bd0fda4a8227cc9cb12aa0d062af85bd029e36aa147c30d1f120d043ea81910f9e20142074035806a0a3c20844f781fa12bc2078c8f105e362c368946b0f8a1f0c3709365263e014c27b8849202e023227bc4f92a6a13da3f6d4b91092153427b44af900a12bc83644e18da215a43f787ed0b29137e40289f6881f420c20e93f1201106d63ea8bd68103347c040418f8866138468283890866072c20788010fc61c0421c84110e9e063c41783450bd2183c73281b525aa2a1c21d836b0c721b0c2af841f0c5e25bc4b58cc500de091c20e806104b5103e26f84331cca103c682838903960f2430785e90abe107c31780c712de135c26a8cc51dca1e0c5e1469f9df60ffc7988769091e1a7c64a859a89bf0ef421984df09c30ffc3ae44df851e10cc18684df191e03f41a9834f070a44ec20e8843082d137e219906d0eb90a3e3af828f031d0e7e27487ee84773d0c11d8352844313a401c418f8ebe34047988a9501020e7c417807500ee0d2475c40218042063c44189df0442185c03a880507fe42c4257c82d05f7323c208402186d2063c44189df061a088430b87b10fe6225c244859500ae01d40ec807709c20d749bb8361098208f43dd808d00423344236841105f612bc2588b7b1059008603a84e509be00842f281bd837a0062270c075020e37bc44286d10fde13840c085e0912f0c347464885910a22461bd87d6910b2bdc57c8c891f25220e110861706ef03ec2448c5c8443063c18683691df634141a7834d01fa01e411089de831f10cc1bb818e8f631efc3d843778e560e241bb843b286608947d48c6b01fa3dcc77d418f86d2063c21947f3869e1fcc2cd47b198ee05d20c7c30d083a105c40283ff0f6236ac421834f069a02940c7913b198e4c74a56800490ff1f343df823d19e121ee125853690ef0314597831f0e4a29d4a528ac508c229a42f4878113a625cc3c786310352242a3dcc6910d2e1af40ff87b890cf1edc1db85bc80b301641e3485f8da201d45b786550b89212e4e48785121631c4930484988fe3382305c60b10aa2592423c4ef0bb9008e011831d0faa092c1af8367071a046200fcb5707e60f0c00f86be908302841ca483f8c9e197494344d98e1e1e1426c42738df609ca41ed55f25860232189c7cb0cba196c189483b8d6e1c6241cc6b709d21c82413c5f52225208e0b3881d1d0205ba40ec6b709e207ea1e5c1b90f96196c0b783ca8fcb1df41b545c589d21c620dcc29127b617442e24161837205842ee93e30fc9203630085fd07de2154481480784ea195435b82770e3213bc27884e900324adc0fb47fb9dde18147e847618caa1d823fbc7e50e31)) (q (ReplayFast.packedGroup 6 0x434014838f04b600a41d9877d06d619543c080070866107420f8417062a0aec1c985eb0aaa362404f8a6c85773d4c400823708061622086c25b0052001c219841108260ecc3be836b10022a1c1868573083a105c98f878d25b612bc1c3822b0eb646ba014c25b082200a4400875510522f740cf864f0e361c6415d8ba900f100a6014810d291909fe2ad949a821b001c014827f00da0b3c3ed89cb1922302476090ad021a1df415e8b1c821b00a40038ec104b610445908b2913d252c4576810d0c2a184c9588ef084ff00a4167825b0822001c76090c70bd21f644e989731a9e151a014c25b082200a412ec6db18c100a613f8afd0f02001c5798af70d921f644e98973139231c44e88c631396303c12d869b082215546a58f8309262144119824515760d5c0368acf2132083412c825d24c20b6401443578aaa1f644e98973139231c486384130bd249840508feb14d909fe1e0835704b6195420880070f02165c2a3806d04fd126e017802b005a48e4501427f8caa165c3ec89c918e21a6c400827f0f3610742498ae71b423d4c18a85ab0db208dc30a840302ce1cd476c883084ff1f644e58c0f18de274c4b9878104fe1cf424d427f8fb2272c4e48c7119221e0420f8857125a15546a5827f2349151e3ec89cb12aa431c20985e9083e1074050851ba23629cc11f4413a18e18543098efb1de10f06003818d160a0d5c12d84110f02283c32a87d9139627444e9841d1922324c4aa89b712e62b8c3ea831523822af41e08ad10e2e197c209849b8e761e3c0e18632882735bc2a38e950666247a1e0c801218e29f41ff85e91cfa154c8ef86d886af001c5858a2304b619543808411101e4eac20e8aed0b2e1f641e089d11392274c392835718c631c44b984af1a963de4036849314be214415882ad0466091412c8ac687832c2c5908a230d361f644e589d11392274c6488c0f18c631c44b98f951a962fa47bc849310a208cc1228ac706f23d2c4528929093609fe13f8b9684b70ef4872825b081d0af63648c911926197c607841f0f02394445e89531366526a12dc3ad08221c742098557057a22d43d185e904b50af638e84130aae0eb420883c10bd20af4257825b80da1f748529077184e272484180e5083e096a257c80507fe20aa15ec3c11d12148c15e44138822104c45a851b0c2a317a209c80508220f0430a8613256220ac15ec0792562201415e8dea87831c742088007095e41b441883cf256213ec833806d0fba272484190a51396324c3478c0f1922104c2aa90990ef22cbc32f83c08ef31ccc3b1c5a3114512be38e80070e4a3a24257908320ce104e03690a50fba274c64589cb1926303c2098251076e4ffc5279499156112be1ff84ae8e3b001c80a46dd9922303c4ac93970cf51ace4548955192644e436080a316aa1154047469f860a11249cb86788cfb0de489146598d72228a0a2c7dd04de0512329c4e50a49185e7a88ad48c172c2431d8b048bef0da436d864d1b2a3e3c4ef95550d9601d408845e58faa0c2c35880a7093e34522edc41d15c5170e1ff8fa88b57155c3ee877d139627245a189551266107c27c4597a382152a2c9c80116de08dc03b8a948a0310cc1b684470b260e2205ec9b5117a02f449885008b270edc21d4591a4c2242a2c7c50d0a1e260227cc85708aa22da27bcb2f27562b6c576863b06022df2276c4751701104e2a58331082610a63bd83c88827500c7c790f513963244649877b15f62c7c56c8ac51c5e197c538820d12d211d43da863f0b620ce21e0c933083e468218bc843263e44ec533834c851f1f343b180f48477059c03c423790022dbc3fb41d982ce51420a6c14d0f11030e36880c281c317dc07040c38db23802056c6d90db9001e05680070eaa2e3c3278e1d0821001e00383c9000e02b409f87ae8043193c3aa82771ea605d4732864f0eaa47ec1e792b1091e166c06a87b8800f008403680ad046e2b3c0ec8ae1060229d4061848d027e001c61483cf04ce51aa11bc0ad004208dc3af81d9091a387438f8c8d0f861f2420985e9000e06846dd8aa283b3076405682370ebe00840368805091a38743768c8d0f921f2c32987dd1396324c1e0800705f9023e181808e83b302b411b80210ebe076470e864f27dd08de0ec80ad08222e3c87241d9827e02b207fc2070e21033e2768848815b02b401080cf0eea030e2b481750f9a1efc03680c30fba06844e48c711f2608f474540cf819e10cc056875c819f008403680ad0fba272c4e48c9318e2033c9ee8be728ce03fc570830108423b942af8be912b222a431c8bd304fd03fe4aa841d083e3b942af8be9227211542c88728819f008403687dd1396324c05689c90da2183c9ee8be718e2274c4b980ff101e519c0de9469282218e43a7881d105e0f3c067878715c20c0448a944b1cb2334c2b18207119d033e3be8575083e1e1c06788a9023616b444990c50b2e08dc0ed80ee837b0a4c07a818f89e2212207fc60f004215d4407823b201216b4a35877b0f0a033c57090830342050c7048f40819f10741998aa31272258c0e58281075102b605681751cfa00841d680ad01860f243d78021075a02b406181750f7e1f2412583170dc21aca061c56902ea076c3df855300da1f744e589c912aa31c45f592611dca3e4c45e88a908aa10a44678bd30172) (q (ReplayFast.packedGroup 6 0x504ca3a4235816e1d3c05c881d01ea0a4c36c84f309263682086c74f1002195454387190baa1734061c801152a01d408687c90b2502e63a788010caa3ebc38c81a109d22a1c2e68a94816f1d3c4008823016e184c27484df0c461b6205bc31510021bfa057c801021a178430a8078802318e436087dd13961e1c7288b7d136622f2005c01107921ebc0088007072602bc2f58557086600a4005875f01720e3c6c483c9130a11bc2bf8941123616ec26a80b681730f243d7875f0dae19342da875c815f004421980af0eb9010e2fe8042815f00441e48029001609743d74011815e0044014800b0ebe001ca7385eb01721f742fb946a8173155c4e58c0f0afe1524a3540af875a004405780b901862bec59382098bd61c2c20f805d023e25b44e592ea823f155c6078208818717ac3c18af90f0a107c1d588bd0fba010402e89cb0ade1dfa05cc011015e155c402802900161d7c00386d70c9a26142da846f00da1f744e58c0f0afe17a424840af800e402c18a88050052002c3af86d70c9a261418586868023004480483ad0022001c5848afb143e00a4005875f04ba2c9c057806d15b21f745a18dcb1396272424c8497192631c45d1811f117a22a456288d3011e27d4143823512a502be83685e90c2636ec2e58aae802302bc05c80c3001651ac3d986370da200a43af87d5150a261400881ff08de01b43ee89cb181e324c2bf85e9105e0f3c8a293dc815f02e432080290016097450d8af90c8e19243da80c305fe01b456b87dd221e372c4e589c9192624cc20f800112a6298c1ef80ae84bb1b4412e411f8dda1b443af8487023e1b6493884f50c56153429e87ab00720bc40a942d98c2620ba05cc0c30016001c16c831700da35cc3ee89cb181e31bc4e48c710f06107c25c8ad70f0a47245a180b914c622f418180e315050c5e00580c305b251ac17fc0c30052002c3af85c320da17a430a86130b9601e44ef82270fba48444e580d5181e369a16cc6d10052001c3ea8a850c9a004403687dd1392097416c855527d50b6620e8cc909e5097632686d7289e095e66c86d8823f1d7c22f86ef090e1b62061c0070016447c0038af30da200a43ea8a850dae19340ff801100da2b443ee89cb1392324c6388d4d15c6513c2a986d911d23672008c21f0185002e00580050016001c1c98555001613241e480c50d360d140038393086600a43c5825d071e00444a79261083a1e1420b831506c2046c53640118866372c21c8c91181e324c4ac91390dba3e541828475023e11240088853117e233c33b8997118a1b5422382d714f608e42be80e323d61cb412b86bb17d6231a12ec0070866107418b841684171ccc6ad8676828b324412e86b9181e18ec728898912b20c14224858306564dd207cc63b0e66082a005c007001603e40a28af315ee27a447082ff15f1051607c800b000e051458283c1163d051607c800b000e0514200846913d21f7416c8b26880303e4003800b028a0f063ee83ab8bd6155c20f841d0f0a10b411f862f00ba25bc4b68945041325542c0856f2235051693a900b157a371c1db8aa681f3002c014878b000e272c4e9895512e603e45798afb026e174c31684fd0a5903e600589cb12aa303c003841f083a03e45828b1f0bd6155c3c2851b0b0103e64e4800b083e00a43c5800701f22c242ab85eb13d227ca07cc9cb12aa00a43c58a8b0f0a24e407c85d313a625cc2f5849481f3272420f878510e622543c1863b083a31c44e58029000e2c1c5718317062a2b442af921d01f1002e0059069001608246e387d9028a4a8429d8029155a0eec3b2861320da51aa104c00b22522724005800700521e2c6ef900b04122c9c4e9897318e2272c6078bd50aaa542c7ca83a9883e0ea44ac420993a625cc4e489cb0f0a1e0c20f8c71181e12e42aa83c08017002c57b820911c20bfe3ee82d9157508260058af715f618ec0038af3141600a43c589cb1392274c4b98785021f31c4607855524c241bc6a589591f2a22f44858309060e298c541852d023a18ca005c6d1021e1f540058dc70fba2aac1b4806d0e120c343e780598dd61b62005c059021e2c7c0148007083a107c5738785062e2b5403689c9083a2b9c18a89d312e63de463889cb1926285c1d5879b20de046c2498a630286002c72d8ac10412254a087c6d10faa043c3ee836900da0c3437586d90f9e1c2444b89de821f01644e4869b00521e2c087841f12660532087c9cb181e274c4b98f79139210746388c910052001c31d841f0f0a28e44398895080201b408783ab05fe4722087c63b023641bc8e480b9021d0eae4e48c7106c31f548378d4b020e124c1b081430755100631d8c6f263e0c5c55c93a30d9a3e543bc88a30417082c33b43c192b23e541d4c0b914c6072c1abc52d0c6501660038b09000e2c1402c92750fba0b6455e4059800e2c14014878b101e272c4e489d313aa32446498c7112e6218420e841f15c61e1451c88731272258c44a831700b201b41ab4059862a1f54368880f0d9a0ea455e84fb048a4ac402c435795a228e446d8785141e1a6c3c586b906ae43142498143157a1c5c229937500c2132a1abc1cb141a10040c581890f290c5e18a83ff062d0b661b4889700d909766c1865884b71b44960935302a5043640086130e9500a6014846b04b6104412e8029068a) (ReplayFast.packedGroup 6 0x1094407877b0cd62b142d08db5041a1ed46098b71101906f60608017000e06f4872421586ea2aba0dec033176e428c0de8375293106f636487d908421e044e58c93181e324424d90151f0a08540a28aae802f030436487d91396324c6078c911392001c4008017023e068424d812307f2320c18a8e8f1ad606f403d828704fe3b02143c80102ce05bc5b781fa8247047c9fa942d15722a8c5668dd301c6048a0dec8011392001c1fc8c83062a0a1c13f81bd154d0a1e0b38286837b001c18a89c90f02195463884251216306c15d4017800e030436487d9139206f42328017022a094c855837506022ab431c86e484a72a9c1ba8ad0802f030400386c90fb227240de89cb192211946048016842b0c047c280e322ee0f5448b40178d921f643c089cb181e1194649877d215a3b0417f8915155a0c040718e51136634cc00b825316f906f6400800707f20c5410a827f0095030606090850182001c0de81a115ce0b8e6418ee705ad06f606082ef20c9030617180c1037a047ca5281a127ea3cba0dec0c105de4392060c0c106d2047c6ca8703215503061718b4b139231c406081a1154641f40b2c781000e10944858c1b0ad206f2060c2e30aea001c17782ff2a7a2d2c4e48781084221e448a86c91396274c4b98c7112423244649849b215a0c046aa8a810182114427540c1992219d40b287b301ae432c06043178ad2183c23f84f10e46166a0e3c781084221e4364877d038e2ab217fc78120c610948ed858501ea3ee40d1890a85df119400342e3800e0fe464183151dce3acc6b582d705c60da408f8bfd27c6399414e846110fe1dc4244859a85c7001c6418ee705ae0b8c5a589c918e20ae48729569000e2014212944f0c6e428c3bd887714e10b8e003803321c90b5e18a800719060fe474792db02ea3994a56859b08fe058a143cb6f100a001c32a84610c2606e403c40c1821203020e3cc71038e157c7c98a8118da04240008f3702c909fe2ab85eb12bd048e60987b5024629c212ec805000e0c3c5b692db29ea042a121cc1b121508d6106905f299a3a520e7c4f1039d086642385e102da006210ac21503b3001c1fc8219295a076436c4215800e0fe440086150c262dbc03c829105de08541e54219800e0fe4400882f295a1cd42788715063a35aa0c7c569031d07963e0831d093e35220b2c9710ce9047e7a2808a81732c145848ad100964db2057c42524c2242c8ed8a7481372c2c5a1910f0a6606bc0a640838aaa2b42031d0230c8a2562014c5b10672199c21e400b861a0e149ef4007800e00a4005809b017202bc219839300c60d1420e84170c9e1d3c0b281e480c70e3c21c88010f161d7418a83ad0bd6155c20f811f122225b46a7862f0c5a0ccc217852d00c60b8c4a0895f085a020a08fcc0f216e303c2ab857f08ea44e4427811e815f001c05c806d0fba026c014800b0e9e1c043c580af0c9e05940f294e7041317ac06341e590020c540b886fe82cb193c29c40af80da1f74380878b015e2bcc09b80c6815f1f744e989731396255464987010f16107c20e80af15a22c140b28d4f1b7618bc11f814d039210ac02e88890d8218e40f287b728f20cda0f2c5bd11962df20b2c78b0e021f7420e80af160a2b4450789d312e6272c4aa8c930be217b40b287b70b7216dc05181e5114a000c72e823e82cb17b42f887dd083a1e2c38080af160a2b44507841f13aa21844e889911396324c0b28b0716d61b043c3870b16fa2224452830513520f7c35982d728b905963ee89c90e021e2c34d8beb029902e605c84330eba026c00380b90726155c2f5830d001620041ff895f128225ac2c0821901aa556c1c440b9813600a4005874f0e021e2c00380b915e604dc06387d90fba1af40b28af70c9e1d0434889f120da147c2e5416593d2238457c8faf1575031e2ab89cb1392274c27e8c0f12aa27cc4b980430afe16ec3c3844f137102e605c83790136002c38080290f16001c0b2841d0bd6155c20f8209085a053429880c6815f17ac2ab89c909fa02ba0b2c74f02ca2af46598faf160a05e66be8b068173026c014800b0e9e1c043c580070fba272420f81650aae02e20b2c9cb12aa1074571906d138e17a40a78c7a817317ac4f9841d041102de3fc89ca815f08244f9409b801600a404d80b7017202bc0d08179082d02be327874f10021bbc2438d690d221b6429c8719044612042eb84ef0c2a059441780af10b205760ae862a82f3001c014800b013602dc05c806d0fba274c4b989c918e2272c6498c0f15c22b8c566823517462b8c13f8ae9140e4e8c27980432a16125c37688bd1152023c6b488a503fe4502086cd45048605e205cc6ed0e81026e04d8029001610cc05b875c8137026c57b8029001602dc570800701722be46be89c90c721e1c4e9897313962bcc505878b021d026e014800b016e001c20e9467083e281c571809b00da2b343ee823513962ba46078c93018709fc31c86c10fba272c64887871ca200444548953011e083c6e7409b816e1074571874f021a2ba436086391afa272c04d836906f20dec55c8aa30776184c27493a30646153c269409b883a02dc0868ae91afa274c4b9841f1ef20c7c05b874f10021e1c04d8a95018601dc2748200813717a430a8613276221e444387dd1396303c648809b0d8218e448b88a31ede)))) (q (q (ReplayFast.packedGroup 6 0x6aa010c017000e0604060840903d6087c11380210da21b640a98e3104ce4e1a010c1811562005c00380c10d122b1c1be929301aa010401040c18302005c0c980c1037b07f4a5340c18326005c0608c02832706045588adb1a62272c6078375002e455c010cb0b004206aa0c0c017000e06f40c98689252607ac1c194f5043e089c0e386d10db2054c71880390bc214f40c091e6838f001c0de81932526005c06a83830d120c340cc877b202a2b1436780a08333001c20488010eaa193c13387191aae145430e4193802e064c0cc81c7153a07f60038c83062a078c0b3816d18be11840a985d10b9e0a24146801902de127428941c78332064c54e81bd0332047c3ee89c90326001c40283f9062a09fc80a41998326300c00b4193837a005c0c981230182047c0d0942d0fba2b345518ab913961b3c649907d0eaa1b6c7118d6908de07fc54693c28183193c00386f51ad2088c0604193802e06f400384250222047c0d087dd0efa2e6c2f58ede8223005c32787551002001c37a8d6904461cdc0888267032606646418bfd1aed06f60de81bf8356005a0dec801002e1d543278067010206e6784848d20190086400806701022b6c01094a68233193c0dc40819a02001c2048081105d03060a9873704cd019e32787551bd1005e00380171642019c1c682e90182102408c8d05165e18ec023854b27562df2060c007002e019c1c682e91642288c212880f15b603042a58ac7294e0684383820d07f20be489681bf139627244e98c9318e225cc1408c9b1216006c93087b31b350306003801700ce0e341748b2101824394597863b006609140a28b0b09ee4bfc35e84930c3d051637481028183005c0038067071a0ba45908113051e0b3c594863916fa4eac2af826b0c1e048c1434067802e2c840038ab100ce0c341c182e901822b1c1be8145165e1a142a993ab21ca157c05d87d50da21f3a0a2c01700ce001c0f580c10a960e0c174929308122c841498b290c722df42af82bb2755030603380c1263e4392060c00700ce07ac20492d5002e0e0c17481ff1642200498f82cf16521f6431c8435139222ec392882f1cca4eaa033c01715622c845118007084a203c56d8d3106ea272c4e48c0f1926255463880670a962b1ca5381a1041a320c0a78ee701822cbc19893750e6211bc00d87b7028a2c2c15c859b0bd231ec30741459a62272c607837506c60512060c12305ae1ad2033c007037a001c00b838b05d22ac456d8b2105de0b3c594863916fa4eac2af8553059e005c5948d3116421e1c4e58c9319220dd494d8801000e03043078c2300ce12241b240c19002158c2af81230c1e2bb44178d55122a1c9423940178182421400380170812071c682811b018207ac0ff830d0d92011c89d81e304d21f645848aeb139224cc638877d03eb108453641c7818242140608017000e07ac0ff81f5000e005c0f5830d038e0e0c204825c838f005c0e38007002e07ac06081ff263e07d613490e08183001c00b81eb0812046406081f5052641920fac017023203040e3d31f20c90466400800703d64a4c186840919d234145b794ad023244ec0e3821b188a14544d041c7a27603b4115865b00ee1c8430e84f082cb07f452c4119808e001a060c6c91002001c00b838303d64a4c20480c102ca0a4c3ec89cb1392274c6488973181210843c088bd038e0aeca7a82ff03ea509c29b835d0c2a1efc08c81bb0bc10bfe89d830d28fa462c260871a8577001c20480fd0c1e52b2149c383061a09760d993c9260d07f632a913b0e3607f4a3e416581820eb43648007002e4a4c06a8383263e1f644e589c913a632446078c7112e630242108781115222f45e981c702ca1df458385551a96160c22691a482cb001c204831710790306003801703d60c34060913b03c62ae447089c918e2418c00b830d000e07ac89d81e315462ae41be929301aa0e0c3ea829302ca2b8c020887b0db1078e6b580068183001c0f58217263e418c00381e304b9005e06090850182001c00b81a1037b119487240178182005c0de82ff0576439217fd4a5159a4fd431d87270e0e351a15dc7d5000e0e3440283f919060c5417c92f51caa39bc0e9824b238e195c0b986d9289d06f60608007037a030487241bd80662eda060c007002e0e3406081bd15ce06846ca9064837b001c0b082cf0066152a060c017000e03040de81a1051e1b2408d87d9139231c42108781074a3b02147c38d1b2906f606080170d9205848318ae30fb227243c08c7102361a6c5d18a6c8183005c36481610236001c3c080c1034210842d6826b037a183c143c34b184652b20dec7d9139231c43be8f930e52003453140c18d92001c00b87d9139205843c089d312e631c44e58c93071a10944078a07159a1df4574890b018206a4930870727ea0a043d987b70036351a0b0c007084a0eb409187d90f0227244858c71035e3e4a060c801000e1f5432a80c10c1e15a442f933b0526259c61184f1051e17748bf81611ecd03062af8ee5015e124ca9140178182005c5558ad5160a038c1ba8041037a2b9c0919066837b34c44e489cb181e038c50b830122ee0f543784123800e0fe464183151d1e35ac03d8286802f030400386c90fb2272c6488c0f1926005c0de811f0342126c09180b9214a1b244e58c931922047c24d8c0f000e) (ReplayFast.packedGroup 6 0x27243c587b50f6e3e540038c7100d624cc1d4401183ce07f43c58007084a1f744e589d3181e31346498973002244f44d281c717ca00a407a86c128622d6c50884fd1a9e0cfc03480e3152e18d207ac0f50fb9071e00387dd139631344d2913d181e1ed43db8303060a071c22486c1286215fa008c0070fba274c4b989cb192632445158b2d0d8218e472881f30022256494d81a909fa26241408601114507ce21281f283fb079c3ee89cb181e313464981fd044644f48e480298f6618fc014422383fa1a6c0f38071800e1f744e48c71139650f403586fd22722564499926108ae000453640298c7a01c401441fd884a07f2060c0c102d50856003803315e107f63c581f38fba272c6078c6f0f6a274c4b989c903d724cc08741e7800e2b7c3ee92ed03bb001ca7e8ade83b30bd41d1827a80c30c0c3db8061134a182407281d903b9074e0e9834483c70fac30480e5116507661f5860903b216020eeccb7148d07664a58945185e278419e86731031074e003855506d618e41ca84390f0e071c4a7898d24c221e40e99059117627844bf913d134a4d9c45141d38aaa18e421c8303060a26d402a85a516aa11d4531820d182e354a0e3cc91181e31347288959227a269434f41bf8e4a0f3c0dec8231bc106662b0856301fd06061f5808703122e8207fc0651146249445f847901fd055636087d913a226444e487871396313489e8c7119262df489c9261060a26d454485a516aa298c10683731291054e2fa82cb00f9048e0b381199b5a208a07ac9cb1ca21f644e58c4d227a324428b9367114626245be830508925054388407d80fa1f62060c0a1015a17d404f40b78fba272463892610ee502b63ea86550142383c7b140a18faa1adc32a86e11ec6433c24f824b01ea1b64356407d8166272a033c007161e05ac582860b14e22af425f91a907c62b8c0258af28043177427880ac803b001c57b8b2502d62d9a00bc6912ac21a62003c007002e20dc0108409003a0c340f5838300fa1eec03380c10ebe089c41888350a3e26140024067802e00841868007070601f43e181eb081220dc033875f044e2fe2033c017000e20dc010825b061a0e0c033807d0f761f0c94980d5003a060405b80a08183001c1c181eb081220dc0c0868108820bcc93b40b7800e0e0c18681810cda1bac42240a1a5420284805407d80ce001c41b825b0fce0ee46ab85230c39019e0038409106e3dec6674021802e001c010839b002e0084060807d0abe0e3c00388370ebe019c20b8301016e0f241c985eb023226142378e33130215c421086470c92250448d911b0a5e055c02a411980fa005c01080c1072617ac2af838f000e20dc3af8067082e0c0405b83c906d619044668e330dda0e24237838d04be1a4203ec0170042001c41b875f00ce060479080170042001c1cd8181002e008400388370ebe019c03e87d50dae19343838a7503262b8a03ec0b7000e20dc3af8067030201f205bc007106e06044008bdd24ca552c611407d94ea4a92033cf13000d00860038017106e02dc01083f919060c540f1807d02320e340528eb306ce2e9c22281f305e60a72010c021016e019c0c08007084a06845738acd15722bac383912d0abe212a05bc067000e005c40d8021068e0604003842503422b3457187070371020631f867680cf001c00b84b7071e0d142648021002e001c25b883700ce105c4028c83062a314c03e814f072604642f5838d18f60e245df895c80cf00842af8017000e12dc1e481810876083406283011f3e512c3ff894f12fe250448e8d510cee0dac35e808118a60e4c03385eb119a41bc3c280dd18f6055453140818faa1f0c75b8ee48043030400bc0170766008421440678abe24241c9402180ce008400381eb044e0e0c18684091002099c040819902a5019e00b83bd002e00840c080b68043005c1d98429002e00840c0800703d610241d9880100ce1f92010c017076610a400b8345002e060423181230abe001c18a83f9100a0e3c1d9877d06d600841c985eb04fe027c4b58545015d008600383f91d1e0c5496d80210b5a07720dcc5eb17361f720c9ceb7168506060c0800707160bd441b86fb197e308c5fa4181802e0ecc17787e482c308243ec4119800e20141fc86648223085456c40c1800e20dc36883e10ece323c0a98bc8816f0ecc45787e480cf0e0c1868165052500861718006802f001c00b802100ce1024395831b252607ac36580d5043e1da407684850d221af405b80c10da20b62060c0a1202902de3b4880109c1019e0108017000e019c08880b7165e06f4232885c816f1d5432780b70182529a088c0670da2008400b800703fa04443bd877d294a3ef43aa838d0ec2388c0f38a588223005c0338021000e0b4c0a98c03000e193c133840b081a08da063cd4f0c5a18bc296806111e902de3aa86d1000e07640a986130231019e00b800700ce044456d8b0b0aae17ac0638c03158e529c7f8880507f20c5405b40c78222019c58585eb15b6008400b87010eaa193c0638ff101822b1a088c0670042005c0888161153a001c1c6825f07f20c5417c81e303a628cc62f84610d2e122c30e41618222005c457877d15863ef436781608223005c0888c028183001c16986f500a2121c34886210902471a033c1bf00ce005c40087550c9e06e2033c01700ce)) (q (ReplayFast.packedGroup 6 0x634a3f877b009e2b620c6c00715be280c0198acd0f021a2a0a4c007139631345018adf146e17e45668033159e09540a44119800e2b7c56a80291bf61ce45a589cb189a20540c589d1136e1b245018ab702322b3c12a850702931e0419988a28233001c56f8ad50052020439c8b4b1396313440a83cf0f160e9c79083150d7e37841e2816d02ce05f49aa40819696272c62680aa8053001c56a8a0315be2b6c0148acf01021b3455b8faf15b21f744e58c4d04aa17246bc8a110316029e54588a28103001c0148acf15b62b545018adf0fb6272c4e48c91189a266c12a808104a23ebc56c87a502d617246908d7927ee062c4518211125e003c0f081df117613642db870e810300a45678adb15aa1a6c0088f21010215a408c800715be1f6c4e58c4d1bea20541e785e90d7e0c543ea86e10292195418580a71dfa08620a4c00715be1f6c4e58c4d04aa28445018df50c0a228c20f8a3915b1046600380110ad22b7c102816a8103001c3ed841f13a625cc4e58c4d15be09c493c8087029a10ac871402995aa119455b86cd000e1f6c4e58c4d1922109456d8ad514062b7c55b81a11e42284418a80291bea20547588605079e1afc52983c701f2059c08c8ad88053001c56f872502d61954404880702e209c479f8de080230044014846b005200441c780810a0202e40a44081800e00a41c98395010210cc23e80708103004404080b988ca152a040c00700520e541a2838f00220ecc39c83930bfe204c4f080b9037a027c4758983041a02040c64149829200a4280838e829300a41a2801107660e4c1c7814913c2260c0df8465000e1f541b4838f072a10ec23193410d7e395418a83c90d5a092c36c41bf80520d141c9801108ca001c1d98395087200f601e843a837b001c1ca8739071e0fac0728db7098a00cc21d418d841a417c72d84488293001c1ca87391bc6018205cc3e9041e4522030c007072a1ce49b98815082e0f3c0278428805300440308ec100220184014945a80c7155c0314029802201840a480b900520dbc16782788053052416780288173004407a8061800e004434d806115a22c145878b0b031a398c05c8373260202d467140b9800e01845878b0515a200445858e6315e61ce46fd8b4b0bde272c6488c4d016a20542f383cf009e02e2030c00700220184592939f15aa34f457b80af000e2c949cf8b210fba272c62685df207247543c084fd221101860088149037e001c0de80110292018401487dd0d92272c95991ff15f906f60088149037a06fe057806c837b001c008813307e2272c59b8a2b0292018415e8b008293001c56f93e915b503d6003905c815f1194383406180c200443ee89cb139202bc01480b50a961b240198aec815f001c638943d126611949d78315015d018600890ad00222b6c0a48ad5000e2b7c39c91170fb217d44e589c9189a020c40a83cf000e31c45018adf0ef62b64499926102fe2b34027c2051d1e1b62008c0f5009e00441b5842507260e3c1a280070c720e542ff85550f0e4324431890a809f001c03087d500220da41ca83930bfe0e3c1a28465009e29d42e4841713c231d4662909280c3018407ac00700220e54050c47d072610cc038c00705aa0e52030c0110726001c3c58439072a0d141c7842500e20dac030843b0c7217fc0e980a10aaa38a43378e328143001c1c582f50df60e542ff838f068a1edc1808303060a105c050858b0afe526c1c4844900a20a8411740a1884a25044a2847713c21afc2e48817037e204a030c6390bfe0fb410686c312b601840f1904310e22294464896d10d223746a790250c5e22f40e0804c80c31edc181830500c2112472b4071871e01c404fc465087501c61a2820d000e10941ca85ff068a10e402780c5099217244f089e51306251447589730cf611d42ff8071067215ec70d40718f6e023c699949b11620734317404f8142027c05640298fba272c6078c93189a44f40148c91093603d2014c7b500510046003801100da013c5688b05161e1c1c025846515c62c1c05a89cb1af9013e003801100da013c5928ad501861c1c2328b1d000e2c944f580678d421a7497f404f802201b4033870708ca01c4008806700da1c1c1ba8465018617fc16581bd0d8235f428b89cb09fa013c3a2829a837b17fc17a86fb155a07642aa91bb01ff25b43e940c38bfe0c941908ca3182501c60038425165a18e46be89cb139250f463889331f3e1642033c06d084a019c30b81dd0fb1019e03383150ada3c82033c00715be17fc501806d084a2344a7e8cc511c241bc55b8107265100460038011161e2c145688a0f0f161f7403389cb189a44f45088eef114a01c41ac8af30bde107c05088bd01831e1c5834071800e2c3c56887dd139631347778a11141e44f445288dd10e2230c43488a3016a2b8c4e9897313a2318c649842500962af438b86cd204a0b8402682592a6228ec07f800f04721e1c5254011800e1e2c0f38011142e2c949cf8f250fba2b9c4e589d3189a177c4b988170b92204c1e783e90e0220243928a9b0a12384c0de401180221f744e58c93189a303c0f38071018244f40e38be5005203d4360920515f1030600387dd1396324c6078a2b165a2c0420f80c280e300443ee89cb189a079c03880c126d501c6003869b0022079c58080710fba274c4b989cb181e) (q (ReplayFast.packedGroup 6 0x4a6c3a441bf8c72063e0cc81548257219445180f387ce3d52074c7b7061249844da8857117a3b9449b88cf09ba116a00dc029003604ac079864b210a398c5a589cb016a1dec0748afa81e704ac079801b0052004425d8a750fb6272c6269039037e071c5738eef0f021adc3ed89cb189a063c18e8e7d02de0f1c1e78087102a180c3929109034604620e3c029003604ac39c80110d3615d40e341bf800e00a400d812b09761f6c4e58c4d207232443c580110aea4efc2e494611dde180c4388923210a1f6c4e58c912ad2083474a412b803606343258007003603cc5928b4b031a00440c793af28c62b2c0d089d118c600a473e812b16021f54233823323e50636003936e82331afc08c40f380361a6c0c68081142e1e043ee89cb139228dc4aa8c7101e50636003801b0f162c945a58781139627249fd8c711666192c4aa81a10d3603ce2af81bf1dc903a60198aea803b1cfc2fc8df4803700a400d80e901e62c8457b801d1a2103ce074801b002200a407985750dd2063432a8cb0831b001c0c68b3682331d8477140f3800e03a400d8119005200440f183a10ad215d43ee89cb192602d40f386bf031a19540f280f30e4a36b478786110e6a059c1e78ed881e7063c32a86bf0ad2290c3fa817104ee18442f080f3273906363ee89cb189a44f44e98973139231c4648816b0b923c3c5b383eb14162bec0c68a110c763d3c33d81c91145079e5f38ae101ce3ebc80441e381d2006c0148149000e2c0468889d31f5e0c544b98b33083e1e1451c8e8d12720e440654149800e3fb2074c007003604640748b2516424f1c7878007164a0e840f140e9800e006c01480e90a962cdc5118ac715fa1f6c10683e326fe272c4e480870e8a1d0c6498c710292451419a88710e223cdc04740e9800e006c008811900521a6c2ba83a101d2071c0f1c72502d6195435b81cd8dc2060e38d87530f520b3417b40e9800e00a400d81190742068457886bf01521f6c4e489cb1922274c4b987d5062a001c5808acb015200442ba80e90e4a178c11a87b30b46247a074c0070dc21e9c3d4854325060b9c316863319fe17a40c18670803711940038011023200a42ba801b164a2b040d08ae702d2001c5928a170fba3c3c4e589c913a60fa41f58c4d192631c44b988130c06073445188550aba158c4468dbd01d2292c64d8533023a169a0e6cc7124c22fac88441698e4a201c0b5401b83420464014869b002215d400d8169038f1f744e58c4d102a204c0c5913d13a625cc4e48c711922071c36689ff031a28444518927039219ec3d9863d234907261038667064e15744ac41c78fba272c6498c9109361f744e58c4d102a204c89e89d312e627246388c91031a19d43d98a1124c227120c6c18b0a1621c44918f3709d505a63ee89cb189a44f44e88c631926324464284250d3600442ba872502d61d0c4038ab917ce39fc366887510e2231446f89230319006e00387dd139231c44e58c9303420464014869b28c6006c2f187b30c76073200dc00715e228ac2128725100e2ccc398878500361edc2c8412b800e1f744e49463159602a44e9897318e2272c6498c910d3600442ba812b0bc608d43d9863d123e249c8d2412b800e2bc451584250e4a201ca658b330cf21cc479b8791003500764e58c4d1f5e007208cc1690fba072408c8029139627246268c71038e04ac89e851914462bf45b3841f0e8622941cf88bc8257313489e851918e2078c5b38813141617e40f3855f24c204aa0f3c69b03a5078e7d7816a83b3274c4b989cb189a3ac42f787250fa5074e638855f039b2fac930814c839304640e387dd000e2cdc4e4800718e2157c7f687d5062a09140a1892b06cd071e2328118838307dc00c41bf88aa1ca20dec9c90abe45cc4f94119823205a60b4800703122c920b4c007164a1a6c0b58701000e157c59285ef0fba13f44f989c8823304640b481899a523ac20b4c007023200a40088575145602a456594630bc61f6c25487b30f6a532c4e585a11922324c4aa8919030e06f40b48b01014621c44918e9482d3001c565842502d206220dec50b09fe16ea0b4c00701521f6c4e88c631596004415083d5055608c4578823302d205d41024189800e061c5158875120a2a641f74119805200442ba8189037a1d0c0df86cd0cc604620dfc69b0fb6272c6488c4d1926126c0df85ef1a4906fe3a287430fb6272c626851910e2248c43a88df118a27446318c91031a2aea0dec007031200a4054946316021f6c11689cb13a2274c6488c9312aa318c4b9841f038206fc0de81c9029212d20e0c50d0a1e140c33c87b30b7506fe00387d516022b2c054872505421ccc7a58231166608cc0b48655101221449168466837b001c20f8a2b0256297a0c4c189000e02a436686630e8604664ff811883131094014869b0fb6272c6488c4d1926126c0c485190e5e1d143a180b510ea24344d78a150845063610682e104b208e4007863f10d506263ed8425031206845cd4189800e518c56587db13963244649849b13a2318c4aa87d5084a1c94287814903422bc400d87b7060a06245998a5f0caa202413b817104ea0ab438c8f5704b2138c27382330032011442641898f0a1c144ec41498312062c19e4119834e1f72014c00715aa2b7c01487391bf62d2c4e58c4d102a0f3c0c581190292) (ReplayFast.packedGroup 6 0x386a030c7430e8a1c9420f87870666070c45e88a300621fec4f3854310c21eb2000c00300c2000405c846a806344f45088eef11490006001801104b20e3c03080010d36035c20b816905de0f243c2803113c2278c4ed8983133a246c26483c9082e1af4212838f068a0964008857508ca242c21d81a3035a0834011867b010a17bc63d4085862a1afc5da85e50e1e195c13e83cc8063004412c869b01ae105c1c7816905de0f241a28db31d6217a42b4819c80030d141b585af0002105c12c843902f6109473e817500d200c477786050abe11dc4ed40018d8610ec35e825908720c0405a894f0f0e040c34586a1071227842d38cd311d600041038bbc80c3000c1c78345010a0ecc23582e90852097403089e1101219541d9825900660c5421d8e191b6e05f41e78441088a37841c68eb280f715a44048655062a378474783c502da01ec0b7829705fe1772030c25907661ce4758806085ff00641348f5e85d31194231408580060e3c1a282590022021434d80d7082e05a417783c905d20b0612c834514220e3c008869b02d20bbc1e4939308723bbc451892f1d621afc16083cf099221bc0d18465062a3784011843b078a05bc9a0827d089625fc4cc84d885df1e2c38082ef13b639f40ba803105cf17bc2af82e682d31a6c3c5834504b210e439280c50e5e05a432a88090bde157c38c84cf0b76257448e8cc513ca3bbc0cc89ab17d21e2206bc465034102161c782590aea0dac04280d70b5e05ee1d6842505de276c73e8175006217bc0bd42ef9d62063a06bc3ad084a096421c80c501ae276c73e817500d200c4302817b8abe11da06bc259018a10e477781990e861d143c58575031e17bc06b881680d31cbc1d6878b084a39f40ba8069006102163c1808480d306642f787430e8a1e1c034817b117a25ac92b40f792de03da174c9e113064d0404f42e79236344c4f94007800e2102171c0070c4d0b8600386f281a3001c06840cb800e032a082c00702090b66003835885af001c6d842d5800e1dda004c00700110b3600385c68583001c2954089800e022215ec007242d0aee00393fa8573001c33842ad800e34fa155c00728790a9600394ca8527001c2f3428f800e51ca099c00702650a360038d268513001c97c4287800e4aca140c007270509ee00383f084ef001ca4f4271800e4efa137c007286109ae00393ae8153001c054406b800e01aa134c0071461099e0038a2a84cb001c599425d800e0e9a12dc007074109660038394848b001c5804239800e2b7a11bc007156908d60038b0e8467001c59b4231800e2cb2117c007082908b60038b248447001c3b641e7800e2b2a0e3c00715e105ee48d87430e8a17bc0328199126e22f40d681e708ed035e43880d712da03de3c3806924ae22f206bc9230c72324406b902312b211e418c856681af25546498c910dbe0ca419382b5247102160038639071e0e5421c841706020f643c384211152021445e888b11ae035c07b8815098a35fc4f089db054a23645f0938f02f651e207bc3d906021d140cc8eef0c0a276c459876b17c205ec52040d7800e0e541c7841707b210e407b8199102a13146bf89e101ae083c4c1847283331d143cf40f787b20c0430280df1165000e001801b163a03dca0c418f8ad200c207bc00700062c943c5801b163a2b5450b80110aea063c57b80f70bde107435240f7800e000c592818f278e2bdc3c5801b163a2b5450b80110ad209bc0738d3d1e1e093c4e589d52252180c20e872515360ac4649886115ce4a2c19e8277103a048c18e80f701aa190a0c7c00700062c943c5801b163a2b5450b80110fba272c8948783189a255405a8ae71cfa05d401881558abe21f2018c6bf037e048c7ab4003800e006c008857500060b3c85687db139627246488c4d181200c45968221227a3bbc0cc81e48063001c00d8003002215d4856909d059e1f6c31c89cb1922302462691e5227a3bbc0c74003800e006c00885750f1600c40018b2c8063071c00d80110d821f6c4e58c911812001c36087db13963134648863900622b7c56781c9022f107c5a6829a8063001c36087db13921e1c63889cb192632443c581551602107c45e81170f0615842b18031119d08863a186031be9079e2b285ef09b616fa0dfc6bf0c1a1d4426f41818bde11da0aac5750c721b040df81550f6e06020e3c1c703ce1b043ed89cb1922006c60489d312e632143c581f283fb048c6f041f38d8218e43c391e5192231340e48e7f0581079e0e3878b003600442ba800395ae286c3ee89cb1392274c6428c91189a324c4b98e7f142244f443888a3124607943d987b70ac215741038003066a292c23c8d4f102219ea0ccc7b303310796638926104c9071e003801b15be2cb400386c10fb6272463889cb0f161e0c59981170aa6157c2b08563038e2bc409181e38d6e10945cd85e904423d5a0e3c0070d821f6c31c87871396324c6488a2b084224544678207086a19e428681c6822f18e44ac9139060a001c515811724c226d20dfc7db13964794626913d037d061636087db139618e46488c4d03922754430841f0d821e1c14d808507ce237c0c2808683931d1440a82af0ced061e626912101471e1c8f2890e8063001c31c86c114560c0c103803101460cd45dc8679030e18620e3c0071456215c45489a7011e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c4ca40dd8e9a193c3838669047a1bbc17a805105a607e406e80b512da038c072c5ef0fa5038e35b88390e3201e427891c708e103763a6864f0e0e1bbc571827717be03fa063c9cb016a03ba034c0150e0e0dd40368011014608dc55689fb155653dc31c86c11396321419682e11cfe01a40b540a38df6040a050c0b512da3a840d480c680e3313484b80a280bb332477240558a1a0f9454d40498ede1bbc3d440238d7e122c24092b71eae37ac0b38ea302dd005e5708ae90cfa2ae200ac02304b201240508015004601241c9855704b217bc1c7801700c204f40ce83c9018a01746c894d506060c144ed878509ae015448d81ad223501762ab825907920314413870d29a90056011825900920054050404180e20e4a00ac02304b201241c985ff071e018400b878b084a00540ce80c51b2215544f089e5128a33144b98d3524c2031a00ac259072617fc030810d018a00cc17a838f04b2018436b8417098a005407181ff17e60e22011c023002e1e2c0738049033e08e412282350fba01042f589cb13a613f407280dd12aa25cc88d841d1a9e056402e823e833f1a6c2f787dd09fa272c0de829481cf005c02480610dae1934114801700921f744e5820f0046096c03086d70c9a067c35f8219139631349b58725030609ac2ff8e4d141e039c579426b9a7a53f416c420f841e005a114c1a30469086656892ed159d083e29a8060833f3134a1293dd0bfe067a0f8cbc124be228a011c023084a005c02482350fba2724638846503420aac499859083471f540c94023884a005c34d878b004605360a687dc8047018400b813d0346067402487dd084a008ca7e8ad0804701843ee89c918e2272c62686bf0dae19343ea831503e2205c1e78de1078a05b47fe802300325454251816e83e317fc7268a0f10de54540d78ec88347012409e81a1084a03bc3ee414d8bde274c4b98c8b190a1d6427e8d4f200205342bc88d0833b3514519906a827b119400b410d8e9a201c086906a8093018409f801780c2005c09e81a1009207741c98005082e09642ff836b02bb1e1c212819d0aae11dc4b590bd121501263c580610cc2005c0248017027a06840d1806103e209ac118810502ba1f720f8c017027a06840d187dd084a53f20d1c061046a2c1c5718abd0d8e1f6c3c18b09084a03c40ce413d802e04f40d181dd88660736068800483470e4c03081a3000a0dac0e1c74d0c9e0bd412c85ff0dde15540a1c3ad084a050c3e9818112d5068e12c85ff071e01843778417002a07fc6578004827b1e2c0308017027a1984024c7dd139627244e98c7112e6068c0248231048a07063c38c0f055601ac6a580430d460ea2024c7dd13a625cc4e58c4d181e0184330878b0bfe2d6c62c84fd102e353c15981c1159e496402488791536221c28691b50afe161c0e594748383272c626920529f9068e3ee89d510c2272c6498c4d15a208d45078b0715e60b649b58eef0f0e0f8c073841f0c0621e454d888701920ac40e58e10833f08d405a8ae2833b193c3a6814282e3303c2fa8d35016504f600b813d00961f74212806102ba53f4140415d8f161c04327874d0412050e0918d8710121c6c38c87f5103a0a5c27783f7038104f621280170fba03bc09e81dd15a104f63ee89c918e20c045d78231046a27bc6a540ef95c653f40e3401780c2005c069c36b203a16ba042c7830792193c3a68de8802f034c04280610fba272c626901d20d20a0420f80ef0f161234376801681df286c56b80e7164d005e3c38879133e1e0c3308ad91b262d9c30187250e8e0a8400b40d3810a0684030813d01de034c14040ef80c202140d087dd027a1bb42468425062a03c434a86bf01de07c417e413da03a4a92078c5ef1735034e404874d0c9e39f41538171045204f475c831d07ee0f1a042c06101a61f744e5808500c21bbc246899501e20a02082c78304c903c6377848d132a41a46268b6728d61c9418a85b304b6387446087c305d60b5c75d810517f50216030808501a740749f7408580c2021405cc2310f064074132408585ea109403086ef175e021407880d329822e7c05c87dc81df1afc66085390ede059c7ab40d3862a0e2c3778443090e10640ba91c701de4954069869102c6123c2eb40f18dde2024327874d132a121c20c848f0bae058c7ab40b9862a2e6c0ec85e90d7e202c3e84085975e1bbc246899525490186001834500020184235843304b20e3c1d98bdb0876192c1de40618022000c1a2800104b6018405c86bd04b211f4219838f087215d420f841d082e02145b389e113c6276c4f3898311d633144ce886101e20f242648785147222f4454891f1326234c44981430876083433d8335056a1edc1818305011e1c3c141844d146a27e20a1c69b0f16094436a40f18d361e2c38086551cfa0c2c173809881730dac361843b0f160964219838f087215d420e8417000a39f407880990bde1a9204cc17510120c540df8123055a453c1e38079033e086401c84f109de0572030c00104b6000c12c847d08660e3c1a2843900c20dac12d843304b2107420b87d5062a02146b28b67087602644f0814306ce331470440858e4a031432a88091f5e0732030c6390f161e1c20f8061066622a46b28b671afe236c4f089e7041e081c16f898f10c22d542188497136a070c04785630c06) (ReplayFast.packedGroup 6 0x1b40018011002a2bf403480010062023e000806d0006022e09f801080d31b3c5ff8aba806327ac5794025836a0812008c08f00d20044034800100da1f740458025139631340018031002a0004872948d2822054432788091a7a2d9c18a817505fa0b5c2f487250d264f9c2cd408b802a42b2018c069004a00040368003002a4394a469411101234f418a82d70bd22fea012c06900220054856800100da1f744e58c4d0006000400a808b1a4a5232008c015215a000403680150fba09ac2ff8ec080030044050809d0faa000400a836904ba2ffc21d846300620c5472a8c7513864f2412591c7004a128c09d81390db63aa2008c001014202740088031013d00460008011014202743ea801506d20ecc0a284630ef6395463a89c30792092c0ba80cf238d028e1fa8ef681430274030801504ba000405083930146118c1de8315000209642ff864d002a0ecc1c78e1902fa02bc4bc8388815f0c543ea838d1cde1e5c3ab85f2814702745ff80608143027409f8060813b0004047c01508d5022e2f485ef0ad23e62011c7ef0b35006e6388ab10abe306c2884001804608e400080af00021f54011801b0c9a04fc36d8193046901ee62c8a0e8047008c03d808b023d01ee00a808f15b6008c1b4800100f61f6436786f880f7046c0478a03002a00042128c850eb253f44688ad10bd216b42b490a508ca027432a81a11e4238640f183bf00f5023e01180af0001008e000842500361f7401194fd027e2b42011c08f0002005400d87dd139602d45ff8053084a03c401140998d7e19340a540238c9a109409f86db018e0f440118fb0811f0054000825d00361f74045838d0faa109409f86db018e0c5463a89c327921bac8e38025090204ec09c91751f11022e2328000810b40e477780678f0222f485388a480a31e0400e8b3c800301a400a90ad002a00043818051002a1f742128baf01e2000c3be8ae929fa43940428ec080a3000c0008015084a2ac46988baf01e22bb4872815129fa2e6c36c81e31d8217a44054001802a03d4000801500a21c1c856405180a21f7408d842500ce022c3be94fd160d022e00a8287025d019e3ee811b084a1d6400a8003010a4392028c01500024ee201bc5f516c6204a000c015215a01a4045805100020eb400a8425006e012c2ff80c329fa1f640338b2918861e046d3890b065e06a46f8408b80a2005408d8425006e031c3ec8095084e17fc05a9207129e25b44f08d4f0842251485b8a6320dd014600a811b084a004416787d9139601a405a80f1276e1afc2b490e502a204bc0f185e902da05bc32d84f104d211b45b285dc800300040288068810b193c18a8e190522202404287570c1a123c274851d0a49021611d8f5680a301443ee84250dea040ca7e804a80d3005407a4051884a1bd408180c70fb900c67a283d7071d0056018801500a201b4080405180a20054018846501160e3c1b883890faa0da40348085082e0c544e192f50dd6471c2519514810b0144018846514ea0e3a034c051002a00c4232808b071e0dc41c482590faa1a6c1b48011068a083406b84171386395497a824b238e05a432b84a305de1ac41e486bd1a422d641604051802a00c42328707023e1f541b481a1159a0c5472a92f50496471c32b866c806300540288259071e0dac018838906e20db421d843300d2034c1c985ff188e105c0e185ae80d30e3c00a836b00220d142ba836d086610e412c80690c720c0405a83d919a625b43c389150d1624844f084eb130623ac46c8563119e081c33d833b01be0662018c05106d60e3c12c80150062023c223843308fa10ec0428040811f00c4028836b071e096400a8369011e068420b84430e3e0e4c2d785ff02b9023e212811b04b21e2c01b83930bfe1e0c1e481c30142105a018c05106d60d14008838f0872096400a80a3088e10cc21d82a9083a105c2d78639002a1e2c20f87871cfa22f4454842d013200c42f7855f13c2276c4f288d9123625cc04785bb0c62134429640a3868a00441c7843904b2005405181a100d3105c2d784250c721e2c0c7817b0bde157c0c087430e8a276c7778031102e03dc19088d880a300540288ad701ca1e2c0348ad5023e1bbc06e848d132a038a06ec239140601b4212808301ba094a072c78b00d22b5400a806d084a0da437680e50b6612342d6923704be40447908cd71ca9039611c8a0301062b4406ed4fd0bfe1f644688cc50d42167a034c239140635f44e589d3190a25cc0f94051802a01b41ba806900a22ab400a80dd01c71e0c08840dd802a0dd411b87070dde0bd4212878b0c9e1d3470e82530aaa17fc0a180a10229014600a806d00d2037414080150e0e0aa40368669047a01a416980dd053a01442d986ef05ea0da43c580e3062a012c22180e701fe25b407240e78d7e0f1475f92b702da0d6c0b740e3802a0dd403684250f16038c5838ae904de0282071c01506ea01b4212878b16f21e0c72680a081bb1d3432787070dde014433482d30b66037411882350556038c1d680e70bd60572071c2350e0208f417a878b03f2071c07185eb02c21f4c34e8f9f12d903763a687010e0e16cc377866105ea0dcc3c580dd160e17fc4f586d30fa6264c4b5894312661e2206ec7070dde10943c580dd075a012c07380ff129e1e1c5d1890a81ff303c637817081cf)) (q (ReplayFast.packedGroup 6 0xf3c202927710a203da09ec0010c9a332a09dc7dd1396303c626857f1ec104be09b85f50bb504360008aeb15722b9c3669044815b043412d80170dc21f5405687dd139631341bf8725025e2e644c287a7094e5452097c7d50dc219547d78cbd06161ea43d382f70a9e0adca6140ad821a096c00b878b027e1f744e589d3189a322c4b9812f015a4ffc09c945902d62054736818b027a0f6c09d413d95c22b9c12a813b8c061e14525413980021f5437086551f5e433c65e830b0496127c9928175011a12b42538598825f000409f830d070203ec1c386eb14a9043600b810d00020c3409391db007d049e0008101061a0e0c37587d5108a047e98f8000822f0004370830d07061bac3ea8655197a189424f8115808a30fa088cd91154d043600b80010dc2041c1e792e91e1e153c3928436820f0004080830d07061bac09f931f020709b475640ad802e1f744e98c8b27fe272463889cb189a04fc5518aab084244845089097015a228c51c8aae8203000418687090cd903fe60780dd01662c2a07bc7db189e4f3a078c001091a03ec2d690e70b3a05d465091710621016e2ab805a81af17bca6240cf819e00fa05bd34b000102c603e8aa680c71bdc55740298392294a00bc017016e052200bc0b728d2005c06b80b7005210749da402995c2282c57e8a37169d005e05b9469002e00a420e92a48053005c05b8f6c802f00043c580d7016e00a43308701196603c4031841d01ae02dc5038ae3002e2ae42fa85571396321436380871bea303c1f283e70f0e107c09588730b82143445580b102b1018e5708a0b15e62aec09b85570d8e021c6fa87db07b60f744e58c85153617043c3842102ae0ed403188a881e3407401440e980021af436386c505da2b1a06bc0b7282202dc12d80d7005251a400087dd139631341bf87250f06402432786b71966039e376818281af02dca348029016e1e0c80e9008816f02dc06b80f481cb13c441d40e38002089490a40b7884a1f744e98c85191602dc3ac900100d902de00080d704ba00a405e8ca5016e439206fc0df1de6439206fc001091e15a4306859b18d616546609193097a194c04640d781ae00a206ecc6f141d035e0678001028e00fa067c001061a0e0c7bd8ca50ede38742a7867e819b028401f40b5800202dc652403f8dda031c1e88053103e000406380530dda0e0c9748ca5274e00fc3288481099a02d434840c780020e0c376830d06360332050c00107060c342b480a08187141456340bd80020e0c18684070c5102de32786b71de6171205ac7a1036501b6001806c81433dec3b78ca50c1a200a014c029029200a4a33802928d21b043ed86391396324462681c9181201c401486c10fb618e44e58c91189a0724604811715c100a6014822d04621b0431c81c704ce028411a82ab0fbe272c4e889c91922256463880af98da1b0431c8787061249847b7878309da03a2050c029045a08c436087db013f272c4e48c9112aa1e1c00081c7084208c4638830d07063dec11686c10c72099c140878301ea36b404f855f1dca2df463684970179027e0008383061a1adc05092e901224e9c1898b8280531094014809f016a2c1204fc029084a027c0018a170bde1f7464288d0813f00041c1830d1ef600a421285690006285c5738b1d0fba1e1c8949419190a1adc6d68e7f11a210842f4860322120a8403c84e904021772014c425013e00a40578b07016b53f43ee40af884a02bc05a86af029902d60008a1b07060c343ed89cb139228dc82281d2815f000418680af0d7a0b3c95082f50122153c27d87dd1396321473f8c4d224210843d58a290ea223e2057c001061a0e0c3ed89cb208a2c9c35b89c9084231348908c7119223dec50d90970442228c514806703ca14cc594855d0b4e36b40ed810701420d7426080911411028600086b70ad2183427487ef0d560d42014c6c10fb6272c6488c09013e1b043ed89cb189a324431c8028813f10949db8ae90f1618e436087db1396274c6428c91189a47944b981c90f0e281c73f81d512150276001920f0ab2482a047c37f04ee20cc570408ba73e5082042d2731eed020e6488c09189a2ba45738aa304aa1e1c20f81cb036d01b62f788d080d301a400092a119223024626830d070601840b58ddf0b9200c440a8b1d07ba0f6c3c38603121d0186000830d00c101a6000830d15c22ba43c18aeb00c31adc4b38f43011a50a2018c001189a32448228b2700530724038401595f2282c57b8ae11afa272c6268011a24201c2001c31f000300040088003071e140400080030866096423e806101160102001c00100da000c00a8adb00022b3c11c8a03002200a409f8ad101061f744e59223189a496405b40038062005411980030d9e027c0f340038062000403680150fba27446318233048a000c008869b083e1e0445488c317fe079c16e8fe9000201b40018031011e08d400a87dd139231c41198245083e1e04454892310d2272c6078661009a0a246a9850b1e6e11ea028c41f00a100c6000806d011e027c3ee8c85139201a401880850d9e02744ff81271266488c14f409f802200040368bff00050276034808f010a1b3c000806d000600445ff8abc810b00c400a92ed161501a6047800100da1f6c4e58c4d006201a41f18c930d1e107c0424069802a27ac58540318002) (q (ReplayFast.packedGroup 6 0x1ae0578b7c802b002c00a837b0296020a02cc0010022002c656804711220052023c2c30001004600080110462002c023823706fa079c0a3822d0c721b0413384250f161f644e589c913a625cc3c38059021e08d202cc001002208c40058047046e0df40f38147045a1b0404f87d8808f00440e3878b018e0004118822d0c72011c9508267084a016411a827b139627244e989730f0e043a02cc001008e0c342d68f7f09660b3420292770b1900c6560837d1555004621280110062033c02c4069990a1d64036837d13fd016695080398fb2272c6428c91181201b2018c001000600440a38151084a002c2f78031059623442af805902b22514662888f1f260494090862f241625b45828187160d00c6000830d0122002c1b48f7b0022051c17a84250bde00c43ec86bd0abe153c01c8ddf02d6172470d89db254a246c433403985ea32aa018c9cb190a0764648806d0d7a3022008c039019a004200bc001061a1d3432780b5080e0d3c0729556802300e4212800b25421f644e58c91189a302400b803102b2052c1be8ac300222b02018c001001600e400b92a10fb2272c6488c09061a10941b4856900d23dec3de87bb00d601d46ef810d029600c41be8ac080eb36b42e2406b80020c347bd92e9274e01e417981b2802f00e495087d9139601ac6488c09190a1094005836901de005c35b80c100ea13a40ae87bd1cd505763a8807709c24bdc04b815c8183000418692e9018213c4277815d28760b144d0415d8002186c61f8fa3238d030600092e90d6e109406087bf129a05743f740c180021adc06087c90349030600092e90d6e10940ae87ef0bba0d543408f4d10b501ae0008c4d084a002c2b480691a0a12cc3de83cf25d244ec40a87251072022201cc001028e0544005836900320f4437d803902c20304274806a8183059c4f089e5128a33144b9900b0bfe1fa2035c6fb05ea1adc3a8806b01821ef438c40c183f603020b0c00b06d205820b3c16b0b9236440bc939e82c30004974830d25aa01e40ca8d0c818300041868ef918ee0b6c61f403980021bec212814702a2002c1b4801902b2053417a801700721d4475740398002274c4b983d125d200e427884ef1a361294261843f0a863a6a00bc9cb189a05ac00b8d91018100e600092e91396303c06e8c85084a1adc0ae87ef129a00e20aec0030bd2234201cc0010d6e00e40528c3e82b32ba40778d7d15cd0066000830d012218343d882f50df612242cd859500320d245bd8273096208f404684e508da1f0c3f7401980021ec418680910c1a12242cd883d09ca1fbc3e187bb144211b424e8c3f1a5600620a8c0470001052e2108c4d212e2ab44fd8aab028b1e1c5f841158dda2732035c54d0f5501665568aab13d22a9a00bc16b212e172440a85ff0c060f6c507890e801700040a2801700d6016408a82330016079c53489c918e2052400087d505c9051600b806b00b204540ae811785760992035c001002e1f540358059022a08cc1168b4b139231c4172814880d7016408a801702920004119822d169627240c680ff0faa31c4436806a81ff15a407f411580b2045400b813f046a1b5c32681a2822b01640a48059028a005c11a87dd139627244e98973084a08b43c58267022e0a940f540bb817605440ba40bb80021b843ea83830202041c05d815100a64ba4312813b2a6a04520a2c017028a000408b838305c6365405d815102ea04ea0a2c0010ad21b841c18101023e041c05d815100a650a4974813b2a6a0232097c9cb181e04bc624816080b71c9402d413b80021f54700412f941e052a06bcc0728c102b60008383061a05640a28a5880b302b402c840f002e035c09f805902ce157c3ee89cb189a04bc40987251c4611bc09d4167802e035c0aec7d501fe0d0c36c40d781ae057402c87dd139631341bf415d80b2057439c946682bb02b402c948682af1ce414340d7802e02b402c811f0a961f6c4e58c4d01ae02b402c80170ad2103c07fc1570001016602c80ff0e4a062202cc0ff015a005c0ae800104461b6c18687250faa0e0c3758059051e387c3ee89cb189a20541e787f10509057600080170d6e0574186805980020e0c02c8e3082bb000405680ff05aa005c0ae87250faa0e0c232854b0fb6272c6268815079e05940a8947d06aa47143f8416580020e0c18686b702ca0d320aec00101fe02b400b813f0ad2088c0abc6b7150d052e0ab8ae281ff000400b838302ba02b40a580ff0fba272c62681039832172207fc0010296005c09f80ff015a0e0c0a8811f0a9603dc1e7810282c33214036414d80021b6410b8f468297000400b80ff070611940a687dd13a6322c9ff81590296057636d821d1c45052e05687dd0e02005c34d854b0296026a0acc00107060c343ea86b7028a30fc34093c9014a092c00c86d9008a06ec0e7414d802e11943ea80ad084a04fc2a587db029a050a0a8c7d510f505364e98c8b190a4ffc03641438ad2018207fc001015a005c1cc87d5061a1c247378a59028603fc0a8814c82af28dc585415180021b6c7118df90d2505360008017015a050c023854b02d630646fa40ff812e005c3ea811b015a131c3ee92b50d7a272c60780dd028a03fc0a5c14b1bea17d451b8ae2829728dc6fb41458d6e1d820a1c00107320c3452c84a1008e04fc7bf84b30a96) (ReplayFast.packedGroup 6 0x3bea84862481cf00041c3800b01160c3c3ec89cb1922313406385c91c9a49f49cf40c78016028c06b86d881671f644e58c9118122bcc55e8b05160e107c02f824f0535022e00086bf01f615a42d6946f0b321844306847f00f2503410d816f07f500a601480ee802b155c00a40298002031c00f82c30bde09443c5811b0016039c01482cb02a602cc4a7855f24c22fa40458a6c818f031c077c22d0002007c1618235048a1e2c00580e7046235f4076c9cb1392274c63889730381039e000839d1e3503963ee8c4f0b91035e000812301ad037e00082170261028e05180ac81af0a64a28865d236e1d4441c40c78002007c16186fb04a21e2c08f802904b6031c06b40dda73e1b0413740d7a5da41a2063c00100161afc0918dab017b000400591b70a9e1d443d340b58f0e0a7a056c00100161afc0918daa814700043ec89cb189a002c35f83cf236e31443468751011317a426f402995e6283c5828023160e1f640c289cb13a647944b9842d083e0d5a00fc01f018e00a2035c0d7144500a6014801f82a2002c12e800107320fcc62a82f9088207440be8deb0786007c35f89fd02e603b201fcc0f189a0272014c001001642fc21283ad02a200a405482ab04f62724638853e80530004001800b02a200fc85f83f3084a0eb408092a10fb2272c6428c91189a302403686bf1bc2048c04485c91bbe00a4066403f807e01aa04fc00100161afc1f981fc80d7000400590bf046a10941d6810104621e1c88781af121500fe000800b02a20e6485f83f3084a0c3c62a8101254200fc40480a31d1e36b4115883f069e50ec5048134807f000c3ed89cb19223024626800b075a05ac2e48ddf1e1e00a69cf93f7031600a2011cb070d822c1200ace27005e01f2008c001019a49ec6cd400b813e002c011803f002a025c008806b011e02b43678fd6815b15543ec8197139627246268c71057d027e01f802300162b841bc8ab8812f027c579407b8a821b62035cafd06f22b1a00ac00b004600fc4ef80f10002002c011803f13be03ec186836914aa00040058023007e0c3404783690dd6005201fc00b004600fc008811f00d352341bd8f14807f0edc000824100d200449db82cf007e3b02034c3810001014e362931880632af41be8aa68047000400580110046025c03580af00a601a4018842504ba02f465280ad0c9a0f4403d87d90d7a122c7d8407b939603bc6078c4d00f6425c81f842100cd02b604b800b0022008c03580ad0fb22d1498c40ad80160044011803100d2025c12e80bd015e109409780b521c9025e01880230022002c04b81c7015a0004186836914b2149c34d823303ce1b3c11a811b04f6272463881f4815b004407a809780020c34005836901ca296429380970faa39bc0348073023600c4011801101ce02b435e86cf098e55a2056c01100d200c421287d913961d640778c0f189a037405680df202902b63ab80ac81cf0004039831b084a2c2c08994fd0fb21af468184a125c101ce000830d194a01cc4d040e5800201a418d803100461094008825d017a329407280e70fb2272c60780dd01de43947798a3701d31adc2e240e781d24c62072cb29161603a413c40df884205fa035cab106fa2b1a01fc1970fb2272463889d1139632442aa806b189a420401f40698022008c2a58031084a002c03480af01ca1f644e5812f189a040c0568725022236441be8abc80d3000401880110526008c2a5842500160da408d87d9139231c4186803b0d362964293806903ea08d2034c0010016109401880110046152c3ec830d06d200ec52c82a313963134097810309de1adc61b80cd079e059201dcec129fa03d2018c001001600440118031027e00ec3ec8f230e262b0a01dc001006204fc0058011004600ec1b4830d1ef63294057842500d2037a018c023001600ec00880e50faa152c01880ae81cb3c541be88988077008c0058369000203c42d68f7f007612cc166840524ee0d7a066c9dd0fb101ae118822d0c7201aa01fc2cf192230246268933084205fc59481451641008e08f8001061a054400583690046015c37a822505da36bc2604023800600041868011084a002c1b482cf0fb2272c6428c91181200fc87280f511a21adca7e85e91d821ec4048848909d2008a01fc06d01e90046008800b007e047c000830d06d2277c38487d526ca2962060c08506f22bdc57994fd11c100fe008811f018200fc060812700210306008800b023e0da405d40af83ce0df411b403180021f644e58031084a0c341b48069208a050c9728ac4813f0de455e407195560dec57b4049955a0dec57c40118022002c0248071011f09141bc81e680e3002c008804904b60054038808506f21b1c57c408595764bb455e407180160da44ef807104be046c3c587d9032e272c626808506fe1c943c19009010601f4a7340838d6e039a038c00b254252743ec8059a9fa2bca00ac00b13be03c4000800b13be341425982bd254200542b4946e809300440a480010022096c02c807101063ea40249432802b00043ec89cb13a632146268973002a4c846824049833608bc17880488107020c4f08cc501162c1c9768af881171b04350879a81070214360808a80e3000400887d91396313404280710f06022c659900880e31f644e58c4d06fe303c06e89d312e61d143c38071011d)))) (q (q (ReplayFast.packedGroup 6 0xf9403289370202023c33a84751b3603ac26c81df0345023e01d807b02d6004406682510fb2272c6488c09009600fc62685c90c0e27246428101030a025a03dc01100f63b042ff8ec10fb2272c6268c0f26e215546488c091392002c1d6881318a2163c0c082b317d6292203dc03b00221f644e58c9118121c04128878b0096023c00087d9139632446048955189a303c00583ad00f6157c2fa920b241e02c492c83e50afe204c06c850d0d52019442a800f126e22ac353408f821e0044000814d0145012e0008aa715e62c140478b06807700440058425009600ec01fcddf02d6002c1d687d9019a272c6488c4d181217243048607007d00ee0058011009610943ec8015013e00ea00ac7d9139631342fa80151025011e09181c6807f06640e49128804317a46fa401b90120a5c0ed40158aae17d400583ad0fb2314471389cb056600bc286803e800737d440a818b0aea0724001867710e2068c491800f08f1004600a801b021e004200ac0470036000400a80691bea03342f483cf0bde002c2b48809026a043c06f81d90286081c01080fd040a3bf403c84831eb5005600a801b23f1011e0138111003600466ef800b026a004489440278016202400fc00b0222074409780011bc2029401382631d6610fa00dc01b0e72419200dc2510002002c1d6801f008e2ac45118b2916421f644e4801b011f0dec0c24047803e0004047804700e201243a1863900f60dec4fd81a70fb101ee3ec89c918e201ea047c01f02d61c043ed89c903a6007c3ed89c918e2011c03d89cb192230244aa8c4d02d61c04128818502a901ee000800b075a2a9457c804d8f0e090a023c16b0016036c4048725026a04bc08881e50122042c2708204803f05ac39282510002002c00a8b291642007c0348a23030a2bf200fc135025e0444048820701d100562b4800b101204d4004c1bf024605fc1e34001801604d400a80010466002409980c30d9e03c40f34009800200540058009040207e407a82bb0faa09940d08757020500260868001003e00540058135001208d407d80f5011e1f54687910e8013007c00a8001045a013411981b50012011c0ff82a5011e351a026c10d000200540058135009a09ec4e480f518e21f5422c404d809a002c08681350d7e046c3ea807a8237000400a80f4809b000400a8271001208d41168233003e0914133811b01f6023c0f387db05ba27444e48c63055624cc20f88a910f221a45408a190ce6013413040fb800200541db80f48013002c404810d003e04d407d81bd0262011c0048164808f007c02341039012524a061c015059e07d4029c053018503c608181e88183055c9cf408b8c1a18440c7812b00f10006000800b01161f540d0810d026a4f2495a400181e200042af85ef002a002c09a854b0fb247e462889c904e20f3c404895e8003022c3ea810d001604d435f800100f701ec0ae40018016022c3ea81a1003e03c40008015010a152c3ec89cb13a2324462689b700d604640668813050e062c060801f16b62bcc20f83e51ac50466392811904e103c61db808a800303c4005808b023e00540de817f079e152c62885e90001083e09a86bf0ad21f3a045c015003e022c76092ed2919022e0de83cf011603c400a82cf0bde3142045c08b0015008635f80208007000c163400186ee00020bbc177000108361a08000840f0c4c0004205907a0002100c5cb000107f667b800083f732cc00041f9863600020fac241000107ce10980008217042c00041ed93e200020f5c00311a106ce0d9800083d34f7c00041e5859200020c8c1910001078e5eb800083b72d5c00041d9a5aa00020ebc2850001075618880008027004c000407f800601fa02bc057000107460f48000839f3ab400041c78b5200020e1c1d7000107066358000837b341400041bb987e00020dbcca9000102360468000836b12cc00041af849200020d6d4a90001024604880008353251c00041a5a31600020d1c00304210686a848000833f0fec000419d8bb200020cdd46f000106660018a5281b7036c0004197a64e00020cad0bf0001064e9fc8000831f5034000418da74e00020c4d2e90001061e9cc800083073dac0004181800628ba0bfd1b7000105f66d7800082f731540004179a37a00020baced5000105c68a6800082d3000c44041679ef600020b2ca5500010586753800082bb38c40004159982200020a9c89f0001052e1c1800081fb03f400040fb81f600020a4c30d0001051e1a98000828b0d540004143869e000209ac30f000104c61fe8000825f0fcc000412b844e0002092c21f0001048611280008227085c0004111872e0002087c385000104361c3800082070e740004097960e2c9c2aa8beb1739020e3a6864f010500a655e86c7160d0056005801500020c6c29c85ca802b005404b8235003e08b4014808f03ce44b44e98973139231c44e582450f16039c0e08230812f000400580fb002a00a4187838701ce0a0473e8a5480bf4a842fa81370bf2283c55e8b05012e2c1c02f812a82032bdc58e83e5016903be55e86cd1609039e0778000802b00a407380010f16040400a80ef8dc21f5438480ee802b17bc00f811b25420054059410180020e1c005830f01f612cc6828a55079e46dc0f68377083617a49508c5081cf00a4000838701ce1af495082a30faa) (q (ReplayFast.packedGroup 6 0x1b64125819c8073003400588090071013e006813f000500862fa920f1bc60154615400d801a0084872403f8d7e183427285dc8043000c010800d0fb6272c6268c85291a00fc50d8b29083e488c73f8066807f00340018021291a00043ed89d319164ffc4ea886112e632143be8001007e2ac2010c00b02c20052006c0210e0200343ed89cb181e31bc3c589c9189a013c92c805f0bea483c6f181d30f0e107c61582b310f21434451405f80061d34005880901ae1b6405683cf02fe0224628404f801a53f43ed4033800241a401990d6801b0034010c0210fb627544308c8520d2013c02f8b270f0a273c20f81cb1cfe0324514405f8fb6013c00089d319164ffc4ea886112e6321401f404f8002435a026c077025605e201fc7870396107c168403b82421bbc0bb85290ede03f40c740338bde36ea006c0210fb6272463889cb12aa000c006864f0e9a07ec0008b07154e1e1c019825b010500ce0058809075a3e4c2af81091f922762018c00b025e000437381d6805b00043ed89d319164ffc4e58c4d181e002c1d685f50aae483c03e8df518563b4428681808043002c0018161019d006e045859a802b002c00d8809025e00040e7814b1bc2216c052835c801b407400140078aae0382001c003000e09140068235000208dc6e3801504ca08b44e58c91054a275443089d312e60dec13382b9083e1e1410588bd12ea18ba00ac003001a08d40008237000e09146e380150466002c4ea88611cf603d408f81e7009e34da00ac78b001620243808003001a08d40008237000e09146e38209024600541188de102fe04c4274935e802b000c0068235000208dc0038245002303b46e34007800610940008237001a08d400583ad04f6274c4b98011000e06e42f5812880230034008800b0d7e002c0978033002900460018231002204143c587010006003411a827b0412027a008c00301e90036006800300220aec00782648023000c07a800d8002000c11b800d048a0dec01880210d36002c1d687db139627244aa8c71083e157c7728beb09f10036010800d002200b2018c0210006003401887d913a625cc000800b057218bc2f480348063008400586bf007100860018281001b003c0018001046e08c4006824506f61f6c4e989730f0e219449c878b0002032a006c027007d000e01087d91396313400185c9001a0a343bd8286802b00040058de11bd6052ca7a913b0289000e01d800d000200843808003002a00c458280811615000e010800d0016000c02680cd009f0f3c027404d80162024001811902da37841e780c118a100e6005812f00021f540a58e388043000c01d8021005b1f5402640218076008401c816b001a000c34d800100160eb44ef87db1bea03dc4e589c90bf617e4648806b005a0f9445180511516074a026c0010016012e097814b039e31d489d89be804300e4025800b0d7e05ac0018001005e00d44ef80208097000c01c800b0ad21afc0878035289e06bc306817e8073000c007c02500150036006803902d6012c3ec80cd1396324462694610b92062c00785f9026e17d41f280a71611003e01c816b009603343ec89cb189a17240c58c9128c2266c00583ad051a4e7c007863b01f24fdc0538198801f062c0b59461051a4e7c690863b055e4fdc45181a3125e003c0ef84d8805b2aec57b802d15f5012e01c816b001a000401d89df1bea17bc01c816b001a000401d89df1bea17a4001800b006b15a435f87d50276078c0c8865702de00d201dc11f000500e63c580030d361c043ec89c903a6031c001800d04b604e2006c00d024e000a006c00d02d61f644e58c4d1d620034001801100161afc017402d81f20662008c00b025e000409a86e3022207940d481af0ad6056a006c00b000620240f9802e8007000c01d8ddf02d60044000800d13be44a402687df179a3c3c6cd89cb0bf217ec1f2802d114601a45458b26801b000c21280388007012c00180110002277c3ef89cb192200ec0b58bcd051a4e7c0068d8320150036008800113be1f7c4e58c91181232140b580cd009a0f945e680b3016a09ba001c00b0076377c0b5801100020eb42ba804b13be1f7c5e680cd1396062c6488c4d181201341f291290cea19dc9fb887110ea248c001820308f200340b48450809b004400089df15ee1f7c4e58c91181231346ef816b0022002c1d68bcd019a07249fb818b0331012e00586bf009900ee025800b002200ec00087d9139632446048c8513a625cc4ea886113be52340008f150396107c1d8404d802200ba025c7010022000402580650abe1f6400a804d139627245078aa7160a2c1c55e842523ca017c037404d8002002c1d687d9002a27245538b0718e20132032c00b01ae1b64051804b801620240258065001101a620f829a80cb004400089df29f6272c4aa800b0bde021c1e7820c8013202409a85690011012e008803f801600ee404802f825e37ac89d81ce802b155c2fa800b075a1f6400a8c511c4e272c1f383e5005e303c62689552416204c286806510aa24dc45585bb089e1a9a008c01104a2000401d807b02d6377c01f878b16ee01a4a2d948d0fb603dc6fa8d4707ce0f944e589c90c0e068c6488c4d03c215dc45d403f80f6377c0b5803b0022094400087d9019a272c6428c91189a266c60485c90096062c01f85f50c0e) (ReplayFast.packedGroup 6 0xeb409a812f001a0e4c13f894113b63644508874501390036404800c8027251403640118002002c1b58001082e10940008003000e17bc1a286390abe01b43c38cc511b23b941238307092e233c48a400b8016011c007c001000900360ca812f1bc215ac017400b8006001c0008417084a0dac1a2863900160e4c2ff800d08760fb42aa81eb11b21e1c2108945198a0c24183828b06c61172006c0010016105c000800700060e4c2ff842506d60d1431c8151071215540f588d917560ebc6f8400b80020dac00580010ad205240a58167001a1e0c1e480610f7a003c0c4818d00f20bcc0d9400f8d6e01d2006c569030e066c30681888017052c00c4007800210e2001c2590003002c00080030d7a001c006800f046604cc367864d03ce05c40b0812102b2004429081ed031e11bc11a817f01aa1f744e586e7181e2f1c35f400f8002003411b800f048a0dec00380130fba272463880208027001c0068003023e02a2007c007001e04fc035400f8016001c0068003075a0854054400d800e000c35e8001001a003c32680150026277c3ee89cb181e313400d85f500b6204a00dc00f00ca001a009c00f000e004c0354015802a004c006812d000500560068001001e001c009806b13be002c03387dd1396313402f87d500061af409e864d026a14e4312936502fe01e40af815b03de1c9475840138022003e00680030002003c0b5801301de00544ef8b5a802b0034009800b000e000409a87d5029631d437581a48027005400680010026277c00785ef01c900560078007001600d4007800d0002004c4ef85e901c9004e00680030a96001c005812f020d003e00680030002003c00989df0fba02144e980590d9a25cc9cf8c788027009c007c00f000d004609f8006801b047c003c0070006002c00682310d8a1b1c119801303cd003600380030022014c090800d012a002c09a85ff005a1f7469d8b5b13960f3c3928c0f028e1a0c0714011802a00340038661000600043c5801f13be00a48ec80110aae17d400d87dd184e34ec4e5802b07ce303c626801c8037000c35e800b1012193c0e1874d0a720454349817f00f204940b18de08023005400f800d0002277c011800b0d7e001c3ee89cb189a205c40983cf0e4a004400d80010dce002a011c0030bfe00a200fc0070026002a00ac007001a005200dc1d502de3782008c65102290036003801103560034008800700061af4000800b0076277c8ec848d0fba274c64593ff003e006c2f78dbb00c5006e2b4801a803f03f40e0876f0359004600380030d7a193c0db901b00a500360038003001605840678052800f00040038011003e1f744e98c8b27fe272c6268c0f0006003401186af01ba172469d88130e020acc675898126e219bc54d402780162024018401f800608b43608230801b0034003800b003e00cc35f401f8006002c950810f032e04d4006816b000e004478783cf028603f403c84fb0fba272c62685c90316064c089808d0f620f1c0498173007e44a43159069083e1b04293825514510046001800100e21b04024400d80060b3c95080070016036c4048135021e037c12d800d028603f40468dad09c201e2006c0030d7a02f2003c00325420b3c013800b03ca06a40978001003e34345108eb3053a0f0a001c0110002001c006823500062ffc03580af0fbe27246388021022e08cc122800117fe02bc00583ad0b560152010c7d50016017402f4011800e03d40038003001a1e2c1188015048a08d40008011046d0056000800b025e052c0bd803103ae060c8e287bb27da31d2006c003027e001c07a80030172001e0018001001604d40038369001a00540f4806b13bd005600680070006000400a80490042000c1b4800b026a00044ef812102fa130405b402d800200544ef800b0092004c010d48d0efa0dec558401586d200040c1800b026a04bc0a1817b006247143dd93ed03f900360038369000600040058135001a008400a81e913be003c0264015800e000c000802d001a000c0058161002a4392010c003001600e404c80208073000c000802d80ae277a010c00b0d7e0da4000812f02c2054c6f08deb002a02942558140801b001c1b480030002002c09a803b13be05ec097876f0286070470e4007807201a4027800d00021f6c4e98c8b27fe0144003400d809e0034034803900021f6c4e98c8b00064ffc4e58c4d181e19843c5802d01e6007600e8021161100b60168af280a303cc00087db13a6322c9ff89cb189a0144597801d951607c45e081c4801b01a401c80010fb6274c64593ff084a013c0068007803a1dec003401d805a2c2a003c7db13963134000800b075a2cbc5578b09003a483c0038de280d7002c09780010faa052c0bd81d703061e7463a400d809e003400180390dae04f4005812f0c9a000409a814b03ae060ca7a815a809b04d48ed812f0faa052c0bd81d7039e013463a93c9024a4c1c9f6829d087e0f0c0d8817280d30034001806580161afc32687d502ba1b641258f9680bf1b5c35f864d04ae0572003c007030100e6001800d0e021a6c01c805f00ca01a4033809a80d31f6c4e58c4d181e002c1d6801d00a22bcc907807f1bc5014600087db13a6322c9ff80f300a1019e5ff87d50c9a1b5c2a88995094e1ac2032c00f00190146911805080bf002c02ac80902ba))) (q (ReplayFast.packedGroup 4 0x276c3c080be802703fc004400f823e0022006c69b001300043f28005800a00041d94005800600040048005086603440628393001717fc0068812800b0004003800300120e4c2ff8425000a002c36b864d0f1615545ef81eb129e25b44a292610c5a010c296400b80060004004800b086603441c985ff0b9200364f28973000600041c985ff1bce0102005c009024e0012004c005027e00040018007001a002c1c48345000a003c21981cb049e00442f7855f001237c4126896b07ca1d8a008c7d50ad21afc07f820f03c600d40c886570c1a18440b7819f00f1003e00287d50016047c025400d8002105c3c9800d000a052c05d400d823e0012005c0e7000900260008dd50711001600080050866003c0e64005800200140058009001e00040018007084a0e4c2fa86ed132a11bc0098c2a80130004004800d03b900260048010802b0f4c02040118002105c0068792801f0004069800a801b0004002800d0d6e002c3a6864f0e3213a40a5801700e6060a006c0a100170004006800b06d61e2c00083450866000c12780030abe1e1c2f7824d001e0a544b68b910a5a18b2007c003000e1d1441988a30b4625aa006c00106d6002c219800d0b5e0004068400d801a0026004800e801b00043ba800b8006001c000800b084a0d1400780111012) (q (ReplayFast.packedGroup 3 0x26004800d001e002c404800705f615cc004800b04ea1f5440480070db6388c263848b090205fc0fb400f8012002c02a8006801b002409f80068017000420b80010012001c32a86db083a10cc0a5817500121f543588625093e01140dd4007800200140038003001a0e4c0058345001e00f2006c009004a004a005c00300020014008800d08660e4c1a287390015004600480110027005c00080030026105c00a8432802f004c006c425000a00040018007001a0e4c2aa83450e7217fc6c881eb13b627944a28cc517d625cc2c0906f24c218bc08e8a6c8027000400984170002001400180070abe0d1439c80ab0bde) (ReplayFast.packedGroup 1 0x50ef6000c00083c880070004001800f0abe002c4048007001a0e4c00487250eae00dc0bf814f1bc1))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471442 : (runProg 6 (evenMask 217) (s2471442,get4 s2471442 0) p2471442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h43 h44 h48 h58 h59 h61 h63 h64 h91 h100 h107 h112 h122 h127 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u23 := (R u55 (R u31 (R u7 Z1130 7) 31) 55)
  have u95 := (R u31 Z1534 31)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2471442 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3136 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z847,Z3906,Z847,Z847⟩,Z1516,(R u48 Z2342 48)⟩,⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,(R u100 Z1722 100),Z2570⟩,⟨⟨Z469,Z3598,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4100,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1914 6),Z2700⟩,⟨⟨(R u6 Z644 6),Z3776,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1400 u27 27),(R (R Z2140 u44 44) u58 58),(R u63 (R u55 Z2814 55) 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3930,Z882,Z882⟩,(R u63 (R u31 Z1550 31) 63),(R Z2379 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3437,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u100 Z1778 100),(R u55 Z2600 55)⟩,⟨⟨Z530,Z3633,Z530,Z530⟩,⟨Z1270,Z4149,Z1270,Z1270⟩,(R u70 Z1950 70),Z2751⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,Z1417,(R (R (R u43 Z2192 43) u44 44) u47 47),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3315 u112 112) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3948,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1635 u95 95),(R u57 Z2499 57)⟩,⟨⟨Z391,Z3500,Z391,Z391⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1845 100),Z2649⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,Z1298,(R Z2005 u119 119),Z2768⟩,⟨⟨(R u48 Z746 48),Z3839,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1471,(R Z2301 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3972,Z977,Z977⟩,(R u65 Z1675 65),Z2541⟩,⟨⟨Z434,Z3553,Z434,Z434⟩,⟨(R Z1187 u23 23),Z4077,(R Z1187 u23 23),(R Z1187 u23 23)⟩,Z1880,(R u100 Z2679 100)⟩,⟨⟨Z610,Z3741,Z610,Z610⟩,(R (R u91 Z1371 91) u95 95),(R u57 (R u43 Z2078 43) 57),Z2791⟩,⟨⟨(R u1 Z800 1),Z3876,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,Z2325,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3149 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3912,Z856,Z856⟩,Z1520,Z2348⟩,⟨⟨(R u71 Z302 71),Z3413,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4002,Z1032,Z1032⟩,(R u100 Z1730 100),Z2579⟩,⟨⟨(R u43 Z478 43),Z3608,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1921 6),Z2706⟩,⟨⟨(R u6 Z651 6),Z3783,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1405 91),Z2150,(R u55 (R Z2829 u23 23) 55)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3205 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3934,Z892,Z892⟩,(R u31 Z1589 31),(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1827 100),(R Z2618 u59 59)⟩,⟨⟨Z539,Z3644,Z539,Z539⟩,⟨Z1275,Z4154,Z1275,Z1275⟩,(R u7 Z1962 7),Z2755⟩,⟨⟨(R u31 (R u7 Z694 7) 31),Z3818,(R u31 (R u7 Z694 7) 31),(R u31 (R u7 Z694 7) 31)⟩,Z1421,(R (R (R u43 Z2196 43) u47 47) u59 59),(R Z2907 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3954,Z937,Z937⟩,Z1639,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z403 65),Z3509,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1103 70),Z4045,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1849 100),Z2658⟩,⟨⟨Z577,Z3713,Z577,Z577⟩,Z1312,(R Z2034 u36 36),Z2777⟩,⟨⟨(R u48 Z755 48),Z3858,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1478 u95 95),Z2305,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3353,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3976,Z986,Z986⟩,(R u65 Z1682 65),Z2547⟩,⟨⟨Z443,Z3564,Z443,Z443⟩,⟨Z1194,Z4084,Z1194,Z1194⟩,Z1886,(R u100 Z2683 100)⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,Z1375,(R u121 Z2096 121),Z2796⟩,⟨⟨(R u1 Z811 1),Z3881,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2329,Z3087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3178,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3918,Z866,Z866⟩,Z1526,Z2362⟩,⟨⟨(R u71 Z310 71),Z3424,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨Z501,Z3615,Z501,Z501⟩,⟨(R u121 Z1251 121),Z4133,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),Z2732⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1409 91),Z2158,(R u55 Z2863 55)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z3940,Z897,Z897⟩,(R Z1613 u64 64),(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3471,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4028,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1834 100),(R Z2641 u119 119)⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1283,Z4159,Z1283,Z1283⟩,(R u55 (R u7 Z1974 7) 55),Z2759⟩,⟨⟨(R u71 Z714 71),Z3825,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u31 Z1430 31),(R u100 Z2269 100),Z2911⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3324,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z951,Z3962,Z951,Z951⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z412 65),Z3517,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1857,(R Z2668 u36 36)⟩,⟨⟨Z587,Z3719,Z587,Z587⟩,(R Z1319 u122 122),(R Z2061 u112 112),Z2782⟩,⟨⟨Z771,Z3862,Z771,Z771⟩,Z1482,Z2311,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z3982,Z998,Z998⟩,Z1698,Z2557⟩,⟨⟨Z453,Z3570,Z453,Z453⟩,⟨Z1202,Z4088,Z1202,Z1202⟩,Z1895,(R u100 Z2687 100)⟩,⟨⟨(R Z627 u69 69),Z3761,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R u121 Z2109 121),Z2802⟩,⟨⟨(R u65 Z828 65),Z3898,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1506,(R u48 Z2333 48),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3183 u58 58) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3926,Z875,Z875⟩,Z1533,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3432,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4010,Z1048,Z1048⟩,(R u43 Z1763 43),(R Z2593 u122 122)⟩,⟨⟨(R Z522 u107 107),Z3619,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4137,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1944 70),(R Z2747 u119 119)⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1413,(R Z2167 u122 122),Z2896⟩⟩,⟨⟨⟨Z88,Z3308,Z88,Z88⟩,⟨(R (R Z924 u23 23) u27 27),Z3944,(R (R Z924 u23 23) u27 27),(R (R Z924 u23 23) u27 27)⟩,Z1629,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z382 1),Z3483,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4034,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1840 100),(R Z2645 u119 119)⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨(R Z1293 u58 58),Z4165,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1993 71),Z2764⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3968,Z973,Z973⟩,(R u1 Z1659 1),(R u121 Z2529 121)⟩,⟨⟨Z425,Z3531,Z425,Z425⟩,⟨Z1176,Z4058,Z1176,Z1176⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨(R Z601 u5 5),Z3733,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1356 91),(R u57 Z2072 57),Z2786⟩,⟨⟨(R Z791 u112 112),Z3868,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1488,Z2317,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,(R Z1715 u36 36),(R Z2565 u58 58)⟩,⟨⟨Z460,Z3591,Z460,Z460⟩,⟨Z1212,Z4096,Z1212,Z1212⟩,(R Z1904 u69 69),Z2691⟩,⟨⟨(R u6 Z635 6),Z3767,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2124,(R u55 Z2807 55)⟩,⟨⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1511,Z2337,(R Z3101 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3137 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3907,Z849,Z849⟩,Z1517,(R u48 Z2343 48)⟩,⟨⟨(R u7 Z296 7),Z3390,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1025 u5 5) u23 23),Z3997,(R (R Z1025 u5 5) u23 23),(R (R Z1025 u5 5) u23 23)⟩,Z1724,Z2571⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4114,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),(R u55 Z2701 55)⟩,⟨⟨(R u6 Z647 6),Z3778,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1402 91),(R (R Z2141 u44 44) u58 58),(R u63 (R u55 Z2817 55) 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3931,Z884,Z884⟩,(R u31 (R (R Z1555 u23 23) u27 27) 31),Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3439,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,(R u55 Z2606 55)⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,⟨Z1271,Z4150,Z1271,Z1271⟩,(R u70 Z1951 70),(R Z2752 u119 119)⟩,⟨⟨Z686,Z3813,Z686,Z686⟩,Z1418,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3317,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3951,Z931,Z931⟩,(R Z1636 u95 95),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1846 100),Z2651⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,Z1301,Z2011,Z2770⟩,⟨⟨(R u48 Z749 48),Z3840,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1475 u95 95),(R (R Z2302 u47 47) u61 61),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3341,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3973,Z978,Z978⟩,(R u65 Z1676 65),Z2542⟩,⟨⟨Z437,Z3559,Z437,Z437⟩,⟨Z1190,Z4079,Z1190,Z1190⟩,Z1881,Z2680⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,(R u91 Z1372 91),(R u57 (R u43 Z2080 43) 57),Z2792⟩,⟨⟨(R u1 Z802 1),Z3877,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2326,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3150 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3913,Z858,Z858⟩,Z1522,Z2354⟩,⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,(R u100 Z1731 100),Z2580⟩,⟨⟨(R u43 Z481 43),Z3610,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R Z1237 u27 27),Z4119,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1923 6),Z2707⟩,⟨⟨(R u6 Z653 6),Z3784,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1406 91),Z2152,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3206 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3935,Z894,Z894⟩,(R u31 Z1590 31),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1828 100),Z2629⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1277,Z4155,Z1277,Z1277⟩,(R u7 Z1965 7),Z2756⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1427,(R u100 Z2263 100),(R Z2908 u119 119)⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨(R u91 Z939 91),Z3957,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1640,Z2511⟩,⟨⟨(R u65 Z405 65),Z3510,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4046,Z1105,Z1105⟩,(R u100 Z1850 100),Z2660⟩,⟨⟨Z578,Z3715,Z578,Z578⟩,Z1316,(R u100 Z2038 100),Z2779⟩,⟨⟨(R u48 Z758 48),Z3859,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1479,Z2306,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3359,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3979,Z990,Z990⟩,(R u65 Z1684 65),Z2548⟩,⟨⟨Z448,Z3566,Z448,Z448⟩,⟨Z1196,Z4085,Z1196,Z1196⟩,Z1889,Z2684⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,Z1386,(R u121 Z2098 121),Z2797⟩,⟨⟨Z814,Z3895,Z814,Z814⟩,Z1500,(R u48 Z2330 48),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3921,Z868,Z868⟩,Z1528,Z2363⟩,⟨⟨(R u71 Z311 71),Z3425,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4007,Z1041,Z1041⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨(R u91 Z503 91),Z3616,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1252 121),Z4134,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2733⟩,⟨⟨(R u70 Z668 70),Z3793,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1410 91),Z2161,(R u55 Z2865 55)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3301,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3941,Z898,Z898⟩,Z1626,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3472,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4029,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1836 100),(R Z2642 u119 119)⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R u55 (R u7 Z1977 7) 55),Z2760⟩,⟨⟨(R u71 Z717 71),Z3827,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u31 Z1431 31),(R (R Z2272 u107 107) u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3325,Z188,Z188⟩,⟨Z963,Z3965,Z963,Z963⟩,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨Z417,Z3519,Z417,Z417⟩,⟨(R (R Z1158 u95 95) u119 119),Z4054,(R (R Z1158 u95 95) u119 119),(R (R Z1158 u95 95) u119 119)⟩,Z1860,(R Z2670 u36 36)⟩,⟨⟨Z590,Z3721,Z590,Z590⟩,(R Z1320 u122 122),Z2064,Z2783⟩,⟨⟨Z777,Z3863,Z777,Z777⟩,Z1485,Z2312,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3983,Z999,Z999⟩,Z1699,Z2560⟩,⟨⟨Z454,Z3581,Z454,Z454⟩,⟨Z1204,Z4091,Z1204,Z1204⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨(R Z628 u69 69),Z3762,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R Z2112 u107 107),Z2803⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2334,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3184 u58 58) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3927,Z876,Z876⟩,(R u31 Z1537 31),(R Z2376 u112 112)⟩,⟨⟨Z315,Z3433,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4011,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1769 u36 36),Z2594⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨(R u121 Z1260 121),Z4138,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),(R Z2748 u119 119)⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R Z2168 u122 122),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3311 u112 112) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3945,Z925,Z925⟩,Z1631,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z383 1),Z3486,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4035,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1841 100),(R Z2646 u119 119)⟩,⟨⟨Z560,Z3690,Z560,Z560⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2765⟩,⟨⟨(R u71 Z730 71),Z3833,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R (R Z2297 u47 47) u61 61),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3333,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z974,Z3969,Z974,Z974⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨Z428,Z3545,Z428,Z428⟩,⟨Z1178,Z4059,Z1178,Z1178⟩,(R Z1875 u5 5),(R u100 Z2676 100)⟩,⟨⟨(R Z602 u5 5),Z3735,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1368 91),(R u57 Z2074 57),Z2787⟩,⟨⟨Z792,Z3873,Z792,Z792⟩,Z1490,Z2320,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z3989,Z1003,Z1003⟩,(R Z1716 u36 36),(R Z2566 u58 58)⟩,⟨⟨Z463,Z3593,Z463,Z463⟩,⟨Z1213,Z4097,Z1213,Z1213⟩,Z1905,(R u100 Z2692 100)⟩,⟨⟨(R u6 Z638 6),Z3769,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,Z2126,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z837 65),Z3903,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2339,(R Z3102 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3138 121),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z850,Z3908,Z850,Z850⟩,Z1518,(R u48 Z2345 48)⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z3403,(R (R u7 (R Z298 u5 5) 7) u23 23),(R (R u7 (R Z298 u5 5) 7) u23 23)⟩,⟨(R (R Z1027 u5 5) u23 23),Z3998,(R (R Z1027 u5 5) u23 23),(R (R Z1027 u5 5) u23 23)⟩,Z1725,Z2573⟩,⟨⟨Z473,Z3603,Z473,Z473⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),(R u55 Z2703 55)⟩,⟨⟨(R u6 Z648 6),Z3780,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1403 91),(R Z2142 u58 58),(R u63 (R u55 Z2820 55) 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3932,Z886,Z886⟩,Z1587,(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4019,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1798 u107 107),(R u55 Z2607 55)⟩,⟨⟨Z533,Z3641,Z533,Z533⟩,⟨Z1272,Z4151,Z1272,Z1272⟩,Z1952,Z2753⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1419,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3952,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1637 u95 95),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3505,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1847 100),Z2652⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,Z1306,(R u48 Z2019 48),Z2771⟩,⟨⟨Z751,Z3841,Z751,Z751⟩,(R Z1476 u95 95),Z2303,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3974,Z981,Z981⟩,(R u65 Z1679 65),Z2544⟩,⟨⟨Z440,Z3560,Z440,Z440⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,Z1883,(R u100 Z2681 100)⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,(R (R u91 Z1373 91) u95 95),(R u57 Z2081 57),Z2793⟩,⟨⟨(R u1 Z804 1),Z3878,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2327,Z3085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3155 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3914,Z860,Z860⟩,Z1523,Z2360⟩,⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,(R u100 Z1733 100),Z2583⟩,⟨⟨(R u43 Z487 43),Z3611,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4120,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1924 6),(R u55 Z2712 55)⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1407 91),Z2154,(R u55 Z2860 55)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3207 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3936,Z895,Z895⟩,(R u31 Z1593 31),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1830 100),Z2630⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1280,Z4156,Z1280,Z1280⟩,(R u55 (R u7 Z1968 7) 55),Z2757⟩,⟨⟨(R u31 (R u7 Z700 7) 31),Z3823,(R u31 (R u7 Z700 7) 31),(R u31 (R u7 Z700 7) 31)⟩,Z1428,(R u100 Z2264 100),(R Z2909 u119 119)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3322,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z942 91),Z3958,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z409 65),Z3512,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1851 100),Z2662⟩,⟨⟨Z579,Z3716,Z579,Z579⟩,(R Z1317 u122 122),(R u100 Z2043 100),Z2780⟩,⟨⟨Z760,Z3860,Z760,Z760⟩,(R Z1480 u95 95),Z2307,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,Z3980,Z994,Z994⟩,Z1687,Z2551⟩,⟨⟨Z450,Z3568,Z450,Z450⟩,⟨Z1198,Z4086,Z1198,Z1198⟩,Z1890,(R u100 Z2685 100)⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,Z1387,(R u121 Z2100 121),Z2800⟩,⟨⟨(R u65 Z821 65),Z3896,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R u48 Z2331 48),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3922,Z872,Z872⟩,Z1531,Z2365⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4008,Z1043,Z1043⟩,(R u43 Z1757 43),(R Z2591 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3617,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4135,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨(R u70 Z670 70),Z3799,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1411 91),(R Z2164 u122 122),(R u55 Z2869 55)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3303,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3942,Z902,Z902⟩,Z1627,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3473,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z4030,Z1079,Z1079⟩,(R u100 Z1837 100),(R Z2643 u119 119)⟩,⟨⟨Z556,Z3666,Z556,Z556⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1988 71),Z2761⟩,⟨⟨(R u71 Z721 71),Z3828,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z970,Z3966,Z970,Z970⟩,(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1866,(R Z2672 u36 36)⟩,⟨⟨Z596,Z3722,Z596,Z596⟩,(R Z1321 u122 122),(R u57 (R u43 Z2067 43) 57),Z2784⟩,⟨⟨(R Z787 u112 112),Z3864,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,Z2313,(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3984,Z1000,Z1000⟩,Z1701,(R Z2562 u58 58)⟩,⟨⟨Z457,Z3582,Z457,Z457⟩,⟨Z1207,Z4093,Z1207,Z1207⟩,(R Z1901 u69 69),(R u100 Z2689 100)⟩,⟨⟨(R Z631 u69 69),Z3763,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1391,Z2117,Z2804⟩,⟨⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,Z2335,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3187,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3928,Z878,Z878⟩,(R u63 (R u31 Z1538 31) 63),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4012,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1773 100),(R u55 Z2595 55)⟩,⟨⟨Z528,Z3627,Z528,Z528⟩,⟨(R u121 Z1261 121),Z4147,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),(R Z2749 u119 119)⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R Z2169 u122 122),Z2899⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3313 u112 112) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3946,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1633,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z385 1),Z3491,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4037,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1842 100),Z2647⟩,⟨⟨Z563,Z3692,Z563,Z563⟩,(R Z1295 u58 58),(R u71 Z1999 71),Z2766⟩,⟨⟨(R Z735 u95 95),Z3835,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1460,(R (R Z2299 u47 47) u61 61),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3335,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z975,Z3970,Z975,Z975⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,⟨Z1181,Z4060,Z1181,Z1181⟩,(R Z1876 u5 5),Z2677⟩,⟨⟨Z607,Z3737,Z607,Z607⟩,(R (R u91 Z1369 91) u95 95),(R u43 Z2075 43),Z2788⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2323,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3385,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3990,Z1004,Z1004⟩,(R u100 Z1720 100),(R Z2567 u58 58)⟩,⟨⟨Z466,Z3595,Z466,Z466⟩,⟨Z1214,Z4098,Z1214,Z1214⟩,(R u6 Z1909 6),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,Z2135,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z840,Z3904,Z840,Z840⟩,Z1513,(R u48 Z2340 48),Z3103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3148 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3911,Z854,Z854⟩,Z1519,Z2346⟩,⟨⟨(R u71 Z301 71),Z3412,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1028 u5 5) u23 23),Z4001,(R (R Z1028 u5 5) u23 23),(R (R Z1028 u5 5) u23 23)⟩,Z1727,Z2577⟩,⟨⟨Z474,Z3606,Z474,Z474⟩,⟨(R u57 Z1234 57),Z4117,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1920 6),(R u55 Z2704 55)⟩,⟨⟨(R u6 Z650 6),Z3782,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1404 91),(R (R Z2143 u44 44) u58 58),(R u63 (R u55 Z2823 55) 63)⟩⟩,⟨⟨⟨Z35,Z3204,Z35,Z35⟩,⟨Z889,Z3933,Z889,Z889⟩,(R u31 Z1588 31),(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1826 100),(R u55 Z2613 55)⟩,⟨⟨Z538,Z3642,Z538,Z538⟩,⟨Z1274,Z4153,Z1274,Z1274⟩,Z1958,Z2754⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R Z2906 u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3953,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1638 u95 95),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3508,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1848 100),Z2656⟩,⟨⟨Z575,Z3712,Z575,Z575⟩,Z1307,(R u48 Z2025 48),Z2776⟩,⟨⟨(R u48 Z752 48),Z3854,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1477 u95 95),Z2304,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3352,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z3975,Z984,Z984⟩,(R u65 Z1681 65),Z2545⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨Z1193,Z4083,Z1193,Z1193⟩,Z1884,Z2682⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,(R (R u91 Z1374 91) u95 95),(R u57 Z2083 57),Z2794⟩,⟨⟨(R u1 Z808 1),Z3879,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2328,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3917,Z863,Z863⟩,Z1525,Z2361⟩,⟨⟨(R u71 Z309 71),Z3422,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,Z1736,Z2586⟩,⟨⟨(R Z495 u27 27),Z3613,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 Z1249 121),Z4121,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1408 91),Z2156,(R u55 Z2862 55)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3209 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3939,Z896,Z896⟩,(R u31 Z1595 31),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1833 100),Z2636⟩,⟨⟨(R Z552 u44 44),Z3661,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1281,Z4158,Z1281,Z1281⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨(R u31 (R u7 Z703 7) 31),Z3824,(R u31 (R u7 Z703 7) 31),(R u31 (R u7 Z703 7) 31)⟩,(R u31 Z1429 31),Z2265,(R Z2910 u119 119)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3323,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,Z3961,Z947,Z947⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3515,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2665⟩,⟨⟨Z580,Z3718,Z580,Z580⟩,(R Z1318 u122 122),(R u100 Z2049 100),Z2781⟩,⟨⟨Z766,Z3861,Z766,Z766⟩,Z1481,Z2309,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z3981,Z995,Z995⟩,Z1693,Z2553⟩,⟨⟨Z451,Z3569,Z451,Z451⟩,⟨Z1200,Z4087,Z1200,Z1200⟩,Z1892,Z2686⟩,⟨⟨Z625,Z3760,Z625,Z625⟩,Z1388,(R u121 Z2107 121),Z2801⟩,⟨⟨(R u65 Z824 65),Z3897,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R u48 Z2332 48),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3925,Z873,Z873⟩,Z1532,Z2372⟩,⟨⟨(R u71 Z313 71),Z3428,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4009,Z1045,Z1045⟩,(R u43 Z1760 43),(R Z2592 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3618,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4136,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1941 70),Z2745⟩,⟨⟨(R u70 Z673 70),Z3800,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,(R Z2166 u122 122),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z919 u23 23) u27 27),Z3943,(R (R Z919 u23 23) u27 27),(R (R Z919 u23 23) u27 27)⟩,Z1628,Z2488⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4032,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1839 100),Z2644⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1991 71),Z2762⟩,⟨⟨(R u71 Z723 71),Z3829,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u31 Z1440 31),Z2281,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3967,Z972,Z972⟩,(R u1 Z1656 1),(R u121 Z2528 121)⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨Z1174,Z4057,Z1174,Z1174⟩,Z1869,Z2674⟩,⟨⟨Z599,Z3724,Z599,Z599⟩,(R u91 Z1350 91),(R u57 Z2070 57),Z2785⟩,⟨⟨(R Z789 u112 112),Z3866,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1487,Z2315,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1710,(R Z2563 u58 58)⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨Z1210,Z4095,Z1210,Z1210⟩,(R Z1902 u69 69),(R u100 Z2690 100)⟩,⟨⟨Z633,Z3764,Z633,Z633⟩,Z1392,Z2122,Z2805⟩,⟨⟨(R u65 Z834 65),Z3901,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1510,Z2336,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3192,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3929,Z880,Z880⟩,(R u63 (R u31 Z1544 31) 63),(R Z2378 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3436,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1775 100),Z2597⟩,⟨⟨Z529,Z3632,Z529,Z529⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,(R u70 Z1949 70),(R Z2750 u119 119)⟩,⟨⟨(R u70 Z679 70),Z3810,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z2900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3314 u112 112) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3947,Z928,Z928⟩,(R Z1634 u95 95),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3495,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4039,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1843 100),Z2648⟩,⟨⟨Z566,Z3696,Z566,Z566⟩,Z1296,(R u71 Z2002 71),Z2767⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,Z1462,(R (R Z2300 u47 47) u61 61),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3337,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3971,Z976,Z976⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨Z433,Z3550,Z433,Z433⟩,⟨(R Z1186 u23 23),Z4061,(R Z1186 u23 23),(R Z1186 u23 23)⟩,Z1879,Z2678⟩,⟨⟨Z609,Z3739,Z609,Z609⟩,(R (R u91 Z1370 91) u95 95),(R u57 (R u43 Z2076 43) 57),Z2790⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2324,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3386,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1009,Z3993,Z1009,Z1009⟩,(R u100 Z1721 100),Z2568⟩,⟨⟨Z468,Z3596,Z468,Z468⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,(R u6 Z1912 6),Z2695⟩,⟨⟨(R u6 Z642 6),Z3775,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1396 u27 27),(R (R Z2138 u44 44) u58 58),(R u55 Z2812 55)⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,Z1514,(R u48 Z2341 48),(R Z3104 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471442 ok2471442)
