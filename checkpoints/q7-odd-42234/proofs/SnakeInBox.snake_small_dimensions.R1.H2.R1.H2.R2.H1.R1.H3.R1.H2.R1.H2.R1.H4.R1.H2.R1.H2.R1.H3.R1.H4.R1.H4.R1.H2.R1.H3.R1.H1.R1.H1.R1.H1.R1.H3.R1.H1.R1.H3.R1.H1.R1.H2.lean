import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007699) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 1106053) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 999917878962176150)) (node (node (lf 9961593105864873607174) (lf 3514795) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 15704342535) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 9298167940976811278492)) (node (node (lf 84023517546408279781031942) (lf 3359031) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 126455112319016) (lf 12550856883) (lf 12550856883)) (lf 1486230763086635074) (lf 6913024035)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 128657222615126) (lf 66524279119897) (lf 66524279119897)) (lf 1712335) (lf 1071986469458493610))) (node (node (node (lf 1597587) (lf 8523849851) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1572997) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 14564384981)) (node (node (lf 1187977) (lf 3260687) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953868503918561476612) (lf 123710025195679)) (node (node (lf 84628054144109948558278664) (lf 3211583) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 15839568068)) (node (node (lf 53328528793625) (lf 3178857) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116994424628740264) (lf 139653010145376) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14295916691) (lf 130307900350637))) (node (node (node (lf 581639) (lf 16980476092) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 16644087928) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 999920078253867210)) (node (node (lf 10403111059) (lf 3195163) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 15704342545) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3244363) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 6644129827) (lf 3391859) (lf 6644129827) (lf 6644129827)) (lf 105016045559987) (lf 51132995510293) (lf 69826438291535))) (node (node (node (lf 1286289) (lf 17114579134) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 12482723847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 123709890977997)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460905) (lf 15033171992) (lf 12953460905) (lf 12953460905)) (lf 13356277897) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 100617327796375) (lf 16644571256) (lf 100617327796375) (lf 100617327796375)) (lf 14027448523) (lf 59930565173291)) (node (node (lf 88255274378863047984037892) (lf 3391869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 990910679573102740) (lf 140203773485263)))) (node (node (node (node (lf 548871) (lf 679987) (lf 548871) (lf 548871)) (node (lf 30239724199971) (lf 1187973) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 1777753)) (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 5570650179) (lf 53332690001999)) (node (node (lf 118209782210711) (lf 3522871) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 139649252048936) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 1876069)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719541) (lf 15034171488) (lf 106115288719541) (lf 106115288719541)) (lf 15101206733) (lf 68726792478821))) (node (node (node (lf 73733) (lf 8523833403) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 14362386518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11732412989545260630046) (lf 16711885015)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 14295802051) (lf 140202833862863)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916265447603) (lf 116560447045686) (lf 103916265447603) (lf 103916265447603)) (lf 6241787981) (lf 129757741613220)) (node (node (lf 106113677910173) (lf 3359083) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638710399027) (lf 138553766936676) (lf 34638710399027) (lf 34638710399027)) (lf 14698569923) (lf 15906676941))) (node (node (node (lf 1630343) (lf 139104060407996) (lf 1630343) (lf 1630343)) (node (lf 101716705222793) (lf 17046741118) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833775) (lf 999919527894007962)) (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 16912449553) (lf 16040452263) (lf 16040452263)) (lf 14430036163) (lf 53332690051161)) (node (node (lf 1286173) (lf 3490127) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 126456320278586) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 8121016421)) (node (node (lf 12013838499) (lf 3539315) (lf 12013838499) (lf 12013838499)) (lf 105015911276699) (lf 12544200348022960848916) (lf 16040943847))) (node (node (node (lf 1679493) (lf 3187075) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 14227767303) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 954848892909928580) (lf 3244331) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959857203) (lf 16643981336) (lf 3959857203) (lf 3959857203)) (lf 14564335813) (lf 1013431976714764496)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 828762948696850582) (lf 14631469140) (lf 828762948696850582) (lf 828762948696850582)) (lf 13893198023) (lf 109412288176133265261609034)) (node (node (lf 125905692565667) (lf 3506557) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 52232641470487) (lf 9372022478413690945710)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 11275378728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 66526963769431)) (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 196625) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 963870386419851398) (lf 3359035) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339638579237) (lf 116560312827956) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 16644784248) (lf 136902151184567) (lf 136902151184567)) (lf 5704933443) (lf 68726792429613))) (node (node (node (lf 1122437) (lf 68726792364093) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 15033475168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 16711950553)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1785873) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 125356540198966) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 7449927751)) (node (node (lf 1008894837821505680) (lf 3309933) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638576115755) (lf 138553901154406) (lf 34638576115755) (lf 34638576115755)) (lf 51133264076883) (lf 139104127590605))) (node (node (node (lf 756683911430455428) (lf 1720444884832075870) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828759099802157192) (lf 196615) (lf 828759099802157192) (lf 828759099802157192)) (lf 9371810785588751548574) (lf 53332555767837)) (node (node (lf 29139004465171) (lf 3522851) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369121227842879504) (lf 11274616856) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15503909063) (lf 53332555735073)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 139650460008506) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 197920146899044)) (node (node (lf 801734203301724323) (lf 3424633) (lf 801734203301724323) (lf 801734203301724323)) (lf 855787295844221098) (lf 121510599237781) (lf 17114718439))) (node (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 1785863) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305118368) (lf 123709890928845)) (node (node (lf 47830433718291) (lf 3178801) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 100066832859176) (lf 3691405347) (lf 3691405347)) (lf 972891882010476680) (lf 1013431976446263456)) (node (node (lf 8117414157133615939732) (lf 3539287) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 109412288167125515646877738)) (node (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 12617996333166656897046) (lf 15906513073)))) (node (node (node (node (lf 1204359) (lf 16711876792) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 12214902838) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808193998979228) (lf 53332287332377)) (node (node (lf 139273) (lf 3326221) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 12913288357932668928030)) (node (node (lf 31338296188951) (lf 3522875) (lf 31338296188951) (lf 31338296188951)) (node (lf 29140480991253) (lf 125356405981236) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 6778560549)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 12470386349580669698066) (lf 15906726093))) (node (node (node (lf 1105927) (lf 14020088513050138345532) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 15436128358) (lf 3825541157) (lf 3825541157)) (lf 140200686117047) (lf 122610379350171)) (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 15301640209) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571348) (lf 138550679928886) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665754) (lf 139653681234026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51132995624981) (lf 69826438324327))) (node (node (node (lf 237573) (lf 14093884496544365527102) (lf 237573) (lf 237573)) (node (lf 58827026554915) (lf 12080021511) (lf 58827026554915) (lf 58827026554915)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 1572888) (lf 12953460911) (lf 12953460911)) (lf 127008023109831) (lf 12986944728738332016672)) (node (node (lf 6241361941) (lf 3342675) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091763) (lf 15033958496) (lf 105015777091763) (lf 105015777091763)) (lf 6375989319) (lf 1925227)) (node (node (lf 29140078370853) (lf 3539321) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 17114718383))) (node (node (node (lf 253959) (lf 3350935) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 15301640199) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 139103322218653)) (node (node (lf 47832446984211) (lf 3424565) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282405043) (lf 117659019165736) (lf 12282405043) (lf 12282405043)) (lf 118761216049288) (lf 6778806339)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 14631485526) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412365) (lf 130307900137643)) (node (node (lf 8412526040113556504708) (lf 3539327) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 122610110881991) (lf 130857723101360))))) (node (node (node (node (node (lf 286725) (lf 1007667) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 139269) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 972895731106496662)) (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 15704580202) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 9298154428528259072156)) (node (node (lf 100615985488019) (lf 3408183) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 128654135607336) (lf 12282388643) (lf 12282388643)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 15101206735) (lf 129758144315562))) (node (node (node (lf 1597603) (lf 8389615723) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 14227767301) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 136903762043093)) (node (node (lf 1319057) (lf 3293455) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 12483436602) (lf 1433647) (lf 1433647)) (lf 11953940561512599404548) (lf 123710025162959)) (node (node (lf 84628054252200188107210772) (lf 3244351) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363446580124630417428) (lf 139650057355316) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 15839568036)) (node (node (lf 53328528777241) (lf 3211625) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120780456) (lf 126459138850916) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14698602707) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 16980345020) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 16912449541) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866551) (lf 999920078253867162)) (node (node (lf 12013723795) (lf 3244315) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 15704662122) (lf 12819226795) (lf 12819226795)) (lf 12027664488512300269574) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 14631256122) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 15503769766)) (node (node (lf 87650737709102135901454371) (lf 3424627) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559979) (lf 12544200349672429731908) (lf 69826438291503))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 15301640216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14564335815) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 16913006716) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860077) (lf 1761367) (lf 140203773485231)))) (node (node (node (node (lf 286739) (lf 1666398938913718322) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 196613) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 53332287348821)) (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 819742003734659206) (lf 3178809) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 100067638165556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206375243971) (lf 7315693667)) (node (node (lf 10805829783) (lf 3195235) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 15302606948) (lf 101717107974313) (lf 101717107974313)) (lf 1843409) (lf 68726792478797))) (node (node (node (lf 172037) (lf 8255266875) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 1785861) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11732696719070832476190) (lf 15101272277)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 15369543875) (lf 140202833862815)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (lf 7315529805) (lf 1892455)) (node (node (lf 123708011454623) (lf 3391851) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399019) (lf 139653278580836) (lf 34638710399019) (lf 34638710399019)) (lf 14698569875) (lf 15906676909))) (node (node (node (lf 1122313) (lf 2089087) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 1187847) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551833759) (lf 1810525)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 16912621692) (lf 16040583343) (lf 16040583343)) (lf 15503777987) (lf 53332690051105)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 128655343566906) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 6913040425)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 12544200349672429617172) (lf 17114718443))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 14228185172) (lf 129204227498147) (lf 129204227498147)) (lf 106115288670369) (lf 121510733455517)) (node (node (lf 954862087049461892) (lf 3260715) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557187619) (lf 16912449560) (lf 3557187619) (lf 3557187619)) (lf 14027366537) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 123159530176596) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 109412288176133265261609002)) (node (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 11658617006051033448476) (lf 47834326425623) (lf 16040960209)))) (node (node (node (node (lf 1204357) (lf 206716306915384) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 12080021509) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401697948) (lf 53332287348761)) (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 1187864) (lf 15906218155) (lf 15906218155)) (lf 14161600707) (lf 69825364418639)) (node (node (lf 18143619768341) (lf 3391803) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638579221) (lf 117659824472116) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 55531981545509)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297257) (lf 16913219708) (lf 136901614297257) (lf 136901614297257)) (lf 5704933395) (lf 13429720636300764741676))) (node (node (node (lf 1220741) (lf 1711436586065690716) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 1117015867454570708)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 1786001) (lf 7449468967) (lf 7449468967)) (lf 14295867589) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 126456051843126) (lf 101716973625493) (lf 101716973625493)) (lf 100344827939109294114947140) (lf 7449927719)) (node (node (lf 1008911880453079184) (lf 3342701) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 34638576115739) (lf 139653412798566) (lf 34638576115739) (lf 34638576115739)) (lf 48933972369477) (lf 139104127590573))) (node (node (node (lf 237585) (lf 1720444884832075838) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 1105944) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 12080021528) (lf 11879702701) (lf 11879702701)) (lf 118211393151171) (lf 12986944728738600517712)) (node (node (lf 4093911069) (lf 3162451) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 14228652116) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 197918938923048)) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (lf 855787295844221082) (lf 119311307415701) (lf 16040911055))) (node (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 1785991) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305052832) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 3309873) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 102265856147496) (lf 3691405331) (lf 3691405331)) (lf 114362498449544) (lf 1013430876934635680)) (node (node (lf 1302559) (lf 3178845) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 136353669906516) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 109412288176132714901618730)) (node (node (lf 125906229502117) (lf 3441023) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 12617969311018801217558) (lf 15973843152)))) (node (node (node (node (lf 1335431) (lf 16711876792) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 66526426865689)) (node (node (lf 270353) (lf 3162383) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 123710025195735)) (node (node (lf 48930482233367) (lf 3178813) (lf 48930482233367) (lf 48930482233367)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184553) (lf 128657893703776) (lf 136902151184553) (lf 136902151184553)) (lf 14430150867) (lf 15906726061))) (node (node (node (lf 73735) (lf 1711436585126035516) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 15704342533) (lf 2751766537) (lf 2751766537)) (lf 140200686117039) (lf 121510733439179)) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 15302008932) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 9371954918371161194702)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (node (lf 828761849185206420) (lf 139650191573046) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 2885984291) (lf 3309935) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 46734814781461) (lf 61030076833839))) (node (node (node (lf 368645) (lf 140203773386943) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 12839366271999003951132)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 14227767320) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 12986944727638820388896)) (node (node (lf 6241624093) (lf 3375445) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957927) (lf 15302393956) (lf 101717107957927) (lf 101717107957927)) (lf 7449731143) (lf 61030211084387)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 990910679573217428) (lf 140203773485287))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 15301927012) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 3473717) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 14631108648) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 6778806307)) (node (node (lf 6375612447) (lf 3277151) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (lf 1513254010252525584) (lf 131407411765419)) (node (node (lf 8412526040113757855876) (lf 57349) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 122610110881943) (lf 15973613744))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 999917878962077846)) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 16643981319) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 9298167940976408625308)) (node (node (lf 118208171532435) (lf 3424567) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 136350717116456) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 11511308765289750265880) (lf 138552827412566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15101206733) (lf 130857655943338))) (node (node (node (lf 873787397950718084) (lf 8389615675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 14228168788) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 15101272279)) (node (node (lf 1450129) (lf 3326223) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 1572881) (lf 3288719399) (lf 3288719399)) (lf 11953940565910645915652) (lf 140202833862871)) (node (node (lf 84628054252196339615170568) (lf 3277119) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363464594523139899412) (lf 102266795671606) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497035) (lf 15369535652)) (node (node (lf 10625473221738958618640) (lf 3228009) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1116998273120764072) (lf 128658162139236) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14430134467) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 101716168335497) (lf 16912523388) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 12013756563) (lf 3277083) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 16643981329) (lf 16040452267) (lf 16040452267)) (lf 12027736546106338197510) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3457357) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 11208532131) (lf 3473779) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 12544200349672429731860) (lf 13503516619794991923246))) (node (node (node (lf 1679505) (lf 140203706269886) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 1572871) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 117110136348821) (lf 3162411) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 15435874328) (lf 1466419) (lf 1466419)) (lf 14027382921) (lf 123709890961569)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530086) (lf 17047224446) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966989007) (lf 61030076801067)) (node (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860061) (lf 52232775720983) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 1728691) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 1089560) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 66526426882133)) (node (node (lf 1695879) (lf 3326217) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 963857191810515078) (lf 3227961) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 6778806309)) (node (node (lf 12819112095) (lf 3260771) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297269) (lf 15436824678) (lf 136901614297269) (lf 136901614297269)) (lf 1728595) (lf 68726792478765))) (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 8486322021408760414342) (lf 1785989) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405495) (lf 136904298930389)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 14362001425) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 14631223350) (lf 99517816152213) (lf 99517816152213)) (lf 6241755205) (lf 7449927779)) (node (node (lf 123708011454621) (lf 3441003) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 128658296356966) (lf 34638710399003) (lf 34638710399003)) (lf 8043744303020015894674) (lf 16980484301))) (node (node (node (lf 9739988966106397196292) (lf 69827243532351) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792726454291169416) (lf 1105937) (lf 792726454291169416) (lf 792726454291169416)) (lf 7084410014100092207262) (lf 53332555767885)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 17046683665) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430101703) (lf 53332690018385)) (node (node (lf 4093878299) (lf 3211601) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 136351925076026) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 8121016361)) (node (node (lf 12013854883) (lf 3375481) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 119311307530437) (lf 16040943823))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 14362001415) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 139103053766861)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 17046683672) (lf 3557187603) (lf 3557187603)) (lf 14564335753) (lf 1013431976714764448)) (node (node (lf 14832345237) (lf 3473751) (lf 14832345237) (lf 14832345237)) (node (lf 855784546461073558) (lf 125358553464916) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714443) (lf 109411845445267746617638954)) (node (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227884572) (lf 52232641372183) (lf 16040960177)))) (node (node (node (node (lf 1335429) (lf 2040024) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 66526426882073)) (node (node (lf 927837191354318982) (lf 3260685) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 14161633475) (lf 69825364418591)) (node (node (lf 31337759301653) (lf 3440955) (lf 31337759301653) (lf 31337759301653)) (node (lf 33538661834789) (lf 14631206964) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 7315693637)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703145) (lf 17047437438) (lf 106115288703145) (lf 106115288703145)) (lf 5839151171) (lf 15906726117))) (node (node (node (lf 1351813) (lf 1711436586065690684) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 15301910628) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372719) (lf 122610379350227)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 15033171985) (lf 7449600047) (lf 7449600047)) (lf 15369609413) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 128655075131446) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 1008911880453062800) (lf 3162479) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 67624193450011) (lf 136355146301546) (lf 67624193450011) (lf 67624193450011)) (lf 48933972369429) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 1720444884831944766) (lf 368657) (lf 368657)) (node (lf 58827026571307) (lf 11274616839) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588483047582) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 12214255640) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 12986944728738600517664)) (node (node (lf 6241394717) (lf 3227987) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 14362869846) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 197920146898984)) (node (node (lf 29139809902627) (lf 3473785) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 121510330671253) (lf 16040911023))) (node (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 15033171975) (lf 129205167022243) (lf 129205167022243)) (lf 869299194036617376) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 3375413) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 12886278184) (lf 3959840803) (lf 3959840803)) (lf 118760544960648) (lf 6913040483)) (node (node (lf 2214846491) (lf 3277149) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 138552693194836) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 12617996333166656798742) (lf 15973843120)))) (node (node (node (node (lf 1597575) (lf 16711876792) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 66526963769369)) (node (node (lf 401425) (lf 3211535) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 48932092846103) (lf 3277117) (lf 48932092846103) (lf 48932092846103)) (node (lf 33538661720085) (lf 128654940913716) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 13134568224772871192612)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864792845495992488) (lf 136354475212896) (lf 864792845495992488) (lf 864792845495992488)) (lf 14698586323) (lf 139104127639781))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 15704563818) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117023) (lf 121510733373595)) (node (node (lf 12013707411) (lf 3490073) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 15435874321) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (node (lf 846776247694688404) (lf 12886425658) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 15973802182)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (node (lf 94905178115550791936065562) (lf 139654620758136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51133264076821) (lf 69826438324303))) (node (node (node (lf 630813) (lf 17114710238) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 12214255623) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 12839492374438441746460)) (node (node (lf 83418980732527781374738436) (lf 3309863) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686313) (lf 14362001432) (lf 11879686313) (lf 11879686313)) (lf 14027382981) (lf 123710025212121)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 15436611686) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 972894631594852500) (lf 131407411994831))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 15435874311) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 139103053717661)) (node (node (lf 84022336846697872777953286) (lf 3506485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 123156577386536) (lf 12148170915) (lf 12148170915)) (lf 58829040083011) (lf 7181492323)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 125358687682646) (lf 31339638497305) (lf 31339638497305)) (lf 14027448525) (lf 130857723322570)) (node (node (lf 1368103) (lf 1105925) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 122609976533143) (lf 15839396016))))) (node (node (node (node (node (lf 286727) (lf 811059) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 1089553) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 999917328870719638)) (node (node (lf 1695889) (lf 3178761) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 6644359235) (lf 1826911)) (node (node (lf 118209782145171) (lf 3506487) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 138549740404776) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 11511308765289616048152) (lf 139652339056726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1712333) (lf 1941613))) (node (node (node (lf 1089541) (lf 8523833451) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 14362001413) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 136904298930391)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 1573009) (lf 4228259887) (lf 4228259887)) (lf 13758931139) (lf 123710025162911)) (node (node (lf 84628054252200188107210760) (lf 3309887) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11363464596172608667668) (lf 12886392886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 129757741613220)) (node (node (lf 10625756950164884652048) (lf 3309929) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 14430134419) (lf 16980484325))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 17046683653) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 16644186232) (lf 12819226791) (lf 12819226791)) (lf 12027736550504384708614) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3457359) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 125356808634426) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 11476967587) (lf 3506547) (lf 11476967587) (lf 11476967587)) (lf 103916399648939) (lf 12544182333624451366932) (lf 13503584176538181550126))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 1572999) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 810733704834072708) (lf 3195179) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 15704342552) (lf 3691421747) (lf 3691421747)) (lf 14564253833) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530070) (lf 117661971955796) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040730831) (lf 58830516477995)) (node (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 52232641470535) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 1720498) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 11274616837) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084401006900703232156) (lf 48934106603545)) (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 69825498701903)) (node (node (lf 963870385950048390) (lf 3309881) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538930286643) (lf 12886376500) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719529) (lf 15705260138) (lf 106115288719529) (lf 106115288719529)) (lf 5839167571) (lf 68726792429645))) (node (node (node (lf 565253) (lf 68727731888189) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 15033171973) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 16711885013)) (node (node (lf 5570207763) (lf 3162391) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 14362484822) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 140202699612375)) (node (node (lf 1270031589472165906) (lf 3195205) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103916265447589) (lf 123157516910646) (lf 103916265447589) (lf 103916265447589)) (lf 7315497029) (lf 6913024039)) (node (node (lf 864779649745649808) (lf 3457387) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 33539064487979) (lf 136354877866086) (lf 33539064487979) (lf 33539064487979)) (lf 1744981) (lf 16980484269))) (node (node (node (lf 9740061023700435124228) (lf 69826438225983) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 828759099802173576) (lf 1187975) (lf 828759099802173576) (lf 828759099802173576)) (lf 9371810785588751548590) (lf 68725987057749)) (node (node (lf 46730922074131) (lf 3391779) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 17046839422) (lf 1450033) (lf 1450033)) (lf 15503843527) (lf 53332555800657)) (node (node (lf 6241361947) (lf 3244369) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 138550948364346) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 8120999977)) (node (node (lf 12013887651) (lf 3408249) (lf 12013887651) (lf 12013887651)) (lf 7010609527555859234970) (lf 119311307530389) (lf 16040943791))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 14362402902) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118384) (lf 139103053766813)) (node (node (lf 30238247673875) (lf 3359023) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 98967321215016) (lf 3959873587) (lf 3959873587)) (lf 118761216065732) (lf 1013431976714698912)) (node (node (lf 14832607389) (lf 3490135) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 109412288176133265261412394)) (node (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 12617996333166656897094) (lf 16040730801)))) (node (node (node (node (lf 1597573) (lf 2039992) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 12214255621) (lf 100616656707747) (lf 100616656707747)) (lf 9298010295745849426076) (lf 66526963769429)) (node (node (lf 1187857) (lf 3293453) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 945866985711370435) (lf 12913153249393488019486)) (node (node (lf 48929945346069) (lf 3506491) (lf 48929945346069) (lf 48929945346069)) (node (lf 33538661834773) (lf 123157382692916) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 7315693605)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184565) (lf 125359358771296) (lf 136902151184565) (lf 136902151184565)) (lf 5839151123) (lf 16980484331))) (node (node (node (lf 1613957) (lf 1711436586065559612) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 15435874309) (lf 2751782949) (lf 2751782949)) (lf 106115691372703) (lf 122610379350219)) (node (node (lf 5570256915) (lf 3375385) (lf 5570256915) (lf 5570256915)) (node (lf 91277957943850287122169894) (lf 15033573472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15369674949) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571364) (lf 136351656640566) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 61029808136231)) (node (node (lf 1335331) (lf 3211631) (lf 1335331) (lf 1335331)) (node (lf 94905178124558541550665770) (lf 138554169589866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995625029) (lf 1957999))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 11275395112) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702697) (lf 12482723864) (lf 11879702697) (lf 11879702697)) (lf 127008023044291) (lf 12986944728738600452128)) (node (node (lf 4093878293) (lf 3277139) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 1786048) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 197920146882600)) (node (node (lf 55528894275619) (lf 3506553) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 990910679573217476) (lf 17114718415))) (node (node (node (lf 647185) (lf 3326211) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 15033491552) (lf 837765199746654370) (lf 837765199746654370)) (lf 869298094524989600) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3391797) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 116559507521576) (lf 3959840787) (lf 3959840787)) (lf 118761216065672) (lf 7181475939)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 131407546245291)) (node (node (lf 8412490009117514285188) (lf 3506559) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 119311441748119) (lf 130857723101360)))) (node (node (node (node (lf 1335443) (lf 16711876792) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1572869) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 123709622509781)) (node (node (lf 663569) (lf 3244303) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 140202833862875)) (node (node (lf 31338296188949) (lf 3162431) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464596172608782372) (lf 136351522422836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 130307497435301)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 1116998273120780468) (lf 138553498501216) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14295916739) (lf 130307900350669))) (node (node (node (lf 319495) (lf 16980476124) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 16643981317) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 120410684874907)) (node (node (lf 14161191059) (lf 3162395) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 15436226662) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 9371954918371161194654)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 15973802150)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124557991190806554) (lf 139654889193596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 48933972254741) (lf 69826438324271))) (node (node (node (lf 9887797121271134814212) (lf 17114710206) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 12214919222) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 123709890978005)) (node (node (lf 99516339626131) (lf 3408169) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 1785880) (lf 12953460909) (lf 12953460909)) (lf 14564253893) (lf 123710025179345)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 15705047146) (lf 101717107859607) (lf 101717107859607)) (lf 100949364644900102929465414) (lf 59930565173323)) (node (node (lf 88253503491431971867082756) (lf 3375485) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 990909030104334484) (lf 131407411994799))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 8265136760400524181660)) (node (node (lf 84023517438318590189256710) (lf 3522869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 125355600674856) (lf 12148170899) (lf 12148170899)) (lf 58829174300739) (lf 6913024067)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 126458199326806) (lf 66524279119913) (lf 66524279119913)) (lf 15101206735) (lf 130857723322538)) (node (node (lf 30239321546787) (lf 1089543) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 999917878962176198) (lf 1007715))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda24cbc88112c525862e38997137a2582656c3231957258c654c98911f9329e4f1895c994b0e6440d4ca3983223ea650c829148d327e300869b145532761ca81f10495326e4298c99939a325e4f789ec992b27f401381f1066e0bfc17e872509560092641c6af0c0d084e08d811902fa320c07b8a170426324e51f8c91990e287a632c62d1029084e0fe874d146e1cfc3db87c90fa228ec523882718ca084c1588853191f27b4646c885191727344094c89860a0c0c01242139406000c4fd80810426227c46dc9cb11b531963a68059000600044fd807f18c9320e0be8059000227ec5138c8318cd321e1c88816990707f46418a3f023200b4015834b069a081c51b873f0f6e1f243e88a3b148e209c42989ed110a23d450f8c8598e2205a641c74d1903312451b4c7f876e31f6442891098f70c041b68a0513fa110421f809498f30ba463bc02d00560c8a63ac4d118a931ce25b84f898c70204631889c98e30e5c1918a1298df21a445f812e98db1e744204c6b8c5e2052634c6291029319e0808c631161319610988d918c721b4460812e98c317bc42c8c5f92d631764e989f298b7284c50f8c59872e205a49cc9cb1271315e1c48c4e98ab166c310860298a71f443fd4c518c4a1a943784c25984a23da627c40508ed313617c838d06d1312e3138814989313443a14c47918a23ae4dc88ea988b0ba41f0831e933327bc4cc4c438a8601c2617c539185d31062cd86230c0130fe23e85210a02128c61ec93d13b624b261dc7250e4615143d58070985315c46144c3984ea1e1261bc7d3012930d63e4878498671bdc3c48768985b277c4d4c9ef135130a616580948fc3145413a802487931f845cd8823173e0f244218c33185a0f243f08b9b104e2e844118b9f17122adc53b8a3107fe0ff40388c350c8a14146148864986b1f845cd8c33185a209c5d083c510c930ce3f08b9b104e2e8455b8b89185a29dc6088c31888a217a616c7e11736209c5d08a77156e2e2461687d9182130b61e487e11736209c5d08823173e2e2455b8a77185a30a42b68645078a210a617c53b107d30b63f08b9b104e21845d043c98fc22e6c4138ba110462e7c5c48ab714ee28c4336866f00e20ff41e48c2910c2304431c8c2b84ca0f52614c447088a02521e4cc29061229dc5188307004a20343f08b9b1712209c5d086b30a1e19241e4886098531f845cd8823173e2e243368ab7146219bc03883fd18520f44149884098531f845cd8b89156e209c5d08a77088e111404a8c11104e2e84613c7d710b930964f189ce984703ec07c820c98432b8406c8b16933f26f44cf420d841608345efcbdf0021307606585c49817170c602c4990e4121162d0880e8fc32adc3f08c0b04da28c46028b9f183a0ffc0388539108930766028b9f0fc2302c3bc88470fc2302c6028c21173d301660587e104e609d41368ab714ee28c44108ba117121454289850d180a009404a8071183a050c184844702de0f4a610c26d156e28c429c80710cde2e2260fc3d30336190a60ecc0b0fc209cc13a8ab714ee28c44108ba11712145460880251837050c3214c0188620f4a422c7e118161dec3bc827318362e7c42283c31802217c5d04c1b956e29dc4108ba11712304442e4c0b8fc209d453b8a31181630145c44c1990fe265a60bc0f706a13056103834e982717c42e28c0d981a259a605c7e104e609b455b8a771462302c6098ba110422e7c5c48141027602543d180710efa19b42b986409827302c3f0827304da2adc53b8a311712050409d8c1117f601c432085470ef9302e60586491711302e3f0827304ea09b45c48ab714ee28c43238c11174220845cf8c0b0cde01c2608c6b50d660252607c87b11ee0c82606c88512b52fc600881dd17e1302e3368647180b16ac2d4802497ff19b403847e194ee2adc5ff8ba118162fec3c287e1146230145c48513012a111460483d898172ffc5d087e114ee28c422383d9101a0c1c1848025180a2e2435a864897ff1f8455b8a77146220845cf8b8917fe145460083d718130c1c1848024980320845cf83ff18012ffe3c187a307fe19bc1eb880d0c8d1f8655b8a7714621f840b08b8902822ff45fd8ba1104230045cf87a30f052ff63bf8785053e14ec03847e197fe28c453b87e1060e00945c48ab714ee28c40a0813b17ea14543d18785173e20845fe47e1946229dc55b83d103261f843bf87850a7630140128b890276144c0388095053a301e16381d0980b14545c447e183262adc53b8a31059602543f0856d17421e0c4108b9f171204ec3d14c0383fa074c0e84c01956e28c44108b9f17120ff4286807097ff050c5c44bfd97422fee3f187e101292fe644e8bf780be21b4448486790ce00425fac5150f052fce0088bf180be219c4ed888e97df27345f6c9ef12012fa65f4889a97d71ebc0384be993b6252a3d1c7a50f4601c25f3c5130d6619025f2c2fb07de0f4a5f1c41f10a52f8626885fe97bf020443589dd11392f7644e808097b720cc5ecc87d13c92f5e246877c97ab16942d3802497a713445e8c2190e852f3e2688bcd843e1d0a5e5c1f10e492f265e38b2717920de40f88af497930dbc19b8bc7964e0dd45874bc596fa18445cb4bc397862f145b3861116d52f1630b860d16f52f0e5b98b830c162e725e0c0330176057c0a2808300e1) (q (ReplayFast.packedGroup 6 0xac0148d1f025222e443d88f7190904764f188f68237016c076802b005204741a2834b11fe04a445c88bd10f6220447b89d7190a046a62dc40518b53216016802b1909348e2e3858d193d347634d860098e300b40158c71103123fe691860911fe28fc30d861d144628bc2cd81fd140a27f462a86010ade134434386a7146e02541038a0f05aa21544f6888511ea00b401583230e92284c64e8a3291ff18240fe8c49103a28dc1cd8d1c823b016c09580ed023a23fc1b7837b102e28fa686c9e3132523fe0158029025222dc4428901069e0b9c1778a131436343466b8a46823b05f40768609023a205451f861b144623fc68d8a4691ff18242cd88fe9a670e6c40d4d31947e0dec697c8130252275c68ac98911793436017802b005204a445b88b9117a221443d8881120227b44ae89d71a29317662e885291ff016400086010c061a1c25e84d110aa28dc4f9887d120a26741a7880705de23fc686812c91ff280c4fd88ff0e71348e6918a469a5b13443024d2b87b60f4a694c7b90e71349e25985d69a4b21f44e848bf93b622fa691c6091a36348640a8a3e9a3f182440a4d1d840e283a68dc61b0c3a288c6678a2e9a33066c22a4d1790aa15744294d1590aa0d3c4098687101228fc2e38c411445344e17d83d29a1b2274637c9dd1181084e43086af1455046e4098a3e80b705f409580ed0232046c109805b01ee285c50f8c6f1823304421c842d148e20a450d4c11940a27f46868a43104a20845158a1b148e0c041ec886106da0b046084d0d940a27f46848a1b105220ac5238a3b1456217c43087e3182134261808d089a170164000812e98df287c50b819f18de28bc685841b0872291c6838d0c9a2318bc40d4d039a0623d2683c68b1a0d343e28184969a17287c50b8d0b1a1b321c51f4d0b943e285c016802b0052204c4e789d510f621fc47b88e319a6284c19383db08e211cc1c782cf19fd34261fa83d298df016450180010d8e069c63788c69a0f204c64c88549a0b17bc2ad88509a0722144f688549a030b8423a4cff847a283a67ec30106cd33ee017802b19c933e61c6881699ef07c43914cf58d52309a672c58f0b8d336e17c838d06cd1f8643f88e2876b202c47a89ef137d016e0cf817d025603b450289fd00b2280c013800113f6289c02d8cdb08360ed450d812d118221b444e88b10202287c6728a471042209c2128a43145628ec04083f50b46152c1e983d5061209cc3f080950d62192266dc05b144e084c08c819f025603b450289fd143e336c5fd8a471052209c50d8a2b147610c421785a3012a33ce35685130c912fee50289fd086610ec21e8a1b012a20ac35b8a3b17f6217266dcce5148e20a44108a1b14862f941fa8a1307a6336c1808a1699cf20845218a2b0b46198c34d8642895b12b42eb4c5b940a009c42188410cf619f41d9c7b300e1016e62d8a2702fa016400089fb0766319c50f841b042604640be812b01da016c02c8a03005a00ac01480010692339c523841f084a286c0968be5117e284c434832311e223dc43d88df1986283c168823c99e3193c2e54cef94260c8c47a888513da214264acc951465339e0cf8ce48767316c20d8a27023604640be80ed00b200b4015800113f628fc50f8ce7142e040466988b1142621b4460812d076632e2673c0ed19cd33b63e8885e99d7135c3034ce7869228fc016802b19ce32ea674c67b107d339e50f841b0256339c523841f17ca286a673c41b033e04ac672ca2b140a27f42d186af0c861924303819d10ca124429c856917f61462671c9cf19c3278c4f04cdf90f6278441b4c81992e23d262dcc81147e084c08c817d00b200044fd8c5b18cd3376311881891ff1f0447f4c5b98b6336e016802b05ce0c8c1a78cd997da23d266bc43317c932065138213023604640be80ed00b200044fd8c8118cd3356343860099a70be41c4836699a3162c3784ccf8b36187c3528600990332045078ccf110a27b43a68a3709a21cf43db87d110a6291a667ca0513fa00bc015895b0e9a28dc2688c550e7a288c3ea87d30b8e02542c68a2b19971ac43034cbd940627ec40989cd110a27b442a88530aba23fa640c02f00563204172880905ce0bbc5098a1b192628dc50f839507de32f44fe8027066e0ce40f180e3004a135c62a4c93943e0e541f78749146632360f8833699030d3c63dcc8d12010eb617084768427046c08c817d01da084c64080f7142e0eb463d8c931006285c50781fd19950eb650b8a0f03fa0164001800113f6106c158820f11b221b4460812d07660eb41b58393147e00b46578a13199b32dc18f4c7b8426320407b8a17141e31ec51f8cc18726205a63dc0ed02fa046408d8213190203dc50b8a0f199a0b940fe8059140600044fd8caf06da284c1748a1b025a31ec22188c10a96291c436889d102602044e682b31981333608c811b0426320407b8a17141e07f40768ccb805a00ac6578cba998b145432448ff8f860202441c88311fd32060be8059000227ec6338a270426283c08d8119069632046628a3e99930e6c663c2e1049d331650f8cc38736205a65eca230b8e32d44ae4c81941e07f465e8c80998322144f68852997f1e9c3fe4cbd83fa00b401587491466287c1708c9d1977284c65cc323196f23dc65ac87b1967273c4094cb1880e01c2657c2f90716) (ReplayFast.packedGroup 6 0x1ebc3d68d7597fe01c46b9c409108535c641f8841080e2ffa6b7c60109c6181a6b6c18b032e11ca5ffc66f17fd35ae2b685610ff535a63eb85810ff5359e21c88609acb101419c4d5f899e1cf261bc7d5186d2fae0b4854717d53556170846e9a1f12ac3924d018c1a33ea67fc2d70ff532f63fe82bf0fe532ee35184cd0c0932e62678cb58fa61cf2657c7870e4132860fe8746992b12f43a34c938fa21cfa648c41f1a41321651d87891465319e65389ce94070a6c03849fb83fa1cfa4c9c36f1031249644289670bdd23de41988e3992e277a440c7cb10b921fe62f85ee8427274c4b5405b93de259a02cc0ed192228fc02d80f7142e01641c18381141e284c50f836f195d016602d80f7142e324451f8c6701da0164409887f148e084c50f487f90061ffc016802b105220844138a1b148628ac51d8cbb005e00b41fd8813139e21ec4ae899319f6288c33488470f0e1e7438e8a32859f020421488a11372249202cc05b01ee285c6488a3f01ea319c0768a1f00b2291c40982138872334c509802d005600a44e789d513ae21ec43f888111ee238c45e8323064e04a417283db033e0d9c1b6838f03fa283c11e82cf08e5016650f802d005600a40138813139e275c43d888111ee257445e8cfb0252288c02c8a13064631e41728a1b19fa10b41c7836d141e1d343a78a371466089425b87250e420a740fa40599026275443f88e3139a22144f68a1f00b2280c016802913f60be4669838908360da442a88531a4207f434981a7118e21a444d8213010228dc154821f19fd316e2c58c7297f71674407405b992228fc0768a2700b6316c1b7838106f6284c50b8a1f19fa334c50d8bfb1941316e02d80ed18ce324451f8813143e200c400802f005a00ac4e7887b11ee257419185c71426288c6b3874d0e92283c519839503e2358c50d882518b6290a34bc2fb101d016e0768c67192228fc513805b190a285c50f8381196a00bc016802b11ee257463c83231436202467e85c7071e288c34b8a0e990b324451f838118ce3046016802b05ce32e2457c4d3095e343a02dcc91147e016c50b8a1f01da284c6698a0513fa10dc21a809505f20e241b488af0706283c10f8d5492ff07c4488c7950e4522be6488a3f00b6285c50f80ed1426289c6698439148e106c6338059140600ac014800113f6204c4e689cf13ae221443d888113da257445e8855025206144bf8101034e22bc4ed88c68d2f1d346b2434b8a9e0d2a109c2f9197a106c1b3838b1821016e0768c67192228fc5098a1f06f6016c34b8a470426290c20288430c962444017802b1026273c43d895d1ace357a488c4051929084e1bd8a27042628bc488881298e30e546804911939e21ec4ae862518e1084e014802b06f6289c50f8c850252204c4e689cf110a21ec488895d19e2288c6b38c930836084a6b3cd65144d324e0cf874d1926283c1d683db07de0ee450d46978d2e284a4bcc4d109ed0eb61ca83ac8d2f00a40158c91147e0dec6338a2701da03cc50f8c850252067c02c8a03102627344e789d5110a21ec43f89ed12ba238c6b3885310aa15744bf81a7118e21a44bc86969acf00b4014841b069a107c50d83ef08e611c4167839519fd32563a68c95141d359663a8a3699e300bc0158cf09ac70bec1f7833699271d3450782e505de324c50d4c95872a32526b0c39505c211b24bfc02f00561a1c36585cb1456288c4bdc5a30c421802452c97f10f3020443c88a490e72284439897b0d2d31c66678c711445356e1f083b8992332446ad4d5f8b96288a68ec5a31a3935764ae89e31305356e6348a269a9720242e34d3185ce0c8a691c4bd0c0d31c6017802b1a45319e6338c709a5f0fec4234d1b82860f62685c7a900e1339e42887b70ff5327e202884298e3347c51f8a2701da187430d8a230c1228bc2cd8c9e98231d3450748e18f2a1fda460c7c110a121b64e988e082372f6441b405b81da04ac08d805b01ee285c6088a1e80b705f468588c110da22c402d802b005200044fd810119ce34c4673811b144e016c6a38803100200bc0158029025222e443d88f712ba171c511862318e2287a673ca27023604ac0768d1f147e187468d8a2f19ce291a08dc05b01da046c07b8a1718ce352c6978a3e9ab31e9c6abc4b70e4134be50f8d2f06de0e0c1c08a0f142632be50289fd19a632bc21a8437043e02546aaca37140a009c3a48c9514661004201845b0b0201c46a9c7a90ff935460d68d4f8f5a2faa6a6c43919a534be01580291a5d352e08d8c9181ee324450b4bd997b223e26a4cbd912bd351e1b7881699fb10b467e4d45843e1cfa6a1c30108860f4a690c68b10a9319e30486151a41046e0be8059000227ec08d834118cd35063f2885c9a7f134439e4c958e92325269ec21f195d34ee4288c97130134e6016802b005204a41938d37823a22e269ac2c7012933be43e8984868b258c41b888113d104b61c688188237289c02d817d01da00ac0148a17143e046c1a18349068a28fc0968d2e990b22f444089d7102523fe34785518db20d2e2a88850825b106c0958059140600044fd861b0c3a346c5118a2f148e109420f8a1b025a2304436889d0102152c2cd8609140a27f4016802b18aa180426884c90d0e1a9c51b80950f8233bc4fe802718120fbc1e7826f004a038c0644345943e))) (q (q (ReplayFast.packedGroup 6 0x372c0968087010619a433986bc9b97372c723ce4715962b3c343864b1ca7208405380a51ca5396631188149caf029c050874f09f212dc55d4e5591c620da729c7fd0ff61e1c3db8e519066393e47188509c9b2adc30e8a929c971b5441b8e4999c2260a723c12d010e020c33486730d8136fe2398aa69b5b0c041e846dd81c60cf2096c06500c204b436e86a50d5e19fa36ec6dd025a2aac3438dad156e36fc70dc7971bd136fe5618acf104e36fc70d4e458f6e390e05380a50ff536fe4f68885139a36fc6348ac69b7f0294050861710260dbc65f8abb0e921d3c55f8a97049e390c6df4cbf814e029465f4e4390260dec5494e41814e0284268862909ed38fe314881a9c7b03641914dad9b5a04b271dc9f31c73274c482499d93a6267271bc7970fd1315e05280a318ad1b76096806500c21a1434d8682825b1b7409686870c66192c6de88169c5b018c50481c903e936f65558aaf156e182c5498dbd1c572a6c1cb8aa69b7b163c6de895b110a259c7138e2d153d241e4b78989120d38964b489e3138136ce3a58817152e38941cc8e2b10f925762f78db30b851b7636e895d154d38d617c880e9c671fec3fe87d10f4e38c455f495d95562abc40a8ac70d0e192c549895d155e183405280a110260dbc1c0838315362a5c6e08251157e07c4718c74915752576306858f014a028c4e689cf110a21ec4b3895d13c2389c7088a9f01b22a6c1c4847508ee10b41ed840515462b2c4128836825b2aac5578815158e1834096858f0d0e192c04380830d862a9c5498da5102627344e7888510f6259c4ae8e271c222a7c06c8d4d1535369605280a306de0dec6d24cef99de2742717c3db106d38b61c88aa69c572a6c609c0d9152504b6555864b0d0e04b454d80ed155e163c549860f01b2304a096c083149e38ac563812d022138ae0768aaf0b1e18342f88967110a256c2e18499014e028427c4e2980b62732713c0f70be1387670e83209c4b029c05287cb0f2e1fe2711c7b70fed388634f86ee9c3f163c2e1487d9526374443e8e1f0d0e314c40b8861157e0dbc20d874b152e0e4c1cc8a9f153603dc173832319b20d4270fc87d0c5e2aac2c78a931ba218246298817157e0dbc3a58a9707260e6454f8a9b01ee0b9c19185f11c3b016c47a487d8c1218bc5558acf0c622adc345887d1586209c70dc0a7014a339a70cc7b710a136d62d5814490fb163c05380a113da27cc442887d12b625ac6da4e1787222a7a70ac3db108d384e1cc88169c23163c2e24e0f83421b626e0c0a501420dbc1bd8dc09c1b08943a34e0b844a1d0a704c6631085381e28c86489c0b0294050874f04a22a5a701c5190c8d3806345885092c3258438e4dd1954e37445638e0107360e5c54b81db153538066e88817158d37fe07b8a929bfb0bbc1a84df9814a02841c982509ba318246e8887b139e37e26fdc41b083e11cc1fa8aa29bf3074c05280a10e9e2a5c128836f102537962ca88669ba3374454b8de50e9e2b1a6fbc5910b262fca6facbef06a137ce17e82ff004937b66d686ee9bcb374454b81db153627844e0895d03a61c646f68de50c522aba6f2c609158637943178aaa916f049c48089ef116d379637b858f1bca171c065833a9bdb0e3454f862f0c522aac557858f1bd937c605380a51bdf1e1c3fe4ded95861bdc30485c71bca032c19e83db1bce2a8c1fd8acb1bd7208c3c48834819f292c5028097019e035c5f94de9814e02943fe4de790560bbc4054de585ca0bec405882b154537460e980a50142374456382511bc70e6c5534c5d869e31744824dd19ba22afc0e980a5014209340fe821f04a22b0c6298acf06de2a7c3048813139a22144808dcf154e03b4304836f1026273444289ed104e270437b839515362a4c17380f710162abc2c684d10c0e1a1c6f0c8511bbf1edc39e4dcf86de0d4c1738dce90d727744354bf997f202026eec4bd0be5376e07b83529bb30b9c1a84dd192ba37426ebc7730ed614942804dd5873209426e9c0d5064137460e98609014a02843a4871904a22b1c1cc862f0c522a6c5558aaf1526339606c8ce49b9f2a6c1ca8aa69b9b198c5594c53814e02946294dcb8d5e2aca6e4c6870c85223e447805e9b8f1c642e34dc592d217ca5edcbdb13a1370e21984729b83093c6dfc21f153d36f63048629155e2a4c6ddc58f1b7303642e24db78702204a6dac5ef0b8e36ce25e8db1893213ca434cacf0d3e2aca433c86910cd36be20d83db08e536b634d8ab29b4b369454f4dab86de0f6c23b8aa69b53275c4cb85c49b4f21f44e888129b4b10e423a4da381b20c82679c5a319e5368604087c5114625f44dd493d93b624f2209c48d0a6e12ea208c41300d610426cfc59d0c8533a66ce8cb10f5a33a26cec843108219f46a74d9b8dea1bdc5d787c917693666410883713be22144f68be29aa716246a940c38186042a6cbc38f1b2b087c1274cb1881232c26c9c5410a7a1c826c8c7d51b1f088c39f4d8d871e0d926c4cd890cee1ec441f4d89876636226c5c1ad0cf21bb26c4c83f108219e46584d87985e145a65ac4d9196936162a380710cf21ed26c1c5a509ae360439e86070faa1f4c08480949b03008c26b873d0e861f541144d7f8a8612ea6bec7d50ff535ee0318065014e1ed43fe4d759ae21ec43d98d749af31c9451a4d779ae2) (ReplayFast.packedGroup 6 0x67c09386d9009615dc27b4ee587de2f9423683d10322057413680951dd201c43cc877c991b0e3c1808365043e2dbc67e80ed0e920b845b68c8d16223b946ff8eef9b6e2b6a772caab144a1a2c7728b6b1ddb06b42c58eeb9a161ff26ffc9cd13de259c4e889d313e637fc4284c8d871e0c041f78c8c9dd3141c2888071004a0fcc773c13707a53b965558a250d0e1a2c5b58b6908e20fcc1f880710b1219843774ee3896a1c82770c3d907a205845fe4d0b8f56342a063c0c7101d24d64ed89349dbf087c1b24edd85de107c1dc4edb97c62c9a76cc22506d93b5e2ce86691086367c76ac641053e0584617807088a3133c3a1444f88a2023c2274ed393ca261432a883702a61b52768c4270d2a2152767c44118513b361628278999b200c6664ecb8cfa19ec0384ec98cee19e40384ec780da01bc20744538336114a762c60b1c3d3b0e19d833702d603a2760c0370e4927064e0880a9d7f07943914d35808e34d2618c7d918613af635b8c269d770b5c3ec87fa9d7317e439e4eb7806600dc2ee4eb594e60252759c44b10c13ac653380949a6f34dc1904eaf85d20b9c5924ead8b36188c2ed4eab8a7e20fa754c53f0ff13a9e54380949d4b065c3034ea38c86191424a85189c4b1bd437b8bac9bcf379c7128e269d3f276c44d4e97891a1462744c62f172139a6019816b1a9d38c64058e250bdd314e2ce8b92936b00cc01b85de92d7314c567495f93b626d24aec3cd06c2178c559812d014e028432586630cd22adc5e18aab0b1e38c455f8e871c862b3c3db87c90d162b0c413885113e6274c4af896b12b938c61e68e31158d385e04080fd114226e445a4db385d20c7a65fc44306d932260898e10879b2acc644866915560f3455f8361197e2aec70b8db31029385e64483cd1c2d32266358c889c37208c3c488329bfb20847004dbd904220ca644c12d014e028c03080651cd21a121e6cdbd1c363a2455b8dbd15660d8409680611412293c0328acb0d0a167440782e5079a30246448aa3153e2094317881b1d2e2b3c648841f13e638e46fe4e9d8f921cf21e6c5150c923a4c1e68c3491c3029c05287c911c13a5e6de812d1be13a2e3178c729d1304b405380a31cd318c43784e539a92170a715c9d312bd37c63ed885c9b7b20546de8df0932b274c4ca4df1902e2b0c56588230c120d8455980a7014a192c6f887fb0fa22b3c7298ab70cbe2aac549858f106627944e9895f0b8a03647154e5386c22b2c325868b1ca536f61b085e31566192c3318669156e314c40b8acf0d1636f21b0caaf06c22b1c3148e689177274c45d4e6986c220545634e338b46203a1b0caaf025a018403283611d3a1a1474c8abf1b7f18847344c4f9042029c05280a3139e27444f189d313c227cc41988370f0e0f6c3fc87b710a6106c6df43619566198c55b86691556185c5578e33159e168c09680a501460d8454f8e970c0e03b47448e9f1d160dbc1ba8aa7189e2a6a745c81313a227344e989ef13e6240474583551d431edc6504e9f9c66385a484c92b12113a5e7198e171566168c096808500c62824527808700ca135c4078c091d26192428c87970f921dfc0e7827686c32acc55785a3025a0d843038ab30b4613247474361955e38cc1b08e171566168c26b8e8e86c32abc55985a306c22abc55985a3014e028455f874909e62aec2558e8e9c6738cc74b8e9d825a029c0518e9b8c4a1bc274bc06100ca1a1474c8e97157d3a663a48abb0c4231ca74bc12d1d0d3a5641388529d13106c54f841f15462a9c1fa8e889d27020c03080c502893a4606c85ca9d1f203c644ca09149e32221b0c80f06c21d0a746c301101d37ce5048a4f1be6203a73cc9e31cf13a2e1a8880310a53a260418a4f0216030c06083d29d0f1f4442e4e85814e0284527808709ee13e425484da9d0732644284e81804239fe0118e378616203a70bc0a7014a02140438e431c6e1ff26fdc0a50146106c6fd8e1708e937ee05280a31bf539f605380a50f0e1e243fb87c9158539ee3db88529cf327844194e7783e22a6a639c0a7014231ca735c0a7014a39aa633cc670b8539d617f880e9953166c2ff496392c632a41904e73920e0d42738c0a501460e5c62745ad803e008c2d64e6f97da256a611c35118460d3a44fc89f0101315e1bd8381154e2a7c62b8a9a9cdb36945534e33814e02947194e6b8f4e1fe26e0c3831b822a5a4c3c989130d39a62cd8be09ccf10cc5534e658042050c7034e638f962192616cc2d0ed5398607683509cbf12c43904e5d8f0e1fda72dc4bd01da17d2723c58d101d37fe40085f09bfb0dbc6ff83509b971e1c3914d97814a028c21c839108e921ee43d8a9699bf20941f0883690f7365c55f412d825a391c6e58aaf0c9621ec553488580b6260243dcacb014e02940518cdf153e397443d8e5f08e921ee05280a306de0e5c5638a9310f6185407b8e5b10260f6c4e68473110a106c21989011bfa2a8a72ec0a7014a397472fc85b0ff5397666f8a9f15360b9c56580a5014611d4239836f07b6396c4ef887b110a2b1c480839b10be2a5c54987d101ee2afc10383529cb7029c05288371076208c3c38ac30f961fe243dc36f13c221ec4e78ab310261a7c3088ab699bf2b2c05280a3087211d4239836f07220f6c5638a9310be18543e588131586273c4118cde825b)) (q (ReplayFast.packedGroup 6 0xdc20949018c2a03dc40989cd13de24044b3835506a207f44048ddd0e8930de30a8e2693db0c0476f49d182de1a14482c06f0831226e6fa881288b3144c3204245848a29ac555842f0862025422c82e1186e3cec3fd477789b21d1a22ccb6f048a10b4594843316ee29ac555842f0862025420d877716d6160c6618b731bde3234230839508b22b6c58882e7113624144e989f313da214a482c90513a20d4440980f70c122d9c35186f091370b8444d4c8d94d62aac122842f086202541708c8d155628943a48bd51a162db26f7c245085a3556594837b15b532361f981ad08ed1dde5558a250eee0dbc1cd8b7315b6187440989d113a627cc6468b751aee2da264ac79710813236122843316ee106c4108c8d10a51dde1708aab144a1ddc5ba83f517d611da3bbcb6f048a10b4594843316ee106c410881716e6323442989f313a627443bb8b6d1e5626ba646cb7305c20914219889b16ed30262b985650ff52f563fa85670ff927b64108b751c122da24f0c5130fba1df24d7c8130c3a2b6a45ec74916dd1dde3a48b728ea70dcc60b424585c209122c2c9bd135d09166aa83ef16220fd45ba83f1155628941f980710eee1cac4f08c95191a2ca46618b7306ea3bb45bb8821048a2db43e48def0b0e2dc44f289e713be1ff44e989bd13de15142a389d1135e27b42c2881318663a5442884670c12155421286870dda1d4c5b542458eee330c7768b771aaa0fc45558a2507e601c41fa8b7507de2c4464a8c8d096a161456d882116522dcc1ba824509a222f2122c4b50e86090412287290a8213ca2c2ccc317aa35541fa8b751dda2ddc41083ef162232345948b7306ea0fc45558a2507e601c43bb8c950b0a3024268862509dd2f5623a877719863bb45bb8d5507de2c446468b2916e60dd41fa8b7507e632545358aab144a3c3c2688bd503623c240c586069ddb1ddc3e889e09dd73d344094d5585c227843bb8473198632345948c951aaa0dbc56d8395162229ac5558a250fa21f2461b8b7716e235b40c78827117a13445ea86069dd3090c2794c0995b62ca445ecb7304662aa45118a6916ce3ba407b881313a2275c6ff89d313121a544f988bd1e46109442949318a7619123bbcaab144a2dbc3bb83f307e201c46618b730e920b842c38eeb16d91dde5b789e114d62aac5128f5316e61d241708b6d08e63bb42398ef312620f5418382c518121ddc7a04f5387363552604c7210e46302425a81ef00e1278617089e107e22aac51283f31ea53c3e5b58b7316ce2f0c773cc8f1bf927861708c9514d62aac512846f07362dcc7738f0f13c13b9e237836f08e62dbc3a48ef10fea2db45b587950f4e2dc45ba88230dfa3d5a604c7210e4612ac0f28c091dce0092795c36f06ea3caa47cc9d311f13d660f787229eaf2aac51287871a16057456d83d50c3a094c409876b139e26ae4f189aa992b0b8464a4f5582ba11c264ac7b71556289464a83f307e23d4e79680709e77158c39e4c95944a29ac3db846f07362dcc42f8b7711363c3c55589e19de224c244ec1fd1929226e3db8b6f0f721d243fa8b710f2a2db2448c8211e7a1ef4040889d13ba224479d878d0f16017a3a9c82104662aa45118a6906de0e5456d8b110c3a204c4e789d113c6274c4f089f31e6e020444e889b13ba276c44889a11e761e243a94f518956125a7a7c4b50e513d3678589ce9e9706541e94f49819a048a5f5c84117d6210a7a3c7990f3601c27a2c7a310813d0e0ac88369d3f3a7c0404f41852609e279fc6a510c11cde39b834e9e7b19541f488369e7720d441983e907ce194c02f4f39856a0acc1a74f37884e3cd634888549e6703541f483209e6305641904f2f90120d4a439c8730101225e02f897d112d3cb63fa85410ff53cae77c8b109e53063c23a4f2785ce03dc1b98353120e17d2792cce112d13c8e34586930102228444d89b913b62334443804f024a049c06a81a69bdf2aac5128dee9e4306b42394f05904220d2435c86b002124c67828472854f272c49842a5854e0a941a74f1f84e60f42497c9dd125d3c761fa8840992b1edc4278c949e3712f42fa4c95992a17d278cc1c703f13c5e0e681cb07a13c563db8f13897a1cf2788cc5f1c4d3c3e6048f0d89961cf2785c9e313c220d2784c46f08ea0fcc0c781b097ab2f445ea4f079a3a18042d381469bdf0f6c1fa83f307e22dd403888210b0e37bc41a4f059de60f4a781c7b910a13c062bd8be997d2020277fc27507a13bf630e81269df712ac3904ef983e2358a77bc1fd049d3bd626485fe9de706240ae81b09dd33bbc5b94c8d871e323440b8b72991b0e3c1808365042e086c67e8c8d1dd23bbe5b3861515b53ba63048a6b155628945ea8109020e2b6c04a80250c3a134c5b586a30bfd3b9626985fe991b32345b38a6b15560e3c1808365043633f40848095144a085c083802509a62f5410f8b6f0e922db425584970a1e2da2646cc8d16ee0e3c1808365043633f45358aab05c211d46b4818b012932361c7830106ca087c5b78217043633f45358aab144a32343db87b916e20b847728b111dde28945558a6b06020e3c67e83650436085c64687b7043e2dbc3dc8b7105c23b9458885e3102203b456d8ef116d618cc1c08ee89de3162c3fd4ee993ae262445e89cd13de259c4e889d3130a1a2c2fa84bd08ea) (ReplayFast.packedGroup 6 0x2e343ed8b8e9f7b192c41f88430f0e0f6c38e85c106493e6e37a86f71f353e9e7d38b429f770ba44a44fa796d23e245bc8fb90b1e2e545c48b8b145629c45588afb162a215430581db13e23e8c1be8ade9f2b3e544308b431f723e9c58a4fb990522e527d3cfa716d13ede41f884308121e8a7d3cfa717153ed6251892d126a219c38084c49f6722cc44f4fb1860608aa7d7cf23129227c27d6c2e9064636cc06d80d307b60f7443788431126192c7cf4fab834a21dc4664fa98082154c262801112753e9e7c48b9517122bec5bc8d4716ae163c0ed860b156229c45158fa313e23e967918c8716593e8e1748ca7023a25241918db30df21bec06d80d307ba219c4478fa18c9a3e7e24f85c29f3b1d3c57d4f9b97321f6c5cd4f99919206927cacf9517213e5e46381a49f2b2bec7c9c74f17153e4636a88ff0c9a2fe27c7caf506fe2c3a7c6c82916853e2e4148f529f132e545c48f878d162de27c2c2ef069d3e0e13387809f0309d47704f7f89d21fda7bec0e508060ce27bdc0f70be93de67bc8af107062b527bcc37b06f22b427bbcb350f122cc27bacbab1ee71d3c5844f71831e06c27b7c2c5059207427b6c2230e8d3dae5d38deb17693da613a8f470efd3d9e7a3877c9ecb1e144f782769ec720944118b4a9ec3012402286029ebf06640884f5d8ade136a7adc823171d3d4e7a98b3c9eaf107c5934f539e462c9a7a6cbb90f122eaa79dc19502893cae04380830d853b0601a8ec09e47107c42a4f19811e1b0a787c03500660cea35fc2fd101d1aee35f80910d753c2604680890d853be6412882116a13bce2cf880e9ddb06640864df5920e0d4a531ca6b14c534262ce84b10a2a177c3be89ef0c8e1e7c5e04a8f972e18745714a8b9662294c5854a8795be03dc5964a6b94d62dec30a8ae09507008c0e785170f0929de5398a77168529fe2ee816d0bad211617f8844949b04b43338a4c94f7041c1b34a77906a0f8458a4a73904a2d0a537c28d0efd29ae308861d15b9299e4e286110049298e5ce8b830c262ba252fc03500660cfa52dc049008e1d1a2f5c5eb06a5278e0e389e294af1dfc39181cf13c5294e0ed8c44949f16742ee85db0a86293631b866b13de01c2500c33b06720a6c0fb49fd8a2a125a4f7c77d05261e124f1c28f03e90096514802493a728944e949cb9442272a4e4ca191391271e52289c6938b28c44e249c39482270a4e0ca49138126fe51e89be937b28544de49b9941a26e24d2ca391349263e51a898e931b28444c6498b943a262a4c4ca2d131127762168d08812b282404a497d941225f24b7ca0712dd010e0188042807327fc01c4929804e24a24edc0351be901460188050809b0264026404f8132013a026c03b0099013e01d804e812b280404a401d803a025200dc01b0129006600c8094804b29bc01249d394d600924e5ca670049272652f8024938f2a2c01249c594ee00924e1ca87004927065478024937f2a0c01249bd94b600924dcca530049269653f8024931f29ec012498d94ae00924c5ca6300492626539802492fb293c012496f949a0092045c08b004902260448024809301240124047808e0092021c043004900e601c8024925327f4012408d811a0092022c0450049017e494805e802324a4008488d92522232040c97d010121d64be8874928b26e44a248959372225243bc9b910ed21c64dc88709147272c451486f939621ba4acc9cb134924364e5890c91ab272c46a48b3939622ca455c9cb1155222e4e5888a8e0f2774383493f93ba24fa473c9dd11cd234e4ee88d29153277445448d193b6234248fc9db123d23964ed88e492a7274c4a9494993c627020e1c9e30385244e4f18912925727bc4a442b793de0ada44cc92b113124664958918914326244504957931225ba2afc9bd0abd14ce4de8532901727244054955938e202a4a9c9c3101525264df880a928f2714405470793161c1a4a2c98d0e0d23be4c787068b33255c2cc48d192a61662467c9590b31228e4aa85988abf251c2af48a19292157a299c9450a650ade47782b68387233c0e1489991a2070a040c8a301012256450808080bf226402f48939126017a43bc89500bd004643b801090eb21d4008487190e20042437c86f002124061bd89009b0700746c14d81803a3602106c03f04192fae0518bea818f03140634e658b5639926bdc0a51af532464148c909a531bf46944ecf80923b3a76cc3031db130461ba8c1081ff00f407f42d1813a0b420d2c09b0349069e04d81a681bb00ac06e4be390522f8a0efc02d03bd078601681e0820300f408040fd807a03f2108c03f0421083e01f820e8987010426144c78082131a262c0410989128e01784a2987f00bc61f44a1805e1282252c02f09490136014804c8af7027c2bd404f8052013a74bc82110a530ce4118c329beb0a3c78c4def872e358a6eec3951df135fe01b8d7e8187011406144db8092136a073c03301cd03ae01980ea81d300cc07442e3814a0b8a0d7c0a3035d06ce05181b280a3010c02841b5814606d20d8c0a3036130a60248c2882170114085410d808a0432088c0450221043e022810e845f011c1174229808e08a20fdc03503f508b6023822c8463011c118422b808e08aa25dc037097507e601a81f883ef00d40fb41f5806a07d2646c0a31de5259e29b8e968827)))) (q (q (q (ReplayFast.packedGroup 6 0x244c47c8d0305d231dc81983db1b660c841dc81db03aa034c06c812f1186231445f88c7034a40d48168a4b079a2aec437883f20461e74561503593ee261c55288770c9a347c36a50339fce21444f988f905d2210c42083cd204e40b4818c323205f03645068d76a05b27cc71c81db205708dc6438f8520532cc450c8d74a04f19bc812ca211a9d408e2c8870312a54086135877ea03f284454b8d76a03b163c2f84fe794223f9a803c58f12a5340e17483df01b60c8233ec51f074e19f4414882b159e2c245df8b77177219a476b883f177a1e743a78baa8cfb147c33e8d03200e2efa80dc18f08e5403600e8019008d401e5dd8b0716ea4034343868b200e2e1280cc32102960ee26c3c5250e06361a292c76b0a4a1dca80bc9bb0f8940365ba8b0717760dfc80689cd192e21443db900f17521d345d884b70e7e3fbe3928721038a3fba80acc6f11ce09841de9013815a04ba808c7a10e4d403e3a78bbaa01b204c805c61d15d5401e3a68dbf1761340e8038d02a0131d3c5b65007a00e19a441f83a72012402c3a787a70b3a19a44da8abb1aed402e2ce8669136a2b1c6bb50098cd2210c41f829f0b3a26d4553840f1b9205840b586470bbe15ac3cb8966a00710246588c2f0a8a191c80185dea00f19a42ce89b51fcf2a5c6bb8af49f6f23e469283211026032c30485da8cfb147c33e8b75177e3edc3458e5917093ede5838fb71fce2dd417489f31c7239645c28b63190e2ce420f8ffb86a203dc5754fb786fa2baa33ec3a70cfa2b3c76b8b768cfb19f46814f9b855e318a76accb116a53726421883f1daa190a681ca25155635dc5a94bc19f6e19b43378f9a8cfb0ba41d3859d0cd2210c41f829f1dae019433e8ead1a062f046e44f2b8ad6259a33ec669108620fc14f83db074e01845578f2b081e367c6fd812b1a4219f41dc4ed78cd2210c41f829f0b3a26d476b8ffb02d601c46178647200702ec79d4ffb8b3a19a431785da9a070a7c1ed89b50c463ab42eb8819019605ac2a2836f081e01c41908dfb1a05147e58a851f171136a66d488129fcb1bfc3808bde9b0f1c144358bdd08421efc429467d923227e228fcb951b0e19f47dc8afb1ff60dfc7f286910d1e2da45158a7115622e4c3a786171716204c4e789d5139a275c653811d13561f8464b898720062f7444f8e9f118e23c428f8fdd1fda36e42e185c501b62fdc29381a50db53fb6328864d17ed3f761bf8fd185d23f4228fc88b16d2185c5588a7114560dfc17488050b22164c43781d5064636cc06d80d90b720f740d28bf70db615dc28f804d05a208f47ee8fed037e2e3c3db87729fcb2bec1bf8b690c2e204c4e68c9710a21d3c5c58b930f6e3f945c787b91a7e2e32802c305101d400e21088530f6e1efc7f28b8ea00307540ec8df69fff32ac2e54ffd86fa32b606c8cad1b713fee6348b909ff3171c7fbc4990e493fae2c8859310cd36e630c8db89fd303645684d8795f6361c33e8f931cb22e4278acabd14fa2fe26c3cd870d0e3c5433e8afb172236fc102c74d17190806102820117bd361e6c38b949cd71d345cc4d879e2a19f45c98fb91fd6361c4f98d251722166c73586091d6e12dc63985d71d961ecc394829b108139ae409874d1d323e3c5088ce89b0f21443db87b90f4e39ac3f987f51b0e0b7c7608fe89b0f28846c38b5e9fd73fac7facdbf18ea34fc2b981990d813fce1bf88129fe31c943908fef853a07d27f6c7a70fe53fae51c8abf19d22d727f4cecb1b2632c44244fd187ba076418f4f159cb219f26c3c79d1b0e3b2c41f4d878f66210414d82910e4e1dfc3c184b10ada361a33ec67d1fa23c545c94fa38c16163c4f989f71c56084c7d189529fcf3c8c59c8fa5990e2d8a78acb9516f22c547dc8f891f4a2f0c7ee82e916d22bec5c88b8f0b1e0dfc7e98813171a273402d8c970bde3c544284925924a27327f2c79d0efa20fc4208c2f1fb53e965ca8b791f4a2c527f1cf231fc32c2c7efcc87161d3e9668f8f891f720ba45b4858f102e0dbc56f80d91f4a27cc71588f90b8e0c8c24c81d30e493e967d28b569fbb1e7441f88410e42150c7edc16f0cfd3f663d387229faf04bc06e88ab11853f5620f83509fa71bf43dc894913e221427e8c67d1ab22e4a7e7cd251b6e2b427e6c61110253f0647288670e060982789cf130bdd3e563d387208cfb2e2c35d83a71f2a19f47e04fcb884610845fc467d9f122de42d78fb9172a28ac5388a2d15f62acc58a8b9303b60ba45ab867d171e1bdc7d289f311f238e44a985950b2e3f24596841f06e20d3c1a88db3064607fc07b83df01ba21c44564fc9990e2d5a7e3c81907222b627e2c0ed06cd3f0e45588929f4f027c04d86d88cfb3edc33e867b1f371e8c65888409f2b3e5420d8fa71f362d0a7e0cfad15f53e6e7cd882b11022e3a7d6c74f17213ad65598eb49f373eb47cd8b8a9f47261c2f78fb50da53e6e5e18b6916f2163c7cd8b150b1e28ac5388ab115f62e440ed837f10263e8c4e74f9b95fa2e7458b837f05d2204c4e789491f3621727d6cd1f1f5a2e2a7dfc4a3002224ca7dac4870a9a17142e180d30a4e3ed27d6cb691f5a2de27dec0d915b93eb620d858f145629c45588afb162a2e4c0ed82e910ba3efc495880b1322256c47a8fbd16ae170c21c849d165a0dc47d681ff12120d3a7dfc6f50dee) (ReplayFast.packedGroup 6 0x273c4e689d7023a1d3c64b89871a063f44190832317520f6c0ea8fed16c63f0420d842308421edc4278eb91f2223043de819f17622edc23982df05b21e543bf873f209f072c13b4cd5920627c41a8885501da3352825c41f190e2ce203cc67d05d2147c03c8801105220ac5848bb915da0df406c904b11fa265c6dc864b209b1e5c41f504b86420c8c1ed81db18da2eaa824c79d0e4501e603c9036a07f163c5c3503992c6384281bcb65159e29246bb501f86423ff606c8aec9b0f1d345d942a986060c144e0407980f20aa46c38a9714222c146bb8f8e9c8b0e045684d87855201e4478c37f06fa2ba2154c07905d2391480f90392092185c40989cf13aa27344eb811d13561f8464b898718ee340c7e88db306460f6c06980d90e9e40fc81b82a9084610841d58ffd0d1e1a2c4278eb91d3e003c44388f1111e361c02682d1047a07f4100904d20962df2826cc6d147a35d41b08842a09731245d14ffd8c2e3ff40d28f9085530ba430b8813139e047419180d901a63f446818c77139a325c4ea87e11226214c42a86910d1e0aa475c8e9f17ba221c4788c6f025e0efc0df804d05a208f2154c2a9055e0acc11e83bf025e230c445804ca0932b1c5208d76a08f186457450458e962eba821c2af17f140e6174802d03b607540ec90390c2e204c4e789cd13ae329c08e8c97130e340c81f90371f823fb4427842308423e447fe81a501b23ae41a588c10f7a1b4c3269001112e25242e3848111dd3ae630b8813139e329c75c503793fe292c6ba8a789fdb185c40989cd192e2154347869110a6273c08e8d031226329c0ea802d05d240dc4898ca703b207540ed802d05d219347f69001112e2f744a487bf0f860abc4778481076e0c742e3503f940e025c6ba8ab8a06f40ac81b85910b8640ee2408948a06f21c443788c5113e04bc81b503994822b1c6ba8ba6a06f0abc1df50359026273c6538da90b963fac24f888ea0633a7c5ee888f1fda127c2e54fc18c2e204c4e7811d1a06273464b8ca710a2214c348868f08423ae674f889f17ba223c7f6849b205621ba722c07915ea391475c86870d221a3c3458b61154e2a9453286172062213c3a78fc11026273c08e8d0312260ba4420883f07b6192c1dc83b720563e6a818c6171026273c08e8fd11a06329c50f8a65154a0ba442984211d3e227c5ee888f1fda126c815886f03aa40be8198322a057164c0698da88937164424d85c2a04f1d3c5744fb386a23ce47d980fea04b12643934eb99c8a0ba442a842308422d845538aa514ca287c30b8813139e275c08e89871a063f447c88ffd034a036475c903906413ff646388c91d3e3fb47f3c34b0da53ae650f8a65154a036419181d5205d39164f98d2516c237ee30b881280f3351c7f380791ffa3ae46fd868b1c8a40aa6fdd025079a37ec421885507b627cc47c8db2a04b409479190431aed409617489f311f240c275ccfe700f23ff417483a720763ae4343868b109e40dc81f8915204e210c1ed83b90256190c2d18b549d730e9c81d8fe71ffa1edc81a90250cde3ae4789c7a716b53ae642183db1b6623d402d8fe70e962d7475c8b550c16163c7894eb99442168c6e48eb9102940fe47c8db320730f6c8138842a06b1edc1d38841107e0f6c325866f1b66103c47e8297130e2b6430c86d30aee1fe27fec1d303b640d47fe9038a06b07640ea81db005a0e9c81a86870d1640ec7e09036a077018403183cd081e210a7e0c7a71f822df42d18dc90cde353a81bc7b7074e210441f866f081e0a5c3fa503585d22a945328b5b15b21e9c817c841107e0f6c325861901b20c8447e8997130e36e42e586d50da63fac0d18527111d3ff67e08e451aed3f063d38a3480f33f9c03c86870d221a3c3458fc1205e214c5f1841b084240d46fd903b05d240dc81f88f511fa34547fe9043990e28627fed037205a1e8c7fe8dc90b1a168c49590418dee2e027fec64b107a2ffc14c846f08e60e4481e819f14ba2a7430c80d91ffa048c44a8593116a040281fc2e91b660c8c1ed80d9108640f42378299141a2ffa81ec39115a940de420883f080e2ffc5148a19072238fa81acc6916a940be4f988f91b660f6c4218841079a409c815d02b1aed3f0603c868b0d1e1a443438fe7005a076c0ea81d91f82214c5f1902f1bf640ea817c85308420ba45108aa7154a29945ad8b55113e2f742d18fed1b922ffc3d9884107b62b6406c832111fa265c6dc85910b2621ba7e0c0790d161a1c17489f112263f048158d77079a2abc42185a307b6190c0958dfb077140b63378d72a05731a4514502981b228327e0d03514422a9c5aa90270b46372203ccfe705d221444f988f91fa240b403c8db306460f6c4218841079a40bc81340798846214403d807900e627cc47c8fd11a060ba463b89f7130e27c44898e3903b6075481b902b10860f6c19083b9076e034c06c817502fa0d447e086d50c123f1c54f90289f8319342dc888f1f82254a815c1db10a227cc71c83cd205540e641f83cd207140de0ed8b5b0f4e40d61749034a05b3f9c42889f311f20ba4816841f206e37ec81881db2077321c8145039908220fc2038bff006e1ca451a503790a227cc47c82e9154e40dc6d983db1086409c420503783b62d6c3d3903593e623e442083db064240ce06c8ad8a05b3f9c42889f313e2)) (q (ReplayFast.packedGroup 6 0x1d941de44a58c3a108421182e907c21a3c366889510f22f744568933202a03743c5800d015e02b42528953077a1d9c29944c785d2204c2638f3315d1131e40983e11b66075452982e906423f4463b84c70c9641f2263ca850842108c17483e10a3e020444f8bdd134e2fdc80a878b098e2144367c7b90ea1131e542884f15d20334437870309fa1da2003c42108460ba41f08cdf1e7a20d4325865320d6001c47c8d2518ee36cc7e8832114a607545fb889710ee032c49b88ad20fa182436486cf0ebe187406e800d015e254c00284c717b91d7e5b9859d0bb5131e308874d098e23bc448875f10a222844fb507d85d20f8419080cb14a6204c5b98ba720f71674684506b85d20f845628aa90e9e167455c90751026273c08e90698642032c684c4b70bbd001e174906b000e00ac0148a3f00b231dc30e88fd1a2a0492003d06b13e6245466f865307c220d479e842108460ba4684803d000e00ec542861d1026273c4eb811d1a2a3f448318127112e0ef436588ed10a21d741304d09a0d627cc1f08cdf1e7a10842118d090ca6192c41a86090c3a1b245318b7310a2168c83987b7174e1e445fb8bdd118234fc5d74d09a0ee220c4ec88f513e624541f088350f0e337c329864b1e7a108420f8423074e204c5b98a41166e167483d88510f6e22445da906904fe1e445d38d09101e1dfc1818305011609da834c9f310a21edc48a878708460ba443b88c50efe094c1de812f20d202dc495507b8842108c17483e10d0e1a3c5ee907997ee0a141de812b1b3d41de4f9891519be194c79e842108460ba41f08db31fa2418c0ea8bf7112e0ef45ee88ed0d1e09844488850a0d7337c329864b1e7a2ba456d8a5114161d3c2ce8ae320d641d63049072a0d71084211906aa0e712dc2eb50719b663f44837c1d517e541b62cb80b10be141ae40989cf023a3f445fb8bdd0d1e264a834c89713621c2c3c9506385d23f441908877015a2314097505b8016003c2cc499393e62614464899317b932de65b8fdca03f27cc4c288c5117e2254463868f13270d2c0d286d88b6b01e42da8ba11612264c7e3c37d15d93c460bc86d49327193c66f89e511f20ba41f0901e8b6b01e41d38ef91f8e16d457e89931e2241561be8ae09e230ba41f0905510aa3c444f9505585d20f840c083b9122a3c4647c8f109327264c57e905b20c62ad451782e907c2419482a8852a0cb0ba41f082af076e245448c88f913d636cc529883503a6372c5cb505b93262bf453a8a2f156a416c831cb5906e2417a82dc2e907c2411c68b905593e627c447c8ce11226340c7e88cdf0772195c83488bf111d411e17483e1112a3a7c462904719be20d432b8659111e31fe7e8828518fe23d2823c2e913ca277c47c8c7d20d20ee24c9cafd05d20f845ce837f1326273c4e68ce11226325c41a83b710a61e1c3ae82530f6e1dfc5cd4993a0b62e722dac2e907c2193c66f89e513be23e463e8c9707720edc4298855055e1a44347904720aa182430c85b5152a295444a88c5132641a22dac60913ca0f842da837120b916d615788f905d236cc7e8832120d207542da88c512a623ac3b28260a0ab193c66f89df192e2154347869110a60f841748c7d076e0abc1dc89e9130e279447c8e2b19e2418482a8a9514aa22545ee88c5025e036c19285c503763e4282ace2b20c22154347869110a60abc47c82e920aa0df45488a51112a2f744629062a0ab38ac83088550d22214c15788f905d236cc6818fd10642075406c9054a08f1a3c348864f19be27946929047160a39146fd5047a0ca185c823506985d2340c190906781a604ba832c64f19be279447c8e2b05d20f846788fcf06fe2a145628bdd18de4184831c12f01b60c942e281d51f2141862c980d30b893f3e3278cdf13ca38ac67889e9130e277c64b8d2511f20ba41f08dfb1b66340c7e88321150a2b140ea80d31fcd3f1e1d380791df2107c7e78fc716b2417e6438b2e9a0b1a4c6824fe98ab617ba43fc69310fe23027e3c421083e108c1f0864f19be27944ef89e91c5623e464b898720be2bc47f490610c1218647e3506195ea2bc41c88a55152a204428f8e9f12160e1406c8e111c7e2be27f4c2e91fd20c8282fd05f06fa2b6482f837d083e321c56a505f8c9e337c4f4898713be325c4f288f91c56108420f842305d20f8463b8db31a063f4419081d501a6036482a860920bb3f1c56a5055952229447f34fcfa0aa2bf4582864f0c2e337c7e789e4a0ab1084211905514ea28bc55a8b9d06fe416482dc8130c362b8282cc37f05d20f844e789cd19c204744898cdf106a3f746d98d03064214c40ea80d30b72223c449886f125622fc4728703025e09841de505591e2193c66f89e51a4a23e417483e1064203646fd8ae89fcf126c28fc68f1fcd126e74f849b17b901e628f807920a9400e334883f108616748018dc8a0ab415459050578dee2c7282aca9b142a35dc5875053908621043d98bfea0a3107c7f0449b911e126c435504b8df61be4435467d8d16407203cc51f00f22e7c33e8b589fdb1ee45cd4f1186420364570467d956e28c46bb40798cfa01e45838bbf15d63c445b14f918b22164c4354f119f223c445dd4fc181620402788c6191052412c6438b3918d22e14345858f1e2234827c8c0d906fa18644148a4315922a2417483a71b6e) (ReplayFast.packedGroup 6 0x18247d38bf720c6253403e81751e01001666f86cb0d921a2c343864b05d20f844d7800501322ab47568c411522032c0768d37024d001666f86cb0d921a441f0883511de194c4d382e911e221dc002803d007623140978a510772049c45d8914934f0ba41f089b08d9b0ba41f086cd134e27944ef88f91a4a31f464b8c771b663f4419083b9076e3484429885503aa02b41578691025e230c46288ab11d60374130876512a6228c0048993158a34e630e8db6934f0ba41f08cdf106a192c32988ef20d6269c42a89f313e227dc47c8e391226261c63b832107722fdc44980ad20c62534455807d02fa05d406e8351166e187478049a799be269c3648a3f142f304450b46cd85d20f841a086cd13ca277c45d88f918fa325c63b8db31fa20c841dc83b71a42214c42a81d5015a0abc348812f1186231445588b311d6037408082610eca254c45180091326026c04c8efd15891b3617483e119be20d4325865311de41ac69c885513e627c44fb88f91226261c63b832114a60ee45fb8877019602b4831894d115a01f40ba80dd1e0218743664f018af61b6269cccdf07c21b2436589a7135f34e450549a799be1b242af88f110262a123a8c751135e0dc44d38b2898ff41b406e812f064a05f40ea85f50be2121443749af85d20f844d38b29135e26c679e89e513be23e463e9018935f2aa451182e907c226bc42a89f313e223e471c8ce112260d4466f83b902fa194c83149af94d22aa4511899315b5269e6438b5293271a3c34882e907c223c44f289df11f231f464b832107720edc42980cd1f3523c6347869105d20f8466f88350ca623bc5fb889717ba26c4478885313e627c447c891320c60ee2478c2e907c21efc15783b70f26245447c8a5291df0ba463f47639f8603723a8caa914462dcc1bf89af0abf0ba41f089cf139a338408e8913192e337c79e83b910aa194c3489062800f0e9c03c8ef9083e001c5788af50abe321c582472d93d2261c36a455f9c8a29545078a950842108c17483e115a2187440989cf139a275c670811d1226325c68a8cdf1e7a20d46d983210ca60a2406688ef10ee223c44b8851118a23944d88891025e1e4c1de81d704c1001e2da83a700f23be40038d470abd1b4605585970be11b3e5fb875117b9157e03c83a71df216d447880068aa30dfc574453385be1ff2263c7b9175d08ee42888c10f6e2ebc3fa873f0efe0aec16f822504ed001e0038d1f083e08ec5528c87153908ee20f84c70aa208ec27eca65190e297211dc3e105d223e419080cd1e6636cc0ea8a531fa231dc4088421084608ec4f389df13d2161463e8c97130e13f4428855f20c6223c1de88e50a663a7a2afc8510842108c17483e10ca6147c0408bdd134e1b3c80a44fd8842108c17483e10d1e213c44f8bdd10de2fdc80a84fd0f161c0c3b4423b87c20ba447c8321019a3ccc5298fd11b6631dc210841f0846337c41a865320c6223c44b90711d3e26c4347823b077a24644fc885111221e4a11dc8f918ee3ccc329888f1d3e1a3c4728877116a075445d870704c2254c44887630b2a1214428810113ea157c368823b024d154647c83e105d20c84408841f0aa227a44c38a510e5a19540a886d50d162b6c82e89178c462b72396c55113d2261c4ef8c9718fa23e47e882e918ee1084211872d0ea31a3c28f834b0ca63eac36c472d87c223e46d981d514a60ba41908fd1112a02045ee88ad134e405406e80af12a61bf43a8455187c223e46d981d505d20c847e88c770842108c66f8f3d106a194c831888f17ee21dc47288c9115a069406e8005015e3a7c4a9868f0e0e0ef448b8919130e27e42a847078ec20982263c91513ca27cc66f864b098e23d447e805b1a2a1cb43838041007a00ec5348125024e032c3658ead0bea29b2383c81d19be194c1f088351e7a23bc383481d805600a402c81248e0f21441f088350f0e107c3838c6b16522d4c1c8881c8e0f1084211889517ba2314383481d8f6e23045b7873d0fe6138c40e48ef8842107c21182e90d1e1a2c365889517ba34e446288b517ee0a141de812f1f823d22396ca51098e23d44f28cdf0ca6192c1f088351e7a27cc48a84210846407c477899310a2282c383ccdf0ca60f8441a8f3d0842108c1748bf711220a143c883bd025e02dc005800d12561cb438348ef8842108c17483e10d0e1a3c5ee8adb141641e2263c9e519be194c32583e1106a3cf44f989150842108c1748c771b663f44190907720c6075444780cb14d20ef44728ead04c229b43ae8dfc800f001c4f28d25098e2b1440988a18c3a2a42263c3e105d2001c4f288f90642032c6d981d503a6294c7e88c7713d2261c4ef8c9718fa279c2c28d250842108c26386cd0c3a12943a6805d0caa03440a8814b077a29443b3c7670dae0d2c78047678c3a1844343868f109e020444f88ed10de0984381895309121da43c38adb0ece36fc572476796fa1d7e25b87288d9b18245b98ba70b3a15e625b85dc894b187452883e113ca23e46d981d514a60ba41908fd118ee27a44c389df192e31f44f384210846129432986c920c62fdc4478851077a2f7447285338f7a0982252c61d0842108c2528bf711922f740d2868f06961b5a252c61d0842108c17483e1094a214429985790f7a1b5c80a8f988a6722545ee88ad202a037405780ad12a6))) (q (q (ReplayFast.packedGroup 6 0xeec4f98d2515a60e0c30e88128777001458f8079074e3be4591849b16222a6452c8a13162e2bbc56983830c3a204c4e789cd13ae3494670805b130e0eec79188551da62c2c2118421161e23c4325865311de2c8c77c88510f6e215420d8b17105a152c47f88c10ab61ef40cf8b1b163a245c1ed88350f0e1dfc148841702d605846cf89730d86023c0cc8ed904ed25ce54d8a150d6223ac11387470bf2293a48bca9b142a11cc16c82df11d6245c58985f501da3b6413b877f186a3d1c28a8135011225160708170922f167435881090c82367c76c8515027e0222478c8550842108c41b88330da6147c1f1852b17f10eee57783830c3a204c4e7891319c22a6452c8a130d0e1a44347868b162623c43298655122e214c4a28bdd18de2fdc1f18835050a0edc1dd82f7025d25163e18dbf1635245e54c8a5914261084477cbdd17ee0f8c477883491e32bbc1c1861d1026273c670883311df1e1c3a78d571631126e58a88ef163e2bbc24d8ad306ee3f82477c49b15de1d9e1c18ad289372c5c5778767163e414424d89df19c2325c6908b130b462c3c6438b0b05de18a466a449b962e2bbc3b38b1f20a2193c54c8a59142620dc41983e307ca2b4c30c849b10aa27cc4fb8e2b1c72261c36a86d30a56223c7ef8b0b05de0d447c2811303fe3fac2e248eb9536006400e801b1379126e58b8aef0ece2c7c56986190c9e20dc1f283e31066414454c8a5914261a443478fdf16160bbc475885313e638ac71c83511f0a03bc0ff8203093523ae58b868b1626168c34786910f0e2a6452c8a130f6e23ac5ee8bf70f1e1e2c58c8b1d14ae203a475c7b711dd1d9e58b864f153229645098dfb0c2e273c4e689d7194e338464b8987106e20cc28f83db07c60f9458787671a42214c42a8b130f6e1a4447588ef8f8634fc58d48eb97ba02045fb89bb0f161d343e247678f0e185c3278a9914b2284c1d3841b084610845ee8bf70f1614ac2978b1d0db6170c0cf8f9108e606dc16f82d904ee1dfc3e480078e9a2c6a002c007000a2e522afc611170d00160038afb000a0df40038ade82eb193c5b44005800e2bec00380051711034625b8724800b001c1d380791df205d406889a7145629c4558855f0ece2e4400288f51106325c4f588f110a900165588a711456269c0ba82e907c20e9c6d98fd103aa2b7c4c9885513e627c4670891314ee337c00283b9076e14c42c6889720c6254c476807b0e0d1d9e40986110e9a2de47fa8b8c81a3107c06884a59f922cb20a8ce9f02a23e5a068c1750842108c2d782e907c228ac5388ab117221d3c47589e513ce277c4f488f91a4a161463e8c97130e36cc7e883211026074c0ea84a50e9a017432a815101a2052c3b383bc91d71d3c5c583a714ee1e1c366888313b2204c451c61d15bd1b361f08db30b6b074c391417585d20f840ba8a2b14e22ac45b4864f19be277c63e8c97076e214c42a8d17055e1a44823417582ea2da417483e10c9e337c4f288f918ee36cc6818fd106420754069864f19be27a44c389df192e27947158421084629c45588d1f1fcd05d65b4842108463f3c30b8b90800f001c5848fc702e902c60be80b1025d05d62da800700f22ddc584859d02ea2ef46358b768d93060c0bc812682eb2ddc17483e10e9e2eac366874f17562ddc66f864b02ea0f845bb874f17560ba483440078b6a0e9c03c8ef9000e2bf45b5859d0d92415455a8a2f14ea0ba41f088a313ca277c47c8c7d192e0c841dc885310aa345c0a580ad20ca060463148a385d20f8466f88350a6223bc32d814f02b20ee419088f912291b2682a8b59083e2cbc21186c9190e2e7232dc65b10ee25d2364cb6b05d20f843a78b970d921b364f288f91a4a0c8440980cb0c1215e2364cb6b07c21d3c5cb8ab5145e0ba466f88350c963edc48a800902b20c840bac88313b241d440940098a620ba41f0865b12e625dc4ba88bf00be3f44142878d11ea0ef4097800b001a02dc3a689451255001e2da82e900f20f841d38ef9000e002457b8a95141e05d4364885513e627c447c8ce11226337c79e883507720edc3298285112622ac46a86cd160a2b441b98af5190e2bc2366c3810d991d4600d898c8d9b0a143a880dd064a06ec3664751801602b419286cd8e2e0782364c36f0d162be47228cdd160905d65078a9505d20f844d3817510aa27cc4f888f919c2244c6d9832119be0ee41db8281037602b43298893112e21dc46a88ed118a07840978deb00f609820bac9a714aa2a5417483e10d221a3c0ba89e513be23e463e8c9706420ee41db8853015a3e6a0bac68b15f21a3c34889a714aa283c54a83e119be20d432986c902ea204c72c8b0482eb0ba44e789cd023a244c64b8db3076e214c144904280130ba41f083a71df21d44004836f06fe0df40ba885513e627c44fb88f90426244c4c383b9076e338417483e1074e3be466f8f3d106a194c1428ae914a2206430489171f4e282c44988771156231463f46cb8036270a0bac68b15d2245c40c40098ea2167417483e1134e1b3400289e513be23e463e8c9718ee36cc7e8832107720edc690885310aa075405682af0d2204bc46188c5115623ac06e82610eca254c4518009132639645564005934e0ba41f08cdf106a192c32988ef000a21544f989f113ee23e4489898718ee0c841dc80cb0bb6) (ReplayFast.packedGroup 6 0x244c66f883503fe0022861c1fd215f1f2439f4ed5800a3b548578b60a183273c670811d1226337c41a83bb001142be3a78b5b16a62a9c8574ed59daa2a2c813d02715c52a2e002812d0b6a107c20d80512012162c54590c10c96279466f5009a0122dca860c37d11f234945298ba710261d3430a84f7174613445be4a8b8b1604b41f088290dd21bcc34381ad03562a2c47a8883192e27ac42888350f6e42ee3c387f295171a1c85f837d07c220a41748a5306422a2c06590890bc2176c254858d0b3616843628eed131e15cc2b58ed91ece2e8c7e98ba49dab001476a90bb15b542fe01980370bc142ee09690ae9dab001409680511daa316c5124ed5800a04b402885b507c220a476a8883216b27ac854ccdf106a192c3c39003825a162c27b86f30ffa1fcc391857103560b6416f801b03e93b56002812d00a20df42da8c4503a604b420d8c5b0e46342c855866516d116d6002908100f10f7e2328d5280f30ba400283df00f20f6c2da8bbb06fe18ac5ba8c2515d516d62da90b49b37368c47a8d9b0b1e18945c14d9b9256366c3f94ab389721c822dac3db0c120ba41bf8ff30e9e273c08e83210b6a0364571837f05d20f6c3048ff3139e047419085b501b22b64522c7a7080e20fc516c663156628b22dac74f074e16d45ad8b6d146a2aec8018b8a8b6b291433986770cc62acc5128ed480f3182420f842310520ba436390bf15122b245218bbb15d60dfc7f98079139e27344eb8ca7023a26ac64b8d1503fe18ac5ba80d9184a1d3c19183ab1752075485490bb0b6a1e1c3ca8bb70f7a21442aa876ea17f106c42186e50cc62d5c3318ab308e60b7c516ca2d1d9142c616f8ec887bf001485883df177642d685a8b60a17b198c5c850b5958e29046bb8b9087bf0ba41bf83df07b6309457582e906fe0f6c612874f216a2b8a85cc5890de542d609682e906fe0f6c6128a450cee198c5ab8a0d196129163d3883e87bf0dfc17483df0e9e30945758ae305d20dfc61287a7216a21221efc37f083e108c17486c707be1d3c85c8a8914862ea4575861b01b23fcc4e789d7194e047468a832303aa42a43258a44a1773f2c4bb852d1f22171a854c0d90c3640ac6dd8da91f2242a2522c41b15d60364174832303a62d8c5658a450e4642ae8558d0aa1731d3c85c50ab835a42aa85cc12d216e2d6c51a8d77171542de3d38840a16b198c56f50b385be11ca858d0b114822b1c5dd8b7319d22d82858c41b000a1d3c8588b75155628945a98b6d0f4e42cc2038cb11d92162437984691aa542ce4248ec905be11cc37387fca1631d3c0028f130e9e2ea456590ae9e2719cc83e812d107e33a478950af80a2316a856c2df0ff142ae23987f10de542a645888c90202069c09150a78ce6197c5c94c258c3603646db8c2506414296306901ca14706ec1408260a0cf0c9483383bca14306f40f0509f8c1a163c84ec5f11c52204a84dc0d902494266414891513e60edc3ae8852a12f273c6708cdf10520f8441a811d06fe0eec489874f0846108482c8008a12b1084211882920b23fca07ec58f01a616f407e5093923227aa848c5c7211f265c4aa508d86e62b42845c58f15ed412e8258bdca113167432f85daa097412c49550878cc628b2842c6791085420e382886ea10318c440a507f8d4e1a8c80643b38f620eca834d069171e28f46ba5069a0d21e7483bc035006e1c9a096c12d20ed41f60198037144a19cc2f0412d8146029c09686f2a0f319cc2cd85daa0ef028c05386f0a0eb19cc4215071808200f42f9506d8dfa2522835c05f12a141a663684091b1141960d58472a0c7166c839505d81b2171a82ac62b0cbe16748394be18c4a2f82828c74b1635411e32a83e5106d26be18189ae9913084c7158c892039410e24c8ec49c933924419501f851220d207ec0fd0be138563258e14a033269c2ef41e983d21c8a396c72d19bd40564458892a00b074c8124ff58e0621ba7f3c4b71fc7166c31085d68e0f02ac07f41c183821c1a7f0cbd919bd368e1be8da29fbf2f641904fd58b3616747c44fd18b2a17ba7e7cb5d1f933c0c5af4fc7805600b41924fc399be39243694fc18b1e17ba7dbc62917c13e6e2b48518996f32dc3204f99896e3e5e3ca87209e930dfc7224f318c9e37ec6718cde9dfb16ac8024dd3976a1bdc5d34d378606203a66ec4d70e7932de0ca864698ff089c39f4c63834a22544664a57834a1b6429486d4949f089c3a349b181da04924d7c22106c9269e0af80bb01cd13fe27f881292e71d345d843bb85d20eea48bc2e906420ee41db80d303023e6a27fc9d7130e3e9a24dc79d108d0eee1ef8f308407075419141ff85d20f7c6e9407986fe32da002c005162a001403c83a71df22c8c24d8b11153229645098b1715de0eec4b989f313e227dc71c8ce1122626ac4c389170ca619547ef8b0b05de107c4c98bf7111e22fc4728ad306ee0d447c280f301de02c40ff820307720efc4338bdd1062098438187bd09fe1da24c9c3e3106a0a141db4977884610845ee491799c220dc1ed8b0f122e2b4c72c8b130c261b540cf8977190e2c2c1778377182d25de20d841f08e20e445854973800a01e41d38ef91646126c58883bb162e3f8c3458e591625245e343868b1626188c620881901da0dbc5878391161623be1778fd48777001458b8aef163e)) (q (ReplayFast.packedGroup 6 0xa2c3938a350f1e43ec87e90f710a143f664b864b140e27fc013884f056a43f451886d50a3e3b4c0bc8bf8a1fb005c00a801321f143ee00b80150026215487bd0f721f3197c4c450f7901a3adc00b8015002628c43458621004943b68768a20a1cf00c401a90e6a1db005c00a80130782270c01880351d8228d43a790eca1eb28c42c584f8a1e7066c0ca83d4a1e330944dc50ef8c362832871d0e30bbd43b68738a10a1bb1f6486e489b802e005400983c113860b9407b837b0c2a226a875c73d0e861f5411450e98df21bec43343c198d20f02873c2e104a10f0684083c09c3b163c30780d91c3a389a1e0c3c1102d43664148a1ca1ab1e5c3be43c19452004c00a801721b2271c1e090e3146228942c7836f21aa192c1728017002a004c4dc8ec1146a439c87489bd061632b41c981db131943a61cb8a20a1cf005c00a801305f60c044de90d7143143964e390e38cd22622870c6b51311437e3598988a1bb1f5c04a50d5802e005400986870d16292486a8988a1b710cc43050d98782019c034882d101a1a143178eb6a1ab203400b806910ba220443087d90fae146404a81930c910f0600b801500260f0464389ca87830f045104bf3893e12745f943c18782316450a4a5f9256277a1e0ca31101a26d45128013002a005c86a89c714be28643278a29061a0c2c1e090d921b6292286cc64f0d16436286dca19101a26d45128a3121ba28a252fca190c9e28a400b80150026297c4de830b21b6292421990dd90c21a1c86c4a5f872e297a86dca290d16286432790d9941a435e305858f1c4e30346dc50d5a1aa28848688842a1ab321c51050d38ad6191a868c015002610141fa830aa19f0e0c40950cd8f421e7c03850cb80da01ac3da50c9897e13045ef50c7881610340384c43908220fc205840d1885280e420883f0e4605bc50150c59212202a82ec58f0c1e4172860c13b0c8d42f63ca87f2a16b162c27b50b18916136a855c58b0de542a630986891ef5429e5d990978e962c2284ac16307ad41d63078dbaa04f0d44607cc0f1205403e1e9829107b1402615581bf04bd400e68983d705863d027e3c807063d3dae0c781ae9e27148425043c987922d1276acab7003600644e24bf183ae2fc26cdc3e70f2220d26c5c6fb05d625226a8c38d06c927ae0208bf713d5316e5f6892b06a20d3c37f80ef01e60832545c191021527ae2ac818717b925e61a882b106a516d606682ed064108ee096837d10520ba42c5823b0b6a03644f581db064623d44418c9713b2215442986870f6e1ba437881ad1516186c520897917752a2e7f990bd177527ae0968ba7175228d430d8ff3139a325c42a88530d0e1edc3748d8b12f33b246a790ac8b6b40242c588290b6a27ac4bc88f5192e215434386e90ce6403a4bcc37d12f241d480749eb8b1604b45d38ba9146a27ac30a8cb10ce62df447ec4b31fc516d62c5837d105223f44bc85b493d704b45d48a350ce621246a886f292f30f6c6d981db1e262ea247ec8f51106325c4ec88551fe61a1c5dd86730dd116d62c5907517763fcc4e68c9710aa1a1c85386e88477162c0968c5b09f2126401b84b504762eec5ba80d90c363fcc4e789cd194e325c2e588550903192c34386e884771e9c658884921621ff2004c5b5000a08ec004902709022e9c1f0882905d20df48608d9b14a51206304874f146629e455c909521810026004848115d1154600d801d008912061f0882905d212043158b7280131c243048421084620a47f985511ed618247f989cf19c2337c41483e1106a04741bf83bb05d23f1c48984230d8e2a44004455187c218247f989cf05d204747e3837f0d8e30943158aa914d2425a11dc8fd204e23f41d385b5105a1544208800504762a2a47ec8fd15d223f42da855113d60dfc00283a7105a1044096858b2006279469288130e9a18340288ae512f22b724f5c37f11fa16d42a88005074e20b4208812d07c20ba480189e511f2311419081d301962b6c62d84b70062178439486751a1523f600283a70b6a20b42a88411025a0f8417480511daa368c44189eb11f93b560028ed5025a014462d8b729dab0e9c2da882d0aa23b54208505985361c8a76ac005025a01441be858b18b613dc47e89e51a4a204c3a6861516de13445b348fd87c220a485480048aa316d41f0882905d200142a88ed520b20df46128da311fa2e9c6cdc88313d6162c41a87871b35416657486090842108c4148ff31ed7273c17483e1023a3f1c5288a9120b123f61f0882905d20df4612848181b2368c47a88fd1106265c4f58cdf106a195c3c38c97158a2a1438486091052162c3128b830fe6163c3db85c71256214424084a30d2624bc4bb4ed58aa216d40028ed5204e08ee1f0841f10520ba41d3837d184a368c51f8a85158a2cdc5b08ba711ea220c64b89eb0b16337c41a8f6b0c96195c32c87870f221ba47e5868704753b5676a8ae915b20dfc2da841b000a400c4f288f9188a074c09687231d8242ac685866515bd400e002812d07c220a466f88350c961e1c02890029dab15442da83e110520ba4002837d184a368c5638b611106014485a45518b6a001476a8551218318ac80445518e1218241f0842310521b1c862855115d23fcc5058a9121814316384860907c2108c41486c706fa18ac5b98aa914463fcc4e78ce1023a) (ReplayFast.packedGroup 6 0x5401a82e1004e28c42c5824d1de213cc164873b0461009e013861d1419009e410837505ce281c4ff80271026273c4e689d719c2325c5f68987106e20cc79e8f370a3e0f9c3c39077146a1e3c870489b806e00c44098d390c1243d2152ca1906ea0b9c05583a70782292400b80150026271c1fa89b9136a289430d80d91136210c3258663146234e46128da9139e27344eb8801023a325c4c383231e6e147c14382a51236252c1f6805d02a615ec36d4c0f92aa202c4cb88830b8e1c6419149b5802e005400989b49413274c4dac989006e00cc33482b78b3a177a152cbed140e27fc0138feb1d3e06e40dd8425054a3ce415b417d87da21dc48e414b8e262522055ca1907822874055814b02fa2832155c60d102505f600b80150026270c4e382ab13a605f4518867313690aae5248013002a005c4e389c306f6107c1778037006a186c63d834f055628d43d38728903338244c442ab806200d40fe874f221505f652486c7105200dc0198017002a004c88389bd1a72273464b8f231faa438a0a7c59b1d6d052e50c8013002a005c05589c7220e26f40a583710555052e0098015002e02ac4e38a19078229240a58a0913123b5c5129107137a28740be9029029d179637a8e3082fb005400980170156271c8838a19078229240a58a1d10320e6c002414f9462292450680150026005c88389bd1312107c177832902fa0c841ed88430c9617946dc814f12b5179600b80150026163c2dec62900490aae6618a1082fb005400980171312107c177832911ea053e5f6835101ee38cc012414b802a004c00b9107137a287420f82ef21be052c40a8627145226e44c480f701b238241a883db181d052e00b80150026274c316907c815728741e08a19029602ac50a814f220a29020a7ca19078202ac50a8329006e00cc00b8015002600d419d8395131a1c943a78a3481571b1c5248829083e0bbc50389ff002e0054013801307c2437c15589c31af202ac19088f511f2325c5f68c7d13ca3a5c7918d1706a23ce41dc899319be20d40c28e9f0a62053c44740ab87c220a420f82ef140e27fc2de8cdf1b3227944ef8e39192e31f41a88f231a2e0ee4055811702fa17947d945bd8c12005c00a80130c9616f485f89d29af30f84414841f05de281c4ff80271dd6204c4e789cd19c204744898c9719be264c74b8f231a2e0eec29889170cb50aae86f83e11492107c1778017002a004c40a86270c5a28a451289b901ee0364813414b8782292450e88291432107c1778a0713fe005c00a801314620aac4de83e1131235e466f8d9913ca277c47c8e39192e31f479b8d1707720edc1578bdd18de052c86fc3731419052e1908351029602c26bcc017002a004c3278d790b3a274a155c3c11492287450c8829083e0bbc1948a0713fe00cc00b8015004e004c01a910506760cf44e1836f07b626e430e8813139e27346708913192e2fb441b904713260edc79b8d17069e194c44782ab1d3d0f0600b80150026443c86f83c0a22b0dd4798511388fa1402888cce31bf50f061e0885ea1bf10ec21e90df0129443e1e0885c9e231a34788510d81f617c24dac9890b3a26d286ec877123a0faa1e0c3c121b9442e50882e104990f0621e8017002a004c1e05105865200cc01a9104a21324ac4e65107865200cc01a8405067944161cb833aa2070fbc1e84f359052108c79a51018702309287dc60d1c2114a629385291c3d43be0ad81571c210f1e1e3827685ab087416a82cca1db0f8477550e5843610d41b550e197ee2f74868c4251e72214a81ac2730efd35e600b80150026192c32789b513a5226e0098015002e26221accd1710e50ca651090ed002e0054009832914920d643ec87d7012a10f41e0d0e110c10d6600b80150026217442f819b08360d6421d8a19012a26e435b889b14510ca687290ed06de005c00a80130782270c172880d140e27fc01b8027006a43bc19489b5144a43444e38813139e27346538ce1023a35e43938a35220228441ca89bd1372366c06c8f33064643ec0eb86572069440651a8017002a004c1e090ff8e9e270a387cce10e1e20ca6bcc037006a35e400b801500260f044e189c706de1e1c7758813139e3384419815b0cae273408e8ca705ca43dc87dc36f140e27fc00b8015004e004c1ca89bd1372366c06c888f0646075c7f5892b0e26171a2e0c5c1064543461948017002a004c1e089c321da20fc42187a721a228d41c790f78e9e2632194d0ef21ca0ca2877c017002a004c4138821105226fc4e3898b0f2e3c72872c017002a004c1e089c3101a00dc01986090bba43bc51243298c96005c00a801321da0dbc17290f7139e273467090e5144a43ec51a8329138e20cc3c489bf0e1e163c0128017002a004c1e089c30e9228e4878c7c91a7d1c3e65389490e1e170a51ec3230e36172a194c017002a004c1e089c321da0dbc87b89cd21ca28941728a3d10820f6c19490f1137928f6325836f002e005400983c1138643dc4e78ce121f628d44e682e5006e00c43cb8a3d0dee24ac2c780250e9228e469f84d10fd613ca87ec57b03461b6a87dc037002e005400980350e4e1e1c3d38833138d43de00b801500260f0440989c2a1cb005c00a801321ca325c3258017002a004c1e089c321da0dbc01b80351026273c4eb8d2519c2261c41988370f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x445e14f8070a21f1a2c42885ef0ab61312603c775053a301c761510b860e0c244e4510787320142882c05109e543fe1cb903d20ea2c2a87cc54702de01c287bd0e70cf23b246a790f587fa2102873c843107e0ffc6a750e38b1618ac37450e1843a1cfa86fc3e107ce10a448f888ea1b310f443050d38fce433621d885ea18f2a7c00d8019003a272285fc2e10ff9421e17f82fd14b60bec7b284910e7941fe14489bd0a5e41f602f89b30f253a86750834ea0f316748698d9e93732a4c00d801d003226e22f2c2e70bc903ae406836506d2065c08640bf817e03aa829c16b01cd40a6776836ca04f0cec05f8e20812b077404a4fd188f63f42621c0850106021c2ce8eb48027004c621500d8026431a7f0c01320fd154600985508767004c1d94f81802643327a2c0131e89280e0098a029b93004c6e44f698026414a5e0c013178135c60098d709ecf004c8064f6180263da27a3c0131f01022e009808a9e13004c7844f0f80263d9a526c013149902260098088808b004c022408d80260232023c013008d3b860098f608093004c0244a5b8026296a5f5c01317d53b2e0098eca9a17004c6854ec980263b22761c0131dc13b060098f469c43004c7614d9d802636726c2c0131b09353e0098d4e99d3004c6744d75802635d26c4c0131b1132c60098cb09aef004c6bb4bff80262ffa61dc013187501c6009807097fb004c5fe47a380261e8a63dceb5014e028c7104bf182de058c1ea4a498a6e145a1e3c291078d2906009897d19d2272a51ac161028928c61478276945305942394a2582d206c2510c163028d2876009897d1aee262250ac339067a0e640fb4a1185f6115a506c1bf042127b634586d2937b127c24e8bf0936b004c02380490e9226943a0c7c90e8116f62c584f28aff17cc2ac85f086530e3c21689ec829f004c023804505ca0b9c17489c9197e262a033c1d705d60c8a013c38f06d5005e07b8122802b10e479f4013802626d40134013804e182400b80150026274c85f90f9029e1824033414f8c1242fc339814f065228a2278cfe118890ca65188613141908ee3ef903482971f6c42f40959b360f9c666407983220432018c7eb0ddd009e7608a350062009c00b80150026272c1c8838f18f501a62f981fd01da0db201bc693118100c65108027002e00540098031149210e440b8a10806328848738017002a004c018898c806716f41154031806228847608a35004e005c00a8013137200cc4c58cfd01da43fc00b801500263c3c40f89bd0c5e18c43148a25146228a4327867d181a36ea019c0312052005c00a801300662904787881f137a18bc318862905d20f845128a311452193c01a403380623b0451a90291026273c08e8a531e1e2852018ca2120523b0451a8031002e005400989c7220e26f401b8a49102e270c40989cf023a26e40198a1d05d2439c4c6800503b601e411d83230c5603645124033802e00540098a21102e270c81480371492204c4e68c9713ae34544e78027085a33f44ee83f5032200cc6468470806f009c19484391ace409c0cc83668067005c0098015137204746538ec1146a288488389bd2052009c019862b0c4a2894514810d0b1e036467e85c7143a0ba4414814b064500ce5108017002600544dc9107137a40a40138329006600dc04a836701da043483c8a2501b2421c0344095804e10d404a857f210e1ba201bc0270d0e00dc20d842d21b2215201bc027065200dc018801306ce0d9408685fd0d4613c404a86e1057611d2813c027065210e46b3836510be0b2481345bd859216f283bc7b91d29284650889c2a0df160c3f9506d8f6e1dfa51cc0ed08360d9a508cec1146a009c19487490e9e28e476f8a10a0530054009801706de3c3c4de89b906fa284487389caa04f15cc04a4f0f86523c3a7d9c58f0be53b5e32085730ef93ade359886482f705e40bd88549c530b1c1154def904a20d26ccc823106d35e621c885e98f743dc4e14a1985e6164c4a4454f8db6153c2bd4a09883633b2503c3fb067925d6411906c92c7183c7134819843a1d12376c64f19bd1a0613983d88cbb23540f045bd85821dfa1e0c273088a0f620ecc1d920dd0d6643b89750cb9009e0138a2081570d6442a40698246067c376403581b2183c4b18dba804f005c00a8013015601a44e383f5103202ac0098015002e01a44e3802714820f045248a19102a28c400a8013002e16f41fa88430c9600540098017006a37bc4de8a0d002e00540098a07141101a600a8013002e009c5208c7b13a620b46bc862f00cf019c01b803300d2177485f859d0d0135e60198017002a004c3169089131126d64da8a290c1e28324dac017002600544dc8619136a28c263dc027148231ec8408a3098f700540098017006a02ac0138a411bde26f44dc8a19078229243278a0718d20092503c68b21ad27fe7ef8834804f02ac1948033006a009c50a83ef06790a96114873e804f005c00a8013004e0a922ecc7bd1d3d0a964c6874f1d8228d20c2c42706a2061442a402794320a942ec802681e7109c0798350913b204c71485f2913722741a945d98c960dd41738037006600c400b8015002600d4170824d03fa26e444d89cd17da0d4c07b8025136a28c44c4864f0b46274c31085d8936b00dc018858b0c4a13e2013c2a50782292450c80370062) (q (ReplayFast.packedGroup 6 0x373e2488f649b77071c0fb4c8384ea1dfa051c5a31905018e05280a300c6018489884769b63085c1b24d9587de370a6bdc4c12151339e3e58a4b8866217a43ec8251546200c0438085010623ac06589a706420f6c73383d290f72a8c1ed8dc3154d025e04b887b157e21f4317913c90fb2afc40a8e851d322b1a04bcaab012e21ec55f887d2279025e04b8acf0e12029c05287fb0f9635ea508c01f038a38824edc2e706a525ae6d8864692bb23d45f68f8490f725ac04bc709014a0284042808300c6021c04b8ac712ba23ac50889cf139a04745f6874f0e9221ec54b8abf153e2a4c6e082e714960c7c71e83db1556339c1a883530836107c0fe8aa3049a07e44ed830707a1339e07680f718ea2aba525ca9310f62a7c04b8ac70e922afc3a78a97142227345f680a7014a02840e98e05049a07f46e780f7155e34fc26887c91ba213da508c087010a020c4ae88eb012e2b1c0678ab71a722a4a4aec097158e339c4ae89cf10261d248928abe90f7025c5638aa7014a02843a7874910f525765258aab01060214043895d15963ad42ce8ce1012e2b1c553884b014636545618deb07b61d3c54b8d611422203a6caca4b1556020c04280871d6a167404b8ac70e922afc3e49087101d339e0678e4c949725745658097158e033c55b864f149627c467087491b7a39f455f4a4b812e2b1c4ae8acb154e028c67383ef149635848934a4b812e2b1c0678ab71042106c74b8d211495339e067895d15962adc6dd8a9f1b2a1edc6fe8ce69b2b025c56387491b2a2afa6ddc0cf156e025c5638aa317c63244525c7b7155e1d2469f8abe9423021404182f914212576553870912ba327a3a9c2e70ea5054601080e6812f025c6358aaa812f033c55b8a4b012e3c9455f887d1596208473e864f1b7a27944ef89e91c56325c4c38e41155e1a2c3058d211bfa384436a851f1e220ad4644815090fb3c9455f8aa7010a020c0438e7111d6390c40a87c91526036443e8dba9e4b2a9c40b839b0e962a5a749ce5510a5339e6738aae9d1f193c6de4e7b8d16163c32785ef1e4a36f26fcc5310a561b6a6cac74f2285339e38480631b2a39ec5638e8f157e1d2c54b83931bf2339c0fc4e8f9cf639045634e7b8e9e1d2454b8bcf157d365605280a11cf62b1c3a78749152e2afc1c58d949cf70e3471f4d5185f2354233ec60b0cf939b64f98213203936ee7208aae9b633a4c4074dab8b5616a44be4ce7814a028412881c5049d31ee05e880e920f1a2c3098c17120e3dea627c5cd09623a3a502c1eb0e4504b60a18d9e819f033c555862b025921a642a8699830617c21b0c659106d05561b38fb106d5033e6278acf15260d8430780cf02aa2b1c736881282ab313c56780850106021c63d40cf814e028c43486870dde0f340aa8acb189e2b3c4e78ce110d21a1c05380a30dde192c6d58a9f06c2163c6538a930c1e170c4e6805b1b762a6c67385f308f6171406b8bed0d8e025c5028ac706f61a6441b88330a5e0a2c02f80cf12660bc438784a29b57218421c8aa699cf03b407b8ce7153d21a64e6805b139e329c6278acf06c2163c549860f014e028c71385f1153e03b443486ef0c9636ec54d8ce79a9a2a9a434c869189f055456580a7014a028c4108c4f0dde1a1c6738361014e028c62786ef0d0e163c549860f13e638ac1098d251c4e17c42f78a9f097a36ac6438aa69b57163c549860f014e02845638813022a36c42e34c4f82aa2b2c41083611526183c05280a30c960f345638c4f13e627c46928ce1102636ac41b4c4f879a05545658c4f06c22b1c0aa8acb10422a4c30780a50146204c553836f08ea3bc420d8e7a989f192c627514b83960f628a4c5a9101d451e07a86950be145161c78ede9fd315747f44d0580b6325c6824c1b8b56306a452c1eb06791a664018a4b012e03dc7138979182e15fc0c388a50d3144e63e18e969bdb27cc4f88e2b19c232bc2e1436186c22abc05380a31bd938ce7198eb49d270314749830712f9373640685a7191703a419e4c578a2a19020aad147158e055462b8a9282ab029c0518dcd0dde021404180871916055489c4c8b8f4e45120aacdcd1086055454d8405154d05568a38ac7157604b464581550c562aaa645c609191505568a38ac7025a1824409858f014e028c6e686ef0d0e04b4304805b0be2210c1ed89d71a2a273c08e8ca70b1e18245258097140a2a4c07880d91b76171c1938067093a26f40ed886b02aa22240278128a28f18c4096448f891e203a70ccc971c3145166e6883ea287351454b5139a2722aba6a5c33b01723882612c381184a03646a5514183421b5289fc0a7014212dc279513d8e922b1a89dc14307ad3d0e08e8ce107d20c9c6668f42a2731a6c75a506ba0d615ea89bc94d0af544d60a186469b8702940518dc298f70f3463d51339292240c60b513188ea10cc20b512f92d2389a896cf17045144ae25e8e9c84070bac101512983fa1d0a657c499195e20ca893c74f152d44966e08a92a16313dc85884f88f3f1e7c257877d0ae2125a891c42d2242057c5f2512187120ce2426c2e10fe917ae40485ea8d33213434c507f9046338465388010c9e170c83080db20fe20ea714c3691c520d9a88fc02101d1447613a8782a22f0cec19b816b222d446e1fb83f900e1446617e833b066e1c8c392816b0a8a) (ReplayFast.packedGroup 6 0x4140444f8b832e03227b3c64f0d16182c2c7882113e627c44fb8e2b042633844c38e1f1c2217bc6de883713da127c0ab84c10f2241aa124c061049201427b2c9f117c539ce20f82ef1ce50d5e20f82ef06ad39464108e509e4b00145864f23851a0b8a78ac0610dc206b476087f89e27086c6c64edd99121b5276dc58f16261abc58a4eb1929227c442c4e4f9046393c70d4e998c1639ea603c0610a2a143409d814300e2301c0454e8b85de39da742cb0d05de2c2a73ec5390a3139e62c78e7794be20ca738cb4703b62bca733c06b0d09395e06081448aa3018400c855082eb05d45c44e4d8a861a12721c21b06c939060b584189847163c3058e311016130425f8909184538ce2248e2d8fc6217a70ec0610036007400c89c69c0b13d427b853d097537ce0cb8c289bd3076c6564de38e962be26e6c2c9152d370e0848600952f018454b4da7863a369a6e0c8051f69002618680089abf0c346af4dab8b36373269ac2e71a6929ee1828a7a8d9f20843674da7805641fa6d2c3e921bd03f606c80fc801308cc0044c258c3630924dec02d1379365e02090c89913183c6444993904a264a6cac02d2001357e42580048f3f209c7e94201807e0802281c5030f3d34d61b98e1c98c7026c6314c7b946e3c5262fc3a71f15313e4148eda988720948234ab38f522aca609c615219d2f6e2418fa8957f209455f4acf8faa4382565c8291e452b1e4148edc95871f6c3a34abb871e439255bc47d1e25070614281c0955f0b0482743c7839e0f1a518c1c714612a2e0608a8a8ac713d42b184f89557018400d8019003a2692553c0611d612a8e6af8a9e80f3030403c4a9f80c2006400e801b14b52a6e0308d34952f006c7b34a9396ea2efc33e8b8493ff0fd442140878c9e021a4bec64f195925ae42a841b19a52386177897490fb107c7c2487b8c9e3b1241dc01f03d638821e6c0cb0b9504b6183880e80c301846f440cf8602110c1b240a78bea317c6904097803e039a030c09715761e1c3d3806081430be47108d4b003e38a2030c0611595020e30b8da680c7193c8888dbc80c3020c56380cf156e04b45558aa700c6193c0308acf1b2a2a8c412883313ca34941e68da5152501860678ab7025a2aac0308aaf0c16193c05380a11b7a39ec4f284bd1c56410c2794087904202166f68dfc81072a9c62c806280c301840428083010e38ca1e6c0cf1bf62ada031c063154e0f340438085010623ac6438a9f06e62a4a1e6c087010a020c4758ac707022a4a031c3cd158e20ec551887b010e021404188eb025a2aac0678ab70c9e20b44b28e2b110627946de8aa7159e21f40318a9f152e370c17383db1b462a4a43ec12d1556033c55b864f1b2e36f456745ad8b5a203a43dc087010a020c4758061025a2aac0678ab70c9e2a4c7238db89077021c042808311d604b455580cf156e193c41283e105d220e44f288f918260c821e6c087010a020c475812d1556033c55b8617079a2a8c2e6c82521d90f360968aab019e2adc30b864f0b9a033c55b8061025a2aac32780850106021c41088231bf62b3c5618eb5139e338441d8aa707b610cc1e882751b56203a030c061158e2a4c0968aab019e2adc30b864f079a2a6c17d82f915462a7c412837b0b9b2f6c40943cd825a2aac0678ab70c2e193c1c080d9102636a44e788011cf1029641283e113fd0186172812d1556033c55b864f010a020c043806106120bfc1828aa311d62a7c41283e11072279447c8a9300cb03641b9832080c3018462c8aa680c301840678ab7025a2aac327809715760214041808711d638b4549861901b21c9424c8fff00c238b404b8abb152e2a4c0968aab010e021404188eb0e4a0b946d183e115460c1c255897c80c304b455580cf156e193c0328061105a1a1405280a1010a020c04385cd10fa23ac4be83cd154e0e6c12881d31066279447c8a9305ca036471e832506e60f8454f83011545018e2e6839b00c50f36043808501061734475880d019e2adc3278821104620945678ac31d6a2a8c28a83010c822a7c34386af155e435c549412d812e2aec0968ac7079a21ec470896b1886177c2ed8085014a02844078c4f10fa08c46f1824e90fb025c55d80a5014207940e6824c90f704b456388e10b9a018407385a118f5173604b8abb014a02846e0412d819e2adc042808300c2021c2e688eb152618746db887b0702273c4e68ce1023a325c75a8df301ce269c05e887d106a2afc1ed8aa3154e04b41e98687083610cc42a8ace90fb018407380bd104221f45674df3812e2aec0438085010617344758a9310f641ec75a4dd58d1e2302639c41b06a1173604b8abb18e6375470285cd1be5381604b8abb179623826eac097157612c44708bcb012e2aec258859f1baa177c0108e049bab025c55d84b111c21c945498e7710f7033c55b887b1baa279243dc64b1b7a337c41d887b159d381603080e69bab349469c4dc183e2375255fc3e1106925ae47080971576033c55b80850106021c74584b7227e2b1c3928bcb09962a4c0e981e511d637044be8d390b42273c08e8c4515460c2440748e1812e2aec0428083010e019454b8e05157e39045638e57227e238430484cb15862a4c28c8823219e273c67088331886192c4b58eb49c83025c7458aba9c0b025c55d874d1d162b1a6e8c5eb1c4d))) (q (q (ReplayFast.packedGroup 6 0x12292ccbb70f722ec292bc9f110a949565e38b60a4a716a42d5808ca4a349444148827169549465a8882b177148ee05d923a9ec73d8c5a7882b176d493e2d485ab01151056036806f0829429e8538baaa49b09bc0e8524b888a111c00d524996da2dbc923c74b15ed490690f9240a48b3be44148b4ea4870b2c161877ea48348b45df5085a10a2dda91fc19b0326191291ecaf30e9e2d1a91dc15f028948e6035827a9ab70ba46ad5237839a203a91acb710dfa2dba4b9cbbb12e62c1a8acd15915f948ce8cc923187120cda917cb410b1e2cfa90bd21716d948b64108827176d131e2638bb4a4572e943dc8ba2a453273464b8855104e2d7a913cba917621d2c5835225977e2e143458b9ea43348645be522397321a2c5bf4e259c4a2e9437e8ba2a4432e845bb860b170d487690e8b86a43f20844118bb8a43b2e8443d8b76a4372e0c3458b9c978b2f145d3455f9742157c5de52198d162e5a90bc64f172d485690a921715b6184c5b552178c16183c570521596f62d9c30c8adca42720cc908cb53241f193c5ac4fe5a2fe41ca62dcc5b125610947f2520d840e376a905c0710a1a3c3a904c2fb0efe1e64760904fa236413a903c19703220f62902c06d00de105a842c6170c1a2e8434d8b8698af16a462b4d89a10a36228e7c01b239d14f629e85430de5480e20587af1081281e17d8a069ba325a44818dd0a403167483c89670c8d47fe8d2833ca3fb387c5bc51fb894e13cc29a8496a3f318ac84351f78fb621928fac80f05fa0bfc02451f383da0cfa8f8c4d10e8929061828303148147be0ca830107b23d2c1488278a1270f8455f9093077147b61818088a3d71f6442f51e98c42410a8f3c5dd14fe039a8f2c4cb179945ae3f2916aa3c714543be51e189ae01228e8d1cd23a1477e6e68742a3bb042421b836ca393136421b84352391476e26b8746a3b30e3c8ce51d7885a0f4a8eac21f071e37cc8a251d389f6125a8e8c19b0ae60b2c8e7c019003a27028e6c57303360b2c00d51cb886e2a6c17c8389086a15441b451c9803646ea8e3c7df0fba15428e2c7fb0fe60a6417151c391aa224a8e0c7d110c546fe28a8276a37b0be41c58edea377135c26c8019009146e60b381aea36f007400c801b004946d6443804ea36705b407451b185f20e2c72151af80e212e42eb51ad9c4203a403581f6a3571cfc1138aa2a353110c432507b8d4241ea8d3c7cf1a770b5c3fb46d79a761b5a8d2c2ff05fa27020bed0d71c7a34d432786510c9a07740be51a38a8e468c239816900e20a4c1ea83d1191a06241848663028d468e2a3829900e2058c5f883d305720c1c3cb82788bb31efc2ec51a1887a217a8cfcc3110be1f5c2a8519d843e0da28cdc61b1b6d4666201840100e1465e2ce8d9f0c8204ec2868070a32b1e148c9c9ef155d464656c837b164d3dae3798f6b0dd1463e4158b42a31b03ac10b8046a317167c2d084b7004a46260f28724a30f19d4760518583c60cda8c1c843107e1eb48065181897207ac393427184e2006a8bfc59b0b3a2de28bec3f307e201c28bdc3ff07fa01c28bcc843107e0ffc1d94c0398060d3a814c443205221928bbc3a3066d30b637b8deb0f1230b28bac42d06c945ce4298d171b4145c68b88aff0e9a2e8a8b8c7490e9e2c0287ccba90e9e2c1a030c06121f1441e0309106a22f018488b50f780c243da873c06121cd4466030911880270184009500d80c240327f0c0611fc10ece03083b2a0d301848344f8180c23e027a2c0611e89280e0308a029b9301846e44f6980c23da26b8c0611ae13d860308f609e8f01847a34f0f80c23c3a00dc061003500660308018803b018400e4ecb80c23b2a685c0611a153b3e0308ece9d8701847614ec180c23b02734c0611cd1360e0308d829b3b01846ce4d8580c236126a7c0611a9d33a60308ce89aeb01846ba4d8980c23622658c061196135de0308d7697ff01845ff4c3b80c230ea028c06100a130a60308c2880e301840384bfd80c22ff23d1c0610f4545be14590dc94430f5c1e88193144144262c79109055545b62c88593041945ae2678744a2d31e5c3c0516780c219ac3338070a2cb0a6c0fc516380c240344209161853a0cf2365c061003a1b2a753c0610d661ad4753515f90be37341b6515d80c207c467b87250a8a445a8adc5fd1ebd456659782071731455e03086a51e7e21742238c290bfe18142d3810aa237018488d515582de10528a9c29f053a0cfa8a8c64f1c35441603091048ea3018400e87509be701841b487431be61cfa8a7c56d0b4619240518641229b058c72b4f4b83363d2a8a1c62b0bb544fe03086710cea01c289ec6670c8d44c689385ab0b52271c41089c0a24f2e54892c821172509de3c1877d058a09da888c10f033943b63a68af2a1cb018400d8019003a262a86fc16d06712f060308bc08a5327cc4c2868b104237f43278f37006e1f0c3698ed3106e36f45ee852905162fda864c0610f4e3b8c501508780c212dc83987210e4a29fc2a3829d00e141fe2b484910a2d1446011851104f141ee030850d00e2199409a8642a0d7041c1b64f6f83ca3dba72bc1911cad413e09d83d6a08f1d2458d5043899a17fa800c7b916393ffe1bd8b0a9fa7112c22488ea9f6b10f421d88ea9f630b7c23b4ec980c21fd43f982df0b123b2465888489f53) (ReplayFast.packedGroup 6 0x7b417d8336a77b1e441f18f04a77720cc55f92f6a773366c44752b7a6ae4adc00d51bf804646fa95bc7cf256d4ede28a89eea76b143488e53b38a1a05b4038535d93a6193c4e24f8b86124d747c58018a76304ec324504f85f6413c03853af87ee0b7413681ed0541478e7a391e313853d1e1838f46a75b447477f850d22f94eae184935c9c1f017c5fb895117ba15ec7075197a2ce465a9d4c2fb22364e4a9d3c7990a1a161c25986670a914e960028b46a74700643a853a1a01a211a9cfc7350bdd4e766218fcaa737252c2bd5399a5c22aa430b8ab4a7270f4c1e8813b27250f2641483c8a1fb252c87e539781da048a9cac38905f2133426491cb14f64ab29c9c26d00e10d861f483609b770a3c6dd53918cb243bc41b538f8aaa444a292c5250906130c280893f126d179e2ac85e7090a130a9c6c3f5109106be0c4815d035d4e2e2c586250dd14e264d382b6a70f197c871535b860210b49ad5385a3960d9a9c1cb490f722d2a9c0c0e3056d126e9c081f317fe126a9c0c29b0f3a07ac806850d04ed4dfe04886a11d4527d62c289f4a6fb1e9c331883ea6f719240b18f80a1db43b45a45019a6d2459c80c537996220dd459453618b3a03949b05377922a27cc1db885320db094c836537587c20ba41db476786fe1d9a9b9c69510b14dc6579837916494dbe8be91d6a6db1de41eb536b87e20a4c1e851d78602475a9b4d1671b3d4d9e3598c26a6cb110421f801aa2770c2489d53639a5e07cc5ff48f791ee214a9b0d1670bbd4d7e2d486430c8204ec2848070a6bb050c60d900f07a619248b3929502de14e4342535b84a60f429a6c9e3269a07d2365c0190d95442e180910aa6b31f3c81a4f1fa4863c7a94ac66125294d5e28987cd0ef94ce62179338a6ab403c8b353538a1e0072733c06f1ccd4d4668983d7058609e29a7cd0518f526964d289c30e9a26329a6c29b07a94d2e2d4801d028219229a4cf5716c942ce8598070a68f1b9c239534595ee081c594534385221e0a9a0d17d07a930ae1fe8c2aa67f1a74350801ca67b2cbc3278b28a6274c4c5cd533b87a20ae4237533985b211ca99bc6f7176d4cd6170838f08d94abe51a92ae9bb72ca46ed8adaa66703dc4ed533184360b32997c37915e94cb62b285730ff13b5e2d48cb71dae4b4c00e532b966a2e0469a8ae69e133b847844eff860e3bfa994c16b01914c661839318a4e71ad41848143078249ca993cb010f722c0a992c58f0f3d4a863ec92a0a6470114023836f06ea0dac4e4532182820f6298fc56f0ae61d1a926c307249a088c00d52a3a5462c1a98ec9ab0ed54c6e1348070a63309d41ec531796b64c563c48b5ea627193c5b853118e9e2c0a926d24d00353c660498f18a61f089c1b2530d8b3a4acc90089672617024491d5309a5ae2dba983d2df17094b5e96b8bb0a60b3be441b53039df24c0641b92ffa50a2cf297ec2ff13852906520880ea5f703dc47752f9952e15441b54e838d0e3a0a060c0c10089332e2d18ccaa5ef2d3c5a2864f167d4bd60cc92f4a437486c5de52f58322191281fd03f16ed4bce350864503121bba76bc5131dad4bc60228047004d4bbe5a2868b16814bb617c838b066d4bae0bf812ea5d32dfc7138ae4a5cf2e047138ae6a5133bbc5c18b730c1e2ba2777d2891ddd4b961de83b9055a098295cc82525714b8e5a092df19bd4b26964807098ef31dc5094f5582c23d52514c16b14514b867d38ab4a5bf2dec3278b669d6f259c95e8eb6a5bb0bbc59b4f6d953e3db452d52db81f2365a96cc0b900894b5e3278b98a5ab0e5419d52d38efa0b143c152d186ea0e0456a52cf968e2f8c59852cd96922b2c59952cb80322aac00d8749131d33965c28b751642339457552c98fc6099c3bf52c7827e02228f6c30523d94b165d492c38e922ec2960c865257a190295fc1ed066d4af62b68966a57706ac85552b987c20ef295bc2710efd4ad61358782a56304d409f92b100e138065b28b5516b2491470052b38c824aa432352b1a0420222957d23b06793a167578e84a55b0d9c1b2804504421542955c41f16514aa60ca923aa54f1f549504619973a2ba430c8b72a54b2d3c20f8b38a547076c59052a185b21fe20a2c01902894a1e646847297af2d6c70d8b5e879712342d4878324862f5c1e5864903364a1a94fcb3106ea2c6294ec26d0f054a060cd9280a08341045be527b85f649ea94dc00521c94a6631b885b0ef94a5e5a68cdf163d4a563328070a5272dd42c78b84a5230bf417f8ee0a51f2c2c8008be2a51b05b40b7833c88af024422b525b8716496a945cb4101ee2b5a230c4610de148ce17c9232a513186c3068adca50f15cc00e525d85f24972942c3e1161d4a0e8cc833888af024c22b52818122064c4b38648a4ff403471b527d82c6064c0a2527ba2360cf222cc5ab08b2006293cc193011216ac321527796620dec57152759836498c3205273803215ac89ac5ab22691b7617f86dca1270ba484952719516181a937d199067949b65a68b1f05d20ee240ec81d141549ae0028b5098f331e450d526996be41dc5ae526781261132932c7b910b1498e4b3848d0119496e17c833a9ce339c4586461f8c3e496a800d001163549865db8b3916422e145d88aeb0f721d4c71d8858a4bf2cec1ba8b22a4bb0e24500525b8c0232a42a8810709a6)) (q (ReplayFast.packedGroup 6 0x39fe940832b901e0cac39240bf9ec61044942839d1cfe16ac2d480bf0112079461d87230e4a05c43c384990c9620e44f489970b1a170a73fc6430c9214e428c92f31cfd3fee25e857709dd3a2e3fe87fb0f361fa220ad0810829311e1b98ad88ea31924733853922aa437c3424415882a217443093670fb2205c40a836f0c52311c6b383970736509c21e8fb52852006400e90e5003623d43a88a53131d311e20a886126ce217440a8629102e0dbc20d88811c4a3d8c6238b4f16ea50245c28b390b1e0bbc40589091ff5311e20a8861102a18a440b836f08362204623838d073238947b193fb16922dbc5d19309175a2dfc59987890b1e3a2a9fdce251ec6501c4f289df1c722d54a0d858f12564feca17c2ef164d311e20a886126ce21743ec88150c521edc4408e251ec6501ca1e89e51d0a11346238953032613ec2c68648988f27944f389530b0a25742c78b7d18662e024aecb6d18662dc220ac95d16ba2d644ae8b63082a2574a178b530c9e311aa17c39916b638863a58af4882b10544ae8b58882b38fc4ae8b5d12ba2d8c20a895d16a6193c5ad86f528f62cf220ac95d16ba38fc710433b81d20ce419d8415285d518e14d80709c432574a398e3501d70be42d585a901d65134710495d98b2205c1b7839b0722518ca348b9f172e2d145d08b1715fa2cbc8ac8a53083e2572a34cc6928d251ac327946c98470dcc61140e98176057c074547d961223bc5784c1d85ca202460e8338a8e751cc59e547b96ca491458782e928f62d8a623cb3d16a60dbc002839316b61bd4623547ba6022794a3cc95328ef163c5aa53fb968e1d2c5794c4796ca49145b18f571d0a4c0c94289e513be23e44a98c9718fa164c83b8f3510a60edc1dc8b0f27f61f0c8518d03188d51d60028b3ca8e72d945a98b6316b62c9c5aa8a1f154a3d9c648547185de297aa37c5470a7e1ff2a36ce8528d200149178b0d1ce232b456b546b977e2e149528e8514862a245648ba9177e2ce4583922516421bd49228371184551a60028b3ea8cf136c279546586e232b2063c0c725e700842d594370c9140b60b081671d4619142b086ee9b6b3da43d8900c8a833824331902d196230bc2a092f31b69518e0028b48a2a7423c2e140bd853a454c05e8336a8c32e5ca2fc74b15f951769018bff2305516e20d8752817b02f4074545983c63882a2bc37106fa2b52a2ac019131d508ea118aeaa8a72ddc5c3803515d95146044808d0116381a967d2cf175520ee17e883aa81f0064a07544f92ae2552a26c1c5008d422e8458af8a55b0be48e592aca48f491c5b6544b8042042a955d2ab167d512659882ef168d511e5c387b9170151168008b22a88748ac5d5544196e21ee45bb543f852a0a6c23953e58b3a19a46e447b18f624f92a1ec44b154d4536320914d0c914ad607b837706a50a860f782a08f4b2ffc31d87a5256950ee21d843d0d9539e63278e78a00f401c5c1543983e61c9a817cb53205e2c3aa1bc56d0a3150d65c08c1715cd496e0f8925aa86744245aa52678122499aa18c44910c950be14d942d82c201c2623cc47025d50ae5978b29161636e456a537b826a19128a7c571229d46fe62b8e670a2a315c9bd91bea02319ac8b38f8120220a3c3bf49ef8a2627baa14c2cb087a4394555801d003646dc00c90c7104a274c4c782ef0b1e1bd4495540990c20b2ca045283872a4a0aa13c43b087a3872a12c2db08d9424e4129092a8472dd45c29075164150863ec843b10c5507e2238089275716ac9d541898f56342c09d936882bb06240ae8144a83b14e4324541b967e4d147c28b289bb72dbc9a28ddaa82b23ac1f090e4a6eb20949ba52739b3e0adc0c9923a93873a9c3ec8445138649cc1849354a2d320aca0a42c3858645a431b904ca8333b049ab5417889611249b386caa79f20ac9e7541585de25228afc30122bd504e1bf8a52a8232dd43068b84a33f2d9c5bd91511709457e221919f22bd503e00d801d131d43d68738bff0f5e43d29aac63926a950369898bb69c0f051400e8e06a817112442f540988963872a03cbd7242e4c4c5a9915116b150160d686eea80711147a3808a9bdf4a146f7540180321d443a7898ea7ff16749fec6432476177a76bc5151dad4fee6228b0ea6c301ac9b053f9887a1ad443149fd8b5227f29fbc4472496007400c89d2a7eb4acc15b488d911a24ca9f9c61d0c362daa9f8c64d0b954fbe58b861d15a54fb6586838115ad4fae16081cb04614fa60a1808c9f7720a47dd53e7901217129f2c66d107d46362d1918ca7c7141428484daa7c32e643088b7ea017402c5cf53df8c362b8a8c6c5a90b5646326ecc3751bb14f7613a81d0a7b7194c6de529182ca059c19c4ef59dea4a429ecc38f085a0daa9ebc0af01b94f5603881ed24654ed63cc93b4a7a70c1c1eb501b8336406a9e8c2c307a54f3e174892aa79b0b643e78f149b6b19046da86449cd319a46ce904d107e353c734816124020ada9e5c7af080e212276ac01d1da93e0e76087cf1f054f268be842f08e54f1e00f80e89e07209c78153c5871e36c453d92f0a3c7027c04d86da9b630c0c6d849c39e8e16748f189c30f363b0428a916721814e4e8be939286330c642e3539da77a4e729e1c2e1072a466423753c18ca61e3c6de4df78b96170c06d8df6a75f1e6c9d753bf87ee) (ReplayFast.packedGroup 6 0x1fd2802c58f14be2d622a0c595097e38c201bc0bf175e51ec8d185410dea2e9c37e8bb529022ef43ca8b4d20d22eec1f087ff05d22dcc5428ac5147e2e0c186900511ea23e464b89e526a200dc94b83610836107c00489770cae2cdc5828bf7071e0b8413f846f1aa611d40b38070a00b1bd45d386fd176a52045de8795169a41a45dd83e105d22e0c5b99067200a2ba2833c95b1c5631f44f290668a83468ca3d80bf0a822e9c48b80bf177602fc5b98b4d05d22e0c2c788251016246449588f513be254c2a08ba728f62ebca0b87952902419c5de500581b241748028324a0cf27cc5a683e1104a0ba45428ac5147e0c3441a929706c200dc9a886571f9625dc2118289050a31bc8335417817e2dcc5a682e91706163c412895313e624ac4ef8baf150a2b1451f8bb5282e520c5de548585361ca2a41c3e1104a20d41b09077006e1e343c58fcaa82f02fc5b98b4d05d22e0c2c78825125623d41f09417166e01945744541a34651ec05f8b4d0a82520a6b8c585128d15062a08d70a9070ba45dd882507c22dcc5c1858f125623d44ad8ae901b2417438c8324a9031e543e5947f8b161fcaa0bd41710c151ee05f8b73169a2ebc5c18bc328f6468c9abcd77173a2a1451f8bbb0c9e0f8438086ff0dea1ffc2c7883713ca27a4715898710f651cc8308867118e24b49ab8527094551ee05f8b73169a4ddc8d1547381b619442e25377973a2e0c2c78a5f240735dc5dd51a3817e2d82294c60b0a5122463df889081d7168c07551238d8e357a78ec19b234520f641e8f1ca0d70c148354d8987f2448a522d203145a460a48bca451b1123c67d388f08abb157448b4e0f9f4e383a0bec37302f914a66788528a6a320a49bb510f8c22443a965c01d25953e2e0a18f8a9c03212c7004dc180823702004c84b001121fe260887ea55b0e24956533b885e4cea8f7c2fb26a1187e2cd861ea347023c8f7483d907a468a603c779180d458e0379162a1ff0e4487f500385f6400a986c5d5261949e60cd9278985b208c616518b8b36462aa29c02321d5029617480a49deb203477a4f8380d63e0aa01c7e3280550ce35590d8a71f1ebc85652b985d24ae26adc8251ab549162cd91e8a27b167489e420386fe080a891c2f922451486290938e8a23024c28851138a42444a8e8c84b2489216e42d91d0949312345244061853e018252fc2e90c9e209452f8cdea6af163c6dc86d30db61a340d252e98e922d6a93fcbb30e922eaa816c68b1e053ef63ca93569ed302b49724ec794be4c02704d43316c137263ce849b0e451e9671289488ac32c5c5698b0b01ee19f2063d2e9166502fe93f80bf28ba35dc063904d0cc609246609474849341343cb884117fe517414b87f50f9e1ff414d8d77102e20541ce84ed049a08c43d29236818f02fc6bb945d018e198c704883f1d8e40b46a740c7817e1ec4634927f017e158440b836f19825174124864b0cda19bc5ff8d4f10820f6c14b87f517aa1fa4063808f05960b24086836d05ca001459f8b41161a00d456b456198d202fca2e8e8524fe49446bb8b3d269215847b487a7107e2ffc40a829705361ff427487288ac3517412480051aee3ef45a94249907e37244218d4f0f5a16a40b08817097619147518d6b0ad2158412484f29f7b38946bb864b0cde2ffc6a782dd10821fd45ea83db05361edc3f482c904960dbc587945310a627cc47c89530642163c7de527f817e217443082cb26ce35dca1e927ea8db0c849e788f4a4ff02fc6bb945d110231a442e88610596106c226819324fe1634a3647b18f621e9c501546d9d0a43247128b3d16aa2b645878b2716be1d4c41590c4a4ff4d9c4408dc90c9219b433780c70a32353c011927f108151ae71d88ee817f31a405f546984ba375aa14c53b0e4144660f892ec9bcb165c6f2441583d6446205fc0bf18b21052a13c5430e41105605f8c87082949869848ae51f6b337c6a49074882b420420a4e6f883e33963dc897513e23a5220acfb5170a2dd45cf860b16722c8405f8415284e2efc9129245254a49843ca872109322bac6728e6f0ea549869529260a84f21849b39426a5e741d45765239a5e62dda7dace85017e10543848fb51df232b491c8b49146e29f45b7930917322dfc58d8bb316661a2c7d18c90995b3a143ca87210e46074ca04800515ae2cfc5a292f7245e2c3459283731959502669982e127f713a43fe52f396d62c4459492ab15b6324471d8752a47302fc7428fb524722d145a0922f16a22d2c345879ea47302fc7428fb5237f330c0024fb590c2508440b9367087a0dbca0a801d1f6a46dc00d801913724d7401a89d2a2ab12fc69440bfa1022d8c05f8b5c8ea34b4c5188782817f02fc59e433b8c1646fa05fd155017e0e3417c80eb06761d4432151bf8c9e2d545938b650b1e37b464840bf882a02fc8aa8b5316b248e43ca87210e4612ac0f591bf0b56272a8dfc6bf237e203c17f89caa4732b6490a8b550b1e2d7c5938b650dfa1a2c6f35155967a02fc20a90dfa42a2d4c5ac8ef90c9e437ca3d8795100a1c8424c8e52a1bf193ca3d86fd16bd394e72993009cff05c40c681b2817f2cf4430885d0fae1f64a1e8861082a205c40a860910ba1f5c3ec8881089a06340c98b53017e218440b885d0fb22204709822f1cfe20342d585a9011207ac61d923903a1)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9a66dc515269532f63f18273280614543c242c3888a4fda0a7c811006643d45878b6316aa053c5b28b5316b6204401983a705862d622f2c5130f9a452461c808c85872d74305864f1042179450f8aa51ece3484788818305862612656c3091e96403c72080c88bcb163c410860b10fe287c5328aa51ece34846fe82b50bca0b3a626c85510a2106c3db8f468bcb1a2c2c7860b0e6217920a7c811006630c49b3814f0d6a2a9a0a7cc3110c2111c475814f1c39307628993b12831263e9208b77174240fc5df8b3b1e9a193c1738e7690b7023c0a086430c9214e44e88e670d0a0f5c0b68f8b0aca146401182788acb145413a8088829f30c443088812496111c7128019234600748db814f131e26fc9ae858f0f12208c73b444d81f64b6a05fcb2512c62b5a01bc82510522efa019c037017e2dcc5c18baf169a2c7c5ce8bc30b1e216c5de921b105200cc37a86fd174e2ed46e48bbb0c9e206c6f68969273e2142019c0bf10b62ef45c18b4d178600dc58f844d24362e7460e8d7710522dcc2c78baf177623743278b370712105411b896913e219f442a902d01da106c5da836b0f2a15940194c1d96e62f0c5d78ba724062e0c2c7882910fe2e745428ac5147e3d9c4288855183a25a4611c7310bdd30766538ce11f424e7246ec82905de3eba42dc44d017e114a40dc64f194e3384657887a8acb07c4392841522ba12ac97e445388a64d9c753943b23d5114e43093672875113605f8b6081fb28c439140bf806e02fc07e433b96762c24576947b040e0ddc07b8df4817f316405f8b0d1f861acc35a941711d503f65ae8b3d01fa00dc37a80bf089a3c642298b0f28ba2d4c5ad8b5506760e3417c8d51082a4574115433b8dea2d6c3ff8b5906762d8a226c0bf0d661ad437e8cbd16be38b455340fd967a00dc07e8b528587084c33e4237994e33844a48e2f183903f605f80fd046e517458742379e32114c3438b0f046e336c0cc85510aca15cc5b18cdb1aa20be41c68b550b1e03b440d86090be2352c4b481c519c208ac124823f1cb908de3438b63242a209456c8b550b1e2c9c177944f1c4d03f605f86870d661ad407e945d16262c5c76d88eb0c1647ac3ec88b305862c2c58e8de715a503f605f86b50d6603f405f8b630d661ad446e884b046e47ac553423790b6113415e9067046d23764598551152e3132459c44923d508de1249477046d0926412920f106508de41289e5285e254a07ecb171db623ac59091eb104a193c7e98e851d8d03ae1c680eb1c6900de01b824916e62ebc5a68cad0d421a743658c2301fa1bd437e8ba7176a083e16c87950f9e1fd207ec69f177a20a41748b83175e401c4d689e51aee1a7c5de86a10d3a1b2c3438bbb07c2163c7dd896905d220a449588f513e2266c1518a85158a28fc16c858b1de21ff43db87cf0f0e21645da88390ed6107c21186570cb2095c12e889711263f2c46e88b3098203f439c8325046e083a656c249169a2ebc5c18b73178632b49ab8c229a671f8c16c87950fe932b61248b4d16e64ddc611c24916c1207e16191ea849300dc1248c230d3a32b45ae869d0d421bf41868cbd103e1e545af481f8c62207c2c58a390ffa1c8c00d8295048e07d265ec6f516b5308e01b82490d3a308c6568b3c984709246118d770cc6210c186883f053e103c0b386312155308e01b82490d421a746118cad8c62162c69980512161308e5a98b550b1e0ba41868b63104a24ac4ef8def154e1e1c51cc58b1979092601b8a390492308c91c8b5c984709245bf8b6f169249845d84249861a1bd437e8c23049248e48028b471696321c6565005984609241868fc3800a3ca61cd82e118121b0c0cd8f2884932cf461186f5061a3f0c3d88e25274a33041244fc3861a2d6c86f8b6298471bf435986b5200a41a46118fc3247335d45e08e2498472d2c61190e4a0d32e0461191b69f873f0c37e90690876217c3f18bb7281a3ed457350698032007400d8e1d26ba3ed44dc4fc3a46a308c8d14e53900a1ffc186860b0c9e4c047298fc313ca00bc71582131b8217ba802d0050d6a1acc3439239167a1bf437a9068a4731ec471287cb209a1e5c94c885ea0d32a9c5b191eb08920c34942932b1c5a2d6a802c6b50d661bd491a8b6d234638b683491ea947300dc3438a3914fa2e645b78a3716fe2d24305858f05d22d747168bb310523eec4a98955130627c44f2899728e635dc96b88f1176138b635986b51556505c5ae4a39806e28e48024c23887638b251ccd770d0e308c5a08b4f245e2cfc5a292f724722d4477c8ad70c1636e486b895b164a325c02d892b0722348480e82e5147148e635986b5282e4392611c30d1aee1a1c97c9239190e308c5c38b8516564b8c4718aca9847308c5708b9f165e0f8469a4c2385d252045218ac915122efc57592a5167220a461154818b1e297aa3dcaed1c4e2cea91ccb67247251e66608004a5f31a1c35986b5282e46dc4dc91a328f2431c1c8843925f151e669a83e11aee3872a0bc43b23d5468e00c801d23454d463a58af0a347006c4e95005a00a2cf2834c7952485401601b8b53200a1a1c83482e9061a2d8c0028cc1049249445b28f5328f227ca834c037200a2d4c35a86b30d0e48545b18b55154e2b642c787d923d611241618b271bce2d7a802cb3d16a640145aa50678f0e) (ReplayFast.packedGroup 6 0x442e02480450c0d43fe5908b3905ce2c8459c8aeb21bf0dcc71e50b18122023c0a08089269609e429c9340907b20f44ff509785ae086c127508f96ba3c0c5af506992ce1ca2833d3d107ad3f7e3fe87f3057e0b8a7e2c789163915460848550804b31a40124e7d906e3c14a068789242d39b616b824e9bc72d7c8a88b5a8bcb168c2ff86010bca13346f14e4396a6193c5b14e2f91de2cf2716c27907a9378e5458da18c9239f432145e7860210fc72145e58b4617fc3008491151619222b2c29d03f50b0e14f8418804b204401982c30aca0092075c47508de059c0d84025858603ac5bf802516fa330c6f1402581d631640124343895e1c82012c2c3170e03ac6ba8b8510422d9c9838b7f102200cc5898c8716560b9c1a1944720ce2be41b8820715ba03642b083db18ba106c2f2830706123fc425580248bcb0f441e989e3027630ea2b0cfdf106d14a68478db886873ef47cb879528124d6439191b713c6272c218814126810cee2f38d2885870b0c62c80ea858703ac6bb881100660b0c2f280eb1aee204401983a706863894920833b16de2e6458d8ba317662eb45d893090f1236f473c89e505ca0b9c7158b330a5243fc2168fc48a53182c2c7867d1c5a25a46538fa0868717940758d770eb241a419d8a7d157a2dbc5cc8b1b17462ecc5d893091666163c305882105ce1c3c4818969130627c433e851f1bfa3cdc69083431e72368219dc5e501d62044019833b048a491a19dc5e501d60cec5cb8cc328bd0cee83485e501d635dc4088033074e39b466190b106761a2c84b433b8c9e1bd4661860b0b1e158419d882126a20b9c86b892b12a62a44528895b13be14a22b0ca9914b22c8c585856112d2084c6538ce10a510cee717833aa163193c58c8b3117561a2c86b8ae29cdb2c845d48a43244a39b2834cc8701d539b65648b3902fa2baa6f4cb091bd22bb2716c64f0c162084345867d12d2084c6538ce1130a27cc7698cfb1d1e20dc97086d51bfa34848b7817b056a36920bec2e70b1e258c4b4811d02f917960758c590bc9271628992530c8d17960758d75102200cc2f282c388660b0ca0b8e2d26ce21846fa8687197e387476a89b90c9e435a2f2c0eb190e35d440880330bca419c4e28b6f16d62c445b88af716ee2ca49a282e7205a0dc434589f30f3e38e44ce85eb1a512716643858f138a2e6458b8b9b173e2bf48ac8b2f05ce25d41b8890313b603dc57049c58b1e490464387090c1627143278e6d146e29f455e8b1b17662eb49118b3305ce3e8c6fe8ed10f7a1efc448889f13ca38ac4a9902320c2420a736cc87138a4904736860b190e41a45918b1d15a61a2c07b814ea0d30b9c327860b0b1e206c6f6890312d241a43458b0915da0dc49065069a5ce40b4a3d5067998603aa736c64f190e2cd459d87b91bfa27cc71590ff102d27162c7924117622c849128bb716720b9c37e895512ae258c57545e5990e35d47de8f970f2a12649ac87232812278c4e584ab22fa44ec83389c50bca468c73689d2938b3b5473689c48bcb163c3ca872313c61dfc3db81d30bca193c43d895b192e37f45918b0915da0b9ca3250679c3a271c736c43127591796305858f0f2a1c8c9ac8fbd16722cec99e90c710421a2c6f68431028237f4626934d0f6e21320a7ce6d1e0503ae5aa80eb20ce492483380eb102200cc0a78c3126ce37d4555940f0e964e8a0a7d06701d6053ca2e85e516ba489c920946116b6193c98a883313be325c84b902d16bd419e709814ea09f2adc38e45e5902200cc0a785e51b930bec13a8dc924121f3400d814107ae4ed488d502590a220845b145e5829e204401982fb0bca16ac40745e5902200cc0a782fb0bc937263e78273241117968a485e50116022455340eb902200cc6e480eaa00b1ad4a0f4fd38f0e40927e1c5870ff9272e3d48ee287970bec0f593dc81d72044019814f01d60f2c17d8fbb1396008c0f58c3b00da4a341fc813b209e344c13784550122146491f49cb9f76272c7a74fbb80d63ebe0f98c3a9e9f446c038813b23dd272e3d489ca938344d44e049cb8e4214dc4e543cb902200cc1c6841507953c663d48f4e87970e3417d8edb1d1a3bf471485a9008903ae4088033029e36d417d80eb1f7a3e5c3ca93590e4607ac0f98f192752446c03883cb08aa3d2c04485ab01be3e2a78cc50d139712bc2a1913513953b6e1cc915c9bcf1e749b18722829f053c5aa456598624d9c6fa91b6829f2d740a788110066379c3db87b11db615945d08c3110ba4d9c35a8ed48acb1edc3dc8b9b0f2a3ef439193590efa1dfc76a828f0282159490585ab0612216c7a5819926513b6e4088033029e379c3d88b5316c62c3c6e48aa5143e182c3db858f16ca1a2c3e188210f722d7c3ca8fbd1f2e4d643be877f10362a9c24c896902e6159443d85ef0152256c39a8d9705d624aa720d3671c3932fe54b801d0aa2431c8858cbe9bcf053c40880331c8227cc5ac87b116c637f45b28dc998624d9c6e48de7154d397680782789c832d4c0a78e2b161e2d643d88b630c9e41d456c488d809e22342514e2f85ce2cea716cc3126ce23ac6fac6b5088e2182161cc3126ce0b0c8d18de78d6a218265ecdf51bce503c1e0ccbd0612050c1e04de782824c646f34df5888a492c223801d28a9379e04786b519b6507a6e4c445088e)) (q (ReplayFast.packedGroup 6 0x30b60a084470d6a023c04890051cba16a417d86431996399c71645f9846e4c546189367054b1f4454f42418fce3c340454237846e1a1c98a824121ea307462c85f90d421ac40a0819b054a20348588815190e205c7a583d926324c84304846507b645f412981cb0f6e4a6469a89cb0e86161c25e87fd0f0e39ec4c78c2d242d0a9611b85f90d424c5412086b11e52066c0a0808f1d1a36443e493190549364698a82410bf2023c11b86a10d6205040cd8f291d1a36440968de29a6b34d45ba4de3811e02241848e5c9b23008c11484cb0e8532b66c8801a8bf3090498a8237183a4d1465686c30bf22052656cc1d195a006c7324cad8faa0b646be8f2d0dc24f224c7c8211caa21424aec28d04f1090611b8687262a43d460e824100460c1c6c8801b0d421ac40a0819b03323d2c1ec931926423b641ed8253038e072c3db8743097a25742c6898f2236272c6568b5b177230b45df498fa48232b45bb8b87174248845df898f103625a42f74cada48240944f88ce116c639f46e5883492bb1a5c4e889051c05090698a8237183a43d4858869704821f2474e84e1241604ec4ae8cad09964dda4aecf8b1d462a7a120d31521621a5c87a82372222023c3508141195a4ddc1208491196e399c4e8827921e5090698a82372222023c0a0819b0d623c7487a90b10d2e32b43508c1d0d0e1cf43a1939f0f6e08a432384fb1e5609044c7902513e233844d58b6312ba378c5ac5111983a3e2c88893770032354468d5111983a008400e91110faa371497151118d8647849a24cad8332066c6564e5d9cba0f62751c7df04e61e1468d851500913996350933f00324dda6e2c2bf05761cfa6a8c2c1058a1cfa60ec56f0ae61cf242dcb1916fa2cc43a98ae28acb2e1c5918b3b0ea62bb229bcb7725e62e1a11bd081046d1386136879b0efd0f160e5873e8787050c7328c1a846f4c5460e8d91046e024488842378aca4c5460e8d91060e43d46a8841b1f164d94218814110b616342d184e1263a12f499b85371d460f0c88d83f7078a161c17182370e761fda11bc3db24821cfc3db81d1065e477c5bb8b871742488459d8bb9177e2eac576864f0dee03dc11b8dc49d470c1c00f83d7038e322c036928d1d4514de4e5853703d61a140b6927aa66f007c1cc9458a63b0c1c39e87430f6e07140e583d707b60fe461d8b6523bf490442989f119c239f45b144e1983a35449b290f5060e4c547c5843110b6168c0a085652482364420d8ccb07ae094c13481c703961cfc3db84e105c6477c4c78b5910a627c4670931c9d533aa45ba531d96c6378c5a944e18e7e1edc92084e1131e2d6c4298b5f16c627c43c486f72639138639f87430e4a1c8c27087ed0499332e4e88ea3120b01b44824565983a0c1c87a93151aa2106c3e482751ec24ec439f877f02763e2c10c87870f2a0f5c218856507b6168c6658b649d532e7c3058b8499972d8c97c8b590d162d5260ed315216230743e9932b0e7a192426a93e8983b43d46a893151f1610c40cb844102823074920841b0d2e216c94086490c860b94184864b0112124439e94530e86332c3db8b530482263c90a8ea8931f2c8c5dc8bab0dee263a754c85316aa2d6c4f989f10b1e254c387933684831c941208816983b43d4754925318393aa698a8f8b08623aa29d8c5130fba30e29d5c56d0ad23832927c26907ad3996a0e8e648acb0c1c98a869710b6006c92685650475477e40b8815073a2f4410c81e509ce093242dc69710b542c62d485ab26ed3aa60a08cdb011216ac7544f8ba68a2a6c614873e9d534c5434b86430c92274429c85150d0a4ddc0b6830920ce3e2a4fac8270ed227d474a4d51a62a35442d18cb5025a42c47544d51a62a32e46a851118fa62a8a6a8d0f527564c546a890b1060e364400d814107a6321c40b8467222142c687a93ab262a477c9bb85a9249e399c85884cb2689354687a93ab262a3aa41838d912642006c3e48141201e0f4c1ec81cb1aa201b40b78ea29aa310646a893ad821e06d40ce4ea9a1ea4eac98a91df26ee16a4927939f09224d2c32487d502761cfc34282bb0a8e3aa2927c6410c8605049a284910091477e9d5920323be1f247608a9f14b604ec9278cc4a73f43d473393150e861cf402387d51b9a16a413c81410d2e27441ea4d35a44a2e1459c8aeb1a6a2c8273dcb7117362e0473d8bb6a6ef011c0248742a6c7007400d910aa6bf024c04885a926a619029accb1905ce2cc28efd3ab240608ec7b6c01d003601248ef8f6ca6af132ca2953218e7e088c0e59321153d4d465a98b5516b22d945878b2715b21a2c69a53458e86373439e532b8ada15a439e45378c8a3a8c29b9428a65315a42775315a1020092984c6fd0ed544ee833913b060e022a97ecb55164e2b644b1c58f12c5346e1848d1a92633c8468543c5a2360f140308930a5f3208442a88e31e093a4e4108e92a5c71b7c3fd52e1853a07e296dc58f125623d4817529996ee2e1c59d8b231a6a2bb236fc6df10294a163ca9358a4c3306c137826526be022a923c29518753e061368f810f0548e603c8642a44f4834390853b00e123de41088f680cb0b9c032520d8e4a0a74390520399b605049d593190111336e047809119b5456606c832481d70b6421a80ea97f351045b74a3b94762a045608bf8a29328cc53c8ab917f1) (ReplayFast.packedGroup 6 0x45aa224ce6918d60f0e02582d382be1122161d4610c9106263a48db715c5011e025818921b6011a0c4c1891aad011e13e804b01ce19ac8b3941902be0b0c02387d723be2a9a023cc6b0096039c8b39419058609f473485e5008d0b0e734859d18360b4a023c39f22ce19ac2ce8aa70b020b0c02391e68587014427984cf1c6d011e2c082dd24961fdc27382c3053a0a4c2ba824b0c7a4d4c9e9804685a70f0c0a182d30c911796223886485a71604994427d98d639a402587d92842039c32591672862057c531920d04f9057e31085e481cf4d54025c6b30d6a012c00c87d902be3cac07382ff01c61b748b382d322c21fd236ec4b3240244d4751813900e20b4c36e8f7e81cf1acc35a804b00321f648668c6b0096057c0738efd0c9612dc3578e69089124165e2874927c1039e35986b5009600640af84b3240204e403882d301ce3cac3ec8ea309d21fea110d38921f237bc4e7415f8096057c11082ff2702038c8b3916128710886025815f0d661ad400c87d9044219ac8b38d0b06630b4c3fa42639f1e204a110c7d90042007c2ce80e7056e03849598d0b0a321ca403785871a7607d20afc04b0d5e16740af82ff2702038c31c80c91dfa3d7a0afc6b30d6a012c00c87d902be19ac8b382d31ee2012c0af864b0d5e39a46358a631dfa09f20afc6b30d6a012c00c87d900421674073815f05b23cb428c93f482bf1acc02586b50032039c63586af0b3a012c5318e69056e4acc27d8efd02bd039e0108e69028644d4184844507a614642c3853b25422412025c6b50d6631ac19884b70952012c7538a970036503c0248749208a2aaa025c331096612a425b804b0d6a1acc3578e6918d61f6404582fd04de4c34073864b22ce0b4c0f3826324de088422440e78d661ad425984a9011609bc98682fd1e5612dc3578e6918d6480477680e71e7628d475192af21960ce427481e325420e8a198c04b0d6a1acc9b08331200a2a5c00d80491e524114279858700e250a435986b5155631ac9fb8ea6a08b1f443a2433180964d841988e559a16355a198c04b26c21ad40d886af18d6298c734859d0662192c8b382d31caa10ec20084729cab38d413e433180964d8435a81b1056e395416c843b08ea0cc42394e5580960adc3578c6b14c639a42ce869725660ebe27d8e3502bf2d6c5b08f63271246444e789cd19c226ac5f68b5f16c62cf43c486f71bd61dc45938b5515b20ebc9d6404b8d6a1acc635804b096e057c753940f0e920a945554e37a2e2363e5d3904516091126531827da66e273c111d38916c1088622482210599057e3ec90cd009612a404587d9096e31ac6c7933081cf1124110830306d9012e35a86b30d5e1a1c635859d00963a9c8028ed5003623ac53380491e5213cc2bb8587137214646db89d7130e1b4c325864701ce057c15b404b8d66167411190871aae1c944e5920d0c121e1c6859167056e269c82986470a32008c0fa82d7009610ec72a404b8d66459c2ce82b7134e191c28c802318d639a40258f6304fa4ed45b08e3716c54ed63ec8449263938de5e392ff1dd5012e16b89a7019631ac357859d088a350c9da83d5073e0b94160804b16c1088e3ec8e370cd6459c16982231ee310ec3fa80611ee211ca111c59d1c6e18dc6358b6104464f72276c2d7049e13b475d53338e922d72111d4471926088c0454e378fb21acc635859d01ce510415b815f0c8e14640118491186238dc99882d9087628a2998d3dd16c14c7616b93308dbb0a7c14e86dc949b1ad4359801b0fc6293252dc7db263a363c52d516180c245827ffcb8515d62c8459c8381266512169688fff15a5005e15b80cb137230dc7bd80170b2e12142f584c103420832a30c5690922368260dc621003e306aa2fc4470282403aa2cc2530ed951563a693a2a75b0eac60b476fa75a2d22025c04b27111db63b6876e8097275c68a89cf023a2f1c125824f03a6012c593832316262b4c07b8124987b2adc61e911284df446c1374f5d89223d72293c52d0a4e1b4aa29cbb7169e4f3c590544f976e1bdc5d454478996125a6f7cce11bdd38de5278e36a88301b425980e781ce0ada8cbc4e1232d50ee62b86410c86143409a8ec12561150637f8540a5d74bac1de539fa73e1e02a14c1f3283f1eac394541988865062128c2dd03da0942711c5771c4550765d68e1b174550661a083012352403c3ec87d7028232fa9aac59d26a950264898d5b1679500e10d9388a7ef1d24a0753e98e922e929eed2e916b94f463a48aaaa76b1acc09d816b0c8e419c8028518a4970b74128829d0fed09be183801b04de492c1e853b18e922ea29d6cb1b07c22ec29cfc28d0fed04fe09f8da08edb1ffc3b65389a322204a9aad3890c854cfe4e7933799c248f65eb8b629bdf37bc91e53218e9e2bca98ec6b30d6a2a7a97ed32b0c814bce5da8ba70f122eea971cb5b25331d3c57a52218e9e2bf2732c7d11cca217442f86b51f15306e2ce80210612050ca0f81111836174406451df888e05049d651ad8b3a3a32888c30126a940662ce9018a00b1acc35a801c9e53006400e80429d47167495985da9ba3279467082131ba23dea73dc9fd2702022a732c6b31a81395651480e69c5b37cc76f4e03a65612449a24d91a35a280205fcb41167e48bc05f4d35a5fa2d4a3efc7df0f0917e611b8df50bf1))) (q (q (ReplayFast.packedGroup 6 0x11ca2e8b530b1e273411186fd06632cf49e78b0e84df1d245a34241962e4f3c5a24223939e2c6c5a482e910561ec43d2404796c21abc0238b5482bf1d245be4047802e011c357822117861f64120815f04de0cc48b8822327110cc615b89cf19c24b1497482d3a5ae507215bcb6f04fb1d245b6426f8d6a1acc4e58fbb04de3d3a120c0170d6a1acc5a982410556457c5e34241802e1a1c3578bc316a6163c15189cf139a275c653805b130e3f04852907127322d64120864f10f61b4c36a85270a9a15ec0bb8be88483011c5b142238602086c8144047888a011c87342218d5e1f6439f8227002e1acc35a9345097a2f0c3438b53044608564e6805b1f822d520afc7d9088a050c68d8d130572446c2c387f700c214ec89a415d99c6467a0a5cb6d020b1d3c57b404797fe18e46154017802e1a7c9c34017808e1f2c10a866b22ce3b040ae821522ce011c3e5866b1d8240849db8017274e1674082814b01124ac417f80e30192065c4324105842a459c02387cb0cd63b0481093b70c96005c6358e690b3a08840a5808916c2057c31081050c01057e432841b08962f1c5318b632712273c0af8ce115b24c045aa80f7104a2c920a5c047029608543e591670cd63b0455385810a264e7a110c7cb232d08560a5801718d6011c9d387cb0b3a2f9c321943b153e1b2c5558221191a08548cc83ad28a908862ce804717ce31ac0a580170f9650ec7348e1d0036190c0958a9f08b2315c475821510c6106c21989a521ca21343c39092842b16740238be70296005c3e5943b154d052e02393a7029619ac16941b3920a204a0afce85139e27346708bed06a22ce45858cdf1649052e0a580172842057a0a5c14b002e011c0d99421096e4f720d9c08f01263e2c8fb414b808e0f04047859d27fa005e63580470f961a1c35786b30d6a052c0d98ea7200a006476a801b236e24a44b78a67002e19ac8b38ec102bb0b7c3fa401783661f2c6bc90c7153e2aac9d3801711d626e41bd8813139a2fb402d8c371ef620242ca8597098217ac60b820d083610749d490e4802f35e48638a9f15560dd440989cd13ae2fb402d8d1502ba0dd454f8017155506ce9d387cb0b3a0b6421d83310ff619ac51482b709d2176a0a5c6b50d66052c553415d896e4fda0a5c047036616740a580470d7e05742548845011505762ce86bf07821abc2ef93811cf64acc1208f5c8297011c0a5815d0367459c31b8f828297052c25484b718d61ad435980471d4e006400d89b5281d057602387cb274e31ac1988e331cd20574208814b095212dc35a86af14c606cc1cf827d14b6022c95b878704423aec16b821509d6093a110c2211b1d0cc6760833100e1057e6358b6082bb052c25b86b50d6631ac02387cb1cd2270c1e08cbd153e4f420a5c6b50d6631ac02387cb02ba052c3359167149a404431b8ec1276e3e0c3c08ea7152e3ca4518828d049a50020a5c6b50d662a9c63580470f961674719814b058e0af43fd87f50f2a0e7c2eb84ed09c62b0c0af414b82963e5c99842d39d824b2213ec1391289057e9ee8d8e82bb1ad4359804707822a9a073c0211bdd012e0938a90808f39a42ce804b008e039ca10815f096e12a425984492332179432086490cd6459c16f8d691bde057493e847282bf012c0739421008e16749b0815f22ce199c16f8d691c0e100417d843328be2894239415f8096039c6b3804702be4d84a10859d0c82190c646827d1a7649cc3e882d3233242ca169c5870a764f8c3fe84f305c2014213ed42108660fbc0a08d612382218c239935300a21f5c3f7946681cf011c2ce8e350096039c13e8c6b1cd212dc32582d284fb039c8b3866b008e09f4685943884fb011c2ce8e3518d639a4073864b0785051614a87f681cf31ac2ce804b0c82039c4b384b70289039e2ce80470096190c3208c6b1cd24d842eb8fe30c12039c3ec87d704fa489c1d740e78096039c939886481cf011c9b0859d00961904913804b0b3a31ac0738145a5fa4cc2073c59d0c8605046358865088a2a7ca0793d10d95011e0258e690b3a011c25b84b301ce508422485e50c821924335916705be35a40a2928110c1179695e89670b0235a43f982df0f691126259859d22fa10cc75b86410c92459c16f928681cf011c25984a9096e012c635859d01ce17943e892bd0fb21f5c3208649229a192c33581451c6e37bc9409451089247b410b836c8bcb039c02384b3096e31ac734804b0b3a1794325866b089250c443292811835179602380e71cd212dc635804b0b3a19043218967025647a453185e52582106c5b18b610dba2f144e78b5d281228d236ec6dd04c6273ca048b0e8bcb012c2ce80470c82259c07392672581039e023804b0b3a039c95e87d90fae192413ec141154d039e02384b718d6012c8d485e502be298c432841b088a2a8c5b09389139a2fb4999885a808f012c2ce827d008e039c69d87d726aa19ac3338e07a1b2381a69dc59d27f24ffc33591670cce0b7c6b48e0681cf039c8b3920d1a7537be09f8e069a77039c333866b0c96011c13e804b1cd231ac2ce84491a7621943e887d71c0e37bc3108dc29bdf298c5b08bc5139e33845eb92c49a77011c073864b0892199c335827d18d639a4025859d0896306e70391e914c64cfc5b082630dba2f165ae8189146b1d2458c46dd843e) (ReplayFast.packedGroup 6 0xe46b380b3019e005c0198bc3044220ac1698b6716f62e145958b8116fe2d0488a8b1302ba24041e1c74d15f105765bf8b7d02ba24a2169c0b3105600cc7b180cf002e2f0c11088e10b1e2414169844d17362cd45d68b4b222a2c744808b0306f2204c1e189ce889b163c22688130d5e1bf43a686b3165e2bc4592890114be2c2a359c6af0dfa163c359890126e22bf4177864f1cf2454c3c38c048d670dec1ba8ad28d5f2e645998b49222a0de458d8901160111362c789cf139a275c6538ce113561f8c02d898719f621ec32791e30dba43ec4198d990f161e340ab8bf700be25344a1844d0dfa25d435987811d5e444c5ee916f04b61eec3b9444d8c9e163c5998b490ede1b44480844c85a73d8c71282d31252273c4a486af166a0bbc5a5492990261d2493b42d39c4a3d8c5998b4928e20b4a357cce10d5e25248a89448920b3d8c5db8bb116722d3c37e82ef22120de41ba8749160e2c844808ba891c300e47b18221002e2dd45b79235167e1d245b688e10f4a24061708395193a105411848e1802e2ca41778b1126f20f8440985cd139e1d343c38ce1023a252457b884d106e31142c6864b03a6190495e872890cb0dec572482b819e10cc01c88608f4b1d3457b46d185de204c88489cf139a1c0c3828ce117da016c6cc88331886088c1f1878b075d153644987032105111e37b841186ea1e921d7c893111e21bc36880f912f1098e09783bc819f2d845aa8447019e098c20883af0a9a2d743a4874d16b6207e2258af48a9b163c5ae8b5916be2cf458786fd14bd01a6034873888970be41c5915c84c7104401980cf075e005c5e18447241e08843e8803910ca112c54f8f631a8a1cfc11292531c6a4c046718262888f00cc5b140cf875e0d0400b8033044200e48d4844306021f443eb8cbf185a050422383d919960fe40e381cb1876033c1c59170875f005c019881f075e2d7c5aa8bc316a6163c9ee8b5d16c63d8c37e8b59164e2cf4327854d05de1e1c70491531d8e4cbc24c81f10e510ebe1d78b54888f050422383d2875f2c9c00b8bc30066207c20883a716ba2d645b18b5f0dfa193c8c88823154a287c1558e09139e0b9c6538ce11b3220cc87783ae903f2d543e8803910ca106c593890115b100ce6bb8033044200e44308c2728791e062bd87808f630a3c13c40338166005c3d890f500651ec6059881f175a1ec49f4481f8166207c5bf87b102bd207e05990f508222d7440f86fd28ba3a14884882b0f6209ba40fd45d178d1ace26086b28fc72e6437e86ae8f4b0b9c884478193ae261c4e6805b0d1a42940bb86d88dbb010401e8fb314d91b4674f886701f215fa359c6891f811abe5bd8b45165e163c8b445e58196281a2a6cb63164e0bbc73c8b5489db185c275cb990e922e5a22ccb3f0c2e2d12226c3791601112631984ee888b1e5460243c38b1e206c5a28b9b11c22cba1e0c82505de1c3a1d7c78b22dd0b4e1698bb0854b30ec0f7807084471a348864221807208563ec885c816700e4743404790561bdc7184039802e1acc35a804700720a9498a40398d6a1acc023801b200a006476a86af236e005c8d186871d4e02cc10a8e1d26ba00e48638cbf21ca2a9c956843911d64c8c79840399556005c8d1860b0036006454b8aa70e92503c01c88130e9a0dd49d188eb05c2327201cc60b125200e44e789cd13ae329c4c3887b1c221b4c2bb822300b63f443688221137d088e3e590bc8443182c2c789cf13ae329c4ba898710f60bc42938fbe842b011c35986b501662aac75386b30d6a2a9c6ba93f68167011c35986b50549011e02380b323d506ce01e8e168167005c98a86b50d663e2a023c0470fc602cc6bc804707821abc00b8215006602cc0d98b7f1a66057a0d9c221008e0f043578017042a00cc0598bc108762f0c3f182a30d0e163c1d782d91a663cb43fa87fb048215dc1b781b3139a275c02d89871f82429483886d30c9e088a1cfc64f0b1e273c4e689d71a4a329c02d89871da638447e090a520e21b4c36a854d073d0ebe02383c10d5e005c10a803301662e643a48d33172d09f62c789cf139a252402d87011f8211348524221802e011c1e080b3042a2dbc35780331a6609f210ad0d30167005c3578bc3008e0f041518687044200cc1e1841116b22d5459e8b6316ba163c0598749075e2c3c7298a5e81672cf45b1882516b2193c5328b55139e27344eb8d25042a329c02d89871da613040598e10875f1d24409874d06de0eba1e1c3c3008d105e24c89fc8823005c5a943c38fc6207a023d417008d0906237847522fa466414f8167082d088e2c78bb1173e2ce426086d30db2389c07d865118c502ce852839f0da9011e00b87d9008e4c548f582c7057a20543a284e31af9011e3578b5504421abc00b804700662f0c343822304822d4c05982ab06de2d743a4874d075f2d6c57a82d703e2500c12540b39ec6273c4e689d71a4a085402d898716ba42949cc8b5f0982329c67d80410b1e0a8c37e894916b202cc32786d51da638441cfc1770226318a059c0b305462d3c17a8d9701ea2baa120c01704460884357804700661f645a9858f04820aaca058bc68483273c4e68ce116ba09045cd8b4b163a1bb45db42419ec61bf4a2982410c9e4c02111c2210d5e005c023803317861f64a2e940b178e204c5af80170442)) (q (ReplayFast.packedGroup 6 0x40b276dc5950e062522763c01d0036006442a8d210d0e46dc4c485a322152636663898c9d6f330c5b14d2d8c4a34b2759cb770c9e2efa756c2f922b917f62fe819926893a9e60e93450332180a483c817071a241a751c05109f13a264048381064139ee5e684d7043e11446a2906b26ee0c0c76c8f6f0aa139d620290b69cd33d4c7c6945d23a139962b884f69ca745fc2ed4e4380c205bc2a1848d268601c2720c395277d270676b89c09c6f005c5968b57171e1f2c6bc4e2f9562005c5664e098d162cec00b8b2c8c5b18b48444399873231646facb65002e2d5a6e2cd351403005c66c439998b2205c1c68399105a212c6fa8e2f102e0e641c6882d109637d4410836f210231646e2859d16b2280471b8b3c940328041958c5910662f5c3c38e9d0f923824248877c9c6f212c6c7882113be338464b8d21285e212c6c7882116aa2c9c3118cd49c0f41fc3be4d91969e17e45c94a0199f2381a05cca0101723642719d33d167138c62fc81749c5f38bc5ab4e079c26381a717c59d0d2d381e7038e2f102a005c4088e889c5f192c7038e2f18b242045ab859d0bb6175c71880e3091638247849275261938c62ce86be9c5f3164840864b1c0e460c5b18b5916ca188c4108ad9164e2bd45aa8b5706ee03dc345859d0d2e3d4ca358b3c9c2f008c245c48b21d5381e84089070c96005c8c18174920f31a44834df59b8a316419589071b02168c2fc8df51c12381c4f2923c9c0f381c59e4e09a3ea3a72703ce3915b22c9c57a837719f607f46244df598b2390c7034907920e17e46e2cc5916ad241e840832b18b237146fa945d102e0dbc5ac8adf1b1e2d0c7dc8b2716ca2d5435a82ef1d3a12f44834df598b237d4703cc5921022d626facd8f16aa2d948e8868b1a6634826f7cb7b0b1e2daa6e2d47716a52a1e54385f29b2f40fc00b84929b1f4d2459e4d759eee2ce21aacf8525160d5269acf4d177d33665c58b930f122e3a2e9ca8716f10cae40a86311aea1cf43e8832b082a0e3401181eb0e4631a440a87a70f2a1edc3d48c1b18761e1c17e928d0e4a316466c85d316ca34d40748d8f0d0e19147c34d8f9a66409269ad27b16a6313c4f88ce11d1e2d8a2e9c5d3072e0cf493d8c4f07b634d26bac32b03d61c9426f88149a6b27c46708f0516c534ce4f982131a69124e5378b68865f12ac2658bcb21d50cae1978cf91c26205c875848b09260caa67dd3491f090cbe9bb82ff1db633e440a90eb0c5e18c426f8f9526ee0bfc76d8cf921d6205c40a860919f63eec62c89cb00e2137c26784e31f2e1c941978d3b003208a40988c931cea49042c685ab23de3e240ba8d329a7737146be4d3396a62e545b18ded1ea5346e39e87d3268933ee9bb85a71ce90f3e1fc83ce99b331645ac4c419a761a1c62080ed1a364c0c3258ead019633ec66c8d329a37346c4f24d3b9042188c2cd8d3b0196176c32588e29a7747447a989f311f22d8c699ce85161e0c841f08b3c9a3738e467d4c4f989e2cf267dce2f164d33d64138b8e99970c1c9274cbfa57e01c265ed3151729322e0fe89da98af07cc0384c2d88f6130a615c7051291309e2488c1ba65614625f4c1990d792f9e43c893b0b1e40742f78e17001a13125e3c04717712f166a28bcd086e30a25e0c9cf13e2215c5de925f10252b0e26584ab09e52a7e03883b31dc51b0e406849682bf057c5bf46bd8d7a005c3614a838a8e19fa537c58f16f1299e8cc942500e1296e11f87428afb133c2be84f282eb05d45c94a4da33247cc03845678ace15cc378439796ca0e5c7be91a509624d845ca4a3585c60ae415e83d09453281c39082bf09d21fca503d3fb0e4127ee1cd8b649387462c84349bf8bf22e524dac1cf15061dfc29d878491c73d4c4719302934b4c545a14945969a029458f488190260dec5754179a07e088c5c3417782f205dc1a847e39da2200411146d196aa18345a940339dde204a00bc0170066399498a46b5964e2d6c56c82ef0da11a7e623834e81471e6c53787f4806700cc34f88810145114e14c829f08e50b4e0f987228147114c9b387e300661a7c05185a31e7e0b4c0ae40a38fc600cc051890128662d7a051c7e3006626944a28e650fc61ad4051496f83de30ea35ac01700661ad44168f6312de26d4a1990e5152e006c55590c705de3ca437e91090e9a0dbc66393a2936b2cf45ae8b2705de1bf48c891088d6b00cc34f8d670d6a2a9a4d2d1b728662d524b7d1a328662d4a4a2d36700661a7c3f18df521b62a9a494c78b0f1a224a482c44310c1240600e8019003626fa470caf507062b62051c7e300661a7c47085a31e7e2174169815d185215b48a780a30c92110c54548e18fc6238400b8e651202241435a8e40920b2e145ba890516c524063f188e11bea3902470c8e10fc600cc7328cf526fa4b2a470c0330d3e21843318193247e30bc9bf482b93f60d3a3f1c0330d3e085235ac6b51d6500e62718744806700e401980171d0e4c523c0d1ed23ca132c882476fa51a322a368cb5516be305c37b90c488a7114c5b041e583ca092a359c7ab0fed00ce0198039184d1abe24c85ca889b4fcc56d861715c1088610c8c92806700e44408039044200cc2d1815d10c20b4e2d1819703260b0c051415d80324d8a067c12f03760ef2059c1cb045100ce01c88810066114c0674033819e) (ReplayFast.packedGroup 6 0x419c0e7830986120222716c56f03321d02154d1e5055238b41c78b649c5b087c716514f87020dcc5de8cc116754536011801f289a1c8a89ac7cd0f9e1d0283dd07b196d14de29b8b22a263169c407510d831a062c1b647b381221eca885c2fb07ad431617790c51f0944165d58bbd21eb1d245d950e58efe15b43c147778fba1dda86fc77f0f0a14ec28b45a78b4e169404450cd871e33f2340c43f0d0127ee4fd8816a18f0f5c1e8819308a942f635c8740a16f17e485accc316ad03860708088a1670fd41e8509385ce437a734ce6916c9420e39287230a8a445a0d8d291036133162d48cc4a0e309d49e9506b8f861084429415d887a10ec0ae505388ba46e2822c5a10b3e022481fc4b7231140a62659027895213ba80ec4d70bfe1a8c30185fd0bfd401689f91ae9c0b186430480d1210d19d607286750bb503462d0859f011207ac06846198c124a24802901d0b4a169c044861903d62f4469f872300a21fac27b46198c124a24802901d0b4e16940448e050e860864028444d889a186280ed00525121824753cea70bfd40464069026a00b13449444fb3a3c213643a083ef086204f46894f9590662efa7c1c43107a13dfe21887409acb10141ca8d65080a0e547bf8c9f0a8e29340b483ac9eff022c8d98c9e9acb0bfc6b2833701be0a740388547193d3dde2d585a901113d8e5478f629ee313443034f6f9f1a2142752c19b1d493d8e93b8812811b2bb459d8b8716ee0dec07b909e8117023465f85450a8e3d8c1ca808b1edb08640f182e104953d8e07185a10bbd3d368e591bc81173d34044c08901153d360468ef2918f231c0d34cbf872a3df48cc8cbe811b0bf417f937709520bfc17e9377101a3d3467482e105fe0bf49bb880d072a4664a238f631c05022e046808b0e813d8e23b818d04813d7e8938f5d939e33847a7c83317253d3629d94469ddf2ef43e48c0d1dde3d343c387971d822efc7ae8b511df23d147a789cf19c22afc41a8b6516460f6c17083ad072a11bc0d484571f153d167a28b3a9ebb3d347778c0d16761f245de8b651eba3d147a74f5d8f920b843fd85770f3245f43cb879b1d821e1c5d08c0d139e27344eb8ce117da261c5ca813b1eba1de490483d51a7e106c2b24f5d972a30e47ae864b1d6616743234f5d977e2e5441991310c8e19248b38687210a1b4a7a7cbbd102634fc2af4f4d8f9221345b24f4586f62bb229ac7c900da1e643fb85351e1d3cfe09a86469ddf3bbc1708b649e7727245764f298f3216243f94eef8f923bc2776d17d086211ca770caaf215d303610f90ae8a6f365c5c38537181a51ea76ac7d50fa61d02763c58b0ddd3a2e4bb937317b938763e98df119ce15ac98f9193186934ce4258f891f1a34cc7a94cc9802e2e42663c8190e8131b66478aca98532d041778b2a95571d3457a4aa7838a08a23b1c1d70016019c18f81570ec52a5e4358f9108f6171a510cd451cf6087c5e68c29032e0da426b91ec943b459c9fa4a15807a00fc4ed8a5c9407214415a885493a7184436a49c98c2a204a4e3c79d107e1c842a18a0293730194593498d96aa2bd44c5c30d16b62d4c0ed92da9313499c42f857310c124062a285d68f67024c22a476f85f60fec1eb91ef00d601bc149867f1a5d02ee1fd884301761dbc00b8669046d02ee1fd88411086151c3d982fb003e23ac7a28071200602ec8b148eb80d605b450a476f87f6210442185470f660bec51082931d9601c43b7816d038e28523d9c2fb07f621044218c6d07661ecc0b1928d03d647ba3a0c15d1dda2aaa365c78d07ce3c121bcc65706e31e2c6de424d8a4e170a0aec01b27460dc43a686ca8093334c00240438c5642d200dcaa70033006400e801b00920e54021404986e21b2c27a801d00360064475804906f20dd44e689c9192e262a024c01d0032006c4c4804906e21b2c27a8813139a325c77791cf003a006c00c815d138e21420aeceef239e093476a86870d1646dc2d1815c80933bbc8e7801b003a00640248a970f6e1d0448087b913191d061b886cb09ea204c00e80190036273c08e8049152e0b843a08aab1372274c3a48f99281d271e4108d77138d262e1268ed51dde473c00e801b00324bc4216841b131620a4763498d8e8a2aaa021c043152e331a316cc630da90936126862c849f0b84778424d8036007400c824d143a271a126c84b06e21b2c27a801b003a00640248043152e20844c689cd192e3324126874513121edc428868705c2162c2de93870ffa151425d424d80860b842c5824f049a3a2c1ca81f899933ad41b886cb09ea26344e7811d003a006c00c905513a60b844dcc01d003600640218a97049e09341b78395071e074c47590c713720b9c71e462d9dde473a1b8caa71dde2a5c00e801b0032010c664837118b223aa1b8c37118d608dc75a43719e76431c9d1837105ce0c348e7801b003a00644c5841f1e523b848db89b90ea6240c08e89891aee3874a0a8321019618b494d4f299dda3ca279dcc87154d3ca698a8eb49dc3188c7704f098c6242d2770c59b1dc13bbe00b8eb48b7f16fc19144f58c12006c00e80190092010c7768aab1a3e1b2c3a484f49ddb00647b644f5a81e13d427b84b70b16274c30b8ed4931b204c553837986de007400d801900862a5c4c6801d003600647f9837911d64ab44e44ee39932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101e5af882716c90e7601c838d9eb62e4a1aec3d720ce09e21adccf517290b1e163822e86170b2c3a042ff988e2c3a13dc2f905fe478487542479f0a2d0a081c6e5080d039e33b8cb0818f01bc035867f2795011e9558b768073091c07387971a9e00e48739183108610240238817102a0dbc63586292102040c4259251274a031c5878af516aa2cf4174898a842b024404787e88207011c01c9183102e039c6a78843081220541ce862918d60dbc87387af0f2e091c08180171166103c17184df1c4a0d7457d874b1719040e9288b2317562ee45a886f704f5031e24786f71abe2d2a023c0470b1a039c6a78039108610248738cc10f2e460c0b087ad018e2d5a064c0c90111031e32386430ad63a0428c40bb9daa33fc3a0404781ce353c01c88430812439c66080bb0f2e205440b836f048e031c31392511b1e011a063c0e71a9e00e44218409198202ec40a918307b618a4317935081772054304881706de00e48c190e71982039c6a7884302ce10241ed8797018e31ac05d40c7818e00c442e40c78d561b7c75d40bb909631a46cb8017081e26247428247042a031c3e88e2510162554441895716a602ec20d8ad910c226e43438b131c4e2c2a05dc40f008f1ad459e403981ce1ebc3cb82471b0a3b2c01c87ed008e31a442f885d018e205c22f82bd0d7a0b8c85b8cc11311011e01c80e70f5e3b2c5ff82470f2e36146348047216e0b84660830a808f091c07387970f5e36145ff8c691d9600e46a7816300c2011c08180bb0c960d6c1c68b951c4a124c67a848b16324144577448b89162e5c5b6852915c5122e9248955132e41d4568874b15c90e3657c8b7d0e962dfa1adc2e51d0a28d41e9845f102d040e0818047848e039c3cb87af1b0a2ffc6348ecb00721fb46a7864b102e241c68f804705c60af415c8bf128e9011e1b78f8909260e4422f883d1d0a103c1c6835b008e2eac5d0848b16ed0d6e1c88b0b16622cbc81e8b3506b62ca2023ce85008e389c4b48971194e2524484848f20ea4aac415448fa0ae2c62023cad715c62b9c20f86f7008e431421ec4bd19410e365898b6716f62b7482085288073039c3d78bff216a00e2185cd3316c9031e42f819b10b900e605d8817048e039c3cb87af1b0a00e40638c691ad20c2c10ac7410d7a0852185c7af1d961e5c712836f1a9e05a40b18bff00c2073c1ce8d4306150d7658c827b168d0c2e2078b43162a09ee174898c839f10f423941cd82c62fc41e981cf04f1031e07380390176040c3cb82471c4a205440b87af1d96353c0b48bff1b0a018432587ad0c52124c7c490a700a20e740638cf508e64f24776841b0e8216043fd87b70ae23ac427982e5091e35fa081c0e7048e1ebc5ff8c87171638845ae4039902a18a40e6880905ca039c3cb87af17fe01846a78163102e0c2c1c6840f190e02ec12381fb102a05a46c284df1f121aec29b80390a36132c27187fb1afa3b5439d827b0206067201cc60908360d7401c87b710b227cc1098b5509d217ba29bcb5105d22c8a0e6c0e70f2e1ebc0308d4f02c6205c185838d017620540b48ecb17fe091c6c28629039a137e45987d11d0e35a43a0819b10bd0736249840f03f63e2435d93a5039a146c26584e309be1fec6be8ed50e7609ec0ce878102070744022c1030089146e39e8ed5033a0d7c3a141cd8c12106c1ae80390f6e0734274c4bd0e85122e6f48b22839b07345a88bc7170d07360e68eb0807300e43fd438d86020f4c220835d1daa1cfa185c0bb102e0dbc40a80e71a9e05a43d78ecb17fe091c3cb8d8500c2192c1ce84730c520c2a1adc6f70a510c2e304830b0ff6138c39e430b8926106c3db87d11daa3e242188e85081e14dc42c8eb113e638ac71c942b10b61bdca1a41cd8ffe318482040bb902a182440b836f01ce1ebc7658bff048e1e5c6c280610c96353c3d68c59071a02ec709830b109631a44c48d97039a146c40682fd05fe02241ad848b288d0d6e2078e2506b5103e8c78b8e86b70b9440589551212265c4ab8b551bb647f45438499097a1b0a185c90724a238943148f8909260734172895313e639a20e6c5ad11d5031e71292511d0a254c4aa89f3132e255c9289215285602fc06392e70a6e107c93240e7907e21040b78817102a103c1b78071201a32c48bd82970ffa1fd45ea86e30f6e18a431784e31fb6009474e87d50e86039c0e6880f21622f44705839c839b0d6c0e6830a81cf07f400b9251003e3bf42d580e70452363c34389fb10b227cc71c8355164d103e40b816f00de51bc33d853f08ca3f7c85b8e13081d091e3d384e9102e20fc420816f052e119403885430a7e1ca41238fde89d31e9c3fe8815107e2104a37816f00e213a4a4242bb85920aec3fa4a07940e28a4391519f90c210f43a040eb811e03aa354c8b30d513ec6581878915fd391625887269acf39145774407945a101c7d846a99ace50cc35451978ce621228aec2fd22b92a0e4218a8310811aa63548740a3271abc279518b96262c543458017164539ce07b83771ce6389a8c4c4d723e945ae2578070a2d34c545c94fdb907e3f6c4204a5b8e461c8440a84df140e1d0c52d8295229a07d2514ca29052a0b8a8b1c2fd05fe022206fc0df01111aae35486aaa2c33c7435e515f8ae61af28aec2fb05fe09dc24680888d571aac3a0513ba276) (q (ReplayFast.packedGroup 6 0x1bac0c58cad25b2422254dc6ef0ffa0b7c94a8cd886bf18a441690971cd2346c028873d0e861edc3e8835f105a39840768f4f15363c2402185bd25e63bf420984991056192c97a8cd8953720b469a8f5d1f0a184c6ff881319b24bcc68882368c531344705862902124142314c82d0f0e2a6c84b84d11c16169c0288e611cd231d430386031dfa1a1c30486250c523d74979864f1bf6273c4eb9317194e261c66986d31cfa15dc06c91929537134470585a71d4a3b543a286af1535425e3c38edf071e4c5a76fc21f08a20c1476f919d032e1d0476a82bd212e206427287f6a34732fc941816d0d09463e35886ad0e81460e00b87e90ae21ab430351418fea2f543f450c5905a3364862830d0d8e005c00250e797461e245d650c599864c5a500c82d140142de97d8e3b9c76324285ad0bf22e108de00b9315120e17e411b8005134942c64098d251eba275c4c389cd192e421284cc68b1716005c69a5085974a1e2c3c68823157228cc4168ed300be223c4a890850af60d2c6e25085957229e45d2882d0db2068466c80171a6a17646fe506f8f0e40f40d5858b0ffa1bcc16f913ea07b3b54837903ca0f717e466c506b9f6220b47348f4f0b1e183c5d2878b0f1a208c55c8a3314f20f841748cd91b4600d400b88f511f2196469a8bf71a0a25dc84c501da03a1e1c82bd04117c1414676a8cdd020d410635186a7207940762d1901ca07b3b543a082d90fe940764168cd898570bc46154fed8c062f465e885a69fb73b543fb4fc585c21fda7aecf5d172d3ede7c58ba50f2228ea7c5c78d0f1245227c2c5e30d1648647aec789173521a634a88689e9f2e043c48b7c9dfb2dc43c48b6c9d9710d421b87409d030be49c24e71a62a3362734ce71262e39c47d88e6107064bcc7348c871ae939f67e28b189ce339a46ba8b0715d60e0c979837d19f22c82734ce69160e0ddc5754e699f620ddc730cae70f122b8a71fd19908e211bc0d68e2185be01c2525c6ab10c51abe2c087f281831f4452540218c320dbc5ca80c100422e445c9881313ae345440e8987139e33846538175071a20dc5c48787061a478c5b48b8f165a336456f878b083e45bc06b81918d5e1c82010c02102ea0e347ae40c186de18640ba838d01823d3c5c8836f0c320e345ca8813139a325c5f688550d0e3e245968e2103223362710c58d101239847b8419196d20dbc40989cf194e1e1c0ba8c0a81832794692802190262e4200fc0210322007a010c0c1032200820e7c1ab039d37a63d58d569acb37cc1b24c4186ea0b9c0c24713a15e028c557445385be114c3fe45c18e26170252dc6151dd5269640a89a518d618a49178c4115ae18c45a28b3f167a31645868db912ca220c6438cc31aca2c924d2cc6b0c5248bc6208ad70c622d1459f89a5167a31645868db91c56279401c8de9169e296c3c393ba9c27065c0864e098d7e0222620cc4118d62cfa652c1c503e931062d78c410d8e00e497b4c41a1022d124d2cc6b1349188e3118039194a330c17f8c409acb39c4849440f9aca103a6f4cb4f006e005c53947e380b6325c3f14de3843e0c141b6401985c2162c12787fd0f2e1e9c3d78d4f1b0a50140d68573203611cc16580189bb7196406b8da89ba30aac4e78ce10cae20ac2978dbc834b05ec0d24d7d8d2205ec36a4d698d2245026b2c01724a1350e17680d3064506060c0818724d934ce31090869a3f011409880c891e32084478427d8c1a09f22aecd030ab9238e77c88e2849320b41244cffa45a39f2053c68b014d0cbe011832e9383005c4e04cfb81c6203a67ac811001132ee1a08cfa98cf20a48354c61827a378a623cf7724e916962d2901c879f0bec1e74681802e42122d0c3010d010c168f280e2828f167c18240e38606051a044c0e3011104de09b8088826304c4044413d827a0222083c1070111050e0a18088818b031404443058b4202220a3c305011102a60548088804300840a3410f8042043a00fc01f028d042e00f810a821b007c086467f872a19fa166c27305992ffe084815497e32b6457a8377164d21164228ef301112f1e5df8b4f16722e145838e7315d5092697b824916a52a1e7598ba094f73bf469b8088946b2f1473d4a298c9e36e250ecb991a722b924dcca7b1b6202224c6d29520f504e609c80889317105406f8338806f00dc77c8b4e800f001c57749898c4a18024b5c59d0a2a12c450e49258b1e183449282aa91d74c648e68c3891670c24407485ba2022baa41ec58f0c1a3412415c60d0b1e319c1554309860e0c223e2c7410fba2a8a3c0c62519750a6640486170b8905a62a3847108de05a414c80708dcb10146b28840873f18444e6839f192e280a36fc82912d51ad60a9815b13a51a7e03d807d0f8918b6345895b194e38ac64b8d0513063b4c7688a030c59046e08d831e8cff100c236462783363e2a2d6cb991fda2e822d5ced50e890bfe17f8b268a372cbc27bce09165513a63098dd0827f167409f864924c6479a1c9c58109ed08de661931509d2168c11b8fb723e21ac476a4237802e08dc70984e90726363c742803903fa312c5b1940713ca38e4593869f161d0e4e1c98e3e89d300e47098017046e42045ad8b63280e277c5af86f716a6137e5aa858f0661122e00b8b64827f16ac0108091027d09ee17e827a873b0e7400b80392481) (ReplayFast.packedGroup 6 0x1fda446c4d10e8648dc875473b8e9a2bba36bc5f913491ad60d587408c63515c5698377161515ee56f80d916d114964f289f31e6e22421dace650fd1068e264902683431a9c6e140d7a62e010e41680d725e631ac41680d725e6010c73840d7876a3d7439d80431c4a20b45008d35243e1ad43a48ba514f22ae4a2180d7139e27544e689d71356267c64b89871baa3c0c83b86911cc22a3c0d082b1055a34a42928772834318c47db8e9f0caa43f206bc73b0e920ed47b1804322e21ad47a7873b071e2a6c40981891cfa035c7658e812362154206bce7d1cc21cec3a48ba5008645c4170874d0d6a3d3c500921f105a34d41da8f5d0c621e1c04880930a9616043fb85730ada491477e9217144a06840d180d70af638ac45d82990b8a172c66c90230b1a22348c180ed024115ee39d882d13ca27cc67f907707b6106c6b041a1876a1cec3a492171dfa2e943c68ab914f2280490f882d1a6a3d7464286311252223c153857b023e068474f86d713ca27cc61846d79c560a642e59023094515ee3188c850e761d245d2878d15722fdc4a6857b111e0ed490b8a010086510c53c921f105a34d47ae86d70db61a444c189811d3e338464b8c3199fe319c8b74a25991a28943228cd895371cec3a483b5151d0d1e1a389488d6b0ed44168a011a6a3e147ae86110e76010c642863122e21d241708ba51572510c3c68f03097627cc4fb836f1a4a261c7b18a9b07b620c435a89ed13a62fdc0cf894d08da15ec2a58eca953720b402183b522e21cec3a48a011a6a3e145d28f0313e634947b189f119c20b842f1921f0f0e20dc67f864b19b2167454d87f7042a457c61887e90ada1902618d23915752a6e39d8749174a0ed47ae8a01105a34d47c28f03008645c4a2184bb13ee261c1b786110f0e15dc36c819f05c221348a082cb08e91ade35b90bc8e77010c87343b580861e1c2c590b4846f0b9c1da806480872804618882d1a6a1cec9798a9b1cc23d7441680431aea1cec9798c6918d63d3c77e823702ea3e1486b4c31905a1cec84092f295370e6473e4a539862293e355885c8e774c5c54d8f5d1bfe2a6c7ae882d0e761f4469a921f0f6e294c0218d75193605cc318882d139e27346708c9719b22f8c4288e97149e1a3c20d842514723edc79e8e7c9937326c4094a9b8f0e2a6c67cc2e11823162c3fe4a9b905a010c6ba8a530e761f4469a921f153639a44098609203a41bc7a7860d1df92a6e0d587b70f0e20b44e68c9717c62144527868715361fbe0d587ef0b123bb239dc7870e7651fc7ae473b905a37143638a53008620b44258cd90e76192c3278efd0b3a30445278cf91e9e1ac46df4c11811e10c40a08a390c8639f48c78c111e9d1cee4168cd91042212c6ff86c714a6010c7168813139e27346708c97106e1cec1ed8431028228e41e98e7d0612304466e8f4e9c5b20b40218c9b1ae9294e4168a5319b137fe30e8e608e7720b40218d75149e0bbc20f8f5d0e56204c4e789cd19c22fb4868873a94a7010c3c3903d002e294c5278cf91e9e368676a8d3e9aff1fdc2c0874099f320b469a8f5d1aea3e143088c6d19370dec7304a538f0e3b54529842f0d5e1d02529c0170f0e40f476a8043193639f46088f4f19ba294c18483d322fa161c3f94c11905a35d41ba921f1a6a3d743188f850c2212ec6088813139e27344eb8d2519c2325c5f6805b0fc6261c7698a03142a3e9c7db88910ab62e947bd87910d9d326e3c3903d1daa010c17d83ef17ca0f4409d8a531936024c22885811f8a44b264dc7410d7a0b6413292610fee14fc0384a539daa33740a18cb5195928e60a08be48e77103c68b88550c621a447db8053188628e439d4a4f969628e63c48b468e772a048b946a382e640f2318c78f0f162e92314c56f0ad219021afc6a30d4e1d020c9c21f0e89010e65c835f212e064c265873d268a1f440218cf90c5200144d2830108820d9c1c893168c53014478440438086398225dc6111dcd010e41684cb0e7a1f4469a92f30c523d3c3db835f212e39a44e48051139e27346538c971bfa3a5c7ae841b0b7a010c24c8efd20ba4c5c6698e7c832712ec0c98ed5149e1d020c9d09700a23984314882d1f62064c73e86310e764bcc51c80431dfa1d3c8358b46947318a441690971cd23ec47ae8d39139e047451c878914a62d2a51ccf5d1e9e1854416909921611cee78489a5218a3d72318ce0b0a7b1104630419383260e2498b4193905a382c071835f06ce066c0c98cd91eee368225dc6291e9e20b484b8e691f62398425d8f5d0c2614f497989c9139a275c6928c97130e336400b8d351f0a1d3c842453d8c523d744168cf91cfa43144d2853d19b21674096814322c2368229ed0c5134a20b483d44bba12e014473080e30f0e20b42c58c9b0e764bcc51c863118ca1d0427c818f0a7a12ea39dc58b0f0e1cea64dc58b212e014473080e3105a1e1c6bf92f30e771fcc1af86291e9e20b484b8e690f6e1f4439d8d35243e0db420d8c9b139135fe2c5863118ca35fa1afc6291e9e20b484b8e690f0e0d7c25e84cf0996398402880791bfe4bcc67c8e7d20a228e4318858b18ca38b46bfc4f91afe1ba2828c82d1eba2fa486289a519b217e42ce8da09bff03b44168615139222744e6805b19b217d400b86871a6a3e142c5882d0b1e3bf466c862b0cbe))) (q (q (ReplayFast.packedGroup 6 0x1dfa65ecce107c22afc3c3811d16da1c8c0e98d471b65302e08e83e105d22da456f8dc31b462cb46608afa980301ec097495f92be2aa46008c6b158930066708c010f0e2afa600cab100ae014c03a807700aa01cc600914912be2aa408e8ce1104a0f8455f883701ae192c76b8c0b0b3a0dd453d8a9c995f1d2463d4c0b8e2e3112600c11d19c22afc3c386cd12df0e04548495f823a1c9c562895f01b22a424afc3e105d20c84548837d152a22de6618aa48e4f0f84174910115211a0638890a08c6b12dc31585e10c9637fc393448b802e29c223fc47f2075064625481510bb905de45b89da81073bcc04440438086020c00b8e2c810705dc245895f002e2ef40218c010c962e84041896f002e2efc5bb86171bf6273c6708191197a4c140f883db25d906466708ca7002e2ddc5df83010c6a20dc1ed81908c6b2004605448b92be005c5de8bbf0086300432581771742020c24589cf194e32bc4008ef9243e0c049428fbd239e11040a0920326321a1c31a86372222463c3408be916ee2e1c90e8da9124a126406584bd092e0322657c0171802257c5df8bbd02ee2e84041848b139e3384021864b106e0f6c6bb8b77195e0c040c8c191250a3ef48e784411df932be5d08bbd0c2e49ac17c8b6507120ce40658cae9aef05dc0418d56891737ec6ab8b768107257c00b8ba1177a2efc600864b1a163cfc33589e501062dda021c0170086257c5df43078c3a2bb20bbc0171e962d92021c82d002e35dc5d98c010c9605dc5de804316463eec94a916717422ddc6fd89cf19c23cfc67b8f088087005c6bb817700862ef20bbc017072e25bc98a404389160c3400b8f4b00862ddc4b78f2324d5010e00b848b1e962e8459d882d1802192c2d791151cce2d4402192851f7a1d0421892030d0e463c0464043905a005c5d08dfb139e338479f911516a2185c2d78811061a2ee492080431b3220cc1838caf0e420c740bb4f4fa7921d02784c74d161135de00b8d7716c925be8b3866b12dd35de00b8d7712be3d3c00b8bbd1e122e84600864b177e3eec8b38b771bf6273c6538ce11e7e1c8c3908cf703d6126490e84d121d53cfe00b8f3e9e134a543328fae9aef3d2c00b8f4f177a2c8c6bb8aed1802192c78493f316ee03646574f4f99860e5a657cba1177e2ef46fd8da9139e20046538ce1195e172a784c0171676459c3358c3b03de3c227a5d29505be1eac6084f09802e35dc5df8397177a30043258ba124d63c8c5bb8e671bf6273c6708f090e463cfe3c38795248220ca784c017072e2ef45d08b771bf6273c08e926b16460b9c0e981f5063e0c1c1ed8f0900853c8e8b3866b241a1eac1f88c3b096207a414781431a6b0c241eb4043802e49045dc8bbf177a2ddc5d091151bf62d444e7804319c20f6c6cc4c01802e30045918c47229e2bb2623c39716120dfc5de4c0186de005c60088171779300600b8c0103e22c241c18aec98030dbc00b8c01066e0be47a24c01802e0184394854323322d924afc017206d05de0bb813b22d6050a0bbcf77002e2e845918bb9177e1e2c3c69241148e38bc3e3864b22ce150c5bb86850c2e05bc0a4804305ca0c041848b3b24be12346fd8649139e27344eb8687023a2fb44c386d5212605dc7d547c79eee311c79586468323005c92085f900862efc5de8b770c2e3acc5dc83a7148e38bc6538ce1106620dc3c38d350f1645bc00b8b7702ae0642021c017177e17e45de8b770c2e1f1c4e78e7100851f1e69c8aec8087005c5df85f9177a3acc5bb8ca719c220dc10480430a9b0e045764209862e0a62021c0170bf22ef45bb8bbf1bf627345f68bb91d663384419878d148e38bc3c5888f12be24f4472861716ca010c3c38ca720c226ac3638a8d0a9a20146cb85911fd606dc1049067085e04ec0a183d104ca0d0c0384209836e300400b8bb9074e463c3a0854b1e46106c2168b3b069e0824804820b0f8e375a791c3d307a2050c13c8e6726bd30060a08c008a9b329c2e189490a5e1532784cfbd250a1d042188efd9e96480a773cdbf18ea06640854e7d85f248c2738cca719c20d8440094729cd30c148ea4e65996e1af43204e07843e092a6e2cf7702de05ac79f85150191344632f81410d42367a65ece0716a10a6e14d816b00e118a61c78abb06ce463c76586290c0d29263e7877f04ce482a4dfd1270bf200da3cec4b509f11b5e762860b09321b4c7fd8fc08a2f41243ce87510e42292425a84ab012628c428b45379eee203a1cbc5370dae2c8c4df862f096e34441cb91071a1613e4394858718ad26fe29b86d716460cac65e46d780722efc8408ba116122d9440a8c8718d218243178b3b28ae2bb45c38b77150e0b9c06c90d720723e241f086d68a6f31a45848bab1b8a2c8c0ed908117422bb41be803918d62efc5bb8d9712fa26fc29b4dc5a14e2e541cc8dc49cc30be49ab91629c5b321c5b24e0799be2c8a6ffc787107137d60d58eec8a2f1dfc3c1856d0a2d3726703873c81eb0f44220843f0e8103c607a80f117bd371600b8039177d370e1f080649aeb1f243bf4cd981be032264dc70910223dd43a48eef1765307e60f90670c86191c2b58740983f050460f4c8587ce407c7e34c31901a175a5fdc68b1be92a6e06e800b1ed128965fd85f8940316749d48dc90a1a1e6433386471dae050a4a6cd511e46) (ReplayFast.packedGroup 6 0x2dc670882507c2006c41b811d061a448c7c78d5f001221d2054c0b719c220941f0801b106e047411980a9077605fe1c08ad88153338455f882507c220dc298800f051200b44af891305d221dc34088c50151033e007891326ea06ec03d40b793f6006c5b040a9929201ec00581bb04c60eda03dc00f19c22afc144882507c220dc298895f005a225c476889311aa21dc462891305d207846f592e5016e04bc03d817f1c59006e0e0801b0152338441283e1105a20dc0ba85af1abe08cc55f8531001e0a24016895f122604741748adf17120e0479985b51a7221dc4498181139a231446a8deb019d02a66708abf0f0e003c0e987230151033e64b81e11e6a033a054c01b19c220941f081c1106e2afc0078ca701ae1d6405492170e3618a43278c2515c118a608e83e115b60e042da8180815333840e08abf01ae1d6400d8d5f046620941f088370a62003c144802d12be244c08e82e90b5e02a49688321077621dc44b8681115a23b44a48a9b015e0602054c59d0b5e33840e08abf0f0e20941f088370c96035c76b87590036357c1708531001e0a2401681d312be0ba41c780e30496085c054818114a22b845718f3d03ae1c44449886f1292165456e81070c5106066708abf104a0f8441b8531001e0a24016895f1226047417483811e6621dc44b865b20fa23144768d3903ae4b944e6812f192e3cd200dcce113f620b40e08abf104a0f8441b85310c96003c1448787005a074c366895f12260ba45748b91173a1bb479e8b73112e23b44388b050d020b844a48181166e0e3c12582170ebe2e9c97981d71bd63b5c97280a900350606007802d19c22afc41283e1106e14c4144895f10ee23144fd8913061a0e9c56380b7025e02c40c08cbc91570e3c7034871861a08cc00241c193f622ac57481c113f60f844128ce1001e074c0ed8ba7023a0ba46d18b7306fa0c840658634838327ec4558ae910e220b418683a7160a070459b8373117d07061c781c0917f33841f0882505d227ec455811d15d20c8406c8b73117e20e432580cb172216748a148bf960a1e1c67c48ab90e21b1c08e8ce1104a0f8441683a7106e00244558875877621d2455c30d06de4b440e08d6690eb2094174895f001e00b467083e1106e2afc298868112920a24363811d18160c82004c00f19c22afc144882507c220dc298802d12be0474174941306fe0c841dd907d18160022438c583001e074c670882507c22afc41b87870c962f543f982df0f9a15cc06b9405077b1ca425a8070850b00ac32b85b91bfe224a0e0c2e11d962f7c67c41598b062f543fd8c0900c200c2007c11d05d20f84192802b12be244c6708825157e20dc2988159001e1c240e0828510ee41f446289490ec233fa004cce1157e27ec489882505d22524004876126e90a1608e82e907c20c946708825106e056455f8db30d9a27ec489828513260ef40bf80ad10e2456409788c3121a22ac5de841f10e922ae08e82e907c233844128837157e21c48ac864f0f1a09fc0078db306de0c341bf8d6725a22b845738adf15b23ef48c6820f131a1d02438c11d05d20f8419288251226338455f8285077a02b44c9817f106e05646d9887107023f5a438c9fb10e22dca43ac009070921c66708abf0f0e355c00744c1808a1d020e0c00f023a0ba41f0832519c2209441b8159157e36cc4fd895f12260e9c2c685b9015e070413f878d050a264c1de817f025e230c45580dd07020dcc5da8b7317222cdc4b58a7a838302bc2dc858d02b2192c29880cb005621dc45680dd070234245b9400f823a0ba41f0832519c2209441b8159157e14c43c3802b1b661b344fd895f1226035c3ac81c10b7202bc43880dd07020dcc1be8a85177a2e9c59b8b61160a366c6068897175e23b400d83b925724b947e5800f037e1f0444788050cb623446ea84c113e6267439c401b90ee23145b9858d0c9604ac32d812f17221b1c0b98ed70c8641e495b86bd0036041c55d487199c220941f08837157e14c4366895f12260ba445388ad117e21dc6cd828513262eac131c3bd084604ba0e0c11d05d20f841928ce1104a20dc0ac8abf0a6200ac6d989fb12be25240e08381019a2a145d390e92771070641282e91292338455f80d70eb204741f08325106e0564298802b1b661b344fd895f12260c341318ba714f22eac83e837f253e0a144c98d67181a0ef45d180ad0e021bfc4388875118a23b40e0426399c220941f0883702b22afc298802b12be244c1748d9b1b1621dc44b88c5115a23b454d92e519c220941b083e1106e2afc48982e90b72034c4a4812f02fe30020e0c421084607041314c01a6ea356c60081c09c5b428c9ba4dff9fea2522605c5b90cb52f7e23792050481217e5428a3f17bd10ee42f843b149d1b36605801713f604746708abf0f0e2e2c5c886cd002e35de1c08ade98171c246708abf01ae1f2c3c3891310be106c9ba82530efd27ee63587128d030a248e186808e27302c00b8713072f27ec1cb4d47983a189a67fc3b7077a05fc8094631861a18c48468af08e2731ac3894cbd86e651ac5654713823a33841f082e9061a420465e87130dda2e5c55f87870e46074c61083248e27302c98a8ce10e1242041f0882d074e2afc67f87870e2532f68408c0b262a33841f0882d074e2afc3c38cbd0e1233fc389c7c90e26)) (q (ReplayFast.packedGroup 6 0x31a45488aad0c1e102a042cc591549007e02a807700ae01d40298073010a2b14148809d010a2b1400f823303aa07247f881f50e3e12ac14a80e321d613743fe41d5813a2a6400f88750e4a2b2425584b706122aa43938aa0810b021404e8a9900722b248408ab51522007c1728c6918d62ab41c88aa90b1e074c4be41458952175a04ec01f04663982042c01f0a9a2a6417c8a9d06ee2a4200fc05500ee015c03a805300e602148a481d5003e0e7402a805700e601d403b8053010a28ec8408039156a2b247c58c69078d021604281f90e86071429b8ab0810b134455681f9003e08cc04e8ac5073a420401c832b156a2b246358aa9010a1cfc7f781c50e3e13740a281f4810b193c305858f0f6e1f440428acc813b02742688aad1c5e100c304862b156a2a443458fa7070633bc4e44403a10e1674558409d803e132c26781f9139614641198aa9013a2b243d38721093213742018a9906fe189c03882950ff9189e2688aad099e12f403581f5195a249441586870c964dec55844039b6a2ac204ec4d1155a163c30681f91396132c25e81d3013a02643138a9903e607ac03880df08060aac4ea89cd0fc2016c11e85f303fa03b4438440386de0ce42018aa490e3132c39f8ed5026203247bb8ab08c4f1344556858f0c1a12f40fc81d3013a02641bf88c313aa27343f08c9700b608f42f981fd01da1cfc64987b7159a3a5c20d834d06da2a720fcc871158a1d3c55c805500ee015c03a805300e6007c51d8871158a07e454c88bf1592208c61d87230e4a1e1c25b8aa91186273c670895f154220d44198aa507b6192c3278ab1156a04ec2c5940507a61a7431348c3a3362a4245fc871158a21d602a807700ae01d402980731fb20a42438c87100722b22438cc690723007c1ce805500ee015c03a805300e628ec1c89081156a0f1e55683c7081731ac55443c78c16193c72491e2872301dc03a807300ae014c3c387231f1507e60fc8ac500720e6456441f980aa015c039807500ee014c1488391019607e404c809b21060dbc40989d71a2a04a4548439187222b2419e840b081a1d3c54f8ab887232a441c181f9003e015403b805700ea014c0398a3b10460cf41ed8eeb0f0e1c8c06b42918e9e45220fcc8110e9e381455c401f803e07e4562401f954a007c1198099013620443a78ab90f2a39844e590f10e421c8c169919900e22ab425581eb01be2a4470283390706304c1c489d7153a34540fdc0f7024d07e60fc8ac90732007e0fd801f12222ae200fc29110ea2a6411990af1aa2072c1148aa503f22b2485781fd10e2237c4af8aa1060210b48eb874f158a28941c88cfd1eaa007a148c87503f601dc03a807300ae014c02a891122920a446a883c685230a448578aaf0e9e2b145128ab090eb1f2454c81f9159201dc03a807300ae014c02a86e7229222fc43a88c3218621c2461c8df12be2a845fe83f3154922fe02a805700e601d403b80530dce45240fc8ac91d3a42bc61a849103fa0c244388aa1001e237a43ac05500ae01cc03a807700a61b9c8a487c9153207e456490af03fa21c446f895f15420f5c3bf8ec102762ac2438c1db013a026411e854d86fa2a420fdc23313c615340fd829d1ae91b9e3ca8d748a9b08cc4f18f970e3e35d228bd07f1d3907e60fc89c71571126e82485171bce126a0fcc03903ab1d3c562408d8c2a2a4203dc08d0a9a0e5c5de807b1d7e075203dc07b0a9a0e5c5de8c9b0e462eaa03dc6e7011a0e5c5de807b03de075203dc08d00f62d44591800f139e07e45768397177a466c1c08db713922ddc30489c28dcf02342a68397177a3bbc67b927e811b15341cb8bbd10ea1f243bf808d13c61c8c7ba408d90ea15343e4877d0a1a1dfc4f088251dae01ec1cb8bbd233221c403582df2042099c7bb874124f250ec34386a1031e463c373846d07120232438c8750a9a1f243bf88251dae01ec1cb8bbd24162abc43880df1eea071c39148718f92482c3be850d23323b5c8b18871256e3ddc09c83390c8603241c4915b0e8d21d658483971b0e2ef2438c071233204d40d48170904b0e5c5de871180860752376c2f922411b9e5a883971dde1f24002877f149240849db9199146202248ff46a3a2c632fa2a7c54f0da91a060d586e70c6b44d43fc46299742185c5bb407b80f615363ca83bb97560a161cb8c9b177901ee1cb807b1779098e7848bb283ff09b41eb407b83aa010c7de92851dae01ec8e783090a1a10c49c941d599362eaa0e0c3951ac5033e8b38e64815301c489f8d2680f744744e0400f823a1b34004807b188e003c0ff8aec801f04741f082e90d9a002403d8c470642032c4fd8bbd1612504c5d5830d000a003c0e98ce1104a02a406788390cae18d45bb40cf8f1624445dc40a98d9a002408e89fb177a01ec584941317560f8400781d319c220940548dcb107102a6007802d023a1b344fd8009177a01ec5848fdd12be21dc462889711da223ca098bab01520c3400286c707c20ba4623832103aa2a3448988250cb63fac069894903b20a1437f8bb925ca2ecc3ca86a3025d02a6366800916c901ee0548233001e00b44af891319c220941f082e9157e20dc144853110ee1a044628949019e01ec00581bb25d5060667c8061016f18ac85540a98d9a00244fd8bbd023a338441283e1106e15341dd40098152) (ReplayFast.packedGroup 6 0x26e3098a50813318246684077802a016c85280f9192e20f442a8a030692412a03ac2f9043e46f41c58df280e729cc5c94057a3162c5a02ac27504da04f4099850b00e1014e047809101ea431a025c039172100a65f1851b10a1007e66f83e113ca23e48ac401b8cae3e7a00cc015005240540274015803e2a5400a88b71589005600d8ab50032007c54a805500ae01cc03a807700a600548a48749157a08641c880990136045c55685a709a205dc5548617102613fc4eb86871a2a012c303417780aa015c039807500ee014c00a91490e922af400d8ab5022e2ab46df8687114213fa00dc05500ae01cc03a807700a600548a48749157a0e4400f8a950b16006c5648aa505c2027c1278cf9159a1edc76a878703560f1c54884091025006e00f8a9508162a9200acaa5003e2a5400d8015013e2b3200ac01b02ee2aa400f8a9505c2354c1488ac9104200543d58d0b090344fc0d680b6878f273c4e68ce1192e3c146d78e9680631edc3f580310de61a1c3048c8f10a1005600f8a9505c200640fe8015153a0e444268bd50ffa1edc6e687ef15420bbc20f8c5c85231e9c658919682ef0e440bb88130c362a420bbc01f152a00640fe8015153a0e4404c809b139a275c5f68d15154a38bc43e8aa11bba2a6454880d90c3604a200dcaa5003e2a5455a82911592045c556801b1a1605dc55482bb8c4212dc8228a7e82ef0e4430b864f02ee37ea00dcab5003e2a5417082911592120408b8aad00322f5442682bb0ffa37341e3801b229a169a00dcd6f1ada2a448cc917d0c3a2a6400d8aa089031ea47e14291803e2a540e7c7a7217e3aac6588840824f160c60486e8811b215442b88030e6d006600c8abd011a2ad408b8c491559045e3088536811b007c54a8019157a023476a81ce811b015403b805700ea014c039801f152a006455e90af1476045c56688270b160e4404c809b05221edc55281ab1522102440989cd13ae325c68a8851011a049c3438aad01da34b2204c6090c2a1bc43538aac8523007c54a81cf849e2a9208bc58b0fa23aec527409f8b163aec355824f19f20b843eb87410356073c03086ee80330064552409da08a41ca00cc11715420e4400f8a950132026c04f8a91013a2b241fa8ce900322aa455a93f31026275c68a898702521b6c06c864b193e2a6204ec01f152a2a441c8809d1392204c30488a10c361d2455a8aa9157233e48bf87ab227e41ca04ec01f152a2a4408b8aa10722204404c809b139e27344eb8ce1192e34544c382911532102407681270c12228455a824f19f2162c04e87b70f0e2b344108dbd09022142204ca910136027c2048ab511421b6436d808d0d0e193c5568ab112f62aa2204c82d1522007c54a8811049e1edc30f861b0c2a02745548aad159a45fc41084088c3f2a4400a83910132026c0468129155a03643128d1d22ae2aa48938acd22fe1026428868713110a4600f8a95022e2a8403b807500e6015c02980551bba0a4208bc4091592187c00f8a9508122b241708015153a0e44408881311421d2455a8ab919f232743c38a99152202944af809d022e240c4778acc8c3f007c54a82e100ee01d4039805700a601544e7800f1532327414844098c3e32c4204801f152a0b846a78fc28c3f21043a487a7157115360f883371a1e458a205ccf900321eb465841fb826e01c2046c015153a0e4404c809b03f500565528015155a02342058ab50a6f14dc27fc39109fd102e039807500aa01dc0298057003e2a543138e6918f60e3c3938ac905c2354c67c87e10481023600a808d1559005600a8ab51142007c54a838f08162a641c8809901361534564801b10262a844eb8cfd1a2a012e076804a8a9b005455a8391102615344eb401b8722257c659401580e601d402a807700a6015c313801f152a0e3c5108c7b08162a641c8872715921f8430f86a5060200545508acd003632ca352c01f152a36c42d3836706ca041c084821b1fc21d0426986250bfd187e039807500aa01dc02980570c4e007c54a838f144231ec3938ac90fc21a9430f47e18c4e102c54c801f152a106c21684391d962a84566801b13e241dc1708bd50f2a2b02393c627003e2a543d38cf88c4f01dc03a807300ae014c02a91490c4e007c54a8749060a2af2352c0e3101a102c3048a910c362aa42548a7f0321187e00f8a9506ce0d946d88a910212086c7f0861b0c3e2aa2313c05500ae01cc03a807700a6452400f8a950e92475455e454d9522261c68a840b15320e4404c809b013e187409486d901b21a1c55493e51561102e00f8a950816112c55c440b80ee01d4039805700a60154657801f152a087c8de8d3d032e114420545378d1638ba27ac4cd1a9617fc0f185a68817007c54a874123623b2c552439187222a92201c82710a90f1e8c78ab087230e444b78a988723007c54a8a9106f62a741c88abd073b087c2288f4c8723007c54a836f15220dec54e807700ea01cc02b805300aa3ab4148c749229107e63e98f4c83eb373c071408581c612a4618401f80e601d402a807700a6015c00f8c7b010a1d3456241d5860245d20bbc9d7130e478a04ecac50c2a186c5568aa90b16333c352924518a250840c584f4810b2a940428a99013a01cc03a805500ee014c02b801f18f6026404d8c69190e2a44a2b8aad153a03dc1038176813b)))) (q (q (q (ReplayFast.packedGroup 6 0x5040478e5d05f648349b484198046023c2ce916704f232dc2ef90f30a1245ec0b5917d083107a60a0819b26d21754906814103364da40cb859d250212c43ca830903d203222eac1410336367c9b485d524192926086836c94773ddc0a18646946b1b7442a48638872218a512c48b125528864198c43142b1e343c586e49403332490d49fb930e1b5a4f5c8670dc9217e43b86e480ef45f4237403b807601da00ac01510bd278600a907c938f00547d540f18076005407840ab8076005405545258076005429242cf80760054167462d807618b24e1c03b152d1d8e00a87629383005401d8e8a83b3005401d81d8937b00ec00a8be6931b00ec00a8bf284fb005413e43af807600541d74929802a24a20bec01502f906ce00a81b292fb00ec6f2497b80763efa4bbc01500764e721acc01506b125c600a90dc92df00ec7074873802a00ec439496b802a00ec6fb495f802a00ec8b945d9807600542ec490d8076005462d4909802a3d9a478c01522dd237e00a916c91bb00546d248d1807600546d348c3807600544de48bf802a27aa45bc03b1f2122ae01d8fea8abb005401d855c914300ec00a8eb8913f005401d9030912f00ec00a8976912b00ec00a8d949127005401d8fca8cb7005432d46cf8076005436748918076318a447c03b11e1004601d801090d700ec435486f807621ba433c03b10cd221601d801517b921e601d8015113d21de00a803b1d3d21d601d801510f121c601d80151129020601d801501011fbe00a88768fc3005444b405f802a017a39bc01511251c9e00a8bf68dcb005444746dd80763e8a100c01504011a9600a803b1121083600a820c8c4f44d4787461f96b22fec5aa4613910a3c42305c3ef1f05092612488328ad70da470983648a9b0fec84a8a8289174b745a64481a59a2eca205cbbd169a2ebc5d38b370dea2372204c7850ad6437a137c26f169100860108391a1a61ada010ce871b4200841c8839f9cc2203a1c8c4d10042181c0c58ea518e10e2e88f92d880430e2c4088dbf0b4e168c40684d121e21d0c50881c50042101464f928d1b550e2e3128be11a5a169c085818b19a10a4675e8408830339ac57e4041802a18346808040822f15cc3f940b197da23bc5a1409b876e0efc0a680b0808343bc8b7403f90420e7a01ec749166500ee0208a85007a00ec52e837b14a100ee01d803f007a0dbc0208a8514ca045c53e8a51070629540458ede807f00f40208a850816296201ec03b022e29f401e8a6d1b7e1a1c1c88a7909a20104542803f151212044e68c9714e2005c8c78a8d104221443db8819052100f601e8a750902273402d809a807b00ec1c58181007a2952240c48114aa122c53a8181807618ac532811714fa0b842c5824f1daa06ac0c0901b0de1122e0208a8510261874528448180822a1401d874f14f2355c1c88de91a1612047e68a7489032994240803a881350843a0439da2c6262a1c8c03b22fe34cc53642918e9e295201fca6519d200ea01ec041150a1d3c53c403b94ca29a40208a8514a2186c01d8a55022e29f401e919b102629641bd839d14b900f608b8a7d0076295401e803f14ea29e45288a6900822a144e789cd19c22fb402d854d09a243c4540915115120a4452e837b142a1b9452c429185c222ac1c78edf1c161b94970403d80762954534811714fa0a444e68bed00b600f451a854c852329a40208a8514a2186c01d8a552336204c52c836f06f6102201fca6900822a14528861b0076295408b8a7d007e466c4098a5906f629740fc824e807f00ec52a8a69022e29f44e6805b0a9a05dc12786a71da900f601e848b151a00fc52e835714c200ec52a83911bba0a42204cead14b90e4601d8a5509162a340208a85007e00f41ab837514c2377452c403b94ca0104542874f14f210241198a6914a2186c409811714fa272c0208a850c3600ec01e89cd13ae016c68a854d024a0e442688d3f019629643a187d51cc24664937833907122a9a2a6c041150a29b430686dc8a6f3b548d5440980822a141c18a5087230104542803b007a186c84d417789a22f445f04041a102010204dc09b02ed0e2e82a8a708083122c532804118b22962020cc6914da29d4546868b14ca01046358a690c163f044b88909102e321c1b78a1482ef00f402085f50d160e4208bc177022e29b43958e59071505de54283910812294408b8a6d02ee29643a4853714f2182430e861b14ea29a48bf82bb096e40140f7941e8a6f0e0401f803b007a01043a48db714f227544eb899f1a2a34a40928a8101b21e546ab8a6882ef299427f81768a17153427ec1f109f913fe0f883950a9a13f678c919888170e0452844098e9a29521c8c48b15190e2e98a8a70822f045c5384291942a2962009c1f100261ca208bc117150a0a4453a8611002e2a34020803d0d1617d44ab89d70e9229e401f896d133e34a454087950e9a295467b8a591a722942148c117150a005c54685e3007e01041488a690c1a1b743a6874912da295453c899f1a522a043ca8cf914c90a4608b8a8520aa05de3a48a78822f1cac08b8c652629045e3959315002e2a3401f804114ea1a2c08b896d12e2084c4cf890913e634a45408039151220845288d210c26106c27e8017151a00fc01e80411e4e0d5c52c8a011349045e00b8a8d14ea1a2c01e80410bea) (ReplayFast.packedGroup 6 0x1d0c3f58ee894fb3b545514a778d0e40647c445cf9aa209e21cfc0d1073e12dc3928ff10392203c068ca770b9e411425b920d0e4a0344652873f0f6e11444f1859b0b3a051c40681d31aae1e1c3d387c91566342c6358c93195a0e3455685e10c1218ac7ea800514fa04cc1eb83d907b645f420d8b631e162f0253ecb4d16a22c345a78b4b16822b5c5a28a1b14f92ab640687870c9644fc03081631faa00141eb8b511ca22d3a53bd045096e483439280d1194a1cfc22889e30b3616740a3880d1aae1e1c55687a70f922acc6358c93195a1fac3f6838d221a3a8c1b7862b000a0e947658eed14ee2d3a2e7cd57208a12dc906872501a2329439f85cf096e1fac7514a77972229ac4098eeb139e0f6c67083d114ed2ab66b284b7241a1c9410f8225194a051c71a436386c637ca554c4d10b4e042408384ab1c06125a553c813139e329c0f587250e4612643c385c71dd6032c1ed82fc954b1f243fb4a75828e29d2351c2e10f9214d478686a293f70b8423783ad109a063476a4985a2c62112478c03916720b046358b288af315840658578911f2ccc27f81e8910320844c289e513e63b4c3698833106e223c29588f08edf2eec4408b388a9b3c748a5836c801b0fec17d8a830a9a4a340b181c70edd0006006800105fd1f2e5158b690cae1c9a32ec82d224e3d6c3e589fa837b196432b811d194e171c19183210b8206f41f3865d0e6d20be30d80d90702047465385c5105e195c2e3831512921704251482f900620bc1904aa19d8244d43f945a58c4a16924a6c6e70f9225322d2c4d11c1616942d381070c05292e16c87ed14952a7625b862b0b16027427c81ef00a1027625b862b0b1644fc04e8ea294fb209c69c8381139e275c77584bb19c23d0c4c383e70f7e1ef4163896e945b275c4c389cd192e35f24dfc3890b12160c7658e3e9263186c8674907a71e28b2471c6211fc92176170893110991c4e5808f03160517e66ea87bd175915760f7875e86e3166c69942c78ca60dc2160d081058108be0ed9092845b08b411782c705923d1a160c85d05810bfe53e84a285830b042d7804b262a17e4483947913490b062d782c1009617e44d29315072e20b44df864f120e001466188e326024bfc7ab89e513be3a4c47c8c7d05fe157458743cd89320f32160cc690582012c2d78def004a2dec00b85f9120e269458b871312d22d6490a8ae11c4e417a160c5af058106d61f2889282cb05940da48e9807208aa307c86f11d108ae5b1885d18d622944838b21137e2dd41158ba915d631a406c8b852526183c840922519862c1c951837d153a0ba46c84a9f8bf2012a54ec32311ea016c49585ef2256513a0bec60f1ce605f2252c9f3094a27da534c13d07a5229663582c0902b1764372434b869621dc9cd432b9c7623ba160d315009508ae634908104560cac59082c125262dd47d28b39170a21745cf92251d523adc5758bc71c62435a160c62f14d108ae40a862f22d102ce16080b2838b0714115448d891a1c8217ec2fd114921863d49426804b31ac30f886110963e2401285f9073246fc4d247df9166145453887df2695239e47388849537034c06d89ea90c30e5c42ec01700950576430885d0fae057254ccfb91f1a2d4254bc23127d61f3c3bf4a958e922e621c9c4cf07252a463a48b8a951b192c4154a8995f6012c7c98b9094a7012c7d649fb94a6449a408c7f90b0616246fa87408c630c04779859b19f51296715821313f5029e25e80a680972d5c2528cc3102231ac6348adf16f231646438b15165a18c402582e716d242045c48b9302ea00d486b83e10d0e436c4d244a59022012c62c84a5162a42045c48c6b18d22da40ba8adf16f23e2486b46c38d860c22542c2fb22052a06049808f0d7910360b6840d067129fe1bb8c148bfb34fc6df8c750fa617f253ec05f126515ae181856a94f7038c0838e2894f324f43724a758112176a538c7dd0f091f1e25c87c694db01ac92386b294d3314c8434a6598ae48ca530ccb51daa31fc3a04a5d8332030a528d0451a1128e61808a390e811f1e3d487288cb7078c0e0441995ca18545bf42c3a236419a146c15b0cb507a63a48f62827f167434b8a5d14a2008c0a0859d027e19a465b8d9f0f8e142420c917b0f5e211a09fcc6b14ba04fc0f48141011e1674146918f1b3e0b0c3258e8d011e463c00b9241195218245b09389139e338452a8b6294bb29442ce8cdb0a2a32dc8b3826d253a0a7c879428d94a2008c0a0808f051a0c0451cc4411cb90a3600b8d1103d204fc528859d0c3e2d8c5b0925524820a345b29241204a3f3c3db8f0c851b27cc4f88d2519c2204c52a86090c96051209fca51004607a468881410b3a005c2188a3914ba29946cf93690586192c334866707e24d041468a61031604fc303846f0c12067c1b7862f248229a452a89e513d234944c38813173a280436a4a69977648945c28b9f102633bc4e94a61886205045328d9f0cce4d04530936894cb29742188a3914a2008c0a0859d14ca1f1c2ef841900d60542532c18f086205048b38667268229861468eec94bb10c452881410b3a145465b913d22ce2966136934094ab035c4194a518b3a22ca527cbbb1bd62e9a0f4c59d03d222ca2eac14107a6403c28693191b8a01c20f4c1e90f2a2fd476b826d22cd07a6258802303d2)) (q (ReplayFast.packedGroup 6 0x1d02185c47f1362040c04c87eb0fda1e1c0258b911066279469288130c1202c437985670de2018480d830b08e502c604c810300962e440d681ab1a163b545444099820602c458a804b172233e457d837f0d8a192c3a68aa7171a2da476a81ab0dc2144404c857b1b5114460258b910a222e4c0818cf915f61d345c687d1172a11fc2c587b70d0e41044288c990fad1b862c6905709251b162c58adf0a222e4c23f8cf915f6040c3db80b1162a012c5c8874d154e2e345b487d11daa186c5ca81ab0dde3a0c6db451180962e4467c8afb0e9e245c5c5450785c2354a0fdc2e721a1040e2838103171e1e54a3f4103a8fe040c288850710ba2bec0fd8b9308fe26c40258b9101622c5451587871a1605240d6847314962e543a68aa7171a2da469f8a6f16f218343e58dd11dd6273c4e683e719c226ac64b805b107a1b943938dbd10d21764442885110a619de15682468a0f141c5c545118b1607ec5c989b100962e440588b150fe61e1c03085071716342c0d683f30de62d0c30485cc8a0f294c1278afa83f707ec5c587a71d9107ee08181fb0a0e144476486e10fe211ca288c5070206012c5c889071092353c0d6847305c23e72283ccb10b121eb43f941fb83f632c433b85890f5a1bbc23487f883f707ec7648d4f0fe23c820fdc907109250146a7405584e609b402a87410a0e14440fd443b84e609b40258b9102e631043a08b2d0a0e14440fd936e857b080c45542478ed61db438185230aaa29e4280410380962e440588b151aee040c7784205885e3dfa081c58b08b60af420d80b1162a0b8457d81030d0e1aac5ca8205085a2d0c54c8a531716091c5c9800f24ad091e48387a71091081608182bd0d56066c1af86c516f21a1c170841b08ae2e5487b912710aa32643e5410385c22bec231845f00962e440588b150de21bbc30481030c962e4c1028b951fe6273c67090bb1b79081620d886308662cb45a18eaf001e240c1238c1503fa1cfc5c641f996f22cb4025843b172102c60258b9103f22bec058820488772b7c2e98f2f186d091e20d8433048d02c6058843b172907e6058809f172902c60588b2d137e0e240258b9103f22bec3a6874f171a2e2c4e58d3b14fa133e21b8e3e83f3012c5c882e11de207e45c684ff152102c64d8804b172202c44f98d25102618242678b69154e2bec56f89c922fe19d467c8d0b01162a22553c04b17221d343a78b8d0d07033c5c540b1956611fc0258b9101621edc428885317c61a1c20d8b4307de262c57d874d0d062e343f690651da9262e170839508dd1a0e1f78ab3105a012c5c88afb0e9a1d3c5c68b8b0b163b543e48d5700a206ac4e587231f762b0c377868303d6034609b80d0879f1e3c39340b186822acc23f89b100962e4477882e105b22bec3a6874f171a2e2c2c58e61019e381469f80510fe6272c5b488130ba6124c5618d0b0f2a46644e680b1154e262c09b8f4108be0f3a55ac1ad1d811f9607491d6887710ec86994330fca1d02559ca4517252ac65298afa955f13fc57d4aad80962e444d888131a4a20b45158b8902ea2202544ca91171929ce1c482f91efa2a244e58a6492030e2417c8ecb08da06c40c58e808ce30be465f8671137e42e4374890108ba36c4256c147095a29d2480c2f9197e0b8423783371d96078c9968147120126c60258b9113622bec1c18ade9363012c5c889b111462cb24d8c82f13622e2c5ab81f109fa4bb24d8c82f06de012c5c88749171a231c596836385f246f41b18d3c918f012c5c888a386f62b7a444c9510a9d217e6469334905f012c5c88d7716291f2e02587cb17211f5e5bc87fd16ae012c5c882e10f972bec6098ade8cbb2e24317c04b11462e422e7cd3915bd15362a686c7088624122a6cd7916ad110e22183010fae457c5f481950a99156618f8deb05ce2e3c596804b17221d3c3a48afb181a2e3223fc65d14e50bfe4e7882d224e33841b085af062a0c7417f86570f96222456f8a2b105a449c0258b91139e33841b08737054e2d5c18e831513ae345465385590b8e11fc4174559801e2d0c44a8afb009e26c486642ff939e20b48938b9519c20d8408e8ca7145636f42e285cb147a164429782fe869b273c08e8ca70b5e0d34418857b27ce0c8a1a6c9cf023a16bc2bd832682472e344e7811d19c22e5417384cf02460a261f3831f05123c12091cb570ab2082c515804b17222e544169127139a325c5f68c4105ce273c670836113ae34542d787330e5e3a5c495834d11be22ac2bd8adf0246375446345599456012c5c88b95105a449c3a68afb139a325c5f682e721a231044e78ce106c227544cf8ca713b6173c4608dd50ab21d245c48d2917162e3c17087951821173e2d78877110a21c437287cb116a37446de902b0a5e3a4407f44cf80962e4430d8ade873f03ec1a88187213d08d640989cd104234146e8885e837b0b9c4108813139a2fb464b90d1139e04746708949190a0d841a98351037a2b746e8889d117e427a0dec81313ae34544e7811d05ce03648498da9024a08d40de40cf9aae1e5406740d18b9e0f52067cd57073e342c06890870c5e12dc5e587a7156640fc30491f91a6648343928787101e2ab418284cf0996138c61380e1019e29443258ab10fa22aba558c73f047e1fea557cb911ebe12144094aad873e12dc3928d570e7a) (ReplayFast.packedGroup 6 0x3c0a113c04b00622e245c882b514d618443a488e31715088e0258031001a2c545c48b910b9e07e4325882d224e048c5b4804b1722273c67088330f0e1d246ab8b8a841b06e40f041f9809600c44d88b91001a2c545c48a2b044e2de45358813139a275c5f68d1504460bfc0fc85970b2a1a2434685e9041a276a0fccb790b2e16541a0805b17da012c5c8803114d62e245158adf03f21d4c6bd8207041608344be91b50d910bfe0068b1504460b9c0258031172226c41138a6b1026273c4ba8ce7171d088e1138031165a38dc6bc89050eb2110a091c04b006226c44168b91001a2c545c48a2b0c2e37ec32789cf139a275c6538ce1023a39c402d898708120c740918801224e0e344118a290b8a38dc11384331cc623445bc8687063e088c4e983e7138d048e18e804b172200c45c4800d162a26c46fd89cf194e193c67084090c2e16bc3958a2b106620dc1f3854d0926089c091834d05fe2cb218ec04b172226c40188b891bf6275c4c389cf19c2329c3278617105a003458a8569106620dc29785cb063a0d360258b91136200c45c48dfb0c2e00341a68b148ad32004893838d0b8610cc73186870a4d153665389490b8a1c0437f8a9a8813200c1048836801b00342b443eb81de2432114c4252271054e145891b12960fac02e81530a9d00861f782fb067a0ce41ca81f6801b00345c787c90042434c70e91a11d6900860068b8f0e5600845c9804b172226c42a684091026273464b8b2d061a00c45ca91270cf22d0c17d82291f122ab46268844845300345c7854d165a00845c98b950e561024893867916860bec0258b911362204c4e78ce1006208a43c38dbd02ea0c0c42242298f9208ec3bf8275109a08a47d987468a9b15a423f8b9500422e4c0068b8f061a00c40258c0d14e61134556832ba1e23e22010c00d0a9a2e3a006c56900962e44018802114d62de43ac8b890be200345a1862f165a0bbc56f85d306f6204c19589cd172a2fb46398cec8c5f15a40258b9100ea2bec3a78e75171517c60258b91006200845358b931362204c4e78759071a15a45bc8b890be2033c40d8b688be300842b4804b172200c45358b931362204c4e78ce10eb20e345c58a550e9e37ac0ba8afb07b60e5404589fa8a171e341f18eea852317645f14227844e505c35b4227a1b20a42010c227068210242f8875900622e240258b910ad218bc5c989b11026273c6708021172a142c57d8aa70e9e2da45c58e8f0f0e1d0c8a690ea8a17089c3ac85f10ad218bc5c9804b00622e444d884091026273c670838d072a142c52a85fd02e918be2b48031001a2d0c32e840f0fa22e5420f862e8cbb1cf42b4462f80962e440188b890c5e1edc42989f31a4a228c409400d93fe33a400645f189a215a2113cb2d0be219742b4838909b2135c112822723760114740465d8ad217c4596804b1722382c10f82270b4e2bec3a78b8b14fa2aa47528cd28be32cb417c836523ba3b2c2b484d90b5515a60258b91171a1d243a68aaf171515362028c9486cb0e2417c8364878b106c0258b9106da009c669830115f62c5467a8b428617169c13a90e4856b012c5c889b1102505760ae8b56836f0ad433b415d878a06dc3438e8702ba2e320dbc3c500962e44018859b14d60c2c5c989b11026273402d89cf06060e348bf858d171e06dc5c48a2b0be215a458a86cd168619742a68b2c8cbb204c4e6805b0be2349476989d7130e2fb44e7811d19c2088c61b80f905ce24ac76d8c8510d60ebc4648a568ad303b41e2859b1a9a174a1e2c04b172200c42cd8a6b061626c440989cd00b6325c181838d22fe16345c78b89172a3f541e2902d0be2106c5c680ed1db2174a204c0310cb90f164d880311712012c5c88b7914d6341a185cce916ad0c0e1818b8d00962e44553874915f640fc5c5430386061f6c18583c51872465439f43c586061f6c0118569078a437a185c3030fb61cf2181c72b0eb2008c018804b17222e54185841b06062e4c89389b10812204c4e68c971d2e21543db8f891faa22cc5a18679165a38348e48b5686070c2c18184099a8e1aaa181c30b0836012c5c8803117122e5401183031026273464b8bed00b6102459686c511662d0c370875e8d8b16348bf8fd50bde348442b84bd10063a82204c023148216348bf8fd50bde215c25e87b71c190c0e1b788c7165a0c0c1128df28617012c5c8830b165a228c5ca84090d560c2c596804b0d8a2d0c5c886e1102627343afc0311712325c5f68c9110fa2de48bf81fd0eee26d440746e180962e445ca87b7191e2f8a362c7c91e8d0c2e20486ab00460c0c76c822501da0d941b786e117261b145a18f4704ea0c2a370c04b172200c4520858d22fe3f5484e46c586de012c5c88813139e003c58a838916ad1aae018804b172236fc535467985de107c4d8804b172200c45c48c6d10261a444e68c9717da159e868895e881300c435d80230ace1b042b9856f263e102470682190165159e0cc8c7488ff2d5c21c8cec8617481c8e3403180622d5a0a2c7ab0ebd040e5b48aa715f502c60a3814514e902660258d77172100c608180990fd6159c5c9830b0c9600c405886ee8063040c0188b950fb21aaa018c1030132159c5c9830b0c9611fc4d8804b172202c401845678fd61fb43d68d4f196219e40d684730dde1446165819b0ae6))) (q (q (ReplayFast.packedGroup 6 0x4f43a0819f0266067466e810e83f301cc5c681230f32145a0bac6910d3e2142091ca2b020600c45c4804b01322e4c5c889b100e62e3405382271026273c670800d162a003c5a180c7224e3cf45ca81cf1e0a0f9c39383db024605d418187c90eb2275c4c389cd17da325c11d877d0efe015421d91d7165a0b9c868888512be152c47f841b1d6a04f40cf819d092203b46458746839f00c404c812302ea003458a8b9300962e444d88073171a029c1138813139e003c5a180c7224e33840e78d9b0d05073e0068b1501322e4c0258031172226c40398b8d014e089c40989cf001e2d0c0639127172a1f243c3877d139a325c5f6812302ea0c0c3bf843b00aa08ec4188b890206338479e875913ae261c08e8a2b0e6e1f8439389e111b6249c0ca888512be152c47f841b08523ad40cf8559033a076c0eb80ed0422276a0cac00d162a02645c9804b00622e444d88073171a029c1138813139e003c5a180c7224e2e544e68c970656280a091c10300e62e34053800d162a02645c9804b00622e444d882271026273c0078b43018e1f245c48ce1224e3cf45ca89d7130e27345f68c97145628b441988370a3e1e1c14583db0efa1dfc3938275110a01548eb81fb1659040e0398b8d014e003458a80991726012c0188b911362089c40989cf001e2d0c06387c9224e33845c4851d0ca620cc3c38dc8818f10cc8fb40a7809600c404c8b93136201cc5c6800d162a2e440638103172a1ae453580a6820700c442586bb01324494063819902e61a1c0258b93136201cc5c6800d162a2e245c88a2b02462e3c0c782b51bf60654081418f939e27346708c970d4a2142091c07321e22e32063c031018e1b040398c1d1719031e0398b8d018e1adc3f38d3e818f012c0188099172626c40398b8d1722003458a8a6b0d76029e40989cf001e03045a1409980e62e3405381cf16f20e445ca812300962e440068b15006207e4111819b033202640c78e7b165a06546368b431ab2031a0cac60909a23fb20c7c0a70446063c0cd819500e62e340e78b790722012c0068031000a2d0c1fa89dd074211c2111c073171a029c0e78b79072200c460e86c083f301cc5c680a7039e2de41c8804b172200c45c581f90d823e741708c0883f301cc5c680a7039e2de41c88b950246012c5c8800d162a00c45c4819b031e026455882e1203611d456f83f5071e18745a18c6d1659073e0538073171a00c42f186bb141201cc5c68031014e178c35d847f001a2c54596804b17222e243088375102627345f685d31bb1029e0918073171a012c5c8800d162a00c45c4822704462e540e78b7903f20bfc1bf8afb06523e341a68bc5043e009c5e680ed014d0d361a689f3042601cc5c6821f078a03b478d8bcc869b01cc5c683291ede1edc6a242ff85fe33a45b442ff80962e440398b8d044e204c4e68c97039e2de41118b950246249425e82ff06b6378217fc1f900e62e34111800d006230343e4879721aa0014706877f168601544ee41f9839e2de40398b8d04462e54113812300962e440068b15165a0b9c1ba8c6d10262d0c4e68bed19d207e45b4841b086224941a78ed5087907e60398b8d04462e54113803100962e440068b1506ea048c636834d1685073e0398b8d04462e54113812300962e4401881f91026273464b82ff165a31b45a181cf171e100c20d834d99d2031a17fc04b172200340398b8d044600c417f8afb000a2d0c21683012166278c7ec8f9285ff01cc5e78b8c8247048c0fcc00d105d048e674800d00e62e3434382270062088c7c48b89172a1a3c34881f9171e0d6c09182ff17160d345968e7b000a031c5a1434d96d2012c5c8800d162a01cc5c68687044e204c4e68bed192e273c08e8ca700622e24347869114560b9c8688885069a2014382870328e6228443580d31a860a1c190434d801a2c541738b69023a1a1c51589490b1a22dc5b48073171a003458a8adf1ee2424c07681b913b50bfe5b4804b1722003458a8813139a2fb464b89cf023a28ac37b82ff165a0b9c8688949110a22dc2bd806685ff012c5c88073171a1d3c5e78afa82470d6c5c7804b172201cc5c68227102627345f68c97139e244c5ca841b10a61edc3df888510f231bc46d8123083601cc0258b91001a2c540188ecb040a2cb47428b431bb20d3c6af809b04662832111d0d31a82467a0fcc68700e62e3401881f91be23e220fcc68700e62e340068b15006237c45ca82ff03f22cb45a182231abd0bfe0068b1505ce01cc5c6875900962e443438227102627345f68c9700622e245ca81cf0d222d0c7c6841f0acd089e0188b8900962e4430b86ab16d1088e10f87771d96451401380e30212471c8ed41f980622e247c3868707ea073c596842d06023bfc89841cf87ea01cc5c6804b1722003458a81cf03f2136426b813c83f33bfc2d383750bfe181c30480ed102627345f6912913b504f677f830907a60f4409e82731d69073e10287dd0247136439e40c7818e0fd454189ff192a2fac99c81cc80e7012c5c88a9100e62e4c0258b910e9a073c57d4073801a2c540188b8900962e4441689b102462d0c03982e9001e0f8479889cf16d20ad4113860914d61d24325859b0af22e2a091c04b17222a440fc812316d2088c11389cd192e0bfa18ec2b1059d0bfe5ca8031096e3e5c7f18b8f1f12) (ReplayFast.packedGroup 6 0x149e0128a4e8a4b0094512448b804a122a00ac0250029102e012840a8a2f00946e94511804a3bba26bc0250c31124e0128e0488ff00944a2444d804a4bca224c025200d110e0128972887f0094944443b804a4a5a20bc02522ed0e96012855e874700941d143a1804a0e921cdc02516090e660128b9c872f009451f4391804a2d821c6c0250c650dfe0128bb4860700941d042ff804a2cda160c025177508ae0128b8283f300945b9419b804a2c7a0a1c02515d104fe0128bae822300945d34049957610d4024407b804a298a02ac025089900f601e8b3080871be437d83ae803b00948c88b60802f00741c68017248100e61848a68806f1dfc02a877c803b003400b8037003a050401c8309028609d402187851d86320c6038513040a4d9422a4043802e00dc115801c8073005c01b801d02760b047608ed6803b005c01c801d104204cc2d485150e22191a01cc025002e00dc1848043007244ec1e983d720e209b47bb8c1f252a459c088874119e62f0c03d81f882233ddc0cd81970c924ecc064407b802e00dc184803920e23ddc60f8821104900e600b807b16c6010c00b803707e245f42868c3914760bfc01c4043802e00dc18481110a1a144c3bd877507b20f5c921841b040a14441ed911b0e8204fc22083030c8600941818017006e0dfc41080430fbe44121bfc02510062eec590885b16e90c0e0129255002e200c2d18f7706fe2eec5908b75170a504459c830305550dfe4108b64860727346668bed1805044600b8037022219243228f7704ea1e0c03090708223005c01b8309022215cc4758f771476192c94a91670a220f64139918f17d203241bf807b904201ec5b2411184da0f5c14f8782803b005c01b85150b523314323811105fe00749db42ff804a2eec94a9167173e185c5ba401d8ae609b494e829f07aa43cc165801c8583005c01b813b0c7a3c3c00b80370457050489a41f9802e00dc088830903f23d847608143045640d43a041f9806e05bc0b1906720e208ac3a04111802e00dc28a8111004600e45b14111827605043134039802e00dc01c82c103f20442160cf77138a191c102850d0a2a0c249c9411196ea005c01b82c105fe0814216843119e6044217fc025002e00dc184880317762f941e98b2107b6216a160c017006e14546628397033208141cd801c8073005c01b830303f200e416041f9a2ce07e43338a5880730094065864b002e00dc4008bbb16ea0e442e28da919e6329c10289cf17ca00e2160cf77002e00dc17f83030c962dd400b80370a2a33141cb820505820e6c8c7839917090e6e13992d30a8e4d02160c017006e0e5c1028cc505820f64139918e873300945dd82fb06020c245908b39198a0dd43438925105612f420b42c1804a0c0c7bb8b8516ea005c01b88011776032428a8cc50d0e0e5c10283d317ca390c160849712ae12f44eb803912490e5e00b822a8723005c1bfc02516ea2eec5c280cb21f6329c4e79411006e20046d480390ede2d8c2168be4807300945dd8b211fe60dd46b3803916710c0e7bb8017006e191c28685150612307c8be8b6285ff0c2406442c19eee1a1c31b85ef097a27f436180c884572efc91691271eee144c324856f1f7a2ea40128bbb1d3a4b0a01cc0250ffe00dc893822b226a00e43a08bbb181a2ec47de93b0845700946068bb106022eec0478441027e05049018b7507a64c6480786870d4206648c78f7714d617546e28b85196e3b0403885430a7e08ac4928fc106de25b41b5899f03fa1df43db87388457009425e8448807309cc21f931c804b009462c800d004a330c1bf803904560b040128adb002e0e5c18189a51622003c4818af706fa0bfc5b392fb190e23c217fcc4b002e0e5c1bf803904560b045888817004a0c0c17f89a486ff00946618303134a31941cc42ff8736357a012c2b50606269417f837f000a00e411582c116a633041cb8303007208ac31182ff06fe0c0c4d28025161e0e4462f42ff85fe2292204d1631dea132452e8c54878b19a4006432d84262202041c32d01050e6615a800485ff00e417f4391801e27c21bfc8e9058231945a9436993e614946fe435b838e1ec21a6c8e704bd0cae15a8132860f19ac006430398d62a7a17fc39904550ad600b800c844f4304006422382860032039c59d00e507e62ce8205138a144c8b386490a2227ba0e7d1ad0019065661e871c82bb02440478a38827b26945a64133872e2ef2091c307102503d678f87830efe431c2b680f4818f0be41b48a111c51029e3939136813337e49ed407382ba051a008c011119d012e29384a080630bb4437400d96ae01cc5c680a7001a3a1c5ca400d81322e4c0638f5b171e003458a804b00622e444d88073171a029c1138813139e003c5a189cd17da325c42581230f7e280c0fd8e971f122cb420d832914c2360c0848ed918c1048e0188b89009602645c98b91136201cc5c680a7044e204c4e78ce1001a2c540638f5b1e7a28ac5c782c70d96017c4a8872713ae261c4e68c97020601f4348817b1e01040e0c7868f1109031e0068b1501322e4c0258031172226c40398b8d014e089c40989cf001e2d0c4eb8987139a325c6708b8914561d640638b95224e3cf43e48103039e3c141ed83e70fc21c9c4dd81231d8205d40fc8c3504e60654442895f11ba152c47f841b0682)) (q (ReplayFast.packedGroup 6 0x4443ed802d06fe04fc37e802503f2209c1cc87d90582193c27f819b0876297c1f089e70b2616444c78e930b0a1a443478421047b21d400a894328d100b6016839084730cb48bc402d847204f41bf813f004a1f6c0fc81cf0ede0e6401683410602013402a8e470dfa209c3cf89530d0e1a4434789ad13e6168c83b82cf055a1dcc27d8c3f0c82192c8a9404d845614fc992402d847204fc1cd880105fe073c3b18425084e106c10387db03f20dfc4138399072e1e1c40b819b0eda0b04327802d009a036c1f48560809b1e2c3c68827142a24a43f08877111623cc3478dd5009a0b443cf89f3112a21b411e402d81b21bf4413878b0c9e158429483e90b26164450a802d10ee38f46408dd4902f04f43ed876f02221e1c1f782fb102e0bf419e81f3150a344c76687f30b0e04ec038481781d22f92400c2ff0fce0e6a3b1c39b027e0bfc103802506fe209c400423987360dfc09f86fd004a1f6c0fc8827039e0e641cb8787102e0bfc20f820707221db4160864f19ca3a4c5f18c5d07ca27e411c8a150ec622aa40bc37f039e212c002813f0dfa209c40b89f31e0614fc410c5a31c69205e4a9858d1c69200662e87e786ee050a068cf59054a3afc06847db8ede1f6c08847df840e4ad23edc7871aad0d36156834c8fb31e1c3b647d7a26214fa0e7c1cf07211e7609e848b05d2112c0cd47858cde1e12298c22307b110362d1880e865b2104336917a854714ac298852f13da357476241cf839e01cc19641cf839e0bfc173819b09161e1c2068d2f065a07e41cc82c10c9e01541518142881b01540a181cf05fe1dbc088848b05ce066c1f7832d081a19bc35b8729a78e0bf2206c64b03f20b04151c2b50b460a8c099432d85ca203a151c2e707320e5c115853f065a258a0e7c2e50ede044420681cf07120a8c325872900aa1e7471a472987123df43338a6485470e2416082e50f0e1ca41518e350f3a3df40a3918114c91e7618682c10286200c1cc839703f220ec2d3822b0a7e0ad4099881b1102260c76e435b8b0e1e72151c3990c9e355c0fc41cf881a0b043b781110732066c174813d05461ca41ad864f039d1ca6304805520c601ea1adc2a3081a066c174813d056a04cc21682c1028620241cc837f06b636e40e7c1cf03f10d6e174813d100e0b944018399072e256c6538e2b192e26a44c189e51ad2366435283db10a20f44343853f04a6168c3b984fb0c810a8e206819b05d204f415a8133085a0b040a1880905ca200c3b7811107320dfc1cb87870c961f5c0fc80551452256c6538e2b192e260c4f2851f1ad236641b083db142a475c1e8887702c60a8c342835b0a87150c39447d783360ba409e82e50f0e10b4333830722fa4dbc03883d1051e09a472282228fa31f4c3f9440d8ede04443c387d1027a0ba40cd8389080a0b94423840d0cda29923e8c3f5085a2774646847107ea0b9421683d107120e3c4f187228f9710b41e881d5267611bc78b895c8f6303640a147ad8ea604fa3d5c3991b72050a3d0c6871ee10cde19b833901d21dda3c2c66d00e11dde885906706b5014e047835b00a51dd62d186968edf1c24226878707221db6420883f0cda32c23b1c25d041622623afc37d02851d4e3a5839a8e8f1904954800c8e233cac4b3930b0c851b8672e8a810c851b465c282c1124a2dd2366c7b71a7d05162f48812813b2a740a2809c8d8b03e443546c3861a0e042f8800f15d51b06174946c8d7708946b245c196aa0e4430a8ad889eb18941af84f50e81010e402804282fb163c0be400385d6000a01fc68b007d00a641480288813201c2e041cd8c421022035c06b039902f603580bc806f320c01b464780d63e02006c64700191906320800c8c87190c00646b9a58e003209cc139001918de31b800c8a1f143c00646678cce0032337c66f001918f631e800c826b04d400646398c72003209dc13b001905060a0800c8c7f18fc006463b8c760032284c509001919b6336800c8d631ac400646a18d42003234ec69d00191a6e34d800c8ccb199400646638cc60032330c6610019197e32f800c8a27144c00646ad8d5a0032282c5050019145628a800c8a1b143400646b79eee00322d1c5a300191abe41680171e790dd64168017106d010e403804282fb1a2c0be400380061d8a1b4c82306d107ee1ba81fa8d571e544a6469f872a27ea346c7ff19091a269e089768ce3103c7e741b587c606d2285c8230a15167e1ca8670803f0ba400f41918b3e0642341c61b1bb507360b781cc8cf320a44e04677802e3e52335cf63022102f614f80bc8cd30adc0fc41d99ffe0b02054c62b015100ae0158a9a81e3038c68f40539f06014a02cc05901e100b601681d88cbb0e54533402f805e2632324c02f12f5191621a8f128c170bec30541a38c42068a319c3891d0118be3e986ae82d301840b44627872a2932311d00b0581186650b83968833106409f42d38f420b4a288c2b50a211846368839088b3116409e45f1a7da04f22f4d3ef0335175687c82c08ba73dd409945cf951e04420c6c18d20a516a66b3839a8b3b34041cb457b9daa35120bfc17f161d15e6322800c8adf181c2b4d18f0019157e324800c8ab320a442a41e983d24e22263c8130e9228749f741e983d2204c432888e80132b2c00489f0804b0094263454d804a1dba29fc0251401) (ReplayFast.packedGroup 6 0xdfc3c382370a2e1bf409f82a302df05bc391886128c50a8e1a8903c846f08ac151858f046d0a8e0fc8787005a09a4339913f20b21132134c1f9005a045c871426583563b5211bc117015a00b43c38237033626fc8cc86610dde11a43fe4237805a08dc09e917d0cc204aa11bc02d06fe1e1c17493cf11ea0f6c67c81431b460e6a0eac6a10d3a1d0208bc787005a045c350874103330b6460841178b06045a095c02d015a1e1c180842d271a1134095830323ae0f4409d819900e20b7c132826910221d0435b85730ada19020ccc42d060204ac1e891d7060601bc2c4823704f21d0478b869d0a0a0db437486410bee01e2095c42d060245f42c4812b07b205040ea80790d36168c0cc8641039614143a041d587be0d9a0e5c2d905921fe20ccd17d0b1210b418081d506da119c85c85fb0ddd04ae8be858907e210b4180823704f204ac0e5856b06da119c08681990ddd08de16c82c50ff104ae1f8827906be072c377846703a902b60168787015a0e44151812b07de08dc0a6c6610cca053211bc3b90b1651fc3fe82bf0e821a740dc856d08d6190420a86b682570e4401680ad0f0e04ac330866522fa053603882df17aa1ff4102934682570bfc0cd82b502660e4401680ad0546245c160814d06fe1e3441383a70fb607e41cb87870256050c03288fb133e16141dc903d027e1bf411b858d0b1e08ac34d8643065a2a2c6918d2887731a841a8c1ab1d8d06e62c1869d0ddd04ae15a813305fe06e421384250836066c1c8802d015a0a8c48b82c106fe0e5c3c383db07d2285443b854b02550c0e0a086a107a62034321412b86a21d0409581ab060611c21a8c2b505b211bc18182d705a106e63c3802d015a0e4415189170582124417f819b05ce0ad4099814d06fe1e3441387db03f20e5c1dc840507d23a5462e8a1513e638e481183510286424c07781b910cd12460cd837305fd1016173891705821e343c383b900ca050a195c70306550ee615a8133104e0e9c1cb88fb11ea161464b8bed10b20d3c1a8868701da0cb449586fd027e40f40a081ab08620672196c58d100a164c2c8864109f61dcc80481bf0c1d0a8e1c880ad005a1e1c226866327190a4699c874082c3109443b414d805a0dfc1cb87870f6e009481e87f50fe605cc16f85890bb201c40a48a1482570b840d58d531dd902b615a813305460b042268391091604f420787db05fe00b41bf87870256058481e82910e061c143ad8761083e2f8c0fc83970f0e27cc4f88e2b12260efc1db814d10621c8450a849910ce02b42e4429182e60e5c4058953123227cc196841f077e0edc0a6829114290cb64a989f30eba2f8a0b0c12b027a0bfc099841f06fe0a8c160848b19ca04fa09ac1350af104ae01687db03f20bfc09982a3089a0e4424587870256163c115869b0b1a05842af86430cc2199403883f505be181c2ff8d6d0dc6512ca1b90ac82c3163c115869b0b1a058403686650c820fd493841619cae2622095c1f90b1e08ac34d858d027a107c160840f07b6101409581611cae0ee448a8e390c0e0cb40cd918909fa050c09f8a7f0735101634d813d083e0b042af86430cc246641fa819b001e240c202860686e70dcc0a1440581da050c1b9835087eb12447cd432d827a04ac6ad891511f2370c0a1432b8e0a00aa151c02d0f0e073e331883e81a304e4064402d86561dbc08887870546066c0168a05080900b63b781cf06fe1f6c0fc802d0546066c196811100aa03441fa827b0a7d1ace70b872087eb09ec3c38c0507e910163b781cf06fe1f6c0fc82a3033601542024497a1d64d140848632880b04443c3872109320cb43eb913107eb08ac2c78e1f07ea256a196c3990f0e192c32782c1108e10141c842a3805a1dbc1bf81cf0fb60344196813d0546125c2c684d3116518e62af86430a72306a298c3090e8232b46a885308bcf1a1c35886d31daa15dc3f944d39b02360c3588a60892f0a8c24b86871b06168c459449783f20e641fa895b092e1eac0fc42a383f2209c1cc8397045614fc90a858f05460fd44c0849706861b743698f1114060d2a24bc7870c96193c160938d07210fd64138c9712561d6c428432d81a2357a106c66f00e103463b78111005a0e443c387db03f2073c1bf820d01a208ac29f92150b1e04443c38cf70336209c1cc83970e4212643b682c10c9e1b748a9875b1bf9034620d8e7b05fe107c09e8721139612ac8be80d0841b1e1c08882d719ee066c0fc882707320cb43278343196a08343a082ff178a087c084802686870e641cb822b0a7e28d2106c3990c9e04443c38cf703361b343c68233104e0e5c74a8e9313e60fa447c892911aa050c1b99093041a3172196c76d05810b5e3ea821d05ae1d143fb84dd0e4100b6016839085a31ff48a087f505960b141ea813b1b260a920ddc6390446211c1a1917a809b0b74359402d8f0e1dbc088802d05a201341fa88470cde19b47ac8070809b1dbc08881cf0fb600b41bf81f9027e01342d182d11bba066c119802507320b040dd82ff060210b41c783670bce36c408481070ad239743a0850f0276134c3208e4d092d06ee37e8827072e0cb44f890771baa3cdc212887510ee22144a18a1506c20fa406d89e513ce23e481189530b0a0c9445b81bb1bad0cb6413839719c20d8449489590ead0b461c8813d0ede))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8e2d187ea868f0dbc1b1817e837f06fc9ee433191be0d1a0dfc7d10b461864348868f0d161a1c04b8a1f16a6101c5af8b5b0c2e1bdc3fc817f161e204c4e789cd1356325c5f687db1d2a06fc5938e8d0fd60cc444b8591116e24fca3441bf9356047437b842505ce21c443a8885129222d44a18591116e375c0eb8067037e424c38383528fb72d4c30b817f102627345f689cf023a2c3c5ad8b5f0dee287c348868f0d0e213c3df88850fb62c9c74687eb06620ba4406c8b703ae40ba3edc7db1bb11fe62d187751c6a1fe459e480193e634949c447f9964e00743ee88128fd73a3459e47dd939a2fb447787db81da3dc23e8c1670c3d18660b38b58858b19b4162459d8c32284a18cc59d144d0a7e5a9861716b1059e0b38390839f3434653894906321c720b3c1670f4e073a0b3d3dd053e059c971475b9632198e3a78aee82cf198c41f81670fd6351214fc391053e1d6a3d5c7b728fd0a7e33185a30d360a7a3d1d04716311d6e3ad866320990e7e7428269139a325c5f68c4f1a2e2d4c5aa839f164d1e0e64b92688eb743243ad41af835e190a0b3c663108620fc6a7816703721bbc35080ba8edf050435086428eb7025c52283b396a6101c5af8b5b16aa2c9c2238b0e82d7189426885fe8027496c88c816b0766004a29ecc7f0e7a2a8c265853c8bff168c34d85fe863b163c429886908220c720bbc4d110320d7c0bb47118b1e00ea370c6a10e8119ee09c86428ce703ec5a08c291052061207dc69501f6427a2f2c7a3084d176e13a8038873f0e7c79c87d48a071adc71a43ff87a64d9434e93ab0af10f160f985e486db4f1c0749002822f1adc08b41938602481c1b640979ab2025a018c2eb0061025e15a8b6500e60e440c98621012e0f1438883ff105243c4137440f8e922d221ffc3ff032619ec3398097081e27cc6928b0f16b234e456c44c596321d248788b1a881f1a1c1e28fe3095233ec7a943ff83260f1431085db0cf61dba0c9c097032620a459e41938cf619cc0bf8a6b1026025c4e68c970c3e016c0c98f5316b64ccc40780e307fb145428141938ce619ec207861f10aa21443388f5308361edc59e8b55000a064c72d8de2812f01cc5b283910cf60f143d580970c423f8c3c185da812f19cc3d5867b02fe29ac1fe88130fa213141808097083648a204bc7ab078a19ec3ad917b07fe12cc2ef89a7012e1b823adc3c50eb61f6609d83d2898b101c26247d78ab61f560409016898b19cc53586190cf605fc40989cd00b6325c4e7811d0b5e280c4288fc916be2d6c37b87bd16aa2c9c1738ed112923b6c44288790b2e22a449c886b098a019c0eb8f7b01ba055c18f47ab878a1eaa3e8c67b161d0ff61e2867b0d0e190c09d875b07fa45ec2598a7683eb34dc0fa880e8f571e5c423917b0f271434006878d806e050489a46738ce618ac2c58f6b0de6059c4214783934e1d723b7c9a70c8519ee6ce900d096619ec1fd80730bbe1d1c2848e088ec72d645aa8b5d1dc6204a388c0730e22176a3b0cab70ee11d760068f2b0c851d6e6a788468e2301cc3a387110bad1c169108b968593143c16444ad895a01c2371cef31c120cf2354c44b27b91a6657186818e922b92307c59b028e15ae10b856a8c07142404445fb830e1a622fbc2250ad508061cb8879040224e42e4c4c30e71140e2549446853f20fc421829f0c82190c617942c89fb144c320449180460c242168225149109e601180930a0609e2242c661031a466416f879b0d0211da235c7710ed61ef42804469a2c6461404444678a1a1e0a232c5150ef9118e0078f6488b701c4337884687e309b494e82050c7a4d021f6c51304090b6e328864d07da1fbc48e42a185b60fc413682a0865b144c323911d0659113611d8c830efa144c28a850d040a1d048be803885471f741514427884e1df20a9c875136621dc3278e8f0516054c3c98c43112237e221cc77d09c2109e2868070880b325c41e8ed111090f7e4288e230da50dce21284270d9d09a6134848506e6066a1dac56919510c6e73c8d0d19c225246cd883527821abc2ca805f063624cc250871c865b063435b83038a260b2634e8640858b143432042bf8c961902151c5130ef909a624282fe846f005c67086c310662c8210ac20507a5072e25f8866838b21bc4a7416f8b4617fa0aad30f0aa20d9a095cebf0b4e180c77d8106822f088c32140e78d0e1902056c5a31d1902861c8802d814207e4016865f04d2028608b802d02de3b1c0738787005a05bc05681ab025604f481e80a1087210d42319140814316bc0aa819b131602820aac37f027e1bf40a1884905820f8467c839b02aa08ac2c782c482df039c01680ad0f0e05bc151903d1d9606ac239819985be0636330866500e105be01687870b1651fc3fe82d902de0ad43f4416f8f0e199415f41558b161ff416c8cf900a251fc35486250769039e0aa802d01ce11343c3816e82ab02b411b802d0b4a00b405687870d52063467c8154831b10d422d914082ab02b411b802d0f0e05543f987f50b060b642328bff0e8105563c3802d015a1aa410a8199022e02b401687870e8204ac0aa40a183360e244df80a106ca072c0e241558126160ca0286ef031a119c23481550ff2395c2b68578858b03641be86c0857f2f5416f866100e10a8e01685830f0e1f4211bc117005a) (ReplayFast.packedGroup 6 0x4f42be8301085a13f43a044539daa10dc0d586a11d8e114c0c644fd82820ee4807818c8937126c276c7c90b1632e439e90af18fe1fcc76584cb044a1f147608131008a06ac350819c893739a43ad8f75029639a40df849b26222e9224dc013002e39a421f849b09da28cc5d48aff15c62df46e88ff30b1e3bac34185cd139e27341ed83e7168e329c4d5805b1a0a1b94180842d07a241748a38c3f0bb25162276c013002e10fc37b874f160e422c4098eeb139e0f9c0e78ad109bf005c23984af8d060bac176802e8937162c3c3862f254e1ff43a082df0d4206ac0c68ec6802f004c00b448d83b60ba49e788f51c7a050a239c61b01b2303a238c2050e8206ac238445b8bfa04fa227cb81166a1a2c01d43fd966a31b45a543d58d16249415584bd139a386439e429f853e2cc2009c3d500250fee413822b028603dc17381f9087e03642c78949101644cc0b38969110617ec20f857f00ce0c84141834c80cb0b9c06c8ca7023a01941918067050e1c6445593f10dc90b161628b1c87e306ac21b847487af35b480d8f70824b03641738955101614a44cb8d151106193432885c721260774461801901de04921eac76d0f5e353c3c28d728793081423943c5823e21f2000c0010c910eee28f86d30daa0d2c02e8890876f0e0484d41559d9605521cfc3f10a26191a19bc3f5044d0b161c08ae685472b6c1c08b1082df1a1c0b7429f94d64864636429b86124daa147c5a30ad209aa01dc58f192e3cdc01d426b89fa190c0a08740817f4bbc05f424d98da1a1c3ee423b9026273402d8bed18da4a2c44d8b40847301cc1fe41cd839a32fa106cf0d061106fe3b385a883772c641c08ae283272c442c78b1280270ad400941679ae21daa0b2c2fb07460cda078c7a516dd025e7e886488027004c0b38165012e06ec24d80f1000a0832078c1bf081a06ec3cb8ebf20921c8435b89cb0ea207bc25582a50a2619bc09c884703260a6c07886bc841b004c04b81bb167906fe0dd879701c614543a89048812f0e4404b801302ca06fc24d879702ce05fc59e80051d7e412439086b7139607bc25582a50272064c3438b65164e0a7c63641c78dce0b5c518416582ca0e420dfc0130f2e06fc00987970f1a45ec83886b7038e08349218d18841b45ec1ea826d08b5071e3cb878d22f6064c2af826d0a2a34d20b2c01302ce05940dd8b5b167a4ccc3cb87c9181a1df4002850d1c6a18ec9d041bb8f2e1e340dd81bf8cda14343c9911d0d6d06ee2d0830122f641c41e983d70d6e1104136874100e2144c337822683270b14106864282cb004c0b3809702ca485487884ed02ce004c04b8165242a43c4334416580260eec9ee809702ce05940bf8813139a016c5f68c9700261d64395819316a6363c0dd8f53073e1a1c2d18b270fba2cf20ddc759079220a4592808d21e22d020c9c0130f2e1f243be850d08ca1e3411d8c8308720c248bd83d31a3219bc08b4165a7ba004c3cb81670f920a8c86a84650efe14348b1900d274219bc31b863d0bca10e4135828f04ce113c19e874125b205940ce401380260e42062c64d0499004e0b3809700aa004c5af408d8b1e1a2c69080fb10ae24944018fe91e7202343ea4013818a004c3ba81bf100a1e9c7ec87210fa2074c24c817f1026273c653811d0b86192c42383db1f8e2c3a062cb65032606ec00986fd0ffe06fc0e3817f1026273464b8f530d0e2d742d187a70e42103465a89670189071e37e87a719ee1f6c5ae4193837e1e9c3ba8013100a064a0ddcb6500261dd40df87a70e4212640dd93891b1e201c40287ff0f4e059c4e789cd194e244c64b85c3189e3d4c325876525de211c1ed83b6837720143d38193832605fc40989cf194e047458788050f4e3f6439081d309323f1c70a85c283270bec1fd8d2f1792192c337866d032636a2009c01316c9064e1e28070802706ec0b38013032620840bf8813139a325c05686710d0e071c0e4c00521d9071e2d181bf0f4e10340718721095e1234152866f0c81064e2d1840d14c2038c358810919d5004e0dd8775037e059c0c9801302fe1d8a009c1bf0eea06ec0c98b5d00262aaa0c9cfd90fa205fc40989cd09be3a3435b8225038e382c39f85371d9e064a0ddcb6503762d743dc81c91002313a0e4c1bf0f4e08e20ddc8270eea06fc3d38fd90e421fac0bf8813139a325c3fc85a3081a32d40e48967018a1a1c35885691a8e3d4c76a90e103764d32062cfd903921e9c320855f0cde19b406282a50d651fe64138b2716aa104458747eb8f4e1c8424c8cf70fb6059c5f88813139a325c413861f1ea62d545468d2e8fb709ec20647d183d6140a3bac09716a506fe0df83908e0f04746538e3d01b2371a0dfc1bf16c9101e6cb947b170d06fe0df93dc86c71d24571434797363c0c5cc41bf82ce025c5a98b5916b6185c38381bf0e9e204c1a38af4837f1c1c1a08b5b16be1bdc203816716b2025c5a98a1f037e273c4e689d7192e261c20188510f6e1ef40d98b5506c62084002821f23e106ce64b8a0300b6329c30b858f10d219f47e089491f42221416782f705ea06cc4e1834b02261b62383cb5b02ce2d6404b8b530c2e06fc9c48b2716be1bdc203816716b2025c5a98a1f139e273408e8c9710a2280c7a98f370f7a1c444428b550eea05fc58782e7101a252230cc6bb0d6d)) (q (ReplayFast.packedGroup 6 0x1e1c21f814301b204840e980db025216c434d86e90de2151c030818d0cca06ac149825507c204f40618461040a10bc1258781021608c2061c3d12682030c7834255802e0c845ec883882531d2c1cd86f50251036e170824f071e0fc406d824a82430c8c651871c81b7086c10b8dcd06be169c82140a58002010c09f811100ba1d2c1cd819b05ce0bfc174813d05ca18241c8807d885a33e412782e1071e36340b483f1024e373202ec2b50086000409f81f90336044402e836f04d201f4052858d0b1e08ac31281a10bfe0ecc26484cd020e1d044d7843507210296134836f03f2066c00980170dea24ac47a82c10e960e6c3d882f30e320c941c883db07c20b84237842d027901f60098133027e1bd40fc82c1072e202417482eb05da0c44189830f0e9602943c88961093a00c443389231282221c485804f0722004c13f818d073604f41a0836f058210b412782e107720e1423a9135033e0dfc3db834100fa22ec09080ed219901f600b8791135a27cc61993092226148412a807d08522162052c013027e1d2c1cd86f5058202943c38cf90721029600b80a513ca20e432c802f12c102964ca8e2b0e3a0e842e2405d8026005c0218001022204fc37a81f903360b0402e80a50f220f9c0ee831f11f623d447c8c191256279438e85b71071029602e80010086044409f874b073604cc0fc819b01b60e4400980170d360b0467c824f27161e1c3db81430c96063406c8dbd11ee1e6c05289e513ce0dfc47c85851c9e30cc9848067030e15541a6412980260b041c8801719f21e1c24d8e7681b7004c00b82c10afe04cc09f86f5072e08ac224858f10fe27cc4a4892b117225a44cd895b10d2006c3938019110a1f0c501885305621ce40a185ed213501760098017000204440fc819b058201741f381dd1b36279447c87b1064d017600980010336010c09f811103f21d2c37a82c1072e0174094839080bb005c175880900ba0d8432c80db08f612ba094c013002e0bac176802f05ce0bfc174813d10120e6c67c82e1085a0e3c3c3824108ea073c0a1851d033e22e406c8019025115fe00b83e90cb2036c2b0447b802e0fa432c847b0b8912be6a4896a8937192c276447b92ca38ac44189e5064e1c6c41c40018002010c15b43c78f0e0f6c3c691d680030ad4000418982763b043c64001895e4f7c0008043093612bc5d591711746004c00b8ba90312273c67084ed0c9629541e38b5a8003010c24d84af175645c45d1801316fa18342c78ba915c606241c08683139e27346e88ca719c2047402d905d08f61bfc380800088f7004c00b8ba9001e2d1c5718b7d194e417430683810b1e03646d4864b1ba210444a48b3105d60bb4324847908f63f442f9868701da045c10b93d916b513b634d938a80031a3400044af8936010c25784ed04d2137c8b8874915ca2ecc51b8b3301b20b9c8cd910116ba273c1f383e9078e38941788bac89db137c3a48ae52336273c00780ad16911386312858b27161bcc9e6835e895f005c21f84df0e922b945bf83811392163c4e78ca719c21c1c82e8d9b095d137e00992c28937010c3d143c799f20b8412787871d821edc89a81a9078d11ce00b892b132223d42df871c88a7192c0dc4447802e204c4e6805b192e21a411a43fb96aa005c02d8bed192e163c6e8883d10d21c9c44281fb164d0f263e4873d215e132c11280e30d6e203a1d9c69b0b4618021b3c0130ba9010e15a804285e7005c84842f1802e0b9c670811d143225241bc80670b2227aa082c24516a5010e0b5836704d2010c0cd813305fe0e442048104837b0fcc1e44105802e0b9c0fc822b0b1e050c088843f01420dfc28b83fb129244cc427912e8087004c1b38269087e0bcc0218b6d16ea204c5a980fb939e003c59f82450209010e00982f306ce09a421f804314662ea40de8baa80871cac1b382f1008614447b94043802e0bcc395836705e21f24134843f0766167440989cf139a338408e8bed00b60d846cd804308122c9c173909316aa1c348844043802e2b7456a8dd101f6010c20844098f92162c7788f2901460b64038818d035a50140dc86e08767004c5b180130e9e093c58342f38e560d9c1788269087e2c8c5888ad316262c2c07b8813213e27343438bed25f62c3458787c909c206342268ab51d8d0bc60098269087e0bc41798b6d16e22dd43c4874f15ee173459f824507650bce00b8269087e114c2048bab1772365c5768b3b0dee0bca204c01701ae09a4775859d10260f9c1f489cf19c2295432b86e5081206f65718b7d1662163c07b81bc8813005c2048ae715ba111c56a44099026273c08e8ca701b2019c45585c70812137a229c013002e2ce45d4944f15d64a4c179c2e708e50bc6009801704d210fc5908a13091e2c745918b1115a62c4c0c98b0b01ae03dc6e886831dd6204c884889d139e0bbc17982f1135625c41418bdb0ee10d9e229836707210e8632c802e86cf126c587843f02fe204c4e78c0d091a003c1d087c90e7a42bc63f84cb044a1f14071804506ce110459e449b961e2d4c21f817f1026273c6708b5b194e123404a8ad916aa2d7c82e858f0dee137a246c01316c5114e24d819b091a13b4229448d85c20e3c1f8857a88a7004c28b837f03f208ac2c78143022201441cd837d0b16114c3fd87f305be0b643da848d0a8a) (ReplayFast.packedGroup 6 0x28cc5be921914d612ec4098eeb139e27344eb83e707d2338408e8c9700b6261c6de8a030ca6049437287ef12fa165c456820301ba25bc47f855b022617d2092c01700b6325c4348d052291048609085fd00010486090800500ae1cac00085af06ce049400b8a6b1026273c67088351b7a056c6cd89d7130e273402d8c971a1a1d3c5078af915fa04a49e086e5126a051438e88050df2443a0a2c01703ae1c3418a897d129104a60ad852d051a1cdc34582a71fa2012a092c78701ae1f2422693208243000401dc65f007500e601c8740818718ac2c5902917a604840bb40658076162c299913e80af1d6c0328b23161e004c5858b2115a6030c02b8dbd13ca349440989c90bd205ac58940578026005c5698b210e560004325810b162e17a4329865510263bac4e789cd1a1a26ac64b805b1e6e04943ac90f11626015c7bd84bb14061f5a092c0171632284c00085af163a123c09285d9125a1b9414382830ec21c72092c01717c61dac141897081871e1c0618cf9139a0512090cc751f523b52085c0b704ca093a07dc583035a06f2061c013002e2fb464b8b0b16322c84395878701ae1e243e4844d161a3a1420f81850acd0256139828e80cb2c3c58c8e690cc5010e3c3805d01ad00ee31592bb00a23b541c9801b9de2005616c87408003019415a80c3003604fc0008133007609a41a0839903f2066c088805501f6004c00b85e3022204fc37a813304d20dbc160864f0336050c1be839b05c2025429485a30086004c00b85910b26050c37a82c10c9e0e5c007801f1306266c4f881d303ae35a428f824b116e00540fe89370f86172207dc013002e1bd416083990c9e0e5c29f822b0b1e242443f8a5f10aa280c167861310d1030e01d82690036029e0cd8e690ebe0e6a01dc03b00cb006c1c8403b803600040fc8055056a00ec09f819b02221d2c05382ff0286004c00b82c105ce15fc09981110dea0e64327839701b204942b085930b220f9c0328903130627c4079851f11be0d3c2128015113e32ac03340a78222066c1cc803b027e1d2c1cd80950286004c00b82c10732193c06c856107b60f8409e80a5885a217c8eb409580260b04327819b10120ba409e80951452050a04ac0171c56279452a8837078e20ca021ce8d027900ee15a8013002e1cac16083990c9e066c088839700760e6c73482ff05ce050c06c804321e2028428b8a551cee27943aa85930b2223e44d0806710cd010e00982c10732193c29f90d7045500ee009801705820e64327811103b600ec17f82e70afe046c1f3804321e229544f288f9045e050a021c013002e0b9c09982c10732193c1cb853f0456163c0be862d0e1e3e844c189f106e6215201dc013002e04cc16083990c9e04441cb83c90142145c52a89e513be27a44ca8e2b11f2325c4c3871d093a127c00b864f00760c8c2dd8e768077005c40480311b7251cc465894f034a153a015c013002e2e7c5df8c971e6e290c91287111709006e00d817f04d200ac5888b6d1e9239a445e402b803606ec00d8001005605fc1348f49070239a4340402f802e193c189830f068a0a62015c7a3056a2c8c134802f00560c041828f24805f09a45e781be8057004c58b86171642193c509817f04d2015c589888104261d3c33e8aef01da476200dc00100aa006c5b68b5300262dd458880fb1025006e00980170002010c00d8a331752485c5cb8f311bf6185c5a389cf139a275c6538ce11ce2325c4c38b5b106e295441983db07ce1d6415a878713c22eac6e8852f1bf228b428f8b7d0b961e3487880d923ae2e8c44882291661006e0008055056a006c99980170002006c40989cf19c2010c015921301ae005c40989cf194e43c418c8ce106c202544e6828507920fea015c01316c6006e0008043003600ac30b8a9480570ad400980171026273c4e689d7194e338408e8c97130e137c04a8361005631dc3a48b9925ae2ecc03193c1145a147c51e80a701b2271c36d402b802e004c40989cf19c20d8404a8ca710120bac176802f0e924b5c2e1401b8002015415a8017002600040218813139e329c670811d014a31dc015803b0afe003c04a801b1292030c8788bcf14aa4cf4543940d0b720bc200dc8050df6006a061c013002e33848849307170e2d046de8a550f0e01763e4844c8077004c00b80a50056000440989cf023a31dc4eb8987139a2fb464b872b00862efc5cf803b21e213445e7944f17a22bac59c90ff129244040fd80f303ae077445b824d110a0b6c28f403b8026005c5cf8bbf1026273402d8c97139e48949498b8515261b445018d8b129200ec41e8869090e01644de402b8002017200dc6f9003600ac3868322814b005c0008813139e33846538043100e202417482e705d60bb402e8061012a0d8401785c3039e4cf41e480d680c3004c5a7832916710176009805d21e23dd42ea874f01ae018c57e405d8026204c2ea874f0ba62bf401f8af88087004c15a8b21162e2c8c0318dfb00262c8415a8b2301ae00fc2628b12800300041c880010222010c3d6806104d20dbc02e860919f2093c170843f01b60fc4970829d226a36c46c281271d950186021805d0002044409f86f503f2066c052874b07360e4467c80610f0e16cc38c847280c3004c0008043027e04443a5839b0b16017430486f503f2066c1608cf905c2))) (q (q (ReplayFast.packedGroup 6 0x2c82143c01315d5097e0098b7484ab004c5d8423b80262e7a11cc013177d08c60098b84845f004c342421f802e0efa108c0170ee5083600987b48407004c5d441db802e20ca0ecc0170ed5073e00b87688387005c41a417d80262c1a05dc013169d015e2cd80dd031208143568056815f1e441e74019802e0f84174865501aa1582001c2b500062d6c0578003175600645d180010cbe05f45be91710176438c5718ba50d0e272464c8f02836f01cc0c480dd07da0032057c00316b6004c00b8003172e2ea45d58019163200040578a6b24322df440984bb139e2734915800f192e2d1c42a8c4d0836048e0a380dd82ea06248be934107a609b418480710a2a0c1c00640af8026005c0018bab175200645d18b970002173c40989cd192e375458c89cf001e2d1c5f68ae30e9a166c2f18a3301ba02bc0dd8805100e1cbc59880f307d60d4a06ec013002e2eac5d48ba3139a325c6ea89cf19c21abc4d58a3328862e9452a80d710a2214c16386cb0d2206dc8a440af8026005c0018b97175200645d18b19000216bc670811d001e2d1c0ba8189037645f45989359129219ac1448013002e2ea435789cd13ae325c5f689871baa08a40c2888510e2452445488d320b6194c0f08dbd1a6202bc06e85990c3a11e46fc83090226048c1e941bb82ea06249b74003856a00649998749000505d633387990f2505be343855e824306241e99067040a03fe2b480578a26157a001c12100ae00645d981c30032015c00189f31a4a131a001c017000216bc00c80571636000c0dd862122e2003c5a4880901fe280c0818b3321a22fbc2634103871e10b40b784c9137103fe00b80010b5e006402b8b1b0006178c6708d9b146e2e649e086af0fde06ec08e905b001e1d3c372893d11ca1c9c4db88d91356084412f810302ea03fc2634103802e20143c48771091211aa07fc01713ae261c4e68bed169228dc393892111621fbc404810312be31ec5d6841b085206241a980b501fe166430e847911fe0c2408983d307b63a220ddc0010b5e006402b8b1b00062e640dd81c3939e131a0ddc0170c4245c42f18a3719c2047400793c10d5e366c5a4873703762524385870d10660c8c32580cb1ca506ee51b82e700622ccc23c838f085a26e2001c017146e2e649118a6b16fe204c4e789cd13ae34946868ce1023a325c4c38ed32782366c50187370dca0a9c0dd8805101216544be81d700060c7c4b784a10a3e20c438e41bb802e016c64b8869269d04a62b4855e80af0ad402b412388363762085c4bf0061015e3a4805700322d7202bc7490246015c17081210032000458d810b139e003c5a480730cbe1dbc0c491350c86003478a869d0a1a3d3a085c001021604a20a8c013000218ac2c5824f19f213bc2f085712196054426d412382460696000817d8cbe1a6c87141238e92015c1708121003200042d78a3716362ecc5d681290246273a094c0190832204a091c01701ae1b1c67089ab1b362954782828d1de2148c3db8c328243004c00c92c2821713848c38cf8817718ac12792bb2269005689a87f30fea160c00a4057a2e2006615a8018806f2d041948b2a8033004c00b803701762e845238bab177e015c00081210466144415485fd0246035c5dc8b3b170e0e944e789cd13ae173477586f705ce33845f68d1507ce0fa476d89491c36165c32980190dca2bb42b2891f10ce0514364842b05620ab40e140bb8026005c000865f006e2efc0b58b870242144408580bb01ae2bb497f8a5a82433dd401bc12116b605f40908057034a06ec000801700e616bc2fe8a6b1026273c0078b3d02521f2410680370f0e3b047758307044e04ec1ed936c806f08e43e480730c5e10e401b8c83060e190c0708be9019104a600b8a6b1026273c6708d9b13ae261c4e6805b1a1a035c52a8eeb07d2287c5aa8b5916be04a49e086f70e3a051437241bb837602ee00080730cbe1dbc315858b035e1a7405d41bb80024bfc315858b0376363c0d786870d421a7497c87410f0e469c06b41af8cbe01cc0d786ea837718ac2c590290cbe087c071857b0d42443437541a5824212320bec12116b6048494c40a38efe028c3fa82b905c504963e4947e8243015c000812102fa17f40098017024a2e5c7348b31175228cc3958b7d243229ac14f84bb102606ec4e789cd13ae34947758ce1192e2fb402d87e3130e0da476983e71b7a34840fd87d50ca60dcc2ad90a882fb048402b81a5000217f400b812514d6204c4e78ce11b3605f49e0801714d6204c4e78ce1001e06ec41a83e91cd2167439386e507b6275c4c38d15139a016c5f68c97046600640e78f3703f61b3c43b81030d1e345c428841b0f6e156c8548b4117020174760820d0fb1073e00b851b15aa215450186c911b905f600b812514d6204c4e78ce1001e06ec41a8dbd1b3627345f68c9713563434734859d000216bc5978b7b051a3104291852d1cd22cbc1738ae1182e03dc0be835321862e6a0ddc01714d6204c4e68c971cd2010c5a28b4125de3a145928dfd047634820d2c121024a00042fe8017002639a453592251026273464b8bed00b621443db8013170a2ce457581d9087a3dea0bec0170dee30cc38e87710f7a05de0eb834c824b000432f810a8243004c00080570b5e04845d48aff007600145a380430bfa004c00b8b971752) (ReplayFast.packedGroup 6 0x48e3a6817c821b1abc5d68b3300331b2c16380190dc903363ca80cd1cbe0c22061c25509be3c0c15340678006030c5918289162e019c58984bb1f32400206ecb0b16360a245868e85251e107c43e88ef0eb2264c04d820b04c1019e0338002819b1e544078ebf028d030e001806714d6204c4e7811d208a12dc6ab8725101e342c0e982e5060e0c8c0658a50816f1b2c37240679fce0aec02ccd0b0aba199c03840099aae272c685813b26dd000e15a8059000604cc1c880090006000401d80b7027a019c06e40b7800639a417f810d018608aa03ecdcd01990166001839100060a340cd8133027e01f417f863b027a002400081110e960e6c02c80b680fb00240008003022204fc315874b073604cc0cd8123027a0e44180862b00f9048e2c5828d001e27c41c8824f19f20e3c3db82c105721a1c20d81690dd10436001828d0336003c48180fba5f6050a061c00101860022049c0930f9a204206ec0030012069411580010cbe01cc0cd82e11cd20bfc06e813d0ede3b5481e8f2d0ff608342c18293040a0b543a040dd85ce0a34007841f1206305c0a140b7834a000432f80b721c633e40a881ad0d3a12a42598071040a0a6a066c2e1071e3b2c125836b08de0fc40869164814710b46d640678f920b8442687fb01f63b0202cc65f036d002615a800300120e42008cc0d014500260018011045614fc0998399033604441468397000216bc02c8009027a0584091837f0a2e019c4f989f1132a33844d5852707d64f0435783db00be1b9449981450e3a033417f82e70b321282066c0010b5e10b418083d104a62adc15440678006000414683990266004429f822b03360164004813d02c2048c28b837f02220e5c2d784030b660b043db87bd019a27944f3899511f2161406e82ff05ce0bcc1a2805710f221d404085950b2e229c4a188ed10de075c033871d063e444c1f383e905524f5c80484e881bb04f41a082cf02e6124429e40cd826614fc1608001051a0e641158009027a066c0b0812306fe0e5c352807305e63a3417f4059845614fc099839902220a341cb85af027e1bd402c80a106fe00948168e4f13e627c43298655132a33844d5852707d630cc372805f028a24cc827405980b204f437a822b0a7e04cc1cc828d072e16bc09187910f1e1c5c06689f313e223e471c8ce10d5e1fbc456817705fe0b9c19083230b1a4f5ca2d80dc82ef040c09e4059845614fc0998399051a0e5c174800f12d227c42e6829f0b660b043448731028601ec4f285f50a8223e402c81d718890586021828c801304cc0cd828d0012001473482fe8247048c6de864b036d048e4ef8c97019b0a7c20d80cc820701cc0dd40cd8aaa048a008c00300020444008845a80af176443b84250571006618286a505820ae43478160802304cc1cc819b051a16bc39586f50e960e6c310801901420dfc0128011074e015c4f289e713be26542c28c970ae230cc2e68f0320ee30f4348871d03ba05da02bc3a70bc60a341cb83eb27821abc3f0805f0e4e23b449d805713e627c44ce89ab0ae230cc8048d290aa6120c26140578b9a3c0c83b86910206221421282fe8033050c0cd801900ae00460a1874b07360b8437a819b051a0e5c09e847f05d22afc06689e511f20d1462281d303ae18ec17f838f0496086c2f185af002215a423c86368c77003c48184630e6621f231bd3c5248a3b2a227c28d001e27c42ac800908364f1417f4019851a0e5c00c80570279101618090cd0c8a154200cc78f0f22003c00c89f1015e173479a8893110a1f0c15c4017802e113a1eac01707a90eee00b83ba82cf005c0b341b3802e06ca198c01706610f7e00b84048637005c18d423d802e0f7a11bc0170479004e00982368687005c1a1431d802e0c72317c0130d85188e009862283f7005c0fd418f802e063a1a5c017069517e600b85f88c5b005c516454d8026153230ec0171855091e00b82468a4f004c2934525802e1492309c0171441182600b8e4a8bf7005c52a4249802e092204dc017013517b600b93908bcb004c8d145e1802e43422eac0171881173e00b91328157005c05545cd802e37522e2c01710d116fe0098a868237005c08d45bb802e20f22dcc0171d6116de00986768b67005c50145b180264a4a2d4c0131d65166600b8eda8aff004c719427d802e09f2120c013048115ee009944e8823005c2084561802e15822a0c0170a8115c600b93088acf005c62e45658026508a2adc0171035155600b8c4c8a53004ca064449802e1122290c0171cf1147e00b8dd686c3005c1b044e18026399a26fc0132449136e0099258898f004c98344c580264bda221c013088512fe00992a4895f004c96b448f80263802243c017260111ee00b895e88e7005c486446b80262a4a230c0171ced10f600b9108886b005c6824429802e37b21f6c0171431061600b818482f7005c0bd43eb802e366a1e7c0171dd50f1e00990ca877f005c81143b3802e21fa1d2c0171a2d0e8600b8cd4870b005c28f4373802e1b721b4c017128d0d1600b8952864f005c4954321802e252218ac0171ea50c4e00b8ed28623004c4e84305802e3cda179c0171da10bc600b8d2085c7005c46042db8026290a160c01710a10ae600b88528553005c3b842a780262eda14fc01710a90a760098b38851b004c16042898026)) (q (ReplayFast.packedGroup 6 0x1e541cc828d0c9e0e5c38480dd045614fc2c780ab13e627dc1b98e2b0426261c17582ed10f6031404b407f87320a34327813f0336000c09e843b05d20f8400784f113ca279c2b089f103a616140698f350b9a24441bf80250dfa41dc1df8421046d002e03380030e12002c5d98b7704722e8452385a9164618a47988dfb16a2273c4e689d716ca329c67089ab1ce22fb44c385b706ea0a2c1ed8209011a2ee437e8a1512ea247c49e88ab0b22029459d820b069e276c0c1842b00fe1eec12c851e811b1d644f0852b0a5e1b4c2e186870b1a013a005c00b16b2019c005808d00aa2d4c05b848c825b0c042d0828f0e820c4422083d2816f204c001870900c62c3c4e78ce10c9e0dd414589cd192e275c4c383850c5a329c67889ab074e39c41048b5d012a2d7c93486fd0f7202da04ac9cf194e1d644f0852f2066172a046cb5900aa204c4e78ce1161e00c4246864f090d00c612f800f167d002e033800300160e9c1228095242a204c4e789d5139a329c670899f192e016c18c808d17322c5c11d8b7b1bde0d846e885bb01862cbc08085ad17361bf43658975063a1cdc8aa803082031e5405540c39026273402d8c970b8a273c6708361023a08a4208868d046902ae21680aa811b019c04a92151026273464b800b048a0e9c17080030e12040404680c3007e026c589408da42a204c4e78ca70632275c4c389cd00b62fb464b8ce10eb21e5409682550462137c235829d011a16cc1a4827c825b06243278375047a0f6c34390710d6e013a080c0670016091404a92151026273c653831913ae261c4e68c9719c2000c21681010186193c031803f06ea0a2c5898b8107b60fa4163933500be067c4444101885a273464b8795015700e40c487b726de4c64160850d0d6e05ba04ac067012a27cc692812c812b002c0338245012a02ac5cd85ad145e08ec58b8b99068e3a5c0c380551026273c4ea89d719c2267c68a836106f21b2c3f786e5119a069c0808b2f05ce08a44ba88bf025f22ac1058d28820343345708c21272d02ae122809504762c5c5cc80030f2a015440989cd192e2fb406e8b2f045217542f185a3031202ac20d80390f9e15a41478101009d00e60c493190efe1df421c846504e6144c1f9803881bb1e54150842d080a02949e2830b21ca09e48be40958bc60b8400187090c2e204c4e789d5139a267c64b8bed01ba0b6c14482550b9a025415386fd1e0641dc348841b021a0a7417385e106620c8443a8d290b2224ec261410d8b46101405293c5115e45f204ac9d7130e273464b86170f2a168c0c480950d0e013c32181018abe14e48be4095858208f43db864b012a1dfa06ec9d7130e273464b89d5133e273c6708ca70c2e178c1d382e11d1e193c67885a30f0e18b41ba8385047a0f6c1458687009e029404d8b1d16162c6c37e9077058e08a4198897110ea34a40ab893b185a172a04dc9cf19c23a3c32783750516185c4e68c9713ae261c1c2862d194e33c44d58e710412043404d86fd0f7241dc05bc975003202dc1678591127a0ab428f409b8c2e33c432789e1166a14bc6fc82290b960364448404f8312157c28a851306120852005c067009e002c90a88130102026c5888289016b00fc589409ba42a204c4e6805b192e0ba40a882550462137c12f8fc105821cd421e4081967e02ec01f8b40809f2c5c11d81511689002e03380030e12013c0058a1316220a2458d8b0d163a37ec327861700c6273c4e68d251102142c3c58ce1192e1a3c621889320ed002e04d815104aa0a9c12f86171026273c4e689d7023a325c68a85cd1e6a319c83b808110e221e425f88d7116a222c005409b967e131405d845914362d245a58dfb0c5a1bf44e789d5139a063c6538ce1133e325c34780b7260a41dc49a887704120ac419d8320809f000c03387090eb21e540278a1316220a2458d8b0d0bd237ec3278063139e27344eb862d194e33844898c9717da261c62193050b9a319c1ed83e3010221c44f088ed118a14bc6fc80dd0b86067c4048593266a04bc20d8ecb043e094c872404f80061e5438480b505d2054412a825f0c2e204c4e789cd13ae04744898c9717da34542e68f3518ce0204438887911ae231445a888b0136002e119804f0015026e14e84bf11de2f8c836809a80170ba42f1823306820a1c88083b71c7a0f74080800b03c1054600789cf025b015440940b580062cfc26284591bf63e5c4e78499194e172c06c8ad680cf019c001819b016a0014096813c816b0e44119813f073204cc1cb828d0e12054405a822b019a0dfc81689f119c21abc16386cb0e4e268c3ab40b582a20e9c09f8399072e0a342d785e30c620bfc7cc82e706fe00b401286fd02ee27cc4f88e39068a33844d586af058e1b2c05b81d9039e017c47284892012233c05a835282ef1bf417385cd060a41dc02b842510e202dc4f289e711f20d142c2905b03b20d3414083e7063d02de35782c7016d00664e789cd19c2325c357801882a304fc1cc828d027a003c4f88151045605868168f9906fd054609e828d001e27c479a813f0b9a0f843ce85af0bc605441bf802d004a1bf483b8abf08c6106c21089e505fe050c43a88f9068a4f142da8479119d05462cd87951f2e3afc72f84b9089e0a9434383070cf5019e0018067000a43b4096c4b700e604b47f8414584aa) (ReplayFast.packedGroup 6 0x162c0528ca719c202045098b1116362c345898193055618342f689cd192e016c2e28c67046a09fc285818d163a001c0d586a10ddd02060078080814b273c0194081a45e2d2450d8b41167e0aac30680c3139a2c9464b80a52706020474b850705c233e41c7841b048102962c58795000e1c8c0d586a1086e50fc04dc18d0ddd0256046848d011a2c3c04a80050c4a168c34d84ed0bfe1804330866507ea395c2af4095811a008c04a809b16ba1d3457b919b15a1026e0468023012a000c00285a3013602945ae863b164d02962c58795234e189409581a1226a07d204dcb3f23362b5a04ac005139e338424d9302811b001401880028103273c00790ec80631a6c9c580310cca342a018c69b271606646084023800a0274001401981f60bfa00ac2e10a0e45f41688d0b035a06e40de400b83723b2c23a40078f2a0052002c00b0722002c1468399011a07e432781330336000c0038019000a04f4040808f005a08ac90a853f1d1e163c4f289df13d238ac1098c97130e41d42e285b307750066146839903f2193c0cd839700061c2404d802d1d1e27944f48e2b130e0064194806b05fe08ac90a82e70a423a646e089ec8033066c14687b108fd002e00c800b16b100660058b6500161234003808d00aa204c4e78019001600c40118b53006f00fc5aa40238b4622342d180b714c21ac4011401980162d94003800b011a123402a8813139e000c384803100322c3c02a8813139e00c401b80950b3a03fc0808b5e812b015440989cd00b6325c4e78ce11a8a0c045e680d31daa3b3c1ba81411a5500de40989cf19c21abc4e68c0d020a167432783fb07ce0dd200cc055196a168c56785690e823a340a086430abe192c29c822f02922c3c4e78ce11b7a0dd4145859d16a60254593801916bd00c66708487161e193c018400b80162e84517823b162e000c003808d00aa2dac40989cf139a33840078c9717da016c1b08b45006e02040478b9b16f637bc36585c5046a07ec0528b2e804705040ae80230c7100de11d80551026273c0078b4516d633841b089cd17da325c517809b06522e6c0358b2f0d962dec6f781fb088d002e005828904720b6c0018007011a097c02a8813139e273464b805b006e001405d8081011e0a9c11884df0b6211ac2dd82f10b66171443c82cf05ce187407c859910dd00de02a8813139a016c5f68c97139e097c11c82db01360a9c01b8061017607ec173806b046216c4235859907be1874362406b959e15a4035403784be00dc1ea8230806f168c1268e690539002e0018007006e002c040808d00aa204c4e78ce1011e02d45bb85a916462ee46cb8da906ea076c3c5831705160cac19040b580aa204c06e80b51621037602a8813023603742ce80ff020318b4080411b96e200fc5c04101803213dc0c740ffa67a006498940dd80aa204c4e6805b192e273c6708301085a034c1ba83db23ae0f440a08d511daa12443a0873d09aa088a069c64f2626131c51184bb0d160bc43db86a50e7a060c78d40a5885a3a3435b8ed900f2272c9b7408f996a134c1028531011e1ac403540818f921e54226400b811a00dc0028003000e49ac7928459167e131450d881300c6019c4eb80810f0e002c4c385a30bce29840848f7080cf1b9c4f18910806f000c003808d00aa204c4e789cd13ae329c6708bed00b6261c01b8b770b522c8c2888cdf06ea076c73883e704122ee45a887870f160ca416b8b3b00ce291c6cb8b8702f218742cc83ae80cf179c03540378006015440989d7130e273464b82e10136019c1d38329048a16743278063007e1e1c16b823d0d0e01ac5c0803700322c4a035ccb50b4608143a081410abe190c0358539045d019e40989cf19c202945868c431cd2019a052c9cf023a31e4734800a81371f243ca844d038e2442046c003019e001a033c813139a325c4e78ce10b3a002c5868b0b163a3cd45f1850b058e2052005c9cf001e2c9400c8b4a800f000c033800b000a001c0cd8133072207e41cc828d0c9e0e6c09f8055011a0dfc01680250dfa3a3c47b89e513ce277c715899d0b0a325c83085710b9a40b478182ad0d220b3c10082e7077d02361cc828d0c9e04f41cb8709013627cc4f889f71c56338473889871d1e0dd41ed83e70119026e09e879507320a34327870902020bfc173809b04560d0c06e8dfc8137168c0c4809b07e645f421c850d0f9e04a204dc5a3014a013c16c8568800f001c5b2800b0302019c005800701e2001404d8144816f06242d185a101fe04b204dc617016e2cf2003c00b04c6002c0c0800b028a019c005800501e2185c409800300c6072400389cf19c2193c1ba83db0516185c6538cf113ae261c08e87090d5e023404d8bad1602285457280d9057a28a204dc7090136273c670864f06ea0f6c30b8ca70146278c7e985cb00ff03643a68ad08017019c0058133072207e41cc828d0c9e04fc0cd800300aa01fc1d380d306fe00b401286fd1d1e23dc4f289e713be161464b81d9039e17346fe8f03055a13ec11586870d220b3c44285a30abe1904173893f027613841df80710a3a1402069c2e107320a3432783970e121e5404b82ff05ce034c115853f06860dcc16080dd88361edc01c40d38f2a168c05283db22fa046c3c981d30a8502962d18189009e41c43568569152e08143e782cc812f)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec1be839b0722008c00781f901b2193c7088fb512b604f464b8097205a0dfa007c13f02660a340178ce11356003c09e80cd06fe028401281c30ae20f6c9ad402f84560e6409989f102c1008e0cd8003027e09a400081110dea16bc1c88397051a008c09e810306fe028481689f119c20c6c187852680471bd4174800f07c215044c189f1053e0b8c44b8689125e2794025899511f20d142cb886b03ae1c7419280d5015d0026001801f00122c6c5918749163205fc5898b17004612dc7cb9445000606fc25b8f97058a40b44f889ab13e62674017830700b100be37e904500060dbc13482e1012a41cc528802f097a139c77b8738805f12dc6ab87871a16073c8e980e080472c4c58b918b0512284c5358193071a0a8c3278881094a084c6118dfc8013007c535800302fe0e0401a8add15c22bb4572868b000609a41c08a0b050e008c162902d13e627c41098ce10c5e1abc36582c70e6e00bc004858f054500be3cf810b0bdd008e34580030702282c143870904d21e546ab82a3005e193c1b985b30156019c2f8401f803e01241c8819b000609a40a1837d00460e6a024c01f000609a40bf81bf004706942c5862519f2020406d871f09dd007e011804900060dbc134819b02860df41cd839105c202542d38399051a02342f8837103f2193c00f81d30496086c2b480810c0e042408387410a1e0052024c0230002066c001814307220df41cd82690102188465485690c8a038c04283070321008e024800304d205fc0df808d0b460dbc17080950102008c0848107002a143c0758740812b085c0f240238b46008c2b7408d885a0432040c4c9099a3b2c9e24067801e27c44c1872d02f60eea024c7a3006b000c1c08698804705fc1348abb00923d245864003856a000a00ccd0b077900562648f50800b06ac2c586a71d35000e0028003002a008c00c806907210066011819b000600540028019051a04f41f082e902d6033c11581f900ce192c01a814280cf1a841a883908033008c0cd80151daa0a3409e800f120604cc69f822b23560062011c003002a0014011806702821a84048800302d6162c067843f1026273c6538ce10102192c3308665031a15941ba8d0b07b6332c35b855f011a01440928ac30a31023616e81ef154a41a2040c1410d421dbc2bc84951396306c3ca812480ff087473640679daa162c03f808100cd01fe65c808c80cf162c76a809500a22b0c4e5806714da01c409d822700fe190a04aced5012a1d0416b88190f2a342c3d48336812b114434e82c90432045a046ccad0d6d0206536818c80ff1a7428c406982d601a40d586a10862050427e819d06120c0408740699daa01fc0d6806880ff3b5401c80699a161fcc3fa85891c4100e633283f303720a42011c02304722c8c5a8800f139e01a479d8b8680470054002803902d62c3c5898b0d0006008c58e8ad30c2a27244e789cd194e3384067805b192e0a242858b1314262c440c98dd10b7617b42e2823511261efc74b4039802a001401c848d00d2001400a80390006033c05a4069800a05ac00a4039800600b62c58cb91a761d040d586a10dde19940c68d0b0a65008e3738795041e03f200ac07f0722008c03f813f0266066c0408005000600e4012801503f20e6c018822b0b1e00e41bf86fd005a0a34384858b02860144046890312d2266c04a82ff014613cc25e8068814712d4255917d26de028c09d931b044501a62168301087e01a204ac2e70fbd02362c786fd194e26ac4ba905d20ea073c17582ed0a5a11f4324407f81020014001807f16ca2ecc01c80151e1101fe0408005000601fc5878b1b0072005439d407f81020e9c011807f011a02545ae848d16a6287c5aa861116be163c6e882ab0dfa1ee41d989cf13aa273421e8ce1133e325c02d82eb05da0d84365831d0dca072c694409580fe2d7403f848d004601fc5a9809523362b6204ac023010201fc0468b53015a273464b908f139e33841b08bed13aa267c50f8b2716be49a417381fb06f21b2c4ba88bf025e1b92046c0050006020403f808d004602545a940b785560f0a04ac43f1026273c6538b5515b2111482e408d8f2a062434d85a30c86157c32586610cca063428a843904da0c243db80f507b20f6c20d8e93054a110a03fc081004600140018709007201fc51b8255175a2dbc0188b7f0b1e374430682ab139e27346538ce11356325c02d85bb06c21b2c2e286e500be08d42ec89331d2e0ab4572905d187e128c381821080ff02040018005007200540918003000a020401c80150046023421f83a70f4a1c240528ca7135601fc3a68813139a325c3d283190e264c9c57c908b16061a543498e970186171c37e82cf187e0ab410840398f2a0624196820500724c6489a86b70ede19841cf818c802b141c00a917d0cca342c0a6408180460014001808117662c8c5a88b6516ee08e41f080310136365c5dc86fd1ffa1b02040c023000a000c040819b03f204f404a8390800f0b841f88006812b0a341f0813f0062026c115837f0b1e1bf43d886c08103025401180050102123458780b5967a003c05240818d8e000c04082db0512095412f85b101760ba404d84db054e1bf49e7836912b623d42c28d030e9a05f467c878703b2073c12b85650a460d6204dc58b0f2a001c60881ab0d420b7c04d40818006) (ReplayFast.packedGroup 6 0xf6c8cc83cf0b0e1e1c06b87c90fe5011e00082f907121aec06780751cfa32e40fb8295120100ce00285fd14d6204c4eb8d15103a273464b89cf19c2033c5768ad715c62b8456e8003277a4f0462183c909761b942ec8ae6800b0ad40028049091900160248b6500922d7402480d31b1e026405780050f06273401940058002034c0578099009200144bf80d50f6e313c4f98e391a4a02dc02340d580021e542329163101e281435b40af8092034c6c78099015e1e0c4e6804910262d4c30d8ad8815f0004057804901a6363c04c80050f2a25fc06a89f31c72349402388130e9a186c56840d58d36168c2f186c7189e0c541d287b70f8611943bf877d10e6143428981730e8209c4133818d0cf601c2069c04916ba0124002874d103e0002057c04901322d743a68af50092001402a8813139e33841248787013b33dc0004099800a02740248b6500922d740028049013229ac40989cd192e123c3dc8f9916bd02661b88004809300140248098814b168c01f40998002095427f8122809300040248bb3000a13fc78440858632288a024c001000a13fc04c80af00921b1c04e809b0b16029467080cd087e204c4e689d7192e2fb40428d15008e374440e80090b76034c3d593271a161d3433294050d0e1202024c001000a13fc5358813139a325c5f680d5018600a4024874d0e6621f457840d5800213fc05a84b7005201247cb874d264d034e74b8be31126142c59a406d80020e2403681ad0cca38fc0dc8eca81a3152430185de81870e34028835b000201441c4919914ca0e7425584f90ac6030c39040cd80020e2420a8502813300042d180af000a1c2427f803101a60dc402a8813139e27344eb8ca719c2325c5f68d15130e011c40e800901aa03b406681811e6a018c3278375070a03441bc852f01322b9c08985ca81a30f8c37289e1036a176474b40cd80021e541698f9713961c8c255915d019a07ac06f80d081ab23bca3e874d1665034e0188014808f2dbc023941a819b00047dd8070802b00041c484ff0b4610540288a7b0956132400a89cb0e4213cc287919901871fc448040b580020be41c48f7d1ca902be00280ab80022d243a684ff15e500fe71a8000800b00145ad9333000b0164002803f01562eac5a38b7d1662025c57140aba1ea00fc002874916922ccc5bf8ae5012f27245f792fa810b02145954095800218ac0584049a446120201fc001000a0e240248ba317562d1c5be8a33012a2db4155803f0c1a163c4e789cd172e338464b800918ce111c13f83e30a1606340e18ba5137e1e1c04b8e3f00e23b2c34e9404812f0634286877d077244d204ac00107120be47be8049012a45c4315859e812b00bc519800516fa2d1c5d58ba3172e29ac90c84bb10261edc3e087c3245627346928ec1192e0c4c44080030ca6452413f8426809300041c48005081e1d2451b8bb316fe01245b782ab1ba200fc306858f139e27345cc8ce1192e10d49de80091126111c14f82b90f7e1a1c5d689bf090a1bbca0281ab15410126000838905f23df45bf807322e20b8465f858700de14745728419015227245cc9223139e273469284bb0626338464b87b7277a000c2d987f718f61e642fc40098cb20f941ba400580b2001402485e300121b1c04a8bab168e2cc45b68097010a273204bd3df1025021620f82ef192e2fb40428aca812b43d400486c7000a01242f18749012e204c04a89cc812f2dbc30d8ae4812b2d24599841f05de325c5f68481010b17841d28084801300bc002804900aa204c4e789cd13ae338464b8bed130e02545d18bab172e2d1c5198b31259e2db490b8c67060a1734177887d11de1ee41ba815311be002204ad0f500921d2451b8096800b00145ad9333000b0254024800107120be48b886450c4a020400284f506be1812053c001137e0e241f887870c6a035a051c0010b4618940d093950bfd025602c917127ba000417c80490c8a0b8402a808124fe204c4eb8d15103a273c6708049012e2e5c5b6921700c617ec2d185690f0e181c0848094812f204c4eb8987139a325c4e78ce1194e27643a48b4917322dbc9de80630c9e310c79a838527821c9c37287150e2e1c2c44286890b860ae440488ab055e0acc44c4095a26a35fa046c5130ae902160c2887280fb00040f681e3227e12b2024d17127ba00040248077839a019e33388fc80b30954025c749040501268b893dd006b000431082f90c8a02041da402f861a0002011c169083623da00fccf11445004e595803f1651003e07687a0801303bc23940078ede0c0c3a040038d2a108c2ac4001800600040bf83908003001c0018001014e09a2003c003000209a473481be80030ad4001826906de0024003819b02860df41cd839105c200042838cf91a1609040d68ecb02b211da000c009000e007c000819b0006050c1c8837d07360b84127862b001e197c093400f80060dbc13482e107e201f2003c009000609a41b7800f16462c6c0df817f05c200d40038507058a00bc001836f04d205fc0df82e10a0e008c4f88cf90f0e342c1208013035a114c76540358f46003e004800307022b9457680031e9205fc170826906de003c0038507058a008c31789f1005f41dc20d824119f1008e2168076801f000c1c083628013007c001826900120a340cd8133027e0e64115853f0286)) (q (ReplayFast.packedGroup 6 0x15b400f89df057e17ea00fc4eb192e389403e89e51c5649fc00f80011352266464b85e31e6a3a5c20d8421112e26e41b28879127e11e40fe893909861ce45d68b6f0a3e0ec412e88b7064d02ae000807705c21fdc2ba83c70a76143c31393c725b1023640482f705ea0a647d085c3023e12740e2854e80fb035c62185fb038616a432793130ca60f8c79a8a2300f901de3e6808c80cb000c0328f7900aa019e03b800080cb000c1b7800105f201540338f7d233248cc038829512021ab49224005815609ba001c2b5000612340018065000a033c12f80bb015e05f41438931139a325c11c802d047602dc14e8c9117c61b3411840b7805a02bc06780b701850196001848d0006019405d800504be036c204816b0af608c421e82ef053a39a41b340db84be080c11c80551026273c4e689d7130e036c14e80dd0055036e64b823b040608e416d834101a615ec05b823109be0bc42dd81b280fb1b94449807c80cb000400280650116000c101874f02f9019600180bb000a036c67c806481b708e406d829d0c4631b43438dbf09bd036e039803e8193124c00040b388360a7c20340af89fe000203ec5d90571012600085a30f921afc66e898480531ca4000401b80020e2430c8e348023000435b81e32021000e15a80010036001402480030f0e135c40989cf19c2076c00880af16bd0046000801b000a012426b8813139a2fb40148b271b1e43c486183548007000400d80050092135c40989cd192e00a403e83a300a20044092858b02d6000c5b289cb012e2b0c20a831500e2063409c8687183615e204bcfbb0001000e06b8813139e2d7c670800303b501f600080490036001404b878700fa135c40989cf16be338405781da80fb0004024801b0052363c002872b0eb243c428884d700fa204c62789cd164e2fb41aa82b308f60bcc3398b66812f0004024801b000a33dc04b80d709ae204c4e78b5f19c22f5c057c0010036001402484d7002205ac00140978022162c0028aa505ba1f24770877e80930014008801b00520124000858b0c5640a48b180730cbe19d404a85d70152079c1d181af0966105c88b86a1052e3f6a024c0050022006c024407d803627cc69285c110250126000858b0c5640a48b180730cbe06bc33a80950d4201f405482191daa074416e82930fe900a6000801b0022162c002807500a200a43558fbb13962b0c29b8cb900e214640c686a1026900a6000801b000a004401484d71026273c67085a50092035c5eb8b5f00072d941e7815b1026273c6538085139a325c4d58b3d07c62d545a980030b1e08d42d987bf04b6091a024c001215e089429b8e9d0996011417c86b70d421ae40928643019205b4760402980ea18ac02883930c56162c32f81af012a1a84656401b80020014008802909ae162c40989cf19c2012427f80511586025c3c381db0c9600047dd89cb00e206b41dc81b91daa006a04bc0011f76272c0389199073a06b481e872303d60ccc098818d02e101260008005002200a426b8813139e338420480d70bf60f3c32583db006601441dc80479daa40f477883c705b20b7c03887410a8a15f2019c001049e09941d64029800200ec0458cf8802700041c485371396133a008c2b50026004401980010052004c008800509a234fc3a187b703fa135c5938813139a325c5f68c4f19762d42014c013002200a4019cb6514d6204c4e68c970c3e0c52014c5fd000900460008013000a00a40198a6b1026273c4e68ca719c2325c12487870022501c22587211f7612647ef921d09ba377c24740118f920042019c0010052004c00284d121e2382c26b85a71026273c670940704922f343c38a071d4d00a60098005019e17f45358813139e27344eb8ce1192e34544c38033103a00a45eb80d703862d7c0ad8b3d07c62d945ac861f091e194c2d987bd12dd00a600087c9181a42bc74e8c7f044a132c8e281470112138c26e85dc80270004002804701b6015440989cf139a275c6708c9717da016c68a881d01c2012404c80af09fe02cc0098029012e2e842ad8b7680530bbc5c38b7b25be2e0401480f30bb2184a009c013167502ce3e486e70f2a3e5c059874509ba1fca057c813139e02bc04b8ba117562cec5bb85a91b2e0f0204bc0970027004c59740e18002011c00280db00aa134487880e11a7e13fc65a89cb0e864d148759199229a1fb42d183d681c3204c4e78ce1000a17ec2df84c5267a03762d1824c81b7000417c80b701b2475406140d9800202dc1c682f907121aec03a8051072602e4319407580ea0002069c00105f20e2435d8e9d197214dc26580450c6502de00082f907121aec2688bcf000232d424b4047800a033c02385fd14d6204c4e789cd13ae33844d58c9717da016c68a881d0092026405780b701ee0bbc04b8c1712f22e845d5841d18860a142fd80d71772194c0e186f70a160eac39381d90552155c44240b78002001406780470bfa29ac40989d71a2a20744e68c9717da016c0248099130e273c6708b3b165e2cc428d93bd00524f0462185b312de1ef41fe86a30e9e2bc2057ca6b102627345f68c97139e33845c38b7b16fa2cac61493bd1e6a4f04621841f0bc21c9c1d2888481332bb45708ad519222b72024cb5115ae4bbc5928b410582389c7bd87b7097a32842f540478002033c2fe8a6b008e) (ReplayFast.packedGroup 6 0x754321405d81c21adc13a90711dfe18fc5388204800f000c0b1805d0f0e076c325864f04d6001c6f7868725be15fc61b8ae0826b059400140b7800602dc09a417f87260812027c0030026013a0b6c14108a216ac92684cb0445055600180e1011605b209ac0eb00e605d40c48113026a36ec0bf40b381c2055421885da809f000c21f80bb01c200440c4804f23ae03ec34380b2812703fc1708471035a3b040494163885e09cc0b14027800602ec0ab80e1085a475c03c8027047e11ba05bc073000603ac05b812502ea0624089813100e20f4c07283071cfd062e3338307023a0344038416581d601cc407400182ca00020c3c36d000106163bb800083071214000417f8dc600020bdc469000105e60f4800082ef26140004083810600020b9c1b10001031e063800082e325fc000416f93160002058c0b100010086010800082db1a7c000402f805e22020b4c65b0001058e542800082c31bb4000415d85fa0002020c02f008105661ce800082af070400041558c1600020a9c2d3000105467308000829309ec00040df81be0002044c0890001051622580008273135c0004135a2160002045c08b000104c665f8000825f3904000412d8c4e000205cc0b9000102f605e800082570cbc000412987960002093c02f12e104969d78000824747bc0004121a51a000208fd25d0001047693d8000823720ec0004113a2360002087cd89000104367be800082171afc00041099bba0002083cd13000104165e580008207358c00041019ac2000207fc3ad000103f61c4800081cb039400040fb97ca000207cc2f9000103d6017838681e700bc0ef40ef867a0002076c339000103ae17d800081cf0fdc00040e387f20002070c3ef00010376200800081b70cd400040d386660002068c1f30001030e0f58000817f07c400040bb872a0002042c001010a1adc34b4099831a000417d8189010a026201bc03716b102de00082fb275e0624042818d01331adc00680070a1a0b0a046c81319c617ea042c00103120212037c0010006062404280010006062417d86b700de442c8338d131a3211542af81970ef614543bc80bb0871021613a907122361e64233407fa42e1d24257406f8002000c1ed911b0b0e000c0c487990a1a1e4c3f9855f0c961edc343898e8097000400183ef0026062401591d70539005e00082e107de335c2199286802700042d183ef05f60482001c2b500050016343829e8007000c009801d0026000c7bc8005002e00040198cf9049e46642a383b91da9005e00280af00de000c1b780ab071a005c3e4804a802f000c009803d016e355432792771e8a29ac06b85fb13ca277c4f48e2b0426325c4c38085017e005c04c86f706f602342908b2a809701fc02584cb1d39012e00082e10a6a4664025873d215e139412187f7067e037c760407f80020b8429a919900fe09441c9874100e206a41d640bb99b20002055c0010096022c05591990d3d02ae00081470b0e12cc33380d080df004c0018f790002000c002836f0096169c17084d10bfa01bc8b18acf196a4d1475285691ee2062c33f865d094e1424a23406f8002000c268836f0096169c17080ab197201bc0cb8fa9031619fc624865d223e47ec12192d48157169c0558f70816f0a741bd82868157134435686b100df3b54663404b9eda0002009c0050006004c03a88e0802700140378013000a000c1b7806f008b012c73485f700a200040698047012210dc3198e3f008a129c26585bc80df00140378e690156030c05580d9000902ae002806f00060dbc053c5f7028e00fa037c00500060dbc025c0150122298200ac00105f20552002c003000a0074002801511c2000a00ac0010d5200160008003000a0954143838302fa13fc0254005800a000c7bc8005019a45c2002c001000a0052011c00123324f0c1d6845705961ad2002c001000a008c27f927e80470004001836f09fe0b8405380ab049e33e43db806f0c96008a037c001049e1edc67c806d0a7601bc4c58ecb0d3a002a037c01107b63c144ef8c9701ce0b02036c06d00dd02ae001836f00c9002e000806d05c2002c03785050af203a472b86ed08ba334a037d3d50001001600280ab00020054002c06f000a02dc05a80c2816f45c4037c00109fe13ac00084ff24fe000400284ff00060dbc032838d016e057c05d850d00dd02ee34580dd13ca277c4f48e2b0426325c4c38dfd17f2193c36b406f80de1e642b58276816f000400284ff00060dbc032826f071a0b845359199017603744ef89e9192e261c06d83f5082613bc2bb85811d9602dc23640db80ca004417080db0c9613841178163041a157c343823c81bb035c2fd8e8f117a485a06dc0110002003432080790d0e1b7a05dc06501761454289800105f219142b584c10c6502ee0009199002202ec3a386ec8177000417c85e4816f067c36c86db0d164b7a032c00105f232fc333860f05c212cc2ef80b7066a092c10b8065011102de000860f05f232fc33384b30bbe11a4032c5090e8d0016032800501573de400140658002001400ac00309fe005201ecb2f06f62b8200ac69906f600f2002c005002a45c200fc5a30d5a3b92002c0650006007c002407d8002154431940358b021f343fb401f8002020427f82f90c8a0dbc2d180350ad2181c08487410a96160403b80ab0f6e))) (q (q (ReplayFast.packedGroup 6 0x4f400382ff0916005c0008003000a0e640fc864f02221bd40a18055003627cc4f889f71c5638e41a28ce1130e002474793c1277a006402f8715115625442e5820b078a153a00dc0010006193c20f81111e6a173415c87c30e6621d443b8951003227944f48e2b1c72261c43e8357022a04642e5849f0a9d0066000800302224f040008003000a044400493bd0dc9005e0008111027e1d4c00180050002001c24582ff027a0e640888133027e08cc033822b00f614fc6488541081627cc4f885971c7233849e093bd18861b943f08867121e082c43e835701ee03d2003c001027e04443a98001000e04f4000800500060e640fc864f027e044437a813300aa050c00b822b0a7e163c484802f068a156464483a90c11005e000800301fa03e41cc813f02221bd409985e3010219142b4807d0a96160403b837f014200942fd8e4f11ee2794348841b084226744dc8d8d10ea11e40fe893b0b91001e0008111027e1d4c07e8064800b00041cb4003851a000600080070919000600180010182001c07580050192006c14e80cf021e255c4eb854c800b000c00080c101c2001c1d3836704060184194800504be04e4019854d139a00ac025806a800f005c0038001012e272c03880030226007400c83a30256056200bc0070002025c4e58071002e0064028800301d61034034813b071a05fc07d401d800e00fc00040178002033c003c2b5003200042e9800701ae04d409c814b002e238403183cf011a1c141ed864b02d6010c0008003003a06440a08536803b000400186b70ede14da00bc019026a052c000800701ae174c028800301d6005c7bc8063032e1c1200bc003000203ac07e8cfd0d7602e2003c0190ba6000487880b70272001c4708017006e204a003c019016e052c0008139000606647bc881300ba001a00cc001000603ac00e8097017e02740cd817118761ea4071811d01d20064110835c8033000c00e8109000202743c3814501924e244e78ce103b6329c05f87a9023a03ac61d8121020a066c25580df17a6010400c8b52803b0ad401e80d70072000409a813900ea007404683cf0c960f6c0138b530087007404686572712275c68a881d139e26ac06b83cf02b600043958003074e2d6c56c8b2716aa2d7c09380f70b1e1bdc141861d113a0fb45ed82a88083000409c9389006e16fa013c00100ea000c2d184d1004e050468d403d807200042888c0d00dd00e600180e1000200cc05d8135008600e40ed89e513be084c64b804f00060384075810301da03a40c2403981760044000800300860ca412281390e560e9c32786570cb2485c99e8ae1007a28bc40983cf139e273409389ab00b60a0c003806b0a522dec6f786f7055203dc30e85f307da2f6a003c9cd00b6273c67080010006004c003402781d6419c0838d190c8500160aa8001856a0014001800104aa1d340be8109091900060138039026a03c44708005000603ac02c807f0082013400080ad087e204c4e78ca719c2020c0ed80ef02ba1e1c0c28efb0445010600180f1000a03ac0c080551bf6273c6538ce106ea076c1ed87871df60104041c00301d6032c07485cb030a3fda03fc0850005016600180f111c20014075864b0c9e060404c84ed087e204c4e78ca700320134077815d030a04ec1118d0b1df501362c580030226039c3d48fde8033000c276843f013203ac06580e90032063c0c2858d1ff1006606d80188073001409a81450072000c0b880bf004e03ac2c5801901de1c9406580e920ce041c02c87b3031a1fa402640598932009c09a84ed087e4e244e78ca716a61d742c685c68033000c07380e3003100e609a8055000a02fc013800301d64e244e78ca719c22d4c01c837507b603bc1e687248073009c09a9210804f04d40028027000603840758193006a342c0148efb029a1adc111818e806b06b401c4027800a04d406180270006042407880c703020154409864f139e329c67081db0f0e3bec00180e101d600d4020c15d01de088c0688122806b000c07080eb01d200d40c28102806b032c0698ff70b95009e0028003021203840b18153045a1e544e581291df601c40ac80b3026e1d0407d845f0069008625b802100e6062a010c0e51ca9005e04c8002800b4f748b88003000a027c00b4005a2e20b8405d800301c20164002802101ae01040138ef102de1edc20d82050ae615b493f88f700220afa020c00301c210b40b7402780b2001415b917100fe01542fd8ce302f1008602c8005056e45c400183a7012601fc02a802102be06640bc89cf194e338470f837503b614bc02040218026000a002d3dd22e2020c00180eb017604340978169028e02a400b81310b0e008404481a314d6009c0bc89cd192e03840918c8d0202067493f841b0009043e12f8287000603ac20680690462137c4b1403f807e000a034c0690005031e1b7811b000603ac070810901da3de4087911f25b2031a061c00301c203f4087816102360e2c67e403f81d600fc35b80c3044a382c61d816d0e7e038c76783d2806f00dc5a9419d8cce1424320419b817e02743e38d0b01ca04720ccc00301c21f940b0418b8316177a04cc09901ce0662049c16301c202ec049419981d606240ff8098824b106c1784083800604940b48157010600820cbc047032710c427e419181d60ffa0c7c0eb20ce) (ReplayFast.packedGroup 5 0x1624011400980020e44000800907360e6409e81330286002c17f8377001a42dc115400d8002050c1cd82ff06ee04f420f848b000e012400080030b360bfc3108ee701620e843258ce10bf5002e004800701fa029c00380fd002a02443e984d91c1a047c91d80890d5a007c28785d10af100260008391000e02ec0554007856a00041c880010012004c0088007026604fc00b801906fe028400086fd01c2002c1cc8001001a0bfc07081f901d608ac0a18193087e03dc01a814f1a1600a43438efb029a045a00cc0850021005e000801102660214012401380220084003401180020e440008003001208ac00981f90b1e04fc008837f026604f400b82ff091639ba00bc0cd000d004e00081330022009400380af073604f409f80b505fe122c20f82070ace00043f340118002004c3db8011000e0024099809b0006000411581f90b1e0e6490a8086802703540034011800e1e54039810b02ee12c428a920d04ed00260008391000200240038133027e0044070801306fe028401286fd0032002e000800301d607e43278e8f11ee279c20d858500160f42008c0010012001c099813f027a00441bf80a1004a005c00cc0310731005e000800500061bf40fc864f1d1e23dc4f389df0b0a325c0ec85cd04ba0ec444b88b708c10046000813d000e02bc1cd8133027e029417f848b040e107c00887e70acd004600387b701a900260008143000e02d40b280088017094c0ec40098002001c057839b05fe0ddc09f8207026604f4245841f0ace3e64012400780020e44000813f0222001c004800b0ea6026407080eb01760b8407f816f267606b4008820503aa33e46b581870c821984096400d8132038407580fd0f95002e000813f02221d4c0008133027a002c17f841f091600240fc813f02221bd4119800d06fe02840128017045611242c789ad13e614940b385b9039e264412b825d04b61a4c33c88d3127e03cc889871c802f002c003869b049e4e2c3308022801b02ec0038183077244d4127400b80020024003813f02221d4c07e8011014633e400b806d0a76002c55d80790019002e07e82e107e207540058740802f33e407e80bd03190026003865f00e6042c04a4007800a00040018111026604fc1cc8007001207e4327801713e22424670822b002617ea00bc00101c2005c0c4801301f6049411540178002000c075813f06fe028401285fb20ee279c20d858507a2094c2b840098002044409f87530002001c03985af01c203ac09f81110dea04cc05d8157026203b40e9817502f60dfc050802500a605cc0ce81010d0e106c102829f13ea152c4f989950329001e000813f0266)) (q (ReplayFast.packedGroup 3 0xddc0238193027a122c20f85ce8023003400384090066093c67c80dd1daa36141dc400f801a05ac003400d8002000c002800903f20e6432782b500160bfc099814300aa0034115853f12c6084c017400d800600040058143000e00240fc83990c9e0ad417f81330b4643c42fd89e513be38e464b800d07360ddc007808f0279003e0038acb001e23ba006c00300020ad40058133001207e41cc864f000e43c42fd89df192e0bfc182837f00aa27a44c3838500ae268439582330ea9002e00380fd008a002406c80068013001c06782b502ca00041c8800b001200ec003400b800200241c8800705c239a4045884d0ffa) (ReplayFast.packedGroup 2 0x20e44001800b005a001a001c2b500020014001800903f20e64327800b02660034115853f242a163c2ad802f085225a44c18e2b0b6617144f680c506950036003800b015e0524206400b80020e440008143001207e4007822b0b1e003400582ff056a04cc00384090a2e00441cd805102a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h64 h76 h100 h113 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2924 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z3898,Z902,Z902⟩,Z1518,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3337,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z3969,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2379⟩,⟨⟨Z500,Z3572,Z500,Z500⟩,⟨(R u121 Z1255 121),Z4042,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,Z4127,Z1391,Z1391⟩,(R u120 (R u100 Z2043 100) 120),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3106 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z3914 u32 32),Z935,Z935⟩,Z1549,(R u100 Z2251 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3386,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,(R Z1715 u36 36),Z2412⟩,⟨⟨Z549,Z3608,Z549,Z549⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z746,Z3793,Z746,Z746⟩,⟨(R Z1425 u76 76),Z4146,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u121 Z2100 121),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z3934,Z979,Z979⟩,Z1572,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3443,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4005,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2432⟩,⟨⟨Z622,Z3665,Z622,Z622⟩,⟨Z1322,Z4080,Z1322,Z1322⟩,(R u70 Z1947 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u1 Z811 1),Z3835,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1455,Z2135,Z2823⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z3951,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,Z2357⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨(R u120 Z1207 120),(R Z4024 u76 76),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u100 Z1829 100),Z2470⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1362,(R Z4099 u32 32),Z1362,Z1362⟩,(R u71 Z1988 71),Z2707⟩,⟨⟨Z868,Z3874,Z868,Z868⟩,Z1488,(R Z2169 u122 122),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2928 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z3902,Z909,Z909⟩,Z1523,Z2223⟩,⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1658 1),Z2387⟩,⟨⟨Z519,Z3579,Z519,Z519⟩,⟨(R u121 Z1261 121),Z4047,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2541⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1402,(R Z4132 u45 45),Z1402,Z1402⟩,(R u120 Z2051 120),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3920,Z945,Z945⟩,(R Z1555 u32 32),(R u100 Z2257 100)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1721 100),Z2416⟩,⟨⟨Z553,Z3613,Z553,Z553⟩,⟨Z1296,Z4066,Z1296,Z1296⟩,(R u6 Z1920 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z768,Z3801,Z768,Z768⟩,⟨Z1429,Z4151,Z1429,Z1429⟩,(R u121 Z2107 121),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z3938,Z994,Z994⟩,Z1578,(R Z2328 u125 125)⟩,⟨⟨Z417,Z3470,Z417,Z417⟩,⟨(R u71 Z1155 71),Z4011,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1774 100),Z2436⟩,⟨⟨Z633,Z3686,Z633,Z633⟩,⟨Z1334,Z4084,Z1334,Z1334⟩,Z1952,(R u52 Z2649 52)⟩,⟨⟨(R u65 Z826 65),Z3841,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1466,(R Z2142 u58 58),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3318,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z3957,Z1035,Z1035⟩,Z1627,Z2361⟩,⟨⟨(R Z469 u76 76),Z3521,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1223 57),(R Z4029 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1836 100),(R Z2482 u128 128)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1372 u123 123),(R Z4114 u45 45),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1997 71),Z2721⟩,⟨⟨Z878,Z3878,Z878,Z878⟩,Z1500,Z2183,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3906,Z921,Z921⟩,Z1529,Z2229⟩,⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z3979 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨(R Z525 u76 76),Z3589,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1271,Z4052,Z1271,Z1271⟩,Z1890,Z2548⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,(R Z4137 u45 45),Z1408,Z1408⟩,(R u57 Z2072 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3178,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3924,Z950,Z950⟩,Z1563,(R u100 Z2266 100)⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),(R Z3997 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2421⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨Z1307,Z4070,Z1307,Z1307⟩,(R u6 Z1925 6),(R u52 Z2600 52)⟩,⟨⟨(R Z787 u76 76),Z3816,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1439,Z4156,Z1439,Z1439⟩,Z2118,Z2796⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3232 u59 59) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1003 u116 116),(R Z3943 u76 76),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1583,Z2342⟩,⟨⟨Z427,Z3486,Z427,Z427⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4015 u76 76),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u100 Z1780 100),Z2450⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4089,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨⟨(R Z840 u113 113),Z3860,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1476 u125 125),Z2156,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,(R Z3961 u45 45),Z1043,Z1043⟩,(R Z1636 u128 128),Z2366⟩,⟨⟨Z478,Z3545,Z478,Z478⟩,⟨(R u57 Z1231 57),Z4033,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1847 100),(R Z2486 u128 128)⟩,⟨⟨Z682,Z3724,Z682,Z682⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u71 Z2003 71),Z2725⟩,⟨⟨Z886,Z3882,Z886,Z886⟩,Z1509,(R Z2193 u59 59),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3910,Z928,Z928⟩,Z1533,Z2236⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3380,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,(R Z2406 u45 45)⟩,⟨⟨Z533,Z3596,Z533,Z533⟩,⟨Z1277,Z4056,Z1277,Z1277⟩,(R Z1901 u69 69),(R u52 Z2557 52)⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R Z2086 u45 45),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z88,(R Z3183 u58 58),Z88,Z88⟩,⟨(R u52 Z966 52),Z3928,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1567,Z2306⟩,⟨⟨(R u65 Z396 65),Z3433,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4001,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2427⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,⟨(R Z1318 u122 122),Z4075,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3823,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1451,Z4161,Z1451,Z1451⟩,Z2124,Z2817⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3237 u59 59),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1017,Z3947,Z1017,Z1017⟩,Z1614,Z2348⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,⟨(R u120 Z1198 120),(R (R Z4019 u32 32) u76 76),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1789,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3706,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1349,(R Z4094 u32 32),Z1349,Z1349⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨Z856,Z3864,Z856,Z856⟩,(R Z1480 u125 125),Z2165,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3328,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z3965,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2371⟩,⟨⟨Z490,Z3566,Z490,Z490⟩,⟨(R u121 Z1246 121),Z4038,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 Z1851 100) u116 116),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,(R Z4123 u45 45),Z1384,Z1384⟩,Z2013,Z2736⟩,⟨⟨Z896,Z3886,Z896,Z896⟩,Z1513,Z2201,(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2925 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3899,Z903,Z903⟩,Z1519,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z301 71),Z3339,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z3970,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2380⟩,⟨⟨Z512,Z3574,Z512,Z512⟩,⟨(R u121 Z1257 121),Z4043,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,(R u120 Z2045 120),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3110 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z3917,Z937,Z937⟩,Z1550,Z2252⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3388,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3988,Z1110,Z1110⟩,(R Z1716 u36 36),Z2413⟩,⟨⟨Z550,Z3609,Z550,Z550⟩,⟨(R Z1293 u58 58),Z4062,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z752,Z3794,Z752,Z752⟩,⟨(R Z1426 u76 76),Z4147,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u121 Z2102 121),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z3935,Z980,Z980⟩,Z1573,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3445,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4006,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u36 36),Z2433⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,⟨Z1328,(R Z4081 u45 45),Z1328,Z1328⟩,(R u70 Z1949 70),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z814,Z3837,Z814,Z814⟩,Z1456,(R Z2138 u58 58),Z2824⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3262 u123 123) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,Z1621,Z2358⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨Z1210,(R Z4025 u76 76),Z1210,Z1210⟩,(R u100 Z1830 100),Z2472⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,(R Z4100 u32 32),Z1365,Z1365⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨Z873,Z3875,Z873,Z873⟩,Z1490,Z2170,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R Z3903 u76 76),Z913,Z913⟩,Z1525,Z2224⟩,⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨(R Z521 u76 76),Z3581,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1263,Z4048,Z1263,Z1263⟩,Z1884,(R u52 Z2542 52)⟩,⟨⟨(R u71 Z717 71),Z3767,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,(R Z4133 u45 45),Z1403,Z1403⟩,(R u120 (R u100 Z2054 100) 120),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3123 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,(R Z3921 u45 45),Z947,Z947⟩,(R Z1558 u32 32),(R u100 Z2260 100)⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1722 100),Z2418⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨Z1297,Z4067,Z1297,Z1297⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨Z775,Z3803,Z775,Z775⟩,⟨Z1430,Z4152,Z1430,Z1430⟩,(R u121 Z2109 121),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z141,Z3211,Z141,Z141⟩,⟨(R Z999 u116 116),Z3940,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1579,Z2329⟩,⟨⟨Z421,Z3471,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4012,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1775 100),Z2439⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4085,Z1336,Z1336⟩,Z1958,(R u52 Z2651 52)⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R Z2143 u58 58),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z3958,Z1037,Z1037⟩,Z1630,Z2362⟩,⟨⟨(R Z471 u76 76),Z3522,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1225 57),(R Z4030 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1838 100),Z2483⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4115,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),Z2722⟩,⟨⟨Z880,Z3879,Z880,Z880⟩,(R Z1502 u32 32),Z2185,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3907,Z924,Z924⟩,Z1530,Z2230⟩,⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R Z3980 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1681 65),Z2399⟩,⟨⟨Z528,Z3591,Z528,Z528⟩,⟨Z1272,Z4053,Z1272,Z1272⟩,Z1892,Z2551⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1410,(R Z4138 u45 45),Z1410,Z1410⟩,(R u57 Z2074 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3179 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3925,Z951,Z951⟩,Z1564,(R Z2272 u76 76)⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),(R Z3998 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1730 100),Z2422⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨Z1309,Z4071,Z1309,Z1309⟩,Z1926,(R u52 Z2601 52)⟩,⟨⟨(R Z790 u76 76),Z3817,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1440,Z4157,Z1440,Z1440⟩,Z2119,Z2797⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3233 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,(R Z3944 u76 76),Z1004,Z1004⟩,Z1584,Z2343⟩,⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u120 Z1193 120),(R Z4016 u76 76),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1783,(R Z2456 u64 64)⟩,⟨⟨(R u6 Z647 6),Z3697,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),(R Z4091 u32 32),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨Z845,Z3861,Z845,Z845⟩,(R Z1477 u125 125),Z2158,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3324,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,(R Z3962 u45 45),Z1045,Z1045⟩,(R Z1637 u128 128),Z2367⟩,⟨⟨Z480,Z3550,Z480,Z480⟩,⟨(R u57 Z1232 57),Z4034,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R u100 Z1848 100) u116 116),(R Z2487 u128 128)⟩,⟨⟨Z686,Z3742,Z686,Z686⟩,⟨Z1378,Z4120,Z1378,Z1378⟩,(R u71 Z2004 71),Z2726⟩,⟨⟨Z889,Z3883,Z889,Z889⟩,Z1510,(R Z2194 u59 59),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z3911,Z929,Z929⟩,Z1534,Z2239⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3382,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2409⟩,⟨⟨Z534,Z3598,Z534,Z534⟩,⟨Z1280,Z4057,Z1280,Z1280⟩,(R Z1902 u69 69),Z2560⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1419,Z4142,Z1419,Z1419⟩,(R u121 Z2093 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z967 52),Z3929,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1569,Z2307⟩,⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4002,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2429⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,⟨(R Z1319 u122 122),Z4076,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨(R u1 Z798 1),Z3824,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1452,Z4165,Z1452,Z1452⟩,Z2126,Z2819⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3257,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,Z1615,(R Z2351 u45 45)⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,⟨Z1200,(R Z4021 u76 76),Z1200,Z1200⟩,Z1798,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3707,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1350,(R Z4095 u32 32),Z1350,Z1350⟩,(R u7 Z1977 7),Z2701⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,Z1481,(R Z2166 u122 122),Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3331,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z3966,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),Z2372⟩,⟨⟨Z493,Z3568,Z493,Z493⟩,⟨(R u121 Z1249 121),(R Z4039 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3754,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4124,Z1385,Z1385⟩,(R (R Z2034 u36 36) u56 56),Z2742⟩,⟨⟨Z897,Z3895,Z897,Z897⟩,Z1514,Z2203,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,Z3900,Z905,Z905⟩,Z1520,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z302 71),Z3341,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z3973,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2381⟩,⟨⟨Z513,Z3575,Z513,Z513⟩,⟨(R u121 Z1258 121),Z4045,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1400 u32 32),Z4130,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u100 Z2048 100),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3112 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z3918,Z939,Z939⟩,Z1552,(R u100 Z2254 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3390,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),(R Z3989 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1717 u36 36),Z2414⟩,⟨⟨Z551,Z3610,Z551,Z551⟩,⟨(R Z1294 u58 58),Z4063,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1915 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R Z760 u32 32),Z3795,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1427 u76 76),Z4148,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u121 Z2104 121),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3208 u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z3936,Z985,Z985⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3446,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4009,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1769 u36 36),Z2434⟩,⟨⟨(R Z627 u69 69),Z3675,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1330,Z4082,Z1330,Z1330⟩,(R u70 Z1950 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3839,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R Z2140 u58 58),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3263 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,(R Z3953 u32 32),Z1032,Z1032⟩,Z1624,Z2359⟩,⟨⟨Z466,Z3517,Z466,Z466⟩,⟨Z1216,(R Z4026 u76 76),Z1216,Z1216⟩,(R u100 Z1832 100),Z2474⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1370 u123 123),(R Z4101 u32 32),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1993 71),Z2713⟩,⟨⟨Z875,Z3876,Z875,Z875⟩,Z1491,Z2177,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2944 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z3904 u76 76),Z916,Z916⟩,Z1526,Z2226⟩,⟨⟨(R u71 Z310 71),Z3359,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨(R Z522 u76 76),Z3583,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1269,Z4049,Z1269,Z1269⟩,Z1886,(R u52 Z2545 52)⟩,⟨⟨(R u71 Z720 71),Z3771,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1405,(R Z4134 u45 45),Z1405,Z1405⟩,Z2064,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z948,(R Z3922 u45 45),Z948,Z948⟩,Z1561,Z2261⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z3995,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,Z2419⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,(R Z4068 u45 45),Z1303,Z1303⟩,(R u6 Z1923 6),(R u52 Z2595 52)⟩,⟨⟨Z781,Z3805,Z781,Z781⟩,⟨Z1431,Z4153,Z1431,Z1431⟩,Z2112,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3227,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1000 u116 116),Z3941,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1581,Z2340⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,⟨Z1158,Z4013,Z1158,Z1158⟩,(R u100 Z1777 100),Z2440⟩,⟨⟨(R u6 Z641 6),Z3690,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4087,Z1339,Z1339⟩,(R u7 Z1965 7),(R u52 Z2656 52)⟩,⟨⟨(R u65 Z832 65),Z3858,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2145,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z3959,Z1039,Z1039⟩,Z1634,Z2363⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u57 Z1226 57),(R Z4031 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1843 100),(R Z2484 u128 128)⟩,⟨⟨(R u70 Z677 70),Z3721,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1374 u123 123),Z4116,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2000 71),Z2723⟩,⟨⟨Z882,Z3880,Z882,Z882⟩,(R Z1505 u32 32),Z2188,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z3908,Z925,Z925⟩,Z1531,Z2233⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3376,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1684 65),Z2401⟩,⟨⟨Z530,Z3593,Z530,Z530⟩,⟨Z1274,(R Z4054 u45 45),Z1274,Z1274⟩,Z1895,(R u52 Z2553 52)⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1412,(R Z4139 u45 45),Z1412,Z1412⟩,(R u57 Z2078 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3180 u58 58) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z3926,Z954,Z954⟩,Z1565,Z2303⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z3999,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1731 100),Z2424⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨Z1312,Z4072,Z1312,Z1312⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨(R Z791 u76 76),Z3818,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1444,Z4159,Z1444,Z1444⟩,Z2121,Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3234 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1008,Z3945,Z1008,Z1008⟩,Z1585,Z2345⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨Z1194,(R Z4017 u76 76),Z1194,Z1194⟩,Z1784,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3701,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),(R Z4092 u32 32),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨⟨Z847,Z3862,Z847,Z847⟩,(R Z1478 u125 125),Z2161,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z3963,Z1048,Z1048⟩,(R Z1638 u128 128),Z2368⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,⟨(R u57 Z1234 57),(R Z4035 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R u100 Z1849 100) u116 116),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z688 7),Z3746,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4121,Z1379,Z1379⟩,Z2005,Z2729⟩,⟨⟨Z892,Z3884,Z892,Z892⟩,Z1511,(R Z2195 u59 59),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3103 u116 116) u123 123) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z3912,Z931,Z931⟩,Z1546,Z2242⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3384,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2410⟩,⟨⟨Z537,Z3602,Z537,Z537⟩,⟨Z1286,Z4058,Z1286,Z1286⟩,Z1905,(R Z2566 u58 58)⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,⟨(R Z1422 u76 76),Z4144,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u121 Z2096 121),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3930,Z972,Z972⟩,Z1570,Z2311⟩,⟨⟨(R u65 Z402 65),Z3437,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z4003,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2430⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,⟨(R Z1320 u122 122),(R Z4077 u32 32),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1453,Z4166,Z1453,Z1453⟩,Z2130,Z2820⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z3949,Z1022,Z1022⟩,Z1616,(R Z2353 u45 45)⟩,⟨⟨Z443,Z3505,Z443,Z443⟩,⟨(R u120 Z1202 120),(R Z4022 u76 76),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u100 Z1826 100),Z2462⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,(R Z4096 u32 32),Z1353,Z1353⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,Z1486,(R Z2167 u122 122),Z2844⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3333,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z3967,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2374⟩,⟨⟨Z495,Z3569,Z495,Z495⟩,⟨(R u121 Z1251 121),Z4040,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1858,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4125,Z1389,Z1389⟩,(R u100 Z2038 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z898,Z3896,Z898,Z898⟩,Z1516,Z2214,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2927 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,Z3901,Z907,Z907⟩,Z1522,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3351,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨Z516,Z3578,Z516,Z516⟩,⟨(R u121 Z1260 121),Z4046,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2511⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1401 u32 32),Z4131,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u120 (R u100 Z2049 100) 120),Z2753⟩⟩,⟨⟨⟨Z35,(R u57 Z3116 57),Z35,Z35⟩,⟨Z942,Z3919,Z942,Z942⟩,Z1553,Z2255⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),(R Z3990 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1720 100),Z2415⟩,⟨⟨Z552,Z3611,Z552,Z552⟩,⟨(R Z1295 u58 58),(R Z4064 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z763 u32 32),Z3799,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,(R u121 Z2106 121),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z3937,Z988,Z988⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4010,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1770 u36 36),Z2435⟩,⟨⟨(R Z628 u69 69),Z3684,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,Z4083,Z1333,Z1333⟩,(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3840,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1459,(R Z2141 u58 58),(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,(R Z3954 u32 32),Z1034,Z1034⟩,Z1625,Z2360⟩,⟨⟨(R Z468 u76 76),Z3519,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1220 57),(R Z4027 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1834 100),Z2476⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1371 u123 123),Z4113,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1994 71),Z2719⟩,⟨⟨Z876,Z3877,Z876,Z876⟩,Z1499,Z2181,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3905,Z919,Z919⟩,Z1528,Z2227⟩,⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),Z2390⟩,⟨⟨(R Z524 u76 76),Z3586,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1270,(R Z4050 u32 32),Z1270,Z1270⟩,Z1889,Z2547⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1406,(R Z4135 u45 45),Z1406,Z1406⟩,(R u57 Z2067 57),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3168,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3923,Z949,Z949⟩,Z1562,(R u100 Z2263 100)⟩,⟨⟨(R u1 Z377 1),Z3422,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z3996,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2420⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3633,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1306,Z4069,Z1306,Z1306⟩,(R u6 Z1924 6),(R u52 Z2598 52)⟩,⟨⟨(R Z786 u76 76),Z3806,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1433,Z4155,Z1433,Z1433⟩,Z2117,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3231,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1002 u116 116),Z3942,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1582,Z2341⟩,⟨⟨Z425,Z3479,Z425,Z425⟩,⟨Z1163,Z4014,Z1163,Z1163⟩,(R u100 Z1778 100),Z2446⟩,⟨⟨(R u6 Z642 6),Z3691,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),Z4088,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),(R u52 Z2662 52)⟩,⟨⟨(R u65 Z835 65),Z3859,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1475,Z2147,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z3960,Z1041,Z1041⟩,(R Z1635 u128 128),Z2365⟩,⟨⟨Z477,Z3536,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4032,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R u100 Z1846 100) u116 116),(R Z2485 u128 128)⟩,⟨⟨(R u70 Z679 70),Z3722,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,(R u71 Z2002 71),Z2724⟩,⟨⟨Z884,Z3881,Z884,Z884⟩,Z1508,(R Z2191 u59 59),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z3909,Z926,Z926⟩,Z1532,Z2235⟩,⟨⟨Z315,Z3378,Z315,Z315⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u113 113),(R Z2404 u45 45)⟩,⟨⟨Z531,Z3595,Z531,Z531⟩,⟨Z1275,Z4055,Z1275,Z1275⟩,(R Z1900 u69 69),(R u52 Z2554 52)⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1414,Z4140,Z1414,Z1414⟩,(R u57 Z2080 57),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z955 52),Z3927,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1566,Z2304⟩,⟨⟨(R u1 Z386 1),Z3432,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1132,Z4000,Z1132,Z1132⟩,(R u100 Z1733 100),Z2425⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,⟨(R Z1317 u122 122),Z4074,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),Z2613⟩,⟨⟨Z792,Z3820,Z792,Z792⟩,⟨Z1450,Z4160,Z1450,Z1450⟩,Z2122,Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3946,Z1013,Z1013⟩,Z1586,Z2346⟩,⟨⟨Z434,Z3495,Z434,Z434⟩,⟨(R u120 Z1196 120),(R Z4018 u76 76),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1786,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3703,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),(R (R Z4093 u32 32) u45 45),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨⟨Z854,Z3863,Z854,Z854⟩,(R Z1479 u125 125),(R Z2164 u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3327,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z3964,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1639 u128 128),Z2369⟩,⟨⟨Z484,Z3564,Z484,Z484⟩,⟨(R u57 Z1235 57),Z4037,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1850 100) u116 116),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,Z2011,Z2730⟩,⟨⟨Z894,Z3885,Z894,Z894⟩,Z1512,Z2200,(R u120 (R Z2908 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3104 u116 116) u122 122) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z3913 u32 32),Z933,Z933⟩,Z1547,Z2250⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3385,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2411⟩,⟨⟨Z539,Z3606,Z539,Z539⟩,⟨(R Z1291 u58 58),Z4060,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2586⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨(R Z1424 u76 76),Z4145,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R u121 Z2098 121),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z3933,Z978,Z978⟩,Z1571,Z2320⟩,⟨⟨(R u65 Z403 65),Z3441,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z4004,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2431⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1454,Z4167,Z1454,Z1454⟩,Z2132,Z2821⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z3950,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2356⟩,⟨⟨Z453,Z3509,Z453,Z453⟩,⟨(R u120 Z1204 120),(R (R Z4023 u45 45) u76 76),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u100 Z1827 100),Z2466⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,(R Z4097 u32 32),Z1356,Z1356⟩,Z1979,Z2706⟩,⟨⟨Z866,Z3873,Z866,Z866⟩,Z1487,(R Z2168 u122 122),Z2845⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3335,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,(R u1 Z1649 1),Z2377⟩,⟨⟨Z496,Z3570,Z496,Z496⟩,⟨(R u121 Z1252 121),Z4041,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1864,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4126,Z1390,Z1390⟩,(R u100 Z2042 100),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z900,Z3897,Z900,Z900⟩,Z1517,(R Z2217 u123 123),(R u57 Z2923 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
