import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 129207314800843) (lf 8121016393)) (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 186923151433796) (lf 7583965233)) (node (node (lf 963857191810515078) (lf 117659019165736) (lf 963857191810515078) (lf 963857191810515078)) (lf 855787295844221082) (lf 121510733373595) (lf 3350935)) (node (node (lf 14966595743) (lf 136354072559706) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 9371954918371161194654) (lf 3473719))) (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 792726454291169416) (lf 14832771277) (lf 131407411962027)) (node (node (lf 1543675923) (lf 10200743953) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 1761367) (lf 141303956054201)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107357) (lf 12839352759550854397980) (lf 3162383)) (node (node (lf 725166411895472272) (lf 139653412798566) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670172895966150788) (lf 123709890961617) (lf 3162439))) (node (node (node (lf 1122313) (lf 14630821978) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 14966972619) (lf 62129856929895)) (node (node (lf 29139004497941) (lf 15033171985) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 123709622509781) (lf 17181671612)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 140200551866543) (lf 14832803997) (lf 3408153)) (node (lf 1351717) (lf 127008023060679) (lf 15504007363) (lf 3359063))) (node (node (node (lf 1679505) (lf 1105937) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 7822122132367603810436) (lf 102264782405656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716906541208) (lf 136904298930377) (lf 140203706269886)) (node (node (lf 12684894365) (lf 131955623329876) (lf 12684894365) (lf 12684894365)) (lf 1450199766641705027) (lf 123710025195727) (lf 3309863)) (node (lf 125906229469349) (lf 972891882211819716) (lf 1612349146650951718) (lf 3539297)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583015338118) (lf 1053962173398221003) (lf 7584129097)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 119311307530389) (lf 140753663541456)) (node (node (lf 1261021641035644936) (lf 126455112319016) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1548349) (lf 999920078253867162) (lf 3547567)) (node (node (lf 12819095703) (lf 128657893703776) (lf 12819095703) (lf 12819095703)) (lf 117111478853827) (lf 1843297) (lf 3277117))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 5436465227) (lf 130857656139946)) (node (node (lf 10403094675) (lf 12080021521) (lf 10403094675) (lf 10403094675)) (lf 837768498751226002) (lf 188022797295638) (lf 16711876792)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 123709890977949) (lf 3293455)) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (lf 47834058006599) (lf 141302345441441) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 15301910628) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 16040845519) (lf 69826572574767)) (node (node (lf 83417800140907063963435012) (lf 15435874321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846776247694688404) (lf 123709622509769) (lf 2089087)) (node (node (lf 981886983818403986) (lf 125357748158536) (lf 981886983818403986) (lf 981886983818403986)) (lf 139650796044446) (lf 53332690034767) (lf 3162395)) (node (lf 29140078370853) (lf 7896134315035445444742) (lf 8634112179769926238370) (lf 3490135))) (node (node (node (lf 1417373) (lf 11274616839) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 8855446076609772716176) (lf 131407411994799)) (node (node (lf 1677910035) (lf 119856968712216) (lf 1677910035) (lf 1677910035)) (lf 1531963) (lf 9150593986187843240136) (lf 141304358969585)) (node (node (lf 14832607389) (lf 123159664394326) (lf 14832607389) (lf 14832607389)) (lf 15235326147) (lf 140202833862871) (lf 3211569)) (node (lf 8412526037914533249156) (lf 972891882211819656) (lf 130857387704486) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 6241787981) (lf 6778593321)) (node (node (lf 270353) (lf 15704342535) (lf 270353) (lf 270353)) (lf 7583703081) (lf 121510599237781) (lf 1153054011731607728)) (node (node (lf 101715631349911) (lf 139649252048936) (lf 101715631349911) (lf 101715631349911)) (lf 33539064504349) (lf 1810525) (lf 3227913)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 125908377182403) (lf 12986944728738600452128) (lf 3440961))) (node (node (node (lf 73735) (lf 12483338298) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 6375989319) (lf 7584178277)) (node (node (lf 12013723795) (lf 13422362641) (lf 12013723795) (lf 12013723795)) (lf 169328347742228) (lf 122610110881991) (lf 1040443)) (node (node (lf 87421711769747) (lf 119859250413626) (lf 87421711769747) (lf 87421711769747)) (lf 8523341883) (lf 14832853197) (lf 3195157)) (node (lf 11476967587) (lf 56630687948871) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 237585) (lf 15704563818) (lf 237585) (lf 237585)) (lf 4094009381) (lf 62128917192783) (lf 110620845065368920025317422)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 20804255782) (lf 119311441666201) (lf 141304358887647)) (node (node (lf 4093878293) (lf 136352864600136) (lf 4093878293) (lf 4093878293)) (lf 175926021685296) (lf 69825498701911) (lf 3277089)) (node (lf 95119098552483) (lf 40136939708425) (lf 15369781412) (lf 3277149))) (node (node (node (lf 253969) (lf 12482723847) (lf 253969) (lf 253969)) (lf 7449600047) (lf 14295916691) (lf 140203773452463)) (node (node (lf 5838725143) (lf 128653061865496) (lf 5838725143) (lf 5838725143)) (lf 105016045559963) (lf 9150593986187708924056) (lf 17249018081)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 14161633475) (lf 140202699612375) (lf 3375413)) (node (lf 2751782947) (lf 113813212455107) (lf 1071983720075411622) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 1089543) (lf 1597587) (lf 1597587)) (lf 101716168319113) (lf 14027432139) (lf 8120770601)) (node (node (lf 1319057) (lf 16643981319) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 990910679573217428) (lf 1728691)) (node (node (lf 101715094446217) (lf 117659824472116) (lf 101715094446217) (lf 101715094446217)) (lf 103916399665325) (lf 51133398294605) (lf 3244301)) (node (node (lf 6509830173) (lf 139653278580836) (lf 6509830173) (lf 6509830173)) (lf 125908377247941) (lf 123710025212121) (lf 3359043))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 14027448519) (lf 7584129069)) (node (node (lf 7748434236364146507923) (lf 14362001425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 999917878962176150) (lf 1702429935492874298)) (node (node (lf 120407060603027) (lf 128655343566906) (lf 120407060603027) (lf 120407060603027)) (lf 8523341871) (lf 123709890928797) (lf 3211543)) (node (lf 12013854883) (lf 118210990497987) (lf 15772459235) (lf 3391829))) (node (node (node (lf 630829) (lf 16644087928) (lf 630829) (lf 630829)) (lf 11611234469) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 117108525703317) (lf 17046683665) (lf 117108525703317) (lf 117108525703317)) (lf 101716973658265) (lf 123709622493337) (lf 140754603065566)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (lf 1597507) (lf 69825364451415) (lf 3227941)) (node (lf 125905692565667) (lf 110514274869385) (lf 15369535652) (lf 3440993))) (node (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 14698569923) (lf 9372022478413690945710)) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (lf 105015911276699) (lf 122610379350219) (lf 3187075)) (node (node (lf 6375858207) (lf 125358956118106) (lf 6375858207) (lf 6375858207)) (lf 46734143692867) (lf 140202699579599) (lf 3522869)) (node (lf 6912532515) (lf 129206375243971) (lf 6913040425) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 127005338427555) (lf 129207314768067) (lf 8121016361)) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 186923151433748) (lf 7583965233)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 122610245066907) (lf 3416479)) (node (node (lf 10671579287) (lf 139652607492186) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 9371954918371161129118) (lf 3506487))) (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 828755251310133384) (lf 14832738501) (lf 131407411765419)) (node (node (lf 1812111379) (lf 10201735192) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 52232641372183) (lf 17181909208)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058221) (lf 123709890978005) (lf 3211535)) (node (node (lf 1008894837821505680) (lf 131957099724906) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670172896167501956) (lf 141302345474265) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 15033171973) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 16040714443) (lf 69826572574827)) (node (node (lf 46731190542357) (lf 15033573472) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571364) (lf 119311441764553) (lf 17181671612)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866527) (lf 8265136760400524181660) (lf 3424537)) (node (lf 29139809902627) (lf 127007486173379) (lf 15504007331) (lf 3408215))) (node (node (node (lf 1286277) (lf 1187975) (lf 1286277) (lf 1286277)) (lf 846773498580123812) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 109961363914776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136351858458792) (lf 123709622395033) (lf 17249067257)) (node (node (lf 14832378013) (lf 136353669906516) (lf 14832378013) (lf 14832378013)) (lf 13356277955) (lf 140202833862875) (lf 3162411)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 131407143526599) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1679437) (lf 7584129065)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 121510330785989) (lf 140753663541424)) (node (node (lf 1261025489527685128) (lf 128654135607336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4094124085) (lf 999920078253801626) (lf 3383707)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 125907571876035) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (lf 58826892337187) (lf 5436465223) (lf 130857655943338)) (node (node (lf 12013707411) (lf 12080783412) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 188022327394326) (lf 140754200232120)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 516155) (lf 121510733455565) (lf 3326223)) (node (node (lf 2885984291) (lf 139654083887216) (lf 2885984291) (lf 2885984291)) (lf 56630687899719) (lf 9445746397716005191888) (lf 3375433))) (node (node (node (lf 6198790635083801870468) (lf 15435874309) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 83418980732527781374738436) (lf 15436226662) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 136904298930391) (lf 8523735103)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 139650795946142) (lf 69825498701915) (lf 3195163)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 1876069) (lf 3539287))) (node (node (node (lf 1679517) (lf 11275395112) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 14430150867) (lf 140203773485263)) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (lf 11584834534455803985946) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 140202833862863) (lf 3244337)) (node (lf 8412526040113556504708) (lf 972891882211803272) (lf 1071983720075411622) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 663629) (lf 8121098313)) (node (node (lf 401425) (lf 15704580202) (lf 401425) (lf 401425)) (lf 91882494582086001678942224) (lf 119311307415701) (lf 140753663295664)) (node (node (lf 101715094462601) (lf 102266661453876) (lf 101715094462601) (lf 101715094462601)) (lf 4094074925) (lf 53332555817045) (lf 3260681)) (node (node (lf 53328528793625) (lf 128658162139236) (lf 53328528793625) (lf 53328528793625)) (lf 117111747322053) (lf 1585320401457348640) (lf 3506497))) (node (node (node (lf 188423) (lf 13422362629) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 7449731143) (lf 7584178253)) (node (node (lf 14161207443) (lf 13422960712) (lf 14161207443) (lf 14161207443)) (lf 1387141674136010772) (lf 122610110881943) (lf 876635)) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (lf 516143) (lf 14832853149) (lf 3227925)) (node (lf 12013838499) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3211601))) (node (node (node (lf 368657) (lf 16107044869) (lf 368657) (lf 368657)) (lf 368677) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 16107315312) (lf 117108525670547) (lf 117108525670547)) (lf 20804255766) (lf 136903762043033) (lf 141304358887615)) (node (node (lf 6241361941) (lf 139651399532616) (lf 6241361941) (lf 6241361941)) (lf 175926021685280) (lf 53332690001951) (lf 3293473)) (node (lf 99517145063587) (lf 12101424440460528091144) (lf 125909249589412) (lf 3318163))) (node (node (node (lf 385041) (lf 12483354682) (lf 385041) (lf 385041)) (lf 91277957943850287122169894) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 84023517438318590189256710) (lf 131951596797976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916399648939) (lf 1794139) (lf 17248952545)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (lf 15235375299) (lf 122610245099679) (lf 3391797)) (node (lf 3154452519) (lf 120410416455883) (lf 7584145509) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 1106053) (lf 1597603) (lf 1597603)) (lf 101716705222793) (lf 13758980293) (lf 1925227)) (node (node (lf 1450129) (lf 16644104312) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 972894631594852500) (lf 15168323762)) (node (node (lf 119307280490633) (lf 119858847760436) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 51133398294557) (lf 3260685)) (node (node (lf 6509830169) (lf 128658296356966) (lf 6509830169) (lf 6509830169)) (lf 7822338331541218279556) (lf 141302345490653) (lf 3391811))) (node (node (node (lf 1237127) (lf 14362001413) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 14966989007) (lf 1639371844128178220)) (node (node (lf 1220629) (lf 14362484822) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 972895731106496662) (lf 17248788669)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 8523341855) (lf 15101305037) (lf 3227927)) (node (lf 12013887651) (lf 127007083520195) (lf 15369789635) (lf 3424597))) (node (node (node (lf 9887797121271134814212) (lf 17046683653) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 132505178595529) (lf 140203907735783)) (node (node (lf 117110136316053) (lf 17046839422) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280873) (lf 136903762026697) (lf 140754603065534)) (node (node (lf 12684861595) (lf 125358553464916) (lf 12684861595) (lf 12684861595)) (lf 4765294659) (lf 69825364418639) (lf 3309861)) (node (lf 125906229436579) (lf 119311039013063) (lf 1892455) (lf 3473761))) (node (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 14698569875) (lf 1974385)) (node (node (lf 711652314142883974) (lf 102265856147496) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015911211163) (lf 122610379350171) (lf 3195139)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 55530236715075) (lf 140202699579551) (lf 3359031)) (node (lf 6912598055) (lf 129207314784459) (lf 8121098343) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 783718705347707014) (lf 981897982156300482) (lf 6912811049)) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 186922681532436) (lf 141303419363505)) (node (node (lf 18143619768341) (lf 123156577386536) (lf 18143619768341) (lf 18143619768341)) (lf 846779546229620890) (lf 122610245001371) (lf 3449251)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 55531042086981) (lf 9371954918370892693662) (lf 3522871))) (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 828759099802173576) (lf 990906280989769924) (lf 129207851638955)) (node (node (lf 1234000593027235859) (lf 11274616849) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550824099) (lf 188022797295686) (lf 17181909176)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058205) (lf 123709890977997) (lf 3244303)) (node (node (lf 1008894837687255184) (lf 136355146301546) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630279) (lf 141302345474209) (lf 3227975))) (node (node (node (lf 79790579942186610048679940) (lf 15033475168) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 14966972615) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 15301640209) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 136903762043093) (lf 1802428)) (node (node (lf 837756402579759250) (lf 119860189937736) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015844126878) (lf 1826911) (lf 3490073)) (node (lf 29140078338083) (lf 127008023044291) (lf 15772442819) (lf 3424599))) (node (node (node (lf 1417349) (lf 10200743943) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 7822230220957885309060) (lf 116558433779736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136351858458776) (lf 136904298930329) (lf 17249067249)) (node (node (lf 12684861589) (lf 139652204838996) (lf 12684861589) (lf 12684861589)) (lf 13624713411) (lf 123710025195679) (lf 3457327)) (node (lf 6641602578041397330052) (lf 936859236700815496) (lf 127008828350631) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 5167996997) (lf 8121000009)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 121510330785941) (lf 132507124760752)) (node (node (lf 1261025489527668744) (lf 131952670539816) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124077) (lf 990912328639266970) (lf 3178761)) (node (node (lf 14966841503) (lf 136354475212896) (lf 14966841503) (lf 14966841503)) (lf 117111747289283) (lf 53332689952801) (lf 3375425))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 6376005711) (lf 129207784521898)) (node (node (lf 14161191059) (lf 12482723857) (lf 14161191059) (lf 14161191059)) (lf 169328817643556) (lf 1540282755446259734) (lf 1040491)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341807) (lf 14832853205) (lf 3522835)) (node (node (lf 1306066984232058915) (lf 139654620758136) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 47834057990211) (lf 8302034753247350751392) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 15436128358) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094042157) (lf 1712209) (lf 69826438291535)) (node (node (lf 99516071190675) (lf 15704342545) (lf 99516071190675) (lf 99516071190675)) (lf 4228177943) (lf 123709622509721) (lf 8523604031)) (node (node (lf 2214830101) (lf 128656283091016) (lf 2214830101) (lf 2214830101)) (lf 4228358177) (lf 53332690034719) (lf 3277083)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 125909316706469) (lf 3359067))) (node (node (node (lf 1679533) (lf 12080021511) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 14698586323) (lf 140203773485231)) (node (node (lf 5838675991) (lf 125354526933016) (lf 5838675991) (lf 5838675991)) (lf 105016045559987) (lf 9150593986187843240088) (lf 141304358904033)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 14161600707) (lf 140202833862815) (lf 3260721)) (node (lf 8412526040113757855876) (lf 1663051) (lf 127008761233574) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 630853) (lf 8121098281)) (node (node (lf 663569) (lf 16107044871) (lf 663569) (lf 663569)) (lf 97318524526761) (lf 121510330671253) (lf 1859795)) (node (node (lf 119307280507017) (lf 109963242962996) (lf 119307280507017) (lf 119307280507017)) (lf 4094074909) (lf 53332555817037) (lf 3178765)) (node (node (lf 6509830175) (lf 131956697071716) (lf 6509830175) (lf 6509830175)) (lf 125907840344261) (lf 1585320401457250336) (lf 3522881))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 7449862223) (lf 7181475885)) (node (node (lf 12013756563) (lf 14227767313) (lf 12013756563) (lf 12013756563)) (lf 103916265447603) (lf 122609976533143) (lf 876603)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (lf 516127) (lf 123709890928845) (lf 3277077)) (node (lf 15235063971) (lf 98531217821735768159698950) (lf 9445746396616225063072) (lf 3342673))) (node (node (node (lf 630801) (lf 16107217008) (lf 630801) (lf 630801)) (lf 499757) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 117110136283283) (lf 16643981329) (lf 117110136283283) (lf 117110136283283)) (lf 20804059158) (lf 123709622493385) (lf 141304358756543)) (node (node (lf 6241624093) (lf 117661971955796) (lf 6241624093) (lf 6241624093)) (lf 175926021586976) (lf 69825498701903) (lf 3359011)) (node (lf 125905424130211) (lf 114912455614661) (lf 125909249589412) (lf 3375457))) (node (node (node (lf 647185) (lf 13422362631) (lf 647185) (lf 647185)) (lf 11879702699) (lf 14430134467) (lf 9372026984762365821102)) (node (node (lf 118207768879251) (lf 136349643374616) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648923) (lf 12765570287955624935450) (lf 1157564758855909600)) (node (node (lf 4228112407) (lf 139652339056726) (lf 4228112407) (lf 4228112407)) (lf 8338874188302428700867) (lf 140202699612367) (lf 3424565)) (node (lf 6912548903) (lf 129206509478091) (lf 8121016421) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 14832738507) (lf 876587)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 1080961229026328720) (lf 990909030104334484) (lf 2039929)) (node (node (lf 119309428007061) (lf 123157382692916) (lf 119309428007061) (lf 119309428007061)) (lf 12685107381) (lf 53332555767885) (lf 3293453)) (node (node (lf 87046200935750735069642768) (lf 131956831289446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8412634141899923931268) (lf 141302345490649) (lf 3178821))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 16040730831) (lf 1639368545190641708)) (node (node (lf 29138736029715) (lf 14630469649) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995733) (lf 999917878962077846) (lf 2097372)) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 15101304989) (lf 3277079)) (node (lf 15235113123) (lf 118211393167559) (lf 15369789603) (lf 3490133))) (node (node (node (lf 1286289) (lf 17046741118) (lf 1286289) (lf 1286289)) (lf 11879686309) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 117110136348821) (lf 92369177608216) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280857) (lf 119311307448473) (lf 140754602934462)) (node (node (lf 14832345243) (lf 126458065109076) (lf 14832345243) (lf 14832345243)) (lf 5033730115) (lf 69825364418591) (lf 3211559)) (node (lf 99517413531813) (lf 119311039013061) (lf 6912794663) (lf 3490145))) (node (node (node (lf 1695889) (lf 14362001415) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 8043744303020015894674) (lf 7584211025)) (node (node (lf 963853893275631750) (lf 109962437656616) (lf 963853893275631750) (lf 963853893275631750)) (lf 102816351084699) (lf 121510733439179) (lf 3219847)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (lf 46734412128323) (lf 9371954918371161194702) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 120410416439491) (lf 7584145481) (lf 3449251))))) (node (node (node (node (node (lf 548899) (lf 3195259) (lf 548899) (lf 548899)) (lf 1035920284480454790) (lf 1053955576194228418) (lf 8121098341)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 1531274456545656852) (lf 141303419117745)) (node (node (lf 1261025489527685140) (lf 125355600674856) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855786745484361882) (lf 999920078253867210) (lf 3514795)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 97926681079912863791333380) (lf 9371950412022486253726) (lf 3391803))) (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 828759099802157192) (lf 1695823) (lf 130857656139978)) (node (node (lf 10134659219) (lf 11275477032) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 7969822190145161560200) (lf 136351522422836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 851282596235411612) (lf 15101305051) (lf 3260687)) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (lf 47833655337027) (lf 141302345441489) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 15301640197) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703019) (lf 16040714439) (lf 69826572574799)) (node (node (lf 46732801187861) (lf 15302008932) (lf 46732801187861) (lf 46732801187861)) (lf 828761849185206420) (lf 119311441764505) (lf 17181671612)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 139650796044462) (lf 53332690034775) (lf 3522841)) (node (lf 55528894275619) (lf 127008023109831) (lf 15772442787) (lf 3473751))) (node (node (node (lf 1679493) (lf 10201653272) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 8855446076609906933904) (lf 131407411994831)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 136351858360472) (lf 136903761928345) (lf 17249067233)) (node (node (lf 14832345237) (lf 119861129461846) (lf 14832345237) (lf 14832345237)) (lf 14161584323) (lf 123710025162959) (lf 3178801)) (node (lf 8412490009117514285188) (lf 972888033719779464) (lf 130857387704518) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 5436448837) (lf 8120999977)) (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 7583703085) (lf 121510599237829) (lf 1153054011731607728)) (node (node (lf 101715094462613) (lf 136350717116456) (lf 101715094462613) (lf 101715094462613)) (lf 4094124061) (lf 999919527894007962) (lf 3211529)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125907840311491) (lf 1585320401457348688) (lf 3408193))) (node (node (node (lf 1613957) (lf 12482723845) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 10403111059) (lf 12483436602) (lf 10403111059) (lf 10403111059)) (lf 169328817643540) (lf 1540282755446259734) (lf 1040475)) (node (node (lf 10404369013426501156891) (lf 117660227125306) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341791) (lf 121510733455517) (lf 3178773)) (node (lf 11208532131) (lf 56630687883331) (lf 9445746397716005191840) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 15704342533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 401453) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 117108257235091) (lf 15704662122) (lf 117108257235091) (lf 117108257235091)) (lf 170428463366166) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 6241394717) (lf 131954818023496) (lf 6241394717) (lf 6241394717)) (lf 4094042145) (lf 53332690001999) (lf 3211553)) (node (lf 88255274378863047984037892) (lf 1646665) (lf 15369781444) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 12080701492) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 14295916739) (lf 140203773452495)) (node (node (lf 5838659603) (lf 126454038577176) (lf 5838659603) (lf 5838659603)) (lf 105016045559979) (lf 9150593986187843141784) (lf 17249018097)) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (lf 15235342531) (lf 122610245099727) (lf 3309873)) (node (lf 1368103) (lf 12175328513094859710530) (lf 130857387475110) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 1105925) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 761933) (lf 7583899689)) (node (node (lf 1187977) (lf 16107233392) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 990910679573217476) (lf 1859763)) (node (node (lf 119309428007063) (lf 116560312827956) (lf 119309428007063) (lf 119309428007063)) (lf 11658617006051033448476) (lf 53332555816989) (lf 3195149)) (node (node (lf 2214830105) (lf 136354743648356) (lf 2214830105) (lf 2214830105)) (lf 125908377215173) (lf 1585320401323032608) (lf 3547567))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 14027448523) (lf 7584129101)) (node (node (lf 14161240211) (lf 14228267092) (lf 14161240211) (lf 14161240211)) (lf 101716973740197) (lf 999917878962176198) (lf 745531)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 1040447) (lf 15101305045) (lf 3326229)) (node (lf 11476983971) (lf 113812943986883) (lf 15504023779) (lf 3375445))) (node (node (node (lf 368669) (lf 16643981317) (lf 368669) (lf 368669)) (lf 11879686315) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 99516339658901) (lf 16644186232) (lf 99516339658901) (lf 99516339658901)) (lf 170428463366166) (lf 136904298930389) (lf 140203773386943)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 175925887369248) (lf 69825498701855) (lf 3391779)) (node (lf 99517413499043) (lf 119310502125765) (lf 125909249589412) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 14430134419) (lf 9372026984762097385646)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (lf 103916399583387) (lf 122610379350227) (lf 3162371)) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 140202699612319) (lf 3506485)) (node (lf 3154436131) (lf 120410282221763) (lf 6913040457) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 828759099802173604) (lf 14027432133) (lf 131407411962059)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 990910679573102740) (lf 3080313)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107373) (lf 53332555767837) (lf 3326221)) (node (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (lf 8412670170696942895236) (lf 123710025179297) (lf 3342661))) (node (node (node (lf 1630343) (lf 14630469637) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 13893198023) (lf 1957999)) (node (node (lf 46732801122323) (lf 14630920282) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 999917328870719638) (lf 2097340)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (lf 8523341871) (lf 14832804045) (lf 3375385)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 15772475619) (lf 3539285))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (lf 5033746499) (lf 123710025195735) (lf 3227943)) (node (lf 125905692598437) (lf 119310502109321) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 1302663) (lf 14362402902) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 1744981) (lf 7584210993)) (node (node (lf 963857191877664902) (lf 116559507521576) (lf 963857191877664902) (lf 963857191877664902)) (lf 855787295844221098) (lf 121510733439131) (lf 3227907)) (node (node (lf 12819112095) (lf 131956025983066) (lf 12819112095) (lf 12819112095)) (lf 55531042021443) (lf 8265145767599913156766) (lf 3424567)) (node (lf 127004935774371) (lf 129206509461699) (lf 7584145449) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a61bd898f1186221c094823d13ce022c1a186fd12b227944fa89690dee261431186250dc21b6c4fd86e3131a1a7c3fc87030ee6286c362830913d60c74202891d083626f250dc37b131e230c4438129047a279c045834313ca188c37e89f50db625a450a89590dee26143128a198a22285a4f3c6fd12b20dec4c7812913ca27d44b486f7130a189411b88c3108a0fd403783210d8a14444f38a178902283e1bb85ce93eb188c312823d047e230c443884513821c5c045843f07fe110425f801d01621a6a38bc3430af61b8237ec9e5025208dc46188450dfa10742a0806e8dfb04a44f28625047e221c42286c513d60bcc00e84710d350dee4f28129047a08fc11b88c3110e2114357837b12ee100c20083fb0f320074045806f02860a9c2998a128def230c4438129047a279411b884513ea0c8403783f5011605ac20e840b047e27ac00e809f063a247417783090c4623044428843141e1b843718545131a1a7c3fb87f90ff61c2c38187050f821dcc3c884a5055e0ab406380c5038e073402d87150e2e1be437e86f70e421d3c004819d075a0d4c199807693eb1b1409489e50c46189411e823f046e230c4438845118222144218511083a279c037814b142e0ca41a1808b13ea10fc220801d0db2027c37186e5131a262c240869f06fe0e143fb870b0c721dec02d82d10e2a07bc37c85f10dee261c0fc8008942f04a44f282371186211420e806f02ba14cc4bb814b13ce144431183ed047a0ba444388c110861b6c18086e10dc61b9414f8545088226344c5891d0116120c240869f02d602fc1c287f70e161f3427a812b0e921be44f6c71513d9279e09489e50c4608f411b88c3110e211420e806f0a6625dc357898f142a1b6c36c834313cd28563dc87030ff21a7c371898c94270c040c685089423050c2844a0f8252279431186c305de0dec36d898e93cf110404549e593ca1a544f38626941b03b41694a0b87061202502c1f505a12806254848313e728043e049e7908a221c094823f13ca1e644bb86af131e279c4f949ed8c72016a4f2c129047a08dc4618887108a27944f6898f0d5e25dc0a081430276022c4ec806f0c4e14c4224850693db04a44f282fd13da188434d49ed93ce27b24f2ca0513ce279428789770d5e263c4f6c6270d7e16fc37286e3130e27b44c54a0593ce279428789770d5e263c4f9c6550cca262c4c389f30d7d27964f38129047e08dc4f289770d5e263c50286270da21afa502c6970d7e1b5418049e59186221c422850d13ca14cc03749fb8aee15d404549e793ce263c09482ef05e608dc4618845064201bc4fd8a0494131c0c3b982ae940b28144c58a07130e27b4371869b0c421b6a503c5bf0d35281637286550db527ee34a86270caa19944c5898713e61af421189fa940702fc24149f787560e0c4fb848114031c2c3db49fb8be6173c4c249f98e1627de3e084a493e71b8c4f6c5fb1319275600481cd13a9279e09482f7047e08dc4618887108a1abc4bb832100de2796298850d0f3311ec23c801c8253230c42281290f321a5434b830513ca279c4c786af12ee0c8418f850d13d314c403749e793ca04a43cc8697060e230c443834313cd279609487990d2e0c1418388c3110e21141bd898f06860d0404583f513d11e6644388c30f32263c4f689e50c5127b63cc898f0252221c422834306060c1c15282a7003a18b44f5c8c3108a0fe44f4c321063e01ba3ccc129110e211435789770c5a100c1bd83050e470a94153801c86f70c844f541299186221c422812902b60dec0a0814313b218a44f2898f13d627a21bdc9ed025304a446188871182221442189f7013e050c05782a7016e04dc054813d12ee0bfc357832913e6263c1a0808b13d218a421383f5087e11041f685b90b7e12fc36286bf130a261c4b485110a861b8c4c6869f0fee1c2c3bd87990f9a0b4416984f503f207ec07880ed094601dc47587230dfa1bec004836106f60ddc4fd894693ef221c42289d913ee276c00e82a513f127de4bb86af131e27dc4c68845110e276431486550cca27fe4c589fd8bf6261a4fdc4dd093527de422888713f60a9417c801d13b625dc4fb86af030e27bc4c749fb908a221c4ec89f985fe27cc31449f792ee051c357815d131e1b8c36049f59186221c20183ff12ee022c3578341131d27ce0c288c3110e0a1c045844313d127b64bb86af131e27a44618887108a0bc40ad831f00de0fe420e83f513da04f40c3801d0b8e18a432a866513e3262c4c385fb131a27be37186dc93db25dc357898f1186221c045866d0c5216e42df86bd0dca1b8c4d849eb918621143578977063e0fec03749e99186221c422862d0c5617142e3801d028604f44bb86af13ca263a4f3c62b13cb19b4335808a93c71c8c4f0c05b0dfa1c5a4efc6311311277637b800893b71714201862c93b317142e3801c93af00244eac05b0dee201438a49d3901e1dea4e8c31f0d89273e20085750a0d27361e084b6876f0edc1fe8374939707e40fd89c9801201dc37d88090e45271e3918076938b02ec05c49c386d20d9431349c188ea11dc00e49bf83fe17b24dec2ad0382175a4ddc3910bad26e61cb85ce936f17ec30389870b6e26124dac9210bf624924d9c95d0bf625824d8c9af132e267c2f989a8935f26bc4c885fb132926be2fa86071339) (ReplayFast.packedGroup 6 0x984037482790ae1d1441188271075210e16e86a69077009c0128023106620ac15887770e0e1a8c3de883a90670b743524827904e20ca41dc4df14fd20ce42b87451046009c01186a909be139c27284d3106e20cc421883b090a1edc38587c1101a299c42d83370d5a154442784a50d9e0e941d5863f10962b862df85e694cf1b8c42b482790ae1d14411802500460b7416f882b104e0ac43b8870b101a1b8c42d86ad066e213c53386ef0de207bc0fa88531086212c2df85ed0bd218fc30b86cf106615441e0883a8dfb195437e4adf88c2194c3444add945e129256dc7fd0f892b662a889f309492b5e40787c08e8b03b43a24ad586461afa3b9c5b90d351d1641d80e70ee61d1442b4ad38a4e1b0a568c31d146314b436247458d3e009c01180210ff2200438187070f721d14242810d146220da52bc0250046295a567c5b90ba11cae29b86c68e0301dc380872a8ee703b43b94acd88ae1652565c3090d7d2b2634b86288ee7039c3b9883a958f050c2874773958e1dcc42184cb0d452a862398aa0958f1dcc37888428ee7205c01380250046008400f819b021a1d043a187030e0a1dcc3dc87d905621214415883708d6131450e84bb0a8a164c288849709320d8c06a801d05421a6c2e185bd1096211c52285f9104d2aa65548486958b1ee4561c80b0fad2b0628886bc957f0d8c1e54abd863a1b1255dc143060d2ae62aa86ce956f01bc1cc85d6956b15e4559c66f0db12ac61e085e6955f290c3ea4aad95461d0252dc6db14b61b72555c28301152aa63dd8597154f1c143ec4aa58f1e2a8e40587729543157c25c4a9f821a200454ec7df0e892a6e32585e095330e4c24b4a978ef62a56407878c95271c143fd4749900a1d2233fc67f06a92a460c6834a951f1444546c3090d812a2e14f83008e9720243a54a8986aa1a042ca4a8788061432542c31d06012a0e16085d695031bcc35e4a7f890a20da53ec6e70d7929ee2b784010a1d29e61c6849694ef196c36d4a7594861dc2539c4c50d5129c62658a6f8dd61a8a536c02700461212535c46b097529a626786a294cf009401182b105a2274c3b84a658ae612fa531c31d0d7d298651e877a94bf07842e84a5d94aa0ab23bcc7090ef1296e2bd8663011529662428a5394a61ee252bc2b114ab1dcc529c7030ff21a7a528c7070f79293e37886a6949b0ac43de8a4b8fbe1dda524c80b0f71291616d86a8946329145184a47872e1762522c46b098212e42b4855f10b61abc41f4a43901e2032520c571097d28fe4068a3d8e161fdc34f475f8fea1d7a51dc02500460ac251cc3c1145128de1cb83ea946b136c3514a338a6e1af2518c19b108528be3e287fd102128b61e085ec8f4b1fd43d24a2b8b6e26e2514c46b098612ea4f3c9e70ee5289e1e084cf0bda1a5425d4a25884601ba511c6eb09ca1a9a510c41d0d79287623584c5097126de22389b6943719c4223808a93f708fc31749b7850e022a37ec6e90db10dee2e1801c82530dec36289b70dfa0dec09489890d5a263c35989771186221c4228321063e01bc4fd850b07e627f437049fb825226244db86fd0d5a263c17886e0936f27ec50d82f5136d286e1bd86bd02522624359897713f6140c0a186ad131e221c42286e30dca26344c5869b0c0e26142dd8a1c93f704a44c486ad131e221c46186b312ee27ec1a0884514361a643cc8a1f84720c1a50dc12913121ab44c7884511861acc4bb837b110e27ec1a086bd0dc615c44b4898d0d3e1fe438187730fee1c2c3e085450a1a1b141848321063a0c7c48e806f07ee0abc05d84a901ce1c8c18380b90472007237ec37b02522624356898f0dfa27c636886bc8dfb0dec09489890d5a263c35989771186221c37e86d313fa110c28582f10d811bf609489890d5a263c37e866f0cc227c237ec37b025226243598977136e1bf44f5c69905ea142237ec12913121ab44c786dd0dc626344db86e51316286c4618845064201bc1bd86b312ee221c4f58509060e142c34a8799083606c437e49eb82522624356898f0d6627ac4bb4a1d8b7a007250dc31f136f1b141bdc12913121ab44c786b312ee230c44388450a6214cc037831f136e27f450d86dd06f61b8250dc9fb09f62856117830293fb0d0c1a0808a86f704a44c486b312ee0dec356898f0d321b944c582a7110e2114152801d0d2e14c4461853300de0c7c36986d113fa0c0c287825906ca1bf62eb86fc93fb04a44c486b312ee1ab44c786e3131a1b944c589b713d7221c4618141011619c44fe49b786f60a9c4438845054a007434c86970252262435989770a5a256428886ad131e15d41fe850f05f21b8436e8447142a0dd437bc37709010dee09489890d6625dc29888c3108a14cc037831f0d5a263c443837b05fe0c0411984ff028626dc00e437b86f604a44c486b312ee14c446188450a6601bc18f86ad131e221c1a18341011627ec37b830509fe050c443884513d6007450e8a1b130928762de869a94371ab44c789f50c62262a4fac6610dca1b624f5c6ad131e26de4db86be93cf202c3fc49e581e203bc4e547e38fe61f8a4dbc6e513161a6c2dd86fd8c62261237bc23305f61e64287437b8252262435989770a62230c422853300de0c7c356898f110e13f427c8501060a0c0411783430116110c36c869b0dc61b944c689b71315)) (q (ReplayFast.packedGroup 6 0x1b8c3858ba38dc61a92385c697116e22ec03d88630e16139c41982df11662e8c5d28205175217444634ba993ee0e0c46584810bda1edc5d3c3a513f12e964598697117622dc03e8863003606e41e485d10bda231c4fb88ca9747017c41081b303c91c2e45b88bb114613ac38588ab053e22bc5d0cb6101fe2d6a385cb89165503fe3e487df0f0502ce059807900fa13dc2bf84fb173a151428880fe8913005c00c85c881ff1a6c03c88631742235c371870b140e16dc1bd88c7091202e4352811701fd1c2e45b88bb118601f4431882111962e8c2dd85bd079a00745d288b309d60eac25287c10e161edc24180bb0172045c3524ba5813a025c27388a307ca066c1bb848115db2bb43dc4ba3919622dc45d88c713ee22cc04e809717460dbc1b483e49747027404b807d10c6018441083cd07420f925d0c8b711761a7427487078d3e027404b87f70ff21c2c38187c10f72129424083a506ee0f921bdc863104217041bd44f7916e22ec2a285110132025c2cc84f70e0e235c34f87f70ff21c2c38187c10f72120c05d8121173f2d844514b9d916e1c1c46b84f70a8a14444618099012e2a9c451812101762c96592869e954f066c34f8593154e1fea383c07d00f21c1c2cd86e30b091c1e38386a69737161429385868e0f1c1c2cd86a28e0f13dc45d85450a2201f403c88c30b0a1b8c38388ab05ba228c5ccc0ed033612a43e0870b0faa164a383c8b70132025c5c588a3024202ec24187bd0e0e1ddc5cbcacb055d2e4e0cd859289ef151403e807910c613dc2c28b9711ae1b8c5c980fe972f22ec0738a3c89ef039c45d854509ee235c51ec4a9140328f43e044f7916e14442a2859b09ee22ac07388bb1726228c0628a009727039c45d8099012e01e44318101002e029c05780b1024e0b7c4538b930f061c1c3e484a8972701ec02f82d505a607d419483370656232c46d88af0db60c1c332824289ef026404b807910c613dc5c988d701fe0b740934b9381ce22ec04e8099012e01e443184a90f821c2c3db848106ee03fc09382d9114e18641f588b289ef039c45d80bb140102ce03e807900c2017427b85870a861b9c05986be970b2b5c3fb40b389ee018402e85430b3201e403e85870dce2e1445f86990d2a22dc45d85450a2202cc5c988a2972b173c4634b9380fa2c7c5b087c10e161edc5c989dd11552e4e03d805f063a09043168b918d66233a5c7c631118d2e3603c805d016e051a059c8b70132025c03c8863171e2e340594b8f9176026404b807910c602cc04c80970176120c15f87b7024a2e1e38580e7170d02ce09080b302012e3602e8821015a038a5c5c0c509062e263db80ed0e162e1e3e084a896f32de41574b858036005c27b806100ba150c2b4847c970701ec03c831d06892e0604e809b0caa1a3a5bfc6ad119d2df622b8b7b8a8e163a5bccad70ee12dd61e888ce96e70e941f24b2f85ea051252cc8cf14b22cba5b0c0ed0951296652c88ce968f1ba43524489919e122431888d314b31bbc5a344898912228c46b8a591186138c5b94a5991ae12244518a59117613445b94a598b12235c24488a316ea1284274848911462dd445b80bb023a172c04e809b012e218c02f88210c1e17d45b088a7119608940d781eb019a00741dd83e506ee29625bbc8d316ca0f425bac4df09ba235c5b9c60d11652dc61598b6f86121b125b6c2db0d492da60c985948913122408188cf00fa018402e88210c62234c5b486ef0de6235c461819b0d3e1fec38287d90d8a144424885430b26038427684730a8a00640548b6b880e143a5b4c4890d7d2d9e37286be8913040c2444b658dca1af25b1ca5505652d8604d80970c1e089c45347098e121e52244c8cf00fa018402e88210d6a1acc45788bf063a039406f84910912006405484070a192d7e168820d06a12d76076810896b703b45acc32b05a52d5e37986c696ab14443624b5385420a8c00e4b518dde1a925a7c2bd0d892d363bd880f0e7d2d2e37186bc969314b435e4b4796622cba1e8c6ad11b5065e25583d1021103060cb80c1020d2d16004875d0df7202437d4b438332278e4f18076968303b4255425184a2092c1ab4b3f81da0b5259ec0c1055d2cee062848496730c2c1a94b3786160ab259ac8c716672cbc46747158e2a016a598c09d01361a4a597c63111a52cb604e809b0cb61a32595c4e71146277606284828df31be44ee4b2987561292592cb2510012c9e30388d2964b29442414b23818a0aba590c3e5116529ee2398a7a963f1a6c1b88b1109fa1af23d7c8050f5d2c761b2841b07412c6e2368508963302c407d4b178cbe2c5610185e89627265c33d860913620f044a84b1194421012587c42307352c3600d83c50bce17b432f82049617108c1d04af995f22c2c47e860b12912c2e30b8609120d2c2632f8690960f026404e88bb1186132c2d94b05807600fc25f887e9607254c308899895f32be44ca4b01805a00bc41a860515ff184457ec84d109216dc2ea40438086043257dc975098a259257cc94f0c22243257acaf515ef252c308890895eb17dc2fc88fc93d314cc4f44af3877e179a535c4c714d52bc60ea8aef8b7a1742576c7030fae164a575c6950ba11eb63f987ac95d316dc2e74ae78a8e164a572c3a50be12b8e0ed85d094ff0cac533c1ef05a109ae13583549077) (q (ReplayFast.packedGroup 6 0xbf4391870313b62dd2614cb07117611cc60f88d70d36276403d805f1042218c03e806106d6101c39188af1706133c431807d06d60f2c03084070cca2e5635888da93b3307c46b8bfd13b11d0e3fe874293b302cc58388bb183e235c23984b70a5a01ec03c834b18521bbc46988db08e601ec02f882110c601f44ec8b950cee2e0c5bf4b9588e62764410806117560f14459839b0c122e52614cc1f0d46235a613c2e10d5130961a98a9705a5308e312850e971f130c5c74c1f9176307c46d8b0708e602cc61184bf01ce0cdc5ea477b8ef60b4a3c2c7970f09308e60f8b8d11a630844658b070a5a22dc03d807d0a222ed433c869f0ff2202c3dc84810bea0ddc5dc4b838d36189c314840303762e0a610cb0708e602cc03d805f1042218c03e8061078a308434d87231822143c20386530c5206ec1204c218bc62ed260fcb8d1782234a60ec0fb16d700640578b6a983702841694baf8b7226c25c6cb8d175d276634b882110c61ac435688af119e27640a1850f183318941834b8d8bf6181c5c64c1786521c0c19588ae975f2c1c2398baf0d3602cc5838473097e2e0403c8863163213446094c15866e236a381c0b30e052ebe5d783c11827184c4594c1180f20174607c0b50289303600c83c501f612fa605c4730d3530261c1848697ff20844318b530d352f8619482d2976302bc1804b818c262ec44594b0797c2231c58388d717022c9a5c8c6e50cb61b625c0c8bf17fe1abc46d8b8117212ffe3728bfe980f0f2c00c801b06de2f66154869a960f2c1c5ec86a2980b0d4c1a8819b0522228c16f88a68f2b1e543cb87e10b252f6645f86e317b1300e19b82d29763027404b85fb17620fa2600c1b30bad2ffe5ec88be946f027404b8a3697c32f8445f8b9100fa01842dc8627080a2fc61b285ce97d30a7c34d4be1960e01ec02f805d1042218c03e806117d22fec5f088d717fe173c2e886a317e21bc42a183910916101434d862d17071c8c1204b1f80be017403e86e30d7e1b745c1832705de0bb458f862c97ff01ec03e867517fb1b8c3514be197d22f845fdc07b00fa16e42db867297c322fc5ec85cf160e018402e8099013a02cc5fd8543072e2f825fdc6e70b652fe61d58bf7973a2fd64d784a497e70a8c34d4bf180fa018400d81b1080a18b25f4c8bf17d219545ec4bd1813a026c37786928ff71ff43fd869e966311ac25b4b07917e02cc5e885890b462cc445d8b0711ae2f642648be094971ef452582ae97db03b45b08337173f03fc1694b31917e2f645e885a31662235c26b80b30dba0ca427288a3116e14445cf88af17da298c4554bef802e006c23e4bed81da031424182d317d7274c3db4b9f81661b7403d807905d20d12598cbd10b4602cc5cf88bf0ab2236c59888cb0db219945f4cb91117d2cc659885fb11a5279616989e505a11c96392807697bb0eac5a04b9f917e2f645e8869f173e138c5f04b9f8fee203c3e08b9e97a322fc02e80610a862f4426e84df1166235c3578b2d965a236a5e8c8c30a222f7446b84c51176151c5e84bdf8fb21ff43e28b6097a313145e888ba97bb1abc46d88a3091e230c2888be1098622ec2a38bdd0ffa2f7a5f3c45717cb066c2cb4be38a8e2d825f0cb2d11652f7e3ec8b9297bb027404b87c516e612925ecc6af11b52f5e58c869a8eff1dfc1694b2d8c02184c4658b2d11a51c0e38186dc97ab298416947dd8fbe1f725c7c46b13992e365ec88ca943300640a18b6a8e071b8c37287028e0b1c1405d8775055d1c0e35d80b300f601e402f805d0dc21c0c17f83011432051c5c6801717aa1a6a50cc4ff02862f5c34d470391ae0a9c15280b30dc2234c35d807b00f2017c02e8703028e0c0c1218665175d1c0e43188210e461a5c46980b30a5a22dc5ed88cf171e1a7c3fc87030f7228625edc6990806143c17e89da97b316dc46346238c46101a5ebc07d00f6218c410837b13b219ca5eac62104852f4e34b862697a3137c26b88a31732230a5e7c5b70ba12f1e08282ae935f2b5c3ea40b3935e02cc03e80790a5a14dc2bf410f80f2218c08780a701f526be4d78bc6979b19dc3134bcb81b6049a5e4c8c70c62233a5e3c0b300fa01e429685370b0526be0598bc111a62f1c46b861311662f040598bc711ae027404b84c307d60fa41cb83c1135d27ee2e389fa978f1b8c5e2c4c50d452f0e06a82c89783027404d86e50d252efe17180db05cd2e6e244869a8167018402e80b3173615a42b885429737151446d8b9b177e234a421c4d310852efe04e809b176a18fc34986ef11ae2ef651f8bbb866e1b3a5dac09d01361a325d6c09d01361bbc3484b9b80c201745cd854309f202cc23988c30a22236c45b85450d5a233c5d688d7176a22cc5ce87d70e061ee4240837707062ee64638bb78b72173a5dac8db0d6222bc35688cf1756232c267809d012e0fa4431882107721c8c34d85b9176717cc4634bad975a1a7a5d8c3c111952eb630988b30d6222bc35688cf0ff21c0c3dc848106ee2eb45d7c5fb11952eb643188210b7e0f041ba87230d352eae04e80970782133c1f44ba9899e1aa25d2c0c505612e7622b858e9737236c059855f0d5e22fa3bfc8110e171ff43bf4707818a2c9227bc5bf0c4d02ce03e8079173613dc5ce854501661c2c27b8b9d116e235c27488bb0a8a1444383470b8a22) (ReplayFast.packedGroup 6 0x3ee01d80fa81fb00ec07e4205807a0812080c03b02010e6e017839a81cb00ac072429d81360a720f6c02d03d9068e04c81a2840f00f41034209807a08221d0c02f07410e76017839c874700bc1d141eb805a07aa0f3c02d03cd07a601681e883cb00b40f247bb88361eea58ec02f163931960768bd484af095c14e4c638802189a630c68b087a1a4a62fc4010b7e199c3134c5d88e612da62dc3630bd931661d285ec8ffb200c34f47758ffa1dd262bc1df0ba131563138c538836173a628c1870601313e11b82fe8e431c8403b4c4d8ad21b72138c5df05a109be138826f05a130b661685d88e3b016c3e9871c989703b416a80ff09591bee37d800898932b2417f4c4784d2099c1684c45847a0bfa621c1c10bb11aae27386aa988306c40f54c3f8092047a0dcc1b9036e0bfa61ec3d70b9d30ee02484e7024930e62888592986f03b44724a2f945e2d8261ac4e70d51174e0ea85d2986708fc17f4c31877212ea617c29f05fd30b60e082ac98570e2c2e74bb1854e2ec2614c3b9096d30762b886e0982318c44af4bb3872a173a5cfc5bf0c512e6e13e8628968302dc5cd476780ee1c843b347a1900a1e8254acb9f16810d260c4818d14390d1e1a48085068d1f060cd8b6106a62a543e04b95879210e4223868c9707150429f806e8a7b14ec29e806e960b152c553421984320faa538c54f0b2a10ac2524a5b80d601b419349fd858e0b0c0b280e08bab00bc2ea49c1982227044478b0510de1ba45b6886b14d2181443b49c386560b424e0cc1d172a1ba452d89c104f2198c3748b950db215a460e8a6917661a3a4e0cb95183a30443748a69011615ec0c48a711766270c23a83cb097a134c4fe86e9160a27045ca8b8293831a5435282db105a247c4e08c0583aa17424fecc1d172a022c2bd86e90dfa27f45828c050d4a0b6c49186b51225301660886e914d22bd25c1c6a505c22d9c34983230535270e374857b03122e5460e89fd182229a44e184bf07960dbc34d8b67056a1a92582cc11183a1ba45348b9509420aac5c1857108e61b7436c8b0513fa198c045818913852e0e6028b82982330745ca86e90cb62e4435186db0af612c42f78aab807a2aaa602cc1d172a1ba432a8b670db6301417789fd0c5600545884b83983a1ba45ca8b67182230845c188830d66224a610c663183f0d0436d4c1d8af227d2348c2970cc61a4260bc02b005e126a608c6e9172a301433082ab0d46133c2658bb30d7a1a4c0b48c0784be0c9a602c6e90db21b6c2bd834517f709e43454bb988d6131424c4bb388c6108435e4b9589420bf45b24b83811627f42bd86dc96a7226c0454b1f831212fa4e1cc07097d203600c801b17b10dc6284850b06e2101a390c8050e411eee1b284068f7300ac017849c87a30dec46b88c701660f44465860711a62e445da88db0ca62dfa3ccc1c90e070c4c15643d186f6235c2fa88c686f72f44469837b11962ecc1e88bd105fa2c1c29388c306f6232c250809d012e218c03e85110f3222cc1d587b911b61c0c2a88bf48f732f441bd80b300f601f4590867317f62c7a1e8cbd111a62c1c29388c30f721b8c05986dd06520f443dd87fd0f221b8c35f8309180a1a921e8cb070a2214b445b848101660dec4658bd111a60f441bb85f317711f160cd83528f73144405982fd06f62c1c29388c30a5a22dc5e883d111a601ec410807d00c2236c33b855116a6204440687b90ffa203c1bb89c307361eec3e287d5090e139c2548593020a228a5a9c37b11962f444698645160e149c46182fd165715445dd43d180f601f4467867307a22c8637186d894b31ba4351479987d60fa41c583cc8e4713f434d437b86f602cc52c837b160e16fc391882110c61e6427e877b15872e5445747b9813a025c408880d0ffa203c3e287d5094a2e741d28b208ef708fc3164723960e14b43918b3511860dec2df82fd0166144434d877b118e22dc2df84a11042218c03e806107421ef44558b2b11660f241c185e70902194c33287b915861c0a595c09d012e0fac1f284e716560e9445187b701da203c3e084aa8f7b20844318b528ef7100c2878bdb18211c8e1bd8bd7166a230c2df8b0705fa01ec02f882110c6144429688b70b9e17441bb84810f6e1ee4407880b0f821f5c3de866511b61c0c2a888b3094a0e2c1d286b10bda22bc0d787230ef51ef62df85e90f7a2e0a5ebc09d0136194c3464b7589b628da59ac527160d2cce3fe87ba94b31b8c4ecc6650db11c0e46988db0aa22e721bdc37b0e06233a3dec1af0f311c0e38186a286f70dec2db8a59118d0dee5e888cf06f61c0e37183d086f72c1c59988c70d4a2084431837b05ba1c0c2ea82b703b61dee3cc869a8e07228c17e80ed09422c1c293852d09d622dc03d807d0a220ddc1eb84810bce1edc33a880f182e1dea1bdcb33118e22ac35f8b070a5a22dc28883090b9e17441bb81c109021ef43ef877705590bf658380b300f2218c45d8473183e235c4ec84d305fa12fc5eb88bb0166307c46b8b0705fa276438180b3160e22ec2398c1f11ae0bf425f837b1196276426788b30b7217dc463470388e612fc269807910c601f40308c1c86f701f4030837b0b7e2daa17ec8bb183e235c4ec84cf10c601f417e836f079630842df85b716690bf658388bb08e602cc41088630d3630a42878c1105f2)))) (q (q (ReplayFast.packedGroup 6 0x11ac24d4d2382c6049a690c1790a9e271a68fca55055d347600987c89a37004c3fa4d198d3e2262650cca10195345e05084a89a2b113c2ca4745804600843a281089a271ddc54e81089a230e5c24b41c38386275a687c391092d34363a487149a1710cc2524d078e42341c4e34b97972e342635889289a0f1c541be86fa9a0b0f0425f4d038aa212a2680c6b1131d33fe66789dc99fb1c844e3872500121c54667837c99a706dc1204b9799a6326c3588cfd11ee03145cb877714a22b044ee4cfd8d621ad44d3891119fa26b41748ce910ba236c23f89530c22266435f85b914b61af44f4825b04c2276c1cd85d699fb1ac435a89a712221a7c3fc8aa310de2cdc67dc99919f307045674cf78616339267aca4b090533ce26883c1097533c634f87f914921c8439289c70e2a333c1be800919df02fc592437d86fa12025afc7f71006274c3848b5e992f0b4c1378c9701e52e1e5c3811e99db03146044ceb86f61af2674c4e70d45339e26783ea99cb03143e28ce3954a0aba670c30b032a0d4a66fc31119bb031c1574cd399361ac46694cdb802a004401e47ef8fde19ec3284cd990c618a266bc5b90bad33564cb86311351334e5a48964992311043dd45198a323242668c6530bcd333e28f851d13c129360628a4d13b932f628e8cbc999b18ec02d87ea999718c44bf4cc9919222344f14cc78c322522662c19b0215330e31889aa9983070459b4cbf8a2a32f6229858e8f3b1e843ce4cb7996e32ee5c186bc9973268c22b894c996f16e435f826104b6175c314862d0722110c5884cb5958a12025d3cba70d3d27e64fc87f6974f2e9c3fb4cb38d7a1afc5108cae8f3f0e1c06487370f3d32c62dc86bd0d7e173c2118caf82d2150a656c0c50a26120a655c1c10ba132a61488350994f111c1e44ca58b6e179a651c0cb055d32863998718993f02540488594917f22fc00a801100261e9a430c29110c1327634f898099371ac464cc6b71305325e39d8724992b28841ba84230d79324e28e8c91870a1202647c91b0a8e2462437c30b10dd323635886af1261322e6458c8d12ee15644b44c8d8a9615444b34c8b931e25d42a38982991308c43154c8789360d8c25d4c85887611141f44c8398e20dbc25d4c8188aa11444f14c7f81da12b263ec187028d31ee4cc860f122131e61408285037d31de10185f098eb08fc3144c738882189a638c03f007612ea637c43b08cd31b622283cc8bab00b42ea4c6b810a1612634c5c70b030a8434d457d8b02021c2be4c41810601fc2c24c0d88de2c362e2869a913f062c080489b8b82179a44bc60b0c2a265a027c097009d224e005800d0551223e07688e8911717142e3801c910f126c0b3849690ef005c1518876910700b401582ca90ff00fc01e85f090c706c4431487b8be6242243bc0d510e70b1c162826103cd21be0e582ac90d70cac1a8486789b61aa2431c25903c9218619581f510830b4440dca9706a1205e2e08b0c901f11d4606401d90aa0072404c83d1011201e41c8806900b211440247f590b21fd23f9c85d0fe51fb642887ec8fcf20d43f347df905a1f7a3e9c8250fa51f3e42687ce8f9b21243e647c990521f223d8c8310f611e9e42087a681172084045479b90421e6a3cbc81f0f2d00e601480388f17007c3c5480b805a310212bc27504ad013e014804e809700a4025404d80520132022c08f0089011e0478046808b00c402240478062011a045c81b0115005600a808a8027004c04540118022022a00ec8970039202643f801c900f21ec00e4805910e00723fac89b00391fce44f801c8fdb224c00e47e790ee00723efc86f00391f4e433801c8f9f223c00e47cd911600723e4c86b00391ec6439801c8f4f220c00e479b90c600723cbc86100390206040801c80ff01fc00e403f807e007201ec03d003900e601c801c8f17205c00e40838106007201dc03b0039016e3c5805a8e6f1e2c39b40778fa601da3a9c7d30ea51c6e3f6871a8dff1fb437f47878fda1e9a3b6c7ed0ed91c4e3f6871280131fd400447598fea1d6239dc7f50e751cce3fa87328e231fd438846b990121ae23b2c8090fcd1d8e40487b08e6320243984757900a1d8a1b0c80b06c106b640581ac8eab202c3e7474790161e1a38fc80f0e3d1cb640787cc814b1e5c05247298f2e1d1a393c7df0f9109ce3f982728d73201c35c43618f360d82139c76504e506b63ab81ac8e3f1d540d640a58e5a029203bc72900ed1c6e393807680b71c7c02d47198e32016a37fc71b00b5002637f8008961b005458649cb806a272a5cac03f17292d0605a8b4096d711ec5b54c0d802a303250cc47b143131562dc8c548d570b7c3554c3b85be30ea542c29f15092c5e2e18b16943700fc50d40f3806603ca149c09305250676048819c8197008c06541cf804a073a0fec03503f90ed601b83b4876700dc1d94387804e0e1a633c5c3137d0116010804488b3025422c40478042011a064c0230191310612c8c4084af026c12b4abf807e2afa587c02f161d2c2e0178b0a963300ec58c4467813a119a1e6c03f07990f2601f83c8879700fc1e5439f805e0e7a027c039009d11a604e846888c702742314465813a119206fc02b01bd038601580e081c700ac071429b81360a6a0d0c0990341012e01c804a834b02640d2404d807201324dbc03f136d) (ReplayFast.packedGroup 6 0x167e2cf8de09bd7198c330808a98cb003c006800b05da31943fa4de3853e20c4194833d10ba1b6c6acc6551bc50bb66ac882d05da220c14f8deb1c2737cc42e42ed9ab220b4176800f001a002c16d87c91c26386e2678b009c331ac442e4e178bce38562f6865f0409384e34b85d510921a8c6ac882d001e003400582db0f921bbc007800d0016182c00e4e1180c600ac0148e0d824e048c07b81a29bd30194014802d0446089c13b829c9ab3003c006800b1bd21bbc00e86f105da1a5c2ea88490c121f9c2678d589bd30bb435184cb108a003c005800d09a61f4c6f488390d2e175442484cf018a20d41c1819b1c22383400e4e1185da37a441c86a3001e002c00684d30fa6132c42289c110ba0cdc707cacb19c9383622b8ac11551380e2698df185be1a9a176c2ed0de237c435e4b79818a2de45b04df185da1bc4007800d001637c43f38dfd89c21a8a6f8c2ed0a6e20e441e86f10016003c00685270f4e37dc4248511070612043db89d315ae1a8c27285990fa62d842ac885d0dba0ca450642ed907a1a64031802f005600a4007800d001621146f885111bfa380c17686a709361aec41c88830fbe381c4128e0b824e048c0be81a285db380c41e8845001600340078dfd1be21444176883916a200747058835173a1f6459986970baa282c4244e0b9bfa1444007800d001630d43e986a50d76220c70387de85db137c41e800b001e0034176885d0fa621146fe8bec9c0b18c400e4e03907a0bb442e8845001600340078dfd1be21a647018c1709be3812701c8451bfa144434b802f001e0034005802d1072380c37786a1003a175c4248d59106a38261c18cb517393566017802900ce0f9c6ac83ea9c0f066c57689dc9c0721146fe800f001a002c7018e0597da1f4a701c6a31c03003c006800b1bf70b7c3e484e716010bb641e8845001600340078dfd1be2144434b8063005600a403386e305da37ec14f87df113e380441c8543171615d42bb882501160d046f086db024219c427387cf0baa20d44fb88489c0320f4005800d001e0bb437188451bfa1a6434b8c1709b6137c41a87d30baa03b45b088490f961e1416a82d303de0ca436d8449079217b42fb87ce9bff199436d42ed9bf61b8c36e82ed0d7d37f634c800f001a002c2a285510a8e21743d386e316421b741438dfb06860be404584430a1d37ee3718deb0d7d37e606389d7870a0dfc4eb4df78d2e17526fac2910f9137ce35888309be32d2c42e883d108a15445f6882500c600ac014800f001a002c35787a71bde37c408f81210d421af26f8c699113e04040c185089bdf1a640d1817b1bc214225e9c66717a537b6220850c9bd7224c15a8ba29bd31a642628c169bcf03b416987830e4e2d826f2cd7706a5378e35a8850834306940d0859f1bbf05fc36e4a238dc61a9c01580290016288c6ef84d3113e047c6f0c1810345377e59086dd050e0d140c4817f023d364e2608d929bbb036c1624ddb86120b226ecc3af076227226ebc323064a01ba512c6bf0d7a0c8c1928a2490771afc35e85d102d220ea6eac6b3134d374e3db87bf13a61ca4169834d020d32ee18f8cba9ba32b2c6e64dcf86520c026e6c0c5149612126e5c46107d137261b183cc9b8f0b4c504ca090ef93716195893e9b870c0412d83069b830b4c6d683350e4136fe0c081a09b7b04a435b89329b7704a44994db99186004c008880493ab071c4ea4cd18b7e33426dbc03713c236ba6dac5790cde1b826d9c18301f536c62e085c30fd936be2188179138d36b6169826d05a936ae1d384aa9b5302f41574da7872635b26d2c013002a00ea6d1c6530bd13686015802f093d344e25d8445157d1cae1cc85ce84931bcc395422d818a347a0d5c1ab049208b2413c607120d00860118021104e28ec68988229b3f1ca43e54d9d851a0d426cdc46d0a4612626ccc63112dd1d6e1b5843f07911d4e0e7819d0ea61d6a6cbc02b005e20e429b849e9b2b14dc6c9c46b0931364629386bc9b1f00dc01984aa9b1b016c3da4d8b8b6e2ac26c4c5270d89273626489cc96bf2d7c6844d878b7226e26c2c19b06a9360e2df8d4d9a9a18a26c0c4971aff0d9420d839c9afb18e44f04d7b8a1234dc24e4d7986621f125cbc51116dd2d7e3588911172e2d7c37789ab06160a446bd89110dde26ac148830b1af20c2c15681c10d6a2b3c4d3486b852221aa6bdc9991af221ba388c7110e3135e6551878f10d535de38487e096bf1ac448889ad06161a7c3fc8aa3166e0cac5af4d75874e12926b9c19902a6164a6b8c3971ad935be31889a69adb11ac26184969ad702840794d69898e12626b3c46d0a5a126269dcd3b03393596235846d1915358e1cb849a9ac302546404d5f89a61aa26aec4cf1399356e1858ca89ab310e42324d5786120aba6aacbb91a6e2c6a69ecd3d0a0d354e39980ca9aa3175c6a7c8630c59353643185d09a97147c6a4c0c709051fa622a858e82df05bc169463d8fd218f26a3c6311349351618587c49a87171c34d4d41830e02e269fcd370a1934f60c3850c9a771c6c3a84d398b2a10442c94d3782b202a406f4d339a661a7a69ac0bb16de0aba699c8010fba327a698cccf138d34be5cf895e9a5b1c241aa4b3d867a33da188c311167934ae25c84bf077213c2694c8ab0022005400987de9a4f254c5ce89aa9a4b)) (q (ReplayFast.packedGroup 6 0x3c0068c3910122abc26788351ba6065c4228e33107203140cd8ce506121afc007800d00161bbc350801d1bd21f24148804306aa2a743c94aaf832e2114005800f001a30e44048e331072374c3518ce5062a0c4c371885d0dde0074062819b1b6e039c07580e9155e2ae42c985450a9612e423987a69573207c40c801f0fb21f543f08b330eea1c2c521870905620b4455c835503520a346834aaf903e2064007800d003e002c2898ccf0f4e11cc25d84b9088a15142b9808b04ca32044e38595155e2ae26e9c2b500c6003c006800b06520cac19b87b110ba1b8c36d86dd0ae215e42bd8c7d01160a041834db7832e2114005800f001a30e44048e33107203140cd82b500c6019c08387410e7e2a8c4e982af05a60c241858329066e1ec442e83010dc61b0436e84fb0a8530e60cb88450336003c006800b01da1b0c4038e3d0f4e151c5f684a910ba2b6c37187d918721af2361c0ed0336207c00f80c5020e1d0439f8a491546274c56b89dd055e0b4c6d684a90956147428f85af862636da0cbc00f001a002c723883d01da1bc471780c50d862de452582af032e151428887770fce2a742708107032216ba361ce47107a38bc06280ed0d86374c6fb4197818a373415787710eee2b5c54e81969497031452589dc8d870c2437886c29c931bc435e4e478996391637886a29c8704245a682d49c8317644244b858d3e2e142554e3f805e00b42ec4e3d805e00ac71dc52d1c7311b424e47898dfe1e2270fc02f0052387c5804e37874e272271ac00b001e003440384d91b2d38ce2628e3188d6305a717c00f001a002c40384d71b2d38b63d283b29c5703c42544e2993a60b5270cc02f005a181c2fd8afc9bc700bc014800f001a002c2fe8de299c30cbc6704df78a22120a55cc647157137be323855b0d9d104637386d8881f103c2088480829f37bc1a9814f029a120a6f7c15502a2120a6acc4d109712f860f78065005200b413281f3053a224a5c3cb6f06a1224e11088288ed72dbc1a9476985e609022eac67101150bb622b8596856b003c006800b05da1fd415a801d1bee181c42442b5801e003400582ed0fea018c0158029056a175442e86f3108a1a7c3fc87f71492274c4498839170e37dc424833705a6039c3b48be10ed603bc05080e91012121459288250706144c3f387a709a237bc09047699bee21244498839001e003400582ed0fea0ad437988450d3e1fe45518a490baa217440f801f06fe12043588d590f621da414f8ccf0e061f7a3b5c819003e00243b58d59970e003c006800b05da1fd434f88030e121fdc4e987f91546175442e867b005a1ab435887ed0f622b3c14f86c510921f7c184833705a20ab41a881cd041a311c1494b87912620e4007800d00160bb43fa869f0ff22a8c5248697103e2064017801f005a14442eb8849170e1ec414f87df14062c9424080c7070a0dfc5f080090e321c0e0e6870297c3003c005800d0d2e0bb43fa869f0baa217435687ed066e1fdc4e982d103de07e46d1884c970f175470c4893801e003400585d5170e21722eac6e50569166611e8628856b2f843fb85991ab2175442e86db0db206342a2800f001a002c17687f50d32018c0338e290ad215c42bc88450116308444982b50d8214442a18aa7182e131c4124e299ab2175442e86db0652274c16881ef05a62b5c36c8545001e00340058697103e206400f883d01de03c425283a50be21f3c0fd81f91bb117566ac8be10fee274c007800d00160bb43fa86970baa21242fa884d0bd2389e0f78e1d866e0b426acce1d10ba356435688509ab3003c006800b05da1fd434b802f005a194c6ac4e1d801e003400582ed0fea1a5c70e4d598f9e175c6ac4e258d661e9a6f1c3e50fcd30963298ab097c3003c006800b05da167e34f87f48b33003c006800b0b3e201c2cc885d001e00340058b87805e00ac34c849d0a5a220e35787a68b33220c6128be11bc600bc01586990016003c006859f100e12742888c1705da1fd403180290cc21b642a285990af221146f0883d0d3e2a9c3fb8b8710493096017802b0d32002c007800d0b3e201c24e851105da1fd401486db0dba309433186610a8a211404581810316047c55387d29c3f11841f5459f9596167a709c18d030e0c0a6f1c08b1842224a6efc02b0052067c0c4811e984b1b6c36e86630cc215b40454be18686224a2cfc00d0016003c44187df05da1fd42cf822d0fa5167e006800b001e220c3ef8de310ba018c0158029184a167c40484cd17c2047c626cde11bbe068a5f0c4b301ee37ac36c459f984a003c006800b05da1fd4031802b00521a7c3fb880313a62b5c384859f023e039c254854517c21b722cfc19106a60ca42cf86dc984b002c031802b0052049c091817d0346040462683291849378e007800d00160bb43fa822d104a003c006800b05da1fd40158029066e1a7c3fb880313a61c24169835318cb039c0c8811e984b00ac0148c2491070a7c4418e12984b049c091819101ce3092441cde311060c24031802b0052319470f8569108a37847128825023e12cc7084e25801e003400582ed0fea388e0cd8e2186a61fee3fd87909c3f003c006800b05da1fd434b86d91c3b196c3e785d51ab317d44244c65853e20c46328d590db1319641e8de300c600ac014800b113e31944128123023e) (q (ReplayFast.packedGroup 6 0x3c006800b05be1a6c3b987c90b7e21242fc87ce8e27002c006800f08fa217419b8111108a010c412881f1032007c26987f50d3e1fdc4018a4313a61c2438986cf0aae162c2aa835306aa0c4c6238d308e270cdc3fb89d305a207bc40187090a22003c006800b0d5a1fb4088884509421d6438981950ed51d6631f864d109a16fc2f447138fee274c13787f915460cdc08888450086207c40c801f192e271c05f8ccf06260aba361c313199d11f6005800f001a11f42b887a70af2022c0318c7d056a1adc3d88dab0d851c1e2fd87f488fb010c412837d0222018c0d1882100ce1c1c184847d0e26216426986e316421b7436089b718ba150a389c3150626010c412837d10720aac0158029005a1a740e7869f05161fdc4e982d305a2039c0f7811f076b0884171437d898e38c20e7c69d094204444228043104a0aac40f802b0052007c34f87f90ffe1fdc400880314922a8c3d689d30fba1c2416982d106aa039c0ca8121023e134417188350416011400180bf19de1214158851d07061c643ac81ce808b207c40c801f01e61ce439e8ccf13c21c4c3c38453197a0e041be80450df60f4c0fc843107691c1e08880630346003c006800b155e0ca46e986dd0fea1b943834aaf8222010c412802b0052003c006800b155e0b4c073812109a61fd434f88030e121d7a557c00f001a002c38587850f22200c1a8859f001e003400584d31382384400e82df1be91d7e1a88043104a00ac014800f001a002c073812109a61fd434f87f713a6362416845d58cde175223ec2b500ca003c006800b06520cac3d882ff18721b82088c00b001e003408886f1155d0446088885d066e010c412800b001e003423e8809099a1d7c07382d30f0a200c351859e9b5311cc441475f8222217402188250016003c006847d1012133455088828c471d7c0fe45b38e122ce20cfc2870695044602188250016003c006847d101213342b486e70db21b741438da90fea36bc0cf811101ee188c2d9419f899a20840158029024212f40cf89b69b5f0a1c02188250016003c0068ddf011637ac337801d1b2f17ec3e7447d8086209423e8d971b5221726d5c23d06820c1a6d4c4e514dd365e007800d0016220c23e8afd8de2364223ec043104a003c006800b0fea11f42718afc83930cd407882d28387207c40c801f0392070a66ec31519b92bf641a802f005a18343008afc8343206400f82cd035206826c4c28b03de00a401682111125156e2ad8c1787521292557c7f50de61c1e70c801c88fb1c1c007800d00161fd42508043104a00ac0148aaf08fa305c42e83370d3e1fdc40189d30e120b4c073812103220d4c1848d88982f158c60b83290dce1b7260bc6e7182d364e0c88120982f010c412802b00521a7c3fb880313a61c2416980e7024206441a9830915a52abe1558043104a12842d882e3001e003400587f504161c1c41c84a10086209440f8819005600a400f800b0d3e1fe43fb880314922a8c4e98ad70e122abc09080e7020221446d682d5095212ac0b5830908620abc1568725017e06a43af8dd903f92abe007800d0016064459c8aaf0f612ce61958b38955f010c412819f03220ad40328063001a002c557830906a60ca419b885d0dce2ae40a38307182e1b7c61cc281011619ac1214c178ad6022c14086da95731b9c6c84aaf808620940cf81910e0e20e415a806300162abc1a982d305a2053c1aa831301de03c46238ab91872305c1804c39856a018c005834b04fe0c1460bcd89028d2ae615a881f10320194031800f001a007c00586e70d822b4c288814706020c141a0808b0486109c5038d0703f21f3a557c2b500c6002c1948337060221740a386e715a5214625082b5001e003400580e70202060c169818906561ee618087b08e0f010c412847f1c6916c601580290016048c093820f82fa04020d0cdab0df5010e005800f001a010c3fa820f108a06842888b6f103e2064015800f001a007c005822d100e36846c984d5107a1a7c41a80ed0ff21fdc55189d315ae36a415682d31b5a0b542558dab16c206a437d8dae8343003c006800b00861fd40d08707107106861078845001e0034005802f005606843d3846d0a4612720d0c5b1066e2174005800f001a0cac3d88329041e211408182ab034213cc107884500160ad4031856b0ada31f40458307047a1b0e35988508b63083c42286c30d5e21742d885691bce20f2361c20f108a003c006800b0a8a16c442e85591012130471845b1841e211408182ab034311fc03280630a6e365c37386c10db20c9c0d086dd0b620d041a18623887a022a107c00f001a002c02187f50556040c1728029005a066c34f87f71002200c4e98ad7153a1c2431182d106aa07bc145821d0f920a4410781f510aa043442680c5100e38f43dc87a70a222a9c2a2854b17222172311c00b001a003c02187f50d3e20043ee819b06520cdc42e8623154e165c2a286c3100e38f43d38547101211ac60b86dd09861b9441a845700391b0e007800d0016010c3fa87070c47002c006800f06561ec419b885d066a0ccc19480430fea1a7c3fb8ad7056a207c40c801f00ce14443dc88390d8608b4289851d0a3e202418483130f4e27842b882ff08e6271c28386e1084e188a3dcc00f001a002c71e87b90f4e11ac5f1883c832f153c68a40438016) (ReplayFast.packedGroup 6 0x1fe4551879919ba1fdc4e981c910021f74524800b001e00340e187b1103e206400f89c719e2333c4f081f1081e0b4416a812f0b1d019e01580290a9e29c463284a8805f0114088805709d220e441e800f001a002c3fa869f10021f743fb8ad713a6070c3d88829005e0ccc16881ef03f62f8442680670a8a2e42017c829008a20f40888845001e003400587f50d3e1fe455180571072337427487f713a60724401870910021f7456b81c30f620ad40328029005a00bc16982d101de07bc12583a9035207e4156884d0612088403385451722095c14e834105fd019e25283a500ce17bc1a185d487531a7c3fb8ad7103e206400f8cf10a9e12946ec83ad168a07f2125c313055a092c1a8402f808a044402b84e9079e20f4422800f001a002c3fa869f10721fdc40087dd15ae070c3d88329014a0b3409784a5074a019c3e7802f005a17d4720408b8bf60072033c845005e00a4007800d00ce002c1f2844d0b1e144c3d383a90aee15d42ea808b08a708042f743a98dc22e443378464825f0ca434f87ff0fc60ad4032800f001a002c2a2854709461e9c097884d0dc2175433886650282090c183412f8bc218fc37040a5808a20f408888450d3e1fe45518cdd0fee274c0e488030e122b5c524881f1032007c16a84a90956151c690854f0e961c9409787a5014a0df4240835b13960eca1bec81f003e162c66782ed8626065e12882ac8197207c00f82af0d86120a052c0bf0149015e022883d02222114007800d00161fd434f87f713a6072456b8043104a207c40c84dd106a073c199837d00ae000c07782d5095212ac2a783ab0c461c9202bc69f10061c2440087dd0fee2b5c3fc8aa3103e206402b8d21182e271a02bc47f103e206439880cb032e1d9c02b40cb83320d3465140578e6211fc40f800f001a007c005805701960abc18989e11c7a114c3d385470b29015e02b8315055e0d5c0a982ed05250df6005800f001a073c1998045107a044442287f50d3e1fdc4e981c910021f7456b8043104a0aac40f8819005600a410582e306fa34844e383a9032e3194256437d8556082c171800b001e00340e7832908fe011441e8111108a1fd434f88010fba1fe455187310ebe0df418a82af0e2635ca3afc00b001e0034022883d022221143fa869f0fee2b5c25487138a8e38f43d3437d808a20f4088869f0ff22a8c005800f001a070c3d88043104a0ad4031802b0052039c077811f0196068c0bd82af06120c020e7c111108a003c006800b0fea0df40e747078322068c0bf83a782f61d621bec315033238820e7c045107a0444422869f0fee274c16980ef05a2072440087dd15ae207c40c800f001a007c005837d062638f43d38547197e12944f0871907520e9c4e381f70011070e0218825001e0034005832b0616070c40381cf09be1fd41bec69f0fee200c4e9870905a236241a841c38386073e0e788590556019403182e9064e0de637186be839f0aac032806305d20c9c185832b008a20f40218825005600a434f8e210fee06444e988510241070e155806500c60ba4193830b00862094007800d0016073c34f885909ce20d41be877d14922a8c66e82ad055e02fc51186e305be1b043e4851109020e041bc81c286fb010c41281cf0d3e2164273883506560ba4031802f001e0034005802d05a2288c16f87c903ea2bfa0e7c30b0ff22a8c156832b0fee274c16881ef10061c24014802d06a20a2c1068892808b010c412800f001a002c38384d30fea1a7c4018709008a20c4195830b0d622ce442e8191155d0116007800d0016010c412870709a61fd40888845039e0df441c869f0ff229242688835005e00b402281410f4e144c24083831c81011602188250222073c07b837d1072003c006800b0e0e134c3fa88450d3e1fe45518cdd10061c2440087dd0fee274c3ff87ad1492134441a816b09420aac01580290e260ca40c6834302fe0b4c168885d023e0b8c357820b0f4e11cc284851119de1d7c18980448e27073c04282b500ca0034183830104860c243b5833710ba15ec38986dc8ed7010c412800f001a002c38384d30fea1a7c40187090fee274c3ac82d303221d7a389c043104a04440e7800f001a002c383808700ce1344231857b0dc21b94332801d0f9e0f2c6f147078086209408881cf01ee0214031802b0052003c006800b024206446f0817f02f61c4c42e86dd0dc21dac59c87070f611dae0e78043104a03dc014802b024205fc03181111bc21c4c42e86dd0016003c006879115261b8c2cf4707856a0194007800d00160c1c12186550cca1b8c00e87070f9d1d6615a800f001a002c1a98b3906121ee2389c043104a04440e780f70016003c0068063005200ac0908de11b5212e223ec4c71a49073e0218825001e003400581cf06fa201a0e7c47d10ba04440218825056a003c006800b0d5e1ab43d387ed08e6073c269869b0ee638442df884905be1f3c2fc87c8839f1c4c23e885d066e04444228063034612840218825055600ac014800f001a002c3fa8cef164a1a7c06387f90ffe1fdc400880314921eb44e987dd0e120b4c168875f01ce0c4c090811f039e1344171834f106a082c2c9855700891c4e005800f001a11f442e86af0f4e11cc35687ed066e044403181a30086209401580290e26384409080e705a61e14401859f056a))))) (q (q (q (ReplayFast.packedGroup 6 0x141c2248626805b19ac2ba86e0805709e414e40298e121efa007c26d001d007e0d482ac801f099c1a8400b801638fc424400d81fe12aa005c00f001a002c03287f500c6007c4168029005a1a7c3fb880313a61c24015835106a60a2c05287e7005e20f40978111044e07bc16c8056825f003c006800b00ca1fd430787c8805f00bc007800d0016134426487d303362112088c029005a0882052c00f001a002c032860d0fe900ae00f882d056a00ac0168dda80c7003c006800b003e018c41640678d020d5a032c01f105a003c006800b00ca018e19580630f610196007800d0016007c41682b5005600b416382db0f9200bc0328e1b10110196007800d0016007c41682b5005600b416382db0f92019400e829105ba1f4c164830901da206c169406580ca217400f882d056a00ac01682c9063a37ca032c02f056a00ac016801f105a0b1c3508065001e0034005806706520cac3d886db18421b746f586550486061c1834067801e002c006806713822022033c00f0016003403387cf003e20b415a802b005a0b1c16d87c9005e029442284e10c0a20d2052c00f0016003403387cf003e20b415a802b005a0b1c16d87c903ea0b743e980ed05ae1c2c0884067801e002c006801f105a0ad4015802d058e0b6c3e4802f00ce21142708b0080cf00bc15a802b005a007c41682c7138220f4007800b001a0b743e980ed0d42019c05281118f220b2418487c4814b1c2c1694067865229da031c2b5005600b402240578fa603b416b402f803e20b415a802b001e0034005802d005e0cac3d88045863a0b22017c01f105a0ad4015800f001a002c016802f0e161e143c888030d3e216416382c905b60b7418487c90fa60d4c1a882910336215470f8844805f003c006800b005e1e44549859f05a207bc16980e7003e20b415a802b001e0034005802d058e0b6c16e87c90fa607d4076884d1012289c58040438dde1a8a017c2d301ce007c41682b5005600a4007800d001600b4164830906a6064409087d301da066c4048845063a20c4007800d00162a8435b87a6803f00bc42e8337014a015c00f88150e12019a00fc0a500862094014802b008a20f4017885d066e015c16980e7024206440e485b1022221142a8881f1032003c006801f00161b3c357826f00ce1e9c3c887931c7a1dd456d8a930fba20e434f885914e2164c16f89c70f921e646674057814a015c022883d02222114017885d0aa20cdc021882500c600ac01487830e161c9c3c884a901ce04bc09040a5808a20f40888845005e21742a883370086209440f8819005600a400f80a502fe1a7c42c84df09ce20e441a81970efa1e0c3858a4915461c9c3ee87911022053c254855b197a092c36780e701e2278408f89c7032209aa0cbc11100862094052802f10ba015c19b8063005600a416980e7023e06440d1817b032e20543848758832f044403180a50056010c4128029008a20f4017885d066e0b4c073811f034605ec0c880ef05a20724422817f0d3e2164273883500ae154415a881f1032003c006801f00161ac436787b104de0c043ac83090f221dd456d82ad0ab612940d48e3682ff015c017885d066e0444021882500c600ac01487f71006274c38482d301ce047c097c191074e068a052c045107a0444422802f10ba154419b800f001a002c052812f0086380441240a5808a20f40888845005e21742a8833700862094007800d001607bc16887830e161e14393881110061b3c34f86ad0c7e216425287ed05be0e94570820680af00bc42e8337008620940158029001e003400580a5010a06240bf811f00ae07bc10282d105be1e143fe87f480af02940bf8043104a00a40158189023e02140888045107a00bc42e8337108a1544032800f001a002c02b829b05be04be3fa869f0fee290c4e98ad70d9e0b4425286ad0c7e177c1d287ed109a032e2df85ea80af02940bf8043104a00a401581890242015c08f40a5822201140178043104a018c01580290016068c080834b0242047c13c828300af029402b8834814b010c41282ab005200b427383b480af00bc42e8337008a04440218825079e015c41482df039e13a202bc3cf160100be088800b001e00340178057008620940158029014a04846fd811e814b00bc00580450202227c0c489ee80af018c3718c4c805f002c007800d008a20f408888450086209401580290fea1a7c40087dd005e015c4038da10a22029409081910e26164a052c02f0016003c0068057100e36843fa8045107a1a7c3fb89d310061c240338329113e214435d86dc80af002c007800d0386044442287f5008a20f434f87f713a6200c384802f00ce015c56b87f91546292440f8819003e337409782d5095212ac0528d2101960df405f848103420e042d782ac825f011441e800b001e00340e187b1022221143fa869f0fee274c4018709005e019c1948057039220043ee8ad70ff22a8c0218825056a207c40c8063005600a400f80e7059a04840978191034605ec53885930602271c1848197199d019e0888043104a018c015802905a6039c383812080af010c412802b00520ccc6238dad06aa039c6c9402f808a20f40888845001e003400587f50d3e20043ee87f715ae274c02188250556015c41c802f04160b8c03381f1066607cc16841f1808a20f408888450d3e) (ReplayFast.packedGroup 6 0x23445182df09a62914092408d8faa172c08788b7066e05cc461885f011a20740cd8a890aaa155c2f587910fb20d4c1aa824d051a271c667859708ae32044598315115517ae30487750e862ccc0b988c3041622cc2f588ab899e29144554a8982e6230c0cd83371526204c40a87dd0e122a22549c337013601ec03c807d0d9e1ac4357863f0c8a22bc45f88cb08e617a434d85e703fe0a9c1e2879a8fab05cc46188bb0aa21f545f688a28fab0b7c54984e70c1222ca087c17311862cd44598457021e22ec3ea88a309be0b7c54947d58aa20cdc0cd8b7f0faa1652087c37b00c2216423584c517720e741b184bb021e1aa259ac37b066e05cc461809b013a025c02e84db148a0fa435483a505be228c59a88bb08d62ee406f80ab0d352cd62a88a0d01fe31fa593c6770c51284600b8144824b026404b805d024e049405380e290330a3440c49d594ce17a23a9c4790d3516b604d863f0c8635344674435886a342a2d1c47b14210bf60ed82c882e70bf437888d70dce1bcc0b98b27118d138e2018506899b0d9c34d42fd966a1af20b9c099166a027417e85450b5a05cc45b84d909821a7c3fb89d3114622ec46d822d866e28320b9c2fd11a62cd446d85890d8a0c2419b869f0ff21fdc4018aa313a61c241a88353051e0a440b983090b9601ec03c807d0d6222bc18e8e1d1a52007c1168a5d19ba1d4a17ec8db066e236c46982fd1146133445d89d509c6304a266c4cd17010bf604e809900f601e403e85a311760bf45bb85ad0abe27ba2d1c07b00f201f44ea85a30d3e1fe43fb880315462b5c38486b10d8a12a44578309063a0d4c5e38d2896ff274c5064b77971a01ec03c807d0982310445b409b81362dfc46585bf119e0f445bb8bc916ff026c4638b7f0bea235a033c0670b29310636283090d6222bc18e822d1a51064e0c9859297830dbc1e543cd86de0f32127c24f06a12c1e37386c09037206c46d46798a5a2c1a04dc5b7119616e45bf88d7013a026c03d807d0bf6234c5e086789873050c1824c2f829a363422c47b38f6611625e4c8cb0b7e16dc5e44c1786f62d2a5f0cbd111a52b0e1bd86bd0d8a1b8c18e8ac297af160c25c4b7f99d62dfc37788d296ff2dfc4638631119e16fc2f988ca8cf319e43464b83828614325bfcceb0dc6236c2dc8b7e968b0da41ce4b018372081257fc46d0d352ade2888b24955f0ca45334a938132025c03c8a2494eb0cfc32486ce94d70bdc3624a558902288e2db8a0e93ab288c45989d51196184c4698a3797ae2dfa511ca2307a228dc04e8097174e0fa24fcc9f90d3d28de04e80990a8a15442d688c2944b049409380a70201288e04e8097146e0fa41f588b7074a0ddc500809d013212942a28551118616b428889fd94a612024eac4a10bb6027404b807d0c02275445949ef8d5e22fa4f4c0db093127561f48dc907d5227e1c78627088e0dd2449c31d185d0c6e18c831b00dd220e16d82dd00952166235885890ff16f42eb485d88f615cc09f850890b3131424b4855853e3772428c157028d213635e853d10930c7c35f484588c213542d5483d840217a241dcb8f1472062c07d483988da37b458d4835818e20a456284829063228c009801500221f4a416c4550a3a0ad2414c1990a3e164a412c16501bd208647c8921124a2184489481f940a25b240dcbc1164d206614789e28fff0d6c252400b801628923fec00b19751ee60058dd68f33002c6d24793801620ea3c3c00b19b51dae0058ab68ed3002c65b4081801602023b3c00b188101fe005807e8077002c01d40838016020a01ec00b00791d7e0058c70807f002c01f4759801621fa398c00b19051c4e0058b828a7b002c29e470f801627f2311c00b13d101be005806e8bd7023440e85b1818a066c0d0810d19fe1c3c02340b38d321434059850e8b5f05a40ae83028b3f137406f42bd8b3e007415e86230fe910c626e8120857b10c415e88088863002c34c85b0857b002c15e85370a7e020c2cf8465007e00e421887e709b60fa2218c00b057a14b43d38537100a151c288859f003a1a5c01e803f173a1f6456d8b2908610af635e85eb0f4e0af437185ae857b002c3fa86c50d320af424e80810d861a5c04185eb0e0e18b471287ec8e0f106c20246c384b61da2340c25f0539188e0058697007a00fc2fd8430857b295415e45eb80161af4362859f003a1a5c03f85eb0a8a188c53e859d0fe6366c1d38337057a29d43674623801601fc36285eb0d7a167c00e86970c461b8c36887f510fe365a15ec30901760af415787de8c47002c34c807f01061bd42c285b1898a31c22cfc00b00fe00ec01f80830b3220142cf86bd0d8a2d9437783090fe61fd419b85b10bd616145358e230fa517ae34c850913d617560ad81448b63220c3f9459f8a5a1e9c2cf8b670b5f1abc3f9459f801614b43d3879b17060c7c35b87b08b3314dc540455b84b209021d3c00b074d10c62f687ce876b05740a343a98b7e19942f843a78c7e191443f87ce86fb0b1416482db03cd0b362ae833b0d9d0ad62a8858e84db0e141bf89d484d716fc32985ea84cf12ac21884a8840f071c15841f181da041a0e7c5bf0cd216620e1c6e50db5068618981cd0565065e1d5817f8a8e1292097c573097104461e584be814b117434440658336041a031c6e50db9015e2a384a8805f)) (q (ReplayFast.packedGroup 6 0x31060c68c5097131a5c2f6889b050a081229ac05d0a6a14e4037402b8aa22fb2014c05d00561af462685110d7e0c8c3dc831d0e261074646892d127e00a46388c730b8a1b7436d87b10a8a11243368011188215ec05d80cd125e120c5c488e098e718b43138281048131c602e802900561afc18e86bd189a323449f87b9083a0c8c38985c70c5a189c140866b06ce1b74634857b17dd00a602e802b0d7e0c7435e8c4d191a24fc191853d12661c4c49687b9083a0c2400585110e1e31cc143866b0cca317449b83670312061401485c70c5a05cc2eb8c658be624d2014c32918ca18b434a86970b8a1ec405c80bb019a23840cd848300520d4a1b3c05d0026004400a87b08057017435e8c4d05d2326c35b86bf06461ee420e802b13020d9c6398c5d0e1e19943e0c5fb12f51c3e3138c710c550d9e64d86db0d6e326c6ff897b05d219542fd8c5c8057017435e8c4d05d2326c35b86bf06461ee420e853d12ee1c4c184851118e6317401586dd1bfe1b6c2a2844912f619b445f857b12ce2fe41958861128a1f0448186ab11d100ae18482e9005631dc316862705020d9c2ad8c650cca05cc00b897b10c2240c16d821d058e1a9c08d870e98ef017417486950d2e171c2e287a718ca18ac143866b002206240c280b9057e1a92639c6550c4e18ac36d8c718b8e319613f824098bb24ec35b897e989b017429887b90d7d310634b86950316350260bc5cf0bb20fac2de804903c9305621f836b0809304e00d83ff04852ffe02e83fb00de14a409a85088fbf0a9c15287de97c319c437048db8306236a5e8c557138d2eae0c68baa979304ec1824bc7846e18a25dac3bd096d2eae0c28508971b012410e4b818c62247a276c04909d92dde20a8d0c96eb198436c421b80ba086c0254b2f81da237a596c4cf06f52bce0ff822295b3098417f4ac3883a101a555c935039623ea504c50f0a0e05740a248db815e051246bc5f70be6253a3ccc05d00221e62469c43708321192465c0c500c9231e13f8628918715e433586d891770a1c33948b781da03140cd8a0d169a041a459ca09141922be1f383e9083e0e82453c0490449228e142807980ba01e2136c20b04d90fc62e283f0913f01740ac806e84db1b245af4025804a09b23eac0371bb10fc61f8889e8f3711bc6434787909633223bdc44918e51cc634a87308d87197c41e46798b8631da2d6c5c70ef513062608d948ab709f4669437b887e1f521b3c1bb0d8505ce0d8855a824b02bc6d9409d8b7e36c204dc05d0026004400a87ce81332bcc03e408d8cca18a203ec05d00220054009875880f70174555407980261e1a02ec08d118e026c02e88d70d3e1fe45248aa306ce22dc5c08377090214442e8807d00f601e433c8d290382018202ec08d118e026c655805c812f1ca43df405d82e6230c04688c700fa01ec03c86791a5201744598b75116e026c04e809701321e4456c8513117e049445180c503362e9459c8777115e2a7408380ed1176133c60583eb054e0a941c5879a824b02644088173118602344638bd111a601744598b750cf2139c09282df114e2b0c4658bab0d4622ec37188db066e15442d686ce813301f403d80790cf234a404688c700ba22cc5ba88b706f6026404b87750e160ab41588ba5061202ec45184e702421b0407386e3182a0b4a56cc08d118e01f403d80790cf234a402e88b316ea22dc56c8a4d11452b6633c808d118e01744598b75116e05cc461809d012e139c09283eb07d20b7c1bb83a5114e2b0c4658bab0d4622ec371848115b2236a561cbd10bfe234a51bc3770bb120761cb849c8f7b02ec16246798cf20d9c45b4679811a231c04d85cf02e6230c56188d70d3e1fe4524808d118e0174459809b00f601e403e8377071612043de8513117e1a6c571881c86cf0234463805d11660e5c5bb405f840a17b202ec05d17a2235c02f8b2c80c32dbc156405f80ba2f4446b8601146e232a02ec08d118e2e040308391079e026c02f805d0cf21b141b385d1165e1a6c5ff81b3064e0a9c3cd4b2f88d62e321b3c8d30bfa232a059c2a50d3501865c08061079e0e6c1b2836700322ed446d809b00f601e403e86af117e2f1c34d807900ba2cbc0594bc782e61b1435f837b0de92ed64698c170c26235a5a1c19516852eb6235869a971b026c03e847108de0f243cd81af0bd92e0604688c716ef026c2e74b35802e037a549c6f50d792a2606d82d9058d0f465dc80a7143902361e8808c8f1306c40f343178f120c5a520c4dd0931206e06d849c811b235c046881a945f11cc520426986a60d5c134829287a3023446d85cb07a22d2a467c65b0bd122ae00c80de882f105c209859690bf155468a408d811a229c2fc88cb10be183c46b485f90be0234453833702e6230c308860b1166234c5d580431176139c2a888a3145e1b3a42fc07900f601f435788bf0c7e217c5d688d30c86233c2e583d101361ac445786290d8a08fc179881d0d35217e46b808d0c1e229a40ec47b08f21e6a087c227044a06bc0f5408d811a234c087863f17691f561b583ca8bd711dc34d410f811a234c08788d7147e0cdc03d807902e6230c2e5809b00fa1b3c35686b10d5e15142a888cf115e22fc1e888bb08e6141c284840302861e6c11f86290ca617d4465410f97c20236046860711ad02362e5810f0faa) (q (ReplayFast.packedGroup 6 0x39c62e38e709e5f141c794850c9e5b194c27b4f2b925624bc59489369e53061c7554877875e1292107c12710ee083c0914f279afe0e7421185069e4b00440a2464b8e160b42321c64b0c8a190c4cd464b933a192c4d14ac7958e020a78ec46d1b6e3c7425d43a188460e820f4c29f03d13c8e13f827904c53c8611b862c9e3f25bc2a889889e3b15bc3cc4eff8696063477f4f1b8d360a9c152875e83d30a940f44f018d2e171c7804ef7853e3bda78cceb1046e18a431684010ced0bee17d850e909321243114f178c06242a78ac4f90c4e112433b4f1389f21b5c3134efb88f23bea788c69b18d20a8c03f4efb8032100c77d4f0f931e25944948e0711ed3c3615082a30ebd3c2e4af8f098d5a2592783c16702d20b22782c6b112c93c0e35a89a49e0302e403f43a18a5a0e8277fc087030a1eec2874efd8f722f6277dc50f02ba06140a24ef98d8a0c7c19082ef00de106c3164ef786360b2277ac7f30d5a1fb2779c5a31dbe141a778c01108822e0e23d8b8297870a8c5e14eef8d6224da776c4bf096e134c0924eeb8cea01f2774c41b06ca0e6a773c93d1dcb1ac44d6481f903e24023a2c74510453b8e4978b6111c13b865af893e9dbf1eec1b280829dbb2aac4894edb8d62266276cc36307913b5e16c82c49d472b5c356894d1d46266a76ac01100393b4e70287cc9da324e449a863112753b3e2ba85071d9b11e423d80829d9717543624ec59d8a3b263588ec78d5a24e2762c93f1d871ad44d34eaf9d5e236a755c0a91d553b0623c847b01013afe25883c89d7b08e40df4ebb86820d0c0094eb993523ade6a389969d6b1ab44c94eb38d5a268a74ace9513393ac614388c69d5f056c3624ead831a06142854eab82b20512754c089010e0d12753c909126e356c4904ea5927624944c58cf711e53a8e594896e9b530b6c6d44ea185b60b0a746ce8d12d53a7e4d589710aa2262a74ec9a11d371ab44cd4e9992a626ac74bc5fd13413a56318899a9d270224043834a9d2325cc2a8898c9d1f170c34d4e8d8aa22612745c95b12be18c44b04d9992d636644b84e89924a2e065c089229d0f0c8403743dd87ba3a1620f839a9d07018468843a7874e1914321809d0f9d3a0614f8d369cff272c1684e7d80de39ee1fd862697930c6c5e44e7985060d2a73bc183015e0402271c47909c539d634a85b7097612e42228bc09c63004c7184045853e0112739c46d10721eec2864d1f893a02ec68f4af383a62bca738c2350c5939be33286e09cdb1a6c15082a3007d39ae23b80f9097d39a62df86651561399e2db8c049ccb018426389e89cc707741654e6181b611f272fc5b70bd139761e085ee9cb72c741f24e558af6395272ccb8f147215ec2bc87989caf1b946d74e558af201e2729c5b70131070e33181c29ca30e44727c5bb0b9d39363198786976b130c5da48878936221c06f459b8b3a166c24b44118ad61042725cd9912d5342e3378d0a999725e4665897c9c830f1401f4e3f8f9a38f670287ec9adf35bc4d54e378f4a1c6271ac3c50be138ce0b286c695db2bb42414e2f9c5e26aa718c011002a1fca717c9a70c622662712c47708ea1fca70fc65d0cbe1e6270dc40318e538661e283c7002200fa708c0150022004c4044e018e1a011a6fdc631132137de112822304ba0a726fac66b0dc137ce0378399092d37b62e185c1007537ae21c83c89bd319bc33887989bcf078c2eb4de3877a12f22d4c04f0246047c2d484e897ff15945ff4ddf8cb20a5c346424185460a843f941bd8c56189c0de82409bb7144c5924dd79bae14226ecc46d1636375e283813b07f601ba6e9c3511b7f2a941564db7898a2cc2627c31f189d2c1e29b8b068b5716d46df85aa9b671ad435989309b63136c52c4daf8d7e1af429f87b8996b144c1c18cb516f536161488d849b53074c1614da58de228ca653c5e9194e17b211dc23b0025368634c81d706460b226cdc6710db501862358061125e11b435b89669b2f1ac44ba476b9b2e0c8c192876a9b2f1a64164848d0d8936561828185028d3456044834a80c311ac68a896b0d3e1fe4551847108de20246c981c103b2076c38980611231364e34a85d70732122c6c6c6c51b130c846a6c31f00dd3506356896e8ed71a543b54d318d5e259a68ac46b08da259c68a8d258d5e25d268acd151a431b945b28d1d8d7e346e18f87129a2b11ac3038970977f0b0c5df82c884ab1bcc426424f84aa093a520c14700de061418f823305fd220e0678a4080bb0174441484d80ba2132005c05d00151ff602e87fc8f7301743dc479380ba1e4a3b5c05d0ed51da602e876880270174009401180ba004200ac05d00291c4e02e87128a7b017429e462380ba188a50dc05d1435012e02e804a809b017402649b780ba26da037c05d00dd343618282ff030a0ed2685c3bf0bdd33fe02e807900220054009803f0bdd33ae02e852f0a5601ba66dc69908de11c416381d30075334e06d816102c6377434c8498999316ec2de87f4997f017400a8d1a96a701742ba857716a532f62a286dc99770cdc4d54cb788ee03ea18dc05d0635328e02e83e507c2139c0254c8798be01f2641c4b7097e134407d42f180ba0c8418f82f100de188c1fd850a9903017400a8d1c98ff01745d987b898fb110c63bc4730a1e28bc2838c7182ba236a628c0a701f5) (ReplayFast.packedGroup 6 0x3de654b8f78841f036c16e84df041d42360d7803ca11711cc84584b8867b0cf4496508b896e0dec63850899282181447f50858db2421436e508793ea32fa842cc7d117531c62838c710a1d420e0ef8262a1031ad449e44fd8c4613f47384f3789c63cdc284502b818e40aa6e3c0ef017e371a83fc1d90bad379e6f38622a0fb110c203507b9c722a0e54186c4a0f326747bc890ca0ef266c7bc890aa0eb1b142eb8261064d41ce0358406a0e325bc50688f0a0df26240cd88f0a0db006c2dd8bd8a0d714b481b5069919623b2833c98b12c2249446588f29c47388c47950658d6a248a831c6c50a1209840ad806ea0c32d6c4774e7b9cf63fca82fc69509fa189a82ec9a30c2a242a82dc44708860dd40415059810e02143395057926e180449550558a1e39c479b5053826a142a63ec44718f941461dc8c8296d702bc5b5850f083a14227abc23b1eae0202827c6730dc13c963728b4882af05ec0ab8f24a09b10742874fb19f620b42755cb1b1c720614755504b8b723ac431481730bad412613f862b09f21af281ac6e52069411e3118abca08b004c00a87cca0872d94311831f16cd3f3627d8fcca083149c5b2503f810e022433083450dbd40f600c801b06e62f6281dc19b03e140e63da8080a06f11b42848eab093940d632a86d8805f1714201802e98471a540a18c2318711c8e2e386290c4e06ec391503393a60b5a818c6e5202140be1a18ebb002a0044403502d81ea00ea815c0bf004940a67978e38a04f12648018d371ce54096356895ea047234c232843d0c4d408611b8c38a03f362435f501d84fa06dc104501b89ba125a80cc3391ac1405e29886bc8cef0fec6c4429584ae0a54314862d088619da80ac6f52021404e23283e2a023313435e4f0d83ba01ba614cc291e192f2626e89e8836b079c0da81b11791403e1528304a01b09fc180500b845e0bfa6dcc0151b713e5e2448f96a0131ab44a650078c4613e427d9005863e08dc79086970609400e2368496a0030c640ee829f05853ffe04184069c37006c2e28e1a83a3074411a82629ffb0fec2d64bc997920fec3164bc9853e2f240374c7586320a6411b81dd04c50bee17d862a96d315cc11e80108f6b171c63a445980b627843da89c708b22da26eccceb1bb13fee048809306a93fe65af8934990300446404ff78e063332617c5110c46120c2c9858f048a30ba7fac45f08493a1e7f88c4f1d0d3fce3dc86c49fe30c0417f813b1fd93fbe40087dd0336105a3b2c7650c7536ee3588dba9fdb08dc0374dd78c46375a7f5c3fb08491e2612c878893cf279c59b4fe981aa38e27f3cfe504c216e40ed87b907f631ca7f2c1e31fc7188c3624fe18d6224b27e5c6b112250b2e06b82ca9de33bc42d14ecf9f963b3a7efc57516e90bce2dc82611e320bcc362484990921af27eec2a71e3f11ec34d4ea39d461ab478f4c39854e30e27edcabd03c6188a0dfc5ad047e06fc20086291fb30a1433b4fd788f21424283813b07ee01ba7eac46d19d612742cf8496876f0edc0414cbf802232fa7e9c699060d31167588c4495b32b640f24fd186f612fa088c0150f3204427e7c497093a036c2774fcd9b8633aa7e5c3fd01053f261fe80149f8f2a2c182827f04853f1623c80150282143a7e1ceb51331047e027811e9f831a6427f8dc286370c6c14f8f7a9f6307d447f4fa39dee0a7c12c8fa285e73c8411b850108023ec46e182f306053efe01f803b09793ef62878fb11b860a9c76f4fbb84b618b27dcc63112b5277e4c289df13153ede140827d0be13ed62ba85771b36005250ac31f14293ece11b86229f630a9411983068bab1b142868d3d0d360bd42ea4faf8ade15cc00a4f1d898a3c727d6c4490ce93eae4b0897116f223ca7d4c94d0c22242a6a6c32b12690e36362838d1a993e9e491895f1312232c4784fa584ee098a7d1c31b05fd3e8621d84490d1d00be23c8d3d005e3d1c00a4f9f8d5a330c4cc4c338dd2308260cc96f16f223c2282c6970a0a3062593c2a518650bce15382f301022c9a17bc2f70c593e761ca8d889f170a947c54f9b86661c827ccc141060d3e5e153869a9f2b170c0594f93854a3baa7c8c9990bf224427c7c6310fd93bae040808300fe3baa7c6c3951b193e2e11f83069da73b4c04e4ebd853e170c0e981ff1d7a004a7c4c5ad01063e1e3138f470ced3e1649a88fb0bf224da635c08918d53e0e2368f2f09313e062368f2f1ce61eec7bfc0871d552f367a3802f17993df64c8890910de24827bdc2c905860b740704f7983ea270a714ce290f6d3dde198892a9eeb11141e54f73815e00ea7b8cb5f126529962398a649edf0cc449b4e919d2226b27b6c183097d3dae13d8262805f10040174f69926615444974f6786ce3d963588e309ec7056c6074f6192761ad44d14f5f8a1214342ba87ba9ebb25b45b088ee9eb724cc7acc6b513113d5e00881391e7201ba7aaca3b1055192e3258790823f0b8c08f4c798d3231e47604f53993e23027a8c0ef0fa93d3e5b088f6965f2cbc48c4f4d814e00ea7a5c2e710e53046608895a9e931ad44784f478c4e0a043164f458d6224d27a1ceef0c8a3d06358893a991319b46444f3f83a206fa79ec1a308613cee04286769e7319b411886289e6f04fc03f4f3585423a3a799c4430f753cc625d80a70ebd08ee2e3823b0c51)))) (q (q (ReplayFast.packedGroup 6 0x3992710c5bd20fd31e6296900298271a5463c4b97888a3afa5b8c089182521462db872a85eb0bd47b147df853e1f7a3dec17b10a11c1e1b28706865f0cbc0ca8e208437086c08889270f7a0cc2596c0c70a3e33d22c6c1950b1a42f254ac553146f06542c947bd93520c2c4b1899f136216e42e885cf03820ddc1c58395055a1ddc52884810a22418c23d87f503aa1bde2ff890e8437044433d821b206a1bdc49e892d126624bc489893f0d3e15443fc880114922a8c3ee8829115a20bc30d81d1126a16e456785cf03820ddc327c2ad172e120219cc3390c9e1b3a37bc111043640d433d8ee51e0a3404684861b0d3e1fe45248aa3166e28ec66f81c1159e1ac446c81d11331086e088821b126e24f449689390d3e1fe452486ad127e1b942fa89350d7e1af428886230902098451b421b84363d6483283310d3e1fe45518b3719ba070434f87f9154628ec524867b0d6a3b1446681d113262d942ec85110ded0cc60888f0284371ad44af41d199263fda088c11121c22a5457e8b7108e607448088ea518d2086c84584d30d42426c28886230d763cec5968eaf066224b4470892b126a1ec40cd838308ae0a8c3de43318d620cc2757c987214620140ee82a305851ef63de8aa8965b43847a08331952a074480890e115fa2dc4752821b21161a84269847318d204444b2898f135626644a9838308ae23dc0cd833109c6141c28487f3015e2cb2198d0110a221aec5548f3b01760904162421b88e6133c25c86a918e201744698b1d07d507468708a9515fa2dc4239811103a2422c86884d3167a086c1988f45125a24cc47089131256115c0cd80c507062aa42888eae97a3333c5e84f3b88e617142718403181614cc79d49479eee251c85589149e8b1ac410dc11121c22a5457e8b7103a2422c269821992ca24fc85d898e83a311cc57e84cf097212dc35486a318e20ee44698f45163a339c08982e1024a086c10c85090c461aec0e882631f7e18940588c0a9e8b16e42e88c0b01623a5e0d982a896e3438454a8e9716e24344777ceef11ae3d125b8cb712196438a5b8ce9702222a548708ff916e23f44854d09916be23ec2ff90a896e316e42e785d103820ddc358892d126624bc47089130aa2031459d8e070f7e14443bc8b709ff304448718fd1215e3fe2871ce9702221ac445d4331866224ea74bc111152a43844d089ab1d2e438c752c5b91fce1742388c9990336236442d893f1b8a2d6c076877d0f061c2c5248a9d0f22324c085814f06a636143884e97822243844d58ee11d4a3f4474b8952a1db26ac2fe8952a1d717fc4884eaf8a12141c7578b2d89722cb425f50e992aa2d6c47250e78d8a056c1934ea592ca439449f433186623a92872c97510b6227446c88f71252263c86989aaa12b425449450e38be62662856d0ad1331438608890558dde1af4293904119d21bbc35e86bf213a149c8208a690612144445d8d090d6242521eec6ef0d7e421435e85bb0c46098412f85d907ba1a4a820c5310c461afc12f846298c30a64231c69318c2118a54ac1111d8922ee499892f127e187e01588e082231b8c80886e30d462a5408886a516421b741438329117619ac1a28b4b0a2214c431185271df6119435f830904b6415430f879320820b7c2738af8a08313ac75290e11d4e24b48208912a1c33a947538b2f208224745b988dea08322cc4778f498be623b2753cea712312cbe4ac8955122e23946a28a97141922ee37188bb152b410484e903513821b8c35186a516421b741438329068a061454a8695210a2cbc16f84e71e923e1286fc9350bf223ea842d0170f253d2635a8c379f52264a597cb2f125a24cc4978913116e2382597cb2f05a61e0c54e86b51f4d2cbe5a08b2f1e920c2c67b88b312d12d0661b8954952b3f7c81a86bd0a1e2a542988b41080e006c1b98efd16cd044636c90850dba230c3368110a1bb437430285fd121943764a785ff11f9436e1e58a2ea1b3076c57748b3818a22ca86bc7bb0b9d43562728df096e7066c0768b5b0efa1e0c5248a9d0e4e120408584ab06ee01045b950d38616066c0628cf7164633d4197832d0ee21ddc5518ad70fba1e3c5388357138e0a3c66750d18b7217442e78ee9219f3d1c0b9862ca19b0b7c35250cb85ba30d2864cd610b2d42d685a82a8a18f3aa437050c59dbe173a85ac1b30ba13f4616f8c34952b1424287841d080e42d483643ab865603b41d58a949ef33de46c24711808e0c34388411188e6133c088818503123f4428750c384c201ba860c0a902b2038285fc2df0d5142f63ea84a4a177371485cc8f719ee24a285bc98f1efb1ab44c44ea7925e25544b48cf711cd292e52588ea954b3a9c5528f7ca0ab415434a862c96832d0485a4ea59d4a258285ac01908f641f428750b38dc631345a550b192c232ec75250af96be23ec2fc90a8a15b254c3088910967b24d448f899912b6261459e88eca15733dc47150a996be24da853c6b1134142967f58ff2a14726142fc8904a1431ac4488509f8d6226aa84ec6ef2021426e23985090a0e0dec77650999e8226aa84bc9950c8a266279dc50f0c4e02d40a280871e7542564b28a4b11ed22ee45d86dca02700fc0419012a127190c32089a6a12311b429184d7092d21fe0ed887e91771b6475488ba9dab004c76a508f8706254a822c0112089) (q (ReplayFast.packedGroup 6 0xb5e34e802102523f942ff86831e0a2b6c3858b3314da0b5c48888a51ea10b5e7f285fd1e0a0b5c80890139fa2254a16bcfe50bfa17fc7828adb1b1e404446c82d711ed404656d870b0aa238742ee84a49f371a7409480209ea315447a842d783362b6c385874301da2d8425582670216154c2ee804705ae3e6c3864e019c02042a7f2c6831e0a2b6c3858b33067229b41ee88d113563a7c7a84ea78aee20de1a186dc8d070ce475386830d3a00844ae86451e062592341c69d00420ce47538f0312b225744b285ff11fe2cac40a870910261f742fe89410aa2245c43c883706763f44472433b83361654341835706aa0c4c18a833b20313a9e1ee896086733a9c19c8921123e17cc49243399d4e3c1419c899913223a3484b8fe510222eea7f2c96b118a211c80889909a5b206469643399d4e0ce44b685f312e120261fd8ffd1706202219ccfe51e0a0ce480b90130c162422817c1950b29404e3048987134215444a58fd1202623ba80bc5f30671404e0768d9f9196367c2544ee591b23b9447b43399d4e0ce422cc90d0bf2267219ccea71e0a3f944c58e9f106a26744d590130f221f6440888d71d4e3c1474f899d13560ce444a885313160f3c65d86cf0c9a3f44479819b0f8a34e41898458a027234442990118e162b6c7a8c4a507623d427f2cea71f0b25744ad85f312c13d461d78f2b866e327a782c69d00423c0e37188489dcb2ccc3a187750b612a3e45b8a8f197b0ca465e4dab9dca0a9c0a18daa9df7100c7e24ee58cda08f477d85c5080618ba17dc02d080219ac4fd8ecd05f53b6e1a0902e9d4f1a740108d978dde21223a9c5c50ea5060681582ac8043060449e80211dc934062e88c7f1fc9322686c82228043060401089271a023222684c6230a11340649e8ea51e05088e113822304ee0822644c1810042249c81889b0985f066c5ad8b4d03e122ee27c8c890c45086e5d088f0830300840c08937214e42cc49041818042086c489892f0222151484e893b216624fc32283370d9e204456d8b611e5623840c087118bfe23ea10dc021185e365c0108c2f1a12086c7528ec48437086c0108c2f1db617e4850421b804222ec6178d090e22086c680471185b6044463581e121b2082410f868105861a5c52f421b8042044410d88bb185e427c38885fd0d62254a388c3cf03021ac438888f6985f22ec08885450dc630bc8088918985f404449285ff11f22e8486688de917722ec84e8d08941f283c4cc48bb822215d42bb86e9213a34a445d86632092419210dc021122e42cc7824021804225cc49e899f11aa215c10d85451dca0c2c2ba857716a6099461786b5134a19b42dc823b1e72386c3fa809f06563a9c3b88f1399f20ab2753c9d315ae072416884a503f21f52617c021127a086c77289b116a6198c37286b5134a306682481c280432bf40104af781da238a552cacf02e618a2010c21b004224dc853896d0aee15d404d893712ba261c57b86e3133a2a9435a899b0cda16e436d8f130d792a9646489371096223486988ef0dc60aac19590cd15492bde4ae88bb065222dc47783dd2072404c57b8990965f277447b4af58022005457a48bb8dd2198c36d4021843615140108b2f125e24ec45d8c19127e1914456882f066e2eec408870b15b6072416882d3094a07ec0fc8f5098331b8c67490cd1256181447d48bb917624cc496854511c2381c5a5c51116952cbe10d8021165e0aac60c8b5f185e06043588e988303139c0248c850b0a062c0c08c3a985f0aac35890e49833008460c86e319d2433486e47e78022005400987e69833086c2bb857500422cbc2a286e30d7e405c1848c2f0dc61ad460c8e4b8b721e4a617c6e3055630bc4b88ea71c220ca436d866d1c952a3e5bc8a8f171530be1858fab1e920c2c5bc4b2f9e0a1b8c5978ce9219a422257ac013100d008610d8021125e24b449983dd20aa15d42bb836703860ca445b88e120723e12525c5b91d61008682a83dd043640fc010901320722bd44a48605120d00862bb85750a8a0c2c525802109d62962525c9691c22239c0e1832919c900863748021079e4104525898511da2b047034a4b861619ec83d87710eee2b5c52887dd094a3d4c1d886bd0a22292c6498c2ea0f70c2c591886f11b94106374830b20821ad460c50418d7a195431182990d1540fe81f8f0487bb1bbc1ee86a2a07f40fc1ee8a58a07f256c59790130bee250281cc6ef2199404e2738a58965f0aac1958b2ea00735842ca4f37941e2cea10dc21b0a4e044449e8a7d1dc90cc627187f508f63cda10dc111133e24f4155821b12a20cc42fe89a88663044449e8ee5206a0cc279ec0491e79290600b8a409bcf379c83d4f81854e3e02658c5c519613afe33d8ebe9cff19942df8dff156a1b642bd8e7e9ff31bcc56a853d0d793fde33286eb1f8f1b642df856b0db6063473fceb100f9327e16980f101de39fa22ccc9f08b11636048858c9dfb362477e4fa38072404a520ca4102913e4e29390409f031a5c7c94f77853e3f1a41ac51f106909b6155826c9ec71b9481f43b79d9a0eda7a2c5330d793cee0368fa29e0312547c04cb18d2a3c025c4c01b17112dee2898b7a98ef15c463b47698ed232c2614c69918513bee33690389d7f176c8494eaf9df6138a6d4c2a11b51220e2388882976b11ac5da4e658942) (ReplayFast.packedGroup 6 0x212c464898711de16c4490480b91ae3a5219dc847111226144ca891f067623b21bcc47309720de409280fb0a1e14240438ac28fa70f9c1b488ae8bab08741ee85d50ea73f0c6b78fc30d5a266c2fc890a8bab21cc0da44b38d8a10946c443dd843a0f743a98f0a87bb17542de85bb0d2e0f7410e81b509a6133c77a84b30a62188c5878d89187209642ec44b3828611cc2d18b830ade12cc20380b900d603923e4c1df0bb11d4e2ea83dd043a06d43e48753184d1f3e0628e428ea716ec23985bd0ebe050c3a9856f0ae6004434b80f51cea02e45d48ce902321f3c5c187bb11a6339a3e4c1b5043a17542dd84730b7a1d7c0a187530ade15cc00885450d2e0f7435486a305be1f243e7c6230d7608bc61c47c982862e0c36287bb06120c842ec80e5038202e407387c91252263c47b82ad155a232a3e4c6430eff20443858c028c870cdc321475388e612dc25c8b6b087e143a2eac21d1e1606d4239869b054e0a9410e87530efe133c3e987c91f5e15142ea85110c4613ec50a83291016190c40990dd0fba261c4ce8b9d12951f2615382a5003a1f242ff87ce8fa7133c239909b0a62173c76f839b0a1e0d8c776477f8ea60f7461381b507ba11cc34d82a5054e1f4c2b78a8d0a6211943af877f0716305a546c4730d360a9c15285d50ebd1dfe3a9804f036a11cc34d82a7054a1d7c1ee87d31f5e151410e85310a66188c77e84fb01c63784117830302420ca4073877f0c86202e86e89a08bab175436283f71b111f4e239875f08ce12da3a9c1b508e61a6c3a984d3099e1f4c3ef88058b9e1b141c78d888fbf315c31147d3809a0a9c15285d10fbe201401e87f301021f4c0ef83371bee339431186a115191d4e239869b054e0a94354875f05be0de42b980fb0976119e1b185ce86f311cc25b84b906d60b5e092850e843b06d4239821d053e31a43a981be852b09ec112421d85ae06d410e837910921a5c14a814304ae29ec1828b6918450a562e385c505290de6239869b06f20a9c15282958f921f3c2fc87cc843b06d44398849036a0b5c23982950d2e17142e3821d099e1d7c0a182571872308c180823d0ae60d2a12bc6bb1b120fec5c1421d836a0b5c14a85c70b8a11cc026839f043a1a843af814314f6119c5e08e8b097612dc61c818b047a1e6210ec5c70b8a1a5c5c3814314f6119c7458c3918460c0440582570ae639e410e4e8b8d763fac6c44b87807a02046fb429588e61a6c15283f10d42133c0268223101607ac79082950c5210047ec822490e70b7c6af43f188e60a94153875f06f300bc8038bda85af0b5c2dc8d89170e1b1218dc8091e410b5e7fe85b907f60fc47668f86836b1a7401082d7063606d44ba83791a8112260f08ea086f30b5c34e8021213a0ce41bc8f890b8a06fa1bcc339213a171c78c41b585ae427434e802105ae06d418dc31d06f106d60da869d00420b5c14f831d157a005c299862303ae3dea0dac1b51e2a1a7401082d7053e0c7478f84890b920dbc7a8831b028204ec7bd878903ce224c0368329157a1afc2888e8b06963f8c04484651d3a21cc05d84830f6e290c7ed9013934243ac4d54fdb8aa2190a74ec05d0d423a741f490dc9ea31a740108f5105ad3c7e34e802105ae0a7c78f869d00420b5c18e81b51e2a3f6c18d8abd09fe2fa27f1d0a3130d190e32186ce86370a7c7bb830500da01a43c4831a9fb71a740108f51863a0a7c7a88ea0836b0b5c84e81b49f37066c47b41b585ae42cc34e802105ae06d42e285c7037d313e620834a837f0a7c18e90472042313c0408f9a836b3c5434e802105ae0a7c7ed81bf0d3a008416b8f151fb6074c0eb81b49e3308fc00b829f063a224c6d4830502763dec78c81b49fb71a7401082d71f130a7c18e8f89008a0b0c16e90c10d361d4c542847b1d823e6e03f834a9f130a7c7a881e71e32313a7a8c1dd208d3c5634e802107ba0b5a77fc1e30ba11a0e5c187f287e316e41fd8f471f0e2f3478a83f10a1e050c7c443dd853e0c747818339157a14cc3118fdb1ef611ec0a18c39150a08bc77f85d8867316e47ed85d085af1a740108f0305ae25d419c869d00420f746a085b90d06212435d8b878c4608dc7908f191013140418146838d8a00bc4048d8885af0ce434e80210d060b5c4908f030d3a00844d08b870c7e0f7432185b90c4e18a41fd82371ea12e1e4c389a107ba26742a88835119222344258b2b066e2044409881516661dd43858adb0fba1c240e482d105a61294416824b01de1c645c381f7051a0024179835b09012e1e464884b0e32129444687871ac20eb4538858f00120bcc1a7801e85e714445c342d786721a7401082f305ad3afe07784aa85e718fc1ee8f031d7e26ac17986429d7f3c0c1ee863f1d7e0bce2dc82f30c4e3ba42e742f38b723c0c56785cf07160e541798f519b123f8a16bc2d71f353c166e1824285af1a740108f031e0a0b5c40883391ea22cac8755011862a358260bcc170b9e17641f5826104b238842dd8c3900713c1634e80211e063c127f2c333051a0d52782cf0505ae204459589289e0b0ce416b88110d3a00847828f030bfa3d461ee89ab1d3e32ec3674f058d3a008478182d710221a0c7a88f050947066c06280ed03e2367c39f89d315ae128c2554f5185ae20447a844a38bba128c16a4f519656404a782cb2b11ed))) (q (ReplayFast.packedGroup 6 0xfa1dbc9a31df6264a1bccbb300dd07a600a8013007506e657e81b903d211cc38885311b120edc1e384b7097e133c5d8839f06f10ede2988473076e16fc50c839e876f14c418d8c0b14320a9472089ea83d311cc2d1850903d20e7e2e085c3007507a634d82a51c823bb20dccafd03d206e434b85c10b86020c0a185a31b86188a0dcc1b90a222bf40f48089010e0e7c04c86671d4207bc77783bf0a66188c58081a31f82319c34d850f1cee0a9c14f8c3b076e0ddc595896512ea23dc24080ed1c512cae356895f131225bc19b8923116e23c20dcc1e915fa0224043839f0132199c75081ef077e1c442d18b2b010606e463383091c5e210635689a3066e242c1d1c29110810e7e0f48711073e0de657e8c5f0112021c298862307463f0434d82a5054e3e0482d83c31f920de21cfc1e9073e2cae044808708f23f24283439f83d21c441cf8b2b1bd610fc2594b2b95fa07a4388839f1dde179c21e84b293d717b42f382850ce9202610085ec83d31c4457e81e903db16fc0f6853114322caa0f6cafd0b462caa0f4c1ed06362bf43118fc10d363e04388880903d214c46c48efd1f8a08bc4f58f6b0bd127ae1178fa483db20243888afd0b460bdc4f5869908f23bac4538675186e304c17f831f112607b2453c5e9040606dc7cc8cfe90131c4457e8809114e1a542e085c30b7e2fb429883a108ca286401f803907c92fb62d185071de600fc01c8b7991a60f92453c80915fa229c3118fc10d360c6c7c083bb1dfa17b41008fc4863714c46c48623046e0c6a453cafd10120f3c10587110b460bdc4f5869908f23bac63381ff074a17a431f8675010a339c61b8c1304f63af409d82ff1e7e0704453806f0612102c7698ee51cf22de484a8add123229344734b7997da2de4772c95512b22b744b24b7996f239e2769ce9f1f56249273cc98f12d22474475833711652de65bc89751232239c19b8ce496f3147c56e885b113a23645bc89290aa6153c2c58ee510321e441ab4add8aa22b725f6c96b13323a345f688ec93d71a6c28385091dea3e0217bc9eb0d323a1c1fd86c505ee142a4f5c69b13d61b12404c71115fa20242df8b2b143214c42d14b2b8b861704769480995fa1c4440485310c460e8c7e0869b054a0a9c73c8bdb16563bf6311836b0a02179c50a867496572bf47e2837504020e942f4863f1dfa25c44c58e9f13562b7656e8b2a9dfb3f0c3188efb8c122532404c5a3101211e428385091deb0dac0a08c538bda228c2f348098792319c73c471195fa16dc404847301661a6c153803b1c8217b42f387111712080422184030ce9138e23c801b09c63bca575c5b70792314c2e8480995fa16dc4048ea11dde02247458b0115d53bbe221843f0bcd2c062988d8916012bae2d1850708f242345754ea18bd2111c2f64e8b8b6e399c3ef8ecd0b46141c20090c490132bf42db8e8b1d423bbc19c88089ddf16dc74a86230b9e3f041c58f810d3520264248acf1d2a1aec43188090c593a862db8e9d8fbe3a563628f9d0b9d3a2e57e8e8b1d2a2bf42db85310c463f0434d85cf07363b645c44e958b6e168c2e885cf100a3b64629d08d0bd90dc62858c5306e13a2e57e85b71cce1f7c2d188051cf30f2401e85ec9c87143c0a182f91ade1a6a6f0c4430166143c0a18d6f20b5229e16f88a697d72fac1164d798b7616f40404abb957635be2dd85bd01052aee60283b70716020a340c2a7157508266fb820903aa06e434082269a8709dc3454ce7986e3f4c2844b7992ca25d44948b7911ed30de2d18239045e3f5c0404afd95fa0442618c5b91e41309e3568c3694f702140438efa836b1bc44244111836a08742b88f03022100b62398773005a0be453d4c23909e224446689e2982f211c44488c513c500ee01f803b097d08760da821d0dde29a47c986bc816716f40594947a01a0c1214dc6930d1209ec14d480b8ebe03ec618471188e63bb4287444b854a350a1bdc0c502190cf60e0822085af11cc25b84b906f60b5a10ec21d128e202c19e8fe3089624fc6e289a1135624447bc88f68897251c19e880b043a04442a28a8d10222054385870916d6112c35890de867b251c8098947101606d410e81110a8a2a3440888150e161c2419e8b6b08963a9438886ad20ed2e1e1f483e7083e1192225c9871ede24246c288ee867b3dc419e82e108962ea486e4b6ba0f224ea405c21d1016251c86590a896d30b743544b3d85ba357a19ec95d067a3ec2556c1650d89251e10e81110a8a06d440584cf148a21cc8588219151a204440a87750e122b0c4a38aad1679251e10e81b51016133c5228873043204442a28946955b2ab42f9844a928f2a344088775128e2b0e499895911d624741858b22928f2a344a38ec4955b0cf447289171a8a24b24a3c5b9159e1f7c0e086c50612251a546cf431775251e40888150eea1c2415689131af2237a405c21d10163bbc4d088d71331202e8688ec48ea7251c49545d5927e371485c896488d301e46fb444b9ede23bc4908cf7126d0f7686e899d1212185c4a5433b8a1e2b0c284421d843a06d423983dd1f2e0cec71781b5099e202c75a43798a0e112c2988468867708741ee81b50baa0de42a287531c5e082c32188111026205459987430eea1f743848a451f0a0cec40583cf151a17cc4c588d110a624942d888f2951b) (q (ReplayFast.packedGroup 6 0x29ac28645638bf6158a755c29903ba089a6fdc5f50c022522638c06f0d8a09842e84c0186821b825eccdfb13392bbe4a889a90bfa267a4e7c5fb1335158e300894e83b3076457741838ac6060c2b887118a5a39bc2df846d139e14240c282f88307060c2db85630ae211b43888bd918023f142e78c71091e12e2600c5b708da1a6c28385091e66300405a90371c823db25ecc5b708da1a6c2b880b3054e00ec42ec39115d11c460c185631d5614b460e85b708da1a6c2b885070a123e5c0c280b51d9e33fa0c1c52d0ac615c423685090e22141c6bf90370306217453283c5007e0e7c60582a117b11c462b1857108da3aac3378a19073e14b428487110282229a755c5711b2e11b438b8cff0a5a3e622b1ceab0a5a3e942b18f871cde3abc33285bf08da273c1e485e69d573e942b1846d1f0a39bc7578f271cde14b47554b9b97360ea27d2c46d1f0a3ec47d285230a0e3f162db8eef21ad3e967d885b71f0a158c79f846d0a5a141c7d28eef0f753ec67c4852d1f613ed630989489f633cfc7c2856308da141c6bf8fcf17b13ebe30489969f5717042e1807e97b311b42838d7f0a1238ec83590e70152021c0368407003617045ec4fa588da14247e79037026a41d27cbc46d0a0e022404287bb206d3e263738b489f0b3c947c3852d1f093d4633882010bd23d442f74f878b6e2ba41c88f869f0b3e142bb857518c633fa7c2c5751f0a17041e486710bde080457c4f858aee15d42b1846d1f0e314c61983632051318e3688b488ac7158c2df86651b563e046318e6f068601f27c0c5750aee01f271ec0d51edd27c615282bc8ac711b42b18f8113e238f27c0c5b7072202cc7c4869a9c7b365c7938d7f1f0927c62b185750aee32444538ed918a617042db8f81170602044f88cfe8ac711b42b18d971c7a196c370834319fe06e47cb8f998a0e168c7674f9799fe11b46758f950106050c2878437087e17bc1028f9385321a320dcc5c1037138f65748e3c9f130a9c5804e3d8ac6365c236852d0a12141c2d181411f9238f4767ceef0b863b3a71ec8a7183f38f482245638aea15dc57485630cb61b9460f4e3f8c1a183c47e456398f23cfc2b184ef0a5a15d42bb88a70ac611b424e80cf1f12307c36b8e3e9f1331bc3688cff0102170461984b291b731c4203833b00d6236a7c3c5750aee3bf27c2c5c103723f127c0c52b168a314a7bcce111b7220c461783669ee306641a94e3f9f6a38fa60fcc1f19fd3dbe14f8ef7063209641824f6b8cde431a7a8c5c107912fb60a08bec9b9337245c34f438aea15dc00a4f3f8dc62d2278fc4df217d058e0d1815f02c61262451c32b06cd11a62dc813f21690aa600c801b0552303214ac46911460a5278cc0cf09352da626f8b689e2b137c6f84f0b85b640021a2c3450dae0614287903d06753c16236849d1e5e037c1b990729e072094181483d8cd220f277ec3c918a53bee495893b1deb185c47d4c339dde0dac629403d807e00f40408b010bde16fc33a4bf781ca2fdc3718ea697ef039457e8bf70dd230cc7ef8e298cb633fa33cc01b00260f24338867897ef03945fb857515fa229c714801106823bce3718d9a914f170c15280131d7619c44534e2981ca2fdc2ba8afd1c5216dc580846718a538a60728bf70aea2bf43718e291dd70d046cd4e29802a411400e8b010c620272613c67101020eec44d4bf781ca2bf46cb8bf715fa03946cb8c270021365e1a08be097ef2fdc0098afd01ca309e3378b2097ef039457e87d30b8216dc04e801d0102020c58bc63120891f4e58081b905f22f8400a41b98cde0f0c2f340e595fa06e411c85c10b8616fc0728141031a1d9a089c5b70d2a0f0426787d309761aa4089804a81cb365c57e82390b6e16fc2e185c10d2e1a540dc8bf7162e178c222803f19fe16140a183c1096a12c44a380b90d520afc0b280e505be309c7174b1795fa08e42df85c30b821a5c0dc8b170112020c0a18c3786963af25fbcafd047216fc2e185c10372157c2b08a8707922c5e58b807b186e17ba58bcb1719fe17bc040827d0d012c5e7d682810d020202543c4e11c891d9e042807f054e3af217acb17002508e66cb81b915fa38a417a82a51d1e140c11c8085031a3e2c33a88a685eb3f740dc82f508f211cc0da876685eb3f7471481b905ea05040c6807f17ee0c6c5434bf7837238a417a85730aca2bf47ee807f010a151433a89eb0bd20e941dd836b040a34f43ef85111dd625d44c789ab17ee254a775c6ad076d3b964d589991da718244a94ad3894a25c217acafd0d363f740dc8b011da6314c378852706d62b4c17a850c8473004c11c82f9060d3b4e2c28e4118a53af6782830684ef09ec13b85e89cf309f414085e89c5306e457e8ce7888a11242f34ca992d628344764c1392ea283447b4b2f965e25920dcc1b51b2e06e250cc1431432168a0f6c233060906e60dc8e9303d928668268a18936f32a4488484188f211ec58042f998a601ec4db85e883db2bf417c85b703d90be60dc8afd05f20a947478c13186e17a403d8141108130de143867490832bf40dc82f9054a3a3c609832903de07fc0db8305061221044d583a31221304e17884fd0d890be67ee8b0108f21a6c17c850f17b60dac4f541b99b2e06e25f6c0fd165706940c74b01807a00fc2f647118a0e14240a08c5306d6) (ReplayFast.packedGroup 6 0x3d8433885770aea15c430986150c0e29ac1018f5111f90f6635a8932840716dc72f820318a63b041dd8e6c84570d0414f8503150a050c7cc401f89660f6400f899f135217fc48789b10ae2010401083410a06258c4b98927131a28541158049094623d2115c57100820084059822b100b16ec402422b8ae201040108c6d0fea050c5c18f5f16f1007e2b883d9008209942a2801f12c2234444a8853131625c44d18925133a20d434f87f90fee200452489d315ae1f7425284a9076217740e480ef138a1f544e3822b109527161d88a49106a072407787d5138e06b40e2884b999e2784207c40f0b1d1e8e4b7835b8d6a24ba00fc3d9003e0d3e2fd899b02eb1ad449b401f808215142b884b3079e0f644d883410a0626cc4da85fb109623244b6888d130e1a7c41a87f90fee20044018a491546274c56b87dd0e12129425480e7142a02cc0ba835b08a229c42c7851d01de1e8c12582d105e61c541a7801f0df11e8e1a682ad03823e342ec435b86b20d6c3d1417581ce12946c78a6d04ca02cc0ba83b306b21ffc3d1c081090a050c15389c482eb1e8c3d48701152a05d41258cce914f18c450f43d98ce2229c1ec89a51352249c49e830b0c62265c72f81ef0402243c19583a287b3229c33884b30ae215dc2ba8545162a397c2db81ef0402080c62982e30d3e3b0461387f713a62b5c574869b07b20f5c05580b105a2048c1958ee2962b3d84569c60714d7264c50fc6b51269280635a893a914f12cc4538a011d71229e1a085030aee15d44538c27054e220a500c3410ce212cc2b885770aea15144538c270d0209f42f783a5143e28045694a1f8c0e27e44b544b3808215c42598a1f14d6008250fc6710aea15c450f85b715df179c568ced90b9d287e2b885751ea22be2259c34109661b4450a86bc89670d0450a84b314d62bba50ac62309f62852281c6990a06287c76044b3868215d42b884b300321a041e4827d0bdd12ce2ba85710aee19e463780811f2e226c6198ed909651d6608588a088630a6413143df809210c2172c8dd0a1d060e1a186e0816b012411040678cb617ba020cf2507be0b940c18067072e010479f846d0a5a142405a8a0713611c46307890c8b3f39e431443df808215d41728577002219b403381831e7e0f7c0c1846d0b7e281c0558d6707ae179a2c0c66d0c510b9679f818300ce0e5c17285811361051603789d102891606388804085cb3cfc0c1804100ce0e2417283df872e26c2172c5bf0cca3e042c0875880cf14b4033421f85ca087a033c067008211b428383fb1fe6019c295818280cf15dc2ba80411e7e11b42968e3b00ce3cbc20183fb07be3fcc4d885b9155a41d2282c0ab05790f7e50385bf0cca02ac15e858100f9019e282884880833e240c1804115a20e4c2968ff280832b44033804108da14b4284906b0b3e11b42968e3b1fd241ac7d583de95a3060c56883971e7e26c4568846d008214b428387bb00ce3daa568c041030614b429548dd887e0dac19d459fa0b23db2295c46d203635ea13ac3412015019e568806682730d0c0a08dc280cf14b402081830b463ec46c6404182720104296859e8083010409c852d03060e5c2ba846d1c723cbc03380191f91019e0c1857504e901060c18139072e0104295859e80833cfc0208b53068204e40338fcd054e2c52033cf3f00822d4c4c689a9030604e41cb846d1a2238e426e80bb1a6e23d446e82a7128e0c2479f857112e615140cd81f10e861e443ec806691bb11b40c18d1109ba0e5c46e8e38808314b4020452b89f614ac6758183053e3dbc71e8319128e12442bb85751e86004c7d14b15830635e44dc40418272167c02048838b6e1a6a2cfc571030611b468884dd072e3fa471c80bb0aee15d46f38d79157a3de213ac46d072e344426e8f0513710106236813903060e5c71c8d1109ba34dc286857500823b2c203801920d9010609c8b490daa060c1cb8e3908da344426e8d370aee15d405980411e8600444f88ebc8083060c09c8b490daa0e5c441827504fa15c42368e391a22137469b850d15d2167c4698f3f05ca1a7c7e283971c7202ec2368d1109ba010246ec8250d8901064008a9d0ff22a8c10f822503820104158891916ba237a441c681110504e679f8eb918c604e2441c46d092e38e426e8d371e0504e629681388b033e5c58a41398aee15d47d28183027216047f483931fe516062368f3f030604e44d88c271f2e16022cfc36b18d90f7e5a7869a85130eec1ba41399f0e060c236859f11063f3c1c98f011ce6126409c83df00de15c479f869f05ca1fdc4e98d9919521b1435e825f04c2096c36a860f0512089c0f78b3f11b932a66a68ca89f9f00642ba846d1c723cbc7e4c4071d97296c362459f9f0e15dc2cf8ecb1ce5167e0c18e39155a167a7e2c04b07c93ec603583930b3d3e967a18011183f004c60f4f998d363e5e2e085c30101167e23684970b3e38e27c3c57103062af436283091b120c7c19083931faa38ec44180bb0d3e1fe44008aa3153a0abc48e89192076237a7c2c5b915493db60c286e09e4f078c66b4d7b88da35ea778cdd913a314b44e84dfb9bf6180430185b914be23f20c1cf251e7e060c577818314d729ac76785fb129d3b3e3008a6b9296184c4ce45058da21b54296857708da36ac778844b1e860af434d85050c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170c0ff8ea0860f25cc49388b711e904e627686950aea04e474a8fc10c4504e62ba84ed08f611e434c801f0dc22e440e1856302821d9c09c830706020a740d881b706422fb405a87118cc61bde4d487111329198e44b8827121d15d6276847b08f2007c370866f15d6007c370866f09da11e41e4847b0d321a545c881c3047605043b38307036e17b2276c01f0dc219bc50c84ed0aea02cc2db8c2b160115d6276801f0dc219bc50c8b910082070c2b181411f56143c19d88dd0d3609945c445638cde08ea276c01f0dc219bc36e8b9103860f6405985b709da05043b385090a1e140c1b286bb0bae096418144ed8b6e005477e43d9848e26a44ca827b8c1a253a123c6631f5e254211dc015183d070e0e1801f00822bf43388b208387070c11d897304f619b460e8a4b003e091c11d81c312e609ec4d8866d0f1a307213dc23b04f624f4195801f048e26a40e1897308e601044b1898d010a022475c84ed133e158c1ec88db145e12e41eb84d111ea33dc49385d903c21bda2b1c4730112158c46d90da8ac7021404480190b76435c50444ed97c219c41418e5e87b3006482842818bfa254213dc01f1b2e08ec0e183410dc209ec140899f1b5625cc23980891432091c4d485750bfe243c05987f50a060c7c841423b87b2007c12385630f4608ec4d84265963a234c13284ed07c11e8e00f82470ac619b45f0878d8b7e231a39ac9150c12247a36fc9350c1224aa2b1c3d91ec2158c4e783d90ac619e62fd81748ae30cac49945638ac611cc1ec80850112007c5f08671050615c446d8a2f0782397c7b086638c0e3ed22b1c3d903861e8a1ecc01f1b2e091c6d580890ac611cc50c83d90aeb007c6cb89b08ac7007c0e182470cf2007c6cb82471b56070c4b6808908e628644cd83d917b1140e3118fd6869f17440ef806e861b154c71541c3803e091c00f8503061a08ec0e18f6084770214044866d0b72315411d8f391c363d5c7608d088387010425081c30a060d3c01045038386007c6d583410a06267c4d489a519aa300414086811af217f42ff89511d3a243a281c3410386007c1868c0105021a041eccd7907b2158c2fd86031d3a24321ecc99d0c2618544a58e9d12110c360e189b084ff007c37042478cc61b945fd824684cb234c72d42478cc61b9436f41c38ce2007c5f082831b2e397c281827f17220f642ba81c31352265c5cf8d46838719c41418e5f0652099427981c3013e153c2a9869f0ff21fdc4018a490e8e274c56b870914da363c0a78ffb0e36271c390874d025a1e34168824716b61cd438a4247861a0d4412382ea8e6b1c6c39a869f0ff22a8c52480590a3a2c9468380c903522cda425cffb1032278418683508f1b1a7c3fc8a49127624d46498d7c8aef0c344f04571803217042b885f08aeb007c5f082830aea2f846cb893d0ce209fc35a8b9f134915d6338869f0fee2b5c25283a50bdd0f6600f8be104fe19c46cb83d9173e26222b8c47906d62822281c01f17c209fc1418b910ce201044b08e5f12b618c469741c3810a02247cb82f8803f15dc2ba801f00263d0c008803f0386010457e84b38406411403c83a90fda38a470242038b6e314a0e1c01f0aea15dc0e1809b16a615d42bb85711c22004c7a180110f2e1e2c2a285fb003a1a7c3fb8ad7094a0ec41d7869f0fee274c64f90431145070e00f8f430aee15d4008801300f200fc1d487ed03861ad41b341c38aee15d47a180110026410c00e85770aea3d0c008801300f200fc1d487ed03861b4442441c3994a2c5a00fc01f0386010457e82030dc637fa101c04115fa16fc2bb857505f1070e00f8203003e070c5d7801f1b5615c402081c3004226c47528acf1e7226d40e086230d8a08ae1848a5c8387007c0e182038cda1b9460c41c3840626a400f85711b5624f42df854503861e3411583a3121d08ae6d5893d0cda22ec11543a38b7e20f2115c32b1ab639ec49341c395ae274c4b981c30949080e101869e83870e940e14203803e15c43368dab040624bc3fb89d30b7e088e19589d4843707bc2f44203803e1fdc56b85bf0cda151425283a51735070e53f83a8803f007c33186e50d1609e40e142018d6a24b200fc01f040601045fb82011ec1080e0208afd0aee15d42db82f91de508061008041003e2fdc57e85710a8a080c4b78993127208ac11190cb0435088e4c4896f12722334448884f1246088c48590d31fa223c2115c9930ae201045fb893915fa15d47a8890b044642cc491422385220c2c0e58dd306523bca101c01f00822fdc45342018082007c5fb8afd12be24b41008fb900822bf433885770aea15c42db820315dd0806338891706163ee42db85e903de080419583a311fd007e11585710082088c01083410a06007c75c829f0d3612cc66442238ae208ac111896d0cf317ec4b842b996aa1202111c2b90ae208ac00f82650a8a19e44ce85630c0624340f0899d10a6234434f87f715ae12a42528b6101e203bc47987d505b201240d382228cf317ec3098615129624240f0869f0fee2b5c7ae82d900923222259c14315090ae64d8822b803e08ac259893d1352212c020857112e6263433885770aea15142db820309d219e44a88ec108ae1a6c1958ba111ea3d44487804f05220ae40c885951aee0d5215cc2a30202048415c8a2490973ae4259c01f0456) (ReplayFast.packedGroup 6 0x236c19d8a2f0972055c09f81350782178c72084f10446038c08f83711da21ad41db42238542302a0f4c1c3000a307400f80630ce6008423981cd078a31dc5328f3301ce1a7c57487f713a62d6476841cd802207a20bac4731bae08dc18f8c3913b605d4593803a8043001423981c3003e2864010817586863aec00a803a8043007c0e18005183a018c33981cd02821b74239850914320e7c2878f330676140c35d830304b2175c46e8a6501ee039c0208a850d3e00844008a9d02ea3e9c833863120d22e020e6c799143628ba0bac1c3000a307400f80630ce611cc4c48db9131605042878f330c622ba44c24021803e00142398a19038630740318673073e1b740208af512c2050419d850f0a12140c79986bb060609642eb8c10800b0104002817504ce008462f800502ea007c0208267004226340e185bf1cde32fc0c28eaf0652199449e804112c60bc41f6833104e6249c2df897306162cb41118dc703990cc65528996839b0c2c55182ad055e29242df88d51132215c649886f121e06040e681c72056144438a83310df207fc572836084471df4111418194922a8c0c08480894706dc1024267803e00140ba8267076319ac863435b92b2245c6a288e4867b25c417dc60712d509ce1398f1084ff279c34f4267800a007c81a81750082070c13f866505f616e47528acf21a2173c0e0837707160e5434f82670ff2292455189b3090214443629063061211ec156807f03aa208217dc005003e40d413f8665136109fe0ba8005038609fc7c2800505ef007c179d035136109fe002827f065216fc34f87f713a62752178cead20be143a139d05f1cf5099e00880130117022c04d418385f632fc53d8343030605047c5827300fe18843404175803e00141338175109216e4369827386360bda133c01f000a05d437085b905e218a47d986c482eb007c0029035038626c473786650b7e0d0c64340098e321c54004826701de36b203ec2590485001603e804102ea00840029043135107ee7539086800b007c0e1807d02ea0104010867b03a225cc4cf89a5131a00143a0877d0f1e1f0c2ff890f03f6249c14f831d05e507ee4d2899f0bfa25442ff890f131a01044b1830d003e070c33d81d1084e235444c885704e61efc3bc8cdd1362128c47a8049067a0ca4168824b03f613b219ec6e1088e10f437b83e50c461f7c7e08fbd028635ba139c30d084e19ec00f8d4b13621e3419482d105a607ec0fc80ef19fa0a3c1898350800b19ec0208021133e25cc4c68005124e0a7c18e82730f961ca42ff890f05e726c40f08045058602ec16c903b11e909ce493831d053e19ec020899f131a17fc4d8890f03c2011416180bb05b223d486080ed20762a14255873f06521774819420183c20b6416140059492109c33d80410042267c4b98963131a235444c88570386007c2ff85fd1362128c487895111ea1e34024832904021f2c3c281c9000908065248d4b154619ec18680050f021c2c3c8824b040207ec0fc85dd1d7e33f2100caa304961904100828d0c3a09ca100ca491a9613b2002ca491a962a8c1688c9f03de07ec0fc800519fa0914189829d067a0ab20e8c673030632fa0bac0410386007c179817512be213c4668989134640c434f89230ff229245518d4b20860ec40e8899282eb0bcc0ba897120860d6a0bac2f300fa080400f81c302ea280435a83b10bea24d21d8cf6320621b94842869500c60d1436c4201803e01f417983b1040204a434f87f90fee29244e98ad709d2180c3009043129e243433c88490c661b4c0fd86628c67070c1d886010c061a7c3fb8ad7060e0c343fc8a4914da200c38489d3154623444a7890d0cf20ca40a782d103de07e42ee84ab01da23cc0248df705b218cc49246799362070c00f878d209d198e370832905a118ce1258cf08763410c4ce420180822584821820085e701f417989ce860f0ec4183457583f60ccc16842f380fa19e403e82f30bf625b2179c67b00fa0bcc14f831d136217ec30a89ff12121a7c0f08801008a0b0c54e80bb05b240ec47742f380fa007c34f87f713a615d4319812915ae1fe452488030e122a8c33d81c30bf6184c30a89b5129624246a5830d0cc6109c3c6832905a2092c726828d001e0bcc184848106ee1b142ec81df0c451e3637086f70a22188c2408fc106ee378237bc5a31575198e3398183013518ce33d8041136515d633d807d136113a601b8033095621f2132cf8f208901f603e801f17223d8413289a500fa4202133c7210df203bc133426580fa099400f81c317223dac2ba84e90cc616a4319466386e218ce35a905c8aeb16dc00880130fa513a60e1807d003e3dac1b382650aea13a42d4c5b714bd15d61b884e98c2a23ea1b8c5b70fbe0dc409a8ecb18e1099603e801f17223d841328eb6860f153c252426580fa2b4a09cc607132501f600f8b910386010409c83290686099442485b70da601f47298e8b0aea0b8c27483070ac625844c58971124a22dc4794307931a0c1c4b144e9809e13a451281a30a66057c2d181010b5115d65f48ae31d99158e309861511f913b631989e284cb04e41a1801f1722070c2ba801f172204e41a1856304ca1bdc00f8b9102720d0c2b1866304cb070c00f804119fe02640dc83bf09da1a541328ac68aeb19bc008823a8ac7007c5c883d889db)) (q (ReplayFast.packedGroup 6 0x24fc6e2824106160d8465887050f210fc61f983930de21b8c262846b1ace13b42b980bb1a6e32441f885531356263c494893f1b8a0c2c67183608aa71ac449d89350be624da1f8c3f11b123fc44a3834a81f71314522887301f6359c2968d550316314207dc873098a29141f98bc507fa03ec2a9854117720f4441285410d89154e1f9839301f636dc60a8bb5024a0e24371806f0aa60f4407c80b10022177435d8947068d154e09280e707e61b8c37884c508d61d7c06f84990d7639c40f6846918061c2c40885530c85177607386e30de202c46e18c8d08d103ee07386e30de2131423585450316314407d85830932022435d834b176211a43bf8a8c88d326ac4c78929127e37145ac8a9706c10fce262846907e515fe65d82d28acf1ab4357897c83db0a940f64503991a140a2a9c6b10305140e64c893e88d311a425544ed9ace14b469f44ab898a11ac6898a1c88d313142358417088f021c0c58abf1b6d105e62880fb0932006429f839c87fb1bbc5e243f388d6126c44380a7003228747ba84ba879720ec51c8b8f014e03e46b38583190a112410b8e5c876f137c2388f18874326641d0860d13590ec631b89ec87432ccc4b283cf02ae0e845818911090a031481c88f687430f3c772439f958212021cdcadb17b90dc60cb89828483136c1c4869b048224a449f86a31c8a1bbc4c78dc513560c2c1b087910eea0abc05d8d6719350d861858d45136e3f4447b435b854e27c2159c1c105650d166de89768677159c6f143318de2213217bca0d169a40ea179c6970d320dd2178c57f000a1612172c46f08e21fca093c0dd05ba137c669812685af16244ba8c8b17f10a06240896484e714ec3dc42678d52086613380e51b8a0b6c494896505be23dc49f830b116608644ba426785b60b7c4c182671c8a263a133c2510d45086649488f712ca039449f830b16461dc44e98b5901ce2a8410c4251925223dc4b2889d10b616240cd8513195a3c3c52687bf14921bbc2a687790e121f5c4d58cdd1fca09448644209927e24a4250830b06560822111c8f70336236444e885b213a26ac1338223127e2d6c6178ba10f061c2c2a785530fba1e447f28353138e054420b884a84cf3714111c31d146203920fec1fd0eba1d8437d80770a9e0eb42524209982623dc38587910f8906ee0dd8ac883f7001449841f38da21b4c0c741d18b72175c0f181db18e6107403741c38926429469b41898de621120c1c52d0a6e24c42a5893282eb2d542c74171861a25d20b7c17102dd05ae0028ec482af25948478998827f0c2468f41358a5a2a4a08bc0151da9045600a801100261fb2020c29103e634ec1aa402d8ce21b62002cab9000900862db8e6c803f3c1c7bd400d86d60f22002c041000a2bf4371800d0b6e4212006c021001a01040028afd003e1b8c5598b91005a11e423d807f18ce1af429883a108ca328c020800515fa007c0108b91005a11ec23c807f001a319c57c402d803e001437186dd00822bf4590866515662fdc0e186bd189a0d12010c00d0082001457e801f164219943718ab31722070c008820304750036020800515fa007c59086650dc62acc36e8a1b026a061435182e508f20f241eb8ae9008200145fb83a5003e1b8c36e8afd1642199450d81350d4606141728ab308f20f24674800d07b62e447688f591582008435a8b7312dd008647888ed0c6223ca006c955125a2d0400690e8800b00b400f8115076204540168021131a00140e1801f127a32fc020896308e60cac08b8ea521a2249c0b58cf711e9045e1798cbf206a26a473786650b7e06241988a2f078218244a84115805a001400f81170042007c00281c3197e04d460e80630ce626a44d2802d0c62265c2db8c0b022a055c63b41158b6e11cc1e2833b0ba239b409f8e96805b00840208963131a001423981c3003e060c08a802d016605d41398a2f01ce07441f983fd088636247ff8f4d183a30e40a180f50652090c47a8f6f124e0b4c5a688ca83a311cc133899f04e6021c4d4850f0286320c1404175800a11cc00f81c3004204540c18cbf03a2050428781578f762ba208ac6e503f500b60c18eb8804305d40108005003e045c0168114822f31f47548c1c822b05d40108005003e021c23981c3016609cc51784b701ce045426881251632055c75e4115800a007c239802102ea09cc25b8a2f038602cc13389f50446045408b80f501060ff4721820907b909ce2398447087e390c60e4267878e19bc6524223808213c416b4175803e00844fa89b1000a00841e38a2f01ce36d40abc32917a90086010801f0386001423981cd02ea055c1338eaf031228bc25c83cb07ae2edc1114267803e070c002802102ea11cc0e68041044616e45678ea521a2173c605816b07160e540d99063007611a429980f91655088e0ab82f7004107a6195835a82d703dc6ac4157803e070c002802102ea40d423981cd02d601042798e6f0cca16fc1948eaf03122eac51785110c4614c439183c10c520e6c788904b007608a404f869f0ff229240ab81e90446253c505899484471a7c40187091ff61fe45518f550e8e292412287350616337c175812d16ee12020f4c6df1275055e12389608043001400f81c308e60734010813588e606240c282e5145d00860e18005183a007c0318673004211cc0e6804103d2) (q (ReplayFast.packedGroup 6 0x1f9c2c4814500260054008803f00722e1c0d18005117e004c00a8011013a1f9c26d88070a26139c41880e30ea638420d1c0e30b120bc47188011002600540a2803d002a004c00886af0d5a1ac43d381150f623bc457e409d8026004400a8145003a068c0f5809d1c6107ae00a8013002200fc259409d8026005400881eb100e1ab404e86af057a2bfc3d341eb8026004400a8145003a00fc10187cd08ae038c708847f196a1e9c00280e51eca1ec2071c0e30022004c00a8145007e01e401e82030bde199411d40e381c6133c3f38013002a00440a2801d034717f404d41598f7e1de4090cacb1645038e07181590dc61a9a071c1590dc6004c00a8011007e1e6425e81590ad236e43af8473117e1bec40385130a8a038c6f882db1062381c69440e380260054008803f0f3212f40ac85691b72051400e875f08e622fc37d88070a26151434c803919020a440f58d2905c2038c09081910f2a068a071c0e302ce38ca0d1c19103461ef459c835502c2373c3d841eb8026004400a8145003a0a4401f8799097a05642b48db90ebe11cc45f86fb100e144c2a288431062066c2c987e10e1236141ab832911460c2454283b50d8105660098011002a38c43af847313dd051600a80130022051437d8722828b004c00a8011007e00e437487e70e0a0bc40f584db07ce0e4c34187a70a5a11b40088b1b093205640a2468383d61ba43f38db10d0507ae7088013002a004401f80390dd21f9c3828db9100e07ac2738831005638c400288bf0e6b144c3a941eb80260054008803f00721ba43f388af03d62bf452c87348e471ba43f38013002a004401f80390e0a1e6403c8a27099e2bf425e8a590b051ba63748e310e461bbc5a489ee8dd31c8c1e786e91b5e296435286bd09ae137c389853f18c20b823a9c54717311cd634188be8e471bbc009801500221c8c39a88bf0ea638c43ae89c11c211d761e784a10d6e1ec412a903909d61a8a3a9c9ef0e6b004c00a8011007e001457e80e519a23b12391c0150026004439187cd0c223202391c3cf00260054008803f03d62bf445f86ef0d661af408a8b0f176d1bee26286fa8e0b13846e546fb88d61d7a37bc53709311a0e3578e308d03135429b8d108cf309543d8403b88e600ea339c58905e200140088013002a00fc3398f1d01ca3d9a339c015002600443e680051c620cdc2a28cbf0ce6201c34f87f714863d9c36783a7000a38c42a2869f0d5a04543fc8a4919260cdc40087dd1052200c3848aa30026005400887970f16401c55e8d2904963332339c015002600443e68cbf0b120bc433984c30c1a1f9a339c2f108e6004400a8013007e1e6425d431b800a38c419b834b0d5a3d9c36781150c7e16e418d8c551b19198e42f833706a60d541268fe508ae16545e88596887b16fc3298bc687d32e1c21e83e8896b12d40c58c528c87254c48a847f0b12238c3a980e5128a144c320c54b1c0d18ce35989928c431abc4cc461d8d5e254a2f2c4c505ba049c06d8e0c8bc733cc55880f71c3d177621182c91e0e12542a145c992ea15de47b8ba1127d154e0b485c50bae108c1b28fbb00dd12ae017868288cf22f400288d8888f0c3c2bb4417982a189a1fec8eb16b624ca1e8c2db16a10ef634a847908f62c040ff8ca6853b17041b18e1680870a7402184cf00be0ef484e83d087e71abc47443cb879625921e8c3d113060fc6358893087a31abc85643cb8d5e255a14ec29d077b1bbc531429d9ff20a74865909d19160ef41e58969174224ca1e5c3bd1916326c497892d12620f1e2898b98877b323447b429d853a0b745a8429d9ff213ac021419f860a0bfc0c2819e84ef0cdc6e2417b911e259a02fc05f03b62f3a02fc5b702f6017c2338ca480bf017c0bdc5b714be05ec37786a3053a09dc26d84e1077909de6f583c904ee081475043bd8b6e297c377829d0d4620cc0bd8c3d09d509de13b8b08853b16dc70a8ca483d7329432e820282f716dc58085b708ee2fca086c0970219017e2db85cf0cbe297c1b1805e81f7108c03740f982c205ec0d140df898a11ac5e286e30de21aa44398a4501f20f2c07d80df0a7e14b435d81eb0d2e16fc2e085c3168a126c7a68f31143a0f1c2c18c411d8907ae262846b0d3607ac6738583031612ec1e2839d093602ac44341eb898a11ac6db8a1d078a02c41ce888681bf03ec4398bc50dc6131435486f101f20f2c0268a4507fa11ac42c8bb91afe13b40f583bd06c60f1c1ce806b00da037c1e880ab0b06021414e82210bca1a6a1dec46b097612dc0c5841683d7084c0f5839d168a316a0f5c06b00da037c00b81ea81f7131407c846b077a16dc1cc839101f62ee45e781df03aa01bc069875e81f7315c38940f9898a21cc5e286e301f60ef41cb8391095603e45dc844718a103e6092846b0e261aec0ef81d90ba22b3c3af869701f23b144a38c36877b21643e4871281f713145228873178a1bc437183fd08d603ec42c849b18f2221c29f8713017634dc00b801901563cc434d8c150b9240142a9898f11ee24a449f819b04830c2c6718b3881f721cc2628a4507e62f1437186f107fa0e241c980fb145228741de83f10b060d240c3824106c23b12120c3f314520ef43718a1d0de20fc42c1818706920e4c1c4824106c336241ad830084830fcc2a98a1d030e11ac4d5898f1252) (ReplayFast.packedGroup 6 0x1fc34a83b5872e174a1d4c3bb074f0e241f0437d897612d425b43738a6a37ca1a4c5b70533339c6294297814a25e212bc5e720b627aa10ac47b08f201fa098c4bf09720f0427840a58c0e25fa041c18d163d02062df801118662f4a03fc07f01060204008406b893e127423584ee807f194c01f868b05321a242df8627083201bc2f38f45182900fe05286530b7e18a431386c304e6179c77781ff06d600fc008806b026201b414b855b042a0a9c34d8e2506920f22098c5bf0ca618a431382730bce07fc3618eef002201ac0f789ad00de2f1c49f8a61138501ae1b5803f0b7e01ac0348131182a156c420853304ae14241538c40869325d431389ad00de39f420d841919162e9c1f242978ca616fc34684190c4d0296379865306e60a5c1a480a500210d2632985bf0bd20dcc14c81ff0ca616fc313868908320d2466843738ca61a2a1a4c5bf182a21045ff8c14863725d459789f31e9d0af632f865d002109ce2df8da284cb1ac435b8975000a259a11dd061126d08ce4bc860b1205087e2298010840f256c3038960816b02d410f420388da21645dc869b1afe07ae7978e810a19073652d839c837f06bc1024147838e000c10382ad02a2328208ac57b0af20042071c033006a0b52068c5b9015f1af42e780ad88461e4a054c62b0c521a3c1b9845d0809029e53e86290c5614ec2e28404803f1c4c2468da0802f0c7414f8a630de21b8c377801f002e006406885db01520734053847101aa08cc162837d00ba1a84036849b1c7a0e7409e8d151b91029e05481cd14c603442ed81bf003e1b8c37880e3053e0c7411d90c1015a029c4a3869b015e0d2c0438c411cd612e42678bc081c3038436740af828e080a054c0d10bb606fc00f801714c61bbc37186f101c60a7c18e848903d6012c05780a9128e2a2c08a86c50b721dcc00c80ad058a1a841a585cf010e372458740a9837e07ac53186f101c603442ed831d053e1224025801f0dde04dc05482c5157a1a842a1842108460fac1ee40af81c60c7414f8489009607ac0df801f002e298c37884770d361dcc08a8137015e02a41628045157a1a842e6854308420fac73a4115863a3ddc034826481a306fc00f8a630dc60a7c08a84770d3603442db826b93421abc4bd40d1822a0a7c00f84770d3606fc00b8a630dc61bc4071831d046608ec05d90c101a209947bb85bf157a23bc4d0895d130e25ec288819b0a962bb2132c06d0a862af211dc1bf003e005c53186f1053e0c741be806d00d2150c7f94233839a007c23b81bf14c61b8c378829f063a2f0c26280df06921e241a58305011202bc5eb4115837e298c3718115040734c44ba41eb803e298c14f831d08e203545e182c503c61a843898498822b298c37886e3037e322c00f80e3053e0c7408a898f130623dc0f583c712c907ae23880d5058a1a8424c8511173106fe00f8019002e298c37180e5022e168c5c18fe9037e32420e6c01f002e0a7c18e8a8501523cec1be4115822a1abc4bb41a3973223c200fc01f1579051e6458345022a25944c183c711ed045601583f281c31abc322897e803f298c37786e30de2038c14f831d022e343400f87130a823c2c29f823704b208cc02582c3059217740d186a1091a051c2ec869b010e0dbc23283e31f863ea42b38cc2803f007c0d882590346038408a85bb099a173a070c1a301c201bc1be84231c9d06d600281178a5a039208ac06902ce0df2071c31d0d7e0a7c18e82dd058a0334161885517ee035c04581b10346096403786f10dc6045408b8c8b028e021412183f90b8a189c31f8bbb10222ccc14f831d05ba0b1442a8bf7157a144408a80bb01c5051e14f8147128e0d2c54541a38106020403f8038822f0a7c16e82c5019a035c42a8bf709a6045c041807f0b063efa08bc29f08ea1a6c39885c501ee051c7bb41158dde1b8c14f831d05ba0b0c42a8bf7058a035c066808b036204543f98e250d3616ec08b878881170a7c18e808a822f36a43f98e25161a38ba08ac6f10dc6263c16e831d10aa2fdc4c189650dde26ac14f8975022a1b8c378829f063a0b7416280cd01ae21545fb82c3157a34342a1842303621e2472787f2822b12247e8899912a6115c65a40e38d5e120c4ab409b8a222af2045cd95112501e626283c1171e00f66428b8680771b9c53e82730d7d00562dc8d5080271b9c4264011802a0044009803d0f6200ec71880050d6e22fa01ec039197e00ec7188005117e004c00a8011007e01e435981150752022c3728655000a1b6c5888b6705de18aa01dc03b1b7200f404d80e3022e005400980110d6219e2071c0390bf632fa01ec0e30d92004c00a80110079038e0098015002200fc03c826b0d5a045201dc039197e1a7c3fb89d303461b2c16886ad022a004400980150d5e1e9c0718ad7148600fc03c83a7022e09ac04d831b0bbe19cc252803b1c21068e0718039177a32fa071c015002600442a285510a9638443d38473039902762db85ec8073027471880391b72004c00880150d5e1ac43d381b50f61027601c8db9000a1bac45f80e309ae13942708831013a004c00a8011100e1f9c3598115028a1f341c18dd0828b0cc4868409d807236e407184e10fce004c00a80110dd6051400e803f00f234a45b68c810c0a027404d40e3807229bc6dc409d8752080c1324039813a)))) (q (q (ReplayFast.packedGroup 6 0x484026821f0a123bb41e280211dc9087e2b7857309620a5410f42ed824213aa111c975002e16241114113925211fc33d858905da254c09090cb099e0f04025811307d2179a176c929167a0f3c23f88f717ce1f6459982ed02ae1202176c9290b6e185c52f8910844717241118c8a85af144c4c14219979a106c6388d7e824308644b284db0d520484494821912ca136c35186ef1356037c4ba8a87131e0b7c47b80ed08d20b5c63c8d6707260e2405d8d3705ee0ca41b042d7931e066c4ba80ed113a216c4c18c8b17c62e643e187cb15b6145c55187850e121f646d681c905da400a10cc12112522a1c4c7847f05ae0b7c10c88f7099e03144ba82f701da09dc6cf8bf719150b5e23f8121150e263c16b80e5186a175216bcba9150e322c16b412185b61a94378898f05b62ea44ba8121191630d4111412185b6048216bc47f0d4a30d4378898f02423c3c289898301ca1752090cc351752005c2e4410b854e17aa023cbf7002e011c371810b02422fdc1a2412182422fdc02386e30dde005c28882d707020d742788bf7002e011c16b86e30d5e0e06128898286bb152c4bf88e9018a152c0cd8881107e155c19b8ce5062a0c4c24187bf14921c243eb8fe521910b5e43980bc84d726744a58e09132104865fb80470dc60f2a05ecbf7008e1b8c00b8511191602f4787826b02422562135cc8b0af502f65fb80470dc6005c05e810b9236041e3578928817b0b7c02386e3017a042c61a8f0917ee011c3718c8b0dde14441a28185020e16dc35981b98c6225e20c2c97f03031abc4d54107820e2e743ec8b330c6212043568a0e821702f45fb80470dc61bbc28883451fa2186c0dc81078c3a2512070c30505fe06141a540bd97ee011c37183cb17ee144402386ef0dc60d1416f8c8b017a20fc45e897f12ce260c4be8835066e041c5248aa309020ddc0708811102620543858adb0fba1c2425287ff173a20b42c7824b08563cac71b83b281c30b7c19b8107149203844bd8c350b7e173c4a28a0b12f1041e4bf87d7173a30d44a240bd97ee144402386ef0dc60d1464580bd0f861f5c69284a90b26039c0c88c3b0d5e349a05ec0470dc634941748bf70a22011c37786e3068a292424083771a96280c536875519161abc46c89ab134e02f4189810709ea042c095874d0dfe324c5db8998821705c44d78a94820f10341ae87150f5e0fbc228842f17ea2dea05ec8d9113a29242418aa3030233ec156404797ee005c288810702b209ac02380bd219a197a05ec04717ee144400b810702b209ac05e8511002e042c48c8e0711cd042e5fb801705ae237c48d802b12522964275810b06371acc49142d797ee14445c588e90d5e0c6c35184eb0702042e32a86bf0d12117c6c440bda0720562023cbf70a22005c083815904d6082c174891712ae40e44aa8959116a21e44728b4116c2066c3e187cb15b61a8c3aa87290f0a1f64275903b021603040e48dad0b220f3c05e80470e1a1d24390812b085213d2135c9c10796270470185cc82b343340ac41b984d606e4356817712f906e616b89aa82ef1abc4d34159837205dc0838bf7002e14442e98a690bbe11740ac89dc8bbf23ac47988e3173a1f64599841914161da447645d3837205dc0838bf7002e144432f85df11be23a4357831b17ee005c46f88651142208c47488e70a22174c339832906860d0400884270d6623c406888ed0cf229242418acb030119e63be87c310ee327a339c8f3002e14442e986dd0db61124178905901a23d222efcb991c0e24622e9c92111de2e2c4b641b982ee041c5fb80170a221a9435182df0ba613ac2ef867303721b6c36e8d9b0cde0bc40c38679054a2fbc74746798ece3af42e083bb0d32325480f41b986860d04008866f1a162acc222843b0372329410b8b0b07c919ce33289d9074616fc6ff818d0131197e48e8969171623aa2efcbf70b99174e5fb86a505be05dc08380170a220a1c2e6cf0f0af71abc278c91b12ee381c4744287956a0a1c266c34306820042143cab5099905de0838bf712ae0a1c0bb86a50d460b7c27586af12ca2ad476d84cd8dba366c2bd801082ef2fdc083828712c214444ae8177099a25044ab895912aa2df44d78b28899b2fdc4ab86af12ca230c76d86dd0db611e6336811482ef2fdc0bb428792b21444143417782ee257a143c6ab14d2048609088e482ef1acc4ab412197322552083cbf70a8a041c4ac89570a96151c4b289550dba3b6c53489c1156a25044b085fd12b9041e2a28bf7002e144409086d90dba0a1c1948343002219bc4fa866b08f20d146478107219a23a42a388e6820f040c06289dd0f6e1efc524819b13a61ca438487d7091a041c071874502ed11e65348e0308f21efc52487290e121f5c23d848d08320d14259c8cb03361d14019817782ee0d543e285971fca0934808448d92fe122635989a288f7249446f891d17ce245223cc45308bb248449285fd1229114e4ee841991d20e0635988f082432fdc00b8c8b0702260c4c789291c0623dc65687bf0ef2048447b43f3931e2f9c4d5438197ee005c28886af1916246c4bb85570aaa0cdc1c0897f2072383c4744381866e29a44a28881117a20fc22b86a505be23a4062819b19ca2f9455483150fc20e0469643e389ae0dcc24c8d0f07bb034c03f43c9847e403a1e3c47108de) (q (ReplayFast.packedGroup 6 0xe646c640ff92461ab449440bd815e00147628bf708da045c00b9027015e00147628bf708da3e5405e86f1022e087426280ff00fe170434d81eb06c63b7c2718d3d053107ae03f85c108da001471d825706d607aa07fc46d000a050c15385a3107231ac2c28bab1d7902f65a48bf6815f190c10e80bd091a02bc14d86430dc602f401680ff1b3611a40948545050e087400b86b3124625bc2b688f120de1a8c0d181b912be136c65c456d8c861b8c10e848d0d6633a4866856c81ff0a6c32186e3017a00b4143821d091a005c194834306821b5c0088469088a04a465286a70d66248c4b7899301fe33a44a68cb9196a257c78a890b0522072c5658dd281ff25bc47880ff20e11a9e32180bd043a1234057c0af12f900b636e8ab3005a09461a1801083732f7c2ca41a38dc62a3a057c1b90dc616dc05740bd817a266c10e829b091a17fc4858331017a190c14d86e30d4e257c4be8017034625bc70182508d4f0a6c32184198dc61b0205ec0bd0d66190c10e848d12f61b8c20c40bd8536190c359821d0dc625ec24680bd0d4d068e359829b0c861b8c09485130a8e43340d146c19a3a1af220cca35083102f60dc810b109a02f435e46a78d6619b62ff89028c87159c3534641843a12322b6c94d0c2e242a282c9110c2e254a259c23f05ed11ee357897e88eb0cdc6e944539f9624a21c0c5fd12990d6e359895e85af15e45ba42b78cd619b4008421385ae25920acc10b1c8e2b3c0ac8213098a11ac3548773056e06cc282835b1ace117a109c5b90b9e2b3c8688ee9002e353a0acc5b90b9e2b3c1c8838f06ca434400b856c8217037c7238873021616ec109815914be2b3c2e7838f06ca15b2109c4750036006426783b9096e12ec0c5880a82b3042c2dd80df043a21cc7238a5f02b221cc06f81e915fa042c2dd8a5f04260e0423d8f3711d2144c229447b9236144c50b43818426391c439810b0b76297c4758f371239084e7238873021616ec52f87bf0ef2084c4758cab174a2472109c87301be391c10e81e915fa042c2dd8a5f04260e044bf84198bfa25121c0c1e910e6037c57e8419043a07a408585bb10e6297c52487d71c8e144c23d87bf0e121ca406f8afd0c8212345f38e070c8632f4259421391de25ec4ce895d130e252c109851307011a9e6ea898287032b145f3410b83d2042c06f8afd0702434414d438183d2037c2788afd191905660ac895e8217037c0f488731c8e011c08585b90d7a0e0472381288703037c57e80170dc60e042b389828703037c57e86af0701198e35689828c83144c320838181be1b8c1c044f194d21b8c0904251843a41bc4c488f112fa248c2898cad1c0e29242a587d7134e165c3718a691971042e0858c0500fd084e477897b130e32b449041e98b6e07a408582131cce01fa109c1e9050e037c72385b710e6087423a83c511360df42f6880904a2084a143c6e3050d09462db84f1071e173a109c6a70cea021c40741e98b6e21cc72380df094208740f485ed194a202463381ef052a0df486885a90d4e12dc25f880d00fe174473580b1042637a460586a504ee09445248aa315861b2c36041e98782037c72390d11eb6037c7238873078216dc2e881c103c207a486886630dde2e9437489128ddf237c59b88e08cc70f043bb8a9d0e8a2a8c3c787dd14a208740f486ef127622b4438892b11c21b0c0cd80050cc624fa377c1e90dd31ba4002829a8dd309dc35890b883d3245c496830b1b7e07a2365c6b10d8724c449688e1195a244a360cafb217224fa128c77d1c3a260c128898e8d4f39547d6468f8b7e37fc4ec818d0ef60bc2346c6b71259168635b88e088c7099449740a984b6097c054442196922bf205cc0b900fd0f6e36d818d0db10a6e6d989390d6e25f210ec6ef0d7a1afc0b486a3053601bc6c4825f0d26168423184db07b6177c002821d19a205aa14dc6ef02d201b429d853f08420a6c0238b6d064d02b605686bc8d070a146a1437d899e0f046ae844906f911de0cd84768b930a842e442cb85b20b2a33cc005202919ce7908bc708861c1a32fc919191e154400289288cb31bc486a4015802a392a25ec0d71a4500f601e8b87096e12f40438cb68c3b17f449542bb85760e3c2eb45eba19e3bbc38345df8d7a32bc35f45dd8b7a07922eac2a1054601fa2e9c53d14f915ae2ee86c483a3001437385428017298c35e86bf001605a40e843d587aa3a12234c56b08d1173622482f082b3250435689650dc623944ac896102b22b045f341598fc21c240f4892d02b21af207fc0ff17c5172614f82a318e60d9403f457b8ada16e45fb8d89080a1b14221804719b115b62dc862d219e218c6c480470d8913c62df90d1159e005c6c485cf0d8a3ba40238d4e802b1af45108423002911de6f28be688d315b400842e5854e01fa069c93f01a60aac5af40d385ca16e42e785d107320e440ef81d500de01fc069854109310b962dc82e5180a11b4155845f8b72173c2e890cf10c6117638384430c5110be4cc840d08da0b94214c23f0b72173c17b87070b5910362dc844b0ee6173c153839100fd0fa67508ad10bd90f2e32b865900210d7614a8882868b0a7c18242f78d2a18a4221862c852b11dc23a807e84471b6436d8c21031a004210fc4df05ba036c09140218a26260c4948511044611cc33d82db148a) (ReplayFast.packedGroup 6 0x369427e82db00ba1614470893309c6104433d81fb125e01e477d41fb80561d4c0fd44fd8ada24cc47085a711f62914262892f09fa138c00287531261169e433892b16a2185c49d456d89ae293a2a9cc6900fd138e05385851696138c49f43e982b20fa227ec93f12663c7c27e44e39266138c496856d1256169c47081eb0aa623ea0f5c93311c219ec208820b009601e40f545a78822138c4968f1f11f6182c51589348b470c245188c8c8adb138c496856d1e3e3bd22b6c4e3125a24cc4708ef50aa7037c0f544e38a2211fc29c851312620874057893b09c6434436f44f78aae40ba271c589043a001449f893b09c613dc8658fd112263b7447d829116de11d227bc005127e104405785bf09ee0b0623982c089c71044057821d000a24fc49d86c5159e3a9418484e303d23f4412b44e392260704002893f11f60a4423a4097890a025c08444118aa624b457e89310ada1044289893309c229bc27644118ada154c57e89310822029c49984e30fb22b6c2d184cf0b4b24bc2a38ee28b47154c57e8c8d0a5f2ff449f44e38aa62bf449880a71266323449f856d09c62ff2208c4110a5d161610e893a8adb087449d861d126d11961cb84651372176403685dc8aa7154c297c8fb126e087429745538aa6037c49745538aa60b7c470821d127614e4015819b127e001449885470372115c49586e31469154e539892f0a721a94371893f0822187a29dc5bb00fd14e605389328a5f17fc49d44fd81be13de0f588e089db1abc49f44e389ce133c470892f03362b9a208c2df174624fc6468afd0822137c08082df015e28c42968c791ace3e0c08b832704be2b3c11380491afd10465b48afc814f029c0b5c16b0535029e208893f0dce02a449d80a7127a1af47fb853b126e392c63240a7882224fc373800509c614f429d84ed126a16e435f80a704b60984335862d0aa61012271c4f70823323429384110d8a138c48984fd1d4a24d227ecc8d0a4e3924276893c89c70aac52d84e28823364464640a78d7e00142e9825b0822029a054c0050caa1af429e853b01521afa27bca7d127d13b630385f50c1a24ec49b892b0de62b7a271cc8d0a4e1ac4724893d1fe6244c3648ec509c624d437986071275138e2938acf0d8a08ae0e0822a83871ac449d86c91d8a3234236852d09c624cc36286bd038613b4567839920c6045c2ce86f689db181c49a41c38a5a11b471d8c790b3613642d381c30a11138e2c48c8d0a5a1b2434e8a92861b2b5c18641fb83f624fa264c5d5059112ae0ef853c88f71dac0ed80d48327155c0c94471817e0ac2217c4690db90dce2e085c31e990ace37b853701b20acc1b981d9019d043608684828433128410c41c38a5a070a1f1c00509550ef606a83e2853b006c14e420f81aa083a1dbc00504cd0cfe23684ec867711cc1de4181827a1d9a080c46d020105260a48180831314dc0c4404387a2010a11cc00504710b965ed8184858f199427b42b388de343a0a4c4fd04290356237814880ff035403f4137826e01fa09ec13d00fd033e067807e819b033403f4143828601fa055c0ab00fd02de05b807e816302c403f414988e201fa04fc09f00fd006600c814881fb006407e42a38a2628da10fc1850ee5034e21780d2802b005447942199eba12a45948af6841f14e41f14099907a0262069c0d31251061615282e482fb1b142ec83090565026600886670131049e264833a8117059c389852d01aa096404540e5894216242a381271d3d007619f826f0d9d005600e8185129e05f427284d301ca2bf44bf899d0d5e26ac37190cd12c2262c4b8897f0a26151c4fb8995015e00a400a417d81ca007457e856c803b137c0be897f08da0404002801d030a03946b380af0a5a033c445821883eb106c638417d89be138a080c0d90a5e126200ec17d01ca04043be8aa300390406486899d03ea2dac168841919750076080892502fa243426f801d093602ec15881c1039617644ca401d89be31e40808925076e11bc320801d030234d424f418188de14fc3898e71046a0bdc202417d89be37c426f8c790301049e002897e8203061408084df1489040606d82dd09be013c0938bcb043e05f423d85850202083c15183991bba430c163458588d6168c421447b843e0b7426f8bcb02fa0edc730810084230214070418599d21b8c84c8ce90dc626ac072847b09ce2bf463c8a31072636220c0c97f0dc60602072c0e50b0a11fc1088185132916165b48924850f43440574211850e26ac10886af12fe02bc236840c84230a1c84c4185850e258478f890d135632ec0c28309146211ea0c2c1cb055a374c3b889d304220b42072c28713563d040728184850f1b8c14380af1fee1a3a143c585000a0a1c62e40f581ea37b22d1c2dd09a627a42f285a5179516166af85850b7e02ba2c2c2df0b0a134c2d146a782b202ba2d1c9ab1e821a6c78d83c51711161626984730adb25fc271cbfd03010be60c682f8891b036c7054381857a17ba1bec337125104be23984d301ee04ba160c37d15610a9e5af8ec71dc1095e470893303d700ac497411782ca09841608326817b07ac24b40af815e0014762821d17ee045c26f84db017a095c3568e9884af268c1c0899a822f02bc0028ec5022e005c5fb846d043a125c6b38e731a6e07ac85f8f9f1346264c305890a83d7))) (q (ReplayFast.packedGroup 6 0x4462db81110b9d15ee0c2830483b31764088c3770a220014293852d12ca07642db811113fa26b2243c7b9059202ec529848683b3188c0ec80050ba21f7c77f826104b20a4448889ad1dc215ec18281850c060d8c5c489a08af7050c1c8800517ee26b42e8813b071e01bc0ef8911071618644a9445188a215242c7439f8d320bf414a413588f606d440d400b801624fc09a8c9a8547153415141358cf2002c49f86f512520e7c4b2813519350e7e49f830b135a1a7c3fc8aa3055e02fc1cf899901a23b0a1cfc93f135a1a7c3fc8aa319be2cdc46c889d004a0e7a005c9ad1356002c3038998801715ec4d386f5135a1af435f800b06123624494842319ae070452e457b8dea212430d86428a771a5c4de4505819e126a1d3c01b0b8e14ba0d9c26102ca01ba055c46d0d3606cc0558d6686fb08540a1850d0cee0df211cc3a7047202bc232c5b9159e218c22ec5cf08ba18b211cc239074f0e9c14841738b722b3c86785cf0e0e0e541c5808902e614ba148c5d3015e16e42e88291002e3f9c2d14291922208744d5853b0ba602bc14885b90ba207042e7838b072a14146c389290af611922e9c21d0ba517760c2869a8ba726ac4cc860b1221169e1dd81848b47326c02e457792ea322c00b85768b3f10444d0458588de126424b80d9071915b6304899886e3268457e83708ad70ddc66b446580ba09dc232453b922208744a98617135514e64c78acd13551416282821d1355034e06989988a0b2a1c282452f8c5218b4221840489fb051464d80a70de21b02272c05d028a326a20bc63f015e105c2f34119872e29cc08c847c89c7022404282f11b2d13864ba8c8b0371123603f82c4874f005c1d344758b82170c03f44658616374a22fc3f312a5104632986288757172c34e8c7b0bea00fc4d0437d86fa251c284850d088200421bec14114250d261cb84db07d60f9c21c846485c3061444142658b7626ea111c223036b1c4c19181b4844709941118a83053716f429d426588f6094624e822387323fca0dac71303c606d41648697137617520dac71303c612540da4203853e2af4389852d03c615ac16481b58bae388429d419f99e6134407b8349096d056636c86db06820452083c10712420564493860311f1041e101819f02b2249c46f822312322d6c4898107036a2474016c6e7005908ee2348250836b246447c865f173214445b281b48447056449388f9036a067c083865b0dca2ad473f822302d5080e0ac8a61124d067e0ac89271236067c53088df000a08b4494419f9232056449388f912360014494819f0c7e080c2df861915622452101c91b000a03fa0dac6151249056617088f9040624640da815884732d7c5fb805c836b237c0da8915168e185c492420391be06d448a8203122e08e40028145168e246c48e89250a8e066c22b81b88473237c494802b0ada2472101c47f040624a4357891b17ee0e9a101c005028a080c48d41b58d521a9426784e11232247401581b482b3056449442038e6a24720dac6e31251067e364837d0c06248446f86af0d6203fc48d89130b7e1a7c3fb8a4313a60b4c3678a0d01ce151448c8473097e375c1e28bc7046e0c7c0c2819e82b302bc11d85bf0d5e1ac448d805d058208e40da8159040508ee47c8921043a17fc4924145828a29ba10cc63112f905160a28ff7015d0516198805d0996099410c84d709c2051405742198662017427084e5043225244c883ab11d9086627284e1066208ec002841105361bf42a2821884770cc426b84e109ca1bac22f894b12ba0e0c23a877d047511d64ae839f94920e7a22fc4e111ad10463e587850662017427280050d6e2d6c474402d805a3bac23443a78d620172128c2510db90d9e16c848c85bb0ee41d342b58dda3084153c4690db10a66149835484af09e4008407b857a01ec2f7410d818a0432112c1fb097503d60fd84bb096e03dc07a829883f71a544df829483eb163c2c98413168504be0b6812a8203120c2408a031bf101e61d2817e80bb01e447084e300ba24bc0fd853880bb040403c821d0822391c02e84cf078200f40258217145a16fc0b5405d80ba01e44708e471266040410e893b09c624ac5f387d9166604bc00286e30d862db477a412f843a24ec47084e312562f9c3f087090fb22ccc02e892d127e09dc3568d85127223ec0ac82db126a33b4489410180f2238410e893b09c61aa435286f10dc624cc49f82770336095c267892b009a2f9c3ec87e10e161c246c2835511f60a2c713822480f3087449d805d125a138c03c8913167a20cc16e90cb125e1aa449584e51266115c371893f056a3b243ec90d11666282c49a407980f2104426986a30dc624fc43982ab054e16fc3578931025e317c1b386690b3d01e60f58933043a24ec02e892d09c624bc0fa84e71256040422b8935196a0e0c4988481000a292403c893e83eb10440f5892f12660aac35486a305be1b8c49f80af0b7e07d45678d830c7e19a456e81bf18b107d610e893b11f6182c49a41eb89ca3912080c05d050d01e63eb82b480bb01e402e88e109c6037c4978da503f624ca03cc8fb00ba087449d86171256136c51a8e450dc607ac49f405d89be14bc26f84111e3e017476385bf00f22b3c22f90cf0b9e14b408081f480f33c7c47d821d12760a4402e89131dba168c23a405d96d2) (q (ReplayFast.packedGroup 6 0x2344230819f067623643768688833f014c02a807100e601d40288063182e181c46885f51192196c329820e80c701d4039807100aa0144029806311a2067c2fd8786833f018c468819f0c2622c20cfc0ab114a16dc52f88a9011e024451588b5033e228434f80c5153d067e05588a5010e07fc0f7819f11720a1c34f88c10fee274c19d89c311b2004c456419f852a0f040cf406380c6021c0f7809301220cec46c82730652192c1aa42738dda1a0c217406391820cec46c82910652018c699427184e21b3a043c087116201d4039807100aa014402982730c1a305a139c087116201d4039807100aa014402986010c26232446885b704e6233c107424189b20aca0dfc1b5093a0e641c887b90991021e03a807300e201540288053056a232404388c1037e305c14388b9145a39741e086950b7e170c2e0860711a20af432d808311b2060417241bf810e230415a88c90b6e28b414388b8810f0ad446481bf11a209041538087010a181c46282f50b6e19d4056c6e7015a2ba217ac1bf11a2090415a88c90cca0cec46c42a7837e234412082b5119201d4039807100aa014402982a70022342c333820e854f01d4039807100aa014402986710cd2083e10788d884830ad4464807500e601c402a805100a6397c2f48c170b7e09020dfc05300ea0154039805100e202ac45282b5119209cc61181bf08c21bb432d8691054d0ad634f82b50676236417a80930122200440187dd0e120d541948f5300c71514031433b866e0a4215ac2f50de60ad446c85f5118a1ab406888cc856b0bd4379807500e601c402a805100a608ec45680a90d6a308a11dc6ed056a3084330823a86730a6c24e42f58bf62342172c6b111590a463fd8ffa826f04dc03742879a660a162a3855108cd09b654481d301a902ae13688d500e201cc029807500a2015405586030f0d0a06073875884db01c4039805300ea014402a80ab0f0e08742ff88d0821b023c04888b50a260432133c33109c909063188c22841f1ab461141e586c60b8209ac391026906be1c48496815702ac13688d500a60154038807300ea014412040ab81560a040d78619116106fe35688d8835f06bc13385b7041632942f68285037d06be10583c1035e234451581e50c2a23520f2c8b51172024404a82390d92051423388c10a26151c2c887d9166629520d7c1af043a23520d7ca2b01560eec1df85b704ce2ecc20383c111720e9410588b50b9e0ddc1ea8287035e01bc12e82610d262d9c37988d9041e27e20d7c3c111720efc1d2806903ca0bd40d788cf11b227e44fe85450ab2144482988bc850f31fc6808b67117a23642ac89f8850302bc46a426784ce2354136c0ab015d099e029807500aa01cc0288071179e09063078c16842716dc1bc420f8aa22302104c709066e3fea055c209118a16fc2e78377041602ac46a820f02e62af428881b513fa22d20b9cacf04263bfc2e790cf02e6106c77487131fe5084e19c8fe6841f082c10488c5015603442df85cf159e22a4232886309e6001462f86290c5a119c3298669083609b437a8011115a149c2b282e51df23a1a055c0d1159e16fc371821308ca218c10789db015608e2109c5bf0b9e2b3c00b8ea50bd5083e56785bf10c618a433481bf0b7e173c2f683d707d10826104860b11a1082610e860f11a9055e37886be82430e2424d41118756181c4d540d38b7e3092010c06f0a6a2a6200ac2910242008400a86f101a202ba010c02112ca0054148815701a60b6c16f892911ee37341858331127d034e00a80818de21a92021c5cf0ba20e640ea81df041e01ba010c02109fa0052010c02113320a4400a852300862b3c057404383aa077c1de4021802a424429184d70b9602bc6bf8f830b5a0f8a00ac291131e005410e89ab015e008478f8a4501a623dc06f85cb033604844a9845709c231e46bf833e804300541338290802b08744c7801509be23dc0cd84db12a613144d5845700421a845a484e08043010c14880af0746005426d8953131e26ac22b84df11ee02040cd804d08fe2bec2628df703de03b427082d504121e0c4e88dd90fba0082040c2910086005426d84df009a131416d8af3015e03541d185bf0d3615dc2ea81110101010e00a821d1342136c87640218a8a14e200ac2910242263c02180150fb22ccc12084eb12ca0a44085821d02ae26ac140821300422bf2120c043002a1f6456d8b33052224a44a98965131e134c4ba833b06e2084c24085a902ad010e02184d304821f644ba895312ca263c10e89ab08ae2dec4c18bf7050e15b2120c97512a625944c78b3315b60e841b8828717ee084c52a404392a60a4427582410fb2042c1d040159252254c4c780430206134c4ba833b1306084c5be821d00290cee148811115fa02bc19d85bf107a1a6c2ea8081880634f404040439252254c4b2898f052223dc1f98afd008626ac010845e87e7263c109821d07e5090647b8965018a263c0cd8241127e08745fb821308bd10467b984be876f226442b89c885f3339c17c43878b7e1042176c0051101044e1c3879d076504462968111000a0a4457e83b717ee24fc10e851104ee149c47b896513560a444c78cf702260bb2088c00505220edc088821d135626642738ed283b30e24455849a8223001408889a10a5a188c0ec8afd03be26b42e9c6031221) (ReplayFast.packedGroup 6 0x2762d4897a80971b2404e84170216012c11c4417813a042c481869d00a6185c4a2409d887225ec2db809d0c7e02bc62a8416813b10e44bd86c903961bc4645896712ee0cdc5dd8add10220e943858a67013910e634e80530cda1a7402986450bb61b240e586f11916259c4bb802b177623a44088fd115b60d920e5c69d1302072c0a2884d0b45072e4c080af0052246c3b4843912f21af4360851112ae011c48181cb149a23a43088ce9128910e64c080af12ee00a448d805300ba0c2c19586bd0d7e10e42888a5b0b7e177c4bd85ff12063c5451a88e908ee251221cc6bd0d7e05a452d83270bbe096c154852e87d712cc14a42f385e60612178c089010a0bc21f3c167064a0b121e6cab1171e28e432e84b486930e5c1f383eb08720f344dc411981c618f2025c0df043a2a1c1a48119009510be0cf8d7087f3036c38986bb07f1007e00f80d4884315e45da43fd88d635a21fcc2d91cc50fce29b8abc87d301fc24c42638d8a098c38940e581ca25c21f1cf232015046608c834887b70a1c70043d781b60b6426e80491792336c09142898b820a221eac53f07263fd2136c69904d90f4e29b86c487a31164305887a877f01dc3b78292877b1ccc05543bb95ae05fa1dbc1170bad0ec60c58b188757137424f43a39236224c49843a18b7616f40664181878e2072059c0b3043e06021bdc98d12e63a442a3800513010dc61fc862686cb25ec19fcb2912890cee1fe8968862f0c547b842ff8d5e0052104c209012d0bd610e899485db18244bc42e58372025a0facc4501c1014602883b6806300c402881f482030144018810085bf014422342db80a20ec20a3c051028d0b06018805113ad07f6018805103f90026018805100110106028803100810af60288ccc856b00c40288818856701442d842a7806201444f2429180a20c5a012c03100a20092143c05100623702142c0510fa90a060288cce84f300c40288cf084e700c46b042578062014464b420980621be20f5c03100a2271a0f4c03100a21c920dcc05100621c82090c03100a21c02084c03100a21c6a03bc03100a201da07ac0510dfd038e028871c80b7014402d40ab80a21c6204cc05113c1025e0288714812b01444e540939c7e331c48340918b7e0262047c4d10bc60f0440b84bb0b8640b202fc0290acd010e480861512e100de2ea869909ba036c09040318062082201ac3c103f62732019c3c109a203d2018c09110fa00d40198031110a0b543c18727006600dc25680570aa20252018c031150e21d2018c09300be00c44328f1f01c500c6018889d012221f404b8551110a017c049808f111a182430b888910d216dc0214097806e024443e8035189500c6049805f012221f40188033006e00140a28881110a02ac25387cb0e52185c4348f1f0371017e02f88890c12024a02fc09300be219404b81eb1109025e047888d012221f443c8031006e115c04b8a2307a5025e01987ab0f5a2b5c3ed8d0316f60256176889c80bf024443e8879011e223404b8889012a21b402f85a9112a038e30b8868812b00c401980c50212025439f409790f200c40198383012e0314436861110d20f443048894812b2b5c6c74091812a22240488a6910ea038c0f48865012200d4018803316da21b45e287cf10f107a60488a6910ea025444484d31be2038e308886881230254444808f111a087444a8091110202bc2df82c10c1221d204ac08f111a08740f4889510d20254534861710e9025604a808f111a16dc16086a6811f023c43e820901c62f1443c8035006200cc53486a310ea134c302886510d22db43e7886c841f0a6c2eb410d8986358a071c10d0fee274c071410d821a3462104c89914c2038a086c10d111208742f98894821b0434371889c821b083c08686c910d2023c43e8035006e17fc44a8b5f00ba082454d8891176e2b3c43185b90c5218b432b83650e0e11cc10f420984121f92107c6e3002e22743588870821b023c085887c811f023c4408033006e043405584af0f9608263c280e283733314432410d913217ec44a810d113a128401a80370dca13a43e387e30bc218fc36c86890db61a2c1ed843b04ad067e52381df0e25043604786af110102ae2ac8547002a051444240959102024637186af1139023e0478899006600dc5c2408f8bb6023c3788420811f001444e808f0f8e1f8c0488093843a2252048c035006e19142f0408f800a22744428551006600dc25640878d2a02062de85bb0a0901d6584827914ed01ce32f891c80e30d0c18082ff00aa2c9c09e85c50266189c62086bf0dc6195411b8e6f0d8a01bc2e2842300c7173c4d84055847e08dc09e813307f201ba029c97f043a2602028c06311aa023c04088c1010e024404a805111720a142ca82090fc1014605588a500c6235410e88d100ea01cc038805500a2014c0858ba9182e1824458408f810e02ac452806311aa024c047809105b60b7c45488a1066e0d543c887430e1608b445c80df06f622d2043c0ab114a018c46a8091012a2364233814511821b8c8668b6d114222a40868bc511720a140dc4063833e230404380ab114a014c02a807100e601d40288063182e17d446481ff0c1a22c40478091050e22e414a83c10d3e34cc4008545153a12dc25f84d10501067e029805500e201cc03a805100c6305c30688b10c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe43fb88031492290c3848def0d5a053c4be85b9033a0ad41a883090d8a144429e89fd06ee3c9a0cec2cd0a0618fc55e8bc70a7901060158981014a083c0c489670d3e1fe452488030e12053c3fb89d31486003c498858903922834168819d081636240fe86bf0dce260c6f786ad008225f4150890283fb18dc4bc419d814a00ac4c0818912ce1a7c3fc8aa310061c24107824b0fee274c50681c91492053c5218589107e02643a7819d06aa0ad46f781fc841f083c37383371305084e01589810bf6184c4bd82131289083e35f86bd0a7a0c7c1918284841b003c48d40a5814a251401589810c2606264bf82551262003c16d40a592ae01d4052897b035606244bf41af9b0e25e20d5c02b0bf626020c6c0d5035e0df2052c95700562604515897900ea0624052408981aa06bc107407580ea260c0d58255191901d601589810d3e1fdc56b818d12ce01d40d586ed0112151453b836480eb00ac4c0846903561bb4230807512f61a443018902835706ac0fec9830dce0a320d5c97f005626043e0818d12ce07f42a281ab0d2a00ac4c0869f13f21fdc1d289d31c4e17c20d5c97f005626040c689670a8a16241e187f90fee200c5248a430e121ab44be81ab12ae28f419b8a7517762dfc0788def029e04243a8819d0cfd06ae358893103fa16fc5e3853d0f6a06344b3884d0b3a0cdc37b8b7f11d21614067416d82da25120c6c18d0356246c0078255126106ae7fc818d8ad2260c1f88569130606ac2b34089831a0834044828305260bac0d4858685d71b54146429383fa083414986d517f50b6e7fc891a852709541a3420d831a11a41a541fd83fa08344c1828d80762134142c91b001e24c2106c3f1109a07f636886f31306159c28181ab92fe00ac4c086150c260a5c48182a1128a16e45d941a992fe00ac4c086130bf60a5c4a2897b0b6e28b209bcfed0a5d015611e823700aa00441fa8b71026d05be01589810c32180c307894512f628ac4bc416d92f628ac14b414d81aa29e4107405389ba014c1eb412d8dca2d9c35e84231b1104160778284814703ac0dc40a1866a07aa007c32b07861fe45518b3703820c2c15788030e121d1c00782e906a60d4414686b502d60284567897881430534185883f014206ac175816d014604b43a482da814320fc3ab82da801f25fc18582e903520cac1e187f90fee200c054816f1546274c3848b37055e270c5ac824b06a2003c10680a1020a07f20d4c02b13021a7c2d98802815324c43fc88030e121fdc4e98aa3061600ac4c0867b035215142818b91015225ec4bb832b02de15d4301854f04960efc1a840a992621bcc05486b512f906a649881a90d6225dc4c186f3015205aa0d4c931035200ac4c084a10d3e24c4185867b0ff21fdc4018aa313a61c2459b82af19c20cac4e18b5904960d446a2820d001e02840fec0f305261db439e41a98056260418582ab065620fc4b3869f065e1fe43fb88031546274c56b8709166e0abc4e183510382345c0f781a9041a003c145890303fa02d419f43c38056327201ac035128905e607882d302f228f20d9cd3703660c121dac545191633ac29543a78b7a0ed21bec0d5092e12641c983dd00dd083e06a83e8805f14b4017818506f906fe23d81bf0926083a017c52d005d021e26e808687373e847b14367866224f400286b713010cc668d8b6485df0d0c1a080110cc227d4220862b05de1afa16bc2d71842004408a883685fb0c745b3416f90061c243fb89d3066a05bc1a9426b8ff22a8c15788030e121fdc4e9824b05a61f1405580a11aa5064e17e8991028a261c002897b12ba0cc4289819304d61b8c35583d086631b8c17e89911c060f4217ec005028a1b8c3b480ae85db01dc3b7417d893a02ec0be42a19b121b142558ace84fb130c741400d9dde0032133c6e305fd057e0af81a484730bfc0154233827a0c02112c27d094508661e18ca4842f16ec5f841f185420bf20e5c33303710396072898a834702fc0638208834310dc7c94193930e25b42a88547002a0014015418b8732347a0abc53f0e2614b46c48a4103d9021e1cb80871371037e29f87130a5a08d41d3405380920b6425e8366809700541988c8c807b191c0f5402b8d3a014c025823301be00540d089451fa223a40d18977032608740158967099e2ea41e0822503f600f425b818b042e160c2248e5c81bf06844a28fd111d2068c4bb80df02ae255a0d0c69d0342014a0d1c0df12ae012c4bc81450de2391432c8dfd099600545b688e9128a259c48d838317d62cea0abc6c90dc613c45b689670346246a06fc1cb02ae144435e80df12ce08e4015826712ed055e0ab895703e228d44a2804b12f208744bf8f1511d22f14351896709ae25dc0158be7002a1f64385839b141a25ec1948dff043107c60ab89570de2037c371897712ce005401581cb9e3e23a20abc15711d21a740298fd1128a068602582ec82af055c48d801700ba2db437186b10029064e4bd869d00a6012c2f9897882af031402589790d3a064c4a28c090f7e29243bc87d700a62f9c4bb8d5702ad064e062804b12f227743db87bf1492274c39487790e121f5c0d0819312ce03140f88a0d069a2c8a0c9c69d00a620fc72384f112ee064c0cd83371fca165c18b82728097072c02582398dc60052085c86315b1012e02580171919) (ReplayFast.packedGroup 6 0x25dc00789310186102c6498d8912ae1b14389823700ca190c1c3816f12f5030e33d803512ee017c48d83c30ff22a8c40087dd10061c240328983013a1ab441f82bc813b0c5418b82af0d9a35ca033c02b0c1a2602032c0670056260402f891b001e24c4061897f0dca0b5c4b3806512f20f0c3fb8ad7094a15145c885f512f5019e0158981018625fc032897907861fdc4e983a50bea25ec04e8aaf00cd030e03289790056181c4c040b39a72164c04b8153062a0aba032c05f1236003c4988065033a25fc0d5820d12f50196032897b00be246c1e187f9154600ac4c0800f126206ec052cb67025a0c2461640698d8a0c240c58d8880cb017c48d800f126207f44bf81e5120616dc1e187f91546173c2e881c103aa077c1568069061202cc07d86c480bf00ac4c080651206017c30a897e80bf017c372802900eb298c0b5406580be00ac4c0803512ee01944ab82ab107e1a7c3fc87f7100629244e98709014a01d424084850a22147428f8c1b01860c241a9835116ca066c4bf80c9051e0ef2061c02b130201944ab869f0ff2292405280750571029602f80a505560ca41958333066a0e8c498829f063a01140f080c305fa332a061c9310d92186c038823d0d7222fc21381ea80eb00ac4c0806512ae00d44bb869f10061c243fb89d300be029441f82d301ce01d4184831d0f720d4c1a8816b1b66102c0c8819b033200a447486e505b230fc4bf8945051e0e0c08c4075805626040328957006a25dc34f87f713a60b4c07388030e1220043ee8ad70ff2292402f86c9014a20fc061893102d601d401489790dca324c1c1897f128a038434c85d501d60b640248c3f0246064426883531fca259c16f8a7102f207aa070c06512ae017c36480c3126201d44bc8383128a05ac01486e512fe00ac4c0803512ee1a7c3fb89d305a60b444018709014a20fc76b88e902f618e40cd80e91cd20d4c4bd830f03f20b02061c02b130201944ab803512ee1a7c40187090ff2292405282ab107e0ba414f80451dae078447489790336324c1a98355049a0a440a881551649017e052802b130200d44bb806512ae20fc4c1850300be0a7c18e80450dea19ec55e869f0a221fe44008803164a29243ee870909020ddc19b80e11dae078447489790336030c5538a0b1926165c1a983550aaa093410740e18c86140c01589811206180c4bd81cf01c22edc3c440a5805626040328957017602942818ab7157902960328957017600ac4c0803512ee1a7c3fc8a49090a02942888377042625e41c1894510061c243fb89d3157a1b144988309057e045c4e1832b026e07bc1a9835103360a2c5c688e884272af4362816b022e335a09bc0bb014a144448186c50056260434f88030e120c2418e893102d621ac01486e512fd0296015898100ca2c944ab40658056260401a8977014a084c288813701b612444748aa70d3e15144008a9d00ca039c25c817a826f084c38981b512f200ac4c081370a0601140ee860f1205084e55e8503026f395c09b420f81321eca0d4c695036a0e6419c41358d2e0aec2ea407593062d9c4bf80750d2e1a642ea813503ca240c0f0826501d700d44bb88e9033600ac4c0832b107e1a7c3fb88011006274c3ee870916b20d547f2835301ce05ec075828f061e09cc2ca85451a5504d65b3897f026a079448181e105961afc36285d7071e074203ac98316ce25fc0158981035223a4100807483532d9c4bf803512ee079448181e1059202ec617896707861fdc4e989c303de06a20f2c02b0c2a26020aec0db1dad029605280d480cb00d44bb80bb01b60194474413f827e1b12059c6c50d7e16bc0ae83410da60c140c28ca504320db41b18011110614ec1a183091c261b82034c5b7006a083c12181e500da01a418f82590cde1afc36285d700221b4c0e8848b10ba02ca107c4e31b2e3edc14a83c509623c6a0f2c5b7194a090c0368069063e096435f86c50bae074424581e4841b19941638ca518aa30520fec5b717220be404e41af8d8a312411b8712833b195437282ef0db505be01589810bea06ba0b6c5c70b8a1894220843f08220d12054c5c50c4d015602a8626814b02944be8663014a02a40b6891b08f6332a0b6c0a9014a332c00789310d32055c05486c5063e0c84109897e82af15040ab40a9805626041e180611cae1b9448d86bf066202a209bc02b130225fc30985fb02d9029605285c7003617740ce8930814b029409b816f1236003c498823f05ee3aea052c20d014a25ec0158981041e07f409b85c7005626040db80df0d8a246c77c813e841f02944bd802b130217d42148978841b0d1c09b41fd8bea25e209bc0a512f604dc4bc802b0bea260209bc1371262003c0b7891a826f04dc052897b005626043da8655037717ec4bf41378b8e006c64d8931164e3e2c0ad813707322eda0dbc0df03b63fcc1cc8cd682df02944bd802b130205bc2fa8dfb12060e9c4bc419d98d20832052c0a50cca171c31481b70bd1062633281bb140d02964c1802b006a0fc43da86c10ca61bd204ec6e514ed01d630a8902808308dc29e40358082062403a802b130218542fd8613120600d44bd4041831200ac4c08041123602944bc86150bf6027448140a5814a18dc0c440a5805626040c4867b052e010448d803b1306083c0158981014a259c0c4883f0d3e)) (q (ReplayFast.packedGroup 6 0x1b1418483970bb207041e3805f017600d45b180ad01fd00d60cf83c700be10bc01a8681072e06340a9815102b206ac0be877115ae1ab400a8be300c900d6515804900690a6e14c8362852b050c171401b803617041e2829506e90a5e14b829b00dd0df6396877086f71b1408b849c86e70c2c033436d858a0b240f081ba802f1b9400b43698d6601921b3c15701aa2174170429d8b6e0a742e7436583260d5a1b1c21505cd085e16688050285068657881a10276050c2dd82170b9e0d3c21182e683430b8c12082dd0576085c203907d034201ba1abc6bd0d7e0aec6c4434b8b6e315a1a4c25111050b2e0a182cb0b761a6a1a1c345128e00e2042c08500720842057c251157a0a7c79a869b05ba0aec2e0806f028601b405780cd06e60a44098434188fe06ac0a8813101ce232a148c2b90522004219fc2e71e52003a19ccc910f763dfc171433589ba2a62198cb9303550b960cc819505c90bfe17f80150d5a063200bc0170d7d0bfe03282478d66063211dc563121a18644a740ad815a249417f891d04760cd2056c331123e0bfc48e82470b6e02b219ac24705fe247418d816a8663172c33d8e8905fe2474123831b8cca1b9c7e342ff80ca0c6c1238331122a01942df86651cd20bfc2f389190fee0e941dd433180ca0c6c0a980050c262492197c3b301921cdc3d441af8842099c2668d89035d091e0328247000a0c6a18cc29507d61334593430f9a2e1e7a17fc69f02a50176261805c80ab1ed402a41a388f6068a10cc66f04310be62798542803313cc00c42f789e62fba17ac4f308110bbe279840485d713cc2be400f8a1a003a173c507001d0b8e284800e8287050c00742df89f2003a16ec533001d0b6e280800e859b13ec007413b8276003a0a0c141001d0b2e27f800e858314b400742bf87ee003a15dc531001d0ae62b9800e856b159400742b18ac2003a152c55f001d0a6e294800e8533149c00742978a4a003a149c401001d0a462b7800e851b100c007428587f6003a10ac215001d0946239800e828f11b400740018002051a02ec03700b904160788104811f00cc04741d988de0762010c4d50041068e0da82508047008c0d14027804e0b02036c06d1edd09f6250827c82e716e40b9428389860b72139c6970b910436235810c84cf14fc6d34157854a055a021c04302b1044608880148293052406a403f800a00fa103c20702a9099663d801484bf295c0ce424d93660552123c9b502a5090e285800e8483143c007423982f605142fe816e84671ac40334017802e0d9a117c0170e21087600b837a80d7005c0354213802e3d2a005c017001504c600b813080a3005c0284063802e018a01fc017007d083600b83d8816b005c05a4205802e091a08fc017023d080e00b8bbe83fb005c77341e5802e2a4a0efc017162506ee00b82e68363005c48741ab802e26320cec01710ad064e00b86f4831b005c4d2418b802e0b8a0bdc017135105be00b895082c7005c2774159802e25ca0aac01712c5054e00b892682a3005c47a4145802e267a09ec017132d04de00b89b0825b093c14c400d801a179a002cb670dca1af4096819d0caa00140b4832704be096c1cd86290b8a2c44315412d8dca067432a8ad50d7e1af43dc86db083a1c3a090c1850465015602a862881f7386465240e182421fc2057c319045e0d1201ac4dd069100c605789ab11ee0054070899901f624a409187f9154600c405d860f05620abc48881c1061228c43628713006a190a018c03102471a7c00a403191ee0ff4389824508fa14442638d67015e26ac12a898f10b61fdc40089d30fba048c0c2879b06c6039c07b8b311b5a15142c184270061048e47b83fd0e26131c6b3847d02460da43398642824723dc1fe815708fa150429f80af1356038412a846b205a0e7405c8a39027a268479e8f9081f7038400a829f063a057463d40e184aa0384075c31d0405038600a84c708d624a434f87f91546038405d8d570101038600b808704aa131c23583fd08fa14fc2a08391030a055c8168e75017204f40b1834f023d02be00b88f70cf602bc4cc80e10015020636284950102173a070c46b048102be303801480cb0014032405d8baa30a41dc83b11451013e0f982b6802f005c02e869d0d62013c00a407d800a1adc032404f800a019400b86b700b9012e0e0856a807306c403e402f809e382a00bc0af002e00bc0a28bf70095005e0178bf7001e005c01c82fe808f17741028e3480731b8c0ac803908f21b7200bc02f17ee003c00b851101c1005e0178bf7001e005c02380e184ce1af200bc0fb002e08740178bf701c2048c37180eb19660b1a091c02f17ee08e2070c02f17ee038207dc02f17ee15146458b210dc600e436e40e184721b8c2ed876901c103ae4ae896d1242064c5c588ee807319ac01c40e992d62df44a4403986860d0401c402f883208e4236844b005d038610e83d105ea26442ff890681870ad41ab8fe506260b92033c05d1279017e14d8250802b00544d64035863e08dc218402b8e260632007c0650c86017c48d802b12f20f0c3fc8aa3001e0c24789400f80ca190c02f891b001e24c40158979006a08dc2dc83c30ff2292436285110e26285c4ab403580ca190c2dc845c805700ac4c085cb052e017c48d83c30ff22a8c3818067128a01943218a49006a) (q (ReplayFast.packedGroup 6 0x14c06f802101fb28ac1cb80378b72018a010c0df01121a7c3fb86af004100ae3628165063e2cd4015402193a6037c02984d50a6e00640a384970dee0e2469b800f05c60a4c15a8011006e00840c2894681bf014c26a801904c614dc0a384970dee020e69b808a80a714dc54080530106005206ec6af003d020e00c85370d5e1b14010823280a7014c357805d92a6184c4d540538032007c34f87f713a60f4c0108037838600da026c14702ca056c045849c804314dc6c483d90ff9007e0a3853709820a9469b82e2803300643dc853f009a0174041826d00321ee429f805d0042399400f8323063a014c6d7819305d614fc0a3828505ce003c1788187079606f203fc44f0a92165202ec0190f7214fc026831d0612008402e80651cae037403f826701fa15c406f869e81fb03f4092869f10061c241a9819b0b410496303898481fb388c4c5407f8032017472b807e81bf1fdc56b832b0b49037601d805d80321ee418e802100a636bc00f819301ba099c1ea805d0509037602980190f7214fc02680db01b9017602e869e81bb007c0298daf032600643dc831d0a7e01341928147050a0cfc1dd82e7001e127424c8187083e058c50882911bbe084a00fc05300321ee429f804d003e036e35780898222266203fc7b90a7e0134106405d8fee274c3578036803f1ee429f831d028e0a1419f801e80a7006418e816a809f051c19c8498806f23dc49f8b5b12e9007e29f83d71b5d0066145801901b600dc0d1815d003e395c117401f803204941454019803e1b146d780df0a6e15040d281b50a7e1c4c160828b00a606a40b686970baa017400c81b701fa395c027862706d6179c09b4053803e1b1406f8537036a14fc145849100fe17140298e5720460ea409b405f853e01c415b8bc680a7007c3628daf01be01fc0da82c10a6e14441458021032606dc06e8621022217d44c38b0511dd007e14580891cae017c583801f00a608ba00fc01f03ad049e0938064803f0224362801f0a7e017c72b828b026e019423a8f350d3601fc14f8289024f0bd42208443218d02261458089024b00dc0ae82230d8a0b04357826481130a2c04482230d8a1c4c00f81250986126c1c485d502d90496362808907a60b04288802104421a7c3fb880113a61f74139408b801e324417140898516022419d86c505820524045816a81bb11d41e6408b81ba099c03784c3053e055c04583e300fe0ee4141845b00223104598408981ba0a2c19d84c30a6e09241db80891c5e1abc29b8d6d04ce01bc261846b054a0ce40f682e7024a049c3dd433b80421a7c1d587f71002274c3ee86c50a220b041b7827386760534139436f87561b141608491092a007c288828b053e055c03f869b06de0f8422683c487e7079400543c590021f7485b83bd829a163a1d5c28b07560ede23d868087570924145853709aa0fcc19c83998d5e38ba19cc147067e0ce424b428b8d8a06d4136828a85d71abc1ee428b8d8a06d416080210d5e09d64a9860d133109ce3578f9b0b2506de29b82c105d61c4c2a08daf032609cc0d281b5036e03f41a38019031d09ce2e283cb0c4e18a41ff82310021075e0eb86c484db395c10642638d5e37520ebc22102d505b616481d702d908860da853f0e26055c0d441dd8bea26820b6c16d059106a614f8ef702db0774109414d8a8e152c4ba41498d5e002a041c0db075501363dc831d08f60e640d483b7093900866d7804d0dce005429b80830d8a0c8c192802101d71abc0a3408385fe36bc02686e7002a14dc07580830d8a0c743dc86af028e0a1419f40838dce005429b86af028e1bdc24e859d1afe0b9a026c14d05fe36bc0758193009a020c1fc822e8107036c0bd83fd0d8a0c2418e87b90646019c1d5816f029212741398082829305ec34a826d036221840a2800d858e19940064083940e17f40a2404d829a0bfc6d7819300ca06ac0a883f70a221c4c0a486bb0ea60564026805d175a09d41de81dd03750136032815102f61d4c0ac816d00ce0cac0cd816f009a2f9c3f087091b0a0d540d8828b03ba098c118811504ea17541108e6f101e0f140414221a03a088213acc0d0aa60b220b6c29f00e209d411b8be9056e00440b6862a87ef05346d78193157a0fc603282038d6e019a0a6ce57002a05340dfc6af058106de06f8daf0d761c4c14f8c750406022c109414d957a08ca08bc42104ea133408a8e59209d03ae0da82ff0d8a068c0db831d0f72045c0df814c80bf06d423d803b0346017c0758ff30d8a0e641db43eb879618aa1d5c39307550fa6359814687bb1adc49f43d9828e0f5c69b800f05c6106c2cd43d7828e126424e859d08360b9a1e8c3d113260bfc51986f31346184c30a894d006a242a1e8c59905fe0f1e30389a281430ccc050426b90061c2418b826a878701bc3898aad09310efe318817a83cb1abc0f2428987120a2207ac52101ea1f420f2c2c10d9207921dec6970b8e171424643bb801e0b9c0c38c0e876302a43da8142874f001417f40a9851a02a2182c6970b8a050c18243a3847a16021cecf470b5a004410a82b505cd0a5e1498c310b5a0a5a01ec64900790dd62df866706e90e3e1c786268737189c5e3838f850a01ba1c1caf104290dd61498626852f0a5c10a829305620b9a1b1c28505cd06062ff85fb036100d64dc819f0302) (ReplayFast.packedGroup 6 0xba018c32d1b390006000806100620fc204ec6b71269018604e800100c2028e0028136813b006400080ad013a00c449a830b00c200144ca801f0b7e019423f82a91a9a028c4c2884712d61a7c2a3880104d61f7428a87e8814711ac5d68189016228e4106409d80c200c4000800500ca181c046c6b7127501860b5803180c200c406a86950002348409b823f0119018617f803101aa1a540008d2100ca007c030869f0fee2b5c4ef817f074a04dc4df822e810719942f340538d662532018c00100a600c413384c30842362426680830d8206bc22586d1056e12dc1dc81208107099c6c484210986348403283c305ea045c0c2838907720bca03fc6b31335014e02980011a4200c409b8d21027a01fc1df818c80a700046908053067901fe03f85a7140d014e0008d21026e000403286b301061a7c3fb8ad700a612941d2807f0271020e34f87f715ae00040328053094a0e9469086b3134604dc03fc66515c1014e00f80011a420194072804f0a8e0bea027cdbd00c900c60008d21041900ae0cc851715cd0006000802b006224fc4cc804f0d6e051a027c019125224fc18581230ff22a8c15780bb009e130c24c86b70581013e00c8929127e0c2c00f81230ff22a8c15780bb0e06200c38488010fba002c33d8ee10416263c4ba86b719c20c2c42d847f0582126426e88f703363514188806b04d20cb42a782ec806300c4015823280631abc0008031098600ac160804f03861ac40698047926a17d449b40318d5e006400f869f10061c2440087dd0fee2b5c3fc8aa30056000423f82c10062114c51d8dbb0d6224bc49a86c509520274381830901ce01ac52e82af0322066c55580bb07be2382018c6b11ed100ae0158147006226643598111134d00c6075802b8002006400f8047002a002c4c7802b04ce130c0188d890206014c04185110e26150455381d90a8a1acc0c289a7046e01fc10883ca810700ac00082671b19014e01f80528057006400f80471332048c40087dd153a1fdc56b87f91546002c33d898f12520004015814d12ea05fc42d83cf1e9e02f4381851115ce0ef40cc842b0826083a015c975003e263c42d8019125211fc160802b017a23dc0cd80ed0e06030403540538986006416080bd00a5011e00f80470d5e00fa023c04705fd01fe11b8267178e18ac2e28bb505dd011e3578001003e0064160803f017a011c26180539ada020c24c4047803e000401f802b003e1a7c3fb8ad713a6290c356896f066e12940e4801d0d9e0794138843300ee1fba01fc2c10d82064c362800f1b1100ae16080190d8a0c7c6c48393076900060008147005603ac1ee402b803e00042358d6501aa1a5401f80150016254c4ba869f0fee00ac56b823f1652167a01fc0eb000303d4357803f0466007c00c803f00020b04029816b0572070c22983cb01521b140e6813e807f000400c801f01b6043c49480310236269c00a898f12a6066c34f88010fba01fc3fb89d30ff22a8c005867b1332216c381803f134215d47f780470166028c14340478a9a1d940f5403f8ca616fc01f81cf0f6a011a08dc6b301b5043e35780db81b603d613a801481b7007c00080190582014c15c829101ea036c17f40f585821b0411e819307d603761428d8c81b71ab44a6860d132501ae2c98d3901e9014e02982e305ce131c69b8d7f00d5000600080db07ba1abc06dc00102d60b04000801f00321b141848a5b01ba0c9c603825b04c2036c24e84970176058c08d811d044e2d7c76e806716c6244a000c149003e00041608713021e06fc00a898f12a625d434f87f715ae065c21e89a0821f00041608dd5037e0002067cd3711560d82000c149003e00043628d89001e033c07cc6af0029033e007869f0fee2b5c07c898f12a625d40a681971342194c79687b501b23d3c6bf80cf093903e6357800e81b317141b8400f850a003c049c3b102820f2a000c2ff0126269c3598093134e0064494801f0d3e1fe44cc89530c6a25d44c7885b10021f743fb8ad7154611fc36283091b12102c15780bb093212740b18d7f02060b9c00085451aea35cc68b820881271abc00c801f0d3e1fdc06c86c50126126424e81631afe022c1c682e701f205040a18b970b9a39dc0ae811e8127007c06c86c51b120c7c0a486bd0032054c0878d7f01160e341738141019e0bc400885cd088a1a7c3fb815d0125043e0a98497023a046c34f87f70126043c3438685084a1d6c15f80cf02bb3a8c0ff85ee82a7058c69b808b092d036609d808b093a125c06c81628293007c1f9412595e208ea06ec16502b612746bf800e80570fa44d3401f8a6e29f400f40218d6e029a00fc5371502007c015802101ba037e4cc81111c5d03763408a2b072e018e34a8062817b0cd46c6402b8b3202f400fc01f002a0bfc015823281b735fc5a2862c817b017429b801f09b208340e180bd01aa364c0ea823a8043008400f802b0385014e0a38d8105cd00ae26c85370b0a1b043628d890d5e0a141eb85ad019d008600f84d90a6e0084015816b134e0fa405e402b81d602f4357804e804338bc35683d0803f14dc02984d5003e1bcc23085ab0b6a05845ab401f80a6006400f8015004203740ac402182a6054426a8537045a1df455186af028e1bdc05d802b06e60aba00fc053003214dc010827d003e036c13e83988043)))) (q (q (ReplayFast.packedGroup 6 0x2a8c524885b0c1a00fe4a982b3011e23da014c01d0002259400b898f13321fe45248c9302d6200c38487f715ae274c551885b12ea05c42a7802900e6352c3818097013206e40508c4705a20d540fb858b020100a600e8017131e2664005860d04ca254c105802911ee012416c8eab15e60132014c801153a1fdc4e9819b01da0f6a00ec6af0052010c005867b002e0004812869f0ff21fdc40088031492290c4e987dd0e1205ac09486ad1052213c4c983371336324c367824f003a193430180e300f900a675a80410052010c34f803f001619ec00b80010ff220045248aa30fba1ac441486ad109e24e405780b1124500fe2ed800b0cf600fc34f404d957a0c7414f8f770576227c162403f8fee290c4e98ad70d5a25bc19b84a50d9e10cc01f4043809a152c021404d80c20134005867b000240942ab8555066e3ad434f87f90fee200c52489d30e121ab4427899b049e17e42ba8c93010f01dc03ec2e50ede04b2030ceb500c209442a2800b002e000434f87f713a61ab419b82d30c1a039c4a6808f0261018602685511a81013600b90b68087005c7be4029802e36ea005c01700161abc01480170016010c119403d85760d8a014c017032601340688137009a005c0c980d1147e00a402685bf002e002c01e869f0fee274c1028e27145900f601e8029002e002c3038e8d177500f600b800b0c7e013434f87f7007a274c70e81ef00fa083202ec25f105500f6014801700161924323808700ba064c3fc87f71002200c5248aa30fba1c2401e896b066e1abc186882d029e018460b824b123d00f63fc8a4914da20043ee80170016192432380870c7218dc33e84f7007a0b941408596805328fc0438001132a013400b800b014e00a434f87f713a632ec2bf86af0d9e039c30682510a8a34144a7402992c2214c30d819301ca00a4492869f106a1fe45248aa30163324c38182bc814f029c34f87f713a618fc4ca804d016207bc03e827a816332ec16840a7809a176c30d801701ca25c434f89f90fee10cc4e9803e810f005c6dd800a810320a404b851d0fd10136026816a80c31afc35e82bb0f71013600b800b0d5e010e00b836480830004812401f8a36352200bc0170082007c12a83dc803f007c030404185322a0200fc255002f005c00a8061002a013402182fe802f013400f80170082006634f87f9154624fc0b98019159d01060308017803e005c02089a10bf626aa020c01f0086013200bc04d0b72010400b8ae9159e0e541c58d890542061443181f4803f05ac04089ab003e17ec4d0401f8102269c359801e8103020474d85fb1d650206357801f809a005c00f8f9d15d101f61e080ca80f704dc1e08ae080d310ac21689f8809b037c026806080c70c4c1298a5c80bb0004103404d80ba1abc026813680bb38bc7598eb50c0e0bfa020c29f063a2af402081f4802f005c031805d00d20052031c05d02de04f403185f70289018e02e8015002e0184357804d8b7e0a640268063056a0ac45e3838f00220c8409d823d128e18bc146818480bb01ec02e40638cd2199c03182b5002101ee00b820d00d3010c030404d853216fc0318bc70099018e33486670022050406e824280c31ac405340538aba03c451e404d85320134142828d1b1201bc006813b079101364fd829a80871abc2dc82970532007c1ce82851b1100fe0bc826f005f0384328401f85321b1200cccc11251005e17f805d1d66184c804400d842a0a52000c0010032007c00b800d01fa0bfa006c0190002007c00b802f07e208e42dc83a30cca003438b87b501f5007e00c80150466007c0178019002a1abc0a3803e805f0bfc00cc02f000200641cb8a2b009a00dc021404d96ca2d9c3898261148d0066017807d003100362dc800c80330064026861312550136021802f000a00640468064808705ac00cc02f0002013400c8d2101f900d622a8118803300040268a2b072e00bc690806300a600040178d21009a00d4360801900ca172c03085110e26150429f86bb048a01a4021869f10021f742a3802b0b1e122422a86b3109e0462034c10d098610842668081019d01860008397003200bc09f80ac80a700040178d21009a00d400f898b0c2a2412026c001003200bc056804d00a60adc20686991b2608ac03840538b722f1c3898060809b00bc0328053009a00bc6908ece809b00bc69080190002013409280d480c316e4362872b1b11013605682e107220d9c09f402f8002007c00c8061005e0e5c4dc8087148e1a541bd8511033e3b845af818312662a9c470402f80c20134000869f0ff200bc551893f166e0704567816a805f00bc03086b120ad018602680010032018403483971372021c52386950d2e16f403d869f0ff21fdc55189d302fa067c08583290d5e304a03dc10d04ce10bc43181b280d300bc03489530c022682034c6af00c3013400082c1028e01a2026c04d0032114a026c01912521abc00f8019028e00fc07f402f800205245e781c1005e0184026827f09d901860008e51179e214451580191b120614362871302ae0d2c12e825906ba042c1088b951d2601ea017c00102922ba44288019125200bc357804d9ca22f3c42885b714560b040a386c518e20984026815b07860e1c32982e3172e156c2f7402f800228ac00f80191b121b143898541091e12541a581070316) (q (ReplayFast.packedGroup 6 0xc7418c8be8803316e433285a90c52089472f401782d600bc00c801700520034529802b001212041bb887f06ba175400d8127083a04d4362401982d60064017c00900ca0c745b3807f0d6617ec4d14019801a005c017816b0012019400c80bb1bb500be004803b06d2262200cc5b700760c7414f84e30d3601140f88343007202dc00c8892805716dc0048001063a0a7c531869b157a0d741cf816710fe108c0e840198432133200bc00112be0da4004400d8012019400b809d002e002c004800d055600040178019001201940028dbd005604dc004860d00ca1adc734892a80571a7c40087dd0ff21fdc56b802b0bb604da015ca4909020dfc241860d011a11442318be302fe015c01580ef065d00be00b800b0012019400080190a2636f200cc68d00c9005e0058009001a00141558065000200644c2899512b61a7c3fc87f71002292456b87dd002e144c2408ddb01d225ac1e7854717c600ac3ff801d061d0066004800d000a006400bc017026d006600c8009001a001404d860d007a1a7c3fc87f714922b5c24180bb008a04dc004831d053e01c415b80650b7e00bc4a180790bcd00f6005804f001100be18e8009053e01c403280010b7e281c048805f05ee079a00cc001001200540064017863a0a7c18c8a06802b0014103400d801200343728074801f0bf4004400d80120194319800900ca181c244400b8076002600580f90012003c0058017000200344b2898f0d3e144c3fc8a4909020ddc5db400f80120224006c6af0017003c0fe8009001a003c0b9800b0d620062005c01704ee002430d800b0cf6000449f882f125a24cc489869f0ff21fdc400880314922a8c52189d315ae1f74384824b19ba3874169802f03de005449b86030aea07e401e86cf21a219341e7801d04f2083c27b403d8d3e200c384804c802b194c72f400d801a0054119800f8016002400780090016024c6c483c9042a00f401f8a91047a0c14758403f9b120c0c11b803f0d8900f60498d89007a090411b828d0af5003e15d8285001e16b410a403d807a0b8c01fc2dd00dd003600480890012186c005867b002e000401f800d04ee3f8434f88030e121fe4524805d1b761ac449a80531225003619b8017025200240058041007e186c33d8043001a011a029cc93049e352c15e400d8012002c049869f10061c243fb8ad713a6290c30d867b005e2814169857501ce0134367863f01521ed40c28215017202ec5928511001a003c6c48301128e313a026c5550aae042403b873d0ede04b40cd858b1ad62c92023c69f10061c243fc8aa3149201744c889211926352c12582bc8087005c09480090016024c0208001007e1a7c401870910021f743fb8ad713a6290c02e867b12ba245c1698a05049e15d418b804300d609c436781950336129431f864d04ae02a43da809e8087200c38485450aaa15442ab8043021225542058fef0e7a09446c480f304820f24146809e8083005c34f87f715ae274c521800b0012010413b861b0cf636ec3588935005e183449780d312550106004800b0ca616fc31382850152024c0e787b5073606146c4830115220b74006403f80160024020803f0d62011a021c5550aae021a020c093063a2af41a282dd05763fb201fc00b0012005c32985bf06ea189c0548629050a17543dc8ff305ba0b7c16d838f073608d412c8231068e0b2400880cd1e9a057c0c7400980120bfa00ec51d081d002600481770d6600260b5801d002e002c33d89a70002262419b869f0fee290c4e98ad7005e25bc3fc8aa3001200fc4cd8041124601b478b4041803a005c005867b134e00044af8989066e1a7c3fb8a4313a62b5c017896f04a2010c0268290807f0d240578185124601b414e402f8aa2014c36789f9086a09bc138802e803b0074004800b002e1ab4020803f125201840b589a10d3e1fe455185d300db0d5c12881a115e20a4410b806d0d8a251c16e82bb0d2e0d3a036c3090d760ab40458c4280c326844c7869f0fee274c2ba8ad710b625d4183816b06ae018425489f916520ebc0828953054e069c194821500da1a6c2dd81431d7a0c0417886bb001901b634b8c2b030901864d085450ba60e0c0d0403f8d3e1fe4524803f0011013614f831d157a0b344a340438016002414f831d157a068428882dd057601bc0f180450586121c0dd83770742175a01fc03f02d60ddc14f8abd10fe144416e82bb0596120c03780bb00d9010634f87f9154629240048bcf15d207041bb803f0c9e24a201fc4810053026c0b5401d80023c22004c2ff0d3e00744d386b3003a26640ee801d008224a400b800112ca263c4008a9d0ff22a8c524899910b6002c00482510c1a183c01f40098bb600740208929002e00044b2898f10021f7401488290fee2b5c3fc8aa3149226644d3885b12ea324c35a89f9127e1c0c04b87a104ca18344a981710012001c0e383b314ba01a4184817480131fe45518703012e02641d287f710061c2456b89d31492002c004810106b20eb4288818503d6072c62382d106a207bc18483810bde021405a86850d8d010600e899903ba000400e8017005205ac3fb8ad7015e25d47a7804104c900a600e899900520772020c29f063a0b6476b8abd0586035c15d8f0c8053000400e8965002e263c4cc816b001600a412880af01fe183c4008a9d0ff2) (ReplayFast.packedGroup 5 0x1f741518d4b0fee274c244845100fe1acc2ba8063082a308a00ec001001a0932007c00900ca003c6de401b909a008200ac73903d603cc6d6400d8012019434f87f914920054006851309020ddc5748012801b0024006804e802b0004004801500320da44af4019802600240008665058e362c7748ae8802b0024000800d12b21a7c3fb8ad7002616dc03289550a8e12941d285e70cca0d6a009c01300120e9c009813d002a05ec2f98144802b002400780130002002c05680150012004c1d3401582aa00543a087c30fae05ec2ed806503560554289813d040a08bc304801903be00cc0fd81510682151419840198356144c00b8451054606740ac821d16c22dec02b84a502a2113422a80ef074a01241f2837709021edc3df872d0ef21c0c05580970f4a1d241d986b706be04ac27a4017818e0c5467a401580ca06ac2898a49003e280c240813d004a2a8c381802705fe19942df86290452086c0d640138016003c00480010026001409b80150d3e1fe452480651b7a02b433285db10021f743fb8ad7000a00644ca801b002e25aa00dc51308a212042a3817f16fa1ffc00e811280331a7c40087dd1b7a0a8c3fc8a490a2612046778ddb003e16fc551805d0a320dfc0128703012e016c01187eb0d3e1fe452485190a2620043ee87f70c3618ec3148451045206e40fb871e802f01ec1024013802e002c0078009015a0194000801302d6006409b401386b61acc00985f51325005e0048065002e05ac3598019078e264a00bc5db0016003c00480ad00ca00041ad80139b7a1acc289884f132625bc3068b2513fa33bc34f8547018e0e141bf8025100227e452e87dd06262dec05580691c59003e004806500260082006c009063600b40b5400b801a00241f8800f0012002c18e829f002e0c643b9400f8012005c00780a280331b9416b400f8012002c00b85bf0cca2ac4002820c8017003400480650016006c101800d03560024032800102aa144c0ac821d1732054418e829f001e08040bd8017003206040a2401b801a002409e801b0362005c002860b02f5006e0068159001606ac004806500020554289821d1732054400b820305b200240328001063a0a7c03886c51dae0b0c15b83e705f2074c06c80cc802f0bfc006c009001a005c2dc8029003605ca014c00d002e05cc00480650052003400b8019007616e415582e9063a0a7c55e83a300be01c45678511056e004434f81db03c22c94313805507fe0fd43fc87f71002027c05d83ed150a01bc3aa89d30fba0db4194814b0206032439787491b7a00ac2c9812f09e900ae2a3881e80530004004800d002e0064002824c8037))) (q (ReplayFast.packedGroup 4 0x114400a8059048a0a3c061835103220ca419980a10e961d8c095801d003204546fa86dd0dc2004407b81f3047204cc1bc401d80b2019428984510c3616240ce8159043a2dec25283a5003a05142c683af038a0fbc156837d09e900762dc8082802b003400480650002055428984510546186c00580ad002e067400985cb0042128400c8015028a02642ba840b03d2362439d802301e607e416a40078012000400681550026002c0568a491546120402582ac8007006c007800d02f6007c3be878f0fae003400480650002055428984510546002c05683130c36005c0ce80130b96009400180070042128400c801d028a115404a8597069a0b42012c00d0012019400081550a26004c00580ad06260c240118a030f7e1de467c84708047003400480650002055428984510546004c30d800b015a005c2e5802100320c640a2821f0aea0d640284021833a056401a8b7a803f0024006801b00ca00040aa800f0a2629242408377176e004a00ec0030132030c39c80a103d6066c07981f7059d006e17f800d801a004c0048b6716ca05a400580ad00ca000400d858905f21a7c52d87f91546029200dc00d0012019400286e50d66006c4c4400d80160024056800f0d3e1fe45248065003a144c2408377001a004c01b869f0ff2292428984811002) (q (ReplayFast.packedGroup 2 0x6006817b001201940008155033a002c056800f0a26006c001806706160cac67a800719ca1df43c787d716b23384018835108a207a40dc828f0e7602042a38d6a8007006c00985b90012002c0568065000200340aa800f0a26005c0bd819d05d20e8c0018cf5018a02fc0a880070efa1e3c3e187d70546) (ReplayFast.packedGroup 0 0x900ca00340008005048d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h52 h54 h58 h59 h61 h64 h91 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,Z931,Z1892,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z309 71),Z3961,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u54 Z2875 54)⟩,⟨⟨(R Z526 u91 91),Z4038,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1477 u125 125),Z2311,Z3328⟩,⟨⟨(R u71 Z721 71),Z4137,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1704,Z2431,Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1000 u116 116),(R u70 Z1946 70),Z2739⟩,⟨⟨(R u1 Z370 1),Z3979,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1251 121),Z2170,Z3097⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u126 Z1517 126),(R Z2354 u62 62),Z3382⟩,⟨⟨(R Z786 u96 96),Z4157,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1744,Z2472,Z3642⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,(R Z1051 u69 69),(R u71 Z1999 71),Z2807⟩,⟨⟨Z433,Z3999,Z433,Z433⟩,Z1312,Z2250,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,Z1575,(R u126 Z2374 126),Z3433⟩,⟨Z845,Z1780,(R u121 Z2528 121),Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3941,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),Z2054,Z2840⟩,⟨⟨Z469,Z4018,Z469,Z469⟩,(R (R Z1422 u91 91) u96 96),Z2266,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4119,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1661 u41 41) u49 49),Z2410,Z3505⟩,⟨Z886,(R Z1846 u116 116),(R (R Z2620 u49 49) u59 59),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z950 u91 91),(R Z1902 u69 69),(R u52 Z2659 52)⟩,⟨⟨(R u71 Z313 71),Z3965,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2147,(R (R Z2906 u116 116) u118 118)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4042,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1481,(R Z2325 u125 125),Z3339⟩,⟨⟨(R u71 Z729 71),Z4142,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1721,Z2435,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,(R u7 Z1962 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3983,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1263 u91 91),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z580,Z4062,Z580,Z580⟩,Z1534,Z2359,Z3388⟩,⟨⟨(R u1 Z795 1),Z4162,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1751,Z2480,Z3651⟩⟩,⟨⟨⟨Z187,Z3926,Z187,Z187⟩,(R u6 Z1063 6),(R u71 Z2004 71),Z2815⟩,⟨⟨Z442,Z4003,Z442,Z442⟩,(R Z1320 u122 122),Z2254,Z3211⟩,⟨⟨(R Z631 u69 69),Z4106,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1583 u91 91) u96 96),Z2384,Z3441⟩,⟨Z856,Z1794,Z2537,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3945,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),Z2063,Z2845⟩,⟨⟨(R u27 Z477 27),Z4023,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1428,Z2270,Z3295⟩,⟨⟨(R u70 Z679 70),Z4124,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1676 65),Z2414,Z3546⟩,⟨Z895,(R Z1850 u116 116),(R (R Z2642 u116 116) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u52 Z958 52),(R u6 Z1920 6),(R u52 Z2663 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3969,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1181 32),Z2156,(R Z2910 u116 116)⟩,⟨⟨Z559,Z4047,Z559,Z559⟩,Z1487,Z2329,Z3353⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1727,(R Z2457 u44 44),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R u7 Z1976 7),(R u54 Z2754 54)⟩,⟨⟨(R u65 Z408 65),Z3991,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2201,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z607,Z4081,Z607,Z607⟩,(R u32 Z1538 32),(R u126 Z2363 126),Z3413⟩,⟨(R u65 Z824 65),Z1763,Z2485,Z3663⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3930,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1074 6),Z2019,Z2829⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2258,Z3245⟩,⟨⟨(R u6 Z650 6),Z4110,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2388,Z3472⟩,⟨Z872,Z1803,(R (R (R Z2589 u116 116) u118 118) u122 122),Z3746⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3951,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),(R u121 Z2100 121),Z2850⟩,⟨⟨(R u27 Z493 27),Z4027,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1457,Z2275,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z694 7),Z4128,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1684 65),Z2420,Z3563⟩,⟨(R u27 Z900 27),Z1879,(R Z2646 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z991,(R u70 Z1935 70),(R u52 Z2667 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3973,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z567,Z4053,Z567,Z567⟩,Z1512,Z2334,Z3375⟩,⟨⟨(R u32 Z755 32),Z4152,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1736,Z2462,Z3621⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,(R u71 Z1991 71),(R u54 Z2766 54)⟩,⟨⟨Z417,Z3995,Z417,Z417⟩,Z1298,(R Z2219 u123 123),(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z613,Z4085,Z613,Z613⟩,(R u32 Z1543 32),Z2368,Z3424⟩,⟨(R u65 Z832 65),Z1774,(R u121 Z2519 121),Z3708⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3934,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z2034,Z2836⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,Z1415,Z2262,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4115,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1640,Z2394,Z3491⟩,⟨Z878,Z1829,(R (R (R Z2593 u116 116) u118 118) u122 122),Z3760⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3957,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u121 Z2107 121),Z2858⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,Z1466,Z2304,Z3318⟩,⟨⟨(R u7 Z706 7),Z4133,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1695,Z2425,Z3570⟩,⟨(R u27 Z913 27),Z1884,(R u52 Z2651 52),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,Z937,Z1895,(R u52 Z2656 52)⟩,⟨⟨(R u71 Z310 71),Z3962,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u52 Z2878 52)⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,(R Z1478 u125 125),Z2315,Z3331⟩,⟨⟨(R u71 Z723 71),Z4139,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1707,Z2432,Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1001 u116 116),(R u70 Z1949 70),Z2742⟩,⟨⟨(R u1 Z373 1),Z3980,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1252 121),Z2188,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R u126 Z1525 126),Z2356,Z3384⟩,⟨⟨(R Z789 u96 96),Z4158,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1745,Z2473,Z3644⟩⟩,⟨⟨⟨Z161,Z3923,Z161,Z161⟩,(R Z1053 u69 69),(R u71 Z2000 71),Z2808⟩,⟨⟨Z434,Z4000,Z434,Z434⟩,(R Z1317 u122 122),Z2251,(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,Z1576,Z2377,Z3434⟩,⟨Z847,Z1784,(R u121 Z2529 121),Z3718⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3942,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1105 u118 118),Z2059,Z2841⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,(R (R Z1423 u91 91) u96 96),Z2267,(R u126 Z3291 126)⟩,⟨⟨(R u70 Z674 70),Z4120,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1670 65),Z2411,Z3517⟩,⟨Z889,Z1847,Z2632,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1905,(R u52 Z2660 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3966,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z2148,(R (R Z2907 u116 116) u118 118)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4043,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1482 32),(R Z2326 u125 125),Z3341⟩,⟨⟨(R u71 Z730 71),Z4143,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1722,Z2439,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1011,(R u7 Z1965 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3984,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1269,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4078,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u27 Z1535 27) 32),Z2360,Z3390⟩,⟨⟨(R u1 Z798 1),Z4164,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1754,Z2482,Z3652⟩⟩,⟨⟨⟨Z188,Z3927,Z188,Z188⟩,(R u6 Z1069 6),Z2005,Z2817⟩,⟨⟨Z443,Z4004,Z443,Z443⟩,(R Z1321 u122 122),Z2255,(R u61 Z3226 61)⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,(R (R Z1585 u91 91) u96 96),Z2385,Z3443⟩,⟨Z860,Z1795,Z2541,Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3946,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u121 Z2093 121),Z2846⟩,⟨⟨(R u27 Z480 27),Z4024,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1449 u25 25),Z2271,Z3296⟩,⟨⟨Z686,Z4125,Z686,Z686⟩,(R u65 Z1679 65),Z2416,Z3547⟩,⟨Z896,(R Z1851 u116 116),(R Z2643 u116 116),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u54 (R u6 Z1921 6) 54),(R u52 Z2664 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3970,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1186,Z2158,(R (R Z2911 u116 116) u118 118)⟩,⟨⟨Z561,Z4049,Z561,Z561⟩,(R u32 Z1492 32),Z2330,Z3355⟩,⟨⟨Z746,Z4148,Z746,Z746⟩,Z1730,(R (R Z2458 u44 44) u64 64),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R u7 Z1977 7),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z409 65),Z3992,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1295 u28 28) u58 58),Z2203,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z609,Z4082,Z609,Z609⟩,(R u32 (R u27 Z1539 27) 32),(R u126 Z2365 126),Z3415⟩,⟨(R u65 Z826 65),Z1769,Z2486,Z3690⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3931,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u54 (R u6 Z1076 6) 54),Z2022,Z2833⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2259,Z3246⟩,⟨⟨(R u6 Z651 6),Z4112,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2389,Z3473⟩,⟨Z873,(R Z1821 u44 44),(R (R Z2590 u116 116) u118 118),Z3756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3952,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1132,(R u121 Z2102 121),Z2855⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,Z1459,Z2276,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z695 7),Z4129,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1685 65),Z2421,Z3564⟩,⟨(R u27 Z903 27),Z1880,(R u52 Z2648 52),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z994,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3974,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R Z2167 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,Z1513,Z2336,Z3376⟩,⟨⟨(R u32 Z758 32),Z4153,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1741,Z2464,Z3623⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,(R u71 Z1993 71),(R (R u54 Z2777 54) u62 62)⟩,⟨⟨Z421,Z3996,Z421,Z421⟩,Z1300,(R Z2220 u123 123),(R u126 Z3200 126)⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,(R u32 Z1544 32),(R u126 Z2369 126),Z3425⟩,⟨(R u65 Z835 65),Z1775,(R u121 Z2522 121),Z3710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3937,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z2043,Z2837⟩,⟨⟨Z463,Z4014,Z463,Z463⟩,Z1416,Z2263,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4116,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1644 1),Z2399,Z3495⟩,⟨Z880,Z1830,Z2594,Z3761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3958,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R u121 Z2109 121),Z2859⟩,⟨⟨(R Z521 u91 91),Z4034,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1468,Z2306,Z3319⟩,⟨⟨(R u71 Z714 71),Z4134,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1696,Z2427,Z3572⟩,⟨(R u27 Z916 27),Z1886,(R u52 Z2652 52),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z945 u91 91),(R Z1900 u69 69),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z311 71),Z3963,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2894⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,(R Z1479 u125 125),Z2317,Z3333⟩,⟨⟨(R u71 Z726 71),Z4140,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1710,Z2433,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1002 u116 116),(R Z1952 u118 118),Z2745⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3981,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1260 121),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R u126 Z1526 126),Z2357,Z3385⟩,⟨⟨(R Z791 u96 96),Z4159,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1746,Z2477,Z3645⟩⟩,⟨⟨⟨Z162,Z3924,Z162,Z162⟩,Z1057,(R u71 Z2002 71),Z2811⟩,⟨⟨Z437,Z4001,Z437,Z437⟩,(R Z1318 u122 122),Z2252,(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z627 u69 69),Z4104,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1581 u91 91) u96 96),Z2382,Z3437⟩,⟨Z850,Z1786,(R u121 Z2531 121),Z3719⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3943,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,Z2061,Z2843⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,(R (R Z1424 u91 91) u96 96),Z2268,(R u126 Z3292 126)⟩,⟨⟨(R u70 Z676 70),Z4122,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1673 65),Z2412,Z3540⟩,⟨Z892,(R Z1848 u116 116),Z2636,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R u6 Z1912 6),(R u52 Z2661 52)⟩,⟨⟨Z315,Z3967,Z315,Z315⟩,(R u32 Z1172 32),Z2150,(R (R Z2908 u116 116) u118 118)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4044,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1483 32),(R Z2327 u125 125),Z3351⟩,⟨⟨(R u71 Z732 71),Z4144,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1724,Z2444,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u7 Z1967 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z403 65),Z3987,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1536 32),(R u126 Z2361 126),Z3410⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4166,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1757,Z2483,Z3656⟩⟩,⟨⟨⟨Z189,Z3928,Z189,Z189⟩,(R u6 Z1071 6),Z2011,Z2823⟩,⟨⟨Z450,Z4005,Z450,Z450⟩,(R u27 Z1339 27),Z2256,(R u61 Z3227 61)⟩,⟨⟨(R u6 Z644 6),Z4108,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1590 32),Z2386,Z3446⟩,⟨Z863,Z1798,Z2577,Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3947,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u121 Z2096 121),Z2847⟩,⟨⟨(R u27 Z484 27),Z4025,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1455,Z2272,Z3298⟩,⟨⟨(R u7 Z688 7),Z4126,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1681 65),Z2418,Z3548⟩,⟨Z897,Z1852,(R (R Z2644 u116 116) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R u54 (R u6 Z1924 6) 54),(R u52 Z2665 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3971,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1190,Z2161,(R u121 Z2942 121)⟩,⟨⟨Z562,Z4051,Z562,Z562⟩,(R u32 Z1493 32),Z2331,Z3372⟩,⟨⟨(R u32 Z749 32),Z4149,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1731,(R (R Z2460 u44 44) u64 64),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u7 Z1978 7),(R u54 Z2760 54)⟩,⟨⟨(R u65 Z411 65),Z3993,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1296,Z2214,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z610,Z4083,Z610,Z610⟩,(R u32 (R u27 Z1540 27) 32),Z2366,Z3417⟩,⟨(R u65 Z828 65),Z1772,Z2487,Z3696⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3932,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u54 (R u6 Z1077 6) 54),Z2025,Z2834⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2260,Z3247⟩,⟨⟨(R u6 Z653 6),Z4113,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2390,Z3477⟩,⟨Z875,Z1826,(R (R Z2591 u116 116) u122 122),Z3758⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3955,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u121 Z2104 121),Z2856⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,Z1460,(R Z2298 u41 41),(R Z3315 u96 96)⟩,⟨⟨(R u7 Z703 7),Z4131,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1687,Z2422,Z3566⟩,⟨(R u27 Z907 27),Z1881,(R u52 Z2649 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,(R u70 Z1940 70),(R u61 (R u54 Z2709 54) 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1213 u96 96),(R Z2168 u122 122),Z3052⟩,⟨⟨Z569,Z4055,Z569,Z569⟩,(R u126 Z1514 126),Z2340,Z3378⟩,⟨⟨Z761,Z4154,Z761,Z761⟩,Z1742,Z2467,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,(R u71 Z1994 71),(R (R u54 Z2778 54) u62 62)⟩,⟨⟨Z424,Z3997,Z424,Z424⟩,Z1301,(R Z2221 u123 123),(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z618,Z4087,Z618,Z618⟩,(R u27 Z1547 27),(R u126 Z2371 126),Z3427⟩,⟨(R u65 Z837 65),Z1777,(R u121 Z2523 121),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3938,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1095 70),Z2045,Z2838⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,Z1417,Z2264,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4117,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1647 1),Z2401,Z3500⟩,⟨Z882,Z1836,(R u52 Z2604 52),Z3762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3959,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z2112,(R u54 Z2862 54)⟩,⟨⟨(R Z524 u91 91),Z4036,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1471,Z2307,Z3320⟩,⟨⟨(R u71 Z717 71),Z4135,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1698,Z2429,Z3574⟩,⟨Z921,Z1889,(R u52 Z2653 52),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3867,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z948 u91 91),(R Z1901 u69 69),(R u52 Z2658 52)⟩,⟨⟨(R u71 Z312 71),Z3964,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R (R Z2143 u44 44) u58 58),Z2905⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4041,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1480 u125 125),(R Z2323 u125 125),Z3337⟩,⟨⟨(R u71 Z727 71),Z4141,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1716,Z2434,Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1003 u116 116),Z1958,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3982,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1261 121),(R (R Z2192 u41 41) u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,(R Z1528 u96 96),(R u126 Z2358 126),Z3386⟩,⟨⟨Z792,Z4161,Z792,Z792⟩,Z1748,Z2478,Z3647⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,(R u6 Z1060 6),(R u71 Z2003 71),Z2814⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R Z1319 u122 122),Z2253,(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩,⟨⟨(R Z628 u69 69),Z4105,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1582 u91 91) u96 96),Z2383,Z3439⟩,⟨Z854,Z1789,(R u121 Z2532 121),Z3721⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3944,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),Z2062,Z2844⟩,⟨⟨Z474,Z4022,Z474,Z474⟩,(R (R Z1426 u91 91) u96 96),Z2269,(R u126 Z3293 126)⟩,⟨⟨(R u70 Z677 70),Z4123,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1675 65),Z2413,Z3545⟩,⟨Z894,(R Z1849 u116 116),(R (R Z2641 u116 116) u123 123),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,(R u6 Z1918 6),(R u52 Z2662 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1178 32),Z2154,(R Z2909 u118 118)⟩,⟨⟨Z556,Z4045,Z556,Z556⟩,(R u32 Z1484 32),(R Z2328 u125 125),Z3352⟩,⟨⟨Z735,Z4146,Z735,Z735⟩,Z1725,(R (R Z2456 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3988,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R Z2196 u41 41) u59 59),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z604 u5 5),Z4080,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1537 32),Z2362,Z3412⟩,⟨(R u65 Z821 65),Z1760,Z2484,Z3661⟩⟩,⟨⟨⟨Z190,Z3929,Z190,Z190⟩,(R u54 (R u6 Z1073 6) 54),Z2016,Z2824⟩,⟨⟨Z451,Z4006,Z451,Z451⟩,(R (R u27 (R Z1343 u25 25) 27) u28 28),Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4109,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1601 32),Z2387,Z3470⟩,⟨Z868,Z1799,(R (R (R Z2588 u116 116) u118 118) u122 122),Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3948,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),(R u121 Z2098 121),Z2849⟩,⟨⟨(R u27 Z490 27),Z4026,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1456,Z2274,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z691 7),Z4127,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u65 Z1682 65),Z2419,Z3550⟩,⟨Z898,(R Z1875 u5 5),(R (R Z2645 u116 116) u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R u54 (R u6 Z1925 6) 54),(R u52 Z2666 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3972,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z563,Z4052,Z563,Z563⟩,(R Z1506 u62 62),Z2333,Z3373⟩,⟨⟨(R u32 Z751 32),Z4150,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1733,(R (R Z2461 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R u71 Z1988 71),(R u54 Z2765 54)⟩,⟨⟨(R u65 Z412 65),Z3994,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1297,(R Z2217 u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z612,Z4084,Z612,Z612⟩,(R u32 (R u27 Z1541 27) 32),(R u126 Z2367 126),Z3420⟩,⟨(R u65 Z830 65),Z1773,(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3933,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z2028,Z2835⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2261,Z3257⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2392,Z3479⟩,⟨Z876,Z1827,(R (R Z2592 u118 118) u122 122),Z3759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3956,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u121 Z2106 121),Z2857⟩,⟨⟨Z507,Z4031,Z507,Z507⟩,Z1462,Z2303,Z3317⟩,⟨⟨(R u7 Z704 7),Z4132,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1693,Z2424,Z3569⟩,⟨(R u27 Z909 27),Z1883,(R u52 Z2650 52),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R Z999 u116 116),(R u70 Z1944 70),Z2738⟩,⟨⟨Z368,Z3978,Z368,Z368⟩,(R u121 Z1249 121),(R Z2169 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,(R u126 Z1516 126),Z2342,Z3380⟩,⟨⟨Z772,Z4155,Z772,Z772⟩,Z1743,Z2468,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,(R u71 Z1997 71),Z2806⟩,⟨⟨Z431,Z3998,Z431,Z431⟩,Z1307,(R Z2222 u123 123),(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,(R u27 Z1552 27),(R u126 Z2372 126),Z3432⟩,⟨Z840,Z1778,(R u121 Z2525 121),Z3715⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),Z2049,Z2839⟩,⟨⟨Z468,Z4016,Z468,Z468⟩,Z1421,Z2265,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4118,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1653 1),Z2409,Z3501⟩,⟨Z884,Z1840,Z2613,Z3763⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3960,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2117,(R u54 Z2863 54)⟩,⟨⟨(R Z525 u91 91),Z4037,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1476 u125 125),Z2309,Z3321⟩,⟨⟨(R u71 Z720 71),Z4136,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1701,Z2430,Z3575⟩,⟨Z928,Z1890,(R u52 Z2654 52),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
