import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 15033171975) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 123710025195735)) (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 14227767336) (lf 3154468903) (lf 3154468903)) (lf 119860459299010) (lf 128108474179749)) (node (node (lf 118208171532435) (lf 3539291) (lf 118208171532435) (lf 118208171532435)) (node (lf 1396149973036613654) (lf 117661971955796) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5704933395) (lf 139104127590573)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401697964) (lf 12765570287405265141786) (lf 16913219770))) (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 10920688686960707141640) (lf 12080021521) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182403) (lf 53332555735073)) (node (node (lf 1450129) (lf 3277119) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 123157382692916) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 125358956118106) (lf 136351858475188) (lf 136351858475188)) (lf 1531274456545656852) (lf 131957436235982)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 68725718605853) (lf 7449862207))) (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 102266259734699) (lf 15033171985) (lf 102266259734699) (lf 102266259734699)) (lf 98531217785703672605851654) (lf 123709890961569)) (node (node (lf 15944596496403) (lf 3490121) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 136355080093924)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834533905444192282) (lf 138553901154406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1540278906820018198) (lf 132507057660081)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 141300197744825) (lf 121510733455565) (lf 1157563659344281824))) (node (node (node (lf 1679505) (lf 3260715) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 1572888) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154248) (lf 6913024067)) (node (node (lf 954848892909928580) (lf 3375445) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 14631305306) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 1630363544824922154)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 106115557187757) (lf 123159866687700) (lf 3080313)) (node (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933327044768) (lf 1826911) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 3490067) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 15435874311) (lf 56628540203047) (lf 56628540203047)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 15301640232) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 127558718357668)) (node (node (lf 963857191810515078) (lf 3342685) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107859607) (lf 126458065109076) (lf 101717107859607) (lf 101717107859607)) (lf 6107586627) (lf 1135039063399170220)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 14967070875) (lf 208915598770236))) (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 1333091880732508168) (lf 12482723857) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1026937276495052932) (lf 1585320401323032608)) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 136351522422836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14832738501) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3539301) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399019) (lf 138553095848026) (lf 34638710399019) (lf 34638710399019)) (lf 121510330671253) (lf 132507192107241)) (node (node (lf 53328528777241) (lf 1572997) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309471) (lf 68725987057741) (lf 210014103650366))) (node (node (node (lf 79791760533807327459983364) (lf 3211559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 123709622460577)) (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 7449976907)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 3422904355) (lf 1966213) (lf 3422904355) (lf 3422904355)) (lf 106115557171377) (lf 139103322218709) (lf 3162371))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 14630469656) (lf 11879686309) (lf 11879686309)) (lf 5167996995) (lf 1876069)) (node (node (lf 17044108140563) (lf 3490133) (lf 17044108140563) (lf 17044108140563)) (node (lf 103366442524820) (lf 1966272) (lf 103366442524820) (lf 103366442524820)) (lf 12396644407632502259728) (lf 7315693613)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 1794139) (lf 141303956185305)) (node (node (lf 88255274414894044026257412) (lf 12482723847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033730115) (lf 6510338135) (lf 3178761)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 1008928926708973726)) (node (node (lf 1695919) (lf 3473723) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 16912449576) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 61029808365639)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (node (lf 101167352037526) (lf 119861129461846) (lf 101167352037526) (lf 101167352037526)) (lf 51132995625029) (lf 7449927759)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 4228341815) (lf 53332555817045) (lf 17249050861))) (node (node (node (lf 1220741) (lf 3522847) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 589841) (lf 3959808043) (lf 3959808043)) (lf 43435608825923) (lf 123710025212065)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 12214403126) (lf 864788446912544912) (lf 864788446912544912)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 10404369013426501156891) (lf 3457383) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 34638576115755) (lf 136354475212896) (lf 34638576115755) (lf 34638576115755)) (lf 120960574849172) (lf 132507192074449)) (node (node (lf 123708011454623) (lf 14228168788) (lf 123708011454623) (lf 123708011454623)) (lf 864796144030826654) (lf 105180088500219139439820828) (lf 141304224751809))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 1035945575395639430) (lf 9445746397716005126304)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 7315480619)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 122060287959190) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 16912523388) (lf 11476983971) (lf 11476983971)) (lf 141300197728433) (lf 139103053717709) (lf 3227907))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 1966104) (lf 15906218149) (lf 15906218149)) (lf 6107521091) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3424599) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 14362001480) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 51133398278171) (lf 140754200363224)) (node (node (lf 125906229502117) (lf 589831) (lf 125906229502117) (lf 125906229502117)) (lf 5570617411) (lf 52232909938767) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 196625) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926681115941660810297348) (lf 1843297)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 12080185396) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 1261025489527685140) (lf 3440993) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136901614297269) (lf 16107880534) (lf 136901614297269) (lf 136901614297269)) (lf 1531274456545771588) (lf 7449927759)) (node (node (lf 12819095707) (lf 1089576) (lf 12819095707) (lf 12819095707)) (lf 4228309023) (lf 51133398294605) (lf 16980353213))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 14362001425) (lf 102816082665643) (lf 102816082665643)) (lf 56630151028807) (lf 141302345490641)) (node (node (lf 10403094675) (lf 3375433) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 123157516910646) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051498) (lf 136354743648356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 52232641470487) (lf 132507057856721)) (node (node (lf 1008911880453079184) (lf 14630821978) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115691421857) (lf 123709890978005) (lf 141303956250849))) (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 327704) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154308) (lf 827491)) (node (node (lf 117108525670547) (lf 3195219) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 138550948364346) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714439) (lf 1630363545496207434)) (node (node (lf 4093878293) (lf 3424633) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 123709622509781) (lf 679987)) (node (node (lf 55528088969251) (lf 196615) (lf 55528088969251) (lf 55528088969251)) (lf 7121298999747529801888) (lf 9298167940976811344028) (lf 3326211))) (node (node (node (lf 647175) (lf 3473717) (lf 647175) (lf 647175)) (node (lf 3288719403) (lf 12214255656) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 84022336846697872777953286) (lf 3359067) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 15435874376) (lf 34638307581975) (lf 34638307581975)) (lf 1080987069898653840) (lf 132507057823917)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 139101174472861) (lf 12765570287955625001034) (lf 1153058409375531192)) (node (node (lf 1026919682631049348) (lf 14362001415) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13356277955) (lf 6376087583) (lf 3162383))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 15033491552) (lf 56628003282983) (lf 56628003282983)) (lf 42336097181763) (lf 123710025195727)) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 14362001448) (lf 4228243499) (lf 4228243499)) (lf 119860593516738) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 3178845) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 119860995244116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107619411) (lf 1135039063399366860)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401697948) (lf 14967087323) (lf 2072701))) (node (node (node (lf 1597603) (lf 3490073) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 12080783412) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 125908377247941) (lf 1585320401457348688)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 125356405981236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 32437539397651) (lf 3424613) (lf 32437539397651) (lf 32437539397651)) (node (lf 136352328261814) (lf 126458467762266) (lf 136352328261814) (lf 136352328261814)) (lf 121510599237829) (lf 131957436235950)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 53332555767885) (lf 25636487262))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 15033573472) (lf 102266125508770) (lf 102266125508770)) (lf 98531217821735768159698950) (lf 141302345474257)) (node (node (lf 29138736029715) (lf 3539273) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405331) (lf 138550679928886) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 136355549880550)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 16644964472) (lf 12819341499) (lf 12819341499)) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 6644080675) (lf 15435874309) (lf 6644080675) (lf 6644080675)) (lf 106115691323553) (lf 139103053766869) (lf 1157563659344281792))) (node (node (node (lf 1286277) (lf 3309867) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 589848) (lf 11611234469) (lf 11611234469)) (lf 1477224663142137864) (lf 6913024035)) (node (node (lf 954862087049461892) (lf 3391829) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 15033958496) (lf 101716973625493) (lf 101716973625493)) (lf 53331750395977) (lf 1941613)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 106115557187741) (lf 136354006221012) (lf 3080313)) (node (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 9445602263833815416992) (lf 53332690034775) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3522835) (lf 548871) (lf 548871)) (node (lf 88859811120685952419553286) (lf 15436144742) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 15435874344) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 129757741613220)) (node (node (lf 963870385950048390) (lf 3162463) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 16107864148) (lf 105015642742935) (lf 105015642742935)) (lf 6107586579) (lf 1135037413527748780)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 14698504347) (lf 208915598639164))) (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (node (lf 1333091880732491784) (lf 12483436602) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8412670172895966150788) (lf 123710025212121)) (node (node (lf 3422724115) (lf 3195205) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (lf 15906480325) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3359079) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 125359358771296) (lf 34638710399003) (lf 34638710399003)) (lf 120960776315076) (lf 141303419363565)) (node (node (lf 10625473221738958618640) (lf 589829) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 864796144299327662) (lf 68725987057693) (lf 210014103650366))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 9445746397716005191888)) (node (node (lf 46731190542357) (lf 3457357) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 117660227125306) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 7449976875)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 119311441649815) (lf 9445818464107210014896)) (node (node (lf 87650737709102135901454371) (lf 16643981317) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557171361) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 15033171992) (lf 12685025453) (lf 12685025453)) (lf 6107537483) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3539285) (lf 30238247673875) (lf 30238247673875)) (node (lf 101167217803412) (lf 16644571256) (lf 101167217803412) (lf 101167217803412)) (lf 123709085573325) (lf 8389501005)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 52233044189259) (lf 141303956185273)) (node (node (lf 99517413499043) (lf 12483354682) (lf 99517413499043) (lf 99517413499043)) (lf 5570601027) (lf 53332690001951) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 16644104312) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 927837191354318982) (lf 3506491) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 100067638165556) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 18143619751945) (lf 3342687) (lf 18143619751945) (lf 18143619751945)) (node (lf 855785096552431766) (lf 123159664394326) (lf 855785096552431766) (lf 855785096552431766)) (lf 51132995624981) (lf 7449927727)) (node (node (lf 12819112095) (lf 196613) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 53332555817037) (lf 17249050845))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 1187912) (lf 3959775267) (lf 3959775267)) (lf 47833655337027) (lf 123710025179345)) (node (node (lf 3422773267) (lf 3227975) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3506535) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115739) (lf 138553498501216) (lf 34638576115739) (lf 34638576115739)) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 123708011454621) (lf 14362001413) (lf 123708011454621) (lf 123708011454621)) (lf 860289795624386718) (lf 105181121531399715726983196) (lf 141304224686305))) (node (node (node (lf 237573) (lf 3408169) (lf 237573) (lf 237573)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 83418980732527781374738436) (lf 3244369) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464594523139899412) (lf 126456320278586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 7449894987)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 118761685827734) (lf 9445818463007429755056)) (node (node (lf 93469629776035) (lf 1187847) (lf 93469629776035) (lf 93469629776035)) (lf 141300197728417) (lf 139103053717661) (lf 3252619))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 16643981336) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 1603340847750594628)) (node (node (lf 47832447000599) (lf 3473751) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 14630469704) (lf 34638307680295) (lf 34638307680295)) (lf 1008921229322190992) (lf 13429788191944442740780)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 106115557138589) (lf 52232909905995) (lf 140754200363192)) (node (node (lf 810742502000967812) (lf 1105992) (lf 810742502000967812) (lf 810742502000967812)) (lf 6644359235) (lf 6376087639) (lf 3260685)))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 1187864) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 97926681115943859833552900) (lf 53332690051153)) (node (node (lf 401425) (lf 3162431) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114947140) (lf 1612345298024710182)) (node (node (lf 1261021641035644936) (lf 3490145) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184567) (lf 136353804124246) (lf 136902151184567) (lf 136902151184567)) (lf 1531274456545771540) (lf 7449927727)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 11732412989545260630046) (lf 68725718605909) (lf 141304224653533))) (node (node (node (lf 188423) (lf 3391779) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 14362484822) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 125356540198966) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 3441003) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834534455804051482) (lf 138553766936676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 1008911880453062800) (lf 15033171973) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 141300197744829) (lf 123709890977997) (lf 141303956250817))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 12080021528) (lf 7315365933) (lf 7315365933)) (lf 12101424440460528091144) (lf 6778806339)) (node (node (lf 117110136283283) (lf 3227987) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 1572936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 1630363545496207402)) (node (node (lf 6241361941) (lf 3449251) (lf 6241361941) (lf 6241361941)) (lf 11658617006051033448476) (lf 136903762043093) (lf 203416228479026)) (node (node (lf 55528894275619) (lf 1105944) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933595545776) (lf 9298167940976811278492) (lf 3350935))) (node (node (node (lf 647199) (lf 3506485) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 12482723880) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 1603340847750348836)) (node (node (lf 84023517438318590189256710) (lf 3391835) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396149973036711974) (lf 1966152) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 5839167571) (lf 139104396091597)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 139100905971885) (lf 12765570287955625000986) (lf 2072795)) (node (node (lf 1368103) (lf 14362402902) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 6376054863) (lf 3211535))))) (node (node (node (node (node (lf 548869) (lf 3391763) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 15301640199) (lf 56628540153895) (lf 56628540153895)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 14630469672) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 129757943210180)) (node (node (lf 118209782210711) (lf 3195229) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (lf 5839151171) (lf 1135039063399366828)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401632412) (lf 14832853147) (lf 68726792364093))) (node (node (node (lf 873787397950718084) (lf 3522841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 12214255633) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 954875284410613892) (lf 1585320401457348640)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261812) (lf 16107913306) (lf 136352328261812) (lf 136352328261812)) (lf 121510599237781) (lf 131957436039342)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 68725987057749) (lf 25636487230))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (node (lf 102266259726498) (lf 15301640209) (lf 102266259726498) (lf 102266259726498)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840803) (lf 12886425658) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 136355549880548)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325099) (lf 16913399932) (lf 12819325099) (lf 12819325099)) (lf 12617996332616565440534) (lf 141303419314353)) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (lf 141300197744817) (lf 121510733455517) (lf 1157563659344150720))) (node (node (node (lf 1417349) (lf 3522861) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 14227767320) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 811075)) (node (node (lf 954862087519248516) (lf 3424597) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915996881045) (lf 15302393956) (lf 103915996881045) (lf 103915996881045)) (lf 12396576851988690042896) (lf 8389501029)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 139101174472891) (lf 136354476007638) (lf 3080313)) (node (node (lf 88253503491431971867082756) (lf 12214255623) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1597507) (lf 53332690034767) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1966087) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 91277957943850287122169894) (lf 1966120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497035) (lf 1062977070777794724)) (node (node (lf 963870386419851398) (lf 3244383) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104465954168998) (lf 136353669906516) (lf 104465954168998) (lf 104465954168998)) (lf 102157552558725185994768402) (lf 1957999)) (node (node (lf 86441664369572614550798358) (lf 1187845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1572881) (lf 1400875) (lf 1400875)) (lf 1026937276964839556) (lf 123710025212113)) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607919) (lf 102266795671606) (lf 132504104607919) (lf 132504104607919)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 3408231) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064487963) (lf 126458870415456) (lf 33539064487963) (lf 33539064487963)) (lf 120960776315028) (lf 132507192107217)) (node (node (lf 10625756950164884652048) (lf 1089608) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 864796144299327646) (lf 68725718556749) (lf 141304224751857))) (node (node (node (lf 237585) (lf 3260711) (lf 237585) (lf 237585)) (node (lf 4094009387) (lf 1966097) (lf 4094009387) (lf 4094009387)) (lf 963883583311200390) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 7315677259)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (lf 33539064504365) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (lf 141300197728441) (lf 139103322218701) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3244337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 15301640216) (lf 15906250925) (lf 15906250925)) (lf 5302214723) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3359063) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366241058964) (lf 16913006716) (lf 103366241058964) (lf 103366241058964)) (lf 132505178595533) (lf 8389500973)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 52233044189211) (lf 141303956054201)) (node (node (lf 125905692565667) (lf 1572871) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 6510338127) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 1008928926440472734)) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 1612349146651181126)) (node (node (lf 10330320810210796666888) (lf 3375457) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 104465886920854) (lf 125358687682646) (lf 104465886920854) (lf 104465886920854)) (lf 46734814781461) (lf 909391)) (node (node (lf 14966595743) (lf 1089560) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 68725987057755) (lf 16980484317))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 141302345490649)) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080969475564880016) (lf 117659958689846) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (lf 1761367) (lf 132507191877809)) (node (node (lf 864779649745649808) (lf 14362386518) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691421881) (lf 105181121531399715726917660) (lf 141304224686273))) (node (node (node (lf 368645) (lf 3424553) (lf 368645) (lf 368645)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 40136939708425) (lf 9445746396616225063072)) (node (node (lf 83418980840616371454885892) (lf 3342673) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387141674136125476) (lf 16107651130) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714443) (lf 7449894955)) (node (node (lf 4093911069) (lf 3375481) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 999917878962077846) (lf 811091)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 106115288670369) (lf 9298167940976811344076) (lf 3260675))) (node (node (node (lf 253959) (lf 3391797) (lf 253959) (lf 253959)) (node (lf 8707709976289488486564) (lf 16912449560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 47832446984211) (lf 3490135) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680279) (lf 15033172040) (lf 34638307680279) (lf 34638307680279)) (lf 1080978823360118928) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472885) (lf 52232909905947) (lf 140754200232120)) (node (node (lf 1026915284114751620) (lf 14227767303) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6644392003) (lf 52232909938719) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 327697) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 663569) (lf 3211583) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 1261025489527685128) (lf 3514795) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136902151184565) (lf 138552827412566) (lf 136902151184565) (lf 136902151184565)) (lf 1531270608053633044) (lf 132507192058063)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 51133398294557) (lf 139104127525053))) (node (node (node (lf 319495) (lf 3457315) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 123709890961617)) (node (node (lf 84672462880915) (lf 3424585) (lf 84672462880915) (lf 84672462880915)) (node (lf 3557187603) (lf 126456051843126) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 1117024664621465828)) (node (node (lf 102815008776339) (lf 3457387) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584834534455803985946) (lf 16108011622) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540282755446358086) (lf 141303419347153)) (node (node (lf 1335331) (lf 15033475168) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 139103322218715) (lf 141303956119745))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 90673421238059478307651620) (lf 12214255640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101424440460528091144) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3277139) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674136010772) (lf 14228652116) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8781650092566125297862) (lf 1630363545496010794)) (node (node (lf 6241624093) (lf 3473785) (lf 6241624093) (lf 6241624093)) (lf 11658900734477227884572) (lf 136904298930391) (lf 2039929)) (node (node (lf 29140078370853) (lf 327687) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545760) (lf 9298154428528259072156) (lf 3416479))) (node (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1572904) (lf 4228259887) (lf 4228259887)) (lf 113263389532354) (lf 130307766132933)) (node (node (lf 84023517546408279781031942) (lf 3440987) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973036711958) (lf 16643981384) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 6107603027) (lf 139104396091565)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 139100905971869) (lf 12765570287955624935450) (lf 2072763)) (node (node (lf 30239321546787) (lf 14630469639) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 6376054815) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3424531) (lf 155655) (lf 155655)) (node (lf 56628540137507) (lf 15301927012) (lf 56628540137507) (lf 56628540137507)) (lf 55530236715075) (lf 123710025162959)) (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 15033172008) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 129757943210148)) (node (node (lf 819742003734659206) (lf 3277149) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 125358553464916) (lf 105015777091735) (lf 105015777091735)) (lf 5839151123) (lf 1080994217999302828)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 9298010295745849426076) (lf 14967070923) (lf 208915598770268))) (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 1333088032240467976) (lf 12215001142) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1026932878448541828) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3424579) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 16107601972) (lf 26941189365801) (lf 26941189365801)) (lf 15906513101) (lf 131407143297191)) (node (node (lf 32437673615379) (lf 3506533) (lf 32437673615379) (lf 32437673615379)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 131407076245678)) (node (node (lf 53328528793625) (lf 1572869) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309487) (lf 53332555767837) (lf 25636356158))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 141302345441489)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 12482838586) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 7449976931)) (node (node (lf 981886983952621714) (lf 3359091) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 138555109113976) (lf 12819325083) (lf 12819325083)) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 3422871587) (lf 1966085) (lf 3422871587) (lf 3422871587)) (lf 141300197744801) (lf 123709890928845) (lf 1157563658807279808))) (node (node (node (lf 1417373) (lf 3457327) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 14362001432) (lf 15906218155) (lf 15906218155)) (lf 5302231115) (lf 811043)) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 15436611686) (lf 103366442524836) (lf 103366442524836)) (lf 12396644407632502292496) (lf 7315693645)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 136354476007636) (lf 3080313)) (node (node (lf 88255274378863047984037892) (lf 12214919222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 6510338139) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 3227925) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 1966215) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 1008928926708973774)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 16643981352) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 1892455)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465954168982) (lf 138552693194836) (lf 104465954168982) (lf 104465954168982)) (lf 1744981) (lf 909415)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 565253) (lf 3522845) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1573009) (lf 3959791659) (lf 3959791659)) (lf 1630279) (lf 141302345490653)) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 12886392886) (lf 132504104607917) (lf 132504104607917)) (lf 8707854109071898132676) (lf 127558852591782)) (node (node (lf 10404368998033204142098) (lf 3424615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064422427) (lf 16107962464) (lf 33539064422427) (lf 33539064422427)) (lf 118761551593620) (lf 132507192107185)) (node (node (lf 123705863954589) (lf 14227767301) (lf 123705863954589) (lf 123705863954589)) (lf 864796144299262110) (lf 68725718556701) (lf 141304224751841))) (node (node (node (lf 368657) (lf 3309863) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 1966225) (lf 7315234859) (lf 7315234859)) (lf 1035941177349128326) (lf 9445746397716005191840)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (lf 16040730831) (lf 7315677227)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (lf 33539064504349) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 106115557105825) (lf 139103322218653) (lf 3219847))) (node (node (node (lf 253969) (lf 3260721) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 15435874328) (lf 12684992677) (lf 12684992677)) (lf 6107553867) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3408215) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163456660) (lf 14227767368) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353743) (lf 68726792429645)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 51133398278219) (lf 136904835801273)) (node (node (lf 125906229436579) (lf 1572999) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 6510338079) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3227927) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 16912539772) (lf 819750800901554310) (lf 819750800901554310)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 12886376500) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 1612349146651181094)) (node (node (lf 10330320810210796666888) (lf 3408225) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106115288719541) (lf 126458199326806) (lf 106115288719541) (lf 106115288719541)) (lf 51132995510293) (lf 909359)) (node (node (lf 10671579287) (lf 327685) (lf 10671579287) (lf 10671579287)) (lf 4228309039) (lf 53332555816989) (lf 16980484285))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 14228267092) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 123710025179297)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 16107995236) (lf 32439015923739) (lf 32439015923739)) (lf 52232641470535) (lf 141303419347177)) (node (node (lf 1008894837821505680) (lf 14630469637) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691421873) (lf 105181121517887267174711324) (lf 141304224555201))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 44535120453641) (lf 6913040483)) (node (node (lf 99516339626131) (lf 3162451) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387141674136125460) (lf 136351925076026) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966972615) (lf 6644391979)) (node (node (lf 6241394717) (lf 3408249) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 122060220711062) (lf 811059)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 141300197695649) (lf 8265136760400524181660) (lf 3285391))) (node (node (node (lf 385031) (lf 3424565) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 12080021544) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 47832447049751) (lf 3539287) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 15301640264) (lf 30239992635415) (lf 30239992635415)) (lf 1080987069898670224) (lf 132507057823949)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 50033349713947) (lf 136904768684216)) (node (node (lf 1026919682161262724) (lf 14228185172) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 97322144410151951708749891) (lf 6376087631) (lf 3326221)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1187880) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 1319057) (lf 3244351) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 1261025489527668744) (lf 3375461) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565532897460) (lf 123159932829786) (lf 105565532897460) (lf 105565532897460)) (lf 12544200348022960848916) (lf 132507192058031)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 68725718605901) (lf 1153060608667254972))) (node (node (node (lf 581639) (lf 3522851) (lf 581639) (lf 581639)) (node (lf 95669055742114) (lf 14630920282) (lf 95669055742114) (lf 95669055742114)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 16107618358) (lf 3959873587) (lf 3959873587)) (lf 7449731147) (lf 131957033582820)) (node (node (lf 120407194820755) (lf 3506539) (lf 120407194820755) (lf 120407194820755)) (node (lf 11584825526706189451290) (lf 136354877866086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1540282755446358038) (lf 141303419347121)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 106115691389089) (lf 123709890977949) (lf 141303419248833))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 97318390292645) (lf 12482723864) (lf 97318390292645) (lf 97318390292645)) (lf 1477220814650114056) (lf 843875)) (node (node (lf 810733704834072708) (lf 3342675) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 14362869846) (lf 103916265447589) (lf 103916265447589)) (lf 1712209) (lf 1630362445313294378)) (node (node (lf 85837127663781805736280084) (lf 3506553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187765) (lf 136904298930389) (lf 3080313)) (node (node (lf 55528357437477) (lf 1105960) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595480224) (lf 9298167940976408625308) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 589864) (lf 7449485359) (lf 7449485359)) (lf 119860593524939) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 3490139) (lf 100615985488019) (lf 100615985488019)) (node (lf 1396146124410372118) (lf 16912449608) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 5704933443) (lf 139104127590605)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 7084401006900703232156) (lf 12765561280206010400794) (lf 1794235)) (node (node (lf 56627600613411) (lf 14630838362) (lf 56627600613411) (lf 56627600613411)) (lf 111063963566275) (lf 105784551419033653416149022) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x306e18c8c1a97cb00bc0158be49837306c3ba4c5b8ab61dc262ccc591336265c62d89c318c20bec3ab8759134e0c74017802d005600a411388530fba238c490851d0cee26bc4df8c658ab6318e35b877698c300b40148c5f90fe1f9c6254c5d863a1dca62dc02f005a00ac014822710a2214c3f387dd10fe24ac47182fb0eae1d6434d851d085e26bc2ad8552916722cc4d34c59805a00ac15b82d905f62d644394c578fba24b2627c003189d31562f387a698a717842a84c51862e0c3a627c997189b00b4014807d80fa089a5f0cbe110ad312e4288226989318342ab4c479876238a5efcbdf10fd311638686aa98872f6c16a487d8fca21f2001c003132d31062ae8bc6987f2f4c4394c3d97b60b6261dc7dd1873255c3b14c3786ee01b261ac51d18671f8c4744c318f621dd2617c51d185b24944a288e698571474614c2d9184f23a4612c91d10f5308e45d8c2192d6238a60fc2d90cee30765c0887898371ee44e34c198dea1a1a60bc955182b25dc4ba4c0f8cae303a609c69518232ee44aa4c0f805e00b4606c67718172e543b24c0988721a525f8c6570ced2f8e45f8be1928a25725e0c38b0629212e5ef89748faf254c42545f18f620cbe18d8772800b2f8c3b94003865e07ec0c080e700a6262c01680290002260c00280f3133e000c4e587d70456214442987e70fba25d443a8bc1134604b42f88829062a12c43e7838b0ff601fc14487a497832f3445acc07133521be15c82d88faf07ec4cf8be104f62f344cd8053131600044c187d700fe1fec3e78829025a0ae45e28bf110c30ce4426c7e7111517c62f883148faf12c44d3898d130a0c6c18983a50746024a001c02d0052000c43045f1931a26141d483a70125000e13d800501e60604029898b000600044c185f100fe1fe43fd87fd0f961f3c3e988331052212c3b3812f041a25543f388ed12ea140c029898b035a178c29e86930f4517c60c085f117be09ec0c0805500a6262c00088ed17e604bc5e088268be309ec02980030002260c10688490f9e20a43b3812f12aa140c2f887e711da25d4169c53d09861e8a002c32f03f606040738053005a00a4000898305a6267c07e8813102a20643e587cf0fae20a442688b5025a00144e58bcd1336301c43a87dd10a621bc1154c0785722ffe016802b05b12fe618d877490df07ec5e6899b05722f145f887e710de2f861c583130636269a5e2c2a5034a0d2c1a889a7139e0c6c3d883e290df0a940d2888b06720d2c4d3831b11660f8a002c02d005200141018bc510c308ac03ecbe110ad0016017802d005200140018983041a01f413d89ab088608ac22f833710b10b4e197818105ee0be4102820117f221844e589ab00aa262c4c18bc3054a0694016802b10de22e445d87e70fba222c43a8bff06720b4c4d1899b134e22cc1af831d07c52ffe15281a5005a00ac1a589a711660f8c5f1c31d05b2266a5e8c6b70ee122ce3dd89c690c30604100820513562f8c4c5802f005200144c1807f0ffa1f4c45987670886257c2f2c45f066f1f8c460432f83f60a042f28bff040a267c0c08861065e0cdc0738bd0980b10fc29e84c50d292ffe2f2818105022184197833703f6039c5ff8bd1133d300e29e87ab180323c44ad897a97a300b401580290456214c42b87dd0fc221d44ae8bd097ff03cc5fc4bfd863a2fee3dd877297f3262c017802d005200144c1822b10b21f8c46089ab10de117c03f84430ffa254c4594bf78cbe1d6a5fac9ab0876117a5f9c5030be210fc29e4bf1805a00ac439895517a30b4c5e8899a97df0c5c5ea4bed8ece2f644aa4beb885e1a525f4c76717cf25545e9c7e712ea1e922f2c053030200041408bd30bca04ba5f2c4fd0a392f8e43788bf17c31f844ae876497bf1f9c5eec9550ec92f6e3b28b93972621d22f2c861066a01544c58983135617945e1c07f0ff22f063e58869055121be017802917811796029898b005e00a45e1886f0fae20e40d684e10bca118c45c8bd98fce25d43d34bd789fa26ba5eac37507c52f4e14088270f962f125e8cbcd179f1d9c4e54bcd86320c425e5c55d17931ae45e3c7b90ee12f164348bc380aa262c1544bc188be12d4231486180aa014c0018001025a08d4416894310c12efe15c835105a92ef615b820505b21a6c5ddc873177325dc4954bb7882219da5dac6570ce92ece211852705da0dcc5d8c37100d92ebe27e875a975b156c2a84bab8d121a1c25586f900d92ea63448687095610925cfc4d9173d2e9e150871d01252e9647189210a3a19dc05f81d505d92e8e32c86e50db12e864bb8936973f0a840494b9d8cb21b825cdc92b173325dc4284b978a7e29ac0798ab8972b24845c9c96b12ad2e4607b80f517112e3e17d8697171b22145c5c94512612e261038209169f2d3c0084b87817e146a5c2c1d50d152e0e4ae867317031f844924b7f81e60bf25bec4110a312dee10282fa96f32dcc4764b778fba21d416b4b758f9a00425b9c7e711c12dc60f9868a96c300440f18b6096df259441a4b6d8ff62dae02d8b698f9e1fba5b3c7cb018e2d963e4801096c700445b0c05b0f92258c3f64b5f92c61f225aec2fb16b725545acc97710fd2d5e4628963119d2d561c887a496a7104457a4b5188f60ffa5a7c07f0f9a25943fd4b4d8ff601fa5a5c7df12d92d264a3897712a9) (ReplayFast.packedGroup 6 0x331c3d14005925625dc45c4003805200ac073800501e6267c00189a70636334c4d1886f023e0154445899a916713ec615488b8636334c4d182b9005a00ac01482d910e621d43f387dd1116214c64181fb132e0c4c115838b178a0cea02ac00501e6267c07388b3134e0c6c3b98029005a2f340fd8997044e21643f188c100a921be016802b103a20843ee87e110ea215c668886e916b23ac43e82dc800b26cc07388b3174e15742ad89bb135e32441c589a719d2238c47487dd0fc621ec002899f0636334c63c88b5134533a6017802b19dd22763ac851c800b22743b98005063a325a44ec853005a00a444e8c80992f0adc4cd4c918aba26ec2ad89af135600bc01580291922325c29088e111c61f9c3ee897511761e9c2f0861f19d2116a648c02f005600a46784ba7916600b401589a7195e2fe44cd899f056e2e9c17c8c90994b18842314ba797f2267c5d38ca499e3047c40e87dd11c633be2908c978b4a164464b89ce99db0fe42274ceb8e321e8a674c42f0aad339e18c877699cb1bdc0364ce38aa2216e2f08bec8fcb1f9442d485592b62152670c7a7198f305448f432d985e2eda001c003065a331c4e54cdf805e00b45f84cdd83f60c5266dc6fb0dfa05a40364cd98dee1d4a653c6fb194d335e5a588768bcb17944994c9596962392196c0e700063254079832d133d335632b869497eb195c34d405580aa00bc0148bf4865b00a4015811f10421f8442b8cd11336331440e87dd10ea00b44d3831b19a6268c19682d899a70e741874cd1805a00a45e681fb1901333e2f487a6999b32a44294c958006331c64a4ccb89b21d42664c45b1355331e0158029194121be437899a998b00b40158029023e0b7465fcca3103932564e58053030200044c18c9505e203f440a87cf105204bc09689b3000632fa661c29d012533063ef891896e72dcc4ba4cbf805e00ac014811f103a207c3ee87df10ea238c48c8c07133632fc658855d0ab626ec4d785910a4132fe4d387bd0f6226ec4e785e70b2a189265ec6b90ee132ee2fb87150f5532c618c8774992b26cc001899f134e325417c8cb09973208c65bc7e312be1d8a65ac5ed1967189c25cc4b90f4532c6016802b0052047c41087e110ae3202657c31d0ee9328e4b58874992b000c01580291946325417b811f103a208c3ee87e310ea257c5e7889d000b00b40158004995b18042a84cab917632a64b58920994f1bf40364ca5805a00a43ba831d1336265c15b822705f62d644284ca3800606040158029192a047c40d88230fce1f8c4ba895f194626ec029898b0002260c3d387a50bda179c1448c8e99471ef45e74c958006039c64a4ca18ec6047c64fc95f193b24744114c95805e00ac014811f1036207441187e70fba1f8c43f897511c6257c64a4c8d991a26ea34fc70f0d3d326e3ef8958904f258c4134c998f4e13143d24c978ef626da64ac7a705f61d8c2f08759139614745d689ae992715742a84c8f80fe04bc3fd8c8992ca20a25d3c771113b265c102805593861ae44e340038302039c001805501e606945d389bb113a0e2c2f487a712ea1f9c4288c83805a00a46404c7d88ea0ffa44ec9a7133e227412f89ca913b267c4d389bb18fa1d8c4aa87e712ea014c0008c83025a20a43e7889d0bd21e9c3d1828b0735320e4e7876312ae1f7443a802d177e31444cd4c7d9906322c4cd8c7d190b00b40158c3c99071ed44e34ba7934e267c0d280531316000430c81ad10661f2c413812d025e32242f98c8f13961ef45d389cf005a320c6428bbf13352e9e016802b174e266c15c8c9199060b62647c38b17d92e9e3db898d130a0e8c1d28093004e0dd418b83e305ce0c4413481cd03ea0acc10c86f509de1ad45d387489913269c4cf802d005632244e5831b0f7a31e41ee899b0696320c16e4c899912267a646c7bf138d322664489a699170dd418b83dc991300b40158c5113360ae461e4c83805a00a46418874990f00bc0158c7a98fb0ae463e4c85805e00b4015802906321dd42af89af09f614744718c838fba214c640c227132d31fe211806c98fb1df44d14c7b89f6147263cc319061d31de3f08856989f107429547d38e0201b202ac7d30716039c62789a700aa267c12fc31b061d01564d3838b000606940c0812100aa014c4c5802d005600a400082f504bd31d62d2852084bf0e441cb89a3025a209c3e58869132e097c4cd82d910ea1f7442982a90441097e18e835f07b20d24173825f051e31ce0e7823e989f313c4e54c7192ae31be4b5896898db08844cb4c6b8aba31663de87709837305443947d39366313c4e580030302039c0298001130631644cf80fd1026205440b87cb0f9e1f4c419886910521ff40968c1b025d31a62ad877698370154029898b005a00ac01489971836270c4d381ad0bce31a44cd82b905b221cc43a87e70fba25d442987ab044209fc1544c69931a26144c5802d0052260c5e68c51042a0e9404984b1089601fc2a9855b135e2f9447088e30fce1f744ba88530f5609fc1104c1b932e01544c5802d005600a43478c1b1376179c4d38c6913360ae416c887310ea1f9c3ee897510a61eac110871b055131a618d8985004e2f34628829d0432007c0e682e705d60dcc1dd80e118cf156c3ba4c1b805a00ac014855d1836266c15c82d918c321d43ee8853044d)) (q (ReplayFast.packedGroup 6 0x1f8e18b83e28f9319644908969143e078451187c91aea1f8c1a582e1145e0dd452b86e50ce6361c3c747e39436287c0f08a2303aa0bb46b28a531af2287c6ba876512be1f8c41181e1144602fc3f680f31af535ce20786729acf101c219845e9abb14145b24ba588e216023f6c11b008e28ca3e5c77b0c2d1f264718969143e077c0ec81e1144635e44908a371ae2196427d81d513a6263404a805d132235f452b8a1b1ace35cc1768ba501c2102c05280110f921f2c3f6805b0b3a35726b3cd711ace146c2058d689ae70754471892112d2287c0ef81d903c2288c6bc8d7d1ae6295a6beca371ae213ec32c89d3131a025402e89910dca19cc2058a1b1ad2146c2d7805b0fda1f2c3e48011014a0384176834b1b0535e66ba8d65143e07640ef81e112d224840ea86591af228dc6be8a570dca34ec5194d89948636062d287869afb07544908969143e07840ef81d91aca35d46bc8a371436288c471865900ba26446be80bf05c203840528d81148628cc69d84110dc6359c527858f1b0b1ecc3cf4d819ae2274c4c680951b02102c00887c90f961fb402d85a70a3613f46ae4d819ace16446ae4d7d943e07540f08a231ae60bb26bcca1b1476287c5298a231b020c8c2ac8a431466011c32c8d8505da149c2928d7914ae35f43398a4f0dc61ed43cf4d7d881e101c6be4d798cb21b943c38673092a101c6bc4d878b1e10042984d8586960dd452b8d838dca1e226c0ca23062e28ba6bfc2050d3535f64e9898d012a14c405f876712be1f8c411811f1afa06a45b14d7d823603ac6bdca2f062e289a6bcc9d3131a02543b3878712be163c2d587e30a62016c41180bf0fda046c3e587c9145e004418b80eb144d35d650f81e1144625a40ea8d7514ae1b946af87889aef13fc2808b629aeb287c0f08a2303aa0b9c6b9c375145d35c632c86e7082619ca6b3c6590ce6148428c86e71ae1359649086591ace35926b8c4ff1ad135be35c87ad0ee535b608e887f90fe25dc40d4d658ce61b8c3728a571aca293a6b5c0bf05d534c605180a11a6135a64e9898d012a03140658b629acf19c450f81e1144625a40ea8a4f1ace0c745174d678cd2018402f8d670e161e5c1734d6785ce0d2c6b2878914ad359605180a1010a020c3d687531ac71d3c35c87269ac30afc3ad4d5f86960b9a6aec77b147d356e3d18d598e1a1aa25bac54108aa046a3e6c9650f991f3e3e7840b16e92db65b6807e9aaf03cc2a04d5581e60bfa6a9c2b705f9354637086db091a11ca6a7c0c905ad31ee0668c7a9a9b039c2ab4d4b8e9e293a6a4c7ed00b5351e2f086509a8b17843d54d438f6a293a6a0cd2d0f1534fe27d8d3d819a146a69dc4110ce534e651787bf149d34de617867296cb1f2c5b24d3587160d2c1ef4d33887614f2697cd2f12bd34c63718753149d34be619851a9a5b33f44b64d2b819a0b5a694c4111a4f19cc692cc2d0a31348e11782330af615e4092812b08e211ac5b148c5983a19d2215c96311890e0e1fd849d08550e061c18067070134860e6830905d5347e3c589670fce25d45aa4cd989e2336261bc379186d347625384a30d09346e38f82110d5534660d985cf0c9d33e62258cf89a2f04dc2c64d1589521092689c4491a221aa42ab871f0e3a04140494d118046112435486af0e3e085a687cb2b0aba2c52686caf50aba2bc2685c4a90855342638f87509a0f027c0518a3b148615743294d05808e047a681c77b0bce2c9a49bc191033a0f7a2b9c78f12ce1f9c49b89470db215cc3ad4c6d86ea0ba243acc6d10e93406303864a99ff07ec1134cfd99361d7a67dc945117d33e638e86a899ef00b401582b7187933d6371868499e707ec3594cf1988e321a677c391199d33a637289be99c730844ab46b1885e07ec3584cd183f61aaa2f2c5e50d2933260fd831099731f9c476853c99231e1c646cc1512cd320e3f3892b0d353206001899298eb306c3d14c6d92d6214a626c5e9199e2f96600853c979f256c4784b9b9736089a5b7cb790a79262e4bb88ec92172ee448f48c18d721aec409c9c319be26fa029c07f07361ffc4a188a08007204c079899f0006272c07880e700a5215e5b7890480a7269c01580290ec6255c4af87dd0fc621d4411811f00a623044cd40538ec625743f0885712aa1f9c4ba89a700a6262c01680291306314418b838b06221e9c3d28ccf03f617ec0d688330f961fe403f827f18d9222e21d86949027039c00189cb1026222c4cf89a7187621d4460cc0713460e7418a899703f63132445c02d00560adc16c88750fba255c0018bce9027000c4e588c1133e269c073899b136631441c58053131600ac014800113061d8c4aa895d12be1f9c3f087e312ea22fc41187a7023e062444580fd035a204c4b18832897312dc25c48c193362304014802b0006272c4d980e701de269c65c811f034a014c4c5876312aa255c4ae87e70fba1f844ba88e310ae22fc63a87a50f4e131444589bb035a20cc3e5890b0bfe2f944d7855919c531d6016802907160be41c889a306be0f7c1528c6c918323044d94bc5805e00ac63a4ba786be0b9a460c9a7191a00a4015800313961d8c4af87e31046047c4ae87e1117e215c4aa87e712ea039c016888b0f4e0be4640488b805e00a42f0861f0aae10bc664480392261f6e03f87db100521be1a8833a80ab) (ReplayFast.packedGroup 6 0x341c2ac8a53146e177451984fd12ea291c6dd8d3091d323a461282d69b8b100428c4dbb8146028404180850f2a1c946adc7270d6a1d4a698c0a301421e546a54975882223b662385188fbb1e6c51f805d00c2163c28187dd14a6157c51b85dd143628cc6ad8a4708221464470897711da25d42f98dc9149634c46ee8a4e9a631c346dd8a23019a34c26adc7dd14a6018402e879b0abe17745198a1b146e28fc281863f0b1e17cc6ad8a2317aa28ba6adc0cd1b4a3714470897711da25d429e842f0876356c5254bd58142027c18e8bd48fbb28fc2f987dc9c370be434e47fd8ffa01fa609c43b0a8120a6609875e8fbb1e6c51f85030c7e274c04a858f0ec6255c4ac895512d6256c4bb88e311f625244bd88ed0af215ec3d187a70a7a14fc14584c3030e02bc03f87fb12ca20a470d8a370b921f7452b4e1b9b4a053409683330da61d6a70cc6b50d091e6e51f805d00c2175c3cd85da9c2b1c34498c84b0f451e6e52180a301423854529855b146628ec28185e3149e1eb43cd86b90f2a1d4a3cdca4b087614f447988f5128a2474498897f1b721e6c35d8a470cae364270bc5030bc636b270aca430f3b179c67e80a30142027c4bd87a30f4e293c386838b145e1ed43ce4e1380fe1ffc4a1883903553836386874e8f3b1e743a74e0b8dea1d3a701cde705f9246e48e891a9bf7108434286a107fd37de2818dac9be31b8c3434dc786961e2a5ccc3510f152d7e69687868fcf00445af88328fbf1d6c1138b99128d18ae6e3862b1bf61f7c3f38c6714a51f9e6fd8df714ae17842c787dc8fbf37ec7018df714ae18ac2f0858f0fbe294c3eeca4f014602843b0895512ae1f9c3ee897512d21e8c3c3870d0dc61d3a6f1c0a30142382a3efca270ab61dc46f88553085e378c3ef8e0d1c2328bc18e8a228fbf25ec3ef892f149e1ae450f8a4b0cae35fa6f8c55b0ee236fc6f84e0f9772259a706c2b70142027c3d3838b145e0f7c1a58a1f0f1607844b9887d05a937ee04280811bf53816646878a9c0738147018da09c171d4c3a886e30e1a38263c38e07991a1e8a702ca4f1bee295c2f0858f01460284042808112aa255c3f387dd12ea25a43d187870e1a1b8c3a78dfb8c5e37ea701c62b1bfb156c6fe8da90ee938061ce8a2a9bff31e45114dfd863628ba6fdc5830c2537e663789169bef18ac04280810b8617243094df58cbe1a526f9ccc10ebd37c604089d700c226440838021016e109c2974deb817e37aa6f7c0db05d937b619182ea9bd710042974de583c22ed2315c06100ba18ac2c185d68f37028c05087510f361d326eec0a301421eb435c87509ba71b8c3394925819a0b623f0c2050d2d18ae6e38a370b1e18ac3178601147e13f46e98a530ee237746f28a231b7e287c5258a470cae07845198411176e24943f088e70a3e033450d4c57840a1d6c34b8c57129137a617d8de792f6220e4ad88829bcb32bc5174de39b7e291a6f0c97b1bbf256c4974ddd9af61dc26edc1e105aa30745db4dd992fe30cc28c4dd3946e371c3008a3f09fa374c511858f1436375e0668d2f9a5e1d926eac77d1455374e3178dd30f321df45178bef8142027c041808117de0ecc1ef4bef8142027c5f74dd39b8e018402e85df0c0217726e8c42f1971373e47a891d110d3736477896b1291372e1028a1e9b9313ec21d84110a7a2de428c4dc7810a02042c186168f3b1e741ef4cc1998225626e2c4fb0d6e28cc525843b16df2dbc6d24dc383c20b726e0c1e117e136fe35d8a4e9b7b262c4aa4daf8dea293a6d6c0f30a7d32de65b88f49ac7238407987e711da14fa495cdad05ad0bd66b1892b0f9219646d78a430abe286c5198a37019a13ec2088bb71446247c49287e70fc223b44a3897511ce1d6c28c858f05ea293a6ddc53f0f56039c079838b1b750bd605180a1013e1ee43a886510e1a17843d5853f07160bd40738dbb98f2289a6d7cd630f92196433480a3014217a45278daf0cea247c3f389751b761d443868d8a9b77028c050806100be1eb43d1870b0e1a1d326dcc70d0f45358e3e48659149e358c5198675121636426dbc58f0ca136d627d85189b5b262c439492b94661f246d68a370abe290c32c866901460284030805f0bd2293c6b18675123e1f9c49589751b221e8c386874d0ea21eb43854d318f9236b451b8a4f0abe290c50d87c90cb234c42f48d630cea247c3f388ed12ea14fc07380f3144e0c3c6d9c38b0f4d358e05180a1010a020c3718daf0ed2358a698c7c90cb2028c050876d0ede34c43a886750e1a247c3f389751b1536c618d8a269b5f1b9469887ad14ad36b632c84fb08220cb26d5cc0b176d36a65278da78f7628ba6d2c4fb0a35368e605867496931d6c5a487649b231ae46c88a4a9b431d7c5294d9f84261aca6cec2130d5d366e32c86749b331ecc5274d9797b60b726cacd3b082230ba6c9c91f0ce9364621d8d8f8e1e1a526c6c7ad149d362e2f487a28f931f245174d87992a1e3a6bac1d505d51f263e48a531aea0c7450f81e1144535d63e48a531aea1dcc6bec7bb149d35d63e48a53143e078451186690142027c030805f0ed20f8c1ba870b1aea35ee35c8a4e9af30afc17e4d758f92294c3b480a3014202140418a4f1acb1c9c3a74b4b9696248a61dc31905cd1f2661d87c892430e2c1c883df06ca28aa3f6c70f0d2d))) (q (q (ReplayFast.packedGroup 6 0x13ca27ac0a309e9037e01880de81c700c407140e180620382159c0a105650ac605082b0856b028415a41b5813e06d20dcc09f037106ee04f81ba836f027c0db4b9f808a2e7a083c041020d04260208108821b0104086410b8082042a10dc0430435085e0218216884b00d421240e5806203920fcc03303f10876021821c8433010c10c4427806a109a216c035085907d601981f483ef00cc0fb41f3806607ca739c09f1ce5369e24e8da6870700d41c14ecd80d60e225fbc5630c9525264b5894917ed3b2e30386529d9306cc1f14ec78e96133c3a94ec59b5a299249ec945127925a64b487629d8734b46c14ec1872e1e9275fcc150f453af64258d8a90ef256c43b4ebb8be62c0a49cc96b12713aa60b083dc8ff717a474a47ef9d5a1c5403f87fb12ca1fbc75486ed0dd6016a4b4c96912ad3ae62818b009d6f13c43284eb581860462759c15b0f151fe63fc807e9cd710ec7354eb188ae150a6fac43b1be93abe230846307ce106a756c5ab1d570d643c54ea98f121e1c1ac83570b52016a753c28b05120bea752c3991d4717bc3d34ea181920d6416b4e9f82b60b5a3fac05b12221fd274ec5f31d37140c29e4e998eaa19ca74bc59516053a5615b80f305fe373c2a14e9398de23ba748c2f902313a3e0d983de9d1b195c58347cd8f9a00425b4c05b16d221aa745c05b082a1fc4456c95311593a2613e827b05f53a1e05f82d6915725944554e858d562c22741c70d1d0310bc3544e7f8b2a1e1a73ec0f314c939ee6008dac92d325ac4b48788840f081c33186969cf3179c73bc70f0f4539d62f0854e9ce7063c0b081b69cd739ac34a4e7186961e22737c4450a9d39b62818b029cd71d542a04ce583f6039c18947058df23392381c70300d61c12458c963116139a63dd8b0a9ccf0afc1c8833a9ccb2d545574e6384260c52383c06900ce1c1a1d6c19d03422eb21d5c3ad011a0eaa730c43b0ebe36f42a14e3d92da24642d58e3d0f15397e1cc85fd0f4d39763ab879d0f4924be497895b12f61e9272dc44d099613643a64e5986920a6c11f4e578ba617440364e558b9a173c0364e5380d201ac1bf4e5183420eba727c76118221a6a726c2eb05ce05bc0704ba99752392e01a86889c93129c2794d298cae34a2693c4fd1a4d391e4a4875a9c8b114c3114b8f840a197c5c745e5808e1792611cc2308bd32ae655845e9c8708140e486949987010c6614e3f806200d42974e3789fa2df271ac41112b1389e65f82d69c4b0ae415b8aac9bfb156c2964baf88222ebc3398b81129937360f08dfd1bc935866b08dcd1b59384666682268ff3258c3fc4dfd983a0b526d3c3fb08f9364634a890b0ce535ee3ad8dcd0a7935a601880350a61341e15c82d492b31464616867680bf017c52741c9971a0bea02fc5dd00be170c51b8dbb148e208c2de8a431a0e292c2c785e91b9228ca02fca4f0b1e17744118d07039216e4521805f0d76292c52b80a3014225646d3875292b31b8c3878c911b15017e5198a571496028c050808300be02140308a470cae1c2c39386e50e9a25646c848e38dca1e1a0e4ca571046341c02e80610b1e28dc2ef8e1d143628cc5278a4b09f610ec6bd8a470146028435d87530ea21b8c386865f039225ac49686948393238c4b489391292146428d878f0db61d6c2068405039209346b44d7b88221464471896b1176389422f48e592b62392683cd7b1a0d378e6d487709a0f36a46c68d07149d248e4ad89229a0f1dcc52b88230bba163c71a8d07148616e451b8a1b09f61e1c4b6895b11ca146c0668e109a0f208c52b858f0bd2378a411c5dd0ef6208a40fc95b103d1e763ce897c9047341c4118a5314760174030855b0aba177a683cd07144e295c4118a530bba163c6fe8a230efe28ac1a88d1f0e1e293c5258a2f1c1f1eec65e4dfd9046294c5278a2f1acb1eec6574d079046294c3158d650c3238746834d659476208c529805d00c237f42ef49599c1e1e1a45ec95b1179208e51d8d8d0ec6295c6b289590eba01740308d390bbe1f142c7895712d625a43c5834b12be2474411862b1c6e28ac5cc8a23062e0ba405f85250aa2286c0738e27146538de3bf85dc9acb295c52780a30142020c042858f0ec6255c4b589690f0e1b8c6b28e35814602843718e3f0ea525665138a571c6e1d8c2ee858f12ae25644b5895b12d225ec3c38e350dc6293c05180a116aa1c34720c74d1c7f1ad43728a469c6f289c2ee8e37072238d271ec1550c4938ee32f8e398e1e1f8271bca4b1c6738cc3b14e358efe28aa719c95912b625ec70fc70f0f4936363bd85dc91132294444479d97161a523cdc0210892041c2ab45dd8c56028c04f805d00c21e6c3ce85d70bba3664329479d9b1a294c70f85c914861e7451f4e31887638be29e86951c5b2e2c4794db1982e1e8a6c6cd8d1c3e1e6c3ca8a4f014602840418085197a3592490c0a1013e0e2c4908db107c12486050809f124136366c68e1e9c5737843d14e298f0e25b4478c95b11e214f270fc62b0f3601740308e1e9c4f046c712c047143d22fe4ae8047128a22fc22f4e2387160c32710c6b70d55387e051809f0bb634e43294e1d8f72293a705c0a30142382a6eeca4f1b771bd405180a10f5a34c635d8752984b179c49847dd885e153a3cdca3f0c560174030858f0f36186431f87dd1476) (ReplayFast.packedGroup 6 0x3d1e0f082b90a06196441e8865119a35ec48a887310ce229c4bc853f19023be60c38f3b007e0e4c3d184c30ff23be47a2c5970b2635241a68d069e871ae45a24f4190a6245c11586271e7f0a940d283e09e7b02bc2c04f3b813a02643134f3995420ae45718659119a35ec4bc8b2f1e6e27cc55c4f3786361dcc57a843b0d722cb279aca3f003a006400d88dc9e67246c29e84418882188a798c9b713fa28f45428b2703c21d8c78c895688830fcc25a851b0a32031c229848f08813cbe15c88cc9e3f1e9c2818f1e9e5b25ec32c883e9e3f3c7c4bc4f059e0a04b212fc0e71526097c54b4441882e22a44588b650cc61102795c3931e193ca640b87fc9e4f25e429f89f301ce29e412f8a7c9e4b27cc791c8cd12f13c860d587d910713c7e15c8f1d8cb2233278dc03f0976110400888b69e330ae46108ca3119a0b64683865b0cba033c063834d16ca352478bc5a31e2b104c28c4f018cb63c02789c9d9143229ac7868a689e2315ec31280a9029a03345b281291e1f20cc0d54f0d89fa1644311862509721fcc41c81ab0296054c2bd851b11ca23f277ccef91a0d3c2e6838f0990e63c1e32c883c9e0b32245a64f0393ba265c50e87a7072a0e4c3af859112ae257c61088cb119a246c28d857b0af2196c32e8623015212cc5a74f018cba2d3a77fc591119a3bf636985789df7140c29f4cb58c4a32d42d18b6c9df30cac2bd4ef79de62c7c77ac5f316253bce2f385e91621340e6818b309de30afc17d4eef8a5e0fe42a94eed966216545934eeb81ba0dcc1744ee981e6150a773c6e515753b960cd81429dc7011c1154ee1832a06da76fc70500da108c3454edd85360a7c0e94edb84221aca76ccac113e62b5a76bcd8316713b5626b84d307fd392e02280410aa5391e52f89f314b92e5e5cb8b128fdb197c3f64a17941e2b12509c391155d283e4f98aae941727cc55f4a078cb21b943394a0391f227fe32c867293f71b9459b49f78066392a4f9c3910f4d27be04686148c2300cc01882ea8c1f1844047860e93d7022c043861493cf067c08449e39656165459049df957625dc54949d594d203cc55b495392a627543c349db8a5e05c429549d782060c3a4eac78906a22a842ca8a9e92d7007c4b5499180d205024c4c04500861aca4c2c53b05fd256e0e7895a92ef07845df496b81b6259617582e904de07d24b1c4270a55254e4a9878692b7098c0f94953959e1654566495183be2ed2012c9c90049253e4da894e929b26c44a6494b9352252a4a3c9a1128d25164e88944928726f44a1491d939a2472488c9ad122124164ce890491ff265447f48fb938a23ea47cc9c111f123d64cc88f491bf269446f48dd93722372049c9910125236e4c888da91b3263c46c4037930e00da451c0271145012604b80488097025c025404980720122025c0390095024e4c48092803b0074049401b8036024a00cc019012500965078024929f27ec012494d93ee00924a5c9ef0049251e4f38024928b285c01249439406009248eca13004924464f98024920b278c01248ff93b6009247dca0b004923e6503802491eb277c01248df93d6009246ec9ff0049236e4eb802491b32754012408981120092043c0870049011602280248087010c0124037806e0092451c9850049022e045802480830104012405b9146016a008c8a3002101fe488807e8fe7250c3f947d992861f623eac9430fa920264a988088fa3254c3e8484592a6211240bc953102d203e4a9880e8fd7254c3f5483192ca20c246bc9651209231e4b288c690bf259442f484392ca210a406c965101920be4b1882e9137258c44d485d92c6217241fc95b107d0fde4ad83f69003256c40048cd92d6391a403c96b100d02d64b580b4919725ac47d488d92d6223241ec977107922964bb88f884bb229412e4805914a20120c6c8a50319057e452815e8fff22943ff4895914a2252412c8a510491fde48e87f6914f247447f4867923a23d2263c945098d126e4a2849a851b251414641cb928a072a3adc9510eb521964a7875a907f252c3ad483d928e1d6a41dc94d0eb5143646e850c90632364286482f91ae1432405c8df0a19202646d850c898f2334263449b9196126a1fbc8a707ed0a36433828c84bb219412e41cb907a072a403c83b0395201641f81ca831b20c40c6415f905e057a05ac8050169200640380b48fff202c05a47f7901202d203fc80100fd1fce3ff807e80b71fdc02d47f18fe2016a3ecc7f300b500463ec80108fab1f5400847d18fa20042769c659175d2ece01a8bb29b23195c6c84d13803a344a688c01d1a212e4601d8b90971300f45c44ed18ec62cc272dc0451cb51e6e00e879a9c9f195c7274bef86ea2fba34fc65f0d3d34663db8d1881f700ec07d42a981360aa20d5c099035506b604c81ac81a700ac06940d5805603520f4c02d03d1079601681e483cf00b40f340fd807603f207cc03b01f1082e01e820a841b00f41064443807e110a220c03f0881105e0178416882b00bc20a441b805e106a20cc02f08310126014804889cf027427344e5813a1392274c09d09d1012e014804a81a300ac0684ecf863a2e9a5eac7b117a939260518e4899db01146764d15806a3452685c0351a1513de05184f6889b01142264451808a1142227c045089d10a601a842889f3028c27c44f38146)) (q (ReplayFast.packedGroup 6 0x3e8e5818fa19612140c77c4f9f93e62ae41978ae29f3b10040ea86889e9b3d345704f9b8ac21dc27ccc217004607345d44f958d762a9c35d8f9516493e5e60087a29f2b1aec5978f8f8a061aec7c58f8f1f2214f27c7c8ef18423e3c5858f93819a164428d4f9188762bea7c7c867131625fc48a87a71e760e541c98b0b141a3c327c5c6b71e7b1aec59e4b9784be3bdc79e8b9716522c742818f8a9f1b3e0c5614f8b9ed23e2456189f312f62f3c6d68a749f130cbc5764f8393e60e441028f829ed31aec5a24b979dee2e5c54f8f6915393e0e6f38ef09ed3140c54b8dbb065e2a4c4f9897b179e36b452d4dbb8d762a9a5cbcef7057236ec58f8b130a062b8c77c8b2d0d6e0cbc55c89f318022e5a6ddcef71b762a0c5888f6912f625f456f888313f228e44d982b91f06142c2848f89162e1adc1978ab514ce0e4417e82fb15e23dd607781fb03fa3dd27c4c2b91f0a0cbc55a8f8787222dea7c2c6bb16313e0e44189f9147226cc77c883f162e199433386b70ee60c6c5338af1156a3dfe1c882fd05f603bc07581fb1eeb08043e886ab0d5e1ff4386842f08de13842634dbb857236ec5708f4d12f6220c5e78ddf1eea1d547bf8b230d6e1dcc18d8ab713aa3e061c882fc9eff1c3c34a843b15e53dd677c853f16461adc3b9831b13a93db673d89f29df3197c38788cd12f21e8a6ddcef90d6e27dc3b887731eea1bd46dd8f6d0d0a108421185230f3e30dc137831f03e607346ce86ab1efb13642264f758a063dd429e886712fe3dee5058f7986362ba27bac503085e3dcc38687a312f62f3c5748a71063636b455f4ef99df2197c4e28a4b15ce2cf437a86bb0d0a108c3b88c370a461e7a77cc503057235ec466883d10ca10bc477891712f221cc453853f0f4e1e8c6408ef90e1a07547b9870f1eda2cf27b9c6b70d513db637a86bb0d0d3cf612f8ef71eda2ca45998aab168e2c74548850305721d8c4ab89551946232c4668c151e793db67b68aa115522a7c54b8aa7133a288c7b786f50d0e1a142118c370f3e309472b870d04d21d2a7b7cc250e1e2a9c35a8aa49edb3bdc7b68b1b10963da63d1870d0e1e2c647b48b169edb3bdc7b78f6d151e212c3d1870d0cbe2a2c7b48a8c9edb3bdc7b78f6d12f6326c3b187550cbe19943338b3f15d625ec5e78883057214f429f80e71ef23dcc2178b3f0d5e07ec7ba8d9d05f62b027bac42f167e1aa47ba8b429ef310bc5288a1113960e2c1ca839107262b047318f730d5e1aa410a8f750e4a12c426a87fd0fa2029448e8f7788420ffa7bac6f50e3a1a1c34281f308460abc27987529ee71ad45a14f6d9eda232c65187550f461c347b58f730ec6255432f898b16462c9429e86b51d013dce60387a707260e543d187551e7a280452086650cce1b4c38a85810ffa04ac3e84f3d980e1e9c1c983950f461d543b1895512be262c48d853d0a7e3cec01f83f309863cf27b7c2b91ede2a3c5428f718a062d227b7c2b91eda233428185050a0e26dc4fe8a3d164e1d8c4ae8955182a1e9c3d1839507261c343878715164a2c8c3fe86b50fa21aac0eb823303f6072a7b6c95712f21d8c7b5c7a30e1a1c3c5a18b3f1ed31bd435a86850e921aa42118f5b899613ca12fcef704be2a8c58a8b210572140c7ad8b391ece25ec5e7883f15ca197c59a8a6d1b5a2aec18d87730d722cda7b3c9f30f462aec572831b0ee61c3c59b86b916693d6e58a850305722cac5228a05151226fc3b1895712aa257c65188cb119a262c60a891b0a7a14fc3d387a309860fcc0c383931e7b1ff477c81d70fa21b4c79e425f84be3bdc7ad8b1b150626cc51c89f9153a3d963b181e10572255c4aa8ca91946305416a87a70f460d3c1a683950726196438a8f5d8cea2d343738b6a9eb73bdc7ad8aa1133627845108aa9153e140c32c875f184a255c4aa88cb119a262c60a82c5058e14f429f87a70986061c1c983330ffa16041f787d09eb73bdc15c8f5b0cb23d744db89fd147a2a1459381e10ec6255c4aa8ca91946305433a82d50f4e1e8c38a86e70dd20d3c7b1c3951ec30e4c5b64f5d8572140c41e89551eba3d7e3af8a8e9ebb0ae4281883d12aa07843b189cb0572140c46689790f4e21944538867107a21cc48a8d7b1df214fa7adc2b9163e2cc47a9c5031e3b1d8c78e895684bf3bdc12f8a83153a2b7c7ab897b1246215443b8f529eb3043c3124f538cb2078451c89b314ce3d4c5784f51844e3d441154f5793e61e8c55a870f1eab2c6418d8f39162d097e12f8a85153e2b847a6897b1246215443b865903c228f44db8a6915e63d4e02386751a0e089c11586e70dd20d3c7a8c27b16d20aa27a6c9f30f462adc3878b2506362c8c79cc6b90ee53c7e15f8f22851b1dd418d8a6084bf140c79c825f0716140c78f8a77199e19644bd897912fa25fc5e7883f1196246c29e853f058a0afc1638a931e9a15e4311857b090e04941464f4d8b2e164c146ca9701ce28844f0899b06360c4452d81fb01e22a6421984370fa21ff43f882a70e2e08c41464f1f87163c7a793c6e30ce9097e2818f270cb23d34667897b179e20fc29f82bf04bd3d3e18d8a969e9b0e445498a9706361dcc7a4897b179e14fc7a5c0e7061d3d263d1870f154e1ae45524f4782562d8a793c50305723d1c32c8865119a219c7934f478572140c7a38f2d199d) (q (ReplayFast.packedGroup 6 0x14ac3ba858f1ef63d342be8cbd024a3de65248a0916d93bbe3d1870d0f4e0e4c1ca82b91a0e0b641a680bf1ece156c6fe8e3f0a5e1dd42e985d100be395c21383f91dde153c0cf8613099a3dec65e8ca70e9e0abc5734f679422294457e8a7300fe011c43882a904553d16286882f03c2196415c8ca91946233433b83eb05b202b40f08659195219dc01786750dd21b9c3718ca305720c9c6f58d070ab60d2c1a789cd14a628445288aeb16861e7c3f885d31cae1f4415781bd0466201c0fb81fd04ea2b04122808d07463cae0db83de905f2c8459c855b1ece25ec4bc897f1bbe223448d8af7105e2cd465e8b36905f291450289bf05723d5c77c450d8572143c29a850d0bce2c844db8a3d0cb207843b089571952328c46686750cee0b5416c80ad0dce1ba41f5834f105e352245bc1e11bd5143615c850f0a6a1d844ab89551952328c60a87a70f460e541c9870f0e2a22dc59089fd147a2bcc32c81e10fe620f433b82d9015a101c28648b78ec2255c6518c0712be246c4ae8cfb119632a415c8fc31e5622dc57b4f2b857219640f0867505aa1b8c364834b06561e7c2c7857c916f3cec2878535140a1f6c45788b7088629b479d80471ef2117c271841a9bd732a465186771bd60b626e8c0bf0a5d28fe12f8f2b1ba228fc5998a87163e2a842fb85f91662290c52089bb14021d844ab895d1f7a2cb459786b51e8928fe6e88f2b04be179c2f785ed150a2a7c5948b27147e2bcc3b1895712ba257c5c58c9d1f8e2c8c59286b51f6e2b827e3cca3057228f44fe89b70e1e197c3f68695119a080c0ff84350ffa1f4405880ad05b2087c08d8a689f8b255c7de895c9f8719947e0c50911993efe0d586289f7b2e2c15c865f119a142c2848fa70d2e1c4c3fe87d10466075c0e54fa7840607fc5a74f798c4e3de40d387f911513746795825f1ba22ccc5988fa71f762cb27d3cfa714862cbc7a2cfb715c53746795825f1ba22a445a38f4516823eee3b08955182a39da7a2cf4510961e8c38686a90d562bfc22581fb1f2a1d7c4ae8c7714ea011c11482a50ea22d127a2c6b5168937467a28aa91ba22a7a7b7c70f184937467b78dd09e8b3d1473b897b12f225fc6ef8c9b111a246c3af8a8f164e294450889cb05723be457e8f578a12142c32f870f05721fb434a820303fe10e43e88f5716ca1ff41ca833b069e0d346a48fb98b263e3e27186229e8b3d147c7897b19363ebc3b18a5315d62d0c7dbc9f70dea33e43428f9508461d4c61b82af1cae1e7a7d7c763167d3e3e7a287a30e1a3e3c354844b1f2a3ec47d74fb58d121a147d9c27103e53ec637a87489f2b34742794f8f8f461c344e28a4b15ce2e5c37a87490e960abc72b8d1d186e1e7a7a2cf951f1e1ad47a24f8f8a1e3e3a7d7cb251e8b2a347a28fad92f6326c7b5c75f16853d1615c86690a1e1e9c3d18f6b072a0e4c38a875f138e29345068afb14e22d343fc895712ba257c02388ab194633ec48d8f7909c63d1431281a916d63e8e1a68f9b83ba0b527a2c59716d607747a24f8f8cd22cfc5918a8b149228244e18a6f0d862be43af8c25008e1bd44ae895512be1c3438b871518ee33ec60a891b0f4e27cc1ca8b4d00fe22ac4278f7909be1d3c1528f8b845608a40df820c9ef3188c2c98eae9e57097c2ad87710d762d142ad87710d763cac59285e7165d3cae2ad87710d763cac5534f578a1614240948b4e9e570ae42ad87710d6e1aec3ba8b9712f625fc43b891b1e56163c5978b25057221dc5ff8ddf11061aec2ad8f3b0c463e2c77c87550a16142438787ed0d2a10bc2a980e71eae0bf47bc8abe9f132b6c18d8ab09eaf12d401e839507262d343e681ff15193cce2158d489e57156c3b88dfd0a5602fc33e82d71e1b0d2c3cf4b978f4611063878b3c84bf3bdc12f8669172e11045878b2916662aac50a8a55139e2c7427d859105723c443d389f3072a0e4c5618aed1e563c345a34f2b9f1e0cba788c4fb12f625fc4728bcf1e6620fa76cc9f31f122b0a220cf111dee11045808b1b147227e45888a9d162613f42c8876312ae25544af8c211196305448d851b0af61e9c06681291e5511067888ef71eae11045548dd1909627cc3d18a930e1a1c3c5538a971f462a92220cef71e223d5c15c8ed90a06110477c8ed11ba22cb276cc2b916062c9c27d8ef90ec62c8c6e8c9551316305429e8e830f45110615c86690a06110477c850305720c9c3d1870d1f363b643d1870d1ba13eae65c89549db33b645758fa316853ea65598add16163e8e37a874b0d561a1c157821303e53e6e59f8fa3167a164437a87490ec6137c4af891b0c4537463b186a91ba225527abcf5715422aa47b78a9e9eaf0ae47cd85031eae2cc43af895712aa23344c58c150a7a1e8c3488b2d1f4f1ad45974f9b96062c9c27d875f12ae2554466898b182a14f43d186911f2b2c8c35a8b249eaf0ae4334850308823be47ab44418a0625ec4bf88e5179e326c41f891b0a7a14fc3af803f19022c342c884409eaf140c15c87a7072a0e4c7ab86b5161616445a18a4d141a3c36786875e9eaf140c59f8fa3149228243af85911e1b257c6eb891b1e193c4677b8f95160226cc4fc8b11153a2c4c27e82b90b223d5c4bd897912fe239441f88cb1236146c33286671e213d5e7ab8ade9f2b3bdc7ca8f9a9f4b27cc549832f152d) (ReplayFast.packedGroup 6 0x3e7c439887b107a30cc28e84010cbe2cb435b82a70d093e7e27e82b905b207547cf851b11c220f432f8b2d0d6e0a9c3434f9f85720b5c1a785f90bee16642b68a411376280415c82d903ba2dac5a6839304621c5c1a087a5112a26027c6ca8705723c240f082b905b228fe0668a6a84bf2ccc15c825f165629ac0668f4d12f6239443b851b0b1e28fa7a6cf9f183f1aec5974a3f85ae0d2c3cf82a78dea2cba12fc2b90cb23be441f8b2d12f63e7c35c8b2e84bb082c12f8a3f04ba0a9c2f385ef0bda2c0c4db89fd147a1d8c4ab895512be30846518c1512363dd45a687fd0ff220cc60f8f311e8a34f428c851b019e2dac2478fbe9e8b169c2d18b6a9e630ae47d14c1f960628f44fe89b7057213fc28087d103ae0b6468380cf019a144c1a681ab16d618a42718af2854f28fc153876312ae255460a87a3183e3cc45908b290e1a1c3c5928f4516453cc63b18957194632a43ae82b903c23cc477fc2d90a2b1d5428a8676983f1e8c46582b909fa3bfa153ca3f161e1d8c4aa8c1513e61e8c60f82a7160d307e3868b0b0e1e2c2435a8fa8854f27d451a89af1ec9097615c825d054e179c2f785ed160626dc4fe8a3d183e3dd45a687fd0ff222ac40b8a69019a3d347c68c291a7a077447388eb19f621f416b834f1a922bcc7e5c047081a3f2627184629f1b033415c861d0b4e168c6a4834d03ba0b74439887b107a30cc64e851d1a0a0fb420b4f4d8bde179c15c84ff0a023d344fe89b70f9a075c6448a3d057214d406682d910e621ec4268c33193a2bcc2908d05008e10340d4811b16d604bc07e834d1ccd3dd61c98f518e2e1e927a6ca3d13fa26dc30e85130b4e168c78c8a6905b221ec5798c9d1a093c660eb81dd1aed3c4e67d8820983f179c15c81e1183e3c4c6148a689e27307c2f3861d14d2078451e89fd136e033478c881d1a0a2bca60fc5e70572307c53481e1019a0b6443d8c330a4210445794c1f8eaa144c28881e1183d0a9e1538f4d164d0a9e3d382a7161a3c0c53942a78f461e9c1c9839505720a9c27e85911e063c4c48c8917107e232c77e4f038b2213f415c80cd1a7a238447588a510fa15ec19582d6985303346148d3c854f1e8c4f98add15660a9c19747e78cee103c7a842a78e1e3c0c585425d92f2232c4bd82b90fce2c344e58a1114a22c9c27e85910bce20fc2bd8579024a04ac09483f512f2232c4c08d230cce11ac23786cd0f9a2d946a48b4d069a0774153825c8fcf25ec3f385e7160628f44fe89b710ee207c47282b914d22bcc06682d905ae34140eb81dd069e187469e85211f8e10346a447e78fce2c0c7ba8b21147a27f44db897f123625ec43b88e5057229a457980cd05b20b5c0ea81d703ba0d3c7c68d491f8e3be428e8b2308021adc3444fc789fe14045b24f8d8b463e3a7bfc6bb16493dd632c81e112f6248c5db8af28fcf3e343f34f578d762c2a3f3c97b11ca25e415c8fc312fe246c465887717fe3d5c27e8591107e15ec69e86250cce0494095812913b21f9c0d54f5792f621dc15c8bff12fe246c79d89791f86220c4be8b0713ea2b745328aef1eae20fc77c866716121adc1978f7f15653d5e4fa897f12363cec4bc888d12f6377c441897d0572142c7ab8b090d6e0cbc559839105fa3dd47784fb795ca1adc5734fb189fa16445be4f8d83c225ec49189790572196446684fd135e28d45328aef008e19d43738f5190ee2154683834f069a3d42781c6b9161128fe15c8a9115022a1427e85e7147e2a3c42587a30e1a3c0c5448ef915162a347a2c6b519f23e547d84f038bce13f47814a3f950a179c540859109fa28fa5d2c0cd14b128fe4ee8997143a0ae477c8a8b147e25ec4bc883f111a232c7e186671a4615ec2bc8125025604a4235846f0fa21fc43fe834d07260ce251fc9f3151a29e435c832f14f9082e12f8a3f041628044dd8a41150e2c7c5958aa103c22e94598876112ae25746548ca318ee341c1a7834d0cb23d9433a85f70bf21b9c5358af50fe235247718f8d04f61fe25d2c55b0eea156c15c8a8703c219646f5888112f22b8c18d8ab913e60e4417e85e101ce2eb2105ca3f04be082c5518a9f0bce29dc7a28aa90ebe196451089e11336143c4ab895d12aa32a463b8c150f4e1e8c1ca83930e2a1ff403f88ad10e22e9400781d90cea19dc37386e9082a0aa47718a5a974b232c7bd8759058e0ccc5d287d09ef73f0c4668f6f8a161f427a2c5e70ab61dd462d8f4912f6220c54b850d86362a4c1c88ef1040a2a9465e8aa68887328c16c80bf119614b46f5858f0eaa15ea1f3c3e70885082e51f825f0a1a2a2454285e704162a3c2ad87751e8a2a2c65e8a8c9e8b156c32c82b90e1e1e8c4bd88831bbe1a54217855301ce3e0453c831b14f9082e2f389dd132e28747b78f7b05e230943af8f450e2e1f5c10589571f1b196415c88cd1f86142c3e881db100f08cc4034f7b94f23d9e3b08c1713e53d162f38c250ebe1c5c38a89550ffa3054777c3950f4d143651f825f0a1a2ca459d85e7105f2bb44e78a55142a2d147b28b470ab632f43ba8b4106363e32286c2b90a1a20bc2f085e716422c9c32c81e10ab6153c2178deb125a363c5918cbd164920be286882f1e8a214c4bc87a30e1e1c543d38393072a078432c8eef10f221cc5c088a50cea19dc37386e90d9200bc2008f670ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x112c7d94ff78822147265acff7035632d280ac2b90ec6255c65182d9019a031c7988f6517fe257c48d8955182a257463b888d0f4a1e9c2f785ed201e3ffc3fc8b4d0fd220cc4348d4919123d140d5812f0c520d0427181c500920aa41105013812e026c1155011882214643aa8bb6a01f09fc1448222a01b0a145b64fff8ec6255c6108ffea0131d8c4aa8c150f4e17b42f787a512ae328c7b2888d1842075c01682b9201207740168f4520171c5c5a650099e52401427f8519200f0fb446650058faa1f4441687fd025e0a141a050038ff22d346a48f4508261482800c76312ae328c7b28955182a30843d187a50bde17b41c98fff8ff21ff45a68d491e8a102479487d09ffb0b647fdc0cd14c13ca628080c71a5d102627f84090a3103ee17e8ea71e5203ea7fcc4010d153fde41988350ff23d147fac4b90c453fce57286bb15d13fc635d89c89fdf1ae44e44fed863629727f5c0cd1fd310442904fe783f61fb27f2c6f514193f8e79d8f210c493f8627f8fdf8cca20fa7eec4fb0a7d3f6e0798a589ecb0ae41a780cf05ad097e105825f0ef63d927ecc19507bd3ece00e801900853d967b2800f95222d1c2f485ed0bde17843b1895719463cc44aa8b5912ba33ec63b888d05723ecc3d0800f069e20c616b814d0675003e3868ca31522273c52a8a151fb60b640078ac305fa0bec75380a703f608145a68b41101a2dac35980d315fe10bc0888fdc801f328c16c856914ea030c52a8a150e2e3f645a6800f0cce20c44664fdb8e1a2a444e78a55142a075c7ed8ac305f63a9c0fd8205043e2d345a08b6b0d662bfc2178fdd89c611827edca911fb329d41788a55142a1c3c38b87f900fe21a44278aff055208347ebc04704513ece5488b470ec6255c6518f3112be246c4aa8c1512ba2e2c63b8939139e295450a82b90f4a2d541c98b4d0ff201fc434884f14ea3ecc16a82d703ae030c06487cd16d611a433288cd0db20fc424c84930d2a0aa4314820d022608a27d9cb1d14ea295450a87a507262d341c58a9119463cc449c89cf05720d3c195832916d63ecc16c80c31f4619947cf4fb385720b445aa8ac31272273c4e88a55142a3e8c3aa86650cbe3e7c5a080a5016a039c2ab8e63089201127d1c6db091a1b827b2ca91168e3d947d18b3a9f531a2434281cd1f653e8e548876312aa30543d38393072a1e8c4ab8ca31e62257c48d895d19f631dc15c8fd51f520b5c05f8fd70b6f2c3c4e78a55142a15a438a8fa3169a1fe42e28b6b106616da7ebc7a302923e8a7d4c9f315861e9c1c98395069e3ea27eaca9103aa1c3452a8a150e1e1c545a28b410ff21ad443486ab055207ec1114fa98f461c5458789cf14aa28545a687f916d620cc7d48fd38e1a27443878fa3168a2d0406c86b50d561a24109842100853ea658785691f5216de29884010b6e2bfc0d584e31fa3011c2314fa98b8a3e8e52b89d10e1e2d145a087051f1b1ad43434f65968e273c52a8a151ec93d7632c86e70db53d0e32c87171eb93d060f08bdb1a0d20be0f0867a84bf082c2b4877b161e2a4441785e10bd22c742ad8c5b175a039c12f8f691675097e3ba82b903c22bb418d8ac307220bf44408deb0cae097a417c82f16763d0476ccf691db13d0658782b912f6220c7a08b1d15da3da41978ac307220bf40798a749e833da462d482f95222c3c4178b1d15da078415c8f43199e33bc1c58ac3063629d457f80471e820b6443c887b18ee32741138ce502353d065878aed105e2c746778ac314ea0c6c57f80471db2333c1ca838b03c2273c52a8a150192030c7c6834b1a0e21e46518c7719f63d041138d6709723e9c12f4f8d87ba0f6c0d282a50456214c42c8ca31236341c1a685b69e872a4457681e1057225ec4bf885510ee220c48d8d0705b20d2c1a7834d0b6e06947a1838b07220f7418d8ac29e872a447a18a748b6f273c52a86250c4e124402d89090b6d3d0e15c81a50226043c17e8ac306360f8c152822a84bf3d0c5a0425d850a323a105c20b04ba2aac12f8aa90ebe2a6c5508a9f0b2213f42f3895712aa232c60a857b0af21e9c3d183330da6233212fca9b15422a7c2c884fd04be2a8c7c68aa1153e179c7a44f8d92f6239428c84011b761a1437a8aa684bf164427e85e704be146c4708c151e933d247d2425f8b2213f42f389e11336097c7c687a7066615ec47e88e50a32104454c4f8d858e0b142c884fd12f625e44bf88e51196246c28c85790c46102c209841109662d94796c8cf09c9097e2c884fd0bce28844f0899b04be1e9c3d183950726296c54c80c50822146447088a5107a15e432d865d097e2d3a12fc4fd1e590976105825d04be2cc45ed8b05163e13f47c68fa31a5e2c7c2fc85f7160a13f40638fa89f9f19843318b4e9f9b17e42fb8fc31f3d3ea652089bb14020ae43b1895712aa30844668c150a320fb47cfc6670f9a3e7a7d1cb05163e2a1c7c68f31148226ec50082b91f460b5c1a78f609f472c1458f8a871f1a3cc452089bb1402033c7b0c4fd0ec6255c4aa8c211196305428c857b0af21e9c3d18129091212fc7b04f8d950e3cc452089bb140216642ce8b6b0ec625547c68c150bee17e47cfcf7516993e365208a0112aa30543d387a3072a0e4c38a8b4c854f166478a425f841609745828b1f09fa2a1c59982b904be3e345958a6b019a) (ReplayFast.packedGroup 6 0x3ab44bd888f072a0ae45ff82d720da417405f89f5067e37f44fc86cb1b15414e829896d193641e483ec76314a141e6829896d10ee25c448d8967182a25bc49e8c9b117a215415c876320f23a8453950798ec60d4468381d705720b5c7988bff20fa163c2d49078a0fb0e445088393072a10243f9807f0ffa2d3441c884f10e22dac375907d0c4a1e8c0d5811321031c3c154907f841a08a283eca110f4229cc06187d10cca11a436c505397323ab42c785a920ee414c43b88bd193641e283dc52d161941e683b82b917fe3cc41a882d7017e2dac1c983950ec62c345088b4d0a62100457e84e114e6030c02390690862116a83bc2b906a2294451a9075812e02743b1895712ba328c67d82d7017e14c4200907188c628c2829c2b920a641c4015802900062ffc839c87b193a046a838d05312f6223c5cc85a906a21e2475683950ad20ae4838803b007228443b1895712be328c64e905d023a0cfc30e86cb0f4541c64bd83510f122e642d48ead07260e548358393072a17b45a6906f8dda2daa836c97b173216a47568393072a3cc45b58b4d0bda41ae3f787a2a0a72e642d48ead14e627644c98393072a414a834cd071e62419e0eb8b62a0cb141c057853ea0a71d8c4ab8ca31e622dac5a685ed20a5418e210852aa0bb0ae479882d70fb202a4416812e9d0f3a1c296505392f6246441a9053169941665ed8f30a0a712e40d58626a08b05f4312503f841640fc822905305720d4482c87a7147e25ea82cc2b906a2061419d888f147f21dc51f82d6a0a74164543856920ba29044dd82b906a2418482987a4a0c30ae41a8871b050a2cbc59683390d72223c44a887712e6341c4bb878903aa37c4595505d950e29044dd8a010ad24172825d04b1655417e15c896d12ce20fc42686d50671417615c835120b63264829c97b12f221dc637888d1eca3cc45cc833b0b5a414c4138d48a0b70ae41a887f30ff220b482d8b990f1216b42d78d4910c33cc4127886110e5416e15c896d12ce21dc42690530675416615c83511da2255c4aa8c6f111a30543c490578672415636587a4a08b16945cc8967182a1e9c2f685ef0f4a0d4415c884d06720a1419d8971123625b443b88e50ad22f148269045143a27743f98b4d105a04bc06782db0a3607048135049819e0b6a822c8e5209a1e9c2f787a5050a21dc15c8d071eca3cc416b81d720893d7e2f785a5173225b464d90491ebd414e15c8f6505ae031c097504d8a02031c28d50498b4a2e644b688e5178a25c448d8967182a326c43b82b906a21d8c6838f651e620b5c5088a5103ae031c7fa503f84160e541c8903f2092413455c5051971620ea827c6571bb5413654382b906a229ac06682d710fa25cc5cc87890b5a16bc1a882b905ae21ec64e8a411376413459586f116d620d40d68d0515e941368258ae285a717ec169504b983e0cba5f2c5fb17ca33aa824c3510b4a2e644b6887720920ae45d282d6a09316945cc89711236259c60a896d10ee23941c9839505720d445ff8d071eca3cc416b81d7018e41160669044a08f0a3452e5045943227647fa503fa07e2a1c54790438b4a41066968b98a07f40d450089bb148240f6598903b8ec640e615c835112ae25546378ca317321e247988d071eca0b5c24c81d7018e144c3f887d1206f199441e50358b4a2e644b8891b12ce30544b68c9b10ee23941c9839505720d446838f651e622ffc16b81d7018e1d8c5088a511feb097c204c5ed1fe9097e3fc84091699082e105825f0ef62aaa819c41108bd40c632b8bb6a05f1fe45a68f452042409c697502181960314204cd4908121f32800c24f067d1f3e7ff883d0cee0b143e74fff8cba196c3e64f3f8bd23f7212fc20b04be1dec5994ed9892a147212fc20b04be40845488a7515da3ffc5a380cd139e295450a82b90ad2400416b887310f6213460a8c331e7e07840eb81dd16763b642f785ed205e2d341c98339050a1e92817cf451a7a409e27f85010f993cfe06682b90ad23ffc5a3900105ae21ec64e8873182a213443c8c7714aa285479f833b06721e9c3d28185050a17b45a68c89204e40a66828afea04f06140d4861d025e14046145005815e03f279fc38b07222b0c18d8aff008e341479f822a994b21ec64e8c3310f233ec5c080cd008e10448088ca51a094006066834f2002078459d9029204e2b0c8028b1d0bd213ec73d8ccea00b078459d8f6903aa273c52a8a150a1e2bfc802902f0f4a25ec472851d08021a22817c70d205640b63878b40a0573dcc2248ba8a00b0ae427f85011e3240142d1840d11c21482814c3911586409e7b4832ea003033415c82d910f632746198873182a2d6443c8c77069a0d3c1a589cf14aa285480087a70f4a17bc2f6902715860bf417d8ea701d607f43fc8b4d0ffa1f446a48f450811409e18d8aff008e341411581a5054a0f8a800c38b07222b0c18d83db07ba0a940d2822319ca04627ffc0cd139e295450a82b90ad21d8c4ab8ca31eca3cc416c81d7201240041ca83930e2a3ffa812c88112f20bf43d38c5381ce314a802cb59109a305417d87a70f4a3a940fe85ed2009408e3b1895719463cc47b2895f1236255460a81d7201240041ca83930f4232d2810c77b0415407e20088ec9e133c2416c501d91d2369280dc83d1b25406680b82130aae182c7d950178426)) (q (ReplayFast.packedGroup 6 0x25dc60f8b2a997f0ae41a88b990f12126443a890702ae056c7508cbf023d241e2d887d9120d21d60ee8f3104aa21d4115506f9a5a0d4452089bb05722e643c483f102b6389e5ed82d687e312642d8890920b2016a005d03f0ad2082c1f8800b1c4e2a02806c01b11e9389e4cb8a1d05720d444188e270f4e25ec4bc887718de22346838b990672092c0e085a90fe221146c181e69c4f20c44ee8a1d05720d442f785ed1c4e25b44b38877109a305416b833b06721e94054825c9c4f17a454185ed0bde178441889dd132e287415c835117321e242c785a90c3633143b18a8f0ab637f4295854f017e100421782d714fe21e467d8458998b0ae44ab89551946223460a8d0706721e9412c900c9013006c48e400ba11615a415c8351106241dc003896d12ce21dc4268c1517fe0b5c4bb833b0672333c3d287a7015217bc097882b101e034c38786d5107e2024005907f1472291452486b718b5001e41882b906a22e643c485a910c2001c3d3897b12f225fc40f8877111a246c5ff82d7067602a479d8b6b21261fc2003cb990c3a17a42f0858f05720d446628007012e28e46fe8bad143202fc0738e270239001e5cc861d0bde0d443c488610b5220c415c906f0fb2001c01d8039105a04bc4ec833b023a207c447483185720d4441850778ad20ae41a8909120ee25b44b388771936213460a8bff05ae0cec19c8ccf0f4a1e9c05485ef025e20ac40780d30daa20fc404800b20fa41fa83bc56905720d445cc87890b1e16a44309077211e4252849d05d11a2203c849508fa11e272c67bccf7133d42462b482b906a20bc4848896d12ce207c43b884d182a2ffc16b833b0672333c3d287a7015217bc097882b101e205c06980fd0daa20fc404800b20fe026404b811ca12315a415c835117321e242c785a910c241dc84890958f4e25ec4bc897f103e21dc446891b17fe0b5c19d8b6b0fb202a482e88d11022424e03d818102f2034c313811d008e1392848cb9906a218748478cc5998a264a847d04720de42363b18a1090633ab44b6896710ee2134418508b93ea28d44d7856905720d44532908120fe1e9c4bd8979103e21dc637888d17320cec2d4905d030205e408e9087808e2bba840cead19ae3a8283fc5ed0bde0ae41a8906f12da259c43b884d182a0b5c19d83390f4a030c12e506f8bda17bc15c835117321e242d4886116d62d3438b87a512f625e443b888d20ba0cea430c2b910c141ae51a89af0ad22c343b1904785720d444ab895518de328c4468c1517323ab419d87a70b5217bc82e43f1a07e15a4105839507220e4c1f88a8114f229f48238a8f06360cbc3ba855b14b22a0c8358a7e9f1f16a47c7506b8bd2277450e82b906a241ac3f9807f169a20b4423906f1d4221dc71e506f932e287415c835120de25b44b3892310ee213468382d7018604bc19f81c10496079c5b5840f140d41be4cb8a1d06a22e643c485a920de2daa835c5e9086e138483587a312f621dc45e8bcf05ae11840888542a0df1bc454686bb151141ae38c8a8d0d722a2a823c5691d6903e62a1853d016203e275ac9dd132e28741c9839506a2411c3b1895712aa257c637888d182a32745cc8ead0f1216a475a906aa08f27744cb8a1d06a21d8c4ab895512be31bc6518c1512362e6475687891a0e16a412c8f2087e340fc1f8820a9e432dac7908b4c9eab1bc4672cb07161632ce35d832e8fd71c3c59f4699817e14b21f8d05307220e2c1f88099012e026c5168a35144a0c6c3ba855b143228e42f48f3b1232207c42a811d19ca08a21f8c391071615a4837881f10aa1fac089803b007200f44f689e5023a0c6c0d283e1054a08a2089c351057221dc16b80c31d42341c0eb8f3117fe21541c9839507e225bc4b38971127a305448d84690f46044c6a484c78e2a1fe2089c7a307260e441ca85a90812189403f8113109e21c4840446987260e542f687a10ffa2d343e88b6b08d21bac33286d887e30d4415c887705ae030c75080bf1e62341c5ff839307220e545cc87890b5241746a490690ff217b41f8833f112a260483543f190ee2ffc75085a91a921fe42f687d91032163c6ef881f0d9e20fc3f786d10a0a0fc43d180fd12fa131c31084e1023a087c34c8aef1bfa3d5455a47eb90ee0d4415c82d7072215a46598971123627643f585ab02a618942f48a65208e156c53347eb996625c448d8967182a21dc79882b917fe0e4c1c883950fd63c862f68409097216a479086268fd70d4443b8d0703ae0ae416b8f3117fe21543f9807f0ffa2d344088839109e21c43f58b6b01a606ac2d480ad0c5220fc271865f0552012483f4cb386a221dc15c82d71e622ffc1c9839517323ab43c485a920ba35245b587d9106a20440d580d3000e02b43fc883f0bda1b3c19f8893112a246c4c08cb2a0df15a4447896d12f62e642c7907910e621ec4c58c9d20de421c01f803b007227d408d811d017e18746fe854313f1421e8448b990b520d443c48ead0ad23ad48435089805600a4001811aa10f420c3d150858ab6316c3ba831b1fe53d567aa8ade9d6b0e4c1c88395057217b42f4861d0fe62d34662882d10322dac127833f025e401475a506f93b225b45cc85a906a21e24756897b20de1e8c4c9908387260e543f7506f87260e542f68b4d132641ba83cc96d173216a42c783510f12) (q (ReplayFast.packedGroup 6 0x17b447885a90b563d343d28fcb169a32245b583530f12093c19c833d058e04ba7a6ca2113c2266c1c98a3f9e9a2d32478c5ed0bde29dc3b1895d18ee255c6378a2113c2266c3c5878706a60d5451f87a511e23f2e13f82890452011c54c4a3f8bda17bc51089e1133628fa7a6cb6b1e6f0d4c37687889e03039c2a84e979be63cda65cc96d12ce22942bd857902560ccc25f8f01107d097e1a9878a82bf1e2c3c3835306aa3d3202ccaa10b4a28844f0899b14ee32e4554805904be25b44b389731246239440f8883117a305466787a50f4e32642f78a5b152e057c54982bf05fa3bc475380eb03fa2d343fe90270fa22a64202851882bf2a842f785a51442278453b82f11d2e1ff440b8fbf154640840af8aa10bde29dc51089e113363a5c5a68b6b1f962a6274bc31b0e362a9479c8aa684bf2a8453b8cb9155201642d28a2113c2266c3c5878706960d4c1aa8a5b04be1e9c4bd897f12462394441891b0c4a188c2498d491d2e2a4c15f82fd1de2043c0fe8fc70a353a5e4cd8a210b4a188c2498b6b11a218940d28a9713c20c6c1ee83a3074a400c2588fbf15463a5c27250039446006400e801b1209097e5508a7719722aa452d85a50f160d541a9878700b228844f0899b0bde17b48018a93057e3d343d2897b11ca220c17e8ef101d607f4100825e9e9b2a842f685ef144227844cd8f4ca0072a842f685ef0b4a2a5c3c3878b06aa0d4c51089e11336426c5b58b4d0e2e1e944bd892311ca3efc51089e113362a8c74b8a9880b3169451089e114ee0e541c8839315262a5c84f896d12ce25c44b9892311ca207c60a891b14b610243fc88cf2006188c802904b00b2077c80884e4a00b169431281a913c228842048b4d13362dac7c78a98a00727841c9839514421ff440b8a9707222a4c2d285e92142400c0afc355019606a40af9005023142862d2904b2043077c8088a98a00727845108b4d0b4a266c5b5909b20962d345b587f92006104c06290211ffe076433c509f952e0e44549831b07260e541c585a5144227844cd878b0f0e0d2c1a9835507ba069484d8b6b169a17b43128915182a427638a87a2a1371bbc825caa31f7f32cc5534cb99542169451089e113361d8c4ab895512be31bc60a891b0f161e1c204835306aa32e43d287a70bde3d3638b88f09e6f10243fc8f211066124c7df4e97a022104437781d91aee146265cca2113c2266c60fc395147f0e4c478cb4d0dd62daa089c5a51d2d002e00582b904160d440898a87143a265c4ee8a850b2a179c84b8b99072a0e441c9896d12ce25c453c8a7d10ee2f3c64d88a5182a246c68382d70f461d8c547831b11e22a043ba8a590ab61894541810f1df523c627e80c7107e15e40e183f48227002c15c820b06a2044c58f88f1147e21cc43e884d182a25cc19d87a70ada2e6251fc8f1197228fc58282b906a2341c79882d712ee07540eb80bf16563cdc4b38c150f4e307c62d8ef69e6f2c7c52089bb14020ae41a8832712a62e6437184990b1e16843f88dfd1dee2c4c3d3850312f625e441f888d06761a1c09586b70fa219845964a3f963e0ae41a8859b173228fc4b64cb9963e2cc4696835105722e643b18c8f92ae25544468c15067615b43d348f1963e0e4455c8ae317b60c6c6478b05065e1dd42ad8ef716262bd428188f1165625dc59788731e6e32e2478c6b71e9a2cb44bd843b11e1323e571859b173225b443b897720952f6e5988bdb166234b41a882b905ae2cc458f8a41137628041938953173212642d08c39191e33967e19068991f223464741138016082c0899097136e28f48238763164e425c51e89fd136e20c4672850f14d241fc842c7a712f231bc003411399ca0c9c1ca83910726426c089887910fa33ec4b9895317323ab424c8595136e27f451e8ab715c20c6c53487750ab62bcc588804710ea2dac83e411399ca426c1c98391072a0ae41a88bff1a0e3cc416b897703ae044c2ca85e7173225b44b38971179e229460a891b213a420406185e71e761894836810f007e27942a1908513f142765cc89711236259c60a89d91e1f3cec20486250ff2054c78741138a1e27f451e9079022629a284dc393072a0ae41a8905b0b2a2e644b6896712e221dc64d88a5182a246c5ff8d071e620b5c0eb8763142229445399099a102030c836c5e70812188c5a68b6b0f9a121c2848578a0b72c9c6968a3d13fa26dc5ed8cfd20d9339615c835119ca425c4db89fd147a2c0c2d28b9912ce213460a83390f4a1e9c64c82850bde416a84bc5950bce2e647facc8d0f4d33961c890951fea2c0c5598add0b2a2e644b6887712ee33927fac2b906a216945cc896d12ce21dc4528c1517fe341c7b28f3105ae075c7fa85e709fa1e8c2bc86d3107d3fd606385a5173225c448d8967182a25b44728393072a27f451e8ff4a12b40d45818b0d2127165482043f5897e0fd45a74181830202bc0975091808e0472847c27d045141f65a6906189c210dc230503f830e05f408e4c8f815202b419f86cf1199002e81f85690416002c543907d148226ec50082b906a241bc598886112da259c43b884d182a0b5c19d87a50f4e32640a680a920c20614647486185720d445cc878909322184483815102b60cec845c2d710ee223a83ecae307222ae452089bb20de2cc41978a6b15ea011c65f896d10ee) (ReplayFast.packedGroup 6 0x75c0618f490f9a33142018fc89ddb25b48414eb589f614f2662cd4f1e622daa418c0591062003a65ac55b1bfa14ac65c80df07f216340348c1989a211f2418c83115da1eb457448318f761ec45a2400f9062003c5988a8f06a20ae465a8fd5161a16945cc8967109a305419c87a518321e9a65aca511422272c5988a8f06a20ae465a8b271dda179c84b8b99072a0e4c4b6896712e221dc4528c1512362efc16b8f3103ae42647874bdb8f9a3d22418c00f106228044dd8a41150e2f6c662903d16093316287856920dd30661428f5e9063212c0078c191062424c542483193ba265c50e85691d6a1e9c64c85ef0ec620c41a8895718de2e643c485a919893066007904318323f5484b906b16053f5684a903520a530660078c190bce32d482d8763136e28f48234cb58a1e414c418850f20a641da60cc50f0f4e414c849905a8b6f1ad460c418d8b2e0632105c6591671003e007897b1936082c3b18b468417003c02c884b0415003e0078cb5166511b60238d05023a030c07e418d824a15ea0afc57b09161602007c05908da057c53a815f1522003c0c6900915221d8c4ab8ca31a9e257c48d895d19f631dc82c89f315861e9c1c983950572328c65487a31522273c52a8a150a1e33046508b3b1faa16da804cb290ec6255c6518d4f12be246c82c89cf14aa28543d187a70e2a3d245b58fb915fd3f4e200842f1f7f011c22f4f87833602f2650c7151941330605f82d903aa07847e98b3a82bf01640af8cc09e8b011c8504f13842a1aca5c9c0e702350fce07687cd0a0a23341f9853c82bf003c02c877b02be1e9c1c987a300b21d8c82c895712ba257c6518c7719f6246c6038d4f1e762e4c789804721423ee47a24f4f841e0c3265cc1630172037a007c5e7031a143c65c800f16510f9e023846107ce118a7a2cb6b10d63d24154803d04513c4e56d87b515f53c0e102876116b63bc26ddcab71f0e2c8a65cc5e700b21dec5c949538572254a650c1e11e85063602c818d19422cca65acca100b1097615c82d706760ce4063818504b9328657187b5165d063602c818d1e2636ec65a8cb90f4e3c0c6508b269e27179c5948b9395c223c63da8b24831b01645c988f11b76063465c846d19431e9c1c983950f461d8c4af891b1e761c54789418d831a32e24a9c34f1d3d06362d3846d0f4e0e4c1ca90590ec6255c4af8ca31236301c79d818c91e323c43bd8a9091e323c465c861d019a254c04b8ca114a1254e2b48f4e91e332e44a98a190bda15a482c876312ae328c6038f4511e23d243bd8a14972701645c98fbf1b7632e43d38393072a4024236501583ae0b62804c0cd1f4a1d8c789895f123610227dfcdbb1f7e32e26a7c2b9069e353a7dfc569019a3e947a7cf4f08da03342f685ef05721d8c789895700ee328c80482d89f4b027404c80970c52047c40f89189e9f0e4c2f685ef08da3c4e06682b90ec641644ab895f1842328c64e8c0705b2075c817803b0072046a6ddca9119832a343da8a7c996b32e465a8a511be63cea65ac46d0f4e0e4c1ca90590a1a1d8c4ab895f1946246c603818d831a32d265ccb0f15ba1ed45854b9382be01624a9c77b168d23c63b189571946301c0c69023202914363b18b931ec911b65a3820b96861ed4575418d942a27b43da8a0c82bf29d453087b514e10166105800b14ee2a8402c8a9b02be2a7c2ca818d08da25ec4bc897f1106377c48d850c88db2a8454f85e70b2a28844f0899b064e27cc3d387a31f4a2a4c1ca8393152e0c6c7df87751546156c54e85031972254c3c5909b06aa40820c6caa910962aa46968aa1153e179c5548595144227844cd878b06aa1d846608fca82bf002c1058059153628844f0899b154229dc2b488f102be25ec4bc897f1302207c44188bd179e377c637888d1272246c28685a90b563c4c0c68a93057e0e4466a8b6b1a92209c52d82fd1de203bc075818103fa080419d8b65169a1e14332871508da1b6266ac3530f12093c19c418d953628844f0899b14b63d3c3b987750ab62a7454c804720c236ec5b587f1101e3d2466a8b4d01e2069c0c6811720ca035266acaa70d761ae45518aa508761c6c66a4f49872a0e4c5a64dbb86a61e243788dbb154514366378a2113361e2c3c3834b06a60d5454b904b14b6143454e86250c4606940d3849316d63d248518a93057e2dfa851ca2113c20cbc54c84e1154e2d3435d86b915462a9432b843b04061a6a7a4c38b07220f7418d8a928a1b2a5c2ad850d0ee9057e005820b00b22a6c4788aa102be3c4c7a450a18972130c2305021944227844cd86f120413c4e2c785e10bd2187430d8a9d0ab62eb46fe854f0a56039c05f842f0802296c54c81191e2611620afc05915362a840af896d1106412c7a4509f8de22542825c5e10bd22a742ad8bad0eea039c54b831b15263e0615f8f8082bf016454d8a2113c2266c3c5878706a60d5454b815f13e61e9c7d28a93072a0e4c84d902196d62a9c5a686b919d62a920afca97154217a40af8a9d16aa156c5fc8a9291e3002c478900592f6326c51fc75f155123c60058aa9041628844f0899b1542296c3b1895712be326c637891b11e21e9c71e839507263f2c2d4909d147d3f2e3d38393072a1e2c3c3862308120d4c2498b6c91e329dc3b1895d18ee255c4468c6f0ad228844f0899b0bde)))) (q (q (ReplayFast.packedGroup 6 0x2fc52689c7141a1dec592909b161640445db85990cb619745b34f75a10a2c6457d876112ae328c7988955182a30844af895d149a271c50686190ef62c942fb85f91f7a2cf4853855914e22c2c6a78f7520f1429e3bd8b250bc229344e38a0d057215442a780e70896429c58584fd0fee3f367e688cca14f1724295864b084613d27cfcb4315f61d844af8c9d12aa30544c5895d19f6255c6518a4d141a0ae430c87a713e61e8c1ca83931f3e29c46a78f450ff21ff44198817214b06b42364f9f8f461e9c1ca88cb15f629344e38a0d20fe14fc29e88cd0866130c3698f9f015e1dec2c08b248fef13f415c80c702561fda851c09f0146194a84dc5c90a59426601f803b0a8101263f48048a12b123c7b150938456422e113827b055142162f9907ca107016c46a50818b0215e409581250b322d8a5b3c2b91e623d9416c8b671a9141fe281907d8ef62c9283cc7f3169a243c2ff84fd16d610342cc8518a0ef20e40d6506f89721304230505ba0b60162836c2a507b1416e57487b71689016602c8007147e416c3dd8a96a0d710ec832c6950eaa14f282fc6b90eed416e0038aa6a0a716ac825c3550f153d6648c8e3d1f1e352279bc97b12fe23945e7891b1b4a3d647ee4df99bf21e1a51fd023000e28844f0899b154229dc5548a3f1e6e17842f785ed0bd22a7454c875f12ae25744aa8c6f111a31dc67d8b59182a1e948298a93057e0bf47788ea719aa039c0fe8b4d0ff221a48258557085e296c42180471dc603ac22f81e9080e1f32829c75f12ba31dc4ab8c6f0bda17bc38782f11442278452d8047200a0a2613f8289045140163fc87fd10d21f5c8258f8a9e6f28fc80287a6947f28844f0899b154229dc1ca839107263cdc2f085ed0bd21e847a487f90ffa2a7442188690fae28fc4ab895d12aa257c6378c771716327452d8a99008e412c7718f8b045240d4829865703d20d4c12c8788a0a7011c34a842f086a155c7d380e7058e046c056883ca0970aa412a8f4d86a61e2279bc393072a2aa451089e113362a8453b8a990ebe255c4aa895f193631bc60a891b1c7a3e3c7a68f371e413d363af895f1236326c71e8955182a255c6378f8f0f46257467d83951e8a3d32824c229044e094415450479e6e3d8a81ec2051de1408e0038059152e408c55550358cc607fc34b502f87f6127421350238f6a2a9a810c43b0a85402677684589ff30b6429081d51ff13d7e27e8518996b10cc810400f817e14c2003c059001e001c65a87bb15c532d60038b2e90630ae42c7856d1bfa0cec05f908a88d331bc4404007801e001c02c8a7d0f762a32003c83106a2003c15c8059000e11a484b8cb50f763d7c56e85a51732259c4268c1506761e9c64c87a5030a2764516902e9ebf0d4415c900915b932d684b83511ebe32d42f785ed204616945cc8967182a1e944ec8a19205f0ae44b3884d06720a1419d896d10ee3f243f98b4d105a417c2809027025e075c82450239ebe299265ac7a712f231bc65a4fa5884a1a2a7afc35105723d7c3d390091f49335e66b8b989f4b3e9415c9081212e26bc4fa907e9ebf0ae41a88f5f12f511a61a882b908d22b742d28b9912da21dc787cd2b14c111a63dd8f0f14e20d4415c8fa508d227d4804c5a5019a2e647f9ccd705ad3e9651a85a5019a3e92234c2b921020d442018b9912da25bc43b893d1f922efc16b8f3108d13c3e7f98cb512e2246c4b38c1512da28341a882b910ee0b5c1c9839508063c3a7f9c351057232d44b68f5f90ee0b5c75fc0cd161532d65cc84038b4a2c2a003c8310f06003c02c80070f8e100c2f085e70bd226a45178ae115be156c2a78cb50b1e17145cc896d10ee25dc5df8ae503aa1aec5d54403880629823cec71908721e7467544038a1e100c84b908488070ae48408351072a0e4c4d38a2d13da100c57085951ebe2e62201c9ed145a269c2878351057215a475f84030f4625ec4bc887718de0b5c5cc80bf0b1e37f456d900915bd100e4f68a2d134e0ae4840850f06a23fcc3bb855b15be2b6c201896d12e221dc5e7891b05ae3cc47c780c31ec641a426190218a0a14f2201c9ed145a269c2019009973216a40238393072a41e466288bd20f93fce4f68a2d134e0d4415c86b91fe62b9c6e686f10e321bbc7b14ebf945e26a41a882b90eda1dac75f82d7177e25dc05f81d515ca14b42e28baa9d7f21cc75f89ed145a269c201c393072a21f44b987ee800f003c41880590f76001c2f38b250f76100c5384fd599da14ba7e4c02b005a0b6a201c7bb080511a606181d708d132d65d68dfd016e32d2201c2b9210217a42f685e70bc228344e38a4d149e272458c907f0ab6153c5d683911e9210bc55f8103196a163c2e085c51732037c036896d0a5e091c45e840116d62bec2718458800f01640078831000e100c3dd82b921020d4450689c7149a2c942ca909717320e541c98f5f92da259c4b88877114a305448d82d7177e3cc406181d720d9001e0078059000e100a776c98b1171100e3dd8a70800f15a400780590f76143c418835105724204201897b12f225fc43b8c6f111a246c5ff82d71732001c3c480bf0186163c2d483951bfa3cec82e833f0d9e23345068b190a0a41a2201c00f00b21eec506800f106201643dd87a30f4e0ae41a889c7149a2bec0238eed10ee22f45df82d72142) (ReplayFast.packedGroup 6 0x1d844ab8939190b26bc4fa8a350f421dec58185f71eba3d8a406c7b315ba26c451b89af13ea28d41ca838b0ef62c0c3cf85f71caa0abc1ef86450ea61ad43b08fc51611110e15c8443190a1d841c88a55142a0e4c1ca82b90c32255c4af8ca3193a0b5c05f90b3165217dc2f987f3103220e453a8d4f214a2bfa221c393072a0e2c1a7834d069620342f086190886295453a8aff008e1d844ae895512be31dc67d8c15193a41bc3f9807f107221c40d682a9023e0b4477144438f66172475f909b0c56193c66d879e8833433c15c80590832295451a87b30b921dec51e84431909330637a879e88870ae41a5832b0f3e1bd452281e1088630e220cc3910716433c02c84191e8233045878a3713622acc56e8b070f661bd484e8377186e395427886550c960f2c1e7830d19b21d3c351829f09b61c9a84ec7b30f3e395415783df0c8a38543a74cc1857201646428a75139e28541c98391072a0ae430c8aff008e1d844ab895d12aa257c6518cfb1316305464e8d4f05ae0b543d190a1017e075c3f990b3103220e459481ad07e611b2642c5c90a5a02fc71344c3855e1d3a1f9c5030a7e14f41f984c31e9110661c582b9069620346428cfd083122ae2358f62901b261c4e98a1513ea27b43d985c90f3e329c29685b382d2126e1ef87410ca910663b1841912f61e8c47e832b069a0d3c15c89571946126c38a8f491ec620340af850b0a12034c80a87cc8937255c6518ca907220d2c20c8a6512f61e8c1a6834f072a0ae48688ca121ae126c6608ac288331d8c4bd893b11fa0ca4195834d069e10642d98f6302be1d5423586df093215f22d9c97b213913a6281853d0b0215ec261848b1ec510663d1834d069e0e4c1ca861921ba436c38a8f491ec61f6c3f988ab11ae235440c88390b6606b486c87a307220e5415c86190831126e3d9879f0ef61bd4590441992ae328c16c81e112be32744ae8d05023213a407e800d0162106446686c70da6126a86fc20d0552088a40ac815106a03f40d68118a1bb0d3c1c983950572186484e8f490fe620e40d690dd017e435c86d50dd92be32744aa898b12ae328c16c811903ae0fca86dcb0f0ef62c0a86cc0bf21af14b4868c5c90b722ca2867c7e7151943260668e269063070c0f347e78fce016441890c8a0af033408d500595c2433455b4fdf95ba43345594c81920e17dc7b14831990228344e38a4d200a20c42af8fdf161520c652689c7141a20c47efc35105723f7c4b6896710ee213460a8bbf05ae0ce419d87a51932075c0638185050a1ff47f087d09fbf0d445cc87890b5a16bc15c886110ee3f8416b80c720d12186447897b20ad20c65858a4d138e28341a882b90c3220c44b6896710ee213460a8bbf05ae0ce419d87a51932075c05f80a9030a0a143fe87d121662c942ba8fde90632c2c52689c706a22e6443085f310622c62802ca4d138e28346408351057218641ca8393219e157c2ae8a7116162c6457d8d2b019a17ec1f6887b0ff225b464e8833173234142d781ac990343442af855d200900a6015802919022ffc8398992a1ab0474869c82511ed40161a882b9141a271c5268a7116162c6457d8d2b09f60fb4023887910e620f44b6897b18ee262c3d389f30f4614f41ca83930d22130c80250d186a20ae430c8a0d138e293486787a712f625e4637888d17321e2466a83390676054424c87f110ee0d4415c8bbf05ae075c05486cf0fa23dec7f08906a19f0e4455f8ae9219b1ef45fc50c98fce01648648351057218645a18a0d138e29343b1905912ae2554637888d182a1e2482b90cb92ae31bc5cc83510f12126465189531ec617dc81c83f0a1931f9c1a88b43141a271c526876320b2255c4aa8c6f194630545cc87890f4e1e8c4a984990e2a3d8a863c58f173143162cf85a11ec5430e4b390c1914a15e285fc89512e542f60478108a177140c3b0895712aa31bc4c58b990a7a056c2cf9047886e411a3f3c7e7151941fe619886496cf13ec54047e796ce01643f3907f15d142e626484f4a0ff41fc5a250b79bfa14bc2e390b587f2109a859c5b90a593fde0668ff69007200c2ff50858696341a83fd07f0aba421458c507f8f7a0ae45fc8abf072242cc59b81e10cb21ef45fc8abf07220ae453890b510e6328c41e907f204a2c6285ac2b905b202fc066909b161542ce3de8bf9157e17843bd8b250be61dc458c86b70a9e2cf421790b18cbe42be3878e428fcf1f9c57443ed808e13ec06682b911ca207c43b883f0a3a046c16c8d4f1e6210341f680ed20cd41ae6ef8bcf20d51f9e5b387e700b130ae2088c2a9167033420888b2a15b309c28e4e7b906a06b23f3c7bd168a271c5268afb1cf62c64635855d14e21dd4023831b14162afc4bd8f8312462cf435b8b3703c219643f34e7b8f7a2bec15c907f1cf62cdc0f08659119a20f44bc891f14162edc18d8b0b0abe1dd273dc7bd20fe3be459e86b7065e282c55f8e7b14e12d9e5b38a8ca0b718243038fb296cf416c5b38058a1572e0441d50a9807200f450281e1044d429e0668d048fa71bfc3e950a3823620d40bd81ac9f3f05a432a4f75881a1162315c62b21453afe018803513621724299462b813e028c315865496cf0ae45a18b4515f61d844ab8ca91842328c7cf908516323dd459b81e105b22d9c2ac8ebf14e12d9e15c81e105b2)) (q (ReplayFast.packedGroup 6 0x16420c815f06960fcc5a38815161e432453a48158ec6255460a895d19f631dc4ab8ca320b229d46a78c7487e70d2c15c83f3139a294c5758c370df620545868e0b16721dec59384fd0cb220f44398d2b14e5382e586877b164e13f45398d2b019a21cc43d883d1866197c28e8b3f19cb100470c48158df60ae42ac877b16362c9c28185f31df22cfc3e78b3903c23c2a3e7c4231c310fce1a582b90ec63d044ab8ca305ae0fcc0668a6d05720d2c3b1895719460b5c1f980cd14c20ae41a5876312ae328c28682d512ba33ec4aa87b303aa1bd47c6834b0d1620542008035186e121440c87cf007e00e422f89f09033027404b90708f9f0ae416b80c717fe3c6481b906887e70d2c15c876312ae328c16a81d717fe255460a898b1e821f3c5838a05148a15643bd8b1514da2c8440c83f30f451f3e1a582b90ec6255c65182d503aa2ffc4aa8c1512ba1ecc1ca86f51f1a1dec3e7868b102a00d46728423186e2982672ca3513ea2c24581870f1f7a32862fb87a2990b17242e685bd0bba26c461b8adc8f9f1bd47c682b919462ffc67d877b0d16100440a87cf145a27b45738ae115b63ef4023843908bd205604280830e4e382a3e7c37906ee1bd434580350ef60ae41a58ca305ae030c6a78bff186e3b7c2428a3513ea3394581415f87260e441ca82b90c32057c50a8a55139e2d1c53a876320b2255c4ae895512be3084651893918ee33ec5c58c15193a353c63a8b0f019a43243e782d906522cec0eb88151db226e40ea89cf14aa28547c68b4119d61c64260869d043e110c57f49b98dc626e263ac9cf14aa28541c98391072a156457f8b1d008e110c21d84370ffa01fc3eb887108db0aa47c5444388c2117c25c909482bf0e4c1c8839507160ae40af8aeb088611b458644438f6615642e4877b16361e7c59385030dc61bd459c81e10cb2406a0afc15f088526e638a87a3097a1b720afd0590a1a0ae43b1895719462ffc4aa8c150716057c2c786410b7a3ca44dc8ae1145a27b427e8fcd1ec126e62de85dd0b1e1ecc1ef82af1caa26e427e8dd71329057e1c8839320b21f3c28682b90ec6255c6518bff18421ecc3cf877b0dea2c845028a45148e29b427e80cd2192233428d815f0cce17dc76c44e98c8231d2221c7b308862b742e4877b14c21e7c37186f509d1110e3d9838b0886172432085bd0bba26c463ac3df055e3952221c4430ec6255c65487b30f3e1dec37184e914da07846cd44e985721d8c4ab8ca317fe255460a898b09d23d0416a8b07140a2914590881903ae15643d183f3162913a63b189571946353c49c8ca920b20ae4195832909d220640f0867b190a0b64424c401001d20665838b210ab220362f98b1489d31d8c4ab8ca31a9e0ae45ff8955182a262c4ae8c77119632a482c83950f4613a40f0901321523282274cb07140a2914590855909d22c52221c7b307161bd43cf85c90b7a17744d8880d213910661c98391072a0e2c86782b900b2106422189cd14a62d1c57587b308da0d2c61b85cd09e21bec32586550bc20f3c3a78a730e1a31d4695446d94e603343bd8b2709fa11b459c81e11e1111b652989cd0ef62c9c27e87b314a2284437a89f70f3e1ad472a8afd167e0abc77c865f07be17dc2f988cd034a1fcc40e8a73103211b2221c2b908860d2c8648a7505720d2c8648f41109229b27e2c4f10ca921263cc86f505720d2c3bd884915c213f480f48498ec21ecc37a862b0696255c4aa8ca3182a0b540ea868b006a30dc278864b0caa17841e78e0d0f45110e15c84431e82432453a8a6d0f660ae486486f50f3e3f1427e8848a03f30e465188cd05aa197c0ea8ff99f1a2b9a424c7b30dea1e7c2c7876112ae328c16a81d5203e1a2a221c39307220e5415c8619069e0d343e78443142a273c59d8a75019a1d8c4ab895512be30846518c15193a0b640eb88150b1e2122455c7a319d61c344558b409db33d8c7a48495204e1472455c6b50d521d2434684f107f2109240ac0cd1e5234fc6979027102921261c58a75019a0ae416c81d703aa2bb43df8a5713a2126c7c68b4110921e8c2f0864f034a40a2424c9cf14aa285415c87191ec63d248138ed91ff1126e3df849b0e09110e1c88393069a1f3c221449b8366126a3e7c2b90cd207843b0895712ba25546548ca318ee2ffc16c90a9018e14543e788cd109221ac32e865721bd110e3d9862b06560d341a7815f0bc2110c57289bf140a2704522877b1a32329c590879f09fa17dc2c78f6308d615fc67e88fc888730e43d986f50f3e163c195834d069e0ae465188cb17fe110c7e284fd0bee15fc46690a1145a27b445550a18bee0ae45ff834d069e0e4c1ca838b13ee1ad4235865f1ef127de3d986f50f3e27dc72a82af07be19143a94fc58b7a29a27aec2af07bd110e6518c21019a3fe20afc7630f660cac1a6834f07160ae44ab89551946232c60a8bff0f46057c2c785bd19b62c8437a844299b713f42bd444395c226e484e415f8f3e1dec37a8b21140a291427e871502be3d8a20cc3910716433c02c8419139a294c5a38b0d15822bac3d985c90a5a110c61b837909e219541e5830f0b6702dc06f44438f661e7c2d98ca68833433c02c84190bc2110c5878a3713622b743d98d19194e336c7a08b07101a1e6461b84f10c95336e587834b069e0d34194880d160e) (q (ReplayFast.packedGroup 6 0x57c30c84189a030d443c1832717321e242c786e30a5a14ac0b780df070e02dc13785510aa63e343038cec88333c1c20c4cbf92ae0ae41a88ca31f92276450c903893ef0d4415c90c91a5621f44b98ed687db0fb44fb8a7302be14361a8839505721d944ab895d0a1a31bc651888d19f62e643c48fc905ae166c2d685130a2e233440c905d0d9e0cfa4fbc3ed02be0d441ca82b900b2186486480cd1a5621f44b98b990f1227dc57e4443884a1a321f6c15f06a2433c02c83ed08863a1c4e8c3510572186475f85591db225dc7e48f3105ae2ce45028a4515ee2c543b1804712ae432c63790bb197d110e30c844315d62b747838a6088870d4415c86190886299453985590ec641644ec89931432298c5338957219631bc6518b990f120b5c4a990bb07e1110e30c8443161a10664d790590831110e3df83510c3215647838afd1636011c221887d12e61e2443a887d12e62e641a8878909321b8c4398c151316294450889cb07220e2c15c8c2b167e3e344e880c9120e3404281883c98572e640238c2b197d110e0238a511422272c1a882b91a9e2efc79882d703aa075c05f80c31e162e644b68967117a30542218a53139a1c142e58f089e170ae41a882d7017e2efc0eb81d51e62294450889cb0c32163c218878912da259c45e8c151e12110e7c68b3f0876110a784cc15109a29445088a53139a272c3df838b0e0a06cc1ef81750e820484328833f0bc21e8c38a86d51e9220f428287cc88633cc45288a1113961b8c24c8f8d120e41a47b18b3f0a0610c45f24f0786a20e4c1ca82b90ec641644ab895d12aa31bc6518cfb182a2e643c48fc91a9e2efc371849903aa3e3478380471e121e8c83782b906a21d8c4ab8ca305ae02fc6378b990f1212642c78fc912ba33ec82c853120ea10047b1803f08bd3c267a2870f1ef13c1e51889f115f23d8c6408cea87db057c1a890cf00b218641f68a2d13da2bac4d38f4115ca2b6c3b2895712aa31bc6518c1517321e245df8f3112a60fc486286e31a020754865879d1ff10fb61f6849a9d0f29b47a08a728937057c76c89771d0e126c59c4ed986a221f44b989610eca3b5a743c3511d0e3afe5868f41160d3a1e15c8e8687db057c1f68a6514e6382e3b2895718de328c34ccb990b1e0ae41a88e8687db057c1f68031006a27344d885330937163c82043ed87da21f44b0849b0ec62c3224dc05902be0fb443e89610d32126a680c499190231d636387a28d330d4443e89730f121a645cc4c2b97e6431234cc58f072a186434c89f790fa25843b18a5110f632748448047093234140ab81ad106a21d45b549d1808e21f44b0887b193a1d8c682811b1582069407383df1cc60abc0f949b989de340240acda70b1915d62a984d719d9126e3b08afc87db016486787bf0c56057c1a8838b057218645df8fc91e620b5c0ea81d7017e030c20c90b307da126c7c6852d0a5e163c2e585c7173201b44b382af07be18c4322874f0aea153c26c8cec8aeb0ae44c58c15107a15d402389b9115620524dccb1b13f22c5c51c87610cc2432c3e68ceb1e9122ae2f9853d007e10ec219843714922f6a40acb27147a34b465f457595e628c44f88af915e219845f98bda89371efc31587050b96126a20ccb0d146a27d457780470ec6255c4ae8955219631bc67d8c150f462e6465f8f4521890fb63df862b06a20ae4859852d0b1e172c2e38b990e0a01b44b68967055e326c4268c1507be09d4322822d0e9e0cfc38687610f4615d4593415f8722433c15c805902be1ee420c8ac315da13a458783ed069620542ae8a75163a2bfc0668d2b09f621ec619851d082232cc59d48158f722fe21f6c4190f720e445618aed09d22c3c18d8a57139e274452a8a1507160ae453a83dd07b606940d982af00da12140668bf90aba2c7457f83ed09f6341449d897b103a3084651851d1a56331416c841106523d240ea8b3b137217ec45544e98abe2fe220cc391057210641a584e918ea157440a8a6115be2b6c0668d2b09f621ec619851d0802104457286f50d761a1240ac55d06961ee41c58921102a26844ca89b5065e34ac27d86bb0d7221cc41e89c10cae271240ac34b0c321dec61b881513ee21cc43d8c9d185629b453484fd1e0d30ae0668c2b1e0e1d5427d8ddb1a1930ae55d8af70636011c5c9830e93ef34ac5368a6914c619640f08bb709fa42aa40ac7b90d761dcc1e48cd889d310643dc839105722054642834b0f720e4475f8cbd1fbe13a457387710d762b940f08d0710f22e045f888b3880214aa274c7b90c5630dc278865507961dd220cc3910572106463a855d09d226a45178a6115be2b6c06684fb11662b940f08c2a91671ee437a86bb0f3e18f472a875304d21a1a274c55d0f720e2c49089f709d227044ca89b5135a078445944e98f72382c274879e9c171ee43bd89f70dc6329c0d983dd06363e2455d8ed3156d27de35d89f698eb1ee415c8cbd18ea284c573828d0ee2033435d8ae515b6078420882d9183a2fc263ac7b9197a0e4415c8bf913ca267c5128abd0ef6401427e865f0e1e3be441e883f0bee21cc47e893b1e923cc47b28b6b0b3211ac7d183350afd10663dc8419102b157c2ae8ab315ba2c043bd832f16061ae42f98fa088331ee43158ebf1fbe426c2e4879f194e1dc40b483f38e7219520afd0cf0572) (ReplayFast.packedGroup 6 0xe4415f898f130e009c2c884fd1a7a30a44708c1516b2229441e87ab05fa15e40e18ea701de03ac1fa50f78026005400b82852083407c4a25029934a0e4415f85e920513fbe00a8013002e26941c882bf1fde410480f4fef802a004c00b87b10ee23fbc47d88f521cf1c3c5c75041934a0e4415f8017002a004c2ae89b511fe17cc8144d1f88223c22142c9a513420a1468f899d208243dc4e650419342347c4ce876312ae326c63782bf072200c401982ed069621843c44d1f8c32005c00a80131a3e24741a88391057e263c4c3802712d21d8c4ab895518de328c4468c15173233543d289f31932323c4a9849904ba241a68fc35107220afc00b80150026347c2ae855f136a26c447f8ed781e6033476b4d1f802e00540098025057e31641a880350062005c00a8013208214bc4a64285934a26841c882bf131e261c00b8015002626f48888905212e0d448738b991a3e25b44b38877110630544268ea519320cec19c8285169a322416b82fd029a0602888c9a513420e4415f898f130e00c400b8015004e004c01990f705da24741a5876312ae2554637888d182a2d643c5905319aa0ce47528c9905f616a46a482810ff1443e17583b505d944361f48472a217222417f5109a1ca237287fc4fd21fd441e0668994a08b17ac822510581ee14fa821c9bd002e0054009904317322534881c58f1ad144063ec889906b543fe06688d6a1ef00c401990f6a1fb371c17650fb806200cc87cc37505d943de18e82eaa1eb0a541594ea3872a3a8a879c4fd0a3543c624784911b6943be0ae81591b4943b638687a8a1d70d444b450e9872e3a9c3d250dd931e261c01387a1051638f486e8624a1cf005c00a80130b1e16946b4894ca1cb170c29850e398de19ac3c350e18a2e0b62335cc21119a19ac28c50df8ec6247286ec17d16d9436e0f086591b4543660f08da2a1af1574869c7bd195d432e35490c58d5e1c7c10b4e0d8cae08147788881110a32a463b8cfb171619cc11484630d2e1b8c15284df1c1942ee00b801500260092855c65b0cba2d92652c1e1194a0b62852c411176e0b643aa90ac9b83005c00a80130d7223ec6e088f4a14323a4290509da1a6046a84ac43b008e033427d887910e621ec67d898b186632742308d330a36341426f85e10b1e069483ac6510ed21932839d07305b1410635d9041138141c62af8e3ea0bb21944338d56925713ec066892b1b59416610288f4a09f0a2c5b650478d3603c47d35041802e005400986b911f623d482789aca077104c2058b62a07320f44b34b7989f636b45bc8d3ca06f197c7175029802e005400980f305fa221c4338dad0a06407e3bd88dca00b1564296500183c6366a385c06900ce1c2a7fcc5411fbf38b434d4fcd8876011c34d8fc9800a11827dec43d087e2d3a7d0c37b06fa01b27b0c8890eb53c2e27e8f929e1313ec0668f0791d2147276cc92d0d2d3b5e17e8b7711013afe14081c504693a1e49188771d0719d4711c75705a9382e0ca81b49a030c645e6830d016e0ea40844cbfa15619ca659ca43003600644a14c81857620fa5b0c1db16c131fe3d281fb1c45309e1ab86f10f112ec632e82bb119927de18c830c93a300fc5b5883292072d6441e82fd05f6198407580ef1711235e1a8859b11570b5c613851a90eb065c083483389821a660c58b4c8a1b0bf414382fe89371414219854088b7030c15e82d688331eec65943f78a5a14bc0b98c7e87e33bac5d843ed8cfe1a04257415f82be433c02c83ed07ee0fc459c8ed912ed0fc61a88f41137e2814522903b13a20fc21fbc41907ee29ca218c01b003a01021fbca5113960d441ca82b90c320fdc0668d2b10e621ec43e884d193a25cc5cc87890b3616b42d78afd008e341408d81ad106620d44138b6b030240021fbca511422272c1a882b90c322c342ac8afd1636011c218896d12ce21dc45e8bcf182a2efc79882d71a9e075c05f80c310ea2c9c2dc85310802126c22d84b91e923d8c3e684870a0a19941fb449b886610dc5ed4431808e294450889cb06a20e4c1ca82b917321e2424c843110e621ec426898b193a126c682811d0192143428185f3208e14f2286c4990b62241c481824f104e060419f449b82ae06b441988350ff2235c2fd84371d3616c2218c3510f122e6415c8bbf05ae353c0ea80c3086110663b18419197e0fc63b1895718de2e641a887890932328c4a982b905ae3f2482c861914ca276450c8a630ab232041f890bb14cd10661a882b90c32432420c43ed87da057c1a88e8707da057c4fb849a87db0fb4539815f0a1a0fb40af8e0b14c90fb68678059064e057c3c183ed07021efc1a88393072a0ae430c8699219203346958a1114a221cc43d887d131632744b98b990b1e166c2d78afd164e34140d281ad0c9e20cc2f086010ff22c6c21b8eb48d33433c02c832702be1e0c1f683810f7e18ac1a882b91d7e2c3457e80470d3225b443b88bd177e0b5c0ea81d7017e030c4554c2b8bee33aa455ca51142227344e5852d0a5e172c20087051f1a2cfc22f8439086a2f6a43acc150a0617cc45587a30a7a1ad47414699961a1a64439898b1a020d443c486e31732163c193878315fa011c1c88ac114a228444e5838b0c322c6c76b8b3f10ea30aa76bc3810f7e3e3413781f3070e007c731816b13ce193a75fd0cf00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270244cc105062918461ac80c905b901962fd8cea80630a441f0400b801600c401a89c1135a26c42088017002a004c48e876712ae30844d48065128a43ec482901f09fa441c28e40658ece255c65480351405018e2cd88ec8017002c00b8015002600c448e876712aa30544ab8c6f13520a14308890500ca38fc2ac89bd00c60e2c1ce89a50f4e179c46e889920862512031ce3f0ab2005c00980150c220a14031830f020a06dc4cc89450efa408c4d249998f0626641a591030f1526661ee83d90e8a1f02032c017002a004c018891d136a1d9c4aa898b12ae31bc47f806501ce266404990f69333005400980170c2224144d28017002a004c04988dd113235a486389448127140c8ac4065802e00540098031123a1844482850f0ece255460a8957194631bc01a89c113520a144c7802719a60c3c4d2838b1a9e454446e8ccf1132251461383510f16454c8754031801626b44d48285002e00540098611120a024c018894d222238fc3b4899900ca334c00389a480cb0a14032801500260424185808d032208641f086b9056526661428013061a0c441d28108806326f401a89c1002a004c00b8611120a104447a80311332249c61985190b2216948204999806a27042088017002a004c6e04093806a270400a8013002e184448289ad050a1ef447f84e9136210440668093124e24a4619887d0a3a1d6481482d88127005c00980150c22241414287bd09d226c401a89c108223702019c1e1214a1d5c5db400b9352002c4e68bfb217500c601a89c1002a004c00b8611120a1d646528994801726640188033228e42ec01a89c10ece255460a895d18ee255c65489a903c2458c6cd8035138207844d68285002e005400986e30dca25143da8e4f138a002c187830d03f6085411182a51d8e0f840c8809280170b24142839d07460e944d280930e3a455c0054e4f806a27041428e4f03f60c348b2c38b1c3d393e7278455044d458e01a89c122c307848afc6590ced457626f82a50e99456e203865b0ced33260738cc8a2b317cc29f515789de1d228aac43508bd37066e08024a29f039c8a751538dde241a8a8c5f30f4d453e1c5830ea29b140c2f1853ea297001c48251498b4a36d28a3c2eb1339451627d8540a23b05f40bf87a69fe30334899485d853a086201ac0351fe2273201ac035002e00540098033223a21744d449c984320c5242ec017002a004c47a9145120a1d844ae8b8b0e1e40d44e48957127231bc01a80330d161b8c37a8945135a197c3c3896906a21a5434b86d906ae0d6421a8439091621728a2c285006200cc18b82ea9ef7163c3c349878362193242ec939131e261c01387f11a9221742158ebf0dc211cc3e882bd1ef5450e35a8688a2830b0c28088cca27f12d4273513d880a2d8a89dc1fb060144e60798fdc9a8f011c4408885110e308467d8c9d10ce36d47e8811d1fba163c26f81a51a8d44de2cd878aa26b1eb465e513389fa166c28d4285850a26a2898c0c70ffd44be2d28b98a25b130434a506783ba419a895c5fb086e14f2884c65b0fa1437620587d0a0e31e9c64c88029fdf16e42984b75819a13ec78482d710e621ec4c58c9d16e923a606688e91a7d3a4618f877493431df446f4285802e0054009828513423fba6b1c4fd1a7e17cc6b148c5918a0b62652c0cd1949268600a8013002e0a1488489cd13423a444a68d69002a004c00b80331d9e24148388e3f11fe26f42ad89b50bd226b415b858f11ea44ac48c896d12f63e3c204878b199e362c1ab90dca257011c2f480f3131e261c013881f110622f45e7811b21ca0bfc28690610a7e126c05681fd169d3a4688489cd1d223fc44e05129823621fc17f4ed9840a3b627f8c03500663fc43445127840a449621d8e94a24706941528d349d2326544d080150026005c019828522122734767890511ea1b9474850a583c24292748c2b7019a078416c887316b2439443b896d10f6327460a898f130e009c8918c2722421e1c10083590b4a16b43ec8b6b10722d340d68e911931448e00b8015002621cc43b8b5912da0bfc3c380e701e616942cd894f137a23742ae8caca2433fcc3c45109850a00c40199109133a0d7c176511f842e1aca501c9c1002e005400986e51405442614289a1002e005400988f52212270401a8017002a004c019911b223b271434486b50049446e3b0911992ba2e2c71d5109802e00540098fef03c20adc193898f004e1d844ab895d12aa25846548c6f194631dc60a8b59184e0b6416a8359222a2dac6a487f110d6209c4569117132a0334061812d22121d5433b83eb082a3b8c74482a8a22f0e6417e81890f4d4456377882f222712543c35109856e261c01388cd1762196c5b280eb01861ffa87bc77f11b943961cc80ef05f936f63b18dbd0a81416600b801500263fbe3be8944987b163c6eb4899806a00c487243f5819a263c0138dd70a3a057424a835d86ba1f6444c42859342269414283f5132a005c00a8013123a251461e894d1fde26f42e48d68987b004c00a8017128a247487d890507220afc01980cd17be0bec85d8c3d13821bd47c6905911f530f661e902983c226627f7c0350062005c00a80130ec6255460a89f30bce44221fac013002a005c1428945134a268487d89051fde26f487b89952052253c1fa894d2223156c71f43f58bce) (ReplayFast.packedGroup 6 0x16b42068518a2fb1adc3b94e1da1c6105a411cd390c56208c29a850f0146028404f8a4f1c3a19442f0917d0f461c343a885631046286c4e98095131a1aec35c8a33148e287c52589b10876411c45c517d9046028c04f8d391c3a19442f08a4f0c5613ec50d897b179e326c6d68a271b42466c827c419145d38762878d390c56208c29a805f0ac537760738c7885a7262c60a82d29b5f07bc17648239476208c5298e1d22f936664bd897911ca31bc67a8518992b32548994823943634e44118a3b0f96295c4e980a3013e02540418081131a021432885e10c0228cc79a859b09fa1d8c697895712aa032c6108c6f1196305428c91370f0e336c2bc87a30f4e103412d8183097e413a6a5c77f1e691f2e6cc8ddd14a6352c371862b1b5e291c3e58a3b0ab228dc51984110eca255c654919c8f97028c04f91970ca2021404085350f9546763e4867a9b5f36bc6a54ddd8c56157451d8ddd23370bd45234d4b8146027c8cb86510c5602040428d4b14a615743e551998d6a1c9a6a5c75f12aa30548cb80a3013e19442f080a10f461c346a551978b7a17728cac2eb016e366a44ed0c9019a22728c9c1a70c4946463728674a31f07fc3e84eb3994631bc1ac8eb305b946362bc86c90f45462e84184e4a3132e2c4be8d8aa30f13ec71851858bc2262c69951838b4a4606208867322ff2e044b78786a2fb1574315517b857e41428bcc8cd22ef22045bf4e01856e0ae47008a26a2eb140c7919150a02b0aec80a5173889a1aa267ac40119ea1e1a6d8c6e30e9935666ac8db0a2e319dc3ab82d898e70e7418b806722de058c0b4834907b20a3c63982e6a2df0c5c17449858eb226128b6ce3b155945ae188885d061d45a60b88d1522cf0084070515385d60b9c0b79152a2c70b9c8acc36706d201b28aac2eb05ce1a1c344816f0956454e139806ca08f2ee44c590650a7a150c38c87550a0a141c82350659772262c832514785420ecc0478724a223156c2955107895a05cc0364f6f8a123dba0b0c58d0efe063c0b08140a2071c7430384dc9e0b0a443a641518b0215e40c181511e0943ee27e8b48a1ef1e7c86fc5310d060bb2863c2310dc142ee217843b156a42962ac854e9ae71bbc6b9508b8f760abc1ed489b86a20d5c1cd889b1a91416e7c786230c4a13840aa8b6ca0b3289c00d8019003a251a821c5b920094106017802d0cf540a63368e22a0470674083501f87222d5417d870d19e5406606d80dd028523fe50d801b003a006447f5017833a04227d9c16f01bd3e8622a82fb05fa08140798a6e88ab2c5c81e8aca87e3100429880bf023e1154519400b80160fc276fc00b1f413a2e005905a8863002c21847d380161f4a1fbc00b07ed395e00590169cab002c7d94e4f80164062726c00b1dbd0226005808893d7002c4f540878016021a020c00b0081022e005808a8087002c0214e4b8016392a022c00b0089262600589889c7f002c72b470580161c126e0c00b1ca9366e0058e4c994f002c6534c37801630da5d5c00b17552dc60058b7080db002c0364ce398de23343c38ead07d616a42d28e8a99bb12ac2134b618be61e8a501c165028126761228274828f051c01248db86ea0efc5b0414780160dd404380890f6a1dec501814711ba0c5c46d80670dfa1e7c66e877d0b1e0f7c12281b704ea17240ea81f1129a23e427e899d0cb2256246dc00b14060c5c0a387b506ea021c04488db19c61e7c65386f50efa07d41d982ed1ad305a41ef4ce38016280c18b88db028e1ed41ba8087011239544a183df19bb1df41d9494382da06da0a3ca03062e251c18e891d0ef61ed41ba82af07aa1df400588dd010e236c46f8147057e250c3718ca70dea23e43ca817501ba253476989109287002c46d879f1caa250c617c5e71ecd280e00588db0ef623743da8375010e010c0208089185e0abc66e879f0efa395472b88df1406250c4a682e705d20c542f384fd03ea05c44a3806d057e12a434286b51df223ea66ec6f519af07d41734c2f8f6a0dd43be8a0307b52d860b482e894070c441d94699896e1a624e6c1f505d927062f486229353104c2058b60933b23e4208891092a31504260853e920b2ed44a88904932b03c42fe853e931f077c482c1d916c523d60ed82bb05b113a6671851c850b03344e64035820a0c3a013c7bd09d1004e66b8bbe8017265400582850026267418b89a8802f234400ac0471fa244fc22f4013804e24144b689a9006a2704142800b002e0054009831b123a23d43b3895719463cc446f877d184e2512482c00b050a005c00a80131936252c18d90de87eb065c0844027802e0054009800b050a252c18d891d006a270447a876712ba31dc4ab8ca3195207841fa898f004e241416c80c914061d5433a8677092e0fac20acb6b0fe221ac4568415008e422c7714a03802e0054009800b050a252c18d891d0ece255c46680350cb22702482c017002a004c005828512960c6c48e8035138223d43b38957195207843ab82b90cea237c482905887eb00d44e0800b050a005c00a8013019a252c18d891d11ea07843b389571952308465182d905ba1d5c3ac82b90cea146c12d878507e927362088c2f0065271621d85e38a06178c29e49bd889e155a4dac0e7062926c621d84111f7d26b666e8696934b011c8aa49998bf21e9a482c0350dca)) (q (ReplayFast.packedGroup 6 0x1742ee4e13857e407a0afc2c902bd235e27e88d6800f0b24003492b856e24aa6c7c6b720551c8e37490008e4301740b1806c8bb31c8404887228bab175403485d89b1313f4840489b86b2226a6bec6572301263e016898e935300b44d44d4b807e3ef246bc2b911ad34c616490ce998700b478c4bef807a3e9a52bc2b921fd294e04c8e12949f270c7bc47cf8dee1f3a523c3ef1e35290e32f8d8e8d33027434c4833807e20ca517c559213528ae2688e4090eb02ec43a4a2380ba006c00c801d11f5274e02e801b003200744a543f581760fd24c6c05d0032007400d89889047017466145dd80363952007c00f05b1028e41288ea81431694614409f8f4e0e2c628409587223bc2042c34b017e0ba2041c01f03de366a02ec05d145d020605f852080bb36240408d7d0102017452380a3014234c452740819a96288c52780810f6a1df45f74081949e294c2ee8a4313a602540418081131a021452b809f0ebe255c4aa8c6f182a1bac37688230f4a1e8c2f685e71e6a1dfc5158a4ba0a63d8a411c09f0e1a1c3c4118a4a9ab7179c2ca86229a97352c6c48a4f14ae017452380a30142020c04287b51ab61d3a805cc211b69352e52785dd1486294c1648083010202140038a2b20160b2452985dd000e28ac04f86e300ba291c05180a10e9a1ad4525870f0bba290c0418081010a352a805c70d1a9730946a54e83839a1aba6c4cd89149d38062f485431802333a6ffc01f01bd362602e8a470dc61bd46c44c61808e31844924de39b36465400f916a9b13027c52b4a3b8042050250dcd991b15027e517809f00ba291c50d8a53149e28de35d8bfc943734b451d409f9436027c51b85dd1486169451fc8e512da1e1a51dc09f146e17746c44a1b947628ac04280830102400c04f8a37143603348998d4a947702140418081200617740034a338b4a2d7a513c3512241287e2f68cea87e30d443c4409f94760fc42ee8a4314a6274c050809f012a263450f8a2b147e1d7c4ab895518de30543c4878720a63a8c1a583530b5228bc5b5831707b20e2c3d28c992015287e2ee8a4301060204042877f1e6a16545af43f19476294c3b0895718de1e1c3c48a53143e289c50d8a330bba290c2d585a90ec2255460a8ea512be32744ae8cfb18ee274c04a898d008e0fc438b8715169a2dac6d4c2570c37094c77143f18b1e177452187a30c36187423083f108c528ee50f805d148e17745218a1b1b52156c51d8de314961adc6ff842f0d5e1aa40fd870d1c02289c2f48d8b12f6220c5e78985930a36b2700ce01149d37fe50f8da91bc6292c02e8a470d6e156c51d85dd148628cc50d8047149e17a46ff845f08021a240ea8e01144e3ba44798bcf18ee25ec1138d8b188b07ec6224e0180ba413c5234dff8bba290c2f489d3012a263445d88b918de30544c58d8b199e3ba42a1828b0716061c51380e70fde37fa6f1ca4f00ba291c519855b147610ec50d80a30142020c04080850d7628bc3dd84190ee61d44513831d0e1a081407990030d3a375615b8dbfa21624d26d4c05d148e36fc6f14da18cae460a6c6c1e1105e30746834d43839e07d262fc0bf05dd258e4b68788924332a46518e829167007c0e68d9a8f230adc17f44158cba06fc33a42f58046113202ec79112ba31dc4ab8ca3010a020c04082f5200601745298095131a286c50f81e111661d543ac90d9181a0b5416c892504b6125c1f580c9082922ce042808301020bd48018a1f03c21774521879112ae31bc65489d3012a26344598a571d5a309c88a8bb10fe2248415e87d122b628ca490c98d012a0214041808105ea400c2ee8a4314361e444ab8c6f1166295c6138ead1952287c88a87f11762078465189d305b22334061910891670214041808105ea400c2ee80071ba91f2638d87a5050e46aa17ac05d14a630e417a8a570dca19644908a3712c6163c654805d14a6368c33987c911652f56200867292c731bc17a88e314ad24862ee82f514ae2f54521479180ba368217aca2f06ea0bd43be879117dd0bd66c68a2f1a861e7a030cc5f05fd01764908a37145e19a46d48e0114760bd402e405f856e2dfa02ec669145e248451b8da900be017403089630a5a3a6665780de92c700844b14e0180be01740308dfd0ab6444465784271b97008406f49218bba290c4908a5717ab1b942d2878712da248c4728a3308223a6428c49219242292c5178083010202143d88bd52006287c52786b90ee61774521831b144e286c15b8ca5146524860428083010228bc8d88a5717aa400c3d889210e1e195c050809f1b960f841f18e010696287c6ed8a329b970c6c5138dcb056e07248d551b18e1e28bc2ee8a430106020404285a5149e1eec8d8831d0636400c5138a1f14360adc0f08dcb124a2eec8d551b18142027c1f083e3071646be1a58e050f4946b6084916a9c5317a427d85a51c5146ae32b8696a3531b9432c8d830cea469e1a581d505cd46960e681f49c830ff42274d398bd22dfc6e78ee89047028c05086e31c811f2e28185f31a65177669c85dc8c57007c0a045dd8bba208c51b87cb14ae028c050809f0c5619442af85e114a6293c517875f12ae25546378c150f461e9c386838b0e9e0f7c738c6e31ce117764118a370b7217728d1c7a72343061c29f519f87161e928cec4fb11d9466e2d7878aa32f) (q (ReplayFast.packedGroup 6 0x23c00f8069028201ac04883af0ef6163412085e10c16180c26d81d3259607ec96f82e723d14b867158b40a3d338ac8f452df81064a2a96ec02308514a7e94f8b06a5b74b5c96cd2ad1246377c33b92d2a5af25ec3d352d59246377c50392d3962a2cd457b92d18876290a967cbed25894b363af8b39140e2d1a965c3c1077a1d3a964ce1f16814b1e3d28a0725814b1659c8b3f168e387c6638a06a5874b043d252bda55a4af49608c0d0fd54b063878b34a57f169428c52bd8f4a25ec4918c9b0cee1d7c59c51e9a3d22d0295dc2b10f8a1d3a8f4ca09165a2cfc5848aa523d22c5a95cc2051c5543fe5a289fb167a2cdc58c8f9121fd4ade58e85e916654a869508b14a56b2cb42f48b16a5672c642f48b2ea5632c6481bcb3d1f221c3c81b52af9c562cf27c8cf9116794ab632c865f16694aae7d687a6a5532d145858b43165e169447652a7963617a459852a5966e19643d38cc70ce54a8e2d28b2ea54317a4595529f8b4a2caa94ec65918194a6e35281d2a5331e1c56e85a515c54a5e25184249f9f12444834903920620f41cb8fcea52b2e2417d529389ea193423e8160a52317146fe528f9682166c591528d887613ec22c833710c94a2e034806b070d4a268d5928798221d82942c38d071e2d32941c1a70c4a062408e528184061c4c34b4fc58f7e3f1293fc4a30952195293ec3a307c126164778881130949ee6da851909fa2c4293cc4a9243149de163883ca4eb04042ab4f47824a3d1a939c45f008e29d28e7c019042a473a938c30b0d6549be00c8024a17f0d441f890bf0675037e29789db01bd49b60668ac511ae2bb2935c449008949a672a86aea4cf1acc38e871f0035499608283a50629495622583a507464952931c6550c0e13d2930c82517260c5292fc2930e9d497609080bca4b7084c6ce86b309b6496c731819f1f4e493c76e81ef0d89496e26d81a10542006a92cc1030aad495e1d28823062e0e8c7d38310a4ab006c92152538616493c359525183aa48b2927c71d0e3e3e9a926c7510e9209b4158524b98ee33ec1148461054a137c3a85249908a1fc2923c7050e9949164278f8aa48711242258019008949060b581b4a47f007400c801b129d48f610a8e570aad1fa623a84dd09460ffa025c7e9009544fe0b880e088c7117c89f8462a47748ec0b891d901c148ee91a80e1247301b4211852aa46b01a40b49234a46f0e14034816b02e648d627a864ca467366c070806703e948c66378e7ea45f011c64fc767193e046a4b9c82512e548b6023807ca45709a4159522989961132913c5650a5948961588e5aa44707bc175515383e2454c345522189f635ea878c2910565131e38b84c69eeb43c47ba521f8e1e197c718521d8b3615fa90dc7450e6e09d290cc37306e201b290bc4fd0b2234ba90acdfd222205bc255806ca427156c2a74e0b8caa382c325521184ca0902907c215061938ae3878e2b0fd93df63558f7d0d5d48364ab8c6f06a20ae46478b98a4171d743d28b5507162ad4186831724132a0c0af8a9ca40f024476e844d0d65481610986c2a4071d0c327436f86c60d84036436d86de0db4036520188d62db28ffc32305cd47f61ce830ca20f17cc718405d80ba441a8a9c05d22a5458e02e9162a2ab01748aa400b80ba002a76fc05d1dbd3a2e02e8e8a8863017421847d380ba1f4a1fbc05d07ed395e02e8e569c9f01747274e4d80ba393200dc05d0035006602e8018803b017400e4e3f80ba38fa382c05d0e09370602e8dc09a2701746894ca780ba329a61bc05d186d2ece02e8bb2975701745d54b9f80ba2e7a036c05d00d947ee12d9100a3f313fc2808b8896bb08145ae8760a3ef195c33951f580ba17142e0806ca32319648c8480980ba007440451f389ae136c6cf4d7d8dca35f28f8cab9040a2cb2252c64f0ca6129427a51ef909645428acc05d22b147b613791eb82e60e128f4c75f12be246c4aa8c1512ae31bc2f484fb0b4a362c75686251bae10243d3911d0516294a8f3c5a511c5403602e801d20193c6602e83110d5e3c6435551e58aa2478e05b8106a3c30e445768ecf15b138467088bf0a3bf10e42708460a3bb0a7c10b5009a01215028edc4270a61476602e85c70b9601b28ebc01f179a0c6405b8964a3ab37848d551d380ba006c00c801d11bd47464bd89190bd2362c2d28ea500ca1c6c3118e3d0f161e1c5a690f104b62daa716ce2d0a85473e0818314a39b00840844fbd832e3ef239ec64f0e7a1932881c44b09de440a8e5c1690369472635a86aaa38f166c3c350cf8342433a8e2c2af07c5470e02e874b0e920abc2788dc1186e1e7a8e0c101010d46fe37184df0e91462e2d285e91b9213ec4bd897912fe23945e78c6f123636d46d2853d0f0e1e2c4e0841302b210fc378918aa37b25e45aa51bb87220afc18151b98362193a8dbc059152902ce059812c9847011c61151b58aba153a8d9c4111b2146c610a86aaa3070e448c0c8cd12f21eaa890ce0711c5445626b8822a21310ec87fc70f1b21433e3019002a103085418d830ca09f10ec6c85039952a0afc549502ba0721e1a80fcad103c229ea4efc9df14f1400603385de9f7b02ec0a04fa780ba0064218411382262c142cd8b1e9ef32cbc5858da115f53c6e02e801b003a00644a24f19833a2e7a72ac29f0bb9390608285508bbb) (ReplayFast.packedGroup 6 0xc6c5fc83bb26420e2c3d3897b12464c9c0ea82e726cf016497cd01f15294b3e96780270d890f1e40a92531b4e13241e352cf8746205420092cf25f243fa9adc0b722d54be69af855b0d794b3e1d188150d8a40bc2c6925325f64d3c2ee86a50d46137425184f8a4a74d6c2c64ce1a6a60e0c40a838b0802494c67083b301220a8414e8293258a4d542f0860126ae4b3c29680bf21a64be496a897b0f564b04503892910fa4d9471282d905ae0d4480f53658e1e2a92967c81519c20ecc04882a1053a4b14929860126ae1784967536196722d1c57e8b1b167e44263729108a5f32b0c5558b1d168229d4387805f1bce1eaa967c38b08024b3a670d25326a620548f4838b08020e8c97c85e10c06007400c8f1b19c223e297cc38326a6494c01383a3102a40bc36087bf25f219440b083c300321c7498952f98e6213bc4c652c7862e2592929d353070620548f4925307660244150829326921d3c3dd92f90a4e4b1a97cc81507660a7415086c10a5a1acc1fc804501b6436a929d353070620548f4838b0802494c2f093610a4e4d9430a84db099a4b2c98686b90f761d3c1db92f8a6cb0e8c305855b003a00648e98f1b24ae400c47c880906a23b0a9b0c5e126c24b3c9b1c7bb17f14d862f086b926194b364bd89232599494e40a92530d721eec817885d17f21634293934ea4a72054929922725f640bc2c652538746494c360535f8aa2153c7d38445820611140225253a486494c2ab535d95aa289c553535ba5f614b29acc70f15cd4d4e40a83af258a0e2c9a953558c6618d43a753538bc210045768ae519c333845034815811e2052962c38301220234150829d0526369c2c692fb0a5a4b149a993550abe156435e9357a6a21aca9aacda70b1a4bec29684010d8a37f43b4876f1ce60f8c0b281410042113435990fea6a74bec1d5934f0d894d461fc844ca69f37f43b792f4a69b2574999c75f15d54b161c1808d25f614b4149829d0542024496292c70abe4c4c2519333084d4b1e9a4874f25961da41dd82e921b701645688ad915ae29ec54a86e521b54b161c1808d25f614b4149829d054202441c584012696157c2ac92c707f24b12963c091089a4b1635992c50ebe255c4aa8ca9182a4b1c964533387f24cca9a5d3490e9e1da43e252f3a5e62a9a9a4c4a309e50e0e3bf8382a68b180c9a241f783ee09d2937c60324dd4d1600e926ea61b33843d3897b259b326c96643838ef60e0c0cc8990a5eb4cd418852db9f4e1c9c965831087074c341c1858d03420ebc1d991e9268a0c6c2f0933707161004214842d003a01ac305860309b64b6c5a287a712f625e40fa892318de4bd499f834b05ce46da96dc31b07161eec35c874f03ea0edc17392daa68f10ec910534583420e2c9a2801d08514d162f086030f4e25ec4bc8c9b18de1d7c5868b39168e479c59853438f6a1d3a97dc0b925f54cd605d8108a61b4cd498653418eea0efc32a533f93f61e22986d30d053a0a8499ec6b30d7d4c4604680912622152430a5335a66a1dec1508293266e47a43a7842d0f761ee43b5806b265a07d4173933b80b22b1299cc84b26292646214842d0042264299bc4a308594cd6986829d05424cce35986c0a6630a4c15092190776128c3a7532f82c21932996c06900d60e12986c3f9085147a63bf91e9102a006c14c8823261a1a040e9532b954e2cf45468afb157e29c48938b18a6331e9c60b9318a64b151c22648158342066440a531187460c1c3e38774a61b4c948f48da7011a008c00f8401084e01a425181410b1a4c34360829305420e2c2f081d50d7e1d3c3dd8ae5255a4c42992d1e91b4e0234011801f071610042138069261a05040ea858d0ef6178499286b926424ca667093278cf62cda992c77b03aa0e2c3d38bed12f62ce45a3892323214c8e11e81d2a64327ec5a2531f95122cd455d8e1f263b378471d531b9c3e2cf298cc0590ec62b5a98bd21902ea02fc3b3851d16194c5695987a6a6271efc3a7531199c219da986d30d261f06840cc858ca61b006c411829903a54c1e97680dd03d601b297dc163028147a6047877f01220ecc1d791e907164bec340842325da4bf4983860326024c2e35d9308a60f023c04883b325fa0ebc00f93070d86009c984c05915a94c1e048808f075e0e2c35d930109de1efc328816107864c1626a874ea607016456c5301a602016456b53018ebe01644aa8ad325ff305470f52fd8122023c00f821303a647cc12080670282163426884d51b3d4bee047877f01220ecc1d791e90046007c200842700d2127425181410b1a1dec2f0860b0c06136c8f986c121fe0e2c20092cb0f761d3c3ba83b70a4e4be617492db80b22a5480f92daa5ef0ae443752f593f60fc453d882f15a14bce56a8b37168a2a343728d8d86a236328f4c02323d211dc21243c78c960f1c32644e989d21d7a978c65f0d2d4ba658592e389f62c6296ec65f161147c68f88a86a3d34b74340877f0122023c01183b325c647a47d2806b25d2178412081d303f61aec95752ef9c562c228f4c77f25ba023c04883b30d0247a490252a9a552016496f52eda4324bae18b82e6a5bf2b2c27d8ac8a40b008c212920525bd4ba604792e78046007c2c692e5828201a421252e38d0202440118213084a4b7e0e9806b048147a63bf92dd0d02008c35a84250946)))) (q (q (ReplayFast.packedGroup 6 0x32fa4a7d2ad129d2f9e5878b1d233a2d1a4a7c78712da259c4918c150ce64b0a47dd15905d90e0e3bf8382902b378470f43c7929a253c488921f11f50e0e3bd9037102a0e0c34091e917ce108421183c70d761adc8a583b3012202246d384f5089e37bc92e926f0c2a157c3de9340a4df37f42ad80b70aa54976929855f2615452e005802726150f1e1c592c5078e178495543c787061a0481b8be7084647a42108815258a0f1c1d980891bde02446d3838b27290f1e2118421102a1a041c583a300160f1c92e914b26f249bc99c525d87464e643019308878f1a04211800b0746108440a838b078e49749bc8b450ebe255c4aa8c9b18de305498cd0cf154d49769af9385168a149c045938d020649721e3c6810846002c1d18421102a0e2c9cc808b26120f1c293938f0242163405e84d509a249c2962c38317ce108c2109037102a1a048f4838b0d6a4dec1d9809105420a4c044844f271217846f793190c024c4c26f8bed258937be90c8deea71320541d980911b4e0e2c929858d0a4e048405d910f0aae21ba9bdc3830d6a40dc40a91e907164dec2f087a712f6326c8a5838b0ebe4de2005c31700160b9a9bfc3bb04e94dee1c186b5206e2054340838b27124e0496545e595fa2cfc5478b1b14e6197c387843b0bc94b2e9bc875f12ae255464d8c6f182a1e949b28e1f1682433e70f8ad305720d4443083f0a1631b2c19c4be7a06e0e0c3408be725961aec35b838b219e4dec984860121614dee2f0838b063a0b9c1a593310c024d1697492b0a6631e9c4bd89791bbe31bc597840325eb2b0c5a08e3b1521100e201878aa19f20541d9809119da369c1c5858d25f6443c86790b195aa2c6455f8b3d151a2a9c7c882b9216142fe15c90bea5972f9c81b838307164bd42f092cb2556178435a93190c024dfa965c383206e2f9c97a93450d8620545f383b301220a8481b83830d020e2c99882e725964d24300937aa43f13ec90f52c595fa2cfc5478ac1163629cc32f92c4a68b17841c586b525554bd640a83b30122369c340838b0b1a4bec88793971b4e16340908ced219e21be9bc876312ae25744aa888d171630543d293651c4a45b443792c8a2db2b4c8b68a7aa19f21d42ab4be7a06e0e8c40a83830d0247a45f386bb0d6e4e4486792db268a4c2a96dc31b1bc5433e35b82190d76176418d858d25ea16349c284450aba45ac7de854b00d213e426e4be7a06e0e8c40a83830d0247a42008be722964e4c96d92a90c06433c69891d2a7331c944c652db87061a0481b8be723d24e4c1d186b5043220541d1838b2602180c00e929725b54e4e2f0838b24ae0c5c17384db099a0edc1dd874f2555452e1d186010c16007400c91d324ae452a5f3d037074620541c1868107164e045f39393272e4c043df8bf7094613bc00e8424a72f1ad49c953958b1a04849c74be787061a0440a903723d24e041d1838b17ce4e249c9d38f024216349c8c49d07f610929c7cb45271b4e347b544458aa211142a7538d92ae223455392f715a94e2e08180410ace0fe42a7538987061a0440a903723d24e041d1838b270a4c0427787bf0ca20f0c0d983bf262645ac26a93879f7a16329c2cfa719da155a9c0d2ed062e127417592fb0b192f9e40a868107161ad4921855706160c1c35993690e1a2f9a9aacad915221f9c5554be797ce1d7c9a7cad71a622aa222acab508aa2a0a988d21905d940de3bd9036a0ab2b5c55482b9067540de82a8815075e02448f4829305320a7415083830d0240dc210842301120e0429693250b1202f42a486b30c2a4d542af86c28703036c06c838104ea01b281bd0550bc220541d783ab07061a041c58401269e1aec35b931127022c2c9c184fb206d4e0e5658d3115394e0618c82eb017e2c2c3d3897b11ca4ba428e5311853a0eac3009311179a4c229bfcbed26dd4d3e82a8815075e0a4c1508091269e20541d782a1053a02449a886b307164dea9bec0d701794dee2f08bed26f14d3e2f0860126921f143a7934ea6d34654188534f87164aaa82ac815075e02446d391e905260a6414e82a107560e0c340838b0b1a1dec09092fb26d214b42108423269e022409d806d04ea0d2c82a93510d664d4c9bccafd16362cfc70f843b26ef37845215375a112264a82ad04326962d0c5a28ad50ece25a44ab8955111a305482a833ca6e34b7c5658dad14bd4da61d583830d0247a41c583af01220a8414e8da70b1a4bec9b4802101760c449b893510d664dd47d28bcd26161dbc3b584a30c954dd6340937305da4cb42125373a6a64dba9b8c6810aa21dbc212932d05da0c929b4c3af0122369c2c692fb053a0a84340808902c205041fc841f02ca1acc176936926e21aec98584f520e94dc61c5936f07164d4a9b7cb0d15ae2c6c59f8aa9057213ec791c65f1e46387a9b4c6b30716153c9b486bb26db1574984536b954e34c456a536995da4d4c5868ad714e62cfc55482b906a2387c60dcc1b1a554d4e3af8955182a4b3a603cc0713454b3e70f8ae687071dfc1c152c5840a3f32952c70f0f5533863e2874f0d790e0e3bd8383102a47a41c5935319c24b3c1d992c50bc24c8420092a4a6cf14b48f180db24d6154a967c81507464b3c9a292cf0bc20e2c20093690a4e4c3418d93210f4e25ec491932703aa0bac9b35369a59e17841c58401261a) (ReplayFast.packedGroup 6 0x10042f086c113d649ca986c391158149ce9398ad727762b02939c75f12ae4c3465491cf24cf2b641c88ac2a39f4ed41c893c093d710a44f585650c1618342a491cf062a398c02149eb8b0614b493390db01b6279c73189eaa4cf182c30691cf1c96084c731854d24cd32ae9bd8caaa297436c8a581eb262132ae1c18401195640bc213842927561634034848502423ef49d893c524e6247c4938b81182a2d64426833712ba25bc40c875f13962b5c9df8ac0a78b2b645a38ac3163a29d45adc2bf07221d7c5ad8b7ea4e749cc5038b38a4e71d7c4ab895d12aa257c637888d19f630545ac8c9d103249ca655d3ab085240bc213858d00d212147de8caaa7872b645a08ac3277b1c3c5aa5273a6ea4f0a655d02f0b1a048420093bd0aca155c217927316722bf45478b4714e61b940238cab13fd49ce3af895712ba25544af8ca918de223467d8c1516b2327440c8557085e4dd49e18aff24e62a429e1d3b5277e4f065038ad0a76b4ed455d53bf857e0e447338b551f02445c66a8c9906aa3a9c01d8b6ca77b1b04817840124a61544047935127734ee456b8b1b16622b042f493bb87224c329dcc75f12ae25546548c1516b24ee45038ad91c262b0a9dccad11c262aea9dacee713fd458619182e922c2255c999516199524edc9da8ae51522458455553b795a24be48af53b5911a328c4ef92cd1ccd4ece2c6864d031e494a9d8c55919594ebe0c781b4a75b2a2c569815f15494eae81784270b1a01a42518fbd062a1b0473186a50d46085402184dd027e00629d4d39d15d94e9e0f08aaa9a1716e468553a5803e07d29d1cb8126994e764718ae487071dfc1c1539b967a2bec6fa8b18a72b0c74174538f8c0613729b6d21326da154a9c4c6bb084d4e0e14c829304e94db63058fa6a6ab196458a53198e2e293a8a3cb1d15562b0c02f8a74a24b01645678aad14f62a545638ad31596297c10285e92249408e2918d14876b01648e943838706160c1da4ce18b7e01b24cecb0f09f62c7242ed1e90bbd0ed61da86810706163c1c5840119c200841fc84210ef6217481186b7133a451c9aa9389270636d447088e5182a25b498c5147a6da153a4cec58f071647a44ce83ab06323c0c175834b017e451c3c58b44a28f25b44b388e5182a14849ca50238ef61a042009023228e1b0a9bfcb99154d451e2c78401271e155c0ce937f228e4d0441186b2a6ff10042c7938f26fe4d529c7d34f271e4e0c698919d15354dfe1c584010aae0c2c9bf938b8e1a1aca9bfcbe921432b5c5548351214149769c58556a047163c8f49023133a0eaa811cf032046155c1838d9aa0472f9c6e3896d11ca326c92e4f0381c20bb242ecce1070600843bd83b508420fe434084a90b1e0e2c20086b50d764dfc2df885d0756267478190230aad3c0e9bc8d2d271e40f47818b9912f64b26549936516a92676070910e90bb0e2c9bf85bf00da008c42e80210b1e4b249cd86410c7a18fc9ce899ca7432c3456b8b1b167e2aa427d8db5273f197c15c907ea73b46b41c58557033a0c1c1d782af09860f8c386834b17a542865868ad714e62aa406682b921412f4e5e9878b15b22c3c5a38aab14ea0ae48644bd397a6259a9cdc0230a9e26761c593791a5a4e3c9cd878b06964b3415783a313394b261c592c90aae0c1c9b452c9a6f20384964539b961e467458e53959c3e2c22964c2ed0ec2255c4aa8c6f182a371c964537f8bbe4c048f4c17126fd33861da8681070612a49ca85b90a52148c2e191e9273633841d5910f261533863409309001633829a0c08f26814e6e2dc85290d024e6c1d5910f26114e6e2dc85290d0212a4984800b23ea0bac2c282ed060a0c1c05e826503a64e6c48e51e987064e5429483b50b721a041c586b50d764c048f4910f075547a61c585b9260212a400585b90b86148c294838b23d2153c9bc93012737170c99cc58f05da0d2c99c51e9889e023c26591e8a72f2b2c0798a5ea72b34541c1539380b24e3e56492df11d94e3690c82e6a7132b246988a9aa70b2a9c5cc8ad4a6ff05cc176533d833202f404352cd86a22a5a781cad915862d045a38f03152140f64418c9b0ec22b5c5478b3f207a2b0295ec4a9085a148c2a743b58706160c1da525fa4320bba8f4c3af0f8a46b6150925e99c30eac35ec7c719610ed635e8ce1070612a485a91e90a46153c2e191f50a5216e42c78401084e008c1da91ad21fe091495e9147223d4af65fc92c7078a0eec0fb51ad875e0eac3e3808f0eea1c94182933c876b091435c885d235a0abc3dd8775195e0ed40fb51ad87160ebc1d5819d179a253e02c8ad115b21b944a746bd870612a485a91e90a46153c20085c30b7233848fa8529205e109c01186bd2692023c1d783b322974b1c86d46bd848a0e2c98691ad25660e2c157914b0d7a13744c686b3074a085a8d6c38b0f8a1b148a5874f04d209ac17690daa2971c3496687a499c30e0c25490b523d2148c2a785c323ea16e42c7838b0802024404682a1053a0a641499349270a008401186b30d7a33848a587bb098533861d586bf0e9e1dac8d646bd87161af467092bd098607549bf538587064dee2548426a68302441d953398ebe255c637878b15d94b163d88bf8a5570abc9a1526f89f6256292ec75f161a36d458d51e9870612a4216514b968a4c844a75037857e)) (q (ReplayFast.packedGroup 6 0x128c9c8858d25f64dac1e6c5630799489e1a59211817e0bb26f6c6811bd942e632590b924a537b69138b432826481c20092111bda4daa908c4df24221d7a6f6c7c30c96149c6f65227884a128c5a194130f862fdc903c5e12829162e220875f12ba25545c58c1522da2d5455f426181ca10c4130858b0d853eb68e5864e8b171a041c1858b0206010497e8da727323b744c4854d0a96494c973458ba6ae393c18a42b58fda2b4a130c0e508621a041c1826108460ad4005936a870317842c642b588620e0c34080e504c2108c3618fad09f20ad41c092fd27f2489a1c0cda70c2a4e642c68215240e02ee05d8040856b398c9ab82b527320914045831507021a9435180bd0b16162426e4fad88621a0407286c324b63eb430192fd01164fe405d858d27c21344359830905d64daa7d6c6c31b4e4d449cc82150d661c3499a858d0bc23eb43d1525b88620e0c34080e504c2108c36184011cc64d5c15a9399048a180c045831507021a9435180bd0b16137426f8f6b2423257467d8afb151a3f4453842618d861004908826125520c5c628938105d6185426b925b27f1098621284a300d24e4436182611f7a16342f0860326a24e6410a86b30e1a0c3418b8931269d09869ab82612732180c187856307ae1932908c42508021f0c9969407084a128c03493910d8609847de858d0c064d449cc82150d660a6c0e993f905da4f32130d3572732180c5fb421b80b22b3a072c4310d020e0c047808d1b4e261c07286b5089e312494d842327ba086c9088261261a1d7c4ae8955171630548b6920ba4164aee95a93eea4171fb438791f1126217a490542618c0a1efc0d8934d04c21d1c90c832107c14846046843101ca1ad40478da7130e113c62483830d024a6c9ee872724221634302934925761f143a7826b23fe4492908c08d0436048409f808703a648448ff886f261a284ca10c761283730448b653dd811e369c21186b5130e1a041c18401062a07ec9ee800b283601645678ad3278e2b2aa0dd34d09be17943b2895d19f62e2c3f68af915163f4453753dd811e369c4c38383062a07ec20086b50bca1d9c4ae8b8b0fda2b9a94dc08f1b4e261c2278c49011a1004212806b0946090494d821b03a6021c09f858d0bc24c343af8955182a1e8c38793eea537261c94d934d18a2179402c939327632b6456785a515914d363df93d8a53702340358241011e1c9c95d86050b1a04fc04381d31a2f07ec57387ed17164d324c3c19f253503960478da7070610c407284230d021b0ca0d93dd130e18342c68d17027e065c03680870aae4ec435287c104c209940e949878d86023c3409351130e282e5a1875f12aa30545ac8ad51416384ca0fcab9283b17a455a4987811e108c27a898717664daa9eec6c300164f74932860d020a1a942ab53dd8d86023c04687251b4e4d449ee813f0b1a1814984541b88620e0c07286c3011e369c21184f5011a1c9434087c3056a4f64a0d94130c1a163468b813f032e01b404385570aa21a9429393df2675506e047941b089a1a9444c541b811a367c9ee8245027e03fc1c080bca82f362c567530d95ae4c349bc529b832e1632072c0e5011e369c046868108021b0c212806b0946090494d941b282e17843068b430ebe255460a898b14164dc2a0bc08d00d60904361858d027e065c04381d30d4a155c5a1875f12ae25744aa895f18de223467d8c1516b2327440c87c1011a01ac15984850242063c1ef93c586964f149ba8403282d506e3618605130e163409f8197010e074c35285570ac54a6e046806b04821f0c9ec94130c1a163409f8197010e4a6c2ab541396864acca0a53d98c0a506c2c652058bc24f62130c58d1a2e04fc0c7806d010e0f7c13081d281cb02343409413084a48140348087027e03fc05e8c5101c9504e0478da7011a1a042009205010e04fc2c686050c1a2d0ca098766a837063c32853cf857e4f3aa0ccacf0bd22b2aa0bcacf277e2ae2a0ac76712aa305450b49878c0a261aa09c95718422b745768ae322922b7aa08cb171b5a29baa07d06512a93aa60b28ea8a81b2574a05cb8b1afd50265588d331579501e5a1875f12ae30845a28b19165e45245855405857e35eaa01cb09160234cc5774d6982de35a2a00c0cd09d14ffe79d8a40a7fb2c4c2d28b00a7f713a40ad88ec9db70afc5604989931a3b6c4c45371a6e22ab29fcc0b700814fde55f839115a94fd62d28b2ca7e72b445aa8abaa7e32afc4f98ad4a7df2b4c4f98abca7db2c745878aab18f629d29f5c13f010d4fa6300854ea75f1f0c9d78650a7cf13ec65f53e583f64aba218c4310d894f8e0f581d2a7c313546d353df83d6074c13282eca7bb367c4c453db93123b6c99786050c06006a1e6c2eb05da4cb41e683cb0ca94f665a193d795aa212c505503da07a25ea9eac94307bd4f4e1a8833ea7a3154c05b8e4aa79f0e445ae53cd864a0c329e5cadf1b162b8a81cd2fb05d938967129038a793081456053c78bd238aa9ddc30f061a01041078fa688631dec2184cab87222aca4f5cfa7061d10c665589eb0706100421893baa7832bfc5a08b1d24ce222c6f087aaa777178493953ab8e3e0ab498944318c02180c30284310d814d5e10a831488634d5c00c84310bba0c529abc71f042a4d5a7a7c60b0c1a154c4eb8fa71e9e392a4f5ccab0706) (q (ReplayFast.packedGroup 6 0x25ec4418ddf15be45b455f8a13057e2dfc5384fb798f20c64175852701b632c43e38fb7130e4a6c0844fb78b0e28ac6d3854f21793e9607286811f4a3edc99850959c4a2d1435b86bb15aa2cf457d8a8d16162c645538a71212a0d4469553318d764daa986ce2b15cd4b6e3b58e0a9f6f128c03493911a2a1adc35d86810cd23edc18e82e705d60d2c96d93390ed2038405c858d0bc24c3486b9330a61b15849ec92fb261a16329a2d3870aa14ce6869834b01c202e42c685e126634fdc998531987222afa7dbc069265a3c0c17682e701720c642c685e1142e25ec6ef8abf1f6e38ec53e530d8bc24d12980cb4b0ce54a8e2188b08a1fb4ff458e49ad96164a8c5a24431a7ea2d02072c77b086226b435a80e51a2a16e429484a90d0243f49889308a1fb1ad457449ad81ca408c25484310d02100468a85290b7226b456b805926222baa4d6c58f23ea16e44d690fd26220164569876312ba2e2c2c192e78a9e4b2e2178a42a1fb163c99c80590ebe2b644ab8c6f051d26b6123875f12ae25744aa895f18de33ec60a891b103226b49888059134627a45638ad9159e2b4c565878b1b16333c2f4871b208a416a4d6c75f12ae31bc57690fd051d0f1e56e919d15bd0a3e3c58261a59a2b12072c77b08621a0407282610d6a0a3c1e389ad2079496697a8de1278526b620089ad25364a4c92c8ad316822af457c8a8b165a29bc3af8391057e255c4ae895518de223467d8c1516b2414c66a8fd116aa445c64c84e326314a4e02c9420a4b326b438784230ebe24c44ae89550bc22e2c60a916d148639945d99311085e478c2aa49ad935a4c34905c75f12ba25545c58c1522da4aec38787ed16aa1e8ca0e91f0935b4c343af895d12aa2e2c5ac916d135a2c5c55e8a6f217703cc7c049ad8ebe255460a895d1716290c70f870f072224c455885e121750f1e147843104c21ad41e389ad207b2b5c5478b3f15821c3c7ddce3b1bc22d524d6c401272210940348485135a37b42f092929bdb3eec5698abd27de0e4481e49ad8c0216340908fbd0aae10bc4d68ad7151e2cfc560870f0cbe0e4415f8e42935b1d944ab895d12aa257c637888d19f62e2c60a8b59193a20648b692f526ea4efc5218abc878f10c4130828f0d6a10041e683c725963ebc3af92b512ba25545c58c1522da1fb40fd920a878f10c413086b5051e0f3421284a301ca0f1c9a783cd0ec625745c5916d14264dca1e6cad7151e2cfc5868ac116360afc71d865f09f641421e3c43104c21ad41478425094603941e687bf17ee178430183c6879b10949c88681265a37b2147c43104c21ad4072868107060bc41e689ad25360a3c02c930113d228a456b8a7b159e2b4c387865f0ec624c44ae818b0bda2e2c9408052851f10c407283cd07061a0413086b5135a108c9768aeb0862098435a83cd07061a0407289ad25361d7c211868125da1ad44ae89551716305457384230d024bb43878a430fda1e8c21781fb0bc2153c2ab92590a4e01049ef81d304820a6c048828f269526b621289ad0bc21804305844f25ce016456b92fd9f762b4a973c0691bc60c5c2b3932d0aa6040c78149ad884a01a49c892e70b1a3ef42ab8315089e024410c43cd8862098435a8681079a108c4d692cb25da016456b8ac7159e2b4c565875f087617a4387940ea5972bac3af8955182a4d649e549ad8ad2100434086b5084626b49a484010d6a15a43408423135a0bc430c875f12ba255467d8b8b182a2064965890fa75a2286387865f14861fb43d1803f050e13040c587f3121e22842ff839b111629fc0af8a98935b186497689ad15d5487e3878c11111526b63af895d12aa33ec5c58c1510322b9c52187ed0e1e387c01f828715b610e43d1818b0fe610ec48785fe879b10c413086b5070610049c8842500d20f347d785e1254e4ad42c6875f1f7a25745c589ac9f5f4bf47d7875f15fa2c3490f8b1aa5fb255c4aa8c21182a1e8c3878b41162e2c248a48b2c879b10c4130842509464e4435a80e50d020e0c1e692fd269f1efc5fb85e10c060f1c9a4cad7151e4de499ac15f15510f1e1e382ad1c2b385498943c7803600641e352fd884a01a49c88aeb0ec225745c592fd0bc20f5a97ec58d1f7a2b9c4d6c70f0cbe26b26f7c94918710f361e692fb0b1a180c6f7831713d60ab49898e551dba4fe41894def8bc2282e57583d7a6b224c2130c0e508620e0c13083d714164a6c6f79308a5cb1544954c4d7089d42e69fb87a49bdf42e43408b43084637bc083876712aa30549f885e1176615425f1cbe31fa14a6e300855924a6369c268854ea1731a045a1936b06461d9c4aa8c15142e1784175852723c9282e1eb8681084a282c2128069217248169029293a72216347de925b8ace154285cc6c3084a01ac03493910c02163497d8fbd25ca155c00f86a50d42490c12182a326d60bac1e482ec9417128c03493910d024cb4505939116864cec6f6c76112aa305450b85e120721632505c601275e16321ebd25b1bda1a0436183d716864dac94d8bb324a6369c2688a0a87af37b43408b4326d64a6c2118def1766486492990b92526132432683d705cd496e212848527221a042008b4324b64aa43af895712ba25544af8c6f111a33ec60a8b59193a20649f885e10b1a048497d93c505d9496e92d929b8bc24f5a92dc681084a) (ReplayFast.packedGroup 6 0x1074036890f069642fc5a38d39167143d632c93011b0542fe3af8957195238565728a0715d9243e48781d51c2a2d1c59c93a32321385694e8ae49bdb16340908401269a385426f84a3243237b456b8b4716722a3c55486e502be42fa6f6c75f12ae25746548cfb27022a2457b8fd114d9345e901864c94171634090877b0efe05842008a0325f605044c88e152086019c96c81f522c20bb4192830e90df4c8c1fd85890efe1634010816107f20e0c34086b510de155c4c38a0325f6041c70a82ed064a345c186486f88020e0c991802100460fec1fc85890efe1a04210841f0d6a282c3bd858d024205842b490f5011a04dc4c38245043201b418a9259079a21bc487834b0ebe255c4ae895518de22345c58c150f1245b4509833d0d963992487c275243637b2437c6191c2a486443787630f4225744aa8cfb1716305440c916d16aa243a87aca0325f638541768aeb0ece25749b98b8b15b64d645738df524122b2a505c58d02c2282c2ab898714064bec08382ed1c2a0c9418681fb261938563df83df1bdb1d1c3284a0b8b1a15a46f6808d130e086418a83cd07ae0f3430c8a0b24324f926f6ca0325f60bb499a83d714174ce43df874707bd16263bd877f26460e0c50586c50b1217843408421083e38549038ae9080217841fc80211bda43d4976936aa1eb1f0498492052622019c87a8d68a40f2d0c4258b969c2b107c21086810b1217841fd80210802180c3008605003a1b0c6f68e15042a4b6418a4e15a40e2d0a6f6d36b26224bb49f8897b01c2239464d875f02d24c5c58684fb1635282e6f693230efe282c1c18e15080249ce5728aed0cb21b949d186729c2b17841fc802108021b0470a860b0c1a4f7270ac5e121b649cc4f38c509bdb4c8c3bf8a0b0c0a0fe420093df0d81282e2f0838308021a04210841f0d6a38545058ded15ae2cfc54780591c564bb49e44ded9bda4bb402c92fc9c2b178470a8a0a9f5f30549eb4e159f5e181400e86010bc20084156936f0c764c4c0848e55062a38541e6536f8c0a180430c85e10ad24f6c90c93e5266b2b5c9b79335151d4f963af893112ba255467d8b8b182a20643d3890f0e1e0e445694d559566355453253df8bc2180c9eec01d0e3e3c4c93953db8f7e180c1ef82ad003943d687a90f10d654f5e9ac87a2a79b2a6c0f08a80a78f44e453053c5961e2c04577910916114f0e27d8d32a77f1b946d053b383c22a3a9d7c4cd09b61d3a9d6c97b0cbe4e9e6ef888aa71b0ac43a74faf8bc2182c3018faea31f463c3f85381a53a27fc372934aa6af08ec0e9534f856e2afa9a5d3a7152133c667889aea6731efc5fb53298e1e38c2991c77f01c9487e3728ae4a34f1dbc6cd50bd968e2d0458e8aff0ebe197c90f4d39940e2d2c6c14d0b8c0a1632515d323003503963bd826501ca0e0c99c8d0b14561ae4984902f084e01a4254806b0d72100469c85270ed21dbc175896b217a07548d289f726424d2c2f0932927e2469c933534b8b1a05840a083e1011a0aca69cc52d01b64c849a593450c1a182c72585e1273208444fb8d39063a4fc48d38b4488bb011c22e534b8a5a4c8406d8e73063a4b6463c8b4525664c9e9f891a792f625e44918c6f267e469c99352d9930e0422739c7c719624acc69cd32127e22b944bd892313fd28ae68580e5267209941c1840126964e248178069095234e49458a2b0ed2156c3b78f4f1ce60f727a7cedd00b20c345678ad3159607ec9e34a2b8a5a4cec3dd8bf9145644924f7c09113dd34e69c4806b08023d3c3dd831d0eea149c2ad82e905d60d2c0ea91a513ee4b6456c8b4115fe2b0c9338b1d14ea2ccc21d82bf1a714b6696c897b12da360c979d2c127e53d3e254806b00d240bc200932d1e9e149c3b782e89e9f14b406d92f3268a1834305844f0aa6041c18c8f4ea5e74bcc6588edca5e71dac17391a513ee3b7676e93cb142e1c3c95a4e739dc239cc2c650bda65a1f1c17485270ee93b7692c897b1246377c8b68a07263d342e072933904ca0e0c2008d0b0abe4d3c35c902f084e128c9d990bd0c064d4476e92f2a6634cc49f852db8d724c8496d8a17266325ec49193b713fe34c455152dba5b6483a76ec55f21664ecc301860527321784990933101b6434c9ed80891dba075450b897b12464c9a9a7c0e52672157c1328d0b08024d2c9c487b9205e01a4251864b0caa42f42f08775255a382c18e802707aa4c4c38693c125aa25ec3d591cf123e24a45dc887d22da0e444ef534b84ca1afa9a4cdeb12f14ce61328428a63f2aec1c8931ea66301ac18c89f721a6497e8d2932d05cd09963bd82649f4b2cf46ef8a431f222c62132c0e50d761a047d2842304ca14a492f85b92615497e574831d24bd4cbe56284411cca25ec441929b9f022afa515ccb91456163285ec601276513262c6864b0992369a7dbca770fc22a4a132c26526620392132cfa508460394340826509a70c749c642659f4a039435b86bb0d020e0c7db84d326721adc29680dd04ca4d14515c60d0c16478c227855284cb1aec2118a2b0d6e099485e4a2b89ea023c266925284cb108c29680dd00da036c35b86bb0d024cbc70585e10ed60b9c132802527ca074a269c38301ca1a0435d86b71f4a3edc5158da7011e134c264921325364ce6293876f05d54a6e29680dd036a193485ec4412796))))) (q (q (q (ReplayFast.packedGroup 6 0x31821e6c4c300d90e0e5218b3e81cb10041e684a90b06099407286b70d72282c85a84270a4614a42e185b92426008c3bf838326120f1e18e896487071dfc739930881cb1dec1328583079a12a41c184010efe039401083f9078e4af4216852923ea16e493990db2072452c08543c78d6a4dac21086b50d0212a48b4931115d109964a783cd095210b43bd83c7079a12a44a789910efe09941fc802300421a042c1838310ba243c2ef8ae917a6425490c8f0297a71ef418d8bf9061a19040188218921f16fc8f4930890bb46d42a785df0ede05c40b982ef26110f1e3bd86c3129e1dfc13286810b060f341c184010b1e243c1e38023095221742df806d17a60d2c90c8be712da326c3af93a097a70abc3df83df04ea1914122829b0985243e254802107f2153c7a7858f080221742df863f0c7a3e9403684c3069648643868bd3121e2aac56c815f1521243e3c58d2d21412176254885d121d3e962df86410c7e3d767ae806c9e9f3e947a78aec9f4b25b464d93329e9f163c1478dc723d23c0a76eca83162e2ad410292f097cf1e2c5f343c7878e2baa74cc64507bd331e54082051565253e7a783cd0b86160c2548401129e3a6485a921321fd253e7a783cd0b72170c29485230b0612a42c784010d764e2485a802324261dfc85e894f12ca0c6476e494f9f4a331c3d0894ea17b1eec5fc8d652249420632b888a9f4b4c0c1478c8d27953d3e1e685230b0612a47a78e99216a153a7a7c3cd0b86163c2008e9926c242f43af895712ba31bc5c587870dca4b4a74cc421264538b6157836f04e9282e35b842c93231aec2164987951a2cf455f8205255d21be5468b45166e2b5455381e1002517666fa843b1c5916261ef876b07b1160e2c183cc89a750343af43cd87064c8c010802307f60fe41e6877b09a616343bf85891d3221bc2ec8991011e02344c387250d7e4c2463c911e8bb30fe41fd80210d021adc98485d9141602344c38c4925663e92437c77f0b1a058483a84a309ea4cdc047886e9d3316241fd80230efe00841fc84211d313aa60a092fb1406019c4e64e998d7e3a64047808d130e1c9496a911e9d33163497d8a0324a61dbc92e458987f6008c3bf858d0042058420086bb0d7216244c8842d266e023409b898700d608640fa831519ae3a649968f0326753a6635d86b90f763a64781834b24b2481469c931e9d334a2c1ee876f22c1335e3dc93d88b131ae435d83fb00461dfc2c6802102c20fe42009213083a162466b8e99011a261c10c83151db93a6635c86bb0b1a050497d8a0324a6019c4e6876f1e9d335e35d87bb19ae32e4296876f1d520f741f0826b00d916262af8d1689a71dfc2c485e126460f3401180210706480c74c91a709a61004216806b00d21afc0fa9081265a3c0c9b55081968a4c8484092b9063a4c9a269c681083e4c242698ae8a34f3a6490185e10046008497e93370802469c2165209a55a48228d3c06b0d7e07d403491a7265a3c0c96d92b90ede483a8d3d0812572469c86952fd8d02107c57484d326d53a66901808d012217841fc80230802108474c86150ab6023435f92fd042a1acc38692070f454bf69b392b9a6424cc274cd2030122107427a808d1d32486e3de8ae89d33157c74c8654a407178490d929325724bf47d2cfa5004600842008b45264210b4984806900d607d4781834b0f12480c4b652fd8c16183400e4fa580461adc10c8fa513ee4c2a95cc3f90046008421092b925261afc88f89e725ab31e49b552b98c1a156c9b6529389b61c9292ec2e926d5486e30186050039482e55c85a515653e961fc8023223e2e5c7d2897aa413248c6ef867325a5481e990897b2407248c4ff8b369c2b08e403645898ef616226f6c2ad07bd335e90c831d2116335a663d3d700b225ec49193b68b130f341c193230042008c2c4877f1bda1ae435d85e108024f5c6638e149bdb1ae435d87bb1bda10b48b0876f00d607d46cd9202a40b34e4568520380d24a2c77083dca2c32fe465790bfa4b201645638ad3159e2b449df8ac89bdb17846f6855b0ede149c4f38965061e44926f6c77517f20c7402c8ad314f64ae455645898ef64c8c1c183cd0efe1ae430087b90c0a1aec2f08023004210046f686371d3210b403481b521a62fe42c44e99804214b40b48e99036937b635c86010f721aec2f084011bda4cdc216865500d61dbc0fa89e71b360c3c2c4d2591c4a16226f6c7b90802157c29686550e8e37b435c93d712f61ae435d8ddf25a6248c9568677217e32c450392f4a17f377c96992d5269537b66b48e988b134ab42c48a07123e2ee441e93c509f62a0c58b8e3b1569162657b8b07162a4d1c59a43cda64616241e686c51bda0fec3bd877f0b1a00841fc84010d021084a038557130e282c9844ded8d8a0fec3bf858d004205841fc8421083e21bc047898709ea31242b1864c90df1a04505936a879b4c8c2c4838310de0fec3bd80230efe163401083f908020f343608ded130e312486d9273207331449dc4ded8282019c0fa8a0b21b50f361fd877b00461dfc2c683f900421a0421086b5121e282c04689870432312418a920b0799282e5019038921f0fe4011840100b22b5c9d8929324ba4e4a437c589264600841fd81611a2e1dec437858d00461dfc1fc83831416023409b8987048a31246f685630802) (ReplayFast.packedGroup 6 0x10ec77453319ae61d548cb4a4b9e9a292a825c5af20954c9e3918b4b184d35de2908519019e35da4a7c5ed0bde414c5258d49129e1e927a6c6f11e994c8e3c383f12761317e0ea8c5ea62f1b9432b8e3b125a32a46379141140e40f4471840b0b5e2412981c31706194c062728622a5fb07ec186500d8032403296dc1d904551a46348853ca01f403c3d2827d050e088a96ac2030e3646aa95ec4990ce549462dd84aea22731bc65486ef222647da8cdc03f007a1a6a88fc3592335049e09386c09ba716a4377878684cb10046e982649a87098c6a150db8b5e43bc3c5503d88261bbc3394fef8ef62d02799c7a312f224e4637897b124644848c88a071b062e8c24a825702ba12ec799910c9fcf32a463791a89f470d943cf498183c2464248eca890fc22aea3ffc0e718a117962ac852a856b039c08e4127856a049c5a1438381ce0c421c0c70f039325b44b38ddf182a058663f92f0824f1dfc15a8ad70ef643fc33481c907022bac18b9153024e3bac8fa92b900da39340f7916b123a3ef423c8f770b1a153496c4127a1fe1dec15a877f15ae19a40e48381151e2bac18b8afd167e1c3c32f8b4714a228444e58b0d02c22cc42d285e512f625e44c08ddf18de40d4940838325e21e2c6c09053086a10e40fd834b06a61bac3f8831105d22dac6a487d101ce02fc5a68fc7058e049c3ff45e58e1e197c3d187a50bda0e2c2c1892d18de24e47d1878a82c30ad4586877b21fe1dfc56b866903920e04575831722a62bf459f87bf25aa05849bc8b1b072a10ec27d8be50bc9058667083170c02020c328916b0366040c036891d08f205821c0ca8f167e1c3c5a38aa900b20d4415c815f0f4a25ec43b8fee83932d1c81e81c8856b0e043bf82b526d6162c3af831712ba25545c58c1526360e2c18681fb1d2f1fb459e42b587021dec3bf90ff0cd20ad486d831722a61d7c7f3902d1d2e3bac8fa806d1c9a14ac29892b903de45ac7de93f908f216342a492d89d2f1dfc87f8381056a19a43bd90db062e454c3af8fe724ba257c48d8c9d12aa30544ae8c7712ae31bc95e8a491412270c5458af916121c5c38a8e97165a1efc67092d524a21e9c88f878b0f1216bc2d686ed1ec549465968af90bc249445fb52d58f7e0c5c278874709de486492b83daa4a3282452485690a6a200c9288a6ea57b1d7c3878fe69d2f16946c090531d461e2c371807f06a61a2c4388e9703aa0aa47715259a4ae0c3a928c0472295454e03591529fcf19a43bf877b21b60c5c4aa8c150f461e942f0838b18a20c347f38eeb0e0a3ef434581f103de47d403682192572163423c80889fcf255460a87a512ba2e2c1c5830d03f6160c5458af91bc6494453745839fce0c3215ac77b0efe15a415a8a5516822b645489303279e160a1c0cae9257a1dec3bf90ff0cd2436c1c0868b0df21c147a79258870307c40f7877f24b247d47a7853100da0b8c3af916b12aa3ef49fc8c1508f20e049eb5259a6b2496292ec70f15a5496692c8a7d15ce27b451689a715ba2b6c32f875f12ae25744aa8b8b182a4a0481a8a430f4a4f5c21a8833204e49743e652598efe2b1286dd0db24b14af63bd877f056a2bb295cc0db0a6149ce49e897ca4bb0b1c4664e6b8cc21a525c2cca318de0fc45df86e31709386e21d8e1b1cd5252e043894b01120c5c4f54f4f81ba3d3a892c7db11aa44927f7ca731a560b5c58680bf1fdd12de25b8460a29706248a5525381862fba902cac324ce2dea901c35105720ce28d3cab522c30e4422a508f8406423a8a5c17f0239449622f8461091e139a863c5fd0f55179630c856915fa2cfc3878b1b1bea24cc19b892d127210ec32f8a8f14a2284453985e5008e118424784e7119e10ac3fc910d218d3e8e1a9835506523e8c7b1511f95ce0d541a989c3141229241c583950f423d8c7c78b2d0f7e0d2c1a9835505ce0f7452781f103661214036503da07a436e3af82c912ae25744aa8c6f111a2e2c60a8b5922da436c88f8a4914122be455e82bf0722445c5aa82fb19aa131c0fe884103d2255460a8abd16aa282452482bf21b62d6488b84c710d21c5c4ab888d18de0e4466a895d18ee0aa47718a6ea23f38ec52187ed1c3e267c5128ab1087210d41ca8bef058e252405680b1245e297287fc67d04c9436e54593bd14f1433e24c8906856b15a487f82f1056a288454a8aa500b2160e30c875f12ba25545c58c150b050ad63af90ff05e215a44ab895d12aa326c6378b8b182a0ad402c861921b6433c50e8582a19f057c70f42b592aa30544ae8b8b12ae31bc64d89a314522b1c5698a7b056a1c3c8678a43126237d421784c1086a17840c58acb17de0af42ab894901ce02b49178a5ea1ff1d8c4ab895d12aa326c6378b8b182a45b487f8aa5152638ec53b50ffa1fe436e86d8a8aa1ff1c3c8678b5502be29e286dc15f219d07267128b3f151e2b0456b8e3b040a0e440e450bd92721b62850c43b1a661a6c27d8cc6a12b2bbc2d28af4a0732bfc21d8b1ca0030ea41d3801a97b330545ec8e1f2569324664887a49e9f47d429843d38c960f4c326480980322022670c5bb19c126f600e8fa7137937b61cf8dec9ce70d5c3c54be78aca14aa5e9c70f13234eb46c5494f8e361fe2487c1f111f522863878e2e90bb01ac80045df950e38ec55c45839142387a216c2b7040a)) (q (ReplayFast.packedGroup 6 0x32c42ad92a125a6378473b4161800a049c35d8161166a2cb45848af916821b942088d8da3ce2d2c4ff4161800a05845768c7f824e1aec56e92ad15ca363456d4161800a049c35d92ad18fe2b6481681609c87461c58e4161961e2bfc59d8411152205845618e0d14e9058659d8aff161e0c6c02c8de303aa2edc48f8c151772058263fc1270d76001463f8e43137e28145228ad115122cac94f92c1263e016418d81c9839236043c5834b05d202fc3758d810dda414c6a4908b12f623946ef851b206a3f1a845c94f1ced390e09386bb000a31fc7218a7f135627c45188af5158e1b946c0931700b225b45588f891246378c72ec1d52321390e09386bb000a31fc9568d8c9c1b011c1c88e0c9b1b1044372870f140e46cc48f8927170200fc21c843517722e8419b896f0fda2e8c36d8d81038a2a1c4dd8acf211629aa63fcac9160e2a043878059063a3f9c49689791c761fb463f8ab2995b13246568af7212a1c3c9b09120995b4ab46568b1525824a848c34cad882232b2687c5e91b9132b6372870f2412413c4b690fd0f0d13269568b0516022b244d78a3513ea2bbc583870f0bd2362c3ce8979266e50ea002c127000a16e42af864b0a561ce40724005800a2b9c09386bb000a15a426491b5085e2b7457692ad195a2b949f38ada995b247c5dc93590d29132630c92ad15ba132458e89cf14aa2bfc59d84fb087640b42088d910d2a1b9c374892d184250d46da44c995b61324572492f9cba2332264cadd15be10448844005824e1aec2648005125e2b4c5458b3516122c5c57c8b410dca435c2088d8d154924be00281270992186435d892f195a0c6c5fc830d0aba343468781fb163a2c04387841125fa46aa656c005024e1aec26493410aba435c8da8cad1c4a10bc0738e43275a2c3c5488ac327722aaa9d6ce251c864da49d693e714fe2ac49dc8a989c874ab455d8ad115124b041c88e42a7cf104450353ad923e24a45dc8b5910fa45b47c089dea6d32b245598b0715022a6c372941ca6832bc458e8b01162a1c3c2088edd25fb242c503492f800a049c35d84c90c324ab44978bf90aba34346878acb15062c744d989f916021c3ca1f8a6708221b942588a071b22482448f8927086a24ec5dc8337174640d4845cfd124ee121e24388cf09cd24be09384c90d764d04a1f855d236a32b4227819d078f00840834005824e1aec26492ad0a6a0f1c002943f15a62cd45848af916824f9c27784110dca13ec18d8a07197e34dc49382b9017e30cc55282e91b6a0ee42c79074899316e42af852d21a614ac65c84c8800b14d409386bb078e24bca1f908b161e2bfc59d8a9114ea40b46fa80051361422e09384b107161aec956870f211629fc4d589f114622bbc5638af714c61b9427d93ad26d224ec4bd82c7058a2e8c36d87ab046217f43fe8d4b0fa20fa46c8508b8d7650ea690cad11e5e2a8a1e3d2ad21162b4c59a8b0915f22d049f384110dca13ec18d8cbf1a6e0ae405f830f061a2a9469083c6a1174ab4497831b21162b645878aff205a37d427d843b125a45ec79780e718f22aaa845c31b255a4bf453f8aef158e2bdc27d936905720c3c1868a99232a46941b8908aa6d31b9418d883d1292247c49691911bca1fb40ea8a9903f64da297ec31b255a10ec387888b125a24cc654886725fa13ec7a58540a5fb0c6c583919103aa378c9e651cf9e9645ee97e8ff8925f4ab4497870f22f6499c445892d171632a48e78cab09f61044a1e883a995732ac5645435a86a1472a1fd2ad287e2c5c5788b1d16022c5438786e5082219cc48f8bb91dba0e8c1d2923ea87f0e2c9568535287e24bc9f3543f87460e9492b91d31e36006c00c801d2006253448888f9057213ec20886e5197d24be956870f125e45ee53f8aef158e2ac427d917b1c7550f655d82bf15a150ee956892f925e222a9f3d2ad15a64f9c5a0543984d209bc1ef5437988e3692a1ac15b0b694f9e59a8b09162e2be455e86e508220afc9f3543397222fd2a18c2bf285f41446bf542d83e21a2a7fecadd1ffa2a5aa15c26f02ca01b295ec495257950a655186571549509e1338240a84b195c59b5413a5d2504c55f54239592331c7788ab2a843400c1a891d2a83b0afc1a88dcca77f195c2d2878b12da248c81e8967109a23942088bb71b42146429086f10eb213fc19d8339029a07049df5413857e2332a07ca49266a28c2a06c01b003a23e29fbd3f715ed501e298896505d607ac8fa42f78d360bdc41e53f7966a2c1c9e18b14a7eb0afc19d53e5a73a4a7c56e91e715c54f7e0d98650a7bb4b343c453db96762edc5874f4f80ce3d3a34cc7cd0d31087614b81d104394f663ac851a99c731bc3c482cb19c516d602d89090b694f260b4816b05d14f1605680d2a77f352493bcfc724ee2d929dec3950f553f660d08fd8a7730adc32b81e11c763bfc49653b7857220f29d6c4fb0cae248c5e78ddf107e27fc60289950fda0b1c2058beea747222418053a189f62aca9c9c6fd27030ddc3cf4cb3803a32ca9bcc36f073e0f7a77fcca919463bfc4665377803e03829b9ce7715f14dbe42f88c71d7e35429b6c2cf09d14d9e56782b915414d8657885e915e918a604e80990c513cce4d98a391e654d364d58a311e671c3c3d18f3326ed4cde6548c6f1ae6292a99ac09d012e28e421d8460a667) (q (ReplayFast.packedGroup 6 0x2df685f87b900162df42ae877096fb4f049b48b7d0632347c568941da5be2a5453d8a5f27cf0a145634d1f95ca4f045be831926d2347c54b4b7d958a2b9c57290bf27822b7c9b487b900164f9c5099417057e2ac45be8a78a82f13ec32b88cd110224b45bf91bf15614da65848add06360c749b4541389f60a12a06cddb150531ee0668351057213ec41e88e112ce21cc63d83f10ce20b6a009caef160210ec00953e794ba0afc966c65714c6299c27d9051a0a246fa68fc2b9259a2b7c5308d1f15b54f0685f800b277f1ee43b953bb97462c1a85fd0bf167a42fc5de4f379e6e362a85fd0bf15c642fc57390bf15da2b9456e85a51afa2b6a9dcd3a705d20bac996942aa75b09bc036528d8b4a2b7285fd3ad27720c6c85f51bf89f6195c41d8b810822420494686730e1a46fa9dcc00b17f54eb60058bfca74f02e40b180e0a74b1d645c3cb8705d14e8e9d280e09fd72b6c7f58a60a6c3195c9acc411257105060a08ad09a1f2ac455a8d0f15754d061a88ddaa66f01645694f2196562b3c57a86571e41002e3bd800aa63b040c8b553179f22488295cd07f0a31002e002800b167937761c58ddca14341444454f7981ca14aa222cb370cae1112005c00500164daa5ded321168a3de459b444596162a3459b8abf14e22a9c0f080cd1779002e002892f088a049c18c90a121fe3d3c8a991f500da444495c800b070a0b9c0f7916b008211e496c400b8632454c8fa92b922223d3c036931703de1a2c250800aa62f0c648b5926f021142860938005214149be04683a5247708644fb50a1a1422d1291bc5b90abe14aa850d0a1166d45ee21d84fb040a4192222c445000a2d12222c005088a24be2208a8d157e4c7485c4445824e24bc937800506324c5c04181f122d6040c8bd831921ae1574222923724760ba28bdc0050882049c18c8ed89f933f2434a4ed995aa271c5068a4d16162a344d681c9165d24be0938005125e110456a865f1db124be220831916324ba457d8f911bea197c8bd892d071624ba937c00524de2d1298bc3191bc549be002926f166d4bf69fc8964a4df001493789c7141a29345858a8d262e2afa937d0a1024d09ae134826b05d9469e56a8b1925d23e445388abf1aae504c477517b98f2039c8bd5037882240da76cca8d157e504c76c518f803250328c5c2bf155d35ae0ea8d6aa1430c64884508b8876011c823891f10a221cc45c8de5044e3cc46a784610926463a832cd5701e64e8c47b4c4d90ce21925bec41114c238345574b6783c220f408cc91f176d004e32b89af146a27d45408a9b279a299415c83511b9a341c0098f550dde21cc43d8907208e20f464e80c902ae14e408c4a4988223832196c41105d20b9c05f81d50659253e0e68042835710ec626414195962b245638acf2762343a04ec09d135628c457a8aef15e24d84558918b13e5027632b8f21035602740a0896d11062f3c93791a68283195c790814111de422a0a0c6571e42414c7a68ca916fa23046b98b671492253c832897b0bde43f45e790a0813b195c790892d12662e2c6548c6f16fa0cdc433891b12fa23046b98b67281e011c04e90fd241610ec2f48ee8813b414c7a6809d007e0502790ca8716262c1455c843b09f650c20d5c657035625b44b38971124622f45e78ddf182a246c4608d73281e466c751926f15062c0455a92d5213e0e447908355277d06ae32b81ab11de24b4845c979211643f4937c5e92141422e8298f4d0cae1e1c3778a49005e00b44d9926f135d06ae32b8ca916fa23046b98b67035643f4905843b19de37846bf41aba0a63d340d5906496cf2d9c5415065949225fc48d897b179e220c32b894f0bde1894850817b156a08148dd4a499d46253c53c8cef1505253e32b919b25aa292421d843914722db20d5d05312662e2c19b891b12fa503c75187d9107206ac31285e913f2253a5becc21119a0afc559920b16f931fe92b93ba9493466c6bf8695144a1c645b6409da0a63d34230845f013a10444fa8141929e3f2a002c127000a1eec5738127000a1eec57680050e6e039409387b90f761da435d8c7f0a56163c0a0939d12ce30540b0c70f27950506909842f273a25b46ef8a42800b049c35d92ad0ad200140b0814115a62a2c59a8a0914922cb457c8b410dca419495a8b1700b2422c55e93ef057e25ec4bc883f124631bc2828507232235cc829898ea1171b94573831d20ca2c5c5248a09138629bc7f38047117623bc48b89791ace41847c78ccf07163d24525830f118e25bc0738473127a14fc36f850704661f32832c55b0eea4194552835103c20fc4743896ca0cb0c74573414182c2001409386bb255a050456c89cf142a295457f8b3b15222ccc816908b256e2c749e0843b111641942ec8b8b14ea21cc45c80e712fa011c3d5845f20c20e2c7a4840f18f23314555508b8ab62eb490980e7085e290c49a88891f022b0c65880589ef73f9c49641418ad2049c00286bb02c2422c9568f7b25fa1c3c0a093cb12f64e9c56f52fda6c24d320a0c70f024e1aec002816121164ab47bd933725f9002e00585c10b1a4b640a0819918f14cde3878059063a3f9c884892d21023b7297ecacb11162e2c4be9416a2133f9c49689790fda387c0fd838b13ed3dee909842f0dca1c3c5218d91125a10046378f7b2221422e568931f00b2) (ReplayFast.packedGroup 6 0x306c3bd865f16820d4459e8b1716121784537892b157a469e20c92ac9fdf34ac5384c1b8cbe2b9a5bcc65715c9004e0098fef16122c5c27d8ad3057220f443983511a5629ba009cc1f16f2180c30285e100262b1456491d325be2b2c1648ac708764884712831b0746473a009c77b0572307c5bc85e10592502c0098c1b163a13ec432886727862bfa63dc4fb10ca35ec433843b27ee3f74531841901e62ac260dc5e11a620d44164940b00260ae463d91a70572299c58a8419156a306c4f951a789f623346bd897908764dca63dc3510572469c15c84fb1af631ec21d8a62a34f50345784013961e2c2c580856900262c1c20c91a680271ef430c80131e21502e56e8adf09f60ae4432886727862b6a9e9c7511c9339243a54b79983e4f4c3bd85e1000e2b2c96f8ac9159e4ec452f8d3d16f223845568c1513160c6c667914f1fb94fb664689f2a7d3006400e93e89223006400e801b12214fa600d894ca7a7001c5624c1f80962cfc32f877b00962d1c0258b0d15ae0ae458d84fb107e25ec41e8967167e284452889cb06a21e2488f8e1f00ca1bb460f53c1927a20ea98ec0cf0a35338e0168ce28fdf1c5c3f74ed7856e3b5a94ac01f2639487630c8006a42b13f490e5131857a44c27e5c05d242931ce1b48c7281ef0bf407b80f525293cee79d8fca84bb131412e505b9e76416a7a1c7151e8547465e291d0920b41044824be5887e2f9263fc31718fd2f0e04d8bc29f4b16ec7d2523582e248d23f3c2c90fcd38b60358e2c9297022c4a552818cbe4a028e1c7bf2385289e15c8a26a26314048984e4f842a393a955c6fd25554e4e15c93d2a6d315649f4521584e6485272bc2151cad4d063da9392a64b0c5c636510d89ae4c92244c489221945a6294916880bb09cc02e532f8e26082497852cd8bd239da902d411157924be4978b3c9f3b2cdc5538a7115f632945464ed98ea63b1c279404b8ef6012a73ec2d7276e21ca0e4ce7d1601012e005804b0392157463587710eee15443dc80e71db20c649974ed98096002c0e48a1b8aba1dc43dc936a8393072450d831b063a318699b8e2518c22b0c5489205171b2e3471d4c61a66e38948db805914522b244f48acf2762297c563925d155a29ec066865f040a31843f0892d184231bc4a485211d5a10346614e699bce3e0250dca1b03920c64222cac51cd22b9a0e4c00b0ee607243dd8b4500161dcc0e487bb167a002c3b981c90f7611142208ed90ee61eec49741c995da2b8c5628ae7088a2b7473485a50e1e269c51689ed039229f2734ca130cbe1c3c70f897b155e29f46ef87e0888b002c3b98a1b0f762d14222800b0ee6286c3dd8e69165e2b542d28aa7270a0d4415c896d11ca21dc53880cd05b63e742904e698016286c7348772943715a456e8aed15ce2b8c2d2828f12da25bc4b3897111ca24f460a891b178a10249eb85ef0cbe1c3c54b8ac5182a1e949db8393145a27b427f8b4d118e409c0b0c2331aa1012e00581610096286c8dfc7bd18b93c465648b09160229945598cab15de2a0466380f3087646ec83288850eaa502a50dcf11168a3c4458c800b088a3c44585844114362cba79bcb0b08823cda50dc4fb0b4a286a6e3cdc727493cde59789ad25663cdc5384ec59d8a2c026aec5071ab942fe0f791549e23002c0b08bfd009516d6254868480970584222804b08322c640b08445009610645538161088a012c20c8ad502c2002c222804b065e1ef420c866916160ae42208b2f138e28344d692b31e22362a025c5691c4a42fc30c804b15b2273c52a8b0f163a2aac5618a7501e6499c7c08ed711020d341a78c211a7e4fb424a85b4809738940258b0115962ad454e8a6707220d4406682d710e62d6422a404b9c4a46fc5148ad3159227a496f8a95155a297c4a480cd01e6207444088ef0236439428687910a8225443fc82050876012a8dfce25234e46fc5528abd14de0d441c88ed6a37f469c27d8e25237e2a4c52d894901e623bc2a0843b153146fe27d8351237e297432f875b10fa34aa8dfc35109f60e4476b865f129224b4531843b1afe29628d3ce25161226bc51a89f515362acc655870f14ca0d4402f88811106328c446894912f6116c5df92030a0a1eac0e082310bf617f45a750bf9c4a111433490bf15a6270c5048b0925462cb458b8aa5157a17a47888ceea17f389402c8acf15964b7c2f48ef882c3058485f8ae900161ee4562917b980a284c5738add15be2abc5308adb22f629f285fcadf15ce2b1456e8adb152e13ec15c865f20a31c3c8504d1f84d21d4a0b0caed02c22b9a5bec94912f12dd60f78ba882c3002c2228add15c6169456f84fb1b320582222d0bf088a2dd42ae800b178e2d125bac445161e2b6485f800b168a2c7459d8b410f722bfc5ba82bf05722b0c6028aaa96eb13ec32b9050888b42fc0058b751a3e46d42ae842f16fa1ef486b87790636111459e4d1f96ea2cdc5ba8b3d217e2df43de800b065e195c5ba91a699bf25dc5464c0586321dca5becae916eb42fc00587b927824da45be831b063a31ac7128c0515a22aec58a8aa314da2bdc079835116e930167128d1f283a195c6028af1153a4d045414c058cae13ec41e88cd259a247c43988b911de24b4a0b903d19be277ca079099180a46fc9428a7f198a2a6268fcb17154a2a2c537941315f1)))) (q (q (ReplayFast.packedGroup 6 0x504c21d87551aad504e21d820501e636fc6bf5411889a4a8aa06cba91f6a07cc0358424a8171ebc3b84a0b8026282c0725233a4662592018c03115b94fde371868526414fb622386a8a7d31eec19753e59a36006a702ce050f454f6e26b84db0d51282e2558a0aa78f0a5414886aa8c7318cc31c8770a7430a5c14d86aaa6f32a9c58592e926e72cdc5388a8d050a2bea6aacd5516014d3631e87709d9b01a47664b9fa546208c5cf86aaa63f010c02286ae96a3111c5a85317977a29aa871c01d0036438a984caa3056e2aea934d26913114a8e3578e550d51488626a84d10d510c0e35584d90d5d012e3878af88027027400986010efe012a0a0c65f0db5046623c84ae80632b7c9e38aae802702743ae80310efe004c02581190282178451b830315962b4c5648ac715a2195c92e9186a3a713bc3018751055e0f0c6708650991b1e9c6468788a3a303cc5304f1180463ed2018c09d0eba1dfc009804b0232180c30281410062012c2f08f11163213ec95842ab85564de28e7c2e900da43fe0b483e29d8b3f9c59b4d7d8b0e1a14250806c98c34e8455a4bbd856e34aa2c3c68904e21a12222c1f105d902763bf804b0bc211142b485870f761dec5de809d239e343c63092a30b4a47c47154c6198c235f49f78c8d11c535f66308d7d2699318698f8ad0813b11142c3809d0f761dfc025860d0c160c6c5fc8e430a923b125dec4450b0e1dec3bf8419146e31822c3c5870ef62ef22c3c77f009617844c38445013a1dfc025860d0c160c6c94a930918fe3c842a4854d0eee161c87f83fea39f2c3c5a08ad915222b0c59d8aff149229d28d3cad506a22a9a721c2ad0746390a8bdc70f1611343e6878b08a29326fc5028a4516d943f62568708a1c701140208556a1bb2aac56182b715563fae4928a74888b1dfc7f58444a063379c50b4ff3968240c459d4feb95d23fac3bd809d0efe012c2f083191fe64ab46f181d527ae25ec4bc892318de4f949ed8ada9fe70c6435d90bf0eee15248b54feb8efe4cea7cec7530e920a5415845df8bbe2cb279fc75905093cde0828fa69e671e2c3c486e5253d3c967f58ae49e432f344118c78977b2ef459e42b5856a155a40ac81514853c7e02380cd22513b162ee83109cd73e745974e478082010c1884e4387c20f6c0b581b69bd337a43d24ddd9fe61e2a69cd07f1a79343e6638e2a995b16942f487a716e6369263dc8e5107e146416182c121b9306e7f3897897230ea407f8c7896df13ec5b74b7980d2019c38449eb80ce07c45d546918d160394343409d8eba1dfc04e443d887a39aa2d3c5a70c6f06a4312453ba69e20fa181c04b0c0a180c01885e106062cf458c8abf057e2c2ca1293168607012c30286030062178429d8b09162e13ec95683028a77012c302860300621a4429d4031863a1ef48669257061a18dc01889ea8d23012c3bd85e10ad21a4458e8f3316291a46025877b0bc21a42495d21907c51a46348865715ee2aec9e18c0113e51a4627d84c915862aec55893c3082223bc65493b48a770c743de93e9055a14ec86692570c6e0f8229dcb0715de2c042f08ab30876195c4d78a3513e613243ce897b0a0a2f3c6ef8bf51722150a0a0c141154e04643348a9b153a2a9402585e10832389432f8c7a8283012c2f0942915362a745528a990e1e461a08ccac5152e046457487b90d7645ea08ccae7152e1dec56f8b7915ba012c2f0856902820c646f181d515ca2bb47d781192699050627d84c9155d027604e8b0d16362cfc59884fb024e4a9c0a0865716721dec5a385a50862366447786910f45050604e8b1b15ae24ac5548141254e2cc43bd8b0d09f62cfc5a384c90b4a2b0418b8dc712f24b32264c2bf1e4910c62d28c2118de33d48a4414195d60276495804b0bc2306c04e87550eae1dec8db8141165a2c2458b8431168213246108c6f21c645246c08b3508021b8c79e8684899323bc4bc8f3f27de37743d34141828224ac60d809d236e195c29d91a7099114ee51b8ad0899324ac60d809d236e195c3aa804b0bc228dc58a8abb16560e44667897b179e36b4536409d8096178404e8b09162e2a9427d8303167a1dec5a08b09063a2c5c27d8419166a2be41968411069634e2181cad3157a3c7c9f7409da36e02740a0cb190ef63cda04ec77b013a28dc0a0409d8ef6012c2f08303013a10646568aff205a390a04ec04b0992185426d84cd06061eec3bd85e1146e14ec5898b1d156a2c544f9809d12f21d2463786e31b0114ee3bd804b0606178427d853b146e0c0c27d804b0bc23c842d28d0f057e219441e8d7b107e30cc19b8967007e503c8e844c986061eec3bd831d009617840d0819f032a31e41ee834b09922c7487e8ab527da1e2a264c04b0bc213ec264853b9586358453a44c98096178427d84c91572358453544c98b4a1e2c4b6896712e223945e78c15123636947ee8625021e391a181c77b161e0c0c20c84c88607012c2f08cab15661e9c4bd8bcf1d8a012c2f08cab0f4e25ec6ef888315660afc5808cc70d3e14ec1814c1b95ce197c562892b18362b726e3cc2118de371c4664c1b809627bc7288a97183631e44fb8319232a307e0e68218983717845308adf09f63584557492b983e004c5868b3f15ae197c58d8b3f0bc213ec79788ef27862bf2009cc1f002624ac32f8ad29257) (ReplayFast.packedGroup 6 0x2f3c018410d8d72043460187b919ae04fc67381b91ee611242b041b998061ee4086872b1bf504fe086813f0892043409f83f918061ae4342872b2392085c04681fb0e0a1b8c34487ad085e335c3dc8bfd1cb2417c16f82e3037239b43bf8f4f17222bb27a7cc030f7250ea5c8cadd1b022abc5c8896c9cdb17540ba812120c904fe35c813e9cb3300c3dc8cd70ac13426a3f8e6c99af300c08686b913d61f3c210806d0d0a276c06e876d00bb14c402e82e89807043435c8bfd180a1dc4688813f085e0fe422386850e0a300c2af8f4f1f2a1274926870d1dee1e8c4bd8bcf15be14f42a1850313a9300e08686b9180a04fc3b983f90d121a1438286f505be0b8c22383fd085e1dc468889eb17fa158468486ab0e3e1cb4a2e81af19ae300c5704cd78b7e335a601c70d0ad21e0409a8e5902ea0e2c2c790c50be6140c60150c5963a2c04a3f94be9a13043435c8c05027e1dc468885610ee60fe434486850e0a1bd416f82e3085e2ff40fd8217093a18f43248175024234243bf906595be2b842f985030a7a23bc465857b1f0f2bb42cd8adc9a132b7c5578b9112f652cc50b87a119263bc444388671a1247442a04d0989f62b72649ca5f15964b7c8324b9191062f3c0dd8a5f15964b7c6ab41bb94263bc2086c6b903760434602813f2452113424e8217060512769e38d08827f4314a29410d83761ae498f810d011e023409f8c9301fe085c22686ae827f0434046808f0f5a06ec35c931f13d61c140368685093a11343578217172204fc3c0410d83761ae44f58bfd08d20434382868526a2396c04882b088d3514c38e8da4821b1ae498f80d70f5a06ec2348319021a02f409c813b0f0111a606b80690f5a1ae44f58bfd18c60ba48ac816523d6113488692210b1a1e020ddc6b9263e33e40dd8f87254600645cf8e55278e4e8492386e30dea1c1406b8c4127a611a43b6854b05d2059405e44698d72310406b8e5717fa49d4073887526fa1e049488aaf15da2b8c5628add1f0211a46c0537d86d20d2293ac0bd0aa204ec30952478e9a1d2c3dc8f949f0f1ae467c89eb17fa023408082b124ea151c6498f95248d06ee35c931f17fa1aac357870d0e3e490c0808bcd0a8e324c3828685037610049f04c9382664df22a3c609192506ee35c868519f227ac5fe8f951f3a1eb40dd8f8720bd06ee080855b0eda151c21280690376068c09e93b8a7c304041c583ab075a06840cc877d0efe154405e855d292a4f82a5fcd990f494f8605f93e0a97b44cca5dc0a3023d4f863d2897b11ca148456e527582021a9c10b94bb24e937ee35c868527c21c7c38e83f9003a1abc10b8ce71bf6344c08294bb834231e26fdcdfb0ac104fe07f813f18f202f498780d7095201b2a1dc6b917fa2b8a7c3cf8d19f207bc171931f1f0e006438f93c728753e1e0808f870aa152e64b688fd13e6269c51685950a0615ec2bc94b78f0e1e2c246814f23f552d655c85e7156d52a62a9854f033e52a2a56d4ad23c552ce7328ac4a95f156ca5754b18b1e44422bac55b0ae952bea5394af0aeb15d45d654af8ab652a4a56c08f033e52ae6769212a953478c083852d0042174421354a78a5e037c05b802125532eb49548552a94b07c403654a38f5a0a5476c879f0ee609a41e482b0a943008ca4fc1cd1ef9527634287690f3d526e0ea82dca93310d421c8b4e82230adc48f892916b21f9443e8791044e044416c46378b2e18daa4bcb0716421644595549582262ca45998591161d524e15d94918cce2332a47cf6f0ff952363d88ae8a9171df456a54899ad61472a43c425089a149c80247fb95962ab45678a950ff6297aa42c3fd2907488423e5481833e185263ecc7d003951f6a3f947d0a3551fe27e84fb162151f60898591165151ee28588cca8f30af406182d8a8ef32a48c881db0e4631bc32c88e31b064af41658359119a1fc47b78906a8eb02ac0ac8b62a8e70c747754295a8e2024414a8f950e9151c67638f950ea551be138806c935326a428e546d959a0fc454f546b955a0fc45494a2795ae289c554546982fa05ec17e54678efa4fc2882d105161951665578ae514c20afca2c426d84da09cc1ef546583e21a1aa30c6e328c23b9aa31c6eb0dda1fc2a30c1ef0d0d334666882faa8bf1964572545d803a5042a2dc2131b3a1dac186545995be2dfc32c8f60a8af219c2a054558df21d32a29c6b50d51438e00c90e2a8a3074410b4f17840a08a24a8c7f11a921f444a880f50a190d365b287d11a9220ac117834d025e0cfa131c263047d30b678b8c2d1ae1451601f803b228a27e24a8c7f916ca03d44a8544f882213a2882cafd08222ce25a9cb0516a62caa2f5c5eb2209513632c8d7a9b4b1adc951410f8b4a13ec4ab895512be326c610898b123638f46d28eb51fba42643118625096a043a0b5c3db07c20dbc90c827302d60e1a087c17b021e294aa25c6591ac151265968b0515ea4f0c5895447855e1d2aa22c1ef0d15469e8d38b44a88712542478622a883196459d543f958e2b448408acaa87b1f84546543b9f2a1d3215ac42f08ae0ad2a1ac1ed0d0d50c63af8b9523ed50ae59d8aab21b22a42a14d2211b4e1a145bc8d7c8cfb19f4072441b88361162a12cb390dca2d1a122c3fd0d5107de12281f6a83b06f45b14bd597aa14ba4c2c96d18de2f3c4c28ee8a82f)) (q (ReplayFast.packedGroup 6 0x4fc18c86b91ade042c5fe8ae115c6393e2ca8aec9aab2c4c58e85951621335e09f8319021a27bc4b586b919ce156c0848f2106221c7410993ed008527be085813f063235bca4a877f0d72339c0868bfd19ae27bc2a4860d1c9e0c4266bc6b90216163c09f83191ade52543bf8bfd277204342c6922119ae0c4410992330042520c035925e99af0c6408686b919264f94109819d13ed324e4b280b7246527be18c89ef1ca227dc63c821325fa00844f341afa4162b0a09fc58f027e324c35c8bfd15da163c09f8d55035e165473486b917fa2b84296852b1cb2036c66b931e9cb3043435c8bfd0046346c7be81fb0a563374213806b09460ac43a6870d0efe47aca59897b110639645574e698b1e04fc6aa81af0b2a1ae45fe810d1a2237f488880db01ba392c8178cf927ca2b843bf860d2689355635c8bfd0216163c09f8c9315da2b8c2ca855b14c22abc56f8ae101e617a43bf8a171cd22b126a3c0231ef934360118cd787f2432a649c10d0d722ff46b787ad139a0dec17087971dbe3e742518530939b1eb43cf86fd194e1bec06e8531139a008c213413f8d722ff409f845d0ef62b742c88ae0827f042c0868b2b160a2ae45438a41137604fc22e85350ef644d43be8a6b163e343456784fd0b3216745a98047057e196476988650dd20cdc02d8c0391aa118a5c8c45d021a1df43bd86b917fa2b945578add15c22b1456d84fd057e104432c92b888bb1ae45fe81af08ba2bb40859495021a1ae45fe8a2d13da269c5728aaf15ba2b842f384fd0cb2479c890871712da259c38a8c7b182a3a943fe445d8d722ff4086877f08ba2e444b693a897232bb45628add1106239449191eb145a27b45308ae5155e29f415f82fd01d62b6c2088fe920224cc428c80cb09fe263a22ec6b917fa06bc9468aec87572c145a98518827f04fc3bf877d02161ae45fe8ef7059206bc5768aaf15be2b84018826b979e25eca5c413f8d722ff409f81af8d722ff40858ae2827f47ac56f85e9027e333a085c10d0d722ff43dc8c41180a1dc43b9855f035e0084011826b02161df43bd91eb1a12335c56e86e30dfa1e5c4e680bf0e562e4460190cb085e17cc22e8bcf12f61eac38686ab03f6085c1d584df0939300e58a8ab515e24d5481b445d8be63ad21d5c8f311ee33ec4448e59157629e45588a5d08221172085c6b90f7230145fe8aaf0d721ee43b8855f17fa30140d780232196300c3bf8c4115ba04341d5826b088e0ff4010810b19261c3438f801d1dce048409b8d5506963c0a649d1eb219610bc35581fb21ea324a601c6b9021a2ff4a2f810d0f721ae46208c050ee2157c0d78023219610bc684826b07ca2ff46018ab315762ac47368d470822489c69b4c039a12300c56e8ae515b63a0c4778adf1aae3ad42f98a689d0710446548c212282465c93d85af0b3627f451e8a85218a263c33c4c0395fe29d45488ac3161e2c747a780471aae3bb422f426b835e1ae43dc8c050046432c2178c410ee61dc42af810d17fa075416f82e303ea09ac138875309be18f43cf8e830efe3424a2f8c0315fe29d45618b0f163a3d3c07990089807342456e8ae523c22c4457989d5180547862cd8e3515b53a0e8f58add155e43d45688ac715964b7c9cb8c03882240220d7c6b90f7231045fe8c03035e3a0c35c87b9180a2ff462090cb180711349148091180506be35c87b9180a06bc86550f595be13eca2c4d099a1251fc5804d559aaa25e4a594d5598de223473391e09a8f2acc55d8ab1158639b420890f4835f1ae43dc87730ee2157c6028c41021a2ff400f810b0d521abc386871d1caa07ec0e881af19ae351c302877f07563554176834b265a520c773812123d247ae5098ac4a3d32abc72c888118de22349fa91e195a2360c56c4ee78c0a163432081a29cdb3b9c5614e599de24e5c1804d55a74e03840b481a29a8f043435c87b90ee2157c5fe8773003e335c6208c050f02351c05f93a701c24df41c58d550f4a25ec47288831cb239b2862cb210dca2ca272cd47f0a3a146c7a794610b360c046fdc9d51621355672c8dfb0f5625ec47288831aaa39b4832d1330a3a3d3e57f8411167539b655981c9060135563ac947f1aa939665888d090e5537ee2f98b1d1602166c648472b96422c0c3958af29a8f0bb447d83671a8d335e66b82ed06f63b7c6a3c4f11f39335e17081b981c205c43cf41af8e1a1ae43dc87710abe3014620810d17fa1b8c39681b90efa1dec65386fb1dbe173c0d782ed0ca202fc2f08add28fe2e4450987ab12f6220c0dd8abb0e562ac25c8cad1158e1cae32c8d9483731b8c00f870b1e060d2c13983850efe06e457f8a7515222b0c58791e1163a2cec07984111a8e0c020dcc78912da25bc4b388e5127a30543d18ae10be606e458a8b0115e2104493d41b98b3615ac9dd410d8d72043401181ef1f1a2e44a29872b0ee206e42af8ba883732e44a2986b9021a42fc18c802303de3e343958cd70ee21bd438686f729062eac37191e90d122ff4a1d81b91bf64e9c72c85e10b1a3bca72cc13f0f4537ee47d8add296625e46378d8115d9335e62d8ba88373149c17688fb29660d2c4bc8c6f03712e465c886b9021a07bc68d802317fa2ea462d9229089a300e38e924c972304340f786b9217e2eac011876d23d22ea406e852c83731e24576413f92f6) (q (ReplayFast.packedGroup 6 0x1d5c33087db05fe1f4448980a7226634bc2d285fe9853007400d80191f4e177461448ff804a2024806875f12ba2e2c81a838b18fe22b400d801d003226f44a68c7712ae3084451803725aa080c1cb8697128e1d54330894b0fa2400c47f80c71e52423c28e85ad008e105a63fc01b003a00644de894d004a2024806875f12aa30544ae8b8b18ee255c63788d9114600dc63f9003223e09741938e1f1c8e1e8c0c58f97040609f434b82230eaa077447f87f10b5a375a7cbc89f0ffa0e6c10284c09c8f0094404875f12aa305400d801d003226f44a68c7f04ba387c46c80371f4e177438c871b0ffa0e64614cf97128d0976012895718de400c88f900d12aa30544468ca3003a006c00c88d9006e237ca10815f241a30a412e87a698ff0094404875f12aa30544ae8b8b0036007400c88d9006e31fc61487a719321c6c2f087fd0bfa391a63fd00d003a006c00c88d9006e0e2c4a59059040a0e5c1cc84c10ff926f663f89bc898333ac38c84c10d3931fe8068025223620224dec01d0032006c4a389bd0a1e0094404900d0ebe255c4468ca318de23644518fa70bba31fc80190e30eae3e5c46f9421243a057c90692f71e622e648758e27029a433a871cf2f11be3e5e1ce83149c371d643aa87e10f422d724dec02510121d7c4ae8b8b12aa30543478e771486178429b89bd247d01264aa8b59040a25745c586970eae0bfc17d81870cc21a7481a898b18ee386c07980f51a962d94024908e9c971784723d0e3247d30a60128be91011294e2048a530c4923762c884fd18510ed604985f31f2d009600d8019003a00944e9801d003600648068e4720b20ed4801831d027e237435d891111f2449c91f8e4b2465449e5118657040a10ec5fa893310ce23fca0987591aad23761da8bfd20050ed6488801b003a006446e894d076a1dfc79a84fd201a0b2489388f9050a23fa893c01b003a462a659c205056e03cca0b894f9b9e1e4246ed00d1c8e416415b87bb003a006c00c8e4b247e23fc48888dd1966157c3b88cbd0d76288c47c86572825237648888ff0032006c00e8e4b247e40347239059008a17a48938a230d72432a1dace4720b20adc164801b003a006446f83912312392c91f88ff00be03cc44088871946219c04988dd0ef63c6ca1082d7017e253c1da51898036007400c88df2312006c00e8019129a391c82c8391201a0adc1648a230026081479a82fb09fa220479786572316463a723c01d003600644e9831b1c8d392e2ad8e4aa3171aeca0651898036007400c80450bba1ae4357517398fe251a70ec5051c3944d69c587a2a1eb22f45e79061196a2d3a82fc52f095237f2826c42f1dd140de25184a90ca1402e65380dd145d392624e93c70e3e3922804c54d033e4a8a781c0cb0a353bb618e89f718a2084c6494ee7827e010c18c8b909dcb3dcc754d1dd0d5d3a1e3b0893112ba1784408cb8b25cd06d6325865302da06d2388c5c9145e3ecc3cf42cd88de1c4436c40d18eca2e548c840ab98de308427e91370f0e146412d8159092e35243ec805b102222bc75480ab01a20b347438e1d8cca2332055c00d01563872754cc2109fa146446584051d0e034405580a9119a1b3490a4e8798424134a498b649cd337f429784230bb535d633e92369a37462444549639d0e258a5eacf7308921adc6c781cd2819253e2af90b288bb019c2ed426b82161ae45fe8ae30d722ff40868043027e0c643c1845d1cd21dfc08582c915ca2f544a78d1b04d603741708ea90ab633e49f283ad1dca0d240e886ab0e1a35d48904ee590ea3b942a84ea980463bdc7be81d122421c34354844d011e0ec480c834897ab0b2406d826b95ca2b843c185e7243e517c471896d04d62b7c491855b17a9253e35c82c917fa042c09f83190f0639a43bf90cb24d6253a741ce1714d939a609f83190f06117408586b917fa2b8c7418e6915893a0e021810d0d722ff49ce4e69a3d6259c6378c15199e462c8f58adf155e156c8124d758bce2b8209fc6b917fa35bc57686b917fa010c09f810d15ba4e744b6892311ca2b9456d84111fd2196437280bf1aea19e272cccd703e9394680588ee99af084c501cf19061925ae4bd8a16827f1ae40858bfd15c61ae45fe905f0ab62b7c35c82c917fa0434085804320be35bc2ad813f129e3bdc51689ed134e2bb45308ae514fa2b6c570804712d63e3c281863713de215445e8bcf1ace024c07380ed0622263c67f49ef91fa25b44bd85790af63ceca5b496b923224545e78c150f4e0e2c63c80e701262b824a7cae315c22b7c77b826b8a062bb45308aaf04d636b209fd05f0d7235bc021810b021a2ff409f894f0e1a1c7438f89ef004600744b5855b12ca14943bf8e5923d62b943d2897918de238c57649ef8ab625ac98f8f7d042652843bf8aed05ce47ac8d7494f92d6156c4f786ab0d52253c886844d05ce023c175877f140614942c649ef8ab6008c35486ab07f2111c4f7861512d6501c292877f1d5216324f7c96b0ab6023410b8e590a4a501a09fd05f0ab61ae409f8245848a48848b9413f821a417c35c8d6f02162ff438684651cd1010e085810d0d722ff42c7813f19ce0c646b789ef0ab625ac66b8e511cb21194021870d1cd3156c73440438d561aa410983fd008539a69e5897912722bb45d18ae49cb34b649878c789ca3) (ReplayFast.packedGroup 6 0x449e9e481b6a1c70e7492b83a308ea48ac3c08edf239d433e27e91330a32465c06580c52279432e38d83930f49430e2ca90c31cfd431e55c89f3159d3f063df93de8cc319847e0509b8772490282dc4490a9e181c806505980d608ec8ac8348a01b154c804854ea007476491c4fa78c1215440c8864c9f3f1a1c34281f1084601b27cbc0dd0b9614b278dc27103e93a2e9ed92a29d0f179c5824e659656179c5904e4ba08226fa6c3d1330b36361a045c3a1003102263d88c5c810f021c04580890031391e1b783a107bd386e06681e1056e249460e80329c271c7c38e80189b7b158c3274cfd9d16155a668cf49218e2d3263fc7b7186e0f725c1ca6715062bc4580828516292df67028b4692c32b2c15f8ab4929b0374036410195d22abc0808cd115b62abc4a68aed0efa2b1415f91eb020225845738b7d259d284e4258b5492c31d8c557894d15da1df456282bf23d628b44f6895d12aa33ec60a8b592966445c7098c9918aa1c5c2178a6104ba29f24a6c94d1a5a25824a6cadb0f0615a463f8adf0b1e3e1c2ca8ae30f0215642958401129a284c57286590dca2e0c3b04a1398fe2b7c80280bf0ab22abc35a8cf914264024304855300322e7c9f293a124d6036c05c8a9706920adc1a58e26942731fc56f8559200a02fc2a880e714c248bc53e496191c61e2c3c38ae515b61b8c4a686b50d0a100437586ed020231fc56f8aaf145a27b44d3876312ae25544af8c21182a2d6448d851915ba1f3c20d8ae30ab222a42f085f70bf2154407389610f4a0e5c5a68b6b02920d6403689eb152d258638687a122761aaa454c955182a255c465918c8837179c75281bb8516416a080cc7f15be2abc4f689a703762b143be877f15da2b8427e8add15b604042ac876315c6255c4aa895f0bce16546378c15123639fc3c5828b1d4a1bb482d410198fe2b7c3aa81bb158a1df4576877f15c214242858adb129a284c08085510bc2154c21784fd0eb22abc51689ed134e1d84498895712ba25544b0870d0e2a1c5c6548c6f19f630545ac86ab222e07ec26387fd112e22a44678f6f19fa2b9420d87870dc61b2c7c681d51009106e2ca859f09ce106a67ed1911b06238c0ed825702ba0d6a509ca2d13da1ad43b08a7d15ca255c3728ca918de1e1c33a8d730b42263a080c1bb158a1dfc5708c7f15b6253456f8aaf145a27b44d38cf92012153c07387590ec2255460a8b59222e143417f81fb0d561c349278931020217dc93587fd037a3dba0ddc75918fe2b7c5578a2d13da269c509876112ba255467d8c1516b239944f98c9903763e0488b8ea70bc2039c05880fb0ffa155c2178adb14fa07f402387d107d6117a63fcaaf18fe2b843bf8ac519fa2f7429ccc1516b227cc29c8f8099fb2abc63f8cd195c21dfc56282bf23d630e479188cd15ce196457286b50ec6255460a8b591cca1c346684c7f8a0630e44658aaf145a27b44d385f318fe0c9c67e897b22a2397c5b093d705161c3438a87fd1b9e23347e1945f0cce514c3e8842f01ea36f26e7c2c105861f44238815098ff17cca0a4c5398a63e0206fc44f19da008406f4c319f3e382a614c0f316fe373c0494a23839a085a4e9c1fb239126f61378f8c934313f4815498da2a23004049498990ce024a4a6cae71312253457049898efe47ac9a9494d955e1c3c3b08c2512ba25545718b8b182a1fb43d282f30ec2255c387865f11f22b7c4a48e8709fa156456e494b914a259a4a3c5950eaa31bc46587870d9a15e2145c7a305161e9a4a2c6b91a6123e628190a085c340fc44d42df8f5e0b7c3bd8ab711f22acc2af85c921361dd417089cc91f32ac416f8abb157a1c3c32b8913156a157447c491389fa441a16fc7af157e1aec37a89eb0d0e1dcc6e082df0f3d23e63d7877111f22aec488c6bb157d23e6558850f00262adc27e8a7911f21ebc3ba88ff863a2aba47cca93050a2972450c5f3114120265b08ab48e4b1574a0541478f5e1cc49a64045863a30c201bc4ab0a5500762088a6280370c641744019804a20240a38f1b0ec6255c654900d0e4a26048c780371446006c00e8019008a49a435a939891bf1bb41ab878891b316b4451c6eb0f0d1c9601288090ec6255460a8725006e288c47f87a48e4b051c78d89130716237c00c9003003600744a58327004a20243b1895718de32a401b8a23201a011446c88a30e4a432c35a88f91222360c47191910cb235cc0ae81df2201237e012900d003a006c00c88df128a0e2c0af83912006252c4a34945803a006400d802510121d8c4aa8c15006e288c022894d0f490d7616c82d502b2096c1ae4147928a403401288090032007400d89d3028e400c3b18955182a1e940af89a0929b1c344c449458e1a244e00c801d003600dc5118045131123fe386898c8a6f510c28c425d808e449201bc9d30036007400c8037128a26840128809201a006400e801b006e25140a390030eca25545ac8c1512ba2e2c4ab8fa70bba01244a3865f14863cbc5e0870f0f5614dc7254037a01a0094404801d003600643af895516b226f44a6803711be09748b98049840a025201bc02510121d7c4aa8c151c3e0094404875f12aa305473b8c7f0036007400c89bd129a0094404900d0ebe25545ac8c1512ba2e2c4ab8c2111b2228c01b87a1031640d447f8c29040a386c3f080490982))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43b8896b0ab6157c77b87730efa051c5b3831b1fda31145688b15157629b477e8b209fdb2a7c54e8a93152a296c77ec5031ed9311632c81470f5a1dc44b5855b0ef6157c77b877316ce0c6c3be8e251dfa29e47f689e5156a2ac45568ab703c2011c28191f126a620f46bd885311de311448f8437045626541c9924b8e462f0a77ece251dfa407c5658acf159a297c8f888ef1c2d3bf67128ef707223bf45338af11506011c0f091f11102311422a51f19952328c33b867505b2100437180bf0a6238fc2e882af1db131164298979044e31143d54efd872238940148ef71dfa29a4281944d271610bc75490509dfb0e446b093df01e6140c440888711062c7c5798a8513fa28f46548ca3193a25ec02381e10e46353c08e87ab034e3d0a742c50328952d9e3d6877112d6157c3be933a92d71eb43b887730efa1dec0a38b670aba3a1418c831d15ba3b9c5248aaf158a13f495691eb23c20afc8f8859112d529265908af3150a29a45668b03156e29245914e858f5a1dc45b3855d0ee61df43bd81471d0a1d647c48efd16422c7c5798a8514d232945814efd8eb200a43aa84fd146a27d45828b0715022b245778a65279a179c56e80470636494c6558efd0f5625ec491885510ee1c8c33b82271a9e103c0fe8f6f0fe13bf63ac870d0e1e2c2435586a903f610bc17d924b11093a169f0831b1c4a494c9f38efd19562c145838ac90bce19648c091e10e1a1c3c0fd8e849dfb4f9c77e8a5b14da2964535801d03c219642c889589dfb4f2c1c8935916562a8ca4b8e651e1634e44708c15114a3bf43d55359a7ea4fb455092a526b22a629faca8714fe19649acc59126b14fb670d81e111ba2bd29f3cb2115e62a1454f8a691c362c0a9f0cae50cb22b749f08b1f15e62a1454f8a6924d232929f0d3e1150e2bd4535828515414f8653e8adb0b2210444ac93d383c22a5a9a6c59125713e2654f84fd15352d9e9a6877b1a121df40a38f8914b629945368a5914c649a432c8b669f13051c3bd8d09269a2e0c3d687730efa4f2c9e9831b1c4a3e249f393e115754f9e9ef80f31102221c46688670cb2024c5904b8397062a729f0ca9314f20a1455953df87222dfa7c4caf715e22bcc7c486590be635829e9cadb028e2b9453e934d0ef634249ce53cb952a2b249ddcad127ce29ea9a6c77b1a121eb43b9877d028e4d32828ca5f14ce298c53782bf20a14d3618c831d23d64d329dcc08f011a1c9a9d4ca7b057229da9ceca61152e0a1456e539990e6341a968ca7f25a22a0a05ec0bd010d4e2e41f886523c225ec43381fb1a8e3fec9025353957a2ae455a8ab1087617a46bd534da8b22b12952c65915453b4e58f8af51da62c12934c2b915920a1452f40ff81fe0102929ca93157629e455c8fed15623294559496ba55a47ac432875b186622241d5896b0bce52d4811d269164525ae956883f12d53fee1c892a49f3b2c5c2f98b22901b203459041478d761eb43b88f9d028e1aec37a868704d21a143d692530ee607cc14a80230792408c3cf4f9d828e1aec37a868704d21a143d6855f1b821e7c9298773079207cc7ce8023252d051e37a86bb0f5a1d4c3a58147011a1c7c150829f0ef61a143438d1d080207543be92530ee251c4620855f0c7a342494b879f00420d2c61b8109062a389454b82d510e621ec41e8c3325ba3fec28e41478dea1eb435d8ec70e961d4c92987710e4e51c42af863d028d0a4614f82910e950a56a3882950d0d4c7e93f90b49c870234721530f861e322c0c8912687a31d341e88748a5cf1b9454451c588421a2a1bbc37723894b963cf83b7275d49f6156927ca4af1e648e28dc0838f198c46681c70d35007600e8a64a02f27dc80b8bcc9e6f0c5c77581f103de3e7c03680870d021b0c5f3926b1eee11d492b8c51241e3cda6c2c5c91b093aa675486a8a5bf080411052d9868248e42bf5291914e24fa946c37524eb1edc3cf4e53885e394a937c7770ee615743e3526996f62a125bac02316e906e617281b89ca71c347b94d6f86ea329c39d90ff05d1051e6b787ad0d761bd4343877d0f3e394c0a394a29adf1eb435d87730dea1a141978d6f23d251c468883c91a2a1e7a14ac29524bf09a415840b7a27e008405b92e527a1494e37a8a370f5a1aec4f58941249f51c414a82b092831ecc6e08f9d0f3e13c476f46f392821bca926c1bf03d1035e06b80868e031c04a324d6f8d721bd434387ad065e2ff48e18c410e3e288c78841478d721bd434386850f5a31040858d6f063e3c44109940d03e60fe4137826928a61e7c0a38752a48f07ec7885241823a046c0d39252a47f1cec1f1523b87f23b92159c3dd07c60a4c1595239914e224a665c44d2452332a913c4d7033e006290ad45710c9482e2af8bc681ab047408f80a701a93c4618186af1efa4d4478851e98ac22f428f3c19303220c528f0c2bf1ec23bc28eec44b27b6484a8e7c08f01220eba042c919122e23946379065010a44da167c92311ca20fc5db82cf0a3d46be57d8e37166d463e7858aa6a317179c704518982ce01b28b9c55f200614b483180d981b2021a89ec2b7124944ee84e8fdca1c72f3c4728d09289251f4a014c95992a471a3b7c31922d602340ce923a8ed31dbc2ad80830d6e004c3b492951bc649bc8b5808703e21a042a583ff224e438c4fb90f107c1) (ReplayFast.packedGroup 6 0x1c46a098a9c875f25ac35c8147295e0ddc22a40e1808e1f7a020c37712d61ae40a3804101c21df471292ad1fda2194440892d186645b44e683af258224721d7c50f16ce0e445bd8a7f14ee07e67fb8a5881c325ac1d7850f0ef6051c3d6831d06ea35bc3cf82e905ce32bc732845103ea007c89f4041875e143c3bd814706363a1c228804101c20dd499282e727924e8a070c0411d0e25ac35c8147255a1df41d787ad0636143c1bb877b0e2207ec18691e707160ee44a18c1d0f3e525c69086e310ca32fc7698c33171901063bd850f075e3a1c228896b028e03841ba81f9186e1df43d6831b24fa090435c92ad17f20ddc2b092950e2207ec186831103a649941c585490a96010400c8c1d0fd2525c3868d21119a25e43d24711939a143c9568711292e34844668ec9925a1fb2690c50f27524d9c2c88d208e234ab42878f890d2e24b46108fed075614645c68710939b2cd44e68af881c31eb44b583af06363b247438bf90a1e1ae43cf8fb302e2158494a80e09f670ebc18d87ad07ba0e2c4b58ec90f3e163c743877d06ee1dec35c8147264a3076956850f183a3e26956804b26ca4974960841105724ae2764c797247d3a1e1d7831b12d61eb47438ca70f2e1cec7644e878f5a0ebc5fc831b1cca15743bd896b0d721e7c61b84f11f1249f483a89e7074a4b9430b49e7861e0c3474389e69f130f3c1dc81b126260c3c1868109053e3a1e00f82189ccb190492b4e398b9a30da60ecc1d1cca38e443292b918662e345a94e39a7524d9c2f38d2195e649a454f4c1da3021eac9b3897b12f2239428c8d21171b143c208801d15e63c2c54c4a49855a4d0a388caa305722b421d7cadb0ef62b842878711149210443be837712d61ae40a387ad171a307418c8cb11bc64a542ae81d5246607345e689f7020a0ebc956832d12b219dc3cb8591124e46b45358a87066e366e26f8fd0983b1eb452484110efa25ac35c8a7d155e2b9c5628e0d14c12e363888a490efa25ac35c8b8d0a1e0ddc4b586b9028e0c646f192ad065a0dec8d291d7202d2e365578ae715be2b1415f86570be64d1a524c14715c91c460a38ae506ee25ac35c8711139b2a94545828514dd1c461bb84110cae1c4453b8a59019a1474470883d100f1df49d4471186ee143c9ce43838be62b7a1bbc71109fa0e0c4b5877b06ee1ae40a387ad0efa2922388c77b06ee051c39c8add0e2207549e6831d06ea0b9a388c37712d61ae43bd8b8d0706331c55989cd0e521d543888047044e21445dc8e38870725ac35c877b06ee2e344e681470e7234241c188071f120c646f19295246607540e689f707162b743aa8bb725fe247a403c77b06ee1c444e681470e721ca43ac875503c2201c5db8c1d1249201e1bb8add07071dec1bb87ad1a121c444b58729139a1ae45c681470e721d645fc831b0aba4a540dc8f89005207846cd8a3516062c1428483830ef60ddc58189f5146a25ac39481470e72078435c8b8d139a1d643aa8ca91946379433b82d505b2103c12d80c90efa2b243ac87550fe23dbc0ff88068707011c40e88531176089c8ef81fb070649026cdc75909fa329458f4b9b9d0e2c0a5c6cb2309fa2c224e6caf309fa2bba39ccb2109fa2c1a394ca8509fa2a02388ca6509fa29a2228c06b00ce175c9a041b9a64a35bc0dc8d9a86ef051c3d68b8d0e222fe41bb932506ea27321bbc77b0e222e3401387ad17f2156c77b831b0efa25ac35c81470e522c545788a83162e299c54e80470e1e07841bb83a5061a07ec5cd92f086ef1c445c6831b004e1eb44b586b908a21ce461b8377268214c43cf806d0e7643fa1bbce3f12860dda39cc6fb0ba21e7c2988fb3003e4d6a394c5030a0a141c5908af3150a26dc54f8a6913fa28f45668b2303c2422a228cb8d0e22009c3d6831b1c8600643bd8bf90ab6183c77b877d0eb21d544b586b9028e1004291902f0e521e7c1a58379186e06dc242841d0946114426e870d0e660f841c587ab12f625e449188bd1bbe482444688c1281e4b4c33b92f904b20cec19c81c10e72140c579888b16451ce658889f90a123d1a394c7390df61ca485a84dc8e231eb45c6896b0d724f7c2ad8cb1294e15d4081810526920fce2e48a2f0e22472c1f95349971a4f7c2ad87ad028e25ac35c8cb1294e1df49c6854f0bc21d643aa805927ae2a54568901f26914e3606f90b501221364265806b0df64e329f0ce2b162d4f7e3bd8adf0a062b82929c0f117dd2e364b586b9028e1df45c6877b24a62b7c2ad938b085e2b9c8f58814a717153c2a994a9033e478c2974b8d8ef625ac35c81470f5a2e349299353153a4d6618e8caf06ea0ba44e6c52513994d4e4b586b9028e156c6b294aea4a71d643aa850315e62a145348ab728262c8a5c6c77b12d61ae40a382c9295e2e348f8cab50a062ada5c6c7590ef625ac35c8b8d23e22bc45418b1714ce07840238205173638ea8f8c50315e62a145348cb3164511564b586b9056e051c3be92ad1fda2204496916d056e41441c893df08a93fb695688cc9dfb29fc5418d33151531160a3930915762e360a3896b0d722cd45448205171a0bec1c8877d15a12e360a3896b0d722cd45c68a8896cf2a4c53c8ab314ba0a14558496b8ef61eb43b8896b0ab6157c77b87730efa2d9c18c831d15c22b7c5578ac50a063db45304b678ef6)) (q (ReplayFast.packedGroup 6 0x2ae61080ab22653bfe3aa87591dfd49a60208ad4a0ab06140c59054a4c706c4328523f81fe48f609980bca46713d426586070a9d0aae2e391d90c5e18c4155445388a6146287fd4bb0a352d8e0158b6288a311445524769a1ae1da2166c53521fd050e0159474827b1d740af40db8cbe0b32043c0db010d04e609c8086826704cc0434103827a021a071c103010d02e605c8086814b029404340218042050a00fc01f01c5482600f8142820f007c0834109803e0422900ca91245a2bfa8f3ca6514d244dc53a51d7950a166c54051af94ea2a449178afea3173e1c570437789fa166420688ec82d3172c802816906ed437686e8b0e828f051c584516d8b36358a87fd205281214fc69980f314c5425e0f781d2a11719343b68650a0fb454456f4fab8b362c2a7b5d28f16113cde84583e2827704ec0434c7f89f63eac3b14c4789f60b4a2e1cb430eae425c553837505ce07542e18c470f6e4a348b686e3157e31fc6d18b36988f425c5538c6d017e2cbc6238b0b1ed6255c61090ff27b1311e5a1876320fa255460a895711962cbc5a19097154e0dd42e18c6d01ba036c17381d50eb21d5c2f38c55184a311c2c086c91b462cdc3e9877d1e6e4fc2623c3332915170e84b8aa706ea0b9c0ea8b430eb21d5c2c7918b165e311c71f85c303e22c9459b87631b46179c454518b98da02fc3db918a988f2c2c84b8aa718da163c05f8b43188e4f6263fc3750dfe1f4c0d98c7f07c60e8c915518b86ea0b9c2c785c91b822c2c13481f103d60f8c320863119261544a1b8b18a2db0afca45513f8eaa1e1c2888672a1ff164483e50978572522a845c3dd052648aa087c955021e3054145409f99a6027c9b5507598762a9a82ec65f285d414621d85031143197c450502f8b2a462a80bc2b70cae22da260c20510a6220449689790446445c96a84c117853fde27e8b0a9fdb04a45b64b638af615e40a683e916c53ece1be82e89f27140c32c8f609f131dec32c934d16493d8615b81e120353bf63bf8ad49da71df49b54e8b964a3a1e3bf936a99c7008c2248ee493af275c6714d27973e0c0c9ed8d269c5f49541d286af1d16349e185923c9a430dcc1ec4ce3a4d615347314cc783422e7a622c5910822349a33ec0130eee35d433e877f261524be3bf800a8cfb004c3bb867d0a5647d43bd8775188a1aec3e3837103e230ec5d3892e988b004c6ba87b90d7d30763878b2c96a31b949568d8b1a3625ec4bc8a311532248c9048c6f184e338c8c844f79cee290c2f0842f242504668fa80dd0a4e01b45a884f702312e3670986ac96d34484572494387c60f6c0c98942939b1124354437f82de09bc172837e93572a1c1428b2a92d72b249dd8a5e923b0e4484b48c19a7a146400e8a6c8fd329d458787e915fd219604781b10c1212923f4caab15220a1459d47df95ba34f453047ad95ba298454b926d15c110b65348b2316062bcc54f8ab7085a2a121f9c2b707e510fe2c891ae87e7233441e892d11c21f847db8a591e162a121bbd2630c9d06e65928a7111ba2a9a0a3ca6f16462cb47c98aa481c30104574405588de4802020c7ad028e25ac35c877b06ee038402a8bf903721df4020855b0abe4ab477b83f3166a282457c8a8b14de2c5c5698aa503c2011c15c88151e5e4edca26886710a6247c21b89950456089c391827b17850fce3bd80e10f5a01545fc80410ab6157c77b896b0d721df40a392ad03720ddc1f989f113562bdc53f8a3115e2298c54c8ac700964edc71782b92302247c439843f1e62353c6f286e71ec50fce35c92ad08a21f7c1f98b15258238c23efc8651595114654e93651c610fce35c82b9102a20f419b8867123e503c6998efd1182299c0f083f2808301043be8ac90372051c583896b279a2a6c35c8b0915022bbc51a89af06ee29941f9c0470572195c797883d10a624b448f887304564b5433b8f311a9e0aa42078b688373038402a831b0f5a2fe43bd896b028e1fa41ba8d6f0f3e30ec7328451234a475c0dc405581c201043d687df00aa32c42ad8adc80ab1df43d680e10fbe01044b586b9028e2b742ad94a7080215d40818105271a484c1f98ae50bc24ab402a805914f501569e9805924ba015433b4865a4ba38c23efc77b15c225ac35c87df15cd205615c88648fbf051c4b586b906ee2b6c56f843b255a228222ac1fb1c550ebe2f98ae085bf17cc54240e1808225ac35c80e105be2c243f48ae685bf03843be83770ef625ac35c8147075e4ab43f491eb08aa2ac416f94b50e1e38c440a8adf085e156c9c5445581c20ebc3f48adb0efa25ac35c814706ee1dec22a87de8fd31eb40a393588fbf4ab43ef8205255a41443f4843b15960e448f047e9a55a35fc49689331fda219c6ab89608fbf2a145418a7b087617cca024455828e0ebc3be855b26a64e2c8f5842f10290ebe3be804106ee051c5838ab31592331c32b8cab23c103863be804106ee25ac35c814701c22a9455e8b09295e1152070ce25188a01041bb8657075e2bbc5408a65279a331c07043af988a195c71283770ef625ac35c8147295e0ebc5588ab7156a10ec2f98d7a875f25ac35c8147295e311432b8e2506ee0ebc53f8a8314b210ec82e43af92d61ae40a394af188a195c7128377040a0ebc5788a6301e63d8417f43af92d61ae40a394af188a195c71283af14b6) (q (ReplayFast.packedGroup 6 0x1dfc7c08ad0a80f1124225810527ca038aa02d3cb18421bb452289bf140a1e0c86287390b36433c9fac2c1292111b69ec94030ec625544af8c9b182a246c9ff8e3d1f1e4fd4204846ca8071b9459553f5a7b21d8c24c895f12364ffc4aa8c150f4616ac38a846d8ec6255460a828b0f4e257c48d898b12ba31dc9ef911d0732061c31385431cc2115c37289bf0dda518c5b587d710d611b497353df8dda1b948a4538f8f7e13bc9c78603098611dc9ef53d98a6a4f629f6c7bf24a2130c9efc06d19c23f029ecc6e52541468e2fe91a2a7a71b9458a53cb8dca2c1a9ddc6e515ed4e763dd8f38a71b0e8c1d28018a6b7346c58a53598dca2a8a982c3a3074a00641ce87bb1e724d8c9ac935b1876443c9768de3076e13b42928527260a12ba9adc1f5234a2f34084855b00261e029acc7bb027e01ac1b882af25da1f8c0f5912722d6009c64953538dca29b29a6c7bf24320f741ed81b326930abc0365347857e3c7260bc763182e3152991c35f18e60c5c1ce8cd3061a065c1a4829703a2098c5d34197a646065c90453238176065c01052698ab2112c2a7512d99d61c6489650e1a23a06b27f4c75f18e2447a74fc2b7222d302638c8c0898f70adc1ac8e9f1a812fae371879e8ff719bc870477995aa0b3e5628beb059e1ae43fd8ac917fa1eec54a877917a229ec18d8ad114be2ab470d8ac697e71eec8f44beb958a2fcc2ae8acb0f720b3c08586b90ff62fac5644bf394be2fcc5634bd597aa38825f9cac524d225b43fd8ac9059e1ae45fe8a95019a010456c93230dc631ec47388eb170221f45f98ad1006629ea5f9c2cf0d722ff454a87fb159210645f9868698f71fec5648c7b0a423fa4200868515a149a63fd8ac9059e1ae45fe8a95019a31ec47288770a423fa42008ad108321a245f9cbf315591fee3fd8ac4997b157c5e447fba4d21fec56a4c598abe31623fdc2cf26921adc56c8a5f268e2a543dd8419197a316c5568e25158e3c4453d855f15964e5c02381fb159e44a43c880c9110e246c3fd85e91f1d4d269a38a9515b231ec5688a7b0dca45fc4c05347859e2b54020826b15b14c2e18c830d179a06748e652ff8632084c1868bcd24a706740844fad9cae0c5263dc2cf18f62b247d6855f17922b527d6cc7b15920b3c5678ad50082010c56c85ab0b52494c7d6855b0ff53eb656a82cf0d723eb43b847fb80822b6416786b914be2b1c53d8047152a2ab49cb8acf159617a471282cf134628a44f492ff1e2207ec3fd8985225210bc21988df0186507475452ff94f62a544d18a2913d22b4497c86e50cb24c9c7b080611a9207f46ae525395aa0b3c35c93e91589491e0e681f298f7143c63d861924d24ec263dc2cf159e31ec0858ad4a2631474051811a98f70b3c63d86b915a931ee5678c7b159631ac5624c7b958a1ef45f5c32f152a297c06684fb0a6a143c5568e2501e62b1c1678a7b279620ae02392472251169e94085a6859f2b1456982cf15aa10645f58013159a2b240208ad90b3613f452f8a370cbe20aa5f9c1d522792fae1678beb17e52f1e35d8bc697e72b545f98c7b15293eb63dd8ac498f74c2c1674bf3859e1aec5698a7b155a2b143dd8c5b1596297c6598ac697d72b5420c8ac4921715d429745a78876140c45d88ef0a822fcc0789124859f242c5678a7b15a62b441678beb155a169c5658ad500822b6432b8ac7087635fc49689331952219c3e58acd246e1004503490b958e169c56585e917d62ab45698ad10cae268c514843b0f3a242c5e78ddf0a8632d4a19490b95a62b540208ad915a2169c56586571a361c6c2f4879d08762fac55689a3145227a448c897b1c7a3e3c7528b4d14f62dac6bf890b213d2fae2d38acb15a22b540208ad915a60b3c32b89a3145227a45628027159e29ec52f8ac70bd2011c21d8d1b0f3a411c38d891f103622e484f8d67135225ec7ac8ccf207e1fe24d4cbcf1bbe14f42a18bf50162494a2d3c2cf0ab62b4456a804115b22b4c32b925d0dca169c88884010ce6364448f8c1512d710bc2a785e11ced169e37286570b1e1e1c890896d0bc2377c5f59212859f2b140098acd059e2b3c56485910b4e2ab456984fd15a2195c18d8ac7082225640ea8de325f10b3e0098acd15a60b3c56484fd15a22b1c7d68acb21ae25ac54a42cf8b4e2ab40098ad3159a2b245688657158e3eb4565855d15aa104427e80410f722b64658859b051e2a54167896c8b4f2b4c0098acd15a22b2452f85a7135231ec56249a985e22b4c27e8657145227a454a8e251056033441f883d0eb6166c2ce897b11c221cc56c913d008226a49f880eb0ada44c263dd0d715963eb4563482b90562a524f7c8e10a35169e1788acf0b22179c5628ad309fa195c4d18a2913d2169c7528c2b05164fc43fe804118f62b6448c896d1c7a4bfc4f7882b9c4a34e22d3c5e70b2213f44bd897912fe31ec4659141123620ac66d85a7232604b27d6c5f31b92166c9348ad897f71aec5fd44f589ea023c2668fac9763076c77f8bb0a687249c6198db4a6171aec5fe8ac4a5ff166c27e82c9134628a43c587870dde47ec0ac814f0a3623844528cdb0be6179c56590d7159d2e563af8b9513fd4b962d79295819634ba947c76312ae31bc2d6919d092e1e1a936d1130f922db289ac5e10a9a44d2935c5ef223a18928c9c5ef2325) (ReplayFast.packedGroup 6 0x2fa61ac8d4102ae056c2ff490da43e27ec35c93e884fb01dc03886eb0eca25744aa8c77182a403c01682591a92131c3d2827d050e23a647482288bff34149a941a7982a10dc25c88e908c103f60d385ff01fa041418a92e70d4a0c3c2178b6927765174082831503f627ec3718783284a1d944ae8c7719f64d4c023822922ba118207ec0fd0bfe069c225842f277627ec3c18e5700320c5413b80e7280e1ae49a9942525ce011c3b2922f12ba25544af8cfb182a3274230811d207e124c25c890c81fb17fc0d3844b085e4eec4fd878301fa395c00c831504ee039ca0386b926a6509497380470eca48bc4ae895512be33ec60a8c9d08c232643d3811d0926452c486c15327bd03f62ff8105061e51740d384490bfe04149738e63014a4eec3c194250eca255460a87a70bc224343bf8103218a02f42f380bf01fa500a486c783284a069c2ff8105062a4b9c9dd876512aa30543d385e103f6487c628935326b248b40f0901f20f201622ffc1a724aa487a07ec1050aa205dc29a82f10f0618642a3855926a650949e58763245e255c4aa80fd1842305440b913319321e9c48685fe899b181c3048018834f487c5b48d9f277627ec3c184cd01ce04140719353139a1acc78986b925ce07ec184830b0032509402384b10eca25744aa895f18ee305464e82290236047415281a502a60f841ec87bf0696500c6a081a7093218745e0c28b27bd13365b489fb0dc61e0c2ab85531782500c5f4838b271a133430590c5182e509435c87bb0e912fa637189fb16d2155c2a98bc1280617843c18f1328ae4314624801902ee4eec3c1830f25ce4d4c18d94250eca25744aa895f193624c467d8c15123638f47a2828b17d1312637189fb16d2155c2a98bc128061e0c7899457218a16542f093bb09620c3c973831b284a4d4c3b2804712aa257c64d8c15193a246c71e828b25062fa67dc93de978318243038633275600625b4c9fb1c262da49e981051782500c30485570f0627ec6df94251c262da49e981050e1a1a9c5f4831497831e0c4fd8dbf284a384c5b493d3020a1c343b28c25218a25546248c150d4e2f043d24dbf93f6384c5b493d3020a48549ac854728064874a2f4b699b7e27ec922921526b21ae43c1870d28064f6490e877927d22da42ca889c9b7f491490f89fb197a1b946df52458f0627ec29a8e130e1a4eeca1286e52489517e3bc83a9061e517618d921ea8b3040c1a44be987162fa2922c6ed148a281417893d302ee1a3c3b1895d12aa31dc60a87a50f4620342fd877f15a20e4c9a992e700fe2f0c0239244a8af18343058018a89b1d2c7638726a897316c9e954498dca2cd2a1dc61900b1485618c813ea27742ec6f3cde719dd351e3c189fb1cda4f4c07986b917fa4d64047913b0046351c22681fb0d521e44386888312f6362a89dc08d0f0639b407989fb0d72085c3bf86ab218a1c341da4dbf93f61ae49f482cfa6a62e4ca0193cb0f0639b49dd89fb0d722ff49848dbf253e4d6437689bf140a033469e88e111d6308460a887d122e0b5c1a882cf0efe106c8624dbf93f6502439c4b9393f62e4c35c913a97271e0c95693531b7e4f2c00990c50e7248549ac80cd17264c2441e88e122652e4e6df8b92a42b36fc00987390f0643149e59353166a4ab43768a45137e281486b93d3277610ec90a8b931cd948562cd80f31aae485447782c11842433a6dfd353166a4ab43c180271cda4b9c1028dbf21ae4f4c07993bb282610ec3ac8ff89b7f1e0c97380271cda4d4c59a9359261236fc9e98cb3277536fe102855f294e15d471d80e71b7d50de2e38dfc97274f2c3c18013218a166c39c9353166a4ab44fd831b27764b044898b1521ae4d6497380cd14ae011c28d82cf11d6334c4128b92a867011c87f40ab8b3602aaa05c6c90af150260098ee7249b1dfc757c0590ef122b615791d8850750243c186e313f644eca1293bb09e2137c3df86eb148a26fc3a592e7054a0abc036876502922574a318cfb115a0a0c75788e9808e4d4a141ca45137e0524a31884527761d944ae8c7726a64b9c3768283008e3b8c568822911d249328abc7bf1c26455ca054283a7a61e0c141832709f61bac3768a45137e1d8c9728957220231bc89b889d8efe4312141c4fb0dd61bb452289bf140a03343b192e51a5e255c4aa805b1a921e142cd8c21127230544c58c471192432444e91a327be12243ab84c70dc20a0c3d2513ba81231649a993bb279627ec0859359019a4f4c3c192e7008e23a4167877f218a20342cd913b1ac6039c736941d8636334a474d3d309f61bac3768a45137e28141a882b91a5623a443988770b5e2dac1698f4910c150264fd87bf0f061b8ca0a941d0896502c83c854b28121dc4a12540993f61b8c3df941d0896502c0d89415277641e42a5865309e2501c327940923b21d8c15789550e96391c60a870d27e541e63c181b12776112429a86190aa2151c2ac942526a641e492a81a31cc650be0819421a7d61e0283cc7831cda4f2c0bb86ed148a26fc502876312ae255464d8c21280a30545ac877f15a24fcc15f839110c227cc2628ea706aa41e2a0ec7830dc627eca0a91b5284a155c2a793bb0ab250240828d9d1c26273407154158f7e181c304940aa8134d4c3c194091cd9502e7098019055a1d2aa04c0e70ec6255c4aa940516b2)))) (q (q (ReplayFast.packedGroup 6 0x33a437586e3008e1b0407e82a5055e0ab47718229037e081410181a70e921c3449887a511161a540c593df009a52644018053058e51ea0d3c25909be13c42778fd100da0064338814902ee452207ed3530ec225745c58057255a1e0c0318955182a44b44af8c9d13f61efc37586e30ea61d2ca2684f10e1a09dc15089310f4a1f840c58e6d27be069c9ac8317269903e62d08eaa80c7512402bd3530f06015c7368063284a27ec35c921f17fa4d6415b80fd12f621dc97380f927960b3c0f0892481f327ec3c18063284a32f4a01805701f2384c35c8bfd0f76016462d8d470ef103f607e878300ae39b407c870d00c650945aa827d8efe1de207ec78300ae39b44fd80f91c2605dc3868063284a1ae437590c5243e2ff43dd935926a603f44b6897b0f461e945b085f7072e4f4c9ef8c5b223e4f2a07ec78300c650944fd87bb0d72015c7368bcf01fa32f462d94031c2e4f4a07ec87711ca1e0c031942513f61ae45fe935900ae39b415b93cb059e03342cd84fd124a19c428f40f98f06018ca1289fb01f21eec90f40f98f0627ec03194250d721b8c3a484df01f21de413e878313f6018ca1280fd26a6500c3c1889d13f61e0c03194250d72015c7368d5b123223945e78f0b1c2e512c9e5427d8f06018ca1280f90ef227ec02b8e6d197a042c9e5877f26b2431415b84fd26a6033489988e111d620f443e89250cda2e4c90f40f98f06015c736839101f2500c9a9878300c650944fd810b26b20d4465e93cb0d72015c7368ed718824f4a07ec26b26b103e64fd878300c6509435c921d26b22ff490f4063a43e018ca01878301f21c3402b8e6d0ec61e0c4aa827d182a43145aa889e80c71e0c02b8e6d00c603f407c8763036227ec3df870d02ee1bac371878312ae25546108c6f182a2d543d187a5102e17841cb82830ca21d4c2c782af0f16476467093cb218a44cc2fb815927bd0a0e0d887bf0e6a13c472340f980c627ec37180f928061efc3a486e5050503e63c18465218a186407c44658f06015c736876304fb179c2ca895512be326c60a891b1c7a102423240fd80c627ec371915701fa4f4c23693ba81fb03f400c89fb00c633e207ec9fb1c261b8c031915728061e0c07e90c5055a1d3426f8df31ab503f637189fb00c6455c07cc77f0f06015c7368817057e0e44a01876512ae25546378c1516b243a413e40638f06015c73692e70eca257463b8955182a018c2408c9b0dd61b9407c817701fa4f7c38a877f27e503f63bf881707220afc48640f981fa17843c180571cda27ec97380f90eca257463b8955182a018c24086e301ca255c63786eb1c2600642588b6909a24f7ca019053113d03f63c180571cda1d944aa8c1500c627cc44f4063893e03e4031801902ee1e0c86292e727761d944aa8c1512ba33ec4ab88cb0dd60a2c49885ff01fa4f7a2ffc5a11a82053c364857c893f03e4031801902ee1e0c86292e727761d944af8c9d12aa30544ae8c7700ae39b437585f709024f7c2d08d4102aa05642ff4481872e23a43d240638f06431403194030bce018ca0187830eca12c44aa8c151936015c7368e3d08cb1bac7528bc080c727ec2588783218a4eec3b28955182a255c46580571cda1bac3df806305161e9c1cc93df0b4235040a7857d0af61194281910327a5018e4fd84ef011e1e0c86280571cda17842f993d30f36440c240849f0c9615649a993cb280a13f4208806289a313bc9c784d127d92da63c180571cda27ec3718e5f0bf23a949e990c52806112c9c748e9a776080413f88e881f31e0c02b8e6d0dd609dc07c838b073e1d844aa8c9b182a2d6464c8817057e445c9ef890d86aa218213ecc990f4e1bac2f793df20a6205a07cc9fb055a0234048878300ae39b4371876112aa30545ac80f927a609f475283991d3e500c3d393590f7e4eac2f085f909e21e6c862921908fa0f7c3bf86490c8a06cc9a2427d8f061d844ab8c6f193609dc375827d28060e6c9ef8e3d20a6179c862889f8efe205e3728ad0873717b438a893084fb03e49e9878313f61d844af8c9d12ae328c1568277011a4eec97380571cda1bac37187bf275613c413e93df029231ec036935906e20f7c0d2863b0c9219149a991e5008e14b408f80cb279509f63c1876112aa30549dd92e700ae326413e87a10bee43143bf86e527e503e63c189fb0ec2255460a82ad04ee4eec97380571cda1bac371846d1cbe4eac27880f927be17ec13ec76112aa30544ae8cfb126203f67a2935281f327ec23687bf0ec2257c64e89571946052463d806d26b20dc41ef81a526a603cc848405793f61b8c3c193bb16d203f49e9921f121a50943b2846d00ae25540bb85fd182a262c3d391a3030e140c2a190c5085e4e3c789801880af09f49dd80fd25ce4f4c17886eb0eca25544af8c151316327402b93591b7e03e45f493de81f31d7421b85fb193203e40af839b102e227a6dfc76512be32744aa8c1512ba33ec3758047034e4f7c21b84b908c1069e1ac80c91a82055c6824057a77603f490f92e70eca257c64e895d19f631dc4aa93d304fa1bac18b81a727be015c9a980471b7e0754771807d007a2f0a3ffc38b0ffe024a13ec7832776487c973890d284a09f43b2895d12aa257c63b8c15193a403c0ea8be926b20c5c9a98dbf808e0b9c175834b017e3504624c157023d) (ReplayFast.packedGroup 6 0x33269c6920f003131ee18d877f0122182c2258557232a48ac63d927109aa16349d38fbd06e6006a63dc31b0efe3bb469086b728524e1a380c55b0aba044c04e804324991a661a5801a87ef0dd479b82e686fb0bac0f883f705d10406080837b9c7e0dec63d410182021f4c06e837d21bd040634c80bf14c21c04295868b03aa0b8c1728a7d293a2bac0808adb17b748bc664922c8e031a6453080dd017e1df456289ed134e28b420084230842149c76f806d15b6021c3bd879f03e21c0417381bd15c21dac575876712ba255453e8cfb182a011c7e8922f08be12e4073842f0aa62b7c219915101da2f6a34cc9ed134e14b429884010846108476f8adb05d21e7c176876d03aa07bc3408aeb14fa02943b2895d12aa298463b8cfb182a011c7e8922d1dc6117c0fd827b085e1abc57393d7259e26940ff869898f738fc0f882ed1c7e07c42e987d30a521a2a61ac5951ce52dc603586ff16e12f06592918f14e1219618f8c628a9b486c2ae854d236a154c30488651836478ca1b48658a9a46d4304855d0aa6316c3ba8bc110be0c2435f88650b961724437852f0802481c89a486f9b9637fc9e848658aba444480291cb0caa49fc919454d8aba316c5e08c3510ca217c24086bf2396112c35284a50032153418a83a710de4c7c888486f8b1e17244374c358aba42da432c55d0eea2f0405f886508020fe48b490b519ba01a493f84a31c160f2c3cf9321151a2cdc4ff892910fa2a9c0f0934f05b121962ae87751782529c91b852b13b6112c22485c91bfe0c7c9fc8865175a00641558780983715748da85530c122fa68f183c7084e14ba5e0c55d21a62ba25c9c5a10fe12dce03691d90c96128c2954b69878e113a5abc50322f11c465498a9914b61c4453b4b51836200622b7c78f0ade1b624fdd3510d11274632b8411186a2052486c7cd1cf523a678888e90122023410894111b4a0fe47da48e99f323c42460c59b219d227653480cd1605217e2ae90cc906725b44bd8ea50fdd17fe2ca850321861b4c815458385c2009c9f493630d72156c956879b0b062a1c5458a7f0bfe2a0a3cdd2ad166a4b0457b935b1655160e17093e90d724d8c2ad87bb0636009c721831b0b0629bc5968af9162e4ad4023879b1fce23bc4bc87a7071627dc63c89e7043207340738ecf229a002c591479b86362a9499b81e113020e74494830d0fca33fa2c1d2ad063603f43cd883322122a7402c89810ef2247c1ce8bb90b0520ce387843b209e346c6fa840f080e29ac4968933008e24e44338fc90db21f2c259847316ae139a3cdc70f15ea2bc46c58c1b16a10b8607e8abb155e2ac452e82e10abe29e40238cbd157a1c3c3cd8ab5093e2a4ca5381e11302100448f89291c222e843f2887d04060504115897704923afc154885f10d51e6e65e8abd0e1e1e6c82789330802219c91b87cb156d0b863dd8a5d133e289455c88330d72317462d8a7915622a4c55a941f008e07844c0891f124e24a460a8c9d12361f94113822b04f6258c6678f8f05c120ce53c8abd1572227455e88331561227e6548980913b25e449684f7259a2ad2419cab90cb227945128ca918de205c3398d730f0e2ad4a0f84070b56241428393288b4f011c2d34817995231bc3398787080252c22d3c92d0b4d1e6e3878df5156117fe3878d1a8beb140c2fa80f10a7d13462d58d4089031824720446580d213c42548e0a850b039491b40fda43e018e0318057255a1e0c07e9425050a11942409359277613442ad855f27a6500c21d921d0ef217fc736831b073a0c3c18680e703f63f7c2a145ff80c64eec3c180fd284a1194268855b27a64d4c240935919664b9a268d3bb09024d643c180fd284a11944fd87bb00c6015c9568ce90dd61b8c5fc92e71cda081415b84d127a6316c9a994a7008e03942ba90c501ce1e44030888103c2328c4668661140a2914750850b20cd13463c180fd284a27ec3dd8bf91cda4b9c9dd848126b2018c659935289034eec24088f3171627ec3c180fd284a1194031849f27a610ec18e8057255a1b8c34d92e703f60814736930513ed12069a9806313f61e0c07e942508ca127c9e9843b050a12047748e6c893f156c6b244818f0603f4a12831d08ca0a144fd87bb00c61b8c6589305061e156c073902127a51196142878301fa509403180570dd64f2c00990c50b36119418e848128064eec9a992e7008e127c40e88531176245c496928323be18dc9ef8203265e089c73681d51bc5127e3c180fd284a11949e5831d00ae004c86284fd0b364ab46e344818f0603f4a1284652796015c00990c50b360a140318b9321ae4f4c6e493ba88cb4d649e5878301fa509402b8013218a13f42cd828500c639dc5b988c0850b1e0c07e942500ae11949e58013218a179c2f984fd28064f4c5c990d727764d64973828526a511963c180fd284a1194a0186e5172511b615b81e1202e1302232c78301fa50944fd87bb00ae1b8c2f385e9218a4f4c62d855b01ca0bce6b294a681fb1b9407e940327761bb4522875f12aa30544ae8b8b12ae24e4637806300ae4ab467486eb18124b043f68a431cee387c6128287086a2744419905326dd0b3e17988cc81fb03f49dd41a78dda39dc70f89d1148503f602b876112ba2e2c956806312aa3054896919b19f631dc4ab92e726a627ec3df86190eba)) (q (ReplayFast.packedGroup 6 0x19643c1932100be1c3454680470ce6249c19b8e8108bd0466060878300be339c08c9321070a06ec2148c7a8377110497f80c125d204643c19321166e196418c81bb16150e1659b865900be0c6458584410e1a008c4e692e903772bec4b280bf1b29046602f831901821e0c220870d1ee645540f8842f023249bc58c81bb07f24fdc3428b7922ce006c1a583850f121dfc4b68b25179e3a720ddc0c100be1e0c18c811924de4ba458c8ce7180a1f1c31f863508821c347b9842f217e50a4585844d077631e49fc869903750eee0608b0b00be0e2c8e7877f164a166c6cc91508377039c05d85410b1a23bc5928c6f226d0466220805f063242fc6738c0501822c2c8df8b2f023206ec9ca83bb18a2038c2b041bb817e4fe4628838b1c5e32b458c41199a8e1582060c7830882017c3868ae918b206ec58c92b30a760c745d78bcf1a6e2afc97f947301823dcc8aa8f9f03e210bc34190fd0a8614c40738087088e4962060c53b088206ec02f8ae918b20c745d78bcf1a6e2afc97f8a8d12461ddc3c1870326422cdc9638d5b010e03041b881190f0134de5388b192566110402f870d1d023ba25d7c05f15d214ec18e877718b22cbc0dd92b30f0625b44bd8baf27e20d7c174877f0a4e2c949fb8e7e975f1e0c02f844115d231640dd92b312f61e9c1c58b2f0a760c7457d89191f1e25b438a8717149a271c50682f118a24bfc1fa920f175e2cdc97e8a4b239a05dc0294bafa8e6110402f831d0e1a3dcca1491551f3e489c0f890fd0b1a36fa29dca7100be2ba462c8b2f149a271c5068aa70a7624644b6897b0fde464c75185950d632b543bf8b248a77017c2208a0d138e29345388ae918b22cbc0dd8b1925662a9c29d8abf0d62248c5e78baf085e150c0738cd326d52ebe220870d1ee62cdc4c08a8c8a771c3429d46b194e229344e38a0d0e1a0c6c55f853b906603cc4418bcf0f221ac42a141bb80be2ba462c8b2f0e2a1c5c5388a4d138e2834634855b06360c745468abf154e20cc15b8afb10ee220c75090e50fde1fe44b88c6f123640943d08f8f1a920d5c7cd412383aa363a02fca71088206ec091805f15d21dec59286b7166e19645d78b2f0bce34dc2ad92c5008a2a9c29d897b28cd34de2208afb00be1adc3bd8b250376048c5748a8d175e011c59b86590e2a1c5c50687b1163234dc18d809f154e07843be87791e5e4edc42988ef123e08ac2fa924a9a6f2c64220805f0d6e1dec59281bb02462ba45d78b2f0bce2afc7b6948a975f009c2a6877d157e2c643bc88018be63db23bad0d5012506ee02f877b164a13f458585030eb21d542208afb0d6e2cdc38b8715141a271c5268a71151a2c64023855b03762a9c0f08deb10a622041138ae9258a2afc87281fd291d06ee02f877b164a13f458585031632156c0228ae882472c2c0dd805f02462a9c3be8779057e1d5c22086b7166e2bec55f8319065a0dd4574428599523084a44867683772c2c22086b7166e017c3bd8659138e29345388b25151a2bec4668baf008e104445d86e90dce3e2495c84630b3a420a091c4410d6e4dcc585409fa61e0fdc1d2912680bf110435b805f166e2d1432c870301ca4c8438b8715141a271c5268a7115f62a34023809f1632048c4c0919113fe35cc55381df08222c2c142855b165e14bc3ba8817017e2afc40e89791d4a047c3fc81a91a91048e04f8b1908821adc02f8b450e060394990892717020cdc4b781230f0e163c88889ac8247017c04f8b1908822a3457d8a71008e1adc59b8703050a18048da8b0b085e40ca04fc05f013e3bf2060c98123222a9c0ea8ece813f29c457d853508822a34023805f149a271c50687150e2e1adc59b8b450cb24c84381832726d606ec1428b2f25662ba418e8b6d232235cc0ec81df235225b44b38c15199e3a8c9f8809f1ec643d4073850701820b1c091880096db247c4938b81182a246c4b78ccf1f1e292a0ddc535149a283432c8b0b25d2104469b89ff197e249c5c082c518660cdc4b791971ace1e247a6814280bf2d1457484410d6e4c8459b86590e2e1c545388afb151a2c940dd8b6d123e2e045ac896f13161e1c2cd8b0b004e153402f8abf16321e846fb405f94e2009c2af854d157e434c58c805f154d2db64c089ff154e1044869855f161506ee52689c7141a2cdc9908b2f0b2a39fc2f381bb1b4a25c449181df123635cc8c9863716d937ce2af90d29b93393c5704dbfa6461e026adc6590cea26040ea90748eeb2cdc3bd83190e06356c3bb877501ca1f1c295858f0b824bb40ea8da5a6422d148bf91909ab7157c142877699c71adc6714d478e1a11042248f7299ff0d445de47698e0231ec3b4896d11ca33fa63dc70119c2156c3b4896d124615743bf809d0f062c2c57d936b15d231ec42e90fd1a3603f459b8d21882227fa68dc6b70d0933fe3bf878308022c2c9b5852115d202fc63d927900351da62ad877f0ef215743c1878b0f0e0d2c3718ae926fe4c8463d801b0ed245a43424ce1964a29c42ad870119c22bec5468b0b0bce011c0dd88e510aa44cc5e080bf0632006c175834b03aa44dc4b38c150f4e0e2c67f89f6837724644b6897b0f161e1c12d81ba99d302fc34c41bba326179c50689c7037533862ae8b2e8e031e0c2ad855d0e0226b263dc31b18f6023c082925898f70c6c04e912718f6) (q (ReplayFast.packedGroup 6 0x24762588bbf005a077463783f117ee3bfc2878c8f13b224745344c8f977e31bc1f8825906a21e2c24c802d03ba20c465182b91d421d844838c8f02be27747b14eff977e31bc1f8825906a21e2c24c802d1062328c3c182b923ce4324750876113ea2c0c7b18c8e97ef388407e466d89de023c3df8619177e07540ee8c6f06a20c9c33683f10f161b8c2c78ec70e920abc26d84d509b203f47e08eff0d1a01b420f8bf71e1e163431580bb0aad3c3e5df8c6f07e209641a8878b093200b44188ca30f060ae48f391d721921d8c09e8ea1241a241a336c1dd19460d4415c8a730cda34ac586466d83ba2efc15c81d5151e078459c8eff0c06181c9ed866c9dff13bc3df8eff1d8e1a34157842323b23f040364eff8df21c148ec8fc09dfb15c44834bbf99462efa755cc6f07e2077444682b9119a057c367920297a331bc1a8878b0b420fc424c8831111a0ae45e88515119924764188c6f06a20fc43c585a1123a518a5ffcc6f07e2143c37683511b061e2c24c86191062328c15c8bff177e254c48394631f86211448e80090072276475581e6923b1264418888d06a20ae448e8bd11199247633386ed12393b5e32b8b148cdb19b45934b4f9422272c5a742f58e921d2c35586a909de4f1c17a82169adb328c5428cdf92ee2c82663c1dd13962844418888d24064bdc11881251fd919b658d866d167d24764468fc30d9e24725e8c5711ede07049c9491d9e8e0cfa336c5031291145612c92490cd9092e9ed8cc683bb14540038d6d004e1ef42af8cdf17a2328c1a882b905ae02fc8598bbf17fe2474418888d18de092c5928b3d03ba075c5068abf0cc2399c3b98f4699bf24746518cdf166d35b6574891d8a2a001c48e8d6d17322b926b6c91d194625dc53e491d800e145465e855f10622234651835105720b240138bbf05ae02fc859824b12ee2e645908fc3140a277c48e8e669733157c5e3491d99460b5c054814d17fe31bc83387738b3e1bac3c7424b99460d4415c82d7177e2ffc418888d18de29e452c89dd15162a14733839101861984901824b03823d1c5b2859f10821e3c37781e68e532b8420c8ab68a2b328c63783510e521dcc28a891d225e2cbc5958419262e2ae248ecc6f0cd21dcc1a88f328a2b1dcc28a8c6f06a224743348f32923b31bc1a883f10dc6004c6518b070d6e1a1c0ea8d068ee71ca428a801305921ef43b9891d160e1adc1978c6b11d124766518ba48ee71ca428a8013194624743de82b906a21dcc35c8fee923b0d4415c831b177e0b5c5d281d5019a3b5c536472995ba328c1a882b91e1d145663787830a2a462c5cc451598de247428a8ca306a20ae4394831b177e07545d28d6d1daf1adc3448ba9004648ea5d2c35105720b5c5df82c912ee2e949e647298a2a3b5c3de8351057245f46b68f3918de0d44585859b0e5135b66b68b069daf328c581835105723b5a28acca306a20ae428a8b031daf34ac534491d8f0652545cc45158a2a0ae476b8add160e2c2458586bb08322acc48e8b0518d634244a44ed798de0d4489b4d6d994634ac5364b859b8a1a1228acc6f06a21e0c28a8f6b0e531b943c7451586a20ae432b88cd170a2c0c3948ca31952078428a82da970b13f4651835105924f346834831945a20c451a8b8514a2025c04c8ca3149a1eec5df8a1d03c2291435d841918b6289451c8a1901e635b485d4b8599460144026807100e6013c0378b85229225dc50e4ebf88761c3c7e44b85970a3aee200876112ba33ec40c4831994620c40668a1890630d4415c82d68cdb19b44184eab86a2116c6a782c9198a41a441a943b0eca01d401d895f193a06b408e4e7b87d6401a739c5a11a8139b61a58d409cd735b43c840818802020272fc5290a460df2710c6b5024d19ae3b1895718de308479481e1184e1e1c77f8e210cd5161e34285870e1139463cf90f701ba1f4a727c65d1c830b1441e4e218eb20aec81d85189c2305540ac811e834f1bac0d343af84de05bc036403195be0ebc0184deb9a8e1e8a6d2c80d14da2aec89c8b1483771ec40dd837507ee0b9c893808d245536569c68eec9b1f0e2c7764d5b97822cba6a3c38315c134de75d8b0099ff29c455f8f6d163132b68e0923c994b22cc6494c7b8d762fa63828f9e975f1de41a88ddc96f33cfc65248db817e006a3bbcc63021a383c18f42f38ab6383c17946998ab6484c2a9819f17d118d680b892c885313c421445f18eb2504a29dc1b11c8d10a62e38e0a877703c40768b4e83771ec418e837503730f6c1f1819311b606da091ce511d6904663e38bd080bf29c40608b450ef62c9408c8abf00be2c6407985f30a0614fc47b88891f02522a02fc0c1168a017c2208725165e1dec0dd8b0b0e1a046455f948b0e4a0afc57480890372048c73541bb81822d1402f948d18b504660608b4500be17c457440c181822c2c5388119154e03340dd8abf056e0eec3bf8b2509fa325489986c720fd0eee53882b7019a1e0c3bc91a726ba33fc1c8887710c106ee08c936b15d20c6c0608b0b14e2046455380cd0efe334c59280e7037633848998b1911c20e164c580928377017c3bb411995d21c34220805f037638840fd8119157e03048df831d165e42fc10b808d278e0a7489383d906960d7c201877912da0afc1c8888305f506ee59b80c11616110457d841114e2) (ReplayFast.packedGroup 6 0x27e43f388c30d1e00f401c803b103227844ee822703aa28644f282ff057e28763bc8ecf13d9286618c8c671bc520664998c9d103227d448ec0390076415c4ec48198fce230c09389f91032316a461c2650fcf284401e803f0ebe1f9c4ae4859817e046c4ec48318efa27a22a2c5950efe27f2132c9ed0f762832093c12713fa140c01e803b007e17cc4188544824f049c50889f1007a00ec01f875f12ba25545c5898b0d361d546094127824e1a3c1328a0d2416004a132c03d007e0994418c8f30fcf2e2c34f4265940217a401d803f0a85049e347803d007600fc0938a111062281432b8bf5125a24cc65488670fce27d442c89fd04ca48dc50085e90a85216601f803d106228145fa893310ce00ec28185f30a8920c60938a1110331aec50647e78a6a4512380d0a913b9049e347875d024e27f42818cb7213114f629e8b1084432c940208b268137499c61f90dc813337ac3bf94b2812f1a241fc8ba880e716b478a4005800a2872038c95712aa31bc60a87891a6a1e92037c6f5186e3612028c5c71f89013e1bd853108463b7c176404d8dfe4a32002c06f00e2013c039804d00a20884527870f000a29443b08955182a1e941c58a1900de01c40278073009a01441108a4f0136025c0028a510ec2257463b8229040a28940fd895f193a02644da811c8c530dd4975422583c201f2002c0051239028e2f38b96800b29345168221013200145108a31044a2064a07840105e6286451a8013019a28f468280a3226508960378071009e01cc0268051145a001451088bb118601e43f28a290c52289418d8419073a0c348a481fb044918a60378071009e01cc02680510442293c04d80971e2d00165168a3700de01c40278073009a01441108a4f2292195c0028a25040a28b43dd8a310fce18a46574005945a1eec3c1806f00e2013c039804d00a20884527832f08324d8c8a48a310cae20c41ce862914724cd43f3843b117207ec4c58bcd1d3a039c51e85430bc20012314c31d0f06435c24f8701148228d40098629147a021627e8084906301bc038804f00e601340288221149e10648a4865714620c744fb8c7903f61f9c24f8ca48fcf28e499a843b190622e23b9cc3b003627dc63c81cd04321dbc9fc829706921dfc0b180208cdb0c648aa422184421dcc5284221809e0144037807100e6013411091490cda075480988531952464448e4221949a1dcc5288041021a295451088310ee6294433681d510b20434510804114aa1adc518809b012e026411081fb1e2229143f3855b123228d450c881f214d21660208a5510b2246c3f38a459c1e28b23b9c66d03aa1dca4b9cc8b10c350e40f9466d90c228844b98a55172619b45224b9383c2260466690128cdb293435a86890cda3aec528497390c228843368a51149a013c039805100e2013403785b7229207843b9466d8cda247648e8a548cdb2184510809701322e4c5168bd1148219b452686b90f76316c50c8a35019a169408f89730f0d19b63368a21172628b45e88a4114722efc51a8a1917c22934027805100de01c4039804d2292025c04c858301e6047444f881c97c328e45108a2d1432025c04c8f1103f629349f48a2501e639aa5e8c83114992efe2d28df90c5120c604b8099197a286451a80cd023e20746108831226628a43bf8a3c972701cc038806f00a2013437193df0d6e1a1a48ec041149921864308a51149a01041358a5490c3218405f809701321d7c4af8c9d023e2862430c86114aa43e4516486185da0d2c4b486e301fa3e3452647e794824ffc31485e90e0228e23b9c7730ec108960f0809b012e08923b9cbe1202519b635c8a4c8a2b17ec2fb8b1083af01e461c41c197c61d92097c5cb175501e609781dd00f22baa097cca318de0d443c58953000e18643b9851480f32efc01681dd106222346518c6f06a20ae403c8b43141a29c43f383f10f1624748648ea108b6096424c87d90fe2241c41688450ec6360c0f389550382305419f8ea3025d01e60038bbf03ba20c41a882b90cda01e44308a731726075c5398c6f03aa078459c8ca31a562c3416b80bf15fa011c22d8ea117a212146f8878f0b1e167c2489005164e2c6c83d85310842521c23e86870e0a243459f8d9d0276342ca08490d8cbe3afa0ebc1dd06a231bc5df81d503c22ce465182b91a560b5c05f8afd008e116c75081d7005a20c44468ac11cce2f444868b270b3e37c43c7490d961a284430c9043163642ec0798887193a219c08e849b02f224325e8cb0d142200b48338fc3164e410c70e8b1a9727077454788618c32328c63783510f161dcc4a98515857220c45df802d18de0d443c583f10932145446682590c32328c16b8513120e24745ff89f48ee72efc63783f104b20d443c58499005a20c44468ca3057204f497b82d712a63aac2898efc80f31864637835105721dcc1f88079027a1d8464d886080f301e452c491d977e31bc1f8825906a21e2c24c802d10622f445c94079977e31bc1f8825906a21e2c24c802d1062328c15c90c91d42323c48387f100f22f423b9c1dd14e62a3c0ee8bbf17ee328c15c835118de2c9c4188ea108b61dcc48e4bf79c424ecc59c491d942200b40f0906716721ad43308b3e8cdb19b430c891d03ba28442588bbf005a20c4637835107e21e2c24c825917ee2c9c2d08f63198d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbe3fc89d88cd719ac5484be3953a2a7c3e58a9897c342740494b4f887608140798d571ff223dc3ab910a8cd72c7457f8a7519662aaa002c005169d002600480050cd52f7e0028fce8157002400280aa8777002400283ba834f00140d34bd1801200148384b6d800a00245b645a7801200142d3446d801211b2419c009000a20ca02ac00500120152260c009098126a600289a880a70024002805297870014004926c96c700240028b62977f00140048dce975f0014920441b8012106a5c9c005001233425c4c0050012419a5b5c009000a5262460c009000a23020a1c009000a050a5b2c009000a40ea5a6c005296d2956002800928ed0d76002835c84bb0024002825c869b0014004834c92a30024002895094a70014a3140f7800a03da528c0091ab929360049276949700140048a4a948b00148804a4180122f0a401c0050012200a51ec0050012449251cc005001235da51ac00500124a12518c009000a3d1a516c0092155131e0048005098d240e0048005120528a600291fa944b00148fc4151801200140a84a2180123dba50ec0050012411a4c7c009000a263a482c0050012241250ac0051eb1284600480051b1128360028d4a941300248134a0580123f1a500c005198927f600280091e8527e60048ffe93eb00240028f4893e300240028cc293db00140048f62920f001448349e980123cea07dc009000a03ea008c00900211f5600487d48f9b00243e647d180121f424f2c00916c92786004800516991ff600480050ff91fe600280090ff11f6e00480050fb51fce00480050fe501fe004800500fd1f6600287d88feb00143fa405b800a016a3f8c0050fe127760028b6a93b300146a44983800a2fba3f7c00500121fba4a6c009000a348a48ec0051711230e57185e915bd015e02b8b5e90b3464442c489b995231bc42c80570f0d216659d8b0f28823d3c33b4851889e153a421c8cf08c52006188925306191f9e8ec894d23b51196232852a8edb2ca459d8b0f09fa3d3c4ac4701a3b24012232c465084d19c65e6925313ed1316281880084cb2afc0208ac2844b3b6c56b4127a3222b92058d16727f102be3d180af296a2d5456740af8f463094a5a8b55159901de0028009111a0afc5aa89f307223e0488b84c501f602c405788cd0daa0d0203ac009051638f4529403f800a321c01f404386720d040a78180807f43bc8fd403d98de00ee07e87868073163c946400984ca00144af8c9d12aa2d644ae8c7712ae31bc65489f100ea00fc4ee86e3044a285403b803d0072002401d8983044e08a40ea8251055221ac42181e90086279417f87571ae62dac3c3815d0f11010e01f89e113da00e401d831710b20baa01fc9dd13b2010c50889f1141a049c504803d007e1d94916895d03aa078467d8a050e023efa2a2c1f11cbe1a2a03ac0751419117e303926880eb27c42a28a05008628441128a150ebe00e401f895d19f6117c200895718de00f44ee80750b1e1e1c338922d13b101d603a8043142200ec29880bf245e27622a2c12714123e340ea854513b908964f68075024e2824112876d0fce28343da87cf0d6a30dc418ced90f3e0abc71f47e79fca08923b6c22513da01d43db85c90eda3f943cf476d844a01d40938a0913da30dc3e78a0c844b28143b689e10086284401e8039044a27723b6c043142200e401d89d90eda1f9c05f8c9e8fcf27b401e803b264a279417f82bf10611db60218bdf14211c0620091428a8b010c508803d007201f203ac9dd008628443b289f512be327403a891d13c101d6002854513ca00e401e895d18ee089c0ea822904a2257c64e89f50086284403a803b130627b418b8629142a276408d811d019602fc177834b2432350424285a50fb241da2a2c039007a257463b822712be32744aa8b59007646ec3c889e103aa27a44f6835f007200ec42c82ec84cb4234021c9f1000a09944fc8043024e28245068cbd1402010450a8077007a01d401d8983007e17a42a18e0111de2f3c63789191f1e27642a28a0504d6278474a889b1b0515160028c6f0082285413289f9024e282403b803d00ea260c01f810d13c2077474a8779113615143c5404393b209944fc89f5024e28240218a050fce13ec01c803b019a046c40d898b2131010e13289f913ea13ec01c803b082244c406689e113ea104413289f9024e282401c803f08be22ec6108db500862832132c9ed13b2049c50489f10e0228144ee82650aba156c50089f516f2278418e813f1419099613289f10e0228144ec8caf13c242a44298ca90eda279418d8c6713ea206606680328edb1c04854885116b200f401d87908e032064380831b13d91c064f2812714121adc38089e1056e1db413287708edb20640938a090d6e00f401c803b0ab61db44fa89d9225203344f08c5d13d920660938a090fce049c50486b718d220644fe877f13d2318c2ae8a0113b227d406682b90ef628542d28bae9033049c5048c630aba280435b89d918d227d401c803b103223ac412870120ae2782380c1270e02282240cc12714123c2c3f3c9e10e03043450641278cbe466c49a87e510321c043f389e123362064502892d195224d4461812713f21a3c4ee8a1d13ca0c6450c8c6703aa27d45db89f0943b1f9c44487e5007a00e401d82ff044e0afc0ea8a1c903324d444487e5024e) (ReplayFast.packedGroup 6 0x20669268ef68ee7031c0678c828ebb2a1c2f48a8287e7103c4ec422185521fd4438411181421d7c59340a1964a02845908111163e2b841108df316062bcc20890d71a122c44534831d150a042c591865713620a1445d422187e62ca457082210ef22a140508b21153e35b415c8881164a1d7443c8b8114d21dcc581881915e51dce110877902222c7c5428027197a36ea3aec3f3165208843bc8a850142337a395c319021639ac6f144c183c20adc16a8dcd19461bc4260453ba62613bc278853b003108861f98111163e02848628221153e2b8418e835f1be6435c1748d09017e1caa110cae101422c841f98b29150a044458f8b25130224a443e891f177208845918e3b0fda2adc0fd831b23f9088654280a11642078465e8af3160629a479f892482231864088877900b229a457080a116421d741108b29164a09ac5918a850cae04443bc8b91160618644db849f15e62c4477b804708761e7450e8b6d12ce22e484f8d7320a6359c4f689a925ad04463ae822116522c945c88b0315c2044454f826b093e0d7c5888c5d156e0e743b9411197222c0c5928a69150a028459081e115e6011c3ae8221165226dc2c193271302247c4948923022230543f2883304023a9411587a30bda29025c8c75d04422c9430c8bf11652143ca4a8ab701422c8457993e717222c8c07e8da097e3186428783f3165229a4a4a80a116422a14570831b164a4e745798b2308222de454f8de303aa2fc44938b81186625bc2908ce999d21e2a35ecce10d79330e8888ed71bf9317629a861901422c8477b8cc293e3156c88889db0bb520ae8ea87a48143028457087bb16491ca60fd870d239111a635d878108d2312410991dd1326400444c4469821a3e344ad81f304de09a423483a928b111a635d84691326396a050c0a115c110b64f2827287e71d7411040a1964a1aec5348bfd153e1ca40508b23150a1d7457983f31966316c58840a18eba02821f9c3f301422c8a1f9cb2707e628dc59243f3953e2bcc5938a8514d20fcc5888cb30e522c921f9cb2707e63dfc63543f3964e2c7c110949516520fcc20c8ce117f10fce5798b03150a2adc54f82b7040a1a3c534889d085a32cc02391291bba2c4407383591c5617842ab842f0e1e197c1f98fc909c627c2050cb2704421adc62e832f105629a455b8a9f0142316c5888ef71bf63c440fd8e950f2210bc4418f7312f636e2050cb290d6e3174197882b163e2a7c55b82b714d226dc5819495113a47a46ee8ce306b20d5ca068ba9037a07540508925140a21dc4ec896d11b120ae54f8ab7056e29a435b8a8518b231ac579889d1bf620aa78bc1711f65070e3ac8bb91316070a624d49f0d0d191e32386491e6d2dc6034842316e237fc298415b82b6312278acc3724e93c3e8058d848d433d6c35092aa90631bd43da87cf0d6a30dc0378830914310ec4504f0b846208bc02a4effa39a021a04fc04106321ec404f4efd88322d1276dcb99157d3b660208afa9daf52b42ba4ebf89ae479275dc019074e32e475d80d902de08f41a44ebb90de16cc7d6844e9d570c640f891629d1b016c4574e838aa22f3463c855303424452735c55f0f7232c272fc0e322d51dbe043876f239938862548699a16a1a62215c42b13b137e630994aa9be31fe4796445d80d611726f5d1d90a61373e043852c9b13024404694109aff316c63487b1063d35de5908e831575357618f8c689aaf03cc4a78e169a970b942984d49846628c269acca70f3e38fc15789429a6711247bb4d238aa248d42d94d0b861202f2668c06728aa09a45d544b3897612cc2304ccd901e1fc2663d4a525d9331606e942d00d930d60738f8086ff0dfc345499399f2384c8d880189047108c25746918c9e06448f24585846208cc1dd441b84e2008c0fa437d89561a0c97643478efa2b321a2cb1d0ab22cca1a1c25705ef057448342998f0e414c139c6ed0dd62762120c18d00a905962c0857d1442165c3f8404f88961124027808705ee07bc14c86890d1602343529097068a509a027c44b0892013c1208b9f0d6e0594071854b06fa14bc19184230d024c420b2c449009e090405e834702ca14c40b3858502890596027844b0892108c0b282728483470499e404f889607bc911829905da013c887808d075a0d0c99682730482425c10983228483019c12042f7810e149c14c819d0342154214cc01910460a6484b427380da07c417688fb009e09cc348878082cb02f40b2813305da1a045cf41c385ee1502069c50f14c629ac4c9859501a623bc5e78c6f123225ec3c58c350835034e15b8595198a140c65a912b229a17ac069897912fe31bc48d8ead186a3ee47f140d381ea0adc14580750ffa21dc40787d10386388c16c835901a501d648c8074998b140c8ba88cd107e0e64477891712f2385c03a4cc39646195c579843b14d23ba44798b8b1afe2a12657c7d10ff932965918d3315e5327e54e8503153d323e7468b0892073b5c58b4515953a2a645a78a5a85bf0814684851505be26cc5888af1153a299c2cd85f9056e033402391290a3603ac48188e085bf17cc16f8af3169e29a242ac2511481081e102804711ca21546ef82270452081c12888c0969b23f44b6897b0af615e44f98b4c990727944ec4c3f950229945808b4f15dd2ffe57d804115fd2fde59b80411675)) (q (ReplayFast.packedGroup 6 0x3054452857901fa280c75289f3205e1e9c14584bf0da61ff441f8c97177d280e5588e37157510fe28782c91dce179c27e85a5087e271c55f88e5169926ae4bd88e5087d26a602f8e070075228628780130efe22849268ee700be42e2450c8a10295256664489e091733b9c02c48a18b4a206e01e897887570334055414b965e2b8c0a58aa1063a143c5358af5137628dc09f8b2b16a6004c5968a870142044c32b804709fa0eac4ac8d2911c2239c0ea81d90dde33ec7678463134a1de40eeca4d119d052e5358ae315ea0b2459788a101421dfc3bc936706a2077440e888102962ae420c8b2b10362a1c3aa8dda82970b24050877f26ce1de40668bbd21ca3e04439884d1cce2a1c682814b030206b4644883491432b8c5978a6b019a143c27e91331036238447586bb08322ee443e8ab9227a07543448ba91a1a177a40dca6b13562bd23d7c05b18051db618d8c630ed2338239cc35513d91c966e58cdc89eb30c425184f483f307e453f43f78efa018204dc0610efa0184020877901c21dec02f80a10eda0fdc3d7855d10be38943928aa314da2bdc4df8abb0a9a2a241c88b070e72011c45080cd10fe10bc07380eb17e21544202840d01351c963bc876d07ee217c71287250ef6028402086b710363fdc55f805f072222842178b3d20ba2a3204dc5e10f5625ec04d8877171244f243fc2fd10fe046a450c55d236a154c2f080e71c061eaa40dc5c919851ebe030877b014201043d7850316311ebe030877901c21db41fb877b01421ebc40d8a6d162a131455d481b8ef60284020880d163217cc995480d8d6e316447447af80c203843b6877b0f5e01041978bf716321adc05085f325610fde3bd80a10f5e01046f990d321ae0c7468483f715ee2c5440688a10c5222e459a43f7863a434c3d7804107ee19040d987d32519203655d8a6d162a20347b6476d8ef602843b68df321ae0c741ba8d091036435c8df90d3063a19a43d780410c521afc45cc3f725fe190478d928c903719a440d8af126aa0cb4580481b80821de43f4c5f319fd1db6334877b01421de4020876d0a9a009c712804100be2c6428185f30cb24c648c0476d80822c2c0208a7100822bec3bd80a109fa01043b6885f16ce2a9c70d8a8c8edb19a49bc45f18db21b6c237847108d608c4119822f0be220f4470876d13ba1674781476d93ea27842fc91808be30b1c19887cd0f5617e44f04589974220f436c86db058a12e6238846b045e320a142c1fb1405026e4bc88cb12f623942ce851b029a15ea030c061161e17c405084fd01361fa425c85890be2028457f8061161e2d0425c809b16760c647a784fd0cae0a1447787cb163a378c0ea876d292a157465887b9168917c60308b0f01362cec3bf87790be22aac15c934b10b224a443e8fea8be312e403080130b1348545a244b981362cec57f8a9109722b0c0308b0f14ea386c55585f10aba2c744ce8b4f0b122d022f8c09b16762bfc0308b0f15862a4453a8e1b155617c42c480128be3026c59d8aff00c22c3c5618a9114ea386c5558f4f01422bb4a4a831d1c6e239c5c08b451dce1eec5a08ff31c1a07545d38ad889732b0c53a84b915d916267738b4489732bfc5a28061161e026c59d8d651522386c555406181362bfc2c484b9168a01846618aed05e73884179458989722b0c04d8b3b00c22d0432b8a75163a2a442f88b4e897312e4599802715d912e62c48b1d0ab612e22c4c09b167601845a0865714ea273c29a85e915fe40e43ce8aed06362a440238a1d103622e46b389a912f6333c1c5830f01ce150c4798b8b17ea07ec5d789f7155512e65a2936315d901865488b450d72018456193e915d90fce25c8df080c32d1435c8aed17fa2aac04d8b3b03c20adc53a8b450d72273c3dd8c5b15fe2c7402380f300c241cc0fe80c928821624494875b0cee1c8c52883f28b1329d458e80f3056e0b2417888250fca21f4444811d04560b548919146883b0c6c2a6855b1d0604148938bf30a9e10741d1929324e110762ad810517e6153ca39831b18d22fe4907945b0032038c76a841d25da486403682690b112fce92a8e5713ed1bde2a78553033e1bda46ecde71f0119ae02d88d48c6b195c31a87e081372bb404d88dd16823da433548dd81362c7457f86b71dfa2b0c54888dd18b246fc5878aab1e2229d415b8bf291bb3bf456186b711ba028404d8b1d16662d145fe8aab1e2229d40fd8d56922b246448a8bcf182a3a747298b6091bb2d1462e8b4111ba308c7b48a7501362c7495b841917fa2b0c5558f1101e607ec74a8791085e220c7b9897b0e1a1dfc93387aa98bb3da404d866b968a10645fe866a984735d462c48dd81362c7457f8b0f00261dfc35b88dd0f7a46fc548832f15563c4453a8ac31c4a2fce0fd80f31e3d237604d801317e62d1204dcb450d7631045998c23021a33e45558a7515da106470787bb1586338c2ad8e49056e2ea458781d5144623748e48b290e1a1dfc04d4c2396822d1435d8c41166629d457684190f762ff45618c5b15562c3c0099495056e2e4427e865f1a712fc6611851c96db17e43d549b1852e5142335c66b15851bde08383c725f90fee1fd86848b6b1bdc2da481980da48640b882e88ebb4acc3ae94091ded1d764618819063a4acc9ce8a370eba4ad42c192a11ef638ea497c6b7125d) (q (ReplayFast.packedGroup 6 0xb7c04282070a1e0bd44b6892311ca07e41ea8a631a7e2e0c42f8f2487ab0784808432f823202842cd84fd040e2a8c54c841116a6146208cc11905be0214103850f00261dfc35c8779065e03f49ee896d124621dc1ea8aa31a422a621eac50f174a2b9216fc2df0233081c5538d310ef21dfc08c42df85be02842cd84fd040e0f544b6892311ca12fc1f886591a7a29b21f8c59b09fa12345518a9914b629dc32e83f1202112fe2cd84fd11ca1234491850f107e4c245b382b705822a6452d8a77176e0fc60ef88c087ab081c16f82f58142166c01d42df840e143c04282df0f06004c3bf8bc90ef215741f883d50e1a0bd21f8c0fd1c4a0fc4a3592a514b62a741c884fb22f10f564b6896710ee30545aa89de85eb1ef435c8bc90aba3ce435486ab05ea1c2c1ea802307fa085c046849d147618e431e858c87ab15743de910d089a48a466591d307920f547d2908a85bf143c04282df0ac20284009877f0ef22a5c18f8d31128a4efa16fc0850aba2ba43dc8e90840f0b7c042855d097e081c3efc76910c9081e16f80850aba2f1c25f87df0142166c4c385f90bee081c4b6897b226e1e1c553931b06b22afc1cb87f9138e09ca103c08505be15743ef80a1097e2f1c0608abf0b3613f4472848d14e22bec546820716791eb62cd84fd11fa25b43d642df897e1f7c050859b09fa143c3b682df0be60b344778bcf18de232c3d6c97b14050b7e28784bf0fbe1db455a8a83162e081416f93e0897f203435d8aa7101a12fc35d87df1a621de453882f10142166c27e80cd151a1eb418d8cd301ce146c47088eb13162094049811b008e2bc225fc80d0d7612fc042480d901a0214620832f15d12036042832f05e21f7c54b87ad8142166c27e87ad14c22b7c2f98d3f025a23823d6c50f0f060c9c3d647df8a1e0214009877f0d6e1de43b482610fbe3c447d48401152e0ae45308f0915bd1f7e042850f00261adc3bf8a1a8edb1adc47447698d6e31ac406832f8f7a0cba2b0ca9714c2166c56f8d63155d12fe42f8ae8891b00bc015851e882f3a3420b443f9aee2c52147c26b15d1052e93885568233028427e9372810b046404082f10296143c2d2828f27d2106435c8013014213f42f3808500b204b44b3803a810b052c287811901020a3c9f486b9002602842f384fd0f76106418d87830b4a021431281a524fa10fc60f89f707161e9c4bc89471b8d10fe0a5850f023202049f486b9002602842f387bb06361e0c61d82eb14320d2c05f913721c625b2199d3650f450a3e08c814b0a1e0a3ca048b90851f052c2d284fd0bce10fc193828f182a22943d387a30af215ec19986d310790a3e040814b0b4a23844b3878b051e0d2c246443f8296179c27e808105e2169409688e112ce1e2c1a5843f152e123618c8b86887f052c2d2850f11c213f43ef412d982a22943d387a3051615e42bd8183097e014a08cc081023204b49b5877f01422ba418d8cd301ce017c0a3c3b5163104b608c808102961694096897b12f22394637878b0696006c05f92e30a3504b608c850f025a02043ae83190f4e4bfc2b0838b18c6324c63c412d81020c6408c875d0a1e04b498a838b15f6271c59e8a71151a2c647c889f71bc6011c50e81fb03aa312a096c50f00261d74040814b0f0616944bd897921c631bc67441198102143c096811900261e0c6708cb11b7e1f1a08cc081025a052c3c1850f087e051c0508ce1023232c44d587c71b663bb20a3c0810a1e052c2d28147135110fe040850f025a052c2f38b91028e03f402f8081029616942878ae91b1e32420a3c769023104b60a5812d12da23947438bc0825b04b4040814b0a1e16940a38ce1007604663c1876d0231051e3bf9384825b052c2d2878b0f0e096c57d814b0a1e004c05085e70b4a271c59e8a711782238461088e5182a245c50a8a1f051602968c987f88103143c0a580a517221dfc3bc80131172143c21f814b014a2e443bf877900261adc2d2878300be02049fb9319192102060a580a517221dfc3bc8059029602043ae85e10a1e10fc0528b9100be004c35b878328521dfc3bc8b7519c63b9468a844b0b1a4fac00c8277217217bc2f687f90b4a25ec4bc88e518de2f1414c40818a1e10fc0a580a51722017c00986b70efe1de43c185a527e238144bd897906960d444728c6f154e1e1c57493f7063a020417440a5887e052c2d284fd014a04b435b8d98825b052c2d280a512f231bc3c385e709fa232c2bc848d0f16096c2bd814f12fe246c4bd8ddf087e19a40968147005e0fa402d88af082e39145218b3c828f02944bd88e5029613f495f412d814a25ec472897909fa10fc0a585a50a321aec2d28c6f19e902960a585e709fa15a421f850f17e202945cb93d7146e39dc0a340a5829610fc5f885e709fa143c2d286b70f461c347b986ab085e025c0e680a50dc6371468d40a58bce0a2c3d187a709fa169473f90c31c5225b44b384bf114a15ec0c189e1191202944f9851b0152053409640a58e1a13f4287899f15622ad44e68519157e02942028ee70da61f346408a9297e3179c27e85a511c22394452896d140746343c348a192b60d2221fc8a1014210fc0a585a51036052c2d28a0316a723945a6c96d0075280e0a585e70f4616940258e37258110fe0a588a10142179c27e85a5087e00ec4b6896711ca) (ReplayFast.packedGroup 6 0x13443b1895d18ee3b8c13d8955182a0c5c17889b7090a08842588d410b1e108c29880bf17b512c615282c90696094c0ab8a4513ba12c475189e084431214035827b03aa0284593876312ae32a44db8b2103ea06f41108969176a094c25f422184aa0882268c76312be327470884d085d7011c0508b270ec6257c64e8955182a257467d895718de0c5c4db82e7174e0bac976834b159a02fc24287890f16047c37186210c3a3f4420087a70f463d14525868b1641055e18b938d07b2449c0c8925881e30c5c54280f122de0b9c53480bf03aa055a0adc0a1164e0c5c5ed4157862e02845938bdb15e503c6542834b243229a40ad80bf15e6121407880a1164e1d94023895f193a047c0d28051164903c630c850f01422c9c2ac8b1115e61d94023895f193a047c08d80f11a82055c2d888570359056e53484850c32143c18b80a1164e26dc17581d515e61d94023895712ba257c6378c77193a3b8c3c48d4104aa056c4834905989e373a47fc657225a2f0a474c58f095d236e20a82c105f5235e0ac8a448fab1f5441c48b99646446454248af8ec62554169928f17dd228e40d834890cb488423f481ba74208fa3eec3a307bd1eb685f808700b90c2e1858f1882d301a42ac81688b13257c48d832f0812014a03acc9b065e01d2170c8cd058e1622132c4011f7d0436132810d05c22afa179c2f3198504360868abd15621f7455a87ad17a62ae23d6cedb0f591f7648887ad0ab61dc4634881b0fba0c7a40dc7ad11fe31a2406cc690ab6529c29782e30d11043655f880d021a010435c8ac3003a09ac6ae8ab2901b1f740868abf00821ae45618c5b1019043640d8ab51572507c432808d157e010435c8ac304d6007455980590ef21dfc55b859511461ddc08689151e221c343128fa9042e073470281a50a46149c5d5834b026a05d2451cabf00822b0c170c01d05c22aca432cabf0082384c561801d15660b84086c041158600745598cbd0d7204343e78f7323923d6c66892471f1a1b8c0208ac3003a2acc3bb855b197a507c0868ab900b21de43bf8ab723e2165473f812d12cd206e04d801d156632f455f480d803a2aca3eec7bb157d1eb6559801d04c91cfe48c896d12f638f431187870f1627a42498a288e57197c1059453167d105e37a85b70d6a07c44a04001801a000420b463997ae2882308c3f50691158637186f5040e2c8227bca69159a42ec1c882bf09d743945e844bf841a1f5c3f8446d855e391a209c2b70a190fc623585990af10cbe4af891b12aa305493542f5862e13c4277938d26990b7e9558dc0851b30843aa92dd0a32146c73d840d0cce1dca13ec95516b2305403b895684930f6439f83dc840f10445ca41b58b52228a093c28b00a5029608a878315b6049c0508ae31b92045457185e715ce29f44d3930d1cf2197c387820312f225fc3ce8e0518de246c1ac8e7f04e602945304127822a001c13e4119925a25e427b411595d20464573810b0abe2e645728a7d15b6078408a81270e1e247c60a8bb90f56420452185e10fba2b7a08ac1b50e1e04520dacb9901f904563dc8adb14fa157c146804717322b940f0865705e2269c6f2891f124e24a45dc8ba1193a1f9443e9081181240d434a92d5045625dc3088adf085e10d40299369030e05f4050811501862e8c0a089e508d609244ec411995ce042c2af8aaf14fa2ba45cc8ae509820d5c236410b803a2b72060cbc7161502661c89178810b29b485d8aba803b007408c80850a1e026418e87bd21ae03048be801301423424085896d12ce2f3c60a8b190be6024c8a8914f0599042e287811901320c7404287bd018245f400980a121ae007489b8b190696143c08c80850132435c18e87bd018245f40098d09014217cc3d688e5179e44cc46d82cc8183007459b80850232026486b801d0182028402f859b0a1e342457d8b19082237645b040c181320074060850f0efe04640428013237e282c18e801d0f0603f4381810b124646440ea82e7069648643c48967182a42e46ca847709d64942085c50f0efe1de408c80850026435c18e801d12da25ec99f8b550696042c5588c610cb20cb2085d19f1dd9026600e8ae88063454458c401d8232143c04287b90216004c05084fd0b3600745e38a370d7615746028d9901324f5c3878f9c803b143c08c80850216004c0508031036a0c7486b820701fa0072103c10b0e56307c5e68671192506d608c8085021606d449180fd255a2b9469d8ada836b0464042810b0a1e004c050859b169900c608c80850f72042c28780130142166c04680310e1a0a7c150803b13ee25b44b38ddf182a1e8c5b085e11dba157462090d70e6206d2018c08d0122143c08c80850216004c05087b900620c746b290d7055a081c3a786e3003a1cac92c81091e35081e32484f1125500c604680910232021408587b90062157465882070bc246d45b48550840f4f5c28780130142166c40d4031811a024408c850f00620c647908109192500c604281190216143c00980a10b362b9456d841124f623844c58030803b166c27e850f238e32544b6892311ca2f3c28c8da5003a102c2098411018a032c53f890515f107e60b8865482331e0c10382df0232028427e832f03f22bdc5368a89008e033446b90650ef223ac412811b01ce507457241f9865e0464050859b09fa)))) (q (q (ReplayFast.packedGroup 6 0x163c5668c6f19462e2c60a898b0ca20dbc3c485e1099a121458882931642078461390291b2e3acc6068517120d0a4e0508b270f4e26dc35a8af3164632947308cb519d610ec3aa8507030e260c34d4285964a1efc00482eb06022c8437a877d23862b3435a8285186e13c43a783c9055a13345918a8501422c9c9e789e7156d0a1637a87bf05260a12180c009164a0bac3df830106860a4c31d874107bd0d0e1808b250f7e0284593807d153e0b7c3cf86e30cb24364542430181422c9c03e8a9f05df0d2c1b28acd1e822a12175c7bf05d630dc2e684f10df619441e7874e85d71efc0ad8293194e1d04747429389e21efc8e18f150e8e3a620adc7bf05be1e7c7e08ca682a71b6c36e8665091612f42158472801301f454f80a1164e056c5948009164a13bc045815280132c940508b2702b62ca4004838b00fa2a7c30c93130dc61d844ab895518de30545ac946d0f4a0e7455b82b7222e354c75389d517a1056e004838b05262c9498982df194e3f042f0815a85270e2c149938d156e022c56682eb186e13c459242eb80fa2a7c15b87b701422c9c4db82ef164a0bac579850f00de36145908a690dc6329c32c81490eca255c4aa8ca91e5e2d644ff87231aa62dfc207840700b60be6075880a85df1734253879e85d72c0c03e8a9f056e1edc0508b2715e615848e1879f0b1e1d944ab8955195230845ac90230d6a2c841ea8a8481170e7c045429389de2c92004c009164a0a4c03e8a9f01422c9c27787470e8200648e183a102a62ca2004c00916490a1616f8cc0801300242f0838b02b702845f68b2680132a1415783c3077a0f140508b2700fa2a7c4db86530ca239942c791d916522c0c3b1895718de01e43c3911f159a1b8c004839d0e922c8455b86b51171054e0eb8acc826319640508b270ec2255c6548b211ae631bc4db80fd0076360c1a1919080fb028459382ef02622adc3b08955131630544ae8cfb18ee186454280f1160629a40a98b2300fa2c446848995188e2bcc023843b04ba1c6c84787a480fb0bbc0988ab701e20c5c1428b210106054c5918b0314d22a140508b270ec2257c64e8955182a18644db8e5f15e6378c8b583e5008e056c0ea80e700fa4b945ed811d03fe031488e87d503590a161778131156e0284593876112ba33ec4ab8c2119521864142415385de04c455b80a1164e1d844ae8cfb12ae3084654861902a62c84142caf301e22c0c5348a8501422c9c4db841102b64cc428e93fb002a031446788d1145a277469d82591819054e0988ab714d22a140508b27062e2c9435a915503aa2bcc142922c82630284593884b164a1efc0508b2705de04c43868b55159a2a143d185e10ec225745c5815305d62d7c0d882831b6d054e5428a6901422c9c3b0895d19f631dc4aa81310e1a1e941cb87a3060218640a98af285d7384c1ad4153808e41bc40184bf04aa2902098c30105e22c943df82ef01422c9c1648619136e1d844ab895d12aa257c6378cfb193a054c17c8a6905d60c9c09884df15e62a1402381c108c210bc27b86e30a7637b40d286490c76047407385551bf513de3b0895d18ee255c6378b5f0f1212540ae8da9148904c60508b2705de1d844aa8b250c32255c63782f905d60c9c534895d171631dc3df875126261b8c5af878902622c8435a8a8506b738ec591413182ba32a416489b709ee075412b8a4506b64af444b87550eae197432d882713ca04c40759211016913de0ae89b70cf612545228af30c362a1217cc34b24321e2427886e32625054e0508b270ec225544ae8c770c320a945428af305f2054c5888a69097f02845938ee301e60bac0ea922f06be484217ccb2515e62a1415280a1164e1d844ae8c770e8e29a47eb81fb040a1aac5914153964a0ab4266853515e62a1415280a1164e0bbc3b0895f193a257463b83010f7e18644db8a691dc6011c7eb81fb040208145e88b2305f2047491791c9034a054c5908651035a077c2c7883516be1bbc4ee430181422c9c1778b2507321e9c0c4876112aa2d6488b83010eae07ec0508b270ec2255c6378ca90f4a1c3430c89b71c3e2c8c8e48af3164203f401d9191257a360c1a1cd3b068512c6a3481ac85df2ca425f8629156e0bbc590865906ea2c945348a8509620764592877d159a02845938619136e4d1c3b0895712ba25546548cfb16b242ec04a8b11043e3c3c5818af3140a35c42088842897f2ca417787b706ea13dc3cf90d11b8209a40f58b25097e2adc18b82f519264aac3a983110d4645aa27bcb2504e20bbc3ca87b7097e329c78d91a5156e06cc18b82f524fa20042668fc0897f07541778b210cb20dd4258c0a1164e1df45348acd17ba2d6485d8b111e1e2c0c6d58af285df0bbc0f88dc1251a1bd459242ef8efa2b340508b270c522adc54293cf164616dc592404d80da370402642eb959a2d6460a84f7057e43a2110c0a1164e1d8c64d8783136e2c7ca4a873e82b7028459382210716011c0508b270ec6257c64e8955182a257463b8957111a31bc0ad914b0f4d088618b830d18a207ec073922d245e075405f85131cda0bba0adc0470a0213fc3ac89b707160e7464c87a5159a0a2466a87fd14821f4477181bf1fad03c653480f1163e2a1457982eb03aa088490c916f017e056a110c0a1164e03c458f8a8515e6011c17581d500fa) (ReplayFast.packedGroup 6 0x2b43af8955182a2c4458f877d19de2b32078c243156e002405682c9163e3bcc13c8b2901e2088213cc0ad00122c7c7798b110222255460a898b259a1e8c5928b230e1a1ad441886a91a1210bc29e4251a0a602bc4ec82bf14a209e2121caf3150a04444aa824304a200240888955131602b458f8b1114d23bcc6d642798bd6414c057895084a302b458889b70eb2141428387cd001204444af8c9d12aa2d644ae8cfb05e22c4458f8a691bf62dfc023850d20c240fc4f0424396b20bc405682c103fa37ec17f41b98dda095c4b441958b521bac5af40af8dda0d4c4b440ad801202bc594811112aa305457981b905e22c9405682c9163e3a9412182510f02065435a8cf906be022c2f086af1362155c43a834884a306e445c81108487002458f811112aa3054752895718de06d465489b7164200ec6c191910b56095c4ec8a45036f131c5aa4195814200240888955182a255c6548c9b164e2c7c4db8e771c7a0a0c3d18b2304e62854386896904ae514c8c88b20815f028459381b90ebe25545ac877d159a02b40578d4d1f0102be0508b270bc23d9a056cb25015e2ca40508b2700122c7c0ca811112ae31bc0da895d171632a4128842f037226dc5218b230e3e47245798b21218a00ec76191910b56095c54289d903b202b2057c111032a06dc1cf8acd05420e2c0048b1f04a210bc0dc853512ba255467d8c151d4a326470f8b25164647245798b21150a09f40578fbe836f065412881b9048623c40048279036d090e1568b24836f0dd404682a327aa0f7c3cf877d036e099c6b48243039e43e213cc0a1164e1c345098346832b028459381b9085e0654591865f09a62a120cacaf308963cd40ca8a85037a112c79a817700122c7c0508b27085e06e44db876712ae257467d8a69008e3efc230840109c2123c59282791652134413f8b21218a03440ef80ad13b109fe0f7914284f306e4057848b164102be0508b2700121d9c4aa8b59182a0bc429a8411080e1df40578acd0e2e3e049a387db05f106565798a8501422c9c21784490ece257463b8cfb032a4704534804708c209e405e81030f0109e653480a1164e2ca40048b1f0ece257c64e8c9b059226dc05f80871a0a525430f873e832b47041ba819514d23efc59287b504f243e42db808716421044581427983aa0b8c77180bd054a06640c783de832b0dd48e08009014231b4173808703aa496c5348ee3034206548364251885e06e427b844b08921a9c35282970bba2a1457981fb01422c9c0dc817700122c7c3b3895712ba255449c8c7719f62d645348fd7008e0944152846104fe3a2413c84df164a1d5c6d886da852f002458f80a1164e2bcc0fd8277052e084414e8a850ece25744aa8c7719f62d642898acd1de20e3c5348251a45a3f5c023825108c21384520451381422c9c1af834901720bb40ea922d14d113de0fd842f16461a7c5dc8955022106e655b93230f0206e459244a7862e31441ec8105224d06e655b84a7150a07ec3da862903aa0dd418b80090222257463b8223054a06e225fc44b1719129e55b831726064e341c583110222255460a87a50e1a387c591844b24e102b665480a1164e26dc32c89ff080e27941618a69119a03ac056922e891707bc2db4283898e1e8a098ccf305f501f62498497038100265708b2500120284593807d153e18644db87bf02621b8c39682ef16520a0c2c7848b0ca23f040d887051c261d8459092ad12d2368c591895722264c9ca1882f7059614445a4448b8bc2002438680a112622c9a177c72d0e5e1efc37d8ca7186e173c0d983df0ca20a840d084db00310a0e09886e301422d7c593413195e60a0c0988b2901422c9c59087bf00fa2a7c24582ef0f3d122e0508b27136e163c2e48dc11606091c208876512ae32a46108bb11ae228e21e2c7bf1d6e3c52098cb210c3204c2141c0a1164e0a0c594877d159a0f1459187650cbe0024386895d12aa257c5c58b59193a37d49788a4318122c44217843503f601f454f82b9001226dc534842b156e122c0738a85008e046c05f8a2f1139122e2ab831505421332215cf8121ca03ac48e43c580fa2a7c3be8acd0572028459385b7106207543b289571946227416c42838f7e002438680a1164e01f454f8619136e0f1459186b522ae05dc0d889310ec217844ab895f18de01e464e88df159a0a0c32887530b1e0abc5af878b150a476437583591606277441a81ad214e29a21eac2b721d10f160508b270eca197c004870d01422c9c30c895d12aa2e2c60a8df525e21a5421c89310f4a0a160c582871005002608883c500122c8c5428285165201f454f895712ba255403c8b8b077b3054149d2810cbe44b471d8e1f1cee062c029400980122c9414983bd050a2ca43df807d153e028459386b522ae1d243a584f1055e01b40eb8acd026a22847c643c581422c9c1428b2900122c943df8293077a1c140d983df0e761d0415686e300fa1d845af89550b1e305432885e1099a39dc59186f91e221aa49ed924713f50ef65908285165201f41adca9f150a044444f8956868702ec18a4293850a2ca4592807d153e0a4c278836f06032b3403c895702210a4e1a582930dc60a1459480a112d22c9a149c34b164a0a1459487bf01422c9c03e8a9f0c3226dc3a4874f079e0ab454287611a82075c4ab895d12aa)) (q (ReplayFast.packedGroup 6 0x3fd4440891712f23a9c452838b073210241a487fd024228842bd417d94d62c4c079894f0711034e1828063051e010403080d30f0e25b4491828302fa01040308aa1150e2604595417d80c60a3c020806101a61e1c4b68bcf124615a435c81cd014a04340be87bb18b610fc1cf8981053905f6052810d00c60a3c0208061205e179c35c81cd063e2a5c63482b70bfe2b7a069c56905060a3c020806113c6018c2ca8aa1014a043415b86590d72073457187bb1c1e316c77b8d5501a605f2147c30505061df41a38060850702940e6855f00c61f7c3bf8009039a32f403180a5021a0a0c58c8a8d154e3e4c59b4063839a018c6f9829680c71df403081cd051e51cc18e939d00be1dfc0048063076b40bc59740638dc6018c35b8f9e851f1df41478060873f296470b8a8287131d741b4cdf716250d6e06c8cac8667156c0a386990a5d0c163bf8008853b2a7470b8a5a844325b444180a5021a088415b8a96839b0734132c01d07ed073656e829d1616010403083050efe52545cd80a50d722c145328ee7153634440868aef150226bc0048333160e2f54a068ba90e1a073481787a30d5e1b8c4bd842f1a3622f41324333a24226044918832860b0a745e58b0a85f321b4849429d853a3b9c585429d814a04343bf8d0915022a6c3b68b070cb23d8458580630082018213fcadd0b222b8a110c2ff23a22b7a01bc4ad006d034e2af80f301a6296a0bec503189a14fa0a3c55b20bd02963bf80a4825b05cc1c440a587ee05f414e8147014a0c6c1ce91fd19a64c8c0fd812d17f608840e8827f0ab60414a53842306de0d24904816382c6059c6fe427f8eba4aba110c0a5063605f4096814717f60a7466991fd00be07ec99182190122023400482210ab637e4a53422181ce1d741da93e0825b02940be82f10b060d6a052c0a5053a051c004817d064e04b411085e7001203f491889790f464b04004859511c63ebc4b34221a55a03f45958301165904b600488c301fa0bc422b8967182a1e8c0968c1c814b0a740a3817d05f22cf43c1822104fe0292110c009165e179c5cb897b1bbe290c307822085f30a74571817d0d76051c17c855b19ce02960528a9685f305f435d814705f20c6485f916b0ede0ba41b48c7a85f3051c00485e7014a2a941998c0117c5051e14e8783001205f417c86b7028e2ba490a83051e22084c7d4842108d21b8c37c870501b204e45718d0b017a1654073830b11460d2c3c6896d179e024c56f430582fa1adc3e78865060a264c699889908d2084c37c8fcb0206228a0a3c17d06364e74669805f18ca039c0a342f9853a002417c831b273a0d1a17cc009053a03f417c878308ae259c1ad82f1064e0e7c4618ae3025b165456f85030259115e73f8ae2873f05f435c855b060a0e7c709871d11321a9c80643058d7205f463483a9074e0c1425f8024873f1ae44e689930d56084c0818457084e01ac1cf445782fa44444f8845d073f3b34451435b853a00241a3cb2f0b2a179c4d442f9853a1e0c0be8319242a4c8c3e38c671186017c17c80e718f20e2c3d48ec512f10be60a38008853b0be414e817c85f305f4013855f022a0be45e38aa702fa157c5e3800906320d1c8ec917303de488c8b184232222340458c81fb0be64aba1a3c06b1d550be60be8027022a0be45518e6b166d0be6334817d00120a749568027022a03f417c8e6b154a4d9454c8301153a327c8834301902e046217cc17d004e0a7408a86690abe2a9c35f8ce6853b009c14bccbd15d10a0e65e854c84ff1af4030417d8efa01840be801d0efe2b7442f831b23fa2e6c0fd8b0b273a4bba0bec3270efe00243be80611a12007469b827f16021dfc004877d00c2007454082f1064e2bbc532804705061dd41da898d0e2e1c540be805285071dfc00480e7283a3e1a13fc01d16160074178812d15ba259c20c803a84f3356c585424380c200745854221885e3e449098b1883731de456b411188e211ac64140ad862222cc8b540a18eaa19bc27440118022202a03dc2bd0fa100265708221165202b454f80a100122c9c0dc8b2302221d8c4ab8079159a25545ac8c1519522c9403d871705160f543d28ef7156e0e2c542898116421ad44c98d13020a398c08180bd0aa2496c2938fb480f7002458f80a104422ca459381b916461d8c4ab8c6f015a2a7c75689b7036a237c02d88d50fea21c43f887d7164a27744af891b12aa262c60a895d18ee32a4154824302ee01ec2f78ea5223a1e9c55b8627030e139454289811f162c8422b86b50a86264c588424384a217b44f041118012088412181770bc22ca40568a9f163e26dc088825192ae25546378c150fde1e8a121c2431642088459480ad06b5090e004861309b609440dc8b230896090a128c0090c1d090ea298b24837306e459482218efa2b34056800900b106e60568a9f03720c020dfc28700a506e6088895d1716255460a832705262a12078c28b0b11029e05387cc815b02845938009015a2c441648b1f136e03c4590875f12ae25546548c6f16b2262c1108b290076360c8c881b9032a16ac1a581d5148a4bac6fd8ab7057e387417f81bf04a108860508b2701e22c8400480ad0ebe257c48d8955182a19645888b1f06ea088431481d5164a368c3da86e30f3e3bdc2c78ccf0c4a0e2c0d28c8a84432adc0508b270012) (q (ReplayFast.packedGroup 6 0x943bc80c115ea026c0138df3021a298c7128a99072201e48bb40c19db2034a02ec01b06363bac9ce86b70182331c3368f9f042a108c915805d09421eb41728f77088e055a069c0610036034c17880e10b062bea070c01b01a6106457d40d3821a298c079802511ba1de204ec43b0a0635ea025ca3102c9006e025801b00c7009475740298ef6018200dc10b01c2018457480290096041c06980250eba4f5c4bc897b1bbe08a4573870f025a02749788fe703f61e6c5e689f72616018c33683f5239e006ca4091ed265a11f42c642298d763f9c96940d380961d74069412d825a00240858ae712f62f3c56f89c515b5041e012810b00960c6401491eb0eba40c40834221804a1de408682bf045a350c6af833882cb05942c9857c839b1dec00441198db63c2c36c410b95d20104135806081831adc7be930b1e2100a6573804100c2042c06086bb004a1de4634804b00520162060c04100c2007456e8ae70082030408c41978bda1e72060c0c100c104b60258ae2822b04a419e40c181fa4ab440b8ae480530c64014810c8097026c00e8add004a1de42af8ae9197a1ee43b880c11cd604348f5804b020e220c4bd8a0f0bc2002c6a34107804a1de408682bf1f423e047ed8ade81832ba404d8cbd032d0296012936a80972e6465e80250ef20bc41c88cc30b8e306c2178ae7004a1de415f8ae514fa195c857402985e2330c2c78a61004a1de41c882bf15c62b6c53e820516f6011c6f48885110e1c6c38c8c771236089c114919310a90096052810d00520094083877d00c21d740258b17150608149f0404b822a0094083877d00c21d7406080a5021a00a40258a8b132e29fc52c9333179e04b2025c115004a041c3be80610eba030401480a5021a012c4e18af914de011c079812d103e2f3c08d8ee9196a030c21b888302c70adc3c890e5082607f4657412d92f620cc6c5404b822a012c5e98a628097029408682050182045415b802901e632cc17f888312f6012c6c54115820e029408680c1056e00940148b13165a2a1c32f8af5282629aa083c77f0052026c06080a5004a0434004812d162e2a2c2818107255a03f47b08b34820f00a4096809b018204540838f3d18b104b600480290136030408a810718b2157c01280a5021a04b42818a830e1e18d47c28b14825b00a406080a5021a0adc012812d255a20ec5c58e3b25a104b6014809b018204540838c59014a043415b86bb00be2a3432f8c56820f026c00e8029014a04340128106818303040148ae7004a2b7c052810d14fa08143bf80090be64c32060c0c1004a00a4052810d025a2a745528a77040a38ac0a3c5f3060904b604d801d00520294012810d1be6041e3bf8d09187e2c22060c0c100520294012810d020e04b45528a770cbe14543ac8710825b1eec0208061004a00a4767835f063a28dc0ea92ad01fa350c3cd8675123e2f641c583dd0692063c8934107804a030402080610eba00a405280d3821a2b7c5738adb1cee29844bd8bcf266503063be80a500520094030875d130d02060e7826280c7037463d4025804a020457280c1004a018c020806101fa00a49568301010200a457340818102030601280630082018407e801d00520294956810d0efe45ec58189af16122a04583902f0fc22b74582892d21ae295454d408180c6009401480a505e5018e1fb8025166e00a401292ad00c603f440b892d00be029408692ad287a2cf2012c0250efe00a405280c101a6010404040d384ca009458540c1804a026c2ae801d0181020603080811736343a031c77d048500962ad806320c6163c210852f13b602946e5877d18f601843bf805f01a640648f285e11daa184c01291d904720d9c0f8834927061b8c70440d380c61084014855b13b614bc6e5880d0efe1df48318023011a0eb40698bad0a8e066c08340d3811a023c3bf89db18f61df429780a510ea06440cf80d3020f176c22e8037047e1a2c172834881a74764252876b22a5018e01480a500c6034c083808f033e113c90940d38ab64aa2031c0630ab600a405280d301ce4fe48e0852f0a5a04b403385c502e6172c6fc8091047e0d241c583b128e6051c62d83c118d1051e052810d0d76017c3d2897b1106354c553412d81a64fe40a3806d121e034c9fc877f01ce029409686bb02c5065e08a8a9682c700a4052810d154e2cf454682051baa3a5a096c55b18d235fc18f8c591cd1034e2ad80292551018e2ad802900c602e405d890a80c7058c3bf81972412066c5d64029814a073403180290dc6034c09686b71a361a1c211842112b605f42ad828306920884a1a8721231214b2110c0d300c600a4371812d039a1adc343895b014a346c210817d05060d243be8c5b0efe04e41104283a3ba0eb45cf42218ab6065c05c8bad1cd218bc296417d98923c446c48216825b04b401440d38052034c096c0fd07ed034e01486e300c6073435b8d1b0d0e108c21083af04de07cc1b7836d189204b46fe402985061dfc004802900be1df41da80608053073406980a50052156c3bb402981a61adc03180290012010403082831e2207ec110845680530024020806101a607343e786b70506018c052810d0f760dbc62d8ef71e2207ec4d88fa90842362410b81bd0052296c54e8aa1130a39fa014c0a5021a0adc014817d0b2a39fc918902f12ce) (ReplayFast.packedGroup 6 0x1edc92b4389805e2d921b6c75f02190d1e18b9258867b33dc0e4433399e20722192cc0f03910c8e1fc92968643064c84d431f8b1a002218ec5570996113a18dc74d0e920ab409f4319861a0c5c02c400b80161faa180c00b0e550bfe00592a6844b002c11242f98016496a002c00b0009082e005820a85e7002c82a42cd8016170a14ec00b1b790a5e0058b7c851f002c51342838016441213cc00b284909ae0058be684cb002c99c4263801647fa0afc00b02bd090e0058d028453002c191422180160c920ffc00b151d074e0058b308393002c4e541bb80162baa0d5c00b064106160058ac082af002c3e0413f80161f12086c00b168d041e0058afc81cb002c2b240e180162c6a060c00b0ac502ce0058566814b002c768409f80162c3204dc00b155102260058a7280c7002c361406180162cfa02fc00b1671017600586c4808b002c36040418746314402c40298af215fc0c280b2804f021c6e7937b0a5d00960058b42803b0af4088401b8a32146c0658b648027002c3e184f48017006c0868027004a00a400e80130012002c3bc8a7116323a1459b40278026009409f87808037004c01280410f01004e00e8029163229c40138013008a006c6f9800b063a017c3d1897b179e018435b805d217e3aa4826810c80c3002c00e801b0ef6009c02f87a312f2018418e8ec4808b018c00e8b3c8053018c00e8b3d0036009c009855b008a00943c08013004e156c00d831d18ca009400e841d0666037437b8449010e31a43528779021a0e4400589f312f2223411081d303d601b401b91f51ef1002e00e80130036009c18e80250ef2178404480290ab631a49098bad008a179c070800900161124352841d25fa043402f870307222d540728979222222348fa822127c500a600d8027002637cc3ae80291ded018e00e801b004e004c6f9868f00c61afc04d80e1165d026e00e805f003a030404d868f00c61afc09f80610026009c05281070012006c6f98b2f0b2a271c04f80470f4640bc4bd897f117a377c48d91df0c6e464c94080d38ff209ca052c01d1632006c01380131be614d400e868f00c61afc09f80610eba034c060801d0d1e018c35f813f00c2006c01380131be614d43ae80a4827f004c013801b0f6204b61ba811386f63942044c01b004e004c6f9801d165d018e00d8027002637cc0448061063a31a43ae868f003a018c069c97b172d018e06080630036009c0098df30112018418e8c690eba0074052c05f20d5018e00d802700260c746348062813f0074538409b803a2a32031c01d1631010600d8027002637cc04f401d8036009c0098df3018200943bc849f003a0e440318041014a026c54181ab150d02960318041002603040128779003a0e4400d8027093e37cc53581ab14cd026e00e8063040a01040608027003628dc0098025093e1de41c8831d027e2d3c48191e080c70074009801b004e0c7409f849f1be600943bc8a6f165a44ec58b4041802603040128779003a0e4400d8027093e37cc0208a8314b22a1c21d80f31c0101063ac8013004a1de400e83910036009c24f8df3008201843ae806316f5007602080610036009c51b85830027026c00d8027063a004c00e8061008206ea009c0c10136006c013831d059200943bc89af160a29945858041146e04fc0308c8f160e2a040098b09022600245cd879d0e7e248c6ef8d73213e4b54052896712e2305448d87a70c6e27b2052c0250ef2414c52589dd0f4e27844bf891b2325026e00d8027063a030401287790136435c00e8b0114ca2a04052810d19560afc0e482fd110e219ca0b80d31611029604d801d004e006c18e80d3014a009c04d801d003646fc18e80ad1eae324a052c0270036435c18e88b30ce1009e0528157004e006c3b4812d0082018400e8a9b004a1de458393cd174a21e45c0885882af04b40208061003a2a6c01280070ef104b601380250ef2029465e80588217250c3cf406391064b5a013c0250ef2009c00980a500c62e6402c4063814a006c3dd806302161dc2031c027002600943bc810b00c616e402c410b804e004c01287790abe0162031c02700261dec296852b01ca33743858dca804f009c30c8062804f042c0968027160a156c00d815726c62cba0abc0250ef204341c8855b26ce529c2ba80e705fa22145c585de804f042c0ab80271611055e2ae802702162994012877901362a6c03c885306a20ae400d87bd001203045858bc7191e2c1c5408ba5279a011c2608873044e3734086883d03fe3d5431c82f8804f026c2ae801b0f7a00943bc8c5b004e330ca53810d1c4a171c71084210aea0e449c480e705fa220403c8aa6825b00240608157025a2a745528c9f0be6197c228415780122a845968b1314d603040128779165e0104543806100f2169a096c09b0216002400d80250ef201e4477812d0a0617cc0ab8b09004e0b320abc009021604b40128779013601e447787cb018104b60128779013601e4440801b1602009c8b0810c8217007403080410136143c00484fd004a1de459e8279273e2a9a060c0c115de00745ff40d3827e2c2a060c0c115e2006c069849f15f5041e2ad801b063a19f2070c5e10bce24bc00440d3804a1de454c800701822bc400d80250ef2026c01390d7021a389454c839100f2220453f8b7b15f232f457d40c18036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c1f2809b05720aec15e81b9060a179c14b81110af2232c48b89792326102409387a687cb0dec19a80250096017c0e986e3062e07fc1f285451dd63e7c40c86b509ca018427c85e708aa47f21f2c58f021a02243ac875703a60724274809f10ba0c1440c81b90b6a371c16382c5020e1ad448b892d00c2002c8c9869525022daa1bdc335021a009404487590096017c0e981c907ca026c1bd834b06be0dc490c837303720b1c162810708ba027c2d2878b12da239428d851901961014216445d8846352c72643e5821a1bb4044875903a6072415c82bb057a06e418285950bce0a5c08885791196229c48b897912e21e8c8c987ee852f04343ac80f906b2259c14b88a528150dee19a810d004a012c02f831722de0b9c0f7837b1c860f9422e93f9094e31cc27c44a7998e107c8b3906304d604142a58c7c88bb0c5c66984f887cb1b8c18b81c9060a06e416382c507ca331c1d393f9010e0d1c05684ed0e3a1ad43a443a7883e459c23c906304d61f3c1ff854b22d50dee025805f062e0b9c0f7916f066a043401281c90dc60dec27c81b9058e0b141d383e58292035c13983e513c90e9e18b82e703de45bc16481d30392331c1d3809f22ce16949d293f911ca0c3c056873f074a1ad469382fe874f07bc0438f9f08f21d0c1f6437ba2de0c5c1ce8cd318e64fe4663841f22ce1a141358745094d0cd6025805f0dc61df40dc82b901360dd4085879f0f6a0092085c62903e207bc992831706ea1e4c1bd8f171032042c8b384a927f21a1405683110d6a43c2025c66904f2012c2b0432b9c76018216dc3a7042a08841864241898e1e920b2c7b51f4504560fb871f2361012e334827904861b8c3348279004a012c08a816483ef134c245801882cb1ba432c81d302ca1b240b8883f11fa07342c8857882e313f40e6416583a607240e6813189fa164441f918111fa0e4c1ca82410af1045633481bb064e089415c809b0a1e01563da837522de18a43cf81cd02e213dc03593a2809719a401282790dc6027c0dd87b50efa06e402a879f1c7e0abc02582250572026c18b810a809719a401281bb013e09e43da86e30aca01543cf8e3f055e163c3be81b9039a090c37486e70cb2074c0e481150136042c18b8185072204c43d5897b12f222344658939009620fc368855c82630e4415787b50dc61c342af874b1102117409841158cd2009413c81bb0f6a1b8c02a879f0b1e027c3be81b9039a090c37486e7039204541a789d902ca1c54365855b098e27b44808129112a0d020b2c1c90efa06e41a787f105921ed43cf8e3f055e163c0e682430cb207dc0b28891111a24f44bc86e108de27b43d541f7839a08cc1948a21230105960dc816508de2e7449f893d114e25f42be832b0f5505960e487f113b206e433489ed068204ac09487f904ee07dc0de8a2102222e749488578822b1ed4371879f0b1e1df40dc81cd04861ba4373865903a6072408a81ff03c20b5443c8873127a2134452804b08de1b440b241158e2a1b2c2ad923902c9015604f877d0372073412186e90dce074c0e4834b0f320dd404d82b900aa1c5436581651126229c08a81fe82cb0cfc19c812513d904560f0871505721ba437386590ab6165c4ec89ed022a0b6c44740558572027c37486e70cb207242b48393072a07fc0f082db00aa223c47e816485b7248c43b867710920b6a02ac125066a0154370893b10ee341a2b2c66904f2009404f81bb0efa06e40e682430dd21b9c32c81d303921b8c030800b0aca0d2c1ba809b057215a41c983950ae2205441f88a71276063402a86e1066a16022b8c6e90dce19640e485090a16041c2b8892d181246ac4c181fe8ae3232c49c85750aee15c40254575919622340b2c33f0da208cc0b245698f5646044bc8509111a0cec6a483388acb1ed43cf8e3f0ba2159404793b909e6130a2b2c7b50f3e38fc15786690aca011476345658f6a1e7c71f85d300c21df40dc82430ac9159e11291828acb0abc0ff8f83030a4e34795456394421fc22b0c77d0371157e465888d0bce1c5438b86cb0d92156c2cb89dd13c204a42c08759068115763ac85770681012e370857904661424025455b8e2a1c5c364857d025204945f741158d960454263454d9196153423885788a9b232c4668cdb058a28c220cc41914e9151e32f8c088053232c9fa89490586044401442e192ae0b844aa40f581ea1f3229fc09f01c2140c2f981d30b2236d409192b911c210bc60a90ed060114f615c8e7c88d30afc23440298eb200a20e1c7570385043e2f4810e8a2b1d5c3fd430b89fa4192183c3070615144e2b4861689f315a43c044f78ad2175a27ac569241100862b4802089d315a42ea447f8ad211fa241c569090505162b4814480134fac004413b8276002223dc47b001113962e0800889c317140044137826e002223cc4790011134e306800889a3181400444c18c06002225fc601001112b62df8008894b16f4004449f8b760022247c5b90011122e305800888ef11dc00440238046112475444698eb22efa1a6c2b90699118639b8d6e88bb01ac350445780463122228cdd3149510fe1a987388007000c2c2442980d210a220ed23309f11066900810c882746bc08643f787f2521a1f8c6e51b190f06a15810c877713f41f843b580561dca1d8c00307750eb60168b88873f) (ReplayFast.packedGroup 6 0xa663658b54824b13f41f2859d024a090c44788fd06821b442bf424389fa3f8441f86670d9e1b3451892d88447223c4bd833b067204a409286cb046227643d585f70ff1066625f8550826306ec0128131000e088c0cc806900d6400a0ccc2230dc604c40cc81851c32018429780bf198a026c15b868b03aa07fc16c8bbb1c75088e3718131033238640838185000e156407080890446361408686eb04860a846c2810d0eb2140c2828507091e14c405f8299198a026a14cc0f3020e0a6443d8c9d0236011c0ff42999d420b641d681fe844702242ac80e10446140c0e6810d05320a863ac87550112156407087cf00c2504c0ff42238112156407082230f9e090e0308b4f03fd088e044855901c201bc1b79219044604320ccc131030a001c371842300de043437686eb04861564070808903320a661b79219044706e404d8079110242ea0ccc1850112156407085270846041c0cc8f8d2622018404d8cb303fd0666044855901c2148c2938423030a07243408199055e07fc0368047029206cc0ba89dd106a0524340818501e61864111915702ee04dc0d68774833303cc3df8ec70e961d4c6d386330c920f7c04582a10372006485d8199110e262418f42438262001c371824308460a6403087bf030a002c11181ff040a38ec49a8b8b111225f434384a70aca01b413a84f70a524c4404d82b716f60e2c0d583da89ef1efc27b81b1012a06e411c853b00321cc49d7864a8acb06cc2e584f787be193c1c58d44894f1efc157874723b239340d9865484471a040ea80610f7e06140ff82051c7624d43f282230e96513415083df07b606cc7cf81aa84470a94111429988421efc35a8f8d22ae06c414c85cb23b23e7c15781ab07c50a668ab81b1011a1efc32786551fb2505439a9229052b288c3564243800e04c40c286e30486108c037810d2432026c1b781b900f225e4247852d075e3e340308ffb0bc20f4c2778cb91b4e0c7a121c42300de043490c809b06de06e403c8979110206144f985e10be603847808f81030904c60c280070dc609e410580250b9236143be81cd037208941c881bb1e2a02242788b5701c215649c5852b07a6135c2668ced0e3e292204ec4291dbd012e17f8107013a0382003c04b00be1b8c09880070136090c0f78294852f1ad46868684852b3e340124243804a012c14b84f7013e04c4003809b0532129c371805f0d6a1a142008243052a0bfc2b242958d6a1a1467c8da709f2045414a8381064634542b8857789a6002418f43819d524a8c0828346852b1ad409f82948487017c37186b50d0a10042538243039a13f41c085188acb038427d8db50aca2382253c1d30b4a16440e6810c853313dc04f81d30532129c2d28454894f012c02f81310dc6009435a8685080213dc04f851911c213dc04f829703a60c142f384fd0ac9001e012829709ee001c0dc809f0532129a18dc5e109a607dc3118e1309be0c6a08ac023022a344a253c1d3094e027c0e9856511c215dc04f8d3d011115de371858f0b4a04340b281ba8acb305463a883c87034ae447086cd218105863ed800511920582098c1310372018427b809f052e074c14c84a71df10a6627e8304826307fc030800b0262065e7dd81848263074c14b84f7013e018400581ff026207340cb41318cbe072427e85e70b2220fc3ad9181026223f41ca839304b2093c66d8579025611c42378983100a00120cbc1ff001613dc04f829703a6043402c86eb03760c5c030865f0392041c0cb83810b4a0a643c5843f1c3e3c8c4bd8a051bbe40d227bc04b00be074c37181bb09ee00942b281b90aee018400581070afa07fc02c80e11f76061418b84f91dd60e9e663842309ca511429883a71cbd160e1c88b8e8afb264403045779f1a06e42bb81ef00b115de35a855f0f9e06e40e9857701c20164043921922de022489d81848aef1ad42af86850afa264ca1085768afb1ad467c8f950abe3aa402c857106b63e7a2bbc6b51326038c04680bd0a4e13e40fb85508acb13dc01281bb0096017c37185650f9e1ad47c6836f0abe132c67c808b1f2a073c2bac5770aea264a0e7cf8d0d6a50d40e793e500da04d41a445779d5215c42bac08d020602041a445719c260c6c92144cb8f9e1ad42af84cb0d6a1a147c6857126a25284754457181221c7451186aa89970dbc7c686b5073a362422b80810692040c09c8e13282201b4a2984cb19a1159627b829700160c14030810d03a607242f38e7912f625e44bf8ddf12362524330850b03fe40d44f282730c6e02222afc4210d0913de3be81bb0096017c27b81cd0372012c14b81d30112179c387865f0f06072473c8ef912f225fc4468939123618dc0838fb907ca096c12786e10aee0cfa2add05101c11516023865f103a22ec496897923be1a543f687ab086a07ec5d7838b136913de0308831004913b618281b8894f179c18244558efa043214bc297037510b615c856087cb016c3794297852e08941828297030a08943be80250096017c1f281ff021a074c2ca86eb0dda0adc04d82c305820afc3ac81c90dc6179c39f8ddf06563e7c0a48111145215e44a5878a86571ad419543e5852e061415b82c1044a02240e981c9013e1df408686ed0b4a0c142f3873f11ca0dee4608106866b179c39f4297866a043437682f101121d640e981c906f6)) (q (ReplayFast.packedGroup 6 0x24b42b4809f1486151c2ac842f13da40142a981490b650c060db8107000e00a41d18089008e0234048865f0bc21efc37180e10a26222c8c3890d0bb224b404f84df01ce123c11c801f062606e418b80790135092e0838007099a0384125801920a21302125d05109a1051600380290dc60514030870f00521b8c00387bf05364e34086814500c2197c37586ed0bc207241258019055a1d4c04482f50c5a18ec083809b003e0f7c0dc81ff069601e4496897925e2222c52185470f56038421a839513da12fc4c180c90a1614f214dc4ef09b61d22125c06109a2182411dc0e103a3414408341458f7e455c12581b1033e314473188610d0d049635a812482671efc3cf810d03720724099838b271a13bc7e08651198e01b40d2809b098601e438e881d125a25e403092f1148607fc08387ab206a080c0238d052296030c5b5413383721efc0998145063e074400c847d03620f7c328874707f507463df84ef09aa3f041e641458f7e1e7c0868145003213bc7e0864b198e01b404d84c300f21c74496806114ae041c32f888b013e156407041458f7e18640d883df07ba19440d181ff062e1cd408283090136041c8e480e100f2169c0304133837207440998019028a13bc7e041338f7e1e7c08681b107be0f74328864f055e0c5c3a3806d0136041c52b8079013e23bc2ac855f01c248a409987cb1b3a01820e8c7bf03a206c409b8f5c83a31efc00c84ef1f8201b47de862b09861c744e4401f803e0c12084c4f10f7e0c3c18a83c9079608e40e88650803f1b8c0b2810d005206dc13c8007003e0dbc27881650172026c08687bf011207fc084819b04721334328864b034a1564083809f008e0334a5e4239855a0a7c3a7419b86de13c41ce87bf23fa0c541e58fc50a921942084c36f09e2038428185f302124eac092c0610cbe066a084c0b9013602241b784f10f7e08e432881a503620f2c1e781250212334a11cc36f073a1efc0e883c919a6279c0cf82198d6a455a0e8c4f119b21d3c9d79198837b0ab414d874e803f001c01486e302ca09e405c809b073a1efc044801f07be06cc0d881ff037a13d41a4823b047a07440238106837b0e743df83db03fe0f7c0d881b3034a04940de931309e201b411c8349054600840fd83090c761d2c26f86b500c2041c32f8fcd063a03820dec0911caa0a6c18a83490177008405d412583fe0594086839d0f7e14ec00c871d099e136c03082190c960c5408380e720a2011c070811d0ab2207404f8c211fe1007e00380290dc6059413c80b9021a06dc1ce81c9055e0ab4092814914a6007c0f9823f0d0e3e341a4874704323f0418a84cd07e9007e09281b3055a02e41ce81c9037a28841808019026a0d240ba8081003e1a1c3458527094d0c062778fc10bc247cc26684db09ae01840708301033738c408341258172026c04481ff055a0abc1ce87bf00da13c40838047024a07441a484f50336498a0e8c08901020744726868b062a027c20080e7019a13f4898412583e608fc7c6868b0692086420f834281730e743df831706be31cc5d383dd07b60ba40f881ef03620ab411f8349060a008405c4029824a00a4182429989de1304328422383560f72014c12500521152098cded003100a6098809f09fa04941938185000e072437180fd004a1bb42cd81ff0376088c139882705320cac0d8915700510cae0c28131013e13f4376832b18424fd4044809f03920dea195c0070c32088c0dd86eb03921bb44ee8835004a06140988125064e027c27e80fd0b3607fc139882705321b8c0db832b22ae05dc0d683a1103a23bc4bc8107084a038401194150112011c853811d0136039c5ba81038206068a212c4fd0be61eac8958339872e1fe2195c185064e13f42cd81ff039200a6030820500523b2214cc1c90d6a0cac03080291259088e0dd81b70262027c37681850446018432f81ff09fa07240838c571c760b044968c2111820222121c089013e50cc08342238292009400381bb0f7e03f409286e30d6a455c0d8822308da01b2111c1bb000e009407e86e30d6a455c0d8808d0f7e3e3470c8a23083e40dca0a8f7c836f009400387bf01fa0724371870d00161ad48ab874b0e9205dc15784f1098e01b40a48272829f34fc04d4125824a043437586ed044a06e4098809f030a07241c8814f0b36090c4bd822306aa2d544f98c9904e61c5c2fc87f8829f04940868279004a06ec11281b90262061400386e3084a13dc35a9157036e199433386c70d9e1ad41c88b55013e0724371897b12f2239444683410672053c3c2868504e610044f280a90a3d06de0bb81c90eb620fc44a897b05320e441a08339029e06dc13944f7884a06e40c28391044a3c8c0304425824a09e40dd8007004a06e4098809f030a1b8c27d80e1097e1094030800b1f7607fa212c7bf0d6a38648ab81b1206e008c21243fd826e0c7a1f2c55701ce0bf219dc3fd1831049611281b90262027c0c2812500be082c0e6839109fa20fc4bd875b112a1ba437381c905320d0419c814f025206dc4ec4125824a022214cc83f12f60a62092c1b9030a06ec00383910dc61e0c0e68669044a04c404f81c906760494123825b049e370419c928d111e026c43b8bbc86771b8c00381bb004a0a840dc81850262027c0e684fd0932125c6ec8b5485431c3400586b52385) (q (ReplayFast.packedGroup 6 0x2e43cf8279005206cc0d88089003e06e410c814f07464e341e183bf289a13bc98984d50336026c17383ed198d053e28783fb011206943df879f021a01e440e81ff214e041a05cc1730a1e011400387bf0052163c05c84a51b8217342e784fd055e08ac0d286450112056c0a783db062e07fc04d80cd0485053e0d88e1300c2197c044850f073a0e8c1df81b9029e026c9928629198e4ddc60f8c930621053e27e80cd029d08ae00380b91b820abc25284fd0052163c0b987bf07be1f8c1ce938d013606e4195808900c2033432f814fa76e27ba08fc7bf0ea63b1c322824a8173163c0b9850f008a001c3df80290dc609e408680b906561ad48ab938d03620f7c1ee82af062e0c04044809b019a047c07085f31a7e295c5b788e1037210bc4528d9d19b60484451411f83621ad43df81051a26398c68a88610d1902e6086827902e6011400380290dc6041c0a7858f0f7e022408f82a5055e0c04115809b017213e2115c4fd03fe041c02380610cbe0434066819b03720e7489990ff11c2239c0d2883d18ee0f7411582cb0611047e0ff81070112011c28780610f7e02dc066819b03720e741ef81a50c82047c4088820833707fc0668107008e043403c8351103a115205bc09b062e1f8c17381ef22de190405b414f80c2197c2c780e1053e066c18e870d0e66222c4968c21029e0e740dc905100f2127c2568cc70135053e3df83db01120c5c0a7431d8f7e130c8288301893e12b4036429f8f7e13c42778645271a0f7c157829f00d9066e03080e1087613ec32f858f0f7e1d4c3a482ad0e1a222c49689331842219c6da85410802039c3468c1f03360dec14fd0510959066e9c6831482e7001c01486e303360a7c0ff800b1c7204341a581070112011c0b9836106e206e404d8079084a20744bc839522961eaa0b9c50f02e6022403081ff020e002c71c810d0b1e0d2c036849f06020c246f1809b070e03348fe913303f623845dc92f0861313f402381c9062e026c0669133115643fc47088eb057a0aec5dc88252502290c08d817b16d50c06044810d069607541808309062e026c06688b522650c2627e8309073a13e2184c1ff020e0224023850f0f7e0fec1f080cd034a43fa180c2ad07920edc60f930323fa0e1a14fc0071c7209e43718308833700a4180850f008a001c3df86e3063a11b40cd8993074a06c4082865118a2398c68984f110c2110a0cdc46d000e1efc01486e303360e8c1db944c833711b40148301000e1efc371819b0e921d2c27782ad079200d601a801883371b8c00380290a1e0c0418e83fb0592002c236834b0f7e4ee41e682ad053e33640cd80891e2a06e4066810d05720b5c03c8873084a25e442682f327790f360228029000e1b8c00c801f079911b618e834b0a1e011400380290dc61ad40ff81070112007c02381b9079a4e341fd82b9019a34ac43d8c9d08ab429c08d817b084b07fc15c8d2b10f224f45c580610cbe041c1a184fd0a0213fc2a39281001605821fdc7bf01360c5c17a8de3260608e460f43cd83720224030865f06961efc2778fc10ca20c841e583cf061e4c4c7de84d5063e13f41a1809b06ea13e21a1c0cd0a790c7602280070dc609e402f836506ea0f140dc809b03620c8404482eb019a384c083806102e22742180c50f008a001c18084ef04ca1b8c0038301011e0c74070832b00c2002c1a1437b8f7e3b1c157806d093e17cc8c38106868713ec083888b122624b424f836f243206e4797809a8657001c27787bf0dc61c7416f87490d6a09e218ec20b0cbe086403043018a1e011400386e3028a082c32f806106020c260b986b51f1a16d49d643018d6a1efc8ab82a183620a720a2c0e1054213ec0a242a1800e027c150837524320dcc1b882790b8e1172150c09f060206e4371800701c2026c15085c923b209e44de829a8543026c04f830103721b8c0038029008a03841508f1504f20a6c35a8f8d08ae09bc0f942a1a71a1efc278928b0ca20bac15081b11c250c06003836f0b8e007a150d38d0f7e0bac61b8c850e4e13c41e2823907960c3214dc00b00c2043403c8107125a222a0a2c50f01c2011401480070dc6051404d837505ea486413c810d036e09943df849f095217cc70c812519b21d241568726828b03841a580070dc605140dc836f06ca09e408681b70112007c066858f093e12a469f85f311d6049443e949b0d1905161a582b9276e21cc6958088808b001c01486e3028a09e4105804484974e341ef40458f7e092c26683a3055a0a6c78a84f10ea64eac022424b81121df40dc81cd00be1efc070850304964e3428981ff0362322c04d82b9276e078443982d5124a0d2c6c2809e84971df40dc87bf09de136c16f81ff251a1e7c04d834b276e07849cc4145800e00a43718145049604263df84cd07460ab414d8f150f3e13c408482390a920c341e58fc4853718c43cc83de84971efc0e680e10a060a842f0812523860a6c3428687271a144c9a881b1277236744b94145800e04340a286b500c207fc1258301097e00a408385e10f7e1b8c18e823905ea18b4184431d805204340a286b500c207fc1258301000e12fc08383a30112011c2f0930301360c242c7831d013e033427e851b24c223aa18ec4bf055613e2184c09b036e022432f86eb0dda001c0e4801f03720d4403c82b914ae) (ReplayFast.packedGroup 6 0x2ba41d784290dea36140a781cd03760e0e3b18955182a0e0c9eb4429837610a420081cd02021df454b8ae50cb24a740f08a8327523dc2214c1010b9214c456f80bf039a1d8c4aa898b182a255c651850314c217cc04982d315b62b9465a828b152e23d41d843af95d21df41d7847d03750ebe3d985c9020228bc2ac8429094e1bd43cf816f075e382c43785b701bf13bc06f44a78ab2172429587b308ca0fe49c5447da3d61d8c4aa8c1520fa07321bfc7070e490dae16387cc8203129c0808edf0ba20dfc242836b037607343b1895512be305464e891b26ea2b945308ae3158a196462a85e7184a18dc38a847c894f040476f85d106fe0dac0dd8ae90f66073421485590ec6255460a898b20fa2b9456d8a61158a2b7c1c9850305a6129a254c2c706622e74238846f195d129e0498e9d1c9e10cc1d844a5966e2b545388abf16320afc32c8b568947302c33d411395c6179c9eb4101839a06ec3be811302021d9c4aa895f182a327448d937515ca2b6c5308ae3158a309432c85e718aa1c547dc863708fb27b43748a7d03be368a20ec4a30839044e0898ae888db28843fe437f9dbe0dac37f842306fe14c2089c7b31b0a044c37e841b994e1bec06e87e708360bb222ec479010d0c762fd831c88af002c840806088ab062c8d0444584262002221c08f1d7d0d0e0228005086e08cc1a1892c886f40d4002442d808a072436c84b90db5046604f84fd008a072441d883f230224f447e83950db604642ce894c87a706142b381b8868724e40a04269813e34a40834125808a163c25285c9013e13f4092805f020e0a0c6928d20828b1d4c15781ba824b04940a280611b821bf42db86b504d209bc08f81ba824b05140308dc10dfa17243d983430b6e1ad470c81ed024a0c8c75443438efa089425285c9013e13f4022805f0416059641e891f1a42041a0a2c68f012302440dd40b78d1645a417640918f66018438780450cbe07240448107028a163c25285c90b9a370471c809f055e13f4694805f0efa06e404885f1122624ec070883f044a0ae405b41458f664d040a28165194e1bec1bc81b3085a026c3be82250fc60bd418b82ad1f823bac26681f882cb4a340b2809b057206e20a2c10701121ecc387865f028a1df437a81cd03723c54946879f09e2026c1a581ff11f2160c070818502120f4c2ac809f09fa0d0a0a2c437028a05c404f4145886e041c02f870f008a197c0e4877d039a06e40a288f90a16142429580e1080236444ff842f0872247c2a78c15177217843f687ab03fe0e544c14437820e017c38780450cbe428465f80e1080217941414425808a041c02f809f05064d0c69043fb86be0d2427a8304879b35f4034847e8793166c51f830a83f301b417480c103f10f0e36f86db0e2a11ca1dcc59b13410e5e9e4870484130e5c38d820910550ede6e98b4b1ae50bce49e884d0db21b6c17984bd0462200a1c3d02f06090dee03c91bc8657179c0e6431d886e150a189c36106c6400a03ac955182a179c2ca8074808b01140124309810e3e5c84b823720050b2e3e888d285633d2c049429f8b1e43cc2524035a41e00d214dc6b324e2367c7898cfc84971564802848120c6153c8e5844f09de1932121c439020d083e25f8607099a18242ac90050a56418c67693d1041e13e451581ef1d7508ae3e580e0813b181c3d9879f0ab214ac6768a2f02de15643d98553013a16ca0dbc0e116c23784445419b9c2646c400c84ef24be1d320b9c6b51c26514c8d89351088e48920a7c6b50f9e157c7c6826f075e01b438094a11b1248fc15880191c2613bc3a641378032384c78941258d6a347c7c640b99c822932048c09f12f625e44728f2f0a36026c05f8edf0889011600381ba80531ad44c9401f889e33b48e2852f03e2372a003c029000e1b8c02280b9013e007c2e48279021a024409981b7024904ce2e585c7198e15642a890a5090216cc10c8fd4824b001c05c809f003e476415780290b9209e42e5848f0dc6038428185f3024a047c1378baa8123001c05c809f003e4764083848f008a1efc37184ef0656130c03084d9214a156a00fc0b9013e011400380290dc6022400f813701220e8c9c683b9078613bc6c2931304f21c3426a8823026502460038137036206cc3df80b9013e0114083809126820bac0e68e1316e601840a2c5590ab50246003813703621efc05c809f008a1b8c13c8219012215642a7864b20c613bc2274091828a1b8c0038279026e06c410c80610cbe1efc00f81b9005203840488019055a0f6c14d83170135024607081450dc6001c13c813703620864030865f0172027c00f81b90052024414d809b062e4bac8b78c1f03de3bfc18941458dc6001c13c81370362043410c80610cbe06cc05c809f008a1efc00f81b9020e0f3c0a2864b2626156438680e1111624b403c809b24320dc422e41458dc6001c13c813703620864030865f0172027c02284ef0c9205148318850826f02e404f8045000e1efc00f80290dc6194432783c505ea13bc2ac8279021a4e340db8137028a197c03086b51f1a115c43041378f7e1944277938d09e202241ef82ad026502e602280070f7e00a4371850f02e602e43cf810d029e194417a84f109de026c9c683df055e0ab403680190112007c14e81b9020a295c09b81a2829f05cc37180070f7e)))) (q (q (ReplayFast.packedGroup 6 0x1df48db80db039a0bc416a821a87cf19640f089bb12ae25746548ca318ee19d42a18d070dce0d3c57a8a6b06871fd4023887121250b563c1921d0bce2b444d18a7b25f21d8432c893112ae255486c87170e2a1b2465188cb182a1b9c62a835d00a61d640c1858081b7026c02f820b0ad2074c0e685850ac2179c04e800703fe036c347853503fe078404e80070392041c33a891f124e24a460a8ba1066e1f9443e82d50e2a02240238f31212621a443588b11402138c1f342d585721eac36d832905a9036e15c80610016379448f8c1517722e8441e87ab25aa036c2858509072a0d0a2c2c561039a03842818569013a07fc0f08007276e364a2b1c5e918fe1d8c2178d58865b02741ba832c83b702741a58c3705aa12140ed85628aff2cac55d8c2f15a115f604583de8ad3013401245679566006c52e454da2ce397a2a0c421027514de333834c86d30394699847506cb4e3401a40a7988e029c4fa404d951a29c404e804d1da60c5c31481d5264a02fc5ed8afa865705dc02942cd95720da4535404d809a1df43b08955182a4fc41958b2e805b3d9c2f0802c82e32c5c281920482d327e433940fb8cb214f429b8cbe809b05c407d81cd0efa05a4166804d16162cf456a8aa709fa0ae46f742cd81f61df42c540b5857e13f409580eb018a02d207dc171039a1df40b480fb009a18644e38b0b15aa2a9c57d8a8d14e213f43b280cd1bae011c4ab895f0b3216746518c9d1402428c85340fb859a05a40e6877d16162afc56a8afb09fa0afc546876512ae25744aa88cb119a33ec60a8b59072232ec7c080e7012a08040fd82bf0a6a18641b287ab0e1a1b4c3598581085e04a4095825d01f50d9630c85e10bf2155c217825d14e10b360b881cd0efa05a41538b0b059a013455389c716322b545468c39057217cc6108ca3111a232c7978e1d09b63cc41dd866714222774518846f0dae27d41a0404d813a1edc1ba8629062e07c479b81b300990b360b481cd054e07343be8b190fd22b5214fcf8101d601da0b8cb370a8205a45858659053e05c41b2429f813a07349928629062e13f405f81d5059a20f448f88e10cea0a7c371928c8a933084654809d06ea23349d282e70b1e0754793928c8a832cdc55f81691616073427e877d268e2b521b2cb0b154e0d942c78dd714e1129654d84fb15390d9604e87b70cb23c7415c8ad50ec22a341b2895703c21e7c6548f26854f13f475c427199ae3c6a0b4c09d0f6e172413882a70ab205a480187d327010a9e04e82710f6e04b40e6877d054d0dfe0238d05023606b407687d4854f2b5458c8aa714e22bec2f9850305723dc43b286650cce255460a898b012644ac1d8871707261eaa138c2a70efa09c42ac837f0ab228bc2e4809d251a18a406e803728dd0dfe59b8ad5154e196415c8a8d0ec222dc4ab427184e207343be8b3715aa2c64553865905723dc2138c2a7039a02742e4928d0c5209c41bf8b1915f6414459e437f813a0c5c314805d1cb10a9e2e4809d0f6e0a9c2ac852b06fe108c0b487d31e290dfe15384a506fd14de3718f0c86ff2a9c04e87b70b921df471285590a5628bc05f837f0eca1e7c4ab834b16ed146e22f85591a4512962e482a70ab214ac200809d251a1b8c20bcb95166d0a9e0e6809d0f6e1df4153812d1c4a2afc56a8b1914e20e44614412d825a0272153c1cd0efa2afc56a8391094909fe9e086da81430ed405082d8829b19644ab89551842232c466898b1c9e0a9c28c851b0af615e41638e9b0a9a10440a68129148e1ba417087131419027604e81ba8227168c29b409d839a2ba413f86f5082e027456e85410b221d7c27e895712aa308460a851919ca044a25dc7630976255213fc27f0375150e32c86e90a9109fe3af81cd0a86105c04e895712aa257c61088cb182a246c1458add15c62b9413f83bb1f62188c19783f28acb257c48d8957184216447d893008a93077c33a4543839a179c2a0c41715c50b3e51282ce805b25545ac8f8101ce0be2015c02f005600b48b8899a8a770cf44cd4523990e26ca20bc4170375147e206840501722762283cd710e463d9450289d88a0b1b8c653867302920e22267c1e109fa19643b28f1d12ae0aec15e8ca918421c8c33b84db0711105e57484cf082e2b9c0e6809d15ba13f43be8ac5134e29f456d876509ef1c3c4ab895d12aa25245c58c15058a0b1c9408a4316d60e545b644178efa1bd404e85b71c32105c0ea8401039a2b745628a9709fa0ae45308ffd019a42b227ac765233a255c2c78ca3210a1e7a254c95712aa24e44668c151c9e1eac1c983950951136e27e859d263913562608726899f073430c809d0eca255c4ae895f1952308467d8c9d26ea2b745728adb14fa298427e82a70822348428e80150dd212f6065866a897730545ac94b30e520bea25cc5990769129e32c8b0688fb17cc7b3446589fa4d1a220c5f7097615e20dfc18b037d10a625f854e87f303bc4f040a7931613ec65a8fdd289e393c05343ef89a20062153c4fd054d0f5e2ce9294875f11049cd407b857601ea080d23f1c2502763be8101013a4cea006c00d07de05420a7c059037102761d785c915d21ecc0a78a2f0ab212041eb91cb0dea00a404e864e87af06ec2e4814f0ab214ac57483af090228bc3d9846523960fe432a864f09de178409b83d6829f) (ReplayFast.packedGroup 6 0x296c08c8a931c4a2a64023876502523c7208cc04b14b61df454a81cd031a2a742818118831b29dc04e804d14b617243db85590a56100409686e3194e19cc0d989270caa0cdc6cd8a98825b172404e85590a5640149a087b70f3e3c541bc805116e621bc1e583210c0e275c6764119933617cc3b08f1d12aa12a4162898b0e2e1c5474d8efb076210cc54c405580aa017c10581cd013e026c27e81ff0ac2078415c93b710e62494044405580aa0732085c6590eca255c6548ca31762141c79740ef811600640d883dc81d3078432c8ca91946150c33b8d0705b2103c1a78ccd2789015602a8a891502196427e88071691015602a8a6514b6133c536405580961df430c8055137e2a8c5838ad100030ae406684fd1bae1d942ce859912ae257c6108ca31f86327428e8f3105b228041d688350fee000407481ad214d015602586190ec2255c4ae8ca91842328c67d85430056015454d8a9909fa35c4208804708c612f428e40558ec2255c654854312ba31dc651865903c2133c02a867715de353c207834280ab1d844ab8ca90a86257463b8ca30cb21e0c26781e10cee2bbc33a922d1dc6103c203827b05520d7403d886c80970154085809d009604b43da85688097073408c820b00be011404e805506ea012c0c281ff0efa08940dc808903a6041c07785e7197e20fc41d875b11fa2e04444818d0cea3e042078407025703ac4c740ef872204ac0e4810701de150c117891f174221342ae86de82571c542378cbb24e61b62077c0470256214c44080ee8257011c284850b1952223433a89ff03aa076420782ed0f9a28c405f834110fe08c41fc41298722255c4ae8955195231dc60a8b590a8632ec077411980961df408c40ef8a12142c15f812905f60bf410081fd01de11b2094c38f071a28d452092db0f99046608c81290bce04ac7b38a7a8257179c7b385e713462b4452f8761184a0e6c4ab895f182e1c5c654891b07321fe42a18637158e3ee44ec41298bce267c53c8abb155a29743b0865912ae257c1cd8c171952246c2a1863713da1b9ca21867282332cac4dd8a8715722b3c53582bf07221d949a38955182a2d6465d809521ca08040fe846c8217073408580250216012c3be82250372074c2f381190252027402a83750f6a1bd414b879e8253042c105805f0216027c0e981ff009606140e481cd0efa164427e85e7044a06e41e9883f10761c5c38a88fd077606344a685790af611c40958129000a263c0fe81ca85ab3394545410b85aa012c02a877d039a0b841f385e71ece268c08543e7813a01343da83750dea1e7c3be8271052f0a5c68a8e1885c3027402687b506ea1bd43cf858f039a2ae455984fd184a23b438784011c322af216ac04b0efa073416a857f0ec2255460a82e10bce305c4f98cab134602a2170cb0508ca2b3a16acab915762acc2f3859109fa1d7c6128c2d065e1c5426388cf0ac9015602a877d029d036e5498a77152a4f3c55240558096013402a809d0efa036c4188271039a16048db4271950e2ae456793cf1659036e3be80db236d086e6f78ad281b7036c3be81cd0096487429d810b81522b2206dc04d00aa1bd43be804b1c4a07345438ab915422c1456784fd1bde2cb470c8401187213f46108ca327ea3f0c28e85191e6212e202ac04b039a1df42bf91b70efa036c0e68e250f06179c90e853b0ec64be432c895712be4a746d18ca31236015206dc77d16562a1c5508acf07ce1d82054c5e70ec6255460a87a30e2a0a2c62a89571196164427e92170b12336c2bc832f27ea02a42388cae80ab510c1ae404b813a15a43da804b06ea0c5c06d8055013e074c085809d039a001c105805f188a041a0e8cb13165a414457a4123813a0c5c31483750f6a4c0c1ed82af234901562b4804b013a0c5c06d83750f6a0154085c6f502161e7a06dc09d06ea1ed47758d3480ab02742b4804b0f6a0c5c31481cd00aa036c7218c1f26060e2c60b4055813a0c5c314805508c209c206dc569013a1ed402581cd160a13f45958659062e1df456789bb264a0dd460e80ad19264ddc3b281491e2e2fac170404b8ad2027406d81cd05aa086c070804b10620744030404b8ad2036c0e682d50436038428182ff01361bd43be81b90572074c04f859100963864200853f257236d409183950726199433388e1114a336c220812b0009012e16a81cd0436026c3be81b90572018432f804a843702742b480db0efa0b540dc809b03a607fc00381cd043620c4030800b020e02240e485e70a8a197c216850b1e5d10b632f85e70392151465189391a9e1b6c119842c84370b540e9856901b607342f3809b0efa06e415c821b02330184005865f02310b563be91b70ad2036c16a84f5013a1df40e6858b0ad2036c16a84f50efa161435a921d1596158c564458589ea1df42c081cc89eb02743da86f50efa07345898acf15424d9c2818def165a20c42db8e19160a075420084f485ab1df48db82d50ad2027406d877d039a16142c5c8310b0116163be81cd0436160690e925d18490b5604e856901b61df49b38acf150e26ec0e682d5106230745968af509c7197c6f787650a1614244ae89551716305481a86952502151c3e68b6b13ea2db216ac77d26ce073458284fd043637bc596421b813a1ed401485b7074a041473181f310c2019c77082f881b7)) (q (ReplayFast.packedGroup 6 0x41c04d81d303fe2de40444033816a00e4026803316764a7c01e4033809a0284019876312ae30846518c6f184e01cc654802b01f501ce3ab8072806701343b189570066028601c8aab15422a642d28763146610444ba89570dde35043aa850109fe30846d5852102b2263c53b403d8ec600f44ab40738eaa197432d80730141048e1ab81e312c5047e1ac85af019e22aa08cc1e103fd042e2fe8bed030e3982084c34b01dd03ee3b2895717621d7c4ab8c6f184e32a47f4903d13b228145a482bd07124db460640db81b61d7a05ac0b5153500ce01c8ca3184232a459d8aff1e9e2ec401c8a91269600cc4178bb72022456c711849904b60ed2076c76312aa262c60a91a3115d036e0558956809b0134022804d0112027c04d80cd007204341e48305051d02d601c8b0f01fa2c1c25390d91501013601c8619016a01344d78b07161e02de3b18a5512ad013601c804d167629b407e80cd21d60f24037404d816e03f4026820714c5013607e876312d2255c4af835706b231bc64e88d900764dd402689d8816f00e44e78a75019a1d94085895715b230841858304816b2a6c54c875f12ae32a401c8aa3155603f49528d3a813b0d8c2be404d8ec6255c6518c21019a23d4502851d0a2a0132048c03915d901be1828ad0809b2d2497282bb057a0e22025c5b5103100e62b4809d009a0dd402580390dea4a346e081f1016d013604e804b00720134048806f0ad102460258039009a17245b8404d8ad2012c04e8039009a024409285b70d6a4d0407694a103e5015635a817c809b027402587b700721df402a8e250dea07340d580fb0f3e3c5402680ed016a2b2427e821a816b027402587b700721bd402a81ab01f61e7c1a5877d1c4a073406d8a771502296427e80cd016903ee01c86f5013a012c3db877d1c7237041cf82af036219141ed91ad0765036e04e804b0f6e00e43be80551c4a1bd40e686690c321e7c78a804d01da036c0ad84fd1bde29bc4e1800081db012c04e80390dea3c5427887b70f3e1ad49d58753099a0f3c1e240558072012c04e86f5039a1edc3be8055152a2b2453d8a5f158e13f406687651bae255c2c7859d0b323084651879f0a3a0d2c20282dd08b60eb202ac0390096027437a81cd0f6e1df402a8a7715024ea452c84fd019a02d41a58c3d0f3d02d629e8f070cbe0b5202ac0390096027437a80550b1e38e46e08247055e047c35a876512be32749ba81cd016a1d6427e8aef161245ec27140b58eca257c64e937512aa255c0e680b5153213dc55240b585724edc6f7828d15f1015601c804b013a1bd40e687b70f3e3c541a5804d02120f141e581b1064200a418682eb03f61c343b2895712ba328c5c592f1154a2c2453782b91a55013627880c104ca3f140d883cf275e144a01cc039004a012c02a81cd0072082c022805f0efa03b407d809f044a13f40b24039809601540e6804d0efa03b401c8b0715a229b405a8abb01f7046407d40b5951213f44df82bf07221d944ab895527ea02d47e18c1516b21f4465d809521ca08043fe40fb813a4a3417793410c520c5c0918f1b234a2002076c09d06ea17246c29341083500e60258055009a1df40e680fb01da00e45408a7b08ca29e2076c09d0232048c177928c8073012c02a804d013a1df40e680ed1592268c52f865909fa1d844ab8ca9184215242a18317155a4fd48a0801b0a0a00e2076c04b00aa01340e680ed0b1e370408c82470ec204b427e89af14ca2acc843812882b72acc9e78b08825b1d844aa8e4f0ec2257c64e937512ae308478e9347058e159a076c04b00aa013407d809d039a4a3437182ef02461d84076895712aa1d5427e8ca916b219d44d78a65156604a410f809481db01540268ca702921b8c3b0895712aa32a40764123813a0dd409182f5074613340ad40fb81f601540e682a7013a1df45408a7b14b22a0c32c85f31ac229e418b832d14fd03ee0258055009a1df40e6876112aa262c07d858f023204b40c6caad14be2b2c0a6c0f3012504b63b0895f193a4dd41538f1d054e0afc4b08ab30be6053208cc5cf013a048c992831705ea4e349bb916725fa0b7c38e916a81f7012c02a809d009a1d844aa898b12ae073415387b70efa4a3465381b3053a178407d8ac926e2196418b854881f701340258055013a4a3465381490dc61d844ab8ca912aa073415380ed9c9e3c7404e8757057e0b1c33a867303aa077c1c486291565015602a80ed0136017c105804b0b921df40dc82b903fe078402281cd01f6140c0709005017e231207dc2b90eb64edc43e891f05b2212433c40ed809601542e4804d01f62a2453680ed0ab204b4295840115ee4e2c3b2842f117d03b63b280fb15461df456882b9039a2c5428185f314da2a244df895712aa328c4658fc31e5e262c7988d4f0cce3bec07681110fa215e43f88491092a070457b40fb80aa0274025804d039a1edc2e4877d023206348028559025a02fc2958e250802072c4cb8a7b14b203ec61c86591952328c33987231a9e1b8c0ed879e8397078416c88791702457a0c6c11900aa07343be818d15064ea47a9412d813a17243db8559025a329c3cb81b31a32195426687410fb906360f0809d00961edc2e486590ec2255c6548ca30cee19d420086e30a621e7c05f834b1b85046602a81cd0efa266c53b92a5152a) (q (ReplayFast.packedGroup 6 0x1c340da81e31d02178a0dac1db040e1ad467c91c928a63e542178cd1248e1a242008fbf04f503d69fa80f4830f002402c830503990026004814f80ea1d8a004c30500120164007815f0d6a46dc56482d513461d8c519895f039601d4371814f12360c6c078c029020a0be2004c00f02be1ad43e7876312ae31bc004836f060a39fc37184cb0abe3e3467c808b1f2a073c1d840758b2a257c64e8c9b0bce01d4197908904a21cfa004c00f02be01643b1895f123625544c58c1512ba31dc4ab8c6f0d6a29ec8db89a3158e3ab40a782f1036a237c07889dd10d60024a0c8acb1e2209445f6828b03f644740c390491d62189a004c6b5005238bc08a810509a6398c2a88fb50012149c05e414f92ae01e40a78aac8673255460a895d17160334136c29314b104a60948a8084cf095403c8ac883c330842cd8d3f0155072e56481cd021e2b2a0dfc9ed1c3d057e0af81bb02be01640dc81d3021a001c19c414f92ae25546378c151d5a053a0afc059037e0a345508aa5152a4d943b0815f0cbe30447db41bf80b206fc10d821f03b61d8c4ae89551716305450f8e3b006506fe0df8b2d02522a1a0dfc76302a2057c4ab895518de305419e81bf1cf20c120dfcead157a053e46f81b5029e27620afc2f10ec60c14078c955182a179c2ca80f082a329ec56981298ec225745c583bd12a9048e057819513b9046627084e500d900ce70f8e77037e1fb2007c00f006606ea088c26706c209b431881ca80fb0d2465c90048067003c03e80e10066143c007809b039204a430c805f021a29544bc80450246082c08c85f30a0645445b0828b0e2a057c0ff81e11302258c80d891f06b20aec15e88a50222054208cc00f00be011427681190135057e04d810d06a232340af81fe80fb003c01280330a1e003c04d81c90252186402f810d14aa214c0228123070e01f40ff81e11302041c4b18b8106b225bc47180890b3e0d0a03ec7bf0066156424784bf085201f40cc43878a1e026c0e48619021a29544bc892d0ab201844b58a42823304341a8811912c50ce60058386841f131c76087f8829f3a943f787a30f4a17b419c4129801e074c022814f001e026c02f810d025225b4491898103fd04a600781290219053e007814e807300e410743b5807215c21d9c039285d0ec601c8574863700e418d43ad807210621cfc03909f10e3e01c84e8802700e4009434580720d121c6c03920710de601c858686eb00e444d436d8072104a1aec0391f0d0c2e01c830a869f00e47a74341807226720d7c039035d05ae01c816a865b00e4a2043218072451a186c03925c10bf601c8ff284f300e413c42ef80724ada175c03913590b8601c902c85bf00e41b642dd80724bd216ac03927610b4601c9266858b00e438442a98072273a0abc03902ad04fe01c813e851f00e4561410d80720432146c039155509ee01c8a7484ab00e4587421f80722d0210dc0391665081e01c8afe83c700e458e41df80722cea0edc0391521073601c8ad883970d240d1c8750aa105f63b0893116be255c2b590bc81bf123c3df855901bd056e37785a916bd05562d5803a825b1bc43c482570ce9042e3b08955182a25745c5895702160d54739410b98de3d3432b912d22262f0c4f6899881bf12fc07480df0c9503a62ac84288193511c03640b78876042c12e8a5a816b2d6460a839118a61e9a037c7630057255c03c8ac4801f04b405a800f00722cec0eb806e801f00ac02c812d016a02dc019876312ae31bc07e87870b1e328c06484a31b4610043ab800e81930c1480f40b78072016405a8a912696055401c876112ba31dc4ab8ca31952273c373835d15fe456c01c89cf00f621b453a80471dc60954849402b805602d203ec64b0c9e112427881b3084e16cc299402b8066143c03e876112ae32a4651802b0c3202da03ec0390ec2255c6548ca30056257c64e895512ba31dc548934b15fe456c0648a7508323b8ca3c807d082a20bc49087d1081e094c3f8407d9dc6095403e80e8819300e40648a751b86011c708412d816a04b40ad803915122cec4df876116be255c4ae895512be16542cf85a118de31dc60a8c9d0f120d5c57b87f513ba21c441a90e114da011c68282d1212505964c58c150a0603ec22a915082b700e407e8b3a825b02d4019812d02b6143c3b08b5f12ae1654654904114a9056e01c812d02ab51041e0412d816a00cc07e80390ec2255c6548ca300564d2c09640f181e23152096c03915221d844ae8c7712ae25540968aff02aa03a412a8ee314e9055601c895f193a255c65180c905ba05546828a74819300e40648a74825b00e4548849709262bfc0e08a7481d300e46518ca90a1e1fd43f8865910e2424c57f915b008e01ec1ae80e9107902760d9809c80e7011c03940fb982a131c5b040b580721d844ab8c6f155603ec55091b7016a04a673f830481f700e453b876112ba33ec63b895718de32a4551899b155600cc2878619016a2d7c3c4815d153203ec0928a5b025219ec771840f04a6241a094c15d04ae19bc5ef8fd0824b057433a92bd04ae241a07dc0391532057430c876112ba31dc4cd8aab0b3e296c0238da900e503561568018816b00e407e8aaa814300240d1407392be32744aa8c1513ba1fc441a880f21c20352026c3ab12ad00f601c8b4480670134019809f00be) (ReplayFast.packedGroup 6 0xae182805901360434007802b0d6a00240dc82b906a2030c0bb81070142163c24784ad013e1c1408080e1203a13ec06380cf037604340dc835105720724003878f12da259c4728fe1107e21348cb853682030c0408680791102045431f863d0289028600480c309a201640158089014204040158059021a026c0dc80791102022400480c30142038485d8185001e06ec26886b50f7e06c41d28f110c9e084c7da88610842149c91f8baa81431344086809b037201e444083510572003c35a81150ab2027c06682d7037621cc3df80a10362213432881851cce13c41c8812107ca521418f41158902066461a8184820306ec3df82a0818701640dc800f00561ad400480c3095a1c148ab81ba818700ac7098059021a026c03c8881001e1ad4004808900e206148d88019021a026c03c8881001e1ad42778cf90982038485d81850d5609143548213063e111c09d8cd103e62eaa038c9d301290166182805880df1efc35a8e1300de06cc038406f8f7e1ad4709806f00e31c143a4874b09e24d22037c7bf095a0d8c14c813080b300ac004805900de2a5c54e8a95001e1ad43df8a5b0ec6255c4ae8955184231bc63b8b5921762a4c53b807115323c440fd82131fae48b47da82a503aa10846658bab01b2040435440719316305414680af153a266c54d84a5251e311c86d91a3115e27b47a8406f801e186429a8a5b0ec6255460a8b5900de028454b406f952a3894549839121d213aa02cc009005601640488009005601bc02cc619022a01c415481e3039a016412a8341040e09ec0ed80cd05721d944ab895512be375c6518e1d131632744a99015132a0dfa02cc765001e09ec103848f03c61ad44ae895518ee2d6485d828f1e22076c0fd8213245a3f5c7da81d5054a10845d581b301b204ec685805880e330e40078115194601e46038ac715961d8c4aa8b59131601c47128aad1c3a29ec52f9397063a48bc061816280e3257463b8ac70f7e1ad453d8f1103f6084c7da8a5f08023f5c91681c1054a075426f8f8d17561d4437181b30e1a01c208ac00f023e073405082d1001e02841478765040e12fc30c895d12aa33ec60a8b591f02025407381fb0aae4724217870d1c26076c13d87ab02ee011c10084b71479028635a8cf9097e00a49c681150362041473180a0823f30e400786190d6a1efc08f816118de328c03c88d911be447c6038ac70fb21d8c41c895512be305464e90e114f6429c52f416184ce30e208fc4bf091e1564802905b0332193c9fc81b31bfd00ae182802a814b197c8968032805700ac00480a5021a072404d8061013e06e415c807911de24b44bc81bb020e058407084fb087644ac08f80070016197c34f827f107a0a0411788e11726465c4ee4161821a026c0dc807912f20d4415c809f00c2186429a80070016197c0b087ab0112033416b887905e621ca0b0c10d06a20ae40e48393072a022406682d70a7a21e4439887709fe140449e884d12da058436d86d90f1e119c11985af0699057e03c897911020ae41c8837b222e3a9c5e840a5805600240af80a5051a087c12a820703c60d040e6838d0eca255c4ae89551842328c67d8c1513163dd47b293c3225617f40e682a9219627840ed8f3113b9029630c876312ae25744aa8c2118de223467d8b8b182a262c052899b15362a9454a8a9d094a2a6486d90cb251e10ec5f291a318261fcc4f087db01da071c41688d506a60604273896908b2093c202836b067d057e29a80090c32057c5528a9515324d9432f88290ebe10e44aa8c150269057e01580df0552087c12a8207039a0b8432f876512ae25744aa895f1e5e2e2c60a8c9d09fe140434b8c0903b6260c1ca827b0f5605fc853413592621e9486583951005037e3b1895712ba255403c8b8b182a02de569829314f500ae05b81bb060a02dc3b18a970056024205bc00901be0c1405b81b9021a026c030810701c201e421d892d148502de00480df016e03c610f838d0eca25745c58a42816f002406f86190ec625744aa8cfb182a0c140528aa5152a2a7454c8a772196019405b40a58ec6255c4ae807917162b4c5638acb24ba37d202cc7bf05324e341f04009801206ec052800900b2027c27e81d30bce04342ca809b000e03c46c0902f2462430c15d82bd12ce1c5438b897908e2001445287a70306336a078c4fd0bce0434003902f07721b4c861405980120294007815f03761f3c0e985e7021a165404d80590372001c1b7902f24621c3438a8717122e25e43d380f101c217fc82282b700a503c61c587cf0d6a33e44e691c909e6334403680f113620d2409c813527c903c6178832b00510296004805909d900260048ae3001202440a7805900120c14562400982be003c0048aa1043626ec0c381b5160a03c40528b1303c2255a078c763160a13f410d859b1376255c4aa8c6f182a2d648e380f904e622a40e785e101e22ae20dac009001e057c0c38a871376086c55086b50ec6255c4ae895518de31dc60a8b5901f2237c0e581cf02ca2ae458981b519f234cc21083cc839f0f5474f84c719421fe20e5c27313b2167c3c341b595ea1ad40148a6b24ca011c0fd8213044e0d6c0ea8baa809b166c27e8763009a34ba0c3c00904362a843b1895700f20c1456740098012061c2f3800f02be1ad43b1895d12aa33ec60a898b0f46))))) (q (q (q (ReplayFast.packedGroup 6 0x1c14064408190122d845aa8aca80fb06c404787bf0f9e1ad4788839f0426391c2658fb50e5e4d44354407980121efc007801d0f9e000435a807b06de132c38285cb036637b403c80190e824f6c7e0407b873e00aa026c089037203842628184803f0b441904001800206ec0078009003a00ac000801f152e1d8c4ab895f193a4dd408f8090803f1ad43e7855920b6007c04686090aa206740c891c1009a02040f691d90e0201b41cf816f00f9013635a8f8d025e1cf200fc6b50ab2416c67c8e1300322e7c9f2839f003e1c1437c80d90e01007e35a93a1278e1aac1488f8d0e9a07cc137864300f90006007801d0d6a33e401580090f7e007c026808d03621824000809f0112043404d859b14ae03340dc913301162394689896d00f601140d581090f1d0006004802b003a003c00f800113360a3454c8a9b0b3613f43b18d2f1a82255c4aa8159184231bc0558519232e1e1c514825b0a3e199c4604001801e013430481b1011a007c3df86b519f200040458d13090601ec0d580ef06960d8c1b784f1206e028438288e881433504098407b820a398c0814001801e007c30c866901420aa40e6825504f600040ed404d803e1efc35a8cf900324a8c9f2849d06463ed200fc7bf0d6a33e43e7801f1c2600640148b9f0d560ab414881ab02d5007e2ac87bf0d6a06c4304864f0aa24764097819d2871007602681bb0056013400e81070ab6018200ec04d013600ac00f809f01120334086913311c22e8427e806103920114005865f1b0e20f436c835706b20aec00e401f801e0024015801f0f7e0134030809b039204342ac8313008a002c32f81330b1e172c8ec813d0e0a0abc03c863100f624b4063407b848e197c6378ca312721e3c0a086d906b208b4235847104ea1fc403d81d50d02374416c41338ab20c4c02887bf137214ac00c808b08460ab404e8e1500f9047e08f8adc822b04141d4830e814b04543b282f112ba25545c58c150149045653e911b155d01360268ae7009a007c3b0832712ba25545c58c15052629f206fc25d008e080c144869c818f04cc34a404d803e00ac0268aa5022a0a344cd832700122a643b0895718de037c02880c681bf0a3454c876112ae31bc4cd832701be031e54d8a5b09fa44dc8e3837725ca28a2026c02b009a040400f83270ec6255c4ae895512be31bc5c58c15193a03e49ba8059162e059446f81ca80b30a4c968404d803e00ac0048619001e19a402c817700a2013413d82a9040e076c12a8763019a13f44ab895f1bae50046518c9d0b3a101480a80c7214d04a60948b08823f30841d5913280a318240d887bf0ab2014432788ad1c8d016600f802b001218640078669023e0aa4103805904aa13f43b2895712be30846518c9d09b609ec0669401080a076c8538047202a415c0bd80c7835a031c03d883680b3087c29a87bf0c320d14189805923b20abc03c87630c6225745c58a43026710bc852411f803e00ac06f804d8ec6255c610804d14de3fc4584404d8ec6255c6108327009a0ce489940df80121efc0078559062601642e591d90e0a0abc3b08955182a01e4318864526261c343d2838b07b606ac09984d9214901e61f183df073a06aa02cc5590f7e26e4831852d0032113c156809d10dd01361938128803f01e400f8091003e2a5c0eb8ac5003f01640158009003e266c1468aa5152a013454d859b019d01365528a9901861d8454e89550ab212045ac8a93009229da00fc059001205dc0158619001e19a400f82b9009a075c154821f04aa13f4103876521f6255c3318c2109b609ec063c76512be32744ab8ca3019a500449282d7081a095c4ee87f5106a211c0d690a703cd013630c81d7043e081c06181e3068a120414793cf03b5007e0e6804d039a06c43df808f001e031c3b086090ab2255c3278c6f0b1e172c8ec878b0e0a0abc1a58937003e155202cc05900f306e4015809b00f2027c0868a57011101e6015809b020e043403c88ef00c208ac004802b0136041c086807912f224b41a882b900c2037c2c781ff008a002c32f92810a8e290c2b9878f086a1eac4b68395107e142c21b40df821a0d4415c8061200a02fc16b887910e621dc022800b127a25b432f856f276d01660158009001e016406f811f051904f68ec82af0b961c142af87531d8e18b422790a4823f024410f82070ec225544c587cb03c6255c2c7813d023e099a09ec7bf0ec2255460a81cd0ab2172c8ec870503b604f43d287a70e1a178426190a509de007a06fc0590b1e037c4cd8aa5019e2a52098c255023f13f46eb827a819f1d845af8d4112ba25541aa8b8b182a432c0d34059805601640678aa5022b2a640618a9c819f033c080c21f03c6030c10340cf83ae031e5698acb158e030e65b87ca80b3016454b80590122016401580a104c200ac004800f200a02fc01c8e2523d60b5c6ee8873182a213450b856d25ee2b1201cc039049501660158009001e1efc02c899b051a2a9454a876112ae25744aa8c6f1716305486580c31536471c89b8355034d030e2ac852b137233b496480390a9d01660158059039a087c10382b905520b8427181da80b3002401580590143075c026c9a3009a2b2202cc7bf0ab240144dc80bf003209dc02c82b906a2389a02cc76312ae25744aa8c6f1716305407c89a315a6497432f81a702f9) (ReplayFast.packedGroup 6 0x2d6402d89f28157026c30c8053016e14d406089c315a62c243b1895712aa308463780d91e9a03d405540d995a62af41c882bf182a2d649f7805ba1d2326402d40c181361d844ab895d222633ec06086190ec2255c654881322260362060cca90cae204c04d8053016e2b245569141018103be007913711ae44ca060c6570c322b1c2088dab14be29ec04ec1d9134a0b2c00a409b80a61d8c4aa8c1525e61d8c4af891b12aa2d6460a895718de014c05b809d15a62cb455e8b091e9a16948298ea502b6102415f809a813b1d8c4aa8b59182a25745c5895718de32a402980b70a6a195c19287c9025a44b4060809d001a2ae486382bf00b7445c401405380b602dc12a81cd00a609ec10f81df0cae1d844ae8b8b12aa30548968cfb12ae32a41548619040e0d3c17e8d3b03b63f444d281d909260774273405b80b62b9402d8ae700a618643b089571952444c40980d9158a016e02980b701de2b445838b3700022a243b0895f193a257467d895718de26fc30c87bf05ea29b407e8b5f238e1e242c785ad0b5e12fc1a9865100b62bdc0d288d501f3341428b801481df02dc02980ef15a62c243b0895718de3d34545876112ba33ec4ab8c211952270c30c8a6f01fa2be45af804708224cc42d787ae81eb13f42cd91331c9e031400d40ef8ec2255c654881300a6186405b911301b2000432b83171592378c0ea8bb7158d036608580c981fa02e63b089571952195c637812d12aa2d7c3c491f706aa0bdc20589d9227e02e2060c76112ae31bc16a88e315a102de06080b7043e07340ed80c9019b4f3c14740c9807a024401bc7bf000215647cb8481006e4e341d1860713724d7c5b985c703d64bb201bc00105ea0c5c2ac8f9726064d34035803716e608e426640b7819a1d844ab8ca9102625545ac8c15018214d406480b7009a01dc5458abd27de09f415f80951f0217dc87481fd01d627847e187cc8193255460a895719521564247852b08020324a0d40cd8182031c06c80cd1589036600080c1018e1d844ab8317016e03647f38b3481b31d844aa8c15009a255c654881312ba31dc08590cb18562a2453687f910d203641c592c281b3000498181fb2092011c57b40b792aa30544ae8b8b016d031e2ac848f0a5a031c29540cd934e2b9c0858ae480ef042c6158abb057e025403b86610855032607e92ad276a19cc9608b54818f12fc240842925f60c7c6d384770675030602980a1012f025c3b089571952204c4aa8b59182a25745c580c1166a2a240248aba818331bc7a680c1165a2af49f7815b20a63a8c15f90e90bda2fba060cc6f1e9a003454380491571028610f82d11c6502760858b2d0bce4fba04dd0e9149d025e56989a3155a2b3c56886570ec2255c4ae8955195231bc5c58c15025a44b475281551785014e02981cd043e077c04882e10ec2255460a92890f4a01ee0fd838b0631014e3b0895712aa30544ae8b8b00f6014a049c00f165602362ca833480f702dc0008ca9102631bc18b80fd255a00ec02a8789166a2cac1aa8353225a16a40df40559fce0002029cae7134e2b945628ae30ebe255c4ae895518de2e2c60a8f4d0019003e164800180022ba400080250002003c01e404d872a2662007c001154e014c00780011a621d8c4aa80319316305458c8a710062140c2f985f5029a0b4c093402b963229c40a68abe801f003c0008aa7138e2afc15b802b0ec6255c4aa8c6f182a2d6402a804c80570004553853500f618640af86b0801f00ac000807b154e4dac546839d14e20c140078b0b0ab2117c57d84810ec200644ae8955042a33ec60a8315226a146c2a78fd30a5d01ee000807b0079020673f87870b362c1203ecab5021e2aca03dc76300022cbc03a805280570004015803c801f13f4007402b80022cf4553876112aa30544ae8b8b151a00ac193829280f317f4777405586ae1e2412c8c4280a70004745402b83ae2b5200fc59b0f0e259c452857a803b2c4c5968af5183a10ec32f8828801b31bc8298ea311fd00262ca8b04800301ec1938009003e0004015800d021a026c044809f01c245b40c2400d854e00743b1853b0be6255c4aa88cb182a262c16991a322a20a2c0498e9d001a014c07a89e0809b03e40e781ca8013007c000802b0012007411081bb0ece47bc4aa838b13160ac200ec2a701c2078c54e8a671602003e2cd8dd68013007c000800f003a002403d87bf009a0e940d8808f0d6a3c4410988611f1a2eac04b809d0e5e1aa2026c6b51c2646c4a2980c10032111c26b92290c96194c3a4816d0e09007e000800f003a00ac00f804d00f2052435a87050abe015203cc1bb0a761d844ab895518de2a5c04888df0396059456f404d803e003c00e86b500f601341d4822119ae0c3c7da842101fd013600f800f003a0024000807b05b61ad43e7802b1c260064355945309de084c2238cd11f6a206c03681730272036437180bd01ce0c1c1a4834b009a043407087891d26024a026c76712d225541c281e2803f007400787cf000200ac00487bf00f206c403e801f07420dbc111401f801e0024015801d000201e403e804d001e0024015801d000201e403e81ab0ec6255460a8b59003e02343868080811b06c4046808f0f7e1f3c35a80a10b96031c371896906960f8c1ee874103423f02063c6b50abe3e3422682948143)) (q (ReplayFast.packedGroup 6 0x1f603e8ab881c703fc1a340df94d6360453240db800233e41c040d58ec231c499f40cf89fa2e12066c9c701b62c2a060c0c303c502e66378c210b3613f49fa825f1181025e06d8a64810300047f38ad080cb255c6378080803b003c568812d14890036006801d0121003600e8ae7001a00740328ac5134e0d740674065801a00743b08955182a30ac4ae8b8b19f631dc64d8ac5134e0e0c53e8adb009a432c03f8a6110e2011c04680df20922b8c21786930ab239d4498400d803a2b9c060800d0ec2255c61080c90ec2255460a895d1716255c49c8c6f1842025c30c800d003a02e49eb80650e1e197c3f68e1f0bfa2b7421e82870fb6236486d88c9034e11cc36c40c1812e186429a80b9803a1d844ae8955171630549eb865f0fda387c8968284801b025c00680c1003a2b9c3b18955182a257467d8619158a432c56f8a7d14c22b6c03280790876097204bc01d15ce00743b0895712ba25544af8c6f12722e2c60a8c9d27ae4dd4387865f14861fb470f912d15c62b6c0c58287032a10d43ed807f0ff223244318d5108e6071436c86ed04e6414c11a4049984a086a00ec39f003a00f400e81cd043e076c0668001001a00740e680b90092087c17a8103015a081c66381e30682025a024c21f03b60b7c4ae8955171630545ac8049051e087c17087a500f61fb205cc21f03b601a406640978eca127c4aa918504c901a607b809701c5007605c801d0ec225745c583ae803b0e7c00e4067800201a403381b306e607e2064c523135d02de00087bf062e0bd47758705198e108c2e394450a6212bc04384750d164e3417283dd07b606c406a401d801a02e40a8876112ae25546378c1516b2007405b86190142049c06483332096311c27d928f00f204240578717115d049e00087bf091e043c382811f288a07bc2118e4d176648641578275046e049c277801909a246e2093c7bf09861354325411f821e042c382811f0247000421184210d02014a08fc001091e1a2c2988cc5010e13c423c83ec821f000424781b306e603740ba85311b5e1502085cbe9000104263d280af13d902de05c876112aa305400e92bb12be327405b8150803b00043b08955182a02e4006801d0f7e0bd407b81030e0a331c24f82650bc2130426887a3271a006438682ad047206f4151410380021efc18b8069036612b49a68299271903de00082f5062e3bac2478705198e108ca2284af08ba14c200ec00d01720544071876112ae308407b8523003a043c2d280cf162d03de5808b0522f63af2071c001062e3bac663842309ca09aa06cc35301af276421f824081730e7c05c40c9961232aca1140b981721d844aa8c150a6a054400680c90c32016c06c8abf000212fc18b808301c601a41b984ad22de4e9c06b8063063e0de423d8da681c7000418b8083097e331c24f931b07160c3c07b80e281b31d844aa81510a6a032430c805b017230544ae8b8b001a02b406c8ab10e1e151c09a40ad800212fc18b82f5015a378c0418e5f03e20c047e08cc701ef3ef407ac479063d03c61758b5e81a7000418b806706e64f2415940c981721d844aa8b59182a255c6378151001a032407889c3165a2c249f78abd20a63a8c51985ed057e43a406940f1817200340a880c90ec2257c64e80b7a6ea1d844aa8c152196255c63780b704e103b617380008193000418b80c915f22cb45848a8b0b4a35041a5916f05ce02fc0ea8bdb14dd032600083170ec225745c580c90106397c20f847925960ffa064c0010ec2255460a90cb12be32744ae8b8b12ae24e46378cc702924dd4067870f1cee387c05781a702a60ca43c440b9873e02e2061c0010ab23e5c801806b198e0dc40f887bf0e0a0abc8e28275043a4c441848cc5099a2eac29489b916a2345a046c00f011902e600680c101722cf43b08955182a054400680c101722cb4751895718de414c5ac888d012e4fbc55e85ed057e0e448748cd5032a293a060c559097e031c24790630a5a153c221844e817300343b0895f193a05449ba80c101722cba060c76112be32749ba89550a6a025c05c805b157102e63b08955182a432c4ab8c6f016f414c7518a1f02462782055c00f03d2424a04bc001062e3bac38283a680a7021c988400d80a602440298ae500a62b9c3b08955182a195c4ae8b8b12ae32a4637812d1026444c04b810b001a1b9405c409780a62b1203bc2bf0ec2255c4aa85391199014e02980f100ee025c59a8ad115760afc1c88b5d1511026e2f08264812f01dc029809701362b4c55e847d162d026e0298077012e1d844ab89551952262c409810b0319025e03b8053012e2b4c55e8b1716b629ba04bc0970c3201dc32b876112ae25744aa8ca922262e2c60a8813225a032404d40a180b62ad204dc053155a297c9cb8acb13162d64563943f266610ec24d87a1038603da04bc09700ef014c03b8b3515a22c544df809b160e1d8c27d895712aa31bc60a904b219602bc076409b80a601dc04d8b35162a030c57b409b80a601dc58a8ad1166a026c3b1895712aa31bc60a90cb00ca01e43ed890922ca2cdc00086190a1e0c5c07e934d16be1e2424283550b61026e0298b1516564b0475e407780020c5c3b08fe712ad014e03b8053014101de0298535013618640558b3515a226fc55d876312ae255460a8b5900ee016e1c882bf182a) (q (ReplayFast.packedGroup 6 0x194004803f0ec6257c64e8955182a255c6379375165e4fc43758ad508063a8c82985ed01b10196004801d007e1d8c4ab8c6f0002055c0698cc700d60c5c597808308060d2c8b782b322ce449c0c993f918a1014e3f98839096100fe1cf8001007e1864004801d0ec22554029807d06fa019203ec0010012007402986e316be1d844ab8c6f0f120d2c01f895f193a4dd44ae8c7712aa1864287807d0cfe4bac032407d8d120de40ea848505ee0d4c1298ac714f63b8c52f4053800200fc247801d00121d844aa810f0c323e7c03e8053288a108c983806595aa019455f407d800214c4296868117650196098805a80a700042478087024647148318cc505c60b9423c864707d900fe01f8009009704bc3b0403f8002002400e800d0ec2255460a895718de01f45af87890696057401f804b0cfe4bac59793f10bde16a42f6805306a62b52029c00f12be32749ba8955182a0322025c001001e00fc004801d001a1d844aa807d16be255c637878902ba0d2c2c7895f193a305402581ef0d124bac2559375058a2cbc06793f08097000402584ab08421a0c029404b8002012c298826b0046021a01fc001001e002400e800d0ec2255403e8b5f12ae31bc3c4815d0696163c4af8c9d182a00fc03281ef288a36bc975842301ba4dd459793f100da033e2f785a90bda091c064c9d902122912032c1230a620194135407d80023054371803f00fa07bca22842326222ecc9838b2f27e22afc2f48b19016a2b5203ec0010dc6048c34581f100962cbc9f885e91632019408c853080cb00040438cc508f234ca025c00102ae0c5c0698cc709ca24142988369010d00fe00081570d0e157c7cf81ef010e04ec06984e1017a14b4072854b1d510026006801d01f600241cf800101421c140d987bf06e61ad4093830116ea025c07180f70532006415683df0716216c14e4009801a007435a80fb0ec6255c610803f0012019403a86e3019d00fe07d876312ae31bc01f80df0f0d00fe07d800d003a1d8c4aa8b59182a255c4468c210dc6012c068807d01921bb437580d71a8200fc1c88f8116aa27cc1aa8c990e2e06245f7403f801e2b2401f8aca81af035c16a40fb801a00741cf808481431ad434293910141031e0008317018e0e941ee40e38d6a12fc011815901420c7c09d8704812f052c04b40df803a00344aa8b59182a255c63782d501be06bc04a872916a9037e00090950f120d2c35a8317006a45bc0259155072e037c9fe80bf03aa09245ed838b199e2a1a068c00100961ad4342939116ea33e41c08023052e3e542bb83b48097000435a8127062e012c06840d78dc61ad434293910142163c3c280d1035e0e445aa82bf2161034600086b50d0a4e445ba8035018e45bc9d3831f27b618540cf8346818f000435a86852432347420f83d10e3a038c709403580020c5c67c8e2f0069028635a8685024e1efc10c84d1036203fc81b806c810b00043e792190d6a049c03680dd1b5e047c27085310a5a108409d80e5017a33e42a58380810303f43b289571952392c4af8c9d12aa262c9da8a7914ba2ac455d8ab5080e03442fa81d906fd0136296852b017e10044ff8af715123414536401d809a2ba407e804d16be05447d5804d02a21d844ab8c6f12aa04cc06a8ca9003a0d4c07e8b5f02ba04d40008619001a14d425f805b157e0c5c02e8cd700e7324c02bc001062e0c446288557074a395a026c04d00ae30e407e8ca915b62b946908adc80af0e7c02680fd00ae1d8c4b48957195231bc01d8e4b15ca163c287865913fe0494200861904d5015e287804d0a6a1d844ab8073018e08a402b808080e703f45af876112ae31bc3c4815d1952392c4aa8c15158a0d4c5728ae31ba6035a02bc0fd0ec2255c637878902a62d7a026c15101fa003402b876112ae25546548c6f182a392c00e878906aa0d4c03980850b36167c0268b0101f62762042c15100e61d844ab8ca918de007407e878906a60d54725895516b2305400680570b1e052430c8097014201e404288d9188e051204bc001062e0bd413284d109823322039c76112ae32a407e8e4b001a054402b815b0b2a01cc04b415b801a05443b0895718de32a400e853500ae163c0a48619029603f43b0895718de1e24654895500b6054c5588abb08224ed20acc7bf0046520c27884a10ca206c48ab414b800212fc3df831705ea19440d88e13029600d49a684772205052e92a814a829303f43b0895718de1e241a983551952392c4aa8c15253e425432c8d3b0291035e1cd8ea301ad05461cf80fd0eca255c6548e4b12aa2d64637850f12d200741a5813d010b03f45af815302a202120aac4bf091e156480286910331054e1a980fd0ec2255c6548e4b12aa30540ae815115764fcc02d8ea50e2a1c5c2d4914882a30d4c3b08955182a255c654815d0cb2052609292bd1d460e6c0a2c9d90213131c084413d80020c5c975916f03aa02fc8c88af715122f6c536401d81fa392c01d878902ba2b4432c92bd0039004e2ac9005002614aa039c00f12ae31bc2cd85a10b3e2bbc5648b0700e62a0203ac075160900262cd800880e73d340394135966e2c2c97484171e3a393c163838882670bac01d413194e22d6c55f412f92be327464d9375011a2cba093c9eb000103fe18084d107f903de3df81b109a20a72032c0650ec5) (ReplayFast.packedGroup 6 0x4e02180fd009a2d7c2c7859500262cba05dc073015e0254078839d19a604546a18349000202ea015c04d0ec225544c5802a809b03f40268003064e1d845af8957195231bc725878902ba010c2cf809394fa0494572404d80060c9c026875f12ae32a463780fd007625a4725815d008600bc2cf8b07024a2a02040c095005101360018073064e03f40498619009a1d7c4b4895712aa32a4637898b1c9604f401d858f02ba010c2cf80d104ae020405f853108024ed42518128810303f44b48003064e1d7c4ab8ca91c9631bc01d815d0b3e034412b895513164644040812994da053458a404d80a61efc07e800300e61564028845f00321d845af8ded12ae257c2c781a519523274026409381fa000c193875f12d2255c64d8ca918de392c01d815d060a167c08c8093024b150c068405380864ab407e8003064e1d7c4b48957195231bc49c88130076167c2d080528247000c1938128823f3bd41664119811a2a1a017c75f12ae31bc2cd802f0f0d014e068812d049a2cd49608140805f13f42cd8003064e1d7c6a088ed12ae096c017849700a500061fd8000821f33140004027804e0002084c9050001003e007873e820b0bd4000404f809e000207fccc7000103ee8b7800081f336bc00040f1a5d60002077d34d0001021e043800081d3416400040df9f2e000206ecf9f000103665ba800081af4df400040d399260002068c00f1489033e9638000819b23ec00040c984c6000205ed2190001020e04180008173003c51440b59bc60002059d159000102be63980008157458c00040a798a2000204ac317000101fe06e800080fb0bb4000407985d2000203bc367000101ce1af800080cb07c4000405b83de000202bc955182a25745c58003064e29fc1498af880a7308463780ee80870c1400140418ab2400a014c001006e0d94047871d0896181c0148d9f00e500b626083ee803b1efc2ac848f01d226e4676852a802b122c73740098a1a51a402940038012000c01e400d800200340f185f30ece255460a898b0ffe1e9a006c00d24aa212c1c587a518aa1c3414d821a801b000418b8c512606039c0fd836d1ad60eb2001c39f0012003400181cd002a0a3c16882bf09760afc154808503b609543b0895712aa223460a8b5919322d548749117012a3e043f989e103fa20b450480430daa20f200ac00d0006002404886b5024e021412a803503c6158c10d8301012d000e004809100120734006800304aa00740ef8207069e13f49fd876512ae30841858fb106ee257467d8ca9069e081c0ef82a904f603140ed8015119e2344516816913ba09645db401d83be09543b2895512ae0d3c00e8619005a0a3c02d865900ed00b60008c21062e025c2c7849f06ea148490c8c5e803b0954103876512aa257467d834f00820074016828e8083086c60a81df0552078c17780a7199d0076103801d020a09ec05981db1f7e10bc09b848b0a9d000e00481df039a0034103876112ae25546548939182a015c3d28c9900ca010403e8619091e09ec19689ff0e2e100420784070a5614c41a280bf00f21f6c46483c300060db203ec00f03be1d844aa8c1519321e945ac895d18ee255c49c8ca905521a3c10d8ea3199e0cb45ca84c70e2e19d42078407108201fc3ed89e1109e232413d83c3045e08cc52081e50f9a3f5c14f820c80cb305462a91510436078c1a28037016a0a3a02bc00107160b4418b930318a2084c0738965017e0db2020c0090ec2257c64e8955039a0034020861904f6015c1478b5b00b5015e000827b091e1efc1038317006e11140ed8965017e0db468280e7034a0a641a3404180121d844aa8b59182a255c44681cd04363a8c020828f05a20afc5aa8f81193243a43658959008501060008009039a077c103876112aa305410d8ea312be32744ae8c770552003437386e90736076c01f804103c60bbc667828b0716290498181fb1fae09ea020c21b039a007413d80e7008e06a408e403f93b227b4120401d808207dc02b400980ca0e7c01f807d12d21d8c4ab8c6f0f0e05744af8c9d12ba33ec63b801d0012255405c86190cd24dd456280af15b629f45308add008e16b44ee87f110d62344422801501561444333851e81730024696929880fb000400e803f001a1ad45ba812700121b8c70c939100fa1d8c4aa8c15017247ac70c86b50f4a1c3475491c906463c1410b40b98d6a049c1808f8d1c32066c26880ff063e01b420f83b280fb04fc927403f873e00fc032c00915d100fe000800d003a1ad409387cf00da0374270853108421d8c4ab8c6f007e07bc6d78e711f1900fe09d80bd29060c7c9ed9009033e5042004c03f00121d844ab8c2101720194585859b09fa123456a8abf00fa0332032c0b900121d844aa8b59182a255c637803f00ca1e243c3815d15aa0d4c4e38b0b21724a6c55f93f10b5a1c540c4820f13b1019605c80090ec2255460a80650c322b5455f8b5500b61b1c03b40b9800200243b0895718de0c5c05c8789069645bc17380bf03aa2bec5468bdb14e102e60008009007e01943b0895f193a255460a895d19f6255c63786190dd62b544e38afb16162a3405c86ed20961e2c3ec834b107245bc8708a71017e341205cc6eb0c32271c57d8b0b151a1bb482589dd106a234487080f914e101f657d80b916150196004803f01e2)))) (q (q (ReplayFast.packedGroup 6 0x197c04f85a51b0232444b78967127a305436d8a1f04660cc44fa8a0920550076001801d03a6022400d8069060a004c00181ff030a018410281b9044a0e447788de91102221444187190e3631bc4468c7712f633547518a411fae041a00dc0030376004c001801b0042027c27e859b00c2017c02280308043000c00d8021005600bc001801300c2017c0ff80730f7e195c01b8559008a002c0c28e3b125a32a449c9191140e1b6c0ea8401045a03b429591d91c5a044404583bf09de3b2a018c00304d100ae001801b005606e401080030026005c030805f03fe027c27e859b0c32195c0838283011200c471a8f5f1a520b1c47386ef19f60272018c003013e4d84083402b8006006c015802f81c2140c2f9800300c2017c0708657020e002c718402b800600840dc8061006e0614112839121ce07fa010c0130006006c02f81d30b2a179c00180130016448200dc305000606e4010801b00c2011400581ff0006004c00b805f0112027c30c8657020e0a0c8d98d21048610d448f892717722e8419b903517463f44526848680430c1400d8003002606e400e80e10112017c03081ff020e011c022800b08ae413c4968933171624e419b8141174608c42598489118e25f45c9401b860a000c00d8225030a06e40e9806103fe000c009801700be0824102839116f637a444088830e3232a4637897b213e374c8298ea317dd006e00181b90006004c030805f012a002c02a892d12f246ac03d8e1e802f000c0e4401380060432006c07f0215000e00b803d002e003400d876512aa262c4ae8c770026008404886b5024e0a3c13d82550552000c193807303b6010c0a680a903c6086c67c80230f7e022c5d4820701b207544518ee3076604e41528e130e0a1d2a010c017009a006e00b8013001a00c4048400d802e004c00d800d004200ac01e4021802e004c00d803d000601cc35a87cf024e01b4027807f099601f4341852f0a62172c072400d801a005c048400d802e006c001800d0609006e00b8091002e00f400b801303b6087c021801b051e0814170830d009217cc060401b8086005c00980b705c2012200bc0170036010c0178adc802f006c021876112be3274009801726ea326c57486b5024e1f3c00180b300da01fc03e81d514c229f456d808d245a2b8c0fd91d901be1abc18183f70a61006e02180210036014a018c00300e6025405780fb010602c4669401b8042005c001801300e6010c3b0895513161ad4017812700ea00c400d802319f2022c06c803b91460ecc09c8705043100c635a8127000601cc04a839d01f6020c9d388a28043004c00b800300861d844af8c9d26ea25544c58c9b064e023402b8021007600c4001807308be01042ac808b00d6019423f807d1a66021c9ab821101d213340d1403b8096010a010c073012a0e7405780fb01e200ec669920f00b648ac9fc823f07b20d240c7802080af000c03986b50f9e049c03680af00fe01f402784cb023e1a0c6f5404f80e61ad409387cf00da01fc07c80af01b6008c40d804f0272035a015c0030d6a1f3c0938229016601b403f807880372c04532814d1565005e3b08955182a000c0158b97002e051c58c401780561d844ab8c6f1842000c19380430036015c585859b09fa44dc8e38017091a1bac05c40578026000c015876112aa305402180a3165e257c64e895718de0c9c2ac804101be091c03180dd26ea1b8c5af87890b42167c0684053805e2c2a019c0fb01061532015c02b006501062ac80df008100ee0358065015500ce0018327014a2b9a015c003005600bc182402b80061d840158305006625544c58c1512ba2e2c001832700b205c42f98b168067000c009812300560c1405b814f03a100ae3b080130246257c64e937512ba2e2c061802b0086053c2ef402b8186000c00d8073193601a4078809501f604640ea80bf17b6015a00dc955182a25745c58003064e09b4537401789fa0f5a009c0130122004c01e8013006600ac12a81df000600ec02184fd03b61d8478e895712ba32a46108cfb1ae2150c00b828f01020254669844501a5005e009802b04aa13f430c827b03be0aa416082c3003616741c489dd002e081a01dc013005609541548003064e086c05480428067000c03980130056087c01d82e10066014c04a839d015e03bc03c806b274602d2029c013009900ce00981df0cae00ac12a82a900060c9c10d82df12ae25744aa8b8b182a44b48d58e771c3e00cc2f782ce8077004c01e402b802600f40098091008600ec009832d04f6076c029828f0056081c3b2895512be262c64e805d029a078a02ec0470f7e000c039855900a2117c00c8ded034a047468280e7017e154415590048057004c0ef827b0552086c01587610bce305c1cd895712aa257c65488cb123618dc02e4053800602ec029405d8a861c5c1cc87fd13fa11a40ec8a21107900ee01d8013012100ee021801305c200ac01d804da50e0b7201dc037020100ae0248013809a004c3af895718de00ec7d580428027010c009805d00a600aa02ec04301fa013400183270ec22d7c06a89570b42167c65489c70125014e0018073012a03c41ce8cd31a861842009c04301fa01340298003064e004c5af80d50b1e16842ca859f138e03441238b2f0ab2117c29580df0116017420e806d1f4e042400c93a10001) (ReplayFast.packedGroup 5 0x6cc04480e10a6205d42628421027206e2008c0030016000435a800d0f9e02f407c80fb030a049c03680850112004407080e501e61314296898d0372059c1c588a28023002c0008085009e0e7a000c0030376004c00180150022022402f87bf00e6041c00e800101c217cc2818019030a03cc6d688ef11ee32a441281ff008e046c05f8e5d00f90066039800b012a0e74078844507b60abc0fa4001802a002c008808108be1564028808b0032037c0108027047a0002010c449078e154a00ec3050021005600b80130006004400a818503a6017c022820b060a179c73f902f246225b44b387150e2e25e449188a51d4a1e9c3fe8469107e28840ff81d9232100560018011037601cc04a839d19a603c41828d4301761842008c0030376000c0ff80110372022402f8107008e00540c282250722007407080f316fe131443f88810036123c05f8ca90a6210044ff401d802a00443df839f02a90056008800b012a00a422280cf010e0e7c082800b091e00541d1938d005a1c74223847b09b9005600580950052029c07783f5239a067c07a4011800606ec00181ff03a606e4044805f002a0614112801d002244ec070401d8026005c1c885e713e625ec4bc888318de0bec6bc8dd31e9a414c0fe80eb13b21fc45108a2d099100460018013002e14d404481ff030a06e41c8822500be143c00d820b020e0edc00e896d1246220c41f89ff1af2236c1f580eb0021007600983911e9a414c00e897b1246220c41f919113fe35e41f5812a803b005c1c88c991d4a00fa00ac00303fe074c0dc80890016025400a80e1088a033c05f81070006004c00b805f008e02541058055076e207445d897920c2333c1c58451014e25b40738923022e150c0d489ec802b002c04a8365011e1c742258d9f019e4bec043839f0916005423d8525063d006e00182788017000c0dd8003003a018411d800300260074022800b00c2197c00d81ff0056027c2cd84fd004200bc0c28c571c760b044968c2118de24e43c786db0db209342358471028644ca017c073012a02bc019402b80060074030800b0cbe041c0db80130006006c00e8045001640bc0e9802b0042010403580770df2019406680c9021e45a401c402b8026000c00d801d00c20114005902f03a6030c11d4021873e007618280030376000c00e80e10056027c27d80610cbe002c02281b90042074c0178185044a0e44791402f80060074070809f09f6006c0308103020a03fc083849f013638c2015c0030016006c0ff81b900c201a40c282250b05007600181bb060a000c00e801b03fe01840dc8045001600840e980ad032d008600180170026)) (q (ReplayFast.packedGroup 4 0x2435a81270602028438281b3053a022407b85e11eda01bc0dc400f801a001c3df800b00121ad40008095020a03640338705043206c4063400d800e002c00486b5024e000467c808100460364006839f00e6022c01d400d8002002c00486b5000e036404081270602038a003c003002e004c000809f03a6169400580090d6a001c07082ff09f610c40078d9911de245c472828b23463ad44e0811308a60fca003c0030026000404f81d30b4a002c004800d09fa0e3c2f38007192a360400f9231017e25b4090891711ca18947af81a508023864382839f06c605d2003c003000d003600180130016002435a8001013e16941828035037201140c283911b0232444b6870d110601c2004c0130006006c000809f0012166c3c3896d11ca004c0018001013e00242cd82831ebd002600181bb00060224000809f0012038427d8011030a082c18281b9044a0262004c003001a1efc30c8011030a017c000809f097e041c141808903fe011c0228d21123e249c5ac8c33193a0cdc7df8fd1085e137c25a82b50aae069407386510236163c06585190eb20022008c0030002002c04a800d00520384212858f012d0036009800300020a0c0e9805f07e2027a000c0030376000c00580010f9e1ad4093806d001a021405e80f901f60614008804123b2) (q (ReplayFast.packedGroup 2 0xc0124001800606ec0098003001e01140c28001013e003407084fb03fe001c2cd85f3020e0224023913901e63db45f0877511de23cc0dc80bf018a308463788cb27ea31dc039807d1b6a465c3c7857b0af22d8c0ea83e902f211bc12992df0009001e001800f030a000404f800d01c213ec00387bf0016) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h52 h53 h56 h58 h59 h63 h64 h76 h84 h100 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z3963,Z903,Z903⟩,Z1693,Z2409⟩,⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1122 7),(R Z4037 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1903 u69 69) u117 117),Z2583⟩,⟨⟨Z513,Z3741,Z513,Z513⟩,⟨(R (R Z1347 u28 28) u59 59),Z4113,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u57 Z2074 57),Z2797⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1529,(R Z2302 u61 61),(R (R u125 (R Z3155 u117 117) 125) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z972 u28 28),Z3983,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1727,Z2450⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3610,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4055,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,⟨(R (R Z1425 u76 76) u84 84),Z4133,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R (R Z2143 u44 44) u58 58),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1563,Z2339,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3999,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1769,Z2474⟩,⟨⟨Z422,Z3658,Z422,Z422⟩,⟨(R u57 Z1231 57),Z4074,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1454 u61 61),Z4156,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2194 u44 44) u59 59),Z2901⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1620,Z2360,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3522,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),(R (R Z4019 u32 32) u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨(R Z469 u76 76),Z3707,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1307,(R Z4093 u32 32),Z1307,Z1307⟩,Z2016,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1509,(R (R Z2271 u76 76) u100 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z860,Z3947,Z860,Z860⟩,Z1638,Z2382,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3408,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,Z3967,Z916,Z916⟩,Z1698,Z2415⟩,⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1129 7),(R Z4041 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z522 u76 76),Z3749,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1356,Z4117,Z1356,Z1356⟩,(R u57 Z2081 57),(R Z2803 u117 117)⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1533,(R u125 Z2318 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z3987,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1743 u100 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3632,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4060,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3783,Z596,Z596⟩,⟨Z1430,Z4138,Z1430,Z1430⟩,Z2161,Z2886⟩,⟨⟨Z752,(R Z3914 u32 32),Z752,Z752⟩,Z1572,Z2343,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z163,Z3500,Z163,Z163⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2479⟩,⟨⟨Z433,Z3670,Z433,Z433⟩,⟨Z1269,Z4079,Z1269,Z1269⟩,(R u71 Z1988 71),(R u53 Z2703 53)⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,(R Z1475 u89 89),Z2203,Z2906⟩,⟨⟨(R u1 Z809 1),(R Z3932 u56 56),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1624,Z2367,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),(R Z4023 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u53 Z1858 53),Z2541⟩,⟨⟨Z475,Z3713,Z475,Z475⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4098 u32 32) u56 56),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2036 u56 56),(R u53 Z2760 53)⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,Z2276,Z3095⟩,⟨⟨Z870,Z3951,Z870,Z870⟩,(R u1 Z1647 1),(R u63 Z2388 63),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z3973,Z937,Z937⟩,Z1707,(R Z2431 u127 127)⟩,⟨⟨(R u71 Z313 71),Z3594,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),(R Z4046 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),Z2606⟩,⟨⟨Z529,Z3756,Z529,Z529⟩,⟨(R (R Z1372 u89 89) u123 123),Z4123,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2122,(R u53 Z2818 53)⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1547 63),Z2330,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3467,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u53 Z1019 53),(R Z3991 u100 100),(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1747,Z2465⟩,⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1210 u84 84),(R Z4065 u100 100),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨(R Z604 u5 5),Z3789,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1439,Z4144,Z1439,Z1439⟩,(R (R Z2168 u105 105) u122 122),Z2891⟩,⟨⟨Z775,Z3918,Z775,Z775⟩,(R Z1585 u127 127),Z2351,Z3303⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1796 u100 100),Z2485⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,⟨Z1286,Z4083,Z1286,Z1286⟩,(R u71 Z1997 71),(R u53 Z2710 53)⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,(R (R Z2219 u105 105) u123 123),Z2910⟩,⟨⟨(R u65 Z830 65),Z3936,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1628,Z2372,Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R (R Z4028 u56 56) u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u53 Z1869 53),Z2560⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,⟨Z1322,(R Z4103 u100 100),Z1322,Z1322⟩,Z2051,Z2771⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,Z2283,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z889,(R Z3955 u100 100),Z889,Z889⟩,(R u1 Z1655 1),Z2393,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u84 84),(R Z3979 u76 76),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1717,Z2435⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4051 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),(R Z2617 u52 52)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3760,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1405,(R Z4128 u56 56),Z1405,Z1405⟩,(R (R Z2138 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z726 71),(R Z3906 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1553 63),Z2334,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z3995,Z1032,Z1032⟩,Z1752,Z2469⟩,⟨⟨(R u65 Z399 65),Z3652,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1223 57),Z4069,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),Z2678⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,⟨(R Z1450 u61 61),Z4150,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2183,Z2897⟩,⟨⟨(R Z790 u76 76),Z3922,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1616,Z2356,Z3307⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),(R (R Z4015 u76 76) u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z454,Z3699,Z454,Z454⟩,⟨(R (R Z1293 u28 28) u58 58),Z4088,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z2003 71),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3860,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,Z2250,(R u57 Z2928 57)⟩,⟨⟨Z849,(R Z3943 u76 76),Z849,Z849⟩,Z1634,Z2378,Z3327⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3568,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1113 7),(R Z4033 u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,(R Z2566 u58 58)⟩,⟨⟨Z495,Z3733,Z495,Z495⟩,⟨Z1339,(R Z4107 u100 100),Z1339,Z1339⟩,(R Z2063 u100 100),Z2792⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1523,(R Z2297 u61 61),(R Z3104 u122 122)⟩,⟨⟨(R Z897 u84 84),Z3959,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u65 Z1670 65),(R u63 Z2398 63),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z3964,Z905,Z905⟩,Z1694,Z2410⟩,⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1124 7),(R Z4038 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1904 u69 69) u117 117),Z2586⟩,⟨⟨Z516,Z3742,Z516,Z516⟩,⟨(R Z1348 u59 59),Z4114,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2076 57),(R Z2800 u117 117)⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1530,(R u125 Z2305 125),Z3158⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z973 u28 28) u52 52),Z3984,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1736,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4056,Z1158,Z1158⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨Z586,Z3778,Z586,Z586⟩,⟨(R (R Z1426 u76 76) u84 84),Z4134,(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,Z2154,(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,Z1565,Z2340,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4000,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1772,Z2475⟩,⟨⟨Z424,Z3660,Z424,Z424⟩,⟨(R u57 Z1232 57),Z4075,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u125 Z1458 125),(R Z4162 u56 56),(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2195 u44 44) u59 59),Z2902⟩,⟨⟨(R u1 Z802 1),Z3927,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1621,Z2361,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3524,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),(R (R Z4020 u76 76) u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨(R Z471 u76 76),Z3708,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1309,(R Z4094 u32 32),Z1309,Z1309⟩,Z2022,Z2753⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1510,(R (R Z2273 u76 76) u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z863,Z3948,Z863,Z863⟩,Z1639,Z2383,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3410,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z923,Z3968,Z923,Z923⟩,Z1701,Z2419⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1130 7),(R Z4042 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z524 u76 76),Z3750,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1365,(R Z4119 u56 56),Z1365,Z1365⟩,(R u57 Z2083 57),(R Z2804 u117 117)⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,(R u125 Z2322 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z3988,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1744,Z2462⟩,⟨⟨(R u1 Z376 1),Z3633,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1191,Z4061,Z1191,Z1191⟩,(R u70 Z1950 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3784,Z599,Z599⟩,⟨Z1431,Z4140,Z1431,Z1431⟩,(R (R Z2164 u105 105) u122 122),Z2887⟩,⟨⟨(R Z760 u32 32),(R Z3915 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1582 u127 127),Z2345,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨Z164,Z3501,Z164,Z164⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2482⟩,⟨⟨Z434,Z3675,Z434,Z434⟩,⟨Z1274,Z4080,Z1274,Z1274⟩,(R u71 Z1991 71),(R u53 Z2704 53)⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,Z2205,Z2907⟩,⟨⟨Z814,Z3933,Z814,Z814⟩,Z1625,Z2368,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),(R Z4024 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u53 Z1860 53),Z2547⟩,⟨⟨Z477,Z3715,Z477,Z477⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4099 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2039,(R u53 Z2761 53)⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2278,Z3096⟩,⟨⟨Z876,Z3952,Z876,Z876⟩,(R u1 Z1649 1),Z2389,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z3974,Z939,Z939⟩,Z1710,(R Z2432 u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3595,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4048,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨Z538,Z3757,Z538,Z538⟩,⟨(R Z1373 u123 123),Z4124,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2124,(R u53 Z2819 53)⟩,⟨⟨(R u71 Z720 71),(R Z3903 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1549 63),Z2331,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u53 Z1022 53),(R Z3992 u100 100),(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1748,Z2466⟩,⟨⟨(R u1 Z385 1),Z3645,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1212 u84 84),Z4066,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3791,Z607,Z607⟩,⟨Z1440,Z4145,Z1440,Z1440⟩,(R Z2169 u122 122),Z2892⟩,⟨⟨Z781,Z3919,Z781,Z781⟩,(R Z1586 u127 127),Z2352,Z3304⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3509,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2486⟩,⟨⟨Z443,Z3691,Z443,Z443⟩,⟨(R Z1290 u28 28),Z4084,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u71 Z1999 71),(R u53 Z2712 53)⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,(R (R Z2220 u105 105) u123 123),Z2911⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3940,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1629,Z2374,Z3322⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),(R Z4029 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z484,Z3721,Z484,Z484⟩,⟨Z1333,(R Z4104 u100 100),Z1333,Z1333⟩,(R Z2059 u100 100),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1519,Z2287,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z892 u84 84),(R Z3956 u100 100),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1656 1),(R u63 Z2394 63),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u84 84),(R Z3980 u76 76),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1718,Z2437⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3606,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1926,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3762,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1408,Z4129,Z1408,Z1408⟩,(R (R Z2140 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1555 u32 32),Z2335,Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3479,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z3996,Z1035,Z1035⟩,Z1754,Z2470⟩,⟨⟨(R u65 Z405 65),Z3653,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1225 57),Z4070,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨Z613,Z3805,Z613,Z613⟩,⟨(R Z1451 u61 61),Z4151,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2185,Z2898⟩,⟨⟨(R Z791 u76 76),Z3923,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1617,Z2357,Z3308⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),(R Z4016 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1821 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z457,Z3701,Z457,Z457⟩,⟨(R Z1294 u58 58),(R (R Z4090 u32 32) u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u6 Z651 6),Z3861,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1502 u32 32),Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z854,(R Z3944 u76 76),Z854,Z854⟩,Z1635,Z2379,Z3328⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3569,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1116 7),(R Z4034 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z496,Z3735,Z496,Z496⟩,⟨(R (R Z1344 u28 28) u59 59),(R (R Z4109 u56 56) u100 100),(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2067 57),Z2793⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1525,(R Z2299 u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z898,Z3960,Z898,Z898⟩,(R u65 Z1673 65),(R u63 Z2399 63),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z3965,Z907,Z907⟩,Z1695,Z2412⟩,⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1126 7),(R Z4039 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z519,Z3743,Z519,Z519⟩,⟨Z1353,Z4115,Z1353,Z1353⟩,(R u57 Z2078 57),(R Z2801 u117 117)⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1531,(R u125 Z2312 125),Z3178⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3439,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u52 52),Z3985,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1741 u100 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z368,Z3620,Z368,Z368⟩,⟨Z1163,Z4057,Z1163,Z1163⟩,(R u70 Z1946 70),Z2630⟩,⟨⟨Z590,Z3780,Z590,Z590⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4136 u56 56),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2156,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,Z1566,Z2341,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4001,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1783,Z2476⟩,⟨⟨Z425,Z3661,Z425,Z425⟩,⟨(R u57 Z1234 57),(R Z4077 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R Z630 u69 69),Z3830,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u125 Z1469 125),(R Z4163 u56 56),(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R Z2196 u59 59),Z2903⟩,⟨⟨(R u1 Z804 1),Z3928,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1622,Z2362,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3534,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),(R Z4021 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R Z473 u76 76),Z3710,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1312,(R Z4095 u32 32),Z1312,Z1312⟩,(R Z2034 u56 56),(R u53 Z2758 53)⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1511,(R (R Z2274 u76 76) u100 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z866,Z3949,Z866,Z866⟩,Z1640,Z2384,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z3971 u56 56),Z924,Z924⟩,Z1704,Z2421⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1132,(R (R Z4044 u56 56) u84 84),Z1132,Z1132⟩,(R u6 Z1915 6),(R Z2593 u122 122)⟩,⟨⟨(R Z525 u76 76),Z3753,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4120,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2086,Z2806⟩,⟨⟨Z709,Z3900,Z709,Z709⟩,Z1545,(R Z2324 u105 105),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,(R Z3989 u32 32),Z1004,Z1004⟩,(R Z1745 u100 100),Z2463⟩,⟨⟨(R u1 Z377 1),Z3635,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1198,Z4063,Z1198,Z1198⟩,(R u70 Z1951 70),(R Z2643 u113 113)⟩,⟨⟨(R Z601 u5 5),Z3786,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1434,Z4141,Z1434,Z1434⟩,(R (R Z2166 u105 105) u122 122),Z2888⟩,⟨⟨(R Z763 u32 32),(R Z3916 u100 100),(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1583 u127 127),Z2346,Z3301⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3503,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1065 6),(R Z4007 u56 56),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1794 u100 100),Z2483⟩,⟨⟨Z437,Z3684,Z437,Z437⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,(R u71 Z1993 71),(R u53 Z2706 53)⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1486,Z2214,Z2908⟩,⟨⟨(R u65 Z821 65),Z3934,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1626,Z2369,Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3547,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),(R Z4025 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u53 Z1864 53),Z2548⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4100 u32 32),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2040,(R u53 Z2762 53)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2280,Z3097⟩,⟨⟨Z878,(R Z3953 u32 32),Z878,Z878⟩,(R u1 Z1650 1),(R u63 Z2390 63),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z3975,Z942,Z942⟩,Z1715,(R Z2433 u127 127)⟩,⟨⟨Z315,Z3596,Z315,Z315⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z548 u28 28),Z3758,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4125,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2126,(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R u71 Z721 71),(R Z3904 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1550 63),Z2332,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2467⟩,⟨⟨Z391,Z3647,Z391,Z391⟩,⟨(R Z1214 u84 84),Z4067,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨Z1442,Z4147,Z1442,Z1442⟩,Z2170,Z2895⟩,⟨⟨(R Z786 u76 76),Z3920,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1614,Z2353,Z3305⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3510,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1803,Z2487⟩,⟨⟨Z446,Z3696,Z446,Z446⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4086 u56 56),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2000 71),(R u53 Z2713 53)⟩,⟨⟨(R u6 Z647 6),Z3858,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,(R Z2221 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,Z1630,Z2376,Z3323⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3564,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1105,(R Z4030 u76 76),Z1105,Z1105⟩,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z490,Z3722,Z490,Z490⟩,⟨Z1334,(R Z4105 u100 100),Z1334,Z1334⟩,(R Z2060 u100 100),Z2790⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,Z1520,Z2289,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z894 u84 84),Z3957,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1659 1),Z2395,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z3981 u84 84),Z950,Z950⟩,Z1724,Z2439⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3608,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3763,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1414,Z4130,Z1414,Z1414⟩,(R (R Z2141 u44 44) u58 58),Z2838⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,Z2336,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,Z1760,Z2472⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3654,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1226 57),Z4071,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),(R Z2694 u100 100)⟩,⟨⟨Z618,Z3806,Z618,Z618⟩,⟨(R Z1452 u61 61),(R Z4154 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2191 u44 44) u59 59),Z2899⟩,⟨⟨Z792,Z3924,Z792,Z792⟩,Z1618,Z2358,Z3309⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1079,(R Z4017 u76 76),Z1079,Z1079⟩,(R Z1822 u52 52),(R u57 Z2497 57)⟩,⟨⟨Z466,Z3703,Z466,Z466⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4091 u32 32),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2005,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u6 Z653 6),Z3862,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1505 u32 32),Z2255,Z3052⟩,⟨⟨Z856,(R Z3945 u84 84),Z856,Z856⟩,Z1636,Z2380,Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1118 7),(R (R Z4035 u32 32) u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1901 u69 69) u117 117),Z2579⟩,⟨⟨Z500,Z3737,Z500,Z500⟩,⟨(R (R Z1345 u28 28) u59 59),(R Z4110 u100 100),(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u57 Z2070 57),Z2794⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1526,(R Z2300 u61 61),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z900,Z3961,Z900,Z900⟩,(R u65 Z1679 65),(R u63 Z2401 63),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3405,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z913,Z3966,Z913,Z913⟩,Z1696,Z2413⟩,⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1127 7),(R Z4040 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z521 u76 76),Z3746,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1354,Z4116,Z1354,Z1354⟩,(R u57 Z2080 57),(R Z2802 u117 117)⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1532,(R u125 Z2316 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨(R (R Z975 u28 28) u52 52),Z3986,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1742 u100 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3625,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1164,(R Z4059 u56 56),Z1164,Z1164⟩,(R u70 Z1947 70),Z2639⟩,⟨⟨Z592,Z3782,Z592,Z592⟩,⟨Z1428,Z4137,Z1428,Z1428⟩,Z2158,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z746,(R Z3913 u32 32),Z746,Z746⟩,Z1571,Z2342,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,Z1784,Z2478⟩,⟨⟨Z431,Z3663,Z431,Z431⟩,⟨(R u57 Z1235 57),(R Z4078 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,(R u53 Z2701 53)⟩,⟨⟨(R Z632 u69 69),Z3833,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u125 Z1470 125),Z4165,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2201,Z2904⟩,⟨⟨(R u1 Z806 1),(R Z3931 u56 56),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1623,Z2366,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3540,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),(R Z4022 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u53 Z1855 53),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z474,Z3712,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4096 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2035 u56 56),(R u53 Z2759 53)⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,(R (R Z2275 u76 76) u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z868,Z3950,Z868,Z868⟩,(R u1 Z1644 1),(R u63 Z2385 63),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R Z3972 u56 56),Z935,Z935⟩,Z1705,(R Z2429 u127 127)⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),(R Z4045 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,⟨(R (R Z1371 u89 89) u123 123),Z4121,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2117,(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,Z2329,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3458,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u53 Z1013 53),(R Z3990 u32 32),(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1746,Z2464⟩,⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1204,(R Z4064 u32 32),Z1204,Z1204⟩,Z1952,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3787,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1436,(R Z4143 u56 56),Z1436,Z1436⟩,(R (R Z2167 u105 105) u122 122),Z2889⟩,⟨⟨Z769,Z3917,Z769,Z769⟩,(R Z1584 u127 127),Z2348,Z3302⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3505,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),(R Z4008 u56 56),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u100 100),Z2484⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨Z1277,Z4082,Z1277,Z1277⟩,(R u71 Z1994 71),(R u53 Z2707 53)⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1487,(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1627,Z2371,Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3548,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),(R Z4026 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u53 Z1866 53),Z2551⟩,⟨⟨Z480,Z3718,Z480,Z480⟩,⟨(R Z1321 u122 122),(R Z4102 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2045,Z2770⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2281,Z3098⟩,⟨⟨Z880,(R Z3954 u32 32),Z880,Z880⟩,(R u1 Z1653 1),(R u63 Z2392 63),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3425,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u84 84),Z3976,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1716,(R Z2434 u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4050 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3759,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1402,Z4126,Z1402,Z1402⟩,Z2135,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨(R u71 Z723 71),(R Z3905 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 Z1552 63),Z2333,(R u125 Z3193 125)⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨Z1031,Z3994,Z1031,Z1031⟩,Z1751,Z2468⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1220 57),Z4068,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,⟨Z1445,(R Z4149 u56 56),Z1445,Z1445⟩,Z2181,Z2896⟩,⟨⟨(R Z787 u76 76),Z3921,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1615,Z2354,Z3306⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1806,(R u57 Z2490 57)⟩,⟨⟨Z453,Z3697,Z453,Z453⟩,⟨(R (R Z1292 u28 28) u58 58),Z4087,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2002 71),(R u53 Z2719 53)⟩,⟨⟨(R u6 Z648 6),Z3859,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,Z1632,Z2377,Z3324⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3566,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1110,(R Z4032 u84 84),Z1110,Z1110⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z493,Z3724,Z493,Z493⟩,⟨Z1336,(R Z4106 u100 100),Z1336,Z1336⟩,(R Z2062 u100 100),Z2791⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1522,Z2294,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z895 u84 84),Z3958,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1661,(R u63 Z2396 63),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R Z3982 u84 84),Z954,Z954⟩,Z1725,Z2444⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3609,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3775,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1422 u76 76) u84 84),Z4132,(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R Z2142 u58 58),Z2839⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,Z2337,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3998,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1763,Z2473⟩,⟨⟨Z421,Z3656,Z421,Z421⟩,⟨(R u57 Z1229 57),(R Z4073 u56 56),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1974 7),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z619,Z3808,Z619,Z619⟩,⟨(R Z1453 u61 61),Z4155,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2193 u44 44) u59 59),Z2900⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1619,Z2359,Z3310⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1084,(R Z4018 u76 76),Z1084,Z1084⟩,(R (R Z1823 u44 44) u52 52),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R Z468 u76 76),Z3706,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1306,(R Z4092 u32 32),Z1306,Z1306⟩,Z2011,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z656,Z3863,Z656,Z656⟩,Z1508,Z2261,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z858,(R Z3946 u84 84),Z858,Z858⟩,Z1637,Z2381,Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),(R (R Z4036 u84 84) u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1902 u69 69) u117 117),Z2580⟩,⟨⟨Z512,Z3739,Z512,Z512⟩,⟨(R (R Z1346 u28 28) u59 59),(R Z4111 u100 100),(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u57 Z2072 57),Z2796⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1528,(R Z2301 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z902,Z3962,Z902,Z902⟩,(R (R Z1687 u105 105) u113 113),Z2404,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
