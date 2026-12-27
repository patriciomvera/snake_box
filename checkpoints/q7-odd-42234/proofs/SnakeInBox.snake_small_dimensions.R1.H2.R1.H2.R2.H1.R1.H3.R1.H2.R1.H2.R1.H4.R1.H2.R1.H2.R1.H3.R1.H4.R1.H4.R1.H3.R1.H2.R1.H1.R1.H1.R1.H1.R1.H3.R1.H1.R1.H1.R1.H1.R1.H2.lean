import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 126455112319016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 105015911309471) (lf 12765570287955624935450)) (node (node (lf 117110136316053) (lf 3522841) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 125358687682646) (lf 11879686309) (lf 11879686309)) (lf 12027736546106405347394) (lf 1925283)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (lf 11363446580124630417428) (lf 5436448843) (lf 1630363545496281162)) (node (node (lf 2885984291) (lf 3244399) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 1744981) (lf 69826438324271))) (node (node (node (lf 368669) (lf 17114833145) (lf 368669) (lf 368669)) (node (lf 101716168319113) (lf 136351522422836) (lf 101716168319113) (lf 101716168319113)) (lf 1441185969377509408) (lf 68725718605901)) (node (node (lf 10256777044239291965458) (lf 3227943) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7449468967) (lf 2031736) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 6241394717) (lf 3277139) (lf 6241394717) (lf 6241394717)) (lf 11437233557518980268054) (lf 15906513101) (lf 62129722712109)) (node (node (lf 55528357437477) (lf 3375481) (lf 55528357437477) (lf 55528357437477)) (lf 104466222637210) (lf 120960776315028) (lf 140203773485263))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 116560715481146) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 1135028616763637916)) (node (node (lf 1253401) (lf 3195187) (lf 1253401) (lf 1253401)) (node (lf 7583703087) (lf 138554169589866) (lf 7583703087) (lf 7583703087)) (lf 114912455598217) (lf 15503777959)) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 14027448523) (lf 139104396091627)) (node (node (lf 1026915284316102818) (lf 3359103) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8389107757) (lf 119311441649815) (lf 1657386792661942320))) (node (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3440955) (lf 119309428007061) (lf 119309428007061)) (lf 3557187619) (lf 12175256455500821782594) (lf 136904835899593)) (node (node (lf 10671579287) (lf 3539301) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 132505178595529) (lf 9298240007368015970476)) (node (node (lf 100616656707747) (lf 125354526933016) (lf 100616656707747) (lf 100616656707747)) (lf 1564735) (lf 136903761928345) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 954862087519248530) (lf 3277083) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 195720318328900)) (node (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 5436448837) (lf 1630363545428901930)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (lf 34638576050203) (lf 51132995510293) (lf 110621361578709332567638062))) (node (node (node (lf 1679517) (lf 139654890193136) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 109963377180726) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 12839352759550854397980)) (node (node (lf 100615985504407) (lf 3424553) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (lf 1477224663142137864) (lf 1892455)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091735) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 10773348923201055662114) (lf 3473785) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1548349) (lf 1761367) (lf 9372026984762366017742))) (node (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 126456320278586) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 69825364451415)) (node (node (lf 10330428900450345598996) (lf 3424565) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7583703081) (lf 139654083887216) (lf 7583703081) (lf 7583703081)) (lf 119311039013001) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 14966972619) (lf 139104127639757)) (node (node (lf 30239321546787) (lf 3473791) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 118761685827734) (lf 16175194321))) (node (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 1026932878649893058) (lf 1004422578034032798)) (node (node (lf 7969822186296669536392) (lf 3408193) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3457383) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 131955422773448) (lf 62129856929895)) (node (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (lf 8523341883) (lf 1117012018962432152) (lf 16712016089)))) (node (node (node (node (lf 1122313) (lf 210015244632126) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 109963242962996) (lf 101716705222823) (lf 101716705222823)) (lf 1144019321196298398) (lf 122060556427418)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 1603340847750348836)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167217803412) (lf 7315497029) (lf 16040943819)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 11584834534455803985946) (lf 12544200348022960848916) (lf 132507192090831))) (node (node (node (lf 647199) (lf 16913465584) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 125356540198966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11880072519325024026691) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 196819494158374)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (lf 104465954168982) (lf 6376005711) (lf 62129722662957)) (node (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 8389107771) (lf 1540282755446358086) (lf 9372026984762097385646))) (node (node (node (lf 82814444134824463330082835) (lf 3227913) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167038635) (lf 138550948364346) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918762827842) (lf 69825364418639)) (node (node (lf 84122774184073) (lf 3359031) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849705) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (lf 3825639449) (lf 16040845519) (lf 132507057823917)) (node (node (lf 56628540153895) (lf 98966247473176) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 136903762043093) (lf 16175177905))) (node (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 1892581)) (node (node (lf 50029859676187) (lf 3547567) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 120410416439491) (lf 9150666052579048063144)) (node (node (lf 2214846489) (lf 3441003) (lf 2214846489) (lf 2214846489)) (lf 136901614280873) (lf 5704933443) (lf 69826572574823)) (node (node (lf 819750800968704162) (lf 100066832859176) (lf 819750800968704162) (lf 819750800968704162)) (lf 8523341871) (lf 52233044189211) (lf 136904768684216)))) (node (node (node (node (lf 110512261243017) (lf 17114718431) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 125356405981236) (lf 128104447402121) (lf 128104447402121)) (lf 4228259873) (lf 1810525)) (node (node (lf 47832446984211) (lf 3309861) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 1867876) (lf 3154468903) (lf 3154468903)) (lf 1035941177416278210) (lf 15906676933)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (lf 34638441930791) (lf 14832738507) (lf 1941613)) (node (node (lf 29139809902627) (lf 3473779) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 119311307415701) (lf 132507192058031))) (node (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 963857191877664914) (lf 3326251) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 15638257863)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 7449731147) (lf 68726792429613)) (node (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 1540282755446259734) (lf 62129856946225))) (node (node (node (lf 84672462880915) (lf 3244301) (lf 84672462880915) (lf 84672462880915)) (node (lf 837765199746654370) (lf 1638472) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 119307280507017) (lf 3506487) (lf 119307280507017) (lf 119307280507017)) (lf 131953275027624) (lf 1663051) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3391845) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 1513254010252525640) (lf 139104127590573)) (node (node (lf 10846928735012546469922) (lf 116558433779736) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1135011022429913260) (lf 136903762043033) (lf 679987))) (node (node (node (lf 117108525670547) (lf 3375385) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 1925351)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 981897982156300482) (lf 9150666052578913616040)) (node (node (lf 10805821592) (lf 3309933) (lf 10805821592) (lf 10805821592)) (lf 1116994424628740264) (lf 5839151123) (lf 69826438324327)) (node (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 52232909905947) (lf 208915598770236))))) (node (node (node (node (node (lf 548883) (lf 16980484317) (lf 548883) (lf 548883)) (node (lf 10920724715757726105608) (lf 128654135607336) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551866551) (lf 12765561280206010400794)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 126458199326806) (lf 12685025453) (lf 12685025453)) (lf 12027736550504854519879) (lf 1053968771944300706)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 11363464594523139899412) (lf 5167996997) (lf 1630363545496281130)) (node (node (lf 3422855203) (lf 3285391) (lf 3422855203) (lf 3422855203)) (lf 33539064487979) (lf 51132995625029) (lf 69826438291535))) (node (node (node (lf 630829) (lf 17114833137) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 1441184869865881632) (lf 68725718605853)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 2064508) (lf 7449600047) (lf 7449600047)) (lf 1477224663142154308) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3342675) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835849238) (lf 14832738501) (lf 68726792478821)) (node (node (lf 55528894308389) (lf 3408249) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844155546) (lf 118761551593620) (lf 140203773485231))) (node (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 117660227125306) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 1135028616360984732)) (node (node (lf 18143619768341) (lf 3227955) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288703017) (lf 139653681234026) (lf 3288703017) (lf 3288703017)) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3490139) (lf 2214846491) (lf 2214846491)) (lf 3825655849) (lf 14027448519) (lf 132507057873101)) (node (node (lf 1026919682362613922) (lf 3383707) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8389107741) (lf 122609976533143) (lf 1657386792527724592))) (node (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703019) (lf 136352864600136) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 12175328513094859710530) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3359079) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 4228341815) (lf 1117012018962530504) (lf 25233924152)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 954862087519273109) (lf 3490077) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 195720318328868)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 6241787981) (lf 15906726091)) (node (node (lf 11208532131) (lf 3408241) (lf 11208532131) (lf 11208532131)) (lf 94902964506261946789871642) (lf 1531274456545771588) (lf 110621361574202983892762670))) (node (node (node (lf 1679533) (lf 17047716088) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 116560447045686) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 12839492372788972978204)) (node (node (lf 118208171548823) (lf 3457321) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 101717107859607) (lf 1695823) (lf 68726792478765)) (node (node (lf 95119098552483) (lf 3506553) (lf 95119098552483) (lf 95119098552483)) (lf 4094124085) (lf 52232641470535) (lf 9372026984762366017710))) (node (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 10330428896601853558792) (lf 3473717) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124826914795126824) (lf 138555109113976) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107668906121) (lf 128108608659657)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (lf 66524279136297) (lf 16040714443) (lf 139104127639725)) (node (node (lf 56627600613411) (lf 3506559) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 999917878962077846) (lf 16175194289))) (node (node (node (lf 10182836931263069331474) (lf 3326223) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 1026937276696404162) (lf 1144036915530088606)) (node (node (lf 7969822190145161576584) (lf 3440961) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 120410282221763) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 131955422757064) (lf 69826572574827)) (node (node (lf 100617059360931) (lf 138548666662936) (lf 100617059360931) (lf 100617059360931)) (lf 4228309039) (lf 1117012018828214424) (lf 16712016057)))) (node (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 116560312827956) (lf 128104984289447) (lf 128104984289447)) (lf 1144019321196232862) (lf 999920078253801626)) (node (node (lf 30238650343447) (lf 3178789) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 15906709733)) (node (node (lf 981886983818403986) (lf 3244363) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366241058964) (lf 7315628109) (lf 16040943787)) (node (node (lf 1368227) (lf 3359091) (lf 1368227) (lf 1368227)) (lf 11584825526706189451290) (lf 1531274456545656852) (lf 132507192090799))) (node (node (node (lf 148439304618014) (lf 3162371) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560081976655523119240) (lf 126456051843126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 118209782145171) (lf 3244331) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 128658296356966) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (lf 101167352037526) (lf 7449747535) (lf 68727060930637)) (node (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 12617996332616565440534) (lf 9372022478413690945710))) (node (node (node (lf 10134659219) (lf 3293449) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 139650460008506) (lf 102816082649251) (lf 102816082649251)) (lf 11953940561512800755778) (lf 69825364418591)) (node (node (lf 101715094462613) (lf 3408183) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833321) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (lf 8120639541) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 139100905971885) (lf 119311441764505) (lf 16175145169))) (node (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 1925349)) (node (node (lf 50031738724379) (lf 3391811) (lf 50031738724379) (lf 50031738724379)) (lf 31339638579237) (lf 129206509461699) (lf 8855486620552901755048)) (node (node (lf 2214830105) (lf 3457387) (lf 2214830105) (lf 2214830105)) (lf 136901614280857) (lf 5704933395) (lf 62129856897103)) (node (node (lf 1035923583082487970) (lf 102265856147496) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 8523341855) (lf 51133398278219) (lf 2072701)))) (node (node (node (node (lf 11275534473) (lf 17114718399) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222821) (lf 126455917625396) (lf 101716705222821) (lf 101716705222821)) (lf 1441185969646010416) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 3326245) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 1884262) (lf 4228243499) (lf 4228243499)) (lf 1035945575462789314) (lf 15906676901)) (node (node (lf 6241361947) (lf 3244369) (lf 6241361947) (lf 6241361947)) (lf 30239992635415) (lf 15906480331) (lf 62129722712165)) (node (node (lf 55528088969251) (lf 3506547) (lf 55528088969251) (lf 55528088969251)) (lf 103916399583387) (lf 121510330671253) (lf 140203907735759))) (node (node (node (lf 13825851550) (lf 3227907) (lf 13825851550) (lf 13825851550)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (lf 1630403) (lf 1135028616763703500)) (node (node (lf 963870386017198226) (lf 3457325) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 15638257831)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (lf 3825655861) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 4094074925) (lf 12617996332616565440534) (lf 1657386792662171728))) (node (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 125357748158536) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 119309428007063) (lf 3522871) (lf 119309428007063) (lf 119309428007063)) (lf 131953275011240) (lf 58829979623499) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3424613) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 1513271052884099148) (lf 9298240007368016167116)) (node (node (lf 10847144907794660253730) (lf 117657945423896) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1135011022429913244) (lf 136903762026697) (lf 24830951474))) (node (node (node (lf 117110136283283) (lf 3408153) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 1892547)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 10805805208) (lf 3342701) (lf 10805805208) (lf 10805805208)) (lf 1116994424628740248) (lf 6107586627) (lf 61030076833871)) (node (node (lf 22542605918217) (lf 119858042454056) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672815) (lf 52232909840411) (lf 208915598639164))))) (node (node (node (node (node (lf 548899) (lf 16980484285) (lf 548899) (lf 548899)) (node (lf 10920724719606218145800) (lf 131952670539816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551866543) (lf 12765570287405265141786)) (node (node (lf 810733705035423890) (lf 3195163) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906250925) (lf 128657222615126) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 1876069)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (lf 11363464596172608667668) (lf 6241755211) (lf 13355938164705535279146)) (node (node (lf 2886000675) (lf 3309935) (lf 2886000675) (lf 2886000675)) (lf 34638576115755) (lf 51132995624981) (lf 69826438291503))) (node (node (node (lf 147339658756124) (lf 17114800369) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447385737) (lf 139650057355316) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 68725718556749)) (node (node (lf 100615582834835) (lf 3375401) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 2080894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477220814650114056) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (lf 11437260579116744491030) (lf 15906480325) (lf 59930565189709)) (node (node (lf 55528894341157) (lf 3424633) (lf 55528894341157) (lf 55528894341157)) (lf 103366643761306) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 1523770) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505150531) (lf 1826911)) (node (node (lf 13745439023113) (lf 3375413) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 119310502109321) (lf 1071984270166769830)) (node (node (lf 2214846487) (lf 3178845) (lf 2214846487) (lf 2214846487)) (lf 3825655833) (lf 14966989007) (lf 132507057873069)) (node (node (lf 1026919682631049378) (lf 3408255) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570810925) (lf 122060287959238) (lf 16175194349))) (node (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 12175328519692063703115) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3408231) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 114912791199944) (lf 9298240007367613317292)) (node (node (lf 100617059377319) (lf 128653061865496) (lf 100617059377319) (lf 100617059377319)) (lf 4228341807) (lf 977398781112287384) (lf 25233924152)))) (node (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (lf 860289795624386718) (lf 122610245001371)) (node (node (lf 1237015) (lf 3490079) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 195719848296484)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 7315529805) (lf 15906726059)) (node (node (lf 11476967587) (lf 3441009) (lf 11476967587) (lf 11476967587)) (lf 11584834534455804051498) (lf 1531274456545771540) (lf 132507192090855))) (node (node (node (lf 13691617436) (lf 17047716080) (lf 13691617436) (lf 13691617436)) (node (lf 128105521160329) (lf 117659958689846) (lf 128105521160329) (lf 128105521160329)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 118209782161559) (lf 3522857) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 196819964190790)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 5436465227) (lf 68727060930661)) (node (node (lf 99517145063587) (lf 3539321) (lf 99517145063587) (lf 99517145063587)) (lf 4094124077) (lf 47834326425623) (lf 8855513644349823500462))) (node (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 69825364451407)) (node (node (lf 10330428900450345598984) (lf 3506485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 139654620758136) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3211615) (lf 4228112411) (lf 4228112411)) (lf 66524279136281) (lf 14966972615) (lf 139104396091621)) (node (node (lf 30239724216359) (lf 3539327) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 122060220711062) (lf 16175177961))) (node (node (node (lf 10182981046451145187346) (lf 3391763) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094042157) (lf 1736788) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839618) (lf 1144036915530023070)) (node (node (lf 7969822190145161560200) (lf 3473729) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 5839167571) (lf 62129856929871)) (node (node (lf 127005875298467) (lf 139648178307096) (lf 127005875298467) (lf 127005875298467)) (lf 4228309023) (lf 1794139) (lf 16711884985)))) (node (node (node (node (lf 145140366901257) (lf 1720444884026638398) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (lf 1144019320927797406) (lf 120960977551514)) (node (node (lf 47830836387863) (lf 3195173) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 15638241477)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 14027432139) (lf 15772246187)) (node (node (lf 1400995) (lf 3391859) (lf 1400995) (lf 1400995)) (lf 11584834533905444192282) (lf 121510599237829) (lf 140203907735783))) (node (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 128655075131446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 118209782210711) (lf 3260715) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 1612349146650951718)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (lf 855785096552431766) (lf 5302214727) (lf 68727060930605)) (node (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 1540282755446358038) (lf 1974385))) (node (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 129205167055019) (lf 116561655005256) (lf 129205167055019) (lf 129205167055019)) (lf 11953940565911115702338) (lf 12913148743045081579550)) (node (node (lf 119307280507029) (lf 3424567) (lf 119307280507029) (lf 119307280507029)) (lf 97318457409704) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 1712209) (lf 139104396091565)) (node (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 136903762043081) (lf 16175145137))) (node (node (node (lf 117108257235091) (lf 3227927) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 1876163)) (node (node (lf 50031738740763) (lf 3490115) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834789) (lf 129207314800843) (lf 9150634525732254580904)) (node (node (lf 1297054836638056472) (lf 3178861) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 136901614182553) (lf 6107619411) (lf 62129856897071)) (node (node (lf 1035927981531652258) (lf 109962437656616) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823216705591) (lf 51133398278171) (lf 68726792364093)))) (node (node (node (node (lf 13423018121) (lf 17114587327) (lf 13423018121) (lf 13423018121)) (node (lf 97318121808009) (lf 128654940913716) (lf 97318121808009) (lf 97318121808009)) (lf 1441185969646010400) (lf 68725718605909)) (node (node (lf 10256632915856673923090) (lf 3162407) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 7449468971) (lf 1917034) (lf 7449468971) (lf 7449468971)) (lf 1035945575865442498) (lf 15369543845)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947558) (lf 14027432133) (lf 68727060930667)) (node (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 105015911211163) (lf 120960776315076) (lf 140203907735727))) (node (node (node (lf 1204243) (lf 3293443) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 139650191573046) (lf 58827831877675) (lf 58827831877675)) (lf 1663171) (lf 995415378645057692)) (node (node (lf 963870386419859607) (lf 3440943) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 16040911047)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (lf 31339772813353) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 4094074909) (lf 122610110881991) (lf 1657386792662171696))) (node (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 126457259802696) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 122610245099679)) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (lf 3691421747) (lf 58829979639883) (lf 132506789388489)) (node (node (lf 12819112095) (lf 3457381) (lf 12819112095) (lf 12819112095)) (lf 8120639529) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 10847144912193109418018) (lf 119856968712216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1135011022429847708) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 99516339658901) (lf 3424537) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 1892515)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782372) (lf 1053962173398212802) (lf 61030211084363)) (node (node (lf 1335331) (lf 3162479) (lf 1335331) (lf 1335331)) (lf 1116994424628641944) (lf 6107586579) (lf 61030076833839)) (node (node (lf 31339370061863) (lf 1376296) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672799) (lf 12765570287955625001034) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 16980353213) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218129416) (lf 136350717116456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 954848893111279762) (lf 3244315) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12684992677) (lf 131955757547606) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 7315497035) (lf 1630362445917274154)) (node (node (lf 3422871587) (lf 3342703) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 46734814781461) (lf 110620845065368920025317422))) (node (node (node (lf 1417373) (lf 16980582641) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 102266795671606) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3408169) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154248) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 15906611405) (lf 59930565189677)) (node (node (lf 10773132750418941878306) (lf 3449251) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 104466155389082) (lf 990910679573102740) (lf 140203773452463))) (node (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 96218878664867) (lf 125356808634426) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 52232909938767)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (node (lf 7583703085) (lf 138554572243056) (lf 7583703085) (lf 7583703085)) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (lf 8120639543) (lf 13893198023) (lf 139104127639781)) (node (node (lf 1368103) (lf 3441023) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 122060287959190) (lf 16175194345))) (node (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 954875284611965122) (lf 1144036915530088654)) (node (node (lf 7969822190145161576596) (lf 3375425) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3424615) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 131955422773452) (lf 1957999)) (node (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 1117012018962530456) (lf 25233924152)))) (node (node (node (node (lf 13020446866) (lf 210015244632158) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 102266661453876) (lf 128104447402149) (lf 128104447402149)) (lf 1144019321196298414) (lf 122060556427466)) (node (node (lf 30238247673875) (lf 3178785) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 1785946) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 1603340847750348836)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 6241755205) (lf 130307900137643)) (node (node (lf 1351843) (lf 3457393) (lf 1351843) (lf 1351843)) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 140203907735787))) (node (node (node (lf 385055) (lf 17047683312) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 1490998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 196819964190758)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 104465954168998) (lf 5436465223) (lf 62129722662989)) (node (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 4094124061) (lf 52232641372183) (lf 9372026984762365821102))) (node (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 136351925076026) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 10330428900450345582600) (lf 3522869) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3277151) (lf 6375596059) (lf 6375596059)) (lf 3825639465) (lf 16040714439) (lf 132507057823949)) (node (node (lf 56628003282983) (lf 92369177608216) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 119311441764553) (lf 16175177937))) (node (node (node (lf 10182981059645553156114) (lf 3178773) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 1026937276964864197) (lf 1144036915261587614)) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (lf 92484965266054652776169490) (lf 129207314784459) (lf 9150666052579048063176)) (node (node (lf 2214846493) (lf 3391851) (lf 2214846493) (lf 2214846493)) (lf 101716973658265) (lf 6107603027) (lf 62129856929839)) (node (node (lf 127005875364007) (lf 98967321215016) (lf 127005875364007) (lf 127005875364007)) (lf 8523341879) (lf 52233044189259) (lf 136904835801273)))) (node (node (node (node (lf 145140367032329) (lf 1720444884026638398) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160359) (lf 1474612) (lf 128105521160359) (lf 128105521160359)) (lf 4228358193) (lf 122060489179290)) (node (node (lf 47832447000599) (lf 3227941) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 963883583378350274) (lf 15638241445)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (lf 1499191) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 1351717) (lf 3424627) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 121510599237781) (lf 132507192058063))) (node (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 131953610063926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1614019) (lf 139103053717709)) (node (node (lf 819742003801809042) (lf 3309867) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 16040927463)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (lf 104465886920854) (lf 6375989323) (lf 68726792429645)) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 1540278906820018198) (lf 62129856946257))) (node (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 117661166649416) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 12913288357382577569822)) (node (node (lf 101715094462601) (lf 3473719) (lf 101715094462601) (lf 101715094462601)) (lf 131953275027628) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 86441664369572614550798358) (lf 3375461) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279119913) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 851282596235411612) (lf 119311441666201) (lf 8892402629997261095088))) (node (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307651620) (lf 136353669906516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630151028807) (lf 1876131)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 129207314768067) (lf 9150666052579047833768)) (node (node (lf 10805821596) (lf 3195245) (lf 10805821596) (lf 10805821596)) (lf 833265998702641304) (lf 5839151171) (lf 69826572574767)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 52232909905995) (lf 208915598770268)))) (node (node (node (node (lf 13423149193) (lf 140203706269886) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289445) (lf 131953475846196) (lf 128104984289445) (lf 128104984289445)) (lf 1441185969645944864) (lf 51133398294557)) (node (node (lf 10256777031044749778962) (lf 3211559) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4228243495) (lf 1966192) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3227987) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835947542) (lf 14832771277) (lf 62129722712141)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 104466222637226) (lf 990910679573102740) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 109963645616186) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1135028616763703452)) (node (node (lf 963870386419851410) (lf 3309873) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3288719401) (lf 136355146301546) (lf 3288719401) (lf 3288719401)) (lf 128107132035269) (lf 16040911015)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339772813337) (lf 7449862223) (lf 110016824868412175078228012)) (node (node (lf 810742502202319010) (lf 3539325) (lf 810742502202319010) (lf 810742502202319010)) (lf 8389107765) (lf 122610110881943) (lf 13577312605488510795824))) (node (node (node (lf 46730922074131) (lf 3326221) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 128656283091016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 140202699612367)) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3506533) (lf 14966595743) (lf 14966595743)) (lf 8120639513) (lf 132505178595533) (lf 8855504637150434525356)) (node (node (lf 96218610196643) (lf 1245208) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022027194524) (lf 136903762026649) (lf 3080313))) (node (node (node (lf 117108525703317) (lf 3490073) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 1753174) (lf 15906218155) (lf 15906218155)) (lf 12027664488512367419458) (lf 1925315)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608782356) (lf 1679437) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3211631) (lf 2617548835) (lf 2617548835)) (lf 1116994424494424216) (lf 102157552558725185994768402) (lf 69826438324303)) (node (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 12765570287955625000986) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x162a66ac9311189334e3b5880e99a30dac1994c4998922d6a667c56d0b193336624868a99971f9c59b868a999313ec30b4cc796ce0c12662c35f0fc923be4e6841d1097212c4774cc388f233063bc86ac997f0b9418f4ae595ca256a65ec367061932ee23c86b099731de43574cb788961a2265ac577106532ce04b8cb187c60c7a657c719101132b639187f8995707443584ca98fca2c1418f4ca78e4a3296227868891a323444e1887899470b943ed4ca187520c3264fc71b0d1132760b980630191326e003889f106f26c441b485790ae00ca64cc271192f09ac20d4c9588e216da649c0970b6d324604b8320991f017c0654c8d85ba0c7a645c7090e06141c2704c898e462bc2643c7791875321603182fe9793019c5e44c8387561072640c08d0b9931fe1a982df07560bf263ec71b18e1215642a802498f71fec63ccbb90fc531de57389a498eb268c421c843136a31a2639c56d00ce1632638c44d0d1131be1ac87e2906b0b8c419c835106531b623c85b098d726ac5cd858c98d30efc3fd4c6780ce0bfa632c71d0fee311e62389b498c71134344895d0b151e1e019878710d225444c2423d847a09042ff85fd01e603dc630c4df09b62c2a62fcb8d0d1520561f48814921f26bc48743db886a145c23643d987b6009c1ec4c5d83d208da62dc52308cd316652c8c578baa29fa62ac52308d9314e00980ce98a32a342e88a7a989f185c30785cd00ae18d40864b158b8e12cc2e6496d8c6a2c523ffc7ff136621344b689930e0217dc3ed4c4d8ba61722625c3530fc5312659b87de988f210c622c9a30fbd310e4e38c4197c61f7a485c99112152e1e5c387de987f071c18e4c3d9726268a61dc3ef102130e623185a2986f071c1994c358fee30ce5c189b2986317643f84c2f936e229a616cb8d060930ae1f7881298532db42d84935934e24d2613cb1b0b6124c64e18930984b0b241034c2396ba255a610c4790d59307e03d810b00b12fce2988bf290d7254c420c033108221aa60ec3b7071d306e085861698331f642c74c178866126260ac783101d304e1b387f09823042c1d34c0f8e9e00b2456c84b115922a64d388a8981b2e0c4ab4c0b82d6302615a8412980f300c3fd4c05972e2d6a3aac7530ea9300e57288c898032b944944bff8ee21ab25fec7710d5d2fee20183a097f325644534bf783d22e72496c2b50075212649687fb109226f258bcb1713812fd646388e897e714cc40748c7936e231a5f8cba1101d25664db89588eab1d540164bef960622925f6c9ab10ff255443f4beb8ef21ad25f4c45f0b392f9e46889c311cd2f963f08be3908a2692441c9af11052f864d289a711d52f7e3768b9097bb05ac20a4bdb902614fc4084863806603ec4318885936222125ecc72d0d152f5e3f18bd5970a204a5e9c5b10a7a203a5e8c84d1382204a5e7c3cd07412f364d489690d5d2f2e232802c979315b42c74bc786ce0cc2455c3b10ff5211e42388aa978b1f6c46289c313252f0e32c8bc189ea185a5dfc45b0b392ef63ac802c97771fec5dcc9a3176f26dc4da4bb5970623125d9c5d10fe12cf659e89c097632c0c4624baf908625925d6c6450b8d2eae32e85cc974b2e944684ba996ce0bf25d2c84d13421f8a467c84b119d249e5d28926974f21344e08810974b210c5d1c9a30fc52e865c287e2973f1f944d189b7118e0c025cec36306652e6e424892c973311c42e44b978b1e25764ae899112552e56496895511992e4e4db892697230dc43f84b8f8d1a2e3659088ca9717149c3204b898fce2e1e4088b8593422e0e4e189c097031ab45bfcb5d13412df64d289a713192dee32d85cc96f311dc3564b77921626444d448a1933e22825bac38d11bb213446e4b738da21e543624b71891e2da2486c84912192dbe23e85b10a7e1ab25b6c935134e271a480c99f12012dae2ba864708fa16c25b4c5cf0b912d9e3f28b35966a231a5b2c36706652d8e24785d50b9122d6444898311692d8616f83b705f92d7e16e833d03a20c0435888c516bb270c4b14b5b889a1a325acc56f0fb52d5e2e885c696ab0b744e089c7109a211446288e711aa0bfc20e80c3063d2d4e148824296a3243c4d788f6969f1c6c3814b4d832e0c4a5a5c7230e012d263918af10e022d1e4d98b45938625b25a1c2b900752d0628d827f00592cfe3b48a9a967b270c4524b3b84920e8a59cc71b15312cde4ac8b35936e268a599c09b01322bb2598c9df00ce285a597c8d712d326444b44b2d80b61632595c4070cca207a594c13d07412c9e1d08b2582d61842591c10b0c212c86423895c963f025c18f4b1d889a162a58dcb1712612c6642189270b192c5e42689249613001c0d28b08962b18cc0164b1387a22bea42bc8631073009441c88569623079c15d4b0f8ed21aba419c833000d2c360348b0b800e2c260128833135e2152583c7e5063a2c164d08b039386234257ecafd10c12c06498884d13421f7a57fc90f15fb26bc48b4afb8e961d240164af989ea2bde32f860e95eb0fd44084af38e5a2bc61df87f895df123c2e24aed83aa075c575c007006620dc4d8886295d3218c0194ae78fee2b9642289b895c702b42e44ae18d820cda56fc07b0b452b7604085a295b70d1c3f14ad995a62b541a381bb15af0d744f84ad586720c34569c34706a62832568c12d0059) (ReplayFast.packedGroup 6 0xc3c14381c0932313dc277860708d216724c1c5db12ef1b543f8495585be0d3c0d182fc92a30f8c1a1841a928f176c4a1c6e10fe124fe13d81be927b0b941f1834303a20c745f3841a92730684345492385ba387a472c2a71c3500964728024800f239400348b991ca22e244dc8e5113500ce4a88032907b254441e485392a2214a42dc98310b520fe4c1883e90d3267c434485f933e217a41dc99f1075225e4cf889690eb267c43a4871933e21c2428c99f10a10bbe4d882ee924326c44bb491f9362251a488c9b1122122c64d888b0912b26c444a48af935e22ba44ec9af113922ee4d388ba91eb26dc4ca4431936e10c2028c9b700a123ce4db893e91bf26dc46f488d93862232478c9c31279238e47888e2910323c4440486792aa219a0abc95502ad04a64aa8128918725544a148c192aa24e213bc99104ed1f6e4ce87da917b266c3ed48bb932e1f6a446c9930fb5222e4cc87da8aff24842bf486d924615fa434c91f0afd10c6479843090cf23d421842ef91820bba42fc8c305dd0a9645e82a484ef22ec13b4157911a055a094c88b025101464368050806721a4019485b90ce00ca012c85f0049216642c8024907f216c0124007907e001a41ec83d000d20ee41d800696ab0cfc5aa4e2b8fc62a8264ec351193938a63b48c209ba70dd46e94e278dc233ea6edc27b1bb52d4e1318b529b07145c6c14e258dc61fc2711c323063e071c3ec8c95992a1b12710c1ad036e096a70fc2e71c3b069c3454e1b84f20b5a70cc13d0c86385e01583de9c2b13d43074e1393822042708c4a10f75383e18e8cf31021383627a855292e726444b94e0b98f232b2704c01901d91c3e38786149c0f0bf4464c9a7119138163248a6a9c07268c4b7c9b712dd380623086a69bff1f8c4da89a29bfb05941d04dfb8aea29a26fcc7430e8a00b26fbc251073d218643080329beb09fc12d4df3878e1fea6f8c2a305420c726f7c063078e0bfa6f6c12505fd2176012895110b937ae32485750b6137a6620898c9bcf1c743fc4ce985ba025c19f832119d216e26f2cbb7126520de41b800691f7267c47d4de3852a0a4c18e4de184aa0e7a6efc7d919b523e64d888f89bbb015409680889bb706340e24dd98032038a6ebc191073d37564e087bc9ba700642f080ea9ba3025c4ec4dcf96da336a6e6cc330ff1372e1d489b5936e26d43fc4dc984f60e7a6e3c1d50d5d37163bc880e95fb2bf40194dc384ae0e7a6e0c4870b9136fe21f868c9b7b196c40f4d1f96fe1f7a4b1cd1f12c536ee2ba8a6a9b731ef43fc8c0f976e262a3aec751181d1d6e3ad802b0eb936de0f4832e9b6b0b941fa838e9b6707b419b4db18052009c3af441182ce05ac5ab440f882200d42074daf88f21f7c66e85b89b5b0ff46d5c6531025355e6aa881092cf355c4b34da993fa2a7c5528a4505920fa420d4da7819627f40098a589b4b0acc12d4da38c7218dc01642218446088426b4da18a5e16c26cfc02900560f5a6cec16b0825366e3f08b7f0d613666188830d0272021a6cbc3b1149536561a18d9385ca36461f1831c932b26543ed4d8f8ade2c726c6c6db0d4d362e14183d69b130b7c16e8a269b0f17442d04b59889a2d643448b21133136160d18d851a0d33960b385cc9947328c6728cda97f32fe41014861935e21826c2cb8d05f9360e21a84fa9b031ab461186889aff1f6c67285b092fb26bc4be4d7d80660274433898310ed35ee16f82fc92bb162c4ae868c9af30b7458f4d778e461fda6bac1c70d6135ce16487c29ae318644554ae78d12256e573895a9adf1cb46b74929934e24a26b7c44d1adb162c57389289ad7269c4ad487d934e21f26aacd55139135a61f78d649acf1c5430b4d6585ba31a419d8d5a9ac7063c3414d618db61fc2484c9a71211357e2e78aee9abb1de467b4ba5974a0c8a6adc9b911aa0c7a6acc07b061d236e47888da9aaf269c4e388109aab25a43564d538016015c6644d518e2a0e9a6a7c00b092602dc2e64d4d8e5a31c261dc72d0fed26963ef89a5134e271c61d4d4b87c220426a4c0570741351e23c85b10d5a35164b489369a872ffc67888129a8331e44554d3f87522eea69eccdd0fcd263e4c8898e9a771f7c61e858a9a730fa44084d378e361a2a69ac77108f230a44074d33863e2ccc18e486590ca00ca698c4790b6d34be38e87f69a5b002c0858cc89a571e3c40f4d29968e1c0a693c57519b5301e60382fc985f30bc4da4d25876e1fea691c3a90ff531de3f0872d18ed34865ae89b29383270468fc9c31311347604080ec9a3730cc3fd4c7598ea1f8268ccc770fc1345e621880e9a2b0db40754d138ed21ab2688c08d1731343e16e82fc9a13016c6844d0d80f60c4a626c0ad1899342e1bc808106f9342621f85a29a0f068c3454d058e260e9a681c771101d21164b388451a03271c4074cff83f21ef267ec7190d11213642689c1185533ee2ea87f099f3019c1804cf783a21aba5d7c1d10fb61abc5d7899499eb0fbc615831d19e7271c46ac9a711a933c64e38cef934e259a635cc6b0fc933b605680ea99d70eac1c74ce99272255446c4ce78012002c3414ce5926626dc4ca4b1b8ada11e422685b11636162a671c7e3187a333a613cc27199d3386164820499bf0d843f24cdd9262268266dc0970b69335666a82fe99b30b243de4cd78ada)) (q (ReplayFast.packedGroup 6 0x159a7adce490c293cbe2ed8f349d7b361c7b586109d533dcc3074c8199021fcc4154c819902271c5f189fd1d522a82654c8af0489320616f8f5b154627f455083571c9e191464089df1d7a39c475a85d3145e0fa42e3808d19513af64fe8645154618bc30880ef05be3aa44d188df1ecd1c7e2ab871f0f7532063228c81151e193c3268aa11e5e2a6c1ab87e11346231c6428ec912b20fa44088ebd1ecb3c4c54c4f2f95420d5c6378f2f134625644638c850cf22a741f488111eca32be3388a9899030304550835705be18bc30786111ed616842d2843f086a31bc4d189a9134225644858b03195e2a642318a590bd2004c25284711efa28bc1fa8c81063d3df62e680b31ef719dc0074caf86ae3b6c76c83a9195d3de600984a49eef059402c4f658efe3d927bacf6b0c293dce0b286149ee3216c4484f6f811a032a7b6c1eb065d3dae096805501093da646f88e89ecf0fa46754b0583a21f845828e6e876b0b7c1da4f6583463a4a7adcaa11c9e29b47ad8a8f0ade27f416f8ed11d513d6e4fe835714da17b47ad8ea91346231c46f83e910222f6c1d58ed785be0bfc1c7838d00c2053c76b4ded8e8e20221dac3b51bd93d8e73a87e29ec3144c41c4f5f916209127aec1990601321616f83b519093d6e1ab87e3166a3b9a797c3571e5d3d661dc87f904d20e327abc73912713a5e1728e969eab01e409f4f538a2a15927a8c2e517593d3e54782df1a4a18646c38e7114fe204c2ba8e7e9e9b04dc0764f4b9866204a74fce9f09c53d260a5804701f53d1e0a881470199218e16f83b716ea26e44d988c911ba2e0c17f838f1022204c5ed811900823cb40a7886296eb0b7c1db8d250ff2144c5ba8f43023604941c78f4585fe23244704f438c5220fc4a44b6796ce0bfa7a0c8df071d2dd616f8b749e7f2b943fc4f3d807e15e42da4f3b8ef22ada79cc5d10bbe276a79bc4630d4d3cd6231859c9e6706645854f318af2011c2da457f85be0ecc17f883f0082222407d4001800200142bf4f2f96ce3b22796c7810f0a2a74795c67915353ca644188549e4b0b7c1db885b10c222247928d250ff21894313885516eb0ecc1348b7511893c9616f89b91366232446e8f25071d3c9e2ec8eb29e4b0b7c77382ff00c203ea791c57300c21632790c96911152f4e3288bd29e3f14f42d84f1d8ca230a460a4f1b943e1dc450d4f19943a1dac50f4f1780ca033a78ace35153d3c4e33886731e232a6c787c779153923361a783ab07d20b7c46288cd118e23745c18b9b11d20e3c1c688111026107420d814f053a14fc08b82c310c22ba4420888f10aa22144a9817501f619540338579199e143c2c74f0d953e1dac54e4f0b8ae215cc41b4f09832209625d6c8d3138a0c7c409808d17593c1e2b68a8c9e0b0f8c51e4f03911a255c3454efd815a3bf2780cefb0b9a3bfe32c803a9dfb175c24785c89df7125401d4ef9889a163a77bc0ef0c213bd614b82a104013bce2b9806118d53a0e5f188e0813f0c7c6f88e83013d3bc63b58a84916b03ec45a82449ddf2aac3b58aa89ddb175426b4eeb8ada16d2774c56d11753b9e16f83b51dcb01a417f4ee380260812770c7030a0e1c2276fc01309513b7639287029d7b068c68387851d793a4e3c08e929db7068c5b38d7a9db3068c3484ed7853a218a76ac5491b053b4e3f08ed191ea268a767c61b1cf53b3647189cc9d972a6c3b88a9e9d930d5c1d9c2df07653b1e1808ec58b0e1a32761c5710ae620ca760c645011a2d5a75fc57d10752f5e1f4835d17ad3af63468ae90a2220e275dc73d004a25ea75cc1a31d6f2564463868d1a120c0275ac5d31d6702b42e34eb18af623d2757c1cf03962baa756c3ab05fd3aae2e9859c9d530d5c3f14ea78592106a752c0ad06610ece1d98ea3833e0bf2750c2c90f813a7e48788549d3b2db44074e9b9096273274cc2c9069e106a74bc3f5063d3a563bc88f5138a203a749c68b15d21c9441c4e91907622cc1224e8f811a0cc2746c0f716153a2e43888589d130b2449e4e8788a6001c47e4e8585be23d273cce7901f13a0e43a88649d0338fc73fc8f5138939f62408007120539ee227858a9cf322145744e778aea16d273ac35d06a627ba739ce7306960d5c5064e7393de0d044f8495587562552738caa5151e192453f4e6f85ca0c72736c24b0e2d39ae2d184330b9139a63318e678cca00ea732c5450a9a1352731c00f08761722730c3e31cbf0ec420d4e5d9496396e1f1838e897b12f426187d69cb3025c2dc434d869a27c41b089d2869b0d341a589ce9caf28d43918a309cab05a405e4e538a8a15a2728c54d093939067208e4f87d2204a723ce471c9b2b0c3918ab09c971da43804e4982ca0432723c6891561391639186889c870ec46564e419856289a717ce2f157a1c8c5554e3f87ea204a71ec5510f6219ae01a866e8ccf19ac01b86669c7705a405c4e3988b2133a71bc169017d38d659f8a9c9c67063c1864e319c6227c41a289ce9c630d6c1a189d29c5f1c743968aa8932f28c44cb8a0c9c5b19fc70fc681001d26c64d88a449c37270c320859c9387168c09d859c936f02cc19849b18ff20edc50b49af8102039a4cac0091329269e1db872d132e267e60187f8933b00a4086499b83a2266647a86b10b5b16b4190493f831a24fa4cbc1a316c1265603d89938622) (ReplayFast.packedGroup 6 0x320e19d83e31905425e3b58810a12b056c05f50938dae1fc2848c4471075423e4098bdb0ca9423641b8fd8a1172ee456d508985fe23244dc8c6891a3032c468832099d3074423c8ce8a10f068c5ad50859e162ba2841c77f10c142065f98558802b23dc427801500ce11421fec3fd063e054c4094ed98e6e3b6483fc50f0fed41f602080f8a0f70abc12d507987fa024c18f4cdd99ba16da83bc81320eb17fc1f080ef074141ce76b8f42a0e32ec417f506f8a7241b621484e0a0d7236c1904b958ade2e52834c5cd0b9e1262833c6610c1d2e560338b94a0cb07441a59063979a1f82830c769175d417e1f08645103d047e210811f08354176284850b19ad416e82d841d02420474667505b824e048c66750598bae171a82bc2c11be21ef282ac3b10ff1414e1db8dfea0a3311c3fc504f834a0eec17e504d87f637c4408504b8c5e1692824c3ef0639411e0d18ccaa08b05ac0b283a2a0873b0c44981a6a08303b407480ab02ed40fe25086aca07b0b24100503b83a2080281cc3bf05fd267e4cf82fea06f26e43fc49518592254266ac56d00ce335466d503583460b247fa88eb083540ce07680e902b605da7b3c4d31ece135a818c44d03462572817c6b1012a3aba816c6ed0fe140ae79181a5033a01a4814c44f088e2c2a813c88d136540962a48614a047057c0bb50218e720f04400501f834a1a2a80ec3732037020418750198052009c3b14c938b6e3514358441983a2025c23c8013192624dc49d88471102236c10280cd08320c8a80bc6e709ad405623d847d15d5404e1e983d50059404646d87daa01f10cc24e500d812e27b2805c3a104fa0e9a804c2dd077e3612803c3b11d1140163dd8b7d0fc10a6614c81850485400e1d083a5056237d2800c1a31fe93f2e7e586889fff1dac3448ffd99b23fee4ac898a9f4f3e9c7d74f8f8ab23e3c48c4ff9878605cc2114fd7863e3f5c1f688609fef1fe43fb83c30782142c7d14ff59ad61a2a7f9c36716ca0cbc0298ff1880202e27f7c403073d3fb628184509fd73e9c3444fe9827200b27f3c2e111752c260ce8b089fc7102c05c43c5878a1ce43fc4e1185c223d267fc72d0ee233fc4088e110d5a25946778bb7131a1fe420b87bc9c231dc467f88111fc6203c3968e11131a262c6b58bb70d161a243fb87f90a1e049c1388fe69fcb0d9c1974e118ee233fc407853b1c2220447f181550e5a1eec43089171fca1a2459089bb0fee142c2ac4fe58a7614242ac4cff8ee21cb44e389c5139235ac6778bb7131e1a2c3448bfd19fe1fdc3fc827102fe143c093885d11322bc40d34e118ee21cb47f2880f138e27246b5898f1c221a227f2cfe50ee21cb44c6898b131235ac5db8b830d161a243fb87f9102209c422581271fc63f9e41c8fd89fcb1dc439687bb0f7a155c250868912ae2c845c189bb10221fdc3fc8fe31fb2049c13688389fc71dc4396829f052a2ff44b187bc972b0edc30e82ff172a16327f0c6630f4a207a7efc161016d3f7633d8fdb8cfa003a7ecc53b02aa2ba27ebc31f053e0c827eac57708e616da7e9c1e906d608d202ec05d05c60bfa5e5c5a10b4604f45e54fd188be218a7e7c64d18293b6e1ab8eda9f9b17242a68c169f9710fc2ce4fc98c9a203a7e3c56f0bfd3f1602980849f87019c6378b35966a0bfa7e0c35100d93efe0c0826504893ef62b68d3d0b693ee647089c71f713eee39687ba9f730e3437f88109f6f271c49a8eea9f6b26cc47885fc91c7238c4df4fb3973622f2633c35118cd21ae257843308d1195643586549f6333bc6104faf834634da7d6c80f19a61dc45594fab922e15627d4cc9f181a334a7d3cb2111150fde1fb8fa58eee20425dec75717793e8e2ac8025123903de30285fd01ee03cc30d8b0a929f216c574894f0caa15bc41c84490c36162a7d0c95515213e7e36787f09f3b1fcc41643b987721cd43fc4cff97fa1cb467f868a9e8b3d1450b4f9b83a239ba7ccc1cb0d5d3e5e2ce8f95886a145c2344f8f927220e27b8cf6b0b493d9636d882c9e9f176c61c4f4583fe2a92796c47909453c962b7858a990311cc7c54b7588c6218e2e7859c8aff174c2d043b38c5e16820ffc2df190227f41d98aa3076e0fa41a781ff14da15fc4098bdb10223cb47928863137226cc4df88c911ba212c773838f083a053c466cf7102e9218e1f4857f1022349430e88cd12aa3d922bfc34f076e0b7c4e389c5139a23245db88df10963b9c692838f083a187431281430afd07fe1a783e9076e0b7c2c08b750c8a218c2f68e710ba217147a284711a4a26e44df88c91212212c4aa82ff16c2106c54c805b03fe168c21f8463094a29625bac581069e0fa41db82df1026271c4e288c9176e0bfc5ba805b0bda3d3a792c3b705be0d547c788c5119e23744df838f1a4a053c30e8f249e8b0b7c30c85f11b0e0e3c02d8f449ebf232417f4da98bc2250a1d9c9fd05be0e044138a9f07d20eac1a78da911d623a447388c911be2e0c1d98d7b071e0e344098bdb102206640a7829d15d21dac7af4f93976e234a7c8cc031a493e3e1aa8c669f1b300c17f4d558f0611dc6aa8c149f1715dc2d84f89976e2eb27c3c6c90fe13e162ba88f49f0715b42d84f81815e0cc24bbc5e112ed3dfe1d4838e9a2b02b42ec8d149efb200c3074aef8baa2bba7b9c3e91d330eac74c4f678a86))) (q (q (ReplayFast.packedGroup 6 0x1fe2926cd8700a62d5a925c5df24930dd43f8506b87de453a2d6c5ad19b525ae835896aa48f15b46b750cd876241548668950a48b06340e05243879a2022920c5dd0b4148fe0408312a47b02345bd5037877e400481b523b83c20cba91cc3e3197d48de1b785dd0102382214ac41d08460a5416552358fda3662919c2dd0641261e0bf868a8f17261c3c54c9b99360762918c8f5126548be3c28811053e1aba69fcd3f0fbd48b639b8856a45725643444d7599de35d2914c00b0109489e6788816a44b1fb419841dd913e0772911c5df1f3d48866f287f684db09b4165521f87e6204a90ec723195a1a2c90dc3a9032e0c3290cc18b0381485e3988854a42b0fbc0e8921392ce1aba709c76b1c263362908c239046e062c0e2520f88721262906c5d30b8d482e5d08e4ea413048420e5207974238fa902c5ef0e01480e1df82dd05fd48062ba864918d947fe40981510b6947f61e191fb8c4e1fea8fcc6250892162a8fbcc43102547d68518c2aa3e70db43f851f1868e0c8a89ec2c1227947be39a82c70f7947b62018330a05f15b469d490588f240bc48251eb83220e9a838c34500ce0efc16e907123b1254e42089530cad47a60338304a3cf025432985b49e3f14fc78f4bd392622e0c5e951e5836a0c4a8f1c3f10f0a2042612c01306b630928f0cc69180242da8d8d1b11345477e1e0841aa3bb14c429f87baa3b7065c34551d987de2c7a8ebc4f70c1d47561648422a3a7136430751d18e3633328e7c31100a6366260cc3591f86019c60c51cd887612628e5c0570c214726137841a842f0cdc10b8330a38f1da48e2c71b1b01470e3ef8b370d19470668f8e28a37f05c420e51bd82160e928ddc7230d1546e61db82fea36f18843fb51b5816617328d9c0750bd12b9e3968ae69adb1c746b651b1976e18743fb4d478ada351a8d7c3a9060946b659089bb15e546ae33685c6a35310dc23651a7821618528d2c1f50465468e2268ae6a34310dc234519f867a36128cec9591265466e21b9134a33323d44698b1ea32f15d473f90e6a32b016c6354f5d85c23d720e4c2e7039241228c9cae9078220e28c8c0ed01d6014c05f518f8e321f5a8c6c0810b41462e26a900f09ad462621d849ca30f00cc45181d8a30b0ec45134c5f8346317c4aa5183879a0e7a8c0c71b0e0116b63ec85aca2ff289c5298d5d149545f619990d9066145ee00580869ed33da41c6517786220c3409c9176a2f30c341e5c3c9079600b28bbc28b0059261e4208986a2eb10143d1881e9f4b0a547d251738dae2e42817cb5d126245c42d885b90f0615dc2bc902ea2e32d74356516f86e20dcc00d516d8bca45ae00d84d0a2d319cc33c8a3119fe28ca8b3c65d020e18428b2c5d10b39458e293813d00593afe2bd8ebe9cf323cc2fe8fc7102614e40a6804102320a8c42d8865111220ec07c82eb11e9181630285fd029a046c73c51618ade3b4a8afcd6b0d19457639b8cb6a2b719d47bd51599abe2dc40b480b6a2af20445ed90e1052e2ba26c8ca511b2228ea8aac02512f61cea8a9c7e1166e327a8a8c07b0106043a812d0250c21453e16e914d86760c728a5c1670171452609c8084a28f1da450e514593de286c5068a1f1d12283a8a1ca831f36290a8a0c4c318b544fe11987ef045d44f616388569f17109c7c5513b877e0cec6ff5139827a04c41d15137867a4022815d02b199d44d62928468a267192440751318a3613ea897ced10fbd44b62ee8084a257177407251298a2e13e2893c28305ad4496097810c97cb271c1a38be4a247097c146512184f6096288fc131021d2ea61a082dd17514476187831306e2070288dc65307e6205a88cc3bf10012c262278447161113965b7847b09ca219a889d11522263bd488c51138d1624e488951199d5e2ba4100826f10713bd60e78ef50d5d445e04a85b50292032288ac1a12227066c5855111833a0b84180510f812e032261ecc3d0b1d44362b68b9780ce2e5a885c0b506613e467c88b60a183004c8608edea2131ce4883c3c10ff144160b080b8a10f26e45784b97889a2e5c84343bb8776069418251038cba171a880c5b7038e023419b50ff8c3231a2876c01321d943f61f490f4a1f702d419b50f9878e018c18250f78ca23052877c57521dd43d63bc8810a1e7110c34650f1857a106a61bc08d186d43be32485b497e72fcc2ad50ed88ea1292875c7371e8543a61f98856a1cf19244094fd38dae3f4a872c56d11e9438e3d0865f103d43860a381491025437e15582d6a1bb1f1c40f50db98f22bc2497c84b125d436615a81f29b971abc1cf8dcb12c9435e3b490d2a1ab0adc0f950d385920efc6dc50d18fd60cba867c2c908361fe4866cbb711d1432e17188f4a18f0a7c86350c9830e05fc17e50c78526106a862c2e90ae623d2861c4a921831294297855aa17f110458550bd812e3baa711c8d5126a388a85dc3cd062542e630e87faa16f15bc30e858c9d470eec75150b5880a0e7a64bc3bb192e0bf2859c1e70d8942c63c78830a15f174c2d150ad90420f7a855c255074d42a629d86aca14f0ae420a50a584aa10141d350a3877e0fbc16e833b138e273446488d510960bf418e90a183f2427284fc61d0c923d2c634509d877e106a84dc25b0749426616e833b07da026c18f4f33833e3cca772c3bd1dc92f863f18be10839) (ReplayFast.packedGroup 6 0xcda9fac0b31fb92d0e2a8816b16854fce64c82c3040d3c5e0b98f16a7e31e5c3cc803aa7df225c42c52d9a5b20e7a9f6c3631b6d4fae1d8871d27d30b246dc53e783de4f9677d85cca7c722ac1c786191ded4f863ce879b00754f7e59b8c7ca7bb00ec2049283103d4f6e11b823505020b5a9ecc36325214f5e52d8a65195a297a9eacd9927a7021c01381c097db0d8400987e717da032a9e8c6d90d894f3e0f78409065d4f3673485cca797038c9e4c12b02ed4f1e201881ea78b1e4c9e1c2d10fad4f062b68d7ea77f1c5c0ca8258a1071e048414cdd8ada33743ef53bd83d20cca9ddc61d0c054ee601c8037005a043c27a93b705b21d6c14653b78faa1f3414653b59b0e459409c85250059455e308860f020613bc016489d877e431c20d82fd192e07e40ed889d03513d861df88eb1372271c84e841d15e231a4137915702423d825fac41b17ea0bf29d9c36d06d6006a9d8c5d10b894ebe1e78df6a75b1bb42ed93ab86d61fc29d4c36322ed4e9e1af834713a54e961af89e4a747102498648458ef2211465c53a1835a0c329cfd1c91072455a968d2d113654e7600d84ce87730f8c1dc539b87a60c4a9ccc3a502c6043a9cbc809272b0f449c9c3cf00594e4626d8856a71f10fc2d3538d861a342c189538b995a1c8c694538990222f6c3c351c984ea47220e4c34303914e1e46f8db4a70b043c0168163079e4e0e126839e970b2e1469c5381873a4c629bfc339062239ca9bec7910f2600ea9bdc0752481447e1d2839f02c6447a9bcc56d1da54dde2b8857315d92c1e0e88b06a6eb0bf4180868d0246144442c5373834a1a2c13a82fca6e31b443cb936f891a1b129b6ca9721ce2b3a676c36919d94dae3a08716a6d318c4316802ca6cf02049b2c1370b414d8e16f83531da54d861b2934381024d0a9afc28703894d761a8805ca6b719ec007535985120c4a9abc65f26ab198401d5353906e20e41708ea2a3471c8c8d153518a4a149c2d2534f87de2b229a6c5c31ca94d2e5ae8caaa69328bc0e88a9aa68f0fbc18f43b9868e0ee43f053459a262cbc18f5343a0360c449a0c287267f04f41ee533d85160a2418a533b8cea003a99cc6d509a213342f0801aa66f17142e685d7016d4cd6016896d09d6183a999c1bb0621303e60787baa663152c997c61716f6183c996c13125394cae3ef8a38a653171c6fec053016d2fe6202839f0566207a4b0c16b1bf9233e5fc868c915b0cf40e881a30d1a255c4b08b03115a233c18e8201082e0bf2993c00916ca0d9c0298992a64b205c991ccf10d5d489e3b8922717f94c863168614a6374c6c38b531f87c64c761a38d32a6371a0498cc2b104b14c5e09d830ea62b0a240164d4588f238a46a285b89eef05a47bb53138a8e10e427c531181660cda987c00b01714c363d3881ea53b058494e530b832e0a32984c16b26094c1e22684a2a60b058c308530382060e92980c48b0b894bfe3bc8a1ca5fb0d7c4e852fb94420d1c506489d913a224a97cc40b081200ea97bc1d103aa069a97ac3c1058e106a979c5570896128a82bc85510b2218444b892320ad32a641e8898877326b442589a11606268c46f8bb707620b944559055077239bc1c7838d0a26046c38e8855218e061465452f18032179a83ec6030bfa053c83e52ef84760a32976c4c30de94bae2b68ed185ca3b42974c0b1001d4b9e4948cd6a5cb059c02c4227844e006a971c5411ea54b8604b89d0a5bf028c00752dd9e8a283a928d2510fed4b6e02680f8a5b308ec38152d78baa466a96acd3918664152969c1e304694b465c18d38a59f11346c052cd887e35b2965c03d10654b26143839ea58f062412252c590aa22bc12152c388f24b063bc8d80a57f30cc72752bd8ef2485295dc44d257311e46c052b7941e0b9450652b58a3213ea959c33b19614ac681387f6a55f293452389f323b2289a956ca47034627ca4cbc99713e14aae19d834f13e14aa650783b122894a9e0b3840ca54b185c307813102194a8e0138642a54329343968a46a53f019c92e529d80ae04328a3ca1f228e286a94dca6d0c3a2a3a586c571033a2c3294cd2970c2e183c098851f0c854a5e2a085150acd4a561ed86170c1e04c42918642a5273c84689529183ca0cba947c17702f204cc00c80e8a51b04e41ef528b86d60e9c0c881f2978b2f144aa528989a6135428e846ca50f0aac11b528595022a1c4fc83bf0e5a0d3c6c25283856e00ea940c0b50b8d476639691369fff1c6c7ff4fc386b23f0a0ffc2f103fd35e61a291d899ab0b7466a47ab867e35e23d4c727203d18fe3d480390f5518ee31d80290c7d03de2b780f6a06b0d3c81a527f90163d1293ec72d1b7110661a1841883ff202c0ff4b9585be2e52823c357208d335619f8cd49d470d3c7514fed88523fb2784c2af1e11466e2a3920e8d331a648cd5121831a44827efc0571fbd49ee269854309ad49e61a789a6a20b015c882527780ea016293ac36d1b5149ce23185a4a4e30b9447a526f801206d46cc526d877e343e19d8d0e92432484574526b9726335a6f4cde90f7549a62ec926786e61fc2932c403065d498e0568365066549860048084a4bf36648e7800922f949761db899ea4b7019c19f82fe92a30ec44a852598dc6492a92bc3bf07de2d5461552558102494e1b78310a4a321344d9524f876e)) (q (ReplayFast.packedGroup 6 0x391a5eacbd5292953367d69309007619dca6654d794ca2b0455c8a8b158e27ac6a28a3a99d32ad45028a61146e279c6748a869a8b025c6a254cf8b7a125aa66c6811e7600d4a6684c30012533aa6ac6e91059534e59094d193764152a67c5a1233a510aa66c035001a00242348029021a510aa64ce2f29922abaa65c7f9148e0edc50c54c39ad646ea79dc6771e7551662028f5b880e00ea79dcf5b1f5a00341f0843f07b611ac340860f02d600ec20283ff0cfa3cec37686e728b21914a6194c51026271c6b586891c5e5326560871b158d3cee0b5803b07fe1014a2c8f3aa92b4e9c3f0545990120e6430a4f3b8d0219141f0949b1e761bac8fb8ab115862b24a2c8a3c9e770f84340949b0c8a3cec0cb86150732525440989c717c639cc3f094c786720c32a62c9ff154e2aa451890f519e23572a61ca0b159e2aec5618ac9147a391c0e8895716ba2c3aa60ca73145629d453889f70ed648527adc00d00121a5423683db00523d6c30754bf9d962042a5ec7711535526ea4d8acc9e77191479d868d12ae2c845c189a910261f7c5664f3b9e762ac2a5dc95716422e0c4d488130fc22b32a5cc16b02c6184aa5bc0370072104aa5ad4ad1e8a294c5238a4919fe29328cec12d02193eb601b8fad0072467420954b39e8a2912a56cf4514a132ee5468abb1976299a8ced19d1f5a00dc004865f0c1e4094273810d025a52b4a58c4c30b4152be55794af158d307616f8c1ca95f327c56054ad801a19dc23454ab9436285450e8e291421467633b919ca9531c746dc4c3d987a1f7aa53c0e901d604cc04454a594ea15b45435349a69227f2a51ca75143e2f244f354a1948615b4520549f898612bc2e2519d9f5a00e401b800d001211b41ed8029021a467420953b98d122a628cec65f0c253eb633b8fad001a10fc9dc86e708d2145c57b818f233952765338a0b15862b3c5588a8d157628f423c8e452696255a8cec60f0cb219143409025073220240c986cf0dd21b9c01c803707c210543f58333061a02348ce8813138e35ac6779493291e29945458ac119862ae2a49caa915022a9c6618a5aa91f1a34722946d943a068c501519d94ce2b3c5468abb08f2391c8ce85b8a77351b4812839910124ee4340843f1f5a523ca4b864507c2204c4e38d6b17c6524a739ce730fc1524e404843f0d021f7c55f8aad1c8a2b2a9dccfad28da40941cc8809291e040c1ce800d00120f8421f860f09ce13d4234802d0da21bac9dc819703625194a4d8e752925526e55f8aad156e2b2c87a9499981a3912a4bcacd292b2b3c3ef8b371c8d524e3f089a3134225645c1868d291752444084f3ba91652448e18f3b157d52465548779154d523e8128103006e003432f8af709ce151c23484c3098e1bac2e28403005a05dc2d08d0b23223dac0d89178a8db3eb4006946d0dce1b6c235546d8cee0f6ca36548da48620aaa3cd4791449522e40889c71ad62f8c34687df15595196a328acea8db185430783990cbe51b2a39cab7140251cc5535479959a282c55894738346470aa36c8091055519e40989c71ad62f8c3ef8abf1c8a2ab2a32cacd14162ac4726904714493eb633b946d28e619f481283991012040c1ce9467087e519432286590d023eb4376845f28f200b2a44c1d110893eb67d68aa2a90f0dc49d04fad9c5e4b045528fad138e35ac6778689155252165408aa71c52296aa41c37106194b067178ac9156a2af45558a8728ee4b02a3cc18f28f152065578ab9141228ec51188ad85ba22b2a3fca9f154651eca3eca9b19fe2a62a3dca0b156228948ec8a3ca8f300e416c828ca8e719dca395477956a11e45305473a8ce0f6ca3954759552211455354738c2a0e64404882ca8e328145558ac5208e287aa37cc0d0d1151b6a33882ea8d70c34189836f010d51a65408a87193e2a12a33c6770cbe5196a328831001240941ce83990206183c273818f23421bb49dc5465a8ca139c9cb54658c260e6440454638cfa1bbaa30c35328bf0b74583506185ba4182a2ec8d313461f7c51c89e90f562a22a2dca21141a287c50e8a1928b30d1c8a9545787a200b2981c3cb260551560b38161074d514e0b08057017d514638d8feaa89f2ae430e8a92a89b19c4a25c5c90b8e15348e65449839e511e3be86aea88b11344ac8b93194e2c365ad8f230b262c342c545ad9266234c2d65443a04a360c30a54418b4a016c5b352d3835a4b4aa1fc2ed111950f63cf881ea87702c42e654398ba64632a1bc5d3286602042d085231b46404ca1ac1b706293a360798e8c9d4f0d747535433810242ba9e8c48f27a150c60978110a85f0f6c268542d9cd2357aa15c0a700b150a6052837ea84f3ebc38d8ffc9ccf05941d3896104fa096a361c6c30cc6207473393fd83de4ff2a12c03b03de4c42361cfdd236a1b0c204840b1df51b0e8da881f0d864c42a11c3b7249e238e471838ea843042401d541f874e0abc19b541d886e1672a0dc3b71bcd4c062e79300a833079419b5417881600eaa0ac5a313860212a09ce692823079419a540f8b4a03542ce540d86d2500aa05c6d926dd50260ca8df4a7ff46d433293fea80f00ec24893cca80b102c0578336a6df1e949b75403881602a419a540180ce267a9ffd1b50cc600ea9fed3111fb943ee20590faa7f712549fcc3ff27ef100401d4f6f9ede) (ReplayFast.packedGroup 6 0x3e6c416862f0dce20aa7cdc99d29a245a4a9d84590b3612fc26384c32a7e148c4358f9b2ab6557431886810fd6557c0b39558aac30eaca7e555f82ee1034076952b001e02f43058058aabb18bc418555b88161024aad87a10075556e706803a9f372674a689169097e148c4358619087e1e3c21b846d0b3618bc9b48e0d0d02209497c8f9b081a4a9caacc1632aaf01640074f9b8dd61b441f082b10d02003ca72899506723e6c4dc9557160b294451d8ab915962c1450455578ff60ea418981972aa61a3459089a90fc222ac52755539156291a7cdc8d517c61f845278a07156e3e6c51c51698a4611bc7ca84690c62185c0059168aa7f53444ce953f02d6181c32c952b007554fe4ce852310d654fc26185c4aa7f148c23785950b8953464ce94d12a7e18bc416899d0a46554caaac6e72341554ea68899d2a7e5546317882aaa9f00dc209554d9e8a292c5238a51149e4ab43918cccaa871b9c41654d1903a5342a7eca5114762ae45638e89141153464ce94d1001610d4a9b54d1aa7e55144ce93690c5e16542cd86310a4610fc23484c7095e1714aa194d10dce1bb436a94fcaa97339c08654fd881a05dc16c94fd0d06339c0c98195031e02e41468b6507b15506aa08c4529b75324a6d54d18c3220c43688683032a063c3ea828d075255245568a4f157e2b2c39194d116423912aa4c7df13462edcaa3c7fb1545551601b81631b06185aaa1c99d2a7e18bc3188039006a360c30b810d19ce1b543688830aa832ab45658ae7158954fe4ce91a98a4646a2a9eca6f205e2ab25cdc95f16422e6c4d487df14ee335c544553b87b654eaa45ca79151640bc5654e478fee26e44d98d6b1706391c344948aaa7731540059537a972185aa6dc959176e1fdca5754b9826245a60b1810c933b1a544ce4bd58ee22e1a5a1c3cb062526764ce9309297254dc8b4952729b62f545a194d988b2003a5a1cf95168654ca8b4d5370c8a2674a5c94db17aa0f8421f82b9080a0ac41ff867929b254cc08584ef1f2a0e94261937b07520f2c2d08079005a0f3ca9d86e70dda5204a3d8813138a2edc3fc953d0e5a45a450c90a313fd54f651b8a052146287aa3dd47b159154ee41486eb290254ec5668a21140e47d451c553ba92a26845c1881328f154e6591800eaa6f2f54a6d94b92a6b2c8c8eb800e8f631b9c36a87b0aa671c5c1ce8614a9731a54a5c55318296215aa96c16b2a59385670a803aaa5b207420954b9aa5a4c2420994db29724c2440e952f8c1e18447ca94cd296154b65ea94db29724c2401c952b086e3e5400784c3095e1684a6680530c222da440e866e966b1f8416f8b34a9730f6ca5c952b0076183c2a891a900564c6aa95c2b91cda4c6aa94ccf121e9549e01d8549234d549632f803aaa472c8ca7c860e913b432444e541b949e2afc5658ac528362882a85ca5f14062acc542950b13c9548687a8a4905be0edc7dc924eaa3f271ca8eccef2a1d546e5608a3b15723574504542385be508aa8cc5cd0b8a17647ef551194a65444567517f949245fc4f94f199e322892a8bc517086a119aa7bc5c729ee1712a8aca490ee22932a89ca4f159a07fc510551195862b24a0d8a24a28728b48a189f8aa1f2a7c54d8a9d145e53744fe54db8d2a536aa86c07b00f20f64146802caa1711e47bc5509a39e0ccaa83cacd157e298c5448ab721ea11e46788cc0aa0b292c38e8a4caa072b0c38e8ac8aa0352845218cdb13a93d067a089a299d70b7c67554ff9cfe43d2a7ec0e5065203b2a7dcf4514a5539e01c840ca9b7539c5ea94db288553e621a800ea9cf267498483e129ce2024a2194cd025e0ecc94e84c30fd23e543078645103a104c20782b506660ce45528813138e2f8c71552ada55a283a97fd2ff14354b0e5448ab70e464b0aa7bc0b329e7124400754e7933a4c24a73841329e600e4337882b1b0e5334a2154f59c8a2a72a79c0391b06183aa78c057017153be56087791571539e40e94e6a9db296c5188aa9154e2a046a289e0a9d7292c5238a4f22a62932a74c36f061d539e4ce944302c653343078517086a52c423454e58faa1bac0e183d90519538e0e1828ca9c31854a6fc10b001d53760e88b0e933b26741ed8bd50c2a536e08594d9886e003aa5dc353067628e24cec3db2972267420983db29722bdc01d549b82c6104a7d6c7df1541267601a83db0c2a526c307881d133a130c01c8fad0cde172494e812f1011526e1ed86150c1e526ca5d54cd80aa4672a5dc3db0c1e2074416549b806a2674373881d105551be5518a9f19fe2a6a717ce2f0ff1519e2e4866e9c8f391c56751ad94a2288c4aa8a08933b11ac237800b133944de014802b07b93eb6257843308d52f5633b8681299a3eb4984803b080a510c1cc88091b06183c32283ff07c210fc5ea867d1e7644dc37491ad155e2b3c5608ac710261c6ca3751ad9c5e46b440989c7138a35ac5db86890ff24bb61df8a18a35b2ac45128ac9235a391a89bd481226e204ca6289c7227735aca4751379562289451e8a0b1c9a44da79dc7eb1c652f56a668f3b28860e644048fad1b06183c322930900760ffc20283e1087e19f4a4d8bd52276406c8c6836f25d944ee21f949b0c8a44ec5678a3b17ca204a89dc43f29361914a338a25147a393489d4bd5a9762f5456754bba74e5254a5d89a117a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2932affca491c7e28ca71ecc5508da0f6c014802b0c2a3aa494e8e490012172471e866f0e2e00e412c55fd8f4639b2afdca3114320d0417f55f982ee44aaafbd53b0b4157d6083800eabe73d0441855f1abda00eaaf7c68915ca493aa65d4c90fbe268c4ac8bb7295e1a24a6555ed83ca0cbc19b836929e157ae40f94670c1d57a6a64843f1542579e3ef93b9934625649dc55e5836e0c32af1d4bb28b556f6187822306255656aca944322821682a33c54b1b05419e13e83129e831ec47a090672b32208ca3395810dd600a428b95a30c2a571c75488090c8a03bc72480570752367c9be95bd0e2e08ecaf18a4507d2393c7668390abc7294c5668a3d0fbe0b941f189a311be0e2aa33cf412b2212bc26190672b32208c40487c728ce117c80994b2abc30fbc5135467ab3211b41ed80290056183c30a8ea9277e392402b803928cd577e1db8392abbb1724aedc053001d57661fa8b06abaf041c70f5429866e0cbca14800ea0cf419c41555d59cea2fc2ae9d5c90059573e2e495cb8166387aae3c60f22821852ac8c6790de9419e7a090670a4621ac23484bf1c1a1e3c62a93692b2257063d890dcab3b1e3c86e95918cc2181c736803a996332c44cb553b8c22015470f54e5868e571a833c7b11e824374330878f20ce1bac33c95c10986565c2579575098e1a04ae590232b9e0de48c8953b08be168401694cd29ca1c5430a553b887e0f6c38b8615047603bc5508e310fc6268c46f92b72b225674a9d55cfab9e5746ae285a0ab9f11b41ed802b226e18540e095cda99a0c4aae5c02908da1684ae4c079001d571e1f18b06ab831ec47a090dd0cc21e3c83384c30dd62be434095c12b86117c2d0802d299a1854ae2871529c9571603d800eab870f6c01d87170c2a0abc94e8336ab8300a423685a100fe020c03c837f2b69419e3d88f410cf21e3c7ca846908d6568c37a87170c2a419c014802b0cb608ec78480ef253a533419b85a10bd244dca748aa10fbe268c46f92b7148a56761c9839507620f8c51d52b79b124ada7a0d59d2b3256ac7a084c32b7e11b41ed8615005239243688ce6ab7f510c1d9914182ca53327a0d59d2b3256ac32291410f623e54234846b0c2a00a440480ef1c924a741d48d9f00aa56f47a086d319cd3d064ca83391e8239044e389c517c6237c3f38a4f1b6a28e27a0ca53159a28f43ef82e507c63d02aded5bd0dea0d8caac820f066956f635d8336ab7702e419855b983de0cdaadbc6590cba26dcadac03b1eda003aad9c3472976283284ac0ed132a425407455b194a22ae45608a3b2b5f1de457a55ad9462395c34455ab8c1e56541ed55a9949e2ab455f8a07159628843918c5eab4f0fa452355a587d22922ad1cf9508d2148c30755a187d22942acfc3e9149556768a0882aab37068c51155998c5e3152acbca511596282451d834b07c62c12acac60f2a5e00dc6c151418f62450486e86610cbe564e34181950076064c3ce87d5057556465238aad14320b7c1d887df1d060e4aa6dc6150052552aa3dca6515722b2c5458479274e366a8a0c6d10f2a3e54234846b103e00a401593210faa198432f810d001200ec7cdc25d0d760aea6b1d5530ff635dc6cb47b1886e1ec24cec99d0ee21dac559499d956a1de455e47b18d2a358c4ce85232282562c7cd861907c210fc435846d08d218bc9b484bf0dda1b5412894db0d021ec427a860b074a0ea41e593f928f5563e1ff803aa8f75204a3d8d1b297d1ec638b82b90f62154460dcc1b001d536e20284072af5358e34a8d629c8f3bfc9d84d63933a148c8a0958b1f36186421f846d08d2166c31793690dda1b54a6494db1c8e100c6b1948109b21fdcac6c9b9137635ac4b9868915522aac7258aa6a9b72d0c0d886829c8f53241f094db138a52fc7238ace9ac7101416c8d630d060934a2c828d0cbe0e6430b558b8db61b9c23454d1aa4a5342ac4c2b105560a32a51d4a3150d426e1ff909aab0f1f7cac2c9a3176e54f63fb8aa297372e6ca9e8a6f14ea327c539553d973651a4a9e902f157e327c5625525880a54928a0c4372281560e2a9803aab031b7c3758468aaff1054aa2c16b2a89517e5598a0328be28d2ab9c7290f02215a8a0c99d22825544ab9557d8d02555aabbc03b26fa13d438b4d219a4238a28a0c6952281210e5108acb10865172aa0ca8b144628ec3d589eaa2832674ab98f9b0c62101c0bb8403080a4da4317859b2282148c30c83e1087e21ac23484c7097e55d4abe828704f655043759577061e0e941be9453225555f62019575080e10141f08b432aee5506aa0957b8076383632f87a11c1955e6a6f83a4aaef1b44375948106f203b4abb82510f1e55c438b55779c6255dc5448a39144227a404b8d64aaef1f7c4d18959291e28c455389ff28be2862abac65b0b8955ce4ce869518a955c627a803aaadf1c7486b4f9b8d2a3e6a8a0c595228155b69548a22aad72eec3ef5537801613dca9b556993422e0cab2c81315495416ab295050fed559e53c856d151555966929563943e34bc50e555f86260c341b28086aab704ec09e8312aab30d8c1884b898ef20d5c5c454aba956287aa9fcac114ca2a2c55c8e29158d3cb652c8f2d1535249e4938cd6aa5b0d9418854d19036154a7cdd4d1133a3e6c303952b2a5954ee95691c29f3726748b4953b0c5e) (ReplayFast.packedGroup 6 0x1b44b4f548d843e5704a4656a39c8a2b9465655b79596282455c87792b6d5a8655689ff292256daae0c6950f62087c3f791a72d3e003c3408af72b82564ab4fc21f248620c2b4ed22f10ad5a6e54189f9150a4af4516562f978e0d9cb1795b4ad131da49f455f78ed628daadbc35d17e15666b088a388fdf145c1ed83cb0d460e7c1d08b4302162b4412694f8843f1ec421f821f185a1a543f7959910121fa43f5882707525a246cf846d08d20eccaca86ed0daa571cafb85492b6e45147a29699948e27cc52488ad144d56deadb866f0d0205a48be5689843e1fbc34a95990fd2202480985172d12571c1d956898fde1a54acc821f1012404c28b87eb08d61bb4ae39688ad233d14b1a81ff148e27cc507876b284d59eeb1780b88fdf087cb3d8695185a5a4437487ef296519ae01c866a8fdf1b9cac585231f2a44dca3e85990fde0c3aa3ed5c70b414b065528aa328fa4b02b4bc77124295a560f7832ead27576c8be5691985a20b2b46ca45133a547c69c5687a8ee2a1ab42d5c72886360cb3fc03729994abe50d89ef1b2a2832868ca3515663a2450150cd8ada29fa616c21f21a230b436486d51f2a11a4866846aa1a3208410f4c2d843e59ec34a8c2d21a149e69578a0ea1a33e5423490cd8a46571c3f485a0985b1a5410f967b104a433421f86ed185a2944b3f8aae985b087c37687b12cf61a5441290cd087e30b430c936924f2434452392ad149a4a845078bd915ca4462868d669137235ac46495ef21a22aac5028955143d57be5538a0112aa286a868d68d21a25324a478aa913fe435c50c50d1abfa1a040f990d0a4f3181c40f871128cd30b637684c3104a433421f95950b42016c93c8a4713e64ab45268a0f17b20efc1a78c2ca4f357bc55a8aa7140249e450d55efabde2aac5028b8f143d57beb42956d200e1cb4af756858d02576c3f5917ca19b43347ca84690de6148c89b83712b8e0c3a866caa30dda10fcb4396850c32166cb459691156a2a9c5008a330e5a4332b48d68d140a28dc6ca968f9f2622aab46cae7200f27fc8038a30ad170d9cb44c311031e264ab43ca4713e6292452692a10d1225644c58cd90ed2292c3f58681132a003ab42c4c32b2a1684b41c6812b89351652c8a7f145e277c6a28a9cacfb28fc524967d149933a66748a1eacfb290c4ea8a271a8a292ab3dc21f0d2a3154236846b07b61b9c3768a452cf659f2b40c9f724f2284ab3ed67d153d59fe5048a23171f068c5c78954acfb2a8c54c89fd24f2285ab3dd1370056571c189818f223959e62c58a6caceb0ec4b3a5677acd22a8ab3ace89145559ce4fe9007145d59c6189830d06e6021ab37ca7113ee365451552bfa57e22aab36c5c508e23302b35c9a3176e59a2968d2d1115536560e88d94acd31fec1d88c69141d599eaba8dbd0a9e1262b32d53f2cc71fec3fb8d970e3a22ac52656618d8e20bab2fce9b1a7159764f88ea7146d56c675786b0aa37546c67895b0acb7025c74b5659949e2afc5038ab714721de46ae8cf115e957665258a032bb228d2b2bd0fd1489595654e9653ac8e58b2b28c32f01a60cdab27c77916fe3082b26c3e9147d592e0908422ac9326845c18f119e22203ab23c77915355916409959f0ef25692b21c5c72c83153424c563f933a26845c1963d902228bc1fa8a4496ef2ddc76f563b9bce2a7ab1cc71d0f790ee65298ac907722b3ab1bca4b197229220ffca4d03fe287ab1aca4b03fe2872b19c057001d3c167828a52ac632b343ef89a912d232eab12ca4b147e2924b128a4cac5f05a40b086129e0f3c1c53d55ffabfe203ab16cd3914895766172834b2bb158ae1f48a44ac530d4c512562786c60c321dcc3b91479087e34a821eac4b38a452156238c22185432f8d82ac43053407d561f953658766108a58ac3700741bd822eac332a0c66d89e2ac2f29149b18a16a9b7268c46f8a4529b628ba8eac9fd23aa2a7ab0aca6d14fe285c5e489deac270e4c1c7829b0489570633095c0ac2328a451b8a33146a4704516560f86f2038ab06c4791955450e5218a2d07c6450ab05ca2918da28cab04ca7114d231b452a560795722a2c6d78a64ac0b2a74b01cb0f153557ce080800ea7df4fbc0d355c387c628daa9dc3e31455540661e81251a753d0616489fe843f3d0441795f32b32087c75483db1f2a130c1d980371b061984a9d546383ae026480a545d8d02576a970c9a1292938f6a808a26843f087caf995991e821ec4a3186ef0de2130c26384af1c7a202422f83b32a5e0ea4809805b299a04e441783d7204a196c40c828304fa1a04aed8217256e4b845278a211472003ca5d937b07c60bfc463945ca5c3003c9bd803b274e0aec3f381c7134626844638b03274e28bc17f832125c2285271ed59908da0f6c014860f0c2a571c94e86451c7a03bc32f865b00761e8c38b95c3101208ec1d4817701ca2a843ef89a11262268c46f8a2f2a02536e17283e30715518e33c821e9f370df44c9421fabe65664ad58f41043e1bbc26195bf08da0f6ca6d4cd599aa27a237cca6f22a629ca10fc21f1e8220ba10fd5f32b3256ac7a087b10cbe196c6c195c71f3620241d984c30bd2206401d84690df2518c0f3802b1b3e09741b782bb043e0c427cdc46d08d600ec01586d90f4e0b6c33e8f9aac030d041ac89d2abff57fc3b88a371c7e)) (q (ReplayFast.packedGroup 6 0x5916304900b26d158ee12683a6811310dc044546f954a51bc54c5629ac762a72af4c6590cba00eaac6c5510f5d5606b0f8a7eaa3f547c37c54c194be280c5428a1d14e644344f24d8585ba3612a57caa10fbe2a8c4d18959153a391454c54a3a24a5732a4bc37f066132465158c9113b152361f18a46a8f3591440753939012116c9c94ad795ae297aa39c7e113422e0c5f888130ef2542a9c1c09724654b0e154828ca38f204c2578cd3269d35466158a309833079415d4ad794e62acc54288ad8ada31b23f7c34715ad12be6158a34811312bc10f87ef0f6210fc60c8d5107520224591860f2a465ad426c85170cfa0f3cac586952b460f6ca6484c30dda16848a481932ca25634a4040899aa20ea460c84af043e1fbc3d886451daa469c30a8ea902060e6c96188210fd21fac4138695001e19f40c9863f065e022432c803b05760af45528a9d133a203c4e6884b115a2ce46ea48ad943e28dc9a7833b083502261e7802d087e02fc8e3846b0112131c37680e9153622b44ce94c529825a6c2b6880f138e35ac494893519de22ec34494a31dd61abc18d871b1469471e21f845f153a2a6c9c18a67151a2ac45648479238d4e0e4ce880f138e35ac677949319821a2438d9686a587087c6a88c191daa18541cd81031d52469c25787ef0f625ab433e92c30cbe00ec34a8193104a4e0c70b846ca70753241d4843f2706130c376845f0b4200b48a482832ca20aeca4087671c5e26e46b58cef0d12335666a95ad19ee27fa9c1ce1708d14b0e10f8d5118320ea4b56867d0c8a10fc96186952d76267440789c7138a35ac5db8e2f295d4b0e60c821f0fde12bc6a88ed50c2a040c70b958a9aa3306410f87b11aa2548c9c196b49aa33b54a708195073d306610f8921043e1a04a7087b11a02087a257c7b1043e12bc60c868129c234063068d509977198408590a52a4d3066257821f12432c8c70f44af98321ed4b3d84af2d6205f434a821f0fde1ec421f95e90c8a3b5430a8ea925861fcc68081f70dd6560427f880907520e6c3e387d528ca00ec29586591976248455f8ab72a0e0fc41f983ef230e2112490c7df134626a44d0895912d22e0c5e8949323861a24139880f05462a6c3bc873d07e6248265dcacd2c5232eaa32c1df057532ee3f089ad1096268449889a912d2299c55d86450cde2a3465d852b1b5e32046368b33218e012c64d4d01abd259ec25786950fde191421f947928ca288455f8a07155a340455b5465abaa5a8497f91c328e6068c3bc8a02a587087caf48ed51d523064b3d84af2d621a543d8843f28ca1bacb5f839f04a600ec32c9497291a5b0455f8a6325862ab2b60c7df134626a44ac896929ea524ab5fcc1928ca560401587ef043e57a476a96b70c295af63918a9cad772ac456196a3159d519625786950fde57a4322967b28ca59247d655e9895e087cb5887b12d6a09341cf83cf1055335655c948f154d3066257882e8df3267440744af895e087cb5887ef0f621be4411962302064d5c3ce8253073e0f7c167819305751be63d895ea895f087cb11810302125ac400486952cf61fbc3d8843f0de21bbc26184c7095e55d4af586450cbe00ec129839f075257a41e7802d02ee117c04495f128a6516caf180e50df229dc51c8cd515111be63f089a31726528c37c8c1913ca454c4f056b9957e2b2cb518aacab1b563471756b782060f7ab5ac60f0c22145c081802cad670fbc51a56b1843e5abea9196ad9daa5382ac8c6d10da65642b55c3cf101159ee33c967aad3f2afc5548a1d140628d40d18ba8acf7087ca21810b1fb53756669876b1ba958be16e8a371f5e27c2456cab1141628944568a3ca2bf2aec5058a67151a28f420c89ec9a531c746948de69a03068c3bc915f1a01566e10782baab27566c5044fa785ba3e9a9a7d34f146d542e1f78a32a9db25bc381549d956a52261df8de6920b095c1d347ef843e1ec43f789050a46166c9b48dc9879637245a14905ad3e1fa43f785a100f63f6c3f785a100f6463410f969f0d2a1ec4b558f9508d2568c9909489120a003aa44c659093258bc7ef85c8920b5a7c21f821f0fde490c34a918d0f621684b5595a30c8a3e54a768681105a1ba403d967b178e52740ca839f07525314b4d89052d46282455c94891475241652f8ab313ca280c482950aa98b28c41f794c4a9db191475485a100f64634b33865f2c5e003c9218681032a564c1cf94d729920ea4a768fcb164226ec71754eda9da2aaab55c0830d2a117c1e5802d073e09341288682ad3f087c92187ef2d3e130c2cc96ab1f2a568c8d38fdb0dea5ab40d6800ead5b1bd492985e90cb620aab55c6a32d5311945a1569f8fde1684b4f96a780f63f6ab4fc7ef0b4201ec007821f0fde1ec4921918d0b42020c03d86952d3e145c22f801d0dea3aa4b5496a715ee20aab54d6a90dde117cb4f56a988ca5a7e1e5802d2d3e0e7ab53c1ad0076094c0ef82d1073e0c2411747ef843e1ec43f7852318aa0f2c351839f07420c4c0858ad12d3f0934007564f935225a4660548d95962b3c55c8a8b15822994b2787de8fdf087c3d887ef234e490c21f869508da11ac014948d0dce1bb436a800f0d025a7c1d494c915321a2459089591376262c7178a0915722b1c56096a58ed23362b4fc39f031a59c2ae0cbb71c5d523634a846b291a) (ReplayFast.packedGroup 6 0x268c4d08be3176e231c46f8b832a42349492785132e2641cc87e8a02a0e70edc1f48ec906ae20444098bdb076a41caa90c9a1170626a44b489a3176e2f8c51f8a4913e6292cb1b83570ef254846608bf1184211c429d84750c8a05545218eaf05c6173447a808d015a01145f689d4ae2f39cc4d189a913422f8c5db8969170645fcb8b8a1d143628346ae89eeae2f5c5cb89d71315655c5eb8995d897132ae45658a511582282451183e917115c565d090f4ae270fa4a90534f9026203c9a787712a155c464ce8810ae1709fc1cf570792de1c02b81c969161d581e41487cd1dfd557e9b490249bcb4da43084c75a1ba1b7432d8645160e1a5c33b86750dbe31d46f296e52a0e537c1d3825b055e0cdc0468aa10fbe26844988a7f14b236bc7758a70aa0f009c80583c90216557a6f2d0dd0cb6191430c94730c12181c1d483cb07920e9c990825b055e0cdc0469507159629dc54487fb1bca3baaa83c7df13462edc3fd960698eb196c322800f02160e841d48c752dca2a843ef89a9134229fc4b4893114b22a6c23c8c6d0d6215b46164c758c3231d455b8acb140e298c51c8a890ff611e44dc8cef195531d63ef89a32a0e2edc3fd9702960f19dc33a86dd0dbe5c441f0840328b2197c007810b1646185c30c86cd23365c4c5838ab7140e5c1c5104b079cea1f9463a89a9143627bc50a8a0d12d25c2c583571396f602340538e312e2628846b28a38ae271f9463a89a1143627bc5068b0303a20c8ab88d0dd0cbe19d48ad810b20160e841ef8029027a5c3e27d91a6ae1b11e452c5527aa4e2c8ab85c2dd142258344f75709adae2bdab83ca3918d207444dc88d5229d51cea3983a0ae072ae453284791515541e4d4896913462edc3fd8ab9141232ac51d54738c12437277fc673105e2a9434b86770cea20ac36e86df28e6456c0858eff248642ec5e7862f2bb601cc1f085eb289a541a77fcabf140e2adc510834f2e0a28e4b818645108a071ca1483e108020ffc77f9506ae07042c591846f12da541cb6cc3e1201551ce34b882b28e60f3418683390fce268433b8675001e042c5e783e12e0151ce34b86770cea20ac36f80892e0e1914b81970910121f4c1e883cf005a14a4306947327f20e9c83d9428a8e739d4a3996d8ae1325b430483cf20162584ac4803aae0700dc01c800f2a4e042cb8157078cee19d4007810b16465c0e4b6970320155c160e88d5d05ba2cbc824570387c23d8c4d0970197062a6c87a8a9cadff0e9c15d9420adfb490c0de896ca8bf517c50e4c35986a2042b7dd3690b495646085959116455be6aed85a2adef1844307810309d600b28e9c61923a55bd60858b2320160e8430b9369027a5bce28c8642ade30ea496c56efa6d244b62d2912d0b395bb616e9048a5934b240df56eba3361732b24c6452c915ba63959106adc71f7c4d489a112d22e0c498880f102630543bc8a5f150a280c64084791b5e5b8c6365649ac921f7ab73c72b16155b962ce85a5010217a2b71c1510af256c2b70c00902162c8c03d95910c5a5b7e0de8b42adbb18b45a1446f8cea19dc23796dba36a456ab6cca35143a0fbca2f56d789e2003ab64c4f100754a8e01592a2acc327f454e8d5d145d448e73a8f6313422f8c5c19122ab23185c28c83cb2ae70e841d282b104b5518641d88b2a353310c87a512390224bfc3d890f51ec22ae23d8cf6115811b3655c8a09159628eca308a228d974384ab946a3850e0f7a237d19b183511b655b8cc1157d02260448523043e11b436496c888db087c23680890a4618643d8843f235250f486e95910c5e1a8c237949f17351a8e8d4846d0f62087cac88089100e18bc4b6943d103e519c3d290dd261a1a8c36586cd18b60b6400694af224556463d8846d2352437441854af8076042430b51a9843e02248d4862f0a4652bc23786d1105d52beb30821ea353087c34a91a92b2220a28d4c43f295d087e10f869523520222b6ac3bf14414b0e96181f2ada30fa4782560f9496294c5248c87144d555600f960eaaa327e45418cf71459457e783915ea9e30f2cb384cd589ee003a616c9f703a228aa25fcc691439087e10f84bf086e30b225fd55108da0224291869510d64ec410f87b1103e1d9c3f590dd0c5e4da42cd86310b2a186421f8dc92342131c25f84590dda402c084817701da5554a7894c90d0609341cf83a90662520440089b91ad633bca478cd4aaab04248ba957aa58306dc188421fa58210dc10f547f95ce2a62960d55108da0224291869510d64ec4aaa862f26d2166c3d8843f1b925b4431f92c1201612fc22c86ed0216182c084800f0aa6093401d947f073e07ac14182baada319fcb6856d38936560aaaad5552aa30224aae87b12aa211b486e56d1a6d21a04a6f900aad9f2aec5058ac3147a294ca6e8b2f1b295b365028ac71556293450f89e703460d547c8546da8da2aa2b65c9f714e629bca138a12ad931b548d0553d964226eca9e5691ad2253eaa36d46d12b9555604485230db65552b63ca3f13ea29746ca8a28ad8b2a8cb61d2bf14894b0e15792c2ad8340bc53f4b3b879e2ceab5fcd2f15395aee072837cad63311cb3456ad8fbe268c5db8c69142d5a863ef968793462edc6b18aa2acf71f7cb3bc9a3176e59dab28d00113715546aa8808888db10dc04487b1043e148cb22869508d9))) (q (q (ReplayFast.packedGroup 6 0x1cf44ba897910ba01a47ae883506013c2e0d183570fc2268c4ac868d088e411c28889a912d2211c77a89ad109626845c188c71e161e0caa683f3219555361ab886112ea1cf4010937305c6444a865d1c90e7a25d44bc886110ba43841de841c9e17068c1ab87e1134625643468447135225a44238ef506ae1f844d489691f321ab435789a11706268c5f888110a7605547ec8eaf1e16432a891d123153546be31785a51012016c8d75531877a0c12891c7791db20ee437a95d50c8a448c31786110f9a0224a81c59d0b4a17747b551239ec626a44b48cb913422e0c87a829f0ef25754660853b134625bc46389591cea17b4891950313de284c7ec8d5d1f320fa465388b112223c2c47a82ef85de000c27087010e121c9c14c5503853e055429d87a92a0627dc430803307de329c42a88a300d244440ec55038f520a7c29d83e9208e068ca81552185321c22891cf6313422e0c87a83e1135225a466084711972071c3bc95d50c8a531489185c5065e175c1bf551b8a76055432a51238ef227fc50c8a6f15020d5c3ef93790ada2fc44d489a105c62f4c32989691972330423d8eae9db30ee42f691231ec6268c4d4895912de25a476c8ab9155e2b04ad08a092b6e53bc5118cb91982564c1c083f10f52411c29d95039fb21a3439288b11222109c14c84e10e113b661dc8f6313422e0c4d489691346231c5db8959224639d437a95032a362aa45598a1d140612fca47922f07e60f1476c83bf0346186421f830500b604942cf88390b9e2ba487b8a84aa370ee47b189a3176e53943bc95d50c8a2a648e9c96f176e35dc8e98b4aaa070ee473a8f63134625645db88c72a0653943bc896f22460f84aa68a99195a1c8cb785503955228745018a73097e523c1df81a30b120c12a72ca1b19122a9a8bfc7fb1aee4bb277fc0b3090e003a6cbd3a9226e589a5f6c35d06be273a5c2c07b0b490ee61dc8aa4959b25bc3808a9c82970b9467592b30296011c57643b9877220ba22ac97313910ee63398aa107721d3477f86dd0dbe11545f687df15362a743bc8b8488ab115454d83e92352576222ad17f19e2583a1dcc4551b2e2b345678ac90772540ca7281bb2c4e19cc1d48ac32a27311c6f354e5ac0e11546cb8acd0ce65392a81cd972c0e11543398a0b159e294c5648abb1586540c3b4939e877311546cb960707722b32a88cc4112e153966239510a73f0ec49f44d979b2e2a82839c5dd15b9365e6cb845520e61f7a97fc0a5001d41ce4d08b83170a393c40694be9b2f365cb0390730dca19cc5f6cbed0fbd41ceb038a5108aa27cc3ef8a49149a1dc42f689a3135226845db896f12d22e0c408880f0ce629243b896371496073c38e8cc11a5e1c047ec8fd5085a141448884e09fab477429d898d19de3302764ca4913e641945134d97ac0e11543398d9690db001c4364d97ac7e1f7a629c5cd096e171a5c4cde526d23dc222ac67308a925ee04196fa88db210448e846c8d970edc16f838c8ae70efc5b344a79e8a2922236c4a5094e14242ad44559712581c36e86df08da2aec5668a53159e2b0c5058a670ae61154b188a8d039e1f7c4d189a9134226ac5db88df12d224c443f8c210ef61b2c1d887fb0ff2144c39586ff071a0e443ec811b2a6234c2365cbb7151a073c0e38a5307c20ec43fd87f90a261cac365808d02a20cd4574833906ca20e44f681250242314a365c4790b6e3f546d7857902aa3aba22acabb0dba299c36f8a0b14a61ed43428bf306720d9433a86770fc227b400789a3135226b41d88013007a02cc5db890b12d2212c6ff87fb2892144c39586cb0ef6115420e817111f305cc42b445587c20f9c9888ae91082071c47c8839123a1ac48fe90c308ea1152365c6af0d5a071c23b8475066e3abc1f091be8ae72aec5058acd147a0b94a72446d9712581c36f846d15722b2c560951b17e60ce4ad0971488db2e24b0386dd0dbe1a7c2b986cb14c6293c55b8abf0ef2281c5f9833906ca456c4f4803d1a720ec41f489c7139a33bc425846d1972107423b847502e23aba365c7df0dba1b7c4d489a112d22e0c3658a01140627d43bc8cc1101e308423886452db627e2365c6dd17da26b442589a11706268c5db86df0f6a25ec55986cb17e719d433b86972d260c42365c33906ca56944f18d390762415420e817323922f6c365497b97da26845c189a912d2242c4d188df176e1a142f68ec914be365c542847921ee5b8c32983b10ff61fe42898b850f0a2034420891d129625ec5f9873b094600847ac862905da1104ad84d97935a212c4d08b8313462edc33a8677001e02cc8be833906ca365cacf89e51bfe1fec20d841d02e6144c9cf4ec98bda1de46608cb921ea5124407853b07f23b242d5847b11ea0bb47574ec987f219525f6c9a1170626a44b48a3f1492292c3bc8cc11842203c2388a430c8a5b6a2b9d6590fbe268c4d489a117c62edc4b48b8322fe3b242b98ab314660b941fa83b11f721fe22b9d5d91aba1de46608cb921ea28a4610847708ea0fe45168eaf05da23d42b98045009630b45f6943313a51a7e34f821e9d93280450195af13e12e26b0386df0dba17b45c48acd14a62b3c5058a2505be0edc1ab8b670fc2268c5db88c711ea34949278ec90b0a0ed42898f4297132e24a899073141e4bfc87ecb850fbd41ce3ef97170bda) (ReplayFast.packedGroup 6 0x498c75286590cba24b2a15c10b28555cfe99e9368ae7b2edc3fc91fd11ea0f04b9dc85903065ce644b81a6ae6f0be43465735adc64da2b99c0252e63252c315572f86823232b96c133026a0c3ab95c9d5115627aa0e5c1cb1549588616f83b716c20bfc0ce8fbf008a584cb1086caae53011403657278ef62ccab91c5dd23195bcea1f885489cb23d417582ed12b216bc3138855121e5bcc4198e4509c950fe761943f10655c8623886b0ae331df49625717831e0702b79c4470b0623d417682eb106559263e68808aa3709340d893b6a8af071c8314d5d8c2e04ecb7943b985ba068c19e8d5d0772259287ec2b10741421616f888c9d8f09241cf4b99a8861692586c0ad1731164e6fc87931cd90ee64ac88c71d8e23d2132c009010d072e0e58aa0849f22bc14c41cb849e5924127882b03961bac1dc859304ca524458690fd148d2c361c087df1552296ca488aa70bda268c4d489a112de25a45c18cb91982371487a829f0a7611d47ec88b11222183c64584d9053209a438042659536093cb8c81cb049e1bac0fb85ed14b209943ef459383ee17b430c863312da18bc13087df13422e0ca2b85932922546a2c9c9a116062e0c4d181f70bda42145c9895903ee29745598a71194e11346248b0d0b2634ec0cb8a1b2086016c3ec9013062a55640bf8339209228caa2bc7df153226845c189a328ae42168429716a8af2e4c4ac8a5d156629c4653844d18922c342c981971436016c5a1508594b2099654e877904c9093e55090851056093cb9197210fbe26845c187410112204c1f096c128ad5c864b686090fbe26845c197212e4b0f3c12883a4849f421441581cb049e5c8e3ef89a117065c867278a44a10b2a841dc882b0396421454c551bab4e2042a45c3ab06a6106a842c645210a1d04044862f0c22183c40491d70b4a13bc56895d7079e5332842c6eb0e820224a8d8a9b0dd64214a45571f948a0b7c50b548b8fbe26a44b4948b2e3b29646108a7ea10b1bac30c908514b229b4226902eaa3719143a0951b0c5e1844307859d0b4a13bc2e9959f1ed5546e54d87df135225a44d08b830b5217b4842948b10221ab4a8d86aea917191430784ef0e82567c30880ef0fbe093c4d188df101a29146758a16a10b1f7c52c8645049e26a44b489a117061864b8e88110d5a1abc0aa829f0a76522c2268c491a7605fc842571d92da0b4c30c87410bda203429f87850fbe268c46f8a4514da19542268c49029e34ec0cb87d9071e0e541d492eeae3703bc675424f8e8219fc86583cf05a6093a14ac12105295c6662197179e1e203ab60c4ef2d815c560f2803aae27271472756fb86de27a2b78c7a915ca0f12a15c07528552c36226895917262c32b07c7452c1d093e12891bd049e003a132c9a3135226844ac896f12d22e0c65c8cc121ea0a7c29d8fd908ea055443288b112222284645818503b20fd414c872704ca1a2ab71c3c92bc95b063e98528aa370a7ca8d42238276556c111830e849f06ac127828cacb3311cb1fc6192cd158de09d802ca5cb5bd4972803aa6074c0c0165631aa162042b07c3c905a609440db828cac0f00ec08495d9a0163792aeac65d2b6f095401d483587e220d2ad8c78308fa1ab20e5c1cb154156be0e3832eab4b3d5c57291088b574da48ab41cb87721bd40e585ab233a20ac317874101122024acf85a5027200b41e794b2a9634da44bd8083296148761e58974a33b1d0c277856308be18b42944bd78c22475c5c285a52bae46722d5ca9b0b560ee40e586f510561d04044921d17ae1f7c4d08b8310260f84a2b95a697af27f43a0808917ad3c2e29786ac97af487478587df17ae26845208b8310260f84a2b4f0b8fbe26845c18f0aa43b1d0427785630c6614a2785c8130e821fcc37d87b51e164872ad0c4ef0ac614a2a2bc975275e515aacfd01310111cf651195931a0e4dcc34684470e795536153871692eb0e841cf810323bd16ae1dc81cb0dea25d44158a9b13fa0d743f085ab14d9522e1f083e914824ebc86545ab8e821ed42d589a312b224e44d6884b0fe61bec78591c9243b553450b45ab8e821ed44d48969248a268c4ac89a116062e0c3f986fb0bda3c2c50b954d17b648742d5844f145e1a24a4585132d814876aa689a117062f6c90e554d87c20fa45229243275e25b290ec9a912d249144d189ad109626845818b930bda16ac517948b243a29faa45c6450d0219fc007948b096e46d2a45c5c50b8e121cae55245839e1e14357521d8ca6416c42b520994f2113ca4591fb8a261a228efc251005946be38c868aa24719fc00750e9935a212c4d18bb7078648243fd507f976e256439b907f0d11432e4b691569ebb0fc44084edd89de14a267ec2c323bd0f1e1e391fa843f10fc67e821e9db309ec9224835a3fa43a20e5c1cb153916ae1ae85aa8b5f113c39b86888b57074435883230b5e054c32a41cb83962a6a217c53720d9072e41a83b90dea25d44fe849f06ba072a177c959176e48720e5c77905e217b43f0906317e2268c4d489a112d22e0c66090f502aa14ec4b781cb03a2073c3bc8fd910ca22c44808d39085e23d4177802304863b72217c53b0b5610bc23f42ef922222c4177497587722a6241ac3b90f6a3b643f9912315522acc50e8a03208e068c1ab87190fc202244d188c7235e3c2c539473d86ae)) (q (ReplayFast.packedGroup 6 0x2074111873d0dd62f5c41187d51962475c3e980891dba1f7c4d18a59118e25641ec8cbf001e0ac420486112b660404016828d032e29146b38f09955e2d6c53c4d6796c2285a658c3e10fbe268458189a3176e1e3c30c92a30d0254dc007931b263213bc305802d0276016404681672aee1024ad992b7063e28ec4558a2697af072c411822303962f5c6588f0926aa040c6b383a69e1338641cf8d6784aa4d5c86e4cb1880a101c40e86810cfe3244a93800e99233864007897f8216359c8de473d8396208c0e582230dea4c146588c9101125684016867f0f1e1ed43ea8e1f022a202c01e810115f2185430886610cb6207401d87151cea3d8c4d18a7f051e26a44b488c712b21bec2f682bb038e2914af786af0d6214f43c4847b12fe2214458883705d63c245578a791412482439e4f09948a237c4638bb715320ec43fc88f526f21ce4b108a1299631a040e58223260a3d8c4d188c7192219fc4d08931160639d43c7800f1e1204c409d947321c643746de86450cc2181c53f803b0e2e0abc02c9429011a565c95b8eeb19622902a39c6190cfe3d8c4d18bb7001e4c6402c81672aee10249c04f098c32088c7b189a3176e3244982867f03961e3c01684ef26361c5c7849429270359a4acb53058396208c1118c9127024d5408181cb260a198432f881d2b6e0e9a9c0ce1903961e3cabd84ef0d021c5c9c09472aaf7072c0168103260a20744ba5305839643745e094589923072c41181cb254632441ec868103864edc1259357197f43749828e149923072c5ebc78f04a21c5c27a94591777340486e42238f9a088c0448c910fbe2eec4bdc02712f52eee375808903962eec015862d26a92eee016960f17765b9432d8bd6977706dcb07878f0d02268458188230c3255ec1d4827d0cfe1c5c00786070c1601ec02c8d2b24a6556404683e1274e2eec51d8cbf14a155ee0db94b18d0251ee1898cd580f6448a648c2230dea467464894b10059324611186f5011246743408c9128f616945c28cd52b8d51ee3e981cb0d020224a3d90e32b3954ce30395fd007551ee37a90730396207486c9537001e265403d837d0b46501420484b72af532461e597531c59088e3e68222960b29644cdc44d153109664d18225976e5dba111c22504b219fc111808903961e3c3408af91336003c03b81010c22185402c86610cb61c5401d82d1103a0aec9ec820f2d8202f24cdc1cb0dea266c00d976d2ece003c01d807708123e6a4cdc02703821bd40e5807d2eca264c189952d001e0ce409787df0c2201644d189a9134219140468969160624c48a18eeb0b6a29c44fb8a2b0fb2266a12cc223011209640e588232a661f7c4d589a112622c0c4d4896913462edc11282230f1e17b41308b0515f21bac0db82d3239a17acaba966f21ba1914330803b04960aec9ec828d038e4e9c71e83a928f61fec53f8a2f09ca0b94648566f84c217b4bb3803b2b120ea453687df1356268449889a912d2268caa48a7f09ca2a8a582c6f50036072c3c7868104c2208c3ef89a3044a088c044867f15f25db4bb383e10bda003c01d8409069a52541be89a9134226ac4c98969160624c402a86110c8a196c71e9143160a59babb6c1cb21ba36f472887d32ed55d9e3309304aa67089411181cb104654ccbb3802d07ba13bcae394e8aecf1a040db96c186de19fcbb48310aa670894340953314e229044fb87df13422c0c6ca8a2b06ca45f40529122aa67022411186f52b4200b43408261044a072c41186f50fbe26ac4d08931160626a44b489a3176e17b433f9765001e01cc4c9833906ca450ca999596960b2edc5829533aede13962b68a991536139452242258446072c3c782250052009c081921d26064294203953304ae549c66a422584464d54b078224a6ab022412cd6c10059089611180890dea5684016868107925d4c89142238396208c30c81cb044629e4bb386f50fbe268c5db88ab26aa2902111c1cb2ece1bd4112935504464a8c33f87df134224c44d18bb7172618643c786430d0213bc98d871721ba36f412c86450c124f640078e3d1caa016402d8ccf11562a2a9aad355044704f41115355a5461e3c9aa422586de5db433f9771027604f409b8315035a089407680e30bc65dce053800eaee34a8c33f83dd0d025da4a74576daeda04ec09e94e8aedb0dbc951878f0c861a0433f84ef0e2e5db4bb49252aedb083c1129265270243746de86612046178c8c85767a5461bacbb3976d0fa61bac00d92a30112072c3c786430d0219fc2778717270243746de8e512ed7179c26757678dd65d9cbb5576f91562912bb5d2a32ed65db634081c12ab55dae951867f07ba1a040e083132ed301cc00757678dd64a8cb8b81cb0f1e556c9aac6430d0213bc38b82552702438c9aa90dca70320749c08616aecb196c00780a718a55d8e03f9240aec325a44c787750d5e0a4c3de575f80c22c22baec14502e923be47790f4aeb71a2c5848688ae631f844d18b9312b2332c34481a52e615d667b585a0ae63113c58480252e623c8ababc61118a6015c892575598e6277aba9c25123795d4638d86f9108a37544e381c7057a35ac8ed822eae9f0abc0c881f4ae9b17742ce574b850e0a0c117574989de4e52ba3cafb10115d164b791808e1f040c3879302ae87139c275849c8397072c41757419d66) (q (ReplayFast.packedGroup 6 0x231cbd097ad256e56ccbd397b12f6e5ecc30880ef19d65ee650993791429387670e8a18af6725b43a597b2af6f5ec4a9d83e32f6b4de451657b3903e201c1f092eeaf6329049bc8a42af4f4adcbd357ad83962eec3ef89ad1096268c40f97ad2f5f2be497c57ad87c2237c463896d1006201cbd4ca4525df4bbc50b56f3888e5bca977c2df18fe0eaca458197071a0af4977576baf525dac30784ef0e16567abb5c1cb12da18cc4018807036e022434097ad006e159c8c4867f001e0c4c1868073045a5daabd6c1b7103e5eaeac4840caf5319fc6298dbd0d024a9c00780570c22185c385896d100e06dcac457a798a636f404683e1063e28babd2c96d100e5e8e0db9626af4318bc3088c7523ae575abcfc36501715e7689b84faaf3719d433b9428af3300dc01a87aca38329245268a3f148647045255797abae185a998c54f26615e5602b8d530c2e146430857938cea473427d932eaccb268c4d48bb712d259929cec5e7273926664cc8ab4af23122caba4ec99d922924526876914955e3e34b830caf1b2a7c52c8a7f153638a454e4999950e28dc4cc8a04aef719ccbbd828caf1711ec599531f85ca4c7abc4c15d02ce03aabc3c72d20a94a863fb87fb07624a82213c4270d59439617290e4aef352949388a36ad831eb440f552f8c5a18c42e78cc998a655d494e8487199131d6a978cb09777088c4184b2f94a229e45458a3b0ada0b944464b07aef22ada111c22315412b7e6ca8b2f1955088e11181cb15be208c583865f0cc231d45dd803a98eb072c411869f103a31d269fc40500752c1e1118adf0ce634fc0e586750cee2c1cb60800eaf0b101cb7a800e9a7f072c4118d3eadc31d443ae81031bc934fe0e586730cea19dc58396e1001d2b7e0e58823039634fc11186dd0cb619145518adf2f071f7c4d08931255f296453f8a9b115a29b256fc22303961a7c36f86dd1a7e196c3ef89a3176e2b7c95796e52efe18643fd83a927194abe4d08b0313462edc73a966909ca4adc30c87f528824abc5074adf839634fc11186dd0cb61a7c40e97832dca4d8433a86770bd22b7c00757838fbe268c5db96690c3216942ce85e9281e03841984d3f8396208c69f578182b200ea69fc1cb1a7e4372bbfc1bd26d25b92b58c12f07b9254e0a98952a76f146430b4d3f9546072c11186df0fbe268458183e11a7e1024bc18a4484b309643ef4d3faefe0f8469f81cb04461b7c36e8673276e1f7c4d18bb713422c0c4d4896911be5ac45228a9d2f025e0e517834705ca4d2418e5781948a0f84bc083a90ff2184407783910dfe5602bc0c40b2b9b1a5cae68610aeff1f7c4d18bb70c325dbab58c1cb2632103401d8bf30cee0d942f594f6a76f1f7c4d196b10c32291450b88df1dee307269fcaa304461a7cbbe93690c321f349db96b1037a34fcac453b784461a7cbbe8673188e4edabbec6110b4a058ca6653b78c324da4b3487fb037a0ea49db4cb1996218429dbd3b72ef719dc12f4bbb8f9a09543ce840517761c5a837c959176e25bc837551b8792546a8cfc2e5076e467abbccd9514715dde5998c9a8447088c55057758bd2168abb8c1b713254bae5398a850fbe292c9758a34ade70bacb79499993422c0c4d4896913460d2c0e882e513315db65db8959195a1c8c8dd8e452e7b143c13881271e86160cb9e52c585122d0a6b3c767278d088e6b38223039617b441192c5103a1f7cbb3c9a312b22edc4b78a9d2ece2a8a49cc72712715d9e54c906f9aee391465687232376143c1d4812704e20e7c42a823b121e1c0c8378706ab3b567452d576595da1ac2b75c00b09f54b166b382230fbe2a7454c81cb1346208c5518bb712b239146bb850f176e35dc30c8cad12b246ec13881270e4625bc1c091d30c1e13643838181053a4b12b60cb232d7b4a8cac8569f8b4a264c18881b126d159be5788a16acb3122c6739336ac430efcb4f431b8d620c6c44655b79aee2a62ad0c8f50aee15e4576559d954e29bc4568a80ab37295452b8a112af715b48425533a05631faa39c79d00754e065388a69184229529aac2e5071d4c6632d816702c61cf430b5305ad7a2a62904c9ff1b2a28c28bac0530171359e0e5882304461f7c4d18d2b976e2a8c65fca4515325af482a4bd794a2288c3eac3ab06a60b7ca20473d98a65baa111c7cd044513964d18bb720aa268c5db8af1141d088e27280890446072c3c788230fa61cf41ec8bd70dea32fc32f8661103a1a04695867f1dba00ec00787d5005a01e42d247d58faa359c125959a997f1cf42728089197e072c4118aa304461cf4b2c4bd78396208c111873d07b2139404486eb17ae197c3308681038634ac33f803b233a003c6b3802d020201e42cf813f0bba05e26b3c24b276d34ae330865f2a664da25ebc4e50e7a02245eb8cbfa3ae1844aeb8cb1a99a16925ebc1cb21ba13949b481cb1046088c39e83d90dd61a040e193b7049618647b189a3176e1f4ca9b800f17ae00ec205938097af022470684f5096e185c02a85a28e7b072c272873d103a1a045eb8cbb22452f5e9b4860904a20e9a39ec78f0b5645d412887171a5613d47ad44e597ae1cf43758223039617b441187df134626a44d089ab176e25a44988a5919624374322865b14fe32fcb348a4515320ec43fc873909ca29b265fcab9115a29e2658c6810396) (ReplayFast.packedGroup 6 0x4c6430b80ef299a37649cd8de29bb355646ec53198a9613ea6ecc0ef253a12741f0821684534cc4bc942139776072c1118f4900a2084c1148dd90dee4e749e49318a5df20245de86a125dd4f2630880ef103e0f8498494cd25d54d565598a351b2a280a975c6972b9a4dfc1d487e7134626b446f884b25d64d54b2e53198c221a7ca818e73134626844d688df10961844077881f07c24c629cecdd9177608a430880ef0396088c7a480510426183c34f97c12f62207c2c383e10cee1a4c404912500ae00ec8be84e70672404c3f389a3134226b446f884b26331a4c40483a925d656ac1c782df1d4e27ba975ca4d1d4e27ca6ecc1cb04522eec30882231e92014410986e51bb24bac40f52ef825a0c4a975c6e5044603bc6f181bb07c24c24a669195a4a60c4c9d383a90fce268c4d488df12d258941c782e52b31378e8e0959907c612726ecc0ef2f82207ca6683e1093a354e0dd9558893b1f7c62089a9238223844b48ceb295508a61118bbb1e92072c028821312da08a46a9849d07a606f433a86772f1e0c4cbb4837c893b072c1118bbb1e92014410982291aa618bc31a863306f21bdc34f81cb103e539c2b3849d2972185c265c67509f512760e5881f00165e5427d849d0c2e4e746ee8163279605dc26580e69aa725b43ac97b105b2201c34b977a845325b43ac86e50372207c40383e12b125dec15e82292f1e1f7c62089a9238223ac4b4948b2955084e10986110c1e1cf417dc05722b5084e0e593191b7a18cc31a82130dee314c94e861705f6539c6a942fbaf6202ccb648f7a8427201c401863312da36f437281b905f6562433b97932db65deca7b82290426170419945878c5e32c2028c2231e920144bcc86f10dde161c6f186110c1e533426c854b25de514c63a92eb06724e9c9e48dd89bc7161c1118f4900a25e6437881f70dde2eec0e586190c5e25b4319863504c2531c5cd8de307a606dc8ca4de38fbe268c5c98b9b1bc65eeaa63d3311aa5161e1118f4900a21d9c2c3860f09b21f7c4d1896f153a2a7c70ed1811531161e18b80510ece088c37881f71e922eec0e586190c5e25b413094c71736161c64dc3d32f45161e3ef89a912d2268c4638b9312b2268464d95332b56161c50c8a1b14261abc22391d10e3605fc70e943f1125161e3ef89a105be42141a983ab16ce161c53655aba94a421450f55339552287453995331509531e4b693311006201c3d682b3055a0a340cb8a9d153e474454c52ef98a64a7402b8029266e121c27d405184461bc47a486ef1776072c02894c70c22183cbe497c709b21f7c4d189a9134225bc4b48b032b56291497597af2ef25eac977856d2f4e23d2bd7c34714694bae52287df134625bc97597792f564bbc9bc97a785ca28ccbd78a30ab57183cad58c750b3a1694b918037006a132c9d38a9d148a5e9c404830b0612449c11781c7153e2c3c6c98a32af572a0454395b323015e9e26c87190a361c0427d84252b6638d455a8a370ef64c7aad9ca830ed22a1aa63c05104461bc45dd896d07a606dcb1382610c5e18640fb8f4903960bec5cd9195a98e4652977ca6f2f5e29c28cac7df13460bc452292eb2ef246543ef89a1160626a44b489a32f6e23d42158f230ada5ed45408a83063a47440ea90429e4729c453497c52f790bee4b68dbd2632200cbd5405184463d243778bbb03964bbcad5861101de540cbe392b72b665f2479183a910121c6402883ab2f7101463f089a3118e256495b8a47141e289c52194a12f86332c17d809900a13c8ead987e11346231c5c98959256e5e9c5208a0f29d63c8c2c48b66af4f1f844d188df256e5e9a6f1d2b72b665edc6f157c3948e29345208a4b141e1c6cbe157c98c22314c98c929d2eae5efabe3d7c119ce449408697bf9b622022977cbbb10064bbabdeca7114d234cc5154de38fbe26b442589a116062e6cad997b929165ef41608de3146d5ef61d597bca9cf00dca7352ef977618d4319896d0c5e18641118f490dde072c9778039006a5ec4ad98d532f7d5ef63f089ad109610744d489691346237c46389a118fe2d9c08e97bd210a5de41c6838f0b0e0114120814314e229a480a8d129aa7314c66485d71aa602dabd8c409103d4bbe5dd862f0c32088c7a481cb2f6200ecbe095b326322e6c30c862f12da201c97757c588fa344a98cd3191b793c8e5238a4d1482292c507871b1e465f0e772975aaf83102c40f57b1977618d44b6862f0c32088c7a481cb006e5eccbd895b3081a36f4bdfc80717364bbe3f089a317265eec4d6884b11be231c95b92eeaf7b2aa4baf8a72af77291c5268a411496283c521902ba0564742bd9c037001613c40868616af63088c7a486f103ee18645dd862f062e326c0e5880712da1a0c0ca818f051a0af43ef89ad1096207c1f097acaf5f1da48c057ada916285a64dca47149229345208a4b141e1da4625871b23a20d4c4d189a92ec248ac0ce90631de6111c64d576b850e04bc0164f4984463d2433986f09e9319ccbb54f299e523d22bd3d7b7071d5dae0e5976b0f461e84bd351958fb20b94189919514555e9e33f803b2f2f1c44bcb48b588361074148814311694bbebdb92eeaf431ab454d51fb8a1e47eabb5c1cb17765e8411186ef2f4e5dacbd297af103d5e9e0e58bbb04461bbc3ef89ad1096268458189a311be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467c5288aaf141228ec511833d03a236445d88954a33f0144376919f200f401c555519f80a21bb493c97a70e5a5e745208a1313ee467c515559b95461404486959aad034f24028890d0a025decb4057a7949a52945028a1f178b0b7c5e2577b80a2595c62985d5016602d42e2848b090e00ec00787eb08123db2b40d77b15462a643769681153e2914bcec72d0dda41544dc979b250b285416f9284af3715b4b8f88baad0329d4b408a40aef72a8cacdca9914da2a7c522872d20aa26e44d98d6b1a9a566a7f5c44d1fd55d2e308860f23365462b46d1d70c1e466c34091b5001d59760ff8ac8a793140455193c91531554615a81f48ecb149c3b252c18346019c5af4f3ba58654ac19b490d80a2243479d869f2d1a01443f5890d26d23cec33b92c1291701ec99d4f2199de3c84aa852c1837a0c4279dc90d00a2140479d86ed06e2522cb468501121a597479d80510dda0dc4a4592c112f64da43f48add003a5dec007977b2bca10f4ba5861703ea00d4086577b9c66064cba554fda582448aa45cf952b460224307845b0eca166c99e4f3bacba243402885010de6176ca45977b0eb602244bd90730b3a168c00d86190c5a01eca7e83a92f363cec007579baf66159c8c484ceaa3b5e6440f54fda99253f43fe951d13715dee340977b0112117c22c876505160a24bc9cd0d001d5dee34085db19aa168a803d007148d5d7e4ce876915855d5e280882cacbb01441b3965d0dc62fcab46c7e90b3959760288367121a1404416948b2cba1d6c673808912f659d43418193031e2d947f283110816020405c5675af6610f497c8999178d59761b38681168a19fc37695a3001e4b065c2807b25824da2486c90d1545595ea638050ac9b2a7cae6d67314892436028890d0dc61404339937f953e2a7438e937f1489570eb469533ad9e2b22486c90d29170144a4594d38dda531e3f48f48a917014428086f30baa314c2e289990916121c3f593cb0d025e7479d53cbabb6264a9e4ca9f19fe2a929cec44d14cd4e6e140828306253b262b6844d18424ae44b287310e5e3b229aacbc7011a324a486caa3148a2a64028939b0dda14049aa8a9f1c6a29fc54e890d14b14e6e280935529922a7c9bfc9fd1c6a4e7a9aac50100a24d543768a45153229b454f872d14b2534c6a65355948a2a64280935526fe4e6c3969055137223549ce914313f20d0c516539d8ada4bac45d539b940a28dcbbc88d31b294dfe53a967513ed4d565a280509777065c02d831095bf202c41645019536140402888250dce2eec99686e90db61b9c5228f45168a29fc52c89fd08f22b7c517509581020dcc2ef9094a65b17447a452eb85ca28ba602c44d061e0c3402d819718092eee0288501104a1b9c3f48f490dce1b6c3748a451e8a29645a289fd14fe29b451784790ada2eea7a4d2eb0b8d2d161b386812d1645f433f95da8a032a6c02887e91e921b9c2808a51159e2b0453294ef1a72271c6778cc1184211c42e28a8a8a031f3404480510fd23d2436d85010b3a18645528d6313662e0c4afd6571539243661091d312c9156e3bc91d312ca271465c90f5038e0f847f2450180a21b6c7a486e7154a156c37487b5265a32fc4d98b83121a140452f964d21e914062808a9c921b2aa4ad390f48a03113439187791c8a4b3c4ab895f08e211dc23a8b5d168a24342e28cb916961c0c2ec818513fa291428089dea65b29b452c8edf953211345528a9d0e461de495c8a7e9d932e4c7648cd68ab729e45208a7314de29ec868872325a9140676f943f0a02245c2ad52ef801602da649d5af19253b26764858ea5d717148cd8998a32b297c3bc8a66a1a329cc3bc8a7a9e9320940284f2394922a9c5598ab90e462d2c5a390549e4323546778c212d8d3b26092973297770b947908caa9333183c996861691c7475cafa86108d2f01a4baf405180a22a8225bca3904530b941d8905507c6238a109c2c10eea49f2028cbbb0396088c7a480510d3e084c3b397990b0e08a437b84b70c22183c40d854b2506266479192ef0c1e1364a6680ef075204bc94e8697066e4dfc76492eb0fce54ecae189a3135243444b789690e1255441c293789e471844bab92ee9333088c7a482132f32072c25b860f0a964a0c5dd8051103608a437b869f0b0e1d9c7b189a9131e3c8cbcd89989e475e643b3975710121c6454f8cc999b227f225bc22304521bdc0e58bbb1e92014434f82132f32161c3b3896d0c6618d425b8cc9232a26667648e751ce64adc4d489a112d22c0caa893552f722664581908526f215dca9d8f2299932eec319896d04463d24109979900a233248cac1bd07a619d41899319299a185a664c22903962eec1118f4900a21a7c10997990b0e1bdc319863512da1d6425b8f63135a212c4d08697148a332415c82b72f353326664867705b207ccbbd979b07520f8475395aa999327dc4fc957b13dd12debcc93311992531c25b96da9bc7065c4d188c71bb3291439ecc7f142d1a8616497ac8453072c5dd82231e92014434f82132f32161c37282290c22183c40d80ef299a152c3d69283055a1a84af88de30376465492993a70fce26a44b4962507c65842350c6e50396183c8cd86110e7a55d494e85eb01b60364097822f0d422022114c1cb04462eec7a480510dca084cbcc896d0c6618d40dc86750452) (ReplayFast.packedGroup 6 0x5e6440f8163262d5e7609f815d02f159361d8964d07c2207cbce97a72f56438cbd6c7a300755eae95b9629137223246338a16af4f0f8c4e9579d8ce65e62b26d79d256e0ec41c780ef2c995e7647088d514fe59765178cb313bd593695b86110c3259a44dc8ee914fd50061ba8da8a62f184430b851909952f9e5f38cb2a00f0ec416f922c99670b941a28cb29dbf0fa4916442b95462a6c215900706e20d9c76f964ca53f59cc54f5007953210ac02787f11dbe29b45228a9f0e5a41544dc8d6b1a9a2f6452c81970bc25d5c18683111b3244dc03b86430c2121b630b92a30a324cfc98b864288573b7c215979d10da2a645368339148a2a7cb8f8a1713be1cb494f486d9dbe10ac54d8f270bb20dd42e3808d200d10aebd3804f1dbe33ec7a485d908562a645228a9f2e3e285c4ef83b10e5a0d44a00442baf4e16a476f85ed148229bc5098a7507621cb457982df2cba26e44ec8d6b119222ec1a8805d17b21a24215886caf4f3b7cbceca9914da2a7cb8f8a7f142e15b48138af29dbf209476f577b9dd2271ab2ec04f18614e1e2f087f09dbf597476f8a9b154629b45228aa507d20ec49c38a172e3e3d14916837513bd4e1e552836706e228bc4fe8d9511a64e1c30856c58baa3f7c2e3569791763d8276fd65d154629b45228aa507620fa476f96c5142e5c7c91689df1e4e176451785c7067602347b088d5256548b61a880671ebf3d7c7b04edf95362a9454c8aa3148a29b453f856d1dbe285cb8f8e85117627144dc962d21ee393c57891fd22121e14329922c9dbf5974552804f2d2e3b7c3f8569794da29fc2b68a4513be5dc4b4b8a2eaee30b9447a88d31af13b7e5518a9914da2a6c53f856d2cba178452c8edf180a475c308812f07ba1a0400780732ee20c42bb5c56d1c9e3a144e25757ad020c3c18891372ed55b3e143802cad8b013c3f885d90baa5d2cb4bc6112d020c44187968b036e5ac2b40c055025a021a960c3670fe21754960565da5464cfc30c85ed15362a8c5368a45154a5b14bb783b107d24b4429f89b913661e1449488dd2cae5c7c1728a2f06ce54bab2bc38f1176053c2b68654aa9f1764924552f8fb22cb418752c1861e04ec043800b236a02cc4db849916ca0ad4aa74b1b9636299295eca9914da27f44ef92c1145d15a62268fb287732a944fe8a9d257a28ba028ca9914da2a9450b89fd153a0ee4517404f80a2013c2b4862f0fd21684308859d025a022457d96848ad3014402788210ad1534e5408a1513f2509c54254c794321c6c50e54b599b227ba9e4c00b2632185a9d4c36724bd15a602885690dc2531c818539f816645f2818c6e329661b8436d86e3192619cc54f96cf15363c864ce8a9d1e42271cb29456980a215a437694c7153201442b486ed20622a6c02787f30bda2a949c0c77114da4dfe52c8ec914fd15a62b494b2a063014481886e9153d40c62b4805120621b9cb2e4fb39f66162a818c04f00a2209c3794e9193ea317c5084b39944a299c5058f07206115a602780510ad22ce43768e91153649e60fb927896732ce454d45698ad22a6a93cd19f05e22a645528a450ee234e44e38cef27021abc52c8d6b089a2d6c517868904e605fc172904311753a4602883710dda013cba5863312da404caf2456980a22ce4376804f104e3a4493c856925535d7c54c8a9d154a291469c89c71ad633bc9c091db98fa29622b4d2791672014402786ed2f4a475c2358a99009e01443768aa5148a5e9441387711a72271c6b58cef0d5e071c5b28fe502ce104c01c856925521c643a491db27514aa676e959e9d23534c0284b399d2201440279279104e5d7c5228aa51a7227244c78a9d13fa2ce466c4e138e36384a7fdcac30e3633647fd868aa4f30144027919f904e2a7a748c051009e209c54f8b451d1f2a944fe9697145d33d61a18cf499271b8c1b38bf2809f013c54d45018ce62d12027caa30a02014402786e326fe19cc0274bc1a73e27ba486cd5707c23a3c649404f80a2467c02785d116ae4ec49e49657293e4c04243859d0b465174a97404f95462a64280890d00a2013c376919f0bb63a443968bc1256e49e49549055076226e46b5821f0b46016c955899e97830144280890d233e013c2ed86ed296a3a443968bc113e6283c800959b93722bca5e0c0510e5a1bb42ed9055137226ec6b5898f043e168c5e08d0713f92f064f78cd90ece451c40f840b17824be2748ca4d140a287c0d1834f18be3a447c8404f9546013c54c4e918c321c64044859c809f566c8cf97570b0224342f6872d2d024adc7488a43142a28b41db87f9137235ac45d822917b21a24215804f10db06744364e91948a4adc3969055137226ec4d988d519de22ecbb088dd0aee15e47488c210d5a1abc5148a1108fa052e1f1814a9d2326e46b58bd9136623743b38769103e0f8450b86cb033a06947485681ab361404379890d2d0229fa5e0d4cd17815a0618b8a45048b1cb40fb9055137226ec4d98d6b19de5d8446e8bd9142e0b7c0ce81a5117615dc2bc883b106e22cc44f81d90d621abc587853d048a21941f386caab37140454f538781de4e1a8cfc90d0a020144b40919f2cae1bb4629808d2ada5584803d59b200d5586ab08a50ab3755b495b9279153e1cb482a89b91ad6235468392b313e1467e4869681256e1404028959b0dda)) (q (ReplayFast.packedGroup 6 0x3bdc2f687f30ce62a7c54d938115313bde02797c524ce5f14b628edf153e3bdc52284a7894e2a6a77bc09d05f619cc1b38b452f4a1844307968109de404c18744a794fe1dc4a2242fb9dbe374402782fb094e176461885c70b8a3d241ba837309165e9cb4844a785f6129c04e8edf1ba2013c77f836d0fe2178477b95171e422a6aa8bc6772a2e58d60dd917d255302948ad4f21a5522a7a77bcedf1ba2285c552899d094e291477b8ecd87d234e47668cea9dff2a6c17d8eff06e658d46d49635009e02746e88edf05f63bfc5528373094e545c0dd8f20aa2f183ca8b86a70eae45dab1ac04f013a3b7c6e882fb2c6a3bfa907d77913893bfe5228edf1ba22a944ce8d39138a237cb6884a71dfe285477b8cea9dff374476f8aa5133a34e44e392b71dd33ba453642fb894e483c77f86110c1e0bec96b57439c962a7296bc5c725ae173277fd20f094e027476f804f1dfe5d0cbe2d7c514895d0e1b387f10c22183cb40929706220c3c0dd869d20265d0c8b657c594fe3b7cb628a6d07d252fcbcd89c6ad8b37445524eff948a29fc6e88edf2da25b1477f94be9c0320147009012ad8b5f14546520f894e483cbe386110c1e5a04b6283672d160c440d697c9887a1a0ab62d6c52e955f1e90784a72f8e0d9c308860f2d0210f4341818f06215f1e5228edf1ba25f1c4ce8d39138e272446a8a9f2f9229fc54c97cb15355866b0c8a32af9733bc5ff89350ada11f423d88bb05ca0bac17689d3146a20dc8f3871b2ec22ba2be4ca6913b232cc51557c7951a294cbe2c9ed1e0e28f4bbdc2e5202232ca907c4a7013a3b7cbbd86110c1e339cbdd8027253a04342e385cd006e1754907577b9ba202742538edf2d222a944ce977b06d618443078ce72f76009c94e810d02c60cc2bddd2c1101204bc1eb577b954a4adcbe38a44a583146c3af44a7813a3b7c6e8804f12da201c25392c106e65eec618977b037a0c32bbdd77b14895eee1b9880712da5e943f8830d061e06c406a917caef72a944ce8d39138e29b4b1a8a83146615b4b2ec2e5117558d61b98aa5270e49e479052c1894e0274401880712da18cc76f804f258206f4353867529060c34189846700361fb4b408617252e360c2a384d4a583129c04e880712da3b7c6e8804f2c6a4b045228aa5133a2a7c5368a9b1a72271c67788d51ad62a6454e8c7d17fa2ffc0e384710b8a1fb42ea801d2d8e06dc11a5635900e18d4552965d148a2674b1a8a9eacbb0d9c1878ce7010d58d6b688d39138e271446a8cef12de51145418a85145a276c54086af17fe1c6c8c082e5068a075418f8093011e075c915853508522baaa22cd391dff271c46a965c894f129c04e880312da3b7c6e8804f2c6a5f140dc94b2933717542e38eff0b89129e2538619013a374476f87f3009e17b4a228f2706da1fc42f08a17154a2a7c5368a592ef615b44cd8a492702291abbdca8327022a024cdc2df13363ecaa22cedf1ba25a446e8809d1532129c4b682610c323b7c027836b0fe258d42ea8aa5148a26745368a1705be0eac69c89c7138a232463389e5288a275ab1aca4514da2a944ce8a1725570b7c69c977b14fd129e04e896d100618cc76f8dd1009e5eecbe497cb29f658d47a284a7141e289c4f992ab2e095f2e1ba81b90d4e19d46d48466af935a441ba8c31154a29144ce92b72f8f34e44e388bb2f87433453657bb9ba20274401896d0c323b7c02797c32f765f140dc94fb1e8a29245078a2713e6292c7189704af8b1a9c33a8c5b0baa171c2e2848b2f4d5f0e30c8dd11dbe5eec54c8aa5148a3b7c4ce8a9f1a72271c4e28cef12de2a6c5ff84712a32185c26c918115395eee95b8a4514da5b4453f856d11ea22344e28925297e16344f6806714493b7e413809c80a3014454d4dd190420272215cdd114d1027676f809d08561fb47a4442b813a10ac2ea85c70b8a122c33997a7af2a456ab58ca2f1b2a27f276fcedf013a013c3f885d92f4d3b7e04e804f0fe2176453696b115463b7c52256b195460274027882514da1fc42ec96b12f762912b58c673085559360dd9626996b15e465a5317980231ca803caf5145d257e0dd83710cee08e411a82d103e921de1f4900690db0cec1a289d0813b2a8c54d8a45009e10acb2696b10ce621b4be1831706ce1fc42f280c114da29fc5528a59153a15b44af84790ef24c5c4e392d525a20bb449a87290e56189c45685b7107e194c43b809caf8719cc5368a7f145e15b41729316af8301cc18756b190da10ac5368a7f2e3e15b43399317954a39fc4af486dac9a10ac02797c3104a5f041b387f10bca19cc98b886d299a54b418781bd2d615f06215964d104a29b453f971f14b22a7c2b697c0af872914536964d0856209453f8a2f14b22a7c2b682e52f8311e494997bd8ce62a72b26ca45009e5ef493397bd2c9a0d9cbd3564dac9a29b44ef8a7f154a28bc2b69770a4cf178493357bd948a59340278f452f7a178492457bd94da3b7e4ef971f0762285c76f8aa4af6f0dcc6d4564d948a2094215964d2f6e29b493a86732f770ec4b1489b91192285c1d882df2f73319c4ef57b786ce36a4bd357aba10a26cab26c8250856013c53697ab12864a64bdb916f2c9a0dd494f57b789aa135c807854f2f6b539c40f57ab8856209453685e10fda5934bd3d75710db21b43085317806e) (ReplayFast.packedGroup 6 0xe844038610909f1bb40fb856d10fa33bc45d8fe717fe2ff417182dd08f6071c4198a2f109e0dac66880170fe202342f089df00ce0d4406557e392422a7a7fecffd1a0d5f8616e83ef067634cabefc82116115f7616087bc9613285c490882d15462c2454c57db8076421e716810b21492c7608489052fb12c264908b1d153e1cb45849086afb300d433092792f092c263968d6b0d122f644948a7f0ada22ec34b82e31612189c66757d78bc249263769248a4f313dca574b1d8fba129c5388a6f163a29d23b2c65f21c613d43d08af70c2e4a8c3b2839d0e2d2c7639683bf14d22bcc10989b91ad633bc8008bd913ee06742bb8a2b08060dac93281c70d5e2c3c3b38a73278e438c330970c8aef33bc46a82dd213222ec2bb8579202a20ec356877310c924864138a17154629fc4128aa5124229b454c856d007200dc3ee84a715364bac5178b1d0c32549c71692790c8a2d22490ca170fba129c41289210cd619bc0b2816902d61914beb8aa2a5170cc49458336afaf2a9453f8a6d15322a6c2b69279120a4bac517969786620cdc1b581f29243285c4908aa2a8c70cec46a89352132453c18f94630b61248653f8a6d104a2a9454c87dd094e2a6c2b683bf25d628bcb4b8a9d0cfe2c7430c8920963b15b463489b9125231cc4ef836d270e2c7452c56978ef21c8c656938b137226cc11d8d6b1706341c40889fd07c20e9c08495f0a5d70b741f7833b2d2d49e61df8a9d1b8a30cc6564b498c322a74307877909b22d22907c2dd2561095e01a81090c22185c28c8e192546190c1d2813b25ca095c27d800d04b5095e27b8257001d463e3718b90a0631f0439785589d030b9474044a7894e2a827dbc1bb0cee33d611c8235055207d245ed3d906623db433f93ca8f7f24a42c644a79536291404e86450f7e29b48c792eb0cd6367425388bd142a2a345438fe51c9e1dc40e39322917b4bac04e866b1b3a191450b8bc7011a2a947db8e4e894f1efc536918f25d6027432297d7117a28545468a87145a4d3c4e388d51b2a27e481884a72f8a49e245ec7bf14da4bac04e8645117a2a9451789fd26920b9467a48bd8f7e0274536918f25d619149078aa5145e129c17297c5117940c61b8809d0cd640c40dd867703ea08c4893830ca41f2b24907934eafaf463c41692eb90424baab14c9e1194628c2975c09d0cc2197c8c7864525d658a45458a2300762b1c2b6840927b23f945e381c7011a16d449b8969161e14045605629813a19148c792eb013a198432f8a1700762a7c2048fe5038e58a44dc8cef27b21404b02562987624154b14872d2fab19cc54c57d397262edc47a8d232a5d5c361b59355903a4a4401d52eb95464d5453f856d25d65c346bf5355a53e29fc50b8bdf0bc228bc2b68ca313bd463e04e8825104e19ac6ce8645142e5f4c5e38169007615142a88aa3178e3f941b38a7f0ada463c52c847926a9463e2b6808d0dce1fc42f085b5239e24cc0c58bb703e64154104918eafa71914be897d306e64e1e3739386afa729fc97588bcafa3277c53f856d194628babe7ccd912c633dabe6d3d916895f2e8c08ca709c11efe3df8aa0a8230da4a0857c796da22b2955c101027d22f62b688bd11ea23044e288ad1c9e299a866caa51a6a29623dfca9b148a433453687bf25555f162f080190dda3994337816902be374a955caa5153e1dc495555f98b0a0bfa3dfd5f90f7e5ee64108aa2aed70d444e9575f8ed229ca866d5f90f7e43344138a50a19b57e486687bf0c8a20944138a8b2ed62b3a866c7bf104e29e23dfca452ebe191453687bf219a29fc16f856d11ea2a7c49988ad14b249d46d483752ce5433686682df111a2a7c54c89b315e55d8e2908566aebf291432282df104a29b453f856d1176271cba0ce4f15491efe86683b105be223446297b88a6314fc29887beae0b0f9c67556d180d2163280fc731203d57e604e8aa09cf315bc73c522d877e48b29c2c4f1270956fe00c95f8a7bb02d49ee41138012044a9cfc009273d565631795be9ccf05ac733557d8cfe55f2a1bc36f286d4eee2b793baaa4b1ed4a9253b59e424ed276bc53f1dad3a4e3bf8e929cb71f6472d54d1ab2a1672387c70f0059471e40591c6a5cb042c9725385880e5342089d38502253c7623e8f1caa0718bca814bf38ce22fcab62c34f2e0957b601a95ecab7f56fc8b14e67806a399a6e4c02b1b915a162cd9684a65f196c997525d85be4972959c2dd25653c060f78f00abbf18c4bb1553786ca5d022c9c0270b255496354975e997732ec591551785be577aa67d53723ad51160b59524a76b0a2c9da538183de3bea933c3812da1458e317859c885f140c21751298a9a533a836c50320d910d621a91289e430a2c8b141d39072215457481d310653bfe91d81e108124f6a0e9c77503a61aba77bc775218e1aba76fc77315d137463be82fb83ae1aba113d0272cd10276027809d1ba23b7c17d8ef7044e19cc77f8f490fda3c84ba5896d100e499c54d95e51d1d499e76f8a9e9e432d14bd2968c9dff17542e387f1133245bc94b83db09ad089e5228a9b1dbe027417d804f1dee089c7a485d92d8a2a7c3b88a6d142e5c7c4ef83ab1a722ed463342278baa171c3f88999252e19cc1ed8eed2766035c1bb8fdf044e0884308896d100e200c38a828c9def3b7c04e82fb2d8a))) (q (q (ReplayFast.packedGroup 6 0x24d4345959c97a32a6c7478a9e924353145584879933a205a424d573074a00ac0138ed929e1028e4908681104a00543ee84a722462c6c33589210fba129c00a8461104e028c5a2912317a24df458d86450216105401d952720160e842a286191e420b541d487d714da1b9c3f588791326016c4248cce97a32c6c4b0816b1eee0ea4680805b234e18648b68a6c9637042c4bf907b0c2d028e00a89210fba129cb0791230216028c33582550c2e13bc98140a38fba129c00a84611242209c9f4912302160dc4374867f01464df420a803b2a4e4874b7a83a10c323154790855f0c8a39441d487d714da2c6c188805b22d92c6e185821d00b21344046856d1dd624ccbe9887995722c6c55740a38fba129c00a84611242209c9f4912302160dc437487f12c1e00dc0518d5722ae1794a418cf522f2016c2b184c5075200443a184ef1dba185c30c864522da29ec515842b13b20fbc1a28bd110f2032a9f4c67f0fba129c00793e907fe5f329f4d3e926fa0dc433f803b2a4e13d4a6e948306223c84aed8717072e2f1aa6ed3e90076042c27a86170a8a4df437483710cfe53748de830f0e1a576c3eb820916c953769f4803b021613d430b85452a4e4df43748f212aee1f5c1cb82091fc94fa620080af178d309e2b68c26a5cb2ae45678a09242a28ea8b6cccf125226e4aa34d57821600dc0519157061646f44b08d56a2af042c02c8e5525c9028e03980a300b1248623087dd094e455c84388210eca24828abc7dd094e005433f86810e1e20b288dced903820a1c8de470f879a1c3c87bd753001d41ee27783ca9aaf042c8ab96f50c2e0e5c2779637061d1c3e4b692430e921c3a230cd57104a1182584c6612f0911866ab87dd094e0054592867320f619d433b8b0908c21b84371915b22da456c33b8311061a01cc1d483c921ee564432294d72dda2a7a584d07b0fba129c00a8673164a06ec9f48a7114ea29cc5158b0913ee1da488d44618cee19d43ee84a7002a2c948ad94dd08c245b61b9964b00564a8c8d38b230a9213ea230c6770cea1f742538311061a45e43f8807307921794ac884611ca21a9c290916ca9bb042ca4183710792564432f8661103a00ec1d382a7055e08c29f4c67720f600546ab867322b606f43ee84a702165644ab986450cc20c2c02c808d017a3bacbdb893712d25e3287bca9f1c6a2a8c9f489fca0f71f7425380151aae19cc1b3840324ca2f1c33a867722b6576c0858dc920f60e9a6abc7dd094e0054592867321ee53746ab961f0cee456c085964b20161d440de92a307924c24ac49526ac9756440858e552ae60c2402c5635879600b40819572ac3f355c00a867321ee1b6c3ee84a70cee58d401586750fe21794b0f84610ac606ec8b68e512b22003ab1ac3cb22f20c3c0de96812ae5355e55290f7002a19cca6e97b7153628bc7898a5907de11e46ab54dd8db61f7425383670cee1fc433a94dd0bca587c0dd81bd0d3a006c8be910522b655ccac883cb1ca2158c268561fa2f255fe3a784611b1953761b386770cea58d433b97692a59446ea6e896392c6336287bc0150fba129c592882ca1030f2c8bc830f037a01f40164b25879a20843399081164a200c319863512da5bf4b389179021646f43f58bcf049255fc3534b25879a490c5de87570eb2040c9818bcf2006094c5928414a10319cc1e683670cee0c34b7e8bbd0206400a00aca7f002a2a6a427d08721c6213a0cfcf8b05c23a1a00ac015033e3c4c5528fe7121b19cc71a419f833e271c4dc898d11d629b400a8a17121a2a944108aa315e2247eb768fe6921b446c40890f707e22ba44868aa318d22bc48fe851310721cacbde490da2361f7425390f710220fc4430891715d2247c1f78a2f07c217b43f98827153e5f7c4fe834f19b20b243e0850d2102127c23c964b121a5d544928b5d2c3d24362b6836d1219592e31583bd2c955f7e1b5833125520dac19781e5066248ec88286732c3b0e9c805825a833f285c536819f002a33bca988c21154a23542b6961d145e3c74bf0561d94b224a42b6868524ea277cb0a8c731176143c17082e31d0d067e50b88211546067c00a8a6d2dda5874869d0d313f95bb638e97bcac3b33bcb7694012c395bb61df8cef119224a434289df2c2a0d446398c6700ba54c431282e118423a1aa98c47b0d59479e1b59265038e1aba838c8271545067e50b8fe720e233bc536856d002a2a9454f89fd104e0d3c55183bf25d628bc0cf92752c39067e6778935119224a42b689df1e3a019c63991e7060a1894313819f10721abc0e78ae8a0e3285c7f3801519de29b42b69071154a2a7c4138aa325d628bc93a961ea0e329b47f3801519de24d446489290ada1f742538a9f104e2a8c55289df077e479c1a8907118e601746338a2f0c320b8433a86770d5a1abc80a800f038e0a3ca9380af19a13f9e4128a9e985b27dc1a78a2b185a5bb2764c7b510592c2653c871d0ce629ca490d459109f2c7401d4015942e2a6453f8a9b2fc629b42b689212fbe2c243f987dd094e17b455287711d92213c4fe82c91ffa1cbc3988015131a271c3e0911b297e43dc2ac83f115f900560d1834f1ad622a446488bb1fce1a3410382e3088e20cc42a80152a61213e3f985ed0ee24dfc76486ed109e271c40794bf0c8a0f841f78a2f06d61fc419885e1220a) (ReplayFast.packedGroup 6 0x509c7fd8a25032e4ea290ec0152bd2191400d921d28ea1faca9457c9943a2af47fe8a029cc7398cbe2c193066d54a62698437251151d61ff832f038e0abc8c19475133a2a744228a1b156a509c500521d933a0054af483ff0cb2191437991cd0fe21724b81832b153a203c4e2896f25b220241e782db0576065490e52d98e32201496c52918b8a10ec0078193032a4a4424593f92dfe0e7c14182daa523171c37995d50fe2201c194839e964b00544bf836b1bba57a45928aa49bbb0ffc9484b258b8a11c421d800f24760f8454e8a9b117354a46604189802a0624abb8bd08a5b2ad4500871b19b10c9619d834313dd0a665068a35146e509c4f8418992fe23441c080150bda0dd461886ed25762a944ce8ddd079a38cca749483001e398c03e8197036e1094046896d2c6a4cd492184ff0c8a1c6467c8b25138e27144e48d6b11aa25bc4c78a9d0e0628bc1f781890d162aaa0c4c7bd0f760b1c29684e1122a22e414c8b5303120c926eec97f11a200541ba8c310dda2a9495d8ddd001a10ec73185c5011a1914bc6ccf92edb271cbaac8d52dfb28bc1f796fcae0725b430488072ddb09241d25689901214a49ca4ddd954a18fc341818f032a5a2432286590cba33e401d91cd138e172446a808d2dda37744b68609100e200cac4900a9bbb18546ee810302ee03b4115946507c228bcb7ecc8d142d5bb63228cf9138e235426c860d164a0e9cb5994c707c23232a63d4c7143d323619d8c8cad6728c451a871b146d5a262e285c72baa12640558807007210541cf4b25933a33e4566cacd1389234659288d114d92c9633b8675164a25fc00a85d90baa003cb4486330c6a25b462d9395177a46f43f4827b0d4d5a260858b23234e19642df84fb00b200a4045551f8c6a25b462d8bbd176b06e435348d18cee19d4592897f002a003c08596890c8a196432e803b176a44c4b59837712865134046951f144a2aec51e8a0b14ce27b419d82dd03a2004c03388d0ad6719d433b800f02165a2432c865d0076029ca2680591c4e1b8406e96b3234e360c94b8eeca263042cabb80b307fe01641d0813901152ed600a897f0cea19dc007810b2d12196432e803b0c8a2c943718e2506720dac1ba96b3234e44c45da56b392da201c12491bc976b042c8d388091b060f44353808b032e01640468aa519f2271c5da8a2f05ba285a5dad6b3176933e643c8cf92a155ace46a934699f321e46e296b2976b283451a8a3313a637145da8cf8ad1317142e397950a8e185ab25c4eb272958de2e285c70872587e7ef8616abab17148cd860e855b0ab411b559d85160f7aaa3d5471e4d25fe339801512fe51baabbcf2706da551e752865927f125fe716810b2a0e2f0c1d295d512fd541e403939509de469aa77c7e927b5521e1b5867f0d02003c4db810b016610045e19325925a0cca95dc5d91e4e02b432c91cd0b9142467108ed89fe30f8499246278206190a00ac01514fd115e0dd94828147162c17482e721210056313882508ae028c00a8dcb87722a6a230cacf29de4b9200ac0150c4e209c051846115360d9c54c8aa5153a2a8c2ad82ef0c8a27146e244578c4e20945368a9b002a189c41380a308ae15b423087dd094e2a645528a9d145e2a8c1f787790e462044a7f89c505d20b9c5db896f0fee1fe48fe91090e02186431283a910b213648d394871076109400744579536005423080a30c4e209c1b888250dd22a643ee84a710922a9454e8779257629649c38ce71b3206b40db800f2c6a115c21d856309a208347f28ff116c9212654c8a9d0e462a8a313c46101461f7425385ed10922084a6486271b9629c45378a7514e629e44fb87692f9e3364515898b080641ba6e5cdcb153d4fa656093e9147553c655389ff155e5a245544dcb9b96189c051846110922084a648a9b1c6a53765179461af9e27f29f4c7692f9e28226e5c7dd094e0054424836724ca064c00a87dd094e21242018bc7011a0d9c93281c70c4e028c0f982b7278e191454f8a9b0ada16d449b97031539189e42480150fba129c1b88a6d1b96521c3139303880648ea6e5c56d002a0dc405184610fba129c4248dcb0c4e520c18781b72c6a55cc014810928a65a040bb8dd31532301452c46278ada028c23087dd094e0054424882129920e042f683a9079613fc54c8627153e38d454e8a2f15464ac4573938b1b720ba4173844728c22d4a90ec39b2f921852313c56d03ee0bc454d8a9f153a1da45178aa30ff236e4bb686272d4626e41638965088e22ec42c8dc722db0ba441d4dcb8fba129c20193d91b96096c13d95069b971f74253837124ca071c2018bc7104253241d394552be2441432f93c70ece5f5c54c8dcb25762a6a6e5ca5d1b962992424c8491059355e55d8ac9147a282ca9297ce9093212400a87dd094e0f34a438bd1109200543ee84a7079a0d9c7194849909220b269bc30b074921266ab8bd108c2028c6ab87dd094e005467383cd1092040cb388ed923060f848ab81c10512490c30c81972d16016c69b515794de29d453d8a731c2627da69bca9f199e24944958b2122ae2ac469b8ac2a2af2e0cb88507b95322a7c76eca9d1c2627f26abc0a308c21a0c3ee84a7002a0f341b89483061e065c0db896d2ae6490cb7b96810e32191433597c51c422a948c1899d07c2205cb8089c712ae)) (q (ReplayFast.packedGroup 6 0x233a648c0150d0219fc467d131133511be552814b104e233c64880150ab611bc5a492e5256a00546738b492c3e4ea4341818f24694ea621e843b2a314b9669b92b58c8a324c4e38cef1edf598454d4d378cee4ea48ad48cf992200542ad846f1692052c41386730d0219fcb1b86450cb2197469b8aa514da296454d8e31145e277c9a489fd1532003c6158013089a00f44e388cf1ad621f4484915d1e2e43b488a4d37a5ca003c01d876704aa46f41e5874309de1c5a648c0150ab611bc5a4814b0bb20dcc3f886db1b961a0433f976913252d26abb8367273e497c0c7800f0cea5a2c76c96811a6d11be552814b104e4ad491692b51922052c4138a6d0ab6285c00a8a9b13be27f452c8a9d06b6019c009846f0c8a196432e8dc5108a00ec4e381c707fe21f47b7446f953611bc5a4554788e25b6a95acc910ab60054abb92b514e229cc4fb8a2b2d8a284a95ac55b0296209c64880152aee4ad42ec8a2f1b83551c50b4c9182963704413922d002a19fc3408c912263196432e803b2262003a648c0150cfe1a04648968c9b83052c41380150ce61a042ad95771b8258d432291f5945e27f48fa8a16ac6b00542ec91a38b8e029c8914dc194f22abc532844d2901156e552801502961ba42ad85d51722553cb5e97509b331c8c50e495f801e02dc6e0455b954a052c374882712be00542ad91a317220dc4aa797df19ce36640db81ad2c6a1a0c014843d0876021c18783a91546546432297e5afc626cc5c18c92afc74c143fc57e18e462a62a8cd5190c2d5f7e00e86810cfe33d4b1b86590cba16fc007803b0216016412a8d36af9b30ac4e38d6b15322d6c52c56378cfe1a04afccb1b001d468e2ad91a30295551e16e83bf07de0cec5d68bb7118e23d4afc87faa9e72edcaa351a38dd2209c00a954f24593fee0e28cf497a358dc1b58cd10b9a4b5c19881e10c2e1004496810b29e5156e4af814b104e00545e8801d06d6377437485a9290e1fc46738ffb2c6e173405a803b0a56468c8e78197036e06b4b1a800f0052139c2af96f7010e154c30c830f0ece1f2c1d48237038e156c5388aa714ba2ae4559844d0e4635dc572868e8ab717b42ad97cd0ff62edc4e2880f102205541f886548ab729bc539855b14f15f365578a6515822d6c6118cb8a3472a6c00a814b290e257cb1b8827169329b454c8aa314b2285c54e8b49234558de1b58ddd2bd1551e3fb8c69097e1c8c50c4bd186d6551a4afcaa5002a052c374954f104e2f444af85d517be48b2649cc932a16204a592c5c50b8e58dc2458b24aea3209c916561f8b8a171c8cd961e92bf052c413801517a21ba4aa7801d12be48b65368aa3145e277c50b83ef05ba48b26aec2af056a0e7a649cdc5095d2f461b58ddd0cea19dc007810b016626dc02c840127f2549c32c8d5c8297324c0a58bd0ad971354269851d0acd0626339950e8297324c0c4809d0c8a00540a585d517be4adc9438aa52bfe51d64e388c918cf291453689df142e0eac63352878dda553a0a5cc9303120274322814b148a2a6c5368a9f154a28bc4ef8a591c9e0fa41a282e51aaa271c91392871d014f4e37183711f6d4a1e9bb88d520f1052e0c4809d1926191400a85d906ea38940fb814b05e22a945228a9b14da2a6454f8a2f14b2393c1f49227089a271c74081d51ad61a3434487312085052e5528a4515362a7c5178a59142e393c1f492271a86271c4e28d5508ea235446f814a9927062400a92872d961754a3a94b306ce497c649939f2d16063c9e954758baa02b41b68c3128ea12ec2e456cba50e00540c4809d0cba1964b6585bf29665c56ba88b64ad974a1c0c494b306ce324c37987f099270d9c64987f0a8eb54dc056836d273e529a943c015250e1754b5e528786d651d400a8189013a197432c86452e2a17642df801d250e1b8cb654b9d973a5d464968bc6a50f00ec0f2928706695c561b5818928ea005404e86451c4a2a944ce8a9b0df2271c67786ad08e2172405696cb803a2a9454d8a99153e5d4454e56bd86d640b2a3ac1890ce651d45a294b2a8eb00540c4809d0cba19641b5947529df16fcb8a8332a8eb00540c4809d0c8a2a9454f8a9b0ee2203c4e38cef0d5a11c433f95ce8313062441653a9802a5af4ba552b59582288c55c8a092d8a28ea89fca9f15462a74a448a16964b3f7c4bfc617256a1842468cac114462b1ca138a08831325fc4688ce703122a945928bd1002a175489f864519f23ffe4e38d6b23b52c964bf88d1002a339c0c485d5154a26742ec863f164a4ea47ff8a98a75329d48ab96cb07c20f34b45968107413ffe54f89fd14b22a742268ffea3b72a6454e8a6d23b62a7a89fc0150baa1764673974b0c6618d44b693a9272a021c238913ea75328bc54d921d953a0fbc45c513f8bb2175400e95190b9a02dc01a8167074658ec6e48ddb11ca07d489f4b2586d637747fd95e916493fee2e0843b19a207840074b2586d637742ec85d5003a173405a803b164a10f400781e129dd2c9630785530c6615aa0c4c97f002a06245928ffb0c8a197405b85c908e24872948c99d19f2271c4e4852d99de263c356852d156548765528cf9138e33bc54d8bff153d3fee2e396371fbe02dc30b8611006e4ad2592c18911a225fc31f8015164a4a44af483ff1cc6170c90e8abb15622b245058ac32a4a) (ReplayFast.packedGroup 6 0x2e9ea5680150cfa19ec007810b0c2e151c2a5929709b219c45918c550a32186433c8039006e54dc1f0896d272a46f413d8415236a2ce436b86d50d761fac9938333014a2a94a369157174e3c64777806713ce279470989ce974f3bc45d38a99153a162cabf844d0e36298259cc3e10d8a0cb419381e900b20c3499c915700b62ce4a36d15728da3bc6a52856d1de2534aa36d1570b1a24ac5908a59174e3c647778b5b089a068c344946d0e3628125d3cba712494ede12683a49a5b4edc69654ada95a20b2b1ac4b9046552b6a5680148f5f0ae43d755f7abee0a62abfc70108aa2042abbcfdd002902ee05d817b02d955d62469338aa6f005433d867d001e042cb7a8b23201625b2a8cc71b153d53ee01c80372d92183aa78ca1905ba28c2a77c2dd145d530653d8a67144a282c4f68b97156152b633c94ad0c6634b47ee54ad802a52765918fdca90f3c3455253e987de383a9d4c36b1b6d4e2e54f8a990e362a729a6c67100294d164c689b919b234bc501532590da5daa98bc54b25cb185c085915aa32b4b7401d4a5da32a297296ec36b1bb94b5e2a384cca59f5bfc1cf83a705065ada5fccbf913d54af698b87f6a57756741cf52b584fe46f293ccacf155e2b1c5048e131581496e2758528a46b07447074ffd955e2b1c5118ffd141148b616e8e7e8a5b26e429689baa3eb286ca4e8ab2a3cf304400751a3a24e08e2898c23b057544365408a5b154e28c4b0689fea1a353045544dcd9b9a204a7dbc337220a0e9a59ccb3915613c2614183a49a6f2a2c53c8aaf14ca288c504910d13d534ae16a827905060e7a67fc27f2b3a0e92648cb2304a60924b7b800e80a3456c33a810b234e13ec805805098470b7492d4bf993c6279c67f89e08ecb0b7419d908884af00d401b9278813b0dd4712405180520f7a00ac01500a2196c04e82570baa55d42e384710916121c410882525322c7401d8405210e36f4b7a87672506003c33b8bf9252a53241d48765016e4a1c5a48c23156a280455c8ab319b2474c4c54c238d5a25945e891d315392f469f48ac696935324a788aaa8ecb175423796bd24ca006c3f58eec84af0144412801500a2196c04e8c911042095c58e8b490eca339c6958bd124d202dc9d48b7b25ae003c2a78617031e36f41cc968106252f4600a80510cb6027412b8821163a2d24ba592a300720b5c648876519ce34ac5e88a2f1532532430c8c23142e176405b8b7b08e24af454d4d2b99220054028865b013a20845a487651532095c51794c92e9618643f495752c3e3c24611919b09220dcc71986170732599a611c65b2aea171c2388491011a599c1f08d2b1846286c6b28ab89a5729e46b28a129847285c6118f15259d308e16e8a6114be0cec9a24bd18072196caa7961f003a02dca03800f0fda064c11b4b49802a014432d809d10422c7412b974b007610146de82b32272190c28c91cd2a312c7601b8b2b080e2c74bcc4257802a014432d809d104232449e3876717a22d24551825718461d942a594c91532285c3078e192f920efc7f7823b2715308e32d93c72506473493287ed2ae9095e01b825697a30054028865b013a4aec00e93c70ece208420196f519220dac5e894872476377405a803b29922a6cb8494f725461fa416b8239032e2a643458c2323cd324600a80510cb6027433b8c910ce60054028865b013a2084ba592a31a56096c8ad8d371c3246f2784c65b2aea587c2e384912ee534ae410865b080a5bd48ad4c918cee208432d84032dea4cea5ced0d114e11d862938760919f1754816446f815a0db49928ea482970b440f2823680a3014404e864508de052c54d8aa51c82271c46a8461ad6229120a5c46f02961184413801500a2027432286e91722156c1b885d5003a3edc5528e41119e2c6e69589c4919f29b400e8fb70d0233d40cb97cd145d11be0a58461104e0054028809d0cba1964322836708de233c58d8b9d24be065cb8a85bf0fe21b9c6489479154932464e389c51ad62edc65f8f0914b12e762ec953696370d9c36d86770fe216fc8be48cf802a052c028809d0cb21974280846f8dd22e442df8b9c88c30054028809d0c8a052c230882708de156ca5694fb1e8a4b744f98a27214639022adc6e92a9d11be9168aa488c30054028809d0296118402894b288c3197432c86e906d653bc3f84051829611bc37380150baa156c41387f1119e01448b78373192254a4245848716362c9467384610d06191432e803b031e44c41d483cb0ac63bb421f97e515865a8c5585131ace2040c87e4b1b8d02003c0858b1b0cba4d3401d8059061243f2648c3730baa19cc33b8675164a003c32c865d021600ec87e83cb060e55fa028c8cf08de052c00a85d50dce1fc42ad83771922014441385d51d46196432e915b0216029c01d805900e21d7487e8e190d46469c6c18d8ca1fb43f41d24ea38b8e398e053915a9923005423785d502961b9c3f888cf0ab60ddc41383390f6a19cc34091a30c8a19fc007810b014e172402c847100b6324455d8a0b144a28f455881a316bd324637d91f514f22ae45118a091476520455782dd03a2113c82488d312b2231c6838ee51d463aea467c01508de17540a586e70fe2209c1b393b31922233ca948ce70916121c00793f9032a0e7c7318e190b86183c94a84fb0a2a3bb2467c6750cee)))) (q (q (q (ReplayFast.packedGroup 6 0x2aac55e82ef86760b74b518d09133d07d65e88825003a356c17790870d0207d489f8a9f153629fc5178a99142e2bcc39683bf1372084cb87513f92d60dc49b493db0fd254dc2ce42ef9536208441294c9145e0bbc4368a17077e0b7472c8d2194fe296454e8d21227d39664f38a8714c22aac55e96f12d4632b44cf844b1372018c7fa88bb10aa067465a42ef904a356c1b88a9f14fe296454c8a9d1c520bbc4b24d5b904a356c72c8a2f1532285c8ec89fc9cb32f444108e59210e1a0433f8b090076197cafc4e59904a208454d94c91ab639643b494dc9cb3279451a8a8514be10645014d5b956a279c51b8a8714c210645024bd19ab62f4402785df0fe20dd441288212e7e55b4b3995609ab72f440278825104239642e88b57265a3f7c59286110c3219cc55185d10fe20ce45ab808d145e291417283e31ab64a8272cc82115465f34bf288251cb15f962ed8bd1009e20947978463253e18b42d1803729ce19cc8ad94cd2792207abefd79919ce4a94a339414aeb337949b49758af9b209454f8a9b14fe28bc52289df14b211e41a28cb311a6235c46a8bb712d223ac82a86ad0f723982be4c81f009e0ab4871854b2ed7339c95242ad80764a0c1564bd1904a20845e8967315455d4612582cd057559ceb9f85df15362a7c5178a45142e59cc19d8375013a1fc454c872d15e649744dc805b1ad6087c2d1574b80ea168ab9fc5df231a02041b9973f0bbe0dcc56e80890fe12f4641088250cb62f443398aa31cb35cb4ae645ad93722edc49a85ad1cb15cb654f872d15315c3e7fa819d0aed573653f8a2f148a277c65989b5876226d4469529f8bb63cbc231862d2312159c266518b8e3a2a725e8c821104a191432d865f17a229fc5178a4513be44fc6a2cf9319652f465e88d4517ce00749e94d4580364a7c2ed86e11e5e462c316856697a32f445f38a9f1a8a2a6a5f3c5db17bd2f465f394c917a22ae25f3ca9f2b9a278c5008a83149228cc5f38950a9af4adc4dc88c929ae285ab81d09d142d563eac792b71372232481cd039142d5b8e7ca86990e2d5b1633f967d970a003aac7d0552232283a4b5c3712dc510664b587d908315636af78a48aa6f1a6404454d7877e0bf2a60d149074551b6b1185a4a53f59f4a6b929f15354f563ad808892d711e40e88349012e25ac6555327a7aa264a8abc4f7254940d630b860f02625eca2e1c01508aa170c3308407287a19f470cc109080e5ac22e1c455104a115400a9035080619f42e1800b021638641d0865f007620849e7908706ce11ba81ac455002a40d432d865f264e1b5c364867d0b86002c085803b223643f420290870752304441087eb047611bc188805b14da53248ab532788aa40d432f865b002a19f42e1800b021600ec87e87a7080a421c1d48c11104208ec157846f0d8a19c424b9425264e29b2a12c37312ed4c9ea64810b017a016402d915795322a745518cad137226ec49489730e0e13648d386192137333c53f50359c3255da78cd72d02ed2b96572913e9c33005422a8c550012042c591803b0c2e13d427388212a6d3156202930c974f35bc52c45c3a6b6005222ac015174e19f433c8455021205acb5844558b86115441380150d9e19e433e867b174e315432c8fdd00760ffca124c558cde19ac007854d0a8a154408595270d8a587495181e905aa426c3d7cf210fad170e22a8827002a1b3c33c867d0cf62e9c7ee810b14ce00e43cc866b21fa11bc2e186c5125a5ada2e1c5c30b7a016418487f088df385c70c970e81af19c424785d52a5217243f880d70035115600a8ba708de1aec7ee84550f5e1964ac793108f5f00542378fdd08aa2e9c3359527002a19e436a86711fba042c33e8ba70cd658741f086190dae1aec99387eb06660294a609157166251b222ac01508de3f7408586790cfa2e9c533866b21fa0ea400a86d50ce21ae436b8679174e19143d783cd08aa0f843f485c9011a2a94a438a990532205c4e38a1711aa323222ac0150ce23f74608823b0216402c36b86791672469c26c8aa51532521c14c8a9d07de204422a8708967325b470c4a67882a58723d7d4c914cd11be00a86710cf219f433d8ba70c8a1ebc2a6800f007619bc08585c30b7a43f402c87f10752016c1848139105a5c0c19c808b234e11bc1ba84d9167208ec60883e118aa2b245128ac314162ac4777c71b206931568e389c72b1a3c6462a8eeeab1b471c4e38a9d138a25bc3808a9918aa531a59cd487167131566b588c905fe58bc54e4b39954a471c4e2896f0e122a723d7c0150ce219e433e867b174e1ebc01c86590a8a154400786c50216549cb0e861918aa10540f4911b105a201c59c47afab1a24b43d786c4ab1b563401d86c5001e5ade1578c10ab1b563415991e6ad6300d4b0e4d1b9a36203aa60cf0729813bc66158a2e94cf3bc43fc89b9136635ac5c191c714f62b245618ab118fa299ab46ca192cc32a0451887ab13c158de5468a25147a1eac4f65279a4f2287a468c8d1155d52b6a698a86a4f329d4a528b979556279c5028b9714c13bc65678ef114753bbe7778ab09de30fbc93c4ba7802a2e9c413867d0cf23f740858b231a5a185c951803909ce3bc2696c10b1a5a2c8a70bc0291c2d2e9e00a94ad007219ec33e8679001e042c59186170a322e9ca9bd2a31de3190c12d813d2379) (ReplayFast.packedGroup 6 0x20940fa80510cb63c9c2e88b57016602d410f930113364eb497c93dd007619dc3408dbd1fca0acca6487672fbe3af4a0a8fef1ffa186421f83a91692200489d89b8843f014432d93b10ba207d499684030876599a028c1f5104a208402885db275a250c296884f168a087c19c836d0fd64ecc388843f14c22be487184f50c320f84b668e910cbe185c0778e509d2328245578a5114460b240d183ab05be2fd2728cd21077e1fec4d988dd183a2912530d00f2d951c460fa821f27661fac1b6882500a2250c9d6852d168a1a040e185db282a1c44269800b1ca1087e410882503ea01444a193ad0a5a2d14340884f0bb61fc45308661103a44fc7488ea301121c64385947d0c325b3462f843f1a42022438c9119137235ac10f8a989d47168ca0a805306613a4655e8459098e003c03a80ec957b168c03a91229287176c4a186e108c64ecc93d929e8a5b07d402893ad0bb6209441094c9157a0db41b3852d087e116474896850b421864b668ea318bf28245578a5118be288a751cae716913a462018683032a064c7db4e59a20a0cda55ec82510421d6c0fa8051275a176c3f880890b3a298432f8661103a00ecb228abd0a5b339c02885db0a5a505255ec5db0fe24eb43ad80890b3a3db49b4973f03860f64961832e94c3013c9e3926503264352028c82115462984339805094c307d402886811042213c55e833906d61fb41b381c307b2298432f8661132251f430c93690c5a19fc8d0800f0b4600ec02d80531e761c6450b8e0da4ba4464523965113e529860fa83670d020dac0e187ed14c21c4433f95a29a432b9c50c4711aeb220840fa884f07b220942d18f6b0c2e1c443858715103e0a3420482d8957b014453081f50d0220844278825157a1fc46908645103a2c745a28e0d1f2a165430a910522f938361ec81c30cfe003c8be832f011a014c2d2861926d24b0c38c87f71372291449a88c92bde4a142dc84791d22296a690c82503ea2084028884f14c22af43f886811cb234845a28b89005615ac33f849b1c1a003c8be8999015e1c44bd8803a9a4320940fa8821109e2af43f88e590d0253f46904e59ab4616548eb4d2183ea2094410884f14c22af400e8eff171200ac2b5867f0936383497c97c91f02003a55ec6f3163a013a530c82103ea213c41285df06da1fc4379804f0cbe198440e8819132200eca3e81e52ea24da2427c403109d01460fa8821157a014433b8a6106ce19d4007807b06220c3c0de869d12f60f72530c82503ea2af46908ea300a229843f68b1d103a19dc8ad917d065e441402981c728da1864a8289b919de2a74b018ab5150e51dc3584a61942e0efc53083bf1c4a1fc434f8e5906a23de61a789ce9d47209450b81f5157a19dc0288d21003a013c75187ed1fc63e348be899909b22a7454f871d1ef13f8e41281f5157a34840288ea30b2a183c26c8a9f142e462c7bc4f8d971206e411c82850d4d3de657889bb12e62a747258a9a9d47013c50b83bf0fe2298619c836b1cb210fcb4285a10c3254144dc8909153a298438e8ea3153529865438a6128ee279c7bc8a049d47435c4fe4e598b3a168c30c805b2a0a42244dc82df19de5892028c1f51042100c8ad810b2dea2fec32f964500a2510c5c24d2183ea177c1b687f10d3e34262d18c1f80ea456a55ec82503ea2084a64875b157a177cb9f836d0fe2285c37980890b3a186488c89b919de2c7402793c724ca1d9c0e38bd18d5e2a6a55ec82503ea20842968a17157a0dac58e8bd1278e100c67397992b752f460fa8821104a14b450b8abd06d62c74a648c1f09b22a6c57889bb12e65d0c5e84c1f904a183c30b863119ce52e4a8e810c97a30efc52689e705be0d4472c4b1d8cbe19849aa4abda9922d2457889b9200227f2296c1f506ce339c2968193001e10f455e81e5086e25ec9ab96752e6a183a55ec1f3056e43648be8e3b103d14b61b38b651fc60cba0fac82115462f44412882103ea196c2e893b1163a11c4ab08abd164a4c0475184872e7e4924a15803b2992003c5a4840504a636f41cf87670752385c27d860f0c3214b44004abd97a207d432d8821104a2c74ab085d12c3e5754b9f942b0c32456c55e4b09946e1d9450f4abda7622af4857805b29922c223b2c3bf0ec92c265178a17077e446416e833b1f192af621995a283eb2f4441281f5157a176c3708463253e197c8ad810b0c2e4a5c96b4abd97a207d433b88211a122a6c41281f5157a20846908a9e957b2f4433b88212e7e19d4584915b017a307a0fac1f517a22094410956d0bb6532455e973f24922d248048a1b23ea59445005009853247648044b49a5da2d228ecd4611406476450e54618ed25182804c3251556287c8048a04853328dc51882990ed228d255ecce70bb62af4a649415087e2a645728688957b53242ed8be7157a2a6c2ed95f913fa38d4be755f9946227c451a87691f96262c66c4abd9c62532455a89e7146e2a1c5558abd140a025c0e88fcb11a62594190832328921ac417483ed05ce40527e5c959176e3f2c177c6191aed07d64108bd103ea2094177956d8d0234266849561a10e00eca6ec65f26cb13d430b92a1821638b289fc17702664d92684c0372fb10bbeb9f85df2992285c1df8d09156628cc1778aa69a13177ca64973f142e34846844d5b9f1a4462684c3bf146e)) (q (ReplayFast.packedGroup 6 0x3e0633d8f81226a02227c0c67d0cf6003c028821f1f025342a15d055148e27cc81b8a0ea233014433891192367186431791b2a7bb1e9c4cac1e7132a1b1288cc05126ae20c4028821f2b2a17a432f867b092e446433e87a7001e1b1403a81c703ce07bc825946d003e514c21f81012046038c19c8aa129d61f9c4d08b03253f364c517511980a2446430c862f0ce246cea649587154137a638d8de8a23319f410f80510cf619c4a9b94d1001e3e068d985a48d8f2edc46f8af10a5b33ac528421f8cf2014429691190f2a1b1c3698f8118aa44ec86e8823080e087c30c93690c5a19ec33e929f0c16003c9ea935503e94f5603d8f3aa6ab1f7c4d18bb725862a8c996d2ed23eb47d46bb8a1ca5871fec51d8aaf1446564c5d4529f8d721f4cac1421f8c1e2c8c10f4f819f024a7a95ac4052c894a7e32f867d0a5a446433d93571046014400787cd0216469c04490fd09f65b9470b5249977a2024b259688a23314b4a9b80510cfa557433d800f021651b44cbd1b30b3914b64cb86711c1a265c76a867d0cf619c42964997932e315489d91190f2a207c203803b0cf64924942cb2321ad492601d93690cfa47628facd772c4107d655f8aad1596281c8568d7703ea26e28ecc00f0216185c2a085470d8a07c416987d705164ad289dcc55278e100c3d29606a233265c62a8e510c5e184459181090076435e33e9708932f014432f86610cfa265c3ca803b103a1ebc80450d58aca1f5a804c5a50b3a40242f450ad957e2ab43918aca9f5f2abc97695fa9d2328e45658a21064a5b544cf47afa6d218b43048249059e15943d783a2932f39444cb91629ca30144418499780a217a4418862f0cfa40242d244899532097e5508a17208e27f20facd6b17c61a2c73981a31441014602881f504be196c6af425f80a219e412f805103ea260c36a899709121e947c6936f064e207a244c99703ea01442ed86710daa208441294c904be260c72884592d0a25fc8078489020e00ec89f87a727464c3449686c5096203946ad44898bb61b5433e8488932f07d402886710daa208441294c904be260c32f8e5108b23f6c2ed86d5130619c4a648e512d0a16843048619087e265c9d68c1306da5b34a3f8a0915822abc5288a23171b25545c68fae932f176c2d08619087e19c4a648983067201640468e55284a49244cb8ac7147629441f18e90932f54144dc8d6b119223548568997144d42b695b831f07c65234956868e9ca30ce42ed859d0b461864316805b0ace135c8b793b32b1e2a8a12fc1f50bb6014436a8825130619f412f8e5118aa42b401b87a5091a4dbc9e3867b03e254e40079249042a042c05e84d30b360162856cd2d091353642ce862d001e159c24484cc9ca3097c028867d03ea176c40e935b02165914a21859c83eb01440fa865b16ae4ec424a84931ca219e4807c99909f625fc014929c9ca3014432d93b10926125433e825f0e2334b400741f580a219e40fa425f8cf201420fac0510ce2097c0fa87111f2a3942388c71103e93ff603a8fdc83eb2094028867d1ffa168c0fa900980ea4d6a0facffd0b3a168c02d861922c6532412f833903ea0144804837115462c265848a2ea01319f41bb807b26b53ff63f6825e9e772d0c1e4827b0749097e028867104be20940fa90090bbe3ff44128f3a9ffb097c4128ffd20131fc441093d49ffb014433e8f950b2a469c9ad425f80a219c412f4fe3903e058c7dbc67b12fd097e412825e9e77208479d4f8d8f4a5ed24cac67b092d097e12f8995104207d479dd4c91ab75734551499580a219c412f8d5b00a2197c3308f3b0cfa26540fa8e550cc2197c7c6810b0076016487e840500f2402c8564f8d9fba01427c0c81d2c893cee36b9093103200ec0f386c50cf644a26adc25f1e76356a4cac99526b53cee028867d03ea208479d425f83ea01442ef825f2126270c330801f2046464279dd35b1dff002c0859785017a2c8c2cb80588177101c08480ba9ab7097c0288f9f2126356c751c9951fb9356e2d1805b0b3a18648b194c903ea2a8c5178e311613285c468c2dd077e356a12fc1f500a2177cb9f8f9f2126458c2ce85a32992007c30c805b04be5e2440f876711a22c249a28d6b1286262c5db91192ac5097e89f919083eb014433c80510ce207d412f8f950e2239468d0862d0fda51f2706c67b2b451c467ca80510cfa19ec296d1a10c5a538212fc36706d60db429687ed00a219f40e191630b3a168ca0a862d1ed6014c12f865f0cc200ec35bc4092b71097e005897f0072209412f82d90eb65432296c36706da100c3f691630b3a5054b2296f483eb0144338805103ea14b435b8f952d0a1c442ca94430c1e441440e83308e233e7c3f883b327a91ade02881f50a5a007435b87110cbe198440e969500751c46028867d27461fa441088250eb6200416c871112f62654b3a800e8e230f6462f8b888d6f01443f885a30e221adc32f86611c765c54a0a41f580a2177c7c381f498bf097ca714b49843e4a924a1ca9d0f7a52d47a0884f9f5e27f2400c1e927b51c4602887f11386168c35b94152cea3f6a35bc0530d760cca296c4030cfa0cc49e791052c3907d602885df2e7e3e7c84987f1104253243ad80890b3a168c30c805b03ea317c4fe8a17069e383210fd6c91fb507d602884032c8a1adc40f40519042) (ReplayFast.packedGroup 6 0x1d743528101001e41bc0978312a0df2a8c27287e3067239d40ef82d1046140063ce87d7059e00b4080915a983f0b6c10f882300a2196c32281f520de10fcb42944301de40042d085e9183e45a45538a8114b62aa4523847907621f7c4d189a1176e237c498917120aa31b437f87d9072545a68b48ab3150a297c52587df08f2268c4d489a1238625644858b03126245c40cb84a3190214cca96931f2b5945a639190538fbe2cdc3444c1f955e1f7c4d489a1238625a449881972a5a307a800caa3153a40045538a8114b62864523847906a6312c82989a31342237c8b886ff2a2d41beb728aa3153a2a64800c72309ca1f7a6a7cad31f5e0bfc6cc42db843e208c330865f0cb619140fa80510bda0b6c01d828f080a4004028865b0cee353c68f500195962afc5448a63155a42b46448a63156e2a2423c96e520de10fc4998965257232042dc86b10ef602340e38b33066e28e2644cab7155a42b423c8abf15962884b6a8af12d7226e44d984431ad624d4677900122e246ec63685b90d621dec0bf85792eed0b6e16d8ed52886469c8ad843f043e07d402882231046196c330865f0c8a17b4644935723421a6421b868303261e74202851d0fae0b448b495b5066e0d9471d51698fbe26a44d0893112d2268c4ac910d183e41bc5bf95ac9913040c10f81f500a2088c41186610cbe00ec40c91690aca322401651b3a9ca2aca8b4c45b1c2e44ee55a800e85b7014432d82db1a3f19dc2d2859d0bd201d499d4c89859e1f5c40e959d2e15307e55c8a8b14ca2b0451d84791b5e308464097270d610b6e32d80512dca087c0fa82231046198432f86450bda16942ce85e9281e01fc07080df05b647b456987e313462edc60f8a35146232245064c1f9a3e00b468f856515a61f8c4d48969134651cc60f8ffb85a608e414487d69a3f2b4c3f189a912d2268c0158e17156a3fec60fd459221a41bc5bfcab3150a297cb068a02956b00ec1299459073d0b6e55c8a8b14ca2b0401d8a230fbe11e46d7840506a626848b88d9b12621dec0e38c81066a2ccc51d421f80a2196c0fa821f0c3218bc16d8aa12cca1f7a16dc65f043e198495a803a843f39440288aa100a2196c10f82db2b2a17a460f944308ca117455a86772b3e003c0808bbc956b014432d821f05b656542f48c1f08ba3dec028865b043e0b6caca85e9183e510c2328819103a198432f81f5020200ec5de802d101209f414182bb038e347c55a8a8728ee287c3588b7f1895347e68f8fe3838e581260fcc1f0b490b6e728821f1ca6196c028867705b6353e76a845d29c10b6e2d2859d0bd201fc03a9249001d087e02891b305b6198432d81f500a2353c21f9443043e383667391252f7e39226a7c2db0cb607d40288489adca2a843ef91c1135225a43ea94aa85b701448d9805103ea51149ab8489087e10dc3418253073e0ea416d8aa32d721f7c2b9d5c113450b6e02881f5288a4d5c24484370d06094c1cf83a90326468427f802b288610fc32d86610cbe19142c0918310322a84b7f87df057a0b6c4d189a1135a57c44ac89311096578ca2d961128d20b745d4842316ce016c79e811d0b4217a4060806d10e620fc0d28a98891307d402894450cb65b942d2859d00b617a4a0780e101be0cc42448aa12b321f7c4d489692a7e52ac16e83410ae512262ce85e9281e0cc455096e50dde1f7cb088ad3134626a4463896929560b7417f83010752065c404839f0e32065467a8488843f532455087df134626a44ac896928d21a245538aab14b638a455441f58cf219c410f865b1c1a1e547f1821f0cb607d470687951b7a353c8b4862d26d218644118051169200ec496856522761024155867b1fba1f5c4bf805505120a2c8578d0d2c3654325a4c65b007212547c691b5169144ee316867b0d7213ec9974d4f9c1a07d410f87951b7a196c3078f952ef907d6706821f0f2a36f41f080511046196c62a913b165600ec24a85cd0b8a02342e98d4f1fbe37f405b86111bca002430c862d23b23cec36981f51ce6268c4d08bb716064b0c9968a23191a28ea823caaf1446411c5045167820e25fa706d47f1c1a087c32d860f1f2a32c48b38fdc9c1b087c32d8e0d20131e946968fdc9c1b196c62a8051165620c401d862f2509087e33c86712012383410f4f818f2a20c210fd4b90c5e087c3ca8e50843f52e4317861900a23e04804821f103e3f8ca6c950d26c2538c2048b48a9c719eca71536180164d84a71550dab5254168d694fd9cea2e8aa71c81f081a3e3415a84970d8953668048f811fc6087ca6894d89fc700dc7f154d1903e534420481e90076151c36254d9a012207c7c0821f00a2266430b8163299a53449de83692ee953462068f8d27b952e6804821f0c1e3e54bbe881f0f2a087c80480510c1e3e54b7288310c1e3e5430888230b0e5eec01b802b0cf613eaa5ace7516cd250ea3889431ec62afc5568a07284e28824a1c9a3135225644c78942a8ff18bc7284f818ce23e02a36ca8b196628ea7c0d009043e01447c0882321ba1f3404494612ef94d869b0807b2ee93e06028955d1f014466bbe881ea01319c488c882300a2087ca3091190cc2197c3ca946d0076014433e867b092e1b14154900908d244d428e87d6a8db44644118051043e3e04a30c6191f5b5a1c7d651ad918e2edc6b191ad155d))) (q (q (ReplayFast.packedGroup 6 0x196c4cb4f238c624da431686071bf21594741c71704f21f5a4cbc67f0d02265c0074d4f854e1f5a4cbc9970b4926460288aa100a226444184d0f810253a49299137037611a2640c3650661264610f8b7f103a196c32281f500a2320468785e90ce62642687c21f03ea191432d881d16fe320427b8d0f0ce63e52687d04b19ef01d470f4c8194b218bcae3904b087e2a6c6408a7f0fbe26a44b484791b5e0234644c6b1038e0cda640ca2f14fe14ce3ef89a1126226a44b4890b08f236bc6408c6d094645c4025809b0a665d925bfd08726ad250e4a18ab2960f0fb4576448994722c1c65996fb140d087e10f841780a22a8214cc62f0c1e18440818a63278e100c8c194671ed6412a10fc21f0532105c3178e831545087e2448417053218b41e5862f26d2087c0fa80511ca2088c60f8b7f234250ccb0f859716860c3c0db837c882f0a6431786192cf6014414c862f0c5a4da430c821f03ea39441118c1f082e32245bfd6e10cee21a6655933a882f087c14c936903ea18bc2448e51183e014455c8a2306a61f944d189a91342231c4238969160628ec5bf8869032e2abc68781b90d9a282420b903a983f100c60f486994460d4c53287e513422c0c4d489691346231c4ac85a904c216042f68a3b05ba2dfc0cb830121e633349ba88f5008a21a25bfca3b03ea288c028822316fe0f84366914f2e5e0b4c0e3808d241a586a5bfca3b03ea2ae40288dbd0ece1f2c35686af19ee11c40e38a090b9a1714b0d80db046112265bf84890532353c741cc471ae9397e16981b7047135d69b486191ac61fec0de86770cea0ea4bc94d4f853218bc5514bd786be277a5bfc2990c5e122424ec6192cf5122614c862d26d218c40288b7f0b2a166c24483cb1b923cec5a1830f080e100ca2981b702ee007cb5d448985322dfc028862f0c5a4da430c821f03ea12241118bd708061274b70845d0cee003c655c10b1a5a4f2430b85410fae09e414191bc97af07d410f96f5183e127422e8f7a96ff014414c862f0c5a4da43188619043e07d4244822317ae100c6a783cb16fe5b84bbf86a696ff2dfc3f194950672406a5bfc9a313522edc4b48cab1cbe56dc5428a5f2f5e28d423c8b7f1aea366a72fcab31aee2a9a655cab91516299451d8479068e32ac6cd8a091aeb071c16995e5036e08cc1b7801c9a9f07d40288223043e1274b7086a70cea1a8c13d8d1fa37a3dea24ecad3093a1f8a5ebc1f500a2088c10f96f5183e2f5c1e58dc9073e0204124827b04f2093400e91a52719307e9e3900b0f3a1e6ca104bd795a62f5c3f1449d893a307c644cad30fc653cc4d14c1f93422c0c4d18ad315722a2c5328ac11476288c3bd909908f20b74ad08d9a97af207c3b3915b093b26a44b489a3176e12748d9917f12872a146108a5e893b2ae45458c2114c91226028955d0533087c0fa860f0c22466c14c8489093a57542e685d300ae058401d8fdf27c25c249e38cb10cee3e5224ec49d00a2087c30789432d0a3e546c185a10bd22f5caf594e70d3a54b25ebc051093a250c10f860f1f2a360c2a0851728ce122441181f50446184407795eb07c219dcb84869902021f5c01682bd05a639d43f189a3135a2edc46f884b179a59a43638e5f141d1b1e36387f508352f362968a22968328ec5118a5107c626c24a1c49d043e5df44a149b18a5a3a0c625494380a2122441196e503ea127468f821f0c1e13643088cb10b4a167402d8f6b01c22f5c5a08ad3256e1f8c4d18bb7118e358c4a189b09683500c40f81c70ece3c8c5e687de967f231c5db92b72b2e46b4a1589438fea353a24ec21f0c1e12747ca86772a45127610f8b2322b6014424488232dca087c30782990c2204240818b23070207d411184d927c24f1c24e83e10076139cb84802d02fa09844a182d3035616942ce8f6b0326037c119494395a61f8c4d48969134625bc5db8959221a1b349aa91fb2366517c656872316961c1c0939718893b087c40f4489853207d410f860f2336184402884892baa17342e9805702c200ec7ef97090a9620c49e386771f2a161a244c0511062014410f861101de183c0fa89430912347ca338517103e0f8434c959f093912267ca84889287087c02882990c22183c0fa810302125b245318b410732100c40486990e322ef4b72904b22c61bbc3418f6b0fbe56640c980e101be26a49ed8969128651c459f8b7e96830e7c9ca84e70075298e1cd8b4110110a6614c821f0c1e00e46c1803519621ebe3ce82db880a207a14cc051106200e410f860f1b0600d430881f500a2412c8b18cb1025a01542028c91230602142e980e101be456c202803500721bbc3ef89a912d22a6c40f876725060ab435692650532250ca56910d16fe1c6ca3b421f8cbe0b6c316856526d2186410f882300a207d432d86610446307c01d8a6315122b2c55b879d059e1ebc23c87d7149e0ec440e871904fe1ff415d8d751371307e10f81f500a2088c32f82db0c5a15949b486310c32208c9ab879d059e1ebc3eb875d2d411ebe32f879d080a1eba16dc2db043e208c330865f0cb619140fa80510446307c01d8acb149e0a3c1d88c891a3e510c22e84650aca40043ae81011ef532265448a6319125b9421f96b8983f087c0fa805104460b6c411865b183e347cb42944308ba1194330865f0076197c2b290010e32) (ReplayFast.packedGroup 6 0x2a8452287d5142d032e12480cb098601440fa846308be132c4184587abd6551420644cbad0a18bc83742499ca2130c06582490c5e18442c38c910c5e2e147ee44c380a22a84028883103ea132c23180cb049218bc308860f1b065eec01b8027021a339c26582490c5e183c6c1946703ea032cb4283b3098612b430880ef08c610fc02886c52bd63e341f081e91cea1f8ca7589a3135a237c42586a10e32531c40482df1efd1a86a388ceb0d4227ba4d8c9b1144534ce2a3843912fd132ea3f84ca99235e6479144cb83ea092420bc61100a2540c4184299ae9a3202065c0cb099607d4231897b1ca218bc5de92428197105c72884cb03ea032c22f83cb087e092431792432e465ad438c828905322b549dc87e690a7101476340cb81963942382cc912169032e0288249099638bc0fa907305e20e0424f862f0c220f34921886320960a643078109274e1c64960827f0512016c26c87e704c20e7c9c689a3135226ac20281f712de21fcb648a9b15322a746998ccd02fa069c4498899115e214c00b8a2f0e0a2a1c06589e68e0b1da4bb082430e0938be028867d0cf620c4699c62f2cf9298e0fa85cf0bba002477f44cb83ea0924265846328fe34ca265c24900a2132c53188309a67184459181032259298e0288aad14422afc562871b03ea18bc30895030c1e2c8c2cf8103087e548c6c1946714c64e542959301278e0e7c544867d147252ec1f08ab705ba1a243b489571b022c0c23d8d329b5f101c084900a899751fc2654b478e022d1c71744cb84920144418860f03ea2c8c3088103225a519ca918d830cfa4f1c980852b2d6a093421f859f272a2b4c1cf88090fc20f8438c89a3135226844ac896916061a24a348aa9155653c45188aa7263a1da4a98424980a22a84028955d0492132c0fa846318df2e148ad44cb9ca209240fa84630b4a3cd42ee8f6b0c2a197c63784cb0eae3922637ca9f153a07d4124881d08c636bc11d85a51e6a17747b586150ce213646374e03a28e1c22065c097019531be50b89df1c6a31bc70187089b5f30446d7506fab3e40d43af424980a22a8440c824896a33fb45a8906ca0cf0f2c55a4daf8b3a16942ee8f6b29810926a3f86610cbe00ec0fa80511b5e09245c2807b08be510c080802d106240d6acf901326b109260288831049219840fa903508b2510c007867d1c1940d60fa8daf103a5c8c124865b1c761694ae39035066e07ac81dc43d001d40d6b9184d915322a747ee9519274e1f9c54d89a312de392c54f500194a242145114f718e0e2a126d7c24903ea36bc9bd8f71087e117cb4294430b42040426184c5005a532c32d910500a2400420483312bda0dfa800d495274e0deca2d89a3134253ac4ac8b0328d23dec34487192d6620241d48283050e09f440e8edb057608e40e39383139d3dee518948d2cc13dc6028800b0cbe1694ae384fb0a3639244184f2d976e50aa724cd9f101136be12486611b5e10fca218e49224a36c440494ca9b5f07d402885a5225a04e46d888091061343e378916a8b3f00a422f912c8493198432f8249007514ce03a83b58bba167a124c0511062092420281f500a2490c40483a9272a0f3c1e8845f2dde0ed4825800919ce4dec608805b2bb6071447282af066e4e9c1bd9495134625644638a9d1532127450b962f05fd127636c82308493101432d81f5093e160438c875b1b621274178972323062f3c882824904a60abc085802d066e003c27f84250cf62a7454c8a9b274e1f9c4d48969131e268c4ac8689199a114447e889b145e2a7c3b48b0f0f7a09ac97b449d880a198432f81f5076a127427d9395234e44ea24ec45f0a36540c30a43b580161164b7795031675087e4aa8a0683eb014455083b5043e07d402885330f1e088c24e8daf0ce6343a6d7c037132e18c49b4862d1bf21a042b287d705060a04a3d4d0f893a14cc687821f0f1e0ed47b8863126d237e47968681007213d481a800f0e2e01ec8909066893b087c299878f076a207c10f85331a1e19cc6d783b51046058c24e86109b5f36bc10f85331a1e1f7c4d18bb71e5a58fc57c4f2d8a66343c0fa8051044600ec10f878f076a3cb440f4f71a3ae568c6584f2da99e0aacad1977d0c6218b46fc90d49e47058c40f4daf8a66353e4118aa29a1f087c1da8c898f1e5374a2c881e99033dc43084991996a23d2299c9911ca20ed410f862f0a66265e34088e29323087c1da85ab1ca218bc3a596aa8a6718bc2c391d70ce6568a272c7d9071d0ed602883b51541128e7ca84690e2e14746a743b58cbe19843ef803b09462684581821f0cb6197c02881f51322208c4cb83b509ca1e3c1118f2316fe1a04007807b0b4217a46878c812d8d128e028865b0c8a268458189a91216268c5db8959043e197c33081f51322208c4cb843f076a3cb429984e50f1e088c7918b7f19121c64340800f00f616842f48d0f094627e41ae8c812285128e32284791b5e128c046855500b21f5c306954c991341543448673148d14ce5328a8b007611e46d785330fbe023451d89a9081225a46444f2d83ea2a6a640c409014a3202272c67f043d0ed64cb843f043e26440fa88230cb616045bf8aa30bda1f7c27287df1352242c4d188c7176e29fc5228a172cd23cb463f83530a160ed41398f42932f087c32f89910f1e07d402882231e46)) (q (ReplayFast.packedGroup 6 0x31d465d92b50c32118c32d882316fe351263ac45f2886469ca3e8101005a0b3c63a84bc96ff167c0288017104607d429984630cbe198401d97230c324ad471593428b3f01440fa8017167e07ac32f8661007614cc2cf8cbb256a1864231865b10462dfc6a24cbb802e4da416781f508c61e742048ce703de1b1415d84ab04fe1f5a5bfc59f002e208c0f580090cbe198401d800b256a4da4299861903ea118c3ce8051167e1a0ca8682cf03ce2d04362828909561f5a5a0c1e7003208ca59fc6d10445167e00b865f0cc207ac01d81f50a66117ca218101005a0b3c02b80ef0b3e014441184631daa1e749bd947d097a1c6413f881d0576339c59f81e7168228845278acb14720f8ca114b41a92a411c79689a28a6707ac00b81f50a661b745a08b8500f64da477f8e8a968301440fa81eb0a66005c36e865f0cc200ec4118b410c3218c49b492b50eba1a9c0dc8aa12cee3d8a5a0c01703ea1b743ce800b0012167c2d280792b8e1d7427d86a70056158c9e181be8a67005c32f866103d600ec3ce865b03ea14cc5c2807b20e64da430485a300b23bfc1678e5519ce1b440f78b4116e514ce00b865f0cc207ac01d853326d20b3c004800b256a18643ce865b104607d40288b7f1a8a339c2048b3f0da24f3c0f78b732bb60dfc15d85a31bb658d2299c65f03d6198401d859f0a652cfe2048b3e968312cc3eb453380a207d40f585330cbe198401d8017104616940298c190d6e339a2cfc00b002e208c08591a7080a0e8470b84fa83d7198432f803b03ea2d0422f845908c6167c330865f0cb6005c41180510f3a003c8339685197618643189369059e091c77f81eb01121f5c8118e37098244ac6a24cbb8cbe19840fa845f08b2003c83396850cb60144a2197231c7639748928cbb29452d06330865f168200ea745c1bd0d4d2d068ad859f03ea41cc32d8e3b00a2005c4118b410c324ad46a28409066238ae19c96871c5535167458a4f15962a2451c89e91a8a358a721ce8b15412d062cf85a503ea41cc32d8e3b00a2005c41185ed1682571c60c8e5d2075306654c8aa1292a268c5db8a9d1546390c5224b41880a2d04198833706120abc1cf4b4195425d9ca4a459f8cc2197c01d81f50b3e11642318051002e208c32d879d001e2d0430c863126d218242cd82cf048e07ac64290231e8e0dec7d791ad11a6268ca4a8a4f1512306451c4faf859e1bac0ef81ab04613216202963a83d710240f582ba9683167ca2180ef03ea1164007801708c610fc02888230cb6321471d8faf1cba2d0425bca4f159642b425b4e5d881207ac19b4b41a56e2d04a4a89a3134225645db88df1606358c7bd90531c8a56b43fa8e5c9f5f510c7b580170f3a07d4330865f10462ad4081959d07be0b3c7bfc4bd0b4132162cf944303ea11640078ed50bba3214a3e4f478bba38dc728c0e7225600641bc4c8583ea177400b879d0cc2197c32d882300a2101455a810304a656741ef9023259e022416781eb03be1f5c1bc84c12321167e330865f0076456c2cf48e39bfe0ec4522459f83ea005c2cf8fdd00a2088c32d88230cbe32145508fdd0c3254144718e511c761a82471c61911c63a2eb4394949ca30da400c814a9c2b56fc1bc80e691c717742d1805b11c600648c484d2990b4ad42cf4c19996627a259fc6a1292d238e59f94fc90a353c47d7459f8cbe07d4896859f0b4a04b430a8417887a13ea065c2d11831005e0fa841708be005c7bf80cb190a3944004862f11c6214265dc30f035a0df2642c01703ea105c22f80cb00a219847bf8851106131d614582891a19214603d81f50c5e567c809937b02f24aac57d40179ca2005c7bf800903ea105c231843f01960144317861111c632ec9bd8c7500aa385433c83b30f46173c26297b12169005e02888310196197c7bf86610076421c32d8009082e07d4028862f26f619e400b8aa1256e118c317843f15a6525483789a30e32231c4048089075242d450b84c505fe016c1d9401780a22a847bf865f0cc200ec20480510cb6032c20b867903ea118c317937b210e0a3c0048459087e1bec24f87df134626a44ac88c712d2214473a837f28520cc40e3808d220a18543858809075256343578a4515321a3400b8a17034632144e740178fbe26ac43f8e751346237c4ac90530d1a285c0d182df139e005c502485183ea105c23180cb1efe197c330803b0f4619e432d862f26f6102418b9087051e00f422f843f0df6127c2c081f70d4257c458e81e5011a185419c97510e1600b4404811507522a6c5228a990fbe26a44b489ab10fe268c46f88c712b2414c3468273142e067442886af03b2227c41c88370e5e54c4543485184e60b7c17f8e8b153e005e139872f0ee6215442c88af10c221447df8017019a3d1c0a1838a9d17279c036872f1d1542d61bd8aa115a641bc38c880907524d7c67a91452d321f7c4d189a1118e2c0c6bd8f7b2286068c4f88cb3139d41be3ef89a31342256458186891ef73dec50c4f7f83ea032c20b84591c3d3c8ea368a509dff3c849ac4e2f832e2d0a5bfc5dd2e95105ea3f8416898700dc27a92a4882f130c06591d7082e2e1470f441783ea130c20b47d5a9764bea261c4c31ca11a8620494188997231c95b8ad3142e29148dc8aa28987032c028862f20962dfcae384ef049225ec57d959e8493) (q (ReplayFast.packedGroup 6 0x92c1468587832e14ce8e18a98896f4dec70f4417a33a0b3c340802d001e577c0bc824883d7005c05d81eb26d2181c2c99356849304047aa41eb8366014412441b38cc2197cbed80bb817607ac02881f5002e2cfc0d993690c5a105c23184590b3612dc2998eff2736161c3ca94670f361a0c4cc92f92f89161e00b81f52f62207c3eb95450ac200ea299c1eb017606cc9b4862d03ea105c22c859b096e014400b882308c6186429981eb017606cc9b4862d03ea105c22c859b096e014400b88230b2a161c3ca94670f3a1e6c30b89992f0226bc8959237067212c4acb932f1aea26e446a8be322861f842448a4e8b0f07ac05d81b326d218b40fa841708b2166c25b97b503d602ec0d993690c5a07d420b84590b3612dc0288017167e161caa2881e8b0f1164807859b26d218c40bb803b22563bfc16784c10fad12de5a18f3b0362537a20bc1b326d218c405d805103ea005c59f84170eba3a2a20bc41703ea02ec83981b326d207ac0288017167e161c25b87950f3a1e6c01d87c90d8e1ebc8c446c7899a13442cb801b036e556225bc01703ea5ec440f840b007612dc673807b26de1214193969e896f18c4bd9856120e64da4952810d001e34cc25b81b109a2165caac801a8b0f014400b8823082e07d405d9073036618640f585339976351220bc1f5017641cc0d9862d26d207ac0288017167e208c1e58c1f1b5e214c01d879b0796214c01d8561082e2d0c77f82810fad105e30c859709ae006c16987d70e325614a4a8aa0836702ec0f5805103ea005c59f860f0c2206cc2318d83006e105cb42853319ce53e4892818f062514ceb42861103ea5c8c3078d832602441401c84630b0e19f45fb936f2bd60c9c4c9441780a202ec0fa81eb0c1e06cc6c180170ac2208c231946708be13641788b3f0702548cb5a93c707964a140be81b104c20c349c6833903ee0b4c20b87d6836702ec0fa972303d618443078051002e208c5c28863220a06cc3ca879d0f365084bbe915b18320cdc21e81930d0506ce0f5911901762e148ad81eb01760e040fa897b170a5c8c30784d905e2014400b8b3f104606cc2b094fb09ce4a142a3800f09a200b41e5817d0362093400d82612bca0b4c14681f70672105e38c8aa10fc6268c4ac896f15462a7454c8a9b23a61c1c3be824323765ce445941b38c22042469f881e817707d405d845908c607ac00b882300a2105cb42853328ce1e743cd860f0c2e2664bc08619007654344349545001e1b1c0d981e1066d1b1e00c912a8a67105c0fa80bb08c6014400b882328c202ec20b9685002e208c0fa845908c610fc02881eb167e183c3088d8301de00dc01c8561260214cc88288432bd60f844288aa10fea1f7c4d189ad2d0e256442588d1004e406408087d7001e0af416a81e106660ce43638a1d1c8a2862468c4632a951fd623184850b4239d47b189a3135a5a1c5db884b28561c643fa90f1097921464d88aca908707ac05d860f1b06105ca7395ea8a6707d405d84172d0a490220bc0bb03d6005c20b94670f3a1e6ca57441783ea02ec22f8463087e014400b882303d62cfc9e384170c3218c49b4859b0b3e14cc63a8cbb103e0f8442888428a674f1c00b882303ea14cc202803b2602514c05f8cff195514ce9e396f51b7a02fa20bc1eb278e07d405d8463087e014400b8823167e183c3088b231b06151c86b8109020615849809453082e3dac29983e115422146a4a89a313422564581968d29ea5502299d6b52a46093400b81f5073e0a2c1418f7e882f177463a84d500b60064a408417144242b451c82dd1d21105e56987e113462564463948f10a102ee20b81eb00a207d400b8b3f0a6618c49b480bb0eba19dc35386750502003c434879b0ac21f5a434d16700751ebe2e79280817702ec299861900a2005c4118fac890b07a49b741b3802e208c0288e4281cf34cc30b40bb83d602ec028801703ea2cfcb7082990d4e4da431681b310d102ee20b81eb00a207d400b8b3f01ce14cc3189369183e32ec3d784850f3602ec01d448580a207d400b8b3f03d614cc9b48c1f0f5e039c20b88230b3e12123d7c017104607d453187ae890b0dec9b486310c322cfc01d8561090a2dfca0a4485803613442468485001e09344688e3114422ab456590ad2daa28e46c28a0691a352544d18bb711a20ea4996839f07c21b325bfc56105a63fec3eb84b92b3a09fc2a9860b07492d7e12d8fee81cf07ac02881f5002e2cfc2ee87af01ce04242cf86171a661f2426647af9a5a042c25b861681cf07ac00b81f500a22cfc20b85dd0f5e4da460f86310c32208c073459f880e207a073c5dd02ee00ec2b084d7099a0064238848d0b3e4c041bc805b017e039a2cfc59f15a61f8c4d18bb7118e21448fa8a231572564c5048b5f14751ebe3078611021200ec25bc56125ad105e0288017104607ac0fa8b3f007200d43ce85330c3218c49b487af2f62105c005979512fe03bca668c75197612dc3ae86710d4e065c0dc8e312b2e535cb3444b796fe12da65dc1f50b9e2c9263ac1770bba385220bc7af0a6618b401a803903d6105c9524b7fa92a268c4d08bb716065cac6b18f228f5f005c0f587ae91a352544d18bb72585167e5108acb215a28e4a5d88d08a6707ac14c81f483d701440fa8017167e07ac32f8661007614cc3ce8ed50b3e) (ReplayFast.packedGroup 6 0x382c53c40599532196c53f801700a210144118a6d154215b432287df134626845db89311dd602347ee810b00b20e8402d83a9187a11349eb412b80a2197c32d8645002e04ac59f867d26b6002c23781b306f207bc204942886f30de43ce92b7093a2a642f18a89142a097c4fc45e38ada1f6c47a94fd1471127695b8379149e290c73a9378836719f43ce82d103ce182c2f18b41046612741bd84b50812032c0d987d68bc71e746ed881d057511be00580170216208c23790fc8257005c32d80510cc2197c33e85b302560de441195a91ec629fc4d189a10ada2edc65f900086f329dc5208a6f142627dc12fc3ab1db504ae2028823025607bc33d942882570de409590d11a6e2a64391825e8257007c2f1919102ee04ac09a83a08b671b4c9ee459394ee29cc5378a1314f20d4c39190da80a301442d98593153d16ce00b934c8b272a740288017002a196c32f86610b861b1c2d985930c8a1bdca1297d114891bde2c98a4514fe2a6451782e50dee29622d9c7a70c8a1fd436a8a451086213c0f784090d8a208423893cf066e0ce404688bd10d216ca45eca15150227e44d38a8a8b6715b42d94869926621464ac82ce909f4adc42783e310a2285454089f907563bba428c56d0fb5213e5188a0d171a27c23edc3e3064a35fc3ed847111b630fc36248438c8a5c343d392b70c1611c49e08a7e8feb208457291da8def15b438d8fea8b270d9c9e740519542196c53f8a9d153e014432286c70b2615b43ef89a1126216d404689a912d210247f183368b2701443638645145e1f7c4d089311f0615b42da89a912d22a6c5b7978b161d0146550865b14fe01442c986c70c8a1bda3d7d29f14891bde3ef89a112623bac046856d13461bbe52288f505ca1adc5174593880a20c45e784cb82163f72028caa10cb6132c028849f002e19142f685930dde29d4a528a87143e312c4d189a1126242147758a4d011a1ebc20282dd0dee28da3d7c65b002e529447a46ef8cb629fc00b86ef0d2629b237bd15b2d6e0cda377c65b14fe132c32286c70fbe268449889a912d210147c18eeb011a2a6cb02847d08f6071c5998337145d1b1e00b8a6c8c1b0af489845938fbe26843068593142e2a743ef89a114da1b1c540957b148d1b1e3ef89a3118e25648e88c9f0d26290c34b82df06a63ab2349c56d2c2d18362028a9f153a1f7c4d08931135225a4536860d15022a9c7c18eeb161e11f423d808d1666071c19b8a308c1b29fc3ef89a312b2268449889a912d225bc304c56d193e111c6538a9b1c6a2dbcbe58de915fe15622c9d4a5143e421452644cb8ce22a8454f80170c8a196c3ef87a700a2132c30485928c171b648594609934224c44d1895914fe0b3c2b686d903ce16c423886c48b271f7c4d089311346256424f8a6914e6284c537835322a647ec8e8819d1f1611447ee92cb11ed132e00b865b0fbe268c5c98b9b14da2a7454c8a7f2056285a244c44722290b3e54e8a99109e285a028c0170cb6191402882cf2f06129a167c017059d06ce13f825c80a3206420280170cb6197c32288310b26014424484cb0016042c60891a709f6588c87e823b09b2146c1d48ce70d4e06cc49f459392da182459d44cb802e456c12544b7886e11aa244c051080a197c32d8fdd0016304424b82af0d89014641880510cfa19dc3774051880a394c00b865b0c8a014404493970a52496c26c860d001e0e9c11d90fd07520b3c37b81b395421f7c4d189a9134225bc4b4893129562b5c1a984890366023477595b30e1106ce02c86a100b606ccb08448994d229d452a8e2914e10b3e338824b954209263ef89a312b2476a0faca5718fa2a020d9c2dd16cd02ee84d8a6c80a31014402805102160e82028c0510d2636c2028cbbd1fba1bba00bc01701761e3c340867f03660144167800f2bae01ec02c81eb82ce207a028c249002e02ec3c786810cfe18640f581b300a207d4411824b059e003c550881f02ba102c9538489154659aca4a44898bba01d472842cf817601440fa8017167e07ac124878f26d218c46fc803b0ac213d4741424b9912005a124c0bb0366265c0f58af9007507ae0d9805103ea005c59f80bb0f1e208c01a90872f6219e40f586190c624da46fc81770cfe164c12582cf0d0219cc30587d7001e207c1f084b7049201ec02c80bd20e648dc9a1843f2b2e0ce42658a4f15125a3c24444cb8fc6268c4ac8bb72aa61a340cb8d231a1909261ec828d032e09240e144b78b9e17142e384ab2df1092612485dd00ea49dc704808d067212dc3f18a21149e3e4456544b7a56e268c4d08bb716060c7c51d8a0d1a4a289a124caa1017a525402c89a300b6132a0f5c1f503d6005c0d986110176475c3c79087006a53348ce85a1096e040470f41eb8176421c01a8cb10367198432f803b0176005c0f58661036607d4b91817900a2196c05d9087002e46743c788230b0217b440e8681082e10fc2318459001e01ec2d084b7022a092408083a900b2395445e833915421f8c4d18959176e29143638aa30ff62a648e1827321d51b1e3449055155d12de6fc802d059e12f220bc6812d8906ce05d801726ae06cc0f5d3690c0e164a0d9c051154219840fa8017017607ac22c84b702f2208c0d983d9082e1b1c1248e1e8d8f07d400b80bb03d6208c0d983d908c610fc8ce8df9005a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28bc54e8a990e4608a2304c831051f210c02880390bc6208c14787a32f621cf43048dbd07c20ad415594cf0e1654ac27780510fbe26845818a9b009e28bc23082e5068e0c7c0468b7b0b8e1f6c24c48438bc629123edc5d7097208dc119837b036e25b4acf43db87b64a5c32d92f109991c2e3858f7c8f4f00d48ab800e8e7b208c33c828f953e1f7c54e8039006a01442f186090fb61024bd8928326224a946c1929709b21d9c18b87a7009e0a3c00b89a31352231c4b7896910861abc356847116f6171405685eb09a2006c0fb93d9148a460472587090e4209040ec889f112a06a439e484392de46048ad8aa68fb72a7c54e87db15b64caa3edc5e30c121e9c4d4896900a200e43ed8a9b1a2611c4bd38b7a80b3002c02c47db93422c0c4d48969134625bc02880390fb6013c01a8843109e36f415a82ab15361da46898471189e2dec2e284d92f2a02dc8c080d901b608dc904484f80a200e43ed884313422c0c4d48969134625bc02780350ece2a6c6898471189e2dec2e284d92f2a02dc8c080d901b60ab49044843935225a44d18959006a00e4524865f1a2611c45bd9795266d1fd652283e3145d1f6e00b8a71148254ec51582e5068e1f9c4d489a112d22c0c689831f08e248f23d3c6090bc600e402880170cf6403c5bd848f0ce2092232fca3f18fa291a304c2a714fd178e02884050c1220c42028051210e00d401c88230cbe4f1c3b392830566178c9328c11100e0f441e78339266a003c54f8a9d0fc2183c33b89a309b25d1454c465f8f4e1b1c028865f10460a9c569805118aa421c01a803914fe2a7c5178e35142e1f8416e8d2d134626a44d088f5218a25a458185712c0a1ab42388b7b266e023452c831f08ee2c1a3d3c05118aa2a6a330c487266d0a9e550801700a2198453682a70f3a5ec4382ca45145e1ade172834726f1198602884050c120a9a16dc2db153d18263ce881e887329e45208a2b07620d1c33c81b285b71f7c4d08931135225a44d1896f12b22a6454e8c7d0c110a9e21c86c70ada0b6c33085a9002e129c02887df135226844b48b030ce62a6c2d48017094e2a7c52280350072585c54e96051a26071c15384090d6e5e5419b46618d8e10e42d4801705b6129c1478051101617b433087a32f621bbe2b687df134224c458189a912d22a6c52282a70b6233745b789528cc3005c2d4843905b6129c3ef89a1134600d401c80510cc22934ad586ef2ef119863308a9c8ddf5ec4673928308121ade197979f066d198600b85a908720b6c25387df135225a44d08a9b13462c0c4b78d13161e071c2d48017094e01445228a99054e1c6c7258409066e13644cc42db85b62a8232fc3cd0bc50b6e32f805105b60acc2028c1122b5197e3639087087217b43ef89a912d2197c3b38a9b18422a743ef89a1126226a44b489a312de256454f86091531197e2028051103d196e94b942e8bc71c14429896c87170eb420d8263071516ce1d6883888731b1c2b68051261a10241f08c55154228bc52282e5068e1f8c4d189a116060c7c04686ee825719e454e405988724a92028c65f0cc200ec0288059002e026633c801480b3196c53f80170cb601640289087094e1f7c00b86450cb601448438059094e026441885ed02561b1c54d8a450f6a26a44d086b712d224c423e847b1dd6023472e85b308121bec147880b06620cdc19c81c70d5e4de43c482eb10762602095c6fb0bc629fc5228a9b0f4e11f423d87df13422c0c09547a78d6e1f8c37bc347145d178e5348a79148228ac1d8953b068e2b6c17290e9134626844d68bb711be2c0c498884b1eb20e341c78e6f030a3cc445a412ba63e28ba04cc8230cb629fc02880170cb601643638673210e129c3ef89a11262026420485e30c8a197c8c48eeb011a1a8437887df134224c4775808d06624abc522812b06ca179c00d95288bc7196c32285e28b6700f4891412b8fbe26844988eeb011a0c5c4d6884b1346231c1478a9b142e5c7c23e83530756319c5b38fc328223cf48ea81451af90266095865b14fe005c322865b051e014484384a70fbe2684498809916060a9e54d8a2f08fa11ec98f412b802e191432d8051210e04ac2534099a94229245218a270b6216d41a3809901364054173937882571adc3ef40598cf2014602888250cb629fc02c865b002e0a9c2538645025629b43ef89a313421adc4988a9b1dd62a7423d8bb70ada23d402483c7948a2a8cbb7905505d647f431296e686f3268450b908514890a9e550865b14fe0144411837900b2088c2f683c7054e1f7c2029766854f0a9c8ad43c7878e3d8c3f18339163a2b4a1e3c0170c8a014402c882314da268c4d089311f062edc2b68a9b153a285c551847b15e223d41e3872b0e520b8c1708b0a86f32a8400b865b00b21914bc1412b9046014202cc671002e196c02886450256208c02c8b3f0cfa4d6c1538379154216cc0f793cf16e60ce423887e30d6f268449885e39f0629fa2d9c49d0fbe2cbc4d0437994ee290453c83b103660ce41a393cf14550a9e3ce8405021630441d082a70796158c3eb8f210a36469a02cc0511046005c32f865b0c8a16cc02c8378893b1f7c237cbb9197d0de61bc8aa10fbe268c4d08bb7126229fc65f8eeb011a1adc597437994ee29cc5208a6f13ee29e41ae83b11c1506ce53b8a7314de) (ReplayFast.packedGroup 6 0x178e2f18a2e8dfb1b1c3778a2f0bda202c12b85e38fbe268458185e315351bbe33c82248bc729143fa86ef05ca0d1c0eb831c84af0894028936504ae101c2f1425784ae0144112859fa162207a25cc7a10971095e112859f0f4201647ad805100b200ec12b8109120a003c86595072ea5167e028859f044a178c25cc4f50971178e02c803a89732bdc86588030863094438b43c78682178a112c22515410e2e7c0881e844b29fc11287de86f301cc6a9424b86a6285a112c6c70ada1c1425c805110a2013c125838b134626a44d08379176e25a44988a9b197e22541128619153a291447a905505da20c41e3886908f610fca9886fd086122565db856d00b2014454e8a4511ea00ec176840b078e207c23d876722021ad2434d15b0c22183c08084e70eba3a2c016485189721c14338849c8f4f19f44c9470584962a8a36cc81f08161b64a688af689730e2c125805900a24f1c20188310f3600ec70c8109032a0e9a1c5c017049617b425c8a7f0e0a0e2a3cec1bb0d4d0e2e520953b071512e653f8a2f04961b1c25c834715461f8c4d18bb7172601443ce88510c321e9a428c051002e02ec3fd805b07520c4c0da81bd2b22456a25cca2f0bda0d1c244c7e305b7268c16d8a9c870709ac3938ccc85b72edc4ac8aa3145e2a648fe87231aee32b48dd8ca70d122bc4b9e90c50911092e55086b714fe005c12584b905b62a6c2f6831700a20164428852b14da291454e8e350ada1f7c4d189a9135a23d44b7896910960bb41758b0f2a6220dc003889f122a322c11f8383070a3a9c0ec48518f6a1eb4427d417103d1f6e0dd8e012c4d0b6e53f824b0972005c3da805900a24f1c3d684030bda29b43ed82da908709ec12d44b9954212e435bc823153d12e654e80170d6e29b425c87de8d6f1adc53f473d858e1c843de46b78e7a092c35b83cd15b2005c3f389a3135225a44d08931135621fc536856d079a1ed454d8a2f1c6a543cb02953116de43140dd8aed21760c3402d836f222e277a39ec24b15a61f8c4d4896913422c0c35b879d0e791f6e98b881e8f4f2c8c8ad47a58f7a1eec82e913c8f3b28bc2f18a168e7b005c5388a2b14261da46899531161e426423e8aed007a456a35bc24b002e17b43da82db14d9092e4118a9f04962a82259c3ab05be0f9411f8f691d31092e33884b300b20144125835f06a60d7439e840b0d6e28743ce8a028d6f0ce400b88230d6e1e943ce803b13fe1f7c8e889a3032e25641868c9f18fa404c4038805087e27d4273855d0a511e763ce803a8f4b39d401d8a190db21f7c9ef8a108e7b0ce440f87a500761cf49f683310152273a39ece751086274235bca6f142627dc8e881970d6d092e00b84b30496014402c873d0076291453687db153a29fc3d38a988fb7102c3ed8a9c908707a4a0647db8fc6268440f8767134625bc53f8a990ada2d3c1c2888c8e7b005c259824b00a2208c3d2881f07c2291439e8a6c8f4f1f8c4d18b93135a212c82d8959134247448a98ca726f23264b79479d9046005c5fb97a50d6e53ec0d691cb001d1cf63f189ad1096268c5c9895914fe2a748ed8a9920b61b648e89153194e27f49bc844705da445236cc1e928151ade5fb81e92ab2589c1b191cf01a2449c11742c58e420b143de44b38ce2092c4118017096629d45438ac5149a1adc51b44b39542005c125882314da12cc54e465f85ca44ba259c4b300b2197c19c93a70fde0d1cb598a3123a21f7c0cb89a312b231c4514830d00321b648d1465f8fc612e64d18a7f148a439451744b3802e29b450b8ad30fc6268453f957b14890f6e32f8a4a8497014402c824b278e1e9401d81091b5e25b4308424b8ce2208c54f8aa1153212cc41184b9080e092c1ed8a9d079a47440cb90bb061a0df40398fdc8cc3090c38344b3904612e4203824b09660f6e02c8051002e1b6401d867b091a19f41ed8c1a8c13005c41182488bc70b749bc424b9046005c12544b980a2402440f44b38fbe21444d144398f4a00ea153cb0514d9016600b8059002a19e401c801700b20054028930d0b8619ec3388821081225fc077828f8e7a29120fdc00b0cc1016655080590ce61f7c4d18bb700a2178c14780590f4618241538a7f1b7a19e402782ab007229140fd90550e321a04a9587d70f4e3d4c58a80571ae218420fdc9a11606268c4ac87a31b7a19e402794cf05560ad41f097b1007228ec557959705ca0d1c18f808d16f6171c24c84b9096608cc9e28197235d01663ef80510c121e74bd88a2f0c12178c02881fb0f3a0a9c1478a7f1b7a0aacbd883e1148a268c5db82b508722684581805911be0b94296c3b127c501660278035007228ecacb82e5068e0c7c0468b7b0b8e016424c84b90bae08dc11981bb06f510e63ef801700a200e421c85ed07162a6c01a89a3135226845db8969160632fc5608a3b05ca0d1c47a8d91063e02345bd85c708e2016424c85d70d5a27ac3bd809326ed10e65288a27211632fa1c5ca79148229cc51583b115b60b941a389a3134243a46ff88df16061ca4395838f1e520c7a0fdc01700a20a9c2f1828f14fe18243ce8dbd07c25ec401c867b201e25fc5bd80ef08e2123c3388439148a1f7c4d189a9134226b45db88df12162c0c4258cbf14b228ec557852d089a0b941a3838b189223d42528d9102fe07ec821473d9546)) (q (ReplayFast.packedGroup 6 0x10e67208c332cd10f661df83ef18d23d844df88c911aa212c17e90a120910e2e46a8f6085b71e843cf849884af226c48e424994f64e745584225868a27a210ec7a32f61050e0a18117119907ee4c785551ae5063e394872b10b1014689e88610ede58e2027cff71ae5005e00b804f002a19e4028417da64a285a028c04f002e00543388050820335ac1674059aab659c2028c01700a2013c02c8037002a3edc0838fdc80b3005c02785c3002a016408085e7007504060c7817d009e005c2e1801500b20144412840d02021b5401d8485252a4a64aba4101802e013c2e18059031e103440d882502fa0054028867b03f6186433e810083f7005c536804f02fa209454f8a7f154615b45d38a9882031d6c00b85c30c22183ca66803b001e139c080802d043a5a2c1ec81fa843b005c2e180150dae1b620fdc2d918bd063e0278017002a01640288439103d05f6410804e821b29fc517977b13bd013e0278aa081b704244bf404f82fa014411281fb01b6063c418810d009e5b6a104c7510fad013e02893310bce013c01b8059002e122c2a384910a864a94307861713324a8c62d81010eba1f5c35382d504360824199410d81b601440be8225266236f40c781fb1062130c2f3804f07c2005c01b8059252a09245bd932f27fe02b4194854104ae134408686110c325a82086c01b01de5334892810d20321f5c10e83150fbe268c5db88df197e2f32124d3311b7a20c426185e7006e151cbb5418f80a205f411284b901b707ec112805101b6088c9e340db81b619cc06d81fb031e0892111c79b1061063e02892e50cee13c41c540db844a05f406d92a11785036e0be80510446167c1128037002e339c99b80db0f36092206dc17d00a2088c2e28b7b044a00dc2cf8ce7016e035406d81fb002e17b46de883105b6063c188859315a6122216dc017001e5c2427893850c2e157c31342238b3e005c0fd822502fa016402885ed0a9e151c24885431b7a20c4307861704464a8c081810b07320e2c32185270fae0b540c78ad528d61f8c16d85928b3f07ec33d867d071701640288017001e2c8c951825b2b222ce48de41fb80a205f4112838b03f6167c33b803700b2182462793ff2dad1826028817d044a0e2c0fd859f0bce013c33b94f7002e122c2a384910b82095c307951f1006316c8be86a706ca378c3ef45e7806e2d222cfd317278d07ee1c5822502fa014425c867303f512e699894e71b7907ee1c5822502fa0144411803700b219dc33884b916f61714046859f03f6175c99b95db1fbe2c8c30b961d12da18cc40384d907c23cec8de94950476268c4d0896f16062a74517972f1c05167e0be8051044a0e2c25c8b7b0ce2398c34344b98a8e4b921c5c22500a201642cf8af921c612e44b6880710060f842f3838b0fbd167e1128051104600dc2cf86092ed613643ef89a3153e25bc54e8a9b0ed23872304c0510c12167c112817d002e14ac2d485ed278e1d9c2a5854f0c1e2dec2e2896d100e02b42f58fef0fbe127c11d824d13461a0c4b78425153a2a6c2f1847f11fe244464546098b3e089401b817d00a21824b2c8687802e17acb0f4609844a05f430485d72f21167e112817d00b212542cf93ff1fb9167e0be8051044a12545bd808d1fc20f8441180371f1a167c05b8fdf1bfa52545918617134626844b68633100e13644b78b031e760e9454e823b145e5cbca6387068b3f12545bd8571814e3f7212bc0170bd63d22112c05100b200ec11282570b3e059c00b81630c22185c2778643027655f212bc17d00a2016401d86ef02ce089412b94cf0d0e2dec24c86fd081652544d4896908e215c435687048ae3014402c817d00761bbc2058687044a4c2434086c704ae533c0b38b7b09321bf49d3861902c6050441184712afa016c6358571001e00f4a4a89a912d21c143588a2f153e1dcc57647058d0e2a6a377c22500a205f46de805904ae00ec377932f09ee5e5a377c22500a205f46de805900761bbc24397968dfb02ac82c46ef8d0e4732230c46115351a1e33c82248717268c4d688c711be212cbd4422582fa014402c803b044a0e2c9978bab087a403a1c5c05102fa016401d86871b7a0e2c3b384711536178e5c087de871705f4028805900761a1c2f1838a8d0f059c0b180e716f5178e02c817d1b7a014441187ad044a178c80786bd16f5178e02c817d1b7a208c33d87ac863f28bc3fa831e84af432c12883cf237a19fc7ad8dc3001d089602c80510076042470c800d12fd05f65508257044a01440be85e321c6130c4184657a0aa2912261c4f50f42005c2618af90c2e4a8c0808df92635178e0288059044a178c0be94170b3d178e2f6880b002e095c37785e285f71dd417d45e394fe178c536417d844a19cc112825702fa005c5368a7f148a1f7c4d188c700a201642f388230fe617b454f8a991bb2285c0d283531dce5cc439786872e6640ba2f3c7a109ea00dc3858af90c2e1c5c40394cd22420c4a0beca7f044a19cc37e884f1036005c112805100b21bf438287df135225a412b884f0ece1b1c42895310ada26ac43f89a11262013c3f9880b0bda1adc54c803b26fe1abc0a086ad16de071c23894050cfe003c0be8337065e023405483391dd6179c4ef8657251225340088c8f106d214602880590e0a2a6a427c05100b2213a382d4172879) (ReplayFast.packedGroup 6 0x2f6c14e8142949728bcb2e8a44949319c436785e50d79290e78380170b3d287e8c28a3a92eb0e941cf8163214d10ae5158a6914f610ac53590ef16da20422cfc9750b3e29a24f8cf0524ce57824eace571475273e7268ace93632a4454b872315292666532844d155d260604185a092eb167c6dd47fda4ce39ba3e4c3b10ff91af633d88271546304c51787f106e6277c53f8825154a0fbc5c889fd06722a6435e87670f1a25d44088a9d138e271439188d5176e30d4abf81c9163e442465681270a1e10a41748b0a8d7b209c55187f1172227f46098a2f104a45bc1b98339130219f4007807b0b42168c29184690d7a1f224c0c9df14fe025c55283ef14da388c47589b9138e33f46158bdb1b5a39c42e18a452ede0ec431286428d7b12ac22f86790cfa1af400787190ec601ec9628d5a92eb1d9c3c6881129322a7235eca99154619e433e86bd153a003c3eb872300f64e6c6ad81c116851f2654c8aa30cf24a2426a84d3153a117c3e487230d8a356c33e81f1079635724a9c6e9172124761df899e90d7402c94683a0826b04d40ac8176816321ac3228b57011a2474b3486191b0e016cb7e8bb101612476baa89b890d71744435805b0b42186421c48b58ba222d42d085a30a4611a400584331cd602dc0b485c4916b174445a864527622d5c0299415010a10cc0148468916b22d44628b83119b3bc455248b5814e17443f8833900b6285c45a83bf154522d6a7782fe90d739044e388c9154602c695b9038814f17444138821014e1fc4aa78b9106720dac05888b510d6233431b862f100e19e433d867d2342168c02d95db2bba2d5c24a86450cda258495b8aa5238e271c464898113a23ab44ea48f991ce2e0c47588d51c823b049a348cd90d6029caa788210ba21fc41b580b1116a00745c8882722ca361c7ca891d11f22334219849508d200a40158085249a19b401a82d70d8208ca466c5c90b8a05a446648f9a34200a4015808500120712435c6710163174405387f106d62e44aa78821104e21ac47c846308ba23fc0588d8711a323446fe40b19fbe023440386770ce6003c05889f121fa299a47cc0a722ca368c4018bb490d7174405387f106d62e44aa78821104e21ac8b285a3282a368c02d8f6b0012002c02995dd16ae11c432286832e4a254a435c0a72a9e17445c887f106d621ac410882708be23e45b48b5708e2122c32289750cda10440b28999139e26c421f8ac915622aec5619525238926664358b69091620845ab847112ea19b40b2841108be55f402d8999139f4e541d0499996ae19144358b6908e2254a4bac64510d6117c41085d10766247432e805b1ed63b544ba8953954a57fc4e38cef1332499c54d89531a86287a4ccca4d17fe29224a9c9cf2bfe271c46492b712a525d69ca8975129b43f420a48f98ba2029c3f8836b1722553c47c83b30c5e3af40b48dfc91f3029caa785d117221fc41b5886b08b2209c47c894d0c72361c92691491332576a4f8caa5133a5db4b1e49998c7220243408db0929b21ac22f88f927624c4c23893011fbe1164410802d13324934058803b129a201c87e840e93333f7c04688210ba2003c04285a1100e1a049db8aa5133a27c24a6d3b108e24c04046882100124934058803b1006402c55286831cda1d9c4f848f9811a20842e8864502d237f405b866d0b4200e440384151a922a94bb695fe90d7174445e88f911fd029e41088270ba21b8c37687eb0dae2534a1b80a7015a3ad462688ff0a9a270c8b190230cda345420882190669029e41080a71b4645946c388ff00fe01d4046802d08b6003c3408aa52dfa267446b88d512d2271c67c8645276211c43569630814f20842e8886b0b92171404680a70c8a38b4bc68aa4932f18648b2486b80562084238886b113626644cb8aa493331a044cc4997933a265c40883ef145d27c6b1689c711aa33bc356950b1436323451949998876003a4a6c6d70fd61bb42e8894d22ca266445e49b1933a26c24e7c9ed13c6279c4ea92671a8526c67208997938e33bcbd0494d8dae1fac37686e311fe23e44a689971333368c40395e4932f174441086e30dda1fac36b88ff016602d44cb85c51b0e020c4cc9013135f579401649998a4a116c0449243001e19b491d80391b39265e4358433182e003c31b8525007248ec9218412929b174437186ed0dae23fc47c894d0b4218dc8d04981948a285c4a9c3511d59253605980850052468248ec3b30c5e3dd247fc5d11f9a2d5a47cc5d1119a234601b8169182e4ec2466cdfd016e1684005863708d122f62d1941500a6002c5ab96410b9122d68ac8b711abe014c05883b30cda39942a8821527a1226e2ef974a912b1cbc90b4869994628f2428c1970609213e0d1872d1fe91eb62c085df201a314223bc47508ee2baa0fcc68b0f7a261c13581f927dd1e7e54f8a9b1a062a92385d29b15451c1640e9412897712ec00f46ef918e23d4708830505c620cc1de88548db30efc7af46c7a03a0204403901308be169a343d09303d24ef436b80d927b519a65dd858e8c87106c20e82bf11f1189e0b486088b27158c2c987970a4a1f5a304c669002e19ba2f3c6630b89072e00b81ca8b3f15bc2b68a7c8b2712342ae84d089cf1cb479f8bd88987020c1b985df26ce03b225cc30f22f2020c98a449180f63f72244c7c51011))) (q (q (ReplayFast.packedGroup 6 0x123c36a8d5f16f73994b654a35946a31f45184b73a4d217640ae9263015a086425d85ca80a332b46bb81270e3633643b680509693189439487f69683004c23646b3982a1e0c29d86b2967f34f46984b3b924623d259cc19d1d7e23d259bc28505ad2cce30e8c7a965f204474d909c963b43bc3248e9c961715d43248d34960f0b7491846d987de0cec16e86d8960b0dc42544affa9aa1fc254bc5a30a46361a4ccc9991e4a2a5a57ec0650b192b5e73c880e894b12a41b384a495ab17441b984c3010241020aec3731a2a3a940ae8f18959f4fd45fb46b5938e235467783231a221ad253ec3cb16862b441d290fd0e1a502252bca3d151a27b46518a52943f0dac712490989ba1dec38041238fca2cdc8dd4043976e2e4c2b790b90fee162c13a81230a2220fc439804300d60bdc47a4043808623d2001c00300824eec7e385378a6e138a426cd870b46119432046bd8a46190206ac0d50a0f20945524143804e190206ac4a906e20d9c3f9880b0286141c2ed80d50ce21b3c54c8a2f0d7a295c6af89b30c8a2132283c4a906e20d9c3f9880b02860dcc19c80d50ce2141c4848a99145e27f44ef8a59151e0fbc52b8013137226cc4df8d6b115223545c1884b27e630ac5ed86451ce2193c5ab808d064607348ae8ae90c860f0c41c49098cf619f40078a7d00f6446cb6e450789520d9c1b980d50ce2141c2f68a992ede29144ef89b9159e1e3646a8ada8a0f202c25483670d9e27c43f983730672035433885070f1a5dbc5228a2f176e3d423c6c80b13e21fcc7388e41138e27145db87fb1ac65cac53f8a1f0f1a025c711450789520dc41b3880b02860dcc2e88afc895303543388f9f104a209c254850712122b522d9c3af0b652b565528aa314da5dbc52289b913660ec449488d51706237456a85ed15ae29fc05d8cd700b60a9ca128adb06225d5c1878287267e292c3d34ad792520fa453685d514c61f6469c8bdb071a0a74b2b4ad594da39c454785d50ade298a484c5070952209c4128f9f0b8639c42ea8aa3121229b2283c4a914da141c4138f9f104a03545518aa518ae5b0c484c671153212a406a85c30cf22a3c54e856f1aee30045314507904e2a8c33880d5104a12a448494250a0d2b4e93589328a0f16a454c8aa514da5f0c15392bf19ae291449289290b862e0c4788bd313722a3c40985fd0fee40842838834921316a433888270952209406a8909154628bc536867d15a626e4494893501763bac02d808d17ee264a569c6711532035452b49098b522a944ef97c31b9e30aa254c6cf1f3e209c41280d50ce2488c4c185d1003a12a472f8ad7145e2a6455289df154629fc1f78097068a24249288c2b0e46271c54e878d1c4524265518a7f13be2a9451786451ce24da44848ad315aa3e4cbb74ad78952488c4c1801d1f3e17443678827104a19c49f681e9277a052c7e983e10cf219ec11b808d220a059c84887cb08260e9436283a908e244a40738e7115ad2bf67388e41138e235457cca7f15b728bc4ef8cb3148912a63388ea281ab12a41b3867101aa2b6c7514af793fa277c1ad8da695b712a41b380d52446260c00e86cf1826174441388250c3219c49f681e9277a052c72f92d307c2059c33c8fdd011a015c209825b27e2549c1d286c51ce20ea42388ad795ae2a74ab289c5176e32b454c4ad795164db45b685b881ab12a41b38827104a1b3c60986190ce21c2c56b80d5277a292c02b8fdc81ab1c2c2e1836718265a2c06a8333178e2b6c0f7949a95b71c2c2e183670c320ccc5e381ef1b3a184256bc4a906ce209c38585c3104a1b3c60986190ce25d5c5258ad715b616fc32e8f0106652b5e30c84a906ce209c38585c315ad2b964c98053264d2b6e1b3866b1b3a3f945e381ed2796002c71d4a4ba77a184430a85bf0a92189a254c6710d9e12a41b888251722209c525954f0ba21c2c51785c3148a41c456d8ae50cf232fa572c9b3170638fc5524adb8e16170c30c864515af5d5c3084a4b904e2a8c36784a91722292c2ef8671104e1c2c2e18a45145e0b94be18679204e32fa525c4a9104a209c3388a4a94fb3f745c28f95234d292e30c8a2f154a277c53f8909149619146158cf314f9292e51789df14fe025c55290ef151e2a8c54c861915a6292c6ad4ad5812e2a948778a8f19662914569cb2312d65bdc7ed490987de24ec49a88db138e32cc8738c2b148a2a3c322949c8953186425489090d9e19c435e867b2d4e361a53ecddf1af1242625486710fda3a8a254c825094b209c0a1c6cf0ce2050c93485a90f6a2a944fe89df145e29b454c8aa3068a0fbc53e85ed0b86291417283b1159e189425288e111d6271c1c78cfd1c822f6c0a78642894b28bc52282e513be0d1446a89090f5e0c7c83c81cd011a2d8c52c82a70026129425490c30a5e2bf2567ca2f05ca0d1452b92bf25a226e429f88d520f237c432a4a7d8d9e2a8c3388a9914da1c2c547856f14ae26e449480d714c729b4153858a94af35dc0954a4b8e4604aa0a1c6710286170c73888270e16292c53f8aa513be28bc536942518560a9c97389c694ab30ac5164a4b8286170c2cf8e7114fe2a945178a8f07de292666d8935138e439a0a1d7c3028650940868a44828729240608827154a27c44fe8a2f154629141d8834305ca292c47088eb138e0e341c7841d2c5a) (ReplayFast.packedGroup 6 0xb8c1768a1700b22912179c18727de0b741798ef703b11a1e2e1863b00b2285c34385c30c762084413861914da2a3c2b7879f0c8a316c4ef80670f7e24aa497c8cf003924ae53686190b8618ec41388210d0e2a3c2b7879f0c8a316c4ef806718be24ac497858c98bf2a9454f85a914b23164b5e8a2f07de2044a4387711e5524ae53686190b8618ec41388210d0e2a3c2b7879f0c8a316c4ef806706a22a9454f849f003a1634492892b16ba30d45908a2f06d64b7462f82a70dc619c49ed81c70ce6581262fc36b153e3ecc62f8a990dc619c49ed8a9b18eb071c5fe4c5f85c20b8c24f8a9f0d0a2d6c8ed82f50cf22a6c3b88bff1dee204423a908c98b72a9454f8375250e176452c8e2521262a641538a9b0ee2317c4e3881107de3acc517479f94da170c547856f0c76208434388270c32316c1ba92870bb22964712909315320a9c3cf89c718bf35ac49488bb16b60be42c84c5b94da277c03385c3151e15bc31d8821154a201c30c858d124a2e0c47890768d0f170c31d8821104e016430c8687154a285c5368e71151e29fc4ef8c73124a2e0c3cf91330cf2521a343c5c30c7601643438a16987f0e941cf816308292db65b692008d0f170c2cf863b1042209c61f92dd2fae1a1c62d85c3233e18ea343c3750d0d316e7388a9b219a29fa627c771226530fe2e1863b10422a3c5178a7f154a0b741f79196986b0b744464c338c620052614cabb147a282c6ca8a52983f5c044d94c1b86ce45f401a816703e63f92029c677062219c48be805322b5062636481f70f6a0624517836717e506260fb8cef062e062260cc56f216e162c8fc806500be42fa608c459099930162e685c7091e17aa5cdc16b19c926d62ba8b9a8ffb26d43fe40fd81fa1852600cddb04652f466a58330979b1fc49d98e649787198c332848f0c1600ea5ddd31b103d2ee61b28ea4976b137c3024baba1ce2db48774b9b8c9230a48734a7d8a46298609e8640890b102420584850075260647889b28c7b006475980ad19da057c94744b9901e0a8c40944579f4227ea126d75f14e901ce5409629148d01661e68821104e0164004800b049a1aa422b84b900e601ec5d5830f223a0d9c8b787eb0fda00ac2d193d508d20414530820f80721052039c45709720f8412686a90e1e0164413882100e60f345da968100a643f431e820f082a00dc4b0943b0b8e17548e6420f879a01cc410882700b21c3c126845709720f845da805300125a045dc86a90c7a16a41b38b65168a0c341078b91151e2a645368c590ade301231ec6a914fe29f45b281c71735115e38780590012260422b86731771115e3878981177601cc410824d0d5239c41e684570036016441380ff00aa2ef4187924306ce1fac3f6863d0a3e148c26b867322be21e467c4bbb80e60f3422b801b13021c3c02c80090ce62ee407f805700aa2ef418790bb24861fac3f6869d0c7a147c26b944c97730f341d29573004e2ee2126c975049a0164387800900e60f345d58bb52d0201dc1d28bb91e5655ca5dcc02b04fe18f49214bb58e1e016400483cd223a00ac013863d20692eae25c80590e1e20841e6807b1a1a174405384112d163b6420a83a50072015c8d5424d849a29fa524c367061d260602c83cd00f6343418781bd0fda368c2d0424d849a25d63388a9a849b20843878059104e01cc1e684b907c20934552470f80b2002c004882108aa2eac59191a7170a1c3c76a44b980b200241e68bcf00aa372488e424d9ce212e44ba8367061e3fcc0e3824c92eb167c54789df149228ba25cc00b001201ec686830f223a0dc41b3802b051209ec79d8975020a105401c84f90e2e41ea126c59f151e277c54f8a9b21ce271c45489350b6a336c0468a2f06ce2fdc18689fd032e021e164835b040101664138073079a0164921824d0972260418780872d0236c438683a4973739c45529227153d29f6738859f13be28bc6e7879e930312e4126805924860f341b887472ce200a40138a7c90f3271c49a92ae8e8f0a24b8b44b98972016492187590e8e0f3412680732d021a6e33b957289730164921869b2175093602c9243079a09345de8757010612e485d87ed0d4a169a126c24d00b2490c43c8b9b2486209c4c0875f0a4b14942ce498193022bea5cdc82711ca01cc1e687ed0fd2176c18684b9003a063476c874904b60abc11b4879849a01649218827104201cc1e69183074a0f840b18b9b061e12e48a887490a36149430791650c8a19ac20a8e33001e3fcc33d81c7154a267443c89c719de2f425cdc3a50fda16742d0852515a1093602c92430e32209c4108073079a00ac013874b04fe1d644b584b923060e945c0801b06ce1fac3f681091fbe458c20a91a100723f7453096cb12422d5c23886452522355a02cc82100e60f345d5911f00b2368c4b5825104f60934186800f06ce19ec6e5405980b2063413d800f176a19d45cd4bb5801e021c33a911c975718bc22a4b9b804e04ec88e4073879a0dcc1878073061a406c2e1807d17020634007827b10422e6c5da803517552ed608790fd082a0e825c0c3cd17012e9e4108aa497370f341b9830f00fa0c3480d85c300e62e9c13d818d001e2e6c76c92dd175719fc12d4ba7879a460c1d28401021d2e6e1e68373061e01cc18681b526751efe3df89c697034e648c14b7f8ba2)) (q (ReplayFast.packedGroup 6 0x5094beb94b280af209c0398015002e115414483b3010a015c4f8851b06e208f455288cf06160434077805507ae0ea4691410d802e01cc22a8827002a0a241d9808500ae27c428d823d154a0dc4467830b07b6271c49a86110c8a38f4be1810c87af0f6c4e288df148a36d4517423d904e01cc00a80850a3645cc1b886d7002e115414483b300ae00742f2823d0c2203bc02a8d2307522a7c4f88aa514da0f5c1edd09715390f5e4e389c51ad6237c1ed8db507ad146e039801505120ecc0428057002e01cc22a88270a35154667f8aa48a372a7c55289f11dba2a621ebca351451015e004801708aa0d9c1eb8ae500ae1b5c5258b9087af005c5e38b6507474c24604408587660a244138073002a005c22a83d70c2a3aa430780570746021428d8f0119a25a4228dc5e52d22132e1b59092810b005c36a8b63010a18246ce922517990e8e322882700e6005400b845507462a945b18fff238d0e8e95b83a314fe471c77489c687af005c039845507660a240058827002a0f5c98c84fb0a8e5a4436b86c503d2209c0398015002e1154b4886d70d8a071c43643d78a3639221d9c07326990e8e5218a5686172b245268a8713ce28dca529770851301ccabb410b805236c4acf4085802e19ac3074079904e01cc00b84552d2101ce41380170c5e021403991632096177cae384d90216202438c8289177a1d640418079171219147ee8aa5133a2b3437c42898c5e0214039904b2b8e042c404851b22c6177c41382891ed60c2c4904289904e01cc8b180850c5e042c404904b2b8e146c3af82890fda45da085c07322c6177c2ed801d0c5e021482595c70fda1fa48b28827002e201408586a707462e14acf84eb001e064c33e82351a0633fca9943a38c5e571c7b589211b3e0c2e81296ea821704e4143830b07ad01ce042862f104e005cb4294430766361c07785df0fd21fb42ed9105003a01cc23286710746404c0978a1707ae0a1c1418677047245f408543a38c5e1a64404410baa6629144ce8ecc80e70214b4283b30bb618bca2188271f2a3aa43078e0d0c5e0214b4283b30bb63e543078d871d5218242a88017296e1914a2185df220a1fb43f480ef087e1604413869923420cc440483a91b3e0c440cb8a9d002e27c40398a5318a221a44f68a3d1cb60d1404b8e2311c101ce8e389c511be01cc0858a4d1b6a28da039c073148e396c518410b938e35ac38d868e810b2a748cf870f0c5e209c00b84cb0ba2177c3b5904b19023dac33590250cde4c2408580852292248401383a30cee096a085c62f0012042a490c08522925efa3b5c4cb0bb634fc317843f2886040c5918f950c1e19147d48a98899734fc317870f104e005c2ce83b3087e510c08181091ed605dc59184cb0ed6351449080a71ba63e5430786450df2271c6778fa929092486490871b2bee0fbc3448c0d2e2135161b687f101d6131ca9b476b8e1e34fc317859d2886040c5918a170ed63514a138a989a8b0ecc387862f0b3a510c7b580d30fe254dc37689fc899718bc2ce84cb288534fe00b8aa4964711945de93968217005c0858b23204a19ac33793092c3934f63b893e89a6f1aa44f78a251e3648521ecc2dd069e0f62427caf3109e26e2644d29b23c12fe65fc89ec96333c5c30f8b1910f527466448f7913a132261a8835b13dd2ec654d8a17131328bc4fe8a9d20c22a7a4afc7a12f5924be33a892e929f003400588cf0baa121c1b585c50b9205a44af492f9312071c4138671153e2a6c497836b03c220840078aa5136e1dc433983e112ce5812497c6e3014e19c44c481c72a9e24bc4a7886d945e285c16e886d18ce2ec43d74989814e19c400a86e32a9e262462f892f256e319c50b8a6d151e28bc462856f1869317eaa7882706d6233c00e823727b60aac7b69311001d24be371954f27a60dc449749898cee003c4c4894f814e20843388059002a285c5368a8f154a28bc4a7856f16a526260598cd0929f1b8c55286711536029c4138015151e285c33994872a9e277c54f8a9d0cee19144a78a5918be32244cd89c7011a5d524a7c64d0c9e19142b780670b5234dc49289890b1a163c38f873d0c3e44f44a787c107e2128445c4d3796ba30d46898d35aa8e28ba26ec4dd2721316e1f18c5a9a672a4c2b78a7093f727ec2b789f690d3294c43489ec9987439c50a49f5940627d466189f89a633ddc7ee4b59951e29645ac8a6c815f02bc0074d2386e20c3a688ca030e4627fa686c8f5030e1ac2681cfe522962d9267fca4507d241ea67cc097163901f603e8f4c99e72dec2e24ced8cee06fa673c2d50fad339603e8365061d01de03b800e99b715443044cbb8dae553a605c54d02d200ea067c69d0b490336aa187f0807f0334067803f00dd1bbe1a781a312b2231c683868d07760c0428884470fb21bba5b9c36d1d4a498c6058b7299573ed43fb4c8f8ee63c2c3dd420f806e083a644c5d50b8d31f641b84451071316e17290111cdd2d4e9168c2a92570efc8f447bf8a46168a2dec3ff21550bce03f813d0b410ab62ef8373010203a211ec6590cba16f415690b300750136223844f19de15bc5fe877117fe22ec4078187138a23cc4b78fc70bfa013429a883b1166244c271871b1baa2d3c11e8b5283f3061c30d861f03f2216481488a10d1a4fbc17a82f283f3407c39881f88f3f) (ReplayFast.packedGroup 6 0x2b5647f85a295a30dac57f40b18ba2209c2ad895302fa02c2566c5df0fe12b261a782dd07de48d2561c1e9066d295e29f829710c100c62ea8bdf00361b542478cf2800715bc2ff85fd000603e401884e29497016caab4a37a3fa2d2442a88352106204251ad07f2d3928961f98daa93db1ddc7ae40439726010c85b463d86d2175c31e41db9146076a4ebc67b0cfa576a4dbce4b0bde1fda321c35b0c8526767738ed691f30c5c47c42ad85120ab21c5c33b0715265637d8b4692db019458c492b90164d3a3cbc5a90f2d1e4e17894b489471e4c251492182ca324244dd71f18cd072e08681ca894b0d44495410f820a5ac207fcb050949003e07f800e820b041400740b38166003a038c071001d01d603a800e80ab0154007403d807a003a005c00b021d0026004810e816f002405b40b9801202e2118c2310cca198c4968920846308c444d8921936e456a44dc40b125908c6118848b2db508c611883798166456a118c231003a00e401b926f0b8e4f9c8be81bb061a17ac41287e9234508c65dc80ad24c6102c20494071cd24f9c33b81f306f2003a0d7c1af045e08c4372801c90db15bc30d84491a75087601c80350c12087204dc64b01363baa434c80f1c9e5452083c107141921462b78a6c8f63285c4ef806716111eb673485c48f3326e449496788f2f5864b0585b518da025c4eb476b948a28bc4ef8ca314fd1d66a278a708277202435383a910a101ee09d8da30c5e01ec13d8b808b071fdc2c186888e1f0c042c78f8b1e651a46199819322f919be9a589a0855b02b41b6801f273e0574a53415b8c925f1c87340bf81020dcc00f84c3017e2b5484a846520365b3c18840bf855a0dcc2ef8d1d02b6226ca1980be8cd70204a96455185ba0cf475c438b8716453a25dc34305ba1542075c0ad06da2b8c07584bb186103ae19880eb01d25e2403f81768aa3068c24b451b85ba068c78144979ec20efc70344558ce6015a144c36d051110e63f88057002e3d92209d3690b3a1684a21845f15a10f5e04090328767176c06643a395360c2e7878aa4851f01ccb2342158ba2254a03ccdc51982191423893b080e7015c00b807300f1071679f8690810b35647ee407980f207d404285db003a015c00b82150fda071211ed3f10d89071636b81c51059089e36b836b04790856042807903ea071c0f48a1700ae2a8c0be8a2f00ae005c11388d311aa2edc1df82150ff20fbcbf087b0844f0b7491990490f59071611b82350cfa0b4c0e2410787de2892042c07900ae005c083882d0f321e5c0424215944a273c578410780f2424c02b86d7002e089c0838085091a1b1410a84d50ac220b2042c0850075041e11380790dae424c1b5833922e607d402b80170072079c30593d11fba2a8c416866b05a234b42078107057612c460042278dae01e4147822700722652147d09306d645cc0fa86d7002e22d2113c07921260dac19c805722e607d400b8aa30cf63f740428415020e3e54234862d234e51f2083c59d0b46186402d8f6b10d659a495b89b911aa3dec54e8a170e462472042cfdd0cfa015c00b909306d62a8c8b98107010a19140b58d312c3a5a142ce861908722a920fac5df06ea424a03cc01500f20dd44bb807906ea005400b845506160a3c11381f5082636da147c6d70072079c362867b1976125a113c3a3002a005c22a80570076043458292b7044e191432c8aa51c82271c4e288bb176e32fcab34227802e115400a8079021a2c1402b8cbb051e03bc11386108747005c00a80790746115402b8aa50766191472089c5176e32fc5178a512ace3a02113c619256e2a8cbe18226876702147ee430b80f2005400b845500ae1d9c08693f103ea0c2a1d1c5d90156440a185caa5163658f20fac37501524ef203cc10d002a07d41d1807915de4f4432e93f080f3005c22a801500f207d412489f100ae00741d982bd06160ce45518cbf137e212cb8143b3803a0e8c03c801503ea092436b82370672005c22a89f1256e015c5528aa3197e28bc5db87ed17590e8e00b8455002a01e40fa824913e24adc02b83a28617005c22a801500f207d412489f1256e1b5c02b830b046a0e8e0e38aa3197e26e446a8a2f229a285a185c10d05a6005403c867d0389092636b836b119e19f400e823d9fa6317414081c483eb015c03c801708aa2a8c65f89b914da5e6c53f410d80ae029600b882c810b002c01b916680f3015c00b801500e72c14416405780ae25b41d9807907a601cc0db948280e70ecc0398827002e11542a8407980e6005400b845500f21b5c69f8085256e0dac0f4867b1fba36dc9de8c5f296e189cbca4085802e01cc22a8a45010a005c413807308aa2a7c1f4947507b50216052805712da01cc00a808507a65f047ee408580ae021430c8073002a005c22a810d061619c45368a9914b21134be1971f1f650436042882700e6005400b8455296632ec338810d002e2a7454f92b713e2425c4e38d6b14da07d411e40a5802e01cc22a837506e652ca02bc24900ae01cc00a801708aa0db400b8fdd014a0cc41d1833286170db400a82898bb22b8c35c8c30849301cc00a8671002e01cc22a8057104e021454e8a9f23b627c44ab8b83212e2a920fac56d03e908f64f88a9f1cfe0f6a086cac314a6290c51e82e515922ac41249450810b01cc00a801708aa)))) (q (q (q (ReplayFast.packedGroup 6 0xe4569929b15de3c3452186270a8a441454f806f1e2a302cb0e8a45267229b496683549adb0cdc19886c10fda2dea569cdaf154524ee5698f8280df2bbc53f948710422a8c54f8f15290e005c6dd803f1042374c0378a9d145e220450b8373159a1c2c6b648819b4e0b74813406f953e374ca4380171b761d9c01f8f1510422a8c0378dd90e165afa037c581290e005c5478dbb153e521c6e98767007e3c5452c8dd91b4e2a7451789df0ede1db41a280971bc624cc49b893b12b2263c485888111b637a46f88671153232b41e183c100dd37c69798cae80df025c1a2885910aa21c44308fd702e20ba4037910e9bd31c7423884730d8a19c433d81c703262a6401e8323195a35dc8dd91fb07da44241e1911520ad378e69f88610ce22a646568d7707860f046efc62110a937664dc8935145e277c1a280971bab16d482f8e229ba72bbca43801714fe15d45474d7994fe28bc5478a171af2277a6ddd48710423c545778dbb1e1a290ca438017153e1c2c5518a9d1adb29b46b68671054d372e26581e918ba179406c8cd09b7700fc78a9487104236dc00e8c5d153e2a8c33889fd1532213c6bacd75142d36de1b68acc98bb3f4c0f4836b18ba0cbc14090de9b5b57141874aef9e2a19c401f8aef1766521c00b88210e165324a9e803f15de2ecc3f885d523b52bbe78a86711b6e36bc00b8dbb1e2a1d9ca648dcb1b5a476c5e18aee9b5b36bc6db80171b7636b4a648dcb1b9f0b3c54f4dcb8e1654f26d6cdb71b5e005c6dd870b1e2a19c4a64953d1b7636b478a803123b536ee6d78db71b5a0ce478a803f0ece19ec338867d1b761b142478dbd00b60154aed95c516ae20744358a451546532492e8a169b7b17446c38d310b4536ee33e86710ba21b042e295dd1cd2361c2d181e70a46006c5bf84689b6f36bc4164dad9b5a36be41094869b5b2a8c1b983751e2a2a7c50b89fd1b57213c6574da7a9122a7226ec85b09ba222407c86029b332fbc6704d9188e237aa334c959172619a43464d85951e27f454e8a99145e285c2ba8fa69af315d419f82dd233100fea438821007d21f65538aa90ed22aaa01fc03f002e521a01fca9d1e2a1b2436b8a9f007e2a8c225c9fd1532213c50b403f9e2a1b246bc86d7003e1db43b78aa314b22a6401f89df02ba1c2c1538ae6807f1b5c4fe82c90d922a6454782f106b6004c225861d0c4618846c28cad078220fc41c887315d205c443e803f11d521f60b886d713fa0d6c0748421145e0f8435d8fe4807f21f401f4d8580260d6c4dc8d6b10fa36148dd444b80260d6c1648ae71aee112c22689b9137e35ac43e884b23763fe46c2c1a1107e20e44398ae902e200fa0aec37302b935fe45e91651386065c65e91370c8135e654f86d51c6935d6248968a9a0319fc340953529be16f430a902500764c246804d71945e2a94a438af49ac72d6c41642498ce209226aec8df176e0ec445585f507252c9e59390fd0c2218542a4803a964f04245934b01960231b2597c34f057e0fc43c08b2e9ab7302443090831f9135663f980a499e33dac4354bcb862206f45e5830e989f313c6788bfc9637118c37085db09ae134c2a18b1a8eaf368c1e98756819f033c3abcda3037a2b9418940cfa4862ef43ab8083019e2d0a6abc7310d15352e7a285c3148928364058a0c9a9319d40594d459bfa4bbc23485a29a6f04b46284a1b85ba0fbc7c48af0941b286c69b8a0c972b25bc2f98e4a952b1dd476f4a1d8e3a5a921aaca9514e6279450e8a0306aa2e5260cc61d1831316e0e88c5a961b33644e0c9c12265265e4ac8bb70d121fdc21f8996940328bc4fac5df06da488c3f89387104a1ba400f815d142e177c9828af1137233bc4fa8aa9154e2ac4a498b0d198127d657889b919de177c81b8a01141603ac4fa4d3f8aea192c04a85b48dfb39a498086fd00750f5e1b783d69823121c6084d318a464682696c6b105421ab245ac3652035156e2e8836d06ce22f210ac6e9042a156c45a4d1d8fb231b2688c56f2fa5340e3118df299ff15d47694ceda9be555a651c6d303d21b12648c0b50b9932060f493710da236dc9de816700764fc4155814b0c1612d43eb4c678ba24eac0584c5f904a3d125adc3670951275630e8042939f19f405949b185ce23d22b8c5710b91130e32991fe82b72a8c54c8d1118be0ce4a64872306ba0d0c1a790ad13aa32042549387003e297c5ad83e102b629cc0aec0810bbe130c819415b8e462acca648581002a26c441289cf02ba056c5424b5b95663f945dc81c7150a11e4358896512b22e4c633819724320a1c5ad901b14e5319e188866b00b60054539859f1df1317e6338d1106b6317a640cd991431319e504835b13d5317e4f2872313c10d2e172834b1da53146628816100113146b198161001530de2918468982b30543c190a89863060c0d34c0d86820b741fe4c098c9e487a17ac959176e23d45ec82f50ff130061df90b897d715643e1497786da25da567c067191109265678248970b509405f40e987da05c421040a986ce260c0fa85df0102007c07484c31a3a02a40bb4b8186ce0cbc5b28167261d07b61b381ed065e2d945a4c16701712d1e2ef9228855b17641564b23816623fa58dc4632ec6159c353802b19d92b263b88ac8963337144e3893519de16e461b8bea9613354c572c6772915) (ReplayFast.packedGroup 6 0x19cc55f4777808a16140928513107e21cc7e043f9918e0b7c1db8303176e1fec0928d7b1d0a16140228fc1176e0edc3fd924f0a26115c46f82df10de21cc441883f078a09a47ac8ab107260fe42fa80fa8b7329d43968a6e88af2edc1db87fb0b72493c28988c705be1d64311877716c209cc42c845722aa23d46ae881584823afa22bc3b7176e16e422b8a988eef02541a98aa08eb3005c54745b9802e2a3c04a8bb7076e493c3fd83c50a262a843118859118e0b7c59c8c7e812b02542dc8bb7249e2094b9640998eb22edc3f980988eb3005c04ac09515491cee7c28a7e8b7302545528bb7076e209454f84579bce5ef2152c19724d907fe23c8b1881331c2c692409591be2edc16f8af107d231a460e82a50d0a4c1404c8679012a005463e8a6a812b0b7c5db8c6915e2237c1f482a50d0a4c1404c8c1d0236144c7ac80950bda3d0a04acbb718d2237c1f482a5183a025434288c705be31f422b409583fe0e0404a86e918cd02560ff86e905be2edc6348af111be0fa41528685260a19e460e811b0a263d644058e7114fe393c4e3893519de1cec6db93ad1536296423c92011a5a16e46aa89dd012a215a39dcbb718d2237c1f48c1d02362bc428986cb05be3d64463873b06722d8442a818113211cee72789c711aa0e045668ada81332edc1db85812172026454742a583fe1ed45db8c6911be0fa460e811b15e2144c16f8f59118e0edc3f982a505fe21744bc873b0df64c1433887770b02161400a94ff0eb11dde5db8af105be237c1f48f5918d2144c60e811b004a252c314cbb718d2237c1f48c1d02362bc428982df11ea17d431442a583fe2edc63482f106720d3c152877713ee27444ff85df1ac11dde5db8c6915e207fc152835106760ce43da88df07d2307408d85130d960b7c7ac83b70fe61ba43bb8acd14de4d34385477793a621744ec89e1143e25e442a8f390e7609047dc8cb511750a963f985810e164d3454c41ff976e31a446f83e9183a046c57885130d960b7c7ac88c7076e0a94020885d10b2215444c88b710e2220c54f8af303fe35ec1a8806d0b0a23d20ffc181035231a408d83e905e20e040fb81ff29123a647df88e7005e1ddc5c180fb0be22052152c2ff06060d3c0c08a9f10ba2bcc1524c7d8bea23d2639c62318f5316693190d91d4931569b4964520163f7c5ab4c0b88b248a42d14bcd8dd25cfc00e8e5e979719c4584801497930ea463d40b79abe2dc40b480b6899f173ca1988630b46270c00d95c5005a121c2674b7d8fbe2df43e1447f88fe14d429d85fc87cb0bac44642a5913206a211fc9ad10962f8c16090c707ca1dbc11f82a496f7217442c88b7107610a48c087070ede090a59ec83f10b2222441d842920f903f609e813901fa13dcaab4b179a722cf4612496780ea168a4adc2871fd121a6a6f86152e922c9a387d2450f0a0fc44b345af8e6e256c2d742c59c0a29a20fdc4b101c902464168aa510d22f2c5e6867301220b1493a8671141a27f454f9275093e07ec5098a2b159219c453842c59c4e175437086731e1a19c41bb801b093e2a7c54e8a8f13fa29b45988a9b0ade0b24162898d138e5a943e08fcf13da356c2868faa858b24a467786ad08e22dec2e584d509a65b2c19485550aba10fc3e093950b22262c30c896f25b220220cfc9c7139233bc4c79449058a215a048caa510d22f2c3398f0d0d0a127c2cf8e711816274458b8a8f13fa29b44ef8a7f142e2cc48998b1d0c36187c4e380911252232449a870f033e2f22605c8690ce6127c4fe8a6d03f6285a58bca8f14da277c53f8a1722662c5c6394bcd90d252ca5e5cd4b10d3115455280590dc2127c33986710cee570c609836722fa1754046859f1ce221a44e389350b6a316258fc5a309ae3dac2b0886b0b7a4fda577cda3079e094433f83a50d0201542d144cf8a3e133a575c5a10b3a01fc57d939295a702045e549c180b629224c4c5d1276217240b48d4492ef01d42d0488184fa1c5a3c6c163001113764e087c0890b4fe41cf41fb80ae07dc5478a590ade49d44c4897481bb1b842318bb301ba42ba0f8c09501222baa037c9b9032e530a01fc03f15de29fa01fc1f115a601bc78a8a9f007e521c0fd8355890a4ea20fdc0170ece5f5c4ef8a8f0aea2a745178345012e07ec50b8be7253634bc3c689b883f72a3c2ba888083e327f45698a9f00de3c540f894251b56285a0f8cad30fe63c5403781f10ce253242ed801b03f638c4a438017153e0b2454e8a2f151e277c54c876f0eda15d41aa86210c4613746b588bb12ee1a2434582e905ce2ba40d08c7c92ef1c74074867111d23f2c54c44dd91d626e407491930ff10d5654f82c915a601bc01f83550702005c3b38a9d145e2a3c4ef876f0eda34bc2ba8097137226cc4df88d5126a23c442580e91ff213741f0881f0c8a2dec23885ba89bb15d497a8b1f05d213723c6c9351ba907c60fd9487002e2b4c54f8aef1e2a3c3401f876714864a6c1aa865b153a28bc4ef8d2f012e26e433e893503e2325232dc039006a182462a4355acc61e344dc41fb95a61fcc0528ad30fe620b45698a9f0fe601bc78a803f0ece25dc00d835508061024205803b0ce212349b794c9064e260c65f865b103a26ec0fd855286ab3c540378767007e25dc00d8aef103e19c433e8d6d13ae189cb458bcd0bb6)) (q (ReplayFast.packedGroup 6 0x1fa43f587cd01121b3c36d85a30d2227d48ba40e78fe6005c41685c30eca12ec17789fd0c8a36dc00d80e70fda0d9c50b8c1f0826009c6058c8d0cfa12343884c8d89a6385260fca1713fa2a7470c8e1481cf170c25d8db70fe6005c4168aa50eca0bbc3f880e703262bd2073c645191a039c30886171bca186428c8597087a402caab8f3b07c20cb450b86c5183e31a2646d10529be19ec8be42ef8b862a7406d8017154a1914374836b24964eb48ca801d191a441466893bd0662064c1f08399073a537cb808cdf29f626cc1778a98991b185c6f285411ff512ee3f98017105a170c3b28a2f191a2a6c06a84bb195719c403944bb942e2a944fe867107de12ec54c4c8d802e2a9451783ef0fe620b42e18765153a036c322877921ea27148e98a990db619dc6468881017a19d45728cec991b28bc50b8e0d21462b341ba89fc8ecb036c32285ab26fa1a04015874504a219fca9a87171956537c30c84f5142e402c634803b07c226e42de88d5145e32343b2808d1495387633a94df2bb1386600b8aa514b2191453f8f45148a19dc33886751536537c23c8de52db222e270aca99260a40da706c9c71c1723542e041db907a076a2fdc3b1045217ec4ca4c0f981e1f224b1ca9f13fa258ca874e0988c20dd456d47b7a60e1edc6384e078c721d52702c63912ce044e31b8da30c5e4e5408993b686af118c684428186ae0a021ebc36925fe0cca03ec01906de01f41eb4e0390ba22fa246c48d0ac21352140c1a3173d08de0058054846b08d414082369c031cb48674daf8bb619fc33c95cf0d02122c4cd80b30cda00d42008dae91ff45946c388ff086e5172468d16511a2361a113c67d044d37ce2e89165138619026f8c8211ce1374e33b81bb231e374c00e80df24a537a63398da69bcf49d42ec8a1f003e057c1564de3a766134a6ecc80b1d91375649f92c89ba706ec3718371046a08e41548671224e32f467a4dc38cea306c05987ed289936ee497882701ba02426d7c165251536ae01c80350c11184e32286131ce1234646888fe9b3317442ad8a1f1af719d460dc0b322f92b4eae28c1b261d134e23184d309ae150c8c44979a5f2206c40e85529103177c1b98ad28e7f220498d46c790ba25e439f45858b0a176c36349438e36250a6b6d0450cd9037605388271636037400d455b9ada11742ad4d6d8ab619dc5914bd58dca2f525b0c6e516ea1b2c5de8b60961b1dc45864d618cc64c026aec0390f36339a0a1c02b0285352e1b794349993100c72c8bfa996732cc46b898f199135163f685a29a4b1fb42d04227844e4eb400e4d159c622a7c52c929f13be27f40098d9899a70ddc5d94c7d9d1a0e3a5eac80316c12286ac48ec68b83277c53f8a2f012e5bf206ec0dd163514d62e0955682d711940b5422188c6149c28f82211e6d141658493d286570cacaab431983761b9479b42938dba3cda133c331103e0cdc1b186bf03e507f60fe87711faa203c4e389c519de25bc35685351c9507f66218cd32a220a4c5ea815510ca228457487711c961c0c13389b9137633bc5f1898f19721f843de8319030a07f40ec42678ff21fdc09382670a0a20e2149c7710526272484b8fa5053631f4b1c42938ee2263c4b487bd052632e267cc6750cee5da23a7ccf9007505ae3a786a681b7345406d800d021200d4692816b2c39349608480db087a185a68fd5e901ce4ec268ac67f01b533e6200961c920b31e407ed3050fed036e08480fd0c2218bc6f280172016036c1288991079210040b386190d02555c02d8aa3145e1d9450b40fd81b605ac0b4964501fa3aa206dc03701b605ac08483a7032a043a07ec1090742402c277890501fa00b2674c6770ce6043a66fc6751a3d32fe1998331038e3fc2655c681079643da64ac72b0e52215263ed4ed1315319e88491fd10a930fe6e390150d59309e4d08931135225a418d85b6983b239c5474bf7926a42f25a4c1f7169233a21a4c1d100260d2449488a919de080c1028dc704d630625a4c77116912a4e4b28969176e27248fe8c0910ad278e5418a9319f2278a5a4c1d12646203a56bc09706920c8a49dcf1d0c9218744098dc50972302442089151692309c7c1893b1266111c56b4b498c92187423d85af09c632ac2fe8739118626f441a4af586662d24197466f88f20d1c33787e48a7f2d947f2840b0171133637584cc813f19ec33e92e880970b9457a8e3f07ea3a5c1fe853f013e012c47a4571891e175c2b84b778b9e30e25b0cf370372368a59cc2e722d92c661b18bf713ae0c3a4eec4070742370c33f810493a72a7c4fe934919c1264601a8037090a30fa4a5c6251cf5239e04b887387de2eaa3bbc76920091b2e2e7846313851af63ab85a508ca404c189462986ba1f822c2c01f02b9057e2ef8eb51a2a057c89f405386ce014a1fcc4590b390ede4108090872701141ab8ba286070c0c311862110b90c0e3fd87f707861cdc42e42f392ae26cc34587f9032e0ea4a41414d86ea020480d918d2e7e168c17986bc824b03fc41640fb96ee337a022c457154a2edc92783b70ff6144c022827311be0b7c1f486cb183a060408d883f10aa252447a8ec30c5101b6b1985cc808b0b7c47a83f9118e0b7c1db8303176e1fec092924f1af6025446f8585008a1ddc39582691eb20e4c0a685f501f6221c438806d06b2) (ReplayFast.packedGroup 6 0x182c00d41a1a992005c47f81a10ba2148c45e85a3039b1a0466a41a1a34237ca08bc017080a095489c87170a321902054cdbd0cfe33da037d0d31781013e6d5881e804319140448e71151e209403789fd153e0b24010898d1372045c94d8a7f0c42188c325864703422a64427872d19b2013c50b87f90ece127c1e0814b10aa28bc05f8e31103e21840e689df07c22b5c5f780a8834306840448021137239c44128a9f1bd2285a0d0c089151e045c53f86470c964a6c31186210c3200844dc806f13fa39c44128a9f059222044ef835b03421fe41e0814b10aa28bc43081cd07d62b5c46b88471e5e02a20d0c089123e39c208bc0891ce2209454f80211372045c61d8a98822f00844dc80891ce2209454f80e79a5e5ef2054cee314b10086073867314fe022473880e70c8a01bc4fe8825153e2a643968a8f01521fdc4dd898f19b21d9c40f83e1059214c44df884b1366237437d864b04d6068401083c3023e107c1a18117145e4f1c5228391071e0a7496382ef91622ba2135c06f13fa02247388825153e2a6439680a90fee26ec4c78d730a122b9a0d0c089151e192c7388825153e2a64396806f13fa02a43fb89bb131e35cc164853119b209ac53692470ab2245c48c886110720a741e081a104ed09ae0448e710c8a01bc4fe8825153e2a6439680a90fee26ec4c78cd90ece207c1f08d73059214c44278a171ad623541358f8f1c02127c1ad801f02ba277a054c06f13fa02245478e71104a2a7c54c884f142e23543228619253629fc310862305de1d9c40f83e104d6380419c834306b628bc4ef80a901022b340ae85df0de60a8626385a684d7022454786470c9601bc4fe8e7107520f040a58855145e218480e82a104d50bbe0448a8f14fe191c32586230c424a6c03789fd1ce2209454f884f142e0b2493e83a90782052c42a8a2f10c240740e683eb04d72b5c4ef40e7811239c44128a9f00de27f4547803f153a1c7466c898b176e25bc90287f680df02245478e71104a01bc54d80e7153229fc54f826b142e0dc40dd8673153a0a3c4948cef1c522964188894700b64a6c05d428f8e3a25c44dc89b684d702247388825153e039c54c826b137237a2135ca7f01122a3c2ba826b145e0b7445d426b877e0bc40448e71104a2a3c53f8a9f0aea039c54c836b0ce600fc54e8da71a5226cc446823b2e3e100c7f783a7066204b60978c5081cf01bc54d81f701122a3c738882501ce2a7c50b872d15e60efc4dc89bb042635ac4c78bd923ba067453f8cef0aea192c2bb88bb230e0b8c80a86b081cf0224738882501ce065c0968a2f0296139c54f414b87520ec45248a4508062fec69b8bc6825b039c0cb806f153607dc0448a8f1ce2209453f85750c96191c54f872d17b204b44ab8b2107820f0c5ae89bb05f61fdc4308dde81cf0dc40378a9b03ee02245478e71104a191453f85750c96191c54f80e7145e3284096c72d0ff2084c4dc89bb10ca21846b588bb131e225c59c89170d122f644918443088a09ac5f540e78e5a0bc40fb8cbd2ab20bcc1d48139111a1fe410989b9137621946b5898f112e2f6461887f304c247bc6b383dc81bf1abc8f792f680df19c454c8089151e04b42fb85ef0dae052c5c883710c8a39c40738a2f0cf22a74412803f0d0a1c8c6bb85fb13722914494865b00de0c341889127165a08e406f801d17ce29b2037c0890cf22a74547812d0bde01bc6bb412d829619140448e7101ce28bc33c8a9d104a00fc54787f3051e06b40db81bb299217ec52289950cb60ea4710911d2ae60e7c0968055080e002a147c14b06e202247388679153a209401f87f30ce253246508994829719140448e7101ce28bc33c8a9d104a00fc54f8a170e3a0efc6d389bb12e60b743808a9d011239c4412803f151e17bc3ff40e78dae20941b593a309960d54400801d0bbe372a044c7f3002e20b45528089148a039c0a582ef01aa285c04a89c5200e19e4338828f15390bbe3f98017105a052c37480e701122914552801524960bbc50b809511a61702177c14b0fe6005c41686e9002a492c0738089148a19141b88be7179a00749b493d305de1a048eb8de52b4657d465842ef802e2a9454e9305051e4b520a5c089148a039c51782e5002e2a943f9882d13fa3d1406a8a9b1b2a234c5db88df07d2191429640e7802e2a940448a450fe620b407382ef153a052c00b85011e890bbe00b8aa5011229141f483b105de005454d877921ea271c4e28cef176e01146568a1715320d9c4a3971c85df039c00b8aa5011229143f9882d02972d6c93f40e7802e2a940448a4507d2052c00a867901cd052e1b587f3002e20b43748aa5011229141f4864524964eb400e814b01ce1a04339867f2b460bbc50b8e5f12f657141ee911c85df1ba4925801d148a005c55282f1012a2e244e2874505a6204411c876722423fec971871681cf2a740738cab1535039e00b8aa50c8a1de487a89c5008a474c50b8bcb1531022600b8aa50fe620b432285c301b61d9454e84bb01121f1c9f88db701ce0bbc668836b232a064c198854b07c2185c307970129be18644d986752b6d0bbe32287f3002e20b42e18765011212ec3e38db701ce036c9f889fd00361a443f68367142e323460f40e78b86036c882930f0c2e152c4bf40898b8612ec3f98017105a1d9406d82ef01ce))) (q (q (ReplayFast.packedGroup 6 0x2a7c24f8017151e4a6c0a590b9137226ec4d989bf125223c44258cd7017617f42ff84290a06016c020811908a60c446a988f711fa065c4fe8883004a0b241ad873519fa09dc2118147071203e204cc061153e010c2c087f31532026437686d513fa0054a3780a501e228bc0a582c924fa2d1471a40f18b02010c04c86d5002a2a3c2b78a9915364a6c07f40a58b02010c04c86d5002a2a3c2b78a9915364a6c03086ed13fa2a7c3968a17014a146c517409980c22a642c087f30132005454d946f151e4a6c2b780f1145e03fe0308a9f0e5a010c24f87f715ce4ac44dc89bb088e113c17382e9167235ac677898f1066246c64788930ab235cc3e182c7124503c6547856f00c22a7c2c0929b0e5a010c052836718260a7467d8c5713be1fdc5738021029626e422388bb042635ac49a8bd916d63bac0c181f0814b018454f872d0086285c052959b0baa285c6b58d072d7a27f2052c56f00c22a7c396802115e60efc9588ae705ea26e44d9821305c20b8c2238965131635ac478883b2eb6323c2ff80f110c902660308a9f15321cb4021858101324a6c0528c570bc2277c07f92bd142d03fe0308a9f15321cb42c080992536010c05285d518ae17840738a2f0fe60d9c0f687f7137224a405d805b13260d5409240e793be008491090bc814b01843f9882d1532018454f8043014a304c1aa8a17109e27f2052ca990b02026494d80a5004229fc547856f00c22a7c3968043145e19e401f80e71b0a50944ef8bf72689039e8b9920f142d02960308a9f0e5a010c3f9882d0cf233ec3fb803f067226ec4c78cd913fa0d542b883710f6102666ac80618086160437380610baa33ec04c93b3014a4d3400a848f2a51029602180610baa1b9c41287f301322b444fe8cfb06ce285c1b68b3113be4ecc2c08a8f253615bc60089b9125223242c884a5087e065c0d1901715321f3c353409980861b9c0308cfb067217544128aa50b0228bc1f78099142e03fc8b78371002a2a6c4fe9349151e4a6c0528a991e261ad440840a58b021a1438792152b4a54a42d7878308e22a4c358409980861b9c0308825154a28bc1f7858105e21b641c58b312fae035c9a440618a0e160403080152536010c3738099053a4e1cbeb8a2f06e627f41ec8a168133202c0308a9b01320c2c53f8581002a4a6c54797c313be2b3c50b80a506ce039c49d97d481cf5f4c4e240a5983a28ba04cc0610b020054021809913be160494d8a8f004229fc5678d1b22662c7450b83a9138e025c4948a2f138202ea04cc0210dce0a749c397d7145e203c1b989fd2146285a030c50701322a3c2c097c3004229fc40580ff142e2b3c03040998b02008400b85c3154a03fc5228099142d027619f965b07ea41e41fb908e808716040218a17013a2a7c07389df1662209455281c90b8602920e4c58119122a3a073c043013a2a7c41280c10b021fcc55280e70bb207245178ad1055907260218dc081cf010c50b858114fe0084be180610b86291404cc0992e2501861df8581151e4a6c644909f13aa346c03083f307de0fc44998f1f1afa43ba052c8771489010e05286710b0200545478349153e20940528581002a2a3c1a48a9f0db615bc94d8aa5008607241b397d306ce160400a8a8f01ce277c54d867714b221ec45389c51f9e302410289fd22fa023457b801300be0d6c101420586ce06ec78991cf17a1080e1b38a9b03ee014c60d8197084a3abc10141c9953e1b6c54d8043003a16044ef8015151e15bc94d868514b228bc9e99349068a27f4009896d0ad2229c469890712ca2714102904903921acc60482bf05d211dc5a0456987de15bc5c98bb711e647e485b858b0fee1fec455805f04ea2cf48aa82e729fd039e4ef8a7f0bca239c6098a2e8087160400a929b151e030493485fb008624ca052c2f10b02029400a8a9b151e4a6c1a48fe7154a2a6452c85af0ade16041538a6318c625742b4892512521ce40c18b8313723f3c60491fd18ce4fbc3878860814b029400b8a8f06923f9a052c5810fe6049204eca17013a2a6457989b91ad615da04ec7b50fe602742fb80a5151d027650b87b50b020054547856f01ce30044dc89350bf617646f3809d0ce62ec22fdc021255d17de1a48a17180226e46b586710aef29646a68a98869318742b78a590aee039c1b987b50c3a29646e989fd069229fc01089750c3a15bc63697d312650d261b99269031226e43fd83a92f1d039e2fb8aa50c3a15bc52c89df069235bc4fe8a990ce22a6c48680e68bef1fcc6ec45779ade2a622a5ca9b06c329645858a7e8693005c547856f0b024a6c52c8d6f15321ed41a48aa11ba615da1a4ca8f0ade160494d8d6f15323194bde40e794b216044ef8017151e4a6c0738aa10fbe0d844d189a91a322e4c4b487351f323062073ca5901ce29fc0108d4681cf005c547856f0b024a6c52c8d6f1532277c35485f70a9628bc1a489b901cd17de4ef8017151e16042bbcacf142d152e0fb89df002e4a6c1b3823124be49940cb976f185e3092099c13302f514c689e841a8a5b25944c589c5182a4914407864f10c2336416489172061139e33c803e8997302425c8ae8898f29e43858d8e897737e412894df0e2e16f4ab8448d97024f2a222c5db2059107e6a9917c868713e438b429d8bc247ca135c48f104a4ec4a168b7f1032) (ReplayFast.packedGroup 6 0x29fa31fc0431546169e413856b807e155654f8a990ad6285a06bc6d50132035a144c043154619c402c855501320a2450b80431546209c547856f172e00fc54c856b953a509c4fe455580862a8c413803f0b022a3c53f8fff226510f621b859d168e169211bc057104239c44138aa50df227144b788f3138e35ac333863f007e016430c88070c7218dc0898683087610f411b90fd0e9e154c2b585db2d7a373a11bca8f01de002c2ff89910aea08ec5438a85169e2a02102ccef2b0104064138a9f0bda209c02c823710120f44080820512fd040640483d1272a0f3c413803f154a01644e389c513920404677896f131e029c96e8a9d0f7639c489385550b4e07d4a4987011f52136421f85288b4f0dac552801d044e48444ae94930fd24e3c7d44237904e2a942f680591b62261c738897f138e27140808cef12de2a7411b822729263ea421f897a846f261c7388805104e36c401f8aa503ea177ca49870325b23ea411d8401087e0e942d3878d046d25fe2f68e71007e2a9489986f929a607d44bf4987a2ca468422d913492ff00fc5528e710df2089ca69497b8202089c4ae85a4820304044e3495da4c248a4341495b95ca1a9249dcda307f11bb637685a0924b0d4c827476f8ede5f7235eced91fdd1a962d286bd08ca1a94acf4579a02a0b8c2bc491f8a223aea48dc35326e60f640d282e3101a470c2138836923307dc1bf95af19712436b198ac281430ef464e935d01410cae33c867d0cf6043c05993e7066d03860568eb30b9a124c9fd8ea5066e36cc070832b020a4e02483d01319ca26ba47bcae50d3a5aa2477c75708ca31ba20fc6770ce233e497f8365083d239e33a963291af0d942018ce517f6314419848cd90b240a4438806a914719a41f28447287d227604094e8907b20241d4944085fb0d4c419883d1126215445181a9077a0bf2448cdab2f612216404887b873e09446d1487785c620ea434c5dd07f101b6340867f0e2a15242a3806d0749200665a88928fff18642ce870a892b125411e47cf903a39a412a811722722e2a3e3cfef278e095473441138c72044a3dcc12f00111ec623b86ac8f4f05c404980c88ef31a2c6388c991f451d9643282ed1075182e305975c82a305440aa8eea8e8b5ba451b458fae6e30f229ccccf0776163c287844710aa20ec1718ee487f30fe429c42f58dca0bd239ac0752b8a0dfa391c3f92ba118364d6884b13422c0c4d188df07c61832388c365179e5a0485d46ed95d601d2306c2e50762364c730838d038e183236cc485025b04b41d346b582ea2f821c5c3bf07160b7444e45798af223d2359c2dd2099182e41f88908bf72efcae845f7982a28d203ec5dd00fa5c8a284c09310c10c761f68ae884af261c173831c81bf3eec06f850904ae15622f0c39f074e0f4462845af825a0e7a2c8c7c10f7a09cc28688388983100c3cd8cdb0c4e05942604577934224c44d4898f1e3e47746d090048ae32a4400b8ab080d7163ca80806a8ad33dac4ad83a4853319147389369053114e62ce85a108be574a28dc62f0cfe21a2281c6b11a5a461a1a4c9470bb60ddc5728c38860b31a460183bf180e3e4418287d905c217fc2fe8d1b023214e41a444db8dd2492a1abc5dd06ad130673391eb066d12ee0eb83eb06390bf63f089ad109626a44b489a3118e2ea417e82e11dee076435744b58f722a540a3c41b028e108a252c35d03a22e92229ccf9062106fe0df8f36884b19dc49f81bf19be050a09dc5a500b604ea1fbc4db0c3617f2025c9a116062e0c02589a287b3472464c8ccc8713005450085df06da10e21a4cc69136623c440983f309720efc2658865110a3afc2ff80410691098e67885a104c6168a1a4d08905c603e213bcaa50fe6010c57f8ad1067229b413b83490c8a00842e388d1011a18646b48a2e8693010c1df8a6d119a271c4e288c9126a2edc634861911a2168402d920305fe28cc5148d1d145909de3f98ad1154a0bc413b8021012a29141a4861918d2382c4dc434985e21fcc2d08cf107c2383440942778fe620b45688aa5077e0bc405882ad154a1fcc56886ed105a02c413b83e1041e104415f8413164a19146e68719260a0bd60dc8f36857f00ec33685c71bfa3f7c2d085a314fa43f2156c94f105a2b44339868104ee5544107841100764df41688255055a1bb49af93b504661f5c25a84c12bba168a156d57921fa35b4b1985c684ef33c42d085a318aa098e291864102622ca204acaa50fe60bc41c08f45012a2b444e28e4080f325944e280788493036c340937d1a0219fc61984bb26d1084e1318854840b361c75a8fc516ad080e0b883f311dd07b61df89b9138e31a43fc814b0c4632520e4c6d900b616820a5cc091f9e2182092c67d0cf65da43d340ff942a2a0442789f881e3006c8b79332817723c47e340a58daa1754247882519e5026614482488083010408c80f880c319cc649404380c23e740528a170132010c2c08017151e02eca008acf13bd02ee0528a170132018454f89fd01762a6c339956f153902ee3388098814b026433880bb00c20264052867301cf2a7c54e803f0e3a258a05dc0bb002e160494d80430132029451797b700c22a7c8c785d518ae19cc8c580e6817701847ce40a580c21fcc4168581008602641b38e272f8600843708c1318ae0184bdb89df0d0a)) (q (ReplayFast.packedGroup 6 0x13402c88270d0608dc21e83d12f7d070e14e805d1546013408081c3014e081434182372839081602681c300ba2a8c080829d01d62a94102863723422bba102c04d0cfe4b7405380eb104e16842ce95c92bb608120e1c05d1546040414e80eb009a01644138aa503861bcc6db82d50cfe0a344ae8da30b4216747b595c92bb616f4102d7472d2e0f841cb94bf2dc6271c3b3820485ab013402c8683086e22f411b859c81d7013402c8827275a176c0e1893b004e0a34341843d181603ac11b428d879e1d2c128828d11420b6214ec05d1546013402c8671053a03744a385db0dc2378a14ec04d020219c46cc805d154619c44138673007e2a94738829c820319dc080429d8df20a2610289c6820319f4026805d1546044c4138a8f154a0a7405393ad1ce2199c1448a9f138e33bc3408aa3104e2a94026803f0202250ca49429d80ba2a8c02c88270d0215aa144c6810df107b633f95ca80bb1fcc41681ed154a01740268289053a01e69828a99153a01e454d429da60a1fcc14e89c7138a33bc5db83a32b0259bc1b383b2853b008455283a3101d0a260f6805d0fe6013433f82890d020b5470b829d08be3e5428e8b230cce126c182839f07420954b199696860b10041ff84c8853b0b5402682890fe61a0433f805d08620a744b3859d04c622f428f851908020ffc333849b09910a763f9828908620b5470b804d060a1a0433f81ed00ba17442ef86670936007426585a51ed633c42de83a5080200ec38a87130539132e02685df0ba200ac33f851f0a32165c26595570fda45f419886e924220e743e587168997441405785bd09934df4ac142d5809a0a243f986810cfe2a9402e8a8f09920b542188e1b0996177c00e852d0b4a1904098813d2aae152c1d0452d809a19fcae495db005a45f412882d30dd215a411c44cb809a1fb470d4431809a0ecc2ed86e706da4ecc58f42d5809a0a243f983050cfe07b4234958b07664eb42ed8db72766098c20083ff26fa00ec2b084d50fae4c4c21882d48993013433f805d0fe636bc5918df2860b07b4144804d0cfe1fcc38c87431bf259bc4d98b83060a36bc89a8df2860b19fc55280210d02204c00783e10e1a0e9a144c1ed0fe601341b383b3009a19fc02e86812d062d146de8d230cce126c1e58289015e46549be84e9053b157c2a94289978e080e1cc955683db19cc3f9882d0fe62a9402e8a8f009a1b6c6db828907462a7452c8a9b03da17440108a7f16da37120f6ca9b154a277c52c87f318262b444e88a1713fa0efc597820303da2324677935d1f321ec2144c6db08c6251c2ed93b309a63bb42b18df280bb19c402e4091937224d48778a7e80bb19e45478aa501220a243f9966f136623c45c189b9119235ac0268f9d0d9e36dc11389d107020a74010880f142e2a644fe89df14fe2a741df81a300ba15d4873877f0f020c1434790f909961814310842926a50c9e1df8a16853b01343678db70ba2098c367804d176610041ff8327092a00ea144c7f31ac5035e3c68a8e80f3265c03c40918cf24c12026c63f009a170c547882700b2035c14e803f233e29b4144882115362a941b080910aa90a2614e85c310420a24552429d8b86035c02c8827009a2a3c33984c90cf2157414e8821154a2a7c24f8a99142e29b44fe8a9b1d962cc4377852c8abb209c2e18a8f0b4e0f84201855d154a29fc4da94bd28ed169e413804d00b2170c4108aa51d962a3c53f8b1d011a0cc419b836d038e49e46278a9a8abb170c1f08403154a39c443c8816899319e42e180d7009a2a3c34088210fd62a9434884c90a9702341f0897a899301342e185e1065e09540f940d79042035c02c804d0ce236ec33b8dc281af0164413804d0ad613242ea80d70b861a0433f899b0166573c245854b006a1004082928a8a97208433644ed8cfe1c3400783a48993132402680590b4d1326026867912ba1fb406cc6810cfe306a026c5c306d64b7431f882700b21a1c4228821009a152c3f480d9125e233caa7801d098a5d1c4048027166e4842262c3cf224e484206cc63f108a170c410804d0ce618fc06c97d70bca44140468687108a170c410804d0a961fa402c882725ba0dac547897f07c248ec9d783a105ae48449ca8b13098a13242ae9689007613b4057497f954a25ee5d58a7e8bcb18fc4228821154a209c1b58cd10662071c1f094bf138e33bc54d8bfd153d157640483cf272a449c908855d09d21314b4440d98c7e211441085c31ce201342a587e9154a016441392dd06d617944bd80d927b60cb49d782d7255248422a5c63f108a20842e1804d154a209c54796bd12ba152c54f497b86d60cc41f08879297d2576340867f0166590cae7484586d6170c5478679013207a49d493bd24ca0f840468aa517560a24534479f9f9e132a31fcaa307ef010c536404d951e2a9402c804d0d0a24bc738859f104e1be44e288f3138e24d44948a9f142e2a6c54e8a6d06c229fc47a83f7093e5f5c7c1879f05c2585423d8e86809b209c01f805906d607dc5478aa5153e2a6450b8a9b153a29b438d804d1ce2193c46791db054e29645ac89571b021e7c1708b8313da11da026c56f104e2a7c6e288451f523a544e389c9139a01343cf8d6b19de263c42581f88513010c5518827007e016454785810ce20a2406b863f06d64ef4046878d963a) (q (ReplayFast.packedGroup 6 0x19e4339945928dd01766fc871700ba071627c84350a32169202ec825041d013e340867f00ba013c1f0804d0ce6071438a83a5040a089c0e58e17080e13e42a4882503fe186410e4227809a201c10ec1011af108160e28715074a08149ca88070a2e4592102c5d1038a1c541d2805d009e072c70b84051cd24c4c2e241c58cf219cc02e804f07c201340e28407080a00ec4108825103a07fc30c81011af2358447f41ff83fe576c03a8b571af107fe5518a2f2aae02340ff8a9f017a177c4b3843f1aca34820ffcd611b7907160e2804d041e072cb928da303fe00ec0b3957d2b922becba383970e2d07fe15890fd16261c5a0e5c04d041e017402783e1039635e42e88411057d072e02680750202555c0a1816701ae25320e2c05d009e0f8402680890822059cabe80751af106e605c80bd0bbe1efc08040b98ba22a5a02ec67f009a1a0433996832aae059c02e8089017209441cb911c81730e9438b9351079502264af90a680bb1c541d283cb0a32145c2d2404f809a005c06d8415009e0ac41d283cb09de4c82027c68101b6005c1f0804d041e1054853805d0c22185427b81010cf21a0428d80db002e013430488d10ba2013a02ec017154a1a0428d8aa3009a18649b4867f21fa19e41d48f210ff639b44d986071706204c01085d116ae1714bb9919b009f0ab41bb83b2809b0134027801700ba340433c862f049220b202ec04f009a015c02e836706da06e4678808920164da45cc4089809e015c0268089017201741b68367037233c46de9105066e064ca6f84371a8906e602e8367009e015c55180b901120db40268017154a036c1f083ff007606e47b58dbd0042071469241b980ae2a8c00b8aa51a3e409430c8021037102e6044805d06ce013c02b8aa3009a005c55280db0cee19c433a855b29be02e41f083ff2e0200ec50b89b321fe409205cc6750cee537cb0e8dab1c39022602e93b306da0d9c0278057009a176c20980271816022433b867118721b84a6f8cf109a60ffc68f408980ba02243f580b88113013c02b8aa3002e0174026836d011206540c9867d154a0e9c19b8079220902e602780571546005c02e804d06ce0db42ed8413004e022493085a10c3203f44d98b8327662a941f093f9065239942e380211025022602e836706da01342ed804f0826009c60593b301b61a0ca6f86d520160ffc194803b2aae40942cd927a80bb013c02b804d002e0ecc02e804f009a02242e88bb32a6e45942d189c326d202e421d86b9239a153460d81cb1e4e546c93040b9809a013c06d8e4727620ffcb224089809a013c02e80890cee19c433a86910872576c05c85952d5d02e6027804d0cee19d4a6f805d00ae005c2d2862d0c624da479d882d0eba363435184248113013c02b8aa30042013400b8aa501b6022433e867b29be02e41f083ff007640940e2c61903733d2c07e40b9ad2a5872044c05d009e015c551804d01b61a4404483e1065e064c341930f1b6e27d40e54089809e015c551801715320084982804d154a5c046e6895713660ea4345868901fa065c21f8619197a1694a078f6b164d017602780571546005c552804d01b64eb41b5919500ba0f8405c8db717660074044882d038a4ef4b8089b3040a18649b48a7f12d60b4c25f82391aee06e40ff8a5a840b01741f0804d275a0dac02780b91766005c55280db232a36dc00e81c5277a5c044ab8cd10326015c55180890a5617b42c090250206537c1cc8675087a4c14b138197040a1a2c54081ff954e07fc554420594ba296c52f957f16a21a3a0e2c32d220a08d4aaf40b98dd21b5c0e5405da5ba0dac02780571546013406d8317275248ec198961d29be10ec0868e4707124412027c05d0806013c1b592dd26060cc405c961d18a2070e013812f16bd02e605c8aa300ba2094201804f06d60cc4046804d26064eb433f867303da58cc97f95db00420e9c5fd801d11ca0ea40e185a50b4210fc3f48239032e2a7c54c872d0389070e1d48a8f0c321fec4dc893501d739dc53f40b990420172027c05d104202e4027805d0806050c075813d01ae3f945e38c51074e0abc0f986792c3903ae2018fef17f604c46288337055e07cc33c825a8173013c02e8825009a044c0a186810cfa02e406b8bfb124204c400440d7827a0f7a05cc05d08063f940578bc6809f013c340804d00ba013c33f88210806040433c8673168a33c41318d870b4a176c10e91a103e6385c664404f80ba100c02680b901ae013c059843722c9013e0279633220a10dca07404f874e402cb0e8da5009d035e02e804d1042100c5e3833106da1fb413140b980ba2094201867d01720cdc72e8dd7251604bc49080088173017441088250806013405792651fca0db467880d71b0e02e206bd79902d24f1a057c191025a375a02ec05d15460134057829d00b203ac41380d68203177c4bb40eb83ea089a06bc6790ad502be14e810100ba2a8c4138a8f154a01340e185d11ce208140578619100e368c12893af074a0f8407794bf138a23cc2ff857514fd02be026805d1546040414e81c30ba2081433f80eb015e5d1c40495c90d321692057c04d0386174402e8aa302020a7407582050cfe126c3f487ed0bbe00743338aa5272a08dc8be808d220a02bcaed80d70b7a00ec2d2876709d214742a9423780b2209c96e84c4840b) (ReplayFast.packedGroup 6 0x4f4ab940918116576c05c802d2dbe022caed80b9005a02442e885a32ee6013405b869519a502de2e880a71099024604597732bb62ddc00e85d10b42168c05c80730062013c026869f0872315468f8f3b2aa20aac34e823306ed022e03985d10062013c0268b570b92555c2a695c52b9201d424c89470dc203740458017082620b41a4875105e9022e79a81430c82088404881be80e71744018867700aa58cc5bb8ad480bb1c6c50140318ce201744138aa3006201cc0268a2f1532285c4fe82dd03460cf44128aa507de125a02ec04f007e00c4039855480630164551803101aa20b2018c059104a013c01f8017151e2a8c026807300ba2e145178a9d153e27f438e82c9011619c40188a9914fe36e466c857507860f044c5898f111626c44b782e918c22d2a045cb8513be2a7c00b8a8f145e58e44c68935010a19c4044c49101fd02160108d2714fd01ce02e804f009a28bc0fa86d700e601648b9867106e22f9c5828aa30ba24c1400e802101122a9432d93db010a071c1d48a7f13be1fe41a285ac811301cc02c8b0515bd01ce02e81f5009e0134044808b020205ec05b867116e2253c04f807313ae58cc0dc8a671b0e298487e417b80ba013441686710429040602e808b01122a8c0fa804d02fa013c517826b0ce24c14b3789b91192285c07f805b240503fe2e880b90b4611a42198988817b285492b89da8117013c6558671142e013451780891546013c54793052cde26e416e8a7f0aea22ea044c05d03ea0134027882700ae029c01f88210179017653680431546208453680431546209c0268a2f154a013c01f83ef1022271c53680431546209c02c8a9f1ad601740278671059d01765528a6d00862a8c02c85c300ba24bc73880fe80bb29b40218aa3009a28bc0278827007e01641f78811138e35ac46a91db2dfa5f5c0468b630b81013e02e8aa30086013c536405d809e170c4108aa5009a28bc02e8059104e05ec04488090d0e08744e388d5151e19e450682dd117615bc6168d32811305ec027808910422a9402681010d02016441383d1040a19fc33c8227011624aa113d773044d022e4e288f3138e170c547808b01de3f1c53642278bb24a1ca25408b91aa01340459557011a5bf2102c3a902f6013c4108aa5009a01644138205043b19e449542058b86013451789cd10962a7c1f7832508360b244f789fb16a505ee5d3805d00b2209c027804d145e2a7c50b817b10121a1c4fe8ac91e5505ee0268a2f009e170c54783ef00b2285c19d82dd0c9e19344138a9f14da0ea49ca84ff02f620444e389cd1192212c772853082f7209c0bd410180ba0164413804f0b862a3c0268a2f0c3220241d49395104213fc55283ef020207fe408817b8cf23b2a080c3ef138e273446488d5109629b450b96fd1846187c16e833b192e182c20e40ff8b86167c0268a2f16a6285a044c82101b6022402785c30b3e01345178b531549036e02c8a168113013c2e18df080bb1a0458984ed15f5013e044805d0ece013c34080db0cfe003ca6f81050e26257c1cf80ff0c320ea45528e71020218dc68d8aa282034e5432040ff80ba1a0406d867f020a257c9be86790ce603fc02c946e81ff1a0433f810101b601542d085db003a0224a6f805d020a257c7388aa5009e1c4c1cf804d0cf24df43398767145e4d7c3f687e913c633d45a489fc81b701740278d04817b2a947388e0d101d022602e804f0d02022433f800f1a090226340805d009e022401680b91a0a19fc02a40898d02013c12880bd0112361a05ec04f1bee0f3c128802b0d0207fc32040918a4e149202ec04f0d020174128867f0ce603fc1d08091017a57442ce83f92342385c02786810cf20134048867f0202017412880bd07f2234424d85a12bb65724339859d2342147407f871501b60954410866702f6154c0b6803a817b1a0433f8091020203fc02e804d0cf21c542e880bd104e01644108aa50c26383449540bd809e1a0433f80ff017a0874aab40bd8ba2013c340805d01b62a3c026867f0122040404680bd02d2207c552804d145e21cc53f4091809e03fc1d083a90d0219fc02e80db151e094430c813d1b4600b45518205044e555c05c808d0c4e207c55280910ff5089e02e804f04a2368c07f867f04390816027868100ba09446d180ff074204f4016867f009a00dc102821dad0621aa102c1b92aad03fe02e804d0d0219e4ba787150ce619fc06d8a8f04aa0944517800f00aa0e6c082802d223a00ec05c8ddb040a368c291851f154600842d185db0bbe03fa102c6810cf2013433f805500ba0944007802d017219cc1cd911d1bb60954082803b2e9e1c5438680db151e28bc08085a1101216942ed8aa30a3a008407fc01d0936154c33388250fda0b5c54f822f01fe285c2ba8b070f2d036e12a825101b616ac9b4803b0a9219fca70405d809e1a0402e81ff8cfe479a02ec04f0d020174044c67f00aa0e9a02ec08900ba072e29385190e2d0176027808922720172044c5a10b4a176c33996e280bb013c0168673275e19040e5404f809a013c1ce81630cfe1a04a6f8055001e19cc04481cb00ba208457d8637041e0d0a02ec04f073a1a0433f80550ce601340b180890396003ca6f805d0c8213a49a88716839716842d285db2dc50176026804f073a19fc34094df00aa003c0b1808900ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb44dc8d6b0d1210fc56e804314da5f5c52c925915321cb40fa8a9b00622914bc389b91ad61a24221915d17b226cc46e8017151e0dd450b901f033a3a3467582290fea091453f8eb5015a1c1204ac9df1546010c53685df0d5200c452280bd11a611841b68db701b6285c06f8a59003e057c0108095104a02a454f40df93be1b9c6d4844b153d036e6db85df00620574040866b003e29249a082a0817b277c0218a6d0bbe00c45228bb7008a285c1b9815d11021fc400f8a990dce5e1c54f40a994fe11e43548017151e15d450b80312e3e29145518043008a29b446988e9126616ec04680a924b22a648139786815300c452289fd08c23a641b683e1066101ce53f8a9b14b2285c0398479002e2a3c2ba8031148a16c40548932817316a454d805d145e01e40378a9e81530114bdc406f803e03b40af8821142e00c45228aa30ba222f421f807900de19cc054406f8062291401f918b00dd022e1d897b880f3209c55183f700f21b6c0188a45104a2ecc7a28367011501e64138aa3008629b441380b9104a02f45528aa3168a01e205ec8250117022c51740b98062317c52240a993fa2e3c54c40918ee2597a045c3170062291404580911c61022e0188a45154a0c5c0458091817e3d12045c031148a0b942e883f5175a2edc18b88d10c32209c55180312edd017618b808b14fe174402e809111a219cc07f859b039a22f2048d2590151022e0278a7f14b22084412803f002e2a3c18b8031148a2a8c1d88a9d13fa2a7c045861922ca234421f92592d462a62045c71d07620f8c1728c0f0f92155c4dc89bb136633bc4c788dd1b8e344c39e838f08ea3a32039c0212f71017633988250de62ecc05480ff039a0dda027d7b903ee0c5c0188a45009e277c05f846100b3285c02288d2809f07440fb8031148a0c5c06088251a2901360c688428063036c018804f153900c60268043154600c4048404d94da00c60398031009e013402c805d01165a6c283408b80ba01cc02c84db104e2a8c010804f01161a149828031009a28bc4128aa507de02f4b8082f280bb013c02c80db009a28bc02e8479104a4874552405d80b20174283805900e6209c5518021009e022c3429305009a28bc1f78a591b9a2f9c193405d80b2013c06d804d104a0ee202cc07314fe022c06d804f00ba043454f80b9151e00fc018804d00e628bc2ba80591546008406f8be705e624c43cb85df0299037e2ba966f137226ec6b58cef1f6222ec4c7868b0d120b7464780de80b3013c0868a8f0aea036c54f80b9007e0134517838100b22a7450b82dd117623d4445929312e2263446989652ec211f4381873d2132371c073c2ef048502e654f808b0d0a013ca6480db00e61c6c54280e7174d0176027803f01b6022c342804d00e628bc05c94c900ae016454794ad298e15d416e8baf00ba281205cc031009e00fc0268962811700c454d808b154a20940398a7f01162a9400b8a8f026e208454c804f0062013451780b924b204f400e93d3153e15d452c8479142e0b749498a9c827b1b8c2ed8f2f128e118c1108e1a8173022c552882101722a8a09bc08b01e32a94076ca6d00865ee2045c073011629fa06dc0311535022e0268a2f009e022c5518057151e00c41f78827297e27142ba80db05ba23d2073c059142e013c02b8a8f0aea01cc018804d145e0fbc41394bf138e23544058e7105ba453c0ea94628117013451783ef0116271c4e289cd1192235449a8bb71096039c07680f1142e0b74634833b077e428c8a7926d192e0e2c30c8b5503aa4bac0d481c910023ce2078c04d0116271c49a80e701da013c982888101e22f9c1a440f1809a013c07393050062022c4e3893501da220400e93d3009a022c4e38cef0062013c7b740ed809e4c14021804d145e0fbc40580730062170c2cf82c525d6284cb04804f00622e742e18073009a5edc21540e7809a28bc1f7808b138a2edc4e38cef008600c4039804f01ce03b42e18a6b14e629c453487f70ff2465c6e3957f0c460f041748c6081db013c026808b138a2edc57889c719de01cc01880ed298a28645f3949281db022c4e28bb715e2039c4e38cef142e00c4026807311022b9407893d306925602073c80b0062013c1d1408b80620134039804f0042324a039c08b104e2a8c09e804f00e600c441280791549022e039804f007e022c0738aa300b21552073c08b017300c4027804d01cd022e027808b007e02e40188073027a029c55193050ba2013454f8a991536285c4cb8bdf12ca262c0a688d114b21eec30c903f15cd022e039813d009e029c55193050ba2013426d8953104a05f404540b9827a029c55185d1006202e426d882504ed02e6039804f021a00fc09e80a71546013451782dd05e24c142e8966f06760efc4dd808b133e25cc02d80b90b461684320813702f603fc234954f06ea10cc0768a9d0b8a1eb410c822b0e06206440e913082f704f405385d11ac25f5ca2c8262827b29b40278a9d00622a6c0218aa3012320840268a2f0b862a3c2b78aa501220b7447a89c5190d024602180db154501ce09e80730122209c31f40918b862a3c018804f009a18fc02c8090827b01cc497863e82035dcca2640b7904e0eda048c851176101ce33a867700e5022e0268aa50ba228bc50d8a1680e701cc2e8804f0116576c2d08091004e) (ReplayFast.packedGroup 6 0x271c0cb88a900a6274a037c031148a013c55283e9012a00544fe835b153201bc54d870f010a2a7c76582c91a72271c4e489cd19de263c4258bff19b21f04210811f112a14bc0b88860810b209c03c85d5019901be54c8031148a013c55283e9012a00544fe835b00de5c7c50b83ab03462fd41648a9f104e1b3c5518bb307ed01be0278aa5002a12a454f805993fa2a640188a4507d202fa027c095002a27f41ad8031148a20944108a9f15460ec40278a99109e380402e8a170fea19e45a2404f81da01644108aa3104a2a7c5d9801513fa1b247138a9b0172013c5178189010a263450e8a9c80b303b404a801513fa0d6c060803114fe01bc4128983153e29640098059038e338445388a5118e2c0c56d867113fa00c45228a9912aa35d202cc06f0ce201bc4128a9f002a025453f8679007e2a740608031148a2a642aa871b00b232cc517409992aa32ba037ca7f01da015c00a89fd012a030454d806f128e2964009841908f228bc0398825153e02640e38b650a7e023456985b7062224dc0cb8847184902661ad8ce1114a2d74358406f953600c45228057012a00544fe835b15322f1450b88211546316c5178825168a017202ccb650a7e123202bc0571536025400a89fd06b600c45228059153e0b240378aa507d23b2c69c89c713922734677898f10961ab43578cd90f82106c21081cf0a5e14342d9817115d101be02b8a9b002a27f402c8a9f0062291400b8a8f0aea15bc53f8a6d1766208455183b11d1228bc02e8085142e01bc42786e1153102165d98bf31689017654f8031148a2a7401f93ea80b320944138aa3008629b402b8a9b002a27f404a8031148a2a947a283b307d2296403c8a7f083211e451788b90a022a7202bc0150062291402b84a918bd015e00a89fd153e0b240188a450cf22a7401f805715460ec4a544057953a00c45228821154a0fa47098cae802b07dc02c80a9010a0174552809d14da010c55188cf002a02642b78a8f0cf2015a04cc0590152017455281f7010a027453680431546233c00a8099145e00c452282e5104e23d44e286791ae1005653680431546209c54f8031148a2a6454d80151d962a3c69c856f138e27244e68d6b125233bc45d898f1096298c5fe82ed03f1027605385d115fd01764108017010a02a454c80590b5202540608031148a2a8c02183b114da17445d9844521261ba454d81a1153e01743fc8a2f137235ac3448bd9087e35fa042c085154602744058ba6813b02540608371006201640428aa3014e226c46288dd16062e0c4138a9f148a285c1d5971f06d628bc5528e3f013a30d42fc8db4810b0dac02c8031008629b4042882501622a92042c031148a0dc450b804511d2234c1b58a2f067202a454c8095153e1cb4641808524b902a602c80950062291449786e31546010c1d88a6d0ba22ecc50f8b91067228bc3fa971f142e011446988e9175a320c5528825153e37a44dc88c905fe021606192b280b302540608031148a02a404288271546010c0108a6d00b2111405b8825003a14145528a171c9e01144e24059810a209c55180a914fe00c4522836b06e2016470440b7953202144138aa3008629b40108031148a0ec453f80a9153611144128a59154a11e41f48dcd1c9e4afc4da87370e72271c4e28f43126a237c08d84e518d9021653f80a915362a7c04280b7002e2a3c2ba97b914fe00c45228043004229b49d68a5918da24cc5db80452f0e285c5848a98816f02a40188a45154a0fa4a5f89c719de3b2c04287dd016e2a3c25393ad2b0102de0548031148a2a941f494bf138e33bc4648085153e2a6c53f809501822c2c52c93ad11362eac0468c7516c902160548a7f012a030401887f515b623544e38085297e2a92042c095018200c453f8adb11b223045178017151e0214bdc40a9815220840548825154600840548a7f002e2a3c2ba8095018200c43b586d706aa007462e40a994fe02540608031148a2a940548aa30042393c4e389c511aa011456d8d63142d02a653f8aa5006229141f480950182209c54f867900ae0f6c54789c711aa2b6c1b58bab011a4ef204ac031148a025441380b710422a9405489c709ce34e2054c09513be02a4beb80b703ea036c4138d6b0cf2476a06dc671016f02dc04a89df01525f5c4138031148a208455283e91d960a24a5f40b78152025441389df0062291465d80a7002a29b44108a8f154a15bc7658d39138e22ec172971f16e628ba054c095104202a401894b2815300c452280b7154a025441380a913fa2a7c33883e9153202fe709812a816f208404a40a9812a208405489df012a02fc05b8015151e2a6c4fe8827153e00c45228aa50ee234e41b089c7031249a205fc0a914da0054547856f0062291404a8827153e27f454d89df06e60b2454c8821154a3a3c1f487711a72384c3878b73138e27144e58a7f1ce233bc45d88f309ba2c346a18cbf2a623e64ad882ed0a1a1cc40468e8d01ee405474f816f02ad02a604a89df0b0a02a205eca9b174e02460488f72815302540188a4510423d1204ac9df00622914551804314da177c05489fd017a02544748a9b017e285c1a780db145e0db49118f87153e269c54c40db93fa00c4522895118be2a7a05fd42501b602fa054c9df1546010c53685df006229141ba925909b62bfc54c8a9f2f0e)) (q (ReplayFast.packedGroup 6 0x1b6415782b304a649949e38339012a02cc2df8437009e1ffc4828aa2812b022400b803908061b6415980b68113005c2018089012a06540534095ac3a02a42d74089801a100c00b8337012a07a40f0961d0112248434181c300150226201800d06620d8c19b81e10162084410b80891cce39a426080af0c1102c680c8df525750226201833106c60cdc0f48339001a4f1c04493052cde26e45f1809d8fc6013a044c089157102562018337001a005c04e875b0162064404a83a702ca1f149e340b1802a003404e875b20321c64201833106720cdc00b8a8f101658740f98df501de1e541cf93c70f9a1f44ace83a90c8a399c734860906ca0c241e5801b26a2164c521870b036617fc4a088c3125226f43fc8998813b100c19b819303e61aec33d86bf021e4f1c01d8545010a34ac3eb400d813a100c19b800d1bae3fbc1578df504b609e40428403066e02c410b867519d200ec3cd93c7015f15143eb400d8806027419b800d03220abc1cd961c801b021420183a7025e027419b8aa3002e1d7405780b9017602c4734800d1b66062c04a90dd0d4e00dc2e685c7095a126205dc01515460274057812f0eba03bc1d4840306620cdc00b8039006a397415b82a903de002c9e384fd0c8a02fc05e86dd0fa61a5424c80bb079614a430c956b154102ee00a8017151e0dfc626929b0ff655ac4d980bb14ed02f63eb86a70a3a02f42b284ab0b9102fe1838dd4817b147425e85648173100c19b867701620adc05bcdab278d02c633881f2815f0054097875d0752100c1988337002e1a840f48363042e0da410586a707be10fc05780b105ea17a413140b1802e202c94d8a430f321fea057ce690b8e4f1c2e684ad0f36305a04ec403002e0274096839e813b0274201801701520acc9e38d491b5502a6b0e825b004e314204ec403002e029c129809c814f515404a40a597f65a048f2409d8476005404e93c7014a02d4111803a814b2a8c04e93c7002e100c05792650672013c3f189a313422edc4b7893114fe1d9c0468017151e39dc54e80a50bde1c22052c7fb1a5e0ea454f8bfb0f36058401d409d802a005c20180af24ca0ce404686451cd22a8400b8a8f0fc6268449880ea8133005c5478a790e163f1a04ac39f0f720e9a048c43f2455022e17d8c3e811300543b38acb06620cdc19c945680e301c4aab4085802a20c203cc25507fe032a039c58b0b1a0194814406f87925bb202ec015113a4e3202cd4330a46227492a943707964d0202bc5dd09a5014eb3b804f0fc60d4c97e404f802a2a82021c331066e0ce40e38d9a807f00fcaab94df020a00ec1ff833703de19b483485c6807f064c9fc8336806300544174021905200560188a45012a030400a89fd009e008454f803f14fe010c1b38a2f15b62354475895115462084027804306ce008454f8031012a030401f8a7f15b623544e387f5154a07fc1ed4043802a00c45228f45002a008454f89fd008619c400a89fd012a008454f803f14fe010c0188a45002e2a3c2ba80c1142e006c0398b1b113642144624043942e2a6442797b8807f010c50b801513fa008454f803f1546213cbea805c807f00fc00a804300422a7c4fe8031148a02f450b403f809e005404a80c100860ddc18b8a1713fa008454f82c906b600c452286a900a62a941f48f7311d623a447688a91192237c022898f12aa226c6758aa31532037422a8a590ce62a3c0098c25153a00fc0798ce10332164425981dc80a7013c00a80950182010c3618376808700c4522804f06ce28bc00a89fd00422a7c0218aa500a62a6c0458e8880a7010c552804f012a030400a801b00a6029433883670111014e0788043806229140278367145e0b9400a89fd00422a7c04a835b008619c402c404395364d2469e4021809e025400a89fd06b603040188a45104e2a8c02183b114da00844128aa507d2014c54d80791e8a0d9c517834926920b9449e88f91532383c161841d0ffa1e0c0b887370c85014e0188a45002a209c551804314da00844128aa507d2013c04a89fd0182014cb8f8a1706ee01144e28057102e191433d89cf16ad015e0188a4500ae232404c4057806229141f4882715460ec447089b9071a2bc437f812a80a7209c06a8aa28043209c551802100a6271c41280312e822912029ca7f104e00c4522804f012a00544fe80c11192235456d8367142e255454c86711546010c5368095002a27f41ad88c90062291402780c114fe235456d8367142e255454c971f07620bfc02d8f4f008a271401080732e81013e00a8031148a015c0278aa500a629fc0428a9f104e2a8c7a2804300420354536806f153502160428a99009e2a940188a4507d200544fe87b51c262a740ff8015010a27f40188a45009e2a941648a9900a629fc1f4809506b603044e389cd1152232446a884b12aa2b6c20d8a170752292465e81970402071c5b28b8115ea576a042c04f154a014c53f8031148a0fa404a801513fa0d6c34286711536021454f8ecb297e0b244e389c9139a33bc4c7884b19b21f0420d8421023e472428683b102e21b1cad8819e810b19c454d804f154a014c53f8057006229144138aa300860084536806f9c9e0ecc4e38a59126a31b2029c06f0ce200544fe809500de389c52c8013009e2a941ad8031148a2a6c0428a9f1d96024469c8b17142e) (ReplayFast.packedGroup 6 0x5c5478673104619e40078a9b0f6a1f7c4d189a9134225a4498805314fe2dac50b8aa3002e2a3c2ba8bb710161bec311862115320f14708868110b2215401e883b12fa01da029c02f10465ab4551402f8ce6208c33c800f01761e3c3da802f009e014c040889d24aa0ea40cb87df13462564aa486190b4a36fc54c4053802e2a3c3c788230ce602ec007867915361ed4017804f03ee202c0298a7f0aea2a8c4ef87df06be44bc4d189a9134226b446f8969160624c44258b6f1a7e01e432285f1013228bc04b82e9184e0b9c23d901515da0fac1914099802e2a3c2ba8317278e207c52283e107620f9417683910836140c148901480f3005c5478d271cee28bc046836306660cc40f0840308165714aab9431061d014e55186fb153229fc4ef87df0aea0d7cab589a3135226846a08d1907860f04479896912621cdc42a8b6f1a7e1a04441890f12fa00f407c807709c6180a017c0151542005c5478a9b10161bec3ef89a3135226844ac8bb7108e25a4498805314fe2dac55186230c422a644fe835d1eae0c0c42c898500ee00bc340803c80ef11ec0589530805f20ec8898f99005e1e22029caa3002a005cab583a900a6096434095c51f361af4189405dab8a037a029c081116a017476c87170d0207140e084e902861694b918468801f19e4029800f1535014e3c780bb019a013c41180770cfe014a03bc0170e162caca2c803b103e429432280ef017e029c04c4053802a1a0433180530ac2150c2e285cd2ee617aa029c78f0176033406d8053002e208c31d86630d0219cc03b85e70b8e122c2a395db08d614a406a40778cc6005c411863b00a6033406d960f0f1e02ec340867300f200b403b80d587962d0c18795bd04361f5a03cc4e90a52154c25684b6801f033406d878f01761a0459588230ce619fcb4180dd01be003c2d284691f2a5b8c28e82551cd200ec075881e801f033403c86730f1e02ec34080db0cfe5a0c41180dd01be28bc02780d50152014cb078b2b002e2a3c40586fb0c321f3c08b881f00760f84295800f0a32147c0e580eb8aa60e7429a400f8fc226b442589a1160626a44b489a3176e256401e87b5005a2d0c08a800f032e555c04691f103aa075c54c868d01d60f6448f8ccc81d71fec3fb83c10e6e0c0c42c898510761e2421340dfaba230dc2d140dd96561a042e78d610e46045c01d40db802a1e3c0668079009e014c0fb8679104619cc3da87d515462e8c00a87d5145e2a6c00b8a8f176e59bc40586fb01ba1fec31186211532285c39c82dd060621644c280da81bb2edc4ac8017151e202c37d83a9077e4bb41e183c10e6e0c0c42c898501b60b9c59c80b927de207c34690f328b2111c5088d611425036e3f089a1160626a44b488f509763afc0ea8dc71b3614f43c440d9817a2e8a066c7b50ce6208c33c8053009e03340fb8017151e2a643ef89a3134226b45db8b0310962a6c6a786570e7229143fa8a2f06060ec41728347117e106c25d82ca81ab014c339943900fa34c4a1940cd802e2a3c06a80cd15460d8c622870b176e22ac6888a4081ab2a8c05e89a31896285a03cc0530f1e4f1c03c8e68819b1a0400b83630cfe02ccb41955706620c3c0b194308197122c2eb85c4817f005c5478e690172095485283a90e2e03bc3fd84d913021802029c0150176208c339878f002e2a3c05f80390d02014c40f8645019609541cf8717075219fc26c84f9214a00ac70b80ef00aa07040e283110e160ce4300894111862f8c4de87e10ff62b2a065c0150f1e014c05f8679104619cc06580cd01aa2ee44ef8aa1154629141af8d4081ab005406a8a211446283c73a8d4081ab005406a9669137223245f18f63155a087c52740d5802a2b2c5288aaf04be2822066c823019a00545508aa3148a27f41c98a16819b005441180170e16186405f80bb0d0219e4339867f2ba25a0c2e785a50dea128a065c0152b2e2a843f787e1148a18345174053802a02fc01c80bb0f1e1a0433c88230ce6005c2028409055654ac33f843509f244dc28c85150fae207437a8c5310c65dccaed870b06fa0c3c02940bf802a19e4339878f1cd2207c05f80cb0076059c0668c530de903363c78e69103e02fc065803b02ce02ec00b80cd262600ac28a8ce6819b1e3c40f94590cf202ec38b931b239a09e458a87d68197005433c80bb0ce61e3c24585470a861bd438b87d704f2357205fc0150f1e39a440f83e10cf202ec4118673017e032c3408b2b278e51642e6808d0cfe58ccaed977302f23e6c50b86cd019a1c5c2a9839704a2157c016813f145e18646b240cd81761e3c2a087150fae3c246ae40cb8f1e39a440f80cb0f1e207c33c85cd0652036205fc78f0cf2208c33987d30d0202fa065cb9b081902fe00a86f51cd2207c1f0801718a617145cd808d0b9e00ec385855309e602cc206804f017e2ae450484a5147502feab583a900d902f65228457142d02ee00a88230e3202ec5508aa3188e195a05dc7431bf21c644118673002e013c6a787df134625645db87f72cde1c2c54c80831c5e1a2a05cce69103a378205bc44d1a75016602c9438816334b43c440af915e20cc7df90f2815300549d382251471029e6208940812b4c14b374089801a100c00b8089006a025419b8e5d055e07bc1cf83a70d0604bc0054095811200e40068403002e))) (q (q (ReplayFast.packedGroup 6 0x1c1c381877f09c1035e9d095c4819b1a0433f8dac8177237c75886210afa17d442c883b04820e52058c67f0d0207fa04bc3fb0f0a075c909405783660842015c103042900860108bd50ce200ac02b895b012e092c05d83510161025e0108bd50cee49cc33a95c9177a20241d486e508c61a9c0cb895b00b6013c6638a168043033404b8020819b118c18c8ae50b4a3bfc3b040978eb219c40158057142e035c16c809712ea03342ba8a85150e09243f089a3172a3462066c09705b2285c0538a2f0112036c76940a785ba3b4a04bc6710056285c02b80d70eb203c405380df016203342ba811f011203ac16e809711ea22ec499828f1ced047e338802b019a15d408f42d98ce200ac50b805701ae1d6416c857505de02c419f8a2f0112047e52297ab023d0bbe50b83592c0227944f380890e3a2914bd5924e85b303341ac89da80af1b94338801900ad036e16f8a4481af1d6406d8a8b13d615d41ac8ed305ba0b7c02aca3b01122942015cb610b9e19dc5bb86752bb6171caee847100aa118c6848ae510c6016c36580d70dca00c43ac8a171cd20874350802b0a4e385c05495730d4e4adc0cb8301123a232c5608ab9158e25a468940d796c2173c33b8b770dca19d4aed85c715ca015402d846310c61c6402782f50d4e035c0cb80310496285cab98e690d424adc5cf42d783fe081216ac0ef07490b2e1b29080855726e44e382aa858b0f94a1f414d829a5a4a15bc4630eb2173c15b867713860b1407c8c0b18350b162e78c4d090e259a098c0b30d424f32038d43308ba174ca19918d0a460874aad8131036a01c2161c30f062606ec07f42bf989a590475a42ad8dbe08140af81cf038a19d427d9319005a15041698208853719dc15690fd0e9e06fcb6d815f0916466a073c29b01cd0ad627f82b51dc10aae41a90f48553073c15540cf819e0f34187830d2d020aa215bc5cf08c6218c33b89c30eae133c015821c83e7100c33886750cee4bfc198833706d207cc15b88908573020447b90ae856b08ec9ca839e856719c46bd42b189b20842156c67503fd0aae0e2802c85530e9487e804c806b00d4026899085430f348c18bcf2d020c3c18983631db104f657489110e12322c2168cc080df490c33e81cf038a19ec01681ff031601bcbb489d7027a06fe0e181bf00750a7633d8125016604f2148c16502210a36108914104290a2676a8d832cfe0812097ced50a2e3e54a3382052b3e12f40978d8a84f317745f442778cfa19ec0ff961d1b560812135c32b0cfa4ff433d81bf03fe1d3a133cebf10b1098e2e480b3086e38e4266801a84b72b8c0568ae084b3091412c8719142e096c0428029271500e602f9028805310249ec803500721d643d186810cfe02cc60d8337055e460c38b82190052146408888090612555a12dc259048a096c50b423d93ce08f453a425f8c3a350211ec3b10479096e38c81632715063630c88072a5d058e7348759031a19fc34096830166555c13385cd02c64be4201881b0a8e04440138bba831b06344af881b21f602d419883630d0207ca0c6ce69103e4be49e386810cfe02cc2e685c70916151c05f873f17760634bb48d4a84b3003c129d3051a9d09265438a850e3a2a2a122c2450cf219c4411938a824b19f433d836525fe4ef409242458cf219c4424423d86be2cca11bcd6102f2173c3409459272a24ec3a58884846b431ca2342338ef62de2115d1b10fbd08a696f803a844b15bc81390b8824b19c409241678cfa0ccc197937102ce19c433d89d700764f2c18783ff190208943a99136844f1ef428687c0844b0d8c33c867119024cf4016876307aa2c620f3c1e70479088e36981e90929088693182b51771014e3ec805283fb1c740fe421f8cea107a10ec5ed0c81086e2f6866c801317b4004400b8bda002a10cc5ed09f104462f68110842f17b433342158c2a2a3a108c60f151d08163088a8e840357d454741ffa9be2a3a0fcd5f3151d07d62788a8e83bb18b454741d18c622a3a0e7c635151d040e0818a8e8213042454741cb8c5e2a3a0e4c4eb151d07163198a8e8387197454741c189ea2a3a0dfc659151d06e627b8a8e836713bc54740038c3a000a0d4cb5d0635068e1a086b2834315bc4b6419f8bda131a0ccc7570d49005e00b88d683230d143d3418d86ca3162067c3cd019d03a61a280e8831700ac79d40cb8cc6032a0c4c365120d05f619d920282f7173c608416186d205820bcc6371fa105be9d280f082c302b49de415f8c2e2a3a0aec54f25061ecc15c833682af17342a18b15093101c6bb98070802b005448c414d802a1cd20a1c0150fa904fe00a8f9a827b00546024137802a343a096c0152aa904ae00a96e4823f0054a0d411b802a53aa08bc0152719043600a9428820b005468540ff802a0df207cc01506fd03de00a8a0681e3005455f40ed802a0dea075c0151471037e00a8ac481bb005441540db802a2b2a06ac0150bd1033600a8a88817f00542f540bb802a2882058c01513d1029e00a8ab6813300545564079802a1bc203bc0150de900be33c91cc801f005437d8673104619e4007802f1542202c52180170e162a3c5518a6d153229fc54d87df2ad640bc89789a3135226841d883c30782111c22788f312d224c442a8b6f1106243c27180538bfa180c0a792da805f19fc00a8aa1005e) (ReplayFast.packedGroup 6 0x173c2d1845906260c940d880b316d2171caab848b02ca086a18ec20b03961864027822d154a1f8c0ef89a3134223cc5c182cd050e29fc40685750bfe22341c38a4485df470c5584287a26629fa105c03500f600c41238809091259241058313061e0d8c3a3420b8b42169422c84ad06260c3c07f81ad04161b1434141eb842a3b54102407b845a013c143807b03d612443f089a117060ca20bdc49100f23d9a03dc035050e07ac018804f045a01ec55284911742595203dce07010605e401685cf022601ec45081172b8a1bac243817b0ac200ec4b085c4851326845c1833a850f013c11681eb03962a94177804f03d618640e58aa5045a09863f381df934626844798b8314fe15d4166864920e906ae0188755101104164d08b8305b101760d5924280970a34144859c806b013c11681df006a368c02e87e713422c0c0408105116a19e423081df1b46017491f827b009600d4027822d0eae1d2c31b82870fce268c4798081039618644ee818b12be03bc38b84d914fe15d4301405d809600d40ef8da30e961a043ab826102c619fc06a805c8097077c6d180350eae18dc31c81cb009e08b4018804b010222d4107831d286619fc23442858fce26845c18284841f4ebc128818b1322083c00582190471012e01a81df0062368c34086390396012c1968261062619fc13d80b32aae01b401bc2910222173401b802e80db2644242806d047109860ef804b04c10cb63ab863701aa46842d1404b839a00d60ef8757006a208c027804b06334e2c1898197060b333454c42618eae0c946d1411b8fce26845818af88097013c11681df0eae00d441187e7135225a49c58318806b077c3ab86370c72368c0e5804f045a00d40608081116a041413085a9286611a408d8aa5145e291402587de82372d0c08d818a84c31f9c4d08b8304c227c41668a3d151a294c5058575069509866e483e1050900d60ef8757009e00d421f859b0b0e0c4a01ac22d03be013c3ab8da3065a5e8c3f389a11706098431c81cb065e168c18980d5032e06c419f818b006a0cf4182433f935a212c4d08b831346256454e8aa513be2a644fe8a450a66302466683e91a7214445ed8643075e3a4a19ec3130362062c6e480350cf658cc1f083ff1df617343229564865f013c11681df065a1f9c4d08b83065e1244194c32906772a941d1962c8653165c31c81cb022601ecae2830d087617142e48e670652002c1d0432f845a013c3f389a912d2124419142d985b22a92196c1df0eae368c1968325862606c4192432d809e1244193caa5074626945174325862606dc09f43238746560218ec7e313422e0c18dc9f1050b0b3455241df83be37b433f828483bf077c4048823048e013c11683110e321f9c4d489690b4a0c66248830186020342188c43f01a10c26068843f02550c16005868286032a7452c8a9f1536344c250877685e72a94177cba105b358ac166d0e714fd0aee55289f1153a291451782e5292a481c4d2912f1346193c32685f90f02237c1ca881510c9077e027824710121c640ef828f887e579a0efc1df0b4908be040822e82c719e4014c02902c500fe2e7867f2d06573c059848b007e555c14885c6850b2024ba391350106169213fc8ef202500260bc8d610b9e1d7c97c85a10e4609fc14280090326206415d8e68851706cc1464287a866174c7ca8469086657f43d6427d9ac2214ca2c8e69285a5b02055c5cf0e4602ac07f8e328157208c2e787230cfa02aa123c75712b505a6198930f2f3205a440f424186be278211cd37d26d508b60278bd7045a18dc07b83390cd6020445a8239035a169422d92ff2aae04d4071820d07ad08e6027835d13f908be22f83b4845b013c07b8339202622d4187830d010600b40db8bec83d720240efc08303571d54018411b806a002a082c3d31a9503de37b804e81e31dcc5bc40df87524e5420d841d09fe05cc89e40d387d60c72068ca990fce268c4ac938b0d1102ae2e781790132404c0db8313004f009c00440998ebe0922013cd6102f2159c2e7802700f204140bd80ab0d0603441458807013103460a18a1700b619946b085cf156a013c73980f11346291c4f98551144d02aeae290131c65009e0bc85cf01a6037c80981b702f6121c71c822d061900260bc8d611046159c2e78d5f0b8e171424395db0012034c0d5807d2026589c994979903d500260278d5f104601e42e785c70b8a121caed847102f235842b3800905e2020480981b11c66006c08b83390652135c12c881f087e1d9c3f089a3135225644b486890d5a2a9a004cd5f00f2173c2e385c5090e576c013805b0eb2285c1258fc501e202ac06886fd0012135c642843f0235034e01380f701be171c7e295db00321bf406981ab03be0b3411740f7890e302c00c8e3881e30b7c1d58b6681bf206473482cd17860a3c1238682813305e46b0875916ea167441185a11012567c21f845900b60ea49ca8a17043203c404c824b166a046a04cc179049216842ce84590eb2358410c80f110120a0c143827d272a567c4118b75004e037c04c8a4481e31a0412095db0b8d026604c8a1708b203c45c680f7051e171c2e2949f1f8a12c40698238851f39a440e881928ca2f0c3414249805a368c2d081391011090673485cf2bfa1a0449d41d79f2a169208fc1c1042103ae36f879c81b7)) (q (ReplayFast.packedGroup 6 0x4240ff91290c8a36ac66d80cb0cfa038c69580770fad038e1b4923a81972e0ca29812d19261b4c06540ab801202ac12587e3135225a406bcffd0645032e0f186c4815f1f8c4d089311706268c46384af23ee2fc425c877f020e0bfc3ec82dd05c628b41f98d7d0b6902ae06a8f6b03d61672045c10303d616942ce807f01a901ee2d28f950429011e7cb8210806f041c66140359ed607aa00fcf6b03ad006e0f585a4801308b4027800907520f34809863704fe006c040822f2872007c41187e71346256401a866b032e00dc5408dbf0b4900de3ac85750fce26b442589a912d2268c4ac89a11532291452c8a9f21e647441f28a9d0cf22a6cac08ccd096a33fc1768836806b00248098637003650e453f8009009e007c1e687590aea009e522865f145d007e00490130c6e013c00d943907a60f3411687e313422e0c00f803105b200da00fc22d009e00248098637003650e43f183cd020a006c01a83650cd600248098637287208bc040827f07aa0f3401880270b4a1d4c09781eb042204d494e8dab1b3a038c19a820d003d00d600490130c6e006c027943907a60f3411689f1006a00c414280378e9218dc0d98211042a36ac0b2937d277d00d600483cd13e2404c31b801b009e50e41168035041628f45298a8d05ca15d489740358012404c31b801b009e020413f83cd045a00c401385a50ea604bc10886450fc627c4ab4401b8012404c13f804f045a0bc400d80350eb2208c023817904b200dc36187e3135225a418040478012404c31b804708be105c027822d001200d413f88230fce01ec3ac83cd27161f9c4d089311352263c4d1896f13be2a6454f8a45153a29fc69f876f23a215d444681830aee0bb41c288651076137c383407b809e00241d490130c6e09fc01a8823153e011c22f875909fe08b41788417135a212c20d82c71d4e10744d08a9d13be2a6453f91d102e615d4b9d888c808f002401a8823202618dc13f804f045a03542fd8681061100d60238009202600d41e6804f045a1f8c4d08b8302f20b62023c009202600d422f8637079a013c11685a5051a06cc0e495c50cfa0a243f140358012006c01a8047006e08b4027901304fe1f8c27f83cd0752012c03c403787aa0f34340867f2d0602cc01b955680f326844d68b831096106c20e8a9d154a3024409881113be2a6452b817307062152023c009079a00d4116804f0fc616a41d48047009758ac5524047934226b45c1884b08361074552881310222f6c87082970ca900d60049013079a013c11680d505e6009e31b80110516168200dc00920260f34027822d004e00241e6801b104608b402783a9202609fc01a87f509fe28bc54f87e7135a212c4d08b031346237c4ac86fb0836107416082c714b2277c54c8a450f5e05cc91c82e510aa023c1c68185015d00d600d88230eb20024809827f079a013c116803502f228bc5228af914fe0b947c288d2806b1d6427f83a90fea1f9c4d6884b13422c0c4d188df12b2106c54f82c714b22a645178a4501a24e2c221825705ca31f200dc01b00621ed437d8009079a0ea4027822d006a2a944f89495134626844d688df17062c0c4258e4117b61ebc5178a450c9e431c74b82e51b6a4e24023803f9d622bb201ac01b0062002480983cd0c6e0ea4027822d0366084410a816501de08e411d94db0fc5006e00483cd2026013c116801b004f05e408d401b80120f34027822d057608b40278009079a404c31b827f003600c43a9840f07a60044193867d04ba12442d2812f03d6116c1088201027e06fc9f882d11621006e06a87e313422e0c18d801180961682004c04f045a00d4004801b010222d42ee8199062622740cb8ed9007e1d6441180271b4618e431b88030b4619e421f84590022032c37e82192bf900463f389a1160611843f389a9108e27741d2817728a603948e18011155627fc7a08206807f006c01a889d001202040cc83131db2177445a804f045a0ca401381cb1b4618e431b80310362168c10784590cf200fcbb99557052204442e5815903f500fe3f389a117062c0c1668c288037002401a80271b4618dc3ab880300f65e8c33c801b007e208c0b18079296209ec055808b026e165426a408ba312151c04540ab8ace4a5c045c7a10e2d00fe116804f004e002403d8da30fc226845c189a311e6200c34086390396186401a803f14fe2a942ba8649050e17f43b384d90e2e09eca58407b804e1d5c6d18325039a0022013c0092e8e020c40487191bda013c14785a4801300d4027822d00f6208c12380090102177418885a2801301ec1238823009e0c6403d8247104600d40048da30c6e166c2cb80ab0922009c04540ab90465e8c00d817a801301ec1238823006a202406b80090155035e03d8809048e022c06b82e885df2aac4ff887d19b10ba638c804f00f61244411822d0fce26a44c78169953a2a6c4fe96a5153d035e404849110460d8c64d80d70ebe4b0421d81690a4225e2045c07b009e28bc411822d0922016c9708b5d0eb21f9c4d189ab10fe29fc4ef8a9b153e3e140c88e3505d2022a03dc035009e08b403d8081116a177444e923f048e3b640cb831d0396368c0d885a3087e116419482ef2ee62dc419342ef84160bba194c3e1230627c218ec07b2e4600d2105cba1059901ee01a807b048e082c0e58da3063a) (ReplayFast.packedGroup 6 0x208c3f089a11262268c00f8959142e1d6453f8a59153e15d473b8b01011a2a6c01b8a2f0cf2100c19b81e9059d00de3ac8575006b0b74897401f8c8a0024125800b0fc226a44b489a10eb229fc52c8575003e560454d876708f22cfc9e381a9145d007e004800b142e2a6412588230fc2268c3ac8a7f0aea3844323864b12b22a7c80f864512de0e0400f83e101ce50f440f8a9d0ece2d3a00fc00b10462a7c322800904961f844d6884b13422c0c4d18959142e007c01a8679278e0b3c33e867b0d7e0f5a01ac75914fe092c50b8a2f05ba33fa00fc75914fe191c325864513be1eac06f8a2f19921afc9e3400b954a013c004800b003e002412587e31346002c4d08b8311be072c00480350096204a01ac645142e291410283e92e35002e552800b009d004630c8da3100e17fc12882d4801700d400880090496002c01b8ba10c8a05e49ca85cf1026203c77883e1073e25840ca821b1276122c2a28251189a098ca434037801600d40bc93950b9e0044004824b1abe1f844d48969006e00c43a0824904a200fc4c8937c807f09440bc936b0cfe4c0410c4037953659b454e403580220024125800b093e1f8c4d189a117060b345c182870546203449888f314fe285c60485751bd638445e98865120200d433c8579153500d61518381153a0e8c185867d090219ec01e8bb48023002c00481cb007e010c00885cf10c600d42d040118016002412580110fc626845c180368087177413c85a1272a01fc0d5403f839600c43a0803f101100de0e58813101e0f8401b83a31d961d04442803f80ee4e5201bc67904ed00460e580090c8a081408181ab079e4e5422f829880172a9402780090016004400fc24b006e092cb8f8a45142e012c1d587e11346237c1c785f91d09004602780090496004400581cb003e191401bd20b1489002e0058aa4805f19f4045400b809e002c02380110012092c01785d3006e1f844d08b830d02204c37683e1100e21ea01bc5d30c8a19343278eb300f22a6450b8a2f15361f8416e80971346268475b888d10ca067475f402f8012092c00580310e82011c00887e313422e0c01788130d020f84442939509fe19fc01e824b0fc626845c1881307c212e44d5887f1346231c2d48a9914b2285c4ef8ef11856302433c81ed15360cdc6aa879f038e21946cd887508ee02841708925107100be004824b0fc626845818b831352242c4d188c7001600c43da86fb008e00443228a590c9a193c54c8a1713be00dc18b867903da19fc3408a9b0b9a478c238802f23362d046cd879126d6461c021839d1496444201bca172dfa28bc04782dd07de068c835803f2711002e027800b001200441258075006d01e62e285c7092619f4bb940758ba61f845f889a107462e0c4098ef107c2096a01bc00b0012092c00887e313422e0c409880f07c23bc41d19487006e0cac33e961d0cf60594b19803b0662088c07c400b8012092c02380110c8a1f844d08b83160601e46d186390226002cb7e8075011a4832005c08b07461a0c408843b07c2173480580b50015022e195867b07fe100405993e480eb277c1258a590fc226845818b831352242c50b864f0c9a191401896fd145e01d43da808d034603142e6847108d901e6322801100f2174c2bf8eb31ffa0c9a03cc0471532002450b8a9d04961f844d189590f5225bc463864f0c9a19141c0801113be022c2d2843f0d12470c38c8725033a20241d4935d00f220341f880e715d21c2426f88368117277c12587e113422e0c4d489691346231c54e8a171532016c8888075062e022c1d18a9b102232e48f183e1002a461a045c32b13ae4fec2e6407584961f844d188c7142e2a6488889a116062e0c19396fd145e1aa416e81a320d6023c758828103b5011e55280110012072c00f81c3037e01d4023804e80eb072c12a803104721d040d99396808f004400481cb003e19140df824b0fc626845c1880f10260f8401bc3a327fa3bc200fc047040a08442e9801e80232a940278011006e002412587e313422e0c02582cc802301d40088aa480eb072c01b803100121d044048d9f234216942ce828d01aa06e467b4011809e00dc0e5801101aa00c4004824b0fc6268c4d08959170601d42d2843f1f2a07ac10881650c8a182466d94791c82204c2a68ca32b4e3d14956868c80eb002412581cb0022166403f87550396285c52282df107900de552804f006e072c6d183cf0c3200241258260806f00c400480370e8220249ca83d1009e01dc10b8aa504961f8c4d08b8300ee0b3414383e10ece1a0433f80750b42169406a8f950a3a5b8c33c82550736126caab8553045101d6340807501aa04cc7b592291f8a16740b68f950a3a5b8c33c82552da501de0d980b1042900de0278aa50012092c3f189a1170626a44b48077042e0a1c166876707c2022c2d085a501aa10fc7ca80c1006e1a64404939508b61474191867d021e4bfc19b81ef0d82560a01bc00904961f8c4d08b83059a0a1c40689a312b200dc6a8868d0d121c6440483a9015e0be467f8a548117002412587e3135225a406b800904961f8c4d08b8300ee0b341f089a912d23dac04583a107a249847e2961d2b720c8a045c24b0fc6268458185c080ef002412587e3134200c4045875503564e5405585a10b4a03547ca81eb2726147410881350732)))) (q (q (q (ReplayFast.packedGroup 6 0x29b43f9808b00ba092c50b809d26f2268c4d082e11726231c4b78b8310220f841f882b510b621944308949008614e422380690c56249a02ec0072f8629b41e687df134626845c988f5170620441f083ef074228bc08182a100ba0d940c6408b94fe194c32880072f8629b43c09083101a2194447808b0496285c04e9379134626b41708b93118e212c29c905b00ce0bdc35a408b81163104475408b879a29fc00397c314da1fcc031811500ba1f7c89789a31726416c19c818c80c75f0c53689450fbe44bc4d189591726329c42a862b0e4e54bc031868a80af071402b40138ade004c0d080b501f6162c876850b011502d622484410115002e119856f08f2002c45686b10c963aba00ac0ad002902ce04780370f522152047c56f0c3e5b42043d0f5150501e62b787e513422e0c60489a3172600dc3f289a107ca2e0c5ed8811135a212c4d189590f02420c897886515d20bb441d85b3088e106ca80868904de2152011c3ab1339008637287da803f1dd43f189a112622dac4d6884b1352211c4c789a317260b24047801f10c2223c48b807900460eb4010842304e605d41038087018e1aac66e407990aa02bc03c8d72815f41747d140ab8fc626b442589a1126226a44c789a31726089c3e080470ab2416c48b8151053e2182050c3cd2c990266210826d0839023e1d78423023a0484671407f90c201fc011803e81170b1442a401f82a2007c2104047844e011a03fcae910c220e444a8ca480f314442898cd680eb2df46b982c7034d00261e690bb061a0dbc004403f922e00fa031c3391931018661084790f6d011e7d187c0807f225401040378ade3b3a010c559227a1f0a00fc64b028a3ef2008cbb90541002e22084df08e6219a004c2652d02400a003c04f000e19cc003800900221d6450b80370016208c010824b2e3e29141d587931da6016c2ba8b7714fd002e0038673006e0024008801f142e1d64125971f148a296454d8a9d07561f844d189a9135a23d446388df1d6225a4425857d18fe002c119823515d220dc0bf96050d6d00de0038673006d00f654f89fd269240f201bc0070022208c01b80210ce2002450b8a9f153638d454e89fd189641944d48a2f12d22c3c0e382b724ca07cc07c4037800e19cc0048007049600443388a9b142e29644118a9f0fc226a44b4898f1c6a2a74b0295810e7a1c7c68981c708e211d433b80372a1e19d4201810c806f19dc4118a9f0d0a07dc33a803d02620bf40ea8a2e8023004400f8aa50012001c12587e113422e0c33996548023004400380310e9a007c004824b006e00fc23186dd06ae0a4c33a8677008e1f8c4d189a1118e2e0c581813b1b462f544038a7f04f603e46ea83a507c24364b1990e7066658da023cb7702f22d8449f856880870b8443b403f803e002412580070fc226a44d08969170619cc54d8aa5153a0e8cac08dc51982321c3228d34806f004400380310e9a007c004824b039620241d4939508ca20f42d282dd00b6331c3f181970cea19dc4d0816b05ae2e0c36f8645029a018451e401f8ce2001a008c009142d002e07a9704800f013c54c8037062e007c004824b0022002c50b8759000e1bec00787e1135a212c4d489691346237c463971f148a2a6c54f89250756255463f8eb11dee4d8c0ce857d1d7e20dc459889f2c26076407a8a9520c5001e2c08a170eb25c7c5228a9d15361f844d189a9118e25bc75888f512d231fc2be819d1046001c01f8a9f01a24e2c47e849f1fda392a01bc01100124adc125800b142e1d642c08a45145e1fd41d58b6717521f840ce89a3134226b446f88f51d622c0c4258ceb0afa20cc18f8c8301e621bc0619728803f19e400480110016007c3618043006e2a62021c823001500de3548a170eb2092c3f180270afa15ec4d188c713422c0c5228a9d0f5e2a7c4aa83ab047e43240ed401f94fe0024008800b0eb215d4b0b4011809e002c008801f046e05e49ca85cf104609f404c401f9532007c004824b0022002c411803700861f844d48969007d010e2e986810dda18dc8d08abc806f002c411800904961f8400f89a912d2004401b803f08061a040f6867f06620cdc07c81e5026239a416d93c6807f4e2c18040378016208c004824b003e285c52c87e11346268458189a912d21d6454f88c712b2407c51789df15360b7417d80f11d6200dc47a803f07da024cb97403f8afa21940e98ebf00c6444200fca990016004436186790012002c50b824b1046004400f85d301a210fc755867b1c09007e52c8759070253bc54f87e11346256401b87e11346231c492896f153a03449c589df11ea47442be819d16f60ef40318b668023013c00f800b0012285c125803f0fc6268449889a912d2268c47988230eb229fc54f85751cee16c4708808d00862a6c5b5847b1f0a0b745178403066e071c0c9960520c600449d7877510d207c44ef40438eb229fc2ba849f10461aa433c87e3134638444d089310b622a7c068938b225e3e2c2bb82e31cf900fe004824b0016208c54f86450fc626b442589a912d2268c50b8759153229fc32585751c2200fc54d8f8505ba0b8c51793c70ece54c435688330af23bdcbb083bd112900fe53f8959142e196c01f82dd0cf228bc33e867b059e100c486961c807f3e143ac401f803e013a01bc72f196d007e004824b0016) (ReplayFast.packedGroup 6 0xbe536824b0fc6268c5c98037142e023c2b78e1113422e0c60489ad109626a44b488c712b21914326864914fe00bc54d91e302962ba448d88548033013c55280110ce6008c0038031005601041ae8a6d0ade0d7c19c89fd1532277c0c487df134626843348931087e0a9c37580190c7a158c53f8d9109a101060088673000e008c3f189a3172600c4008874114da15bc4d08b83181226b442588df153200dc0208a450096204c69c83e517b6010c2c584470cf22a6c8f18765225d010e30c861f0be220241d4841b0722295c1094041804615bc3f1802b006200443a083cd24861864635805b061e42ec1b18ed900da077a015c0110ce6008c00380410056013c37b87e314da15bc7688a2e8083013c0a18a6d145e285c2b780a68057013c5228aa500ba2a9401880110e82490c30c8023000e19343278a6d153228bc2b783470cf22a6c3f08097134621945c9806b11e9008e0088673009e2a9400880430056012c03480431532001c01880110056291433c8a9b0e821f7c8fb89a31342231c46f8b831a7201041258023142d01068fb864500ae073c0e28807005a010419c835d061a06dc4fe4041838a073c01688070fbe26845c191e3135a212c4d5887f135225a44d188df172625648fb83d9009244bc9bc97c3211e01040a7814902a6277c1ca8421019208ec15e930b1d89012617682eb0091015e02b959e80931f6430c818d00e60d944ef402b816200ac0e28076805716f49ca83a1074a1004128803b005a07040e7802a80872a9402180070092092c3f189a116062e0c5368a2f1536285c1f791e3181a0f1c8474049808600c40088049000e29b44f8806280d71f640514063945e291454d834705ca1f7c04b89a126f22e0c58183fd211d01263a080b1079a490c1d281cf038a477a021c6790023013c55287df008600444d08b830ce25952021c043154900562b78b930029010e024806900c601ac0088a9d07462a6c02189c717c61f8c314824b014227f2021c56f21ea30241438fcf23c60f844328ae900de092c50b87e313462e4c4b788f5011e0ad4021883909be1c04134870880df15bc1c0831700621d3417880a124862ee44fe861913be2fb43148ed318d6017c4d4885f12d23e62031c063153901ae54e8aa500c60044035867100de092c3f189a1170601e4a3c8645296600c4008874d055a1b7c33880790cee19d41bc96db02ae07e4100815d0fae0b4c6c5802d038a202203cc6770cea0de40ff807905ae06fc1ff941e80f3201c14d406f806200443388007043e0de403780790c8a06fca3c89c717c61f8c19c8bed03ca0cca03cc379043e19dc3a685cd0b8e02fc36e8021095a0acc3538307037a0aa4404406f879a0a6a035c069002219c4035824b0fc626845c18f110fc6268c4d08b83135225a450b8a9b21ea478c0aa8a7f26f20b842bc8cc080d7018c008867100d6310cb29406b80d200c4008874d000e02849218619039e0714165802d019e2fb40de87e321761c444d189a100b60f845c98b83199e021a031caa5009228bc54d83471742321a024c6710023013c0088aa4808301bc11081be802b23cc2c680411f8d00463ef8a9900c6005454e89a11706371454d806913422e0c407877f0972356c615881307c21d9c4d18b9312b2001c5178049009600440598a1680d3001c53640638fbe26845c180151e22005468b801500ba2a743b3877f0f0201248fb83e104d6012a024c0072f8629fc3ef8317000e29b401889a3134223d45c189311c9e28944098eeb1f0629141f0808d009211c41988d7d1946030415080f880bb28bc5f28ef0802b001c02e864d0c92193c54e8a6d14fe15bc0318a9b07460c9c4d287df134626a44d088f512d22e0c35790f52caa478c0e3818707c2461c19b80110029018e02e864914fe001c54e86450062018c4d28a2f0fbe26845c18d3900d1018e536856f1532192453f864f0c9a19143da880d0f02420c420886510de245c4818063145e0d1c053806a80c72a6453687df00c60d745eb816113f9018e4d18b93006e26b442589590ade01e40318a4510aa038430f8afd13bd01ae3548a6d068e1f8c1a3856f134626a44d589ad12b22e4c47a89b1218a242c4258b39088e137c433848310da3124035950100c643049f7408b990e28c2037d263015a071cb9085cc80d300bc52240638e4e3264345405d800e2a7402e85a900c62a6c19391a907c2012c1f983f100221954125853b2c9e1f82031c05d000e29b454e803100c6092c50b87e31346268446388df170601a4522804b004634e2034c9a11706092c322806910220fbc0178a2e80d316a4322877f0f0219540a4815314da26844d58b0310fe5bf407089df16620322031c5a9153a19140318a4500d228bc4d283470efe1e0432a81531d2e236c4d687de80d319f414e40638cfa01bc1e687550206400a02eca9d1532001cbe18a7f0ca2194c02e8a9b07461f7c2f1912f134a268c4d489a112b225bc4b48b830d5e43d469c91e3030e3f6409e9187116224e4121405d94fe001c536805d0d2601740258a4515322e1c53f86530ca2001c536878121062194034809d00c6268c4d68b931096416a034c35f01ee04944ef4063928a29fc0038a6d0fe602749bc89ad05da0bac425883b00c6111c809892709fe18aa02eca7f0ca6194400397c31532)) (q (ReplayFast.packedGroup 6 0x26e33b8100813307440ee802c812f174c684409598723cd402d8619211101c6007803e807b00f40274007800e01c2047c007043902260038088801b001c006408d800e067a043c00702b50216003934080ff001c5fc4079800e385a03ac00728dd01be0038d9680db001c89b406b800e27aa034c00714f1019e0038a6480cb001c5454063800e0f72030c007155d01760038a0880af001c52840558fc22fc468c89a30bde5c1a026c1dd00ed012e0df80498382057a019c7e113422e0c4d48969245e268c83f8959176e011c4d6884b006643841f990e91c060262019cc15245e17dc01983c3117e0a5463d40478e721fe4138868a8087231c47a8def04cd01061e18c72807b001c01e87b5010900e60038038807f001c042403d807a2a7c01a8c79001e025201ec007006a353c56340399346268447a908505ba015201bc7330c42346201ac00701b9004e0e88012805f1b4c6af848f16e2027c0f381be805724c45c185750c9244cc5e984c309721e1a014cc0921063d746ad40278be61c1a011c1270d1647ec1388f42803f019c4ea4019800e2a8a00bc7df13aa268a005c00b1455004e0df811f040a042401d4011948e29046388a3e801315bc6fd4007809e004441180170012004450b835300261d64003801914da2a6c54f87e3134626a45c9896f131e25a404797bd00221d640038a6d0ade002450b83531da64d8c3b4873d161e5c7c17182e108060ad46308855049e1c2200cc0090022285c3ac800714da28bc2b78034802f19c4009c04f153201a4004824b0022285c3ac802b0fc6268c4ac856f153e407c3f189a31726023c4ac8e11225e0b8c814858e80130024027400b94e227dc12690648013002433987df000e00440048019001600844118017003e1d644d189a9134226ac5c9898f121625a40348a9d153629144fe8a9f02d20d7416487691a262c3c39087c1038e14bc93189df0026011c30f83af01e601940b9812880430d8c0dd823124c65422005c7df00d2268c4d08931135225a44c789ab000e00444058a430012006400b801f0eb22a7453f8a9b148a2dac47a82ed004227f40058823153627f41ae8a9d153e05a43b482c9161e1c840554021802e004452289a3000e202c5218759153a2a6c47a82eb14fe268449889a912d20c5c0fb80212b022964957877d08f2192c8c386b0802f004400383cd0806005c7f78bfb014a033c388804d055e239c19b4019801219cc3ef801900221d64034856f1346005600a8a2e8033007c008875900d215bc00c8009079a208c56c87e318d626a402d8969217606eca87401f8ce2002200cc01100121d6441180690ade187c30d8a9f153a28bc1a387e3134626a44b789b1131e25a43388e352c0a1cf47698855218a0b944578c612a4100569388a4480132a6403480110eb215bc00a800900321f7c4d18b930b1a016c4d48969131e268405b82f1003e19e412c8029199a20145a6401f80221d642b7802f148a0f940078a9f1726162c223858d006e24c447986fb14fe19e454d8b6f1f0a50fc176883b1226138c2fe86030c96046401f4015803200bc0088009001e0bc43ac80690ade1f7c30f861b134626a44d089ad153e29144c7896907ca212c00a867904b200a454d8ccd191e414c4028afb032e113467288f52c4e0bb45f68022802b0044004800f0eb201a454f80190fbe26b4425802f148a15bc4d083e5126226a44b4890b131e268c5c989590c36187c1788a7f0cf22a6c0308b6f1f0a0bb400f833906be228c4668893122e225400a8d56803f008c344868d0e6202bc9f7801f1d41008e223902910660b1c1d68147007d006600c80110eb2001c536856f004d006654c80690022002400787590ade00641e689dd12be008c05c8679103e0f843ef8d3b134626a44d68b93108e212c2c6805b2176065c02d830f067215bc517803d07b253a489789df05ce019401c402380d20044004800f0eb215bc00c8a9f145e29fc3ef89a3135226845c989691262026c33c8a9b05f62dbc897806b10c90066034800900220f344ee895f001e1bec3ac880b0c32187c30d9243153e28bc38c83470fbe268c4d089ad12b22c0c425801914fe02e440f95e707c20f6412b90c5205100664d6884b134224c44d489691216263c4d18b9312b20d1c2b7809b0aee1e9489e87c300321e2c030807e80330d1c1f58778801300440038009005e208c54c8a9d14da1f7c4d18b931352263c4ac89a1148a1d642b783e505e24e2c6388037153e327c01184470eda0062017c011000e0f342018017054100260088823001100ae411801080132a6454e80110eb201a42b78027000e00443ac8a9f00d215bc3ef89a312b2327c22391d1032e2e4c01b90bb00b6163451786190c3e43140859243222a00244fe40238f7a1d6401b856f05e23364163802314061a2c0cb93ef2ab2187c5964023a3a244bc64f81a705da111c654401987ca47441628893122e00562ac80748023013c5528011000e008c01580190ce6092c3f189a11706268c4638b9314da285c54c8c090ade384404780411de616342c590290d2e111c4928c7f10765c7c443802f0029010650b824b0fc626845c189a311be01041f48ceb0be2393a020ca6d04961f8c4d18b93006e285c04789a11706231c4ac8a45005e19e454d879f107206941dd85890d19) (ReplayFast.packedGroup 6 0x268c048859c800316a403e858103ee008400994950152268c4d08d1917060004553857100af022c5544001976e1fe409389590d16011c8fd8045107e00040c188f48027001c03e80631bba06fc3ef80af134615c45549491014100363da807d03ee0084003800d0026525405489a3134234645db8b830c42188c3fc8057154e2ac47e78c0923c6464a02bc057153501f603e87b5007d01f69828035001e2a7a03cc35f00650136019809880572a0c0158aba801b018c34081ed0cfe003419880ab040500b6003802101060134058807d005a0e8403c81d12f39004e041804d016201f401690fd0025026654086491aa102165388a7b03fa29ca03dc1830089018641c804501a6095a02ec085013201ea010c03f0032001c01a800f0112017401087ef0eb203043f189a300c22754536406180ba19c454d805d06ae001c0108035001e02240308a2f13fa29fc3378a58801b033400640b385860032056c8f7001902aeb41800c814f1244006408f95ca0032043d5c50019011602293ee810b062c0064083ac1e0032040c117001901f61e5800c80f3020c0064077861a0032037c045034d01b6189800c80d70c540064069861e0032032c1ad0019018e1b1800c80c3003401a8759000e017415c80c1011d017600c8007006a003c0448759260a017407b807880bb003401a800f260a001c044805d0fde37fc1d4923f032e2a640918a9c80bb0034056889c807b4c1401e405997062a0c5388ab30ada2f4c3a24021801a0dbc010401d954e2aa41e0801c80932a14541801d982a0aaa00bc7f7024e001c1c0868923f6011c012885d122a22dc1f78c2b134a10bc12b87810cc1004600380b100220e9487e83a117ba1c540af4015800e02c42de8011000e02c41d083e1080247dc01d86450091004600687df13462edc00383a9079655acbf1861900ed001e0068007067200d43ac801117da02a402e80171aa6593409c83a900c60a0c00e867302de016400a951300d100560068d532c9a04e48bd806d037601bc36f80eb002a119a02cd48b0019005e02e801700b10176008800706be01aa00bc035001e1272008c035000e0184008875900ba029c06080168023001c03087ef002219c40404061801a00440038339004306ec229401180220084003805d00b3311c0324021800e004401080a7006a003c043805d04561d62010c00d000e004401a800f010e1fbc02e80ad1169004605580350eb201f400880590fbe268c5c98bb700ca008202cc00d00fa19ac45a805900da02148d0812a802301f401a8759001e01843ef89a3172600440104061801a00d4007866b116a065c1d4825320a23334030407d80fa1f7c4d18bb700ca006203ec019001a00d4007825300fa1d6401ec03d0fbd02be006905124363332056c3a920a101fe1af807e8043008403040ab8dee001a053c35d13ed01761ae805c80b30164006409b891e070c6484007800e0062008d30512b22edc3fc83b10021025601483c10139024e2478efd22d5023600681e906c6059a03cc03d0fc5001e0038035048a238a034c23d1499019e2b987e0800f001c01f4065948a2a7cbc38a98800f001c00c4021811a019a00ac00d03762c246a9964d06c6473c0368139066200b497c82d30f3615841044007806a003c0038015006a1d643f089a3135226844d68bb712d224c44258a9b13be291432b8d410762188c0348a9d14fe325411a8b6b10c100560038079006a003c3ac87e1134626a44d68bb712d2212c54d8065002a008452289df1a8218843118a9d13fa296432b83b10e565124119806910ad00860068b090041005601a87590fc2268c5228d41176e188c54e87f5145e005432b872b05ca02ea032c75900ca291412f8a6c800f00340608079006a1d643f089a30136024c00380948137087c0064081801a0d9433588b5010206d4042917d0b4a117497f4097802e276204aca7f0aea0052049c0350eb2023e00b8a6c80f300d4007846f0fc100f64d18bb7007901a61f391be80cb00345728b7680af00cc552404585e20036006803e808714dc001403d8fee00e630e8a6c803f07546e3832101262a52006c00d0496013a00ec1e1035d0036027800d0ce200f2006c035142e003c3ac803d003a1f8c4d1801f008a003451782dd0e75007e3ac80650aea00e200ec019006a285c3ac801d0fc6268c00f8a6c803b00d450b800f0eb21604057801d153a1f8c4d189a9134225a45818a9b176e28bc16e966f1a063254394872b012e374402181d51b8e0c843bd8508803b015c01e8035001e02bc0768a170dbe01a400e87e31346231c5178677054a33d2034c03d006a285c00787590b9e2ddc5ba86cb077e3dac3ae808f012a0bd403c8068812f3d8c4d18bb7118e59bc6818a2f05ba063c47a88712e5205f202bc01900ae00d450b8759012e28bc16e83bf044a29b204bc03d06ae174c04b845d013501a634d8d8880af00d450b800f0eb200f404480ad015602cc02b805d07560b7c314803916ce15bc02d80690ba62ddc05340b3806a003c057c08901b102ae0568035001e022450b87590c7a1f8c4d188c7017a015c1d582df05fe458402d80690ba6029e73582be808b268c0228a44814b00a404e40a38802442a00fcb93003e42da050cbb712de1fdc38086190561027e5418cb91509027664a91b710a9))) (q (q (ReplayFast.packedGroup 5 0x3c3ac81f70042001c4ec8a750b7229bc5388cc506be00dc63b8ccb134626a44d0862312b22edc4c789692ec22c0c3fc8047191e0ea442a8839008a21840c18141111a007c4af80090f8e28aa001c00103ee0084001930500221ed4042807f001a1f840338d1919960f0c1e089a3134218940228959176e060c2c1888c8023000c982800103ee008401180110fbe41444d189a913422f8c4ac8bb712de25a45c180fd0096049c30e86250782009448a8015003a00ac3448447199a05bc06d8181008900565218015156100ae00193050002008c008905103ee1f7c4d1804b07822edc07e862513422e0c4d4896917c600740248033144a0162011c003260a00040fb80210152525468c89a3134225645c98bb717061fe4026804b024e160c4a58047002b333403d912e8023000c982800103ee008400380630146377401d87df20a2268c1d48bb701fa012c30c861d037e084410281f52d0207fc032806a800701d400080230df607dc3da804b00060054008400380421f7c4d189a912d223cc5db8b931342001c1c080090c3a42dc85c802b012e47f41e0858b0fee017c2888b3d004a20fc0028d0d11ea245444480030a7600b200ac0151549008e03a85a90df600040fb80210f6a008c0299495134626a45c98bb711e625a4025861d0ade42e43fb827513aa42dc79291fd00be14448aa807310b202dc47a8447030e2404173847f0d6228ca025c02100962762029c0230f6a00040fb802100c61f7c4d18b93176e025c02590b72172016c1d48068809729ec537807914e100b627180528047001c058801100c6028c2de804b007500060118759000201f40fb8021000e00b404480a9292a34644d189a9134218843118959176e25bc4b489310ff201544f08aa715022aa469f8b6b0782215c6e88a3080ab188c310868b008e01140c18181111a15d42f98f70805b01c4011c00100fa07dc01680550b02008405494951a32268c4d489a112b22edc4b48b830ff2049c02691fb008e1a2c022817f030622340118575013e2a32026caa700ae2ac2009cd190ff2049c2c08021008e1a24345801310b2011406a88fb000a127c228402d80621bec000807d03ee00843da802d00aa02a4a4a8d1913462684310862312b22edc5c1802b0ff201341e08ab1151a28f442c8575112e2cea02ac07d00c60c148288197075201da000c07d03ee00040388021000e02240548759292a34644d189a10c42188c4ac8bb712de2c0c51787f915362a6454e83c10d162424030400d95562a9c55881fd1551000603a807d001a000402a832700c602ba02ac02115622aa4a48824100a9004e68c87e10c32) (ReplayFast.packedGroup 4 0x148dd8689002e24e40cd91fb10aa243c0088a7f144a32d48418bd320da1c02008ca2f087e001c15386d10136123c04993f10d8a09ac2b0892c801b002c98290510fbe268c5db80fd12b225bc0fb8005824e4c1454e8aa5153246ec13891fb10aa011448780050302036a001c00b260a00840018bed1a3200343f089a3176e1fe4093895913422e0c54c89fd153a2a9449c80a4801b002c982802100062fb468c86190002001c33e80a70cf607fc00d40038006002c98287df20a2268c4d08bb7170603f43118a9d012a2a92001c001000e000c0fb800b000200bc0469305004252544d18959176e02a454c8d190d12143c009400b8cf20002001c0a70cfa19ec0ff805c800300d43ac80010042001c0018009260a02241a680670fc234641d489a3135218744ac898f001602040cb868b05dd00260388034800700d43ac80010042001c007930501120d3468c8039006a003c98280010042001c044834d0fc2268c5db87f9075226ac43f89a912d2211c4b787591a32188c31083c101fe020441c80af00d2065c4f089ff154e2aa4518805b1dea24240c88ae8800300040018009007a1d62004c0030eb21bec004856f0c3a001c1c087df2ad634ec4d183c307822e4c5db88f3216e1fdc2888025107e2454444907d0852010a004c0010006)) (q (ReplayFast.packedGroup 3 0x52540549051134626a44d68d19024e2edc4c7884b0c3a18844ec8a6f14ea29cc51583c1013a003416480e900a100360059305004200040028003000e1d648288089015234641e0949513462edc4ac861d14de0c0c44c8a7314ea4744515896f124601bc7698181004d001600080030eb2003c01e4001807e000c0008021000e003c9828089292a268c4ac8bb70ff22a6454e83a92376065c33e806d0cf6021a001c03100164c1400187df20a2268c4d08bb7170603f409380050c4218741e08a7b14e600a442a4005804200345f6800b260a000400190510fbe268c5db80fd024e25644d08b03170625bc54e8aa51532) (q (ReplayFast.packedGroup 2 0x16cb4090b7074229c44ec8a2b14e651646e88041000614ac430800a801b00241d480350eb200e4ab54009800e00d40048089004202a40038001015a023c2d280b30c322f22005c09d192a441a002c6730001000e010817107da064420e83a900b602ca000c0190042001c00187590002001400593050112) (ReplayFast.packedGroup 1 0x9e000433880190042001c01a8005011202a4004875900021f944d189a9135626b45c98bb712d221fc425800d0166))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h105 h112 h113 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3184 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z4042,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1572,(R Z2300 u61 61)⟩,⟨⟨Z463,Z3439,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4125,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u3 3),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,(R Z1293 u58 58),(R u6 Z1909 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u1 Z798 1),Z3821,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,Z2117,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3291 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z991,Z4060,Z991,Z991⟩,(R (R u32 Z1612 32) u64 64),Z2337⟩,⟨⟨(R Z500 u3 3),Z3501,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1129 7),(R (R Z4144 u48 48) u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2580⟩,⟨⟨(R u6 Z648 6),Z3703,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1346 u59 59),(R u70 Z1947 70),Z2757⟩,⟨⟨Z858,Z3858,Z858,Z858⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4079,Z1022,Z1022⟩,Z1695,(R Z2379 u112 112)⟩,⟨⟨Z527,Z3555,Z527,Z527⟩,⟨(R u32 Z1172 32),Z4160,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1838,(R u113 Z2636 113)⟩,⟨⟨Z686,Z3737,Z686,Z686⟩,Z1379,(R u71 Z1988 71),Z2781⟩,⟨⟨(R Z894 u66 66),Z3880,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u32 Z1496 32),Z2205,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z431,Z3382,Z431,Z431⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1731,Z2424⟩,⟨⟨Z569,Z3593,Z569,Z569⟩,(R u57 Z1225 57),(R Z1874 u5 5),Z2687⟩,⟨⟨(R u71 Z723 71),Z3783,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,Z2043,Z2803⟩,⟨⟨Z926,Z4025,Z926,Z926⟩,Z1534,Z2269,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z4046,Z978,Z978⟩,Z1578,Z2306⟩,⟨⟨(R Z472 u66 66),Z3446,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z622,Z3654,Z622,Z622⟩,Z1307,(R u6 Z1918 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1442,Z2135,Z2830⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R Z3312 u96 96) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4065,Z995,Z995⟩,(R u1 Z1647 1),(R Z2351 u48 48)⟩,⟨⟨Z506,Z3510,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4148,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1825 u44 44) u52 52),Z2594⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,Z1354,Z1952,Z2761⟩,⟨⟨(R Z868 u2 2),Z3862,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1481,Z2170,Z2853⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3337,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4084,Z1032,Z1032⟩,Z1704,Z2394⟩,⟨⟨(R Z550 u44 44),Z3566,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u32 Z1181 32),Z4164,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1843,Z2675⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R u71 Z1999 71),Z2787⟩,⟨⟨Z900,Z3884,Z900,Z900⟩,Z1512,(R (R Z2220 u105 105) u123 123),(R u128 Z2893 128)⟩⟩,⟨⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1742 u66 66),(R Z2430 u112 112)⟩,⟨⟨Z577,Z3615,Z577,Z577⟩,(R u57 Z1232 57),Z1881,Z2691⟩,⟨⟨(R u71 Z730 71),Z3789,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R (R Z2062 u72 72) u112 112),Z2807⟩,⟨⟨Z933,Z4029,Z933,Z933⟩,(R u32 Z1538 32),(R Z2274 u112 112),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3233 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z982,Z4051,Z982,Z982⟩,(R Z1583 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1924 6),(R u113 Z2738 113)⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1452 u61 61),(R Z2142 u58 58),Z2835⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4070,Z999,Z999⟩,(R Z1661 u49 49),Z2362⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4152,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1967 7),Z2766⟩,⟨⟨Z876,Z3868,Z876,Z876⟩,(R u32 Z1485 32),(R (R Z2191 u44 44) u59 59),Z2857⟩⟩,⟨⟨⟨Z391,Z3353,Z391,Z391⟩,⟨Z1039,Z4088,Z1039,Z1039⟩,(R Z1715 u2 2),Z2399⟩,⟨⟨Z555,Z3572,Z555,Z555⟩,Z1196,Z1848,Z2679⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1387 32),(R u71 Z2004 71),Z2792⟩,⟨⟨Z907,Z4016,Z907,Z907⟩,Z1517,Z2252,(R u128 Z2900 128)⟩⟩,⟨⟨⟨Z448,Z3415,Z448,Z448⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z584,Z3620,Z584,Z584⟩,Z1269,Z1889,Z2695⟩,⟨⟨(R u32 Z745 32),Z3805,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1416,(R u57 Z2072 57),Z2811⟩,⟨⟨(R Z945 u67 67),Z4033,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u32 Z1543 32),Z2280,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z187,(R u128 Z3245 128),Z187,Z187⟩,⟨Z987,Z4056,Z987,Z987⟩,(R u32 Z1595 32),Z2329⟩,⟨⟨Z490,Z3495,Z490,Z490⟩,⟨(R u7 Z1122 7),(R (R Z4140 u48 48) u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1795 u67 67),(R u113 Z2573 113)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1327,(R u70 Z1940 70),Z2753⟩,⟨⟨Z847,Z3839,Z847,Z847⟩,Z1457,Z2158,Z2839⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4074,Z1003,Z1003⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R Z522 u67 67),Z3525,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1156 71),Z4156,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,(R u113 Z2623 113)⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u7 Z1974 7),Z2771⟩,⟨⟨Z884,Z3876,Z884,Z884⟩,Z1490,(R (R Z2195 u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3375,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1051 u69 69),(R (R Z4105 u48 48) u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,Z2419⟩,⟨⟨Z562,Z3578,Z562,Z562⟩,(R (R Z1214 u72 72) u96 96),Z1852,Z2683⟩,⟨⟨(R u71 Z714 71),Z3776,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R (R Z2033 u8 8) u48 48),Z2797⟩,⟨⟨(R Z919 u3 3),Z4021,(R Z919 u3 3),(R Z919 u3 3)⟩,(R Z1529 u96 96),Z2259,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z454,Z3432,Z454,Z454⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,(R Z1900 u69 69),Z2699⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3816,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R Z1423 u96 96),(R u57 Z2080 57),Z2817⟩,⟨⟨Z952,Z4038,Z952,Z952⟩,Z1550,Z2289,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3198 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z975 u52 52),Z4043,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1573,(R Z2301 u61 61)⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u70 Z1097 70),Z4126,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1771 u3 3),(R u113 Z2537 113)⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,(R Z1294 u58 58),(R u6 Z1912 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u1 Z800 1),Z3823,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1433,Z2122,Z2823⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3292 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z4061,Z992,Z992⟩,(R (R u32 Z1613 32) u64 64),Z2339⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨(R u7 Z1130 7),(R (R Z4145 u48 48) u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1820 u44 44) u52 52),Z2583⟩,⟨⟨(R u6 Z650 6),Z3706,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1347 u59 59),(R u70 Z1949 70),Z2758⟩,⟨⟨Z860,Z3859,Z860,Z860⟩,(R Z1478 u125 125),(R (R Z2167 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3331,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4080,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,(R Z2381 u112 112)⟩,⟨⟨Z528,Z3557,Z528,Z528⟩,⟨(R u32 Z1174 32),Z4161,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1839,Z2639⟩,⟨⟨(R u7 Z688 7),Z3739,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1380 32),(R u71 Z1991 71),Z2782⟩,⟨⟨(R Z895 u66 66),Z3881,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u32 Z1497 32),Z2214,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u6 Z1060 6),Z4110,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2425⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,(R u57 Z1226 57),(R Z1875 u5 5),Z2688⟩,⟨⟨(R u71 Z726 71),Z3784,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,Z2049,Z2804⟩,⟨⟨Z928,Z4026,Z928,Z928⟩,(R u32 Z1535 32),(R Z2270 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4047,Z979,Z979⟩,Z1579,Z2311⟩,⟨⟨(R Z473 u66 66),Z3456,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z625,Z3656,Z625,Z625⟩,Z1312,(R u6 Z1920 6),(R u113 Z2732 113)⟩,⟨⟨(R u65 Z821 65),Z3827,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1449,(R (R Z2138 u44 44) u58 58),Z2832⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4066,Z996,Z996⟩,(R u1 Z1649 1),(R Z2353 u48 48)⟩,⟨⟨Z507,Z3512,Z507,Z507⟩,⟨(R u71 Z1144 71),Z4149,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2613⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1356,Z1958,Z2762⟩,⟨⟨Z872,Z3863,Z872,Z872⟩,(R u32 Z1482 32),Z2181,Z2854⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3339,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1705,Z2395⟩,⟨⟨(R Z551 u44 44),Z3568,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1186 u8 8),Z4165,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1845,Z2676⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1384,(R u71 Z2000 71),Z2788⟩,⟨⟨Z902,Z3885,Z902,Z902⟩,Z1513,(R Z2221 u123 123),(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3390,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1743 u66 66),(R Z2431 u112 112)⟩,⟨⟨Z578,Z3616,Z578,Z578⟩,(R u57 Z1234 57),Z1883,Z2692⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R (R Z2063 u72 72) u112 112),Z2808⟩,⟨⟨Z935,Z4030,Z935,Z935⟩,(R u32 Z1539 32),(R Z2275 u112 112),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z984,Z4052,Z984,Z984⟩,(R Z1584 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z480,Z3488,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,(R u113 Z2568 113)⟩,⟨⟨(R Z631 u69 69),Z3665,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1925 6),(R u113 Z2739 113)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3833,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1453 u61 61),(R (R Z2143 u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3317,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1000,Z4071,Z1000,Z1000⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨Z516,Z3521,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4153,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1968 7),Z2767⟩,⟨⟨Z878,Z3873,Z878,Z878⟩,Z1486,(R Z2192 u44 44),Z2858⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3357,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4089,Z1041,Z1041⟩,(R Z1716 u2 2),Z2401⟩,⟨⟨Z556,Z3574,Z556,Z556⟩,Z1202,Z1849,Z2680⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1388 32),Z2005,Z2793⟩,⟨⟨Z911,Z4017,Z911,Z911⟩,Z1525,Z2253,(R u128 Z2902 128)⟩⟩,⟨⟨⟨Z450,Z3417,Z450,Z450⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z590,Z3623,Z590,Z590⟩,Z1271,Z1890,Z2696⟩,⟨⟨(R u32 Z751 32),Z3806,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1417,(R u57 Z2074 57),Z2812⟩,⟨⟨(R Z947 u67 67),Z4034,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u32 Z1544 32),Z2281,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u128 Z3246 128),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z988,Z4057,Z988,Z988⟩,(R (R u32 Z1609 32) u64 64),Z2334⟩,⟨⟨Z493,Z3496,Z493,Z493⟩,⟨(R u7 Z1124 7),(R (R Z4141 u48 48) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1796 u67 67),(R u113 Z2574 113)⟩,⟨⟨(R u6 Z642 6),Z3691,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1336,(R u70 Z1941 70),Z2754⟩,⟨⟨Z849,Z3840,Z849,Z849⟩,Z1462,Z2161,Z2840⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3321,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1004,Z4075,Z1004,Z1004⟩,(R u113 (R u65 Z1682 65) 113),(R Z2376 u112 112)⟩,⟨⟨(R Z524 u67 67),Z3531,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1158,Z4157,Z1158,Z1158⟩,Z1835,(R u113 Z2624 113)⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1376 32),(R u7 Z1976 7),Z2776⟩,⟨⟨Z886,Z3877,Z886,Z886⟩,(R u32 Z1492 32),(R Z2196 u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z421,Z3376,Z421,Z421⟩,⟨(R Z1053 u69 69),Z4106,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2420⟩,⟨⟨Z563,Z3579,Z563,Z563⟩,(R (R Z1215 u72 72) u96 96),Z1860,Z2684⟩,⟨⟨(R u71 Z717 71),Z3778,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1392 32),(R (R Z2035 u8 8) u48 48),Z2800⟩,⟨⟨(R Z921 u3 3),Z4022,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1530 u96 96),Z2263,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z457,Z3433,Z457,Z457⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1286,(R Z1901 u69 69),Z2700⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3817,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R Z1424 u96 96),(R u57 Z2081 57),Z2818⟩,⟨⟨Z954,Z4039,Z954,Z954⟩,Z1552,Z2291,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3199 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z976 u52 52),Z4044,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1575,(R Z2302 u61 61)⟩,⟨⟨(R Z468 u66 66),Z3443,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1099 70),Z4127,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2541⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,(R Z1295 u58 58),(R u6 Z1914 6),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3824,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1439,Z2124,Z2824⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u128 Z3295 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z993,Z4062,Z993,Z993⟩,Z1640,Z2346⟩,⟨⟨Z503,Z3508,Z503,Z503⟩,⟨Z1132,(R (R Z4146 u48 48) u112 112),Z1132,Z1132⟩,(R (R Z1823 u44 44) u52 52),Z2586⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1348 u59 59),(R u70 Z1950 70),Z2759⟩,⟨⟨Z863,Z3860,Z863,Z863⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2168 u105 105) u122 122),Z2849⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),(R (R Z4082 u48 48) u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1699,Z2382⟩,⟨⟨Z529,Z3563,Z529,Z529⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,Z1840,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3742,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1381 32),(R u71 Z1993 71),Z2783⟩,⟨⟨(R Z896 u66 66),Z3882,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1499,(R (R Z2217 u105 105) u123 123),(R u128 Z2887 128)⟩⟩,⟨⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2427⟩,⟨⟨Z575,Z3613,Z575,Z575⟩,(R u57 Z1229 57),(R Z1876 u5 5),Z2689⟩,⟨⟨(R u71 Z727 71),Z3786,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R (R Z2059 u72 72) u112 112),Z2805⟩,⟨⟨Z929,Z4027,Z929,Z929⟩,(R u32 Z1536 32),(R Z2271 u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z4048,Z980,Z980⟩,(R Z1581 u96 96),Z2317⟩,⟨⟨Z474,Z3465,Z474,Z474⟩,⟨Z1105,Z4131,Z1105,Z1105⟩,Z1778,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),(R u113 Z2733 113)⟩,⟨⟨(R u65 Z824 65),Z3828,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1450 u61 61),(R (R Z2140 u44 44) u58 58),Z2833⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z997,Z4067,Z997,Z997⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨Z510,Z3515,Z510,Z510⟩,⟨(R u71 Z1146 71),Z4150,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R u7 Z1962 7),Z2764⟩,⟨⟨Z873,Z3864,Z873,Z873⟩,(R u32 Z1483 32),Z2185,Z2855⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3341,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4086,Z1035,Z1035⟩,Z1707,Z2396⟩,⟨⟨(R Z552 u44 44),Z3569,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4166,Z1190,Z1190⟩,Z1846,Z2677⟩,⟨⟨(R u7 Z700 7),Z3752,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1385,(R u71 Z2002 71),Z2790⟩,⟨⟨Z903,Z3886,Z903,Z903⟩,Z1514,(R (R Z2222 u105 105) u123 123),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3403,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1071 6),(R (R Z4115 u48 48) u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u66 66),(R Z2432 u112 112)⟩,⟨⟨Z579,Z3617,Z579,Z579⟩,(R u57 Z1235 57),Z1884,Z2693⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,Z1411,(R u57 Z2067 57),Z2809⟩,⟨⟨Z939,Z4031,Z939,Z939⟩,(R u32 Z1540 32),Z2276,(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z3235 u61 61) u64 64),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z985,Z4053,Z985,Z985⟩,(R Z1585 u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z481,Z3489,Z481,Z481⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,(R u113 Z2570 113)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,(R Z1321 u122 122),(R u70 Z1935 70),(R u113 Z2745 113)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3835,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R Z1454 u61 61),Z2154,Z2837⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4072,Z1001,Z1001⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z519,Z3522,Z519,Z519⟩,⟨(R u71 Z1153 71),Z4154,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1373 u123 123),(R u7 Z1971 7),Z2768⟩,⟨⟨Z880,Z3874,Z880,Z880⟩,Z1487,(R (R Z2193 u44 44) u59 59),Z2859⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1045,Z4102,Z1045,Z1045⟩,(R Z1718 u2 2),(R Z2404 u48 48)⟩,⟨⟨Z557,Z3575,Z557,Z557⟩,(R (R Z1210 u72 72) u96 96),Z1850,Z2681⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,Z2011,Z2794⟩,⟨⟨Z913,Z4018,Z913,Z913⟩,Z1526,Z2257,(R u128 Z2903 128)⟩⟩,⟨⟨⟨Z451,Z3425,Z451,Z451⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z596,Z3629,Z596,Z596⟩,Z1274,Z1892,Z2697⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3810,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1421,(R u57 Z2076 57),Z2813⟩,⟨⟨(R Z950 u67 67),Z4036,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1547,Z2283,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u128 Z3247 128),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z989,Z4058,Z989,Z989⟩,(R (R u32 Z1610 32) u64 64),Z2335⟩,⟨⟨(R Z495 u3 3),Z3498,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1126 7),(R (R Z4142 u48 48) u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1798 u67 67),(R u113 Z2577 113)⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1344 u59 59),(R u70 Z1944 70),Z2755⟩,⟨⟨Z854,Z3841,Z854,Z854⟩,Z1468,(R (R Z2164 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨Z368,Z3325,Z368,Z368⟩,⟨Z1013,Z4076,Z1013,Z1013⟩,(R u113 (R u65 Z1685 65) 113),(R Z2377 u112 112)⟩,⟨⟨(R Z525 u67 67),Z3539,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,Z1836,(R u113 Z2632 113)⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1377,(R u7 Z1977 7),Z2777⟩,⟨⟨Z889,Z3878,Z889,Z889⟩,(R u32 Z1493 32),Z2201,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z424,Z3378,Z424,Z424⟩,⟨(R Z1055 u69 69),Z4107,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,Z2421⟩,⟨⟨Z567,Z3589,Z567,Z567⟩,(R u57 Z1220 57),Z1866,Z2685⟩,⟨⟨(R u71 Z720 71),Z3780,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1393 32),Z2038,Z2801⟩,⟨⟨(R Z924 u3 3),Z4023,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1531 u96 96),Z2264,Z3052⟩⟩,⟨⟨⟨Z459,Z3434,Z459,Z459⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,(R Z1291 u58 58),(R Z1904 u69 69),Z2703⟩,⟨⟨Z792,Z3818,Z792,Z792⟩,(R Z1426 u96 96),(R u57 Z2083 57),Z2819⟩,⟨⟨Z956,(R (R Z4040 u48 48) u112 112),Z956,Z956⟩,Z1553,(R Z2297 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z3200 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z977 u52 52),Z4045,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1576,Z2304⟩,⟨⟨(R Z469 u66 66),Z3445,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1100 70),Z4128,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2560⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,Z1306,(R u6 Z1915 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u1 Z806 1),Z3825,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,Z2126,Z2829⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3301 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4063,Z994,Z994⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z504,Z3509,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4147,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,(R u70 Z1951 70),Z2760⟩,⟨⟨(R Z866 u2 2),Z3861,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1480 u89 89) u125 125),(R Z2169 u122 122),Z2850⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1031,Z4083,Z1031,Z1031⟩,Z1701,Z2393⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,⟨(R u32 Z1178 32),Z4163,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1841,Z2674⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1382 32),(R u71 Z1997 71),Z2784⟩,⟨⟨Z898,Z3883,Z898,Z898⟩,Z1500,(R (R Z2219 u105 105) u123 123),(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1741 u66 66),(R Z2429 u112 112)⟩,⟨⟨Z576,Z3614,Z576,Z576⟩,(R u57 Z1231 57),Z1880,Z2690⟩,⟨⟨(R u71 Z729 71),Z3787,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R (R Z2061 u72 72) u112 112),Z2806⟩,⟨⟨Z931,Z4028,Z931,Z931⟩,(R u32 Z1537 32),(R Z2272 u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,Z4049,Z981,Z981⟩,(R Z1582 u96 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z477,Z3469,Z477,Z477⟩,⟨Z1110,(R (R Z4132 u48 48) u112 112),Z1110,Z1110⟩,Z1780,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1923 6),Z2736⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3829,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R Z1451 u61 61),(R (R Z2141 u44 44) u58 58),Z2834⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,(R (R Z4069 u48 48) u112 112),Z998,Z998⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4151,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1965 7),Z2765⟩,⟨⟨Z875,Z3866,Z875,Z875⟩,(R u32 Z1484 32),Z2188,Z2856⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4087,Z1037,Z1037⟩,Z1710,Z2398⟩,⟨⟨(R Z553 u44 44),Z3570,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,Z1847,Z2678⟩,⟨⟨(R u7 Z701 7),Z3754,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1386 32),(R u71 Z2003 71),Z2791⟩,⟨⟨Z905,Z4015,Z905,Z905⟩,Z1516,Z2251,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3412,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u66 66),(R Z2433 u112 112)⟩,⟨⟨Z580,Z3619,Z580,Z580⟩,Z1237,Z1886,Z2694⟩,⟨⟨(R u32 Z742 32),Z3803,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1415,(R u57 Z2070 57),Z2810⟩,⟨⟨Z942,Z4032,Z942,Z942⟩,(R u32 Z1541 32),Z2278,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z3236 u59 59) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z986,(R (R Z4055 u48 48) u112 112),Z986,Z986⟩,(R u32 Z1589 32),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z484,Z3491,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1794 u67 67),(R u113 Z2571 113)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1322,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z845,Z3837,Z845,Z845⟩,Z1456,Z2156,Z2838⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4073,Z1002,Z1002⟩,(R u113 (R u65 Z1676 65) 113),Z2372⟩,⟨⟨(R Z521 u67 67),Z3524,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1155 71),Z4155,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,(R u113 Z2621 113)⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1973 7),Z2770⟩,⟨⟨Z882,Z3875,Z882,Z882⟩,Z1488,(R (R Z2194 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z4103,Z1048,Z1048⟩,Z1720,(R Z2406 u48 48)⟩,⟨⟨Z561,Z3577,Z561,Z561⟩,(R (R Z1213 u72 72) u96 96),Z1851,Z2682⟩,⟨⟨Z709,Z3775,Z709,Z709⟩,Z1390,Z2023,Z2796⟩,⟨⟨Z916,Z4020,Z916,Z916⟩,(R Z1528 u96 96),Z2258,Z2908⟩⟩,⟨⟨⟨Z453,Z3427,Z453,Z453⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,Z1752,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,Z1275,Z1895,Z2698⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3811,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,(R Z1422 u96 96),(R u57 Z2078 57),Z2815⟩,⟨⟨Z951,Z4037,Z951,Z951⟩,Z1549,Z2287,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3263 u123 123) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z990,Z4059,Z990,Z990⟩,(R (R u32 Z1611 32) u64 64),Z2336⟩,⟨⟨(R Z496 u3 3),Z3500,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1127 7),(R (R Z4143 u48 48) u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2579⟩,⟨⟨(R u6 Z647 6),Z3701,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1345 u59 59),(R u70 Z1946 70),Z2756⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,(R (R Z1476 u89 89) u125 125),(R Z2165 u105 105),Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4078,Z1019,Z1019⟩,Z1693,(R Z2378 u112 112)⟩,⟨⟨(R Z526 u67 67),Z3550,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u32 Z1168 32),Z4159,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1837,(R u113 Z2633 113)⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,Z1378,(R u7 Z1978 7),Z2778⟩,⟨⟨(R Z892 u66 66),Z3879,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u32 Z1494 32),Z2203,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z425,Z3380,Z425,Z425⟩,⟨(R Z1056 u69 69),Z4108,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2422⟩,⟨⟨Z568,Z3591,Z568,Z568⟩,(R u57 Z1223 57),Z1869,Z2686⟩,⟨⟨(R u71 Z721 71),Z3782,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1394 32),Z2040,Z2802⟩,⟨⟨Z925,(R (R Z4024 u48 48) u112 112),Z925,Z925⟩,(R Z1533 u96 96),Z2265,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z460,Z3437,Z460,Z460⟩,⟨(R u70 Z1093 70),(R (R Z4124 u48 48) u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u3 3),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,(R Z1292 u58 58),Z1905,Z2704⟩,⟨⟨(R u1 Z795 1),Z3820,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1427 u96 96),Z2086,Z2820⟩,⟨⟨Z963,Z4041,Z963,Z963⟩,Z1571,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
