import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1085497268139327664) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 14564368537)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 14967054545)) (node (node (lf 87421443301523) (lf 3457327) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 6241361941) (lf 3359063) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 15301640264) (lf 66524816023593) (lf 66524816023593)) (lf 5704933443) (lf 139104127639781))) (node (node (node (lf 73733) (lf 2072795) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 327685) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 14967070923)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 6778806307)) (node (node (lf 13745439023113) (lf 3506487) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464594523139899412) (lf 102266661453876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 2214846487) (lf 3342687) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120780440) (lf 126458199326806) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 12544182333624451366932) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 139104060407996) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 14630469637) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738356260913) (lf 14832853149)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 13134568226422339960868)) (node (node (lf 119309428072601) (lf 3547567) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638307581975) (lf 117659958689846) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 12819095703) (lf 3391851) (lf 12819095703) (lf 12819095703)) (node (lf 12819325083) (lf 128658296356966) (lf 12819325083) (lf 12819325083)) (lf 47834326425623) (lf 132507192058063))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 1105937) (lf 58827831877675) (lf 58827831877675)) (lf 106115557105825) (lf 52232909938719)) (node (node (lf 7822230218758660702340) (lf 3260711) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 16912449553) (lf 35737416622121) (lf 35737416622121)) (lf 99135754491495030974873608) (lf 13208364209916567371814)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 95509714830349899919622172) (lf 66526426882133) (lf 111225344864161882050265136)))) (node (node (node (node (lf 9518817198302440767492) (lf 203416228479026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 3178881) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 1794139)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 14630469639) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 14832836769)) (node (node (lf 118208171548823) (lf 3260721) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 12885426216) (lf 3959840787) (lf 3959840787)) (lf 1053955576194228418) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 16643981384) (lf 101717107974297) (lf 101717107974297)) (lf 5839151123) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 1794235) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 12214255621) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405495) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3211543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218149) (lf 327697) (lf 15906218149) (lf 15906218149)) (lf 1026932878448541828) (lf 7181459523)) (node (node (lf 48932092846103) (lf 3440955) (lf 48932092846103) (lf 48932092846103)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399003) (lf 138552827412566) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237781) (lf 7584211047))) (node (node (node (lf 79791760605864921497911300) (lf 7449862207) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 15435874309) (lf 22542605918217) (lf 22542605918217)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 3211553) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 14630469649) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835849238) (lf 128655075131446) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 13355938164705535475754)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 131957099724906) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 1080995317913796814))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 327687) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194305118368) (lf 6376054815)) (node (node (lf 30238247673875) (lf 3457321) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446953) (lf 100065759117336) (lf 62126769446953) (lf 62126769446953)) (lf 1663051) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3539279) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558553) (lf 116561118134336) (lf 35737953558553) (lf 35737953558553)) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 6644080675) (lf 3473785) (lf 6644080675) (lf 6644080675)) (lf 139101174472891) (lf 66526426882073) (lf 132507192074449)))) (node (node (node (node (lf 1204359) (lf 1693419987324829752) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244511) (lf 52232909840411)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 15435874311) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 999920078052524192)) (node (node (lf 118209782145171) (lf 3424565) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834789) (lf 14630469672) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 62129454227529)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 125358553464916) (lf 136901614297241) (lf 136901614297241)) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 1105927) (lf 8389500989) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 68725718556749)) (node (node (lf 84672462880915) (lf 3408153) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 12214255633) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 59930162520133)) (node (node (lf 84628054252200188107210760) (lf 3178813) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101167217803412) (lf 128654940913716) (lf 101167217803412) (lf 101167217803412)) (lf 14832771277) (lf 136355549880550)) (node (node (lf 86441664369572614550798358) (lf 3539301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576050203) (lf 131956025983066) (lf 34638576050203) (lf 34638576050203)) (lf 120960776315028) (lf 7449960527))) (node (node (node (lf 630801) (lf 1024065) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 16107044869) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691421881) (lf 16980353229)) (node (node (lf 117108525670547) (lf 3424547) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15435874321) (lf 12819226795) (lf 12819226795)) (lf 1035941177349128326) (lf 129757741613220)) (node (node (lf 50031738724379) (lf 3408201) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3441009) (lf 10805829789) (lf 10805829789)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 119311441649815) (lf 1974385))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 14967070879)) (node (node (lf 47832447000599) (lf 3195179) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 116558433779736) (lf 132504104607919) (lf 132504104607919)) (lf 58829979639883) (lf 130857454854310)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 12396716465226540220432) (lf 68726792429613)) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 66526426767385) (lf 132507057856689)))) (node (node (node (node (lf 1597587) (lf 16711876792) (lf 1597587) (lf 1597587)) (node (lf 810742502000967812) (lf 1089553) (lf 810742502000967812) (lf 810742502000967812)) (lf 34638576148527) (lf 12765561280206010400794)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 120960776274080)) (node (node (lf 7896026202252887867526) (lf 3359031) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93089501971846011145191444) (lf 16107044904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184537) (lf 136353669906516) (lf 136902151184537) (lf 136902151184537)) (lf 46734814781461) (lf 8855504637150434525356))) (node (node (node (lf 581639) (lf 16980484317) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 14227767301) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299327646) (lf 12839492372788570325020)) (node (node (lf 46731190509587) (lf 3522841) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 12885426193) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 13134568226422340206660)) (node (node (lf 101715631349911) (lf 3309885) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930775) (lf 102266795671606) (lf 34638441930775) (lf 34638441930775)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (node (lf 11584834534455803985946) (lf 128658162139236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1761367) (lf 110620845065368920025317422))) (node (node (node (lf 9887797121271134814212) (lf 8389599345) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 16912449541) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389089) (lf 9298154428528259072156)) (node (node (lf 117110136316053) (lf 3309861) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 16107044881) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 57731273482279)) (node (node (lf 10404368998033204142098) (lf 3539273) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552431766) (lf 119859250413626) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 10805813401) (lf 3424627) (lf 10805813401) (lf 10805813401)) (lf 68723839311925) (lf 118761685827734) (lf 7584210993))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 12885426183) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 1004422578034032798)) (node (node (lf 47832447049751) (lf 3440941) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 126454038577176) (lf 3691421747) (lf 3691421747)) (lf 113813212455107) (lf 1908841)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 16174948557) (lf 132507057873125)) (node (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472885) (lf 16711885015) (lf 1085498367919587504))))) (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 136903762026649)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 14228185172) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 14967054497)) (node (node (lf 100615582834835) (lf 3178801) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 12080021544) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 6241624093) (lf 3408215) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023577) (lf 15435874376) (lf 66524816023577) (lf 66524816023577)) (lf 5704933395) (lf 130307900350669))) (node (node (node (lf 172037) (lf 2072763) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 1089576) (lf 30239321546787) (lf 30239321546787)) (lf 4228309039) (lf 999920078253801626)) (node (node (lf 5570207763) (lf 3227925) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 7181492323)) (node (node (lf 48929945346069) (lf 3522871) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363464596172608667668) (lf 105565196386356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3514795) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120764056) (lf 128657222615126) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 12544200348022960848916) (lf 7584211051))) (node (node (node (lf 40134926082057) (lf 909407) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 14630821978) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356162593) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3375389) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3457347) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947558) (lf 119858981978166) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 14966579351) (lf 3441003) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 131956831289446) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897094) (lf 132507192058031))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 1187975) (lf 58827831894059) (lf 58827831894059)) (lf 106115288670369) (lf 6376087631)) (node (node (lf 7822230220957683957892) (lf 3375401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 16912621692) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527523827993837576) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 3375437) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 48934106603545) (lf 132507192107241)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3211649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 52233044189211)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 14630838362) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 14832771233)) (node (node (lf 118209782161559) (lf 3309873) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 589864) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3539287) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 16912449608) (lf 136901614297269) (lf 136901614297269)) (lf 6107586627) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 138554170359994) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 12214902838) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405487) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3227927) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 1187880) (lf 15906349229) (lf 15906349229)) (lf 1026937276495052932) (lf 7181459491)) (node (node (lf 84626873552489231146975240) (lf 3473723) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 1117024664621465828)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 125358956118106) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 7449960551))) (node (node (node (lf 79174032212100) (lf 210014103650366) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128487) (lf 15436128358) (lf 57727649128487) (lf 57727649128487)) (lf 4362575905) (lf 14832804045)) (node (node (lf 99516071190675) (lf 3244321) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14630920282) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11437260579116744491030) (lf 131953610063926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 13355938164705535279146)) (node (node (lf 35736342749209) (lf 3211631) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026781) (lf 136355146301546) (lf 35738222026781) (lf 35738222026781)) (lf 12617996332616565440534) (lf 1080995317913796782))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 1105960) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305052832) (lf 12913148743045081579550)) (node (node (lf 47830433718291) (lf 3506473) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494649641645491191824) (lf 102264782405656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829174317131) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023607) (lf 117660629778496) (lf 66524816023607) (lf 66524816023607)) (lf 1712209) (lf 62129722662957)) (node (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 66526426865737) (lf 132507192074417)))) (node (node (node (node (lf 1335431) (lf 136904835801273) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (lf 4362592315) (lf 12765570287955625001034)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 15436144742) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 122060556402848)) (node (node (lf 118209782210711) (lf 3473717) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661834773) (lf 15301640232) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 62129454227497)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703129) (lf 126458065109076) (lf 106115288703129) (lf 106115288703129)) (lf 51133264076883) (lf 139104127590573))) (node (node (node (lf 73735) (lf 8389369917) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 12885991488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 68725718556701)) (node (node (lf 1220629) (lf 3424537) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 59930162520101)) (node (node (lf 84628054252200188107194376) (lf 3195197) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103366241058964) (lf 131953475846196) (lf 103366241058964) (lf 103366241058964)) (lf 15906513101) (lf 136355549880548)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (node (lf 32439015923739) (lf 136354072559706) (lf 32439015923739) (lf 32439015923739)) (lf 118761551593620) (lf 7449960495))) (node (node (node (lf 237573) (lf 991345) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582308) (lf 16107217008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421873) (lf 16980353181)) (node (node (lf 117110136283283) (lf 3522851) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 15436226662) (lf 16040452267) (lf 16040452267)) (lf 57729259987013) (lf 1062977070777794724)) (node (node (lf 50031738740763) (lf 3424585) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954168998) (lf 12482838586) (lf 104465954168998) (lf 104465954168998)) (lf 100949364644900102929465414) (lf 1941613)) (node (node (lf 10805829785) (lf 3482023) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 122609976533143) (lf 7584211053))) (node (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 14967038159)) (node (node (lf 30238650327059) (lf 3244331) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607917) (lf 117657945423896) (lf 132504104607917) (lf 132504104607917)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3342675) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 128655746220096) (lf 35737953542185) (lf 35737953542185)) (lf 14027448525) (lf 110016382146554406048989228)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 14564384981) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1187973) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148511) (lf 12765570287405265141786)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 6913040483)) (node (node (lf 7896026205551489900678) (lf 3408183) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363464596172608782372) (lf 16643981352) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864792845495992472) (lf 138552693194836) (lf 864792845495992472) (lf 864792845495992472)) (lf 48933972254741) (lf 9298240007368015970476))) (node (node (node (lf 1122439) (lf 16980484285) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 14228168788) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299262110) (lf 14832853205)) (node (node (lf 46732801122323) (lf 3162395) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 12886089792) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 13134568226422340206628)) (node (node (lf 119307817394327) (lf 3277119) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 10671579287) (lf 3506535) (lf 10671579287) (lf 10671579287)) (node (lf 11584825526706189451290) (lf 131956697071716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232775720983) (lf 132507192090855))) (node (node (node (lf 1286289) (lf 8389599297) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 16912523388) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691323553) (lf 1826911)) (node (node (lf 117110136348821) (lf 3162407) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 16107315312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166948361) (lf 61029942616103)) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465886920854) (lf 125356808634426) (lf 104465886920854) (lf 104465886920854)) (lf 16040730831) (lf 62129722712109)) (node (node (lf 12953329821) (lf 3473779) (lf 12953329821) (lf 12953329821)) (lf 68723570810925) (lf 122060220711062) (lf 62129856716849))) (node (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 12886007872) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 14967087321)) (node (node (lf 84022336846697872777953286) (lf 3457325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 14227767368) (lf 66524279119913) (lf 66524279119913)) (lf 1080978823360118928) (lf 139104396091627)) (node (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 14564384921) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 548869) (lf 811059) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 16711884953)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 14362001415) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 14966988961)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405331) (lf 12214255656) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 85837127663781805736280084) (lf 3424599) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 15704342600) (lf 66524279021593) (lf 66524279021593)) (lf 6107619411) (lf 130307900350637))) (node (node (node (lf 303109) (lf 1925339) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (lf 4228309023) (lf 1810525)) (node (node (lf 1812127763) (lf 3277077) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 31338296188951) (lf 3359035) (lf 31338296188951) (lf 31338296188951)) (node (lf 103916265447589) (lf 12080185396) (lf 103916265447589) (lf 103916265447589)) (lf 100344827939109294114947140) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3342691) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 62129856929871))) (node (node (node (lf 79790579942186610048679940) (lf 909375) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 15301640197) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362592305) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3522847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 14362001425) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 98531217821735768159698950) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835947542) (lf 125356540198966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 58830516477995)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 136354877866086) (lf 1548349) (lf 1548349)) (lf 12617996333166656897046) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 10200743943) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 6376087583)) (node (node (lf 1237015) (lf 3408169) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 10200875032) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877768) (lf 13208364209916567142438)) (node (node (lf 102815008776339) (lf 3359055) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 66526426882121) (lf 132507192107217)))) (node (node (node (node (lf 1335429) (lf 8121032761) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3309953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 51133398278219)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 15301640199) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 14564335777)) (node (node (lf 100615985488019) (lf 3375413) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638579237) (lf 14227767336) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173263995074) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 117661971955796) (lf 106115288719513) (lf 106115288719513)) (lf 6107586579) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 2072701) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 12482723845) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405471) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3277079) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 106993846205060452603936802)) (node (node (lf 84628054252200188107210772) (lf 3506491) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442524836) (lf 125356405981236) (lf 103366442524836) (lf 103366442524836)) (lf 15906480331) (lf 131957033582820)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (node (lf 33539064422427) (lf 126458467762266) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 61030076833871))) (node (node (node (lf 237585) (lf 1024121) (lf 237585) (lf 237585)) (node (lf 31338833174537) (lf 15704342533) (lf 31338833174537) (lf 31338833174537)) (lf 4362477601) (lf 16980353237)) (node (node (lf 117108257235091) (lf 3277089) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 15301640209) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3342663) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 13355929156955920744490)) (node (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 122610110881991) (lf 1080995317913600174))) (node (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 869299194036617376) (lf 14967070935)) (node (node (lf 30238650343447) (lf 3522857) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 105563317338136) (lf 106114751783085) (lf 106114751783085)) (lf 50032947060803) (lf 128108608413863)) (node (node (lf 981886983952629915) (lf 3211601) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 119859653066816) (lf 31339772715033) (lf 31339772715033)) (lf 62127843434569) (lf 68727060930605)) (node (node (lf 3422871587) (lf 3539321) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 48933972287513) (lf 132507191877809)))) (node (node (node (node (lf 1597575) (lf 16712007896) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 139269) (lf 125906229436579) (lf 125906229436579)) (lf 35738356211743) (lf 12765570287955625000986)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 15704342535) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505183301) (lf 122060556337312)) (node (node (lf 6715326495144419672198) (lf 3506485) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 15435874344) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 66527500738633)) (node (node (lf 12684861589) (lf 3539291) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184565) (lf 128657088397396) (lf 136902151184565) (lf 136902151184565)) (lf 48933972369429) (lf 9298240007368016167116))) (node (node (node (lf 188423) (lf 68726792364093) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 589829) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 12839352759550854397980)) (node (node (lf 29138736029715) (lf 3473689) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 57731139018789)) (node (node (lf 101715094462613) (lf 3244349) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163456660) (lf 136351522422836) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 1925227)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455804051498) (lf 138553095848026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960574849172) (lf 7449927759))) (node (node (node (lf 368645) (lf 991297) (lf 368645) (lf 368645)) (node (lf 89464347790445215167578120) (lf 16643981317) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15704342545) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 1892455)) (node (node (lf 50031738707987) (lf 3457353) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954168982) (lf 116560715481146) (lf 104465954168982) (lf 104465954168982)) (lf 14027448523) (lf 62129722712165)) (node (node (lf 12953329823) (lf 3359091) (lf 12953329823) (lf 12953329823)) (lf 68723570860077) (lf 122060287959238) (lf 62129856946257))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 12482723847) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 14967038111)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (node (lf 864788446912544912) (lf 119856968712216) (lf 864788446912544912) (lf 864788446912544912)) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (lf 132505178595533) (lf 110016824881924623630434348)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 136903762043093) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 136904768684216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682161262724) (lf 10200743941) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 4228341815) (lf 14967087323)) (node (node (lf 1543675923) (lf 3391763) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 7896026205551422750854) (lf 3424567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782356) (lf 16912449576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 1302559) (lf 3277151) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780468) (lf 119861129461846) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 12544200349672429731908) (lf 9298226494919463764140))) (node (node (node (lf 1237127) (lf 16980353213) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 14362001413) (lf 127005875364007) (lf 127005875364007)) (lf 860289795624386718) (lf 14832853197)) (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 589841) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 13134550210374361710628)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307680279) (lf 12214403126) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 59930565173291)) (node (node (lf 12819095707) (lf 3539303) (lf 12819095707) (lf 12819095707)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470535) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 8389533761) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 139271) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 52232909938767)) (node (node (lf 6641530511650192507012) (lf 3211559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16643981329) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877828) (lf 61029808365607)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 12953329817) (lf 3506547) (lf 12953329817) (lf 12953329817)) (lf 68723570810909) (lf 1777753) (lf 7584194665))) (node (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 589831) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644392003) (lf 14967087313)) (node (node (lf 84023517438318590189256710) (lf 3522861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 131951596797976) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 14362001480) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 132507057873101)) (node (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 136903762043033) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 1117012018962530456)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 14362402902) (lf 4094009387) (lf 4094009387)) (lf 111063963566275) (lf 14832836817)) (node (node (lf 100615985504407) (lf 3244337) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 12482723880) (lf 3959840803) (lf 3959840803)) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 16107044936) (lf 106115288719541) (lf 106115288719541)) (lf 5839151171) (lf 139104396091621))) (node (node (node (lf 565253) (lf 1925307) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 12080685108) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 51133398294605)) (node (node (lf 3422773267) (lf 3162391) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 954875284410613892) (lf 6913024035)) (node (node (lf 48930482233367) (lf 3391803) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399019) (lf 136353804124246) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 62129856929839))) (node (node (node (lf 79791760533807327459983364) (lf 778303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 15301910628) (lf 31338833174565) (lf 31338833174565)) (lf 4362592289) (lf 139103053766861)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 14362484822) (lf 11879702699) (lf 11879702699)) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437233557518980268054) (lf 126456051843126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 13355938164705535475786)) (node (node (lf 8191210140627843104918) (lf 3309933) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 138553901154406) (lf 35738222026805) (lf 35738222026805)) (lf 12617969311018801217558) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 10201653272) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194305118384) (lf 6376054863)) (node (node (lf 17044108140563) (lf 3424553) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695672361) (lf 98966247473176) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485861384) (lf 13208364209366475784230)) (node (node (lf 120407194820755) (lf 3440975) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 12885491776) (lf 35737953558569) (lf 35737953558569)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 3422855203) (lf 3449251) (lf 3422855203) (lf 3422855203)) (lf 106115557187741) (lf 48934106505241) (lf 132507192107185)))) (node (node (node (node (lf 1597573) (lf 8120901689) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 57349) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244535) (lf 52232909905995)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 15301927012) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 122060556402896)) (node (node (lf 118208171532435) (lf 3391797) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579221) (lf 14362001448) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173398212802) (lf 66528037642341)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 119860995244116) (lf 136902151184567) (lf 136902151184567)) (lf 102157552558725185994768402) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 8389501021) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 68725718605853)) (node (node (lf 10403111059) (lf 3375385) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 1026937276964839556) (lf 1876069)) (node (node (lf 84628054252196339615170568) (lf 3522875) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103366442524820) (lf 126455917625396) (lf 103366442524820) (lf 103366442524820)) (lf 14027432133) (lf 136355080093924)) (node (node (lf 6375858207) (lf 3506533) (lf 6375858207) (lf 6375858207)) (node (lf 34638576115755) (lf 128657491050586) (lf 34638576115755) (lf 34638576115755)) (lf 120960776315076) (lf 61030076833839))) (node (node (node (lf 368657) (lf 1024113) (lf 368657) (lf 368657)) (node (lf 31338833158153) (lf 15704563818) (lf 31338833158153) (lf 31338833158153)) (lf 96716463925156082222497824) (lf 14832803997)) (node (node (lf 99516339626131) (lf 3391779) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15302008932) (lf 11745452199) (lf 11745452199)) (lf 963883583311200390) (lf 127558718357668)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 138550679928886) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 10625612834976808796176) (lf 3408241) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 122610110881943) (lf 1076488969238724782))) (node (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 14967070927)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 10201137176) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 130857454854342)) (node (node (lf 981886983952621714) (lf 3244369) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136297) (lf 125357211287616) (lf 66524279136297) (lf 66524279136297)) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 66526426865689) (lf 132507057856721)))) (node (node (node (node (lf 1335443) (lf 16712007864) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 4362592311) (lf 12765570287955624935450)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 97318390292645) (lf 15704580202) (lf 97318390292645) (lf 97318390292645)) (lf 55531042054213) (lf 122060287901856)) (node (node (lf 7895918115861830975622) (lf 3522869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638464533) (lf 15704342568) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 131955623329876) (lf 136901614280857) (lf 136901614280857)) (lf 51132995624981) (lf 9298240007368016167084))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 1089608) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299327662) (lf 12839492372788972978204)) (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 12483436602) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 59930162274341)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (node (lf 11584834534455804051482) (lf 126459138850916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 990910679573102740) (lf 7449927727))) (node (node (node (lf 630789) (lf 925761) (lf 630789) (lf 630789)) (node (lf 89464347826474012186542088) (lf 16644087928) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691389105) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 15704662122) (lf 16040452263) (lf 16040452263)) (lf 48933703852103) (lf 57731273482311)) (node (node (lf 10404224882845128286226) (lf 3490121) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167352037526) (lf 117660227125306) (lf 101167352037526) (lf 101167352037526)) (lf 14027448519) (lf 68727060930667)) (node (node (lf 106113677893785) (lf 3391859) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 122060287959190) (lf 7584211025))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 12483354682) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 1080961229026328720) (lf 125354526933016) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 16174948559) (lf 110016824881924623227781164)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 119311441764505) (lf 1085498367919587536)))) (node (node (node (node (lf 1089541) (lf 2072811) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049348) (lf 10201636888) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4228341807) (lf 14832853147)) (node (node (lf 1812111379) (lf 3490067) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 6778806339)) (node (node (lf 1253401) (lf 3473719) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 100067638165556) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424628740248) (lf 125358687682646) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 12544200349672429731860) (lf 1957999))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 14362386518) (lf 819750800901554310) (lf 819750800901554310)) (lf 1581121) (lf 16980353243)) (node (node (lf 46731190542357) (lf 3244315) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 1187912) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 13134568224772871192612)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (node (lf 30239992635415) (lf 116560447045686) (lf 30239992635415) (lf 30239992635415)) (lf 5436465227) (lf 59930564976683)) (node (node (lf 14966579355) (lf 3359083) (lf 14966579355) (lf 14966579355)) (node (lf 12819325099) (lf 138553766936676) (lf 12819325099) (lf 12819325099)) (lf 52232641470487) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 1729450434685173824) (lf 1679505) (lf 1679505)) (node (lf 58827026571307) (lf 1187847) (lf 58827026571307) (lf 58827026571307)) (lf 106115557171361) (lf 6376087639)) (node (node (lf 7822122132367603810436) (lf 3227943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 16644186232) (lf 26941189365801) (lf 26941189365801)) (lf 99135164195684672269221896) (lf 13208364209916567371846)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 128655343566906) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 7084274890716363292816) (lf 3539315) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 48934106603593) (lf 7584194609))) (node (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 1105992) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97322144410151951708749891) (lf 14967087265)) (node (node (lf 84023517546408279781031942) (lf 3440943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 136349643374616) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 4093878293) (lf 3539285) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 14630469704) (lf 35737953443865) (lf 35737953443865)) (lf 6107603027) (lf 132507057873069)) (node (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 16711885013) (lf 1085498367650955440))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c403982c118ca27f4440890d06460f64641c82314b13196425865b0cbe215c4288a4114a2296431f85770d2931566298a2518ca0bec4868881124a316451883c71905252e6298a25129631545188a2d078e319417d890d11022494641c413076931de2ff881498db28540018a0f00e608d444b88df93c2237a633c005190628f262cc38f102d23d63868a348897238440b4005849608840938125034e03940128023004200140788a2911ea29546298a2518b2096c4728877121e0d5c1c78a3108960c8a632cc53191e2892631c2fb063d31661108a2918ca0acc6298a2500a628540008a0f18b201cc44a8867117a055c17d8c4b18ee0ed462fc8811249316629e8c5518b228b262acc5506b5316629e894b146211242218c53144a0bec63b89ff18b1252e50b8a11071e0d64218842f010d23d60938125004a00844a588f498ab285c50884350866021a4a5c2b3000a03c40938125034e28545078c6d034e252c2268c63034e014c50a8001130231e40ac8c5f1175252e1598c54800b092c1108127024a069c0728053004a00840008a0f000a28a407f88a71152218c43388bd02ae252c52a8c53144a323c487887711ca319c12d4c8f85f632360128023063d31d61c7881898cf08846298a2505f6312c63b888118b23196206844306b20e3c5184c4b85ba07246254c5985ba072449283b518970f142248a31071e11ba4a5c0250042312c47ac25b075b3194474431989c60ec447540058496049c09281a7067e0d04115822718b20eb452a8a3505ba28f452481c900a628540138025004600840028001141e0c640398895112e219c43588bd1296055c26284e3129e25444408877124a243c47a83b486330b740e48025004631244a78951110221dc492890f18ce0ed418c8a2d144a314451883e3072a11ba633c2dd0392009401188f5878a1124518846f11c30e5418f8a248db71c9440a43ad834e049409382270456316451a83ad142a283c63646d993d60ece27183b190fa255a1d6c127024a319a125c221024a069c072802500460ae447a83b107660eb412588e1045628a463a86f90db21b6c3858a5518a6289418c890d110227544fe8c71147a212c2df880898eb28a40d388f5075a0ecc093812501ca31d22a8c4bf0b86154436f48e18496069c15c88f5075a0ecc1d88221024e04940728053142a000c0008a0f14923214514823511ba237c470886710d621bc45e8897115a056403980ff0cba161463a86f90de21bd43cf84b11917170c644c84b190f26144f38a0298eb0094011802104b62394474887710f6243c4f48c74990b049c09280f1147a3164641c6f918d231c452a4c81946231fe1ca881698e317e440a4c698e4228d262cca15004e00940108005141e096c475887d12ae28d462484e300e6131444b8c5793c2252a125c1a7057223d41d683b30442049c09280e500aa014c50a80030002283c1258c5702b231645148c69147a16146388c77110226044ea8c7900e6225443388f104d231f6351880898f728d425d84e298f3161432e84bf0b8531de0128023121a278c63ac319144a314c4088a5498e70e1c62d4c71857231560018a0f046a315446d4c6f89621bd2634c001141e16e407f8c55114d316602981a700020ae462b81590496049c0928a15141e03c41158c5914aa31a4636c07318aa224a635c57f0b4131a61258127024a28d4633cc4912aa319643d89e91021318e44089e3102131864088c1b9836243a62cca3d149223d41d683b300a628545078a3518b201cc4498863118e31440e74c5980aa014c50a80250046000c624895110ee243c18c8a2518b2314413488ef18bf218c46381ce9893009c0108c4898b313c40298a1518a23164484886f119a073a62ec57f1471316e1fc846e98b328c41ca8055142a009c01082eb0f4a15b4273894f110226fc3ef88170e8e1c9434e8a4498af22ec62ac8631895314e1c5835698a30ba45288c4f8bf2313639388149897231c0298a15089a073a624c4e30a82139a47ac05500a6000c000815704ce23044e688f4988f0bec1e9831a988b0be41b0822b063e1b8c621c90d188327fc4d94c3f892e1af261ec69b0d7530ee25285ab06660fdc1fa8068987315fc4044c378bea175a61ac2b104cd30ce36786cd0a6e1e2c0344c318d9e1b3429b84a6984b15946124c2f8d3a1d543a44c2d85b21f040434c2b92ee26a42d086bd016607ec1994c298d3a1d743a34c2793fe26fa612c2d9010d308e34e874e984326cc60fc9ff11c530764d48c1b93ee279260cc3430dc2305e48f89b993a626e2118c22f04622f9e5f38008982b02cc2cf4c1390f626b2608c0f10689303e1158342981b17142cf8c07980e2602605c877121e0c72604c87712ee167a603c88112e9301610c86d098071be440a4c01801208245f846478c8e01a25ffc9f111912ff644a8bfb80b22226433888897f31e843704bf790c602ec5fac86100112fce0048bf180b221844f7888697df278c5f6c9ff12312fae38786ba97d32fa4449495b92b62fa64f7896a97cf01cc43289f111292f9644a807290f321e44fc4be393aa27fc4f14be1821617625efc0d90b652f761bb8b3a97b72cec5ecc38116092f5e5ea8b3b06ee2c7a5eac36506d62c8a37dcbd5177a2f1437d8bce97ab2f545db870317752f5637e870f1785) (ReplayFast.packedGroup 6 0x23c400285dd025231d42ee8a5500aa28540018a0f146233345128c8f05f60f1c486890f110221dc49289fd127e0ed422782b100e609a419cc6630f62212a093ca3d000a28a40938a3106760ce41a0833d0896295420e8c82889728c40128023004232bc09988b1116a21dc43d890f11d233a42254caf9462009401185dd1a32289468f8caf11c922ee02a80530002055c45d88631a4724c41f04d1f804a00846748c709a330e5440c4d1193ee243a19dc00501ca008c0108d1106760cfc6898133116222dc43b887d121e27ac68c444b804a008c2254d199a32347c52a4d218e12204268fc81118d2288268ecc6b1482346e33685d69a3317e4470c0250046238440c4d139a1e1774681844d804e00940118c370cb6206440a83950df211345128a2114a208ac5248725148a0c7c4868913110221ec4fe89ad10961f4c3604d11800a3444689836d1441345e4a88d1593ee26a2689c0270046008409988af1162220443b891912ee0d0c40385a11472344c52a8021004604cc457888112320d0c1808c83945a21346414d138bea3422688c5dd02523424687ca551a1b17c451a4d0b8f1e01a2684c0250042206440a83950df2289451082f904ae0d0c683cbed11c534164f58d01934622da093ca3d01ca049c51e8d011a0728e42f68a349a03177467a8cff942230dc40a85d90ac6214442b8a5914a21c9c32684d1090216ba67dc7ab0dcd1b5e4f788ba889b1c9c524822b1441049e5148369000a008c010812702650a5e4108a40824f22bc4408919024e0a5c20b8343060233b214bc85114b1049e42a8a550bf222d443d88e9102a2884092c6f9004a0084115825b14920ba43938a50800b069c0728125024e001414b80f1089a1b5a67bc025004233ce674881699e30e3c40b8a17003e0fe4629832d08de07cc15082f70e52086a36bca31145207240298a150002073c46388c910c6219c44988bb132e055c0ac858519ee197c36b8a5519e629640128cf119d6311c5124cf3804a008c67e8a2505f633ca36bccfb0392103401280230dae33f650b8a11085e10c4043801f07f20e1c237832d06ae0a840f9821b05ee09043c385770e4630b43fb4cf7946228a4012802319ee29541c78ce308d228941e28cf1064533de67b8cfb909a296267bc585146228a402b8053142a00940118a0f105a33e451282fb19ee0c7c4868915110221f44c0898d12fa33bc31c865f083e184c2e1854700e533e61fc838708d133de2c2865f004a008c66186d7944a0bec18f890d121e220443b898113aa27f44f285c31012212c40884b10dae1e7c37c86ef149133d642a8a5499e733c418f444d852e03c45148005024e0494012802310aa29542268a5919d6289467883d9064533c60128021121e245443b887d11ca25f46778a390bfe2054674c6f919d133be013802319c911360128023089a33ac512831f05f633b64118a2c99d7009c012802300420e2c40c88170bfe1be451c857d0b4225dc43b88e519d3095c5104ce7894a01a2226c44d144133962be85a0889b243c43b88e5004a0084226825099c70e2c1aa4ce19226095c66fc87b11d13376404890d13fe275266bc49f0b5d23d63c98068852f23d420680e519ae3364518829714520e3c1aa42979462103400281250392069c0a7805500a6285401280230042000419e841d084628b40ab829711762894431831f1206243c43b88e51442094412b82eb0e3e28d214bc39507c611941e1832d104e0a5c1638cdb83ea09ea66cc1a700a600045078413082e055c07f88bd13e222a266bc005024e049452a8a2119ab31a465e4cd38996176a668c9f713e932ee4258c03992a243247aca3d197629540028127024a069c07280530002283c47a8a2901fe22a443388bd02ae300c5104ccf8bea2062601c025004600842fc8ccd144a0bec18f890f10ee23946018256999b0e2c40c4cc9983e27f2635c027004631aa640c5f91031314633a85d691eb33245128a2111ea29246408343100a201c6288a31072a333437c8816999b009c01280230042095c472887712ee26a42d086bd147229142fa8ccb8e4a206a628c027004a008462882510bf223ac43e89570bb212c451a88150df2138a640c0250042246444088e304a2095c62886f9190123d647a8027004a008c010825711c623944408877123226cc4bb8343100a201c37185a1096228e42fa85d89993009401182f9063e0d0c663cbed121932fe43b89b49977001409281a70002283c65d80ff114e218c4638cbe998b196c2eb4cc3870e0d5265fc053142a32fa660c70b197932ee5108053142a000465d888112320d0c18081571176218c4638cbf90aa073a65ec02500420eb61d682569977009401088e318d2095a65cc6770bb532de2f985d6800b00145104cb5878a11ba48bc87f122d32ce3c3880099630fec0344caf93ee243c18f4cad8b4232ae43e897c995312c42ec4ca78d7a32962d08ca3935a274c4bd4ca192fa327e4d18914993b254464dc9f712ed326635e8c979826244a64ac9ff13f9324e36f8c919882278a633cc1d102131964f389d098ab12e436f494b8d361af2125c95513a627a2002c221024a069c072824b000a1be463380f1145231a452a894b0a7a08846298a250392014c50a8025004600045078c55145a055c45e835706b6219c1c7840d112a)) (q (ReplayFast.packedGroup 6 0xe5c2b9c6051031137e1cb8818824b049412b442785d2096a18cc397025317f440c40ff9882269a001c31914aa3364001405780e6109c44c89cd1275014e2b58694800703fc0788a2906322954077812900060394470805280ab15cc29d4053946201540298a15004a008c010884d14b2137c5128057147233bc4bb897d10ee21f4458891502660c8c64781cf07c22324437c9f11265015e52c805700a6285401180210b2220844118a41145a161432f8c8f121a243c4408877131a22c430a81330c72073c5ff899689bf008c0108cc319fa072409988b510f628844748c2c852f12ec36f40ff81ca04a418c8a55147a0a5c26f8a2910aa28c41be8053142a008c0108001141e21bc43b88b10266068407f486f921e323c516842906b628841108cd489bf0c6452a837d02520094011802105f20c7c487891510ee21f4458895112fa04cc094831914aa03b407288550392015c0298a15004e008c4268a59039e2324433899709be226c51c44df804e00842f9864d0bb21a6426f8a34852f0c6452a8cd9063229544378a2911c228c40728a25147a330c09480230042213414b8a590266072467e40ff81fe073c45389ef118d238618c8cf490df04a418c8a55144a03b442a8a3106e228f402a8053142a008c01082970266214c0e788cd10de242451088e118d232f411382eb19090a5e458887712ee214c4268a5114b20fe449f8a3918d60a5a49fca17003e17cc32685b11082036c68544df896215ac26f492587c60cb2470c22b1981226e2d28c6b0c6d21d64d0833d80e621d444d4319867a24fc072831901e228a419e835d19e628c440c801f19c6314c40b842f11c229641fc8cf1065a1a240f988410d8a34a2470c319067a0d7409488190bfe28e440b86f919de25dc43b895111c1113e1e983b6889326cc4ff894e867b0084011812901ca0c640788a29000603bc224844f14620e3c6758a2d067a04cc4ab8a25071e33ac51682fb102e1be4012802300420c7c486890f110221dc49288e519ee0884510835904b6103462583b692af0c640788a2901ca04a40778449089e28c41c788170df200840118ceb145a0cf409981c9004a330c629842f044233c452c8a2104ae23ac43e895711c331ec5248727109e294219ec025004622c445a887710f6243c4748ce90679113e01280230bfe28e46318a2519de25f443e891506460f641e38ced14b11126514844f08922382624c97f122e0c8a224c1c9199a289401380250046008440a86f9146a2884224825b11ca23ac43b887d121e25dc4ab832309ce0f642b58a590d32189432685a51471112637c802500461124174832314a2244c393872910f6292452289ad1295113e514844f11c331d4518444f8042008c09988b510f625544748027004a205437c8a3514423124271825704b60b8425d8c6c863328f42278318889b0d7440c4319947a17e451e812901ca33fc5188c75145211341a08027004a00842ec8815146a12c437c8a210632095a226cd19144a31d451482f91a1211344708a39122a21f44be8d1c99ff03940948a3d19fe28e440a86f9146a3474013802112ee21dc4a88ca909c5340e24084d0917b0be418f4129917a04a468748ed8f1201a243fc87f11d904a651e81290bba340c5188d19144a31d451482f91a260d0468f88e510ee243c4704d138bba03940948d19144a0be46898d0891cf279c4734d27992a269a681ca3d0bba039467f8d0290d7308437143ab994a30fa002c5dd1029000e00281a701ca000c0788a29117a0eac4358a549297009c012894a90d7336443548bb8f122002435c8551462008c0108133116222d443b887b121e23a45108c2d144a323c435884d117530b61c38a17142200940108cc306ae10bc2188221010e095c12886f90e161c7416e8a4914a215dc61687fe9a171e3468543b3876626ea43cc87912f10eae0728005000603c451488bd07560d7408f8cf31462349c49f4d2b8d361b7a693c0e5003e314c6718ccd085e205c6938a490e4a1c9c11d8a51109e296467883f90d120cb44208d298552086a693ca11003e1b54120801703e60cb419883f70bfe037a692c4bb1a1b1a6c371493f927e289263dc027004231ea679c37f1441320e6778a38875700840118133116a21ec4748ce9144a21ac4588877121e00946418a31071e33ac51683ab063d33ae214835499d300940108c53071608846794c8390a229644118a2d18c628941e3886a98c7314c1108cea917b179c51a41279a2a2392001c005034e03940298001141e28f4093833701fe229c454886310ce25ac45e81570006318c6418cd9870a2882657c5650ffd320e0118021026622c445a887710f6243c4aa8c8f144a21545188853142e284402b8a15004e0084661842f0862021c29e86730ae2176c25884df1469318e6868002867b318c512400380a6069c0008a0f024e0cdc07f88a910ce22f40ab800501ca2954001840d0752338c512833d10d624fe1bc8a2090d70094011802102660c8c68888b0867b049c52a80030bba20641c78cd91461000e52a8053034e00045078127066e03fc4548867117a055c51e800500060cf4227c35d1901112e16a8086867b008c0108133116221dc4878c8f144a0cee2fc8ccc8007295402981a70002283c093833701fe22a443388bd02b2055c455886b112e) (ReplayFast.packedGroup 6 0x3c444a80b306661abc04b8d6a92ab218c2fc8ade91d3081c555488790c62b7c44383951556081c557488790c62b7c40b886315be2aac1038aaf0d5e025c04a805f00ba11bc1fc8ae30f3a221c39388b7909e2b6a443c099012e01e403b88871a5a2b6a443c6af0fa21cb2433c38b0659218e2ee813f10ee27946a38d3510c62aaa432c7ab0dc1218e04b8095040e1c5c55783f91a3d21861c3846e827f2b5c34e89a913ea2aac1038aaf1ace2b7c38b813f10ca21841e2832710c62aec1fc8ae30eba1ae46bf883690c7359c6a44861955604fc1038aaf03f6218455380d9066521865558207155e07ec1998d6715be17746bb8aab0e2e21941ae881113d621f445b89e910f625541038aaf03fe08144d48ad70d3a297c50b8089016623a407880eb15660e1c55d88670266073455f8bf100122184431888700b21d7c615c4950d712fc624684b309c5219e4338aaa91d30d7444ac5dd025e219e0218abe90cb2aac1038aaf03f60cb409f8d771ace2b7c55589f513ae2b5c1e28d8510ca2b8c3ae883690cb177438b81fb040e2abc2dc8d5f154e0e1440889eb10fa22dc4f4887b12aa23a40ff869d14be285c044807514c60fe41f78abb156e30ac55f8043066202cc0698133025e045c0d080f115662fc425984b7001221941ab88670442225412c82e100e52fc602187170bba138c272851917e136260788d87881e0d126c2cd770b72359c56f86251a6a360e04c80951b0301e403a8d6f8d2a35a641086789abf03641984c2b8b120c244044bf1870a081c55781ff040a177452f8a1701120fe455d8abf008612340998009039a2fc209fcd771556081c557897703f61774561813f1ade125c55f413f95ae25dc4eb8aab040a07fc1038aaf1ace35dc4d48adf0e2e2b0c6bc869d0afa07ec2ee8a5f142e022402d8a1b1abe2b8c09f8aa71ad236041998c2b01be124404d800910c2218c44380590c5635c64108aca9ad335e46b8859f092235a26c0cad713522aac1038aaf1ace2b7c6af8ae31afb0fe46a34d5f95861a746be413f827e0e241998d5f156535de56385fb1ace2b7c4d48ad70d3a36045618d7715c635f63ae8d7c9aef26a45558207040a07fc6b38ac71aee36045618aa715be1c5c557897715ae1a742ee8d83064e2afc69e84970ea635c431288409b0726a46b38aab03f6081c10281ff158e35dc6c08ac3155e25dc5538aab15be1c5c56b869d0d5e177404c8097012a01dc03a8abf1a7a125c3a987551ae22b6c3128695066634cc3fe85cf07f20fbc397843b07421bac1ad4d818be62b1a6bfc625091216d26becd3d157d35ee2c0858317e535de55589770be6081c55781fb158635b46bb4d798d3a1d7c24c86b89aef177404c8095157e125c2d285a10c4a15fc34a866d159535c634e86b90b4a16743af8d769acf2aac4d48ad70d3a359c55f87191ae135de2c08d689aeb04c46b9c91913fe22ba6b8c6b91ac31d4c3aa8d6115b535be2be85a11adb02cc1984d338132025c3a987551a6535ae1f78ae3191e217456d4d679ace2afa6b4ca5f142e022405b80bf17e5359e24b8d658bfe2b0a6b1c4170689358604c809700f201dc40087fd0e4e1f3a6afc3ef156e357618088089ab701dc03a83ef07f210ea632cc651165356638a8abe9aaf026404b8753100135562e384d5025d354e4f8886497fb2ff40394d5181e20d1a6a7c2f9068935363a787490a2e13d26a5c0bd063933960608ce483cf297c50b808906860d240f3830501da2f9a6a4c85515bd351e42a8aba9a8b221c02c4d43840e30fa6a0c65b109534fe2be80c10b3d34f638a8d3b892e1ae269ccca50d712fd64318bf49a6f12ec2e14d319a6227aa69ac84d15c534ce4008ada9a6332ac2cf4d2f909a2b7a696c7cf0ff934a6060831c9a3f20441ae846e9a3b125c35c8ca30b39344e13082650c2a184c0a8815509e613bc5f944ad992e1aea203c4830a5212b2202c40700c61012687c1f3069e0cc2684c69b0d3a2f143dd8bca996b0c7c190835d196922ee2bc88ba99630ff46584cff8a6614bc3654cfd8f8608e43784cf783b6194c3494a0f899a283a67ac15f0c4533ce29a84a699e3132c67686ef0bb61f0c3e08113010d33b600d84cb0dde1bd43e1823e99d317e45cf4cd98bf22df266ac535095931b66368cd516161c4c5c04cd58e3e1c445894cc18f861ffa65ec09501322b1c2fc8696991f017402f80990f3a2002636cc6d1775321637c802d005e28dc38c86cf148d320e1bc8c7b808604ca636cb870e322c62635cc6917061c6458a4c698dfe1c045854649836a070423546478c92191a4dfc83713e622044df89d50e8e183c4044c6387f20cba625c5f70bb130b6339868e97ff03643008146942b274c4aa4a0f8f821bba4d0ca4d0eba29124cbcc9b13c911361cb8816824b2954226812487670ecc36f4985993616924abc88113fa212a226c003143a18142264125824a2952453c88113661b8a092c003143a229c5128957147a15cc012802307220e645148a3114420be418f890f122a21dc43e88e512fa049440a85dd0c06320a4abc003143a17f440c8003143a17f44538a25004a008c1c88399145228c451082f9063e243c43b88e5102a049601280210df2049249fc9ff134d24ee4f389849267308412b4909980e170a470c9ff1301229e0018a1d1137))) (q (q (ReplayFast.packedGroup 6 0x2abc48e8aab15a62b3c34d86f9040e2afc24b8c3f134e26b4440887b13aa25ec40485a305f203045598391154d32ce17c89b3845620243708cbf13ad247637c8729157e2aac56d891d15660e3c659491d8f5215fc115885715760e6455380c10bda167c4ba88811366364c37048779406152e4f3891c83cf0d7466684df1a322acc5538abb1556105c0f38acf0e522afc56d80430f5235c4664884a83cf08ac20b86f90afe1a6c55f84970bda010c2ce897512ee27fc43b8919131a26cc47286130dc21b8c12b854b0f6e12d40f34d8d940626de4f389b692ab205437c88190e4e1c9455f8adb15562b3c4aa87551b21351e103831b192e30fa4aac9551967215c55d4955892e0e541cc8aaf154e081c06085ed12aa1b0241fc11b0cda2b2c561857f0cf635f432d8099012e351c5578855157620fc55982f91b1a278c44089d51012364c5698d9915ae1a7456788531b2e32cc56d4d99903e35f26cbc7231b2b214c56d4d938d46364640f8ad69b1b2b0c6be811b0cda2b2c2bf8d47155e196c33d8855157620fc55983651ab217ac55f459b90122754440890d134e0c7c2cd86bc9ab3026404b88110df2214c56d88010f0e3564567483f8c4a026404b80951b1a364455385ef018234c42cf86f912ea22044fe885315b620043ff883f0f3e11ac206884a9b2302540498d8f82160e340a54d318bde030469888109b1b0254049835d06fa36326a3cd7d107a208c6a38097012a01dc03a8c73087a11aa6c6caa70216052a639c097012a31ca6bec11b00be016c3368658823701e403a86790cf618fc08d8d2f15c535de4c489a31241356e4c189f713ad301e37c8d2c90fb15f425d84970b86301c2ce411b9032046c5638ac30cb6189404a809306ba356c5578d7d154e05141c880b315662aac17c881515862b1c6c58acf040e0c7c48a887d12fa35dc6994d8b8afa1c9455f8ad30bbe12ec484c9091a6535f66ad8aaf06ba15f42f180c11a6625d44bb888110ee26044728d6515660e3c55d8aab102a35f42e14d7f840e0c8a6bec6f91afa2b4c3928727157e2b3c56d8043040e109a6bec4bb157d356e1ae857d199a0e5c1ca8ab3154e2aac55d80f10bc617144c0888111c625d440a8abf008635c46ad8ace9ae31be4392872915a62b6c1158c0d85d2096208dc0e515862b1c2be865b0c4a0254049811b155e303456f85e10b8a35c44c080b30182220455389e31afd303656186250cb6046c55780e5158e15f46be8aa70bc603046064d7d955e0254049805b143635f4081839101c605326bec0e515862b1c2be8095012601d45318ab3023a0be4055814d06ba0e6455d8d63124221f44c485c51aef177c55f411b812a024c03a8a631aee35f456f8ccd02360e5c0a64d7d81ca2b1c2be8095012601d453185e10b8a260444089e31afa046c6bfcd7f029935f656385e11afa040c5538abf155636161c28d6a9aff0d744088aab0e422afa6bec095012601d45318117023a0e240a64d7781ca2b1c03a8a63016602ac08e8ccd15be17846b8c57d181935be47089e29ad71c844084d67816603041978aae9acb03c42e24d6192ea03c46afc881130217124d4c9a90639356e24b859c9aaf171442580e501e210346718ab29a930f1418d4d2d9a5a16e409f8ad70d3a177404c809500f201d42ff8abf158615f424b8c3f135a21ec4bd859d0c4a35ba696cad7027e1a74571875d0d76269c44089b3116e34b455f4d278afa16724d4c8e1121923a669386ba912b2b5c2ee813f1aca1a744744863827e2b5c34e85dd0166218c5538601158622542fe8ac7157e23a62be84970b4225ec43d89ad0d7e26a461f489595ae04fc4318aa70c022b0c059869d0bba2b7c2fd8ac7157e15f438a84970755218e059813f15ae1a7444a88e91a6a218c56f4d338afa167a696c05f00ba1abc3ce8ad70d3a026404b8c8f0ffa1c9c3cf829715a5347e60e86ba97c720245f1881091d32b5c09f88950d3a23a25f8c23b0ded27d611d86f492ab328c2d248e99ae2026404a807900ea182447485a90be6243e33c869491d302cc4318adf0bba2b0c2bf88e9157d218e2fc8863158d225644a875315ae1d74571875515b6047c04c809700f201dc02d8a1b1a661ff442087cf0b521c9c37480df0c0e19ec05585da912b2b5c44a8adf12aa1d745718d7d12aa225456f83c5016604fc2ee8aaf06fa0c8c487887713ca204456b89a98eaa2b6c37c8d5692ab225456f83c5016604fc56b869d0bba2554557837d0646244c43d89ad1ab21aea4aacad70d3a356435d89a910ee279469a83f915760e0c40848e99a7a125c652489593ea2b5c6b080b3027e2b5c34e8862910f1eac36f48638bba17fc55f8ac30afa125c65286be827f2b5c0fd813f10ee22c44318adf110e2aec4748aab040e2abc44a832d07de2144571487990f220da44ac69d03f62aac1038aaf0bba017402d8ab712aa02cc2fc8ac7112a2a9c301813715862afc2be84970b4225d444089d51aba2acc19683551ab6102244acabb1556255405985f9158e01dc03a837f112a03940788ab308760d524aac1fb066123a64438abb10c62b7c09f887712360d744748aaf07160e5c5598aa712aa2adc2078301068a03c44fac5f9158d25564318adf027e21dc4438abb11d22abc1cb8aa707162acc555881306ba22c40fd8955158e) (ReplayFast.packedGroup 6 0xbc66a44cf8082133a268c04109a112ae01784aa809700ec025457b813215ea06ec02b01b9038601580e081bf00ac06f40e38056038a17bc09705ed0bd604b82f483bf02540ef4c35850630d2612c0411849045601e8114822f00f408b4119807a0462121c03f048508fe01f823e823b00f408e44a7805e129a10fc02d043d091601f8244848300fc12044a9805e12a2257c02f095d086e016821a843b00b410e4219805a08626e4c5291b91101e01784069c63133437b4e2f83ba1a6263ec6950d1e077430349d793ee275c63e4e2d8ce61a5a715c1db08dd38a62b385590ffd389e3fc855b100138961b18c109c47120437a49c593a62712637c22118dd24464f38910938327dc4e04e21830e11a270fc585171938762bc86949c371df43bf80689c3313342b44893912601ca6cec4bb1b390b0e16182c10685385e05e83dd063938560c0831c911f01644cf888e9c27197c708c5850b85383e3fc85330ffd38364278b969c170be40788363068e35dc2e44e0989621752703c1db08d5381634d8b909aa7354c004488980b222244824e03856a0acc1a14e01878a37fe059831c9bfb1d545ca4dfb81e22bc25f4cbe900e523b647686de9bf3213c5cd4df78a0a121a6fac585171d23b640185c68f2f1e2c47647958f2a019c3cb4df3860210741db4df184760d6a21cc06500c61e6221bc439010210da6f7c0f10bce171a6f6c3c3104e0b4c13d4deb8cae19540344de98ca2194c0344de780ca019c2014de5838a10ea6f1c331065a065406f4de18862041c1aa4c31986200bc3674d1d8d3634726efc3670602103c1a14ddd93ae20226edc22b1bb31a8c60c4c9d993a138a6ebcd1709c537561158c070dbd112e01f844a9ba700ac01785b29ba30bec17c8b389b9f17d42d84c39892e30e435c8c1313b537361038dcb127d357634d869d1781356e6ae8d5b1ac9049e0938256912727bc4494dcb992e0c6a6e4c4830a11371e36f80ff0d7137164048d5b0b8536de015802f0b6936d603980fb113227344564cbd85f60c6a64fc59d19461af2647cd570b85301e60b834292ef32742ce48b79b82016c31d8ae3197a301c08d8099012a189456186970bba18145538abf116e2b4c2be84bb12ee2b3c04c809700ee01e439488010ffe1de43e74977892e1bfc2ce897713ee254427180431555301e603882500b525e64f38978980f327c65e8c071b82323c6da49ab93ce26aa6dac05f00ba37043cd8adb00ee01e43e686ef197a16e45318079157e133c24086cb159e1c446964c8f902e2b8c2ee8cbd00b6025c3128c8f0c7618145618aa7157e36dc1ae8851108e2aec1c78395156636d45574db78afa36dc5578851072a2aea603c725180e2b3a459c9e7116532f66e28adf023632f265fc69b0e0232fa4a9c9e712a537166e08d349b871a8c3d581e69b8318fc02d49239282248a6dfc7a10dbd36f624b85a49b770be4103831e9b2b12ec6acc5c30dbe355e4dc898680b7016c64fc11b183f026404a869693031c94378405b9596046c02d805f0c4a26045638cbd0be617ec56f8ac30cb22afc553857f18e6307c5678d591aad25f64be8c9f0639356604c809700ee01e440f88390f9a1f3c39188009aaf2b7c04c809710721ff46ca4c5b8f0e365260fc5dd0e2a125c2ce89fd92ee27dc4d6c9e5102126062ee8acb00b6017c31285851ab22b7c2ff8605158619645538abf18b62b3c24b859d12ea27fc4c089fd0cbe21f45698895135a2b6c388881f1a5922562ee8d651566025c04a879f1096355c2068aaf018222543dd8adb10ae307c55d4db98eaa36ba6c5c0f106d2359420b8d679aee0d1262dcd5915be017c02d85ff0cb22afc3028aa715862b2c2c285dd0c4a197c6db8aaf18b62aec6b38ab301e20da46b284171312268c49083450602208c55b4d67954e18941c588171b1620f46b34db7818234cc6c5897512ee27fc4fb898113fa22c46b285c3156612c425d8ad3102e0e3c3778aab15761e7c64184471095316e04b8095072a316a6dac0f101820be469983451b672fb44ba4db185f60c726accacb0cbe35626d7c69d0d750d061a086e4912f225c0394dab8976171a6accacb0b0a36ac429884d15b62b8c3268ac30bba189455f8d5913ca278c4fb89ff12ee26042ce85c30912125c25d8acf15a61e1c6d6c7230d9536ae04b809506ba34d442a8abb08de0fe4557837b155531ce1c1837106fa2aec5598c73155d369e3cf87fc9b4321dc1a24d9b8b0a359260fc38f08d921ae4048257183e275208dc86b023601e403a863b0cf121ae08d8da115c6369c559884d109e214456f8adb157617fc40a87271a32206437c872915562b4c55f8aaf06ba0e64567822b0d36081c5538d9b0086176412b84b110d536a606c814c9b4f36845718d2f023617d440c8da115c60e3c4288aba9b4b21fc12d4da38722052a6d0c64d0235367e3d08d9d8d461b7a6cdc07514c6017c50d8115003202ac25485b2995303946544d9985f20c6a664c0b31991365e2588d93825e364607285d89afb034c1994d718216312a664c4890b6524fe1038c3c923324fc48c4cbf840e1af24d6c099012e1c9c3ff49558b9e0d6a48ec7530d7122062ce887b988225d241fc0c1063d079e11586e0823735f408d8ac30cb6189433d866d159615fc41f8adf103220544aa8ad303ce)) (q (ReplayFast.packedGroup 6 0x2512247c581091e1672455c345058622ac07e4eef8b3a3bb624486d09dd7125c3604ee9948e1e043c38a4f0f46294a773cbbb0f462ee2772cb730f462dd2771c69d17453b861cc838f15d13b7e1cc81289dbb2bb42fe8e5a9db7160435488fa9db315f42e24ed785f60f44061831c9dab06e42354ed3802a004401f4ed180860962767c7490a2e1d3a766c7791d8d3b2e3c286d09d93010c2734ec78e461b32762c2070d813b0e0788b009d8336bc5ca4ebf8f761bba75ec37b1d0f0bec7434ebb863e166640185990d793ae609788b913793ade0fe82031af53ad650a88b49d67325c18f4eb18e4a1b3a757c5810b062fd2756c719187d3aae5b7872516e1051e08581469d5303045724ea781ca30da752c58d10d11dd63ba8059139107c613281f09d4717d440a4ea195a22a445fe4e9f840e332274ec7211701332668a8d110d7a332418f4e9b816616ca74cc5f71d2f042c2eb4e958d523a4e2c589449d2308a41128be69d1f15ac3fe4e8d8bee16ba745c6cf0d960aa410c4e8982160d52743c3cf04060c6a742c58d0b16054c5f34e8395d20e6459d4e8196ce0e3c59e4e7f9252264468983b49cfb168418f8e7b891207ec3674e798ad6137273bc86d115939d611f8e73803607cc6184e718d463652737c7290d9939b620e8c0e9cd71c945c14e6987322072733c41d068939962b284ce9cc71c943774e618842107c5fe4e5f903e2f2a72ec69d1289396e40c838f07222bb244fc20507920b94130889e9cb3180c72bc3911031395607283549ca705545f94e518c063922565cacb002a004400989649c9f127400489469c9b248c1a14e4b85f62512724c3991031227e3b0889e9c8f0e4440b4e458a8e130c27b8719092a145c36048ab9156225a4a6c22104b1130e01c8547098600244a64e4389321672720c86912bd38fe2c285c49c7b38f41c08377160538f6584837b164538ee71d836f06f62c7a71dcb0306ca2c124f3c3c713cd38e618083429bbb036c1fb832e9b9b03c42e44aa395462c141c28ae895470dc41b78ae4953f2d243ae8b4495370e14021825a952f1e5c03484a50da12a4e16982d703f12a3e11c86f69517010401e85d8950f179c6b248658d462192541c413083a2cea431c863159d29fe6ae8a7b8eba1ae253bc69d0d71299e5338bc90eba2eea539c02d00560cc2537c1c3022d012e049804a94d729ac582836915c929ae1bf836715d1299e3ab87671771298e5a289ff163d298657a80f11685296e2d981970b5d292e088835493ef005c4fb4a1b80ca05a2508c041007e1bda2e0c5c1068d277e0fa89de93ff081c62349f781a627c6198832f054e086a4f7c4a90b5d279e17d837313c3081c18d49df853608624eec2051879276e3808dcc90fb177c43e401d94a600724ecca3f13b5275651d89d893a728cc4ea49cd9456274a4d2ca5b1399268e52b89a4933f293c4d14993946e267a4c7ca271325263650f898e9313292c4c64973948e26224b4ca2312e5259e517896892cb290c4b349639436259249eca1912c500ee014803a8063284c0184087803e24f2025c0290095011e0458046808b022c022404981160122023c033008d01160198044809300cc0244015802a021a009c013010d00460088086803b2a6c00e49db950e00724ecca830039275653d801c93a729cc00e49cd954600724d2ca9f0039268e54b801c933f29fc00e499394de00724c7ca6700392636549801c93132a3c00e497394d600724b4ca770039259e545801c92cb298c00e496394c2007203ec07d003901ee03d801c8083010400e403f807e007201dc03b003900c6018801c927b284400e407f80fe007201ec03d0039016649e8058801324f40044871933e21c2039c9cd00e521ce4e6887290db2734436486993c221a246bc9e111ad22ae4f088aa91472784451495d93e22572478c9f111e123be4f788ee91b727bc46d48fb93ce23ea44cc9e7113125164fb8ddc83e327dc0f840a993ee02a24a1c9f7131d249e4fb892691f327fc47c48d193fe23424a0c9ff13190a564a082949123250444841b1928206c2497c941125d22e64a088b8918b268c462488d93462232480c9a3132523fe4d1898888ff274c23f42c593a60b1244fc9d3113d20264ef880891fb277440448fb93b2202247cc9d51011234e4ed88088d5b2694356458f92e6163a2a9c9690aa523464b28552919f259c2a9452592c6149223fc94308fd23164a2847e858b240416248c391fe0b1214ac8fd0529227e47d8294913b23e414a41f1919e07c244cc8d103e1224646981f0836323140d8418591860612054c89d0151223644f80a880e72264039405991220162445c88b00b121ce4468058801321cc004487190e20022436c86d001121a64348008912b15f444a4e378d3a30e261dc02f1875351e38c8d469b8f1a6c6e34d1d8dfe3472678c01519e133b600a8cec846300dc1184d3186fa34c267dc6a319f538d61c68de0927f1c0449f40fd806a03f2175c08f05d5073e04681ce818f008c063420f804a083a105c02504150836012820c81f700d407d4233806e08ca11ac0370469130601c84c0898b00e426244c38072130a24ec0270939126e013849a808f00840234045804201122b8c0910ae101260108048818b008c0624e33872a2492681c0411a0533ce0178cf299ab) (ReplayFast.packedGroup 6 0x214c00e509f8f421a8c4d9509d859a0bda84dc00f001a002c312863f12ca42662bf859e9a67178469950978a32146c6935095882e0d0a848c7172121424e64d89450d621672848c37b040e1a7435d89a71362304c47c891713d20c7c2ca8810a11f1c5c511508d90aa268a845c84d134942264d1908790aa28ca842c5f91a31420e007800d00164192840c6ef20ff1bd43e1823e9b4f1a6c1158e391236247c68a8cdf142a26e435c825909ce1b843a982dd0ad6369a83ec69f0d422fd283dc2071ff541e62fc8c74a0ef125c61f831f10063ed265fc00f001a002c3938989197e25a283ac97d0b49372e6e58ec49e4f00ac0148f26a0e7213c00e5071863e41be1038a229faf3f5c097506d8976010c37c80c10bc615f4489890d122a28544708cab1a02139469b859f190641ae2b5865b0c4a072434a4f239e460c7a834c84f134941663949059148d419e25d8d9e935315f42f180c113523592832c8570039418e42b8a32a0c3003c006800b0df21c943938a47003a36e44b4505f892e081c64f505d845625a282dc6e301de3a4282cc00f001a002c393898912d23c4c51b5057893212445f950558d463562829c00f001a002c0788345124223fc6b2858520a320844b2504f8be616c26d7c2091b5d41363c2878300d1412e06c832ea0930194031879ca08f171c822cd570dc5410e25d870d00861b8c820c44909c9110e11580f109761c340218def130e262c66f88b9124609640988443069140fe25e84bf17cd40f61ff840100d140ee2079039868a40de49188089f0315f42f18f80a06b15f42f180c1206725f42d05031936a1b82817c5e31a7d40b61a282679816246a0f5c2b903d6099a815cd15139d36e634e8fad1b7140a64d589110d76409e402831a837306e40ef50259f5a1ae2600c2011801408e35082fd128940861c58352a03f0f4c314901d863a32842cf501b8726249280cc1bb02290afe1a282bf068d405e2c384b30b8d405605a82ff0639339e2d885b30332339a5fcc6a317f1404e36286c70a75404600980150079403e0ee814ca01b0654205500b8ce6340a804c4a70da5401e3dd86f0a00b00ac01785b6985b15dc61650038bb240062b18d029fff17c42f38ba69ffb17fc63a4ffb863e3fe664b8f3a9fef1fbc34c4ff5894a36b27f9c0910116139c55e405b8c9a194431f805b147632c45b44ec18ea61dec7604f6989123da27f8c65f173d3fbe2bc86989fdb07741c6814c9fd712042534fe985e611aa7f3c57f0c293f9605580dc9fc70bcc3fe4fe197523e6c5804fdf8c9a18ec5da4fdd8bc23b627edc1e5050a09a2092c0c1025d00860118021024a32347918a1c9fb304c47ebc8b913153f5615182f6828f07740a34fd39282184a7e8c15502a2031a0a3c38d028d3f3e2d08fcd995623f27e5c1dd0d253f261ba8d289f8f15f45864f098bda3c227e2cdcf0b66192c7e1c48109513f0631d85b09d6b3ad476448758e2636e2335c8750cd53efe1e28cbc9f7b1a746a34fbb8d263ee634c85590af536e61038db89f6f0de441f4fb5994216827d9c8c9039d3ec62ff88189f5f19d43398ed29f5b304c4694fab806600dc546820704ad23d63c888f49f533bd41038acc9f4f207c4108bae9f4b04bc46481a1039d3e8e4d586ba9f43124c26e4c1f8f0200b401786d08237046c60f4f9f805600bc51d864d0b6d046e04a809902361a627cec64d0b613e6e0ee85fb1b1d3e662bf82fb017605544464a439042290a7cbc039006a171a7cac883008d3e4e12d825705660baa7c8c63f0cda1a4a7c7c05912e13e3630d861302aa05443138bf29f1715ac34c4f1985f60f4478c4f8989321da4762499d80e62f944ce866b0afe2fec2498f878c4e16727c2c37b06e62dda7c1c9e717553e0606085a09eff1b7c40185c29efb1c9c40d42b7856e0b0412c4f7b86120eda7bcc7250d993dde1158e389eeb1a9c11286e09ee7120c29484a89ee33d6c26e4f6f8afe16727b6c6a910d13dae2598f5e9ed302cc2da4f67856a09627b2c9c11286186c401874e9ec7129c3684f6186f234a27afc5870b853d7668185b29eb723844a74f598afa170a6d1c10b0bfa368a7abc3791a963a1c5fd4f558ef21b2a7a9c7230f0e1b327a8cbcb0d3a2ef27a7c41d18213d3602184e29e9706fc0584f49847a1bda7a3c0e5025d08de11b83529e8b062405680dc9e872d0c7368bac9c2b0bec1e88e149e8307f418f4d4b85f60f446a54f3f8842107c5f24f3d8ee22772733c3011ccd2abe5578011002a004c4c74a5d89ee258402c8a5d00113cee34d87010d7918d631a887313313ce600989689e6f004c4d14f3580862dea799c09d0b1217123b6c7710eda2e445cb8f318e523162797c2f308d93cb63d58bc49e57008c0108003025d3ca653c8a811ca22992793c10b02913c962d88b989e472454680812e9e4332f47438f1f83fa2fca78ec589014a171278dc4a30b5d3c6606183209e2f160c05d859e9e2b26e44694f138d36351a788c7710ede2fca787c69d16613c3659887a316653c2e05f81329e13125c2714f078d3630fa782c6a10d3e354a781c5810b06354a780c4890d9d3bfe0fb8278998b03946624efd92fa34ca77dc8f9134e1aea77cc5fd1cad3bde11d84cd1da53bd6045808f04b53bce24b87190b3a200c61f4ef1856e0b04129447988f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c007800d00163c4485185f9131a030451f8379008612ec2be8dbf1ab226d44dd865b193634041d8909b026613940e48052a0d3003c006800b211241a400e50d585aa0902758c02f005a3ac2869c2d70481433e030802b005a0e2c19850b5871a429e0ee8464a0d7173c537505d83aa1a42829c0c1131932160f681e306350186007800d001601848534a2f9aee171a515c3050b062512513c5410ae128662458bf280c3003c005800d00c2289c015802d06620e5c4c68c850666177485a8a19146628ac20b906b134a0fbc5178301219e28fc82e9052a19f17e4642506b943241964288a329ac7010c48d891f1242326c50a8d0111fe349c764813120d63b62642c061144e28645198a2b001e00340058c850602259c6e9802b005a0fbc1994c85943228cc5158417143228cc007800d0016374c007800b001a286451990651ac6295c85a800f001600344b48a2b189a32144c4822b0686247c4dc8865219d43462f18d64a16b0184513835d14e54226017802d0e521b3a81dc57f0c52167a774c88b11ae083269fc8a901f9018650c8a33001600340078dd30016003c006806113b240ec33689651a7e287c7cf857f143228cc51584170bf60be41af885510ae295c5298c4d1dd225a44c49061901239361158e4ca07728645198a2b1a7e287c7cf800b001e003403089d90bf60be41af88231042175c517896501ca15fc81d8ee9801e0034005885510ae295c5298815189a1ca485a48df91be08ca030c00f001a002c50c8a3300c2374e42889a480c328645198a2b082e003c006800b1a7e287c844860512d2374c51d857d05f20d7c030802d1042259432f9061131208ac1a1891b0a962514501869b1096291c7748f62a0c3003c006800b102a4184867c81f133d105617c835f082a03e41a24f1f84063c7a866c667096e170a844ca19001e003400590889ba734fc50f86011ba5432e0da811ca16b291c34d89889a7f003c006800b1a7e429e4d18d639432421a69fca2b05f22864519835f001e003400590a7147e03c469f90a31ac635544c94d639432430c5194d558afa178c0608d549a7f28ac8538a3f01e20be450c8a3306be003c006800b134a0f6469f85dd0bfe28ec51b80c10afa355681a831d121a24544708d011aa934fe50c8a330016003400789a507b228ac8538a3f05f20d7c017802b1ac6189485a897d8182178c4be8d3e9ac7286451983d91456429c51f80f105f20d7c017802b0b6e28ec060831d121a2fb46b150c3801e003400583d9078e269485ec82312cd36f62f68dbca14f17e408f8a190616290e1cd88189433003c006800b148628648534d618afe178c69f865f1ac142ee256831e94330034005800f217a295c50c89d5005e00ac2ff85b2943342f452b8a19001e002c00689930bba17b485d8a1e943342f452b8a192186291a864c5f90bad431e0978d73068d40c61159030a18700bc01690c30d9d431611584bb1c15430e007800d00161ca48394a19801a002c007802d148642f452b8e33131e28ac17c8a191362245c4b48361040e0c7c0608f11143d2866006800b001e00b452190bd14ae38cc4c78a2b146e28645114f118c0a42ea50cc49705f22864509801f06c2081c38c8c3f20ee3b14350869f018602ec7885077840e1c6483b50bda17a290a860c7b1112542f6007800d00162134853c8231349423e04f8156a0b3109407683448d6b23f440489451956245c4f285a1063e1ad44084e5d818217bc50c801f1a6216840c1851f126f0f844398936948728ac517905914863972837c92313da204272ece5d143e003c006800b13462694855898f06ca3e7c837892313da25a4007800d0016321440890a7132541be0ee800d0016003c855898f06ca10741808a19142600ac014801f068a0d0c0728145146e17742fd8969147e321411182270afa03e407b881113c63254470906f1096170c2a784b317cd41be007800d0016417632f90509f3f002c007800d13aa18047cf4e5d801e003400589a51cba36de4ea864d1b6d3976005800d001e26944d183712156263c20e8301005a17bc0608e5d0686423c8378a470f0e3b1c82e8988a11f003c006800b2142268a72ec00f001a002c48d8c9b1a220c741e2885314a6426c410884112ca207c3c3857f149e3974523506fa0de0c7c68889e5211e2042521c00b001a003c82c89a5148628aa859c5f51ba5306634d8dc494870034005800f2156263c517841d060242cc5218c19217a414285fc5ed13253066006800b001e42ac4c7881f149e205437c9061131225a43d586a3183142f6517841d0602003c006800b0bba17e43028a3f131a197c82950bb8732403a85cc4972069290e851857f1485428e007800d001627542ff8f9ea0b328bc5159059144e21348518a56a0b3003c006800b20b242de42689a2a0b342cc1e9841d0602003c006800b20b217e42ff8605147e28ec4c680f1018240b282cc00f001a002c83990b3060220541e9802f0056003c006800b20b242d62d989d4a01f00ac014900ea16700ac014835d06c60d9450f8a572163181480750af8662114419944f588ea13d2856c923068d42962bf90a49b731c4c6dc50a58182407a851c02b005a428a60cc22b214a3062855c02b005a42a61fc8332a14f17742f58f9ea14b0d741b08a73144d428e1ca8330a143) (ReplayFast.packedGroup 6 0x6cc0c38168a1471f043398568a14315fc2f58be2a1272104846c5b50d920cca845c9ab1222421e81386bc98571dbc615508385e6119a838cab30026004400a89cca0cb070c08a50538c76413a826c84d10aa2de281ec027004a1b02808ca1d154a223a807c05913921dca802c1c1022926365538013002a00444c64c1985f230627d7c2f906be0d0a7cfc1c1022d3dde0ca80dc9ebf2c945998b290e0a12ec6ac87a116613c9e7888343068a08ac0788af89e232e847bb8b569def11cc7af400b801640f2769c00b1f5d3976005901091eb002c47a4e1b80164132673c00b19cd37ae0058ef69bd3002c7694a9780162a5a03ec00b00f901ee005807a807b002c01e407f801601fa01fc00b007d2a2e0058a8a8083002c0204a11801628426f1c00b1bd51e5e00587969b6f002c6f44d0b8016386a65fc00b1bc532c60058d0a98cf002c65846478016191a619c00b186530160058c0480d3002c0344c018c02037252bc4a90b6928fe29b84a8946f14a42834a33831605a24b1c29b04f105be0b7801d12c60e5442989a292c7258c0b783f9001601f41968a2385420bda4b1c00b007e00f451983570016258c03d807d144528ce005896300f601f41c38a22932f0fe422c8a3692c70fe42338395134642840b7c00b07f201ec03e8821146605bc4b2839507260e1c4d1898d12c61e3c40f88411446267c411862508d609fc156868b0c9a07ec10b880113aa25cc37c857f0bde265c34e8c9e92c7002c519838702de0fe403d807d12c628fc4208d0b0f0e208c10d843d0666291e0c7846a947f002c4b18de89447208c21e416f94660e1c4e68395134620841fc82f308c6208c005896912ca01ec4b1896702de0c0451f8753103e342c3c3899f12e61c5c511819b01b6275471b8992947f002c4b18a469467002c4b183f900f600fc01e807d14660bcc51f8a479bd2210251fc78704360cb2519c3f9104628cc2334a37831e0cba519c3570879288e00589630ca6342c8504a1f84360cca509c499092230024cbc973092e264a4c7c5c70a9a171200fcc3d13ba007a096c2291de21b82030c0ef0b8a0694096402d840a007e0ff8bf2801f080417e831e801b347c408400b9466002c007800d1b6e28dc0168a47001e00340058a1f13461c5451184970afa28cc51f8061003e0d7440889e51936168442a89d321560e34829898e803f003c006800b143e268c843800f001a002c50f89a3005a291c38a8a23092e15f45198a3f2156263c00f898d06fa0304015c8110053265c2d0401f801a002c0078a332156263c50f89a3005a291c38a8a3f005600a40ee814301ca25a41bd8c67005a291c007800d0016287c4d187151446125c2be8a33105a28fc509801f040e0dec7629089187e439440888050d4202ec06189e513c621b484988e11332148c8348636943f018452b8a1f14e7181472b4a57801a002c00790cf131e00b45238a230afa28fc060896906f2439251dc0c121c928ce006800b001e2694832800b001a003c4d28a23147e00b45238061109a295c7fe838f1e2228ec5398969131a15f44c78379018243944c94a23801e003400589d9001a002c0078061144600744298a570bf231d48418a32944732fc5114dd382260d5265fc00f001600340148061197e274c7cd898d147e00b45238dd313461c5c1c2884d1cba269440885f32156279451d8a37131e345406090769cbb003c005800d005201844e98f9b131a0e140168a470e2e28fc015884d134a20448558f9d13ca263c51d8d151936344410380c1063e0c8c402880705f61aec1498e5c9ba7003c005800d0052018465f89d31f36263451f85f9071e421440e898f06f241c265fc00f001a002c6e98061005a291c007800d00163c9c4c6885514ae17e48518ccd146e206440a898f092e0d740608cbf12d2081c8614f2780c200ac014800f001a002c08585fb02920e448464a3f80c2003c006800b0bba28fc50f900513463e7c4ec8f27071a421a7cfc00f001a002c80289a3147e287c2f089d51f3e269442d900f13a5401651f8a1f0bba395c0304a3f801e00340058a3f217e28ea51fc00f001a002c8028a57216628fc2f38992a00b002c006800f200a422a861c9b1122e430c191500f80c2003c006800b1ffa268c2f48a1f071a403a802c5dd0c9a4012876c96d21d7010c7648a2709c543a60dd8116a1cf1f9434a50e58e32125c6529076a1c703bc87141b182a610440d850e38cc23b62870c2e5040a094a86fc7010976125c7a650dd93ca345461f4eb180863ac286dc2fb13b543661ee80bd0645426e164846ca01f180480750698b0a41a2838c02d148e0034005800f14e6263c51b80611e2226347fe8a3b092e030484d89af136232ac48b85a1100e41c286bc55709a1426e007800b001a3c444c68a73131e01847fe8a3b018200b452386f9144641de1039077100a30fa844c48d0d3e1af2834c65f0b89418e2bb87f69d6312d42714dbf81ca10341aa4c1f8afa2512529c57d0b8d293e060903a80a70e340858cea805f042c2fd8d1a805b003c006800b00a6268c845800f001a002c02989a3005e00b44298a530f0e1b42029c061001e00340059089003a014c1c7906280a7003c006800b211200747589069183e433c4c7881710321be44b48a3720c6293c007800d001600744c485dd0f42)) (q (ReplayFast.packedGroup 6 0x8ac38686e2a32f12ec2f391351aaf355c2e451958aba121428351938032045a8a1c1bb2285428e2668577214546460c781dea31f1c8c378518d8f562cc28c5c22b045e082a8c4c8d7041d461e0ee869691df23bc6a2508f8c32184c0d4908ea30b1a745f1518385e611ba8c0c30117c545fe0e28694a2fb01743fc87f705e615e46db8c67108145ee087807aa2f31d4c8bbc56b0fed359e20e83011acd45d620e830106950406080807aa2e715ec347517183aa1a4a8b7c1c3038a0d528b6c05d0d0a076c68587fc814f029c0ab4c9d808632728b5c5f90ba9453e24b914ea2d321445915167847a1bc28b2c41d22c725148b0ca011095457e25d915d8f56371a8adc23d071e0d4a8acc4970bbe15f434d8d3722a6260a53dc69d14f5455e4278b32a2ab125c2ef857d0d3612ec37f9153130626d469b88430dbd454e68a8c9b0d7220bc2ce51518976453e37f8dc6a29b116434b514b8afa177c68e514996420c0458f4d8786be361a8a3cb5b040e2c1a531ca63160945161af83731609450e0578168a28301740088e5ca27f12ac29d513d8212175a89dcf151b3d099e1338c10a273017400980150022269289bc1c11849427e16b8de8a03f044c2eb4de980ba37a27c6c707213d110e2f384429b5f15fc80f409386d2024a4d4c2f9135129fe39a8a7e8f971d846d747c98f9202143e54e458afe3e3223dc47b1c8941de38c9076805b00940164a13804a284a221c367088540fe01c903ea03f0bec80f4eb7804a3ada748c0371d21446e384911a9b071e846c150df8bc6437a852c2fb2149410e2f3904293530d8c4d44ea194923a8287fc69d21fd438e2f190e29feb1e247fa4f898e263e224eec70113b9130e23d84c295371c8454d48878d46221a79ec7011e7944d63829066a17f1a7485f51338be63e7277fc2cf1dfd02662ae809892c707d44b15019815e40624c4c05d0026004400a898893a701740098011002a274a874c0af21d144c602e8011002a004c508512f83860d6a225c05d089537a60098de8a25b22e44bf512b83f61224369512993ca344465e5127883a38e2892c38b102d448e00b8215197d36661af8d989c47388c253512180860dfc12d511383e61bd2712c1f321f53706085838906ad364e085838d06a9360606080431b25357e00b80dc99c3010c670883e9a7732fc88f801721f534d600c81689a5f1ca463f4d2d81820d8c18e4d07882e3eba2e0c5c11ac931ce17c8c5ba15a26f2571c361040e3b1464b8cbc95bf07d410d4adb802e038a569c01703e632fa567c2f9068d2b0e00d84ce957f0d1c55dcd0704ad2ace17c8e249557394468c80dc954f006406e4a5f91ba08d2476c111016122de34d86e0827f07cc10d411b8ed6351204cc48509a1025e17c831c812b161432f8d36811312ec476405f802e05a202ec05d1586017c571811b0bfe34ba02ec05f15c60174426811b0c0a2b7a03cc6310926167203bc0b300eb03940a2405d80be2b8c697811b027e15f455385e300be2b8c04c8097012a01dc03c88b70d2a2afc32d884f10a22b6c55d808910021ffc3a9805d15a61f3c69b877913062b3c68a869b0dfe34ea02ec09701321ffc400857d0bc601dc03a80790f760174798881715662aac1ae839501e235940218aaf1316030445c812e942f1c9440b40898df204fc55385e314be022450b87290e4e2afc5678aab15a6437c25d905b129d2b5e0608322958f03bc33485c4956f085419948958e3e109e021837f084d04fe563813f22262b7a431c1fb04ad04fe02f8d348127105c608405f9b82026404a809302361a542ee865b156e1d4c02f8adf112a0d746398aa70bf618045638abf158615f44298adb0f0e1dec567813f10c6125c38a81430d8203946af89a6912b017c56f8ab70ea6046c2ee8c5b159e2b5c56385f315862afc24b87151022279468a889498b7017c56f8c5b156d2b5e04c80951b821a5403c80750b7235a244ac6c110a604fc3bd8ada80bf046c2fc8099012a37046c0405d959e125c3a98099012e017402f8ad70f3204fc696869d0d7e1be437f89a70ffe2b4c64a88e11129360e38286a321852ade04c80951b821a5408d807500f22adc56f85f91ad12ade04c809700ee01e44298adb0ffa200455b8acf0e46207c3e74ab780f201dc03a8dc11082215455d83f9155e0fa455b82fb012e02644298adb10021be408d8d831042207c2f98ad715861a7404c80951b821a5408d807700ea01e456586790bf62a9c55f8c732141447e19880ab197d44763ae86baa23717946ca51198afa365285fc711217d445e32d88e11a6d44561b089daa22717e408d5111983a34f2887c4970c52327a886c3011e29442e4a29109923630427a0c2fd1e81441e0a6814b01560472882c0d90b61336e35e8805063d1196214838700c6440c0c4818f0786119441382c719b60cb2881c387065d44061e68b38895b1c6410384ad13cd43fe3aa87468b83201c2e050fd9672370c5af50fb86ae43541aa50f9832e33cc87bc01901bd43be198832d032a43ba87ac32d21e70fac1f68068a1e30cc419686cd0d9e065429b90ef855601a282dcc4111c23dfc2e185c90f6a200c2c3858920b53dfe62088e11efd433e16c843d01061f32861c5e71b2942fe3aa8d3aa16717d42d750ab8a7206640344ea58b163a920c3c6231052) (ReplayFast.packedGroup 6 0xb6416a8dc90c46496c2d892af0bfe17cc39592b58dee4ace24084cea56302bc08b52af880e020492d85b105960b5416c85ff0ffa14bc25484810dee1cba956cbcd0f562f1a955c57d1ab14aa6008801c97f319bc0089139109a3cda5eec22b17f1101e414840697ab2f545a6835f16ed2f565ea8bdc880f101c0de8a1aa51b45043e7845706ad101e94684070c460714255866f00294a9e17d92a58976478a85bc66f002a004485b9138a54715f46dc525b815a496a950c92f10114a5e2be8f8ca51b4a5c946529f88b21a62946d28d05aa0b6494ec6f70e594906920929b909a4a664278bcea52f0b6416592930ff94a565c285eb1729286e25584af0032286a949c52f095d4a4616582d923be14bc3fe528f80ca019c204528d890212aa921c82924854a1610882aca487490c943801305a2112c94286c703f14a2e5c58bcd178e2ea45e88b01232e2d3a862cbc316322e1c5a58afd218a2e928cbc0f1232d4a262e684cea50f07140de8623104a3722942c825250a0b2c16c801b095214bc3fe872ca50b490c6e482d90102006c00b84a900ca05a43118a8f0cda133a93eca6724fa2efa941c2cb05b21ff2940d24524ff468c5e85245909e491293ecbcd0eaa2f4293dcd8d1b8549e60e281bd0c4549d64278b60a4b706240b452439052490c92d86c70cde020c042843d24ea10ec00b92791ffa1cc293cc085010610ec2bb8695030e116c93bc5610ff949d60428083002e209411d81f9236609f403181690c4649ce2ae856117e1496e04188290036005c25480650a52496a227c2fb089d49c65e48b6117762f4458c8b4b0eba49be1e98ae2a4bb2cbc5948b31226a2c92921c01b24864972936c1490296063c071526b8d461b82934cb970afa2e92933cb950d462e4a932d1df24c70e1c196526196ae15f45aa525f8036005c311816900ca129a92ec8290036129c041801700ca496e0b4866f0c4549664d589b724aa495e6ae9250a4ab2ee45cf8bb71702494e25d8886a4a31af453f8b31040e2c5a22bc4570ff9493e1c9904a9e5b3cb45e5524d97721eac5db519da4464672096c2f90259492e4279055974a2f0c5e492470f564152924cb8b17a22ea45e68bc71b062c02923cbc309762e1a6aecd5d17721a8c5db524590a22dd2921c4fb094d49065e8885317a548fe17c8342a47b14bc2535073a0e644e291dc1bb015e047291cc7550d3a409291bcbc70c522eb291ac4bb0afa13741d888fca4670194033840aa463012c0a6522f840e0dcc12b522d8832106c5f24d2186fa3482915c2290f5e1b82914c52f0a6a1a6289dc6a32275489e217846ca44b1c9c40b45c19306246c2e05223909a48864288b76a43f349c2ce857f1739478603491df23c1324636f8c911021487618488f88bef17dc882521b81b246e2729c1511ca548660859217871a0d6206ec5b314b60372780cf010b4148562e9835a9b5f03045a88daf16f1484e2658040a42317bc2f58aeea41f427c37a51fd899a10c421791fca41b132c37b520b8d3219cc2bd52098af61a62903c2dd0ea63a3c272520591723d1c1ad520398ce2102785c1cd1e15480608885daa3ff10c42258387085e45041ab51fd802647d28fdc0b7005947e63ff87f7054a0bd28fbccdf142a096427282dd0ad61ffa46bc8d7111547d626584cd002201028f9c19103bd276600a801100262762024c883009147c60cb80de944f138c51384e6a3df01a425285aea3db32fc06f806304353416682812ea3d7155c26751e98c02469c2d851e7842a0cc28f2c04b029543be10b90ef0da1478e2be8dc4a1830b2417b50978f6643027d0d0971f41446e3d586a32235478606a832ea3bf0fdc1fa8068a3bb035c03451db8bea17520dcc69903721a3a8eccc9713fd475e14e827ca3ab279c34d8cdc9ccb1bc473286f484ef09dc00951d392520ed28e8c3ff0665473e26786f6a39b0f9c1f2806887e70fcc1f88068a39713bc5fe51c988520d4a8e3c4bb0cbe2dfa8e2c7ab2387197c86151c1897637128dfc3670606088c84a51bd86ba0cc471d51bba3762c4c3858bb6a3771bf438b8b14a1572efc38b8b1c80bb017485550ef80ba43ba87ac05d21e943c602e90f0801701740054ed380ba3b4a72ec05d1cb923d602e88f49c37017470d4ce780ba339a6f5c05d1bd52a5e02e8a9680270174009401180ba004200ac05d0029378e02e8de28f2f01743cb4db780ba36da685c05d1a1533c602e8cf0996301746584c6780ba319a323c05d0c8d30ee02e8c3a986701746194c2580ba3092034c05d00d1191634d86fd0d71190e02e86450c8601a28dcc5f70b6546de0c8904a9b5717946d5511d8d3a44728dac2a906653cde02e80151e6d46ce2b1856717e11e6e02e8de30f3546c620b8b748a631a4c34b85310af546be6cf8c17068943ce02e90f2a35b0aac1548334a35703541c9832e9e73017400a8f38a26f01741ab86f5226e1bc2691c5d70a9f02ac08a4441882e10745bc8e3316c9049e0938f3a825b0d8411587010d36081c35e89a7136231045f6887f122e22dc3718343068e04b4129831b063e153c0d5828b088205fc4498d22a3530b5c11f4f719ee2171a8d3c05d0c96193c03451a5802e314c1c580ab13e1468e42b8b78a34321545b7519f80ba004c008801512cd46768268bd2a3372d4442a8b62a333))) (q (q (ReplayFast.packedGroup 6 0x2dd2978c64100d14ac65cd857d1751401693c86c7080e14d420686f925d6006424184810946208480292f50e4a1f24978916b25024ac4217843118ea00543438568a5e34bc4980843707164c0e5398d3aa5eb20849205005a5d6101c00c882124f2128c24086c70a6a189424486f90e461ca432092f5086e4c0498185d50bb617ec8025303a5fe38ec4268b9b17162ea42ef92d8a5ff2e645d38b890bbe4bfa980d0af23be037c97dc39306594bd632080690c4a4bcc97a85dd0d121a1c97d92ff109a2e6c5d48b1d25fa2cda97fcb9916c62f2c5d38bc5166a15f469386a305f63f3297ec37b25b14bee941802f0bb607041a6843b05e611bc1e292f7109a2d945cd8b1d166e2c041bd92f985f6204460d8f60a5ef2e645b18b1b15fe2cd4060837905f641d297ac01b233a0bcc217843104fe0054156857708aa1a5a979d26523394bc60cb819906654a460419290a5d7101c31d92eaa5df2d5c0788aeaa5db2f345c58ba9178e44d45e852eb99e6101a96ec5ef0bc22bca96cc9fd1a4d4b4e1c48330a59b0704963c1bd016201ea957c3d3079a2c8a93cc4070c7649e294cc53509514a46042843ca50f1bdc6ae5279880e490e29a84ae92af255c4d34f7f86024092203c825080d324e879833288af4a645e94407905220849699279080e115c2528c930e523ff421e80850af617fc94f8818992749042038457094a128c96992790d8e490c37c8723192610f404282d9059601f426892870cb635f433692af0ffa16c42b586850166033496c839f08de0f147bf4d7da3be35f2943d279087a02146e482cb05b2122465a86230bba02bc2ed86010ffa0ecc2b5884d179a2d3c5d48bc7163a2e2c9438b0099274b4c93c9243085e42dc64951f59fc601a2649c4070e46115c96992790d8e122437c92dd23ea4b1c2ee8601076621345e68ba9178e2e2c59b8b010d461eac25d8c931a410ece5e58b89178a2c6c5d38aff0d461eac25d804307651b6602186d88e572e1458b8bc117464b3457d4457a5a6101c36392430df21cac22b87290e4a103494892eb0cda4ac2975c65b24f210f41ca832d23be128468c807d0bba42bc065866d25d34a2c427926920a94b9e5e68b4f178e370c58e5291a4f210f40428d031b921034311925b215e4a44958d2bd109e2d945e68b4f17362ea45e38b1d25622cda95ecbc916c22e945a58bc316322ccc92382fb0d461eac1b08dd4a5630bec94b52918bb617542fe901888af1cac93c843d05960b64969840709124ac422b92410cb61be4391866d0ffa15ac9728b9917122e9c2ef92bc88af101c969872b25624b8c398865b24f21cac21e82d925a6101c3639291065a0e4c22b856b0cda4b64972c84d179a2e6c5d48bc7171615f488d52d997962e245e28b1b169a2e9c57f92878d464a1a958d279087a02146e486c70c46496c85792e320e7372431184890df2340c8398c7d0ad614bc2538019030e1a4c2ee92bd109a2d945e68b9b17522f1c5c592b1166d4af65cc8b6317962e245e28ba7166a4ac617d86a3246943f65ae90fd160d41ce2ed85d50bf64062395d2d3085e49e420392430e561ca496f92b10cde00540089072a5631c94120838f0c464af463a860525620d5a95ed2d90bf24af2395c72b24814a363e691308e57101c969872b248610bc391824124f210bc3378015247a4a32395d2d3085e49e4395924118fa14bc2bb8015094d4b8e3919240a5c317942f08b7a8e574b4c921842f0e564b7492052df8a52120c25352bd8bae4af42ea52dda4f24b4c921842f25b215dc34a845b03b611643fe90fb0ac24b6e8a18622a5b34504900cd030bb547d693283870a520cc492d86228e5749e48fa92010bb61cac8a08351030e1bdc2ad86949e232d047888b0ea5af477c19952d390424b4a96acb63166a0bec1db52d3880e4674968c72925014b3e06780b0a59b12ec7a652cba23e0d5a795cf2b14394b269308b5116ae2ce45a98b5d160e110c5755197972a2e3459f8b7b17262bc48cb8b96a4f3020c6e49278a5730bec1e383b6880f20a4203529d934e1eac4ab52878456410a867c7ab10952fe642889d28e573724241807e880f2084203928725722fe4964843d219e021416a872b0cda4acc94e5147a28e2c82964cffd0e654b1e9438cb50aab37242aa868ea58b26ac4db86b924a94b0e4298b60996b4b0c3114bf9a572101c943840d09121be45fc843d010a0b6416a82cb0e561ff4957865b0cda1a1495a92c50b6202cc7288d1910320d7443b92591406212c92692571362245c8c68dd1196a0c741e99146a31b463459752c5a50e2fe421e808505b20b54395866d256a1cba8afc75d22bd3dfe4268b65179a2d3c59b8ba9178e2e2c18083650f56179425d8f7f063921de5e68b4f166e2ea45e38b010f562acc43b884aa587496c2d84bf9a572101c943842f1ffa2fe420392b91ffa10bc9438f730e5e4b0c34a818708b600443e087fca5871fa42bb9130a5830e1c4f852bf8bae17548a092bd8222131c02052b9a502101c943843b0e56196c16582d9086e103424486f90cda4abc8ce8727199a396495c8b65177e2f345bc8b3717522f1c58e8b011716279c3d585e709763dfe7bf890ca5734ae495dc85116dd4ae692b89a7192a21444258b73256f1eac5b852af8d021ff2943c083250d1cae20380850102) (ReplayFast.packedGroup 6 0x2efc5a7930d17522f345808a7712323042938d27116654d263939280a61f08f41a952d18bfe496e68c9280a4b3059c09b85ff1f82026466a84890df2496c8028f7300ca14bc347869925b6196c41288191aba0d7409e81b9072a3ff423187fd0f3e4c5c92c8a031096432c4d389b11882245c87e841d14c5496e04c872c9ec7332448d41378956026641081370c76026265ac7a90dc9026609b84a502ce1c94394925b1ec620942ff8ffd25a2026465a92db8cda4c3a968c5ff0b621c943948e511e8a155432d90c5109e4a2a2aac5550c4543165c38ba516662bf42f390c48c432c0c0f38b1e8133026431091daa4b704dc25281670d8e3d8c1ca91df065932d62bd80830ab232d27b1d2d102cd04de0b386c7080a3d8c67992df00ca019c2978825026e48cc96892db24b64a5e39287291ba21be48cb860526662f1c5e88b1d179a2ea45cd9297169d4cce3928729109e2d845e18b8716322e5c5d28b3315fa4ba683683d31ec1465e40c868f0732196c8cb52db8e520e3c1a990c108cd496e2fc866d249104de29792df19e61c9439486c70df24a041ca8331026e346484285dd262a06cc92d86230cb64ba2924d2db0bad04de1ca81371a75465e9459197109e49a28cbd249232e213c5c38ba50bbe415298ac6051a3104de1ca833119c604dc68c51bd976e2c545b889e7165d3fe61038ff913cd4416199832d072e037a85bcc9b1a4d059e0b3863b19e53cbe2ea8ddf8962221a648c22b1bbd0ece95793331641090e083914082cf208485b84890df220940b392410e463cbc8de824319222d8c5e58b8916362f145a68ba709761eac351841d060246746ea83b306c20db42ee8b35220a2bfa648cc91109a4d049899314a5e703c473351bd9e5e42dc920872302ce209436386f925be129c03292f30cda188c92d91431a36176c2ee85fb096246f45b18bcb16362f145a68aff0f561a8c20e830106da37528ded1bd102227a44dc9347909a4b9a979c6f9104a42dc92087231e5e4bcc98fcb6317962c6c5e28b99169a2e9c1808dc30d4615f478a52f3894e14bc8ce92e51f17196c63e4f2fa16e49043918167104a101479782430cda3e2a92fce891a753e2e253806525be497c31191430bb60d6c268808504813cbe85b9241104a101498f84a50e461b1c24486f925e646746488b89076617747ff85b115fe035c1c681dd1e5e2a5a1d9cbcb178a2e9c5c484bb110e26ec1d883b309ba18040ee8f8a992321345e38ba9163a2e2c59b8bcd0f561a8c2f2837b097632429a2c7f508d94c4e9898fff0bd22df29a1cb5308262d9a9a0c60122094c7e85b9241094e14bc96f872302ce20943638405263e467463e865b25ca2d8c5e58b89178a2e645d38b3505f61a8c99fc57d0bbe470298fd31f24b6188c337919d070e4cf417887fd213e2a4c9948358a67b37a48a08358a63f4b4c303931ea677175c99cc56309a133d61258ec8848719b42f98cb51b9215742ea40af815e00f20b3c825216e1b1c20280830102372414c92410e46134465c8cf5094a4ce4121919d0ce207540d981670d261fd48ef8601073e11b299cc0831b921c8c14c840509121be41ad835504420d748ce8e350ce207540d986930ad617741d9881113d228544dc872b10ca2e0c58a8ec915f133d60418dc9094e14bc0d94299838606ec31141b38ce24ce431141678c4633d40b381b300d201ec235829903f14ce60d98694a3d3035c8f453379742359457c53359f1a2b9296ed2dd174e2e642f18afea5bb4b745c685e915e10aee1dd83b7057609a2999c3d916a138860c58e20a66326e48cc532f89764662996cb5716822dac2078f10a6572cf469b8b46a2630c046e24a47832a291a46bc8d704152a3e1808b4c942344c45478a10a65302ac01e50b7904242da672cba917362cdc6728b00a64f059c03d53258cda1752991c84f16954c862be9024a16f42dc920531f86620ccc947845f0d314c765a8841716714c6e1e983baa16f209485b53198bb202ac545514997522f1c69b8b8a9ba337448a45309883a2cfa85bc821261212a429790b6a62f2e2c5e38ba9261a0a5c6c6cd8d10954c4e57985e515dd42de33786710e5e46749888013216d4c463e182f10ff9397698880111cba37a41ad53118f8608f495a530d96ca10745a750cba622107498949f7829a27dc8658148a613335420284890df23dcc25484ab2612188c032852f22864c3c98685dd0c024c544268a7b16c62c6c5d38b4d15fe269c180841d06da2fb4608531596ca2f4c5a78ba916020c0420e8aa320de304253dc84d177a29ec5e55313a6262d6a988d31116894c4e53d8b5ea6232d2454f8a76a61f188c34881b319694c362f98d1aa6172d6c2098b6ea6133dcc254862300ca14bc8a1835b0e5e37c437686eb047a00fc2b4816700214c1e5b2841316f14c161038b3699ab18ec66a52eb802e086a202c82908094af695e87a90f462f0295ecbc30f562f2293cc66f0ad1401639484a89dc70b4416582ac90ef3b8c5cf445197522cdc5a78ab31601101e0e09140880b209493c86c7080e14d420686f9200a196c0e292eb260a1ca4392804b0cda19bc320867f0c7e19ec00a806905a20b2c1569307080a10bc22892bd220e213c43b5307999a477c21b5305a5d64014203863f24820714337867d25060052980c85510a6)) (q (ReplayFast.packedGroup 6 0x18043d582fb07a616d42f98aff01662e9c1bc8d9d18860c72726c625180e18ec2028a5915422b845e38bd316ca2f3458e8b8b166e2e6c17d87ab0d460dec2f58d6b13ca27a44f18c9b128a26e464a8f170b0215f4443922b1eea354c5d484b91e7e2f94017884b035a21ea202c84d178a2f2c58d8b89166a2d8c5cc87ab07a60bec72688b1136a10146ce84b1174e19b401785d50bb62bfc2ee80e500860304962c379025d393668889d71ec215f457f802f174d301e6e88c071c764d1c42689bd178e2c745a7930d1c99301e6e88bc517962c6c59a8b4d16c60d846e1822b083a301a95acb8b09762ea2957c22b1b860be460b90949b3f2f346cf8bd0a3c30e4c8f04f3780223cda952c013002a00444ec85e513254a5e31e92f0a48717ec8c352178852485a65cc42b197145362ee863b0b5d36562ef8d949ab3085c64949039126240c1754d0589fa268a50dc7ab1ab121ee4268b9b178e2c745c58b0106f6010c69080c11a0918764268b368b2715dc7f144af8aee4532202cbc5110e2f2a0b3c39513e104de04c8167026e14d431d8a1a82cf04dc31f8167080a490c09b4405a5c602660b381370a6a0264257427f96ee0f6459a4099826e18fc13f81370a6a059c2c988290132120400d80190d8e1874202848922d620943209281252e21ec8ef910490f7038c6e8887b0c0a07741cc923090f74ccc43d5297871e31d41a986892136090213fc1370c7e490441281671052026400d86c70c3a04dc29a8625080a122437c9297233a1904034827f23be4bfc4268b9b17162c745d48b370bd64bf213fc2f308d60ab4345827f05a63f8a94bc4810a6a189424485d50bba467432086890bf64a4c03483c50546477c23692f7109a0d745cd8b65163a2c0497c8b36a52719043448fe99fd201a293ccb0f17422e8c5a0822b24d521ee5cd887b0e562ea2938c68b08d54946586822b167d465e4288b72a2b715dc93c4d578d360a5a555c2f3239a0ab250dc725095d187630e81368b271ca425742999b3a12ec6ab416996a62c2c5c18b3d19222d9a0b3c63b026f101409b801909060a6441081670b2620a431181870d2a14bc2bd808302d24a0471088130d25164e24188290c461ca42c98a1b252606ca2c9c4830032061c2ff869282cf20a42c98137104a0a642028aab24a2006c00c866d02ce12248ad84aea2bf3574962515b80ce1be4396821b2502456c8cb92711ba2457a8cbd34d1a31059e3368aab24a20214241801b00321be43638725094215ec9408167252e4d348cb4167871e31d487d860502cd2aae9288085093e15ec04085ff15561a62951c5670f9949463378671002947665cb8ba5169626a457e515f909e2f345cd8b1d17522efc9518b36a1b7436c53b8b30a1b729dc7628b169cbb2e1458b8ba316622e5457d857d0e5628ea65fc26d00d132e6178846a8b27208409b86710cde0054412840505321c9c33687290cb6006c00c86f91052397494984af00ce086c2c988130c0a1a0c65f923326fa32e22c9c4af091248a465c8d5d05e2077468c8c750ffa37443cf8593262d397639387290032122437c85ff0b622aac34c87f51cba41cc4288b6f16e62dac5b8915f16cd41ce5e68b8b178e2ea498387ab1b1a36727b1c85116de2dcc5a88b7116122c8c3ae92af21b52aae00c85b11032063c555813d03bd39765238aaa997335745718bcd17162e6c5e3938117512b8e4288b6f16d22dac5b8915916cd29ee3958b7d0bda2bca395c5df0bc62bba2c9cd5d0e5628cc92889a7135e23e46558a7b0afa164c2ca8b7d1b7a2bca53dd375172928ce5c08b910bda2bda395cd5d146649444d389af188223e41d8872b26ea15f45878ba11b862d02519cb8117222e7c9528bb685334bd409b848315c6208441288290c4600640c3840509121be48ce86950d26397429787f50bba0f1451991df08da0d7414c8cb916c62f4c5de8b1b166a476453d4cb9909a20445b28b37177e4c1489442998906120414c8cb9104200640c386950aee1a4c8ce88251052128c39186071c6a41ca72ec46b0fea1a52571c821105204dc32d9241104a19b49c1919d0ce219bc00a82f1080a122437c872f262239743e1852f25261a0434292b526fa11b411083c523be0d747b1884d16c62f2c5de8b1b169a2cd43ae8ae29ec737445e6930d169e2efc9828b370d3a3d8c1a153838df2128c39192e5a5ca2f2c5e28b8917322e9c35193818f564aaa9bfcb990afa2e9a6a8cb3f1aa22bc29bec66f08d60bc400a537ba6022f3c42b8b76a55712ec2ef92aaa6f32c9c1038b0ca6e74dcc5c25377969a105c5bb537597362e345bd915f17254dce5ca8bc117464a549b8c57d1a6d4dbe1038b1a97b72f6c9b6c36b06de2c2209bc829026d4dae5a48ba313522bea9b4cb150f562c5a9b3c5590ace1ff29b2cb49082e2dca9b1c5630ace1bda9b0c27103f14d7e4278bc890f74bb443d8ce4a6bb0be47c6535b909e2f0a982d30516394d667b68896a6af1e8c5e85355a3622d2a9a9cb71082e2d1a9a8c3e3249d4d3e5b7875d16e54d364098605197d4d2e3388622a5b726e46e14137904204da92cca75156a2d6c5838b5d025a2ce266ac04309c1059e14c8116826f059c09b809909121be466a85ff24b21c9c7b984a90a5e209496d927d25a24d247fe8e51103237441ae9271109e) (ReplayFast.packedGroup 6 0x2af45c28b7b16a62e04577875d0afa4e649ed89c314060c241838c290e92212c1318669112e40fc43484751b8d343e63a85dd071e1ca46ae86f90976343c2be8297136a26ec47f85c701ca43ec1ab801703e64d348aa8b5b1c962cb2687cb9527da4fd407f8d9c82cf357472a8b5d176e2f045c98b83178e4f9424b875d0afa177c1c790251a720bec059835506a62cbc68781669cab3574865838f1caa2d945e68b9b17164ab46ce857d0bbe12ec4da910d1c9603946718b369cab0e3c6ae8e5516162e145bd8b53170215f49ed82fb06aa0d4c5929315223e04fc841c3f521054f6e3ae838f11f2275c4d389b5223a24fc43281fb164a088498a92ca9cab0e3c6ae84bb27b60a5c4da89bb1a2a23fc9fa857d0bbe39542e353f5871e2e545c8911d03f64de498a8d3aa7b712ec6ae93ed0afa177c72a910da08e08841a950cb9aba16fc9ed910d261a0a5c4da89b91a2a432c984857d092e4fd44695309a6122d529f3d3e70b41307e6ae8c1f17422df45d48ba3171a2e7c9f9875d092e1ae44d38c4124f210bc21889d8983f10346ae85b9183e16fc9f24c1f885e10c48ff919f2272004c0088015155e27544c98973133e0bec2be84970eba40922dfcd5d27b6443414b85bf136a2d945cd8c1f169d44365858b8516f62d4c59e857d221a370a2dfc297136a26f44dc8923140a212c2df857d22aa25149facb4506022d6a2dfcb55167e4944180834b0b7e234a9edd3ed27de4c7c3d5857d09762c5c9ed8b48a7e71eac5d14e259c4a314a9f8c02f25223ff439493ed249a45549f7c7ab17094fb63d58b94a7932d945c58b1d16f24f245a753e59aba2d745e093e5178d4fae15082a708d54fa62f08b9693fb17844fe8d32a7cf060431b53e5976e2e4c5d08b83168e1d7424b830126414f8e2bc863d18f94f862bc91dea7bf12ec89d53dd86c22cd29edc3011e2a46629ecc2fb2275390678b8e40a05b03dc05d902ca7af085c36853d596d22c8c41f8aeca0cf2d745b08b5316be419c5ab53d3965a1a6c59753d196ea0f1c59953cf8aca1584243807ea79b0a7c13e53cb836e07040a54c1f8602307a9e0d26927822d2a9e4c4bb278f324460b9198a78b2e4c9288d50a7872abc1e9919ea22b0c041e99114a7830c044a253bf86f627fa9decb9b0bc22ea29ddcad127122af29dcc013002a25ca4eec76113b94ede9da8b808c8716d44f883310422190a19fc6e3067e23e29dacbb717224dc45cf53b396ba2d5c5a992611a6d4ec618083b6a75f076c34a53ad820a00f29d5c3c51081091616781f70489266e072814a8c6f01644cd8636a7530d946a753a7831e06441974df99bf22e5a9d2cba5109e2ea29d1c0a3018d4876757921d17e94e86210884aa73f1af464b8d989dab071476a539d85f21a6c10383611b863aec4da539b85f623e29ccc57d0d3626ac49d89b711f629dc2a88ac710ca0c242488e90a2db0bc43df916ca72f02ac10890faa72b248c1a45061860241827e5c6011f9531866308cbca7271e3c9c8c3fb10814e3e8e6842b08d500be017872e9d7734546888ebb12894e3600b80de930b3484060898513c94e2e5ab82fb16514e26048808b158a12ec2724c2b9856200c03c4315862a1682280c5790a0135ee2d2859d018635ea9c3c68f270b1a540ec8606a7070774237537d8f6a12fc36f531784820d62942c27325093ce60088f38a5e307fc12d52e585460bd23bec7bf05e210ac8b6846a8a031df409b8500a1df08a43db88b69f171d4c35d45018efa140431e853a923b00e401b86e281331be4244891d01312b7e14d8ade9b5712643b786b89a0b0fa4420449b928e126a5ffc2072239268e58981e7168910162f985ae830f0394098402f904220a4412887b0df249048ce804b080a00bc5ff937d070e43bc94b81871bba4c5c3cb8069152e14ec10a8d04830f4a5c0c38f8b25c900be43d86f9109a2d94978838726fa43bc94b802f1bba4c5c3cb8069152e14ec10a89a2805f4a5c1c38337163a012c43d86f91b5619b401786951a76448c0ed86c521f601a429d8111134713f44d24187a52e0e1c017866d22461a5487d81db022201a44d184fd030d48469088af10be22dea9c0cbc310ca2f229bec3870af21fd42bb91df23fe119a9bad1ff06a943be03390eea68f15e4034533396a617ac5aa438387020e0c572531f96ba1eac5af531781a616d26c3c3012572361c0d380a504613936081803c86831a9436f40898bca12ec1a080888a870cf44b88e4c835b150c27241a5835a069297ec1cf02654be61e982fb07694bde1bd838515cd3d9e1148f66a5eb047c07e41a5834a04c2726c4e309ca14642b84dab97162f1c5e687ab175236744dc89e9137623fc4da8c9b17a617943518aa114b220441c28b0103ba301c5cd92e50afa19a46d58e4d12894bc658e8b65178e4d1c5a7930d137a0dbc11589231c714b8e334884a9c9b0c1c0728143061202cc07d85a11152122c6a94bff96c62c6c5e58bc5169a0c046e1822b083a26f4491834306960d741b680e515fe07745ff814b0bf64c7a603c63b268121ee3618098880b3934603840517a62f3458e8b8b166e0dec43d88110be21794580802f175121ee5e387ab171627a44dc88871b3a12c45d4866d005e176c2ea80e50bba17cc43d4405909a10145e28bcb16362e2459a8b630b5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44568928a8310a22dc45b48b6b16762bb45b393ff16113d8e41291151ec621445a88b6916ce2c8c5b98b090afa1c3417d86a328331eaca05541785422002a04c21518613c562ef857d0d363c528bcc6051cd136264ff8b1892970c041b48d888aa31a6c2a88b7d1652502458745518d3631ac2be872b11f22514a0b89a7121a253c4c189b5283236ac4a58a6327763e5c2a89179245a2c2c7ab8b24a83b2edca0dcba1165e2c5457c857d0bc64fe45c154198afa1a6c4a2891b136a30448bc8b3ca7f30de451d4c6987a60bec2ee8c6927ea505c9fc934d19b14fe634d857d11f2251448689b51ec245e458553f598d22dec9fa8b8ca73320742fc860527f2506434d8c6927322dec66c8aef167a2c2c2be830120731074078836d20714fe658a8b93176e2d1c5c18719083a125c9fc5419972233a45a28af717022c4c2be841d25db12ec97654178d362bbc579857d1e2b3c548bc541586be0d8c5765413860240dc64840938602251448d8092a46b0a9c03451798afa1a6c4698c13092e1bfc6ab92350d721e7c8bc4189815a062406f54118e02447260ac807182a0cbaa07c69b092e3f329cec701273950261e98d46a7831c3458952e9942a139a8a5cb2f164e2cb4594914b164946be5968755166121ee410887a9f9b3f342ce5031892e327a43dc87b178e059c9ad4dd586c20de4574487b90f600bc81881670df237545b28bd1163a2cdc17d92811dbe45ac2fc8c751602209425885d7169e4c341bc8bcd01ca46ba6ead03110f600bc0b386f925d237448b585f9104a12c440c835d109e2d8458c8b4b17924af420e86a31ba94ba643d802f02ce502243dc02f278221eca01903102ce1be49748b6517a22e6c5c58ba9166e0bec25d857d227650364128bcca5d340c4017804b02ce503497492810c0a07741cc85310106441aa06c167206200bc53992e9a2ae213c5b08ba5172e2c645c392e915f9502e78a82969b0f103c6c354098bf231d494054078f522f42818d3c1206221eca01802ea80b04dca01c63b0bfe16ba9ffc4bb0afa4bb61159394a553004c9545031a7fe40c2820d0410dbd40c6412802f2782059c8188b9b17522e2c5e692ed0afa177c25d86a3137623fc2e380e528062d3c9e48def262a2c02a01c38b280540c6412802f2782059c37c9405257a213c5b08bc90d4640c2a02c84f257a0e2c5d28bc9172e49a45c392470bbe36744dd88ff0b8e0394a01ca73224643eaa00d32913e14ffe0b3802f210a4a029fec2a105460cca9fdc84f17753dfe24b8f7ea783059c396503196322d2c9e09030a77300449dc4d6d83f635b20b3c82502cd4fe65ae83011742177c57c836d01e2358c79349f781b20e5c30189f6a7ef33244da52e985f64ba29a6c69b269a4fd625d915522be28e45608a81161a2c9c578837913fe244c48689b920b6210c6ab5399a7321a6c25d9155161a2cfc9288af1060246641b68c171aa14e566f780f106da4e544c553f1921a279a9f3cb0f16d62ca41b982fb1a8d4f6e47f88fca7332c3c5c68b4115e6125c2f68a3ca68b012c1cc81dd0c0a052c34b910703824d129a6cb0f171a2bcc59482fb07a649e61bc8d46a4df081c47c89a7187d457e2ef85e715e13f1e24b8a3c8757125c197832d016607ec1d54da79f8e2c3a51ec043083a0db46d34167805e059c31d85ff0d1e16bc3f7813682cf059c51e915d978e3d8e4288b70947b00bc39481671aba1be43048a3d22ba17e4666881906ba432c7b18b6517162efc58e8b79166e0bec1e38d46a2bb3574865915d17522f3452c8ae117162efc2be85df09764ab424b8dc70dbe1d7c3b089b519364f9c693515d9a1e4aec8659155222b21445b550cb9736307e4288b68947b00bc3948d5d0df215548b584b1147a307c5b28b8b163a2de49e38b4e983f307c687c85116cd307e95d8d5d1a1e125c60f4d0f96be2c5c5a493c716e5307e3ae915c947b2da45aa8b7b167e4f1c5864555a196343a0b3c02f0e521be42aa8167147a2d7458a8bb717822e4c5d08b83178e1d742fc9085092e31d4597926f168d28f60b3802f0aaa1ca437c8a3d222a0e3c63a83530bf23364674822117522e8c5c693f3092e307c45b511582ce00bc39485550df2343c2fc908522d6346c40c8dd1096203941ae934d222a2f345cd8b1d169e4e7459b51159ba24d3488a915f24f22c2c5c28b3d273a2c929a6cd5d168a2d6c589924d083a375293cc49724ad457e4d389b118822fb448b90fd1cce298a88acb55172a2cfc5c88b0d164e1d7488a4d0f96fa2ea45d18b8d173e4fcc24b9279183f03fc53f4a3d82ce00bc39485551aba1f4437c8d0f18ea17742fc860519b233a45ab8b0f17522e8c51e8a85171a4fcc60f8af3092e1d7429e8a7f1b8e457c4d389af096a270c62083b118523dd4764921d1cab144c4b585709a1f00bc2aa87290df24a4460f85f91dbe45ac68d84d10382112600c811482cf00bc39485551aba1be42dc81670892307c5ae8bb717822e4c5c18bc727ca15dc24b875d0afa177c1c78a7f204a34e44d782fb016632ac597832f1a4e115431286948aab18ec2ff8e510b6234642d78f450aa911262dc802f0e521be40b390cb183e31d43028d0f179a2e6c5c58bbf163a2c049568d9d0892437a687c02f18ea18142ee853d081a1ca46ae86f927e2343c5858a3514fa) (ReplayFast.packedGroup 6 0x1ca42269125222a26a2571d44122d22084a1e910d2196012432d944d224a1be44128ae320e551362be944d16f22d3c18089451236324458e544d90a22dbc8ac8b66a19720848655169a2d2208459b544b903e4632a24c9b52331511618091c0a8872bdc5a2894b9aca35dc4a553c9914203129b5c7530ff126a69e48ba88aa30bc43bc87bf0ff1115e22b855113522d74351882516bd4b264288b50935319bc338865b288620849648bc707a64d6c4c48ba11726196c185810305e22be44d48b47071e3cc42178d5d22da11b2964c821100a0c2c34d86a325924daca0683d3109e507c5c39371130634440258b191ec22bf40ee83992889511e34d93faa6d70c2c08194471e6220949b55447977e2e7c5c08af707a64dc44c18d111ec22c4a9fdd3fb177d51163028e57220d510e410915d0d4620948cb8bcca21b1a6c95d8bbe8aa3115c33786710aa251048868b93174215f45ae82fb11f2243418583d326b6040c57c8f61162951065b88851221b20845e3455188ae19bc338865b0aa250fc5aa919f24c22d5c1858b530976177c8f18dd1071e10bc1aa80e5221a1c34583543f904250e2a1dc85716c150e65a8885116c915464108550a7eb36e4585534d96d6215c5d24cbb90ae2d9a2a8c2fb08ae19bc338865b061650ec9648551175215f447e88ff2871154618586710cde196ca1d92c905f61544a0f857d11fa23fc9b8884f170d31a62be8dc5109e491a2a8c30b28764b2417d81030aa21be43948c69148e2e7a634c3d305f60c2c634934d16f931a62be915911f22bbc585890d1ec115461e982fb0aa2291c5798b9f1e6220945a093f3083a32ec6964a478afa1cac47e8dc511fe12ec9db8ed915de3cc40788b3c8aa30bec18586af18d220741ae838f0aa1040e0ee83990c0a012c883814d0296040c8a080e305e210bc52352c9971a2e6c9f1884f172e4b244278b9705e250fc9fa52c997223cc4394882522f24b22a1fc1dd07321814236804b085e441aa1dd0cb287650f65b58851175150ee2be943b0afa0bec47e88ff26e2343aa1dce4b130650e69b88b8aa86f2dbc7e48af6a6d72f341e9936aa7c7004400a93e2a7cf279c6638c909327004400a801313254f8e00989d4a5ff2df41e393e69dd30f1c17d8fc913ce2b92747c2dd1d1d21ee2c384bd1b89115e0248bc508ae1a8c4128bca88af20840248bd324822094a1b804917322d8c17d8ba70afa25144c188fb1386202449788f9121a25d422b8bbd178a2a7456e8a5517961eac43d8ee915fe0774349869517124f8c2ee857709764dc486685c7108e19a422792f9029e029413282630c46225c284847110d13ba61e982fb018240bc7b08321105e18c43198749050a0994774487ba86e01245cc8ba710f60c2c3128641252e40bc3cb82f315fe389c3fc81dd0f9e4bfc16c848908d60a9c369445780922d8c43d882108ad3c564e288d288af0bec5e2845717323c545d35437904250da78acf15171150de024919c8823104495c51ab8186167a00fc701003d02263848088930b17ac4c251598dfe456281ec3f72355355e37f8d5697bb1c1c5ee446587da11926b1c5e31ac5007e81e801e9f43177c7d052578d5e495a670c37919c1049e3808126a68b4d148bc4903811e240a957c373255d4a4e31e9292a5b3178496c4eb18e1a3ac2877c70121dd2aae0338aaaa7f317b49fc4d6b8bd635aa915c6a3245534862f88d20a6e3177c9b854358f1e3f8a98dc2fb26354c962f99324a8671bf440841478bf6051a3cdc5390f353d061bd8f409bd708f46f54bd586162f52989c38718c54a2640593128a2b158c94444f58a2a13d287cc5ad21f128de2418a3680bb0aac02e5337a66e2d1aa18cb8d16d22bc44a58b3ea85f17f440d404990420122a16c31d28574e6c4865429a73624347e4542797722e146a38b169bf737ec5c6404990f631c40245425982e1b92a11cc171b855086a10870d0e0a2c62a10cb870e0e2c2a7b1c2651a99012643d8f6318fe0122998cb5517262e345788b3f26122dec586925101e212ec8ba9395123e200c99850f1842a43c2133c5350d9501267b1887b18b23d8c43d86091ba245e40248b6514b22b845cd8ba9166e2d3c58085e306c603c49868e6704ce246c1e783d1193640bc672851f0c6d507e4278ba4809321ec8bc8dd1104a01245c68b5716822ca4579841d07a603041b1831d121a2fb4788404990f645e46e8941f156a2d745aa8a7524c22c8459c8b5f15d6275c2f180c106c603c4458891b130604bc82c82bf159e171c4c78893045612ec024541f90f645e46e892c9283e2cbc5a38af907a61074133541f90f645e4964857d1ba2507c58f8b3115ce275c2f180f11306171c25d8b24a83f15f443d917907a6507c5748b490d46202448b8f611609507e1e9857d10f645e420e826715f61a8c4eb89b515de12ec8cc8ae484cf03041b18266a59337445c98a3915822a045938b3f26122e549f68af107a62acc1b1891b0a96344449389d71406405462392f90b0e212c0f282630cce19a45f34f6390f63d8c5cd8ba90afa4b245bc8ba9178e449422693ff97162d3c580844316394b267b18b7916ca2cdc1e382fb17362ea42be8bc710f64b247238b1d16023d84412890d179a1a8c47c52c99ec62ea45e38825179a1a8c9e44f639ec621ec892844d2592)) (q (ReplayFast.packedGroup 6 0x1a2a83ca130b4154160d181a10689540e5b585e116d15406a598b98a9ff2cec5b78aed060253a2a7ec69d1efd53ee15282ab08d553e610b86cca553005495454f38ea653cc54f54f78ec61d94445499f802a0044009899ea9eb1cf41da54f3842a1b32a78c69d16dd53be37c86f2a9db0054a4b54eb890a133aa74cb6b16e6304434e9036945f2e345aa8b3f1bf628bca1854e791fe171aa72c78b0ff5538e39186eea89b0044a2654e183ee08faa6fc22b04b152c64458d4510d252c407b82bea9bb2fd44348d45117e09841e7815907750a6e14d827a89b3041c26c4a53807200d45298a84a963224c5fa80f7131d1c765ec8b5e8e371c6c38e8b0a8e1f1c3c5e78bbb0e2a2e1a387c70f29622e22a59cb89092e2ef2387c70f2965536e5b390bf16dd2f665a990bf16b50dae1b58bd8a9b3305c5ee43c987922feaa6bc69d1b89535639293ee9b6b00d46da54d388ce11b48e691df0556064420554d196a24e6c59154cf8e2a2eda97fd2ff16515336572894b1609532e34e939aa9930bcc3fc54c788d604f423354c5955a3ea455454c3a74a2d6a8dac44b1f861bda695c05d23692f5e5df8d2b178d2f565ea8bd71669530610a86d0a97f2f4459983d316c152f65e6869d177d0b1e16389629a4b2e2c5d48d25177d21ee352887a89b30e241aa4187896213640c354bb8096050aa5ccb71165e4ae45ae54b784261b32a5ac6fd0e122e02997cbc117462e149978b16a9671c6c5c054b18e222ef2a57c6c3026d52b65e58bbd0eba2f4aa55c7150e2e2c2aa54c13710421e52a53c37315c94fde34d82f92332081c9fb54a58d365282a51c0cd0b6517064fc8cd1127617046e654a1a932201c221549f96e22bb45b58b671612526459d549da37a2d72a4dd4990976200c6f75499897608ac1b680f118b64662a4bc4cf27dd52566188e8b0432524e03384a6a9232d445b0885d16c9523e5a98b610e3e2c1a8f6d1ed13e143465ab8b5524c22ce48688aeaa91b2d8471c8b4a99fb33f4009548b8ea63b1aa44cb79082e2d3aa43c5630ace1bbaa42c7a3185d0b3616682c90de1520e3408814a9030b3c16986f0a8ff2ccca3ecb9724d251ee5dd8afd16324fe45c3546ba8d62e5aa3cc4cd22d551de3958d269aa335445c654758d0e2052a39cb870f462e12a38d3ef08963094378544d802a004ca26546f9dd62e12a36cb2d05f22d12907c6f50dde0b5c3e64a11a41e2842a35c7a317294fbe37a909f0ddd4ade2b0855d0ddd467e37885650de9306625d8c18a32f473423449a990a24adc8cb45bfa7de2e0a081c5df193d0126081866d105201222aac6a30e91140659d88571695115e2be90d08207202c2df882908ae01244d481030cb619bc33883951a5e15545ab8b5d16aa2d4c8cf8b5b0bbe1bfc34d8501263e4462a34c5770cde1ffc179845b252e1a529e0cc6b27822e02a33cb9f17022edc5a2932f1625397672e8bb8a7834f045db5465a5761d748cb545f955e3ce44e980151312517c83854638afa502a9f1c98d1e724ee44ec899327c62abc2be93f8a8c345545b4545fa55e267a998d107169d4a2e00d8e8aa20f214459d45bf901620a422b8049135219bc33881030b7e441a925c84f16c9441e405845713520124338865b1042441c9cc9331104a4a2ca0f857d0e56492aa2ec2ed271d441e1cc81dd0c0a012c8834a4787320774523545b831e11ba65dccbb170d51664868d989a5b0be469653ff97524ffc5e35457842e0ccaa2ad3e3233e264c8388f39131a26247e393b8a8a74fb45c95451949a2a5456a8bfca89f29145468acd17f95136020803d0bb5511e1b1883ea2d3042c1c891691d114f965e38bbf0d364f92a20c8010fee0b3417a543f900e4fe2a10c75d16614f9637f8c3ea74b2dbc5a28c9116254e66a108bc3162a1c7c5c14187830e176a1afc35f06ce2c0a8d7d1af1665353e1af8d4ea67b2d145a4875516954c8e02180c1218d45b69578bc8a2d3112c1ab403f807a00fc1ab515d8d361bfc1d55159860a21a2484c57d121144560318217186543d61cb90f3a1e643d4197821701aa01a2865c6d1026e1b321a0c4bd0681426e3948f54a0e72c341b98b3f24a20be484a46dda2ae2cda2aac0490ce219bc2df88210cb6155436e8c69a6b62f1a36ec821274a1a0c20e83011bf215f436e944718d2213c677c5df170d1b765df94070d36458a341d323169d155641080490ce219bc2df83950aaa26245e3850127ca1be49cc4555809219c433785bf1042155483945bf872a31d48ff83530d06426c99e4555809219bc41083950ce216fc5cf89d916fa1bfc2aa850185e21efc8b6846f23be140470745bf8092208432d857d0b7e4dc42ef8983131624ec64d8923140633bc8658301083a2514425869b0d4a1a9c36e87b50f6e2b345469175221b03e407b8be6a1972d3c8ac8b448b7f20841ca80490cde19c459e8b8b132610749cc82f10df216fc8b6850123be11ba839c39527c60bc48398c7523fe1a0c236507397222dec37f8b8d261216fc998804b22da291e3029106820741cc4108b3722ae26a43578b2716522cbc024866f0ce2196c7988103104a374459886a3148d41ce024865b165a2c9c5948b2f10422cdc8ac8b24935326a4a1f4ae386ce42524d4d16915c620848ae89a90d464a04394844d104a44545e649a9a502) (ReplayFast.packedGroup 6 0x20542ff844d18fe04643dd86f10442209caa5411983661c9c40a85ff102e0d748928c71089a31fc3ce8829266204649588c1f24c24c7467641198e4e20542ff8c7f224a102400d908109621e74414844d0bba31c451781b314c210dc1e684c9090a006408c881706ba321c3e19101002a55440a7815f1aa20f148824c87a63a420425886f1044233b4aa4479d8e4e31c489281b3102a17fc204801b210212c440b835d0bba113463f8c8b14c23b0c0d98727089a31c489288150bfe102400d908109620f34238801918fe4cc4643879f0de208fc1668e0f0ff21e7482482ab2209321e2ee8c8b14c2444c6448ce916de2e045d58f5b082e321a644cd0f1912260ca1e8f5b9bde3d6432f8af49913125c68a8c9b145601e490f86330c522a245648b112aae00b435f4a6197162c0458e8b4f17362ea45df9553008637bc38c8f5b09c50f362048727224a006c84084c90962113463880190232205c1ae88150bfe17740d98c7f03f60c94194821b27fa0aa43fc88010f3e1f0c3dd856b29061a1c346801510820f344148c8b220229845c58b01163a2d3c5cd8ba9177e554c0788f7094c3322c2ee910f222629846748b6f15ee2e045d5865f082e32246f7511396d2105c9474a61a2262e745bf8b1114c24ec27b8c7191ee1444e3148d0f092e487c64f89750e3223845728def161d443e59f8b45160a2cf45a18719221d4406a5e8ec39d862d1434e8b489d87201488088511d8544069b2841729e13b0e57694e916dd0f3621b931d038e053c1e68803297a28bc998943119db214476143cda63a33b488983cd167644045a743cda8623b0c1e68b01175215f4049543196b62d4c5ab8b0724c24bbc9d8c719092e3dc21e6c3cd1d85444e6a8933099db2da45cd8b3f16aa0f346a844098e4e31c463f8ced0812444c393912518fe31c48408ced899e47ac0428cec88131c9c892840921014a8664a94eca51f2cfc5c68dfb171e41a4643cc8729d93b0e5b5857d29fd322e645951717193546aac891b287a50e4a188df3060215f495044098e4e3afc40b835d102a17fc8928c71089a31fc00b81190dde1bd43cf87c1213e08840fb84091ac635443388829086e3b0c19983c5251e546caa8814f27624c76541931ca7634cc4a79891b124e4ec4a1c5559924e37cca1c55518ce2188c34481c6953f2a7c5a754f39c724bbc1a44ec38312037c0c781c69aa306cc39388150bfe31fc2268817002e358c638912506ba17744158ec30166062406f83ed081a3544aab94ed140625e42a594f32aa153b6a76884aaaaf2eac5da875d175d53cea8b85a10b3e554ca798629069255165308b9c9aa35514a76884b140625e42a58d512aa2555681d85a12aa72e2c24b8bbeaaa32cfc6fd83489aa3201ca8b8d50aa8b2e746458440a9db197ca1e444197562e3c5888baf08822dfa83fc4971a713b0e1998c9307d637d26b1cd6306660ffc0058df58af251026b1c32701be065c42044098f3e1c9c40b835d102a17fc2ee912518e211340d98c7f0ea61f942048823104232c43c6800b0ca6074419986950166196c6b18b69167e2e345788b550602322c6c54d63aa2e1704541884b1406152caa38b4516922c142208b3c8b832d6c5a98b0716be110634e84970e3234e2204c753002e412488283c505561024414943d0b822e2c5808b1d169e2e6c2208d628b8321445768b3b16da2da4314865f0b8220da6b1cbbf0e3203c424b8d63069106ce39381b30036085440a85ff186133b63e091f89917545c6fa41b38e4e20542ff95450e4e449483f881709021b3c36587970f0e0c9484d84c9090a12c440a85dd19da445463f8ec30de21f0c3f294ed0366322caa741b38c8206caaa7cbb51bdb21445b64c8b8f3e1824415815d1bda1034a1e865f0b0a322a761d5450e4e449483f844d102a33b440b84810d9e1b2c3cb8787064a0ca4258835d0bba31fc110823f19821a1c346819b029e552c414943d1d862d0c5c78b1116da2dfc57a9517082e4e52761c65f0b0a170c4c1898b1286248c30a954d1d862cfc3148b4e9d87105c1a488511d8555365bc862916d1552ea1e93312a9a21445768b6716a22c245b48a832a9555365c58b01163a2e6c983954b8afa4e52aa4caeb16a62d5c58392612729551e5418e38aa8b1c9c627912520fe47ac2678cc1047e467a660c2cd198141fe83f94e2a9ab538c3e094d487db0fb41e152cf82b64b3a864c6752191550e81d92cda25a04ca7a5c5ab2599043e0878f4b0bad5506a9f8d030106153aa9cc5d90baa070ca9c553baa76153aa9ec5f501ba54f4a9f5355a6aa2dd45998d4f169554fe2fa9003186d54f62fa95392a77020c0e18d0323b554e62a781150b62006432a84a881bb16cc06e80ab003254de61b93390bb1528e30194a28ed3180c40c411b8ed2046aa9ac0c10bda1682a99c22b159d54c610b8068aa5f006ca96c1f31cc954ae0fd8322aa5312d425c8be682430be44d389b117da21fc48b8acf04ae048418f552786ca0be438a90a0aa4b1aac4a255239d4a225aa90c0b313e135b66b685a0aa3f129c26785ab209d5476242951ba56e1422a8cc84f1761545e2bf857d1739545600c811caa270df417f80b5063d54462ad85670d2d543e050817f17e546de06d83970c0646dc0a6550d820a484c37b550b8bae0424a2655098552))) (q (q (ReplayFast.packedGroup 6 0xdec40889e317da32544f489b913ca45046f4898d139a207c4cf86a3110e392c4ec840d06b527663d5884b0b7a196ca2689d8931b0dbc115912692cb10a41ad408993c62fb4115836f13d226e438586e1100a0d1c1a181ab0d4a1b947ba88e119be022407880f7207e2fd47ca8f668077326c77740299a4203040144031803a213479b401d90ba005400980110062007401d89d912ca262442787a9134a207c4cf86a313261c1414b89bb11fe0254828496991fe17124b2c013002a0044018801d109e269440f928c911b0bec2c2815501d602d480a888d122924f617d91d4810f323c372403f904a52a201dc5f9002a00440098a8a8063264c00a8013002225a44b28acb131a180c0088013002a46a44ec804117f24ee4a6a898909761ca401f90710076274c20b822b00624f1c8cc8967137a248c7d78aaf17be129487a403184561c341b384bb10ba00540098011127a021c0188803100a1a9c35186a5212a267c48f89210ef2337c4dc88ff0d9a1b942e390cd03f63bc48864acb80260054008896523522b2c4ec5081a942200c2214bf98022004c00a8965235227645fc898d159700ec4e9803f20e2217400a8013002244144d288211596161432f894b21792fe64b28603189a262434d8011002600544b28603151627646268989097600fc838803b13a6105c26f8f39155e08ac8cc8c171f5d25960098015002227544b2872700922b2c2bf913912e6262434d803f20e23ce401d89d317f22694411941312cd259600a8013002200fc020908712ca420402450878026005400889d50afe44e44b98f390e3200fc42e9087134a208c4b391f9155e04642269454a3f300fc83883010076274c1b380150026004489c897313aa4fe41e3898d1e2618146268988a10f004c00a801113aa15fc89c89731e721c6401d89d3007e41c41b3849710ba18a42ce897b12fe304c48b91f9155e081c1ec9086a3f325ec50a8975188200540098011227225cc79c871913aa125c01d803f20e2217408c844d1312263411588b71d921e7c2b591f8a273004c00a80110076274c01f907100825354394898922722abc79c926d2136267c351844d131a528463889d8a4db005401d8729094e14bc29b8067288144e6009801500220104a6a804915961ca44ea803b061644e43128629134a1e1c41188411bce129c36551398026005400889d5008253540248acb0afe00fc83889890e52217488289a50f0e44e417c8fcd23db122436551398d46207c4cf510597f200ee00a801300223ce401f907100762abc1ca9225220a1ca44c989732272276418c91a923d944e64c4869b0df208ac42e80150026004425d8d0d137623fc04a8965009239444c69499100e37ba882c03b18fe2aba625c5ff009100ee1858013002a44e4625910500260054008803f061600ec3578a4727c5312e4c98013002a004489c89d5189620a4565857f1e720c2c01d91411efa25cc9fc898d073217f493652a984560d8417c80f1293635dc56751399e7200fc83882f9002a004c00891a91ca227644c689930bfe20546268729131225cc34d9498989700fc8388f3906c20be4185885d002600540088967083a312c8d48e5113b2263455980f11236248468888ff20d22594410913927860c740598a2e9897004c00a801112ce312c00980150022275401f9071083a3ce41b082f906162624024822b15960d0c2bf891b1c961a6c882d3b90e52525201fc01500260044882838f007d44164e992a910464412954d1411bd210ec1ad51a98bea2a2a7bec72918e1312e0098015002201046f487270de9217662593652762263472c885d276226340088013002a17746258a8b0076291a42ecc4b1efa4ec44c6839713a6004400980150bba217495491a9189a4ff27bec9d32762263442e92a918964d948d485dd002a004c008803b22823df40a480d927fb21444d2881f28bd4ec60088013002a177454589d90bce264a42ec85d1896177440c485d93261f449b285dd002a004c0088a8b13b2179c4c6885d134a19347ce85af027a48a4904485da6ca312c4c98011002600542ee8a8b13b2179c4c68e5110ba274a9b2c013002a00444ea936513b2177c4c953658022004c2ee801515154a961e38f12a51f035c0ec814498973cdc0098015002201048a08993254a17ac2f889d5189626328d4c9932352262400a801300221c344b451a9802237a4009801500821be437a5113872a2072887c5870d522512882c851227144060cc86589eff14bc29a86949eef180478d4f719962036c89941058212041467e803c9eb7174c0e193ee9e5f02fc2cf4ec39cc6383e8d486f49ac726e47974d51900e0df418e4ced8bc6252a66ac68f0d2e064c0ef4c898c9a44cc7bb8840990f52bca014a2f8bfe3f0250fc26307690f261e583c88b8327c405591ec886f1204840440990821e3c658878d01b616d450f801b09510f3602c8971144d04660d9872718fe11346389125102a205c2ee85ff06ba102400c801b210212c41e681191046208440f931d1916358c51787530f1e20ec50f80b30882170453090810962197c3ce893b1406212c3cf86f1044208fc21b856b198129865cf8b0f16822df443b87191efd1e7632f8f58886f261c4c58a15124653cc5a28b05167a2ba438c849719a904663938c71224a102400d90810962) (ReplayFast.packedGroup 6 0x17a46cd499396ae0c045a048dd87123a221cec0db00d108ce7418b3b15762c8c17c904d1046207c4108b51263a2dcc5b688dd16de1a741198b6b0b0a197c4a2891b1402551c42582210f3e1eac5b886f7096244c42f28b668467413440f8b7311ba2dbc34e882116da4c041198abb16462cec17c8e83073a34444a2857f16d2193489980b301ae0c7465893aa873b08cc2fd904d103e2dcc46e8b6f0d3a20845b6930110464c745a88abb16463a0c59d880b1236280473380e50bae176432d884b0f562dc42658b67073a012ca93814b16d2076433f8cb10b5e21046f384a891bb413440f8b732602208c98e8b5104662aec5918b3b05f23a0c4c98b6b0bf6360448d88dd198a399a6c0c78710422db440f8b731a2236045b889d70afe2da432691331c0221026c0cd1119361e1c4108b6d0e463b1c5b386cb03f6122418d831f078a02cc42091330c4a2da42bf85eb0b39264e3c3882116da207c5b98b3b05f22ae453c8a310b0a197c46e8d1112863a544eb894516e21aac76381fb06360f141e788410c4a184c30a84ef1ca5237659d891b1402551c42582210f3e1eac8c78b7084672bb411985f116cd08ce5b382331b022dc2119cb6715da2cec741904d2602208c5a88abb16460be498e882116da3ce45b58f831cce03a4072954720b2207c5b98ab914f228c436a8faf102227944f189eb1936344474a8c951a02352c7b381e310d2354c43888cb11ba23640e7823316d2264c060857f2a0e0f3c641820c84670be42f991330bae02cc32d8c8310960b0c1194f679ece2c8a7d7c72116113e0e5768b231236248c68889ed10222d9c690871516e22dbc3c38ec703f63d9e9ea831f016644ca79cc5e901e22fbc5594c5181e230445f7cd7720d1077e9d381de957731445b39301209a214c40f8b7310464c745a88aed0be23a0c59d880b16120e84021872119da2dc455d879f0f863ce450a8f67065a0ffc005883b23ae0bd42bc88010dd607e44088bef1f053d9e4118b510f3e3ce450a8c131ece2cec40f8b730e4233b45b887c10f8600440ce8043060220845b685f11d0607ec54d825705ba0acc7d78e6718223e0c0728b6b042a19d45b785d70d3a17cc61f8b689f5f1c842f88ab914f2152c4918a0313da212c6b5865b0cc6197c5b489d916d63e562f98e089f071f043e1801110462d441808e67182203945b586750bb612c490986e909ca4b3c2b58cb110013ce659d83011d06247c4f48a051e713d9e59d83011d06238c66f8c9517da27a479cc84b1cce30446b5865b01ca2dac65b8b689e6f07cc11f4abb96762c2440f8b7310462d443908ced16e22bb4021880b07423a0c79b81fb1e72088455d95469e731c8402185f1231e1bdc5b784b10d3a20444f289e91a2a337c50a86bb240e2a6a79bc82106620cb41ff8195001620f441d857903721ff417a808501020b248f986f70d2a173433c4c51a09a31444108b6c98a33a0c59d9301209a208c40f8dfd16a22dcc5b483010afe2c245b387211ad633b44f289e316e225145f6869d2a8e399c5b7822101ca1e1c8c787230dea467c36587c3256600442fd8c509ddf07646584ee186562102741d36d167537f606c8de98c023e726cac8ff20d136064058d8116e6207c8ce4d819b0221345bc4d818e122cec4118b51161233b66e18c171319323e6a98f0308e61682601c035006e2b3c5384c0191e2354c0aa82ba97f31614a054aaf840e19347ce85af016612247fd4a1190462ce455788211686207c5a48b0514222cfc2ff864d1f3a2064545c3270811284659e8aaf168a2d1c38087ab0d3615fc24b8bdf168217e418c8ae90bda28445454bdf8afe197c6ca4aaf955e2b2e3948787222a1b3440b8db7064a2102557c82116862d1c5a585010f52207c1ca908516922cf440c8fb116821a8c38285dd167e197c88c4a11903220542c88049168615fc59e84b114222d143948aaf163e0e542804aaf90462ce440a8b050e5220641ae8e4b116214046c08ee094232d1c59e84b5096216440248b43103215fc411881f16722c145a487ab1422206440f8b49102a2c14411835d0df22ac4538839506322cec98e8ae9008617542ec865b0cea0454425809b140626ac4598c3f1af23c2c0164a8b910e26d44dd8e4b07622c7c271831900862ba250dc59100922d0c5a386ff0d3615fc5a085df0976207c4ea8b4894232c7c9fc893d1d05275632f8a1a93a7197c6e249a58e3e337c50a8c0d18de138a4cfcc030635264e7e48d2d167525ce18583c7063625cc774937893132db47c18b1092e750dc5c849678fd251d242ec54b11f61a6ca61416f973e2dbca218b5a808314dc2d74031892e2bba00ecb5316fa2bbc5bd8ced167900565c087551709004e6fe8b9080233ce400e8f3710ba004c00a8011109a21544d289d302de2abc1bd8031133e01044b98717040e1a7440889e51a2a1af435d84890ea6264c61f89d50c9a21042da85af07fa3002020c9671312004c00a801100822844391928c926f0c7c18d817f052624da4b3c01d1e6e259c42a89d293b3010c2a149cd845648fa4b3c9670063004c00a80110062207c4d24967802a004400989d912ce007479b8f390e16217401889a502de2abc1bd881113d226e48a08de9133e370c4b289cc93b3007479b8f390e1621740088015002600c44d2816f155e)) (q (ReplayFast.packedGroup 6 0x3fc45d5485d9ba2244442e949c92cf3744a4e8967181e0c745814967963e2d144f08b048f871ca440a87c30e521e1c36682a10d9617fc6db88411596205c22e82192882006c91e47c38f0e1ca440f88010ff21e7c4b380810f860b6416b88210d961b3467f848903f6208c5658817102a0d742ee8c710bfe18143438c8b247a210400c83c518ce045c1ad931d1ba251d418d890d122a325462f88f91956499c2ce85a1109603045768af515d6182c95c547595ce2c8c5958b2116522c7c9cbc65f1295259e3c387291c4e1fe440f88150f9e17fc4b351f185ae0b243fc51e5964a42fc5934fa39f4627428b9d2291f8541ae2988065032645ca4abcb1912ae348e4278b1c92af255c4cbc67328f1255e58c85f90db631b45898b0b10ae2c248428edf18ea207c5818b05162e0be434e87550f46265c32d866d162230e4586864d0b5e208c2448b0721b610744ab49979632207c58b87550d3a2c2c29881d51a4620848998b1118722c32067d1e507062c241fd8aa306ba21344298b1d16320fe4631832d132e0bcc6db944319621e1c3f993a7275e033c09f869920d60d5a4cbc3f9065a318c4308467132e07548ff8cb10aee510ca2a87fd1b6e47c47b39396a3cb479442a8b08a3cb0fec4268853163a40f458c5183962e1d74589480d83ba47921fdcb0306fa2b9471e81dd1c760d744268853163a2c644078e35002215dc1fd8db7101a1a621fdc3fb2305489e420845326cd20362fd880d161d203e1789226901b0d7471e8b0306fa2b940ee884d163a214c58c945b10462c1c17d88211622197c2c2881f162e203440785770d321a5458586010ace158c88d8b0d162a538c589869d092e517e47c89a712ea0c5e61f83170b41516e41e91831b6d40f60ee839307f211bc81e82f3196236dca2141ed8d4e25140f686e2806300c45784f9fa0423e7c62954558c9a2102707ce0f0ddd51361138250a88f0ef49468618a8870fe44204d6781e20db46b38d64a86f197c4108b2aa863303c588540980365022677cba50df21c946779054a7630fe465887f128b60cba4b3d3b112cd4cee15082f4815747c400c80ab26764c62a17d11527c54ff640f93eca79f03549e753e39b6e5104420857900154f3e1c4832ea787033c03d53b98f2653e29d8c7270f0e1b3462c8c7f22fa31c43e18f370de9259e39387870d9a1b2c7d78c71023248941cd86f50476525410c8481054e0a84a71884112ce2002761ce8b1d86525426492b2a6db088437a4ae3961a2cfc9288ae2a6cb12047615301aa620cb2971c7791cdd4b3e0c792a388d211bc16582f6a51b24044964caf899e47ac657528b8ac6070c0085289a9ce23f2936c01b1cc90b1e3fb87f90aee28dc16387508deb467c37a8e6525664a2a3dfc7bd0f7e0042910c1b7036a0d6a48cc36105f224fc48c8c0ea1cf0c0481b8e389c63017487347c58f8a38c256bc3d915ad47be301839701b20522734c6031cd110ee0418085087539de73b80fc81a3034403d514d85f2511a832c72b1db141762f18fd71db13d6e1c590fb010207041209020943315fc2f6903b0b3a01e405f80b714313b2e41291950ea13a4e3528e929afb11548f94a93a4422f4a3e3cafd0bd22e9211cc011047209dc3e382da91db19d482e479b8996142e2ea86730bb23d6c2ea4487a512121a087d17f0bba043c7fa8723222a44340344487974e2bfc2f38b88821f142c57f917f0bba2e248868fff1a56019c10b810f0f3616cc36786d1229a034c243479b8a162bfc2ee917f17123ffc087910d0f362a4c91f479ba2fe128c2858aff0bba2e247ff810f221a34ac10b8067295e1e6a087c5dd22fe4434695821700ce20944138e1b1d96043c366450ba2fe17749369289221a34ac03382170a1620944138ecb021f128c83280d31afa043c19883a102da23b2832c07b04e64192695d1a723dd142e285917f24da4a2403382170da204dc251879b8f3644cc649882a8f37019c8bf85dd01a616b403d906503ee09ac3cd84cd0af6004433a85d7036a1a423cdc5d525461bda285c5dd22fe49b494486c30d8a34ac2d7914d01a61e6c29c8487853e419403d9213090e17542af850aa0cb07e411d86ed0bb241942ea526da2fe1774944910d247e386c549cd2b01a62a4a695c5b11a561e6a91fc6cd0d96085c2528068a21b036c32785b0952717748bf910d00f6085487886cf094a2a4c37786f1099a08ec11c80110af60e8433a92d703aa16b43484a9395264a8c3e685650ba9443600d84a3221948463d18afaa40f2bf42f78b96a3f314cc3cc51d59b6e1a628d4c2a9043545fe9088aff173217b45c4514197a22ec45cb8879a07618a443c5139885a0042886d2130dde4f3c90751058de2467c3e650f590a62eea85ec1d522fe11a2843c8531749231e4298bb080fb1e8c5e7407b80f601f203fc8c7039d01f603f807d002141c68d38698a0a34734216846aa09b03042f6820706c20be441f8c9720ed3fee1cc942e9f5f18146264f83973218a45d94f678f861f040084f398c0e1a4a769ced30bb53a0e32f8bb49c9f3cfc9718be49c0317cc2ea4d9b98ce11a20bcc51f076e0ed40bc81ef1c9e00244348d3711160984356447d925226444fc83b7076a184c41b81ef08fa145c1448e529b032bcc5878b7d171a4fe45cf4cc58b86457c3958b7a9577) (ReplayFast.packedGroup 6 0x16ca648cb6b16822c3c5d08b571922247c4dc81e7103e4fca499c821021a1c9c3e18e511266353c7a78b2908130e5468c83f9065e16a42044f4f9ca2043439387c30bea3464a9e4d4f900e200c2c28b7f16222bd45a19499175924ce728881f1042043439387c3061654f44998a1b968216145a149339042043439386f91436353c5be8b0f17422e8c579820706c2010c11589331b85353e2c28b7f16222bd49548bac9a87043439382f9003a1be43e18d43103e208c6ae9145123626d472890fd05f2506420e83631e9e3c426a1c10d0e4e0be46a786f90f86208c40f8d5d228a234c4da8a01182643f49978ff117062c546a18b92a3831efc3fe51459aba25126efcb0b161e34dc58a4d4f8f862cb45a28a1b8f86043437c8727176e2c4c11583611046207c5ad8bb9083a38e460b8864803b043439386f90f8600745968b13168a2dbc5db8621a55e207c5dc401d8f86043437c8727003a286c410862114922cbc5488bad168e2dc458a8207082e208c5ae949d122624346098c5f211252e40a9815517da22b620b85b9237e353c2fc881910da0e6c45692f48c4318848e08ddf16122cec11583612a8e208c5a84ddf803a18848e0869b021a1be43938a1b228a377c58288231ba22ce41e385f91a8e2abc59f4ddfa28a007417c810d0df2105c6a78c0f01ca17e44118b07103e2c5c7f88a03136e377c2ec51c196062c7c5918c912233208c59046218d36043439386f9123e26e488c944b0c41446608686f90e4e286c88c8fc7923e26e466f891b1a2a1a6c5848b3b0456466410383611f8e095a88cc91b1a22043437c87271436446458289e710462ce288cc54b1406043437c90b9082e212c3d5881f162d42e648f89b919be246c68a869b04564664103922f1f8f135479d4a1b964a2c2c5b38b3d17064abc40f8b84803b208408687270f86208c6e8801d17022df45bf8b8302d2161434d9036803b208c08687270f8600745898b5b173e2d145b78bb70976259c9e3401d90460434393801d16ae2ca45b58b41161e4f9c5d0401d90463744086872710421f0c00e8bad293a16144c4c90d11f2259e40f8d5c803b208c410801d16762c7c5828b391686161449e401d8f8604343938821003a286c3018823131212ec34d8dd123322c445838b0916061614207835f078e23e4404890d1246259c32680b30b6126264da8d111f8e1614595898916b13f1e4dc869b1ba2234a50dc82314352b462ef869b2381286e4108c8b021a1c9c3e1816f1d023ba42ef8fc70f860434393882119164c7442e8a03109624a47748e8102de374400e882d092e181450d881906ba3064568925898330434393944a95a3177c60c8a4915a22a445d68b71162a5274a5c83c7121a054c0aa83b51a8e238478282bd219a2f927e3cb1316b62d145b793b7176e35dc6484ee9973e2d5c5948b6b161e24f45d04e8197022c945a98b0b16ce24f45c1416f97222d545868b93164e24f45b4401d8736206408687270f8617742ff8c8b104605bc00e8b6682df05bc72e8dd112a63a045738af115d62b945768af9282a4a92740cdd102de35944c18d11293a1a6ca4c949f299a2c1a72ecb1f160a2cfc57493f9167906160c28b42821b20542ff810c9b032c0c5958b29163e2c8457385851acd043640a8605102a17e408643cda7822eac5bf8b1115ea2d645c78b431f8e2eb20c2cbab16fe2c445958af5209a2e3a0bccb2b0afe2c9a086d32d1042322c40b835d103e208c3e18e5d02f22b9c5788af715ca2bbc086869d0e3249ba0bcc7c31042322c9968953102e0d7440f8e5d102a17744118a3b02f210fc1c78dd1030a36041e68b449b033d3c078891b1242251447f869d20d22eaa4a9cd8116510f3658f8b0527f22cfa0c2cb8116fa2dfc740869d0cbe356a0bcc7c31046205c1ae88150bba2084645932d1476207c72e817917022c945bd8b670d3a3ba20bcc7c31046205c1ae88150bba2084645932d147606145228a8d159a2cb45c88b9f26162dbc5d589e105f603041e389731dfa40d4446890d0916317c470817911f106163e18823102e0d7440a85dd1042322c9968a3b030a2c2458194a9078e42e20c2c81706ba4cb43e1881f1cba1a7441188150bba20846458a3b2942061459381cda7364fc20c2c7c31046205c1ae88150bba2084645932d1476528420987190086207c72e869d0fa24fe424b92ff155a289459594372232254c3cf884b079a32540a883cb017e18ac0e6818492a71bc437782210962170c8fb8986879b1a748b1884b295e280c3af876112a60f3288cd41b231a446251dcb2116aa2d6c5838a3b16a54cb64108c8b102e0d7440f88230f860e2c08c8a11072a4c746ae93c1286250640498b5716b62c1c5a994a516b9024e1808093128a246c996541995d62bcc57d8aef15f20c04a0c54c396922d7c58b8d6715f550ae04180810f9d3ba6a158ee8a95f1a749c594a90e3204345568a6d144a2c9c5908ae7286e125c18383090d72269c64a88e110962b1c8668f6b0f662f9aa54cb0705f62c0a85ccae5161a2c3c85c8b02a9432bb459193f916d151d64868cbca05324441038cbd20522c1c38c8b52a4a72c5c5859253161d02c6058807aa86353fc5a84f0f9e1e2cb2086c2fb16aa4fe4575403d821a00f2867d43117593fc620e90ce95972e8432f8bac93c3)))) (q (q (q (ReplayFast.packedGroup 6 0x494c395865f2986370c72e4093915a024c0258edf0732291c3029345038620324c4c10d01260e541fc93b11082188468c4973a5d6037a4b3cbb715a22e0a456c093071e04344568cb110761fc471548ad812631d41c786210bf229cc410810d0e4e21046338579115a203c34a889f0862489c33c489f86aa0d4c44f8a6e915b118422a81d50ffa0d541a9811705ae227e00b82408c431a24a2d44438ca2319a09dc13b06b10f366f0801086bf103c8734093821a024c5858b6706be2bbc1bf882116fe1c9c5c187c317021a6c55e8a3514fa05e437c882316a64d0c740881f170a16fc1e68cd9199a418459e43cd8d36197c39589d522c6212c25f84bd06120c1c5018869127626dc56390ef112d0d7e08680930e4e05e43e1882311363a02049c59106be1884049889b1042208c08687270b221f0c57a85ed079a33342fc898881270d7c049833b088521762b58ec88887024c2dc88ad0b220d7c3108823061605e408687270df21f0c98e89670bf2284440f881906ba110c57c8ae520c22baa221d31d092e17b42218b71162a2d745e080430602439c4a28fcd11a6089c48d89510c56189c44f90591d92138c2a08ea0888717b498e844314422aa45838b170602439ca0788f9187208bc3158627134e1d8446b8c3e888717b498e84970456010c51e812716a22ad453a8a2d263e2d7c87e820512e635e44ce89ba812722b42c8835f0c42208c08687270f86262442e8967021a29ac411872702f21be4508881f2832024c5838b5d08862d5a4c4c59102f2043439386f90f860e2c6668d3b0bba207c6ae83ab07fe04fc8d28f9e915b226c1af485d96762dc45b58b5106021a6c32f933e8c43208c0bc810d0e4e1f0c42e8a730f86208408687270df228cc31089e1276a261c40f89b924a921765db8b5b168a4e94180891b103e4512310c5b919d233321afc59102f2043439387c306be188477c88ad165a2c4c5b78a3315ee0dcc4118a3b05f6262442e48ad86be188477c8179104204343938ad1115a2c4459593f915e92b465978b1527f22be2456c17906be188477c84970d3622b45818ae50bda03042d0897511f224ce41194a8915b05e42c8835f0c423be4a5088ad15ce043437c817906fe24cc10281ff144a29b4556869b0b72208c5908413103e306459889731af226744dd8a0711fa43bc36f884b06121994a94499d86fe17b40218497195634041d885a11e163ac48fd497386fe17b402189a7135e32546208cab1a02212c8778f0b0cc619944ce49338bda010c5128a6d0d36125c3e88f3b024e327c4d389af044a189c1d88823144e3ac4590921d12d522b69fc893d10462baa310c35f02f220843e1862117562c4459593f914e62bd2310c823021a1c9c1af81790df21f0c774865f14e650742ef85911a6e260c6888621165a2d6c57b8b6f10bb0bec1ba89728c43177c69b8987137228544c18d150976125c34d8ad11a1a138c61f824929510d7e0bc8821021a1c9c37c87c3003a16f41af88230cbe3ba21afc7c3021a1be439388210b7a00740bc882d06be29245978bb715222d1c5b88b1526a60be424b8823040e199492c885d293a0f1c494890d273e0edc5f6869f02aa22b21afc10d0df21f0c416835f16de29e455c8b0916762c8c24b822b06c23f1caa3812c86bf1f0c08686f90e4e20842de801d06be2cb4589862116890d7e086872702f21f0c416849706be2c1458f8823127a49621afc69b02f20d7c4998b03082e08ac8739118926704341af869b092e1c9c0bc86f90f8620b417c893314422aa43318417101223f4491892f10460d0c92c83c71b0e207ca1384b509e62312499c2f906be08ac9f645bd97562c445a18bad16da2cac17c822b27e105e6410810d0e4e1be43e188070b7a322c7fb92a525ea4bfc9858ae30afe2d0c11589331dbe0c645b6817927e30d9c9f6d0b9212924ce571857f2616043441085bd25ea1c9c3e18933104617b41e64ae3a616043439388210b7a4bfc3e192a50df22b8c5b493ed03f64de49f3c39507f20cb2571cb3f1fee201c4018ae3123e26e49f353ed8b7a0434393882125fe4c2c9288b3f25ea3fdc64588030df23b7c499836d0086095c4718c4127cf4ff40f3530b904216f4645930b067605e2985c8210b7a322c77c8933021a4bd43e192a51fee201c40186f906f2081c9858c3f265b325c41f530b821a20842de8ff719163be4499837926161c9c97f92f50f864a9440388030df228e45608a81171e2da42c5882316aa25cc20984ad103e244c4868b9527da304c4dc8c5f13ba1d7c7ba8e5325714c2e41085bd20f2322a0f8c22503e14bfe5d6857f17254bd65bf857f16f54a965d5857f17213fde588857f161924ce578857f15e916f64998ffd0b7924ce2de8e59021a1c9c49985f5199a322606e953f0222044c3269133191246447fb49338b7a24cc8fbc5ff199924ce2ff88071042043439387c310320d74499858517562c445958aaf175924ce4038b9f161e2e845578b288b7b208c4018821021a012c39386f90f8624cc8fb860324de32444fb8585003a2eac5bf8b1116562d0c5d685bd06c24fda937c6030f860c6440c801d0cb630dc2ea81350b6216cc32a8fc2a3ef043439387c30df2200c41189331042353c648953d151717d440c87c30c9a2a2c8994f4f8baa1764a9c81c30a9e) (ReplayFast.packedGroup 6 0x12c8db811d063227dc252904b246a0cc208ed1ef072e180c6d481b52946486c08e4db381b24b4a66ac2f90d360d843808e9e97fb054c5fe4bf38c2a184c0ba847517e5322659982f9212a246c4eb8e728b770394834457388020cba20aca7319122e9456c8a9914a22d2c6d98b75236233545dd857306ba0e5c58c8b33040e21445e88b8718da208c5b089e71c56244c4868c13192a2fb48449355237e551c20a80f70b7621a4113884b112e1ec4739c81f179138ae5288a9915b22d2c5ba8b33040e21445e88ba513ce244c4868c1317da23848449355237e551c20a80f710d2089c44b90cd0b0a20845d84de18b0a1a746a14db399122e941cc8e51142e2e5c9348bbb170e177c3028d1916662c640258361216202cc8724daf873215ca6c5cca31d89361e17c820711f251626a1c2f9040e3bea68dc7251c8e335636d87250c061134648cec31ce61bd2644c5fd09be17f47248129170e17f436d8c6d18322dd458c85fd10a22f4408f8c8917623e4409c8d1a9913294454c8b3316960be45ba91b10db62eec103885117a216e44118b6127a2279c489890d18262fb462f9089237e4d541db815302aa39da60cc3910bfa3a5c5f08c891497292c60c4c898bfa2f842668e97038a45a260cd2130ba637c2604c1c528e12b8e7b386f295a30654153832b08052a2e00e8b75166645b458c4a6f96063e345984a5f90ae2c8a523cb5515d62d4c58393f916b51f0e5808b9b0f862e2a508c08303aa19d429849a3909e24f65d88b8715fa2ccc5b085ed214923f6919845f22024822444cf0b0c563024458486b90d62bb4a538ae690d721ac1bc8375161121ae591837f16051f0e59b8b1d27f22efa310c4d10aae020c66a45bd95ea2bbc61c8af688132da45768b231b5e2db2170cb3323ca2cb20bccdb3181d05be905869282d32bec99a8af8821b2e5c5868b9517263e3459f409389e2472a00ec01d02d231d42ff801d14e6024c4118b5502de1f0c5c8810d26f22c9c3938b93161a2dec5608a3902d210fc0bc86f90fa22bc41bc804305f61a6c72588f911ca26d44d3890d04b643bc35e8e871a960bac24a888882df00740b4838f18ea04341fc93b10c4221020b4c01d02d20cec411801d02d23be40498179021a1c9c3e1816f0bea32220b4c823003a024c0bc8821021a1c9c37c87c302d20b845a88b5b160e2d645ae8b5516ae1a6c72c8aeb0812451c02185e7097628b453a8ab50cbe2754861905b16be1e7c471894f0ef6448474784e48813007404991f716a90b860b4801d012605e4410810d0e4e1be43e182e117222e3c5c9869b14e62e3457893fd23850b860bc8821021a1c9c3e1840905c22eac5888bad16da24f459542e182d2102400e8e59066e05e408687270df21f0c77485bd14922edc5488b1515f22dc48de8b2f0086081c1bc8913122e0f1c17d8cdf1012223491791210d423c141708a5e901b0bec47e45bd8f860434393817902d2102477484bb003a396437c865f0bfe207c6ae85bd0bce430c4ea924d231a2c5c49e8b728b7b2bdc5728e5b127a2b9a204d1f70039061625d90451a6d05a600e809302f2043439387c316f647dc740401d82f2043402587270f8605a4406886b104610244fb8e81101a21ac3e1804b02d210244fb801d10422784406886b021a1f0c0258169081227dc00e87271046061441086f90d36324432f85bc9313197c588486b901a06140b48093021a1be43e18b9116f62c3459f8b690d3621ac5c68319164e42e4839486b89764f1c4118b54901b06140b4809302f2043439387c31dbe39445c88b7b161a2cfc5c6869b097646644da8823103e226c6e89144830b05a4049810d0e4e2e4c7288093021a1c9c5c98185081349bc0b44185812604343938b9302d2208402587c313ee2b2c00e4169812605e4410810d0e4e0614411816917062d1c5c98af916ba10241808b71101a2e8456585e71b1520360b4810d0e4e06140498a8b172505a60c2810d0e4e28440c2880d08120434393881f10461be443581691616508c5c2486b9046043439387c3103e05e441086f910d62622204c7c3081126266ae898904563574a0c836d134612ec5ab89d3883a439a4d1cd5d233226d44dd914511fe37bc4c9498996222c3c5728b070976179c32f913090d70614545880d9046024c0bc87c317222c3459f8af116aa494434d836d2612439a0c2c823012605e4410810d0e4e1f0c0c28b2f168e2e4ca9e8acb1a8506166e88185012605e408686f90d3621ac5bd8b0d15e22c9c9bc925106f22032435c1850d3637440bc8821021a1c9c3e1953d10d62cf45a18b4115d212ec2f389d290d7043439387c32a7a061434d8dd102f221ac5858b0f15ca12ec2f380f1251121ae08687270f8654f40c2869b1ba205e4115886b16fa2c9457780f106c240dc1a3486b821a1c9c3e1953d030a1a6c6e8886b15ce22b6a4c8b2890d7043439387c32a7a061434d8dd102f2208437c82071a860d844358af50cbe2bca435c22b101b010c43541858126043439387c3165a2c4c5c08bb717222d1457b953d25522e7a049c1791042043439386f90f86164445689891046207c6e88d5d228a23f448d89b5195643f40498967030a20342fc881906ba291c92689a2948f164472e841d181e2c2c581899d95ca125ca9a480d92ce35742c8895328ce)) (q (ReplayFast.packedGroup 6 0x30459c8dd1008617b41158ce1218e3e340fd80e516be17642eb817920021b423d3c7a71ffa04842ff8c7916c2320642b8b5098f31ca440a4aaf81c654fa3d3c7a716c22c1c63c8b5116720d9c5578b5d0e0e08ac5a9811d15d6010c60688e318822f745af881f292131e65578b5d160e1e9c5b08707167208ac0908e5115d62d4c2ff9113210a321c5ab87a916b2353c25d85e70cbe021a557cb5d160e2ce43d38b611642215c5a88e5115d617fc5a992a916ae0374508953f0a9e44cc92547a78f4e2c84090872916ba2c1c59c8ea316ae2d4c08e8aeb210231fc5a847a7803a2d94090872916ba2c1c59c92c91d462d5c7348c808253179c25d858512a2260c2e38c7901de150a090c1290f4e00740908b5728722c1c7288aeb16a6179c5574c8195d64aa45a94aaf96ba2d6c3808129155e2ce40908b570f4e00745b2869b16a612ec8cc89b51376345447f809516b2500c244882514fe2d7a557c1291ffa1e9c00e943882431e9c00e81290bea048463a9438824304a42fa8b5b0f4e00745ae869b167250e476f8d19278203745838aeb1642451c244822b02421af23d3cb5d24ea2d9409491010bfe2d6c63a8d191642374440c835d155e2c1a094c129167201245ac8b5d22020e3c5aa8b5b16a61e9c6408b56a34b31d48804129825201245ae8b5915d62d5485c8b51066e15fc5ad869b234a2c846e888f9121a451c8a651a5a10a2d5c3d38b52a33725d42cf412980922d545ae910116b22d6c1cc8b530f4e04a45ab47a78cbe1a6c37f887d255618a43d487a716c946161009119204545b60ee838d08d92f663578b5317b2125c8b4c5df135e32ac693476b8e221dac1028eeaa28b06d42a75141892e3e02898c2ff01760c7a88cc803100e3aea880cb51217310fca1c919b10ae1e9e00e8b608e9b035c47a86cb094a128c85c8068835f06a40d792d48e971d2c3a687a70f4a4d62878c1d50d29287e18088691aa6225c9168a1ea17b3e7432680d71e3623d469590b9a96e0332836c03d02b602c281bc6010b623c6c066502d8af6155c7eec6730ba93e4632591a70cfe517277bc5fb1d2d395e34d81849b634b342cf4bf380462fca51ec6ff1479222605f888882430db40904ced8b7240da56bc0232a1d00a62f7802893ab1a8c4ea49a38e3242e221bc01b086d05ae17c902c82cb1c2c67640d386ea2b5a03dc0d300f505860b0807a82b7056c03d411182ca01ea071c11100f50326064807a819b033403d40cb819601ea056c0ad00f5026e04d807a8033006407140e1803205aa00bc01701c125a600b816a822b005c08a4117802e045a213cbd1163a2de42138b8a921f55345b6416f8c9e413c0c7816e8f031e043bc8451248123f6313859e9027198407c8fdc8f0b2ec43c1c84f176911463bc87810f06386c0bc90bd250105e60bc8ef7104a1e1470d87830f021de43a9928118d2316463a8a7303b60e3c2ee85f925460f148e68451109e2ccc57e8b9701824502228cb37163a2e6c5808b8b17522d94060837920da36c217bc41515f906466458bb5169e2e6c2288b011752248407885e30cbe25a20bcc1911f221e044128ef71c361e0c3bc9399217a31a40bc8b37169e2c74a0382f906c208ac607891f0a9626e450186e5109612c48e3865b22d62ea20bcc84f082a2ccc58c8afd16962e5c5d88b871baa03042f682f902f240ea0c8d11921e210347c88ef7104a1e043bc88272612064402e88131cad06463bc8781104a3bdc87891191f220644638840d1c36076c41393090f0a1e0c47e82f7102611b247ec085010215ec4874191a23243c47c88ef7104a1e1470d87830f021de4413840d261206440ed92a310270d744d1930c832344040c8913108da204c47e86990ab21a4a898c2f7010a02042bd86990d2a17e433c5119809610347c88e1b03ae0e642348195216143f63148d60a1e33e4470d87830ef242f632785ff1f77076c7dd507396da15fc5b45061816603940a45045a7fe2de281bd3372656171469b80f115dd29ae5358aed16120db459d4fc7842a07e27cfcb7116d62bb45848b3b25da2d9a7c8c7810ef24a0277bc7810ef24a043c191df072a1e1470d877918fe1b1496783349dd348dc5c94d9b96ca2d3c5d48b1d1ace2c02545c46f151611a20b1c16300f51c3e87893c3065d037e38780df16651c3e17d8e7681bf49047748b4b179e4c4c1fc832d0166207c77b884105521c3c3cc8f9101be14dc299924f0b5e42f42f98117027e0d5a387c3f90f2223d40ed8d9b08de10bc51140df972e0cb41548807100a2eec21c87990a663e4406f81dd0d322e1c38785dd07553e4600b91a89def0fe419686250c9a36dc5cb82a1042e08442378b1917760774344867f0e2e2bf42e083850bae27f45d24ee9860239da761cd6f1021395e29c846908ce064c15280689c571c5c8c24c89863e168477b8f1e95170b2c51144158c0a105472b8b4a882b3b0c7158b97082a01245d8857f17862a2c40e835d072e0e6458c8b7504563222545c6f91d8610545e1881909be0e6440f8a8a9d874a041cc84151c5601245d88b9717a218a45c38bc31dbe2e9425d865f0bbe24240598e9f809642c2715ce2b1d1f180c40a4e818d46275ca244e2b9ca22dd47158b331cb22d2c20a92810df22f0c58c92af1ce539de4118b609c57396408ec0d9072e) (ReplayFast.packedGroup 6 0x16a493e835d1136012c3218f9b175238d47b394ad297a1d4c7d8930f19860d4c00880e5047639342648a3b173603644f84a3b8afa2e2ca5685e5297a16a41ae927d0aee2f6427c915b0ad2555c32d9069130628ec4a24fb197162ea42f28e351ece42ac1ae8bbf23fe15dc3fe845320962e6c95883aa8c87012c2ba85a91f362f1c93e835d0aea2efc44d872f171652b48558b1d297a2f343a98ba90bca12ec1278b9b1b6603640fd8fb11e7612243219557205316144ea4fb197162ea425d89a7135e31041d88d25052e09343cf917709c9093e5e38b8b175212ec5df9553049e3494123824d1bae4f92127c9b5137634541d88f3b049e138a2d4c5750b522c745bc838106e652b444d8b368b5315d48c18fb10b522dba7d8d1830aea1d745b985a987020dcca56889b210515d62d4918319020dfc9a79029153e16a4640918306f2420c1c294ad06ba49f43a992250aea42e47d85083a8422cb22bac42f0862004421492250aea31d22d4d029153e0d7493e8753163a2c041bc837f070a2cdc5bc94ad244a333484191ff086210a42bad0b92202219c85792651a76114c2ba85a90b5649dc29d5101843604fc62981170bea012441550b9a44a019c932821121f63ff42e0508396022c741bf8b7924fa0de459b835d210640a454f8b1d16020e14a568379166e49f41bf8b7906ba48947d85029a0522c741b68b00a053460c1b68c809f633ff4810813f1a75320657d875d15ed2f668ef846908ce076c523c2f300d128ee5c5860921562c7493e8807177e2f343b0875f297a29645708aa10ea6260c4c3893b11fe250c50189eb10220d741b7837b070a2a7c59b8b0103ba203c51d8bc7037638d45b280111ece0c1c184853d0aee1ff4523835506a608ec72684711ca6354c30d8f3f0e6e212a523c3071716201c5df876114b22b84550840d08a6212c82587371736554c72284b308fd28ee403911a931f0c041b78e2a83770f8c2328387085233ac1a981bb07860b3c0fb829b124906ee4c781bb12d1263e05781bb01c1237e2f984cd0ba9149e89b835289db17ec5f041218f6a3152030c061167204842fc91a4824313b45aa8b5700c22ce40698b610a4e04844c78b65103e2d7c5ec8b5b0e4a42e462c8b508e3b0e3c40e4061a20213b45aa812100c22d4c3928b5b092e034c5b0852711be263c5b2882116b215fc2ce897b1826207c38e498f81a649d246fcb5309da2d542f685df15d63b7c5ab4061a20231fc2768b5512722bac6388b570bc64bbc19b92610a4e048436a8ab514ea2c846e880c106c640bc4ba897f17da238445c8917159e0afc4c7812f00c245340f188970492237a49cc6051029034e88080d302421c9c2768b5518fe2c8440e86db160e0e641c78b5b15d62ce48268b5281a718142768121023217e45909261148e048408c8b210a4e2bac2768b550bf22d5c817897913f225fc48b801d16ca24e45a883b301a620dc0fd948a927317e45ab812102321c9c2768a3b16a913b609091cb1902451c583893909da471a49ccc81160e2c845ad89b1238e00745b08875236d24d641b902913f113b643f8fb115d613b45a8801d16c222545a944ed9f622bac6408b210a4e10fc8e3882d003a208440f8b6116b22d7c5a9948f160e010c1bc91e516b6451c43a89a71362250443f891704ae096c1738ffd16420de45168ab514ea2ce46e8822306360c7c05e80b507c224c449c89350dae2fd44478ea509da423a8f2c12123971c9463b51c78242492c5b091c38e4e31da7d8ce5122013206090811916c23ec41ca8c80a1030e2c11d908084e7500c8d3882b042209cc0fc508186a6314c75ac1c1022d149e2938b551d6a3ff48804eb5967204842938b550bfe3134312881510322d4c37c835d160e420408e8d1915d646fc5ab92ef0bce16bc2448043221a16c40dc80b30ad63ad409751bf8bfe3464859910d037246f6297902ca10304842938b550bfe2054583881906ba1b6c5ad86f9189a2d843128b211ba2451c840904f216602cc244831f1226304c43a8ec516be1d9c40f8b64a1032d5c2938b550bfe048436d8b5b164237445838c4d16c242045b2882116b216146dc91b7903e2d7a840c1210a4e2d542ff8c4d24e939ee0f982189b4b36944d845278a4e048408c859116a639ec68c9085072a17749308a17291e2d6c8408b65103e0fe45af91b18d3a0eaa840c1210a4e046493a4e7b96a204842938119287526961bf804319be269473d8894a0d703ac05b90678b4244b409745278b22048459090670e4e1c945b0852724c2291c6d78c808a4f048483387250e4e2d8459086250bf232048408b650c522d6433694790d1e41ac2bd8527249142062c888211dbe2d642bf8a46a0cf419c6388b56a0cf205430290b916a228ee62c8b2115d603045a985df0afa16e42c88b391ba203c4590836316a604845838a3b2003010c9b690c68f4f303c40281e682430484880479da45604a2090cb530f4e2d540248b590afe04845ae879d16c200743948f3116ca2ce43148c7122f22d5c97785df0976171c4c18987193626e4a3b848921362d7c58386a323311e765ae8b5320022d5c25d87a716aa177c0248b590f3a2d748008b530e0a1f444c389b920ce207c925500196ba2d4c38287a716aa01245ac857f024242142fc8edf164231d45838aeb06f2))) (q (q (ReplayFast.packedGroup 6 0x117c00882db108209743e9882724fa255c9fd90db134e26c461389170fb2213c5a58dbb16651f665e8948517991f4e6e8806112ae1f644278bbf166e4c34982831f122624346098c951d8a1f4c42547d99ba22eec5a58b33297e1074103908b23a50bb605985f910320d7475186f904e604f406e94030b5e296c26686e909961bb4312864b234e19346af839b0a0e4ca45088c370022196c7c882ed105609bc3a882db0ea610344ab8dd1126a2efc59b8bd116022e2c9828043063e244c4868cdf192a096c3ec884a926b213c5dd8b33297e24d2139c13d0bf23a8c40c91bf199a192c8d3864d0e5a1e947e184cb0dda16cc03d832926c209ca3d2c5f922d6176433a854f089212a42d9413d8bf2137c76f84150bf204e43d28a73103204f44118dd114be215c5b78b09103e20845b990731b7104f62fc91330c9a04f434c91bd21651e9676f9280827317e440a87250bf2012c76f81390bae17643398d0309a2006c3d2924903b219fc92586d1180a0a9c4209280a49723d49405249828a1a640cb8019246f193494047a58af614cc0338c04827317e440c81390f4a196c29886970aae45aa3d2c0e514e63b7c39287a510464a023d2c5f910320d74030931d2502207c95e884b1406152c73385008aa715b43d284b709e219742a9521380d2469c347852f0b5d101e16c8406a41725b42b852098b0a442a456cb1f164a2b9c4568b02a3ff075400851fb99fe15ea656c69b092e32b440651ef97262dec5c79267164e0bec5fc51e581822be28c1cb2b16fe0bec8c187d1273146965978bad1726429457c5183975a4f7c5d74dd59baa2b9c1b68b1e9ceb39d437a4a198c5228627afcb310d463d7a883c4970eba487c6518a76a15f2bd40608b8ea10708ac1af495b92b615c20f5d0830ed22d145a49107167a2ba42ff8b050086470c5a38701087e1f443d590af168216a440c8b1f01ba0d741038bff0912269c4d88127184e21fc48b82290aaa096c4ff828303d60bac478c8f1120942be8e18b470f56179c85791511376122447f9403012a2d0a889cd1517fd1e7602189b50f3942be3d58d9d1679420e72c8e51220d412e2c2866101de171280fc675203d0b0637182c10dbd32061c4904a953f17b47e6859d06060c144bd8bf5142a3ac2533c0650af214d40dc476981a651922d4c5f51a31034e41680d30b51190e8d38fca8aeb16142f28be281a720c45338d5d105a190c3b48c811ffa034c54f875d2306040c5e08701045626848419085234a15d24d0c70105f2081c18d8913121a26e45f681e7108a303a3b4ce510c8720bc533882d215e0124aab89a10ed2190c3ae8bc10dfe125c1cc857f009642c405985a312f6304c44d9256934342bc4168a670092555c2bf8d5d1902268437c8643230617b48f2908301a642143ae84970aea2f048a9895121bd2686857882d14ce0124aab857f1aba2684069875d0ee22a5456a8bc123ca420c8929085153e15d432184bb2225479653380d3215e20b402495570afe190c9fc918294cf299c41691e5153e2134a568727105e20c4428934f238604648bc90af2106320417c836312fa31c42ba51e5905a16a4a328a670e4e31628e5c3510ded471e3398675002146dea5a94cea2b71fe471387ce98b70e2c91240d394ce034c393915a81a720b46ae87691902316c85780492aae4a948db90830182034ca3688f912ea28cc81d40d398b64f0406951b798b60124952882d2aae42bc3b48c81176e35745dc8765159a291454690850aea190c25d9113153e034c37c9124a227178c31480f11bde4a244c183031936286262dc76919022edc6ae882d1ffa17fc54f91830456316c84291130aea1be48d2c0f10c8652642f384bb100e411a62dc82d0ed2460c0818ffd153e32045db8bb9210651b462d85752552190a62dc22b0bfe3a8c06e86f92a7e370c0728c5a9e8f192c6e740d3a15e20b402495570c524a943b48c81176e3574533838f0c8628cc9268bdf173e421484181032306030485280430b3e034c4bf8ceb11723d1a8bbc0431b611da64059177249a20b41c887690092555c8578bb71aba4f0432191a517be15d28bbc82d295a45dc1cc92baa34b1da4302810b009643ec6d18149031e0c6456d5177976e20b454f94ad0ed2012495295571aba460c857924d0c864f045ef81e7173e26d418c946d1289440617991a697ef34441e982fb221e2fdc18e50639ece418c880515ba2b645e463b8c810c8642bc5338119210603042ba882d0206460c021917701a620a4aab89e10c5241746b080e5153e0e3c6755177905a040c2ba83d305f620bc4be515b905a31c42d451378ce619d4880cf6700220bc43fc424f86065492082c4cb099a0412081c24f020616a642694ac8aeb2e8c3ae8b9e8207040c44d85748207093c8c1835d24fa420c1bd94ad244a093c2ba85a92306420c1bd94ad06ba1da485786431dbe35749e080492aae322c314810317722e7c5db85df217312ec4ea41038eba081c24b8103174542be5ca875d1721190e5c2875d1701093e2d4857506ba52f45df8b1d049e2cdc982837b295a2e2c3b487191736554c61f89af182632ac76f8b9b17524ac42ef85a1061e234a127cb1d0aea0d7493e8643153e0dbca56811d244a2e2c9e08b9b06322ea42ef824e9f6310bc2188010947747fc46e46438aea) (ReplayFast.packedGroup 6 0x3048bc8aa4a4fb164468886291592213456e804924ee02cc0608aa50c0a49f436d8acca4fb344455489ff13ce0d7474f8ab8a4ef1644024806f00da01ac028804d009e0f4c17d831d06420d7493b8aa50c0a332ca278207155149de1bc8aa888f311dc23c52758a42147c41b526f80863b24513851d0a3620da930c6c10d761254813907d24920a2c6a250d59b82435474452598e4600ba849c8412126036c47a52578d42495618388f8a4a321cc44588c110d211d4847524b82160d6c11e924b0021090e987824306a9492e2fd901ea49305f40bf8132a16b3ec485a5237854e06540345211963a2f4459b8bcd26ba2d3a8eccb1915fa2d2c6b38ba48fb30f4c3ec4c8595a617021ecc2b30ede1dc4445888f12160bac1ec9015190a21a2870c21300d142de3ea86f49fb303646734135826a54fa772c5f5189a16a406e4cd599aa26d2160c5791dc904a625d89131a2226e416081289baf1c346eb8f3a9f1f1d4c41b4f0d900e5262784c1d520a13b9632581b89cef021404086789adb213c20a498181de03ac5f342358bda08d2424cf59216e260a3eac6cf03e63a2a11ac0c120fd001600288491ada2e943ed8bd110421f5432f858505ee26045a580f10b8a262c4918235102e0d747338e769adb08d46384005846a00124c0c8490fb62f4417b8415257a08d43cf912518b2205c7868ee506ba31dc638947d28d62e94411898100c208ec1e382fb1d16122481a47db909208d43ed946b1ada3c34922884318b220b420a8f090f0a20a4a5f8c7123b13c265a582f70c523584638941e9dcf25d447090689adb08d464ccc7f2489236e32d916a90931e8c9248f0910421f543d18235102e316440a83990bba1f6ca35884918e22e8a424c57f0cbe3b9a3edcc77046b1f6c11a88db1dca3944424921105ed21263ed82351092236c77288210faa51cc64c87a31ada2e8c32f85e71ffa2e8c7288ee79046530a6b6c7db046a4af4392827299334af43ed82351092236c77288210faa51cc3928b191ffa09cc4118b4b174a018432f85e71acd236e3ed8235109220843ea92bd28e61c9477388db0f461a7417b8b190bfe09cc4118ba500c2197c2f38d67169632646668f0c97d33f6483448db90ae2f223edc84910421f5495e87250afe1614a3587db04e62e8a3edc84910421f542bf946b0b0a4af439287a304e62e923eacbb10f462eba11ad46b0faa2fa47869237046a1f6c57d4235a8d61f544248be91e1a208c03083070602201495e87251dce51cc24b86d510421be43d187b314a22b6417b8bb116322d2c2f6804307160eac00583f90a223b941bf8889129a23944a88a2712d625c402c88db046a43824a6cd15193635b435e47dba57a1c947738b85162e2f2440288490df217b49fc8f0d104601841808b4907160eac1fc8f088fab51ac95e87251dce21244108be91e1a48dc7c78bc9152a293456a8baf162e2e1457d84970bda1f5468a8c9b128a1dac2d0869f0d4202dc434859d017e189c44547d5a57a2c5c5c2923715f6010c2f687251dce125c4248821175e2f2437c879f11ca254427384e30fb61f542588c39250e2534110836d06fe09545a48ee503f60fe44334f8fa8d64af43928ee71092208437c87a30d3a294456c82f717622c645c38945187217b4021849712a21d843af8fcd144e18ac7c75237882a4c547844be9a57a1c94a358be90f462c5c7738b8527f22bec6d792bd0e4a51ac5f48f0990ae3b925f4c41528f500565c38b7f170a2c2c5c08b7d002a2cf46f08b24950f35dc60841b181de06c2424d2bd0e4a21247738a870f2a49f437c87a3170e2fa453b8497280a2e5a5f4c9af0762212454387a317d22e9495e8b19170e0bdc02187251dce1e5437c94050cda45aca3584b11e112fa695e8a870f462c645c382f700862b6454c87b10f6621249ab87251dce49f43ca86f90b72179c9229237280a269c4d7946b24d2238465583b1092e2b1c03c8be9144d49264278bcc90932124543d35f179921269ab9281257a1c9493e86f91dce1e8c17b8b8716322ec491b89a718262fb4470897b249618a45cb8ffd04e649245a58ba510921614543524b970e0bdc422924928d615fc24b85ed0b39492617b8ffd0bfe09cc5a58d19174a2acc599523797fe29dc59984971a3217fc5cb51d38bfe346240dc5ff280a206a8b9d407178d43fe1e98d2ca11b1c94365508b9f624c3c008502d8f4643fa4d6c70b13ae26b27e2c3f915160cb264cc5ff18ea2dd463b864d0df2208c2d78061163212244f3820719313b862f380949bc717d439280dc9b9b0e142f880430759339e198821719ce0cba6ddc4bb0bce37324a6c79f0fb6253437b4c37986e195e6f183ff0cad30de61b88f501b610048464c379b7630dc77086d09b7716d461bc4a50016210232bcde3042e195c1994c1789461b4232bcde3042e195c47a85ad0da1301603387911809297e47a88408fb320a4030454f982e303a139c13d0bf209cc8b585d90cea1f643d2854f1e8d1f66139916b0cea41e491b87d8926b2a9c6af93188fb304f42fc90b3209e46443e9c699245240b2139c5f9027a0bb41399079203e464491b917321650bb62fc8fc484e717e440c835d1d461be4139813d01660bb4244848121f23f0caa08a3f00ca019c914852f099a1ba437692130372196c33a929f08c6)) (q (ReplayFast.packedGroup 6 0xedc98d88470842107c0f295230c292ff6359829105722a740128e6f0ee639845fe936f201d362692c88250ed1298e42682b91a220f4c17d8aff14c62e647b08b1a94c70ae435982fb0aee07ec58d8207177a298c33785670ce62ecc3fb8ba70b0a521c6c44a638aee298c71386d305e612948d393af00d11ace15c8d1107a632f47b686b315fe0de458d4a638f161e5c8d393ae8d671acc15c82fb07a6344465e832101663aa47b68a9d2446008c1ae87731286334464d81dd163652ec1b08b4d028e203c0838ba7002214f47e48b990afa25143de92590e462ecc7c18b89178a2f9c32f8613106e177c35286a70a2e390427b47bd974e2e642be89450aee2a746688c9b1c620bcc5c485df00f23e3c63e8625252e20dc5d9875314c61fdc3de8bca9f1f15dc33785671f063e3c3fb4fc98c02012c7f64dff804618c42cb8dff11151ace15c83d31a2232f47b686b3169a0d8458d4fc197122ef45cc9501187e1afc37c936a8d670bec15c83d31a2232f419080b31d523db45de8a9d2446008c1ae8cd11936345458d837915fe07740a3880f2976041c00885771f923f0437c8625223a20dc5e587530f7e3f8c94b91a70d653f2615c8d1105f60f4c19080b3244632f47548f6d177a2c6c1bc8aff028e2a74011835d19a2326c2bb8e3105e63f043129297234e20dc359cbb31732322c3594fc183ba1a6434a85dd0c0219bc5cc950119163e0c2ce4e3183ba4e0c2bb8e270ffe38a47184f6d86160dec1fd4f19936e1b9a754c2b9253539be15c882d0fa249026ffcf6d1289298e355876514c536265e28be7179625143bc869b177930262fd913c97cf2ecc6048ba695872a7452a8be6859b1fdc3fc86f10dde15dc1668ac3047d323615c8d1117662c449df8baa97fb0ae452a8a9d0ee6249c97c844f04c605445fe4c09978a16144eb4a63924e3a5439e8e5307751666a438c0885db303c1159424857316641768ffd0bfe362436d8d1107a60bec531831d01663f046238c8d05721dcc4938cd1105a394440a86f91bfe213c3c28c69040607f417b8a9916962e1c74990151be6107411580431ca621a497c8c0f0c5a23cc48f883719be1d8c12c82b11fb5362653182b91a22213c6c48bba94c70bb42cc8ffd057220b43418363109e0bda176d2450573166442882b905da39a45b742ed8b32214415c85ff1a222c244ff837906c2396c59d42b98b32470c2ff8773124e34441e982fb06163ff47288d29188e0c740fd80b31f8237fc4ff8e6917560bb45468a631be6107415c92f89cd317fc63c42ed9d263a545db92e317810ae66888ffd1ca234a418e809f02ea07f405981fb191a334478f88690a2218b447988370ea61d8c7ed82b9057a0d0c2a58a03109639bc2ff8fc11ffa39444f082ed0f4937fe68883d305f634a418e8c47191a1dcc4938cd1160a2b945348b15162237cc20e80b51d264be414281e51ca62fd431688d5106e1dbc1064d2986163754582836315c91d765b68f31168516663ae859900920c2c6948dff17221c9462c8c71192137fe694875d0b320124688884f172e1c9c8bc8d6d95e239a41bc8b0c9a531d742cc8049109e344469482fb07a6205c39382f71ec22c62694c3d305f60d741cc838f188e0c7473481fb01823aa457b475d8b3221443ae48ef8bf218145b38b6b22822bb23aecb69009234441e982fb248a48947d7835d1a522bb22ccc85119a20f4c416859920e6243c5b68b69106e49144778851146229e435945998b3234441e982fb1e3235b43ae835d071e311c0fd8e691bfe3aa639286cf1862006c9b24e6987a60bec18e8c47061627fc75493788ebb166478c83d305f6285c6ff884f244a33441e98b971cd2294454c86290eb937fe6ff8b909adb45e43938d6c9e3334444168f1922f21c9c3c24f19971e0f4c17d90228b33214468883d305f6166478c8b8f17562db47e4902395ea3d845884fc9a2f21ca4a8c4f198b32214468882fb1e322da45c88b931c1a1ca47988b3f22f231c45788c8b06c6275c6238b9503f64b8a78cc8511a22326c314884f11de491417b90ff205e2d2c83c941e91df0f4c2bf862905f623bc5b78dff9a22326c6ff8b4517022c4c0258f6115ee181476f8fed173e02cc2ef903a9bff34b457b839900962c4c85883611bfd23be66883d3106e1d4c6888c9b0e521b2c366848903f6167465e85dd06ba20722ccccd107a620b42cc8a4917262a445d68ee925fe1d7641b86b38eba1dbc3b88773124e34441e982fb1c96408c34f86b31ca60aec78c88ee8b3321441e982fb0d3625148398e69171e3fdc6888d15040e1c042cc83209cd3322c68883d305f60c2c2bf9379161a32f4190836106f202cc59f814715e135d65cb8fc905ed1dce3b9885115711dce3b98ac1109a2b74045808d1a2249dc8208c471552081c56687291e623a8c7348ab1157a2b1455280f125e6179c6ba5277909e2b62820cffd156239441b18aa4a02312ec3d5904084972af456285e50d9a3b1c37c881104964eea3b9c773138f213456e4773a4ee2b242bf8cd124fa0f4c41b806f00da01ac028804d009e0bec428884f15722b649438ea113ae251434d8acd0ee61ca479889c718e245e455890111ac22b12943c84f15b2214455c8d1107a60bec3939179154a3d8455452778b2234440248851109e2ae456c92770e4e) (ReplayFast.packedGroup 6 0x1e8e3d187e090b724e456e885b155a214c56c837b009e01bc028806d009a01ac10e8f53289e081c38b8ef514bf239466f89e91b121774411804f00de0144036804d00d6514434e8d150d7a12246888ab505f63aec18f8e9b158124e6027806f00a201b4026806b043a51445318ae1003a2b6449c87530eaa3de45664939843a298c570801d000a2b6442d8aad011e022c046809114be205440b8c771272177455e835d15822a9438f80c11801297e027806f00a201b4026806b043a514404780910df21c943f08a5f289d298e42d87738ee62ab252fd02b10e91dce4288ab9109e2b64393877306ba0de440e860515491dce4278ad90e4e022c046917923862a9455e8ac1018217b409988b119361dcc81d8ab510522b2242dc85b15ba046456c884f15c24f9c632485b97ae216c0598a630116023467a885515720fe41968393154a04cc4588d01193627ac6c48acd10422b2452f8ac1102215fc37c8f0094bf036c32b8a5e9b131c5c4084cf586ba0e0419683f91571298e5eb885515720fe4196839314c5216e4268ae106660fe410fc855157108766ff881f043e087242cc4891fe5087e570821f1572491442d811915b9087e63f89c6843b362410e821f1d9a2b3210fcaad103e2b8410f82210ece23943b98e308ecf081c047808b04aa1c4e38c8abc843f37fc803421d955a37fc037806d00d60144026804f13be33d4a27821d043e07cc03382a90e262b643dd8ecb0de51c4e40f8ae11bfe023c04887670e26216456e86f10f3e1f844e782b91c63209c55a45298ef214a47aa4cf593be37fc7188cf51eaa2b62718c81f15c237fc36492770a531eec41287510a52465475f4dff97ce2b743938d8995b233d6427881f15c1319642b8ab898031f84632813297fb2b145fbc5e515792f9e40f8bd7909a2b82531caa5146f17c455e48d195b2214c56e48c1976a384c5d447bda55a2f5a359c1d50d16470231ac3932705080e3cb878b23d107962f88cf51b0901c615c9223057221340388b1a82b318042fd937e80e30ae4737884d153a079435980250ee6249c6888c9b07a60bec10181fd0f7a0d741c6831d169a02cc6f9841d02ea027c97c8b890c6a177430085fb17322e9c2be807910e6223c6a28f1f118223dc5fb84791fb62344038862902b118d61e98cd112861dcc15c8e6f0d6607ec01281e5109a081c1018d1105f61ef41ae831d0166249c1c68b4d1be605d420e92f900962e2412e809f179e2ef40fe81dd023e326c0a2863517961de451b8591104a2ecc7c18837201e145c288857f00f2184c2ef865b174e04243df8ecb0ba928de3bc8a9d018e432c4508bb3146e2fd231ac0b303fa080c54e8cd10c6a20dc3128dff1e4918d65e78a9d0ec61cf431a8eb7128923460fe8203179e2a740128c9b0c6a177c6bd47bd85721acc0f2884d03ba1dcc4938d1119360f4c17d87bd169a37cc1b0831d016605d404f94bb01ca399c49088ff2976039454e80251712012c0a685dd0c0217ec5cc8ba70afa405c03c8f1e8f7b0ae435981e51cde21345e7882d040e2ef40fe8203153a00943b98943124e33441e982fb06160e9415d8ba70f7a39043918bb300962f145f385850cbe23447498c010a7a3cfc6c4844f106e184c28b8e528f7b0f4c0f282b91cde21345e7882d0d66077415d80250ee60bec18583a5009623442bb8e310f7a0bcc300907091a307744078fb1002245b4234810705e640340a142bb80963e6a0f2c2b9105a490421f86b31cde0ae43b983d305f6079415d884d15fe23445318aff19a207ec1038bbd1a223d845cc8379063a02cc5c48043202a385c31a851117fa20dc312862d0a36413c5d98ba7090e3c942da84a32a3e3aa45e585090d9a1e5c7c78bc513ea058c9a594969f1f1c3435190109d531de48654a6385720f4c66886b303f6081c5de8d1105f63d841bc831d01662e2402190151c2e07f40128e6f0ee6249c5a68df30c6a298c5d9862d106e2ff63a986cc94c72e6454e863b1e4a414c2ee8ba725e603c44908d0111fe04c480b819f17ea01fa31acb99040e2ef41018a9d004a07ec6688f1f146e2ecc31a9053106e2e9c887900e946f3a4c74a8bc51d9a2f2a468c2b9109a2c6a15dc84d03ca0ae457f8b1b05721acc7208bb30df21dcc6888cd107a60bec1038379177a385c80a872317fa2e245e292750c5a010c41b851d0a2e0aec25c86630f6a23444a784e085770ae43598e411a220bec1e98207177a33445d9877306f2385c80a8bfd0c5a20dc3a981fb0ec62f2c3688a370406009454e81fd0e462f14749886911e6249c15d815317ea25ac6a98b89008649d437c8e6f1e7e3a4456192f9055e0ac43db825d002209643a881d511c623ac3f48c950762212c937865b0bba1a5a0f2c6b3057233441e9853d14c621340f288371b122ecc720d25926de2ef26c4c2b9153a1acc0128773124e0f4c17d862f0c5a36241db931b050a39826c4c62d0c5e0ae4359877305f6055458d8bfd953a00941038f1f177a1c8c7498bc483cb15dc531884d05722bfc54e86f90a7a020c35980250ee634441e982fb0ea620bc6c48bb303ca054c0aa815117fa1d8c3b78bcb177a1efc39187fd1fc62c6c5c48bc505ba0de47b080431d260c745cc8e910166469c12c904f11c62e9c24388e10129079635980250ee6250c49383d305f6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb453449d190b22a242c280990daa00dc01980350072274454e865f0b96261c50a89b91a1a1b8c3728a8d0d461e7c54a84510d9612243d48a990fee15ac2708a7c946f207c55049d190b22a242c28037006a00e432f884d0b962a844c3881f137233ec54a485990b2208455049c790a62a6242cc85911d7213454e485981321b5442c48d190ae29e242ccc770091026636a803700721be442c8a9d11d62a3434d8d0d136a26ec68a88ff14fa229c54088d115120264a0148d1807200dc37c88eb151a34344dd88ff006a2342475c859153a29f43948a990df200dc01a80390f521b944dd88ff114e2a046438a8911a3161432f85ca914f16e42ef8a5290b72a3434d86f9006e00cc53e8a69245e3eac1bc8207187e3ca242cc8590bca29f242cc6d5101600bc54485850df200dc01a8039208e1a8c54a881f0f4721345504773902235bc7cb476786064562389cb3314de2cba383d2e116fa17ac5c6421f9e2e03dc773421d976200745d941679d062ea2048c6cf090230c2047c6311c8502362bb8e290d1d022e3258fee80df180485e406d8cae16d4252800b066501ae2b18fb080a31c54408404d809a2aa2027c791288501360b38add011a2b145fb808d158a01ac036804f00de0134028821d1d42022c048808f28a23e3c55e408f82ce2f9c56e408d82ce2b740468385154a0dbc558837b155a0d7410e8dc121aa07cc67a8bd6811b059c56e808f011a2f5a047c16711a102360b38add043e013c037805100da0134035808f155a207ca28816715ba08747508823156a059455887ab10422b24385808b011a4c4c1c3824b016607ec77a88e311d632546208d0110ca08841a98357081a0394425812b0cb6197c5528ef71589092e1fc9262811f01ac036804f00de0134028821d1d42059c56e870b0616092c4f48cdf142a3bd4a62808f03f62ac4383878700d601b4027806f009a014410e8ea102ce2b743858eed1fe51c1e0b38add17fa059c56e8a37154a17743c3821d0da23a5c80584ec8497059c56e830b00d601b4027806f009a014410e8ea10e16024440888550bba2ae4410881f10462b24a288ab505f6059455887071dea53140fd87870da2122455e804b049607947cd8aa48e0f01ac036804f00de0134028821d1d42059c56e870b0116023447288e311d6275c6208d010b0a15fc4438ac5158212c489984ed0bb202cc55280e50255059e0b38ae1003a2b64632816715c22af4035806d009e01bc0268051043a3a8404580910e0e177440f85f928a23e3c562470798ea2ac43838d1915591c1e10e870700922b24035806d009e01bc02680511d422b042bf816715c2007456c82f91f1a207c56a470780d601b4027806f009a014410e8ea102ce2b8400e8ad90e0e17fc3d4871318ea207c8e98ab128a22ab4115808f184249aa389c16715c20074389416782ce49da2d4c0c10bda320a0b3c851157201ac036804f00de0134028821d1d4202340b38aad0b522af438687671fe64eec2448edf1dca2a94560804901822b24641912d20751d9e035806d009e01bc0268051043a3a844288ab902ce2ab455e870d12a22564038887f156a023c558838f1e6210a41a9944f04421d9a047c06b00da013c037804d00a20874750808f01160d84a6f45a980d601b4027806f009a014410e8ea10bba31d4558822b155a0be41b0808f01162af4386825911c631045f6834701ca16a456285d9102a12c43948d0d289d16a6558806b00da013c037804d00a2087475092a90bbe2a947288ac082cf214455c81670bba34620b3c851157234bc035806d009e01bc0268051043a3a84a27869b0e02059c558822b10a22ae455e90850ee5059e4288ab9105a01ac036804f00de0134028821d1d4231647988c750df2513c2ee8abd0d3616a42149085158a4e243b984bb129e08844708c531c26039456485c90cb6059a2d4c06b00da013c037804d00a208747508f31289e1a6c62c8abd18ea177437c83952042338c110877311ba16a46424773958a4e2425d88a7129d1c4e55c885715b10876027806f00a201b4026806b043a5144047809110b607ec3b9944f0d3a1c4c56e871710b22b643aa8beb1a2a273c3d1485990b22b84027805100d601b4037804d0ee6513c3898add0e2e216c0fd821d138e2ab41bd8a5f1f51271e42c8ae1009e0144035806d00de01343b9944f0e262b7438b821d28a21a7442d81fb10aa2ae41fc89c71dea239466f8d1513d21aec6c48753108240f4326917e938f215455c8385207a2a9242cc9c70e270874027805100d601b4037804d0ee6513c42d81fb10b21c4c027806f00a201b4026806b28a2023c0488ef511ca239c68a89d1223a2b8400e8ad9000a1d543f04859809e01bc028806d009a01ac10e94510ee6513c34e885b03f6023c04888590df21c9c56c80050eaa3e8c3f0485986ba205a3b9c85b03f6087455e8c0115ba1dcc56c80050e3e216477a835d142d2166392808f012223ac47383b113a21f843a986db0d96177442c477398022b7400e81b30ee62b82600c85315b230044298ad9157a1c8442d81fb1dea337c4f48d6b15823fd44298ad910aa213455c8ae11bff19343c3920298031c8c42d837b06de0e041c28aad15622ae455282171c6a47847b38acd99fe1e243fb4a6399f224e69f5821890b724e456e885b17ad) (ReplayFast.packedGroup 6 0x3fd44e3403394d20d1c53c81b30c9a208c53a8a8d103e2a5434e8039153a00dc019871709c229941c283ad14da510c1fc8753006a095c0fd90a901b632c44e34035868e29e401b803511ca238c68a8bed0d7645d40fd926314e10eb601c8a9d070a2a3438b81b3006e00cc17d8207082e0eb447285dd199113865468039153a1c5c0d9882314ea207c54a869d0c021384536837b05f6081c20b8cc911c913860d9864d0c020d1c53c81dd0d32207ca2180d9207a0e4c8d691f8882f2a3401c8a9d0e2e3eaa0d9ca69036600e454e872114f906ce5408039153a06cc54285e10afa1dcc429884d10aa0e141bd8a99154229e4532903d14d906ce01c8a9d01322a440d9836f070a0dec1c08a7114ca29b453c810b1476370404284cd04763b4a0d9ca8100722a740d98d6b14f906ce5408039153a00dc01989e513d227ac66f8d0104ae07ec0d98a71082e29b47d584e114ca297c04c8a9100722a740298a7500e2214c5508f531531138601c8a9d006600d42f78124882f06cc5388033006e27a466f825703f600e454e834714f2092c3d143478072215454e41b3806600dc4f48cdf04ae096416e89eb1a02278c5f68039006a45d4567834914ea29b4206841714f20f8c0d9917f0726429a0d9c1fb14ea29e41f18033006a0ccc80d80b3025e299201cca7d09c20d1c54280390bce06ca01cc4e1007206ce53281b31ca2234201cc4e10fa206cc1a38a8501322a4401980350072172432f8a89280628bc2ff848901661c0c2718959117204bc1ae881b1996208441287948e0706cc37c8c768b930d1c5428035007217244c38cdf114e29b427081b3006e00cc8e98a7914d20dfc38148a780720d1c54280350b92261c66f84e1036600dc0198e0b14e23ff453c837514d21c0e38f8c0c89c306cc04c8a9123862a620d9c347150a00cc01c8a810bbe06cc5468497114e261c50a84e30e3229a20d9c1b314ca0d1c04c8d1b152106ce04c8a9103660d7450b8a8d1502125c0d9835d068e2a142ef857d01322a4401980390e0506ce1a38a851502177c2be8099152200cc01a8039036629e42708a8d092e419c0608a6d072a1c0e9128a990e22138c381894e89c32a041a38a8501322a4439289d118fe29b20d9c347150a2a042ef857d01322a442708a8d0e4a274453681b3153229a44d289871f2d27462be8033006a030409788af0e0723847cb44e1868e2a1454085df0afa00cc01a849720ce03045368a691502125c1a38a850bbe02645488037006600e438c84e312b221fc606811915310d1e04c8a91006e00cc01c8347151a29f42708a650e0629e4534871906fe274454085ed092e138c4ac887f181a313c54c49d181322a441a3891d8bea3134139470394d217e453e8347151a1c642708a651a3229b41bc8fab11ca34543818a71071e333c540885b8bda030483b4703868e29f4546871909c229941bc8fab11c62fb401b8035159d138604c8a9114fa0d1c5468037006600d460c831914e229b417c8a6906c21c641038abe868f0264548872518e1026604c8a7d0e1a29a204cc099150a138401b8039068e1a6c54687030dca1ea47be8a98868f138404c8a85006e00cc48e89b5137a345443f8703151a0d1c534885b1f5648bc1bc8a791ff629921a3c4e114da24743818a8d136a34544de8099150a1b54534834714e20e2c51b8ccf03f62a0461f8a7c868f026454284e106322994491887f006e00cc01a836d068e0d2412b830103f6294a381c9bd124621fc04c8a8509c21b5401b8033006a1c0c5368a6913a2095c0fd8a3714e20d1c1a4830114a70184719841714f128de18c838b199e34ea4e8c099150a138418c8a6514d20dfc8428a788e0726f449189bb1a021c0c54089d114e2300c1b08a6893a3138404c8a8514fa00cc01a8ef914ca29a406085ed25891c0e491887f09c20264542803700663a8c667872906ba2a645348c03181a0e3c53c44e1953a271c5298a7109c229941b88a6913a21c0a270ca5314e2138451b8a5d006e00cc01c8cdf137233ec68686e5152a2a343cf87790ffa0b74534836f04b1138604c8a8514a629c401b8033007215ac53e8709154a337c50a89b909ca138467d8d0d0bd6122454a8a8d15021de490d86d114da07ec1b2825714d12a965388a5d806e00d448f917514ea21344118aa094a702645428a5314ba29a4025870307023e6c53c4a6f8ce63bda52fc85514f1297652985dd01322a1436a8a7d0bd62a0474c8d710ce6340c2d7864d0f45294e04c8a8514ca29a41c28a5314da1c0c2f78a8110a6213442a8a99154229e43268f7128851c0e3858037006600e440889e919be28544dc82590e0633ec68686e505ba2a6454a8a5d1519294e53283850e1600dc019803914a620441d689e9040e337c50a89b9151a09643818cfb0dca0b7454c8a9514bb1e7c3bc87fd14fa15ac2724a5394ca27462f88a7c8e0700dc01c8703196902664e88099153a28de3848a7c90b305dc52e4099807200dc42c8a890b0a00d432f85cb130e26e467d8a9501321b9c5298a36813300e401b88591512161401a865f0b96261c4dc8cfb152a274404c86d50f3e1ea454c82c7151a1bfc53e42c788a2426c9718827058d294e01c803710b22a242c280350cbe172c4c589230132201434d8a8d109e214454c8a7922f23cc45328a71068e)) (q (ReplayFast.packedGroup 6 0x24e02680330125015e019804d00ad2a3e019804d17e52a36019804d19112a260198c8e879301341e4411b809a046a542c04d0066393a541c04d00663c7a540c033009a54a223ec033009a11f250cc033009a2862044c033009a022253ec033009a2b5a53cc033009a415a49bc04d126d2766019804d13b129d6026803329b9235e02688d694e300cc02694b094db0134a7b4a69809a36d23bac04d0ee92996019921c8c6f013431b49038066240a335c04d006619aa2a1c04d0066150a52fc04d006635ea52ec04d006648b252bc033009a394a529c03320f928ee019804d212d04b60268033025928de0198ea494530134019905a805b00cc026802c942700cc0268a1293fb00cc0268e4493ef013481f49d180663c0a4e3c0331d5d26960268f5691d700cc78248d1809a00cc79048ab8066013479f4897809a00cc7304893806601344554871806621c2004c033001121b6019886c911f00cc6a9488b809a00cc73f4873806601347424869806621a240dc03317e91fc6019804d17c91fbe019804d112d1f8e026803311250cf6019804d067901ce019804d00e51e6602688728f2b01344474059809a0162381c04d111515760268bfa895701346a2444d809a3a4220bc033009a344a118c04d04610f661cc8148803f0134019865f09761a6c5828207145234a457480430bce04a46eb8e571b8a416c86c8495091a0bfc4d388e3003e0f6412d43838e520e063cb923e865312ec2ef890883bf1c3414b41d9a9563a745894185a23a2efc5cd94bd2aa61af207fc7510a563b2a046c185233a06149bd82111b6e207c046818503e608540fd801b104203fc0ef832907021fbc0ec4381904621040058ad10af214ec89984aa8653143c2ae87c10ded076637c881f0ea632c47b887e30fe21bdc258832903b24e9c8bf835d07023d4440889e51a2a46843a98ec10d3a51ba1c0c799163654045c48aff1f82345c7a643298d32173434a41df81fe08446db808d03e64f8c378919f19fa32c43f2867503a21a5207fc08d030a08440f9821503f6078440f8d5d1042208c3e8872f27824f8c3a98f7103be37048bf80ff0f32033e067838507062bb207fc03322fe4f046ae8a5517662c6c5de8b6317322f14a808b8915fe03fc35d857f193e12d402189a7135e189c90e83b1059725ac51340ff9aba2ef45e28bcb0d7603fc44341df889a21545d98b990afe105a046c185042208540fd83290f2a46740ef83810596021417a8db70e5e4f8c0468e29270a32c21c0d19d103e357441085790e5e4f04005806927c61d4c38187070f320d740678385065e0e0406a8aec8e072ecc5d38b99178a2f2c5c487ab17bd0b2e3ca8185233a08440ef821505961cbc9f142cb842206148ce8db7103e08540ef8d5d0f2a2084411832903e607ec3a98cb110761c0c0ec93a703a24b741d0811706ba00441ad82cb081a0b643ff86f90f322ecc5de8ba7178a2f2c32f929d0d751e6640889e51a2a1aec8d047038d321a542ee8e771bca19e40df81c303360d6c06a870283bf1e540c2919d104208446db881f065207cc00d81df064a2104658878d0a1a1e649b18577270d077e3ca8185233a08446db81f31036020c04293630aee1f0417a86950ffa3bbc0ef481b8f2a06148ce8821042236dc40f83290036143c3ccc1f3042a006c255926d099e1bdc3f187e9108214ec0054417882e2f123cac18526f50ca60c2937b0652208410891a7030a07cc10a801b104637f4243839d0f1a210419287030ee70d5c75a83528e07113442a8bb3174e2d345b18aff0b9316149cb444d84662dda1ced1a7073a295a1afc7950b5d0ca68ce8185842207cc10a801b0b92113494093c100961e643818329287a1404998818513ee353c822885116da2dc45b78aed1f3e2d9c32f869b108a430a0c2d43d2782322c3b98851178e2c745df8b8b02ce2e6c115869b0bbe0612194c44d278207ec18c85f9103233341ae832926621e8c413806106be2dc45b78aed16ce41cc5b4890f0d3617b4818435f90a22f1c5da8b1d177e2e6c115869b0afe0d7a381c01b042a1724108844d25021e640fd8703063217e440c8ccd06ba0ca499887a310363ba44878851163a2efc5c58b01173608ac0219553024d206e6ae93c110362144687876925762dc4576907316d2229e2f68d1c90372ed45df8b8b16022e6c2bf95530bda327a3d1d1a7209d1c0e00d82150b921134940879903e6140438147998092301ca0185ff0f2b299c2544703a87a35749e08703023a1dcc4288bc7176a2e2c9568bdf17351dce5b88b6f16f251845b34703a87a35749e08d4f208a21446878b6d16e22dcc8e28aec8a03314c8108a731d69113600e882310420184381934d0e5a32ec22691251a9e2a0c2808f9f10ae1782381c01d0e5a31c22e4c211042a046444d92811976208c40f8db700c220842e485f910320c9442084390f3214cc0dc45c9a69a420428085e110ae2db458485c915d9178617b8b19176217262f384e38b0a138632f8d66882f2d8c5bb8b1b28262d321d6ca8f16c50d1e5b88b6f161250445b942a5a7d22e920d9cbb10c522e5a04ccba913fa2e6a01cc84d173500de23782a5254500d63129442806700cc550803911d500ce01981b300722a74326803510821e1c4e34035806606cc04c8a91068e29e401c8a9d18ce) (ReplayFast.packedGroup 6 0x11045d687271bde45e44898b7f15ea304c42dc37910b51106220806110161e1410e8bb507a60bec588875d175632345c78e0b16862dfc789837915ea181463a4c8d901608745da8bb108820184588875d1756470c8e98ffd175a2cac5a183d31c151e1656b875d17561f4442b878516da207c5d7869d191a421468c91d3072a17745c78c8b07562dfa646c81f175e11040308b110eba2eac59582fb10ea36e44d88917191a17fc2fc8c8a991b2c443ae8bab040e20641ae8399063e02cc7ce90ae95af38a43c2875d17562b5c64691d3171e2dfc24b8d190bba42146458b9d18fe1be444d8af5072a2c4408c8bad0d36437c4a68950991b38a45da8ad708820184588875d17562cac1038c8d05f6246c4278bb11c62244c6098e3315ea0de471d8b8f10b62dfa71dc44100c22c447fe91c31e8538ce6e7875d175639448bc8b8f0e4e2dfc7838bac9c6338a45da844100c20bec588875d1756081c56b83c5188e0c841ae837901663a7c57a4e2995ae0f14220806116221d745d5880b043a0fe440f8b2b175e081c43a89b1122e32f41ae83791032181457a4ad795ae553a70dc38b023247dc9814e0b8d3626861b089a09c0b1ff42bb85791e1200423c1c7270f761fe2220c82710461d74aab8783165638145b6839507c6474c8428d19065e322c2ee80b308813816411885117691e0e4118baf176a37b43ae8bab10462ed458887831762373c5ff89b1122e269c6208def175a370c4328b4304420e3c8e44def96221d745d5820723861c9c5bf8b8f22f22bd41bc943f107d373e588875d17561c645bf478390461e0a67dd0b319f6373a56bcb6d10162b5a3aec75d16da202c6f78ad7176937be3ae8dec8f53206c14e475d9c0a2ec4394881707322bd463f8b2b087e1d746f78bad1622202c5bf87a925523a8c5ce4e0590161ea48e98b2b10161f443d48e511bde2eb45888e0516860be41b08e1b00c210747054e1b96562c4457a83791bde2eb47028b430456202c5bf87a9255217fc5ce80dd2a7e03944138acf29b22eba702c80b1ffa1ea65d987a9175a37be3928a170db631fc62c835d073217746f747a996fe2ecc6d787a9210a34bc1ca912315ea1b545888c8b173a2a945a18f5b21f6464c9948c630f091ea65958b7f17662c4438686d5171e10fc57a90af06f2010c2f68e0519162e7425d92a916861d741c78bb10f52386c8e48ceb0442039475c86e49c372ec40309183103e1e12702cb2b17662c4457a83791c0a2cac03082fb162241e46388b430e5210745d88e0b8a9e3e9c3c24e059766208c63887290f0937be5958b4305f22bd43928b1118ee31c45bf90af2a8a4002080c1d3020205126ddd52d0d9914a639185289b6b0db46074d8d9dfe1d4437590d29af7225c4254d6f80ca354e2528c051abe16d20bdc17b00fd353e7b894549a8b49ec7f84d239fea37fa68dc78d1081345e13182610125344e8c9807a836b46440db81b506a926262f380f110320d7497989211a0223fc0978d6500862622686c41d0a9d33eea9d953e995332a48634427884e2c024a3c059128d33d607190fa992714d47e187a48c07180c1cb8fd897bb324c27b454f8a9e2f72673c07b0b61332e0428081292d332619585b4997712946334cb784ca295a644cc89161132d6577871105ed324e4ae87f0991f2df43868ba099132d9c38f8b7481630d3c0584c8580c653941508c328a7f151c29f84e498cb228c3814c53aa624992610ca570779303606d93d700d1301e2ec8c0381ca399a600cd030d952ff656886d097f7283c7b3916700212fde252853a97eb035c0cd4bf384c609944c04add8552006c10d46e98be62ea230fc5d5099a14c203ec00500f90f0652487ab14990efe95a87bc87432bdc2f48b9e80fb01f45e542d186ae0d541108adc85570eb447c429d8eca1d8c255418b9c762c6c9ee8b4c80db1334265806d00f6036c1558215053a1b3c36880810dda386c7e383bf279901b626684cb05a21ba4a38872500da038c9d685d119ce16cc1d084a50d8e4b5a036c4cb05a21ba405883c100da16d40c6861f02d901b616884cd099612940c5806c8dd345ec96342d1899a0a740e081c5196d0aae03d85ab053a07040e285d6853b004422582d11f8d01b603482170666324c036829d055648fc86586e91d9620aa0c5c0b10316056c19986c728e12fae10a901a867f278c47089e913720cfc2e34be7a1362f325f2c8690fdd2f5e594858516552b867028b9295bb103454e4ad996fa2dfc87e8aee95732ca45928aa515cd2a7e55c9399153d1e9e6208bed0f4d2b5e42b821c95ab206c2554ac9961a2bc45c68b7b154b1c345524ac5977600745df4ac3892e30fc35c829111ad2b063f184aa957b215c5b74ab3961e26245818ae516162acc6bb8dba95732a8458e4ab596522cac5738ee116492ac6402880705f22ca45958ae7164a2c0c8c6865f155b1c348614aa99fae41a2552c4bb045603c42f3836d1bde411c4c5880521592a865d48b8b16024aa459b4a9f8f0a31a44d4822b283e213c32f858505ee2e1c92385e7272a21140434a9d9b1a22da4d4cd2316311d9e4d492ac806700cc3b3404d809a2b0a54cc04d0066498254ac033009a4942094c04d006604a24c0c033009a26023cec033009a1e72548c033153d287e019804d143d1d2e02680330e95))) (q (q (ReplayFast.packedGroup 6 0x3c45528bc702322f44096821d02ce41a46cd89831a2a42fc4138bcc825b06445cd8b01169e2c741b681270bf24ac42ee81792aa62e2c0218ba901e2419c05f8aa5178e41ac5df904d166e296441489a300c24c346cd843f0602399c8858669124223ac68088c9039e04c2093cb1d025a049c5a7817903222e6caa98b8b177e1c64025834905f2081c1b483d916f211149408727200e08841b04445977e2f34a5e8fad03090d860bc8bbf040e0d8417c90951236247c68a894519be3b14a5e82530ea60b743c143d99c92049a1b4c179177e081c1b082f903222e6c401857f22321af45da891b136220a448b8061063e279c73380b316f203941ec43498692049a096c127169e05e40c88b9b2aa62efc5e38049043a15fc58e812d0693137c59b412d84561a6c1b089d30259049e5a7817903222e6caa98b8b177e2c042f6834916f252241b488c1178e012434d86ff043a15fc2228305163a010c1158127145e222401686270b3a34744bd851d25d128be75884b5129e31048cc444582f206445cd9553171617b45178049043a15fc5df8bc70dfe1a6c1b48a59088a2514a0788f9017e246c31389a7212a36d41178ac2945f06445cd80c105f21112460cb4f16020d244608b371347046494048c1969e2c045c58191173605e45df904d163911160c88b9b02f22efc5e380490d3608742bf8fce86932e2c0bc8bbf03222e6c68c8b1d209a2cda0c8c179171628bc0c884451182268c67d8a990c961e942589489178e2efc37f8b4f0d362c0458e836d0456299c1808b65104e466495689bd153a248c32d8ea706912a666498ee494cf11145a789a3178e08ac0c88b0106da2e2c5178cfb02f22efc34d8b79212a192c48f87a5137212c48cc4a2f888a2d3c0bc8bbf13462f1c34d819116022ea458e8f0d154911160bc8bbf13462f1c34d88c10fa206445808a5923ee2cdc9828b8b18d62c74021844517524ad42f38dd70912123424a9403043a059c2c28a291b8a430c4a782fd05fe1ed4272888f241511164608b1d02f22efc4d18c6b17163ff45bc91f7260a2cdc2ff8191178e2c0406e848914ce3cec7e189a71362175464a887f122e196c89089e716ca209c95684451095268e8e188c183222c040bc8bbf14b22f4494085ff1ffa474c63b8819169e2cdc37c835d05f22c7498288c1175203c45c580430bce3c8c05980b5017a28bc10e858520d2260c4c3898b1a2a34444a28cdf1172294c12d811b153123060bc8272915f073c03988cc888f01644b842e38d3633540f341919cb20642163c56306ae071422541919ca2064408e8b79163a2d3c5e3822b02f22efc59b8d0713462e2a0c8ce5126923a3a0bcc2e3115e0b8c9408b8b02f22ea45cd85df058e1c941718b7902323ebc59b8b0103222c7437a87d5091233944bf88b9088e16a20c8c2c7142e0d747d78b0102322cdc5cd872505c62de40bc8ba9032220a403083c705f640d424490b683230b1c7d78119171605e45d48b9b0bbe1c94171821d03221bd411d87d5292a12242408ce51cc625d43cf92a0858f0b8c5bc8179058e2a8463c8e690c0a4ac49ff42c785c60b1c457ce6925010b1e55682e3115e4c1c0bc8bc7256a2ea45c58b9b0092177c10e88c112764a045018729058e1e7ca764aad978e05e45d48b8b179a4ab43518aa10e5239a472392b100922c0458e816715592a861719280915f0b8c45785dd1b9d22be0bc8ba9105208742c28bc7256a0b8c5c588c113064a0464d8a730e5239a458e91250e1a339485c8be685c70b8c5e38179115e2a843948c8717363ff472891d3153e2d3a643c2e315421ca48b98b8b178e2c743868179256a22bc0b38ba926e2261c49d89b91406212c372840d044208ac5a7838f14e640841ac8b01166e010c060837901ca4172550cb1d05c62f1c0bc8c7f22f231645508b4e85c705e45d48b8b0e4a321c5a78b1d18ee31fc8bc8b9b166e1bd46ea8b0122be0be41714c878e4a3162457c8af1423321c63b48af82f22ea45c58b9b009220a42ef872518fe45e458e881718b22cdc37a8b0106ba2d3c6e882e3844203c499141799efa17e436d85f924b604f45808b8b163a010c5e382e3173617b42fc8b3706f203040bc80e5025e22bc5f6928118ea54cc5a7417985c62e6c2fc813d16022e2c2f68049043a15fc58e8043166e0de40608a1122e62f1c2eb85d90cb612c40bc8a0510964a0463a9211104e4c320bccb1d17162f445e3870522e604f41718cdf13721b946cf822b02f22d3c368907903f6109a55fc5ed193a1682508c48920ce039480185d685c72f445c58a590bea4a0458e871f210a31dc7fe813d166e378c3928c87169e37545808a11094654fc5e39173043a08ac17c804301ca045455f8acf013607f448f854b19be26e4501825925ce1b94171882715024c346f6c66510952f9e2448be69b9f31e494042cf859e5382652c1f3048132367ea84688907120c36542678f12099a56bc497194a3baa3c2c0bb01862b52044c70b01122042263c4c71bed14de32685dd101621042d785370c9a177424380d719624dec0ee8fb91f95126e42a8b668883201417e82ff0d7a002424d421d9b9e202c3c2821d176a37b43c28bb115ae1d745d58c8d171e110459590851a320e5408c8c8b0bba2eb45bf869b075511063c28c8d171e2ec4588875d1756) (ReplayFast.packedGroup 6 0x545be887707562e3200ac6f90bba00740028061027a197ca6191d90d3a1d544a288d322c6059c50089c52612009c1ec803080271abc410821d103e018409e801d002631dc139864d0bfe3ff437c85af103237442d8848906ba02cc00a812d15ce2f5c5948989163d04b600e8005104204b42c2865f02ce1a745a4898915f5059e357902522c6107499e412d97462e9458782071d6621d2009c6af1042087400e881f000a01840b38b97164e2e545bd80130e220bec34e8179191641e498493790d76269c64a812d109505e640f8b95003a2e5c6dc8b0c82cf208410e881f027a00742bf816715ce2bec57e8031196a0bec91c4167904208742bf801d103e059c5c38b25170a0bec9fa4167904208742bf86af003a207c002813d18da05e463890790e5a39740b3904d12ad05e63578c6d0afe51fc0b382fb27f22c5c3aa8e3682cf17b42bf86af144a2cc478791af05c238dc83f89a7061202fc1b04127904204f45768b6700c2007410e8167103e2dcc0bc8b6f186e3224584907316d217b42198a6b16764c74093872518e213845b54433999a44942fc8eab21722daa213c2171b6d0f663a3874909e213cc277826304ca09841ec88f912ea0fac2ae862b1e5d0fae45587f10cca458a1ecc309075e223c42586650fe10dce31384930ade13bc2924361984e23e43a38749060e0cee27984ef067505e640f8b73003a001410e813d15da28c45ba8b670d5e1c443aa869d02f241cc5b494db0bda41fc4d380b7017e309c8168c2f09e613bc132833b84c22b520bcc81f16e61a74357801d027a2bb45b382730bfe2dac66685850cbe179c6ad8b3a82cf087409e8aed003a2dd45b3806116460bec40f800516e6059c19d86af0e221d5434e817916d209cc32685ff16d616bc2c2848920490cee5b9801d000a018459182fb043a2bb45188b6f069241cc5b480c10bda0cec1e783d106c231c440b8b6b06ba197c1b486a90d560dcc64a88e11282212c87189fd083e024a1b9c975121a39f21b4c65f05f64e6c8f1916312ea12dc47e889686c32dcc0028b2305f62bb45ba86f91d5644ec4358b090d462fe44eb84b100864d34458812f0bf236421a4cc770c9a17fc42086c30b5d059e0308b2305f604f45768b67003a0f146f3816716de0cec5b4805b18ee17fc78d86f91d561c9452185af0b621a8c0ca8d5f17f22abc9a6433b96de018459182fb146215fc2f68191121a325447094d10d461aa43558b711d56285c638835d16d6223432f90cd046b223c455884a83233d845844167964604f4576801d16ea2d9c35787110eaa1a740b381798afe08d20b3c13d16d2016c2ff85b1032a2a9c4f7413d803a181444d813d14e6105440c839902f2059c410821d03222cec5848b2316d60be42c28db9103e2dca0c8c01d10ae10520bcc60510320e641ae8a73003a105441186db103e018498e8857024d059e30288190732007455e8414825b309c47c860f2059049e5b98b7516762dc458483010a9d046e5008943140625e4315859f02ea185204dc11b1136026a08dc127166e026c0bc8bbf00964c1408d8ef917522e2c0c88b9b0bbe049c04d8391025a08740bc95530c0a059c40e872727c9046e0bc8bbf17162c7438c804b024e026c1c88191173604b410e857f2aa629645e88605023630645d485df02ce3e2435e90890ed61a843c290e50b420dcc4ba8b7911c207744cd906882cf15fc4d38361135d046e04d8179024e1cb4723409b83222e6c096821d0afe05e43e18b8b03222e6c58085ed025a08742bf812702f2554c5df8a5907160cec62d8bd118da2c74021836903f6026c83c8b79084e0dfc44488e51a2a326c4a68eeb21121684350811b016e206a04dc36903f6049c1a4833b163a05e462d8c6d0daa0e2c5c5819117362c042f68735025a08742bf9553177e29645d48167210227c410d882701660cac140806300c2168455f83ab21ee25d44bd84b30d42026c4a08c1310d227f44af847a86d3049c19d8b1d02f2316c6368191171604b410e8bd107162e6c58085ed0afe554c43383312596447c0598195271a08f467185a1157e10344ba897b0962325450a8ed31d92059c3eb884a867704b410e8b8b03222e6c58085ed178e049c0bc8bbf0dfe0e2caa9857f0d3625344c1809506762ea21a4c191173604b410e857f024e05e45c58bbf06922d941b48bc707b22c043e185ed071606ec8ae8d3b07d6023410d43d983222e6c0bc94bd025a08745df8b8b163a1c641b48bc7255a2f7c5d4804b024e0d245b283910bfa042c74480531b4643ec1ab81490866063c65292811c362b6a1b4c191173604b410e857f024e05e41ec87c306d230645d443d986922d9409681270376316c93f4369971606445cd85df024e0e440bc8bbf163a1c640258bcd025a08742bf9553260a06144d389af0c0a0d864708cab20d241842d04349825a0e94415412d824e2e2c0c88b9b02f22efc024882900c204b459b82fb163a4c1438c8825179a06144d88917069230647db8b0086934ac4222412d832201240938c5b17a204b484291a2825b0644024812718b62f441c581791736554c5c58bbf17524ac42ef812d210227c405985a112f6304c85f940c825b049c0c8804918b64c549404127824e18140bc8bbf17162c7409385dd169e06445cd8b01209a2cdc2fc8ba92562)) (q (ReplayFast.packedGroup 6 0x39745138a9112d50fae416884f07320b342c88049043a15fc4b3843314662bdc5898379214a0faa219c591009208742bf869b08662bbc5858379040e111466e883e88671a6c2c88049043a15fc24b843315ca081c79d89a711f2111617d83ea88671644024821d0afe03042f68cad07d7209c03043999666105457e8b87177626a4a3d80c10bda081c1bc88071d6641da166c2cd24490e4695b94ea859b213c416839107320e3c1668b3315fa2e1c5dd8b4b209a26a2166c391071e0e642c8882d0f761c9c37784b1059a08742bf882718e201844a98a7b0cbe384c4c182b91b010b363dd838f10520b321c8c8510b2249145918b6716de2c243939007040e1c6411083eb07225284576880719c10fae7d7839a875302741a2437595da17b45b3434980ce37d20cbc1970d31074e0e9810702950bde00885770ce6490a0b4c31f121a245447c8cab0d62168a007c9ab12f224440b48127040e0bb406083790b46003c191913121b20f6c53c42ed840e05a42c88aef00621c6476285a3187e42243b8876f0d421e12170c4970e3229da166c727189a17e441292250dde1bc4166904905c2006c242823f0102330469a94830d0e188a170c5f90a2a133c8f58caf28d2117423192930d290af63928c9081271c946388c59012509ce5a28d6115ed07be103914c82f321b44524169804e008c2d1416792823f9a09ec947093904b6599893d06f22c62094cb2501822bba086caf115ee1a6c2de4021954e28fa009c01310ae0084009801500c2104c04d801d14a20bdc5998b87103e00144108bc9043a04345cb857f0bda04a463885f90df22064666835d16962c640218889025a2b143928bc30d46420a096c3010afe125c34e8e3702ce439c3b0875f0cc6089c2ae83ea8253007417b85ed104208742bf8bc9000a104c5d2865f1296212c5a58a010716449437c8cef1776125c34e894c821b208400e8b87027a19342ff91bf199a2e942f08b4a804300540308013087e026c09e801d06160bec1e3810d0d5e20843ae885705ee2e1c1ba802118ee19342ff881f06921be439285af14863c6c5e485b116322f0c059819500861a8c18e8d5f02522abc5d2402185ee0dd452883c705f6104c5cb8d75004215fc06085ed121a245480e8c9518be32ac95c83b50b42054c0aa860b03de122c425888f00120af43a187f10f6a1ab2086c01310ae0432093c99d16150436009801500c20f1c17d84130136207c00e8bbb000a20845e4821d0d3a00841398ba50b0a197c8b14021972e35d42bf8cdc802b208c04d40138136208c04d813d003a0184093881f1042001410e8013002a008463885f920f21be440c8dd106ba04345968af7170229145a28273162610745c88a33254a010c17680c106d212c407280e9157e175c2458493075104362fc881906ba0184009801520f2374463886f9027a208410e881f003a1c940968179021a05a45a58b49163e2ba459e8b05168e275c06085ed008644ec4588d9682d3001420e871305da12c40b48bc917862c647408b8682d30bb425885f902d203041708a4917062c542f68043157e122c249836901ca03a42eb83a98cb6212c501811b12222a0c8a64369868a35cc09742ed8bf245ac2ec865b01ca368442542e18bf20b8458b8b8500860bb411585ed19510b86351913b22c612c446d41798afe2e5459f93091fee4bfc2a78b96825b04f43268cfa8043026c030812700260054410821d103e04f400e8021100e16146458b9f18ee3ff4392812c8043026c030812700260054410821d027a00846e88179165a2bdc5c08b9f168a0d8c97980f10bce2fba0bcc821043a007440f8005027a024c096865f218a0b8420e884b140626dc0bc8d2924b90b865a48ae9167a360c5a341799042087432f813d0a9624ec67685dd0e564f143268349197616ba096cb2917462e945a08b0f174234a468640938e4a31dc6484021813601840938013002a208440f813d003a31d41c78c591ffa177437c812d0e4a00845be8b2917462e949c58af3171a2c3c5d0804301820de4351913b13ae23e425c88b1136a24342d4812f24563b5c0d088ae80431c9437c821d000a197c8f7905501260bec0108a35170a39ac5778b0b0d4644ec4eb887b22c612fc4c189b5083e41947ba8980804305e40108afb21722be2049cf5f165d008640582fb06f200840494179962e42e458a40938cbe024c4258a0702f203ac7cc40938182197c206841f08420d54072906920ba35544c18043079e0f441d383a9162e024c7b241798182280c08d8979122224ec7c08ddf09262a32096cffd013631d42ee80151042087400e881f000a04f45968af7158a2e045228b9f13c22ee45c882fb01822c4c021837920ba03ac096831f1d0e3b5c1b486a91506189c3ac84ef1fa60dca096c90d122a245c64a88e1273632ac2a9884b198a1aac54488aa802b208410e881f027a00748e98d1918fe42141ca85dd0df2322c0bc8b81173e2ee400a90b9049604b45db4179872a346400e8fc50d12076c47a9442802b177409e8b4515ee2e7c4f08d671625004e410821d103e018400e86af0026474c68c8c7f210a0e541fc85dd0df2322c0bc801506024f9c6318b3f167a4cf40fd80b315ad05e68428c7f1a320e54357813d003a092c396812d9f8a420434491a92885005637c85dd0d5e) (ReplayFast.packedGroup 6 0x2bbc5c38b0b19b22cf4912865f08ae2e0c96d898682e704a4096884f179248941944127964a2cb45988b030e32441a086c21d0c52003c0c8812d02521da44278591105a316408683990e4e452a086c12d105a06ec41540318b220124018838f18b2489437c8b87177651fc5e484970d3a4204a908d38806316444148061009229840188119170e2eec6368bc929fa2d2a018cf0f16062b9c58f8dd11baa1074885400f84a218140c8812d02521da44278591061651f40938953001e18a4419821d009220a4393922500c231641ae82b90062246c57b92f31689003e2c8819104a21814094830b024e254c427947d0bba04b43b4882d001e27e441b83d300c220a410e865f021a0be4188831302e655541c78c5912ea25ec91286f911c2304c4b38c3d276d04362c8882d025a04a43b4819104a218141858127001e27e441b83d300c220a410e884f28fa17740d9838f18b2489437c8d5d021a259a0d9c5910616254c3b482730cbe0c2c2c882cd1cba06cc7e691e309a62b62093c605025216444038c8b0fb20ad2018c2fb0b220b3440688f91956269c4868127040e3d8401886be856b1644401857d1b4e2df4674927915e5003e4bc859112a6003c8178af684a3064409681290ed220b42c88d1905da087431482511aba4f048a58daf18ea0ad2128c82d109e04a468c825085db20b442781291a320e642c88c4d00910646094884f0b2220b42fc908503220124128cc4d0731064684285f9025a04a43b48851109e08742bf862903222c945998b2d086631344b388a715cd064610e86290afe42142fc812d02521da4427882d0b2206444cb83990e4e20748bc871d06ba0e6c1288e5d05f223e44d38975121a049c0f782ec84a315fc2c88250873720b44278129210a0e64314857f025a164440282cd17022c4c5198af7008603048528db12aaa407403081c912fe0f1465c88b9002204bc07290c8859b1a7457d8b1727f22e1215ac57f0b2206cc128ca3315ee51b406088f912ea55520d9c57f0b22397417c8d4318722c2a0c8cd5d043a15fc8428591278236bc4b3810d05f241e40b9ce5d28d904362bf8591021a23e406089a712ea5554519893f024d04a6096884f0b2220b409485f918f2206440a86db248a1f6c5e4935b071e0e5437c80490d462d2c59989a9043a079c17c857f13ae26d2094c12d10a220b42c88129248a2d9c5188b73287a31e4394857d0bbe181440b8aed06ba06cc08c8b2301822c241cd86f500860cdc11087d504761224a4a8f8120ce41ac238848112ea25ec4bf80ef1cc63254470894119be22e43cf90cd190606441d28829043a243c32f94ed0c263f9c02b84ef02e60ad45418250832304a44289245105a2d9c0968b73287a31e43028aed0366046459187290dea1f542448f8112fe245c03083b305f606420d9c5df0afa16440248b71043a42e43868b08825304b42c882cd00920874a8b81b318f234bc79885dd0c0a04a45948ba1161e2e8c5a093f30d46323c6594129aa2e197c6768983130e326c4dc903b0252105420491e5165d102625d8408882b2cc40608afa8813221c4eb870d15622c120d9c5910092545c4278415283e29ec0d942cd8e4a0b3404941b3909e04b45e4859100924d6c9cc924713aa0872096c84f105a1cd40d98825043a15fc3148409025a226c2228a7b08a234bc57e8b8714a24d6c4d49399283e010c923865f012a28a448488491306261c4a780b70926122c4a189b90c2607b429f84f710d2257a228c12d1136111453d81b310a21024412821d0c5220b49228b67287a2dc484d865f097612244244445825a06cc2fc908518f24912096c1b3104a213c2228729082a2bf4413812c888b06cc20484510b22209410e8629102e205436586cd06ba177430285f9091207ec90f897512fe238448b882700c246946238ab4881316440d9882510a220b43928a170db60d742ee8605059a024c4138408859b046464c41b38e6a213c4168591059a226c1ba8d19210a31fc2ee86f90652046457e8b87177626a4412941f24d2125c10e81b30cbe487c424897512f612cc25b8941142a184c764851312b613da194c375210a34641ca889b0b22012410e95170c5211145c08af7176e2c4c67489e1154a0ca45a280b325822b4c3b944458b22012410e862906ea4214a8b8c7f0e5a1be468c85dd072a226c1f58a3515de2e0c5858cd908f6269c4d784451956023a23dc69b0c5220b479e8dab088a25d4aaa859d016602dc05f8a7903c227c2222c65f0d3631044708941145243bc9be8ac70c2612f45ee43eb8b22012410e8629210a545c68c85dd072a226c24b921f12ea25ec4708c13088a45541f58b0e888b08745d08acb20d233b40728e251c350fae24b8c7f0df234642ee9085072a455434d940f1e760eac0fd83e31c36264a1bac89b10a2213c4168591248a2d9c5188b6f16122bb41ba8119092e1c64021804916e241cc487869b193e34747e6915303f61dbc4a88e1b144e3ac459d803312dd0b36428884f105a16441cc82cd00924f0410e857f07d6047c30284331b5e2d9c5b78b0916e2455434d820716d630fc4d388f905f23b7499844339c922c8a1f5c591105a213c1cc82cd00920874314857f278221444b383eb144a2c945918b2d27a62b9c5819155092e17b402189531a3a454c83c876f12a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc1658b2b037612761bd8b10837708745d9848509be06ec23c8bb10ffa1e1c3c68cb11756319c0ed849d162106ee206821d176614947d88b4308562d640dd8c670af2231a0ddc2cb16560be410e8bb3148214dc23c8bb103762dfc2c8881f1bfe049ca2a8baf17562bd43a98cb10d3a1c542f88171102227944f18d151c962fb453b87cb2752304424a848d00b203a42c745378ca214cc42041bb971e0b2c59582f9043a2ecc5bf81bb0bd645f442086f90c4a20444f289e31a2a326c5f690cf043a2ecc2f5872317562c441038ef2885710ac89c4525843a2ecc2bb88c689bf137c10e8bb30a2a1fd43f9917d0909137e26f851588f22ec226fc45b08a608745d98b11093a2eac24284d382561e1c420449d843a2ecc1658b2b040e1c5c4268bb50256210434c87530ef617745d78d890d3a347a242c84d17690b2e10e8bb3109a0b2a19fc33f102111eea8281ce85970b2c23cc21d10a62eca165cbb5090a092c5a1881f175e11e45d5869d043a2ecc1fc8bb1207a2bd48548b1108f60b2c8bf8d4f0a6d0b2e0ff8bb110462d6410e8bb30e2e0dc4520898f1b1227944f489e31a2a28545f692f3224e2e741248d4f171e2dfc4e38d79092e0b2a23dc21d17661c5c57a8371104611ec5ac4485976a11e41fc821d176612744208fdf1b6e0a841088853176240f42428b43070e015c2e0943510020d5c37590fa893b08745d988c7055211e441c903d090a32c48d4813f1686076c1c38057101e1dcc8e393ae890b07ec40f8baf08f22eac34e83f9043a2ecc81e882315ea2d641b88b110e2e11ee23d8bed25e62e746a78b8f22fe2dfc86e8d8888f71c5c4d389e31b121aec3a9945522fd11e640f8baf043a2ecc23c82171b6e510c3c388c688f3208c5ac821d1766092c5a18b1102ca2eb47a988c6809f01a46db804e88a31e64466444599ae339a219c1dd0c02012c6d444098c4a14ea1f5c86d11990f0610e884d17650e6e19483c2868f3d9c8c74329a90209ea189c42f08d505be03285f302dd0bb63848d9c83d725141848360803f004c1898347168e0e6c4168683167a0bb40f58b45109e2c14380832923a62c7c4128b4307662d0450d801e87672a6467d439b87322d3c176884f1cd22d2a1ccc82d00250d1e1a38b4b071f213c009437585fe03ac05a8f22868f00745a7800f23862cfa194c2ed1ca20c4e0c88b3a85db2cfc166c00f00250ae63a685b0856b1cd43518f5129c62f1209ec7871ea61c8c10b93e2800f2e642bf89d68003001c000813c84e7317451b4251a1d20f0a0ddc5eb0ea61dec3c38baf17561c5434e9111102106ce1c28ed0834707741c483e3085211a20c8c851002505ce1799050825b0be415f412991ea035c2d9410d89de189c3094057870e15e42bb8fb117b1003695e879f003a3cb40068625021a015c22181dd024e45f46db945b28a64da437c828105e60d741c9838d0b7e11ac096918d168e35ac20682f90251003600692bd003a3cb4093903d28a64da48c6837b0259003695e817318ce21043c3924d0ea64e4c03481d726d22f0400e8f2d024e003481e94530d261a648c690910ab21fcc17c90b5168d05ce95e81dd001a3fba096d2bd003a3cb40ee800d0b7e35ac4f289e31a2a2fb40968fef24061d4c3c3924d1aba34f2096c1dd257a1eac3288db728b6319c1798393071a11ac8c68b49081a2732095d4351b6d04a61e089e513c62fb40948b93175a17ac01790a082531eac6078b48805f326c40192670b3a167c23c84930f0a1aac3538bc0801b4af43cf800d1b6e1a1ca1a400d8bf6177495e812703ba007479683c10f3e0034288878d0af221048be94430d2a0f141f486f9005e463432d931f19164da417d837b102227944f18d111c96238465e831d1d7a07a493393730d521e12006c5bf0bba4af400e8f2d24061d4c3c3924d1aba46dc81e918d26d20dec103800c824f0774326860101164e4c8ee85b0821b4af43298cb080af00bca64864680634914086885116e228c401885ff1cd22dbc72d8b0916ce4f04103804300ae049c5b983470f56269c64a8c411096355c443865b1c122daa093c5ff10320d74103869b104a209c10e806105720bec4ff88e5136a243412b812121de317c47c822510e6113a02bc127108a015a093cb67161217fc72d804310320d747348b6f040e1a6c3e887690ee2209c03082b9083e108447289b504b60484481405796ce2c242ff8e5b008620641ae8e6916de081c34d8337146224fc4d389af136231046138d0110fe245c6ab81211eea1b7c877825b13fe43645b584b1096a015c03093250356068c413821d02562dcc05a8c290aaa206c2778283095504364288b71006217fc59d8b09248a39a45b793c11c1620c448c884505c500c660f800f905a1644428812d02521da40078b6716de2dcc34e849716120dd41708719164626bc6098cab13f604340248030821b003c428812906ea2c8c5b7812d16e62d9c3b48b0905c226bc65588ef182627ec4d889170e32125c34e9245105a1644393881d06ba27fc030882900630874839890f1872168c1898836801f0644094884f0b22094400780310afa49a45be8ce9165204641f54031801e094430285dd032204b40948769109e00c410e8629021a049c1ca8c7f0df205cc0d9910717762c4c57b8b45173e48945528bb68367) (ReplayFast.packedGroup 6 0x140308013105a003c0c8928116d2470c73485ff00622dc45b78b0916ce2064591869b06ba0e5c1c5801f263a0c04607949f123e33ec4dc864b233212c43d240158bea16c4859813519f5001641480150026046408e8c770df217b40028827003e06ec09c8ba1162a16140fa8d5d0ed2350c5db41f5802a04e4009811d18ee20b43948c68827306ec0098119023a31dc37c85ff000a209c2f6801f0272161458793f305c62e7c394941e8273005408c811d18ee1be42f6801f05f2001441381391aba234c4dc932f1b86494a09cc0150026046408e8c77027220b42f6801f061600143948a9e823b04e4009800f002a17b400f8005023904e608c8013001e005401885ed003e0be400288271ca245e44148c8b24ce514c5c98b0d0df226ca08cc0150bda0014413801f023236bc09c8b31165e1a8c4568b03100e2ae209cc013001e00542f68005003e474c08ec82919162b245c94119832200542f68005104e007c5b58b7316e22c8c351889b16ce2c24576949f100e2a92069c1f505350016002801d0136003c0698015027204645c98b0d17221c0408e41198272001400e809b10a2034c75181190df204745b74139800a007404d800f002a209c3b3811928a50476002801d013621440078015104e17b400f811d172a2e4c5868b691b8642144da9113164d0476002801d0136214441380d30ed21f4400a8d5d0bda007c1d28ccf06ba04645b98b7100622c246878b231b8608ac18c89b5137a2bb468a89c110fe010c35d89dd0e9209640ff82b105d623c461a4119800a034c00a85ed1dbe0eca002c005248a004a002c5f90732026c0078df901a6209c04d8005002a17b400f8c7723a61b7437c8c691352213c1718bba81a7034c00985f9001e31e470641158a4a184a069c0d30036128c08a860302723a2a08ac5f501a6128c2d98a5b154e208c1c192d081a700542f680d30232047429c81150106070c26891da8a7317d4a9b41398e5204e2069c5f501a64ca42d8864f01a64ca47a380691ab2046606980e51d461be43948823199e0d7400a85ed0136209c00f915718d226a4427822b18e64e02069c5f52a6e005608c85390ea6005406987250bda42342518ea3047f36ec37a8ccb047d005629c88270ed2005229cc0d32386208c08c853901264a0229cc8290376209c06991c31046004c08c85ed003e247429c86f9109e507c4d48bc9166637845dd453998ee034a08cc0d323a6208c30240d3859a004c60f80d3189e046215ec9071f2504661c78b9681a7034c41181191c1a026a069cb7b0bda007c4148c8b161a209c5ca8b2705f20af45c8869d0e3236e46a18b9701a6007404d40418a7201022e2c58527b61712295c5390a561d422f6c5ed0025182e36b84aa8bdb21442f68ffd0bfe20b46668b23006218168e192808bdb209c2f645fda44a38322f6c399013617b4007885120f22da22f6c3990136003c5ca88290376322c5c68851109e2da45cb8c5918ea1be439385dd16f642e45c945bf80460094191458f80c22d8a292c4f309de2b521d4c35715a643ea050c0a1075114561c4800b279e4c0224ec23b13e2334c065448585fe21a223cc38706a50f062f88c7a843b24d482741bb83762db410e8855176506ee0dd851484630e3412141bb837608c423c82cb8fca1f9c3c68cb118ce194c0ed846b0d2a0b640e28567002108c65bf82cb165608745d9823117561c541e08bb5090a2eb434d849d1622081c292864d171e30fc60e8d6a8a4b0b2c595823117562c441038485043a1cbc1e08bb5093a2ecc38a884124060f141f4857916b2200465e84611a223fbc4f285dd102112761658b2b043a12745d9448585962cac10e8bb3093a06ec3dd8baf1ece075411883c1176a08745d98bab0e2a0b2c59584851082480c1e283e91fde2d642ee8b111022081c8944485843a2ecc38a8a410c4a19346db8b8f050217ac24b881113ca345464d91851af2297a1bdce1d240508c610e8bb304621c845884231890a2ebc10e8bb305962cac1e08bb510462d641bd8bad0462348457a8127171e17ac24e881084631a8c0dd879f05962cac10e8bb313d2278c4f589b917da34046ce926b110e04845ce84b1096a08c41b2837d168613b457a423184420b2c59582fb037608745d98a410a4a2bd42f882311686163c0728b11008604bc0599133215d163e2ed835b05b2471a118ce6720b203a411845258bf613b42ec8c0316850dee1658b2b10462d6417d81bb043a2ecc3918f531a463d9c3658b1103f62e3c1bd8d6b13ca344465e831f078a42bc4208e35086e33ca242c21d1766207c24244d3815e0d6a0ddc1bb08f30f045da41bb88f22ec40dd85530b1e2eac7d38787104645f45ac872316fe134c633883d0af21ff422e846105e21a648e38b9d175a2c4432d821d176605945a1889f0c02322c88d44d38f0e1494269458f837611e45d885530b1e16fc29286850fe611aa2dfc58f08f22ec40dd821d17660b2c595812b10821d4c3bd8cb1175e076c34e84690d320d742ee8b110b7b362438b82071a3d163e23c8bb1043a2ecc1658b2b078a0fa46338b590ca215e43c687f70ffa1be42308b110d320dec10385dd18c1154e2a98c670ca215e43c6869508c21ff22a9c4df0a4a32c43f98e068a4b15e48be92030fea49c226fc12b10824ebc65841bb843a)) (q (ReplayFast.packedGroup 6 0x237416a8dc10216379424e48a5840e532c4d3889b9d5a0e0a448c265045e2242446c379057922263d887390c2e4a341dd83b502a2225a43dc44d076521ce42591631402162c49383b7196e0ed2436c3ad22c921ae0c887f6812f0b341c88683012d219e51b87028c2f1ec43d987370c2e054c0a88ac082331ce408c8a3a909f163c18380149067250c41984f30c2520ce4a189451fce0c1c52b471b8e362c643908b868eab0e5c1c78755044920ae8e585da8eaf0e5c3ab838e8f5b1a8c3d68c54814f250c12789d7060a149405341eb93ca07ac4f1436b8d4651121b3c36b07220d9c1d9434788960d1a163c10b17c20b1c74b48298bba3f72412c2fb2859149e11d85269043205c2f042d59b820b5446e47a58afa2a3223ec80508f9029e40380a6839715fcaaa41b1839606c22f1c5e30f4919e633988de8c13182433c481d8c1220aa32cc6090cb12066304896881c31824070450d8c121432283c6090a0d143e304850e82db18240b641bba64e06ea0b1c1630375140e28181ba82bf057c0dd44fd89fa06ea33bc677037519c633881ba8cdf19bc0dd466d8cda06ea320c641037518fe31f81ba8c7b18f40dd463b8c7606ea27dc4fb0375205e41081ba902b20a40dd480d904a06ea405c01b0996383a3edc02315291e7617d8a7489af1c343ce418789ae061a2dfc5bf11a11f6600d8dba81130dbc04447d78e32417a3eac57f1111046e2bf811a8007000c5f941b18cc206c23e1c5852171026604c838a8583019416047a58b0641aa3c2c0651f750f361c683cc8f071204a8f477b8e264eca3b6d373072d04362bf810c83671c840d943738eb20dca1e0c38507811dae011878483cb1c840f24767800626023aec7211b991d360128a828e87009c53c4733804a235a118cfb1046110ce1c984328e6317c46c2472f870e4dd2396c601251d1cae033945c87430e84112449b89360e0a394c67518111c9e903838e8e4b540c1cc471da77a0e2a389d3330b1d1c4694a83968df742ac1c546dd890248f2119c233073106de0db8d7c87f70fec1d946238c4606ea1bbcb3707160ddc5bc46dba1ae176a358c2910ee9001600292228d5b001479642b5800a0ad2003c005000d1a0e0028bd4831700140c542ab800a0aaa1d6c00507590136002804c82b300140ac4657800a4dea323c0051ea106be00281ae81bf001406f4607800a2a4a302c0051e71121e00284868c0700148bf410f800a043a2ffc0052a0117f600294b28bf30014a5645f5800a4dda13fc00504fd17b60028c7c8bcf001496e45e1800a46722b9c0051f0914e60028e5e8a03001468443a3800a0e8a1d9c00516350e7e0028a54873300145bb4397800a2f2a1cac005073d0e460028b4c871f00145e7438b800a2f4a1c1c00517110cfe0028ba68633001430342e3800a2e62166c00516690af60028afe85630014398429b800a2f12112c005177907d60028732832300143974185800a1bea053c6130c3206a4053413980f6339c94c85b281bb0e44377409b82a212aa049c5e509760cfa030c869120d00fe17f852480630014920401f9a161fda00ec5ef0b3a167c05f8a78802b001452a8b63179605540a88524802700145d38fff1ac9003e32b9092800b00c400a91d3006200541ca8139000a01840099085262a003c5c68af1161a007400f9309060237ec1b68345124223fca4d85fd17250076009800f002a00c41ca85fd003a0054009800f00624c5463f8395075217043948e0c803b00540189315210a0e545698500802b004c01f800f1c1a00540188093007e007404d800f00620054393917915e204e45868043164e0de4002806100e223945c893791ada1c6412b89130442304c8038185172900fe00a91c3007d012648d92f2807f03740248c77007e500a06ec0dd2386005206ec03101ba04e4002806100263ff4a0f801f109e178209bcc8d08d90376024891d0029012600a80930061005600a804901ba39a400a804918ee005402481910c7604da0c8cc4b002904de00a80490062394441085b10b5e04dc51f882520922a9a06ec015009228443968c76802b064416680dd002a2e4a06ec5f900620b3400a838f172e31e46d793c1059a2bc4002806100262c9c03888e507a60bec01881bb027210fc5cb8c7915c22e445868d6d26f2010c1bc8e0b121a095c4ed801f11f208943b682730579005600985f9006200140308ccf1ca23a8c7fe801506ba037400f8dd10c96324c251953f083a40140728345109e246c0388b3283230b340dd813900620014030819116522c9c5978bd71b5e197c7fe8ae7003e179c20e8d671565064600982cd037604e4018800500c201c44c181910b0a197c0fa8b931ca23ff457c85e719d907d60dd82cd03220014030801300e2260c09c8031012a07d46d7915e83eb04e40028061002601c44c181bb059a064404a85dd12360bec0188e511ffa206400f835d083a3c9c5594191800a01840098071123600c45c68e511ffa2bcc00f841d06c63c4209cc139059a2dea09cc13916fa00c4002806100263ff48428e51003e37445928aef083a01c448d8b0b1b6a213c5c191c3170d04e6018800500c2004c7fe8e5123a617fc00f881915de3744592841d06ba01c488440ef8b0a171447d80ef1386047209ac0d50ae504763a48d170e8d04660a983b88063) (ReplayFast.packedGroup 6 0x36dc1da837b124e196c8b041238b1e0e44080841d0ea608b441688170d5e1f441d6804905c60e5c1cf81230e7e0a0414982891b6e0ed4a218929059a244469641238ea6040411688d70b1e0e4420e804905c620b440b857f0fa210fc1d683970a4614841d9836d1202280c4bc854b0b461674091834492030db420e857f073e212c332866310be282450687e3044e38e4873891b0d521aac64d8871016e168a46bc79f0d5a1c8c8be48c3873e3b3c42f86a90d56206c50447df84c61f8c504885e8e7f15fc460862b02a21c3c4948991077a1cfc30c422d82021d4c3aa8757071608b4a2183f91b6e194410b92d70da20cb41c990f8845b163c1c887570716107403e804905c6205c2bf8397071e1d643ad83ad073e0b34308890d031608b2340c6ab0ed5184662f939b0d521aac39e8c20845b10743ac875b0ea63b5c4638681078a2104312870f1252270c501884b0fbe199433187e304c60ef44618611045a1d3c3548a568e1f15fc76d88fb0d561cf439d8a57288d1a062bf831d0176103c04bcedb012e23ea207c92914061a02080c6570bc2205c02482e30afe163c1cc8101059a0f1c1c8840f075a0e5c1d9870f11360a6c7a981fb1b32243462f94f52735226e35194128e1f0ecc171857f0b1e0e641e38391044a191c6c341018722163c1cc840f075a01241718397073e1d4c08085f9044a191c40b875f0ec215fc47d88f91252280c4d389750d020f14420862507661c3c0fd889a8e1f15fc19980b30bfa168a340c3b7076a054c0a8873904c612ac42586630fc5040632b83b30b1e0124171839702020e441cc829b0d46504c2bf8820820304f42f040978d56206a024c3970ea60e4404b8049020206f430345a790a20e622c3c4891b5906f61cc864d28aa208c40b858f128e16bc7ce84a515a206540058f5318660b341d9829b0df24aba080c6570093025c3a980490eae0e2c326920310820fe41fe84a50b5e16d430088d68093025c024810100ca019c695410180921d4c04b81011b5a0e5c14d86a307060e440de82bd08661b4436582cd0766062c0fd86f904a60cfc25d8e9b1889094e17c81fb03ba3a348dc91a701664fac18f840d121a2fb460741bd9b5a0a6c1cb85b30166303416682f906c61b4436581fb0df20ecc18f8c431b8501263a98097020236b41c18391072e17742f98601067e0af4024945507161d8c0de85a728aa0e2c40385850b0e162431d85b50166094c60682cc84a703c41c1836304a62454680812f00860eca129ce17063e1d341d940498c020af42f9833f0092161440b838b04a6169e40388030c020af42f9833f1fea0a6c1ddd4990765012630082bd0be60cfc0248ff5037b0a6c55283b28093180415e85f3067e37fc8e691df00920e2a080c09707220e5c3a984a51bfe0e2c3b28763020217cc300833f057a06f4129d1cd23be01262c782cd00e20d8c02441bd8722180415e85f3067e16ac2528383037a3b1c96b829b059a4aa41d941bd8c020af42f9833f0b4e16ac2ee84a507220e7c36381bd05e60ecc034836d008605c40ed819b0aba23240b886c7072203c421f825320c606740af81cf17d106f607885dd1c4e1fe44008dc90d021a34235846f08560b641ae858f00224bcc0de89211b2a188a080c0970ea60eec252810105360e0c1c883970d5a094c1d9870d0456370c4de89b91246281436686f3111201a4156870f0b5a4b5c166818b05f2303c206846b08ce07741ca470f8e1e07540ee82bd06da449c2c7826d1c0a00443f493670d1d22260ed864f0e1f11ac349840d1a811bce17987f5234e2a5c0ed869884a71b1c0fd829b094a128c1c8839707661c341158dc3137a21fc12987f922b60b64235846703b6077491f839484a70b74179825300d20d74387818a8203128c3918ec720c60754379864f234e16b491f82f3296e012c237810107291bce83181d501021a4c34c8ed5226e1fb48f58f370de50eee1cb8097094a37fc1c587630eca0e441cf8753078a47342c783ad1296222440186a90d561cf439d8a57077624b4480882f0c31252e2528dff0716477c16691cd0b1e01c450083970c7616c491b8ec705363fc432d868f1f9615dc7a28dc90c4522262528dff0716477c16691cd0b1e01c448d83ad078a0e441cf88890cb6197c19f894b01ca175a4a5c3910316399a444c41d0ec61d94439882f1111025e1c887530bf2191c3aa864d28aa208c40b858f075a107404b812724060fe415e8579059a0d8c904833f0be63d3c2d7868f0ac6471c9888d02812f208c2c7881728aa19341c88399128e025c2d749478bba17cc300833f0b920af204bc8230c9a16c4059809701b21a0e160800a812f163c1e28391059a1a0c6f38097104a12a4486858509022fb4603833e927b35c499c8e98923b00f41ad44378e4610dc36549199c1e4fbc089872e8cef202c678867717f5243e2508c0491fb0cf402689611ec523c620e8dda8aaf3fd439188df0aae1c8c3658ec711e24acca978e0e91e302143e088ef9e6e1bc22abd1cd1d8e1c8c2148ccb0fb2034c1e1811102c23d9ca4b806929c6155c64248df89461b2a46dc84118ce0ff46a948d79abe3012468c33f0df21f0a463c75b0eb212aa460c05913921dda456c6f90e4622b2457c4a519922a5a0b3c16712e922b66e1829a914f4e741c8449d8712))) (q (q (ReplayFast.packedGroup 6 0x10a40ae845d19d6227c0e181bf8e46418a0aec57911761ff49b387230f9d03868618382802f01243a98d050bf2025c1668429057a0e5c00b846b08ce076c0ea835d0766038440c83c304e209d40fb804307050386214846707660d7423581d503b60724056815d0ffa15e4034826d07860b6c0708221069e1a143fc856b0e460a6c1c186a320861b6c19f415d810a427c169835b078602be07080ae815b0ecc682838b0852381400887c10ab6159c713829b04821a3c37c835b0bba0e0c07287c300860cfc09885f311620b8c64d8a4e802f01243a98d050bf2025c1c5810108520e5c1cf82f305e202b40b88a6d002e086413d86cd1d8e0f0c3fa8241275e0d6c8e390e8802f02b40ed82f1012e10a415e8397073e078451b81bf002205741e1819b01a6005c36686d10b561bca0dfc577275e196c8d991c70ace158c14d833f0fee0ad41c186f9218502b604b82cd057a0ecc1bc82f105e610a403485790706010c05681f7078620640df90f083ef0af406981f7152e1b441ad82e30c06122407280c10afe419a056c21904f63b1c36883c304821284269409788520e1c1f18465124a11a4233832f042e08540ea82f104f60f0c40a80e10159012604b804910291536021836d04b1118e2bb866f0d290a761ca8468835319b434941238d521a02024c0970092208c1c540a799720042024c04905c615fc04b83a507220e5c1cf87530ed21d5c3b2862907660014091829d0dae06a423181d520c6029a231c3970722012404b83a505c615fc3b487570eca18a41d98123073e0a7436b81a9000a1d4c2319063033a153464d8943049e1f7c15e87e9067e197c30a861302ae1cec51547e98e52418a3efc2e3073e28641c1454d8246001421f83970ec60e7c3b2855d11921d5c1c88049012e0e94171857f0ed218a41d9829d0dae06a43a9810108c6418c0ce81cf085a22c44c18a010706153419f880b226e1ca415e860306da010c2d48131059a0394a0487a98222071a2a6c57f0cbe177c42590cd08461f8a231c39707220e942bf862907660e7c053c29b0456029c4da886506c71c341c141a9873e1c8c456829b014e26d2091c00502021d5c1d9804905c618a41cb87650ed220b42bf809707220e7c3a9817102460a6c35181a900d215e41b184630df222b44d98383136a0be41818bdf19360b3419f8a1907c60af465c91c72485118e2bc839705361a8c1d9857f073e20043fb82f1285600442b383830e1a2f7c4d98dc3067e0c0c4da92431936286415e436387660d8c17141a982e20b8c2bf806705e619640d483638392077415e836d017e08b615e82e30706180c8bb41a9a71e41448ad8e0500221fa49b38694824705c43ab80050ed2025c3a9872320c60754091817300d1048e00287570ed21d4c391906303aa02047638dad1e6e12847bf91371cc904063ab8769072e0e7c3a9879f0d5a1c8c83187f90fee06741798579147601a40b8829c813f40bc1664097872e025c1c587630eca0eb42c7804905c60e441cf841d013e18a43878831081d027e04b838b0bf208b408083ad0b1e01241c883970ea6048c0d4872320c6027c35486ab0e7a1d4c39190630ce207543b1876505c60d8c494882f12f2118c059876b059a44543658f7f23be01a4320815f0335118e17185870b45027e20e8809125e0d8c39c809f22c50d8e20e88310769027e47d8a03101224bc47c89750ce21d8c3b282e3073e1ce41328263106220bc6f983630706113c7e6859f091605d404f87a8889f177489e86028353048c2c78391083a0e5c04b838b0ec61d941d6804905361ab435189d722c623e44048831105e26d45008975125e37cc1da81a904c60d8c2dc866b0a9a1b9c11583b286c70b8c1cf833f0cce2a142ae81750b3e0d2e2ef83828247025c1c585f9020208b41d6858f00920b8c1c883970ea615f419f866d089e1f7c14d86ad024615f42c18803083a0e7c3a986d10d9607ec37c83b3045622b44788d45136a26f41b68831124e248c4488df3069627440d48d3e824719b43ef86ad05360eb42c78391072e4b7c09186f90d8e0ecc478835d03160db419682bd23be15e49214123853619b42c7841d05c60e5c366885f03ba0af41b1863d1176188c23084630312048c19782cc86c7107403483b306c636d242fcf7f00d20bcc9f587f905b2456a3efc7231b5a418c0ea8f7f1016129a227c04905c615f419f866d1006025c1c585f9020208b41d6858f072e0e7c3a9817103b6190414e8693138e17ec22787231b5a418c96f874f82be188a227c39704ca0e4420e829b0d5a08bc2278623029e40641de85db125212c478c444f89d24b7c3a786d1138607ec44c43639236247c03889b9059a22b488a42898bb617542fd80e5057a0d8c1a241238b1e053c8a1844f0bae24a42fd891121fe0af204bc101045a0eb42c7804905c60e441cb8097044a191c40b841d0afe202449787610ebe20b43e8843f073e048c1de83b502ee1574505885e824720b43e8843f0e721f7a04bc82d020208b43e8843f075a163c02482e307220e5c1cf87530d5e205c2bf841d11ae048c15e81dd05121cfc28885230a42480ca2d8393059a025c39e87dfa2c6199433187de812f10742bf8901077a05541cf88c310be270c04b8a08920324a44958979138a168c05d88c285131d4c14082930512) (ReplayFast.packedGroup 6 0x1243a986f90e460ecc02583831f360af400b86030086163c2848fb10a6a0bec06083791ec2245468085678b5204bc0d0855b87660bec7b08913138a26e41cb829b0d460e0c26b857f0b0616043d6922b0d5a23f229ac2cd070e015c92f847903c23292284c58f057a0e5c14d86a307660f142bb93af0d2a06dc22f846106aa1ff48a185610c4615fc26b82cd07f2207226bc0c106f22092241c15b0ea617e4633837b0af207540ee81b708c2154c4008f67032105762c8815b02ba15dc2f6875302ba020c241833f0332134c14d86ad09ae09ee71382f3076609ec03444d78afa1be41d9838303be2f7c4da863d239a477c2c78e4b0599134e2bb87530f8204ac3fb87230bf1120e1cb86470d4606fc14d415d8b22056c02483970ea6016c32386a30536057415ac1990e463b1c133923482bb1c8c83181d51c6a181202dc33f00b615f40ae405b85c6016c1fc91df07ee0fd42fc864b115d016e17182b50b1e1d4c19f82cd00b619348d385f905320a9c763405b859a0b8c15a858f0ea601240ad833f00b6480c2fc82990e463b1c1e6c7d9054e086202dcfb10af248cc34a855300b607547b342b582b647341f2864b0c86005a02dcfb1087e154c633805b0f9e15e41bd81e108be0d4a14cc6ad05360e2c0388383136a077c1d9415d8b220cfc0ad80490ea6057416683f900ae477c2fc838b020217b414c85dd230e179a14cc3970c7a14d432f8dad016a22ec3fb82f10f9d05762c8833f078a056c02483970ea605742c791cd07d217e41c5810107660a6415e85e7002e03041bc86250c7a14d4817865f12fe02d448b952b0da50a662bc823103ba0a6c34a827b87061c345ef863c82bb0c2c1e280491f62056c1d282fb2736243413d815d057a07741c6916d101e0bcc008840b020e38840e3427b878a319c2bc86510d2a077415e815d9ec20eca0adc0490ea6056c2fc864702b909c69138fb084db3ec4235415d82ba471c21782f104da480c2bc8801262206420aec15d057a208c2c78817044a0cfc2c282711f6218241d981d5038633e41aa82cd06ba0bec9cd8207121a0c6c41f83c528aa0b8a138c2bd1046163c2bb856702560ecca218841059a0f149cd820706f251d20aec8230b1e205c32d903d03ba0e3471a82cd28b6203c17d9203238e00447f7833f244e17741aa80e50b89056e32d8049072e1d4c0ad88d7102e0e0c056833f02ba16140938e3505c618242ef80b502d902b68e3842f05e209b490188410af202b40f085cf06a6117c7f7426d8cfe20f4235415d902e0cfc2c288d70cb60e5c24380b522fa05b436586cd1f62182495981d5285627d4531415b80920e2c0ad86f90e460a6c025815d085e0bc48b683b304da19b4138860304f6005c40e42718716056c37c872305360ecc025815d04da19b4024842f05e245b415e83830cb61d4c14c81e100ae19f4166837904e10a66024838b02b61be4391829b0766012c0ae826d0cda0e0c21782f122da0af4021865b08f20b341bc82710c4a09ec17180c10afe167c902897e84f719b47c8881c84e30b3408082bd072e1a8c3b18765073e005c2c783d300e20bec85289b510e60b8c44387ad0be612c444b904f0bb205c47f2426d82020e0c024842f05e245b415e8043010202141cb86a30cb61d4c19f8609090e077c9558f8f053226d4171856b01ca18ec0f0801706b2163c1c38071059905761cb86a30706196c0248753238e0cfc08092ab05c6057400885770cde159c7f187c3234e07de2ee8e2f090d057633887c30bba121c1c681d282b701241cb875302b60a6c3d580490ea605b47d883970716056c14d86a30ec61d9432d839f02ba0044178916d10020af402b867d0d0a0e0c1668017101e11ac2c783b306ba0f14038870d136a280493581df110e1eb4425833f096a108444b866d089a02f42c6882482db15dc2b387f682bb0e5c14d8083010219c433a833f07660e0c38687c3079a121a0add0630b3207540e18cc31be224e436640b58df21c8c14d8e710705017e420838b0b1e0e5c1cf805f081a3ec42bb93af0d2a1a3c62980690392116c2ee82cd1fc6389c03887c10df222c44da8a01053649ac44383b30706212c7ba822906f2010c64181a5016a2a0202fc58f072e017c0ad862302ba004428481d508d61a543fa848282bb15dc2b093af23e9056e420838b02b600442bb93af0d1e314c03485dd059a0bcc7f1807108ce1f044da835d053642941d983830d46077c17185f3067d056e3e881d508d611a434a81c707660e1c3f68113069e0b341c1918f067e01c426b829a80bf163c02f815b002205b42bb93ae82b721041c581d508d611a434a869305e60d741c387f50bba01a41668383214a01c417189830be6237c19f91eb02b602544fa829a80bf017c0ea815f1fd1017e0088577275e01a48a1805f1fc61f04120835a802f005c40a40ad8af20d541ad845d08be07840ae8694802f1d4c682838b009204042fc8017239a15e46828097059a0e2c15e83b306f202b407081e1238e1a5434781c90bba17cc1c182e300860304aa141e185e20b5c3fe40e1a39a15e421491c906b6117c7f785cf0d2902b68e68579057a0e5c19f85850cbe02b4178931111760a6c37c86a301c102b604b82cd057a0ecc1bc91cd0af20e5c0f086950392075422f8461015a045c67541e1a39a)) (q (ReplayFast.packedGroup 6 0xe7c1c18603034a212c3318665067a27243bb85170a423f342ce8309060e25ec540847f009906961718a03140225e4725859f059a02cc0aec00b28ad056e7e383a28203005c2f04097802e017e32685e080b71c8c5fd401780921d4c0ad809705c6005c32691a70bf20e2c179805b22da017c0d2810102b90696327864b18a617cc2eb8e01203e3f940df8f5c82bb025c1718017234e0bcc024805b22da19342fc864f0c760e5c3a9833f090e161432f80b5013e0a9c619405f812e0b8c00b91a705e6012402d916d070618ec0ad83970ea615dc2698e271fc60a6c37c85651c020cfc24387c280b7025c17180170c9a17e41c180490c9e192c62982cd072e0e2c3b191a705e60a0431d839f0ea610342148fb10b1e134c713810100e20f4c17d829b0df226d420786a310e60ecc36f8f75245623ec332858d1501005e04b82e302b601243a98fcb057a005c0ae805b085e3ec422a845b0aee51543fe85f90f3e15845fb805e80b705740ea81db012e0b8c0ad8383072e1d4c02d9203272621042a988170af211847b3921310020a6c2ee85f311a1057e3e1833e80b705740ea809705c6056c3a985f9037e016c2f985d50d1e3c6c2bb84d080b7016c1cb87530bf205740ea81bf05361a8c04b82e302b63f2c00b858f00920cfc0af801105e2119c14c83870599057e19f805b072e1d4c2fc815d03aa06fc14d86a3012e0b8c0ad8fcb002e163c024808505320b341c392632206329410a8d1306b1016e1cb87530bf205740ea838b037e0a6c35181db012e0b8c0ad8fcb002e163c1c1846100b61a3c40087fd0be61be43cf833f052e26d403882cd23be0fd4457405b872e1d4c2fc815d03aa06fc14d86a3012e0b8c0ad85770d1a016c78d84d10ba9057604b82e302b63f2c00b8049072e1d4c34a869306f6015c2bb85f30bf20e2c7d8810102ba016c351829b0e463b1c3ec893882bb1a542bb8fb10af23f2c15e846b05e2017a04bc15b00921d4c2c8815d012e21041c581a50d2a1a4c02b85790aee17741668fb108d611a417982f106ba0e340348011057a005c302858f022642940af81c6834b05743a98097108217e42c8815b0092076c0ea81dd057a005c2c781bf04da10bc7d8845b08b2456c2bb87fd0df2158430181a5059a0cb48098c5284db164413682cd00ae14d42f6426d83ba0af40e48841071601c44588383026716a41d9409782ba16440ad8049072e189404b863f1b6e1944329857f05e604cc0e481dd0d160af426f826d08ce0d741c383b3059a0ad6060822c84db07547b3829b0d461e7c0ee82bd0b221034214842f1f621164612858f04da0b34989824b18a64e3465285c106ad09b62bf82fb01824e6c8b189750cbe167c414833e8267025c6db82f30c7e15fc024862502ba056c1cb846b10c211bc2148fb1059a0e342c7857709a60af434b829b01821774351939b2335027e4008e270d1609b204bc62502ba16440ad80490ea617e41c5809709a61c8c8318fb103aa11ac23482f306ba0e341c3827b057a0b34060809f067e179c32f902f214a24244ba858f096225044fa8fe7029e0e6a04fc1d50e46044c6788df119e624e43694097871617e40ae815b00921d4c1c1809f0266025c400915b0d160c4a04bc383053618942c882dd05e60ecc025827b0e1a3e6c15e8603012d04ce31285910df2012c7cd82bd0c0604cc16e82f304f6025e15a82cd012e207215ac57f07660e0c021839705361a8c1c580c106f206942c78429207636c44ba897b039223e466f846904b60c4422e413387660e0c0258f9b057a010c2c886030df20a6c1cb819901820de40d2858f085211ac0e486890266358c45a41a587660de4060838300860e2c03883d31162159a0ccc2cd070e2184196821522061a24055409f872e0a6c3518625067e177c0cc81a50df20ecc15a879f0fd6077c4da8c9b013e10a42c787c300e218f43208c530599027e8b68467057a0e1c04f42b59fc61f0c13dc63d0c8201a20ccc5790aee1a2c7d8846b07660bcc386819900d1069614d833f0bbe0e5c35188010fee0bc43cf83b30e1a1f3c13d81998f8619020aec0490ea6057424182b507661ab414d844307160f142c8838300961c347cd82bd0c06010c0cc83e507ea163c16680710ab60de44588a010842069442541998b2206640258f9b0c060af414d83b307061c343568443071618941e2839700d218f4229845d1a760b3420580c1239240ec1108975188249aa22ec57f00861c341cf835d070e0b34060903b203a36c44ba897f05fe0bf462088b92456221c09781a11501114e2c8804b1f36180c15e838b078a07ec229845d06ba0e1c16680c1189240ea22ec57f08ba10a440e445d87660e0c0258f9b057a010c2c886030a6a11b40608379039236c2229c2f108ba114c65284792392102a15ac4430bf21d4c15a4483809205742c8815b0ea6120c2e7850917f610c40ea81130d2a330c6f88cf10af224e480445098b9e01243a98509085e114c8ad45098b9e01240ae87530a121fdc3fc857705e21174340cdd3002114263a980490b220574241853506160ecc356829b0b9e0f14a15850905e20b5c8b688bb01c20af4901858f01820de41c1838b05f60c743868071121a156c5008c5f035e4e82284c15d02b601243a980111b26005c28445cf890605741e2859102b6) (ReplayFast.packedGroup 6 0x12e41c1405f82021d4c024801700be07142f080b5872e0a6c35183991082208c2c786ad102e104c0dc829705c602d419f865f1096280c49d8097070502d640b839705361a8c42088230d5a06e414b82e30afe163c1e283991dee0af415c80b50d2a15e400582cd05f650a205ac68d23e60204a1580b485733bdc80f91f30d250a5e1cc88230b1e104c14d82970be60cf477b8f1b0c410a5e1c1833f0cbe212c501893b136e025414b84870df201ba0dcc3991046163c209881705361a8c32d884b1406280449d89b703720e0c19a833f052e025437c85dd0572121a19ac673069d06e640b88230b1e2104171800705f60b3400584010af20d241c186f9012e219419f8221238e37049418955037107163a9801700be04042fc833507e20b342bb86ad10820f141cb82250ec21d7c14d86a307320e7c41188170b1e104c17d81c510e615fc2c2865b05c60cfc2f9868e87e321041dcc00b03220d2219ac1010bf21d4c02f8841002e0cd42ff83b8879b518c19f43b9844a0a6c1cc83b303220d241f9800b0b1e3fe41664335809217e411281010536017c00b8753069e0cd437f8382869f21042f985af1a060cf689981950be6176427686831fc90cd62fc80170732208c2c784130ea6205c08086ad00be21041e2839705361a8c19f85850cbe07141c1934121860af2192c1bb02222072188c083022619d42ed87830d250bd6391826d01020bd43fc426d9ece459c008857726761fea09dcf671fd6538a080c13b020107363918ff511be3b1c153923700d21e8ca978ccb20da0bd40088f670aee1fea09dc04900be005c3a9884102b604ec1718823102e06c40e6826d00160ffc2bc82c11fea0a8c16983270b6a127c95982ef05aa0d22177c0111ece3d2216ac08123ae0bd43fe86eb03f23d2c48e42d3866206d434a916f0c110a8e1ff8325027e1dcc10d426d8ea604ec17188170092005c02f884102b6208c0d8833f0b0a0e642c78413078a071439183cd1ea5071616682fb072e0e7c11286470ebe1d840e241cd8ea604ec17188170092005c02f884102b6208c0d8833f0b0a0e642c78413072e0f141cf8de901b2035c56882cd08063d4c17d8281044a191c3af81c591f6103a0d8c5f30b5e407c0088f6700b608f47a4920d06be3f0c16a8de6827704ec0aec57f102d04ee02f87531082005c09d83f1054e0ffc2c78f53059a089432383b3028307341cc413b8b221d4c02f801710820e5c1e2813b0af20e0c1f9800b0b1e0b3417d83b30ae63ef411287231ea636b473d8e2282771d4c02f804902761ff44008f670dd6488434a81c5225d04ee3a9801700be21040ad804928820bd43f58081250608f409d8d69242a3d2209dc6950d1e47cc0a0813a82b702142bb87c1016b4b943fe405f802e01243a9862500be15dc080864d0c7e36dc328865305c60a042bf815b0f8202d43fe82250c8e17fc1c182a305420ecc0ae833f0cbe177c7e68d2712ea25047f386131046213a0aec2e30afe02148e38e19099a14349068a6f0bb60af487b834f27f20cd4166415b8092017c080829b072e1a8c31f8017073218946db864d05c61ab40ad865f067e208c2c783830cca15fc140882d0fa20e7c0ae83b314de1c3415e860306fe010c3ea88c10a3a14844bb84e682bb0e0c171853d073e125c37f8a6f0c0616747e689750612310436f86e1096a21ea0adc6a305020e7c15781198afe104c4258a011286043441940b5810a1f0439187fb190a0bd204bc65f26e1017e00b805f012d02ae39194171d8d025e04b867d0cf6196c3128017073201241cb839f0ea60b8c05a866d238e19d42bf9283020236dc328828105de1ff43cf8f6705a60b5c14d86a306b60d4c08580ab044a1d7c0d840ab82b60e8c055815c816b0e5c02480170732025c32d811905c60cfc2be8625073e18240ce81c5020236dc05a8281044a191c3af83111046163c20982fb06120c1c41982cd1306280426c884b0bce1ecc3d8804d1ed60e0a08cc63f023106c6411858f082620cc8b0409ba4aa299204bc09704da026c05a8100823321441c540b58d5e0b8c19f857d0c4a005c1cc87d100920e5c1cf882d0c7e36dc328865310460a042c7865f082602d416683c705f61cfc188810d0e7a265449783b4816b0b8c19f857d072e145410b85e7027a30cc35680b48137025c171826d067e15f4312801707320e5c1cf85f9044a191c31f875f0ec2197c18888230b1e104c41982fb06120c1c500884b0e721ecc3d88617132226544bc892f03620ee408c809a836315f41e583c90e061d0c3f888a30b4606c4062431191f62644309873722c6104c157c8230b1d09b604b80490ea609b42fc82af0d5a191c188901f28561a1c43543119dee0b8c31f857f0c4a004430183110bfe2202188c29b044a0e0c37f8db705de1b7c25885d50d0e064440042af85c618fc2bf8db7044a18941c185ff1dee0abc15e860300223d9c2ce82ef12f61ff43fc8a150ad61be476483b2855f044c1c182e30c4a3bdc2ed844f057a12c42ce897b142a0ecc14cc7191e9909b604b80490ea6040413682990e4636b46788cf2853300440898db70f9e0a643fe8687203d0a6615092010da109b60248017072e020402d829b0d5a1a8c040805b05360abc3288db70c7e189477b83991046163c209828105c615fc41686af0fa2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c39a83cb10461e1c40b858f2406510c4208579059a0f141d9870d06f22fe4478833f072202b434785f305c615fc26b43cb87960f340ae82e2879b0f2c1c182250dfe1eac39a80190d460e7c41188170b1e01245fc858d0b1616bc19f84891b8e29dc25884b9134e175464a8c410cb6219442583b3084211321e5c383044a1bfc3d5873500321a8ca059025067e122420285fe87470e0c35183cb18ce0ecc09382e303ba1eac38683cd10820e8c3c387f30aee089481e90b5114e0b321e6c12705c6077431f945b0afe0e341c9839119660b321d1c69507461a621e5c12705c607743c686511fde0deca218d050bba17ec32d82cd0706163c953833e86ff1cd400681f905c60a6c3518067071e077432883830e0a0dfc34a91d50747196c2fd92ab067d0dfe32883830e0a0b8c351856b0a6614dca2183e9059a163c17d83cd03ba0b8c39a80190d4617ec349865b0cda001c2bf89cf1402458c3f08ff1081a0b748b6839080d73a64744806b1ae107e632a81dd03f10d463cc8998869f00641cb8383044a0b8c2ff916905c100562c7839700321d241318747073e0474278801507963dec026433d904e21941cb42c987c60f0c40c8814832f01a48f0832f0632065a15ac63d04f6477c179877f0d6611ba13ec54904c619aa11bd5111c0907e630092290b5d07a62fd81c5a38e542a0afc64d0c0216bc252920282a318a4231411781f203dc02640d387ca0f9c69540c58bf61e6a02fc853166500663a9805f0eaa1d5c1c5801905c619341c780c50c9a1804069885711b60e62069c64d074503162d784a524060d3a04ec07b221a3f1c1358d2a809317742f9815e80330e5c02f838f0eb21d6c3aa8757071601241cf8753038a0cfc00c829b1046205c2c786570fba02741669443084e092a04ec65f0f421a8c2be82fb27b223ec8b184bf1322225c31581511fcd006602f87570716205c02f875707160314328806700ca01f40e2875300921d5400c83b3067e0e0c2ef857d072e0e3c02a80d30da2122404e40d38cae3ec4158804f1cf608648e7835306b61f341c68081022d031602f81c5067e1d4c02487550eae0e2c00c857d018a1b4432b8fb12406319c3128db7042e0a8410982b4818b017c03e81c5067e01243aa8757071600641c185df0afa0e3c1cb84892566483c1d986c7102e015404ec823013a163a02ac65f09e212dc2b690cd1276233a00dc86912dd00663a9804900be1d543ab8085071e0e2c0e28237067e16441cb807d0032031400d92730476208c06981f900aa084c6db40d381a609f4a4986d080ab07e4363865700aa480a062c823010a15f41c787590eb60e7c3a9858f018a1b4451188170cbe07a41668c0505f6195c9018c670c4a0ad4206884b0e1e280a15ac2cd0766164449c916d08ce072415e835d056907a610b833c818b163c1d983830a7a0e3c24486c7013b177c2be87590eb60e7c40b865f059212cc0b38703112e228c425835114060b344bc88e71276092c2d09069073202cc04e8333018a21a41e2889503d20c1c43941678c5605440b3859c86a30bec308916312ea048c2d0401987060e3c042823707661c7c2c887d90d9a1b2c88281fb14460884411858f06fe0b3410c82fb0cae019c0318ce1094e0af400c916d03ba0e341a894ba86ff4ee419ecdb707e10b261cf88230b1e197c7098849127618ac5018d7a846f0cfc1c185df072e0a6c89a89bb11fe025440b41c587660e5c024805f0eaa1d5c1c581c5046e19cc2c8838f0eb21d4c1c182c9067a12240ae83f1059a0fcc072810b057a010c1bf80c10c06419a1f9c6730bb50fc6a21865686ff0dfc1bc839928860b3219ec383076616441c787530da207ec2ed80e502160af40218603067a0b341d1d443069f215c1cc433d86f2030479182e985f60aba164c383076619cc2c88db705921b440fd8217059a13b441185db057a180c2c780e500860de406082fb1e450b2631f857f0ca236dc312838f07061c7c339853d0b7216441cf848925be129c23884ed1046175415e860321f2163c343859d0ad225ec4bf87c9142a245c36a8f4d098a25244d282cd042e4742158c01b2886243c90142598c4a426431f42378b2212c4266838f07060a6c382888713760ec43a983b3056229bc15e860323da3d320e2c39700be0e3c3ac875b0eaa1d5c1c580490ea6096411b82c905621be425886af071e132c37683b306b60d4c92585d30ba2038c40b857f067a0e641d182e9298212240e2433d857a0d742c883870a620b340e4845f01822104312822c85930e0c258859118021b3436583b303f6122438f924b057a180c40b8f4d0afe0a5c4ac8abf10fe030444a82cd070e0e6214bd30f0d0108de12c805f00921d5c1c587550ea6195c02583b30706164440b8f9b104615fc15e86030b1e010c11b829701ca044c008823d261e11e41ae82cd01820bec8338f23091207ec36842978bb60d6c11e91c6846f0ecc1c18043102e15fc1c7871f05621b3436581fb046e1cbc1ad82cd04420bec6704237891203940898011046e0d741c3906701820b3211bc23706a633d416484a118ce119a12cc05f00923ec432b41c586ba0ecc1c183990b220e7c15e86030746010c7a6830b12b222e443f8f0b2242096438181e3231106e677b85f3209e407c78d85d5232213442bb86908203) (ReplayFast.packedGroup 6 0x15fc34e94d113c601445b341358cae08cc40b8823001e21545188b6916e62dbc5a88b6b0e4a2c242bf869d0e2e0c9c206836706ba033c09a82431962056c1d5934286cf108420f857f1b1238ac4f28307138221141d7432796de08cc58487170cbe1a740078b690afe2d445188337064e0d741c28367129a260c50085c320d2212c25880e50f3e1ec43d986f717e20d544f8843b08962d9c059819d0756168469c8a69078a25e43b0875f0612103a1b3c49716cd0c9e38b865f0d3a15fc6c48e2b13ca27ac1848d151af22d9c24b818f187e059c0164233903e08cc1c885f5001e0b8c1cc8657072e0fa441183670b1e0eb440b857f064e0a6c44d83b2864f003c1718787002a205c2bf8841078a208c2c78399073e3d4c09e81fb059a32f44868c5f12824e6c1938df3076a1aac354815504c21d1450f866313f90fa6119800f10460eb440b8647072e0b8c2bf88f9134e089400c83e880a317ac028440b8bba180c28581c50dba3302202cde71a350ffe313876a84672154119435f8cc6151c30943358cda175218ac69f0ed50ae668a8c9b128a0c5461f41cd8ed618dc77e41bd8ce200420dcc57f09323e1a0d8c0a5034e1d2a0c7c48b09e612cc462400f903e195c24d864d031e1e1ca2a800f072e06f41c881cd0169003e32686570f0e205ca2a8823001e21545918e3d16e62d4411982fb039a2dc438486a30aea2dac19a81b8831f208c24d800f06be35740c78399059a089400c83ff0b1d063e1af8d5d001e195c411864d093646dc42a8b231c7a2d4417d818f28aa205c119857516d617cc19a82b8831f21541af800f1646195c4118b5105f638f424d91b71aba19346588817046615d45b591330be606c40c785af15da1a64244856b03ca2c221afc00f1046126c1af8399059a089400c858f0c8e0ffe25683b286bf003c32b88230c9a126c42a8e3d16462dbc5b98b510e2a1a7417d8817046615d45b585f3203e06c433c85af06be1204177439d85fa1212198c39f00320e5c3d0811c864f054c20842d596c2532c5e442d382fe0c6a010c81f004106c62f9864d0b5e44cc4118be114de035c24084d1196206c4a2a42c196622c945948b2f0b0a197c88d42a3961e52a42ba4129964a17c4573408d8d8604a2024c0f7143d008621c8020801f0e74202800f103e195c24d88170662002c160808d072e0894151829b0dfe0122151c39d001e195c198800b08161014160857910760ffc22288171046193440f815b05a60c9c2da93e3093e4acc16a82ee811b195c1ce8331001615e42888445080a121c41d881710461f4424d800f0c9a207c046885514622dbc5768b5116d62dcc38a865f0f861a744088b710aea27a44f182a302b60c241838a1511c20b4c7b5832710d216d4584896f091243aa1cec6571bfa208c40b84450466121c42a844c801f19341ce800e889b0e4415e858f0b920cfa222cdfd0be61a0c6a743af86120ebc61184f309e22f92213c4b70cba384220bcbbb16c22f2457e8b4b174a0c0434e920887df28dc3f7439d80160fbc3c884a517fa16d2198d455001e1e3c0daccb10f1a036c1ce8add066503661308a56811b0d7420b800b07fe195406c8331011a16d4252821a81b3195c20b832b01b2002c32a882106ce0d740da441786ba0cbc06d8416836b15e43c682c1036a17cc2d5869505a6157c29d44178c9a210465886568817193404684450be60a8c202c64d1b663204300808d088a002a200c4fd00f50d9e1b38bdb07310fce3568d5705350fc60ee860101150cee11d877283f319344168019149a1d4c411920310822d7c28883c503f22e1457d833b07e234444f28731162d0fc665e8d4b0d610cee429801880572bec20a837d00550a861cf87ef009a113462b8f750dce1c3426042138e6a00641cf874706761d220a4c2e30afe1cd400c839f11a623ec8b189c5132210843a4811d0c56105a08cc39110da163a055c2e30afe02aa085c41310960464500826113821552055c3b30bfe0e0c17187350c8e089400c82e1009602aa00ac7350032189431f864d05c615fc411858f0426005411286470766012c1c185ff069e0b8419f80ab935e32ac2d1859d016617743018f9b02160e640a484ad07120b3200ac2131046163c00a829b0c7e1934171857f1b6e1e3c312839f1ea61c8c6d681fb042e0a8415380ab07661b74166809f0cfa1a1c2ea82fb073215cc19f8413078e197c18d89111115084e00a829b1b6e1e3c32683f11ea61c8c6d6821301561b7470743f190460eb431f864d05c615fc39a8019044a191c47c89a707d30ecc1e6c2e107050e8e37c8d430765005636a819907321eac351863f0c9a0b8c2bf8db70502189439a8019073e0e8c47d892913861d1c2aa84f31046163c209811904ca199400a43cb8dfe38da1d1cdb70f1e208c1c187ab0d4618fc32682e30afe36dc14086250e6a00641cf858f075a046417d865b0cbe0b3419f83ff1dee180c68e822505d3085c0d2c6d121f20cca0ccc29b0f561cd400c86a3073e0e8c15e838305d2189431f864d0ca236dc22182e30c060bcc2bf8d1d044a208c2c783b3034a1c341ec8bdf13860cfc47d83ad05f60662174d39307960f34658878d07fa076c17482cd10460eb44308057070e0bc49d78ddd238e065a1e6d4431a0a0b3417d858e87970e0c1d182bd0f56)) (q (ReplayFast.packedGroup 6 0x4e42046c02100de30dc40b881f1046214c046423380860f0409781cf01d60faa046c71b17922d845d28b3315fa2e1c58c865f0b0a3db417d85750e621aa435589e3192a238483490cd0ece1ecc20f884a80430084005864d011a44cc0f581f5042717cc2d7816f237a1a3c34c867303ba340c49a41f58be644cc326800b2886092c06d80412a1107ae00586791f6217cc80f8011047a486423c913302de3f941ad408d90a6023440b8ba5166616144118b6105f6207c5e48bbb0d3a23e44f18c6d030b3db4408408d8042205c005881f0c9a510c12582a903b202344298bc9174a2e1c3e18bc2811b002c1c3824b03ea149c10d40218c9a002c04685f30b5e0084252816f028323d49014021811a0504429802082eb1d4c9d540218c9a17cc2d7800b004207743e94021966619344118dd1031617cc2d79133016631b40108811108227941e28c0a8283193404685f30b5e1224005881f0bee510c3a98aa310a605020afc5f30c9a002ca2180410b5e12a42658f4e828331b45dd8bc916321a7435c8c1d1b11023640b8823011a057c40b881f104606146ae81410316374440889e5128a1614843415f902e208c0ba808d986e062c6e8806f10a62d2c5b08ba515fa1074628406f8016057c300808d00dd07465438d6482eb205c411881f0282214c6e8818b17762f245a58b61174a2ccc34e841d0cbe1614a6b939b21ce458c25889e304421e7ca7788108283205c005881f10460fe49278aa310a62d2c5b0841d082d04f678a8748827715fc64d859f0b3a3c5c4a1813b091e1f6a09dc57f1936250c78b859f10d2149445f908e8217369435d40f38c321d141de40ab8d3a27944f18c9b128625144709257037216742cf86150c260c247088833092e05d40a984c30ec207ac3d789f6808f1eec8c740278442463a012c69d0ec2081435d4023804e008c0128cdb1449003e07987e28017207c007804705c60e64119800b02160a6c35688171046163c055865b0cbe0cfc77b86028217002c0238657072e003c1718233102e15fc411858f016a180c16382cd0766050411287870e4636b4507840a816b0b8c1a5833e8017011c1cb8657002a006400782e3073e08cc411858f00160a6c35688170706042c11287870169042e2bf86a30dfe0f2c24b8d1d0d720c243158361134d02ae2bf83970d46104c00c839f0216458c425862b060e0c2450089c10425002e02388230b1e195c1cb8015001e0b8c11988170afe002c1858405027a02ac11287871ea636b409d8841054e0c440e88402827b011c1cc83c705f6003c171857f0826195c00a8233067e197c05582250f0e3d4c6d68841054e122417a879f0292212c35586a9140628044bc8927128616841da810d04c21daa055c1410765002e4118817008e163c1cb8019001e0b8c1cc839f0466195c3e882cd027a08941d9800b093a02ac1c185fd057a18ac313871905c226bc4d883b121d625b42ae83c904c2081417282948017011c32b8233059a0ecc09e82250c8e003c1718823102e15fc2c78397002a00641cf833f0cbe1044420800b06921be41c185fd1c6e0b8483f8167060e0c244d389af06c223840c787b10f6641a404d87672791104632f83b3027a089400782e30afe0e64209839700321f44658883b279e0af42088951130628047098ac7109612c451d879f12d61bbc1c185fd069e1be431390ea88230ecc1dccd150799050634e8140808f207c023426d9af21f2c76b89c7095504d63a98cb10d7205c43a140cf840e15fc34e88111c56279417e82ff1a2a326c3e586bd07d21d0a023c00f10aa2da402385eb16cd011e42a8657008e208c40b800f16d215fc119813516e22dcc35180cf29a2278c71e88110e122d9a067c817001e2da42bf882316a228c41368b090df22d9c2f587c316d60ebc40880cf058f17ec16343af8f5627944f489e313ae26e464a8307061248ac4438a81084237b2136c787285d04d64118787001e3d4c3918dad027a07ec1368489102e38f409a885516d22dcc5a88b230afe0bec1d78b6b0e522bb49ea80c11f690ebe5918dad091207ec32f83af13ca2c246b58b66875f15fc64d8d111286392c2d08cbd021a0f3c09142d190224b644f286251a223efc42041358bba407c38340478466195c3e8800f026a357440b882310aa28c45b48b7316de2dc45a8857f0dfa0b445918e3d29a20bec4d388e3121a278c8508d790f963b5c408855d0bde221448280471612081c7c942d1801e2da416885dd0e4a17bc1638aec85a30c2c5b88b73001e2da42bf8b6f1462357411a8b6b05a22dc45b7943306ba1bf40078b691aba2d9c1d5883b07710b4637e87ab0afe28c44f289e913c60e2468a8c9b138225144dc8c9524ae196c6bc8309110e3bdc57683d90ec22d9c00e8c3f096a18ac0168732846b1bf43d5865f205212fc25e838928660d7416880e520d2171449d83070612280c11a438993ca278c4e08945192a495c425841f08420eba163c8dd07120b1a1f4c57f0c5646aa1b3c75319621aec35c81711425056e33787ce826b003c411881702b608cc32b8135102e208c3e8800f03b212740678603102227944f489eb1a2a326c50a8d011e5621545b48b7316de2d9c5848aed0afe06e424b82e10b4243ac3b08327817e111a09ac8171046003c09a815b90aa2da45b98b6f1c7a) (ReplayFast.packedGroup 6 0xbec5a942eb964e0b962f58b24819f1a7438b800b03ba36244f28d151a220bac10380cf0d7a1aec59f8b55071a0beca2d82e485d736244f28c9b1a2a27ac34e871700162c7c5938b210afe35e4715830900962c947cd84971d5a2ca42ce818f0c5600b2073c40301ce2c4c58b8b03161a2b9434e857f0bde030449986b481cf100c41180e717722e545988b5f15f61c5c2f7820705f6204460d883e81cf208c20180e715e22b9c57b8aeb05f61152073c8230806002c21f82eb148a2cb45c88b5b03b2000617d80c10bde15fc69888110c56189c4f289eb1936344474a8d010b423af418f89a50e9a23247cc800101ce073c2d442eb8fa2008e38b84030c0636244f289e91a2a326c6888a15004a008c1758b27164a15fc6bc84970086289c19385a085d71c5c6c489e51a2a00944f48cdf1a221a74005843f040e033c17586bd16f6352c24a844485d71c5c6c489e51a2a00944f48cdf1a221a74005843f105a033c10386bd16f61aec3ae8a9b092a123415982eb126e0e744834345883a27944f489e31a2a337c64a8bed004a0ce42c5858d060210641a18345044e088c07683ee8833106c20c8a5d12064bc444744838b0e2c52240c43719e636b2226c44d072d11fe5988b1f16062c840b28b2e88bb2d7c58389ad16b90ffe2bf8c9b1a22093c74a85a10b3a3af41ff445ba37635745f144558afe081c38b869d0b36033a229c00b070e092c1fc847908ce0bcc09f444f8e1a1f0a226c29b0d5a1a8c0a4444b8d461c2c4d688110b1a162c4f489e3137232547ba86df24561eb44478a81115637b2222c7950086242c7c9443b8e320e0a21cc15502a6013220bcb49082e2bea1d5c00b07f20eaa20bc41d03a1104e11282e30bfe4c82208c65f0b89102e00583c518ce0c6c288820110cd06660058199072d10160ea843108d90fae215846a879717cc0a04365967e007457442a5960a2d244d68b4683af0e4c0eb80d50299090e87b8cf48427128c0b141eb8d561e72092c37d024905d67d88296811b3ec4121406b91d61ae2010c0210bba01ac0468141801619342d78785094a0502035c175001601ac15282bb00420d94035c17500421774005864d102e07ac0ee838d00d63f2c34c85591f621824040813683d70f2c005864d07d644cc0f5821288074bdc1fd43eb90a61f1a1e5c00b07f207d4640848682eb207c0ba436590a61c9a0bac365103e05d2152c2a5004105d60108175011b214c04643c98016180c1dec39303ba3f120bac1750042177432691330b5e02cc24483bd10a6062c6368bbb16962f2458c8b330d3a081c35e8c9711790ef632685f702bd0a9642982a482eb214c0108ba50bca2e1a046cb970bd62e1a02fc69d104a05d48124021811a207c02f8817104600841de804f10a62e5c5e48bc316c22ccc58c857f05f63db44d643c78cbe41a46df884a877b207c02f836590464b0c4298b4b17922f0c0b28b1886c306844d28fb28363002ca21804f07f242a455b86c51c1e13342e691fb0d2902a6180857f02aa03a405b80a881eb19840868e3f024603d43d2416f90361494463874a825b206c463888f10d20c0450f87ef14ba0f3c0968263077a14940d840df81ee3e6202fc00b011a205c411802100be037c027885300963e6c38d843f14a22e5c5b08b33170e3db458c8afd0afe20440608d31008627944f586270c56344468089a51f4a16a206fc05f0042214c40b8823103e2e5c5a58bc916c22e1c2bf830116320dbc6b589e513d2278c4a18945142a32545f6871b083a0ce473380e5224e089c11083010b72037c425879f0e821bdc30d84b102a605544ec889281bf196c33285db0bae12c42fd89d915f9017e04688171046207c01082c701be05bc027805f10a63db45288ba517922d8458c834913ca1c6c408434985f6197c64d8d11124e250c725910f07d23af408686ab13fa157452b84f10e8a22ac1de404f80160fe41258387042e2a2c0ed804e82df0084046881f102e037c163882310a629445a58ba517922d840b7841d0cbe0d9416a88110df20d24501884b0f3e1bbc37884b10442384c6bb948c8693152c49d912718de384a16ac3650cbe107417c89e513c6326c4938943049e443c64a8bed11c20fa4086884b10260a9c53887b1079e287a0b7c00b102e208c5d28b3316c2197c1fc816f288636dc8ec821725f505be00587930f2247848ec408d903e023206fc853172d023687a8853011a05bc0108bc90d3a2e5c528882d01be2ccc7b682d50afe19b477b8afd18da2e1c060881113ca345464d8d111af21f2c6de83171aa1037e00588172626092c1c3857f016607ec06f88f918da269c4ba86bb04b21d4ca214317830618da046c85301190c4664d8d1500160fe44a28c15065a18940fd8f8b288502365dd8b4b179200845cb88170afe208c0468b6085eb0b9435d42d5972e2ccc17a8bc882df207c87a831102de00844298823172e49a45998bc905aa1a744d3897518da2e1c24b8316862343d40b7802110a62e5c9348b331ce60bd634e8c6d170e204424b82b913c90b963a986b71a922102163c57f1c3d0a9e07b9068852b108c161884a82df002c40f83f9004205bc1c3885318da2e5c5dd8bc924d246c45c3416f903e0084411885317762f245a58b6124d202364c78b188043002c3268021011a17cc0b78d2b11ea))) (q (q (ReplayFast.packedGroup 6 0x345464d9257004638ac4a28b9515f62d2434f8b85037202a40168eea8157002c1fc845300ae10bc8e384de80bf003c010800b207a208c40b881f07f2179c16380ab00be0d745518385065a049c57d8aeb143a2bcca21869d046a46a49d8852715f102ae0078817058e002c010903d0bce207c4118b17161a2c1c5728b0f0d3a197c6ad8b05070e07641d58b0a80bf003c0058021207a179c4118817103e36244f188e100be189409380ab16722bac5ab80f120d102ae2f38d8913d6340479582c7015638ac5d1865f082d02ae163830113262cfc5a4865f0155049e329800b207a114c989838700ae3ec49c690f7280204ac3e090fa80bf003c0058021207a179c6c489e311c2279438b8817058e207c41194431962076c302865b00be2d7c5aa90d10d3a0e1c188405f8042003c005903d288632c40ed86050cb605c43a985e71b12279468a89e30e2e205c163881f24ae008c22d8e2b1746105c229838727621662011c00b100a0c0418486bb0d7207ec102874304962cfa007c00f0c9a207c411802307660b3411285390c8e163c10382fb00be0e3c40b88751b72269c4d88585192a309c48b833f209e01f481680b3185e183c19083a71095017e005864d1046163c17d83b3040e207c00c8127102e0af41bc805f0b0a0cfc827843b016642ea02fc2fb10124e6c48b89a7063e3da435f40238016003c3268021024e008c5898af703b2017c2f982710b5e12245c08f4f0be21cc425886d880bf003c01081d90046002c093840307422044007800b0042049c2018023165a208c5ad82fb103e205c5cf85850742197c57b8bb9162629144f289e31a22250c74a8e4b11c23af46a586ab1c7e03ac29288690c261c0c28d851f03ca2e02011c00f001600840938403102e207c32688230252008c82785f304e202cc2d78dd1091207e458b8a21160e2b940ec805f04da279440885f1161509b634e8d151a221ae43e58d4b0ea6102c42041f98016207c38b8207063e244c6098ec50d7a1a740fc40238252003c0058021024e100c40b881f1046008c5878b1729522b942c2869d128a17a44f281d91021008e0058021024e100c3268717040e09b44018807004627942438d8884db002c0108127080609b2138c00b0c9a17cc1388cb11076076c67b8699238e1fcc189426d840e1c5c00581270c9a208c40f826d16be2bac5ab869d0bd236244f28d151a221af435d84890ea616d442080b3078a35fa136c207102e002c09387d1103e10fc17d84871b1238ac4f289e913c62bec5c28d1119be238454d875d1d7a0acc5d1904b219a240a094c00f001600840938403102e1f4440f8823087e28945818f0f16622c84573871704da2c7c6e88b250252010c39883451c5509b60058021024e2b9c4118b21103e2cc45818403102e09cc594858504d909ce5818717001600840938ae70c9a17cc2d7848904e21d4c65886b903b626bc34c83b1164a04a442e42718c9a002c2f985af209e4e4c093884124060ff40459213126a117c0db86731496340a136ca250bd2197c6c48e2b13c60e2418388e10f661ec47088e3f0ece12cc592400f903e003a0f7c0c1107e328412c400f801e008411282e3059a191c010838f072e05741d98875134e4e6c157400f903e003a050c2fb13ca278c6888bed197a0c7c1e880a1018e22845298e4a82cf15dc7d840cf8d6611aa007c00f044a191c40b82e3059a0e5c2bf83b3114a0aba007c00f102d026e34e881113ca3454688918504da392a011cd151a220bd435e400f8136003c5898b1716062c3434e95271615003e04d83370316008c5968bb928da2e4400780ce81cf10ac00881d508d1003e52281d9170217ac85086ab0d52107440889e513c6326c68883ff192a2fb41f48ebd09260ce48938e670e0612ac113800f10d1008e411809b066e062c6e88023172a2cc45af8711040e15fc38b8d8913ca326c68891851c9606e475e8315063d008e19b8dd10016008c0ee811f0e2e062c3e8843f0d3a039c103845514722d540b385dd00962dec03b818f11ca246c8938e67044603941398145120e02cc45e89131826009435e84db1f25063e103869d1a2a344401286bd197a0c7c24a83d118ca4e8a03bc94511f2246c4868e6700ee0c7a0b3c2071b1238ac4f289e3058e34445f685fb063e399c025807681cf2c9c590857f05ca263a011c0e71046008a073c33703162e545988afb03de17bc68889e51b11008e19b8dd103161f44073845500462bc2073cb2715ce2c842bf85ef131d026e00580e703ba026c5898b17160a0fec5818b0d0d3a0e34a2d804b03b22c2c7cd805121420a8c4f282ff1a0a34541b3409b8016039c04d8a45165a2ee45a28b911eda15fc0258b811f3617ac6b58b9f13ca0d24067c82316b5026e41187170016039c04d8b9516622d245af8f6d040e0bec0258b850e223e6c24b8051214221dc16889e50ea6345486d409b8e2e002c07381dd0d3a033c1ae818b1eda203ca2d8a25164e2c84175857f00962c947cd84971652197c0b3809b1c6e10443a980e506f609c41aa409b892e15fc005869d03ba047c18383091c6a00442bb86950abe0c9c4d389af1956063c2d0809b27910c9e34e800b004a35e435e8135005a480c238913e819f002c0ee80cf0bba0bac1938b3f071a203ca2d8693238e1c1a193c4550bd6) (ReplayFast.packedGroup 6 0xe3c411858f05f6205c171857f00460e447c6829b083a01f44209203078a00ac2fd861f2452196c368884b03f6267a015c511083a0bec171833f016a197c0b5814910961aa4501811b122216fa00ac00d00420b34011838f001e002c1ca801511ea076c01a40238016208c010858f05f6207c03e8397004607741c6803524060dfc015840d005d00d6005883b006d00be00588230b1e207c1cb839f102e210490183c50a22012c7cd833f0cbe052435486ab1096280449383b501b20eda015c00b261e04da011c00f102e0084171857f1046163c17d881f072e0e3c00a88f502e2008c14d844d0d46199447d89c30661008e005800f00420e3c00a88f503b61e4c41d92a30f0a0c64011846b218242741ad85d10ded008e217834d23fa471c2ed401585c60af406083b306f2002c00788170afe208c2c782fb103e0e5c00c839f087e210490183c50a223d8448a8911195634041c186030086320c81983e9025e06840e7848911921b442ae81fb05ce098444e400d8016003c40f800d072e066400a8f530e464e4c01a952f043100360078787102e208c40f802b031637440068b550e2615fc22e8437005e120401a400d8046003c411802b1ba2062c3c38817103e017c240847f001a2c5c5868b0b162a1c2435190a0801b003c3c38481103e0034388812b0bd62cf40b28b82801b003c00587870902208c0ee84431b6e0bcc2359291081a205c40f800d0bf607a494182d90cfa45f42eb86f901ca20444f18bed27522cfc2bf82a480bf002c01181dd001e208c0158dd103161e1c40b881f0562480c1bd8fef0cb617742fd82c7005e11fc152800d162e2c2c587836b162900360058817058e207c152805f149a2e8c5e0800d0111017e16389ad02562e845248b8305aa35aa017c723047d008e005800f104600ac6e8818b0f0e205c40f8603072a027c4209203004600d40178b550afe1172017c00f0f0e00ac1ca809f10820f1430188231ba2062c40b881f00be2c5c5818b0d15ca15fc060802e813f003c3c3800b1046110c6db945b05e607543458467250610f202fc00b001e208c0158dd103161e1c40b881f0d5e10fc4209203078a008c01a847f00be2e5420a8b4917820c74663898c80bf180c095857f135a2be45248b8300031c8400040358016003c3c392030af2210439193111002471c230837a8057003c00587870096205c411881f005607741c68f9b1c6a203ca2d82c70e0e00441bd922702da196c1aa86f90e46039401a8f6d1022278c470876d0ef6377c71f82fb135a2e82015c00f0f0e205c41184030c0600ac5908b55160e2bac5a9857f01821c846b58d3113ca189431586271936344442085a1078a122c19190150e9900ae007800b0f0e180c20188171046207c0158b1716062c34a548ae50afe030401783c5108218946db8d3105e61be404f402f904a40cc35184828057003c00587870c06100c40f802b0c4a110c6db828105e6027c37c87231022279464d802f172a105412c402f8c06100c40889eb1a023cac40b881f005e201c2bf8b7b1726514c225402f8c06100c40889eb1a023cac4f189e5102e207c0178b25075e2cba017c2fb273626b40178b82806b205c40f82c08057003c00587870c06100c40b881f1082480c1e28579004602b41bd845f03aa06dc230805b06a6154c400822105ae32943cf86f90da2204424489e513d234444dc80350dc249ac9338b3102ba00aa01acb2f17262be417d8f60804715e418c85ed1fde075423093670c11003e005800f07f2207c40b802307660e5c3238035071e02a49278823057a163c02f8391075a10741b6854f0536057c904833e80bf002c1fc864d2886493c0fa824b070e0aa402f40a9804600d4007881f00fa31b440b83970c8e0064112839f10460b8c2c7857f01520eb408c88f911f6409409e86650cc625d44e1849104ca098c08e83c9009a18ac05c859e8153003c40b802305c615fc01a88230b1e002c40f807d18da191c1cb8019044a0e7c125838703f63f1435d88e903ba269c15e8c270c060f6201ac00f102e207c01183970c8e006411283b3104600d405582e3075a15fc47c89a70799008e00788170016207c0108823207a00d40118bb917222d6c57b80a9168a02ae09380aa815317bc58983850afe2914180841d03b220444f289e3049e02a474a8c9517da21a419c912720b2089c3f740ab8016510c1659393207a092c1c380ab00bf46a409f8772806b002c1fc864d28aa4e4c0da40238016003c40f8021104640f440b805f03b200d45518023162e2c345838ae5160a1a742bf85ef230100d6005812701560b2ca214023801e00840ec800b103e208c81e881700462d7c5aa8a2d15d61a742bf85ef1b12279468a8c9b062200941c38b39049e28ac00e81350069008e007802103b2002c40f903d0fa2205c21f80230c4a36dc09382810c063624094857f14722e545788b3f1e6a0d12095cb3f02ca2e4a094cd8913ca278c4f58c9b24ae34047958129172a2bec5a480a9003904a66c489eb1a023cac4f28c9b1c56263c18483648047003c010805f03b2002c81e87d1102e207c21f94430ea60b2c05586031b12008c4f289e3100615fc68a8bed0d7628e45ca8af1167e0d1412491268047003c010805f00160b2c0558cb102e21d4c0ec881f207a205c6c489e513c6)) (q (ReplayFast.packedGroup 6 0x1fe17d82f90b1e014c1c8407d8d36081c79d907b134e165447c400580720894010829b0d360b8c16683830bfe1bfc002807d0316517c2be857f067e19b477b802b80560af203ec00305361bfc34d838b073e1f4403f85830b020224047820110d2026c104807d0c621c0a04dc3dd0c6641d2047ceb3187d022600187d1073e0e2c03f857f0afa0cfc33685810b061bfc34d80c10b2e0af40ac8e970722022435c85e11826490c0ee89fb0aee1a4c41b827b078a0f4c17983eb0b1d022606080c30ee21dbc2ae876b11524614117891b159e0d0c0d580fc80ff1bfc34d82b9281e016447c90251f9e25444da8631134e1dc405d8121187e080402240058dfe1a6c1718005100e0c341878ca6800b0b8c403800521ca0eca002c00305f20e44171838b0166030415e800522aa051c19f407d8b06271c3a184ab0b4a328c6d5405987ba18cc061901c808b01642558971103615c424684b509b900e602280030071011600180450019013e1e280e6808b002c010804f109a000c8dd8b8b2aa617ac2f0818500062f1c34d85eb14b227944f48d151a220ae450a93e51a7a15fc2c18581040e0804104866d1036220c03e8b01008a490c2b584e680fb000c2bf8a59018226146a88523062d013e8dd8707109a000c9588b8b2aa62f1c5d4869b0572260c4da8d371086355a017c4050f7d008601782e3059a008402785ff0112062c1c882f900fe0894044839105f20e0c1d98207011e01f440185951d663ab203ec2250766081c17c8383013601f4323408f8006181a03ec00307060be41d9820701361c6402585fb0716077403e86250c5206a203ec0030d3e1a841c582f900fa081c0478ec5134e26bc4d88bed1956245c2d1902713fe02cc1e2858f028a32e40728109159e004411087c4811f1dbc3b5816880ff0ecc0018383059a08941c5808f00fe15fc406407f8e3201f410390e501361a8434f807e81373eb4756408f8006089438c82cd040e17ec1c58019072e191c71b8fbd1d7619b419a827f12a2490c2588e788113000c037c04b1f361782027c02f05c60cfc1a5804e80bf0f4c4ff841d122211f2027c02f05c60cfc16682250042013c2ff805f03160e4417c83b3000617fc1c182e30afa08941c5871921ca01bc350869f00fa01fe3b5876f1b16023a03ec2070ee20f6c6e5406f80060e0c112871905c615f41c587d71a8e20d4209405f80060e0c39a833f0afa0e2c1cf83b3040e1c64007805f0166168456b897512f625fc3b8876f11c225046098917101a433461f90890c52197c40286a10c2a184c1908f1d10b1017e025857d03ba0e34407814301ca041c00880550b3a25d44709069101901563128150809f00bc19f82cd00420ecc00183830c8e0064171857d044a0e2c1a787190c4a18a46a18391000a00de0ee8463046100d69cd890d13fd00be0018039000600bc0058f6d03b220444f2884d0006344464d8d15177e2e2caa9918500062c7498290771d8a30fc7799089204e148c149876a805f17ac4268b8a804719b42eb402180420af417182cd004600ae1bc83b280470e0c16682250766081c9fc885b100e4cb2010c0030c06002c01c80210806076440889e5104e000c0118b5b00e22efa011cd15004601c48a38b0715d62d4c88c93f88047000c5808b8b10b62c72010c003001a21340018a59179a2c045c5837d01821c54028809b13ca2d9464d81cb102900561f383ea801f000c2f0400d909a2efa005c61d0007002c001800d077a003c0058003001a00841fc82bd002a36dc41c82e8802b003401083b30016003c40f839700060e3c411804f075a205c61b82e30afe0e447c6829b0b1e0f24270833f0706010c1b6841d00fa10fca21879111ea05c40ed8785036202cc1b480e501da03a400a865b0bb61a54266857a802b0e7c0a4884b0d521aac50188691166232c97e400d8016000c1fc800f0f0e510c6db82f3042e18d40d240038016003c40b8823103e10fc006864d00de00546ff920300420e3c0a083cb0ea623d41cf83b3059a0e5c2c78383057a177419f817100fa010c2c280550cbe0de417d80ef0d521aac011884b14062804488893b13823a1c834904b01d6000c0b740238842107c3b387e300fe2fa200ac00f001a01bc3268d6e801b002c40b8823103e0034010838f073e0ecc16683970b1e0b8c03e82fb0afe00543128db7050200ac0c583911f1a107414d802303ba00bc19f85fb0706187c32d814910961aa43558a01192a249c4a1837314ae03ca017c41d05c615fc17d839f0cbe052442586ab1406280450389111286037c76b811480470084011838e8057002c00788390886189440b802105c615fc40f807d071e008c0ee838d08d22a2c2068fb114de0cfc32f884b14020e0c2ef803a80470b8c15e80c107660de46db82810016003c41c8625102e15fc411858f05f60e7c21f83830c0608b438f804304b240740f7897b12fe0f440fd8a1511721b44097848903423b240e7856f08a10056005800f001a008416680230316005401588f5005e17ec3c2402f801e00ac47a817100160084411858f00460e4420e881705c615fc17d881f00fa0e5c1d9839f071e0cfc32f87850706052442585dd00aa1aa43558a031402281c4bc89110a9624ec49389431382037c74380f5025900ae00581dd0042003c40f83970766) (ReplayFast.packedGroup 6 0x259413a80e2814b001433c85f30b720034166822501b20e7c17d807107a6239448d83b3040e27fc1c18913121a304c62f911d21120e5c0708391083a399c8938df3076a0294111822702a6223c43888a911ee03f413480430506096a070d01f1f620bbc00884cb1bd60bc41ad823901c5033e0068031059a089406c80050536033c00c83970d5a0ecc1038bff134e26c46208c27122e21944438dc30aaa311c11084b1072209742c780e102be0cfa070c4290be613b42ea91c71f2203840b5409f853e0f94a7d867f013d05ae1e18f45209d033e006822505361a6c018816901b20b3400283b3019e0cfc2c28035104e163a067c5f302d6163c044819100ea075433a842d019e1a4a0b5c5f30766089414d869b01b20bec1e989a113b60e443a9901f00ed05a600682cd044a036440683970766081c5ff89b1122e311c40a858e82bf0fcc1c1415d87060cfc15e848700864334563825704b60dd4159804c819f469c17983e5019d000e001832482b3000c40e4151800619620a4c00306ed051e00186e8828b000c95a414180061ef204cc0030131040e0018102827f000c0e5413d8006554a09bc003256104d600194d2825b000ca5e412b80063492094c00327c9049e00185f88237000c38e411580064ab2018c003006103d6001914881e7000c97340ef80064c32076c00314b103ae0018bcc81bf000c5a740d980060e2a066c003166d031e0018b00817b000c5cd40b980062f1a05ac003171502ae0018ba88147000c5df40a180062c72030c00316c9003600180610019027e1e190190bad026e31d85f300fa19b4349868f1f96076c2bb8d0309a22a9c2db408f8bca0252044c5f31a16193c0ed83e701121a4a03ec5f3066901de0c880758f7e1fdc3fc857700710186426800300c22cdc5e393050bc2214c03a8077000601f203bc0030e6a2c7403b891b13ca2634a198b4f011e2ea4001804b17163e6c6908b00811f000c04f40778006296468a8d11127e3cec75e8cbd0a420f443ba40758006214c42a85e100624c140308bc7166e46ec00292ad00ea2d9403b85f3011e26d450087bd25ce22dc2588053044217548e38f9105e20384444821c811f000c03a807716ca2f3458e8bc714b246ec2c88d151a2224fc3af893705f22d3c0298b01011e27a404d408f80062f345e3893f0ebe3cec52c8cdf13721ef423980ab088101de0018bcd255a2c745e391bb1752023c0018a590b223454688893f0ebe24dc03b89b913d250cc04fc5e5171501de34d81df0682110203ac003179a2f1c58e8a59237605945a7807700ea26d44f287bd096235c4580809b8e622e2a03ac2fb0d3634546888e4b127e3cec4ee8cbd063e11dc3af83d1014601d203bc003179a2f1c52c8ba900ee023e4da83be80ef0bec34d8d151a22443c725893f13ba32f42c4875f07a201d638181f110d10186001800d109a000c03a8005166e4c1400186fb163a00c42f08b8b009601dc030807d904e2d92030c0030be619e43dd82fb00c217c458081dd07e2363c0f48b4f01020bc403e891b1a2232f418f83c5016611ac8da85b280fb19e40f480810be61eec8938e67044203949068023028a1cb428380cd1a1609dc3a8406180060e942f9843f0fa229642c88d8913ca27a468a8d1119be422475e807d10061a840308b0103ba363c5a7930d01410186021951300c23e4a03bc003171610fc39a8591175217946c489e513d2278c68a8d1119be23848448077011e2014813831f101a000c0bf85e5100643343508a590cbe41a47998a53114224c406383e115360b7c3b3408f8bca36244f188e113d2337c4f28d150b7a1af403e828d101a096c26a8e1280ef000c5c58ba90bca36244f188e113d2337c4f28d11087e1f4452c86d505f63af418f80b300ee18ec03e8803011e2c0430081dd07e23f2c7f685b7028a19c4a8a84a8811f1794866875d15362b1c159890280fb36244f28d150b7a1af4290807c80ef17946c489e311c232544f48cdf0cbe16142ba8f33219a23ac45589cb10963bc43dc4075909a000ca5e8bcd00062cdc2f08031000a2c7498286fb00ee1aec2de89a7136217745f689171716012c2f285f117522c0433c8f9b03ba0fc40e28b4f05e24e3c45e8b65016601d4733407780062c7452c85910ebe1d845c5804b00fa204439885dd0bca2c045d481dd07e219e47cd81c5169e0bc49c782f916ca4c3403b818f1236449c733822301ca008c0a28a3701661c0c18f83d11222103a03ec00314b210fc3e8859113ca27a44f189eb1a22337c680807d011e02d45a7809f0c76026c03785f1160102d617c82d3117902b632f8aba8157000c52c843f05f20e745a7890700a62c040218a9b051a3e4a04dc0030c7601bc04d8b011afe010c92440a983ba32e40f440898efa471a03ec00314b2022403e409f800627ac68089e51286344404d8323063e05dc0be88070c2a0f0432f8fe08137000c05980bd160218047f6408f8006344468a85910eea1e54381869d12163e4c5c5908900860e7449b818f11f102260c08183064501f61a88638802b076c00a406f871a0774300880f08c6074c008403985e20042010c1bb038d00160018031000600e417180050042062c1c186030bbe01bc19f40218006001401c8225004217fc2f082e30706177c19f829b0c060b3403f807d0765)))) (q (q (q (ReplayFast.packedGroup 6 0x21340304021902a02c416680d9001a01bc391858f05f60f4c013819d07060084312863b0c820b8c3cb8037067e177c77e857d0176030c00780d90b1e0f4c17d839f0266005c1cb883713f227cc4bc8edb11f6317c03c81ea806f09ec06c807112360344343885110020bcc1cc4021804e19c405880d900de00dc15e802101ba01bc05880d9059a163c038891b006e0af40138021067e4bcc1c8800d001e19c439181d508621bd4349823b1d1624e425185ab20da30ca010c67101b20b342c7807112360f4c17d800d0e4603442f982e30182214418e8399121a04cc01081d518be1a541c88df30af210740a782892a3a188a068d01f0046300c1c8403780de009c007800d0e46033c0688081006e39d206ec8510732075430240278162163c006806f0e46009c320879720c6003a013c06f1ece02c406c82cd00e2246c0068723020a0af4013839122ce004406c82cd00e2246c00687230aee283c337833f25e60e4437880dd0dde08ec31184c902c6321410c8c32820b02c40378f6701b20b34038891b001a1c8c06780d1020a00448b38391004f009c89341058aee19bc2f6800e8163205405840a78e463d9c05381db0209029e3918f67014e04163cb87f70ff215e452340a78c820f9c23180a68163002c03780b1001d03467fa863b0c02080c2d88ec7206e035c87040cf8bf60412058c00d087e04cc0a2884d01da02ac03080eb016202f409b811b016a033c06380a101820bec398872113ca278c4f58d311a22443c4708d011c2a3d045638232819f21340068145015604cc03080b1017a02d408d813705f603ac07680a11ad627944f18c9b1a22443c7258bed11c23b5c75e86ab219a033c3128637092600dc2d080df0176399c893888f01f2089c3f840cf9a66349c24981228163003405a815f018e02c439880a0816300340af80c7016a18ec055872313d2278c66f8bed25e6037c37a80a1044208ec3ae81b31d1607ec16e84a31866076c06881630162033a0afc63b0e4607747e582031eee40dc23186711d8e133c0f98ae2828b00344268061004203bc0a2415d93ca05a20a2c00d0042037c05a8723028a02f40ae815f02d335ac050415f816a19b43e889e913c6285464a8bed1cce449c07282210046176c8c785fb09621e7c7b380a1018e212c0ce87210086089c0d6854280431c8c507866d00b63ec433b81d5022637c4010415d8bba180c082c50b020a008a0a2c66d0c763f2c2f9904f0f36008c349932903b6357a099c7230a521de42a889631d8d042e21481dd071a485c407814308d209040ca8ada81c74ebc3cb406f902a01ba04cc7090bd62042037c06f0132163c007810b05c60cfc2be80d9059a01c44c183830bbe0a6c25d85c701ca4dc432d89b5123622c41e982fb108e210c07182bd063225f43128693039204ca071c2e30706038c0ee84bb0bbe03641c683b329761c3405986e51dfa088402a8fb106b1042e06c82cd0b1e01c4500891b07a60bec171829b0b7220341cb80170d5a1a8c0a2884b02160af4060831d122624344e28c5f0e921d1c0d7827c821719b408541458cda03641e982fb073e107c20e842107223bdc15e80c1063a2094489890d122216042c189c518be27e447e87490e8e20dc27582650c661e72085c5fb1d2e038e071839081fb0e4420e80e3981e0eca04cc06f01c61c1c42680ed019a02e405e80b5015604dc03081450e1220444f289e913c6326c68889271c9628544708fa11dae1a943539371108e03f41e786370ed6026207eced705f603b465e81cd050a0ed2071c00f001610fc336806f109a03b405c80bd016a018438485eb102227944f489e313d6344450a8bed1a023b5c02580a11d7a263406f8f9b018e16a4021812501ca06842ed81cf096223247a684930ab901be037800e813702e405a80ab022a0bb4075406f81362054037858f01b20b3414d8383067e01c425d89b507661c34443880d072d01be40a809b0c761f4442680ed019a02e405a80ab00c2051438485e5102227944f489e31a2228545f680a10096263475e80df00de031c0218a291a963d3427286670a32111c2b840cf88c63ec423640a98ef201d201ac52913be3b32006c035001a0894052c43b076500d6007800d059a0894002843f006205a406780a5067e161401a858f01520e441d9804b01c607741f880e1239a018c179872b08d641442158f670aee38143ff87531a16191c1d140e38706081c17c833f0b0a197c1cf82bd090e010c07881d106ea10445f48f23084a294c0bd40e1a34e07741f891cd00d21cb491d8bf4815300340188169019e00d42c780a5067e161432f82cd000a0ecc02f8827090e0e0c1128207067e036400c83970c8e2ffc77d89a713620bf4470887f1ed6057202fc42903ba0fc41c69196806b0034052833f0b0a197c166822501b20e7c0028071123602a41c892f31cce0af407280f707e20ecc01a804b00be294c396862d0c5e01a414084aa8153003406c82cd00e2260c4728225000a0ecc10380350096191c28086a10d3e057430081dd07e23fb41c680d703a6203c68580690b260042052c00d059a089406c80050be619e4052858f08560ecc103838301c20e4417c882700320e5c3238bff1362245c18d83c501520af41ca804308ce0b7408540e18856407c7b3801105e23d2411e82db0996) (ReplayFast.packedGroup 6 0x443f99487275d014e006800700421c8c0548158809f0ecc15e858f067e138c1c8403f9ba2121c014c84d01de213405580c718a2037a013cf670e461bbc01385630c11009e30081dd230e190c0138577068e4faa000c001001d009e39180d10d25000600680070e46283c0108027005202040ea8675007e000417182bd0c0603641668629214a03042c7903b085625e4678803513f2014c00c8395009e20da000c0210002001a01fc06f007d0006005800d005219d40ea8081004e1c8c5078001085603f467880350a1e014c1ca80e707ce47342bc8f7f00fe1e5c204407f909a02d405e80a1018e15fc3908d3080a7044c6f887a8800300340148027087e1abc099884d01da018405a80bd01d6014c03780c700020282037c7890cea02043918a0f018a17ec8c380fd094e1f947d888ef0d9d014e00680290e46009c42680b5017a17ac2bf806105f600fc063815d0182326c68885a1225620fa01fc67503aa1c8c50785fb01fa1a4c7d884808053009c3918a0f00224fbc67e8cc10dba3a2a013c723141e3fd40138f670022016ca3886f105e247c410183950269009e2f9872303aa19d434985d7234e03440e093ea800f003c014829b004e0084003833f00a60b8c1c185df007d014e0108029000e009c006838305360cfc01b8487007f0ecc38687c301a500de01b804b01c1001e014829b059a009c010806f05c6001c15e86030182209c06c903b12ea309c2bf829b073e0e5c00c86ad0d4621e447c874707b60f7417e803e800f01fc029800701a7209c1cb4053936a0e0c0298391076608ac386833c80df0034010802700520a6c166839f01b217cc04580d3104e0e5c00c86ad0d4603fc312864f234e03743cb82f30df201bc04a867f020a26d47ca86de820b0a043518cd11a22270441b85550e8e0f7412e84ef09e60ab4381839d03f61b1c74d831e81ff17cc069808b209e30b42d780110856129417894c7002a32fc0b540298052003a061c113086a0d52014c00b004200a406140e183aa017c1f8817301c100de300805f03ba0fc402591cd01c232e43c582f3046e0042014c43f004e008400686af006e0674216808b01fa213406380ed017202d405080bd1a420304384857f13ca27ac69880291a223404315848b1e8203fc2d440fd8cea07542fd810924861a4c0e38579031a0542045c67503aa17cc04586932202414201bc43f004e008400686af109a03b405c80b50e1200dc05e857f013217ac4f289e913d6326c68889b91a020fa407e80c7018200a424580a10b52010c7a08125034203fe0e78105073a232a07ec0530163209c0794037817202d438485b9028e034c01b8827234e03ac179806f018e0254690867f13d226e47ca8886812b11bc2358429072901be0ee9383197211ac00891c7095d00de2f980d3185a3c6c2d880110856134417894c7002a24d2013c00f004e163c06c82cd00e2260c48d82fb053600dc01081d5070601bc19f865f0b0a12ec04a85cb0bba121c07280fe80df0364038891b05f60a6c08f829b0be6407c07e4027801e002c01b843f033a008400686af004e0bec037884d01da02e405e857f016a1c2405880990bd6428405589e50d4e326c1f481050e52031a082c09913d634044f28d11018200a441f831d09260a3c2ae8795119223640e785a9041901be0ea8591109a02e405a80b10156051c33a901f0d26037c8d382f300de0f1432485d680df02d405880ab00960284082898d018e248c4f68d20806f01bc2c7800f00420b341c180d900e2260c48d82fb053600dc1718097067e047e08f83b3009639b47cd8390823f0b8c06c82bd0c06429201bc021059a0e0c06c80711306246c17d829b006e0cfc32f8585097602542e585dd090e03940ee80ff8766012c0a5838d1cda0e4201bc00d00420b341c180d900e228044da83d305f60a6c2dc80370c4a037437c83b301fe0e5c00c86ad0d4648ac3d68887137e20dc25a884b13f2108447d858d054103fe3278797234e17cc3df8fe30aee19f4008826f01fe175201bc5f301b20f4c17d829b209e16bc78d8c2d016612942688507063a00dc489890d12220e5c00c86ad138a27e4351939b0e8e183441b406f804201bc312884d019a02e403080b505f61c2405880ab023e02f42bf80990bd642844f286a50d4e326c688859d0b3e124c3b58ebd0141047e006802100de2134066800f234e0bcc327879700c20bec05a80b901da037402580a1023e0f140a280c71a4217c44f18bed131a037c0a78115089603aa0a7c2f30f7e1acc7f1816708d505160ee8f9b08d6037c21e8ee30d8e094a08fc0a10be6164403082fb020a031c69089e51a220c7405985b3091207940ac856b0f7e3f8a082c2fb01da047c7cd80df131a246c68889271d2632f418e8df303fa05540bc8fd081bb469c179864f0f2e237c4008e270cfa134470040d18c9e30ca037c02100de030e42680bb817202ac05a80b18e121794761809480df003c005843f0042003442680ed0172018405a806f017a15fc04c85eb13ca278c4f58c9b1a222fb468083e9009602844c680df1f36031c060802900860f042498361024901be05c80b505f603b42f9904f0b5e3c6c6168d03094a141c01b811501d601bc06385f108960282037c5f31e3602e449e80df02ca028201bc7790f7e1d4413b9318804f)) (q (ReplayFast.packedGroup 6 0x1eec219805706764c447f192c104f201a403d84ff0ea101d6000807500fe192c8ef407f80021eec2f98075234e0bcc7f192850cfa04e426585d480eb00043dd85f30cf2413c2d78f730ea20b3c37b920d1f8601ec29788ed04ed01c688a800080df09ec338874e80cb07543388604807b00f439740638002283c48c404187ae20da003c00f0062213403080b90142019405e8063109a01040038065007e02ea032c001109a001c0508041017200542198039015602d406380df00bb161455240418062213403080b9000e028402080bd00ba018e06f898d124627b401a405d8002001c4268061008202f405c8057008a001405a8c530e0e02ac09b805c808302e4050804101be059440680ea80bf00040ee83930bf6052a02ec0990c7a278c88b85ec80b30004032806303b60fdc0cb40558002015c1c385ed0a7613fc2af8fb10c12020401e9316807300041c380571bba1e5c62984a50c9653042da853b00f613e43688fb1065611a423381d50071014e000863b101a014c3cb8009298208542528a971876477c17982ad04d601542bb80110ce245c202acfe302b61a3a004c053009e1e5c02a8001094a128c363800880ab000431d86d10b6a303403d857909fa404a029c0010c76076c1fb80db033616d455b8212809f0e04000404580020e1c03281db0c822f642318fb08083000402b83871bba18ec3cb8c53094a530429d84010b6900fe000838700ae0aec89183a91a7633d408981590ef202a43df86c70ffa131c01c4005800219b41c3800500ae0ea469d912319ea085c13d93af18a6450c01bc4fd0c45005600085f3221a34ac0338c5307ea085c3cb82f3182e0ab412292d7013a30348e385ad185a47fc349400980f64b5a003c00f0002005442680b900c2028c055869b0dfa002406f802b018e10cc09b8007016900ae2f4906f25e50026000884d014602e437e869b002a02ac03080ed070e00ac05e8137023620444f289e913c6326c4a189c1128a26e464a88e124ae0c249be803100ae00dc0048869111e2584455803f0cbe06e442587b70f561fbc27b81530c3500fe00080b901561a6c9be80ed111e00244b0811b026e00fc15a802101e900fe08a80eb150a098c6a64037897a0d044218f588057000442680a301721bf400a80ab0866031c2f4881113d226e405d880d0135008632d85ec802b0054010884d0172018405e802b006b026405a402b8016037c18080a301721a6c05e80ed13ca278c68a894517da449c11789c711aa02d40948d3d0522462a00dc1ff1d62006c8754027800219b40ee83930bf60ad43494021802a213405c8061014602f437e800f10a60aec06385ef1022279468a8021027a1912010c9e9137228544f28c9b1a2a278c15d80c7014602e434d80ed004215fc0dc9257128a0c2405a813f0252048405f82910089008600582bb018e028c05c869b01da02d409e81290522203408a814101d622dc25a875f03c6299446a896b21d6082a00bc75323821da200ac001109a02e403080a30142005406f898d1246003c4f684332866031c2f880b4802b003c018800d800217cc886901f001a3ec42178673185a4afc909864b04224992006c00100ae0e1c2f9910d08f22f640338041242607848e3400b861600060008030800b19b477b4001800200140a4800b0b4d001600083fb000a4bdc44682cc800b00040c5800d06ba00dc0ee8005101e18041f8804b029a074c06b8f67002201a42bb82f31fc61a6402e9382801b000400582cd0056003c006800b067e0a6c16680d90002062c1ae87d103ba0fec40780150706012c00b82e300423344038858f0852042c2348107104e0f14008801900aa20da010c57d0bbe1c3425d8951130626d47ac90cd0cd2210c3728229049a150a00bc1dd101e18041f881d3029a004406b85772a221e5c8fa401583ba0034005833f059a0364000818b06ba0014112860100be163c03889b50706012c0c883f303a6053403a80d71a15002e0058f6d00010036006800f059a00040c582bb0055003600580011c7a062c15d837d109a031a003c70901250006007803f074a00540108001004e0b1c003800d006a013c06c839f059a0b8c19f8391002e0e5c17c86290cbe0e0c2ef8059043e014c48d8983140241a48668f6b01f201bc3558295022d01be31488fb1f9a26444fc84930c2a20dc0ab83db0c15014e3148cd1049e04ec1ed8836809f0b1c42680ed019a02ac08d80bd01be028407582f90cbe02d43908d6b214227944f489e30d521aac64d8d1112862fb447083e9021a204c15390cd0f4a048c44787f10586089c2118e0304be0b1201fc04f001d0056007802700020034003804f006e00fc21881d501061c8c37a823b12723b1c6198091002a1f9c377404f801a001c0298020807f1c8c7b3916729c60c6400884c90ac647ac34786970fee064c3cb403783ba0e344078037010608c201bc7231ece004437894e30aee08ec26487f71c9a1e5c06494ba804f003c003800d1fea0004010802703aa00dc037803f085a473414e403f801a00840038001004e01bc01b8487009e003401080070002009c01b803f00df07540418ff50e461bd401a8159047641442ab8e8b0fce4acc3774037806e014e0998158804f00340038ff500021c8c01080a9004e014c8e685570f2e193c0ed8cb9012a) (ReplayFast.packedGroup 6 0x47c02880c7014202ec07989b913d21cc405a40bb80a2020400680ba81870144003809301aa040c2148ceb15be0942057c09301ba0354081842919d6030c56f83c3023602ba08fc827000d022606a805a80ef022404580768003075c000411b8592000208bc1390001045623c800080af015c000411383460002087c433000101b60368000821b314c000410ba2060002083cab70001041631a80008207498c00040ff97b2000203dc07b0001032e065800081fb443400040f9a812000207bc32f000103d61f6800081df170400040e9a5820002073d1df0001038e891800081c334ec00040dd88ca000206dcddd0001035e661800081ab0e1c00040d187ee0002067c0db0001033606a8000818b0cb4000400b80160f7a04ec00b041d0266199800081270f8c000405587260002028c00f00620004426800700a20e4c87983e3065e2fac06584a10f1236b404781dd034611a465c8055085a0bdc05d408f902a001a028c0310002001c028884d03460152028c001000e4d441c983e3109a028c05e804b016a023c02881dd0c6a32e4234842d05ee02ac0498072811f0004003935107c61c1c0ee805f1972042417b4007800e00c2046c5f31a55021600081dd17b201a420380d5297500be3918acd00021c8c03891e0800f00bc003884d00a9020e06f8371018d00be0078001005e001c1ae805700b6023c041872300e20164034879704ce1fdc2f687c1013a3d9a041c00701060004047802f000e0d7402d8057011a0774024870700961f0442680a3017a02ac05a865f010a260c7ac9069096203943778bf10dee0314a5d897b01aa032c60980991a1614147f18d8c810b000405e813d000e0d7402d80ab00920b1c04687c1010a012c3838057193603142d08d27016618942f6928b17e24b0204cc103025a34f2049c9e513c6326c47085bb0189023e00080070866020e426808080ff342c03f405b80020aec006817501061f04266867300b62fc42e08098805f003c003884d005e02060638385014101f63df8d0b0ff900be4268007005e015606f836f014100be000884d0172001c1ae80b50e1210cc0ee80570576012406480bd101e02ac09b808f0f86260c4c380eb1a2a326c4dc80a100fa1e0402c8c5300ce02047aa94c100aa09e429587eb005d020600084890942168405994bb23ce393202ac0012982015203ec0b5017204a4123812a80e7000421982f105e6011c13d809527c217b2030c0010092011417882f3008e09ec034860500ca118400884fb0c46062419740498002015c0ee880f008e1a5431e827b23be0bcc31a40478cde06f2015c5f30c7601f46168d030b5d00a615f950500e5001e000884d00c203b40038031001e020405580b50bca024c02380eb01421c8406680df01de0c0401580290cbe10cc05e88110aea278c35586a9192a2fb4470833910960a9c40982c317c900ae18080b501421c84025872300e202ac2f280ed001209ec09b8811005627944f180c7124e443c1278bed11c2025473390cd078a03e402440cd800e00c44268061001e0204049804702b20332049c001001602ac05a85e501da028c38a881113ca278c64d8bed0126037c180802b1cce031c07b8433017a04dc09e89451a4e168452981812791024e00080ab016a179405187151022278c4708c9513d2337c4f28c9b070e02840258093078e161432f842720d2495c7b580e5018a031c02182b70ecd0316000843303ba02f40a180b3027d024e00080a1070e02ac05a85e501461c5440889eb1a02279464d8093086618ec063833b008627c405983c1018a04ba049c0ab017a024c09e86251a4d0206426800f00620184003808101be03bc0688723008e202c0ac8001016a0284390872300e20324004866d019e09eca048c31018e204403181fb008627a42588cdf142a139412d856b05ba038c40040d1816a032418087d101da028c38a881113ca27a44f18c9b142a32545f691271cce039406880a10096089c02f80c720b203a402180d7017a04f42bf81b9128a43ac475896c81af17cc2eb85d90cb612c442584e50a8a150a068c0a3016a16e433680230bb6051c2fd84b1017a031c09e82990141032600085eb0be202f421980c68103000405a800d070e02f405087211ad627944f48d15193628540408723141e05d2040c2bb0142003430180c7017a02d4051813d053212c4040813f037202fc06440818002020419a863d04f61a248ef82f310c103363918071001209ec05440c9827a02d405187d101da031c05b80a121d625ac4b68a5300d615741488eac818b03940e484630e5d01ce03988cd08f5030600083930c023f62037c7230d964b7c037403d80020e1c01e843108d10246391866d10160244037862302c61e5a054c081012502760e1872e807b000439186cb23be33fc25087f70f8200f47b3406f8e461b2c03881bf0ce207540378f7f00d1026e00085dd03ae043a004c0011fea477c391807100d2036c55b8008808f1c8c03885291dfe011a020c62f00810266000838706ae330c2ed84311bd5025600083930c6a077417882f308c611a400881c10ce2050c2f680d5268d024e000838700ae17b4338866f21150246405951b0af214b434a81d520c50206000866d070e015c34a81d51ece020414b8bd909f6428a040d1fd105501fe00083871bba))) (q (q (ReplayFast.packedGroup 6 0x1431d801b085e3ec402387c10992140c2b4401b800a035402d80d701fe43a48c981c3006d0056087800e801b000c4068126800b003c001801505c6001414d83b300420e5c006801f067d0036001804f003a001401080190d5a0a6c1cb86a3001a0ecc00a82e30c5215fc00d83a50d5e0e0c3868027072208ac4d98dc306060c144da89bd193633444e0887f106e1d243a3828709de13cc53e8033103640ec2d188f311aa136c61a809d04a9009e04980d501ba044c01a4021904e006e00d800e803f0e0c2ef844e8037000c002801b067e197c1d9801505c615fc2c7829b003e0e0c2ef80970e1a12ec49d808714060884115884b0722103408a401f803a000c32f86290afe1ed43db83830bbe025c38684bb1306261c42489431372122c7f381ed0871006e001801d009e001400a82e30afe163c006829b00360e5c00c86ad0d4600fc1d682ab023223ec4f986651386010408e401b803a000c00683b3000a005417186290afe163c14d8779003e00fc1c883ad0706012c20e822b0e1a000415e860300860db46da87a71236238c431803a8003000c00e82e30c5215fc0ee85fb0002006c32d8693248615e40a8401f8006013c00e800d0766001400a82e30c5215fc2c7829b007e0e441d6838300961074115884300360af41b68db521ce246c2a586a708fa326c1ea8a1880370074027841d00aa077402f80e5021245d417b891b0a960bc44a2846f078a11f200ac00f00060034002829b002a0cfc2c2800307060ecc0608039057a2a941c84015802a0032002c815001e000c002833f05360ecc40683970d5a1a8c00d82e30afa007c1c883ad06c626ca00fc003000a0cfc171857d001a0ecc14d80d50092011402b82bd021a0e0c31e870d0042430a00dc05300190016007881500060a6c00683b307061c34025802b0b1e00141c883ad0456107440683970d5a370c6ec89bd06da248c15e917501ca017a006c00f00060a6c013800d0036000c00e833f0cbe0b8c314806d0449006e00e8003004e0034171857f0c520a6c112801b07661c041c18827072e00641708051134e0aec6208dc307210036001829b004e006c1d9810f057a003419f85850cbe007c1c88aa507050036001801d021e0a6c11283b30e02024c34d8077001a17cc1cb80190d5a0e446e189b51a2a2704a088a7f0e9207ec244825d018a16bc8d38aab013e10ac22c85771c590146001805d05c5006e001801d004e0a6c112805105c618a404080030766009c02882e30afe163c14d82250d36006c1c883ad083a08ac4a290e712360db48ba82bd01ca012c02f401b80060074027829b044a0ecc38082e30afe18a434d87d105760e0c2ff8603057a018c8188f6f1a3a0c244bd876f142a006a040c33f0cbe01b643e838280c7000c17183830c06503a02ec3830c063472028c0030b1e009c14d82250d36043c15e8051067e161432f83b3003e0e441d69038803f000c14d822507661c04087833f057a1a6c06a805701b60e0c0c890c30f3e007c35640518006043c15e858f0536089434d800d0be60e441d680fd083a0ecc380822b1b6a247c66f89b91b86079c1cb879f1a160e0c0c8854d05ba1fe2013c81500060144171829b044a1a6c2c7805d07220eb41d987010456009c19f857d128a26d403186e2804f000c14d82250e020b8c01383970032370c1dc89b4804f000c1128027057a0e0c2ff86031479018e25d838280bb000c2c7805105361f4406a8049101a0e5c00c86ad0766000c00e804f044a1c0415e82e30d360e0c2ff8603229e0b8408084b5134e26bc6208c2707623dd46148ec914ca3952028c815000600ac02883ad07220cfc08782bd0536089434d83bb07050146001801d0b1e00ac19f810f057a18ec112829b00ae07dc1d9838318d6010c406839700321ab41f99151136a26ec4dc89c10762155461482630a7e13d44ae8a051509013e001839e803b0364001c84d0006028439080b4800f033c02740038062014442680c700ba02f42f78063010620444f188e113d2337c00e806d001e1c8c038805101be031c0038093104e028404780ad0156283c405842b186202d407c81fb07362a6c001816105ba3d9c3cb87f880db014442680c700ba02f42f78063010620444f489b90162001a031c05d003a003c02880070126035406e810b01c643dc9948cea80bb003c00e805d0062001c04987231fea209c038806900c6033c2ab80990d92193c2da405d801e213405c8051018e007400380a1006200e400a80df016a02ac02e881480cf1e5c0df406381261c8c0388ff500d2033c08380dd00c6202c194806d02c203d201ac10b01c6090a012c5f301fa023200ec00f0062213408f80eb006a014406380af017a17bc0518007011e15fc05080811b1238ac4f289e91a2a326c50a8d79004a007406f808901aa33ac19d80ee803b213405780bd0afe1f4402880c70bde028c0768303060a007431587430aba43b405a4035800e024c0578051006200d406a842901ba03fc07b806712e6038201ac84d0172047c05780bd00a2020c01a89e9137203ca057c031001e023c05d884d00a2031c0508081015e037c05a87310192278c4f588e11a02030c05680aa8187010c00380930be6022c33c80111972072409883c101ca02cc2eb8f91209d02be00380af018502ee007808f109a) (ReplayFast.packedGroup 5 0xb8c00486290afe1774301805503ba17fc00880b30b4625e44fc8837078a4e0c23482f100964f2c17b401183ba01549184001803a000c006800705c60024314857f000a1d4c09387bb070617fc000833f0bbe197c7b7884912ea12c44a0861309d21d4416786f680030074001804f1062001c09385ff001a08943b7877107220b8c00486290afe209c2c783ad0002180c7b78fcd12ea1a7c3508c5f14ae37ca000c003001a049c00287bb0ea6209c1d6858f00960e44004800700be0004084822105ee1f1437b950d262209dc2bc8eca801b003c00e8003009e001c00682e3001218a41c1801113f220dc4c885ff01aa0cdc2bf8225000a016c19f865f0bbe0ecc42486150c263dbc38c84b302ee25d44bd88e1182628548348f1d0d82069c035802d1152144c76480fa802325e400e8003000e0b8c00486290afe012c2ff8f6f0b46177430180b31fd9003600e800301aa001400382e3001218a42bf8753024e1eec1c185ff00b6015c19f87f71fc6197c2ef8d27109225d425888e112822fc437b90690c2603942748ceb1b1900260078003044a001c004800d067e004415e8603070617fc1d988150006013c00e800705c60e441b680430bc61c642be87d10b1e0eb420e92f32216246c48f8a531a2a326c50a896b185643aa008c01d0006003419f8009044a001c1d9838300961c6403981050126034407383ad0af218f42f68671002e01f43238412801b000c0048391087e089400382e30cda0e0c2ff800d057a180c1d9836d0e32010c406839700320b844d389af17da32ac68083b105323b24258856b0a82061c2ed81c901ca1a540978625017e16744038028801b19b402a81dd0bf6490c349857904f6039c17993828013000c003800501aa011402d8057067e01841d9840500fa0d3c31280a8800f003c0018005001a3fd4391807100d2001c00480e70766012c083810b01360e440608025234e076c15e833f0b6a066c27184a302c2163a006c00f003a000c0068015057a089404983830036004419f84870cbe161400f839101e235944c1898b1a2a22e41d980a506da010c09780b3013207ec88e80d2803f024c00a800501aa10a4081833b08ce0bcc10d4011800a003400a80890cf217cc045842b002203f400f811704ea046a00fc4cb0892176200dc815001b003c00183b30b1e005415e8225014a0e0c021801b07220eb420e836d003e0cfc24380f11822138c1b4891b001a18ec40680b31a2a0e5c2da848914ed007e00d8015003e05642f980fd000a342c03a401f8be619b431d8023209e4514349401b802a001406a805b01b60cec074807b003601fc0ac401b80ae)) (q (ReplayFast.packedGroup 4 0x260c4c3858f016602dc64d8cd11286093c66f80930132349c03c88370c2a184c54781fb08ea067c278828b289a013200ac00500021c8c038805503ba00bc3e08f67010a1e2413385791b5a1a5425081c3019652ea009c003002200341c8800705c6002419f857d000a00041d9872300e209ec025806f0f2e03440ed80950c0a0af4032865b1ace029c2c7401180060024008400d801200140008723000e035402b80f900b21e5c0df81d50079002600280010e4601c40038a0f0112202c07c800900160564049842b07360584088806680170004002882702650026003800500021c8c07c808900e209ec40680908003003c00e8003002a0034005833f00020e4400382e3001218a42bf82250cbe0e0c2ff8f6f109225d44bc84b311c225044fc80131db20a9c30a8837057a03941e2817700aa07749c194bb07660bcc05980cd0e322b5c034851100590056001800b00230cfc003834b05c5002e00e8003044a004400382e3001218a400285ff1ede25ec6098001070625e44fc8837078a0ecc38c86b90d3e1404360820505c20e5c4bf88b9142a25d44a08bed0b7210fc00683910afe1b5400a82bd06da010c14c924909620d7c37b84c504422524893886f0015005602580552706077402f882705e211a4084843c8023000c00e8001000e) (q (ReplayFast.packedGroup 1 0x3c00e8003002200340058019072e0e4400382e300120cfc2be800500020ecc39180130c52197c1c180f9002a0af4021845701e2359c1b68aa917d2) (ReplayFast.packedGroup 0 0x62))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h58 h59 h63 h64 h84 h100 h112 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2911 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3882,Z854,Z854⟩,Z1526,(R u112 Z2262 112)⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,(R u65 Z1670 65),(R u112 Z2466 112)⟩,⟨⟨Z501,Z3540,Z501,Z501⟩,⟨(R u57 Z1229 57),Z4030,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,Z2651⟩,⟨⟨(R u6 Z651 6),Z3716,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,(R Z4106 u100 100),Z1393,Z1393⟩,(R u57 Z2072 57),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,(R Z3905 u84 84),Z898,Z898⟩,(R u63 Z1550 63),(R u125 Z2316 125)⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R u57 Z2497 57)⟩,⟨⟨Z529,Z3578,Z529,Z529⟩,⟨(R Z1294 u58 58),Z4049,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨(R u7 Z691 7),Z3757,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u84 84),Z4126,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R Z2141 u58 58),Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u84 84),Z3921,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1589,(R u112 Z2359 112)⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,(R Z2567 u58 58)⟩,⟨⟨Z572,Z3620,Z572,Z572⟩,⟨Z1339,Z4067,Z1339,Z1339⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨(R u71 Z729 71),Z3803,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u125 Z1470 125),Z4153,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2185,Z2838⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z3941,Z1013,Z1013⟩,Z1627,Z2395⟩,⟨⟨Z471,Z3503,Z471,Z471⟩,⟨Z1168,Z4011,Z1168,Z1168⟩,Z1822,(R Z2616 u59 59)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨Z1377,Z4086,Z1377,Z1377⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨Z792,Z3854,Z792,Z792⟩,Z1505,Z2226,Z2882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3887,Z863,Z863⟩,Z1531,Z2276⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨(R u6 Z1067 6),Z3961,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,(R u112 Z2474 112)⟩,⟨⟨Z507,Z3548,Z507,Z507⟩,⟨(R u57 Z1235 57),(R Z4035 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1901 u69 69),Z2655⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,(R Z4110 u100 100),Z1404,Z1404⟩,(R u57 Z2080 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 (R u121 Z3150 121) 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3909,Z905,Z905⟩,Z1561,Z2335⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,⟨(R u70 Z1102 70),(R Z3981 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1742 u100 100),(R u57 Z2505 57)⟩,⟨⟨Z537,Z3593,Z537,Z537⟩,⟨Z1309,Z4053,Z1309,Z1309⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨(R u7 Z701 7),Z3776,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1431,Z4130,Z1431,Z1431⟩,Z2156,(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z164,(R u63 Z3231 63),Z164,Z164⟩,⟨Z954,Z3927,Z954,Z954⟩,Z1601,Z2365⟩,⟨⟨Z448,Z3470,Z448,Z448⟩,⟨(R u71 Z1142 71),Z3997,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2586⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,⟨(R Z1347 u59 59),Z4072,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),(R Z2722 u61 61)⟩,⟨⟨Z739,Z3817,Z739,Z739⟩,⟨Z1483,Z4158,Z1483,Z1483⟩,(R Z2195 u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),(R Z3945 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1636 u128 128),(R u63 Z2401 63)⟩,⟨⟨Z477,Z3512,Z477,Z477⟩,⟨Z1181,Z4017,Z1181,Z1181⟩,Z1852,Z2626⟩,⟨⟨(R Z627 u69 69),Z3688,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1381,Z4091,Z1381,Z1381⟩,Z2005,Z2765⟩,⟨⟨(R u1 Z802 1),Z3862,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1511,Z2233,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3076 u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3896,Z876,Z876⟩,Z1537,Z2291⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3967,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,(R u112 Z2483 112)⟩,⟨⟨Z516,Z3566,Z516,Z516⟩,⟨Z1274,(R Z4039 u84 84),Z1274,Z1274⟩,Z1905,Z2659⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4116,Z1411,Z1411⟩,Z2117,Z2796⟩⟩,⟨⟨⟨Z88,(R u64 Z3173 64),Z88,Z88⟩,⟨Z916,Z3913,Z916,Z916⟩,Z1566,Z2346⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3433,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z3985,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2547⟩,⟨⟨Z552,Z3598,Z552,Z552⟩,⟨(R (R Z1319 u89 89) u122 122),Z4058,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z709,Z3783,Z709,Z709⟩,⟨Z1442,Z4136,Z1442,Z1442⟩,(R (R Z2166 u105 105) u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 (R u63 Z3268 63) 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3931,Z972,Z972⟩,Z1614,(R u112 Z2369 112)⟩,⟨⟨Z454,Z3481,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4003,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u100 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z590,Z3653,Z590,Z590⟩,⟨Z1365,Z4077,Z1365,Z1365⟩,(R u7 Z1978 7),(R Z2749 u113 113)⟩,⟨⟨(R u112 Z769 112),Z3828,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,Z2205,Z2859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,Z1640,(R u112 Z2412 112)⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨Z1198,Z4021,Z1198,Z1198⟩,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R Z2035 u48 48),Z2771⟩,⟨⟨Z814,Z3868,Z814,Z814⟩,Z1516,Z2243,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z892 u84 84),Z3901,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1545,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z524,Z3572,Z524,Z524⟩,⟨Z1290,(R Z4044 u84 84),Z1290,Z1290⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1420,Z4120,Z1420,Z1420⟩,Z2126,Z2802⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u125 Z3192 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3917,Z937,Z937⟩,(R Z1583 u127 127),(R Z2355 u48 48)⟩,⟨⟨Z428,Z3439,Z428,Z428⟩,⟨(R u7 Z1122 7),Z3989,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,(R Z2562 u58 58)⟩,⟨⟨Z559,Z3603,Z559,Z559⟩,⟨Z1328,Z4063,Z1328,Z1328⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1452 u61 61),Z4148,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2170,Z2829⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3275 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3935,Z976,Z976⟩,Z1619,Z2380⟩,⟨⟨Z463,Z3495,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4007,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2598⟩,⟨⟨(R Z602 u5 5),Z3660,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1373 u123 123),Z4081,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨(R u112 Z778 112),Z3837,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1494,(R (R Z2220 u105 105) u123 123),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),Z3953,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),(R Z2434 u127 127)⟩,⟨⟨Z493,Z3530,Z493,Z493⟩,⟨(R u57 Z1220 57),Z4026,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1879,Z2647⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4100,Z1389,Z1389⟩,(R u112 Z2051 112),Z2780⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1520,(R u112 Z2255 112),(R Z2907 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3883,Z856,Z856⟩,Z1528,Z2265⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z3958,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R u112 Z2468 112)⟩,⟨⟨Z503,Z3545,Z503,Z503⟩,⟨(R u57 Z1231 57),(R Z4032 u84 84),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2652⟩,⟨⟨(R u6 Z653 6),Z3718,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1394,(R Z4107 u100 100),Z1394,Z1394⟩,(R u57 Z2074 57),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,(R Z3906 u84 84),Z900,Z900⟩,(R u63 Z1552 63),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z377 1),Z3415,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,(R u57 Z2499 57)⟩,⟨⟨Z531,Z3579,Z531,Z531⟩,⟨(R Z1295 u58 58),Z4050,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨(R u7 Z694 7),Z3763,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1427 u84 84),Z4127,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R Z2142 u58 58),(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z161,(R u64 (R u63 Z3219 63) 64),Z161,Z161⟩,⟨(R Z949 u84 84),Z3922,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1595,Z2360⟩,⟨⟨Z440,Z3451,Z440,Z440⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,Z2579⟩,⟨⟨Z574,Z3627,Z574,Z574⟩,⟨(R Z1344 u59 59),Z4068,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u71 Z730 71),Z3805,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1475 u89 89),Z4154,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2191 u59 59),Z2839⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3942,Z1019,Z1019⟩,Z1630,(R u63 Z2396 63)⟩,⟨⟨Z472,Z3508,Z472,Z472⟩,⟨Z1170,Z4012,Z1170,Z1170⟩,Z1823,(R Z2618 u59 59)⟩,⟨⟨Z613,Z3671,Z613,Z613⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2227,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3888,Z866,Z866⟩,Z1532,Z2280⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z3962,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R u112 Z2476 112)⟩,⟨⟨Z510,Z3550,Z510,Z510⟩,⟨Z1269,(R (R Z4036 u84 84) u100 100),Z1269,Z1269⟩,(R Z1902 u69 69),Z2656⟩,⟨⟨(R u70 Z667 70),Z3724,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,(R Z4111 u100 100),Z1405,Z1405⟩,(R u57 Z2081 57),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u125 Z3155 125) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3910,Z907,Z907⟩,Z1562,Z2336⟩,⟨⟨(R u65 Z396 65),Z3425,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),(R Z3982 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z548,Z3594,Z548,Z548⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,(R u70 Z1940 70),(R Z2694 u100 100)⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4133,Z1434,Z1434⟩,Z2158,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z958,Z3928,Z958,Z958⟩,(R u64 Z1603 64),(R u112 Z2366 112)⟩,⟨⟨Z450,Z3471,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3998,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,⟨(R Z1348 u59 59),Z4073,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),(R Z2724 u61 61)⟩,⟨⟨Z745,Z3820,Z745,Z745⟩,⟨Z1484,Z4159,Z1484,Z1484⟩,(R Z2196 u59 59),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3322,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,(R Z3946 u84 84),Z1031,Z1031⟩,(R Z1637 u128 128),(R Z2404 u48 48)⟩,⟨⟨Z478,Z3514,Z478,Z478⟩,⟨Z1187,Z4018,Z1187,Z1187⟩,Z1855,Z2627⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1382,Z4092,Z1382,Z1382⟩,Z2011,Z2766⟩,⟨⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,Z2237,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3897,Z878,Z878⟩,(R u63 Z1538 63),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3968,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z519,Z3568,Z519,Z519⟩,⟨Z1275,(R Z4041 u84 84),Z1275,Z1275⟩,(R u6 Z1909 6),Z2660⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1413,Z4117,Z1413,Z1413⟩,Z2118,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3174 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3914,Z921,Z921⟩,Z1571,Z2348⟩,⟨⟨Z421,Z3434,Z421,Z421⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2548⟩,⟨⟨Z553,Z3599,Z553,Z553⟩,⟨(R (R Z1320 u89 89) u122 122),Z4059,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1947 70),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1445,Z4137,Z1445,Z1445⟩,(R (R Z2167 u105 105) u122 122),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 (R u63 Z3269 63) 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z973,Z3932,Z973,Z973⟩,Z1615,(R u112 Z2371 112)⟩,⟨⟨Z457,Z3486,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4004,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1802,(R Z2593 u122 122)⟩,⟨⟨Z596,Z3654,Z596,Z596⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4078 u100 100),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1979,Z2753⟩,⟨⟨(R u112 Z772 112),Z3830,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,Z2214,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,(R u1 Z1644 1),(R u112 Z2413 112)⟩,⟨⟨Z486,Z3521,Z486,Z486⟩,⟨Z1204,Z4022,Z1204,Z1204⟩,Z1869,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3706,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4097,Z1386,Z1386⟩,(R u112 Z2039 112),Z2776⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,(R u112 Z2250 112),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z894 u84 84),Z3902,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1546,(R Z2302 u61 61)⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,(R u57 Z2490 57)⟩,⟨⟨Z525,Z3574,Z525,Z525⟩,⟨(R Z1291 u58 58),(R Z4045 u84 84),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,⟨(R Z1422 u84 84),Z4121,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2132,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3193 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z3918,Z939,Z939⟩,(R Z1584 u127 127),(R u112 Z2356 112)⟩,⟨⟨Z431,Z3441,Z431,Z431⟩,⟨(R u7 Z1124 7),Z3990,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,(R Z2563 u58 58)⟩,⟨⟨Z560,Z3610,Z560,Z560⟩,⟨Z1330,Z4064,Z1330,Z1330⟩,Z1952,Z2706⟩,⟨⟨(R u71 Z723 71),Z3791,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1453 u61 61),Z4149,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2177,Z2833⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3277 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3936,Z977,Z977⟩,Z1621,Z2382⟩,⟨⟨Z466,Z3498,Z466,Z466⟩,⟨Z1158,Z4008,Z1158,Z1158⟩,Z1814,Z2601⟩,⟨⟨Z607,Z3661,Z607,Z607⟩,⟨(R (R Z1374 u89 89) u123 123),Z4083,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2757⟩,⟨⟨(R u112 Z781 112),Z3839,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1499,(R (R Z2222 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3335,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),Z3954,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),(R u112 Z2462 112)⟩,⟨⟨Z495,Z3531,Z495,Z495⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2648⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,(R Z4102 u100 100),Z1390,Z1390⟩,(R Z2060 u100 100),Z2781⟩,⟨⟨Z845,Z3877,Z845,Z845⟩,Z1522,(R u112 Z2256 112),Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2927 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3884,Z858,Z858⟩,Z1529,(R u112 Z2268 112)⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z3959,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),(R u112 Z2470 112)⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u57 Z1232 57),(R Z4033 u84 84),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,Z2653⟩,⟨⟨Z656,Z3719,Z656,Z656⟩,⟨Z1395,(R Z4108 u100 100),Z1395,Z1395⟩,(R u57 Z2076 57),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3907,Z902,Z902⟩,(R u63 Z1553 63),Z2329⟩,⟨⟨(R u1 Z379 1),Z3417,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z533,Z3589,Z533,Z533⟩,⟨Z1306,(R Z4051 u100 100),Z1306,Z1306⟩,Z1926,Z2675⟩,⟨⟨(R u7 Z695 7),Z3774,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,(R Z2143 u58 58),Z2809⟩⟩,⟨⟨⟨Z162,(R u64 (R u63 Z3220 63) 64),Z162,Z162⟩,⟨Z950,Z3925,Z950,Z950⟩,(R u64 Z1596 64),Z2362⟩,⟨⟨Z442,Z3467,Z442,Z442⟩,⟨Z1132,Z3995,Z1132,Z1132⟩,Z1772,Z2580⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,⟨(R Z1345 u59 59),Z4070,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),Z2719⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1481,Z4155,Z1481,Z1481⟩,(R Z2193 u59 59),Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3943,Z1022,Z1022⟩,Z1634,(R u63 Z2398 63)⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,⟨Z1174,(R Z4015 u84 84),Z1174,Z1174⟩,Z1824,(R Z2619 u59 59)⟩,⟨⟨Z618,Z3680,Z618,Z618⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,Z2231,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3070 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3891,Z868,Z868⟩,Z1534,Z2281⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),Z3965,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,(R u112 Z2479 112)⟩,⟨⟨Z512,Z3563,Z512,Z512⟩,⟨Z1271,(R Z4037 u84 84),Z1271,Z1271⟩,(R Z1903 u69 69),Z2657⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4113,Z1407,Z1407⟩,(R u57 Z2083 57),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3158,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3911,Z909,Z909⟩,Z1563,Z2337⟩,⟨⟨(R u65 Z399 65),Z3427,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1744,Z2511⟩,⟨⟨Z550,Z3595,Z550,Z550⟩,⟨(R (R Z1317 u89 89) u122 122),Z4056,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1941 70),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1436,Z4134,Z1436,Z1436⟩,Z2161,Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 (R u63 Z3265 63) 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z959,Z3929,Z959,Z959⟩,(R u64 Z1607 64),(R u112 Z2367 112)⟩,⟨⟨Z451,Z3472,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4001,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3651,Z579,Z579⟩,⟨Z1354,Z4074,Z1354,Z1354⟩,(R u7 Z1976 7),(R Z2725 u61 61)⟩,⟨⟨Z751,Z3823,Z751,Z751⟩,⟨Z1485,Z4160,Z1485,Z1485⟩,Z2201,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3323,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,(R Z1638 u128 128),(R u112 Z2409 112)⟩,⟨⟨Z480,Z3515,Z480,Z480⟩,⟨Z1191,Z4019,Z1191,Z1191⟩,Z1857,Z2630⟩,⟨⟨(R Z630 u69 69),Z3690,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,Z4093,Z1383,Z1383⟩,Z2017,Z2768⟩,⟨⟨(R u1 Z806 1),Z3864,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,Z2238,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3899,Z880,Z880⟩,Z1540,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z3969,Z1079,Z1079⟩,Z1705,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z521,Z3569,Z521,Z521⟩,⟨Z1277,(R Z4042 u84 84),Z1277,Z1277⟩,(R u6 Z1912 6),Z2661⟩,⟨⟨(R u70 Z676 70),Z3741,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1414,Z4118,Z1414,Z1414⟩,Z2121,Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3178,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,(R Z3915 u100 100),Z924,Z924⟩,Z1572,(R Z2351 u48 48)⟩,⟨⟨Z424,Z3436,Z424,Z424⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2557⟩,⟨⟨Z556,Z3601,Z556,Z556⟩,⟨(R Z1321 u122 122),Z4060,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1450 u61 61),Z4138,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2168 u105 105) u122 122),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 (R u63 Z3271 63) 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z974,Z3933,Z974,Z974⟩,Z1616,Z2372⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4005,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2594⟩,⟨⟨Z599,Z3656,Z599,Z599⟩,⟨(R (R Z1371 u89 89) u123 123),Z4079,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1988 71),Z2754⟩,⟨⟨(R u112 Z775 112),Z3833,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1490,(R (R Z2217 u105 105) u123 123),Z2862⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3951,Z1041,Z1041⟩,(R u1 Z1647 1),(R u112 Z2415 112)⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,⟨(R Z1210 u84 84),Z4023,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4098,Z1387,Z1387⟩,Z2040,Z2777⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2252,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3104 u122 122) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z895 u84 84),Z3903,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u63 Z1547 63),(R u125 Z2305 125)⟩,⟨⟨(R u1 Z370 1),Z3403,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨Z526,Z3575,Z526,Z526⟩,⟨(R Z1292 u58 58),(R Z4046 u84 84),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z686,Z3754,Z686,Z686⟩,⟨(R Z1423 u84 84),Z4123,(R Z1423 u84 84),(R Z1423 u84 84)⟩,(R Z2138 u58 58),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3194 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z3919,Z942,Z942⟩,(R Z1586 u127 127),(R u112 Z2357 112)⟩,⟨⟨Z433,Z3443,Z433,Z433⟩,⟨(R u7 Z1126 7),(R Z3991 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R Z2565 u58 58)⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,⟨Z1334,(R Z4065 u100 100),Z1334,Z1334⟩,Z1958,Z2707⟩,⟨⟨(R u71 Z726 71),Z3792,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2181,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z3279 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3939,Z1004,Z1004⟩,Z1624,Z2393⟩,⟨⟨Z468,Z3500,Z468,Z468⟩,⟨Z1163,Z4009,Z1163,Z1163⟩,Z1820,Z2607⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨(R u112 Z784 112),Z3840,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1500,Z2223,(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3337,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),(R Z3955 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1659 1),(R u112 Z2463 112)⟩,⟨⟨Z496,Z3534,Z496,Z496⟩,⟨(R u57 Z1225 57),Z4028,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2649⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,(R Z4103 u100 100),Z1391,Z1391⟩,(R u57 Z2067 57),Z2782⟩,⟨⟨Z847,Z3880,Z847,Z847⟩,Z1523,Z2259,(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3885,Z860,Z860⟩,Z1530,(R Z2273 u100 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z3960,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2472 112)⟩,⟨⟨Z506,Z3547,Z506,Z506⟩,⟨(R u57 Z1234 57),(R Z4034 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1900 u69 69),Z2654⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,(R Z4109 u100 100),Z1402,Z1402⟩,(R u57 Z2078 57),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3908,Z903,Z903⟩,Z1555,Z2334⟩,⟨⟨(R u1 Z385 1),Z3422,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u100 100),(R u57 Z2503 57)⟩,⟨⟨Z534,Z3591,Z534,Z534⟩,⟨Z1307,Z4052,Z1307,Z1307⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1430,Z4129,Z1430,Z1430⟩,Z2154,Z2810⟩⟩,⟨⟨⟨Z163,(R u64 (R u63 Z3221 63) 64),Z163,Z163⟩,⟨Z953,Z3926,Z953,Z953⟩,(R u64 Z1597 64),Z2363⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨(R u71 Z1139 71),Z3996,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1783,Z2583⟩,⟨⟨Z576,Z3641,Z576,Z576⟩,⟨(R Z1346 u59 59),Z4071,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),(R Z2721 u61 61)⟩,⟨⟨Z735,Z3816,Z735,Z735⟩,⟨Z1482,Z4156,Z1482,Z1482⟩,(R Z2194 u59 59),Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3944,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1635 u128 128),(R u63 Z2399 63)⟩,⟨⟨Z475,Z3510,Z475,Z475⟩,⟨Z1176,Z4016,Z1176,Z1176⟩,Z1825,(R Z2620 u59 59)⟩,⟨⟨Z619,Z3683,Z619,Z619⟩,⟨Z1380,(R Z4090 u100 100),Z1380,Z1380⟩,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u1 Z800 1),Z3861,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1510,Z2232,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3071 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3895,Z870,Z870⟩,Z1535,Z2287⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3966,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z513,Z3564,Z513,Z513⟩,⟨Z1272,(R Z4038 u84 84),Z1272,Z1272⟩,(R Z1904 u69 69),Z2658⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4114,Z1408,Z1408⟩,Z2086,Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3172 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3912,Z913,Z913⟩,Z1565,Z2339⟩,⟨⟨(R u65 Z405 65),Z3432,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,(R Z1745 u100 100),Z2541⟩,⟨⟨Z551,Z3596,Z551,Z551⟩,⟨(R (R Z1318 u89 89) u122 122),Z4057,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1944 70),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u7 Z706 7),Z3782,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1439,Z4135,Z1439,Z1439⟩,(R (R Z2164 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 (R u63 Z3266 63) 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z965,Z3930,Z965,Z965⟩,Z1608,(R u112 Z2368 112)⟩,⟨⟨Z453,Z3479,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4002,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u100 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨Z1356,Z4075,Z1356,Z1356⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R Z763 u48 48),Z3827,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,Z2203,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3324,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,(R Z1639 u128 128),(R u112 Z2410 112)⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨Z1193,(R Z4020 u100 100),Z1193,Z1193⟩,Z1860,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z632 u69 69),Z3691,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1384,Z4095,Z1384,Z1384⟩,Z2023,Z2770⟩,⟨⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2239,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3900,Z889,Z889⟩,(R u63 Z1541 63),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1084,Z3970,Z1084,Z1084⟩,Z1707,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z522,Z3570,Z522,Z522⟩,⟨Z1283,(R Z4043 u84 84),Z1283,Z1283⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4119,Z1417,Z1417⟩,Z2124,Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z3916 u100 100),Z935,Z935⟩,(R Z1582 u127 127),(R Z2353 u48 48)⟩,⟨⟨Z425,Z3437,Z425,Z425⟩,⟨(R u7 Z1120 7),Z3988,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2560⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨Z1322,Z4061,Z1322,Z1322⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1451 u61 61),Z4147,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2169 u122 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 (R u63 Z3273 63) 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z975,Z3934,Z975,Z975⟩,Z1618,Z2374⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4006,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1804,Z2597⟩,⟨⟨(R Z601 u5 5),Z3658,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4080,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2755⟩,⟨⟨Z777,Z3835,Z777,Z777⟩,Z1491,(R (R Z2219 u105 105) u123 123),(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3952,Z1043,Z1043⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨(R Z1212 u84 84),Z4025,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u112 Z2045 112),Z2779⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2253,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u125 (R u121 Z3136 121) 125),Z35,Z35⟩,⟨(R Z897 u84 84),Z3904,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u63 Z1549 63),(R u125 Z2312 125)⟩,⟨⟨(R u1 Z373 1),Z3408,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3577,Z527,Z527⟩,⟨(R Z1293 u58 58),Z4048,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1425 u84 84),Z4125,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R Z2140 u58 58),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3204,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u84 84),Z3920,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1587,(R u112 Z2358 112)⟩,⟨⟨Z434,Z3445,Z434,Z434⟩,⟨(R u7 Z1127 7),(R Z3992 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R Z2566 u58 58)⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,⟨Z1336,Z4066,Z1336,Z1336⟩,(R u7 Z1962 7),Z2710⟩,⟨⟨(R u71 Z727 71),Z3801,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u125 Z1469 125),Z4151,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2183,Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 (R Z3290 u48 48) 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1008,Z3940,Z1008,Z1008⟩,Z1625,(R u63 Z2394 63)⟩,⟨⟨Z469,Z3501,Z469,Z469⟩,⟨Z1164,Z4010,Z1164,Z1164⟩,Z1821,(R Z2615 u59 59)⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,⟨Z1376,Z4085,Z1376,Z1376⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z786,Z3841,Z786,Z786⟩,Z1502,Z2225,(R u64 Z2874 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),(R Z3956 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1661,(R u112 Z2465 112)⟩,⟨⟨Z500,Z3539,Z500,Z500⟩,⟨(R u57 Z1226 57),Z4029,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2650⟩,⟨⟨(R u6 Z650 6),Z3715,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,(R Z4104 u100 100),Z1392,Z1392⟩,(R u57 Z2070 57),Z2783⟩,⟨⟨Z849,Z3881,Z849,Z849⟩,Z1525,(R u112 Z2261 112),(R Z2910 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
