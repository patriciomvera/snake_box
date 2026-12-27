import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2398879 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826438324271) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 3359079) (lf 15369281699) (lf 15369281699)) (node (lf 68723570810925) (lf 14630568026) (lf 68723570810925) (lf 68723570810925)) (lf 14698586323)) (node (node (lf 1695903) (lf 140754200477928) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 12885991488) (lf 7315234859) (lf 7315234859)) (lf 9371810785588483047582) (lf 122610379350171)) (node (node (lf 711652314142883974) (lf 3293443) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 12214255633) (lf 3959840803) (lf 3959840803)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 1302559) (lf 3359031) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 125356540198966) (lf 66524816023577) (lf 66524816023577)) (lf 6241787981) (lf 130307900334251))) (node (node (node (lf 1089541) (lf 1657386792662171728) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 3441009) (lf 12282290339) (lf 12282290339)) (node (lf 139101174472861) (lf 136354743648356) (lf 139101174472861) (lf 139101174472861)) (lf 121510330671253)) (node (node (lf 1812127763) (lf 140754468831452) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 16107044869) (lf 15906349229) (lf 15906349229)) (lf 141300197744817) (lf 68725718605909)) (node (node (lf 720660063086346376) (lf 3162383) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33538661834773) (lf 15301640209) (lf 33538661834773) (lf 33538661834773)) (lf 113812943986883) (lf 1603340847750594628)) (node (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (node (lf 16711622837) (lf 131953878499386) (lf 16711622837) (lf 16711622837)) (lf 5436465227) (lf 59930565189709))) (node (node (node (lf 1368199) (lf 141303419347153) (lf 1368199) (lf 1368199)) (node (lf 15637881009) (lf 3187075) (lf 15637881009) (lf 15637881009)) (node (lf 69823350956087) (lf 139654620758136) (lf 69823350956087) (lf 69823350956087)) (lf 8120885333)) (node (node (lf 29138736029715) (lf 141304358887615) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 4765294659) (lf 1135028616763703500)) (node (node (lf 102814874558611) (lf 3195163) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 10201251864) (lf 846776247694688404) (lf 846776247694688404)) (lf 1044949476249747652) (lf 61029808365639)) (node (node (lf 725166411895472272) (lf 3342663) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11584834534455803985946) (lf 116561655005256) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14966972619) (lf 132507057873069))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372719) (lf 8120770585)) (node (node (lf 117110136348821) (lf 141304358904001) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 835591) (lf 12953460911) (lf 12953460911)) (lf 8338874188302428700867) (lf 69825364451359)) (node (node (lf 6241394717) (lf 3162411) (lf 6241394717) (lf 6241394717)) (node (lf 7010591510958326464662) (lf 119858847760436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 120410282221763) (lf 16712081641)) (node (node (lf 11476967587) (lf 3490135) (lf 11476967587) (lf 11476967587)) (node (lf 846779546229620890) (lf 128657088397396) (lf 846779546229620890) (lf 846779546229620890)) (lf 132505178579145) (lf 9298240007368015970476)))) (node (node (node (node (lf 548899) (lf 132507192090831) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 3506535) (lf 12148121765) (lf 12148121765)) (node (lf 106115557187757) (lf 138553095848026) (lf 106115557187757) (lf 106115557187757)) (lf 14698569875)) (node (node (lf 270353) (lf 1153058410315186360) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 14228168788) (lf 4094009381) (lf 4094009381)) (lf 35738356228145) (lf 122610245066907)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 12885426193) (lf 12148170915) (lf 12148170915)) (lf 8412634141899923931268) (lf 7181492323)) (node (node (lf 6375612447) (lf 3506487) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (lf 14027432139) (lf 131407411765419))) (node (node (node (lf 565253) (lf 1657386792661942320) (lf 565253) (lf 565253)) (node (lf 11879637157) (lf 3391859) (lf 11879637157) (lf 11879637157)) (node (lf 9298023808194401697964) (lf 16107044966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 990909030104334484)) (node (node (lf 82814444134824463330082835) (lf 1153060608667254972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 16912449541) (lf 3288719399) (lf 3288719399)) (lf 141300197728441) (lf 68725987057741)) (node (node (lf 828750302635262088) (lf 3293455) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782356) (lf 16643981329) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1646665) (lf 1603340847750348836)) (node (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 109964048269376) (lf 136902151184537) (lf 136902151184537)) (lf 5302214727) (lf 68727060930661))) (node (node (node (lf 7379382255801213173892) (lf 141303419117745) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 3416479) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 34638576148511) (lf 6510272537)) (node (node (lf 46732801187861) (lf 140204310257855) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 13422362631) (lf 12819226791) (lf 12819226791)) (lf 5033746499) (lf 1135028616360984732)) (node (node (lf 120407194820755) (lf 3359007) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 10201382936) (lf 34638441930775) (lf 34638441930775)) (lf 1044949476249747592) (lf 1612349146651181094)) (node (node (lf 1335331) (lf 3293515) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 125357748158536) (lf 105016045559979) (lf 105016045559979)) (lf 16040845519) (lf 139104127639757))) (node (node (node (lf 385041) (lf 1728691) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 1187845) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117023) (lf 51133398278219)) (node (node (lf 7822230220957885309060) (lf 141303956250817) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 16107044871) (lf 16174686381) (lf 16174686381)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 85837127663781805736280084) (lf 3309867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076653869361651826838) (lf 128654940913716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 129206509461699) (lf 1925227)) (node (node (lf 12013854883) (lf 3490139) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026781) (lf 139652204838996) (lf 35738222026781) (lf 35738222026781)) (lf 1080978823225868432) (lf 62129856929895)))) (node (node (node (node (lf 1597573) (lf 140203773485263) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 3441003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665309) (lf 15704342624) (lf 103916399665309) (lf 103916399665309)) (lf 5704933397)) (node (node (lf 1319057) (lf 208915598770236) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 11806208975238779568160) (lf 999920078253801626)) (node (node (lf 88520954929301) (lf 3211529) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 14227767313) (lf 12282388627) (lf 12282388627)) (lf 1630279) (lf 15772459235)) (node (node (lf 4228112407) (lf 3359035) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 14027432133) (lf 1071986469458493610))) (node (node (node (lf 1613957) (lf 132507192107217) (lf 1613957) (lf 1613957)) (node (lf 12416508041) (lf 3539315) (lf 12416508041) (lf 12416508041)) (node (lf 9298023808193998979228) (lf 131957099724906) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6376054807)) (node (node (lf 14161191059) (lf 210015244501054) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 139271) (lf 4228243499) (lf 4228243499)) (lf 141300197630113) (lf 105180088500219139439820828)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740181) (lf 17046683665) (lf 101716973740181) (lf 101716973740181)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 35736342732825) (lf 3490115) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399027) (lf 12885688384) (lf 34638710399027) (lf 34638710399027)) (lf 7449731143) (lf 68727060930605))) (node (node (node (lf 368645) (lf 9445818464107209818288) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 3539325) (lf 58827831877675) (lf 58827831877675)) (lf 69823216672815) (lf 6510256201)) (node (node (lf 99516071190675) (lf 1153061708849987774) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 704519) (lf 1450033) (lf 1450033)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947558) (lf 138548666662936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 6644080675) (lf 3211601) (lf 6644080675) (lf 6644080675)) (node (lf 103916399583387) (lf 136352864600136) (lf 103916399583387) (lf 103916399583387)) (lf 62128917192783) (lf 132507057823917))) (node (node (node (lf 647215) (lf 17114783927) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 10201636888) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866543) (lf 50033349713947)) (node (node (lf 47832447000599) (lf 1157564758855909568) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 16912449543) (lf 1466419) (lf 1466419)) (lf 97926090784102505085681668) (lf 139652943691934)) (node (node (lf 14832345243) (lf 3244337) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (lf 1053955576194228418) (lf 59930565173291)) (node (node (lf 8338730055520019054755) (lf 3408225) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 835670) (lf 68723570860085) (lf 68723570860085)) (lf 5704933443) (lf 62129856897103)))) (node (node (node (node (lf 1335443) (lf 1080995317913600174) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 3342701) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138605) (lf 17046683744) (lf 106115557138605) (lf 106115557138605)) (lf 12544200348022960848916)) (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 15301910628) (lf 12685025453) (lf 12685025453)) (lf 106115691421881) (lf 53332555817045)) (node (node (lf 101715094462601) (lf 3244301) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 14630469649) (lf 1482805) (lf 1482805)) (lf 56630687899719) (lf 15772442787)) (node (node (lf 10805829783) (lf 3277117) (lf 10805829783) (lf 10805829783)) (node (lf 12953526453) (lf 12483035194) (lf 12953526453) (lf 12953526453)) (lf 15906480325) (lf 62129722712165))) (node (node (node (lf 319495) (lf 141303419363537) (lf 319495) (lf 319495)) (node (lf 15637815461) (lf 3424633) (lf 15637815461) (lf 15637815461)) (node (lf 35738356244511) (lf 136355548954736) (lf 35738356244511) (lf 35738356244511)) (lf 47834326425623)) (node (node (lf 12013756563) (lf 141304358953199) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 102264782405656) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035269) (lf 1062977070778040484)) (node (node (lf 88521357631641) (lf 3293509) (lf 88521357631641) (lf 88521357631641)) (node (lf 32439015923739) (lf 131954281152576) (lf 32439015923739) (lf 32439015923739)) (lf 14027448519) (lf 110016824868412175078228012))) (node (node (node (lf 1286277) (lf 811059) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 3441023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691405495) (lf 8120868889)) (node (node (lf 117110136283283) (lf 141304359002353) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 786439) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14161600707) (lf 69825498701855)) (node (node (lf 1946378261) (lf 3162407) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 105565196386356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 3422904355) (lf 3424597) (lf 3422904355) (lf 3422904355)) (node (lf 102816351084699) (lf 119860995244116) (lf 102816351084699) (lf 102816351084699)) (lf 101553901283135817486237712) (lf 139104127590573))) (node (node (node (lf 1302663) (lf 141303956300009) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 12214902838) (lf 1417261) (lf 1417261)) (lf 7084410014100092207262) (lf 12765561280206010400794)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 10200743953) (lf 3557187603) (lf 3557187603)) (lf 117111747289283) (lf 6510321745)) (node (node (lf 12684861589) (lf 3424565) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136281) (lf 116560447045686) (lf 66524279136281) (lf 66524279136281)) (lf 5167996997) (lf 13355929156955920744490)) (node (node (lf 10773132750418740527108) (lf 3391845) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221977629) (lf 16912449622) (lf 35738221977629) (lf 35738221977629)) (lf 5839151123) (lf 69826438324327))))) (node (node (node (node (node (lf 155655) (lf 69826438291535) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 3408231) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810909) (lf 128657491050586) (lf 68723570810909) (lf 68723570810909)) (lf 14295916739)) (node (node (lf 1695919) (lf 1153058410315186360) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 13422362629) (lf 3288703013) (lf 3288703013)) (lf 9371806279240076607646) (lf 121510733439179)) (node (node (lf 819738705199775878) (lf 3326211) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959840787) (lf 12215001142) (lf 3959840787) (lf 3959840787)) (lf 125908377215173) (lf 7181475939)) (node (node (lf 2214846491) (lf 3408183) (lf 2214846491) (lf 2214846491)) (node (lf 11511308769138242404376) (lf 12214648886) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 6241755205) (lf 130307900137643))) (node (node (node (lf 73733) (lf 1657386792662171696) (lf 73733) (lf 73733)) (node (lf 12282355879) (lf 3457393) (lf 12282355879) (lf 12282355879)) (node (lf 139100905971885) (lf 138553766936676) (lf 139100905971885) (lf 139100905971885)) (lf 120960574963908)) (node (node (lf 5570224147) (lf 140754468831420) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 16107217008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 828750302635278484) (lf 3211535) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538930286629) (lf 835601) (lf 33538930286629) (lf 33538930286629)) (lf 109964519030918) (lf 1603340847750594596)) (node (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 136351925076026) (lf 136901614280857) (lf 136901614280857)) (lf 5436465223) (lf 59930565189677))) (node (node (node (lf 1630343) (lf 141303419347121) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 3219847) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 69823350956079) (lf 139654889193596) (lf 69823350956079) (lf 69823350956079)) (lf 5839167513)) (node (node (lf 46732801122323) (lf 141304358756543) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 5033730115) (lf 995415378645057692)) (node (node (lf 120407060603027) (lf 3244315) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 119856968712216) (lf 846777897163456660) (lf 846777897163456660)) (lf 936859236700815496) (lf 61029808365607)) (node (node (lf 864779649745649808) (lf 3408201) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11584825526706189451290) (lf 13422477384) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040714443) (lf 139104127639781))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 1089543) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372703) (lf 1794139)) (node (node (lf 6641530511650192507012) (lf 141304224751857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 1106022) (lf 16174686383) (lf 16174686383)) (lf 1613893) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361651925158) (lf 12080382004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129206375243971) (lf 16175145161)) (node (node (lf 12013838499) (lf 3359067) (lf 12013838499) (lf 12013838499)) (node (lf 855786745484361882) (lf 131955623329876) (lf 855786745484361882) (lf 855786745484361882)) (lf 941365585509941392) (lf 9298226494919463764140)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192090799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369347237) (lf 3539303) (lf 15369347237) (lf 15369347237)) (node (lf 106115557187741) (lf 139652607492186) (lf 106115557187741) (lf 106115557187741)) (lf 981901281160872082)) (node (node (lf 401425) (lf 140754200363192) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 704517) (lf 7315234853) (lf 7315234853)) (lf 35738356228129) (lf 122610245001371)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 12886089792) (lf 12148170899) (lf 12148170899)) (lf 8412670170696942895236) (lf 6913024067)) (node (node (lf 2080595991) (lf 3522871) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (lf 13758980293) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 1657386792527724592) (lf 1122437) (lf 1122437)) (node (lf 15637733541) (lf 3424627) (lf 15637733541) (lf 15637733541)) (node (lf 9298023808194401697948) (lf 16643981414) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 120960574849172)) (node (node (lf 10134659219) (lf 2089087) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 16912523388) (lf 4228259887) (lf 4228259887)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 1269787) (lf 3326223) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 16644186232) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622809) (lf 116561118134336) (lf 16711622809) (lf 16711622809)) (lf 6375989323) (lf 62129722662989))) (node (node (node (lf 237585) (lf 9445818464107210014928) (lf 237585) (lf 237585)) (node (lf 1044936280432230536) (lf 3441021) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 69823216705591) (lf 8120885321)) (node (node (lf 83417800140907063963435012) (lf 140203773386943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 13422878792) (lf 16040452263) (lf 16040452263)) (lf 5570617411) (lf 1826911)) (node (node (lf 120409073901723) (lf 3277089) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 128653061865496) (lf 31339772698647) (lf 31339772698647)) (lf 1044949476249731208) (lf 13208364209366475784230)) (node (node (lf 2617548835) (lf 3342667) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 13422608456) (lf 105016045559963) (lf 105016045559963)) (lf 8781650092566125297862) (lf 139104127639725))) (node (node (node (lf 647185) (lf 135255098540210) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 1089553) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309487) (lf 51133398278171)) (node (node (lf 1237015) (lf 1157564759124410608) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 16107233392) (lf 132504104607917) (lf 132504104607917)) (lf 55530505183301) (lf 139652943790286)) (node (node (lf 10805813403) (lf 3326251) (lf 10805813403) (lf 10805813403)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129207314800843) (lf 61030211084363)) (node (node (lf 15235080355) (lf 3277149) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311931) (lf 14630469718) (lf 68723839311931) (lf 68723839311931)) (lf 1728595) (lf 69826572574827)))) (node (node (node (node (lf 1204359) (lf 140203773485231) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 16107044960) (lf 139100906021045) (lf 139100906021045)) (lf 51132995624981)) (node (node (lf 1450129) (lf 208915598639164) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 786437) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779502624) (lf 990912328639266970)) (node (node (lf 84122774184073) (lf 3227913) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 43435608825923) (lf 15369789635)) (node (node (lf 6375858207) (lf 3391803) (lf 6375858207) (lf 6375858207)) (node (lf 12416639129) (lf 116560715481146) (lf 12416639129) (lf 12416639129)) (lf 14832771277) (lf 1062978719843958954))) (node (node (node (lf 1105927) (lf 132507192107185) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 3252619) (lf 15637880999) (lf 15637880999)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (lf 5839052823)) (node (node (lf 10403111059) (lf 1720444884026638398) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1105937) (lf 7449468971) (lf 7449468971)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995733) (lf 17046839422) (lf 103915996995733) (lf 103915996995733)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 53330676293661) (lf 3178821) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638710399003) (lf 125357211287616) (lf 34638710399003) (lf 34638710399003)) (lf 7449862223) (lf 68726792429645))) (node (node (node (lf 368669) (lf 9445818464106941382832) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 3359103) (lf 58827026554915) (lf 58827026554915)) (lf 69823216672799) (lf 8120967253)) (node (node (lf 117108257235091) (lf 1153061708313116862) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446959) (lf 1106006) (lf 62126769446959) (lf 62126769446959)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3227941) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579666835947542) (lf 139648178307096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 58829979639883) (lf 136905372803301)) (node (node (lf 2886000675) (lf 3342673) (lf 2886000675) (lf 2886000675)) (node (lf 105015911276715) (lf 138551887888456) (lf 105015911276715) (lf 105015911276715)) (lf 62128917192781) (lf 139104396091597))) (node (node (node (lf 9961593105864873607174) (lf 139654621749430) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 12080021509) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 12765570287955625001034)) (node (node (lf 47832446984211) (lf 1157563659344281792) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 16912539772) (lf 3691421747) (lf 3691421747)) (lf 112713432342723) (lf 53332690051153)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (node (lf 66524279136309) (lf 102266795671606) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173398212802) (lf 59930564976683)) (node (node (lf 1351717) (lf 3490145) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 15704342614) (lf 68723570860077) (lf 68723570860077)) (lf 5704933395) (lf 62129856897071)))) (node (node (node (node (lf 1597587) (lf 1144046262788145326) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 3285391) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557138589) (lf 15301656676) (lf 106115557138589) (lf 106115557138589)) (lf 121510330785989)) (node (node (lf 1812111379) (lf 141304224653533) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 835589) (lf 15906250925) (lf 15906250925)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 101715631349909) (lf 3260685) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538930286643) (lf 14630920282) (lf 33538930286643) (lf 33538930286643)) (lf 56630687883331) (lf 1053967672365564066)) (node (node (lf 12819112095) (lf 3277119) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 125356808634426) (lf 106115288703129) (lf 106115288703129)) (lf 15906611405) (lf 68727060930667))) (node (node (node (lf 581639) (lf 141303419347177) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 3449251) (lf 12416491657) (lf 12416491657)) (node (lf 69823350956091) (lf 138554572243056) (lf 69823350956091) (lf 69823350956091)) (lf 12617996332616565440534)) (node (node (lf 14161240211) (lf 141304358953183) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 12080701492) (lf 11879702699) (lf 11879702699)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 87421711769747) (lf 3277079) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571364) (lf 105563317338136) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912455598217) (lf 1044961022799544484)) (node (node (lf 106113677910173) (lf 3342661) (lf 106113677910173) (lf 106113677910173)) (node (lf 94902964506261946789871642) (lf 136352327729216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14966989007) (lf 132507057873125))) (node (node (node (lf 1417349) (lf 679987) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 3473791) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691405487) (lf 8120967241)) (node (node (lf 99516339658901) (lf 141304359002305) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 1106016) (lf 11879702701) (lf 11879702701)) (lf 15235342531) (lf 52232909938767)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091735) (lf 109963242962996) (lf 105015777091735) (lf 105015777091735)) (lf 113813212455107) (lf 16712016101)) (node (node (lf 6644129827) (lf 3408215) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844221098) (lf 14227865684) (lf 855787295844221098) (lf 855787295844221098)) (lf 114912858317001) (lf 9298240007368016167116))) (node (node (node (lf 1433735) (lf 141303956299961) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 12482723845) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548590) (lf 12765570287405265141786)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 10201735192) (lf 3959873587) (lf 3959873587)) (lf 125907840311491) (lf 6510321697)) (node (node (lf 14832345237) (lf 3473717) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 12214517814) (lf 35737953542169) (lf 35737953542169)) (lf 6241755211) (lf 13355938164155175485482)) (node (node (lf 10773348923200854310916) (lf 3424613) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723839311925) (lf 17046683734) (lf 68723839311925) (lf 68723839311925)) (lf 6107586627) (lf 61030076833871))))) (node (node (node (node (node (lf 286727) (lf 69826438291503) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 3424615) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899919622172) (lf 131956025983066) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14295916691)) (node (node (lf 927837191354318982) (lf 140754200477880) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 13422862408) (lf 4094042157) (lf 4094042157)) (lf 1581121) (lf 121510733373595)) (node (node (lf 819742003801809030) (lf 3350935) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12282405043) (lf 12482723857) (lf 12282405043) (lf 12282405043)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 2214846487) (lf 3424567) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (lf 7315497029) (lf 131407411962059))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 3482023) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100905971869) (lf 139653278580836) (lf 139100905971869) (lf 139100905971869)) (lf 120960574963860)) (node (node (lf 3422773267) (lf 140754468700348) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 16643981317) (lf 1433647) (lf 1433647)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 828746454143238280) (lf 3244303) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661720085) (lf 15704342545) (lf 33538661720085) (lf 33538661720085)) (lf 113263121064070) (lf 1603336999258325028)) (node (node (lf 12819095703) (lf 3440961) (lf 12819095703) (lf 12819095703)) (node (lf 12953526425) (lf 138550948364346) (lf 12953526425) (lf 12953526425)) (lf 6376005711) (lf 68726792478797))) (node (node (node (lf 9740205138888510980100) (lf 141303419314385) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230564) (lf 3375485) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 69823350956063) (lf 6510272585)) (node (node (lf 29139004497941) (lf 140204310388959) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 12885426183) (lf 12819226795) (lf 12819226795)) (lf 5570601027) (lf 1135028616763703452)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 10201333784) (lf 1499191) (lf 1499191)) (lf 8560226109437932765320) (lf 56631493189671)) (node (node (lf 864779649745617040) (lf 3162443) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11584834533905444192282) (lf 119860189937736) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14966972615) (lf 130307900350669))) (node (node (node (lf 918828892453732484) (lf 1859795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 1106053) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117047) (lf 52233044189259)) (node (node (lf 7822122132367603810436) (lf 141304224751809) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 15704342535) (lf 132504104607919) (lf 132504104607919)) (lf 55530236715075) (lf 69825364418591)) (node (node (lf 6241361941) (lf 3244331) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361651925142) (lf 125356405981236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 129207314784459) (lf 16712016073)) (node (node (lf 15235063971) (lf 3391835) (lf 15235063971) (lf 15235063971)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (lf 1080978823360118928) (lf 9298240007367613317292)))) (node (node (node (node (lf 1204357) (lf 140203907735759) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 3359083) (lf 15369412773) (lf 15369412773)) (node (lf 139101174472891) (lf 15301640288) (lf 139101174472891) (lf 139101174472891)) (lf 1744981)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 1089622) (lf 7315365933) (lf 7315365933)) (lf 35738222010417) (lf 999920078253867210)) (node (node (lf 3825410069) (lf 3547567) (lf 3825410069) (lf 3825410069)) (node (lf 12550856883) (lf 13422362641) (lf 12550856883) (lf 12550856883)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 4228112411) (lf 3211577) (lf 4228112411) (lf 4228112411)) (node (lf 12953526455) (lf 139650191573046) (lf 12953526455) (lf 12953526455)) (lf 14832738507) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 132507192107241) (lf 1220741) (lf 1220741)) (node (lf 12416589991) (lf 3473779) (lf 12416589991) (lf 12416589991)) (node (lf 9298023808194401632412) (lf 16912449638) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 5839151127)) (node (node (lf 10403094675) (lf 210015244632158) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 17046683653) (lf 7449485359) (lf 7449485359)) (lf 141300197728433) (lf 68725718556749)) (node (node (lf 32437673631771) (lf 3391763) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 16912449553) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436416071) (lf 128108474425509)) (node (node (lf 1318945) (lf 3424579) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433594008) (lf 12885606464) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7449731147) (lf 62129722662957))) (node (node (node (lf 368657) (lf 9445818464107210014896) (lf 368657) (lf 368657)) (node (lf 1044936280432214152) (lf 3473789) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 69823216705583) (lf 5839069209)) (node (node (lf 83418980732527781374738436) (lf 1153061708850118878) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 14227767303) (lf 16040583343) (lf 16040583343)) (lf 6644392003) (lf 53332690034775)) (node (node (lf 120409073868947) (lf 3391779) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 131951596797976) (lf 34638307680295) (lf 34638307680295)) (lf 1663051) (lf 1612345298024710182)) (node (node (lf 2885984291) (lf 3408207) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648939) (lf 128656283091016) (lf 103916399648939) (lf 103916399648939)) (lf 1712209) (lf 139104396091621))) (node (node (node (lf 253959) (lf 17114800375) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 1187973) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309471) (lf 51133398212635)) (node (node (lf 30238247673875) (lf 1157564759124410560) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174817457) (lf 16643981319) (lf 16174817457) (lf 16174817457)) (lf 55531042054213) (lf 122610177917086)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 12013887651) (lf 3318163) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504365) (lf 786518) (lf 33539064504365) (lf 33539064504365)) (lf 5839167571) (lf 62129856929839)))) (node (node (node (node (lf 1335431) (lf 1144046262788374734) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 3539307) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021037) (lf 16643981408) (lf 139100906021037) (lf 139100906021037)) (lf 6241820741)) (node (node (lf 1712273) (lf 1711436585126035516) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 1089632) (lf 15906218155) (lf 15906218155)) (lf 11806208975238511067168) (lf 999919527894007962)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824083) (lf 704529) (lf 12550824083) (lf 12550824083)) (lf 56629748359235) (lf 15369789603)) (node (node (lf 86441664369572614550798358) (lf 3440955) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622839) (lf 12482953274) (lf 16711622839) (lf 16711622839)) (lf 15906513101) (lf 1071985919098699946))) (node (node (node (lf 73735) (lf 141303419363561) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 3375481) (lf 12416589989) (lf 12416589989)) (node (lf 35738356244535) (lf 138554169589866) (lf 35738356244535) (lf 35738356244535)) (lf 52232641470535)) (node (node (lf 12013723795) (lf 1720444884026638398) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 98966247473176) (lf 99517816152213) (lf 99517816152213)) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 53330676293657) (lf 3195205) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064422427) (lf 12885737536) (lf 33539064422427) (lf 33539064422427)) (lf 100949364644900102929465414) (lf 68726792429613))) (node (node (node (lf 630829) (lf 9445818463007429755056) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 3383707) (lf 58827831894059) (lf 58827831894059)) (lf 96111964126363120197550110) (lf 6510256153)) (node (node (lf 99516339626131) (lf 1148553160883421374) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 14630469639) (lf 62126769446957) (lf 62126769446957)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 981886983952621714) (lf 3309861) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437233557518980268054) (lf 100067638165556) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 58829979607107) (lf 132506789388489)) (node (node (lf 3422871587) (lf 3227987) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276699) (lf 139651399532616) (lf 105015911276699) (lf 105015911276699)) (lf 62128917192777) (lf 139104396091565))) (node (node (node (lf 1302673) (lf 2039929) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 12080685108) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833775) (lf 12765570287955625000986)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 17046683655) (lf 3959857203) (lf 3959857203)) (lf 117111478853827) (lf 6510338129)) (node (node (lf 12684894365) (lf 3375413) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 13355938164705535475786)) (node (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 16107044950) (lf 68723570860061) (lf 68723570860061)) (lf 6107619411) (lf 69826572574799)))) (node (node (node (node (lf 1597603) (lf 1144045712696787118) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 3375473) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139101174472885) (lf 128658162139236) (lf 139101174472885) (lf 139101174472885)) (lf 121510330785941)) (node (node (lf 3422724115) (lf 141304224653501) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 1089638) (lf 12684992677) (lf 12684992677)) (lf 141300197744829) (lf 68725987057755)) (node (node (lf 101715094446217) (lf 3293453) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579237) (lf 786449) (lf 31339638579237) (lf 31339638579237)) (lf 56630687948871) (lf 1876069)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 12483084346) (lf 136902151184565) (lf 136902151184565)) (lf 8707854109071898132676) (lf 62129722712109))) (node (node (node (lf 1122439) (lf 132507057856721) (lf 1122439) (lf 1122439)) (node (lf 15637880997) (lf 3473785) (lf 15637880997) (lf 15637880997)) (node (lf 35738356211759) (lf 139654083887216) (lf 35738356211759) (lf 35738356211759)) (lf 6510272597)) (node (node (lf 7748434236364146507923) (lf 141304358953151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 109961363914776) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595131529) (lf 1062975421309026468)) (node (node (lf 106113677910169) (lf 3211591) (lf 106113677910169) (lf 106113677910169)) (node (lf 11584834534455804051498) (lf 138551351017536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040730831) (lf 139104396091627))) (node (node (node (lf 1679493) (lf 203416228479026) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 3506559) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691405471) (lf 6510157849)) (node (node (lf 117108525703317) (lf 141304358969585) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 15301640199) (lf 106114751783085) (lf 106114751783085)) (lf 14161633475) (lf 69825364451415)) (node (node (lf 6241361947) (lf 3227943) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 15638241481)) (node (node (lf 87650737709102135901454371) (lf 3424599) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 855787295844221082) (lf 125358553464916) (lf 855787295844221082) (lf 855787295844221082)) (lf 132505178595533) (lf 9298240007368016167084))) (node (node (node (lf 1695879) (lf 136905775456441) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 12483338298) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548574) (lf 122610379350227)) (node (node (lf 100615985504407) (lf 3227907) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405347) (lf 12080021521) (lf 3691405347) (lf 3691405347)) (lf 125908377182403) (lf 12986944728738600452128)) (node (node (lf 14832607389) (lf 3506485) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 119858981978166) (lf 66524816023605) (lf 66524816023605)) (lf 7315497035) (lf 131407546245323)) (node (node (lf 11611185315) (lf 3457381) (lf 11611185315) (lf 11611185315)) (node (lf 68723839311917) (lf 14630518874) (lf 68723839311917) (lf 68723839311917)) (lf 6107586579) (lf 61030076833839))))) (node (node (node (node (node (lf 286739) (lf 140203907735787) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 3457383) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 136354072559706) (lf 106115557187765) (lf 106115557187765)) (lf 14698569923)) (node (node (lf 139273) (lf 136905708339384) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 14227767301) (lf 7315267629) (lf 7315267629)) (lf 35738356260913) (lf 122610245066955)) (node (node (lf 819742003734659206) (lf 3416479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550840499) (lf 12483436602) (lf 12550840499) (lf 12550840499)) (lf 7822338331541218279556) (lf 6778806307)) (node (node (lf 4228128799) (lf 3473719) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (lf 7315628109) (lf 131407411962027))) (node (node (node (lf 303109) (lf 13577312605488510795824) (lf 303109) (lf 303109)) (node (lf 819750800901554310) (lf 3359091) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7084401006900703232156) (lf 15704342630) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 117112082825364)) (node (node (lf 5570256915) (lf 139104060407996) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 16644087928) (lf 3288719403) (lf 3288719403)) (lf 106115557171361) (lf 68725987057749)) (node (node (lf 828750302635278472) (lf 3260687) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 16107044881) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113263053914246) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3473729) (lf 14966579351) (lf 14966579351)) (node (lf 16711688377) (lf 139650460008506) (lf 16711688377) (lf 16711688377)) (lf 7449747535) (lf 68726792478765))) (node (node (node (lf 13490135177) (lf 141303419314353) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 3391869) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 34638576148527) (lf 8120967255)) (node (node (lf 46732801155093) (lf 140204310388927) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 12886007872) (lf 16040452267) (lf 16040452267)) (lf 6644342851) (lf 1135028616763637916)) (node (node (lf 102815008776339) (lf 3440925) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772796967) (lf 125354526933016) (lf 31339772796967) (lf 31339772796967)) (lf 1044945627757707400) (lf 1612349146651181126)) (node (node (lf 864779649611399312) (lf 3244363) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 105016045559987) (lf 13422559304) (lf 105016045559987) (lf 105016045559987)) (lf 16040714439) (lf 130307900350637))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 139269) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117039) (lf 52233044189211)) (node (node (lf 7822230220957683957892) (lf 141304224686273) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 15704580202) (lf 12953460909) (lf 12953460909)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 6241624093) (lf 3260715) (lf 6241624093) (lf 6241624093)) (node (lf 9076626847213796245654) (lf 12080431156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 120410416439491) (lf 1117024664621449416)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026805) (lf 138552693194836) (lf 35738222026805) (lf 35738222026805)) (lf 1080978823360086160) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 140203907735727) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3391851) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 835680) (lf 103916399665325) (lf 103916399665325)) (lf 5704933445)) (node (node (lf 1187977) (lf 208915598770268) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 11806208975238779568176) (lf 999920078253867162)) (node (node (lf 84626873552489231146975240) (lf 3383707) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282388643) (lf 13422960712) (lf 12282388643) (lf 12282388643)) (lf 8412670172896167501956) (lf 7181459523)) (node (node (lf 6375596059) (lf 3277113) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 15906480331) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 141303419363565) (lf 1351813) (lf 1351813)) (node (lf 15637815463) (lf 3506547) (lf 15637815463) (lf 15637815463)) (node (lf 9298010295745849426076) (lf 17046683750) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6376054855)) (node (node (lf 12013707411) (lf 210015244632126) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 141300197728417) (lf 68725718556701)) (node (node (lf 50029859676187) (lf 3178773) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608667668) (lf 16912621692) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436416069) (lf 130307497681093)) (node (node (lf 53330676293663) (lf 3457347) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (lf 6375989319) (lf 68727060930637))) (node (node (node (lf 630801) (lf 8892402629997261095088) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 69823216705567) (lf 8120885273)) (node (node (lf 86321931657363) (lf 1153061708850118846) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 14228185172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97322144410151951708749891) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 3424547) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 136349643374616) (lf 34638307581975) (lf 34638307581975)) (lf 50032947060803) (lf 1612349146650951718)) (node (node (lf 3422855203) (lf 3178833) (lf 3422855203) (lf 3422855203)) (node (lf 103916399648923) (lf 131954818023496) (lf 103916399648923) (lf 103916399648923)) (lf 62127843434569) (lf 132507057823949))) (node (node (node (lf 385055) (lf 16712130743) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 10200743941) (lf 129205167055019) (lf 129205167055019)) (lf 140200551866551) (lf 52232909905995)) (node (node (lf 30238650343447) (lf 1157564759124345024) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 16644104312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 55531042086981) (lf 139652943790238)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (lf 981897982156300482) (lf 59930565173323)) (node (node (lf 15235113123) (lf 3375457) (lf 15235113123) (lf 15235113123)) (node (lf 33539064504349) (lf 15301640278) (lf 33539064504349) (lf 33539064504349)) (lf 6107603027) (lf 69826572574823)))) (node (node (node (node (lf 1597575) (lf 1144046262788374702) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 3309933) (lf 56628540137507) (lf 56628540137507)) (node (lf 139100906021021) (lf 16912449632) (lf 139100906021021) (lf 139100906021021)) (lf 6241820693)) (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 11806208974138999439392) (lf 1810525)) (node (node (lf 101715631349911) (lf 3195149) (lf 101715631349911) (lf 101715631349911)) (node (lf 6863008549520194945170) (lf 1187926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 56630151028807) (lf 15772442819)) (node (node (lf 10805829787) (lf 3522875) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (lf 14832738501) (lf 1941613))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 3408249) (lf 11879620745) (lf 11879620745)) (node (lf 35738356244527) (lf 139653681234026) (lf 35738356244527) (lf 35738356244527)) (lf 52232641470487)) (node (node (lf 14161207443) (lf 1720444884026638398) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 100065759117336) (lf 103916265447573) (lf 103916265447573)) (lf 114912455614601) (lf 1062977070778040516)) (node (node (lf 87045020344130017658339344) (lf 3227973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638576115739) (lf 128655746220096) (lf 34638576115739) (lf 34638576115739)) (lf 14027448523) (lf 110016382146554406048989228))) (node (node (node (lf 9887797121271134814212) (lf 811091) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 3408255) (lf 58827831861283) (lf 58827831861283)) (lf 96114251522628260181950494) (lf 8120868937)) (node (node (lf 117108525670547) (lf 141304359002361) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 14630838362) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 1286173) (lf 3326245) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 102266661453876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12175256455500821782594) (lf 16175145189)) (node (node (lf 6644097059) (lf 3342675) (lf 6644097059) (lf 6644097059)) (node (lf 105015911211163) (lf 14227783764) (lf 105015911211163) (lf 105015911211163)) (lf 101553310987325458780586000) (lf 139104127590605))) (node (node (node (lf 1695889) (lf 25233924152) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 12214255621) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833759) (lf 12765570287955624935450)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 17046757502) (lf 3557187619) (lf 3557187619)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 14832378013) (lf 3391797) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023607) (lf 109963377180726) (lf 66524816023607) (lf 66524816023607)) (lf 5436448843) (lf 13355938164705535475754)) (node (node (lf 55528894341157) (lf 3375461) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977645) (lf 16643981398) (lf 35738221977645) (lf 35738221977645)) (lf 5839151171) (lf 69826572574767)))) (node (node (node (node (lf 873787397950718084) (lf 1974385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 3408241) (lf 11745419427) (lf 11745419427)) (node (lf 139101174472877) (lf 131956697071716) (lf 139101174472877) (lf 139101174472877)) (lf 117112149942421)) (node (node (lf 5570207763) (lf 141304224522429) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 15704563818) (lf 15906218149) (lf 15906218149)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 3326221) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 1187936) (lf 33538661834789) (lf 33538661834789)) (lf 98530627489893313900199942) (lf 59930162520101)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 12416622745) (lf 128655343566906) (lf 12416622745) (lf 12416622745)) (lf 1695823) (lf 68726792478821))) (node (node (node (lf 1237127) (lf 132507057856689) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 3539321) (lf 15637717129) (lf 15637717129)) (node (lf 35738356211743) (lf 138555109113976) (lf 35738356211743) (lf 35738356211743)) (lf 5839167561)) (node (node (lf 1220629) (lf 141304358887647) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 1597507) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3162395) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 116558433779736) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 106113677893785) (lf 3227975) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455804051482) (lf 139650862661696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 13893198023) (lf 132507057873101))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 3539327) (lf 96218878664867) (lf 96218878664867)) (lf 140200686117051) (lf 8120967193)) (node (node (lf 117110136316053) (lf 141304358969537) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 15301927012) (lf 132503030849709) (lf 132503030849709)) (lf 15235375299) (lf 52232909938719)) (node (node (lf 2214830101) (lf 3309863) (lf 2214830101) (lf 2214830101)) (node (lf 135801968320663) (lf 12080300084) (lf 135801968320663) (lf 135801968320663)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 11208532131) (lf 3473751) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 14227914836) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178595529) (lf 8855504637150434525356))) (node (node (node (lf 1433759) (lf 141303956185273) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 12885426181) (lf 4094009387) (lf 4094009387)) (lf 9371810785588751483038) (lf 122610379350219)) (node (node (lf 100615985488019) (lf 3260675) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405331) (lf 12080783412) (lf 3691405331) (lf 3691405331)) (lf 117111747322053) (lf 1859683)) (node (node (lf 8117414157133615939732) (lf 3522869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 12214599734) (lf 66524279119897) (lf 66524279119897)) (lf 5436448837) (lf 131407546245291)) (node (node (lf 12148056227) (lf 3539301) (lf 12148056227) (lf 12148056227)) (node (lf 68723839311901) (lf 125358956118106) (lf 68723839311901) (lf 68723839311901)) (lf 102157552558725185994768402) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2398879 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29644848a05153618cc3a7434f86da03ac0148027004a008c6c6899b14fe239446f88e915262aa45568aa1069e29dc6aa8a7b05ea0fc4196897712f6241c48589c313fa36dc54185d50a6218cc545499b8eb61d943b08a9715362a0c5508da113f227ec4838909143e292c6408aa911ae2ab454987ef0baa20a4244899a9b9f33e44474d8d86da221a67ccd1d148929a66a0836d1b1a29bc5398dcf14d233e45454dcf94e62a946e78a8a9b7b2a0c38085191b42372c3a64db78eb236da6a0caa51a8237445398d8d14de009c01283ab1b7a21bc53b8a9b05e60cac4bd890b13fa222c6d0875b152d375e4038cda9b7b375c4424d41954a2a2c5498dd71ba229cc6ed8a7f11be23a45568aa10daa35046de4ddf9496223a6dec6d50c8a2a0c6de88869a83009c012886f14ee2a6c17987ef1a8136f63ac8a971b7a2a6a6eec90f14a6363a6edcdd70c8a2a0c6ed8a7710de37626edc6451506375c6e88a73004e0094179832b12ea243c5298dd5155a21b46ecc765110d375e6c683ab14dd375636a8dd3888222c24eeca3b13b937465458a931b1a29bc1d1863d0c8a2a1c5418a691ac9373e54986451aca2a0a67cca870c7a2a4a534c86314d2008406f8cf91b9b0cf469ac29d067d0d3e3ad899b152e2a6c1a787010fde34d46d04dcb99f627da4cdc75b152e2a6c6d087ef13fa22bc4858a5a924f01cc22a89271436266a6e4c85f041a1d5c39c4dc78e12371628c87469b871c4443545a78b4a169a697c3991a5d37061838407067524ae1cc82ed096524160398905125536fe1f883be9b7b1fbc6d08da9115936ee2fa86cd0ce936e6433878e9b6f2a6c6dacda1152d36ce1c588869b1b36345454db1829a0f8a6d7c7cf00c936b620e88a49b57200c4564da99a3a27da6d3c3fb065e36966cd88929b471e5c4484da18052009c6894d9f8a061cda6cec7d31af5366e63889789b331fbc6cbc7010e8d3656380874c9b271c043f787489aab11646aa4d91861a11bc1ee4d8f8daa22c26c6c6491525362e4d184969b1322b468e89ee9b0f0b240424d859afe268a6c1c619150d169e2d388ac9b030e744424d7f949225da6b5cd6b115935f652489f89af71f54032493d93ea24f2690c8770fde34826bcc75f110135de281873a9aeb1fe43a84d7389fe188a6b8c98114aa26826b7c909147124fe520893e9adb22bc6b5ca53121e28d443b4d69947228ec4d24d67921228e443b4d658eca34926b1c8b10b6622ba6b0c0730272248c4a0ca431281357e186840d07b935763d48cf69ab7347c4584d59921e294c4584d5788260f726aac30d06c9354e529890f143a208a6a8c50500c9353e437830507160d926a6c3eb1125352e42e897514aa289a6a4c56b0d29351e27c86229a8b1f640324d43874e220a6a0c32b12ea243c52988ac9a7f1af44504d3d9492291a69dc69d120e291c4494d39873a220a69bc45f190934d64fc87491a67241c5014d318da222c2697c2ed097934b64878a53115d34ae2b6869492ff24344bf4d29883e0192693c8e5110934961d088869a471c9465a897a9a4322bc68fca351a3b29545294d1b99f628d268cca391476288268bc69d1125345628b87469a271c04392495d94662572688c3911105264648789909a1f236c4504d0d804e00941954d0b87222212684c7c31145341e51d8a58937f28cc4df4d058e122172681c5110e8d332e66589769a030c14437838b06cd259e4a28a1b12cd33fe17a83f1064d33f638585f710b933ee52a8a0099f3218c43086250c4e0cf40be859700c933de380872299eb05f4363858d0b361e4a679c41900c933c62f7885c99ab163466a4cef85e6294c52c890f121225d44d0898506521244085835299db0a9c12c4ceb938a29044d94ce98e761ce42cc87d100c9339e39d87390b32141a672c2710f29338e38187990eed3386381879f0ee9337e5228cdd94aa283266dc86d11ba233266cc58f052a019266bc58f0d2533562c788a099a721a41e7868e99a31c544354ccf901a23644664ccd93f2332e5248a36999303d40798c78998f0d443a48cc5930e330e5128a06998307cc39e4cbf817e0caa65ec3dd03521a3a65dc14d0d1d32e622e83dc996f1c8465ac90b13f932ce07883529963228c45c886a995f0f7443188ce995b241c4bb83289957217c3c64ca98eb61cda645c90f1915323e00581f7191d329e35c8064994b105c6444ca386260c5400f4ca18f1e1e54150858f00c9327e10981f303e132764918c9b80ae23ee47d891699331fa46074c978fd21d2264ac8f50015324e38b856d0f2532460058c8f80ae23d45208914991b29544c04c8b94021d1a644c7cb0f920192643c56b0dce1a32642c307080e0f72641c44b115d32063d48c7f87f6224263ec52118f7159c2704c79842e086463bc00b00e623e4521892298eb248c0394c73911e31c64848a4a98df0ddc636c85d10ee289c52a8a3498d71354269878c98d30e4c0934c6789fa189a632c1ff067d318e06f862698c30df45ba4c5f9892188c62ec50318b7316c5f6865b1785316e3238c598c962f1a62bcb770c962dea62ac36d0676314e6288b7506fa2d52628c37306ee2d62627cbef0c8e3032624cc49189b312c5eb864717b5312e329864117d931265f28bf70c7a3052623c14f001a0192622c02d015a05b40a7807500c9) (ReplayFast.packedGroup 6 0x2dd2797c06100be1f7a23ec6010d6a22946f4847b8d1a0a840b78cd500c90da623e807f08f50d861b4886306c11b9622986e511613936186886b07b60f842368e4c9e5b332c1934f2b8d7e1af4032423b847a08ec2a54f29895212741b14f2780c2018c2134f258baa1fa43cd88209a3721dc68d874c9e470cfc19d817901c93c8623180fd06c93c7e5cf83eb176d339e67380310e753c762ca85e29e370bec21a83509e331d847214f1794522172663c709198d3c5610087389b0f01046c34f13901e11c44674f11805a00c43134f0f8ea61cfa786c499110933c617a82f316e532de2768cb719e13c2e57780849e1321b45fb44dd8d1e1a4426e85709e0f1c043818c269a67146442e8d330e8d24865208920996f32dc5164f0589a615c26e5c7471b961c82781c02d02f23672780c02d006218a277fc1790c493bf646a88cd1df7117c4794ef985ea0c9a77bc46f06d53bd609381290156041a779c1f319ed225e52588969de321b446e88809ddf1e5c4474ea59d4a1d1a776c701160d3bae501874693b328ec4ec4e2d9c5a223a774ca3b13f5281e5038a5a9dcf237c4424ee588823b82771c8e91b013b861798df306de3b7276fc7a91d4a366276eca4b1cc20d4a4c5c9ab13153b6e52c88ae9db3006c0598e3c9daf1e2c1f14ed58172053a769c30510d5325638087a919293b46186886a9d9f1f9c3c7408f81660f7203bc095011e2ad403b85490a9613d42934ecd862e21aa765c5f51d931c043f78d0790ba22b46838a2a9d8f366472f88b09d8b127419d4ec388660d8a760ca2514453afe185886a9d7b15bc3c94ebb8eaa367a75cc43b115d3ade28c8d968c17006400e860a9d6b0d4c6648350924b24940394a07944a281c3a34eb388960bec4588e6306a53ac646d8a6893e727d44f94ead8f36223a750c01b029a38f2484ca4b121225e459783289d1f1ad46244e5199be1dda713ce851be52cbe05f8626961721a42b68c9307b21a52583c7a90e4101d603a8b031d423a8c595886d162e2c7c324864515f62c3c487c3971bb101d64878b0b1ca23a8c5958075165e2c5c34b8091011e2c7c3248afb160e2bfc1fd82f306de224c525890912f20ca405f83ab02512c1e048808f07463a3a487cea11d462cac7588b0311be21b403a8b2f162e1a5c759843308be2c1c17d890f1d56224c57f83e5073a3ab2487ca45121e2604442836d0752389c1a94eb39d423a8c59588df012602441d384ba9d63237c049809108ca3abe1c884ba9d5b024c04884b3118612f2755c3f111253a8e7518b169d530df443b4ea78c0219fc43588c50f193a96500890f148a223a751c647163d01d6728807700ea1ad43764ea180ee01d43784c7390ee1ea46394e9f9d0a224a74ec3fb1d193a6e67d8a449d3329444bf83269d2f17543f788ad1d2b2084529ca531d27295450e4e91860e0f72747c0df02513a3667c88929d17223c744ccf911593a1e63988769d0b359c5254e839a7a27c2740c6210a8539fe3f487090e8d339638c8ce49cfb0bcc1934e7b825619d273cc433119d39d605f8e749cef03641a04e7589c6189a739ce5710d539c63c383e29cdf1fbc4564e6d940a242452c88ac9cd7206c3c64e698f2e1c82699cd331451399e2208dd31ccb0d44731ca591cc328ec4c24e5f94b2397651d8a049cb70f9c1df4e0d9c1a0d445148a49130539661798a27921e289c42e4e578032006c38d4e5587ca224a729c5110a85394658b8b131c9f18f458f4e4d81760542725c7eb11593926304814e9c8f1f9c4664e45872a0d9a721c3a11105390666687229c7f1c0c3914e3d8ae21a5271dc43b1a6138e646c88a29c6f236445049a98e3621aa486c90d135138d6529890f1c6727dc3914e318ff21d1a717c7eb1c5538b6525890913f61c8a715c6d5115938a66388e109c4f03c457d4c7198e227ea712c38b060a0cea711c5d5104138862ea882a9c3f1fe43a44e1d89d61c8270dc5f711ed38660788e17886a0d4a70ac6a7111d384e3cb88a69c231e7c4484e0f90da21aa706c2fb10b9382e3818e098f321c82703c00b12b623e652188f89c0b06d424b4c9d993a01ca645c5190baa20846458a1c9c070bcc1a94e018ef61ddc2be85569bff1fe44834dfd818a0ca26fdc3e7092137e610987489bef0df417a83e7064d245648a805698e731cc51c4c9589da1c8247bc8f7192937d63cf888e9be70fec4494df1818e0ca26f7c4ed1bdb1c8463989fa9bd7094412b86750ce604c409a85550aa232424e2ca41138910ae269858b0a1910a6215805f085137a6300868e9a7f239c6f38d290fa634fa6f3c8a511461afc6ce4de58e0230aa6f1c893148a243c5298c829a5310846944de18b2a164439b4ddb871a0d8a6e8ccd50add36f62cb850c9b1b35043eb87d91b1936de6a087d50fa6363665380651af710844524d419142228c20f8ca78d76329a506c897148a243c5068a270eea19bc42e4aa9901a177c4294a6988ca23424fec41d067927e651e8876938705dc2cd8d7a8a6314c44bb499b8896363a485c29d00c9241e22088ae8a63241c1a7ca3710ed0d2e1d1888486932a946a08349069e14c44378a7715162a6c1a5875b0eca36f454b453186da22121a7c36d11150d266a08aa514d20d3c437886d14ee2a2c54d8aad06960d241b78a7f11d22a4c5508d8f0fde)) (q (ReplayFast.packedGroup 6 0x142601885088a1f00c42874211805e08427aac0911ea93c162c58f04885700c421548f58e021c2c386800b03f623d452089509e9b216417e81f90e453bd614782ee9a4306d41bd849099fb05f43648a3980c610c24c2c56b0d19023e047845f130a28e422c8872948f15ac3c94985874e2614511c8e9140b1d84445498597b62f8c4c28bd7074e191465f8bc093f71d6c4454985811e11645bc845f17d210cc5ef87ef17ae1b5445a8a5b144a288c52b8a49148e296451d8a2b140a26144fd83a7159e2c4c22d845d010a167c2428b11150e2b3425188e517ce3e245ee8f5f16ba0bcc67e8eb506e22cfc77a80471a0b19145e04a29949228a46824a3997b628e41d383a51a422f927a5c56b0f1928e66248a391f863d4279ec5c90b76214a76dc84d0b7a215251ccbdf011e117c5f48be30fde3f0c2198f4d17ca28e41b68d6c94732f7c047845f17d22f8c3f78a389a43197c59f4a39886634845ee87011eca3b6c51d89fb14721c8c43b81f31e7a3d2a690c08f08be2fa422c8b7908663e446904f4d9f860e9c7e58f4d17813f2e7e183a71e8e2f747b28701011e117c5f487ef086622bc52c8a5b147628944fd8a0514461c846cc8fc98a562082690cbdf1a422f8a7e3c0470a913f162b585ca9f8731245ef808f093e11645bc845f17d210cc2428b11150e23a44728be317ce2f6c3f788af14b2295c52d8a3b149228944fd8a05148e288c7c48bdd1f831d6c4434fbf86e232ca7c4c7ef1b261c043d48cf71b320864410872111220a242ea8f88942728945094fbd808e04a27ddc20b04993ee63c186929f230db41b98f9092f328ec4bc4a0f9492283a7d3c16b096d248e43688ce922f3ea43ff80731246290c48b8fa70f4e1e9402b4fb78f8a1e342c587369f6b3e1451b4fb383460f724e1c8a3138622927d8c7bf0f8201927d7cc8911453eb613483da924324840394fab852a09d27d4c6ab0806224a7d3c891111e100c20086a900ad3e9615c82b706a13e8e2298fa18db222c27cfc0c508060ca27cec16506513e6e2e385bf0f19247602b89ed12393e663cd88909f2f2f0432d8bda9f2b1a745ec4f93909a16544294f919ebe2d7274ac5d51d2a38aa7c7c19d0975023e5eb808f1e6d3d0e7a188209f1b33e4756408f811e0e9c1d28f5317c93e2e3808bdc9f1313047c448f991f2002a7c4c82310420b5c2bf897309e226e64f689b89f071a7475648fb85ae015c47d896e9b7336e41ed49b7946626da7c0c3e507b53dee3f78e2a9ee302fc19449b5948626d2047c08f197e31227b2c7970f522f9c7abc40d114532fe3b2888a99471e645f0408f811e3122444c1e10421023e65f8863011e22245bc8bd70a5221b443c88e917be2fa45f18bdb0fde38ac52c8a57147629244bc8a471eae2f7465184b11ef2192459f4ca39ebe2d744448b7905e62c4c6518b3f1eca0dc47b84ca39ebe2b3c5448047024a3de41268173095e0804073801b19453d5e4748f5717c53d860f481e707b5328e6518f61003d3de602381269ebb1a744474cbf9ef631244bbc75d110d023e4448acf1ef625dc4318cbf095a023c7bc4cbf90be22245bc8f5f16ba0bcc3ae8acf16262a247c18be71f020f94205840900ca14046f087370e761e5c0f98891149628ec4bc832706e22cfc4c0c0470a9525de4448b791ef63d7c5ae875d01d62b3c4bb84ad011e040c0238887197d25de4448b791ef63d7c5ae82f30eba03ac567888717ca0dcc43b8a37146a292452a897713020d54109824b1eba011c259819902093df667c88909ef73df45f48f7b17bd3e1e1f28f859492291c4484f83881a3e06259808f0332041a7bfc29107b53df646f8c489ef73dec5f188e918913dee5ee888916f22f5c2948c491eaf1fbc2428b11150e23945f38bdb0f5238ac52c8a5714b63d5c51d8a49144a26dc4fd8a05148e288c5198cf71b262244411897104320a2416b4f79820e067c1ee4f778fce23527bac76518913dce10b870d0e913dc65898a8907ca10342058409064e2f9c03281f30a0222443cb873e9edf163c3f04f6d8da23dae3fc88ac9ed309a41ef4f6784e20f6a7b2c3dd1eaa12ca7b1c30707b53d8605683dc997f2f941b9887705e628dc51a8a4914aa25dc4c083550426092c12484b103e632fc0944f5d87ca12b47ae4f5f841a37027aec32703e60912047c315011d3d6e0df81289eb31c8c411874903e60b4410982429eaf1fbc3808a5914b628ec51289fb140a288c3908d99104215fc26084f09eab065c0b581c09ea72f5c3278b3e911322244378c489e9737045ae4c4d89c617342a14889861a0e346aa8c4d17ca2c4c567836304463d2c4448be89ea31d844414f478eb6220a79cc7a91e893a4e4108a019d262802444c38d06c62f7c110822304262f5c4448f37978219145ed4889871a2f5c7a78b3f159e2c4c54487651e8e22245ee88e90e023ce45f18a590fde3cda7a7c64917b53d363b288889e97237c46788d10b92069c0424f498bea2f627a3c38d01f6011c790801f010a148427b85469e8b208c7a1c8911e8334f450f4f3f8a021cda6d7c3e307b605bc65047dd8fa236ba3edc7db00c61f72739c0bb1ce53cf61be8373175611645bc4f3b80e624844b64f3991d2237c5f18bdb17d238ac3f78bde9e6f28ec50287489e6b0bec22583be9e67320c4578f318876) (ReplayFast.packedGroup 6 0x2e52815d02b026d41261cb8882a08f2d74822cb630c7a2d7a821c8a1114a10846445041981a18f45f7503f9272249281ecfd9207726c452b494b8e02303a0dbc1b71206252a81cc00b138140de5fe90358c7a2faa819c8fd138d40c651b89b10e022fc2817cb610d9a2d7a816cbdb17b21b345eb502b928231d2813d02720522ff436e8beca0531b4436a8beaa04f30645fd86cd1815409617d8350a047098c3c85021982a1a74603501f8b7617142a4501d84e236ba80dc5d30ba2327280ccbf317ea2fc43f48776a02f038420d833ca02b2e143cf8b80a027068c0a8501198321a74605500f833a0702806c7dd00ca402e282873ca0130b1c16581f0a00f09c47d8878ea00b3ec43c6500381061704800c795148209ca7ffc5c50b8213827fec07900fa1bb27fdcb4d16923c9459e4ff9834e04127fbc1b50df93fd62e285269c3f1c2470f4ff398221a746014fdf9e623f7a7f8c43b08962dd2798c8b11fb23cc27f7cfe31fdb30dc3cf8c249fd73f645c38e4b17093fa661b8c3d185e3f9e3f487749fcb068c0a74fe3986e3f6c6124fe19e0e1e7c3904fdf971e374c5b94fdd93da275c7edc7030e412bde57b8c310f3e307a577c0110e2201d45774fd9889622c27ebcb53183219745ea4fd5973a2e0c17d844b07793f4e03f881a9fa3172440d807f0de13f3e017802d067d1bbe38c830910d51bae37780810dd53f3603e80790de13f2e301871710d53f0e0d381009f233e447dbcfb70cb619845a24fb7978e197c59e4f91982a2d3c32e8bd09e9b13fc2a14f1789ea150a55ccacf1571357e0d38106993332646084c45861221ac0f2833a95ef1e6c3d48c1c95e70374312817f0c0a0552577c6010e2213f42b686290f1a290434987c518892bae606865f168d2b9e606869d17fd2b8e5a180f116f92b7e34e8bec959f2b3c5f6864f16892b6e38b8719003d2b5e56986c70c452b4e313817b0c452986185860510d501d603a86b314c12b3e323865f16812b2e06f8122958f28943238a329587273434e8a24957f134c27c8a6495773aac44787a916c92ae660a8bf70c922d3a55acb6316be191c5b64ab39b362242555c317007e01041b04aa380c2053a548c63906a929963c68a410fc9298633f86b71482019252ac6010ada159433f85090c4529265bb830f062227a2521c56d09c129063c682950f2928ee1798f4c803f2a8c00f4a33951a2902518ca89147528be5408a32945b29e45184a2b955628ba512ca951459286e5538a2a93eb2abc51249ed953e286a4f4ca8513e9279653a89ec93c729c44f449e1953a27924ebca9913c5275653e89e0939b2a444eb499f88b2357a042ca6d0109222653689d4857729ac4e6403d805600f2019ca630065024e010899e810f00bc44440498576024a01ac02b0091008e0438035004502165328084802f005c0424015802a0212009c0130109007e575801e94832b4c00f4a3b959e007a519cac7003d28c655f801e945f2bcc00f4a2d95b6007a515caef003d289657b801e94372b9c00f49f59596007a4f6cabb003d27a655c801e93cb2b8c00f49e395be007a4f0cac3003d275e56b801e93ab2ad400f49cd9566007a03dc07b003d01e603c801e8087010c00f40418082007a01ec03d003d00ce019801e933f298400f407d80fa007a01fc03f003d015e4cf80568017267c005496b933e25aa4abc99f12ad01ce4f68072920327b448049c993da2722481ca1b120523fe50d88fe925b28cc49648fd946623f24a9ca3312a524e65198938926728cc49949139466244a4b1ca4312c524c6521893092c329044b04959948225624a4ca3b129124a651d8928923728ec48d49b194923c5a0eeca4903b902a652480a8935f29244f249939492264a0caca55032926ae52a89e2932f26ac4cb491f93ea247a4d6c9f513d1253e4fa89e0899f2894267485d946221724a6ca2f10b92526515885c928f28b442e45ff93ae17fa496c9d50bfd16d64e685b4899f26bc2674929935a133a48fc9b1099d07764a681dc9237253c0ee4195929206520b4c94702d102a649680a880e724a40394057923e015a48cc91900ad240e48d80568017240c00549019202002a47fc8ff001523f647e800a9c5b1c0c65b4cef86e233ba6e5c7a91c5933263808dca98f300dc66449c3807231e2048c091138539ce05c8e729db3182476c4ea18c123a826dbc8e71b6d317e43a8c5e91eb009c47a4d1b8e02346a7c4c7111f6d3d963f48dc69aeb1c246ba4f5f875632fa6a1c75b1a853c861d58f789aaf0e3c79045d9860e355a07bc03701ed0b6604582d8836f02240db40cd804a033216bc08b05ad07e601381f883f7009c0fd421d8072087210dc0390435147e01d851e89e300a427845d7811a175a022c08d0bb1008e0118044819700940654889852222227abc8e51ead3bd61ce8dc08127024c77a4f1d87323d7a04ac0951e393ac64388eb09b7b00c46de45e7812a179a293c0430a4d148e02185228a4b010c292450b8062142a2f4c0950bd1178e04a85e28bcb02542f240e3805a038a072c02d01c9039e01680e6838b02440e241c78122071a024c03d009133b613d8cec838302440e04101807e0402082c03f0209040e01f8102820f00fc08345078062141a074c02d01d10bbe04982ee838702440e142278082089a286c0310a19))) (q (q (ReplayFast.packedGroup 6 0x48144568a5914b63ba47608fc90e41481628c8b150fde1ea4902852d1041481601d87ef0e021ea45108a1f143a3ba469e8d1d19ee1c846d0888f112222bc14484eb02ce482464d9204a4131fbc3d482b50556364c5008822a40f0e6c6e052058b5e064c63a520386a60ad41aa520181820be4194511d91d244726a8c6250c4e05f46a84cf3a02e33ca8ffc75d23fb011c2a34c978e12325a800c867200147ee00a8017007d47e601680310c5547de2718622a3eb17bc33a51f38af641ea8f8c2eb10a1332e6658328a3df073413e825aa3ab475452641d183a207ea696cd2d148947b606188fca3d3265452c91e8a3d71ea441051e9877a1db445751e797c647963208bf4a3c729144d58672a3c3265c5284df186f637c28efc53309a214228eec8ad1c961fbc61351db9c1647666d48e4aa3af32d44a351d59d8220828c7c08d231d474e3fb88ae9a8b1f5c6a251d189da382a8e7c7eb115d4736300910ca39747145ad51c9a386471c48a86a90f5e223a8e3c6ab07ea224a8a8c30f22a147163228b5ea3870fcc8e0c7b1112146fe3d38890a37b194c5ae51bb89a646e62c58508a36f453c314513d887644f28dac65118313a0e74186fc93d72f544f58c18a3671ad431151b1836a03328d7c64517a946b63298be88b0b174c2c28820a35704ac1e151a9813203da8d3c6010d6a443288ac0dd0c49076e0ed9114a34b25e419451a39a0a2fb28d0c64d17d9467e69e8982a33b0604378519b8e721cf43ac85069b37366c75551998ebe221a8cbc6a717ad46566cd8328a32718048134a079006145c5038daaa32319245d6518f811620a28c6c9dd0c75462e5e291898c8a2faa8c3c69d1d55406e046901aa30b21bc5c150b78c8a2f2a54dca9b216d460e3228bcea30302fc894517f8cba2f3a872c37b21c941468288be6a2fb084c6c9517b937a147a8bcc5d5105145de5d491758c8a2eb28b9c43b116145c62dc85e4a2df2f4c3228bf8a2ab4554346516d8f761cda8b5c609062221aa8b4c96104b5459e2fa8bf6a2b31a7c8ac516598661c0c6105163887645861f38d20a2bf0c3c8aec71910d5456e8a7862499a30c3c6685159826219d22bdc6750af619ea8abc9af0cf545560d18692a2a7191c5f85151844a0d8a8a7c16d015a038a8a6c16d0c513e7617a8f9c9ac30bd419483bf077a030c0c78d60a2971f0c4534f9d87de3e728a4c587193537f617a83ef1bf9439617a90e4a28f093c3c7514587e6224414083bca28719245af508b85f6422a8a0c5890bc544fe1f5913d836a124257fcaff0026005c00a89e4a27719245fd51399a7a3aaa89bccf91d553e563538f94a26b05dc09451338d3a1b44755913199f222c2897c5591396015c558800aa25b062c0508138a2572fa4894c6970c49449e5ea89eb8c8a2fea358c6b1120627aa892c5310651448e00a8a1aa0d741ac0664fe18ed23f82890c7a919ee447e6388890a23b1d4c688511b8e221cf288cd0cd065941e683c8c32a22f1b545fb51158ee2096a889c5030e7d44465f2910f8c0218927dbcfb7221b140c311510b89fa188a87ad0f5183144266618946a18f1ad445088a50c02431c23d5107914a228c3ec8ca6a20b194c5b151038e0e1c1447c51018e22303c87fc7f9182141264379048a1fb304c3f58c10a1f71c4439c50f983ce09ca872c3e721c943de2f68bfaa1eb18f45fd50f3977e10d45c64e338e06289c71950f182561a3a877cd6f132940fe1a98fa5207e03da876cbb90fde2ed24b3c13912ce096a875cbb70fd62ee2874c759110135ee35d8d7aa1cf18f45d6470f8be21c3c4a450e5818e34846c28328a1c71c64133878ea1c30f9c0d78490a1bf17b44a450dd85ea0fbc86dc0c9065143660ce84b8a1af005c0098040a1ab1ddc2be877aa1a71fe461650d18f56174c41050cf8a623be2863c4211a5233542cc8693218e18a2866c0bf0c4935861598d6088f72294450847b0d1d419e82186b90d76419a865c5c11e09432686183be88fb1ad445288a105421804780847d218a05e40328cd50d26431e0568fe4a18b180435a8624a187265c52f50c18ea642fe60787ef182542f63298c40a17719545a950b98bfa23f285bcb2315c2327285ac65d16a542ce6be8d7f0e4a39d419550b18e1e42be2fd89b0a15b0f9c19450ab8fb2228a853c7c3214e3cac45050a9986217545e650a78fb21c44451829d05261cf43c7879309fa170c6e850a5938a2452851cc1917f618f45f450a1932a279c84fcdeb077942763288bc2a13718f45b150998e221f0c45088a30e6e165c0be86c29a0b34145ed90978c7e2f1a682c63d1a0942566c78d212127243452f50918ea61ce2847c3a91115423643788809a2321bc688508b88960d4a683c7090ff2341a844ca571159421e6208c190c8e2fea842d07717e5420e30184fd09c1420660e8709183541fe60e87f9183541f63238bf8a0f7113c2268c9ca0f31fe461550778ff22fc283ac0cd11fe24d2685c86f1a1541ce47e896504b541c64378397110941be3fc8b66a0db04d4648506b92662462834d0430d7e1af4833cc8920cb34a44515063981a2fbc3668bfe96372c6c00b8013002a2732830d04117b9417e3808b66a0bb0bd44d8505b8752221282cc63d1819415e43688d0a0ab2f9c829cc1720a318f45fc504f973241365c9904b8c7a) (ReplayFast.packedGroup 6 0xdcc7e78a74a4d30e7419f52678022003c00682fb24ce117c4ea5265953e1c24008800f001a007c02d803100ba00bc46d88c1152a28ac3f092670e7e2524510875d1e4a2a12931ca9f0022003c006801f00b600c402e802f0bd6498c46d8a9514561f84932873f1d5a29347608f250eba27a2931d23300b60164018805d001a00bc931814f08be23441ed885f081a1f8439e4a6d810a204454f800f044e004400689e1101a007c2e185c90fce29e402c8a9914da2a9c43688df24d22344931845f029d49a646f886d11a2117c53e82fb0a571e64384802b005e25244d88fc91442280c1d3874704921d941218a8505a214ac4124a6d810a204454f8011001e0034406801f1532278402d8a7904ea089c2e185c90fce29b46238a7924c2499e9198011001e003417d82f313aa29d420383daa4cb0044007800d0d2e1a345614c478bd648cc02c8031005a0044007800d151a17b42fa8a31139a18a435a86950d2e28ac0a78c7307b60dcc2038a7494db0214408880d00ba016c008800f15322a7c113800d13c2007c2e185c90fce29e4536805908be29f462382fb24c2498e2f58011001e003434a89cd0bea28ca930c7990e1200ac0178949144e288451a882310ee0b441b68242a1c310e48704fa1889e3e8292fca351a3a374a92ec7e71169496e1e68272a4b3047c538525785a63e944115255844611841b052538c4e28c2928c26f0f1d493e008800f001a1a5c3538f01146149365638a1aa49703c4519524988820d42920c02b005e4902720ce4110ed491e0d481a307bd48a69129229038549163208a32a4873c44518524185da093291fc7050e0e23da91ec3ab110948ee3f78f44a47348e400f4ab395660ca291cc52f13c148de09481250332070a919ca8d10d23c449198a94a2e3151c8b8854aa46b218c22f88df11a148ce31e8a88a4631ea400f522f944e2912916c8690386065c912868ea4571704349522983362342913c8d7110948960ce81c2a43b218c4424e3f83ee38fa90cc7c70f8a0192901c3a323af037c19e512b80c2017c3f14fe38ebe152a691c4d90b72149a599c51b0a3a31da485c423084a0192011c02307562d4a087c8a311421ce40be890a8047008c90c8c2f10de2e345fd887b06da0e9c5df80f105e6043c9138c250e02138c5998aaf1222302c2fa8989174e25f445188a50f2e3cac3e591d71fc525f620a841712f9262621a891306a525f679580650b322282488c47d0d6a22944508415082e1664032410f8c862fa4281810e899f0514349402397f6008c5ea83ab0c9a2d4a011d2190046309428190a28363292c448402398864864271886f171a0bcc6178bfb10c20db438083a707562efc5a983fb1222133c194897b196a1c84621897d06da21bc5fd921909c60e9c5df8b8d07562d4c07882f307f621846178911099e0ca44ba8c8d240635fc4d181f716622ab43d981b10046043e3268bd4804714a4011810e92fb1ea4895493d89a2149a087c86f171a0db45fd83a7177e0eac5a980f105e60fec194897d127a043c0da8c18899f07dc0fa80f107f61c041798b3115ea2ab405f80c7018a03045f486251a46293c4c48a09243a480c1a987b3087e246464d88fd18ea17dc28d87470b5a16cc26789df0c75348e078870116622bd45568d23243a488e5258ee90e41487e2fa8948a43b1a5c44c4d23929e1c043d98919122a23f42fb851b0c76247c2d5920f122726c44c1491198862efc1fd8c2f0e02138c179836d1a460c9a0d8c3fb1222244c64d897103620b6424b5219a4320eac90f521990de2e345fd887b10c621841b683a707562efc179831916662abc5a980f12432488c5d3922513060d4c219921d244d48965a9921906322ccc5578d7f06520f9445188a5244a489e3218be8a44b189c795914f052a0f82911c2f3086a0f9c656c353195a260a90fc86116a648645fd886f171a03c4179831906da310c90f89750c8632345f483530c4e2b4c219914f074e48845df8435174d488643183dd07c60a4c218521f90de2e34179836d06520fec1d38bbea43b189c311914f1e56486e1ee829307c544ae4378b8d05e630bc380886106da0e9c1d58bbf16a60fec895872109c6486419489791496320290cc0bf018e189c5f4512b93fe32d44bf8a4d0652226405f80c7225534664108d1910ed485e15781d304b1485674883e1058a3eaa909c20d0e7147de37f886523ee1c8276ec44105e63b7463f52119afa287a907c353240610fc490520d9dd225e4391920b90b20c9a904c46f07b548162bc84f09f93475c3904edf963e00540098a24991f1c1c17b8948937b07d4647462f880218563da88908b031c1c17b89b08a5f1ea438087ef240a22b42c0874719923b7c5018e5d0052160c6be8d3d144233dc448918f1042059c14480570b4e1bcc4e9852f0bad16063f79205115a1c043d48fc90b5e16045108a1f1dd234f4390888f098218544de862f0a3d18562c189b50c2a13c24e0c38b06c516063f79205115a16bc7e4803b115e48240c987010f52463c4108921120a273c4e0920b0e4232d4526888f0b021bcc2eb520b8b5e13042bf851f0daa175a902c7ef0e021ea452c8a5714b63ba472e8d3d1d8233dc3908da11b26223c448918f10460a240e585830552059c64d891d12de255416b8c7f03f13f263f787010f52)) (q (ReplayFast.packedGroup 6 0x72c1934a798552123a53ac2ff0be626c2536c099192100be1098356804300340078011155e29d453c802105f627540178a2b14fa29b2017d233005a00bc540c413068129b6008800f001a223454e8a95001a00440078fcf155e29d4919802d005e29b45258d6f10ee2a9c925833e94db2abc53a9233005a00bc5364021955e29d40108a8114f248cc0168011001e003401791f9086a27541a083e5082628ac53e8893155e29d40068011001e29e40108a8123f210d44ea9233005a00bc1a0841300622a2454a833f1f9e292c6b78877154e492e1d1865513c547e68fc8fcf955e29d4919836d1f9d47e65578a7500422a04919802d0022003c006802f23f239844c589a5147e21dc553833f06820e8c1f289e3092206d454a51f994f20d4c5578a75246600b4017833f23f20e7c53851f994f20044007800d24953c463508892955f00845408a7923f22abc220926f24b2297c4868f10a4df2a3454a91f9155e00845408a791cc229646ea5259804229e45468a8123f22abc6ea8a949e2329e47888a7105e60084540836f00b200b4015835301d64964090526d87ee0c9c935c283091d49660d681c30336065c92c51f9801a00440078a6314622a3454a91f92453191c50d51f99e2229c40108059005a00ac006886d0062235c91491f8a4d31a9c755525980422a0453c836f24660044007800d092237ec1f29258a4cf09bc1f1526592a607ea930c5af0e8d49661ee89d4a49f0b34240524384de11c41f1524187f6123a8fcc121020e357c0d288d0a3830bcc1b7843f01ea0d4a86dc3f921b537ee1b784351bf5446e3278a329e030fec06386a71e013c460068011001e28cc3248a949e030ca44bc8a4b1be514ae3d48898804300340078011004214ac5534ac38c7a28ca54ec0311461017644983e5112d00c602c8031005a017431391f90c021b1a531ca8d0c7a2a5208fc85f11010216474875f111500860109233005a00bc0428a75080e0d02042c011001e0034042811f14c52a6620091c0950b114c077835294fb0044007800d023f2a5408f8ac294c7021453c8a9514c60044007800d0cb6197c4f48a710ec62a72531c37300620044007800d005e007c6398a9910ee28dc69e8ead111e27b43cb911a810b0044007800d1456021453189e294d7180431448978da222c433a843302560f72042ca7906e621dc1d2802d0056049451a8c8d0042103453c837305e648cc00680eb06a610cc1ee819f020d008653c802114fa021444b8a6b14e20044007800d143628ac9228a84953b0e949204a85801e0034008926f13ca0dcc557844b05f600b40158a31074a2a141a980eb02492a165578e6114b23f648c98f1094d70044007800d1436298e32f8a94912f003400780110a572a542958649146514ae538802d005600341d48129024a06f4083408580422abc53e8a7908960044007800d152a02144f29133139a047c7558a451a3a363c519411f8022003c00686a7249e18045184085a46600b4008800f001a00bc542833f14360e6c02dc65f13c5008653c923300b600b4008800f001a00bc08f926124ca28ac295843308be119c2348273010a008453a833f09320d02010c00d0022003c37389cd151a17d456185c114fa0bec36583f1004227b480187910dfe1e5c4a4889680430bec5358a63004242844a487091539395626185568a570034007801124ca28ac930811f14f248cc02c9267143649ac921852b13ca21dc51b8d3d1e02275492c9013158639541ee5259a4c20034007801124ca28ac53c811f24ce286c935924311762a54470801f0a56279443b8a371a7a3c044ea9269246600b40158689151a357c1ee864f095e12a492c526990ee28dc69e92330022003c006924f1d5a27b46e18c731531490e006800f0022047c9338a1b119e2184921526790da237c4675265801a0044007924d151a236c4368a950c92416c5385261823e4984007800d0022498c932886d1436490e9218a8ca4cb4984466526390c22332930c00f001a004446f924c9e032a54008800f001a194c7558a310d2e2b0c3008f008a5748cc016802f067e12a41a0411f8a56003c008800d023e4932929c6e90d19490e018802d0022003c006864124a5047e2348011001e003443688df11a2069c0ce8a95151a047c54fc64913c5047e016802b0752047a542d233005a00bc9344a6d9caa0d02295ca7914da203c16388130a562a7c5424c47998627e254fc5eb0022003c006926324852a1654f8011001a003c4f09265150a217c9338011001a003c4f08c470e1249ac6364a858022003400789e124ca49d44628031005e1cec5428c479a862a9a542c75d24da2a12295ca7914da203c163846705960044409805d010615c454f800f0e36311c93387e715320044006800f13c2007c930852b154d311e54c8011001a003c00f92330bd6311c43552638022003c00685ed1465311e008800f001a21b44628c47143529b653c805b0022003c0068085101a17242e1881113c209d4536926324eb0044007800d13c22a7c93292670022003400789e10e12007c018802f24ea234442f873b151a1d7454289b114063d9293ac7e70022003c0068433118e350c50d926b10ba26c44c58a0306a61d1c3198a32a4e7117c938c40d07b549be919802d005e10741a0526d8cb62a52935d23306da) (ReplayFast.packedGroup 6 0x208490887209bdf1a9c6f752eb89aa1422974c4d511114b9e4d8898319654b962fa903b24f102de05b80b510d54b8e1d28126a5c304a409380ab020d4b7e06f8624a5bb1c9442c832aa5b7152449e854aa5b3149c26d84d70f194b5e3e284fb0f1a171c27052d587d62dca969c2ed10994b462108c88a59f0e5444152cd88263d8a965c7990ee92a4642d8a90a37331ac8dc52c984e21e4a95fc33f067605e495f52c7860e0cec962c40f08220192961c3090e2a4b0619f833b0e721cec0bc8599257f0a8403252bd86260c5451652bb88e209bc40988d510be1e3a95cc26f07b60b343c751d38556474a1fac88f11261ebc1fa8914a56f218c1ee83e302fa0a4c03252b5935a2972959c7150e794ac6304860714594abe2cd817d00c942e62fd90b8a55b0c1c8eb52ab882a228a954c67b0ce606340ae902aa54f229445084171b394a96644842511494a8e3d98e1c837723a495184b703760192951c8e905d612d2581cb03002a004c00b8a2ca54322bc6b18189055a31d294fc029004e1ca294eca7505fa23f250cc05714321eda905c71f24154a6e43b8ccd1c1548ae300922b1bd14a6605b8fc295f72bec00a80170026278a94bc2f306de0d42949c86910c20d8c1b381a50201348e2a58d230a8d4a3e0bc80e2a43323447e1836a92230b5464e400d801a24424bec00d12f933ce0068cf29217003448551fb801a47ea6a2c00d1a89441e00692189f5f00347d75069801a41a2087c00d021d35460068d5088f7003423d50d7801a441a833c00d20cd35060068d40a18f003486b50a7801a431a806c00d2019410e0069042a03b00348535007801a401a802c00d203901ee006807a9f6300348024075801a01d203cc00d00f100fe006803e80fb003403e4041801a0102021c00d00853cae0068f2a8fbb00343ee4daf801a36ba791c00d1f613a060068f229bcf00346f34d9d801a367269fc00d1a7d36360068d8c9a5300346944db7801a36da653c00d194d33660068cd899d300346744065801a0192650c00d194132260068c88994b00346524aab82fa05c41ef48898b321422019c00d251e2aac0198869008600f444486230b32142494b8d9d19123a0445292930a921d949265297801a00cc4348aab0c461664947850914661894021803d01ba05e44f188a52526152432792958eca286a949c00d006601f442085e4a51f0034555803310d222246a28a330c4a03744f1864914494a3632589e8a0cb1b744564e81854221a46b987de95574934019889b10c60aec54fc9e906671d9444042bb944a19145194033a49a28cc00682bb0d7e01e444486bd1556070c512807d0066179435a803f008600f419989e91d02048454f4aab801a239483243338c8a289215dc8a1114e0aec5558a2514660ccc92dc64513d10cce006886900f200fc31281790666070c79080e29557229c45082bb145e2aac50d509f8b1615ba7fec29324b53f3614c82ee955721a43128333155627946bf837d069d2aae1f282f1017e0ccc4f2837d065127360068fcc8577003420e849d09521034555403380664a34450409382de053a019c00d11124a3c006807d0d7a1ad42b789cd11123cac34b8a251a7e28bc178886700660aec04983e5082a0a4c4ea879313da3ff44fa86d1087628cc2fa8d8f14ae264c4d7909e9ffb003403e86bd0d6a15bc43388891e560a4c3c989ed082a27541f28697001a2734512886305e200cc15d809314663ff42fa86cd24ee10cc4f090a125231c244a4528f9bce4a36471924c81230244472924c9d0305ec74086c2a5170a441394a9d85ce090a048c399001a2a74048841d111236b44518a8d0536166c03287df02f608341a14a9d883a2294006841d073212f44448a9d1f5e024403c88a31a8a166c3ef829f06760d0c43181c101be36046244a9d883a4a2454e84bca51310740bb88a4a50f1f54451528582e612e2048c091153b0e7450d839b153949160bb81c09e5b05c40a8409185da0034473841d012212f26cdc37305e63cb443b4a8d951a493265bd24514612a360068889191210943de87c313ae1f243e58797008600f403e8a8d11ae229435f8ca702f628c428685e5139a2a9c17889e10e0232dc4f487650a892a9e1d0833c951b00344448c89151a28bc1d0800d0f7a1f2c03d848505de22246448a25154e036c07089e30caa28c2553c00d007e010401e824b0eca049454ac9e9146619344f14a8d801a109403c8041007e01ec5638a1b1a020e7447288a502ee05ec25b833d060e120a538c3fb1131298e27784e9137928160068041007e0bc417982f5145a27544388ef6805707d417b832a80430e341b04011872a2812007ca9d143500365318011001e00345188011001e00345638a8d0056008455340319b3633fa015c011001e00345638031154d00860108a950c9229c41cb802aa507067c0805281833e054293fc6dd1c9549f620180c5065d49ee3fc88ae80b30b44247402d8a22346a015c059005a00ac91b52798dba22c293bc8d911a100c60108d0b11ca00c293ac8df110549be385870d11f94966346924b8b921e32919c8110dce23520c4c187031222c28fcc7ef13c1446e46a883511a13f3e43783911a4d3e1e37f874907b63e1c5014fb59a7a268a557c8e108ca233a54ed11b13c52a267da887694f30ad453c4a7d83aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc37386e91e153c2636586cd1e122342a34c8cf272a0daaa33c0771e561f82a32c8650b32166c31452c180ee083496054638c822feaa30c37710ed517e61e84411771517642f8861286145a61bb916910ed516e73f8cc506a54b1603b92c499e701dc8eb833f19e60a74a2cc17d0859515e150829f068551563538df4a8a701dc644878ea8a3083419f544f82e24f32a26cb7f0ca62e227d9c1a91f65512e45a94499cbe2c3aa23c6b30d25511622088b4a8871e4c3c682c704e5275603b80150026005c4ea543b8f1a50ec3c8544190be231c3c6543f90be233aa1ec3771d6950ee38c9439858a09caa1bc0770d721aec4858faea54b01dc95288a0a86b05ec19e542f80ee2394833541b874e288c7738b6b16e22d9ca0d885f10c22d7ca178b5b0eca222c4728b6316de14bc5b29431286718f45ae543180ee140c88687370e762b4c2cd829f00c9506e1d38b671dce2dc45118b6b110a3f04472941a9ef7330c52d8f7aa85f19145b14ee790da3b9a511c3a7144550b62df84d70add50ae00e856904e950a618a831313c9509e00d8100a79b067c9e65425835206843475423828a0f82a10d1db16d1507e3b19396a83b011c970541b96ca14bc5b7541987d63c42a0bc2d524ad50564ac8950a067095c819541388ee11d457f5411842e07e2a07c3fd05aa123a92bc915123224844a98a3b24ad50360fc940b920225528b4ca3f121a28d46468a37132634f41f582fb1a9a16cc8e19025077e0ef42c3815d0f36245453c81d322d1502640688cca80f011c2a15405849e0a8aa01c1a5017950061d58fbca28316dc8a053ff94ae320a9fec44b05f60d629fdc88f19f2374a9fcc52f16d54fde0528136a7eb17b45af53f3849e1dda9f8ceb919f216ca9f7c9b114ae22da9f6ce891be94fae8378b70a7d31fe4664506fa0de2da29f3c5b327cb33e48b953e389a236f2276c4ed27c3146466453df96ae0bec5aa53dd8b1a15c270bc36f1c2d4f6e5da8bb117722ecc5d58bad0e021a9c3d493d98bda4f5e917888ea7ab069423c53d38d2a1a340b8814ea7a3017c36453cf97421ea45cd53cd8166053a9e5cb5916aa2cd45ab93c986ea10d489f53c78f522d946f98bb2a78b01dc00991faa7834f045ef53c38e021c829e0cc0f0caa2d229dfc7011bd94ef67ca8bdb0d422ff229ac5350a6e16729ddc26b07b54ee69db86950d1a05c42c986c8a76f16dc2c485e4a76b10ac34a868d02e2165c36453b3835a3c82884d1091cfd4ec61118362a75f070c0e28173008e04929d6c17908614eae23a93a99026233a9d3c2cd10314e9603b8015002e004c51553a38a4e151c2a485910a194e868728b50a73f4bc460e539d8f2e1e3457b539b857e092a9ccc04704994e5e023824aa72b0b2c86353179e022d02863c077218d4ba63cf87a917e6201c5fa52d79f2a223a2adc7170ab538fe1ba9316902f1e8c71f481580ee05b403246c5902a020c40b46c18d820184362529d90b24a72531c02714c52cce01d8b328ab7156c96b4edd86de3b7255fc4d5157d4b2e38192ca9e030dec78050038b92400a718c7091c614b2638c92c8a4ab0e3492a520589864812904c30d2411008e436802283b70a040ed50838e26420a87cc2c321f11cbe39792e89ffb07b47fe528b83c24a2a9c9c5470b72152a9c8c077002a004c00b89e0a71f01dc00a8013002e28ba941c0b325054e3606980bc9b0f01dc6c350c7802a431a9c5c87110d54e26437839712ed4e1e20688a4a70b0e142328362a7070fec73ec36f1cf94e06189886aa693237c9a4507ba38e41ea9bfc8d711014df62ea87e91d263d929bdc871061a11bc1b153798032038a9bbc7531de11d063a08e2aa6eb0fc45595373818e0dc419453718dae36aa9b7c0df073e0cfa9b6c3f111214dae1cc833aa6d3110494b536791be2202847c8e9211d4d9643688df20b54d8e69e8c7e9bdf1c046f753618826229a9afcd030a854d76138878ea6b7037c1a05359996a27e29abc22106c54d561cf80df1f794d4e4368ab8a6a3124424b82ab05b14d3e40388e1269b117c467534b90da0e84442534990da36029a3c4f50c454d161798354a6870ff444853418e0e072c3914fbf9c0e086a3fac805115e0ad458746158ba21fd468c43f387e61852751c4e30e4126e64dc89729c9f0bcc7df4b2b8036038a58fce8d115d2c5e3b0888696271b6422288b0961f1c043a44077963e3a8c5958b170c8a2c3c58b8e4f16261d9403b533f860a270299ec79f0e06384439183e503e60cea99dc7ad12294ce634e8dcf26694cde126824b03be084299ac6d11ba54cce3de88a0a663089c121532f8f2e3302996c3fb26570bcc1944abf89fa2afa994ca9919394c9e1ff93258d5e224a991c397110d24461698910a6431ec416a882294d321c4534531f83ce0f8a98ecd0109014c6e303886aa633175c4154cbb8c1232ea2d9c3eb112116962d285b310414c5e2208cb2a62b15b4346531390361e3a988c4db0a4d4c3e143848ea61b0dac1198364a6171fa43cc8cc8999b33343925309829a0f82983c79f0e454c163d9888ea607219c42f838d06c94c061fd8328a5ff27440224ded8f5237b297ec6d51cd94bee65a8a4d19014be67da8490a5ef1d942a552f589aa1432979c14d0d254bc679286a7143e34f475652ef8eca1422976c5d509da) (ReplayFast.packedGroup 6 0x3ddc1ed83dd04d604ac0b8813d294600545fc880d11aa1b2c56f86749eef057c5f78d77201a21a430086050c0628cc64f94a900ca525451b8d7f146a10cc237845f16f62eb47bb81f3040e520c5af94a31cfa0fec5fc4f77991a18143018a3310d217ac4328f7704e22fcc8098b5f05e6289c3848bf0a02721a407083409eef0f840f8816d042652ba64fc15f17de35dc8069495146a323451b8d7f0c0a180c519886910ca0f949628b5f1eee10cc23783c908be2dec5d68e7d193e4a5a7bbc3e502be2fbc6bb900d292a28f46618a371a7a1814301860117d621a443088651eee105c5fc8adf11253dde51987dd00ca52b4102829317e607c41f18bf10426404c3848f770e914036302860314661804434886110ca0184031900d03e6077c0f0820729222d7c1f28d9b16f611bc1b5928107c535dea4a8a371a7a18045f58d7717f2528492b54af86824a5c5af54a980be0994a48c3db07c211cc0a8525790d2180430286031466525451b8d3d02be2fbc5fa92571aee2fe410088650e7a141430f94a9175a52b45f9879b1f3231fc1f29490a95b09c43c792c9102215baa54c86910c217ac22f8bf11e3a2d7ca5494ab8816102403254a987b63d841388ddb17e62dec1798a289aef2fd40af8bef292a28f476086050c0628cc1008bed1aee219439e85050c36529e45394a5882e526e20a80649aef1e5c3e18d7729362fcaa49c8a51142105c6a24d7790ca20842ea8bc30eba35da92bcbf5292a28d468e8bfb24ae2fcc8c98e4aa82f154464e500b90ca01946a2900aa4af2fec3008bf5292a28d468e86050c0621a44329257146609c41ed83e31b5e05bc0a8927381023f4a92bc433115e42163f78bf082bf057ca4a8a351a3a3e065fd860117d618143018a3310d221945f690271a6222b421987e7200a42120afcf8117f2057c83bc8d92946379c0b4c4151e55057e7c08bf920ee525451e8cc30c0a180c519860110d221844328bf502be1e5c3cc8bf30f1e4b243f3881310222fc46e88015161e230410983db07c64b340f883e5033e2d7c0f9836b1b362dea0afcbf520ee21a47c08bf924e62eb4a4a8a3d1d8235bc3008beb15a22a2c302886102be0f6c1f183e5082e105409580652026054479588d503021f9c5f688211046175416a82d31786406c27f81b30d3e05a405f862a82bf2fd483b88691f022fe49398bad292a28fc4868a35191a28f47608a37135e35fc6be94930c0a180c5198b1515a22a2c219846f08e611c45bd80150b3e505c1f2841708261054248848f00ca2d7c16a857505e60ca41a9815f030a495aa0bc4710c0a180c5198473002a167c2378b7b17ea21a49398bad0e3a524c3008beb162a2b4454585eb290a0f8445388a50256054479788c102ae33945f6854d0cf219ec34d86f30da6505c4154f81a0ee525451b8d3d1afa18143018a330c0221a47c08bf50f52224444783e50d2e0f841ed81a102a205b422f8bad19022d7c1a081f30e52138c3154f8190d25294406880f25d2005444884731f0152965f58865294a2fcc3c794a18f2e528283bd495146e34f43028603146618045f5827117e641dc5fc94a58f3e52867ae8beca0ef41dc5fd86050c0628cc1388bf304ca093ca4a8a37141e3caca518bf52942338aa51c8d9254d52863028603146609c45f98703292a28d42f58a2720ee2fec0f3886910c21f9ca518b7b05e652845af54a388de4dec46a836b07263f0aa50c6050c0628cc0f0887510d2104c19d949f873e2ae2a4ecbf529371fa45f850778c0a180c519827117e6525451a8d1d20ee22ac8c988aca9331c0c708879f1ca1525643b9493a92a2dec1b9949316bd52561b686050c0628cc4348861292a2d7c1be8bad0442525e22c8362a92b0db43028603146621a4430822106ce4a4c06f9478a9270db41bb8379175a2d0420392aca9230d045af530f851a4c3a935c28924d5522e31184ff0c4a2054a4584f513ca03740a9814f1fca11ec040807f0d1a3c1438c8c8904ce1e3ca488b6d11c6235c40d549190ea2ad2a47c15100ca068420a948d84ca0f6aa45c0bb25a152261eb9438a90f20244058012a5a3034c312407780ee4b420ddc07703754abe03b92aea56f01dc95b52bf80ee4afa963c077258d4a9e03b92a6a58701dc961400d80ee00324bec07712f9242e03b890aa3f701dc8fd4d4580ee3512883c077220d3ebe03b8faea0d301dc834410f80ee043a6a8c0771aa111ee03b847aa1af01dc86b447d80ee11f2833c07720cd350603b8d40a14f01dc853500d80ee4032821c0772085407603b901ca00f01dc803500580ee40127d8c0771f61005603b8014802701dc009401780ee005a795c0771e551f7603b87dc9b5f01dc6d74f2380ee3c8a781c0771e05379e03b8de69b3b01dc6ce4d3f80ee34fa6c6c0771b1934a603b8d289b6f01dc6db4ca780ee329a66cc07719b133a603b8ce8806b01dc01a406580ee0192650c0771941322603b8c88994b01dc652548587c23cb41ed5483803207841f08f2d83423cb2a40c5f10be6270aa3fc1f719ee0a34193547d8f7a1e42a3dc0770d6e1acc032547990d2180c302833f03fe00faa3bc0df02ea05dc8eb88690c4951d617a837d18d951ce06f8cf2a60f1c0c9835471853a0842a37c37b240151b603b890b114651ae14f8340a24701dc00b91229e17)) (q (ReplayFast.packedGroup 6 0x2462a48c56d28854fce9f983daa907005c00980151465519e25f8558a82b1a5c709530f91e62342878cd4d077e1a5c8784d3b87d644fc69d89a2a5d3092c124829705dd4a8640888d4a5270c141c393b0a50334f47ae5257840e0cfa920c8f3119947ce23788d4843b072c157827d043936266c486fca2d307a40f18246a2930c2c18489f4a1df0e9c25a84b705ce05dc03250cf8f221e340f78272a10b036c19e50318c822fba41dc84710760a8a809c41b08320192805d00b0d1d40363008de920171a340a2856500c940261fd8a79064e49b410ec21d282a07ea536c4410e861c2c536416187f626945258a592482124463f8df3050e4a840b091489f5b10547d64f818eca3dde1ca888687030e0459d8377166d0e061c0837916e939b69498221008109de6f382771aed38ce3af8ef09aef228c45086bd121529b61fd836f05e622bc52c8a5714be25e47308d3d121a0d441a98df318fe49b41948a7d02ca161c5364d31883a218c19d88a31b5a0a7c2cd87de98bb080439d4af38ff239b470f461d91ca41a230ac79917e50ece45288a104ef1f4c485415f8c3a2bcc51f890d146a347451b8d3d07662fec13b8bf902be2e543028603146618045f58b1515a22a2c6bb8bad18ba34c422586149a6318045f583b317f62bcc6988a349aef0fac21d8d4d0b66124424786a30d4a4c3c64d92a098bb2bcc51a8c8d1a3a28dc1d98bfb02be2e5443488610bd635dc62e8b7b05f6112c1a889b10e862fc262ecaf3146a34741d98bfb0c022fac43488611bb610cc62e4d7797f622bc64184331bb62dea579c8770c3b187421983b317f618045f58af3148a34c668e8c5d9a622fb230ecc5d16f60db43028603146621a44309356876718143018a3310d221841d9861d149635bc43b836d18ba2dec232935698bb0db43028603146621a41b9837916be2d0406f8c648c3b1874579c36d04ee2fe40af8b950c0a180c519860117d621a45f6869d1a2e3aac1f28b5f0edf07fc19d461d876609dc5fc860117d6057c5ca86050c0628cc43085eb10ca18745fa88e117da1a7468b8f5d1d560f943cb8b5f15e6119c232846916f6005417d8877101a28dc93189af13621b2c2e086730f1a1dbc5f94af38f2e238446888cf0b92203c974801517de067410384b9106e1ce230ec27717f218045f5815f172a18143018a3310d221945f6869d1a2e3d747558c7307ca1e5c5af8bef040e1cf430f834087db10d48b443b3975a0ecc13b8bf902be2e541f5860117d62fb47428d16876718143018a3306fa2d7c0ff861c84db09b400a427790ea21a41d98277175a2bcc20e83ec95e709dc5d683b31f022fd462e8bef0c02057c5ca86050c0628cc43488610bd621945af82f51aee0dfc1b98b4116f6355c1108ddb03e211941278bfb1c662fcc83482671e52128c79588a715e63222719c7030fd6251c5098ce29aef057c5ca8c5d17de17ac8188b5e84ef0ecc0af8b950c0a180c519886910ca09dc5fd8d7716be0bd41be83e71eee402c12781f09aef057c5ca827717f60ecc7c08bf50c3a21dc51a8d1d210a3ae213bc3b318ba2fbc0af8b95201a2d7c13b861d90d243ba13bc6030c0a057c5ca8c5d17de0ecc8068b5f146621dc51b8a351326323413b861d086a185230ec213204a18561108b7a87db0d0406f8ab884ef2e54302860314661804434886110ca07c41f683e520260d0430e88a7052a322413b808300fe402416286ed11a90fb630286031466219443481f1049e21841f683bd05f62dec1c3833f01be4a4a1f6c433086a2dec1c383628767057c5ca81f3219e2d7c1d98bad06fa14c46fb43b38c0a180c51983b303fa3caa1d9d0cf16be07cc7c08bf50c022fac0af8b95162a2b4454585eb1c6635dc45388a50f2e236c5f6902717f6185443b8a37146a35fc4d78d1d1df2456469883ed076647ca6bbcb5f03e635da719c15f172a433c5af82f50c0a180c51981df03e631745f7860117d621a443085eb06e62dec6ed9257093a228483487971c662fca92bc46517f610cc453879717da34c452c8ee919ee2fc2867c6050c0607fc5194f818c0a180c5198f810fa636748678b5f121607fc80950cf98ba2fbc69f8bad02be2e54806c37d0bd640c27c0cd3f175a31745f7815f172a18143018a330bd63e04795861d201a2d7c1be903185ea40c443b500d90d2080c21183409f0334fc5d6860117d6057c5ca86050c0628cc4348e37114e2fec1f2843b17da34c452c8a5f12f224347c0900d16be433c877c36d07020cfc06f8b40a19f2fb421d913d09222d0462d81ad26a940366b78ea89f0307cc0ff8df716bd317630286031466080462e4d7787ca433a62ec60117d6057c5ca8b1515a22a2c2f58d7716be0bd462e8f810f2e1f343eb87d917ea1f0ca338bf3114a2fc43f48709201a289c4a48bad143a279c50888db10421ddc5f690270df237aa7c0c865114e186c39e4c5d82be2e546bb8b5f0bd63e042108bad18ba1f0c5f98bf1201b1c24a3a4c5d90ca3172805c43b10ee43bc1de4f8190ca351462ecc5d0e793dde1be8213087621dc1108a3516f6323494b4d779aee108c212900a9aef21a41a090130c3a3514453415fa92a28d468e815f1f01327e1f08adf834205420afcd7702be2fbca4a8a37135e18143018a330c022fac43488610bd6403464f94a900ca) (ReplayFast.packedGroup 6 0x56c618982c92b5f09ac0f855ad88e211cc00a55ab803a56a67ba850aab4f30d43cc8c3aab4b2fdc3218b4eab470e0443b559fab3e3102ad0c8a707961a4aacfcc25186e2efc61e8b8d06ee4a6aacec8b1115e551c3f79548ab370b34162878eab2b15747ba95949b5336a4620559993ee32d468e8a3d116221dc6205595803a142c28387150e6601842c595952b2f06a40d08690ab2b006400a8d87029e0b14349886903e1564e23b847500295646312958f82da053aac6cb6716be2d8c5b88b6b1ef65612ac5cc5b2a272f445fb864518291576a89855d01020064915814f02da443a705cc231c1630ea6dfc2f51b7d382e7058c34ab133d94ac3ca011e4956165b38b5f16d23d945ad5583824a049c0b980e6ab031c243a4557f981e2e745da8b6722c22d22abecba117722dac60990e5169955ee2f68bed0ca62fdaabccbe30bda2fd2abbcbe10e122f7aabac87108ca4902a89d5132ae71d6c6245571972255be5ca864d167155b669488a6aad7404c1c2c385067555a65ca85ed1725559e8cd8c48aa2715740418081003a006421984e30a1a10ac285806100c6053c77d848308fe31243af86910d961724a1d8d0b21022394a898af7214622c452c8a571dd234f4ab2c721111e54b6a968bdc9df71b9c348455d9df61d5c77d87610ab9558e84095619dd239743929559983a2fbc60d8bc90a3238c2aa7c64518311576aa7922b0796229c77d843309c655642ae85c12592421c3b18c5b1b51557e6198c211fc230faaaec39b23ad157677d954f0c0200742ae868c9b5330cc6108c2b187e49ec6d48fe0aab741fc4575559803a53e42aec55d2aaf1d8c284554f9df60074624875f0ea6142aa9bcc412a23518c5f454f98dce2034a884efba9f21d6ca7c953724560f2c4538efb09c6553c36585c125921d94aaad2112a891dbe1d0876eaa8b2f4caa28c3aa423420457b93e92422477452c8ee91cba1c8460e955397de306c7b28bc8aaa30e8419d521198322f5461b8c2f1fde484479253e995ee30f46148c31183e2fd4a9d93e8aa9f53e4a9b8601003a1a342ae92eeaa9b310c5fc86d5182d552eaa4852f2a5f54bc5f75549981e1b545f85547987a2fd436a8c12aa6f53e43ad9536aa8b310c5fc8c35182e30b47bd8f64aa7f2f4c5fc864d16a154f67fd8b4aaa7730a428c8bceaa6f53e400e9520aa2730ec6218bf9186a308c60b87990e4236a471750819e0e4202a85d52917c553e677d83130102542c38a8733189248ac28283d7079605140f8806504425504a7c550b9df6312491583d7079654fc345801d0aba14240a280650ad6229c189843309c6544c0fe82a305a20b9c117950b03e254dca878b6eaa6f2bdca9b953d15ee28dca9d8d7d1fde47dca97951caa6f30f45fa8c130daa54daaa1cbf70daa3052aa0c2e7054554fe624922b0796229c0a283d70c023bec27192c90d1a1b2c3b384ff00ca549421986cb15ee54dc0fe82a305a2090417392c72a1654eca9ec877156a421c627837d0a5e2ed2a9dca37146a35f468e91dd1fdd54e66278c20aa6f30f46188c1f0e0622c4a9acda90e4154ce45388a1081a23c2a98c22103e154be36a8c0caa5b1a9c606552b86760d041cf80e4aa532fd4a93c63d1825549661d8c43186a476c611552397ba2fa45f091db17c554765f78bf51c162fca77dc6e72a3a3bec3ad86e72a3a3bec43683132a461804346886b0aba1d949755523803a1b9ca8e8efb2a431d942854f4faa42548c7a78b3eaa4718f43218b44aa432fb45eb951f8caa2d02a8ed51b0aba529aa8dc6910796229a77dc3131df61c543998c49245614141eb83cb028a07c4032822f054554665bb8b87170a2e0c7928b7eaa2f148c2e54efb8dce3bec1e58691245610aa77dcefb0ece312437383132456180427f83d7028a1a3403285c303fa2334151885f045e07c2a8acc7f111e2eac3538bb0aa1b54345b6551383fe544c91584ff07ae0514963806504820a8aa89c1ff062610ac9da869110ca0f5c19d823303e1544634686010a1a142c2c885330b95543e61d8bbd186a308c1be929aaa1b2d545b58b6916ca314494d550b96da30ac6198c21187230fc5dd83fb0fd23ce2a84c41700c9541e0a2817907c154164e18350aa07166c3c6550180ca15947d854ff860e1e3c3df8f2329fb4b14a1154fb834a067c1f154f985921202a7bc19f0166041aa7acc2d0d423002a79c06100c610baa78cc47161d4c5618a83e28893181c98a4447888e112463a54ef941e280aa56c015295944263849108a50f108c9434a81860e2a02a76c60124563c1434954eb8d6a180486b88a10f8635140b7817924561a4c7828628a9d3202440593c4a9cf01948099084a9cb19045bd54e39d0a3202a70c07f01022062a6fc64716f55376433833ea9b708241a14457933a115a836c13120d953660d1830d07c63ecc1498274a9af01041b554d587e24db4a69d1e1077d53461878078a99f245449f8136a99b343ca65c8a508423512a64c3f11f31531e01a8242a98b06d41fd8c8126a1530e111836aa98311d423b8016a97f189c56980e2a97b088c1b054bb8d2e188aa5cc2e1048552de07e8360a96b15b43c654af87f61242a54d4a9295d52ce22c83dca963153433954af8352172416694ad8026005c4fa54a98b9206a41668014a94316f42a1549592a6))) (q (q (ReplayFast.packedGroup 6 0x2a8c27d83810856565c804960f2c36587446585c9002e142c03e8cb72c3f1d7c40d561d8f1a1e4443283d70d25586e1668c6b00f5583e346869110ca0f5c3c951b98026583a551d1b92b7613ec551872b2b360e0427e85032c26400c00989e91466191476f56198ea6206a8dcc4fb15461cacacd83812c3206a4801801723721d640d48013002e32dab0cc4fb15461cacacd8381089246e43ac95dd196e57be3048985002557760d080790c121a3a8dcd5fd2bba141a551d5ef070213ec55195bb0c02584c8dc80132baa48aa8dcc38109f62a8cadd91b90c02586427a89ccac3346ec349814f00c2017c9759442a3730e0427d8aa32b7657bc3008c87002e004cb0988cb2372585e94a9615802e57ae0098ac6a37346e4af58508ac271804aea868eabdf0e0427d8aa3059a315c63591b92bde01eab08cc21188256ae61f95ab185557be30092d10eca2ae2551c42b2b2e315c55195d10d1a400c2e492f52bd7018ca1d4aa388562a8c00b86930a1a2194aeec0632885315e1669023287513ee1c08c570e66577427d95eb2bde13f428194ed029a27a43ad960f80fa286c3259482ac1b04947a7560b9cbe49eab04ccbb2bce1a3227dc083058a0afcad98f0520121a4c03d83cb028a13ecafa52f380261704804c60925e532de65b8a1a94fb29f480455ddabd65774af754c9974630cc61f8c3929922db2b03cc412bbe21dab02d0131cef0c2c73b560391261a9c5f08f9917c5580617a94d4abff17a42e5528da90619045184f9794664a3450d46578cae3e5a8dad1b517d157f62c584d30a0d57ee5ce87ef174157e68098340abef2e8c5b682f5077d57d61518064a36b46d45ea55f39cbe38c2af8cb9f0f362e82af7d57318ad2b0e5188ac3144957b65d68ba9176a3d945dc55eb81023c14acb4e5b85ea396aab0c709207649eaa8dc12106b604a2704c08308f1315e1c08e090c0256eca8d94ed029a0f2c0a283d5114e579c3468c5708be57ac36584e30de227342e485bb09ea13e426a806525f647c4aaa4c579c121804a8d838129da0534af3868d0d960f2c45383d5028a0f5cadd843309c657b4af78481057e01ec27a84f900ca0a8cab0820918ad55860f986cb2ac236a2af7c6010d1a11c4ae988c9002e26a2af6c46f0c0257ac437886b09aa2732af5c9cd2bd313d4ac555e79e0a134c03e5421a8422d92af2c305067d578e7748e5d0e425562af0d0811b52421cace8a591dd2570c57b8721189d577e5c6837316e1342e4748d0aabbb1804312958f29d9576e32e8b4aabab563c31255cd81660402869d0d3186956865e48bef0c9a2d1aaccc39f0679559629c85910bc5546e70494ed03423beeac7910e9c133bec2158e092a36228446183812aca181cad055658856557eaea8693029a2732704ce091df60e0421984e32abe3124acc95cd0d961d94ab255d98026007aaebc65117d93b464378ed0ab9b10ac65d868d0c0e48e651589f52472275aaccc7611891558e50d86412905557e21595972ba6005c009850b1462520c32087652245382677d842b070210cc166845b08e20afc23595b30d261a340a683cb07aa01ec4538e08a06331845c4836f177531866288c609c13135481884e32abe1d8c3b286cb1c11557e365955f1c12548c62b88b12aa229640f99562aa4730dc61e959117f630bc5ea89f719f63d92704d5232b3e38244588a591dd254743209164aabf1b2c42892fb2abe36a432b8bab06ee2de232bc6410cae2f0aaafd5992b2222c452c8d6f10ee557a97dc87910d53bee1c095cd1df527f618289fc9df710acacb8efb25f610ac34986910c0e575630489cc9df710acae98aa31df5574e373868d2ba3181c304807c9df73bec00b8013146228cc31e8edeab9f194c5cc4aa3802e004c551850c9c13573c4588a591dd254743208c211866382461c55cf97f6190462055cd87025732ac7c0ad2b1d573621595b30d2601fc97dcf7525f5572e4cb885cab93303431e8bdcab8f1c847e48cb52ad229342d955b38c0e182403d5565a10256cc4588a5914ae3ba469e95c315ee5592ae2c52f2a91570e6118c351c1230eaae0caf7112156fe03f80830de156f65c98b990caa2ce2ad9cc2517d22f546218c2f1fda37bc60c55ab8a5e30e2acacbe70c822fe2ac8cfef18854bee285850f00362a8a818c5390b22143a2aed03117b90e062ae95952b760054ac892fb2b560e0297dc7150e6656c21c0d5910aba5654add801508e253b41e588a70c023c1434686cb0626116c21984e307021dbc62bd0810ec2315c6118c43186a30ec45887992a69315e57b8c571162296452b8ee91a7a1c844488d5b97660fec5b24c57984a2dc461e8bbf25f63fba1c0d5912b2a53b41e588a70c021574782868d0d960514add801508d611c422d82bf058a10cc2718da907024b7c62b876709fe01940fe82a298af1d8c2718da90d9656cc4588a5918ae35bc628887687030e046ad8c4287030e04ad19599146a35647f74d5b9ab6568aac8c55d2b2a56ecac88014ab7706a40d08de8ab73309461b8c3d171a56de1b9929aab6b197c5a95561a10256cc458956114b156ce5ea864b17f5569e57b95a718455646ac895ab8e32566aac8c07f2b2a180400c959129d956562ae801d2b2a56ac38a87332b5a56c400a814b03521a44782856504e2141c3c787551035) (ReplayFast.packedGroup 6 0x1d8cb108269148e089c7e28013278a4e940908adb14353f1637388111f892b6e43386ff075a568c1218a371f9a35f41f0814d13ae2c1c56d563188e611c43b1962104d2291c3c788112c6148a6a4192291dbd52a618394a8acc3566c134878f0f26597e2b5881aacbb01f440d565b8f260f5c34a5659970a1e6c5c35657994e105486b56559d5a2ee2b29cb992ca32e44b27c645172959363008c48ac9719fc3c685c9103559267158b94ac8f21b4b1d847911be3602b22c67f11961e32b21c33b06860c2c0725641ab4a3122b1fc3171daa3524009563b90d61bbc185807898af21c4769405b80b61d6c62b4d8d91ca363285dcc1921762fa262bc05b18ae13dcac5562d87463d3ab15cbc317da2fcc5f892f117e957c6b1595f1111d58ae755962996d63ab45b4561b86820cec1c480e498af016c62b875b2b49585e1c395e4ab4b140cac555859e823c92ab5cb9501e22ce2ab3d58516d54efe61a8bd317f230b47b28c3aa6a70b344664c5780b61ccc3958c5707014bd6182956a99e707c403d4cb78cb219045a04c578b2e559a241d5a517c9016e1c09353196e06a433f8c5700b631ac1adc5c9002d016e9a98381196e19fc62b81a919e651ec52386210d6e1a0433e859709c6142429e853900b64bd43788483139a1724b0d8791017a4a2c147835b06ba090a97ac6b503521a5c46586e700ea004c9d286ff2c52275a02dc1a9148e1d7c02d86f109062734b0d80bd01f62ae202dc1a91186232c37391f100b611e2679c5971b7a4bd400e9003002d32de9a983810b2e477c27195550a7a14e465b86010d6e1884a3d84f5277e1d8cb0b87652c5a33ca89bcc2118561c04ab14cf386d21ad4a3d86010d2e10cc24182cd2b36438c37f88672c560e94679956320fa44dc5cd8ded174144de8438ab5226e5672b0bd6170eca58eab0bc08100fe585c40d90e2ac7758ec166847f148e4934009856b0d2a0e349e681251571291e13380150e32291ab1dd63b08c25642b1bc129157158aeb1b8482ac2f06940d080792acb0c4405e53bf87024d4caaa8cb709ea51ec35a86210a7214f42cb91df0d2e138cb0b956508d2119cb158811002a4efab1ed63b10220054b18563b9f8a438cb18c01324995596a3d86b52c621d94ab25637ab36315c03d810510ce1a1405e5565a8f61ad430088f32c6e0b34ab2563987e20fac5ac5637a1c6233442f88632882566c342847927aa58ce05e8078ac631a5c23b84752c562044ac993beac573f1487193bfa74a004c9c8801f277e275ab0bc3810ec65552ab2c47927aa58aaa8dcb9b1a9a2eca02dc47708ea564c0e180131dbe448ca8d805aaaab165cb0b850ea6a70e0494a86b528f64d4cb1986cb035258c437880830b76172423f95650eca138caaa5635a0260cf2b19d6310eca0e042cb92952c2f18048dd96170a1158c61c0929526a61ad421984e32bc258be3b1958aac5b0694b15c19b2c4f048455c56178036585ab07c8372a89559647491f0a6a70e0494a86b50c02165c34b84e326a606a446188c90dce5594840960f2c4e005c00993a5002a14244eb875f2c5337b400f5627910a11d4977801b003a135443583a1062d583e37388cb118606a4b0796259e16588e00b9619802a57aab07c2bf10a258729a9d2950c020e049a9801b09a6585a9a9d2950c0258541c0947b0d6a188435b859709c6142429e853926a658643b2960eac370c3c188807cac1f1a5cb07961b2c434204b0ed5a72ac6313c3908cb5149a223c83ed07d182d1a1ead38686ac37238440691f0ac1f583c23c5619ac2a3c14009961789f61a52b0ac08103423c1434a560f88ee1194ac8c1c32a362ae29a9c381252a14f431086b70c02020c03f84671e0a070c34a814f016604849a98e72aac7308461f8ded1871556e4858ecca52b0e042cb8f750a1d32de2158dbd003613ec303869495472f843208bf2906f42044478a4b148a3ba468e95910e42556a343cd7d1a7a223cae144fb82e206840a74381870213ec55192950e561cccacd868709fa56ec65b883725e6588241bccb72b3632ec8068de900fa09a41e5878f054620dc40d4cb78c0232dc46588c90f1e0f4c4354cb78c0240346f4826907aa1e3c4638dc28d0f13ec94a872b2b362a8c1c0956303524bcc343875909ee32da343d56303522a8c27d92950e56566c9798687070257f4b0e85c9002e27a4b0c91b8aac713ec94a872b2b361ccc5518381089232ecb0795dd2ac51a1e94a872b154613ecb0a88cb119258743c7868707a6370ab0acaa308e613ec94a872b2b361ccc1c084491976583cab1ca3100fa15948cd9562a9534b141a05295ac2e586cadd8aa3252a585497984fb070252a427a962180fa1bc2a54d5bb25e61b2c30084332376587434987e70b9252a41eb80170f2627a437f9391116e296472e8dc52905585eb0d95bb15464a54b0a92f309f60e0446586e718d65874b0b91baac2b4a54b0d95bb1546020c23886f0a52b586cadd8601154613ec1c08449197637a4346807b13ae01f41e591bb114e4e9494a89f5272214bc00f875f2c2a448a94ac38109f62a8c65d844900f601f4add8de90796229c9d283d5201a09a4300868d09c611bc22f8b03145e4e44380962110be1e144669623196a28f4a309294ac4747dc39287a903e620ec00f56218c021e3c463886aac37)) (q (ReplayFast.packedGroup 6 0x332a055c0ab007d5b2621a8baaad0f5a1c01056c597022e148ed8b868043593401056c18d4e303ab56cea716be193c59a55cd97ba5ab45f34fd38f1a0b1c3c94ea786e60dfc59b450d9736320c5c04021ab9a58bc3b380211d4e1434b60808100fe069c0d1881b1fa62734b628867271a2ae2b62d64b2d435a843124fd389fe1c64871964b00ca3f4c31256c1ac5e57340108ea70a1a138c7e886f1010615ac3c687910dfe219c38c928b04e6273414996c10c425a4ab60d61120fa1b2c31283410d2e1a0405e9087157254e455a80fb1bda5b045d08b8714ae3f62af5d5eb0fde2e1c7ec8ba0abd72e747ec8b82a93f07f41214dbd84c6527c03d450d9b7a1434215806100c61a4c8aa8fe500323f443788fc58f22020c1394ea7ab9a58bc3b3853300421ba429c8fc509c63124b628ea710ce5b24a3d867f2d7a5a64af556c989c658bcae68767004214cc29c8fc518925b14753886709fe1ba43128fd3015e0194b5e96c7802a2b1ab62c6e9174630847858c3f185630e489b88130e021ea434b969b0e42189450d8cb501b22934b3ed36d16d93a9eb1795cd0ece008429985391f8a3124374967d28f63a9c33f87192bd65b0e4099022acfb58bcae687670a6614e47e280210dd2312427f86251fa6019455c92d1158e1c6413681fd002a527e10f81f09ddb004c7764fd381ba2ae2776d3a5272200544eb8eed003d0086b1795cd00421d9c9da84ff0a7a016c2718fd30d2e1adc310947b2cfa527c184830b249959f6b08907d11d6421c55c9539156a5b0451b8a5710ee56741b6837306fa04947de967d279a06641738695096a15ac14e93c50486088ca6fd4df16fd58f60fe81f0a5c7048409283a503853f4e346856b0c4a584c7e9968e804358bcae68767276a14e4299853d00b6138c97186970d6e1884a3d91370042217c43188712d7a58f4a4f907d226e2ae4a9c8ab52d8228dc43b836d206206f47de56c19afa34f4b5f8eab0f524f0c5ce549f8412527c19f56bf97423aac5b556bd9026098c3c740219f8a235440980210e321e1434a966d2c7f052403c402191a223cc46a88131f8a21acb5e81e9004201e405a80b9035606f455c41e985ce07b40fe81e9054612a412154d186225342010d3c5272a0054010963ead7b58ecb1e56a98f524db2971d5cd0d1e1a34b178767276a13fc29e805b0c4a584cb478815015a065c0cf87890f0a01e40fe92e310c607c4119812715714b8e0cf81972c7623448a792e311e55736b2696a8a3f757348fd56bb98e24db2ae6c22306c60dac1c995ccad732354b53868cad5358bc27196a92c523122b5bc20906755ad65c0852f170d59f65da967d177a5ace2978bb8ad6340c4a8656afa6da2d8ab56cbe30a5e2f7ab55d4e516f15aa634b9620ac5358a4a7696830c495a9e2e18f04ad4b0a4c1a056a3ac5253b431286e92b1d5a860698ab8ad3f2e3c2208b72ad3b0fc41e1569b8e3209b43c756998e32099c3c95697ad261892b46c13f02925a340325695977e2eb47158bb0ad271a34b418692ad23165caab568f8d1e584c40a80ad2d1b438c03c53dfab1e0d02678ccf127bd5a2e5f98c112cea363ab44c44b16f15a1eb39967f2ce63124b42d4ed218a5a0e0d1958e952333ec6468a910e9947ee00991fb218e0daa628cc5120622d52b40cba508962e2ab3fc68d2c5210aab3ecb9b08762ecab3dd1bb0a12165c3465679974a10ec5de5677a5be2ae2b3acb9f08762edab39c6b51b7959c61728850acdb004c0a756298d1a584cb07c0811e095646b0c8f0a908f1c6c0f7801503d6203c4678847059d4f2e21a8bb2a5df546c4498df51e3d20de9e58b6280b720dc3ad805aa52b2f3c5fa864d1699371e1c088af1cbe371a1c0c3810fde1fac6134dc7915e296c760882918522f3c5fa8dc718610e0661487f918610d6eab38e9b2c51016e02d92ef06b6181cb0a84d509a620dc1c086970866138c94a86b509ea59b4ad395912c1d59be3658694acdb1d8441b566b873a0cf2ad5c7650a1d564630395ab10da5642977c8370eb64bbab34c86f10d54bbe1c0859725de20dab33d081149629347748a130e42307460f8fe7183558de3a9875f0a1158ce34a81710d910d6e26a84d30c0e1e4cacd8c6b07ae1a540d4835aaac7308461987032ac557863908cb51afa293450f8823187637d461855ab88e21b9c00b55918d2a0f544354da997020dcc5b24837989257a441b4b0784d21e4a523c5cb002d20de62495a50702312452386b50b2e555c475947b0c42016c21984e30a1214f441b845d08b2102417395e104d259841518867047a0f8425e94f7024a491241bc6b528f61adc300869708665644b1b88372cc21c6437f8867160e12040d2814b2c652c1e2198697106e01fc166902300f6070c34280bd020a3ef41b68b072c0e21dcad54b07946e28d46be8d1d2b3a309461e8b07188520dead38da92a1a20dca8755918d6e5642ad5d5ab1841555e3ab9556accb2fcc36a8c10acc71204b0ac1a92c2958de18392c529520a4410183e10296053403d8480ac63219c38c9632ab2311b4ac854e9a78a53a42b58790948f3124ad28a46a3bf3a6c7b24adb97f22dbc5c58e4f16a1291e1c08c4900b6117c35b8473038651ec35a86210b2e1a5c27191df0a1214f429c8a47047a58da523c46f08e6117c23894a92c62) (ReplayFast.packedGroup 6 0x3bb27cbca890042548480582691976016c39587330eba46e41ed83131f2d46e6346856b0d1e052c80582690f1e4e5465d8cd31b7a58f48dc4a89ac5e2a22b58c21f059d53e66128c371c52310a7f7ce29187d2a26010952100b6003cb6b977529f22a248658693028a1d9ca998feeaa4b08841b1823d03e13fbe365831309c654947f795c107ca0f6c132977c9fdf292c5228ee91a3a3fbca86c38111592a2618984e30d1a1a3cbbb842b028a09941ed83e5082a0a6420496112eae217cb1e82212a1a5ac45445757ac2207f43b3853d09c60064435862503d6038c121970d06da2a24a8654f9aeea5b5ca90802100b65b8c0a597570ec646eca7c8015101e09ac10f82e3059d5de66469344ace3203c4709670aeaf0084a9096e3028a052cbba83132dae003c02d87670a7a5d5c373801504d60f6cbbc84152efb019427f8c48aef721c48fd577986265b8c0a597570dce005413583db07ca087c0a284e3189213fc03281fd2eca0b6c204885f048647ec1b6950d1512543e6198c3f1c523082544d5a71512543ababc31309c61a34b5c97770a9a217c438826503fa5d941ed821307ca105420495a72a1a5d5ca8796672b815dde346868f0b1605140325757971230cc61c9757187d5dd6a9080212c12432cbb9d00924995dc601f804106da0dcc1b08a2caedf052c1f1576daa420084805976b882a229a8fcd1f91ad5354e72587eb1aa55da627196090d96275c00f89ed23b627d2bb2c26503e15486300964d2eca5482bb3c3811d115d96b2686012e5d39463cd8e511f315d8e11582cea8bf517c5c35573976a11045c15535ae562f8a8fbca0f0eed2a561fd8f98908f09c41f1400f8042016c1839573001e165c310947b258a3dfca54400faae6180431280d90042003cbb1936100b65d948dd967b108e273400784e3004255cc9b086012ec64b7c02d86252eca59ec36591bb108e4b243b090812a46569c1c095351159211e30091550c4a036496f830710da1b9c4358a9510da4d8418392c903de211c1ed953f2b4e0f94ad091f7196a2934ae0576581b20384bb1830709fe5d94962806510da0f6c435826504d21c6abb2c30709fe1d7c9628065291a48e2bb1c3070e561ccc282886b10fa4b1aaaec307080e5572007c0212ae6180402d92df0c4a038406c800f09fe3e42007c307258a01941ed8265001d5d862818f90ab530bbc1215573aae656a2bafc6a717c138a67148fe0aebb2a8c61955afab5e0052badd2c900fa5d663c68fd310355d5e7cc8a4b1cba35bc64b8c2b28c22ed2aa5c63d17e14846a91954527d2552c9084fc58d1a1a4c8aa8fd11fca1bc400c8fc51ce554d6a9a95a0ad2f1804b4b57558a5e2e6aa9dd53b17e9398e7318358ae9b1804b4994ed1e0a5cc6040958e80430084b98973d0eca5d32ba9cc172ea32fe4ba7c64916a15d3630091bb0a12165cb4b574b978e2fb4ba4c64d16895d1e5e78c130c8a2fd2ba2c64517e15d0e32297418cba2d02b9fcb5b16be193459a573d8eb60082b9dcbb5086a2e0ab9cc013002a0c5ab9bc64517515cd63228b76ae630084b989520ae6718f45f3573180425cbe3ac95d79a0a2f0caeb8bd6ae5b5b045ef5197a32e2fe2b95cc3b0d4e304ab60d6c118595ca61cb8364ae4f0d0419d83a301c95c96434869322aa3b529f2d3e51a995c8e69e971eab9f573c5c946418c822eb2b90d00f14d15c7e449971dac725b445ab571bae2a4efab8cc3090616286ab8bc0fd27895c56449888f1e3e1e6c5d08d4d17715c4e45088a71a5223c2b88d17321da22b2b87c0f121155c361b1811506d55c2e5c8843b17515c1e5ef8653181d59d645897072ce95c2686393c506c15c1e3fc96f8ae0b4db45b356958f36208a9b5d01326d53fae7f59695173d5c0e1c08d6aae032eb43208baaadff02cc01f50f3a1e62e9ab7ec86122a95bee5d28b990d4e2e4ab7ccb9d08762ed2b72cb9f17222e74b728ba0adef550c62050f7a1ee2fa2b7ad5eb11595a567258ba0a37346e44f45649ad2a3ae4b248b98ade705fc03252598ad64962b78c2632ddf0b74151426d84da33ca925c56b24955bb65b8837d177d5bae182838706755ba63c696e79fa21a32679c78f272a33cc40d56e59eca2e52b71c68f0d261b9c78256e1877a5b7e0c681389ea7303c6e28bc6850f20a41438820996f120c65b8f52adbb0f0c1df82b104b55b6e3c482670d225b6609f8064adaf1d74ac556d58026050cb69d6bd00c95b461fd8b8ead9f201c46956419a1a29ca010d64100413e9e0b78fa69e6f3cdc5eb56cd9822325c607528582f24a12b65c1bf0241465e8cb8bec9eab12d425c83a51ea95b2678296a70dce234ab50d49503f15a3eb648b7880435934010548b85f62e22665c2fb1361008601096732c5e332c04091551e0a15944538d29114223c401096731996455421591bb218a02fc45080811e0a159445383e50a7a34a448581810dd21a3cb478197033e05248a787e70f0a22e403c948b024e21ac0e4836d07260bc48928aa516522e8c6108c2b17ee2e245dd8701065225ec4ba8cc3191a1d243a38e1704325a1e0798b3299975a1c01096732c5e016c3b38c49114e13fc86288a12c260f94ab6890b017e563c0bc88f1084e48ac45d88bf05265a6ca29886701564c346788ccb2d42286a665d6a1145e28b44f28ea906ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6cb1b83a10412585c77383431abe48941f28acb1f2d58dead3908110da0c5c34383950446280c4428ee72e3622fc5258a4d059e3ba4509824f0e4240645e4960d8c8a3032af1d21b10ce2c1c3b2921b062a0c346af84e30a12005c13083df07ca52ac9128f9724230eac0914f97ab4e4204a9f95a124462262776c00f28f6016c287886d0d0219f477684fd004208f418a8a251f2e28ca8fcc50f001e165c8fc86b5242256aa6a0c8e51a81484600791f90d6a5cbc28751f98a1e003c2cb921123f256aaa91c4b910fe12ca8fcc00f28f647e427a921113c21b2c34b84e31fa2578c84095452a46383c1c093ed2bdb48b460d51f9801e1a0402d91f8abc7003c33f8c6b0f2209a401052118eb6143a8fcc021047a47e490d49e18ec2143e62495e9001e016c0108c490d0251ec11e9757243508f6189826507c5003e007801b0c0e134c26a89e10a1e08f43464fe5ab1e024c553450f914e2284349915525f60f3c049423d801e134c26a826d13c2181c00d823d2422578c3b296e31fca0184b51850eabc713dc27e95d6ab87580c60897151f3254d2ad4d0812bc54cfe437933e847b003c26986070d2605148aa89e100b648443738017047a52324f2c30710d508f643684d509f221ac03283cf07b20b6c4f282a3117e08f4442555fabda2edaa46c7652bad484600784d3291a1354136921113c1555e5bf86a716f154eebaf8c10a423138c3b2875b2421548627b95d6a9f32f8c5fa86431699531e54a8bb2a46b52ac91a8064a91b1d844f0450b915a1fe428553df81264f7a8dacd1d291a46d24f0c00f13c2562a9e5d3cb1735526e35393e4a91b59d445651d99866308461c879923b14eee45384f929354c2e96283daa3b330cc6108c3923b23f6a92dc8b10a16392ca2f523584c25bba789cb8908822eea544c223059d279613097630545278627a8c4890f316ec2e488508a172edc6e98b8484db181c8aa92591fa6005a073c2e12d61003e5449521001e1d6c3b2967a801f27941368a892a420084007805b0d96432c804869322aa05141e789e11142235c43c887f11c64bec77686ff139a07ac1b1841500ca041c789850b01ce14f4b064f1389c613fc7078f13244148b65f78c1f184a55647bd8c0ca443303c7eed0b717e13c4e7898bd517f6309461e851926153c4e1c088ad14b23ba472e95591c623f6c3cc953a9c1f309c61b8bcd17e63044618838118c33dec6e249e180422794a90826d21961a4c1e7814522aa0f94544800f00b62784630886d0dce00547768e0f03ca07ac3b2850900c610c49b282e1074e531a776c72b10d5334e43688dd1e25318654489e504da0f9436584e318c21d6c84094f9070222b452c8a571dd234f4ae095c293c3432c80484e313da28ac6698a3313c2007c3ad95c10f3631c47ee4cd38ec2334a4f2c26d15125484010800f00b6229c4f296092eee0c4ca4649e589c6432c804869322aa051477686e713ca0c4c9dd801493cb27b44f28a2b144a28cc4f0801f0f361d6c4eb8fdd0e0637b465a86a7149a28c463f8a2f26ca038c31249e18ea61d7c46e89d713d22784491879f0a321f9c6644eeda1961a4c0a284e30ec2334c18983db04ca3bb488fc76524213bb603287590a0a575a669d0cb20121d6c91c426d95125484010805b1dda447c65d868d0d1e402cbb68cd302960f4414e826d10da234446a878525f509b62c596370ad6488438c826ca443162cb1b856b00f6206c3c7872b2471447e7768a890042016caab911f082e1054450806511ae162caaf511f80b60084aab8c611dda0f9454484e3244233cc51289e11466007c5158f9713ae1c043d4911f0e41488602d80212aae48b4bb9922d00b60084aab9521001e162c2e0868b1dae10aca558625285205e4910886aa45b016c010955715125484007872b0eb249648dc95fd2852162c34583e31b8652ac134922102f23542776ca892a420084007805b1ece31844538eed19761a3c80589e500f601e401e807d1456051413483db1b720bc4431830d103648d44688a25145e48b443f92e101c6278c3128f0114613bb6630805b00423d9c5449521001e3bb44368cf3144a28cc020807b007a3e5c92d86932ee2219c1ed808704d21e1c491887f11be56a292dc76523753e5e3ac925a9ddb318402d80211ece3bb47cb9773a01248e2bb8c79307b221aa7cbc68b07ba0c5491c4eed98c2016c0108f672a421cac92c96e90d160f7418a80790de131863b08a8995125484010800f00b6138c63096d72aae58bcbb98f971dae402434991551436279403d807d07a25dc443b8791146e206c6be88bf11423bb27cbd1b90b16555c7cb8cf324995dce02d802115123184aab97731512016c0108c612aae1a2c1ee9757862a4932aabd2c90d16211a76bc8670d163b5a7b3c3131ecd47e618a89cc9f2f46e4345884724b21b2ca1483e304d209bc032817923f23e5c97951f9943647e44f25429862a0f3403d9312a3f3007c4fa977123f14d660bc80bca5773bfc03251b98d260f443c948478626211a7cbc1a7017933ce3748315029a490c9794c6195125484010800f00b6138c65d868d0d1e402cbb6858b0ad6052c1348f972aae31841ed83132852286c03d977123713186134814b1976334c204829d18c233cc38c923898c3052c95d912315fe5dec63091b9a6b2) (ReplayFast.packedGroup 6 0x17842ce5509af4a3eb4a8457b19216229abd7c9cf00895eb696283072f4b0f741ed81452f494d0e3da934294871c5c52157ab8ca62c72bd4c6d70db231d464d86ab07fe224abd3c5870e415e961348064af4700ec01c874caf4315942ce532588064c92982c6a9260939a62718e69001d42962d58e5482cf22b452b8a0f1a7a296477493ed260e3f847088ce10b060a240b385a9214a39526ffc7f910ee53c451b8a3d146a330c68e8e3124f637fc2d78443032601cc492895f137e086c31a81d513615e7e99e886925794cf66be8d3d267918d62d786350996147abced5491ad55e6e0078622af3326ec27852bd941e34f46fa92bd19c15e5e3fc8bb6af2b03645355793af26083c653914aaf270a743e18711040e242c2b29442af235bdca86578f994e229a8d9c60123655e365e58c291c46303a854cc31182242a4410578b85f6396c70b818b0142270aa26c381190651345bc57898a9a1dd2bc3ca1314b55e1635786ad12295e0e34a8171220d5e0607d803eaeff31246318ab8aeeb1c2c3a34c638c02318abb9c5a50b5e288472e8e308bff002c2ff532f9afe34f49b6932f19fd5dc634b8eeeaedb1d7462d51b7ac6e51ec8db576386e62dfaa73cb5d06e62de2a56ca2f29ce278a958c60129593afe9588ebf145952b607094ac9d9f265452c83bd115e093c767575f928244b2babc3f105ea0ef2660ccc106555cf62ba80648e631cc4007572387e2378ab8dc89118855c56a5594b2addf0dcc5c556b1916222b4a2f87ef2ae55a8eb328c48ad230e04457567588120a541ed56658c02188ab2bc3731ad552ce18694b29e273c4c6205637a8f637a2b0dc05f2436103c0a6961aac4358845e95633828a10c2b10cbc10d4e2f1a979d2f3197550263739408abdb193457d4f978e220a74b308f97229557a6b2b88a0abc711b423580149ab334746ac954924f65992af0c31307c60b3c0a58014a6130c5498455aba6c2083c65355a58f1e566c40d555b8ada13843c685c72eb15486964827103e215ac3c782cb1035373e6e788aea95b51ec3144845860e05344228cbaa7d3082ca3d53d18c0e1a3c34681450ac20192985cc351cfe30ea95ec6970a9a1a32946c14d1976486c1ee869528f605f42c686c8a4a31804a3d862298fb31f403e439b8736539a891c0132245493618692bca3f3202c92851bf8ad620243c6511f880246fa88dc3070c0200640a68cbb01b22114359820f29513fc690d947a95970a74a3d4a478ace005a4f0c06327a1211634a858d258a20ee74883e1058a09d2399c8fd12c91cae14e84308a671c4c38a803e80b730ac7188c328043181c00b814b0d29003e2998021001e165c02d95aa8a1f2eec1fd8b6c80b7008402d95212e790d6e7f890f280b71ccc39580210a1e003c2cb805b06b614cc3ac919b20ae57f430388d72c6514e65ed85d5178114ce0108c4886b70084b97835b0e661cac010850f001e165c02d883b194e1aec20a90d711e248d442285330a7213dc7cb86c5148e13dc75089e0908b57f428385e9160e181c26886c50d2a172c0a5801690770084287800f0b2e016c41d8065028a05f455583dd10d20c4c18a86952bce15b42b5826f00f22112523c5cb0d061a1456549e1908a052c11e8078908b448c00a928c90770084007859727a10d6e39980210a1e003c2cb87552bfa141c30384d10d2a05c40a5806506b6105486b8845106a291c41d435b80421d54afe800f0b2e0d6c2834687ab021d3c28c8bcc86b7008400785970a1e181cb1940218a1e003c34b805b0c021adc310947b0d6a278488f886d20ae446c46a887f11be1f9ca56835b0042006c26984d509ea1a54435812b279a053c178808100fe065c40c8123192600d41278293051e0a441a1824304261a1c8b7d16f182d28063228bd28d0f28048fc8c29176a2d9c5ce83fb0d0e14aa8fccb0f2e46280a500cb651736546c343d1e12d390d6e4f0850f001e165ca56911f00b621b446a87e720ae237c88d86b528f618843008697249a1d9427191bb25d61a54bb8886b1da20f3c1ec95a714020b4415181f306b62fe45e98c2d27c2308a1adc35b2b4e4204343888f1406287c525955f2a3225e49c14a01ab4e4204af08bc917de303460f8c1b1b8a2804710511f8a1e003ca56930b0d6a1adc300869709c6447c010801b09a6135427a8695029e0204bac90812a8a4fa46f695eca23f278400794ad26161ad402d84e3223e51ec8fc8269192552b63ad89e098c31b1429185cb295a00549c88edf29060e0400f89e913da1c24630530b8ec22782926d4a9060e0a4498549e1801e1ad428785970d2e016c271955b2b4a27843b384f500425884a3d95e310ce1c6490d814d2499578e35a947b04d22c1c34292b70cfa4c3aaadc00f0d6a1a5c02d84e313c256943b384f5004247e4b105429843e58f28fcc6b528f63e5c43387192436053491c4f97960e09a4342856b047a486ca1483de948f09845234acb8d2a08f490d83152bcd2786af49691001d19f6a5583de8a1f143c007867d0b2e47e443689e1194e1ad446b88a3082a008400d801d09aa556c8388f4e93c3143c007859713c22b2cad54eed9bea2eda565c50f2e5e27864f091f91dda003ca3d86210d6e143c37486e700b621b4340867f0cfa165c34b84e32bc6008400d801d09aa13d400b886b2d86)) (q (ReplayFast.packedGroup 6 0x60c49288dfeade358bc47897252dae1d9c294805b12be42046b08047302e60dc5db87992de22282c1bc047070214a46b0800f30623aa451a8d1d1d72228435c96f1294a1e645cf583196d21e6488296f12cc95c96b17895f0702016cb92979d976a2d9c1be979cae4b58bcb6b8767302e016c4af908111e2228c3cb85291ac2011c45296f18d6a5c926ffd7012de23aa26b0c381164e2ba46148bb916d630c41be8dfe92bf016cc0b962f0ed235846158c39177660c41f288f109963294c1a44cb8fde1c045b68aed154a2e8c21d82f51d72296452b89791cba25244c98d931b32132cafb83bd014e074c157890112be25a410d91ef1cf960d6a5298338d722282c18d62f302e23c4bfb8c890d762292bfbc8a3302d4d7e52c8a5b1dd23974760935e9ac3016cc0b86631eb65fdc1f2983130661e5c6448ca502f2443c6b05833ac5e23c47ad88a1302d5e4614e829904853586bc88b2315c22ed45b38bdf2df22e741be82f510ee449451b8a35019235fc4c98d1d1d7222c46b18d60b0635fdc7ad805b302e58bc6148bb916d61c041be8877146e35f473488f1114232240bc8a6b23cd60be2b294a4afef3d6cc0b962f306d5e46b6b962f0ece011c02d9725ade244147549700a20b44145ae56f18fde28dc51e8d7d1d82330c9afc8210b9a1c043f78e6926bd241e7998b8f120e2dcab21cc89114d3d6e74798169eb3194c5f149fd8f96012416d94530f26170c40d45a388760f9c17a8ece80b7605cb6b962f305e30ac61c87010fde3d6402d841d0732590c45385a318663cbcbc88dc12dd60cec5d18b892e4a60d464145a387321074c18841d114e1e5c1cc81f303fe1c8c4fb8d1d0b46181c30480908b47107445387cb19121f24b788fb913fa2e8c6418b8880b760bc7ac8b4f2c5e30e4c0b83190cc63d6ca26805b070e23c445288a10826242c2c797912bca39b4b49405b98661e645dd8c2b0fde1c045c48f1306ea49ec52c8a5714b6297c7748e5d141e3b0448687210e46016c7b98775104215fc93585a303f239544e48954a89b1ad45f292078caa30527add62f3066605a7acd82f185658bc61c87ef302e5b5c3b3839f008e3d6420e8f5b2fee229c6198f2f2f22481cb75833b06862e8cb9280df289a60d62a68a57141e4b2abc8c79718561c040f9872313ee3474bc84f59adae58bc3b38047073e60bc6158c390fde1c04c0b8bbb306630cc3cc9835306e104c5d18eb914b2296c7748e5d1d823d62c1bc8f1114960d6b179817306630cc1cf8c2b0d6a1ae46538be512160824aa18bf7067617b41788d06b06723c4a1b582fb02e5b5cb178767305e60cc567982d883a0e6402397f7114e3cbcc16920706760d0c18597250612037cc1a8090b05b0824c168064b06b4edc21584d70a855fde1cc841d0d72329c10482e72fee4bd419d8309044e0b2416184b511360a8ac19d817305e1074b6b962f0ece3d6cb2188a719121f2cbde8c48b0630cec434841d06760d0c18496f1883a229c3e48c890f963ee406a96930ada02427dcc1451f7253f2b21c399083a1ad465386bb0412590a7adc399083a011cb7888a71912036c7ad56f1a86e107435c8ca71136082417397f72de24bd4bed8226b05f605cb1788f11d1e2284452890b305b1664bbf582b88920184bd8842506760d0411980d502da2a3434887190f0607c2c13d827114d60a6183841326c2609eacc80db191137fe6ff8d6ab04b17942a15437a86e4a92c11c315029a4c241ee82c504d21174a3d92f2b0432904bdf5817b02e421ac0fd45728f5605eb1796d72c22313cb1796d7302e5842c06c60125be037c631980d28f560762978c12a973087ca5c4e6d8c0e1824736581b810e090ac0cc27103e1605ec0b9153a2a6303ac0bd819302e305ac0cc52f1826605e3239810b02b05cc0ba833cb0272f8c2978be6b0232fd42978bf8b01f027c066580da8ae003ac05c7bf2fa5602610994f0aecb0c4cbb258079e465f7ac02c31307c15f0e0a286930b825f0a86cc1a921b15f0ebe183dcb0070b141ee580185ea289abffc00f0b3939263468e490d215ff613083daaff71ad46f3933311423674781816f29da29aa454c7d5083e22a2bc4ccdd2f113b7e00b8edeaff33c8c4059022afef0e641048242ad0b5a14b3257f59cae0c5443557f3929217b45fb57f1882a09a4583886707c15fbe1f3837d091d5fb65ca82f516bd5fae5cc82f516c557ce5e186d5178d059e5418b0d179a1fe445681672be54d5e1879356a96b401430094b514361f04791856d28f6133abf4cb5722e62d62bf3c30d08b25f96a5597a4a0f707d4b6e43f387e641ea638c81718e218babf1c40f04120c1c19d57e18c5e2452befc719237e5f7c00a5491803a1c5ca4857df90165a6abeec5eb0d1d5f6e0fe826705455f6638b856d14815f5e5ce8d4d17695f565c88d4d17515f4e2b292c8a80728c43538a24a51b0c54946940300255f46a7e85650f2550d6a1a8064af9f051434a54fd860e53f403257cd830e1bf2be5d1230296486cb1b54b5a00a286c38b94b4a00b1c6418990048313062437e57c9a5923d9c2b294aaaf8f0c5494657c5900614743a357c388b6117489157c188da11ac89157bfa8f64032bded47b2f7718040708624af731efc2b285e109fe1acc2ce57b7902a1892181c30316655ed62d18746af67) (ReplayFast.packedGroup 6 0x1acc52085e50ada149ca0e8a4b1dd2313c5678701008e39a42a1541d9dde224c1f282e700fe5f6c3c7807925165814b5f8abb279e223a78fc8d510be584c34b947b148215b42938f1f09c6003c3cb941d14963ba49e18c4ea83b3bbc0074f1f8d661794a038ace9ca723cc234986a9c9334f450788911e3e1dd43f48ba10b662ee24dcc0471ca51286624962f1c921f6c00780810ece016c30088f3094261b44dc88d50b861a3434a86b71daa21aa4dcc7db010223cc250908110e2608c8a988f3090a1834ad387db0a521a5ca3d961d04f250745088a211496223c61d8c23174a30d43f4877710464b2c12a82d713724812a0ec2e70c0202047748d6f10ee313c567836d0c4e33dc023941d01a607cc12184af18fa079c151586d810223ccc35c8c12aea127c251941cb0b31a5cc2c541da83a2b3a250c6010106020442f8e57094223542e1868d0d2a1adc0a744a19cae1804250849d30b213eca3d8695148e1c6c0f781e505453926040962f00b620442b5986b30de392453287e510ca61b2724c0610b363922c37d62f30d615ac02d881101061e343c888650e3209ccc36c9e1190d61ae2b5805b1022020c04087670c02321c34a86b728f6563c0a788f314820064173885f11aa55d424f822730d60a7c121853d0c4d61ae300800f0c4d61a646c97fab0cf203c23388d2b0cb2b4c3ee586388e601e4be3c6092f8d618638891beb0bf203cb84585d832e05acb36585b8b1a1a52c2ccde914d60684ac758578f1e4a2c39e5855994e1f5495554b58b32188a679cf0b101e11c4a5a8cf330a70c547f858518d4e3052c10c56b3041613eaaa9612b09b3c8c8df514787d634f44c985b3077a1e5c8a34aaf90e22abac25cbd717da51545fc5849802a005c4eb58478fce47ca7f8c6811fe16116a9d8c34a3e721c48f9583f999e21c4c1f584397822f0c5ad85ed300161065ef8bd71d6e2f02c1fc0810106203423c88d2b07b006c00e84df1d9938f6b3680171c7960ee5238570b07311d4467552da5de5beca96953b0f3e16cc5d59455176160de1d284bab06b11c4802807aa75721c49d5582dac722242c11c6010d1e563c3145817815a189a136c7170ada09b2958c05f25615f56bde8064af87218c19e56f197a65884bea56a390e2233ca049592ab7311a437488d29487181c52155b597f2465c5d68d4d172955b623995ad002e52260098a30a40f2ec46a68b98a35b230ca44869480b758bc02d96d71882605c60c91ad240e42f45f486b52ada2dc4b518601221e188c27185992e9a56e43ef830d08b259d2ab6d81700b65b5cb178c19235a481c6208767305a56d2903c05b18323104c0b920719121aec3298be92b6a550e06e910eaa6f330c76087f3161e0aa44115207a35a605cb17800f2ada016ca9b51ad80b63064b6b8c25185e1c04b178c3d18822bd459898170ece14a45df88f1240e30dc3cc87e9235a2dc4b768ea925363904a788d19147a28d40fa85d30ba23b046618c8d104639fc16984c10ca613c44d98bfb289b256449091c1043546b6620895f2359481e5df8c25185e1c04a1b8b711d5228dc6be8e6928c646cc5f451d9a01a155a4afc6b50c0222944508413121616642c78483ad2629aa02dc05b2dae54e202dd8172dae58bc02d895f2de230ac61c8b4f0fde120c619944d240e2f94300954323b23dac2718a5714d6283c8a792cb0a9a1a4abcece55201b27244b949bdacca2f92241d6f1185658bc61c87ef0e02257c5a7805b16da2ca45768aa5302e3054241879719121f2c0ab979d00ee19545f2900d1746550c5fb8d61115a17e42fb8a5914b63ba47608cf721a226f2806c6010d7640340a298232f861a4c189856d0065298e3808a62af3b1da45b68c3911e22eecbfb979d17455fde64486bb099732944524483b02e58bc00784cb090655b630086b514d654ccab685652d25298e67b8a630e41120e4af96f10905132e3b4962f2de230e4615805b302e23c45dd97f707ca60d426558318bda3582bcec3e709955da630086252cca453ca7657258cbe19645ed56f192be2b3a9afd3b70bca16f43c6517d84d24c22844c6b9294a228a7e2cca711360b9c25a4ef38f3254345798d5314b2084c1688ee91de6090a7adc2c303ce089a4afc95f00b62db461587011eb61e5cb6b962f0ece550c61c87ef008e4d7c4564f5bac5e605c0078bf72a8630ac61c87ef1d1e59945f285ed2a662e8c6b0d05d2111257e8a996d72c5e1d9c4af8d611f8a5a8c38083a5008e3d6c624966509fe39a43ef89f705ce0a7c67d917d04855a8e0078f5b2d453f16b6b962f0ece605c4af96f1081a34a420f842100ee1ae42b2800f0b3a176cbac885f10ca3f12b78d6d72c5e1d9cc0b895f074a011cb788c89037e04a406e8c48ade33d6c4539816a3cb053403e4d61ac5e5b5c3b3981712be3584618870123ca2f8c30086b525a2189431180dd09fe13d4ba68e692ed227dc1898d1d24f6003c03284332ce935861d28d61081a34a403b86b90aca003c2ce85db2eb221944509693095e3ef26b0cc13074a011c6b088a7191206fc09480dd1eb1358635a8f5892bf58bc6b08c3912be30cc3cc8c2b07025b5c3b3804726be5bdc7b54dff9cba387a6b0d62f12be0e0402d979d2c5e5c94b6b87670a52016c4af90811ac2011cc0b96f10f2e0a8479780650b32))) (q (q (ReplayFast.packedGroup 6 0x543c728957b05aa3ba47608a1304ae35744108e9b0afe130c2d08e551396255c02b8905001607e421c812d05f25352656c0f3018632b2929c995077d060eb1a80a918563084380962f174630e402d8c3f0f52060c920c8610c02498c46a8be517ee23cc2328c1517120bec89b49bd88ce11a4891418381523084b178c39187e1ea45d18c2b0e02016c0c1868f0d1a04ac2b288c717120bec7628bbb17ee26f45b6924117ca44dc60a5241a0260e64b0997d508d2065c92951378d4e4f624dec0a9184258bc61c8c3f0f522e8c615870126da292c77497f31cd226f2762c2fb07d616cc21a94d2830702a4610962f187230fc3d48ba31856016c34b888f226e292c5228ee9132235740f9818324820e647628e5314ca404c2b6971906753b1642f8867119a3b1446a5241987e30846158c391dd235745d187690e02016c5dd83eb2af6490462b979b95da2a945c482fb086a0efc1de8949039a47bc26280a70e65490602d885f248155ee16987f31e71060e61f8c21185658bc61c87a90d2e223c5258ee91aba2db40fa81f705ea293476087690e021d9c2948aed154a016c3318c15118e54dc4a484c5030612145fb957b0bf223f4005897113760b5cbc1c4f10ba620aa0c1cb8916da0fc4528890d148a26445dd9031086a124472d97570366029c0c157018fb2081439e40a9ac9a02a2b3fc5c30ae102a6bc18c5f015158765f98cb31695573e60881b51695441610696169d9b00743898ecc815359340544e418b420954628d79d05ad02a6b17961d01525384bc19613189119060b581c28153587405497832cfe5dfa119cbef17ea527496540a9ac5e5874119805b2f0659fc23d868f11b604acb32976d18a219041f288a70f2e02a488283e72e0102a643b8a371afe35f4678908117362d5c5b98b952ad25e6c720832501e602a2320cc512b9e21dc51b899319e21902bcdcb9b15822e745d08b0517262e7c5ab8b8f0f325e6abb6c8712eda39cc049814f1e5e229a704c0811c115e9e438847511a95e6e86d8a62aedb21c423b88d48acf020400d8567029e1a52b1dd14b0d1e0a740b78064ac3b08cc02d94e52c9a5872a92c861070e61bc73651fb90225494644877d0d2204fc0b791fb11822292a92c8131022228445388c11e4e4c349e2803f2db65492b0ec05b2eda08ccbc1847b0d1e112434688b902561e142b2877d10d6003c45397b105e202e41f2809329a2314443b8a3713265994ae786418c820efa4b3d63b0f0a58720c1c48f09220a9c0c18966af073a3c119577196fe2de432a8b36a9cb236c83345838b065e9a82fd05f16c91906ae7968f29ca10d4320576dac6a08caa02c2f51bee0f9cbf781f3077a0b44a025635ac6a3122b75cca7113e5afe10496eaac6b180435a868f2c261124346813f0aca3224b46561d8d2a5a64b1f4f4b90223d2a76cc0b31db21a542c6868eaaeb1a54ac78626aa375e44259550388922784a0e54df8522324aa0ec56d08925e0ca484fe78e22615a74dc7091fcd08cebb68232959f15ac52048c790e255d446a44a19d362c3a1f6cb6f18c62d42119c23320f90a261f391248467312402d951b10e2217cb1798792c6a08cc40c987700fe5072119c05b2a3658d4463962f10be21c4c3c84a11026588c119887729be6034567836d001e16640de84b705421f92119c05b2c5e546c42f887130f258d440996230302231c3f3886310c2128451b8a3d1afa34f41f682890d2e11246f4868d029204fc0cb85650f1201e403282e72c7a08cc25d4289890a224c1f2961d2a065afc55d8288ac3b0e64bcd84b485133b045cd8ac117422c145cc93cf2a6e3574411882105120b5c2e88f3a87db58bc1f686972c3a1a321f6c3ed30ea28dab1ac05b2c5e546c42f887130f21284469977107da603451b96351afa4204c3b8e6930b1603643b95a306da6034628577188ce11a4b115635946e34f41f69771034237a434b9634aee328dc69e96232c265dc4acd58798102584c34b86b330ee2044c3958778fb6569c447800f149635bca6f58738ad62992a8dcc4900b658bc25088d1119a0b343009873274e588c23481a108ee37a434a86970efa003ca8d94deb0eb34f4b1a58738c0220442e186950d1a39cc27d5871ae025184b55586fae1203f4182930cb0db3284149842c87db2a5c5908c1f17362ecc1f68b80b0d7066c0d28126aa3728dc69e951b2c6b223c44993cf0f520fac5dc500da01a0b5a918c013002a48c44eb5605873258d2250c4a11891332eabc8ccb170d540e6148abb1739394e2b29502894341f4b178e5309421d9cb0287e7103201fcb0987db001e569c84086970d66223c2f28a4b1cba454c56789b90e8d5816b1788f31ca61f6c00795a70c02016cb02846911aa21c4a6f8a371a7a52eea5d888eaf3708e419d54dfa9be21dab02d62f11e6394c3ed800f2b4e128402d96130c021a5c35b86b3111e38f452584671ade235443b887129bf5dfc55a8f1f86e6537a729d07d00b658bc3b384a111e6394c78f9152a4a70b9c2594f1f8c023c7c40996232c0a494cb0ec77d2f35581678f88132c4651ec35982e70bca2b3c1d28047037a04a4259862105420a4c2a18c930a4d507634b96129e3f235442f88631e3e50742248de92dfa065c0a4813f0aca01e4032968d04ce58f417382a1046612caa0ec69728f6) (ReplayFast.packedGroup 6 0x1acca3d9013257e36f4b4c965f30d93736bca830b01b23734a3d55639486159c2925525808601f4c1249c187021fa461b496781521d6c18280a9071621bc9318601195a259c43595250fb6395c00792b12ac61c6c0f581e51a022704af2847701be0402ab1c30510de21ac2b384df2982060c6a75525860a21bc30086ef1f961d94b3d862701b202ac0208d0092cf21bc7c095252a8a42041c5922d1c1e259c61e8bd517f61fa45055525860a0e2c43786010dde3f2c3b2967b24725e5406c947b04125792a69cbe129a62f02a72c01329062bec32689e8a9ab0054aec54d397b656245eb544f9ef6305aa12cbdb0c8a2f5a9ecc03f1a014dae14b829906814c3e5fa8be30c7e2f3a97ad1d5111d3bae7758ba6a4c752340545241802661228fdcbf517da2f0c5eb87a91bdd437631e8b98a14f21b446f9057119a119c234881113a941fe4a482fb1f9b18f45bf4f8d91be29a2775d7551741259e1c589669d6b3e3471749678a5e259c6184e8fa0c23906c0898130a5e549a656c76101513146ba08bec94c7077c0204a15ad161fe4b244a0b9b8a5e7c5014167abe6059a4b3c86f0ff20c14bcf8a0314ae387c93d82130866270245cd68917251d9e2df81828d232fec3fc8bf28d072f343fc8bd48a7f41fc612448d97c21fe45f444898ebe575a1ddc6010d6a11ea181c7d73065060e346944f0d2902a6b6b80a881cf119c07340a981522e8c615962f00b6198c1dd84850606060c61f8eb50c022f94c288c3f186630e47568f411c81060e0548c212c5e30e41818c330f322e8c1dd848503061f9c615870100b6198c46d8eb1214e2e245f28bf705f617b451389492212251c7e489f7143a284428e953709de33dc4118e9b05063142181c3bb030602a46158c210e0258bc5d18c3900b62044409912308d2539461f83030f5218045f28bf7182a44dc17d82f5171254945b643038776016c05481831022204c891846903021f9c6158c210e0258bc5d18c3916522a9461f87a906061124347868d029204fc0cf85650efa286c920806503922fdc5c482e705f65f6c1f288911496293472e848912910c0e0548c212c5e30e461f87a91746060c02d88111026448c0c083bb0fce30ac3808b29154a1a5c4478a4b149a397429f8b6d091a2f945fb97f32a6e1d1c1808302891b30acb178c390f521a5c4478a4b1dd235740f98e5d03021acc97a936b17120bc47b9848c8a7f58bc61c87a9111e30ac5258ee91aba060417a81f5091b1ea44478a4b1cba2934615870116522a945fb93d7091354dc3a385f916650eeeb2680a92c5e0eec61c8ba3177630546108c330f32060ca7087e718561c045768aa5091a1a3c34696130256563c2a685c317ca3a6c40c8a11142a283c1528ee912f2265c50f8cf7104620840f9828309122db4b0b8b8905f65fca244ce5b0872122486e901a891b198c054962f18722e8c5dd93d9077702a45dd8183184258bc3b38ba3187230ac02d88111026123445c886510c221a430386010c122f945fb8a1b0d06259ca1b81ff118260aca928c892a562e2400797b107ca3f3417d84350aca5e843c986910a7e093c0f3812b04860eec1b6839f132a2d3c7308cb292cf286c0e48bf710262044891818117761f9c3808ba316522bb45528b6d05ea0f9c8fd8b89206210d49318cad16661d1c5018a0b1afa35fc4c58e7d21ba4a5c0f98a6304261e5c0f888a71e4e5b6a341cca70d061f2cb4c48b9891a02a40c1805b102620448918bbb185630843808ba31d1e50dc45c86ef29a21ad4653889b2dd62f944b38b890ada324c17d84350d2a5fcc127812b132a0f12747ceeb091a02a40c1805b18563084b178ba318722fdc7478bbb16da0f9c17a88131022448c0c087e70e022ca45768aa508921a3c346942529a204fc0cf85650efa07249208065001e2e2481882792cca10d49318be5195a2ccc664874709d213bc50188fd1afe437448c4eeb891a02a40c1805b1026204489187e7185630843808ba30f2e003c987943711721bbc5fb94d10d6a329cb758be512ce2e242f68a4305f626c42888eeaa9a31124b1f868ea61f1e5c00780a90306016c409881122462eec6158c210e022e8c5b682f5261e112434794250256067cb32924117ca2e24bf98435132a396a987ce8f0919498e1698219091e2c3c67d89a0a48321c4a68930c891b02a40c1805b102620448918769177630ac61087012c5e2e8c61c8c3f0f5216cc1f58a4b148a55ec77489911aba1c84bcd887108ee4c3a0c1c0a92c5e016c0c1848d2482236c8538c48a483308461c8c330f322e8c6158701187e490475acc3f090a308461c8c330f321fa45d18663257a287c41182d11c821a5c347868d0a9a33845088a131dd229346ae94c91f3207cc1cc83e50686563c23481970965390661c8c330fd230843cc8823104230fcab18ead0afe292c5268ee91426357474d8ce305063902246d64d00b658bc0548ba30cc630e40c18bbb24c6535460a8c2118661e6461587e916522bb455294d30d1e1a34095854d1d36284450a8a0f1cc239744cb8a1f1042208c2e8976d17ee2e2473f82fb0a360efc2468eb4aa1f272c4ab81f8a9ab2eec219843511aa21c45c454d38152198cb178c391746060c5dd93d99d1e498e6108c330f3230ac3f4870116522bb45528c3f0b660fac79c8a4b149a)) (q (ReplayFast.packedGroup 6 0x2cea11bc0a9046e21b49b38abb17ce5b9487283a116dd43965de8c17174a43941d58b50a1cb439421a839517153926528890d27912aee55d962d2dc92aeeb6d96e515760eacb444abbab0e2aecb758c0c9577561c55d8bef0c860eac5a34abbab0e0eac38086a72df22dac5ab8b5f1576392452556f98d4e195459c82f5262d561e5c98bdd17b62eac5ae8be319020e541d58a512d1e561c59f5689973a2f7c6078bb516ce5a245a456eb98262ec4bf58bed16c61c042f6922f19015b96054823710da221ab6dc23701523bc2b3ccbdd19c22f8211bc2372cf25b5a86fd0df14b15b5e60b8c0d181e607460c5679acf2552c5ef5679a0a208dc747ce8f21455836c098bdc846f593411b55cb929205828d2c37b018e412e8d28160846f08dc8258b991832305c6078c0d0e0258345d883eb17b62fb42f6964910c221bc3478b7f02560becae58f34ac9302a444356138bda45cc8f0d05d14ad412eb06904b185a30bcb9696f92fae291468e8d8f17e1412e828960d046e02a482596fb232e221c430886f21cf1a3c09590c880e301c416c504bac1a08dc05488872cf22184437868f0256412cb098ba6a097412cb2490e707d635348f08f34a1931a9caab8be917565a3c17d8dd507d64322b06c3a711d25832b45c0ad02da03926d9c86f1b6551661d58886846f08dc7a74fe390de4c8a11bc3ab2cbe23a44f080a9110e21849da82372bae011c7f185470bbe2124293824d003a084211bc86310c2217c4f0945901525f0c19d817b0d92166c2c6859303061a54ac7808100fe065c94581270f26207411b884ead130bd4780567f96be2dbcb1a8b58acf3591c5c953a198862ef4b3c93a0a62f5c7c52589490bda4c5c5d6565f8152222cb26c3ab1e9d584eb098c42ac9318f45bd564797ce2fa45eb8bab2c6b1b549f25613977e30945c690f71a9a1c0417d922eabe75794af986c8abcb166caf2560d8152222aaf9c17d02ee12f2af2c59310a957661ce888aa4c72f9c5c98be91bc62de2054c0a924c6180435a86251bd2188c0b6800f19125d32ac4cb9517ae2fb45d690e51681561e4869160aafb2d943cc8b68aaeb39ccaaa5567aafa2f8aaaac01b0c1259fc34a545b8d72329c485829f1145515e86b83031215419e40f8d4111ca419c3cb908107024bb2a27cbc70c7e2fb26fccbd717b63decc204dad82ce3504472839d1af610746d68d31194e0d2c14f94571bf20cea9dfcbf30c7a3042853c63d17613e367748cf69d2718f45bc416791c64a1c65383b28153059c0548c0f0eca3f726fcc0af01c9352631e8c0e995b19445e5490997be17feaa58c0e8a572dac5b18b5b2ace561c5b4416781521d6c054876502ce45ba262c645182d059e9e58cad0152498c9df860d02ce198c38087a91a9233c42958b9515162b445af8b7b07e222446fc8a4b175a3ba44a48ec51aba1c8426280a703ea17fa295ccf10f523e345b98b9116ae2e6428c85d5214e2e3c1b7852b0fce3a4a295c3fb10da180446a944f0d2e5554484852aa89f56ecb0950a791be4d94853905716722e7c21980f106e2516a7c6ccf10f521c046fc982d149629345228ee91cc239744a48ec12a6e264494f97a30bee17e47c68eb70e8e1d248c78b7716b62ea428e9073886a5e2a7c6ca4b1dd235743d4929f148a264443687e70fd22354219944f2eae07d40fb90729bf321b446f9365074e415c466803508d21f9cb0992450d2e51ec55d82e7149612f472e8df92f21352665687a90e0202a493193bf10da18040b38f8d2aea2e545e18bed305a17545258a4d1dd23b047348f2510422fcc3f388d508ea11dc31394832b1e3522abacf8d068a1ea4ab18b9117321754aba8e939d263adaabac86d0c021f9c3f488d5173e11d423b89d5309e15acaba55638f521c04c168a4b149a29147748e5d2a6e264494f8d5d2f46513c17a81f503ee25242fb85f911fa23e44b2895b04361d343a48c970a3216c412d8b0d1752249421c9756a89f2d8ca06c64516b532b66569746a77f32b49df8c3b18462f4c6218bf90a32513c6cc53bf995a4f2c9df9746a7972f24b068beea77f14bc4f55331aa9e2f52916d52717c5392638085ed129218f4bf542c98592089a6e6cc3b0fde310a515cc1f0fde3092505c08704c6012499849678b361f920b3c0a90eb6498c30080a9195a1d941d08a2b0c4632b4931896702ce02a43b283a11456282cad38dcd256221b430083190d2e1acca3d82791dce318c01a8dbd1c1e12fc2b38525245a219c17884e10a9a4f2c7248c3b186a4efca778e9aa797307c5e48b8117de2d1c5d98c1d27961464078837528b53926840888f27ae39245258a452cce280c50f8ee9132200a4b7297a32abe546467b83eb086a3b141de80a7039a5032916c6011b7a21acb5b84df2f221a54113807f029d383e03c807d00f638f26dec309188a21ac0f5979094571804ac44a0b815221b430086ef07421d9465692b11b9a558c03c8a2b00fa01ec00f804113d2289401e98232462175434b947b25ea5e443f396b711aa219cb23416781520e843b29263195a36f48408663245a383caa295d90702059c5059810abb330f45ea8bfb1382282a6dec0a907421d943008cad1b7a56268dd967b001e1a3427c87e50c42515a6dec0a90eca0e843008cad2562558c6e692390e320c240ff876f0c46) (ReplayFast.packedGroup 6 0x21c446a8365101e2034b8b42318462575a11bc7110f861cdcb1a87388463332c1189585046e02a4767943713fa3d3c1d18fd5110e329c44f889b10be218cbe1833b01a20a441018c930f1e01ecb2e4ecfab0a08dc6658231015210ac7a74a0b85ea42345d88bad0daa60c24fec7110f865e4c39c442b8756221c42f886108561f0c39b87390a02082c653963a88570eac443886f10be011c7af942f1faa1ae435d8ca7113e226c4fe97db26be282c2a5842b0f25332e7a780a91fc6332a673c43b1d72430c72d4a6390d218243038ce714c6080401f8366999702a47a78ccb07463b3c87395d699cf21943038ce6a1bf0e8ca564ecf815208c47a78ccb07463b3caeb8fd5910e218434693b72c59332eac28cf12146437c11895852cbe08dc47290a3070233c47a78ccb06b63ccc38e8a5914ae297c4bc8e61132624347ea95692bae4a445d68b7b16be385c9d98dfaa52318f42f6929118213f565da8b6717060f9c94b8e7d043a3f52ab4ce6119e22eac5ae8b79284a385c6fd8bc1276703ac9d95567975a2fb45bd8b4106ea44f2a81cbd717562cfc70c8b7892272fec5d38b53177e43dc5c682fb1226386286fcb9d17322e54ab497d49d9f08dcb2f80a9194e227c7678f4f0746221c43196b6a17716fc2a44ecf9d9e21bc0548f76a11b10ec75c90df2b113bce5dc843b2acd3b3e11b8ca72cbe226c35c88e5046256140548f4f1d9e0eac10587390e7e217c38989770a0d3b3e851904f19970e041d5908119e23ccc52c89491996011caeb4ccb87023ccc52f890d2102295c6658a0f14b2397476785ed17e22a2c58a8bf316be2eb45f68b7b17de08cc5878ef306de43842d594809d9f2f7c5ed8bd717c22f7436a8ef288f71e649764231ab0a08dc05488e308f608c400880e884631c44a8140e991c64cccc158f5f11c64ccc3de88a3194e0a4c649967302ce33c4c1582991db6149c14e83e50d7636dc07495bd06b6220442f87930d0a218c430885f1926222c1b68547046207c401e80bd01d642ec7678e6106a65dc223dc23711c602a4846823711c602a4c09847b1ebe60aa23dc8e308f6218487c582b8d721aec6538d9d11460a64c12c8551db6178ac09c23702ce33c4ac28db711c602a4ade835b3026607608f9502b027059c4719813018f36dc063979eb027238c23d88611101031e84086bb194e367417488a3109a3b6c1f2829d0fce2074165824506da031cbf7cb5f16c65f763248b34818f42ec4578a5912f2252419485ed018e2d02ac4d58916bd5f5e8b08d711c9d561611b80a910da4dfaa81c3030f9a043aa0ecbad0c7e2ea27b7c7371ede138286ed2c3041a093412482e1044d378e5f18be12b0a580a6e4cbb11be22d1211bd055015208dc6e48de3073a498cbeb90dd17e2465c5fa8bfb26ce5b945bd53678fde2e546418a571a7a3ab44478bf30f2e1c4490950dd815237246f190dd24eb0e74b7250dd815208dc6e48de32f46437405482371b92378cbd18d49015208dc6e48de3073a5f5cbd193672a4e3d3c08485ed258612143f797ef14b2295c69e91c30c7a2a4c56c8b1d16fe0bec514894918221bfc385870d283a25dc430950324ea289435786ad012e3242a0ec0a928395e8e1ce94ac9c3717e470d4ed38e223b4a961c20725855c8e3a28358a95b50945e090e7a1ce25da9b3c0a91b92378c1ce9263214549d64318893111e0f943cb97c306761cdc068820f040e1404a565149841a4b0439d84f72291498e43692749bc737240548de310de0e444434de3a0aa413cbeb93671bc62fc48cb8bf516f62d7c5fd87ef2e45378ec0697d726ce198c85192630bda18f45498b1d16fe304c5b187ef089622bc52b89931a7a29641f88de30d5e1ab4bd152638cc62a1c5888bdb16ba2de45f188b907e2266c3f7926314b2295c34b86ab1a7a264c9b691c91e6a24fc4b0812b2fba5b6ac06cd4917bd5fbe7158c8316fd4d9e6e480a910da4d9abebca231b915f565cf86d51a0d5e8e54c936d122a24fc4b096daaf430eac44550e595760dd459a4dc9a1ca4152421c8431b915076388941ca1cb242487295d6a8871c443dd87370e7257f4107820728855e2e18292c0a83b0834960921319ce21a43e3941cac6b57f4a9dcfd325161e4a87cc3ab11054396054823721ca3d3c1d1888721cf217c43192c0a1cb5e2c054904f21ce23bc7af979f211a58d4678865521c9439ebc5823701523d3c1d580471ebe221c42f886110de439c8f487bb2a06618439c85270416152441c88490f1e43e4a0f51e999e258e450a88912e3e56d435395572a7617b45d88c19086a1c244a491e8942b292c5228d1d142a43dc9488c36a1cf2f6c5eb96470d2e439a872d63915262b6458e8bb116c6439460c5635968a2cec5a08b530d4e58d2bcfcbdb17ae2eac5f48b5d167e10ec8b190931b1d5e761d18976af372d745d583eb2aee570cc008a44af1721b411b964dac9a25dabb6cb3b086a2cda0f1c1e30e715d56b4796f9875625dab47d68f16f22eac59f83752df15c6643695869d9b1a3c34a858d0ae2555476656f997b62f5c5d58b79167e44fcb75cd711c315b964378886adb7398417d8f3512920ef489681db04324ff2b44c86f0716220a70cc2fb06ea3862b16c42b0a82135c2df8526ab0f02a444051a597de190c5a350e58876469255dc36f06e2)))) (q (q (q (ReplayFast.packedGroup 6 0x41cea0e86e70dd2425c839526b9b1a50bc840509790da237c84b87090e0249ac23388cf10264204608865121d22f32935c013002e3b7c00a89d70ca243a496c5097aaee4ea450a50738dd21b9c43687090e021bfc839909711ae4b3c5f78bf324d6520a967c8d710da1c2438086ff291218f46068c1124d71f0c409959b119d425e839904f10da1c3438587090e0221643318f4f212e2a2c5688bed175a56d41f38a4b148a294496789791cc226444868b7b1cfa385c6fd843506de49ac0d997bd2fa9425e7a7886d0e0218f460683ab12ee425aa44c63d1dbd02564298095109941ce37486e710da1c0437f8b932aee2f7450a88131e9e41cc5f388d70f865222839c86d20e503a643680e91415031e0638908a91b295c8b95489919e591445053db9ebe2f2a063d79327b6031a307c86f0c1d4f6e9ed941da36a3d3a9edd3651e9d4ea623393a8a7433d3caeb9317875202128f0cedf0c7a520a50ac013002e2852505c8dd121f203c46740c7818e413a0e5c219042e5a1a063d793018e243c0e58a0b236b575c83ac0470eca407c37881a7033a3c82779d1e12e21282e18c90f51de61fbc50541cbaf26031c48781cb1e9e46d483a8bf888f71fa423d52d98026005c00a89e8a59f0e5ca468886a36b46d446b8f5f0c7a513a8dac63d182d46761b790f986f62cda487c6cb063243e45f497112f3e296452f9425121a2f04ab4886f121d43e60e58be71e9e41d646b8dc99ebe575a50ac0151461244e1b78e7d065207d483a460f8eca4b3a063c0c7209d03a63dd959a818f5e4c6e481cb0d962854adf8761018e244c4718de30c1e41247af886106b603a48da982b283a268445088a507ce36740b786930b82207404a885305a2123c1b78b7b0c7e2dda489cbbd17f2584c62140c785ea0c6487c8de311c600441ad876101d2031c48988a51fbe0f9452c8a5f129224342f69566a1f34e8460b4dc983962f9c6f18bd717561b2c50a8f4f17d2372472f91729bc7238c3a9981c9b93238c5ee87611ebe00445e080e9091a3ada50ace332bad183e471876121f1072e82781cb111a378c4778a151b92183c1d589fa9bc7072c4368de31b92183c8ce8bed0ca25be45e1519d85ea22342f68a27148a18fcb7c96f08c1f0bd49ed919d2af217b45f787a90c1e571a8cec2f52b7a289c6098c0d148a32026f1c6e710da0bd40e58de31e9e4674839d0732bad47a600d801d062d46765f18bab17ba1ea4aeb95c70eca3d7c02384e3117e151c2a592d91ca316542f24de3959a2a1c5ed8bd717c60c64b1c888d2f36570ca698de317c2292c526879b0fd23ba45098e9b1ca2095c70d89b3240a3d3c3908bdd20e74e24baa41cba09e1b2c17a81cb142a3efc2f689492b7a29645d8917318313efe446919717f64f945d64a1585ea1b2c3318bab17d22c445eb8bdb150e4f948b993e708761a5c2c386ab14b2295c4a48d3d132617ac2fc8dbf228a04ac48a8693127e17048ce81388397072c37386e9142a23744368807119e372483985ed17da19447df507385ea289cade8a451dbe545415f87970ec221326e4c2f5111a0c646e485ed232e4c5c5f64dc9863258e417a8a272b7a25d46e44a1591ba21b440388cf142a5a3c23c82bf0ec221344298f5f0129285640393ab2d465304a4441cb85ea223418c81cb142a54b43a98f4f075641cc8f4886f1f8141ce44682f5142a54b418c971f308a1a5ca8a87970d962eac5f4848d1a0e339c7e085eb0256217c34990cb0e6d072e37386e926ee237417a888d063254b45258a4514a23ba47308e5d129224340e585ed17e6465c5f68bef0f3e4c5c6f78fbf9ebe2f0a0e5c99111ba0c64b1c8bab16222f5c5ed8a87159a2f845ee85f70bf25fe47af98430a323adc6ca93070ff60adc83981cb1f7d5fe65d588dd10da540c59f83951a4210ccc2f88ceafe30b9c1059398af7b254cbde88fcafab250c4b2912d2db95ef606181fb06594f8e2a493e30a9510e621c8e5aaf2708c462457718f5a07dc67b56db88965b6a48bc801122d58a6300962887eb470c1fa52e3808e4b8aacec8ab2b39523e0a4948e82a700640a956858d6a5a12a6cc1a929b15b563e597f0ab5f1c5cad749c1903e2702a82c35301ea03cca824f8790ce3e1aa62c37b29893dbe3898f6eac5358a43114fb99f72019292dc8ab24b54a360a6928caccf2bdcb334a6d807229b290cc8712431549601e9524a91f3d2cb6a4153a91e054aa34c87128d128ee94f8a3a9f8b4abc7e2483b860e20eaa6cc07f29b151b6031946ca42b0c1c90a42158e1a0852918c01724615d3646c983e98fb574463e57178c425d32b18c6050c4957760d495dcab5f2194b185375862656ba84cc2f526e9385e1798e16a03b407484c55438d6e550ab80c05f2ff15a764099834ace7017cbde565f85ea5a723b7c3090edd597630292d0a71b18149c654478c02511a944c4a32511401e38c900686b70ebc1ad50e5890a4392454c8e7115158ee4709866ac6b1c54b8050a58af24292818c3192061495e1849256ac5b21bc7c0542b810650aa72ac5791ca9427e269909ea55f0a8495755bd85ea1a9c9178eaaa7330e949cc55898112022c24b50fb8f8643ea10ac7f3042a1d22ac2c7f118e952b6221880511694ece36a8f6aa1cf0b6424950c38f766182846c09b2db93b3e917971e9997) (ReplayFast.packedGroup 6 0x27b672e8e6105e647044a485f70bf22ccc47e87470fe22492051c0c70146238cc2a92a68147411c82a89ed214628c45458b1515a2465c0518bd6946327b4851916d146133f62b588092262339403e4a3193da428c51880c717be2f6c5d58bdd0e0241fc8cd856b101221bc1868ce5226201f4804814d0d2e33f46f983dd148a10cc6ee4a31a08e031c4f68a310de2069c0d486cb20aa428c935919717ae2fb45d68df3148a347432a8dd316822dec437830d2e5149ae93a90591a9217b4380863d15262b6458e8bb1212e49ac5bf527597be2f74380919b24d721bc18691e1872a0d928cdcbab07f62f6c5668b11150e2de450282f31baa110484b8cef0d5629642fb85f9228f25e44894a31a08e41544f690a31462466c5458b1515a2465c051cbf117da2eb45f78df30e02292c5228e611a3a19545a080a316f621bc8a340a385e611041b790971f460d4c4578d63014640fa8cdca3113da428c8b6d0591a9217b4380863d15262b6458e8bb1212e45b45bf5199916222b421987e7200945b64378643168a451e1cb95c2a12f0bcc220836f2b9528c64f690a3018e2f5c5ef8bdb17562f74380907f212e21bc18691311462295c69e95151be61e5c34b8cbb28065f7c138846d2edd28c66c78e2b08661f9cbe39005146144c638b931aa12f2f5c5ed86d517562de450282f31baa110434b8a59212e32ec22489490f2e500c2f597df06263c6257fc86f233127b6063886d19a62374a0489ed0dd22854a41863f1c664b624f6c8dd19a6415c2398aff13da4e9284bd1312a2941fe5ed8bab091a2f841fd8e2b208b33e4708503d8ad65f3cc264fe785e64f5a7dfd1e114293c6603f814b0d1e1a542c68cfd13c21b241f0817b251a3a742b8801d04e93a762b6827100f128165eb8bdb17562f9c5bc8be91d3a37524f6c8dd19a6415c6eb95ad08e642040098a15002e520c50289d713da500c2f6879f27ad3a3e3ac888a9c8360445f749bdad6a2e2a487d60d17d10d2e430834a92135acc5d940c7818e3122244c2fb20790e6e470839b28123c2c4de890e873723844689409137908de10692c3037508c69db90ba8377093412482bd044d03a6388916c818f242407480c7046e49ac82a80c701d208dc82381bb269208c47e8926b2b7e1c2437f86cb1d1e0e6c5fd8bf5232e2fcc3f78e8b0f2e492cbac8fe718d61e3c2b2928b23350e6e78c82311fa20e7431e8c110c7e2f1c3ac8f4f1f125e7480988630676083c1cd41bb818e03a411b9047037623a4380839d1b5a41020ddd3490e020e7437f82312aee2f743dd90c30ea61cdc37894430a0206a480981ba846f2424823904f046e4d242448e4120aa0c141188fd1046e56fc1ce86cb1f7e41145fd8bed17ea465cc0887ef17de22b452b8d3d1c2a224c756879707ca2fcc19d8711212d411682295d70eb249d2822cfbf046e18f4b6b4fbf846e2fa478c960c9c8308dc82a9349046212247e882372b7e1b2c7208bfb17ea465c5bd98110fde3a2c5f787970f362fcc7f3800f26cd39069a48231091208dc3658e411e3217b485195270fde22b483f8a589e335e8c3ac8f369c835b5c8518e412c1a2e042f682fb2076266a6d6c7531115122624488e92bb1210e98b8f4e846f3634a178dac81d324248278f190e121c0406380e9283a08dc42190612e5e27f49df9576908708c47e887010d9623bc4218fbf2826451c82290a6a28f5cbcb4450458e12216437f835b0c7a30646088c1722e6451c52b423784622d74822905f16d25cbc8648236a83b55e482350df87423f02074c2310d9603a486f8167108650747dfcfbf17f15076853870128261d4c38486ff24261e5c3dd8c3527ce30daa09cc23184a2ecca4d8c0ca1bf2d748228de320bd03a638482310dce1ba4ab480e89f1f451c4c140e98dfe417c5b480e915fd3c66484904f018e437c78c941d04613c6678c886d1f1e235ca098b5f17da2fd4a1b945717e62fbc23d95bd1785504e31e8b630c7e56f45e34f8f846221b437386e91f1e504c5af95b52905504e11886e90dce21b484d863d2b6a3b7a829c86d1f013e3e82995d71f1e35945af53f5a7922d027c7c5ed1aca2d8c67886a71d9d3c6611886cb1e323e3c0b388e316e22d7cbf485ed14b2004467889489f1f41147c7886f0716570a7c7c6cb1e9e41d48b78fbf1f1e0bec5ba8b8d2aae4f92822cb7116c62dbc353967e9e333c640b390449e33237411886e90dce21b478c886d16c64fd457f8b6f14161a9ca098cf11d9d437e11880c716ba55e4a128bc1219341d47a7484397d22f9c42188ef2c1a50945e087592d12437cb474843846243245ee87531b661d4c5f395bf2d1e0e8c9618227041a09147e08843111543265d58be707d62fa411886cb17ae45cc52b89931a7a29645438bdb1622198c9a183a11122591c8e38587123a24544b490c910de570e2448886a19324fc5d583eb1cc22fa421d8acd150e2f6c5bc90c905f65b6c89683bd1c36074c9fe55bd8eca390aabcc86d2af156d623a9292aaf33594aeb556990da237478c40c7818e3122a5ec3932979559e1d38cbeaa5b30943e18c36a983050c0bf4a6d94da4922967c7612f4141ce83988809f1f17b44d88a570c7e3e3a839c02311153e3e5d4917317a9031ebc980c720e6242279ec8e9074e0bb479e86f103523e3a84bd28b0f1d)) (q (ReplayFast.packedGroup 6 0x1e3c76f829102963a74a808609062a3c647d981a726b139b68638017278a2c0c9268ef694c71f9c6f18e011cda30f41c087110f86298a736ce011bc61f9c38e87e90fde2704a96871114c739b43c695fd195110ae30780a3018e10ac5258a5914c62ec47cb8bbd0d4e38ac5df886d235a2edcb2a886d19a62374a048c95271e1ba446851ad8e22411c64a86e710222b3c2b588cd22db33943ca95d12359411e8fd923314624e3a7cbcbb11c0238ac5df4e6d8f861c44700875921f61cdc27b85011f2e5294bc74a638856296452580a321122d8c0638a63183221b47008c1718fe4efc8b64a63818e22bc2208b7f08660c34437875b072a0d9473696f901f6298c2998ed09cdb0e548ff8223061a21bc1b293571cda411c9418dc30a664c54948d21b04e9426e2ea909aa3ff21bc1868362a14f3d7c5ea509b922220a2830c81f0caa425a215c60f214e183c215909aa083011c8ff854b0b7237842f2442b8c1e418440f90410146422431f8c19163a2b645498e610bda2f1ca018b7f05e629b471f8c17168a10ac9485403904e2f1a9f1c51b2ee94efe3cb879b18221c448fd8f4b20a63b7a263c51b098e1d1a8b6cc1319a62374a048f411dbd425e4368b4d19a62374a048f4115f5422631e860ea0ff1d4c07450618c1e426c82080a30eb63974730860f0bda031c7a783ab0c7a2a4c56c8b1d1832304c6f18c1714da2dfc437938914c63d4c37f8ed094db0bcc1b78a6d212d41064d380a29e831ba423988d0934f21b48308f4e8f730bcc4a4460f8146031c5ef8bab16ba1ee430789a51442292c52c89a70fd21fc43f78be117d21c444368e011e822f9c5388bdb0d521aac1fd95d72df22b345888a87167e411c1bd81b51a422de424b843f1221269e5d589a70f713d067008f40934f2f6c7158be91c023d044368bdb134e2cfc41096f90a71269e0da8b5d06f62b34543886d1c022f9c7a08a71152a4c84a57882310421aac5f0843305a6406c8fd923303022852307c0c701462f7c3dc860f17be1fbc5f4886d2c9a3412413d3891e9d183e05180c717be1ee44bc9041284a2f04307881f17563d3c5f48e5d1cc22f7c5ae8b11150e10ac9c4957716f25f143a3851b2111183e3ac8be917562f6c40f8b5d17ce23bc1fd8e2b14ae34f463f96030f2e1c4439c81f31cfa183c5bc46f387f6125c4d189a71a7a3b0453886f3104d4186b7c95d6a08f3b441ca8e6c9e832f9c3cb879b1e8141065ed8645178221b4b264f4197c21c448fd8f4b22da28c450a4e0191ae0c0e86b8303294937e63d785d30d5220847a08a708f732d745d58bdb17c6378c5f385ff17d21b543dc8a4b14b237cc63f8dd51c561a5c3cb8b79091a09b44378711233245aca0147b997c617fc6f18be707f61d4c4bc87b90fce123438887bb218647e439c878d0f1e28540f98e9d1cfa18247688b788f732f6c5f18de317ce17fc5f48e2b14ae34f46f986a91f5231fc5078e5d12f21b541fd8b11150e1c741d786630c8a2f043dc828b0f4e39f45f08b790e220e549c48e6d1da11ee648e805712d2285c4e587b70e122bcc71897c5242e146c70045ff90da334c46e940922da285437490568147411c6fc80a3208111ee48e8915142e23dc3dc82f91a0d028e0518bad214e37e2051cdf920c22fb432880a320c211ec83f85fea4eb1594be99274a0ff41fc52c8a2117862fd45f88bfb0fde2fb49b38f4f0dea10ac30a88209fab1d9402383ab27c63f529b3cbf517e239bc5fd5275a01228ca83fcbf117f62fd472e8d9304262f0c3b28f4f008e0eac83a824904963f5414b8ca6a0c337e46a48df9014611ec8308c19289e1d9493a8a592b3a110483f52758eca1c042f6894905e641fe7bb8b7ea0c318f46fc4e4590de0c34722442b8eca41d42154df9814611ec2ff80c717ae2f7c5ed8bdd17d22f8c3f78df917c61fbc36a870117562b345888a870eca41845f0907f14b2398472e8d992f8a146c8448b791eef21bc7bb508985e611041b79504a0ff511445a8b79086621bc18683951f5a5424898836526ae329c2b29009007d41863f786d50e021e647178af31aa6296452d82d31dd2398472e8ec10e424d0483f447ba0c217fc06388d721125fdc3cb80a308f5414672b916a88f7414446b847b1bba513a23dd0512102235c93a8bf117ea2fcc23d8ddd178549d631e9050a4870b4c411505191ae2f7c5f18be10fd2414451088211bba14e2844d0891141414672e8bd717c23d945e08ddd9ebe3d3a2ffd047014617fcb6b8ddd20a117fe2ff9054a0a711cc51845ff8146414c2ff9040a3f749d418a814d248528c60a588471f0117fe05190530bfe21b4a9487a91462292ca8a4f8180fe1ba49469862992b11c4239938e946328c48538bac94633ba464a91fb17da2f1c7c08a30a3f7195431e91fb16824c6e3b29458a51b15b40105053818e2f7c5d58bdd20a62f8a93ac81304de5a7438b926b8ada1e528cdc6e7246615ac4088ce52ba2574c34a89e112ce0f5c3c8507f8e021d1c3a4907f0a3a51344d9516d88e255b283fc7011b8a1d1c868851b09e1414e1fd870117ae2b345888a87190255ec5258ee91cba35740fa89ed16f20e549bd82131b2a14648298bc09bbb5b5c85195cd0d4e377460d8bb32a5e28ac7448df29bbb552c31e981094631c042f6863d18262dfc64082f3245d) (ReplayFast.packedGroup 6 0x824283883b00c2052ca7b968b0386378e79095d68e6717b406a87cf018e028c2ff89cd2b4e21b484083af07ca41646f1863d15262b646098c9918222dfc60b93d71bda52647a282ff05fa13a43998cec9bc75b04b9598450fd213b46b2962098c30bfc47e4a4390da031c183846f2526290c13a82912c35290e06383a126f6084c2378d4f139a569c840830707c653ecbbd92830dce57448f993b91da21f9c7ea930f1486318497684ed181d31865e58f8717a5290e60d8c0d18464e7c5e449cd860e104c46b88a3114a3cbc653945b052a4c24b9345ff8f9e35242ff80c719ae028a2ffc7cf0bfe3522344cd1d2d2117fe06a87cf0bfe1c6c06380a308260c1c1d09551067a0824653883b27a246d4b4545ff818e028c20980d5060e17fc304814d261221ac41d92150522228c43d833a8bff028c06a87cf018e104c18383a12aa20cf41048ca70a0e20ec9b085990b1e052cb4585950bfe1a346f189cc8bff031c0a586072b661a247ea8c6081ab031c05180d51d3a290c43691fb0bfe23746eb94090dd2522274ec3070e3209c474e94ff101200540a583e130164b12521c0a301aa290c42f83a1162d33f638b885f018e0c1c67e8ef708d64a4a77bcef7290e0e8438b830700264bcc2b58f012aa2537495780ab0f220f246a74f019dee004c0a688650ad61a542dd94870ec20e8438b83071e024c2419e87810156213c1148d009e033bdc009814d0ad61a542dd92f3290e1d841838339255e02f4a74884f079208a499f4ef788da03fc6a74a43818e028c06a8e9d060e27845218609029a3bdc7478f4e9def0534240801325e60f7495791be9d1f034407c80bc9487031c05180d51d3a0c1c4f08e8f158621845214e9d901609bca7f4a438ada028c06a80c7060e3a74040915500423ecc9628597148643242924e9d802e1204c2680612f593a3e8988cfd99fa01ec03c8fbe81ab1f3c06380a301aa21b48fd8e0123363a047c08a159dbe18f450a4e81a3f60054ad68a309ca70e843b292e89c03235ca1b40d58f9e031c05180d510ca1c5c38c834b1a935b5c31e890e86970c1c209834b22fa3eb4020807b00f200fc98e434b994e4d843e48fb881ab1f3c06380a3060e035400c827119ae23bc6a49521018e0c1caa883a1081e10449578e8119423f441a5900a921f243c5ef4d4981461f3c0ff80d499af104c3b740d5818e028c18389e11502380466b833b06820e8cb4583e11d2209a413784811a92020403c95dd10360354729806499af4b1420785651a9248e4304814d19ae1a5492597589c03031c18383a10412352491c8609029a335cbe88e0124961bc4bac8fb30aca4b1266bc7e512ce335a700c14d0c120c1c80597c70d2a0f242b294349a9315b43038d490fca259c2cc844922aa378e7ff86f09a93181c2b696e92ab63f4cb2593b495030c1c4f08413286e3524540833b074621ecb45886b2262176430495b300f212026a4c30713c2104c18383a104120cf4653982926c25a2c3e48fb90bb2181cad995dd09012786437916b226201049ec47cf8a02031c05188270c1e35244f0972f0f9d278610680a28f9f1c543898865018e028c26e886d1bc6221c1d187cf00c627848048cbb0b8215c26f1c7150e2600f402083a10491352606380a3060e1f5a43fcbdf17c6534c5f34845a6fa2ea2413c3070e221f5a280c5011e9d1f3e1838845029a3fe441d83370179141e9628065028a20ea280c827018e028c28387cf0ea60e8c280885f110d140639b85012bad209e06380a309ba3d3c47783a31d1e575a283c3a30a0d156e38887c50aca3f4cbac96e92c96156c34a814d2eb51f5e3ad83a12581141e18392c5258e0cf410780db00c91376183945708263804283882709ba226c35c86bb194e56acb9392c70c120534984887f0bb20984b31873e89bb104c9b08d450fae1f640a294fd0bb2485413584810352020426e48278a0e104c183838b0eb64b0c19d95ab1a8a051490a45078e221f0cad5842b8e7a003c39c40a3818e028c2158bd717da2eb45af850710da38045fc882716f60bcc7808b4114c63524669ccd311ba50247a094829a935be4b154a638e2247ec387847329061b9c7a5856b102223343e3916c904f38045fc8bed10da11bc38788270ea623748249060904f2fb4b1593892a3d1c3e8fd92331462520a283c42b17ae2d7c5d68bed17e2028c5fd870f232e2fe46f983fb149625e432a8b41104e1f9c34887ef0e222fd43a9907f0f763e2439c8c6b0a0e07cc9c48e7d16f5209e5fc91971be6291468e88af0882209a387c42b17f6028c5eb8b5f175a2fc45688b151516031c1d78de314c6352422082f306de3a745f9870924f6296452b8a5f12f239843878a0f14ea243486d929724da086410b88fd12ca246412c90d49d3b1c443e18e9d2bd2227c6538269160e598434283de9d3b1f0c8a5826d24ea52926a4c42b0146209e5bd860f904e575a215c60f08563522512d1fb246628c49c8442b8c1e028c063842b0fce298c8448b631d3a30644368a251826334c46e8cdb28121ba476f4a259762305c1fd8b1d15b22a4c3f393bf0fe61fc464c95150e22292c52289791cc23bdc5bf830d08de45ac898900514493bde2f682f306de47045138329124a1c2c38691ec9d3b1f9c3f790c10ff244046098c110f76430c39c91f90f1a))) (q (q (ReplayFast.packedGroup 6 0x36b602393990496021c0ef947107b536361d388e91ea135ee1d38fc09aeb089c1254d6385c6350e111824a9a830e547e04cfd87f638a266bc7152701334ec0183e0994f0c4c8ae450b8a1655cc4584aff87f633ba561c5490a8e16442f246118c220ca2540d5eb1e625a7c45a4a758eb62202521c75b074208da519cbab0d5a2d7250ad0c725d1278626f8692939b2ec46098c1718222a545b1499d872a3d1a48dc69527ba1a3a41dc1eb06d51f3e3cb889d27e51cd6186846b27611c3eb058e3083b3208c41082d50b42155c4e5896b242e33b40ec83588d5f55f45b546ad86de380a344cb81170a1e645c3455b84161ce2276ce8d2d61059e160824a81ab0a842184041807e01041b340a3818e028c06a8bd702ce21b446f845f0a0e23443578f41119e1b9c5fc870f103258ac16083a71ebe12ec25a81750381059e06a8bed0146156c6db8bf917e2059c5f78bd709da2fcc3cf8def17864c5ca8f44ed81aa028c2ad80c71b6e23a41768761074e3cf4af98cbb089228cc38c84ed10c2220a2adc0d502ce2fbc5fd8bed17e22f5c05180c717ea60444728d41081a4e1c83386b9194e2f0c14d83a721de3d7c25e845d2489059e05180c71e3a03540518d8d17ae465c0638b5f1446059a26ece65115d11568ca889282cf2fb45fd8d8d17f22fc45688b15151612141d78bf502ce2fcc384879b25e23ab45258a4d148a39745098d1d2032392cace82b10db21b5c4928073137e267422a82f3144e520431a8d7482cf36345fc84dd0e222fec5f88bf50fde21a41898315146615b40b38797220e3a2c0a2966e89bb156c3888bed17f65f9426e843308ba116cace948314ae15acae88d3d1c2a1e5c925965a89db36dc47482ed0ec20e9c79e95f3207a402c347806300be1f04204814b23f2215425e90c70bc6507c0e040d581aa4e8405140d581aa028c06386ad0d1221b446f845f119e1f9c35795a7011e18f46078c0d09da37745e346e385e644da357c45f11be10349c386b921dd1a2634480a3018e23946a0840d270e35ec653829b0d5e2f6c31f83a71f8a2f1c25e845d1ebe0702357c0a3018e18f404746ad81aa028c063942f0d5a21b446f919b23f63d0450a46ad814650bc344c0d51a91190e4748dac81ab028c06a8f1d018d186636a950c8bff15acae8869281ab028c51180a301aa114e43688df1a85035606a80a31b1a031c2ff8453011d17fe6078c29185e309c616972d1d69114e0518d8d01aa18f45b18a9315b22c746098c191822305c229860f16fd114e3cd87090bda0bccab08d0712924f5c22984510dc6292c35686af2651035605180c701aa21b446f845f23f63d049198a1481ab031c05180d5011d156e2ff855a81ab028c1d380d510c63f0206ac0c70146137431e80d489bb1c4413882010bfe1374a90455b8e221f142b2855b2ba25d6206ac0c7014603541d3875b1b1a1c4431f8643178e2d144bb804720ea410443081bb27721cd42a48f9b127917fe3e297d289bb441ca55942282cf15b45858fd10f190356388886f08b20c341c8913122d635541b1803f1ec25f2420591068147031c33180a3063203545eb8bf117da2eb40b3850717ea13745f787010bfe2fcc4e695a7293a465c5fc984b25ea292c5268ded0ba617447748ec1142613a46ae93211d36338c2ab81cd2a1d17fe283886d23f638048cd8e811f02520a283c86d19a5137606a80c702ce21b405184dd14c62fe45eb962b0a035e747a7416781aa2eb45f68bf117ae028c5fd850717e61a440b38bf90a022fbcc0894550f3e29146f78d1d178622bc2208b7b07162bfa0b3c0d517e2141c5f987090d222fec5d680c701460c1c0b3841309ba2fd45f787990bfe2dec220955124f607cc71a45ff8f32104c384830707160cec0f9872313ee33743448ce30866093c966450781aa2fec5d68bf10146031c283919717f217fc5f798111d3a1f3c5bd844117e22fbc3808bd70ed22fb45688b1515160c1c1d783a10ec218646f78e1527f62f0c5258a450db21b5c7748e611a3a22bc4028925127220ec4a482ff05fa3d3c47e804709d206ec0f987269077110442d85f329020d64924882786ea03da30cc52f0e021ecc3da882714b2295c4ec8d3d14ea224c99383e512322454553833b12c202fc0f9883b0c322524274929c907724e4730844110b617c447e821706b2492448d837504ba01bc07b4827888222bc6b18fa31ba62014bd48c7500e6294464d8973121a06cc1ff90e68f9f031c74e830719fa27822ffc0c7104e028a283ccd715021c5c5198609069503563e780a30a0e059c06a9081018e0c1cab485ff17be2a1c5888bdb17562f745f4848d17c22f9c36a8e2b0f3e4fb452c8a570d521aac7748e5d1a7a283c75b8891268659e41f289192aa226dc0f98733a40a1c9a2ffc5ff0f9e028c283816701aa1ccc5da8c1b185e309c5c18c2d2e5a55243cf93fa8e67028c283816701aa17fc2f687cf2102031c31e8a9315b22c745d88c0d183230445bf8c1708821fe43cf88af2ac2295c17f82fd1a7a283c4478891264e4d0c3ba86970d5a0f9448c854d20121dbc47e84bf158517fe28387611b66028a283c5ff10da028c06383a11076141c3b7873310ff11bc9ab483b814603543e780c70bfe27344368d6510fd141e05183a101aa1f3c06385ff060e290c3999551067a) (ReplayFast.packedGroup 6 0x58e43f48ab3054a3d0c7a28c71018a174c47d4ffbab4e425c7fd8ba5171610d46b84ffba1023fea84bcbed16fe2e645a289cd233e38627fdcf6f1fcb2e547c4c64916713dbe2d98a4b14a22a7c774890d017e189c2718721168e4f245c04f419e8235947a5c03514853d06ad38d652a7e141cba595710b6629345288ec1121a54649e4953c9c932d345c38c1317ea2e84680d6eb279102e672485b2812b4a4c436809512f60ccc7a0847d01720d149d5899d072a220c05486e70dd24e949c88013218e005c9e2948313aa0054920801f1a02558a7a0c86d012a180465391fb1e8248f41998f4b119a20449484f4b8dce2bec76fd4830c923b7a05cc86d0172561a7a3ccf1149629444bc890d1fca20da05cc86d247a0ccc04a86e70dd202e446788131e9502e6949886d247a1ba40e2847d269610a41998035012a1804465847901720b1415f871110d601d43c787951f12441c34580af02fd02e64368333017135c65d28bbd182e2e2c5a88b6f2fae2fe2659cb3b23222ec205cc09511964a4c374847910da0b149a5847d0c02221452a836d0f221e5c05c86230c4e1a5c05f916f19662e3c84c8b589967038c54fccf1149629444bc890d260220da505c701191527868dd80b90f2125ee3b08ef092bf4b64397c6451dbd038ec168a7116ad02e68dd872f0f2902564368601012a1b9ca0488cd0b861a3434a947b0172211491e914f01c521161d097e28a0f2ee44228bb6817302543739718812b21b404a80b9103223343749483247a21b400b8013002a2bec3268a9e817321b491e8e33012a02e4436850711a21ba47a5450788ee3d2a05cce33103e025443680b91e82141c94e90968bcf0d4c6b894ae81735fec04a929310da180405c95690ec233c4441836d0bce2344374938f15f63b7c9d294831606275421a8cb31ae244fa2f3c4791196068434a983d123502e64368cdb119e1ba423c409590da02e4719880f14160afc3b08094866b1804a5f43318e5e003a05cc07f10da02e44678d87247a0afc23a8471086621b430085e710d60ccc19883348bcf10cc2388475057e0cc423e886d06662782198c47d252621b4300833110d602bc07143319cae43a4a9f9571006a1d6c7a38a43048e0db4295963903e633fc4bd8d7f12f23b0466189a31496557c4e68d212a7902e6436923d0171003600691b281c7220430090c50c4e4bb496040b9858e0b3443686010172257c2f3886b01c643a444088850fb6003ca5f83310c4d038e43685e700fe0b349ca82c1058e02e44688fc30a4a038c1ca836093ff13f4a5f40e390da180443582f112be2344949953f066a0c1c189852b00f63dbc3ed95a101c6003ca5f40e392be569c84080350c02220c123836d03e60844a38805f07be038c340862909c61c9c4fb89ff19f625fcaaf8fe587f60c9a7b7c75b09fa3ad47b7433592be00d44368f892b4e1f6c53a83a11c86090c0078209066a51ec5354f898eb6290c8b483168bcf21b4199807f059a4e5416082c70172257c80c87db252621b44688867243200d42f389e11fe20f6c1f1868b1f12390cbff92c49f130b041668f89251e003c53549e1a03200d4ad3886700fe180453a83a104860794104807b1fca51ec4f04a75aae254fc9498cf10a5660b47fd8a4b149a1a5c72e8ec12abe54641b78ec5213204ac05f92f092bf180435a895f114a00349478628817321b494986011b6211f453a886b14c245ac17880af01724bc434b83331ff755c4a9f96390a565c7c5258a4d14a2398472e8ec1121a557ca8c8dfb06de38d421a8ee12c3a042c7fd8b44a5e31804b718a6a94eb21b453a8e568a5714ac5b352ed8c0222043988626908b2ed45d8884517594b063ed800ea53b193496c5293874e3b9a948c01729c94a36303856d27a549d634a868d02e2159a926d8150385492e2c985e4a48b3984356523980fe01e418a91fe9d1b3a3445651ffa5220f8a8fccb6523db2fbc5c08e4f168d46d65fd8b71171a393c5a950fda1fa2f8a8d6c2690f821e3a750c14d1d4232ea51cc0611471466e5d88b7f252e2d8a8cbc7030fd645b28bec26507c13a86c2d8ea0a2db1dd4bc388aea2bb23949c3514b810602043038a470d1944065b282f3170128165028b5ca1fb1fac5f050f9a1fa30622a2ccbb0d1a5824021803d276e1512864d0e521f1430e3b283ab272d3cf639a8f3c8d071a0c5e54f3da78a3cf2820d0411ab51cd61ca8734a18316fc2a05089862657841ed83e3053258ca83fcf0116a1419e06a83daa0c31c243bb504999a64c24189807aa0835acc5da503d85e640ea80cc7130e2a01ea7eac7130e2a01f26d8c3151b613f161f28fbf9efa22c27dcc86310be09bc6d74fb3853e08427cdc0f116753e5e43092b70d1d3e2603f8083058e4e541f183db048e05143954f878742222a7a8c29501aa0f82011c02316e13d2ea4195ed25b13cf6186886f072a39146c383649e3b53bc3ba4e419c822fc278cc2f326e53c065a48b4d0a5e2d1a77bd57328be110477b490992122ed277bc52f176514ce66b830d1da21c4c29994d69d6b1cec14f87369ccb2e344de8b829c6b0bcc1b784549c6301fc040928c9c2b083c1a04e0387563f02700c45f11a137be5b38b7116de4fe45b24db780c2017c3f24db3aece223a246c48d17bd327654b8add164232723f0c59b0fc1)) (q (ReplayFast.packedGroup 6 0x39d455945e78172025446e88d7252621b43008035142a47ec6538227165e37e42f38b671692303c5f88b83144a43244f145e78bce2a4c56c8b1d17da2dfc6068b631902439438087a907f6292cabd92188bcf47ec73690e52e862cf45e18b5b036a03c417985e7086648cc51892d89cdb2cdc32e8b769c933e047364df9a3f62d345c38c1317ea2dac0da837501e20bcc2f38433246628c40098017003d2cbe3008307108a0e84435947b25d20cc43114a1593ae025446b88dd2b4e4a4c5058a1521ca14ac1fd82f3165e37e45f68e05978e30448ef89cc9bf30bcc1fd8dbd15062b245868b3d17862f345e481b501e21fa42f38ab31bf23ce47a1843f018a17444884dbd87f61754aed8d018fd23d0a597d081164e2ba45508b4d17ea2f3c60f8c3118e238a47088ab309d6292c062920d1292245454fc1f51c35285604a88dd01720c1c1d09295142a2fb45e38c0d18223d9499e8a02942b2854516cb3d0c922f0a50ac3a1060e235c46e95a7142a4df4aed4a1597e63c9450f933d17dd282e5bf8b77145a2dea4f1c1b501e20bcc21985e693af2d245f8864d179502e605c89d7015227564369458906f45dc5d840e38e2250c205cc09511ae5d4c4eb80a9012a2374949886d0c02038c443836d106e02e45d98d65176a2ee45c787010f522d64c169291213102e60718837012a237468080b9233d20de4eb80a9012a2374949886d0c0244342818f4128621acc31380811c121c447ea958f2aaa235205cc09511ba275c054886d01c6221c1b692930c0234046b280b91fca10d45c18b810e023dba05cc0b919e245a22adc6012c6e51ec8ad40e3a526038c65941e38c922cea071c0e32e95059e3268bc681c700d44eb80a9012a2374949886d0c02038c7a581e311aa20dca70871110d6059c34a96370efa156a41bc9d710da4a4c04a80a9006a038c0f188d51e96237430088370e2248cc409973910d520de01a80a90c0214ac1fd90c9106e020c2e1868d27a61a5ca3d80191be6082c1138a4d14a2091c760890d05a23814a9e4837815218049ca88191d9a0b04ac7824727d218920f1c6011c12078c0d09637041620dc38887c70e7120de0d0961512361c4c75a41e39c12180423c8d87057e091c105963728f657520b3c711027e052488381e3062d038e04a88dd1c9200d44eb929310da180468089e311aa1f9c6de80e329c2059cb3d8837172a2e745c88a0b173520de67883eb305a2944486883721922cbc55941678036007418b8fca81c71804949809511ba275c01a8dbd10da2354054816706da285443688d52526180454f85b301c6275434b88132d72608a54fd395006a180454f8f47017e07cc31382472cf60b0400b4dbd90da235405483a102ce01fca7092e90dde089a0b3c8d50152059c50ad2330b861a5473993d282cf28549ca816693c7340472480a90c0210cc6de8cf113c60684347869701c6292c5268a5112f2398448688372afe0fec8648d21064e34348f69589166e2d0455b81f50e0254dc4f649e399e2382421984791b0e278c15f836d048e07cc7a385b322d32e545b98b3916ae03c40da85e69b7b02a430083a113c601fc0d092e92c6e36f411349e39c1211e46c3939a93af025446e88d7252621b437386e9117e278c8a389d717622eb498d9736a28f305c5fc931b14012c0e13182db059d275e581931b13ad2c0e75f8601181e304c5bf8b9916c60dbc1d58e03110e303438087a91902426452580bf1dd239a431349d79d7e180458189d70e2221ac03a862501a6037418b91072d35275e4eb965093d319145c849d794aa2bbc75f8cf10c020fac7c789d71d8a27a40958b5f0d26511c1b78ab300ea4bac59749d78c021e5c91887a9273a5a6c811871713ae51ec96849e994aa1804762812b0d26511c03a86450e321c5c97589e9212f034c3134f8fa3062fd27a2c36f07d64db45598ec5149605648a34b039d7e14ac1fd8b0315dd3afe30092df01be0e8cc0f83a318c6003c4434b038c020eac70188870fb6003cb148c630c4e1a5c29580bf1c692bbe5bb8a758c8a2dea516cb872cb24df45c249e3a52632cc04a88d72ea618044369293012a235c46e88bf14ea425c388886b05e2278c5f68b7f17322d1470c84351f1d278e7f2809511ba1804436929311ae1b9c37488bf14ea425c3888075221a21ac1788aef038a0fac7a287972d361e3c3c6824f0aca1a2c5168435077a26444d093c913c602bcb184a2d8dd21b9c5818ebf145a5af421480af2de53d1601a91691e8a4f244d289a31cc234f470c936d14862d7a84bd09719654a4652580bf1dd24a3e7518626a12f5d4c3008d01233e425c7f280b9a33e02e45a48b37168e1c046b290e51edd02e605c92418c922dea680ce49279e1ea46068b4717de34045c05097a12e467a90cd20d03ea27b28cfcbed16fe2e645a28e1907d63e167c28982a12f3f9484b9169968244fe3228b3ca12f02e47a2cb770c9a2dea53ac6e7012a237446b92931e8a1d6c7a0953f14ea3fee5dc8bb70f36141a7a0c601221a140ca1886b3262217942a04a75812a2374724886d2526235c7a08cf12ae214ac8648a752cb21e6c21a8b4b17e6573c07885e69e8b21b4949809511ae23743738f4119e21ba430095a714ea1d94443836d1ff62ed453f8b0917722e3c59d8bb717622ef45d98b59271e) (ReplayFast.packedGroup 6 0xd3e35a88a1114a4b0415087de85bb1ba4373930105ba494435a86810d661a5c3008b0326e60c2c06c80bd27123fe4631947309c60db41a79381ab4e4e029c4c8712b694dce92886b516060b74ad3947b0d2e3d1c9b984e309ea5c5c03d830904060cfc1b68877146e4e066be8d3d111e382a9b9c2dd26970254bbf42dda4a21ad43ed86e70d66179434086971e8e025430082dd26962ae40698f1f01f6559216ec6e90dce0b749acca0b2d8d0b7692886b50fb61b9c35985e528f63d1c04a860105ba4d2e00792db267f011c55c42dd8d2e2ae43138f1f10e211d446788f305ba0e3c02394bd04460444a8d4f1fab4e2ad402385430a22454c9948f1f10ed4ca651b8a3d1a7a330c447930a96071a04359809508e22c0c95b88ce953f1c0c54f9800a64f5ec4485946aa63b3fd4a035315acba2ae2928d2512c514c3eb8b910ea61313fcb3252518dd21b9c928930194165862928d25125e7025494ec6012ced4946238929d260222ec92894ab25e605346575301a53a180492897f525e73d1c37386e929563c6c03d84f52cc949469288f46a5e32da45b58f9916dd4bb625484af25c14a7604a929d2b4e11c447988cf10e2314c43b8a371afa4204b3284e30e4254e2928c06324a14a7694e8f4725a3229ca52841524a313fc928529d8fb61ba43738f47253a4b042b894a520123c6c03d52c189fe46ca94ec4f523654a468d697bea4eb2e445cd8eb7172948ce8718601010615ac93a807d0f22400406c928b2d4948c6224868d0d1e159409f8f232d19486623488f2a3db1c4475a4c79902215ac6728c78a3cb2fb475b8c0ca3bf386c4d851b78d6a1f2cbb5519f91b641a28cad6df0785463e3c8828f109d3ed68e18fb5281d460e1c483649e3b1c243f4879b1e3a3d927fdcffb184d45a61f28f1a873702541cd886311c258ec22f88d3101a5f2a7ddc2e71f75454617482090499411e0a68ea12aaa1a542db884f051e0a649844ffb97e62f3475b8c1c840b1c54102873899b3351403288a7053a1ce21e8c3d119b2229a7c0c30d1e5248227b7c8db07753d1e04a958a9e830ba4126829f109d3c6e189801504d656b41ed497d92fa2292769c14912353926300868d010601fc78298229c0b233423388f29bf32dfc78d8bb09b7b5abc5cc4c9588e2614c03d4033862600ca581d47b0d661ad434082610cfa23ca531cc3318421e7c61f4a4987f64492517c1830ae2246c03093cc942b06cc248493d860e52a4207829107c11a1e17983fb142902e651292e0812b02e4b1680948a5724f456145258c02188c31386b300ea034c38b952485770c347f84095812a235c8b780b9068a21b4300852b22be1a1c76987110a4a21ac8b589ff05762922343c0b9072a1a1a461cded16c91a1e29588c30c0221b405c809511ae1a1c53148c38c0221b404a88d701721a1c1cb888701521b9c37488c3117e2954b84969704462c0ca3d4687868a11bc8fd8ca724663922295c86d0172350429545338c0246da292c0b9012a21b43008397110e1cc4311862701a614cc05486e70dd2230c33f85252e12420c8a8807a8a6721b423785328a574a4c04a88dd1ff602e446b886d0c02569c3ed8a2f1d7e0e5c443852b001e188c313869701a629c45258a4d1cba3b0464a80a923e64dec3f3821321525e343438bf517da3c945e14c958dce1ba4461867f0a4a5c249ab822300f60d8c43384e0945f025446e80b910da18041ca8a2f192a47cc237830d2fea53840808364992b21b404a80b9072a298eb248a2f8dce1ba4461970904460d841b183111f85282e37386e9002d02e604a88d7017221b45058bf9182e4c6cba74a0b812a235c05c916e8bcf0fec71a41d987f629c4179836f232902e605c809511ba18040ec85e70eb2140ca188f410dce3f540a68695276e43022f3c60110da02e40ec8cd7012a235c2f391fb14c6282c63c895e8bcf488404a88dd03b2179c29592931ff602e446b886d1c065d1c64a8a2f17da36f45e14a2f9c0a28bc9be8cfd8c922cf264ad3bf0f362fcc517c6451799179e4368ebf1e95076605c809511ba235c949886d0c02179c0ec8bb917622eb45178ca7208e31e464a4a2f97661ea45da870116ea2c245628a7f176e5fd43f48d6516b20bcc638931b297e138c27a8e291bda33247e48a2f08061aa428d85f9039232420ecc5e70172025446e88d7252621b430081d923f6329c5058c790026005c51880430eca2b0a63cc6011bf1076698d86012fea0ebc3318d6503b229ce5a48c0f139b19245f841d9ab4e52fc2718f3919fa07646068487968e19245f741d9a78632d452689cd1cea4f0c6be8a1f196a29344fb8c8d19ba33ec3f48a951c5239fc64b8e9b10464344671918f16be29cc243851b0a3a31e40ec4cfd96aa2e0467e8b849e732d34609864917e93b367748d5c9ceb2d2c597c64917e5278e34b8df48bcf02e404a88dd11ae4a4c43686010bce3fec6539047118623045978c948bcf02e404a88dd11ae4a4c43686010bce278c8fd8ca7141628941d592e1146237e63738811165f15acc1086950e2e4792518c013002e00f2512c1c302e605dc3124a0b81023e024f1cebf0c02569c29583fb1416309c5c189e31835282e75f852b14160dbc17983fb0fb6569c30083ab110e003c31186270d2e02fc50ad19514e1278e1b782f31c52)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x12742338469188a38f42b3807d0e36298268ccc3518763a6c6164c7da69615160198f47012a1514271850318fa30cc61c8c210e061e6468c9223299131f67a385450a06138c01981e5012a180468c8db10d2e420463e8871118f231c82894e12d4e4f4a63ed381146e21dcad38c7d1b52488caf84db1806634647a385450a06569c27181e5012a1804346854d2d4e231c63e96672b8236f455a864707e22e5268cc5450066337eb8b90c4988f082c1224545acca00cc0f28f470c0202a42a293b70d0a1504462c5bf09ae246a2a2c1e50c021a54c0b8601006607940c18695012a599435a8f4727a613eca70819711a623cc11894be87a353840d088d484630e947bc403383ca00cc1e8911b0a8a3d1c281830728f61acc20788c519be08c478d84c68a8b07941e880331e8e140c88d83070c021a343478a6b02961514031840f19be08c4c1d4545902a163c2a28207256515169e8875d0a890f4601981e5012a42046d88c391842311c2718d190fb630fc1e886971bd936c601981e51e8e311c27a84ff1b621f6c1e8947b0c4224f4a54814d04062b1a1e8cf4709fe4b1427a8307012a180434696092eee15c42e1826504063bf415192c710be0f426d8c0331a33025430086b52ced337e23897fc988f0254bbf803287a308b4b1e403383ca00cc7a385032cca51ec30083d10462053434a93b70b7e1d742a043d180663d1c1e8875d28b9131e00b952487a318040f28ea100663d1c28196650d6651ec66b95250e26131a118cf470a063f54263403383ca3d1c29480950c0218343318231186630e460a8c210e061e640198c3f18561fa495e8a1f104217441e886970d1a15346708a111dd23a8cb3243d18e063ab46f68a4d14260b046704033812a30845b68c3318721e643818b29154a3d1c30086b50d1e3dbc8d9868d19764c240a284e309ea3c14b5383d1294a00cc2cf91f307b62fdc5c49031086630ac17987210fd227dc6648c8d0a365412462c4730296486a118c8c50d6a51ec0f28f47012a180462384f519be08c455c4d038296588a66fc871061a11bc43588d10e3607ac47982651f0108c60f288c50d6a311c3ed800f210218847a384f509c6569c35986b70d2e180463e8cdf1a06020402392e329ee08c434a4d0383ca18047508d1899bf020c03f8cdf1d42292c03d9169113131f661a8c3b18462dbcadb8b8a988f025455c88c50d6a07947a380950c02189c0698d03188e231c6d88818988f02547a381e5118a1ad462395a728f61a5c68c8db11dfa217c63e9539156a09946ef845f18a621dc51b8d3d14e23bb26efcefd10c6234c1ed840911e536c62e385bd280d346604a88c50d6a1acc0f2860110323bf401086951f2e246c2398a4680431a140a580212d8d311e0238c47118e20642e394a0988f30ec6168c350fd22dbcad38c47171617341b98d189a07079446286b5012a11c46818871118e0c34165970c9a073d1c46286970d6e1acc35a80830bca4204ad387db188e377c66fcee91ade21dc6d48c531a061c8a623cb6f1716337c1b98c469a0707cc91a4cdf985a26e49854b038eea337cae048c58c02079434693b71e8e0254b328f050b7e23143ed800f153f3f1c55c48c58c021a347a396652d4e58247828313210247cc2cf977704ca138c9848f6f294a314c1ed88a710ee10cc3cb8a37147a28d46be8cc3191a1c84a8e8c1d183e2a5c5908add22022e0460d8bb3287a1fa49f144c78eba3ad20f2c0951572131c3598f4703ca140c300862701a6231450dc6e90dce282c00a9524857711bc15d48c5a0321d74a1844c79e8e47340f2434f98762dac1f88ba083cb02540f28c331872308438184c709c62314979834e91975ec479787df1daa4c9a263d34b069f02540f28c33184230e4381834f09c6131c462c6970d6a37b461f44c7869e432c7a384ff09ea138c04a81e518422db46198c390f321c0c5fb8c1515da2a9433184c717460bd461587211f921fa466489f71afa17e42fb851d19ba287c74d906121a240cc2ab44c798421ba4373900914363c6c1f294a51fdd0d3e04a81e518422db46198703182a3d1c294860d2cca1a5c35a8c3f1bea292c5268a451dd2397476084c7069e2e8a263c67f012a3c2c300847116063fc411e87e710ce13846818c2a869f0fc46108c390f321c0c5fb8aed154a30ac71487230fd2161426384f1153e26ca0f2c6e90dce079498042dd8ba20b069028ceb1ca9079604a8f4705ba22fc1a788cb118a1ba437386010582382c27184f509fe432c0f286930d2e36c49c08a3710ee0db455c947306160c2456341e59ce601ec184886b03ca4f7c89cd2c51e35382e9a582c09b630c1c7f842c1812a0b7416082c71e8e22fc1a787db0dd21b9c9ca88cb118a1f9c70586b30bca36c40078f1fa67e14aa11ec68128f608f464a4db18cfe1a5c840834f2b4e18046d88ab9156a454c78f931d24a221dc1b6837d06c20d8c43384e10c4e144408887470976280c5de9139171d49464dc93289b6319fc34086b328f61a5c3008db11fe20aec33e823d07be219c629807b07ca21dc2708a37147a144469e8cc311321d1c6164e0b812a4c5416e90811e8e22fc1a788cb0dd21b9cb3284e309ea13fc86594ed00f65a5c1898f1b07ca52ac7058a3710ee5dec6294e0bab4e35f469e87211c164bc460e94c7183d) (ReplayFast.packedGroup 6 0x3814afc8225001e213c9128d5f0a76589a15dc6e70dd23d1c27f84f500f644e40a4d0cb2d2d039e9a580938dd21b9c04a96251e8e024c27a80950066203c03d81490d6e51ec31082df04be0894073922505762ae2112c475044a0b3a0a4c033101e024c8658f4709fe140cc3480950292238417284672c5e233c42688630fc659d4b4b433590e211d4112830f06d505260498f4709ea01ec86581492d2d0aee6af823d808e04820a4c033101e1b9cc34847104d6087c84440938dd21b9c04a809326b23c2a049c0331e8e18040498755203250c2049c033101e025430096650d6e51ec16f962f01262384233884d255e12d425c900f0236189a049c6011e8e00ccb32867f21020254b17947b0d6e1a5cc3486e70c1a489411e8093154a2bb46198b6d1746308461f8bf714c62eec6fa82f51d9e17dc2fc8a4b1cc205245c483171571052617a8e191e89024e16f880f057621c423a8317044605247e1808704be0a54049824700f6213c433853709c10aee15d8ab8862f0e4c0238d6285771a5c6298cf10c4e02fc15d80470a8e14447fa931105c600741098317048e21ac04388c9059d0aee6118d5b066908f6019966528f60b7c33f86810d2e203cc348f47012a180423882bb04c23fc411e8d5f07be0b3c43382f109c20f9495782132c5e14444278537297e189c09380bf06da0cd41718b6d187e298c559433596ca115461142e39a36454a0a4c2e3151100ce0198f47012a180419a850309fe128c23c8a8d061627e475187e5119631540a48e8f1571315600995ef102248cca3d48cb9e8e0cd428184ff09462a34019847913f21f9404a88131e36217c46547e59c161f924fcc0190c021ad4a6889f8951b02547a3833508f2128c27f84f5151a01e4776830904064dbc55c4a8d866a128c23c8a8d012a3d1c01984f518fa5b1c8914a8d80663d1c27a84ff151a31f4281860100fe47ec409807b2d360c243f282a1053e4f7c1a086210d1d2a3635a97b11216322454680e1061207fc1a0447989463d1c19a84ff0066180437386e908f20c2c06c801310264e2462a965d1ff202f4345814300ca408c705c2a1053e39da62ad47b0cfe381481149f981b21ad48cf97b1121659740e294c1191111e637486e71e8e0cd427a809508f25b1c785447980663d1c19a84f509fe128c4fc86e90dce140c409807b2d3611e43f249f98c021ad4bd89437151a22ec37744a3812a0cd462a8f471c1600cc4fc8ea30152128c4088f1e89473bf47058095066a31544fc8ab900663a8c7a384ff012a1804aa1965d01a601947b7885f11aa23344798469093e128c00981230ad6060a7b7cf4709fe140c0198095159e2994009868501f24e3443188d52432233277ec0951dfa2ae278dd48f2d7a58da77ecf47066a00cc27f8e0b18aa020c2f289f91d4602a46224ea3a3f6131a62ac09518aa2ae2739c7a916d5315604a8f47066a140c70580330dce27e43748013102647ec27f84e32a86597403286970d0219fc03a82632d861bfc42f88670f2e4abc14d829f271a39cc07580fb19e2315423382cf04263a8c7528da90e4232d45268ab526da5bba752c877146e28d46be8c8d0e420d545c04ea397422e946f68b9a98ab23cc62a88cf10ee10cc51b8a351afa323439083531701382e04a89f90d6a4c524fcc03313f2382c63ec60118f231f2705c095157200cc7a383351d4a3a8c82989f91c1539ce61c8c21187e1ea47394eedadb258da752c5671e8e0cd404a8ea313f213d40198e0b23f63a049144ea39e8e0cd44fc86010d6a1a3c751814b22b6382e0548e0a9d4718044fc86b50d1e0cd47a384ff00663a8c02f95430ab53a8e03291b7029d27e64fc85669c931ba43738719002a204c03a49f9866a3d1c37389f91c17011c29549f99e8e0cd427f954300ca025401984e30a0613d47058e490dd21b9c007853d0f2e0a7c14d89f91ce72db45d18c21187e30acb5d93c293f354e45639153002a087c9e18243196a0db44fc4e498dce47ec7408ac71e15382e04a833515721ad47a3803309ea1ba437395431912228400788bf0a565a6c01e4e05a55e51aa19ad34b0669377e3d487011d4936c66118d9718593176438916a866b025430083350a4b425c55c44c798f2414c00943358c0252fc2929665066a00cc35a86b31e8e18042638c5d18fb02042b593d298bb02a42f28c45808e4b6a263c0331e8e31e47409053098d0cd601986b31e8e020c8fd85e501520cd400d88c69197381446a43358066020c03f91fb11960cd250dc3ad0489232e0548f470c02189c2a080d3251a149a463c5270a811496b3285250acf025455c4545a062314c5b645258d6600cc7a386010c4e034c50d881300ea1c64292447980f6098c38c8309285107963ae8c5c812711d4a6140339e8e025430081e5006615140498c33187231f4271850309fe308484088cb18561e6461f87e91bda3f8434b89f72f121a32049c545006607947a380950c0231f428184ff119611e4463809288f302547a38c7d0a060794019854509fe232c2718863253a1a5c9c08a3710ee2ae41b6947281273d1c28184ff1196180404986b70ace5a9ca70957527a5024e7a385030c021a343478e492d725a9c1e88e7308f22334af38093093e3112465d7170c021ad4347868d2c1e232a2b3c0950c02233446a88f3093e)) (q (ReplayFast.packedGroup 6 0x39c7a397b930d2180407c825f057601e4b46830b01b202f40d288d510be61b43c7928b1ced097e07c8f470066008440380952c5e0894a3d86b71e46098c87197d9029e5ee4c349053098e098451880430c42151a07cc22528f600cc01088070d6e3c8c87197d9029e039c04a8f472c5e5ee412f82bb00f25a3407c88d5033611dc9ea8ab901a608f207cc85f10c621c43c7822725160a3c50d80f927190aee01080951e8e00ccb17814f044a201ca3d86b71e46060c131c5df0ad6463a12fd47b0066201c35b8f2321c661a463c929120a609a443390c714621e4434283e105d21cac12342258c0200846438095029e039c01988072462060eb119122829f039c04a8f4700660084bdc880730d2180403f91fb2c765e9c0c186970d6e51ec79181c3029e5f64b80826305be5f7c42f88670d0a01ec46a8433044a036405e93550209089621482a303e62ae4069938d1f7a03ac1b6822510ee2db45d18031187d08966788a37146a34f4646835317162d547558b7283071804073868f004247ec03f8efa82370bac42640e7804200cc073811b28f619fcb8040e79e8e039c27a80950dd21b9cac8414f9e465b4a08dc0331e8e039c27a86e90042025455c965d2a86601c03d40e78dd21b9c04a80332c5e008440380e72cca1adca3d8e490cfe3c8cb808791218e28c4945828f048d039e373809500660084c348cf323f63a042638a0b158d02d67e48a9113ed024e25c811b0969008601998691e8e0254300962f0126008405a963b11c2097c28184f509fe039c80982250d1a1a5435b947b05d62aa40a7985d09f612e205ac021012602547a380332c5e180405a86b728f61acc12f850309ea188413082bb10e20c1462b8e0526d60e6cb53880d0e36060cac9883a873721c40198f470c025e9c46a884f2c2a177c71e42bb812a2ae40498021016a51ec3598f4704be188413080330c020aecb53880f101a1a54c2e93548577024c01080b528f61acc7a3825f0c42098404a80332c5e0aec2ef8e0911aa218c702936b109d0aee0498021016a51ec3598f4704be13d43108261012a00ccb17860112360aec0cb93548577180427a8a2f12361884359947b0d6e070c76a8e3d0242381416f853b109d098610494a884bf4d2c01040b5812a1804b3b8021812602547a380332c5e61a430080b50a0613fc010963b11c2039c112868d0d2a1adca3d82eb155259b4c2e961509760e9455c422591c25a9c78285df1552212c17587e281cf00cc470963b0c020e6c22f88d32d92203468186948043159c07380b50d6e0084b8b8f4709ea024c04a80332c5e180402382250102177c97187670a910896300891b145e4b8c0cb812081cf02d49878021816a024c01980950c02039cb53880f101a1a3434a8ea102960082073cf47016a13fc04a8033012658bc07386b728f61884130822523e600ccc34860129ee041c18a8f51208d039e0498f47016a0254019962f0c021a3478285bf0bbe2a7a05ac093012a00ccb178601016a097c07388e105762034b3286b728f61acc1758e3d08d22ae4172c1bd306d0aee01988e11e8e1804adc98230d6e51ec35982eb155238f20a7ced31c79039e2b396650d6651ec35b825f01260254019962f0c02039c3ee82051d6a425c3898e0e81cf3d1cb3286b30d6e097c05a8093012a00ccb17860101ce21c415d8e3d08ee235446888391889039e7a396650d661adc12f80b501260254019962f029e02048fe804701cd0b8e462869481cf00ccb32947b012a61a434b825f05d233c405a962f0c02149c00e8627044e02fc125824701ce0db40f9907d25de292c4bc832b1569053e7a380330c0238f40a7909727a5097e04a825f15710b3e13a920884bf02d404980951e8e00ccb17860104be1acc17182cf029611cc1308695256e234446288390a810b8e750814d029e1a52167c09300663d1c04a962f016a097c30080210577177c4c04021802e448c010891a84c3052c23992b711a9097e300868d0d1e32ec0a58a47029e00542b88043146217847a6414f8bbe430205ac09501263d1c300808300fe599435b80b5029e006c76c891b2b1e08969718ab8829f02547a380332c5e599403f80930c0202d49e986b7029e23148fe8ab8816b00ccb32947b05be1a5c049963b101e02547a3962f30d2180423891f304c22354167885f04263ad455c8627017e039c62980472a7202d42a340e796da30fc5318bbb171240c434340b58a220b8a049c0951572024c05a80d9061602540198f47044a140c37386e90026203cb17860125be51ec16f8e05109a22ec72b8a60816b089401986e70dd2024c009880f012a58bc30080e70d6e51ec340862105be02d44708467109a233c9578863097212d405e8117201d02d604a8ab901ce1adc912803330d2024c00c86e70dd2004c00d8c9528f60b7c11286210d2e3d1c28184e3101e0254b17860121021c6c62e92e301d602d443588bb1192214c426853b0f2e0a5497082cf06da084c12f8b6d174630fc5dd8b89086a3b8212fccf11d490526023824681cf1b9c3748093002608940738148844b024c04a86010a49039e00d803330d23d1c0a69009062a11c41ee85710bc2163cb388a3881271ba437380952c4a3d1c07384ff09ea024c37486e700660254407807b061244e4b8b82bb0d6e51ec16f820304be) (ReplayFast.packedGroup 6 0x4a2258d20301be227c48584ff0c550e6ec35924c86bb069c049421184960924173821085c301946a28f3e8223219c43484e081f70e94023839b0495024607d83a5008e04943b380df06ba02447ba92db0a8e2b0c2c8915100c9024607d8047074a049406f8f7501f608c402383a5024a03443b380df01220d740de82e10086005c92a92db0376437410480650bc204421aec08301f608c40de83a5008e0d743b2962d1ebe4bb4258876f1ae90d7607d8047074a049406f8c4885c307fca5c801481271bb401086f081231f8c07d8047074a049406880df0ece0d740488231037a148400b82e10126361c8618c48812703ec1188047074a049406880df0ece0d7404881bd0a42005c170841d0126239462447e3808e0e9407d812501a2037c3b3835d012210743f1806504120b9c7ba93988fc713cc2a385430ec6176c7288593114d1d9e1d280db0ca706fc7de44ab987230ac64b8c3281f712ac18280fb074a037ca3c86272c0a165c96f44ab874a03ec9aa80df28f206f431392df020e165c3f2405b8042016a07dcf7501f50d7e2f785ed17d50d760ff8309083a54aa07dc3a5008e03ec04080fd037a43749aa835d003a4e8a1aec3a501f606f47de80db26aa03f402390dd01024b6c0d281bb04120ce4032892b0b26165445381119892498c48796d70c7a1de207dc3a5008e04447de835f0fc606fc6b2835d278a14842dc86530a96006407d81bb04125df21aec7e3074a011c1709399049607fc111876682230e9402380d101b6044425580ab06ba151c29093c5020e20ee1708d4286bb02ac279901300ca0b9c1ae47e5861658121aec7e5049612cc1ae82268fcb020c03f82e10496361c25947e3874a011c7de85490a8e06fc2c8901329b601923b3c227010601fc3b347799c822fea329c03f0957041c0ff822104910d7e1d280472f860d7c12584ab1f790d7e32983a510c60cfc11481ff2f86581402381bd095e0494023835f044e020c1658f9315861d9e29386578036041a329c3a51f79160e6be930703ea205c69e87031bea38442c1831f080626c448c90b90d611846301860513e9174642f88630fad16861ce90168aef1d64a2e455d81c20e8ca3b81288aaf1d941d0914889930c1c19e92c701c20a7c03243ed96e246d45a98e61134a34821f4cfdf19f25c7a1bcc37b088238fc181ce6102c10b565d1909916d9089645f88c1035504b6a6f949081f303e40968c49187e1ad401091b3218a5a14a76953302da3512096c12d18263d6409680f91876304c32d91a7179d04b609680f92d561b2c01082d50fc6016cb8197250cae0db41818653044a2cfa181c22516890b5636580210fc60b5432994e721fa35aa16ad0f92cae2d8a0c3c9c1185d06160c3818506a504b607c86cb025a30d460b8b8b0042310c3f5865b1ad62f4c1b983790a060fb2096c0f90d6a180462f40f981f204b4619802118821b2c2428663182a30e43f58c211c96295c5078ce32596296c7608a591cba1e646158d5321a22084a9b8d9904f60b5c2e884c923b104b607c84850d960084331812d188630d461d8303184504b607c812d23ce04b42ae812d090a1b2c33187e306062a8a096c6cb0042180435a812d187a2e1c1c082d51ad504b6627837707021214365866306062e141f48319073204b21f4d65716d10dde010908686071fac72591db0e061e6452c8a5714b6354c7748a0f1d821c8c9658ce310420a0c2d08e55054e403216ac37906e62d3496f8b6a843b09643bc412d8d6a1b2c01091b3218a5a1427194ed2a66166440a829f1b82508207cc0f9025a30fc01086cb1882496c52c8979186630ac3848021188223c4a75830321ae515c5f28ba307ca33c45b68ef320621842096c6cb00421f9407c80210d9604b46218b8b0ece2ef2096c71d0d96008447894eb0606515cbae8c53043a1fa46b5951081f31b2c010866301f22a945768b29186631045c48c391e262eec6108c2b0fd21e6492d870f2896354c8cb8a5714b6086416a85a90992264c5078ec119c620842bb8557139625ac4828057242e04b41f48f3481f31b2c01087e501f20dda3f2cc3d17722e1c3b3c3810ecd03e636580f90fc6496c52c8d6f30e103e601086cb2366138c07c47e38042544210eccf118a621dc51b8a351afe264c68e8c8d1fd62e348798bbf174e2dc410e83508f3b255c4e9472ba81628ea1bbcc43187e30d45c58bbd06ee1fac6b540f9ab3e5b14395879d1c96476c52c8c2101f22eca3cecc33176e1d9ea308d1f28891caeacf96c521d61fac619925f28c11ba614d82a109711b9e10787388d0f0bfc47b4681802e535233fc1392db9159e40997a68a73082c674453790e211bc46845259496397473f40f99ade5182073c80f01f1008601080a301cd13ee1b88454898f052c48d44a38fa2213a23cca3316f1119eb9d957e87eb470cbc283f484c71fcc131442f91c25b3a1cdd39903bf077c11342df82720f0a15dc2d50f3a208a131c219161d098618280fd230508761f38df7043a0ef212fc3eb21e108de5cc8b7f086a2ec2112c047046d053e674820b00c9046e25a84bb2956404c1508175085d03e6438983881cf008462440959bf22e62019c53917c500860198021100e0254b1782250d6e51ec79180e711c2046a073c22528f600cc01088070d6e3c8c87197d9029e))) (q (q (ReplayFast.packedGroup 6 0x3a8e6128c0d0da22ffa750cbfb1d1a2fe2748c86306753a3e22e83da9d0350e41628e7788ba004a735c6090c0e01e272bcb7d0d322dfa69cc8e51a7139263f58c38920b0e6480b9013120904fe09f8692897352ac22e84b89c7b2f943508c069c1f00845f54e0b973a2ed45c18e19169138163768e8d2b29286e0a48a1a8c6f34746468fd90c6e422a6fcd47b25bd373696f8dc58c4e165c0be86c682c707d4003802b064e058c8354dc1977e00845d74483a8f6120a4ffc86913fd361e01b8039268a2af215cc8ad057222c26bbc75b24c5328e3ae8d9e993f175434e92f4989b17d46994afb8e221f0c56fc8a10e6e165c087460f979e3d7c5a6447788ee004a0e2ce09119e1724468407b80f621846b2415582aa07140bf45d9873a349a03dcaa701c201ec7958065296a229a03dc3a12d6d0106209830700f6010406c8aa689d3020c240438b87160cf2020c0411e9d0d2e3248b5280fb01ec00d801900fa235c47280a30c0208ac65d90092f2a0d2c86542618c922d2a03dc0411e9e211403d9361060e104c13080650993038455342618b3246cc26441d581c23222072c6230c4a166440a407b80820c1c209807b108a3caa03dc07b01ca2a9a03ec413114a075403e822b8d6a028a0eac413114622942cd8307003201ec7d78065242a02b4a36407d8826228c452859b060e521414a806500f705ec5534041860e104c1d192ad06760cf405180db01a2075414880650082228c2cd88a480830c1c20983a3067a036c95680a301a2075419d81e10522239446b804100f601fc13a8c8900f21c5c032808111c6158c735407b860e054466984811d2101e603e807b00f2004a0eac30708263132020c8d708260e8c95690a3060e104c1d1833d01b60cec95680a301a208ac148806510de078402088d7204e075439a82750e2e3224c1385630f1a1f9c1308e91086622d2130cf2d04c20542115c30708264b341f0846d02a107561d18413255a183c1d18413255a21bc0ea8bed263634120eac8e303aa08ac5fa41d58746104c95680a3148e235c81381d509d240d45ec41d594b23ba4437830708260e8c19e80db255a028c34b86f126c232240ea8bd91806474498d8bc483ab0e8c20992ad060e104c1d1833d01b6238c2ec86970d324d843cb8c8921fa07545bc8bd710de419452d8ec110424c6c01941d581461bc434c830708260e8c19e80db0d2e4d846448be10e06238c87e80d103aa4cd452b8a0f0ede1f3c56f92148bb31b44183841307460cf406880db0146075457d8dd3193e49e483284330fde17648c2815126360984b9a4c9f8da239bc5f84afb8146291c274ca57135e0c1c20983a3067a036c19d867502560f8466981e1052209d4c1380650b2e164caeb804725ed075647188d711ca0c1c2098bb114fe2b145d98bbf17722bec1d192ad0676028c5d581f3175e1a6436885ef0ca22ed48768701115a296452b8ee91cba25244d787251b2636640ea91f50ce613a431e85a90a3e029481c4c4d993e4b32264c30708260e843b796b7067a132406c80e10f9248540a8807f034209d49664afb91ca32ca4afd19116751e963d48f5c8e5f2f243cc8bcc8d03328c5ee43798f4a223a0c1d06d2db9010e0fa90b9136100f697a8c4d1bd9005e17983788027005c76f8afb00261a040c19483262e257a00bc1831dbe2bec1d58edf1aee2bea00ac44106de0bcc31f401380264b6439794828027207c0c18765002a005c0098043007a2b0a6bcc57712ed35de00b8015002600f49e28127024a05cc0e14d7580be09a4a294d419a822212424c849182d357e28c8f7b1b31350e1d5923d1a83221c3b088ee9a3f1d940efc04726363d7c1d5886103bd2126ba88bf920aa41f43228c3f17a6011c98d87651ebe0eac43088ef03bf02e4040807f25b62124a0f81df0499021e04380490485340e5f486a7188533ce0af862499d321bc6a04c958aa61fec3ba4c878c0613f431492af0e7931f658c8021166131e636a86cd171a00845be4c5f80ca16343114c5da5fa371262bc5970d8d06c690681b098ab017c3634c4f98861b446044c4597622dfc5a28e1917312f9e8088c42958f2fb45fc869d17d52aa634e8c0b15023efa551cbb116fe306460b84411f7d2a7e87b8021148d2a465ba92d51715291e523835f17ad0d6e879835b2d3d2a3680a8b8a86af4094ab5835695133fb46214a8196fa11045d74a4786be3d22519c3eb112928c66218dcd115928be84c96d11565282e90d93ad07b927e66e98441248a29624fac0bf0c4a1a5c1f448cb9502296452f8e5d121a24ac1ad846711962d947638b6a92572e845cd8d991739232e4958a8114be243452c897919e20d6c23388cb17663b1c5dc498193022dfa4e9ccd3090126065aa8b3716ea458c5b9496b96c62ec45bf84410d59255e189917c92572d4c5a48b47169a2ce41ad8ec6920b5adc03248cb86f642b2464c65d1721231684991609183487c60548bf8f564cea45dd31b16a5145e7928c2e8a2b145428b8c7690a723a46bc47e59dd24f0c271864702be188a3f1ccf710464d0414196a08ecf304c6078e6f18311bc65ee8bff0d323032376d3bd1812305c34c8be68c7f0fec825439ba3ae4b7c9578d76845721bc98d8bcf045618fc5f1422b860a0e5c437920320e2037c9b78887045608fc1b18f290736) (ReplayFast.packedGroup 6 0x8c2cb806505260a7414c8855109a3b6c25297fb057a609429d8246894b165c05186c28047238c45088a30046018caf286bd1f0e238c4e484a5111527260be8641084d008e11a88e31142228c0be83e500ca242c69494a50532008a3e6cbf10dba300215ec2bd044e207400e8ebc8047238c42687e710de33c4436835b10c260943e686c3204e222c313836d004602fc45b8a5914be25e4730890d1a3e26041948b3516b238fc5af47cd91c65fec051423591c62202087c8e30ea61f3408789c910be220c45088a302fa0a640328597046a3c3a4e4c7cd0ea6238c56f410f8f9a1d4c47188551392378408749c98ea6047e471811e857b0b2c15e884c8dc321b446f934c8b5716ac12c8969139201cc37090a49c1b11a400941718b364abc0b84e0596be40bc36a802116e1036e06d91349b632ec460c8eb917311b9e95a8672884b1d64bce885f10c61b9c44c8425143535b652c959c9ad71d6c721430b86120c2c03c46e78fb21b9a697c8d71a5b415c4678c53a9c22aa62e4809294370e8c84249ff8e221eec84848998eb20b820f6d04919a607b418ac31500f120ce1c994b690631d847bb46118c22038c4f54611974e1c44430861117f6380c1008b5321f61ce4621879707e25c6c4438ce914960e9c5c68e611c322efa417c31900460db46128e03072a0e9c5a9882f194e370c18a89ff00f120be5df8b8d0e2221a43088bfb04e2080407890fb0e7207c4621879704260fec7c29344905b221c442875f11dd1f96404880b00251df68f1888e8cc31fc4bda882089d30204274449995c62ebc76e8b7c883723e42738c9a86d31d8c50d411d8f761efc79187bd0f2e10cc3f3880b0efe2024416882f106620c43be8807002606840cd841b093204746118c2d113219841b483e110c622043f24661833612f433083a7187d198621983a516a22b6c6168c231306261c6be8cc3278636c433084e30a2215045e94899875a34bc1b443ad860e0f8208ec8070f7a3c8c3dd877d1016202400987bf083612640cd81a1106620bc416877f0fce1e5c08e83ad11320da46978ba706d210cc5b883a715524db244cc7bd0f76202c3bf882d105e20cc40388090026068479187bf0efa106c24c845d1dbe0f8411383071f662dc48398a1b13d50eb625e83691dbe0f8411383071f66091208ec8070f7a3c8c3dd877d1016202400987bf083612640cd81a9034220cc417882d0efe1f9c3cb843311320da476f83e1044e21a443183070d2a3ecc08e8883115e373c52c86971ade05fc376902101ba568a08ec86311020eb46e782470d2e04740bf4899833620cc41787e70866117425e889918a634b41b687e70f2e35b41d3967c98a70db46b683a7174522663f38797086622646e74aa385f6383244cc19b03421a5c0bf959701c21bb224cc4330f2e1f9c416882f106622645518c53185e12646124aa388da118c3f3879708662e3c5d38aa3115e2d5c67cd36314ad126638084330f2e1f9c416882f1066118c44c8c53177e33e4b448c410b6612645254cf980223104c1696ed1d09314e23187e70f2e10cc55188af19f260b2551c19b03421f9c3cb84331b9e1a5c0bf959701c24ef244ccc23185a00443f2c701188630fc4578a5909333ba472e8d6f19ee1d2443b81f304260db4122441b905e20b43f3879708660f9495795970836118c23684292d1212644488c43187e305c6118c2d115e313c52c87e51c0912665228d1d115e421a20dc3e51546106c44c84991115106e208841b06d12a8e1f284331546404c55488911886302461f8c1717162dbc368965695470f94219836908222a8c4488aa9949629146b78d1d115e581a551cc43181230fc60b86d118a635aa44cc433204e2a8c4248aa9163e22647508c2516e230bc5c68a4b0e020bcc4604fc390ca3e5e3c785c30f253e4e3c787950b1e15ba7c0d03d1ba53de61c68d549eeb165c3134f6f88d6499a7acc0dd02fa18927abcbe9075230646bc91269ea30ea46934f4997f64cc46e4c7651b922dc487a8be92c5a41cc47188e51e92221c4308f47008e02e40408f3f0a56188a7a4c3ab1e8f2d4c89d8c189e5b028c8134dc98eca0e8444590f517d23594430886300f6227c6b9890a9587011c3b295831e42006c9d780810fc7149c56147adaee21eb43f148b3979e2f4c5e4852f179519067a78f2d01461b046e4889f11ae238c45995d72636218c3204f4587c20f6c0d084808c830eac3b280471e7e0204041848125c219041ee4f3fa4964b6a796c86f2636575a78fc7ef20c92676437899c9b9337247a74d0988e611c400948b38146023c81b80a30d82010404788e51eae166c20690ef0866117c22c83a70d8605dc25e82ed1e3e17bc4598c1918262d8c5bf87ef05e6409c45b8a5914ae252451487011822342460648b3811e195404785ef01461b0402088e51eae166c20690ef0866117c22c83a70d8605dc25e82ed1e3e3cb45a68b35166e2d4c3f782f30da222cc6838a59169625246848701168d3cb605186c111ca372278fcc0f0caa19449ed8b489e371b447454f0b8d6e028a0b8c3dd2cea05c40324efd81ae01e265dc449197601e277dc3fb208128c65188c2c9a57181c6954edf84e2601276cc69d23c63d7276ac70b215d0796302860300f2219428181e49d8f1ce439b820f0a0a0192752c6d117b5)) (q (ReplayFast.packedGroup 6 0x183c27683a91b4a18dc60f4da598521c0438e84ed11ca30ec609869d075258b45c38da51dce30f436882f306321d9498d886317ea17d497289b1129212242198a5713ce3bac6d684ad112d3696276809116d513b62768d19ac5a2e1a276c3ab09da18de6bc950a89db36946028345008e18dc5dc8c29183e1c0468c8e3516d64c6c5fa885f10c621b461e945f25ca1b7417d93fb09da3bac3cb8af707ca4ae43b782271ca538d668c8c29183e1c0431b8da5180a2ee45748aa107f60bcc1b78df31c6a2a245258a51017e07dc0fa8949121a500485c81ad1ceb25c49a84da59ebe18dc446802111dd34667af8637111a23bc0108c050d3a304a181c303252d18de5fa8c3b0c6e2dac7af8c130c7a2f8c2588863263518de916962d0c6e3d7a66fccdf082a329479588a099bf229435f8fae8c6f2ee45c3836f05e630a466f8c1f0e02235c61e945f2a8e4b9460290c523662d4c05f84ff07ca52941948ba112ea18dc7794cdf8aee380a318c631116131960b18e1a96a701f435a90c501ba590a544cda5064d27064d989bb12c2248447b805719da1b4c2fe9158909319145f947fd8c0251ec311862529da13fc40a47fb81be48da1f6c07d00420b74511853f1382198c1f6836d07560e841ca975327d6212463e8c3715ea2a2466f8b53171a2efc3fe87fb14a206d417983fb121a3194690849703ee10fc79d82d890931fe473a43ed8042028c16e8761110e1a441f68acb10921fe4130484981462b2c010834b0d210fb6010869101460b74511886f07da347c68c43ed80421a44130886f05ba288c721802127d614fc03e88491382198c34187fd0ff61e7c63e8af507da337c5a98b8d177e10fc52881b505e60fec039890d18ca25cc24b81f705b13a566078e65a1fe3062341c7f9181e1fe416e8a23176a2fc401087f905ba028c34184850ec258b40ef8d478c922d2268cc0210d0719143414acb8742180475f80df25be218cacc8acb067d30d65498b1d15b22fb47a98b630b06280a16ec2dd0eca008403e8619adae1de4ad3908106620e044598c5d1d2a30a216ec07d004218641ca8e65074237bc1d58f77074e028cad3860d2dae23bcba9877901e20b747c290728c33028c03e8d19186a00843bc96d72b4e420430686631a8e14a444588ef1df61a5c4478a4b149a29147748e5d1d82284c68e8619187a30bc6128e991fd130d6010807d2dae569c8408c349df71804311862509fe53b427a8815015a453c03c82e7008e3b760fe824c9a8f008403e87792dae569c300954506621b5430c8db314b21a5c31184e32b5134963248f76866330dc1988c3c85bb0fec76e82dc9a33222c68c802100fa028c4778d250ede180443197c3120a03643598d4700f13bde77b8efb1f7d3b4e8dd8f050b6e011c85d4d1987ca008403e95a70146183433196d71a3222445228d1d1da50b764488a4d14263b045258ee9210200843318c37187a30bc7f48c250fd23c949e182dd1e853b4ead390810ef23b4c30c8c249da722445258a4d148a3ba472e8ec11426347430c8c37187a30bc7f48f651d334f0c33082c09a3301f401096d72b4e42040518c35984601f40108c430c1a198caa68c3b185a434c61a91dd23b6296452b8a5b1cba283c76086611a3220842ea82c09c87390c59b8b5506f62dd21f6cbbf16e2310c60c83fb07d931e65bf8c7916f5337e5df8b71151231fa304c6010c121a54af394be8c13182400d80811da5319663f83fb21923a6203ec07d014530c61d08c6486632f549be8c2e822705e414e8339084d01f603e8cdf236501f603e86b50c023c8431190c501ba3ecc60e84e31822008461b801118622fcc36a90812a1a309c52c8d5f1dd21c845e6879725a101f603e8331022600447e38c1f0e06008461e86b50c022fd4aa3950d18520e0452c8a571cba283c75b8bcf2612529445387970eea153483a868c9f8f1ad43008f210c46431406e8fb29e4301f4198c6b52ed1044e7e386b522ba01f430080110c46431427194ed028a052c8a781c31f66044c79091bb0d1a1b2ca868a591cba476caa94113a18a01f435a86010c4653b48a78113022a052c8ae814503864b844378ed1110e1d941984fc780423d227d9c5051a8a529a006c00d014520661f08cd304e91f66a498f2b0fb24aaa059c30d08de14dc46785c929c22064a3482c724120f8c20b80b302a13e1e225913285d70bac14990d89f0b24245de4f77a0fe2d4a75ec76111013a963cd8c9e9027204440980129d4304f41f14e43a1ca2aec5ac4e3f97be41845f04e2d8aa6505a6f0c2f51299238e21a8aa2918b18347a748b99d4a2f62252cc51178500463b0801088432dec2fa8b7c87672fec2fa8c0a846b22e45f4411f979219145f7410f86b62e545f68b4116be2eb45bd88c51ba5008e040807f1039004647192cf00461ef447184a5254e08d443683b3002233c408788a51e06377484080a3148e21744c5894914b23674210835b023e46d26eec8610c4902f605e807895bf26045c649c9919e06a446646c38026024c4078cda8a7730445fe8bc71c5a2f6a07fc1a9119d00fe07f803e894b008c3ea8f2b2bae008c3ea8f2b11c6377215ecb6705e6461208fc86d204e21bc45b811f0ff22ed48c28c0f266a300208fcb85176e304499a8c028047238c45088a302fa047c11a886d10de) (ReplayFast.packedGroup 6 0xeac53d892b10da489a53dca7b174e21b45cc931b2ca129ee1d58b9d11563a62495cb99075624ac5ca8645172235e4826492b973a2e9c4fa8b97173200446fc8a591cba2e843f78b9b1256364c288821307562e7493a80470eca151c295808325d127d61d58b9d0042028c70686011cda044c5ab8ba5174e2e3c53d8b0515822e646a0886f16e62e5400a86d513e9044eaa183ab00fa2d4c35a91b3218a5a5c6448113084e003c14c90fb049a011c8dd4e99974a23bc4fd8eea9cdb00841d5831114462e947758d792ca5383656580a29bf31b4474c4db1973a2e8438e8ba5279e3bac1fd8c8110da55ec5258a4d14a23ba44bc8e5d1d822434b298b9926365dc41fd831914f62c145608b3906f63484900962d16e633c421f8f9f0cc2106c63a4daf8d6a5c4a6bbc465071a12d2697c0bf0179106e88187230e4207d420d4193831e064cafb4c958fd2418209dc03f027602f2491c8d71245232e0a8886a8f5b22ac465405580aa1eb2181c36f0605043e455810e83bf4c5c0ef4b038ed22c0a059c0210165119e2338b9c98f722acb5846618e021982634c0111a5d30c601096e88907180424143d183460f42585c2dd00b52bbe3848c949463051c91c4a059cd65822184c3091861269e3008df88c0f181c63d499d96160c52417c30d1edd1816301910a862350bc03e41518c060c4206cc30f02a101e606c80788283050403c413b827601e20a3c14700f1033e067807881a7034c03c40d181a201e20a6c14d00f102be0578078817702ec03c40b1816201e2188c60500f102b6056807882a30c4403c4097812e01e200dc01b02a1040e00d8102803300640a8410180320402083c019020d1f1e8838fc28e770794886461f8c9e2d422b3c08300fe024c2b34611808e31a211ac7970f761f0c00f85d1012a08d44d386108c3706ec79c46118dda409c477899d20aa28144478a451a3a3d3c3b396b10ca2429a11ac6ed0eb60e9c6bb9027110e21bc82a888f148a34749b38611011e08d2308d027148a347431e87668933313c5184357862a370a04ac09501c618343ad801f220e1f0c3dd83571c0603741d5886310da21bc312888b204e23bc8b786970f2e3d5c4478a451a3a5bd4ace843302e10d5e071974b01c60bbe0a18155ae822f0a0a1c649227d0256071875b0ba2007c3e391070f861eec3cb871110c218143018e0300f2080439d861f0c3633a47e0836d074e050ca9f973f006a21a42f5849908525c740aa889100fe292c52882ef1cc224341238213012a2bbc9a2956b06ae5db49e49190893336c413888111b5e07c467284330426153424c8c7f1496398494b8e6d233512665d78bb10d3a38320a1c75b10c23f041d38ce91c06038c2e8801f0f861eec3cb871d2a7e050c5b8882f0c21050e24c8b5f16f62fd45d684410285126677986dd09322d82779d6b114ae34f4779864d16b631fc5d44ef3966a31fc59d40e38eb607940714e99915a5c44afd416b82ea05ac76f4e3583762d320a1cc7f07f629147df8d1d028622ba706cbbd175a1b343be4db180320074b4e80132b5a35aa6d2c8df10da4ea446688d1102238326b5c13d108d02de05b81029a7733f45e34d03a2862cd265bc4351a7530ee70492a094c329847e5807897271b745bd87c588822eb237ac8ef1ad517462e890de8ab753d45ef41438fde1f32063c1bb29f1007e883801f018e028c78597ba818f031c00f40d79a063062063cc492b16140cbbf401f80421f0c3dd8aa10f8e441c3e2801f018e479c43a8cb72e0e5444aca887511d61e5c0a1855b08660e9406b455b8fde22bc6e78a572df634f49b691bd1b79050e3f7971d11223d0c5228d1d115a1bd46d840d78f2e06fc08d84b705a20f9491d40c7a8f61804aa18fb6803f00843e187bb15421f1c3cb8711018e30ec61e8c3917422dac051936d0c022e4c5228d1d2a8e5bd44378da522d6007a063caa1220e035caa180c681af00843e187bb15421f1c88387971c6a1804a3d8b930c4a188c2ad910d01ae1cc43658f9100f218446d296f514b2295c7308d3d2ae2050c729d68115b5050e0a197049c6b2a840634e15889658020a1c7ef0c0244340a18a5714b634f4760936d1b7a388c5ad41438c0222b464186cb1bd2050c63c8da500f136b60a18078972718042b684fd090508d65c98b5d17d208d41f88fbe9b4b21bc66846118c222dc2550cda51542028a6d2caa1189134663cb856d0f060c541f183e108663f12550d107028a1f1c300947b0d2615b43c1831507c2541c6a846378c423854a3d431586260c52307c59b096e12d40bb829b00c9106636684192a8d13b60dd8647187110660108c04869f463452c4211a3760842114c69d1e35084655f88890f1906ee6098f8f1a3213b431b8c050146550c1d48d79183e10645b58c290e0218342948109164e2ba4550834505e6369469e8d7f1362183c3b2931b11ca304c4318bf518763ea42fb85f90c5e38d40dd9305123106ee0238b6b02122ba4550893311fa03340e4832d042206ec164834f045236b271ac1f303ea4e6447e82e72e7a24626d2c4ed0c6e301405184191b4a2daa20cc601075237e475f80df08325f0a6d2ca57068a13b41d48637180a028c6bc8021187a0c64023876526360b7460995472b3a2fd471596f508661f9c8cc8fb9044e084231bc5290212)))) (q (q (q (ReplayFast.packedGroup 6 0x230630186250c46037464493ba9177037c68a472b9d562dc2371c0d30c49156e14987908aaf068400c4517860e29841388ca11dbd12f63c787930b8615ba1cbc397105111ae1ed846d08d6004a198cf49186e30f46218331149a3b0460c84bd0a2e2f5225ec4bd16e20cc45228c370aae58b44f48b8d184a0b7417987030766289a2abcc1917d2155c32a88ba8aaf2fa460c8c37187a310c3cd84bd16e221bc2ad8b8d17f61c2437144bd986e0cc461e84bd149639745fd8c2f1eca35945ea44bd866229345098a4b1cba3ba45568af5186e30f40c3885f10de30bc5c68bfb0e123d945ea8dc90aae310cad38c2505ba33848308d5d181623042aa827d039a0bfc3954331a1ea2fa47a48331097a3f5c4f4c9e91af20e9c47744bd987a3d2462184bd18310cc687a8f49188630645f48c3d07560cc46bc84bd984a0b743d28c0a866330dc61e879b06622fea25ac8e5073a107425a84bd03364a240e049d58a2218ea4e6cbed16fe2ff45b18efb168921261d48886830f273430d88490702061c4ea861b0fd22d2c30d8b2f1931273630d8c99184e27345a44c278c360e040c3886d184e4c6c7794c278c36309c64c864529393cee6f98a951fe53ce62f78a289e430e749314efb8bea0dc417992e69de32ebc34e8bbc8abb0e8c2ae48498eca3bc47798efb0fd2212464c4efb9de65d1464c4ef397961fa45e64ef18eca2f3e71a8bcf0cba304a76bc86f061a44c4300886f1da2457c65d814d105e1a4c91580132bba3b5a675cceb0ab137064c98d3d07d6353433583c2997b32f4669868f0d2617040094cbd829632f26a8c02128c51fae3f592ca945f21a431145258a4a3ab240ccb7516b20bcc6a88bbb0e2a1c4c43286230c4e2b4c05f80d3015a390c40c8a2f0eb61cfa517c8670f2e4abc2cd8d4500ca2ef414a83e1145d20666a88bbb0e261c54432862701a6390c05686230d2e2b4c5ac871110ce07cc1058f2b177a10c40188819119135465d68d510a06192c5d44d518e2a1c4c432862701a6193c59d4d1598ba083c6a88627067a13f41854c5d867e31741a142ad904220ac14182ad11f5344e36686d51b81321e06680072119318e78f8e5f1b252e3e5c7962d16e92e3e1a28c6314b22e3c5d64c6380422efc0518ef11a292e3e0518b8f1762318c0f14b8f9dd20d145da8021177e028c2718b8f0d2e188435a8bb1177a1b54643850309ea2ecc7c2830b1de2295c69e889307ca0d040f98d12990f2ea43268e0d16752e3e5da80a30c024b7cb398e5d1cc218040108bbf167603c43268ba909fe13d40328625061601e47798203171e321c9fe833b257e084c14c800f04893bce0108bbf1df616642c58ef325925e5a77dd2c50edd3bce27f850517523adc5d94ef18c02142c7ef88b1233210ccbd685650f7e1acc349826d0299345663d8bbe990f0db41d1970f16750e2e182838a98bb219c643830a974b3cac2118ba492571c544954ba58d7e3cac6a2820f174a0d04433830b09fa1cf25d2cf2b041e1afc6a286210e7a58d44954b8382da1f3257bc6a512312a363f995849353006c18a40bb817626a2529c5f525cd16ce3d485b2922f30747b28c1e872f294c83242ab949629647d18916843b288c546836d16ea0e5c59b8abd14ee2c045c28b81103e118c1d08b5516fe0fec38181b518e231fc5258a4d14a23ba44bc920d14262434390946f03ea34849a8849712da25bc155896111ee106c2618dfd04392a365ba8b81170a118c3b08b8316fe221c7788863171a2dec9d98a571a7a4cf463f8b54872f0e5c57b8a8c962f26cc9024af7a62e347a546c39716ee2e045c2870317064b3c46e8b8d16fe2dec3fc8c5c872f21bc1cb8b1688c7223457b8efb08c639b45318f21174a2a34779888d068a39b45318d151e422e9477d84631a3e2bda546c75f1fc62a32790cd310c92367a78dc49705a221423fdc39f0ff50ade3a682b70e8d0e261c491d69df73bec6984f19a5f2224a77dc6451b3d3bce4468e6d14c6288c57b4eeb8ec2423a68acd151b3d3a6606981249cdb34c43238d9e9a970bcc6a58f189bf3053405e4c85829632126d8c0a30c02246a40ec84d1db6207268acd150c7a34c26cfcc0d0f3e3042698cbf30f3e2fba68acbe10f3e2f72231cbcd0f3e2f22230c46108c6004a2aec0df0aba48da5d2cb4b0f3e2d1a3e6c7cd033e00623e6d6ff033e006a2adc0a310da30bc616855b07021f347454ba190c2188a394c915117e07dc3944b9f813e46c2401cdab100649825cec1cf03f12e6e0fa8724972f200c68a4b918e0235f469e89b11aba0c7c4484b7387f63c425abc1a502012ce637780788fef1754488909b10561fdc49088be919323248274b058eb2367a4f4c57721d123265ca88c907562ce43248b9891932e545cc88c91af227a253dd78b220a4b0c495c71300f12326495886d1192237475e48c9960a2e3c495886d173629ec59c8b7311ae2e646d88b571aca23225b9c92b10da0ccc5c88b0514f655ba582d29312572e64582892b209e593c5c8875f172a077c7c44b05925621bc58288e920b6214cab84b0590de24ac00889f5872a3502495c92b172e2e644fa8fe492572e747758ba5174e2e843f78b9b209e2e64368892b115a23948348a5b173e3b043cc8e232ace2e42495cb9d1dd62e944958fe517312b061ce8d3094f7) (ReplayFast.packedGroup 6 0x112c52c912d2eae39849fe82170432096a1bbc0a31a7a4ef4755425f932634f417a843b1be636fc5388a7b04be2f7c051870111062f6212fc43b132634f463f8a710e3a118c4fa82f50c02097c6df812b1be61a5c34983771afe0fc43b08ab1164b221c312836d1ee12ac63b086010e3a0fc417a886f0c4a295405f81df156127d669e8df318fe1e5c4c9843b2eae093c1bb8a710e3a118c34b89f510be21843c7879310122c8e84f86229563467419449f586ee1d8469e8df3090a22ac4469027158e27d48b98a591cc229c469e8df3132610ec6df815d18fe161cbab82f5228a0d2c6bf83f1110e0db46868cff2416361c48a81cd23bd29ee69e83f10c1a49a478880a317f929c669e8c7f05ea264c21d91451be6161c1a58dbf02ba35fc5388d0d123a33fcbab895514f529c669e8df318fe1e5c1bb8a7106de0db434b82f51afe0fc41d787612dca2de45c08b7f110e461c430883116f929c6446860d14cf028c37643779a7a37cc4c9843b1b7e057463f85872eae0bd48a2834b1afe0fc41bb80250136247448c891512aa25a4499893f14ce29c46408a7b1df20dec06694190c2604e403781db136129ee0e681fa94e32f8c6f88e3494cf34f463f8df30b0e264c21d8dbf02ba0bd48a2834b07e235fcbab8377004a2464499891d12aa245404d860d019a0dec67f81cd14c307ec0e887a915d2477c5fa437786520cb41bd8027039a38d448e8c811f210d2e69e83f10112022c1a58b0906ee31f48c38b1c86ef10ec24989a11a3a0dda4f5cb010c6f21bc4fa4377962a363c58e434b86ee2ca451189eb017e0ddc594834b162234f4593863716022c9c1a58b1106ee2ca46bf8d3d07e24db44498f990f2e1ea434b8b2516421c445308cff03e610ac58c8d17163929861b88af91bba380a4f5c34b16220ddc594806b00d2019c027804b009a35fc69e83f105ea0ca4196836d03e6288c593863716020dc457c936515362cc42978b2126da1d6c7e0879710be1ce231bc3f1163a345c9b688931f322c643cb87a90d2e2c943008b210e2209b47ab43779afe0fc417a8637017e0ca41bf8af906fa2c241b98b01009e012c034806b009a019c1bb8c9d065a07d40f9836d10ea0d2c5888ab114ce264c69e936d112638443cb8e6d0f521c7c34b8b2713620bb44f58b190cd642e44b296dc93d709b402d80d304420912441c66b136118de4418b19009e012c034806b009a019c1bb8c9d05ea27ac31b89b093d71c04591488386962c4469e83f10c0244a4449437790ea0d2c5888d7f1a7a0fc417a83af06ee2c64300936d11261e5c34b805b1063189440ec0bf065a07cc215873f0e225c5a1bbc3770c6f17d458a43779a7a4db417a89b10dfe0d2c588879719462c343258b14869734f4755860d0d422c64bd580a31651074638f81d0841f00841078c250d2e0ddc5c6834b187a028c30086b528f6310c60c87a90c6e2b2c5b88c2f10623ba49e184e30c4e02fc0ec8bbf05ce20745fd48318042083c612834b187a028c31b8acb16e21ad462187a928f60ddc34b8a4b14e22efc1738bfb177e306440ed1af0e571d9402380fb01063cfa31bc0211e8d0d2e051863706ee0d2a364c4f51656189a1a5c02118321d845fd81df069518de01089ea8a731d84565803522a10dde4188021041e309461e82dd06ee1d940518bd50d6a310c60c87a90baa14e443380d90ada298229cc20f06ee028c3b286b305ba21bc3008fcb0a12189c010886f041e0b741bb80a30c02457c3b28bd51832034c85a43778146083c0108c3d10de0e5461286970d6a51ec991962d1886220c01a88ef05ce30bc126870103e6372a107c20f19d20dda251c39514f6028a24fc14d07c1083e0108fc7041e3ee4621420f804214e442f87150e22083c78580a306621f74a3d86b31c06082c1748f0f0a0600d4123822701060b2c2f184a2841f00847e28c4110ee28dc0108fb71a7a1a5c44680210a721c4444983e51dde3f1461b8d510e2a1c4c433806300be1b241078b710e5637cc0a6921b07c2334c5df82c9051e207424f8c46841f083c31b873e9aa3310461e8e851d5914e629c802106ee028c198947b003e2fa6105842a8a73008429c8be9188114e629c80a297d300846a88be90a7351ec35b85389f8f1d6c02d4fc580423f1c00f8fc518820cc478587dc9f8f00847e3842b04163edea3d8fb69f8f00841b6885f1f8a3f046204fc590ea0dda7dcc0210d6a3ede60c8be9014642f2502ce6b140a432c3494cb9829632e27d9c7111e8610aa7d7d15501261a322d7c51f0b5216bc3394f9192aa07ea265c4cb11413e3e5f3889318853e262b287c90d7246e209fce6b02fa05e409f856d01792e9e06986268e571cac5d34f6f803a1c6425e4ef38d6a229a40ac711085654ec3008565041651ec3128ef3102a58da7abc0d92cd13d0e100820b00ca36b4b1b4ef38e2210aca9d856b004256fc94593129d4739ac0a68693305e32f25c9c8ad172622ba627d6d71d463bcc3688c4f0a5e3002779cc050da2304a70ccb4d17722e1c70c8bf49d9b3ab45f94b9397262a026e4c5c70b7a152268acd15177d34d635f8f2b082a0c341348fcb08d639341f08fc30e3202b43134d158ebe23a48394b2f965e1e92613c31510d5269e1d180a3134e037c69a91d6965f3b345254a618d2e1acc97a87e714c9)) (q (ReplayFast.packedGroup 6 0x7461a589931afe34f41f882f526da224c7cc8a990b0e0fd430682df0d4a074477c832d004a240c48e893512d2043464341d185be264c69e83f11f322a64449936d0b0e0d2c3528027123a25a461b866b12aa0bd40e889b085bf0b7c40e4acd8e2210aa40ec3af1a7a003c9b687970f520fc4449869707ea18346bf82f5180e308402d881d22210fd669e834b001e3164552804317ca0fd44b0893f264a310456683f111264db44c98d7f05ea2dc41968613018620c44d881db077d316656682df9a7a4db43d48a9907e23e64449899305be2dc40ae965f186e0734932896496e3009c69e936d0f520fc4449858715323e641a5899305ea240c48e8a71128a25544b489b103f630dc05381cd2dc120c669e932507e2224c9b6899305ea184c06189b10272063441842df9a7a0fc4021889326da161c54c8f990696264c6bf82f51df20cb41bf802502ca240c48e8919128a24d44b48c870c26030c4d8883103b62bd49378c2e83b7113422781db05bd20c6bab8dbf1062076a566cd3d07e2003c449936d0b0e2a647cc834b132635fc17a86631e221a9471e8a87159a240c48e8919126a25a44ff8ef9065a0dfc64349ff9a7a0fc444986a526da161c1a5899305ea27fc5b84c47a3de5d5a61bc3f105ea0efcb2f82b123dd2dc653889b0964b05443114b23a2ce301a58dc70117dd2b8e5768aa518ed299e3ab82ed0e7e3b6c42a85050a06178a325ca291855060e3ab82ed071a0932021c0430042003c6bf8d3d07e2223417a936d11261e5c34b86ed15ce40840c18a6717fa192c3cd8c0515c60ca46008a2906ef02fc1bb4ae380420dcc1be837f16fa3bc45a1875705da11949698edb05ca203c58d464b8086008469e83f111262b9c533800f20424db43cb802118061c4444686ed19462f143258ac694cf00840078d3d07e2224c810804315ce2234376936d0f2e0bd468b8ac70bea26c437f8ca318b127fe33590b9039a597a0c1cd3d07e2224c021936d0b0e0d2c6bf82f513fe345c3528ad91526060c67f828b1232299c6098a1911c2303c5d88a291b82095c85c4a6787e234f44ff8d171526224c9b685870d4a0d2c6bf818319fe0a2c48c8933123a25a417a8329111a0084376804315ce183400789931f323fcc643871102125d84997418387e234f44ff8d1715262b6444986a50042003c810888d26da161c1a5899305ea0df45d888e1181e304c5638ed51f321ec42fa891d136225a4386818293ff22340108d3d07e2224c007902117fa191c56343778bd61892021c021001e0d2c4c98d7f1a7a0fc444682f506ee010c6038a8f17fa3ea49b688930c5e38442c386a71936247448c896f12d224cc4ff88e11de20df41948c8710ee35a4a6249ff80420ddc38e8d3d00862ff49b68463100e0fc44498f950d2e1e5c4c982f514ce2b8c2199757049e1e3c42f89fe95c7008446788d310c217045914a678f221e34127885f1cf20ef2021c02106ee1c74007834b1a7a0fc417a936d112618bc68b84630b0e40843528ad91526201c48c804314ce2ec2021cd7f07e20bd41be80431bed299e5498ad91afe2abc5bf83731b36010e905804286ef34f41f8936d0f520dda12fd23f1361003e00780d71a7a4db4231850d13261e5c533825f0f5230348c38bfe952f18bc3d88c1e94e30a2ca4a81d093ff27fc4664a6790da23746eb8807119e10cc0d49757049e1e442e086c2801f14340078d3d07e222347c749ff919e10cc0d497570126093c2e087908a1b035c0078021184a083c6bf8d3d1afa0fc417a83af185e028c38086010c4a188c05f8e6906522c94437936d2d2e2e343d491bb06de345461e43779826345c602425f9826461c602425b849e079c76183bc81af35fc69e83f1111a0bd406b875b110e0db49b6889319fe0ca43cb869703e602fc39c88650c4a299a06bc00f1afe34f41f8888d05ea217c430886d0eb64db444987970d2e1ce40f9832d017e189406b400f84be14340078a231761003e286837704be0d2c4c98d3d07e2223417a8fa926da224c3cb85870d2e003c38e825b03e6009c1458f0f13fe24744aa8a2303f63bc40e691ab29d9096e286800f0ea634f41f888930d2e345c1bb825f115635fc17a832d017e443c5d78beb204e096c88e908f15c629ec5a1425b975e44745be400f9a7a0fc4449869726da161c3cb8fa91a2e143440f837704be0d2c4c98d7f05ea118c3b4825b17662ffc54b88e914320a2c8a2832d089602fc5c08a6b001e344212dcd3d07e2345c286825f04b6288c5d7425b9a7a4db423183f111261a5c28683771afe0bd430091191a7a4db43cb83f111261a5c13683770c0218bc3b485871f52345c12f834b13260bd401381f50e3e24744818969128a5b74095868f0d9629c4558886f22be025c09c806f089e096cbab4a7188961224bab80a714e12ac65118b7494f70dc4759450d9a7a1434b54861a94e347bc418c06f0271143669e83f111261a5c9b6879706ee35fc17a850d181a304c7cc8c110eb61c4439c81f304020cb40a890cc8a1b14341bb8d3d07e2223445588930d2e0ebc68b89e90eb6462c30082f51afe4db43cb8830945745fc71a49f58e223d5a286cd3d07e2223445588930d56345c1a5899318362a5c60f8a2b1f322a648e4893f12c21434b1688b3110719143bc450d87e20ebc5c0850d1e6a) (ReplayFast.packedGroup 6 0x409c597877d27ae37b45ea84c3240a073cb1689b30d0e2e320b2c0a717f6428c60c820f0c02188c312864517aa13d427f8f472a863d7c0b2806505ce23ba0b2c7650756550c02380d31dba01920aec283055a0b5c4b689c51242156409786d30ced029e05390a2821b0eac06f91d725be2b2c3138f5918ad029e7a3801114461d8460c83ab17f6350443781df235d027e51180111596550c06984291e46019417497da80db337c23e40438ada0c5201fc5b7213d00160368043000600fc013834b132634f41f882f51832345c9b688930516161c4818a71128a26c40538005000e07348ca406d8086000c69e91c71831000e04f8d3d07e201b44498d7f00061aac7ce837d1761029e69e83f1112600fc4c997571b7e0734053409f9a7a003c036936d07e2224c2c3803f0516009c0e8834b13260bd45dd843b2eae36fc0e6815d123a285c04f89b1014f19ac002409f85161c7c3b887b680db01b401f89931a7a0fc4449809f014e5d5c0e68d3d26da0fc44498587007e0a2c013834b1232003c57682f514e227fc00289b0814f00fc0138d3d26da0fc4449858705160d2c086806d013e240c4c78935021212146bf82f5089629c41c183291362184cc07409f801e1aac60a406d821a00fc0f9800f1a7a0fc4449816500061aac35282ed17fa016c9cc8c5a800734f49b683f11126161c01f828b004e0d2c4c982f51206246448e894512a625a453889b10006027c0028007039a0ef41e1844f0271001601f8d3d26da0a2c1f888930b0e0d2c013891d12d224644a98903128a264c17a81fb1c225b74053813900de06346234003800601b40028ad903f6345c708867e82cb05940e88c1282cb0744574809f1a7a4db41f888930b0e00fc145810d004e0d2c17a92691f52246448a8a7112a626c40b281f514c105964a9828b03f6001c00484ed125904360e8800f021a30e45748b4d013e19640c9410d9a7a0fc40b2810d0306345c56c809e83072d0c32f8bfc821b003c0b282ed1a7a0fc4449869726da1e5c01f81f30cc6016c0ed873f04be096c0868a67222613f42828739006a1c54123824d030653b425482271b5a0b0cafa41db8cc6059469e83f11126076c12d825f8d4e19645a2425b83262cfa0edcd3d26da118c3b4866302ca0fc44498587007e0a2c013834b132635fc17a860d03b63a9c1948f9d1206247449a89690326321a0edc60d1a7a003c9b6879707e2224c34b846304da059402d866305da161c01f828b004e07cc1a582f5071a0914110809703262adc5a28b471f5207d438f891911fa26c42fb8b40832734f49b683f11126161c01f828b004e0d2c6bf82f506fe3e7c32f86b082cb34f4007888d26da0fc444985870d2e00fc1458797004e07cc1a5899305ea2d3c8108c150cc6016c9348fa917ca24744b48a7105da26c40b28b89071a093412280350442444c6108a6303ea384413696dd012e16020b2c03f004e34f49b683f11126161c145834b12062514007899306320ebc79a80a7027244b40c98a7a821b1eec566409f807e34f49b6828b07e2224c2c38027069627fc57b403f9afe0bd41f8832d004a3be40e8834b132634f49b688930b0e0594086871d013e00fc4818a19128a24d40ed837f13621dc41de83c3031a026c1fa813883b70bd4007809f0696074469e83f111264db42c38d7f065a0094086871d02ca00fc3258a18807f35fc17a83f1065a34f444986171afe0bd41f8832d132634f49b682810786026c0959145031a027c086889302ca1e5c12f80bf1df20db4446803f06e60dfc4d880cd0dfe24bc49f81390cc6345c5bf86ed0eae096c39c8737040213f406c80bd2f022d1201fcd7f05ea0fc419689931a7a4db414083c30136451444981651df2010c0078c4117ca112c21d803f019a24c44c68382807f097c69e936d0f2e043400787a718661c4475d82f5132645140218c4108762eec2258b89089a35fc1f8832d05020f0c04d812b031a027c05f8ef906da0d2c084803503061d5c12d82010e6e358c61584fd13621c3438580d915c602f42cf803f0025027e6bf82f507e20cb469e889302ca1a5c9b680bf1df2003c1a589930c26027c0ed8281228a0f0c0c6866b0272250c49980cd06fe444460341db813e184c2f581650d2e161c05f8025120624d4066837f0c4a2f92086cd7f05ea0fc41968d3d112605940128ef903b6184c04f82df021a03322c0c903128a2f942f58697025619ac09c8c0703021a3c915809285bf34f41f8889326da161c021834b13260bd44978935127e240c3178281228a30941e1844f0cd604e20edcd7f05ea0fc41968d3d112605949b68587004a3be4007834b1362076c1bf80c115da308491f97e083b70bd44d88d3d26da118c3b48d7f07e20cb444981650b0e00940e880430696264c16f8add184a286414091450786306c04d870d0e1623fc4808945126a25a40ed83f59e22033216fcd3d07e2224c0b2936d0b0e00941a5899305ea18bc2c08903123a251449a8969190e5b74350883084bf35fc17a83f1065a009477c81d1001e0d2c4c98d3d18722ba49b6889306fe161c0b282df08c6307c54b87691206247448a893512d2321c30980c304bd0b7e0e883f11afe3be40078c3906e62e1c17a832d1a7a22344498697017e0db44c995350c4a096e432886110d20544100825b2a61))) (q (q (ReplayFast.packedGroup 6 0x12c4378b7f04e62df434e8421007646143588b810e02196432f8b87043a21b40538c7916f629dc42f828111920edc134826f0026060409e8fb100ca1f9c2ba8e2b1d1a296452b89491a7a26bc7ae86750f6a02940ad94ce827b00ec43786590cbe2e1c358821d050223241db826f002609c41348b7f04e62df434e8863027a0fa444983e507ba3a045ba83fb09922d521f4c86f16fe09cc5be869d084221b4053865910c621845228d1d1356225c0be8efe876f218c42f87930f2a3c8c08e8ea10fc90a064378b7f04e62df434e865f170e21b40538c7927ca2ac2139c03b10de1ac45c086590cbe2e1c10e886d014e2dfc4468b7b230a218442f83f304e61f9c7158a5914ae397469e8eb716ee0a047d787930d2e51ec4498269152223a4ab342818cb221bc35882730cbe2e1c10e87e510c61e2414095bb076e5dbc46443b790de09cc5bd87e716fe21b40538e2b14ae218c0028b55134e192459b428190de196432f8b870d620874139878916f62e043f3918516fe21b40538e2b14b2397475b8b7714ae34f444688630d2e1a1444983e507c223245488005010a0e745aa427387e621bc35886590cbe2e1c10e886d014e31e4431885f0f1e1e342b2856d04e601948718291052609a41408ddd06821a5c51183e885032324053807901a62d540078a2313462602139c04b006e21bc32c865f170e1ac410e885f07e61e342b6878f007646145c0870110da029c5bd8a7702ae1adc14088c9076e1ecc3da891504e6072470d8ddd01c22d5467889490b462ac2139c6b700be09cc6d695bf1bd10a06431885f252209c41ae8efd05010fce01d886f0d62196432f8b87043a21b40538c7910c21e5c79186b71f5e0edc46481451a310ede437886d014e31e432f8b8727ce2ac201dc86f0cb2197c5c386b1043a218442f8809007646fcc268acf0ad61adc0728692872f0074444403b809600dc43786590cbe2e1c358821d1012167c8c28b810e0221b40538b7f18f22dec42f8b7d08421a7401d8fb10f1a055c3cb888f27ae291468e89ab1b1e0ae433a83b7014a0634815403b806e012c4378b7f16fa1a7421086590cbe2e1c358821d1012167c5c0886d014e31e45bd8a7710c6217c2a685690abe19cc3be89af135a1ecc52b8a4f1b1e224c21983f307ca23248d6803b072d1ac64378b7f0d4f19645bd85772e691a2e43188611f66082c100835d0d16019477e80bc8d431d4c3ee8ec68d0f01e4b8b867f90da21bc431885f1e8a56c47b1465f8cb221bc43680a716f64614446881f137a15dc5bb864516fd19664378b7b1f9a2de2325d2c90b1a3dba1b3c36716ae0d8a30bd48b1745184e6208ba3185630845c48701091116063ca85c11f2512a67368e86869f2f643668bda806f2b8401b8ad0807720248024039a226082c79540378c262b542fa8039006e00ec2548aed069e2bc42c0863b13b6277c4d78cc31b2a1d343a78add0dfe1c243f38ae5046a2b643c6869d296116063668ad8869f12a4576861315aa17d42c0803700760044574834f0c962b9430b8e7e869f0044574861315aa17d401b803b11ae2bd4813834f1e3d192e2548aed0c262b542fa8581007200dc01d8afb15ba365430bca09129e220431d886d0dba2bd2309c61309522bb2309c02115ea160456c86d50c26277452c8e6f15d2185c3248ab68c2f3f8c55e908f1baa2b12309c02115ea2b6436a80a30b0200dc01d863b10b619143248ac9156e3f8c55e8613262e0ea41888ae91af22bc42978adc8c272bd401c8037158a374c2208e628b0312a4576876515b2191456444a98c8e2b6223ec865089b1c543898ba687eb0bf463042819cd636b405e408b9c0a2d8a044c47307ba0f6c09e8c891146235c13488a71e563122035c27104d2051c09e856300c901a603f808108d63d12033c76325a5013e464804d14b2295c730800f1ca501366418c791159012e2268af907ea2c541408b2900962cc4436931b163a1914586404b80960a0459483ab08fa022c59387611446221c584886110c621bc0868b0101122bf2025cc7d05022ca41d5847d165a2c540338069009a01ac025804f153612a45118b27163a14bc3228b211af22c32254c28116522c647068afd0c02008463e847d161227ac044c47d165a0fec044836f088212a4276d1811e3112a623e8b2d07f60dbcac48d85265911f61408b2907ea11f458c831100fa1ad4036844d15f238345a98113294a227486288c12fa6034a226c44d162911f658a847d089a2be223ec28116520044593847d01162cc223ec2811652113e43688d72479022e58a806700d20134035804b009e022c54d444d8c922c721facb11162a18f458e42cb859603ea1e1c50303ca2b4a1d9c2ed074a507a0b8c40d10c64e1c0b888a2872f0f741c2c14100c90e0e3cd8d0083ff4dbc0ff815086ff0b9ca4f434b85ce0884a4f433181b213d451742df861a525a156c305083a0e12046c871060a4e12045c7ef011602341cb428b873a0212140cb1d0c8e2c5212fcfa70f99096e03c862483b7029c84341d183a21a94351891c83a3224c44783ff0f6624720c9c1451979060e4fb8a450e4622440f983e52aa105964348626814f428c053833118322fec0b28c2501c646ba0b2cf49014e30f4617870117f6428c3068c19155a2bd462187a902ca302c5f383b32a9e) (ReplayFast.packedGroup 6 0x2a2c5a08015036a13b210ec04b006e0fec22082f31baa1b543248a5914ae3efc5378b47169225e47308d3d0f661ed45368fa918ca24520c9c76516be2d8c6f781df2fb904f605181930439035e06b8311014601b404f80750aee00ec43680a710de218c42f8a2328361de4b6b86d5027a51ec173872b1eee03c453d88c9295632e4bd2843308b6393c0098e61159e296492e413d90da029c18880a300da15dc03a8a230ef25b5c36a80d728361d9401d886f10c2188c312813d2d262324b7a856b0896296452b852b1cc2003c0238ada81af028c036809f10c6241204fc8610d6635ca03ac06d00ea035c145806d10c6035c0518577013e118c3fe886d014e21bc139869707422114b5b83e5112a291468e850b120e0b8caa4427381461ff403188610c461894a7684f52e2e02b49628265040619fa06bc0a300da01d43af886f03be01d451180a300da15dc04f846300ea1d7c840886d014e21bc43080d7149629147748d1d0a161b2ca978273251d0b8e1f68e6485032ec46898bac84e71ff402f88610d92453c6f4869512360b8c31085b70a81035e4318861111e224434b83e52e3a0a04312409f80da01d43af807d014621bc0ef975280eb028c036857705b901b6051886d10c6217c036807500fa027c13987970fa20a8414a829f2a8a035c19d834110fa0e7475a84fd0d0d035e0c3803b10da029c431958d07620f844648c8301ae295a1d8c86d2b1a00ec053812b0762385446443b190da061c053886310c20f6c2198dcf0d2e456c43680a71ab25a4452c8e5d030e373c34b8a1d10c2217c0dd86250c0a02b4bb282132152325c9104273813e01b442f8be8813f01d403680a310c251ec5d094ed0a0a5eda03ac0a300da218400f885f00ea51ec92c8faf0aca09b43458acc80eb01b400f820b159901b6437885f04e60ec403a880907d2018c3e085e300da2c1c3c9953b1eb60a3c3b0885510f60912036c273076201d43f287e700da21b4053886310c21e2404f814b07c60f8421981a907ca1a3c34b8b1f185a2fe4aa68c2317a622b41f9ce5f1d6d027e1d88075237615b413983e900c61f9c03680a3007621b4053886f10c223242258c8314ae34f431186270d2e0fcc511809f2e3e35c21f9c0a3074214e21f4c273076201d43f287e700da028c01d886d014e21bc431947b2dfa15948dd87891bba019477692b101ba541c36588c9009e3f645af8b5b16ce0e5e1db8a5880eb0ec413980a310c2217c03a83e928f60fcc7d7868d0f1a120c1cb900287e7217c1d8827307d25404051886123762b4a1f4c86310c2217c3e08a410f1e4504147885125f6213a03ac0a310c6218442f9291235a01d4a808145197a05e46ee43b180da028c306803b10da029c431908107d20ec460b8c0f178e303474a8c110a323adc3878c351406110499e839d17610fa6139806d007621b4053886117e22fcc5f78bf90d220fa436592bd14ae22bc51187c487d32fc45f7806d17f234c4436869117e6420413980a710de218c4308f6b14ae347469e8a0f257a288c0c18e1120c256fc1f2971d049e3d121d8c06d076228021dbce5d0c9a3adc5a343b188c621b405386d504e6028c43788611446142c52c8a572b5234f427194ba8503453c65e427380da21b4b6b8779014e08ae32288b2827b028c436886110be04f40318565288e402c6188faf1fa217142cc8ce514d6181c056413d90da218c430885f2fca116c22e801330e615acb73406d8146218442f801100fa1ad48d991bb18621a4c3e580e4807721b4053886f10c6218442f918500762e2c0088b870fde04f4464822b01460c4403e86b500da3ccc97d8a5f23665a5c48684d304e627f41408a552cf509ce188811315bd08ae4378b7f10de00ec5c5801116f621b40538b7d0dba04f446496f514ae26bc21091850c8a45645bb827304562d54749828190de00ec5c5807b90c6218403d842312163cac6b9427390de1a9a09ec86f16f62dfcb9a886d014e46144378b7b00762e2c008813d03262df40208b5502ae2dfc21083e904572e1c53b82731701064e20b886310c208ac0c94273809600dc38087ef1e3e296452d8ee91cba25246478ec12ee24f8c17c90d1192104f6437803b17162dec430885f027a1a5c139964316fe52947c48e5716f2188c27f973484e700dc437803b171604f434b915d00822d548c2886d014e00445c387ef16f629dc03e8b8516fa10845c9870914b2252472e82f905ee3d945bb8273076e4f8c703427390be22643ac806319b104f601b886f00762e2c0208b5500222e1c5bd8a77230a21b4053827305022df4210813d0dba3c7c52c8e5d07622e147b28d070aaa2ddc17c82f711f2256c5bf83b707d315dc74943b7970e3c7c52d8b810d12318ca9b821a876321bc01d8b8b04e60a042108b7b10da029c5be86dd230a00445c38f1f14ae26bc33a812b10be3224b6a8b7f0f1a5d6403286450b7a2ddc31e8b790d7a13fc2ce42818022218442f807d04563224618427390de00ec5c58011170e461443680a70a9a04f4051807d0aca08768db8064827b2dec5be84210dba1b9c78f403b90de2dec8c2886d014e218442f86590cbe2e1c5bf8c790d622e0410e8701007609cc5be84210d3a04f42a6909f0ce6279c4d789ad1292295c5278d8f1c56224c1d887e7119246b45698c5e827b)) (q (ReplayFast.packedGroup 6 0x15dc05c8b6500fe318c10992e880f70044436804d204e00ec053886f06be31ec52c807b148e252407b839b9e9e029c8138c7b14b239841db83e901d60e6caeb43e992d618f45d5844108f10ede0538bed17ae2eb45af865508821ab45a0909d01d60e6e1d58ac281ef004402080f707362fb45eb87a7084a42721cdd80d10c6217c38087d72b9103de464804d10de21b481380a718f62964730886310be0edca8187010fae469203dc86f00220d7c436804d204e029c63d8a591cc203dc020839b076e01ec6228bec876f382c5f8407b94b20fa40088e6100822324437839b1c32297c4868a5b1d8221b401d80a700f61fbc5168e23076e19143cb8b41114e0dd41f2913c876f29645d283b72e810e6e431886107464b7c901889f07350fa64318861175a19143248ba9167612c41d1839a81ef21bc008835f10da013481380a718f6297c4868a5b1d82295c4d78a5912f2223401d80f71292038c5458bed17d62fc45d68bf50f4e2d7c76a870d0e021fbc220836f0aee49b43208bc31c4611ec2be869b0ce5038e437886d009a409c0538c7b14b200ec07b894901c61104ab98bb10e0219145d985771751038e437886d009a409c0538c7b14b200ec07b89490c1a297c4868e6112f2295c0718a93181e2d8c5d8896b0c5a393c1b780f3125e49b409e8e7d06560fe406640e3929221b402690270076029c43a83e901c60d244fc8a7e81c72524730897910da0134813803b01c618b45da86ad01e6168c60d8577216d18b64ee8e610e1a1c2c17180f30af75c8c31d43e9a0be15dca0640e387d20dbc07143e99c9e18344d7835106a6075c07a80f307d2038e5da8a290c8a1c045db8ba901c62eca1f4c92f24da19040c980cd06520cac1f3813d18021a6c2bd8673026e13341f4894481ef31ec52f890d14ba27cc52c8e6112f2295c3e880f70bea2ebc540862d0d5903de5458bed17d62fc45d68bf51daa17f422093690d5a0dbc3f7821724da0b8c1f4893b0c82064c2e9869b1b123fdc0d780f68c830fe450a435f802221b402690270076029c43788e50fba19041af8a470c3a1f143d68187116e296452b8a5b1dd2398472e8a0f1d82186c3b78a8b17da2fac5f88bef17e63b542fe8f7323b61e6411982e31c462c5a3b7c61b030e0d7c42b876f0bea2ff46008c031abe1e647ed92cb2f8a0b023e8cb5f0bea2d823d6c8e50f8a18740088ac08edf306c8fc8917075232fc5e446418fba239400887d1030e1874821864110da0134813803b014e2324244804d11ca00443ee87d1030e18743fb886d014e1dbc3f787ad17bd1dbe008888d18521c043b747f78eb640723eec8e5007621b40538433089605c446447d190da013481380a727de1eb43e890810c3a3e2c5ef47d191ca01343e28f372aee1d6480e47c58f8a1ede35e8f2b1a5242aa3d6c7b70f591f16a6588a08f6f23941d389fa8f5b23943d3860d0f5a303c9e08f5f19591eb638090588f4f2c6c5f8416186de058473086588ee30b8c0c9476f983e0044611475f843a064a3a8c5c725b5042e008886d0076029c5fc8b5f16820dc45118bad08821d3c77283fb02163c623a7ca8b17f200545af43f5985a308c6048b6f0e0217d43dc41d18e024b9201bc03707e9012e02581d082bb00dc025815c8e7f012c57141b7809606da394c04b0e511cae01b804b15190aae01b804b05551c7e01b804b13811b9e02580371c591ac601b804b0fed106e025803708351a9e01b804b124d0c0e01b804b060516ae01b804b0b55015602580548d23012c45f41638096058a28ac0370096145200ac0370096005231fc037009618fa2c1c04b006e160a00bc04b006e005a345c04b2a091a2601b8e1a8d0f00dc489467f809623ea23dc04b006e11ea32fc037009627b232cc037009629b231cc03700962442223c04b006e111a303c037009641b20b0c04b006e05822d1c037247d13b601b804b2551137601b90b88993012c01b920e8907012c5994423806e406a210c037009640fa1f6c0371201002e01b800a87d300dc47f43b1806e23e21adc04b006e428219fc03711f90b8e01b88f6851700dc0258c7484e700dc0258924843b012c01b892080e700dc02580728413012c48141df8096247202bc04b00ad075602589188397012c64d41938096245209ec03711e9035e01b804b1bd501d602589c280db5b5c6928778809b028c0368075013e04f40c980d710da218c42f87650742222c477804d1e1651ecc268f23108a5adc104986d05260cfc41c8c930c42231a026c0a300da1d9409e83a1111621b406b8075013e064c47780a710de218c4d385770076218442f86230c4a13d4070807900ca3c8c1338e9d0ede438cb1e88c906b60f943f3821305f6013426e8a5914ae398472e899306b20efc0958de90d962e3c1ba8b41168e2d2438087510c7212220c9c6b52f620754862413d8096035c051806d013e01d42bb803b10da029c43788610326004435a90c5027a02fc678835b2d26044cace856b1c86453c52c8a5f0d1e25e4730890d0d96024c1a983512afe043c3d681812c82072a0c9c0d7014601b42bb886d03265b5c47787791ebe34920c9c86f10da028c036857701ae064c3b281df2ea6390c6598037009600ec43680a7043a2a4c5f6801716890876025803707f600ec43680a7088215dc3068861043a) (ReplayFast.packedGroup 6 0x9a40a683ac80f7185c5134071982a2fdcb7b86cd0042301a02ed1f7143d012e33d867709ba1a7c0ea403b8c0232f2017c8db08be05c2014cf730906365a00bc07b002e415403d8017182e012c026886d014e01743228bd300762ef46ea8a59005e15dc1fa401780960174026803b10da029c0148a9317fa303c5d885f50882005c017816116c5005e436804d204e01ec02e80a7007600a45d88dd314ae26bc69e8a591cc2012c5fe85f5181e2a4c00b886f10c6218442f86ed0d82468c9fd8659240e224c33a86730f2e2d8c1f2812b0a9a0e8c50d83dd19a60f84be1833b09020a440f080d130d60194279853509c100a6025805d005201c431e8baa80e301740148017009600ec437802f16b20bcc32280e31a3e2ea2014c017009621b402e803b014e21bc6ea8a571a7a00a401780710d3a37cc07b86451a3e2d6a038c02f10da013401d80a710c22a3c5b08df323020052017c01700f6218c430810c805300ec43680a70096375452b8d3d00f6013481386ed27ca4fec4498df307fa0ffc15e886d00f601740268a571a7a1bb444983e51192291c4d78a5913b2005c084902710de218c33a8673025615f41ee8cd3090206040178137128625144998209019600a46c1402f809a01ec3768a4714ae012c01d82ff01e626c431e826717bd005e7a7886d00ba01ecba9804b0076029c038802f0c922a4c5b18017176101c6436805d00f65d4c025804d204e00ec053885f16862cec5a48b4514de17d42208dd50d3a191452b8cfd1a7a26bc2bb86750ce63c045a3854d0e024d0c6fa933925ca4f9444982610f2e1ecc17f83ff0f1a064c3f2893f030204da017c04b005e19240b3402f809621b401d804d00ba02142fa80f1204e029c430885f0aee023c03886970d3a18943118c0f1762038427a84ff0e0211046e9837500f201942448a5904062324730802f2ec9023e3248c0c810b19245fe407181e217d43248a93181e2ec460684411ba64fec380879f0f661ed452c8a5725ca277469e89af05fa0bfc31d88930ce6147428d83ff225d012e436807b00ba0134813803b014e2a2c5f68beb158e2eb45fc84411ba6295c52e8a5f1a7a27cc4868df316be02145a0809706ea06d47fb8f4f0cba207c24a849117860a141ff857717de223c02587b312e6072c4e880710089021603d8bf910da013402e8bad158e409c053803b1ba6295c69e8df316be218c43080852406037c6e6408580f62fe4436804d00ba2eb45639027014e00ec6e98a571a7a26bc5f5886f10c6291c6a688930cea23241f2812b07ba334c24081a50336378a02ec86d009a01ec813885f00ba2fb45f58ac717f20214084808f1a7a26bc5118e350ef2031c5238bd725ae3ab433986510f2e2fcc2a68bc30f1a5d643ac80471b91031e436804d00f6029c02e8bf917da409c5f880850212288c71a87ef115a29744f98a5b1d821de40478d3d07522b1c5f58a8b090a15dc1af8bc316be17548bc8fa91532327c37e87af036e01bc33f408580ba02145af8a23012f01ec436886310be1f5c3bc408580ba2d0403d886d17da01345638319010a19545eb857702161de2047c86d014e013402e8bf1204e295c45687ef14462fd2042c4a500bb01ec02e8c17010a0c64436804d007613145e9808f16a24c5c24c8a5907ea15dcb99408f80f6192460b405d810a21b40269027012e00ec17980a7076e17d468383e910ea031c02e834901e6023c78f8a231c69023e52c8a57129234f44d78ed50e1a223c4498673067e100c200857d03a90176042886d009a409c04b803b05e6029c1db85f51a0e031c047807b00ba288cb6b87670aee29645e389dd0a3218ea02ec5f500760bcc43680a710c63e1c4648267136225344a48a57135a292c02e42678bea21b40269027014e099c4ed8a570e8218ea133c5f510da0134813803b014e218c69e89af112619d41f2812b112e0f7452c84331cc227742bd40c787d2023c1db886d009a01ec430885f0d2e3fcc34e86250c462d1406e80c7181a08d43028505097a034c1338064818f1c7406343e9811e21b403d86490c9a2f1c2bb80c794465b5a04bcc0f0c9221b40538c0f076e1a7404785f5009a01ec813886110be2d243228bcb0aee4c5c60d81bb0f523a2c3be8db30fce15343c68a4114ca259ca5a408f9a0a210c03d886d011e1c746a4408fb01a021443680a7009a031c03d86ed076e17d401d82f3204e218c42f8d070fde3c7c7458e8d14b2295c3cb87b10f5e0f941f88403129226bc76a88c90e1a19d433995c902561d6439b83dd07c2334c047873909ee11740f0863d012e004c549859f225d0ede0268bfd057a01345fe918b00f601346048bfd10da029c600857717fe14bc60293170c922d0a15ec63d17b1021615e807b010a305c322864917a602445a8408590da01ec04283e9076e192432696d713d22f1a1f4d5d701223d3a1dbc07b10da0e74053886310be0d7c3eb8f0086bf218c43092df2aba037c7ba9472810b0e74042835f178e19347758b4486bf19143248eeb16790af65b180f7281a4c5cbee40f790da01ec5b18def0c8a2d6c4f4943280f700ec03d82f305f62324020941b007601ec17d88c900820bcc5af8b63286600ec03d82fb11920104179886d009a0af45b18b5f014e00445b5864516b621bc3b28b610c922cd402383ab10c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316c02383931892550c02d809f052e059c00982bf81fa184214bc04707260afc032939309ea092c11097811d31092e124829704950afe27f85db0a95027e111824b05b60afc032947b013e0cc41b1416790ea316c02d8c491572550c023839302ce004c41d81c282cf316c43a8ab90726011c02d83bb00422fec62495431516008c07e81bd172a04945d687fb02ce10ec05f8ab52fda2fe41be863e8777407c1ae8093033a049a0b3c04707261ad41dd90c52366550c47884ff09ea367403280d302ce229a2b0c3931f79156e00b888084bf005c1c88d5508b2097ca5945358d521aac3af44f7802e3b8a270c017074e349a042cbfd010a2d0c1d5918909c113ce00b945889c3005c6ec8bc4898f512445742018e22005c3ad80950e721cdc10084fd062a232a262c0171c0502160428bea88ef14dc6eb93ab002e233423b90568973044418a44b3810601fc049442b91b622944518797097212cc22f84650c2e2e8c6198c3918561fa43848021180e1a5c552807117ee17d44a389491426279c21544b3982a236c307859b098a30846a286bf09662f92262c71d1e5e1f7c14d86e9098a0e940e044c5a9c24364469402f804200bc33e83db07a226a225cc8db20d23122259c655074a2d3a258c27312ba086a156cd292a8108e61568239096912a64df827288ef11dc408817086cf0c3c1b3449f87c60b0c8ff44998a06151c2a585b92622348ca1844958152409a23fc017060e09c4465447b802e34b21dbc3a3076d11e62ad943a88ef49cc23f4475978a1b345e3442b81ae4182212c7991ff5106600b8c6911ae004413393a71391103e21b86e687871d741e18d4500710fa606f8f2b113e0fa2204c1510c51100e0318c5487eb007c56643e9873e536a1dbc0df1176495c0a8435f9136445464442bd914e0a8c795428588322fd2078cb4517da2dfc078896a84cf005c049801326a6415a11dc0df073e011c96f94790249081635e87d309fe5eca101c0df073e083462e41d98a06166c2c9823b222505c623a847682cf0884bc841159a1e228c35e8d28821703740bf40f9835e18e207bc7090fde5dcc4568a5914ae397450787470b523a6a02ec7090fde03dc52d91cf23a60ac402e969481ef1fbc7608cc310460aa470f40e3830e03da026c30d02ce004a011c601004201fc0a580e300da00740118203009a0c1c8ff81a908da37a4b1b86950d2e1ad4359840f09be24f41d6886b01be0a4400b8e9106da5d4c23184a918822e245dd807127f50136101806d003a052c300804d111a1ad403e91551bd228142b094d901f2042ca5287d5114d0136101802300da0074071814b0c02008408a804d03b21b2ca6c826714ae34f40b88697027e08120ecc14b04060454010804d0046038c03680810c0237a434a86971e0a137c7688205004204fc5228d1d08c6029c3008627017e099c63c82810e9e37540ec8b6284cf008428580a6840b350cba94115822a080e03686011c6215b438b915528f609a458382a1248d0456036801d029601fc08a830d02cf11b48ff41158042008c071806d003a052c03f8545022a059c8ff81a91bd21a5c254907c82cf008407180230a8a01b40a580810c020bc40b386cb2a9a31e41408de90d2a1a5c782813f149625e4b209087156a189c22080bf0c7d059e08a907d02ce142c843416794ae34f409f958b0d2e4d1a08acc4100e230fc5318f130a1e3efa011c06d003a052c22e8c8502ce008c08a81bd0c1106de6198b6906e62e1208ac45d190a052c0118de90d6619f4b1b828f02ce020430086951e0a1024036801d035612cc30481150c4d008e0b3806d003a052c300802302e32814311402380da059c0ce845d0296321407186b528f61adc35984090cfa0a5414784b9033a12cc0d380810c0200840118171075223a4364861882e3008430088eb00b6213c2f182310d91059e22e806d029618042b69155288e51ec134867c827f118c447406d829604fcb1b8315243601b42368171004221ca036c14b027e37a435a83152c6e486c22e802102e223b40b3826900d20a6495781a50c021a540718ca710d602f43c280d300b621340364171829604fc6f486b52c6e008418a921b08ba059c1348069081e0f9423681a508661a5c300804d014e329c05e80bf01a65d4c4498a451a3a22c463c82810e9e179c6ea8b62827f059c18a86010352069c7f8813f22a9059e30083150102131c0d48ff10c02052ca76862281ef392461940e38296020430080e301ee05c418a816724360f8c42f947b2c6e45540d3813f0ae228c42c781e1085504fe0a583dd24361594423813f00c905c60b88aa1192609b4134947a82e313f4389801d01c603dc0a5807f23fe0c1c0b8810b2c6d05c602d8eb48217007403f860128f609d48aa8629248e1584a528179295610c2071c14b00fe18040268cd701c651ecb1b91550352042c31481670ac215b4032827502f2491a0b3ccd706ae28c2085c60109fa0d5ca7640e3809a052c30080e309fa0c541ab96152435038e0a580e32436219c3ad8eb481c718040d4875b01c503de0a581a92c6e180408580f7029606a4b1b81a50c021cc4b0a84fd15420c5410280bc8217052c0d48de92c6e180431080f780b6038e0408eb523da1c4c26340d18e261c5424f40cb8fe6490a063ce6b029a1a4a04bce9d258a) (ReplayFast.packedGroup 6 0x316c43a8ab90ec65fc4606804704460a7c14881f30766084c62480db015e2ad460787011a7e41f4201808909c613d43108725049604944fb8b7f2ec603acbbc4089981e303402391fd272614442938d95140635f467b8c931b3d012662d887518922ae406d8047015e2ad4015864717620df491b80bf0c42064402481270386066c187808904460a4414e83df2fd60a245cc40898102018c43a8c1322e217943ae805b0a8621dc6068c0f17fa100c2888a37147a1c042fa8d1b198626c41098d971b320bc4bf597911932022460c404990ea2ae462d80471892036c91b86210322018c05f80af156a00ac3238bb106fa1a5c07581e90446304c8b8875d00b621dc6068c0f17fa1f342018a37147a28d438085f5198632344d8823b05e25fac14c804907c108ee1be82430426303c6c993450e0251d460c8b7f173252946c842238ec60ba412641e990ea02bc55a837d0056191c62481f305220a7c14e81e920fa3bcc3e6853106560bc41f097ea83d30df46d3419190ea02bc55a802b0c8e2ec41be81498d2e31247958e2720f9036e06e81771f7902be43a8ab91892316c016c047073e0244057823a805721d455c8c4b1892316c0af802d00562ad496f8091008e0e7c057c0db0ff500ae01580ae810f2fe45f78bf50ef21e94707402b96f60bcc1b9808717de088c0a48bf510ee28dc6be84e3008e04240158cf317e21e9c9e1872503221ea40f9821317f23cac0f483a51539088e05f802a82931d8c2718b7b05e60dcc0438bef02122fc43d38877146e35f439281f3005633cc19286970322084c0a482e91e563a7c5fc419186e621dc51a8c8d147a330c179874d29e20d449a28fa50b6206448d4893904e507a65d684f516f60dcc43b8a35147e32344868223047a03aca7b86ad1c2e10cc0f44223975a017c0d681c30336065c6fd81e9972a0c5490d402b96f62fc45f682f306e6021c01584ff044607a403280dd19e61afc0bb8bf91f7a29241d28bac84472fb41798373010e2fbc380802b008e13fc271815f15162fd429580810b3e21dc8928a37146a0f946be8d7f141e42cc646947f278607cc3cb87ab0f522fe445386bf0c423cac971822301d61ca40e5820906a613244cc8447080900ae27f84e317de0dcc179815f151621d43b1805b17ea2fc43d38beb10ee449451b83e51afa34f46bf8a0f216651fc9e187a5005607cc3cb87ab17f2229c795822303aa13744d8422387f20fbc5d68b9504460ab2057cbed16f60bcc1b9808717de057c29488750c4e02fc057885f10ce091c3b1805b17ea2fc45f58877146e28f46be8d7f1d82330ca3f802b04c60a3c7e58719174d0a3e50789af1afa2fd45f78a8b17e654743cc90b10cc2151a123c04723fa4e4c98840af96f6057c31380bf008e188c56980af0a964e4c2c980650bca07a6174804706e60bcc43b9125146e28d41f28d7f191a0cac0f99399048e2eb410983fb26d22fe45fd87d51c7102be3b1815f0c4e02fc3118bed16f60bcc1b9808717de2a2c294887517ea21dc8928a37147a35f469e8d7f135e283c7608cc300560cac0f981f700b62fc45f582630f4a2fe479580af0f2e1f2c9e1866117e642c42a340af808e0f945fa8319051e228c1518315015e2e540f483e717590a8e5f8804723d2088c151824105b60c3cc3583de861f065c0cf81268447093c134822317e50a3e5f883e517ea21ac43988a3196222f446d8bad07ce2e546ba83db17e6093c111c7991929021e0af8503221a189c5698697017e1134a18875517ea21dc51b8d3d1afe021c660409f803602b2043cd45220e3b345fc402d98b614a443a8ab918920e4c023802d0ec61d745fa8bf117de021c0c0986b01fa20cc0938125042608840de80df01a62eb455a84bf06fa53c468d87f10fe612a428f4087851e21d4624815f0c4e0a3c62d802d0eba2fbc5f6876317ea1e9c5f88223013e2fac43a8c4902be2a2c2948ab91896037c55a8087090a0c3c5fc8ac70f521e945978c731bda292c52681f703ea0c744a48ec12a6e13742fd85fd12e20b8c16b89b32f050c3e02383930c461af4795830f06962e9a187cbf517d62a2c29484bf00360dfc4cf97ed061e2fcc2bb8d7d141e28a49e18cf71d3617f40fa92050af7002c4dd45778fd2280c50f8e7f104214442e68f16810f037c05f8bef17da2fd45f5804702be2a2c2948bad03860df47548611146e28f451f87cd1afa34f46bf8993135e283c7608cc3121a5dc43d2802b17f2188c35e8f2b010e5e0425f837f278654dc330854717e60c3e3e5830e8a8f1fa474d906121a2208c38f920486ff2fd43cb879917e60c3e38b935f0a861484a168fd300250b6e16882db0536004c2908f170b9a16dc2de882b0f221852043cbad07260c3c11081fd04865e44043829b03e2217c4ab970d172a10cca02428f98b600b43b18bf50eba2fbc111809f10ea2ae402383931892138c27f84f500ca092c06f80d3156a08840fe824306fe0a3c14d8bad1ede0df494d8bf284970e4c092923706965e02016c22310ea31240af8ab918b600b40b3422390ea2ae462d8c4901ba15840bb8cf282cf011c1c982970026088c125806509fe152c2c98622805b21d455c8c5b008e0e4c624986b01fa20cc093812517e212641098221037a037c5f780d3175a2ad427a837d005a151a04fc8751572)) (q (ReplayFast.packedGroup 6 0x2dfc1798fc90f2e367c71b907c824f00ac3238c5b10ea312455c804900b600f427f803f00ca1cec6068c1109c6037403680af156a2ec41be81072a862ff42fa84f50e0604840a48b7e824b219431241218ec61cec606804707260494bc08221049221dc0f98ccc820f4a6c609403d8056191c62d88751892012439d8c0d00b63044381803f1572011c0578ab50c5603740328121182600f45d8837d10ee28dc51a8d3d1a3a2a5483e91b30c462ff42f5886102a249fc4d88c1905e65fac5bf839310fd00f6015864718b621d462480490e76303455c8047007e18ac06e80650242304c02d8c11015e2ad45498c4b020e41f4736858318e2280c01e91fd0a2239fc60741218ec617842a54107807e21d455c8c490056191c024862b01ba019402d8c1118b6011c0578ab52366188c2f581510c0634fc60981070b2a3d342888c0f0a4e442404082f32fd600644cf8b7e820f21d46248d3f0056191c62d80490e76303402d8c110e0602bc55a88a71a1e103484390f9204e35845cc405b807e00ac3238c5b10ea3124024873b181a2ae402380af00b641f46078701020e18ac8d9862301ba17ac69180652c8632243b181212fd6109c4d8919f14ae409c3b341218c06054413892c91f86162408bc5271e99041e015864718b621d462480490e763034607870100b641f401f80af156a2ae427184ff00ca037431285eb00da2ec41be887728ea28dc5cc8d7d294a384c9e1406d874a194a02dc03f0056191c62d88751892012455c80af00da18ac06e8065164a303c39d8c0d008e21d438081172726176c2af805b0b3a3d345fe87970b8e17d46728106822f1c0400e804710ea149c8fe8f4d0ec6016c9db8e5118262ff496487a90bea041ebf5922f1b7901b601f802b0c8e316c43a8c4900921cec60680af156a2ae427f806501ba01b40938047020e049409096cb072606b40b58bb116fe2e6400289a31bf5041e4468107035a06fc08b816b17625c741be94e318262e64a0f800505a2362a083c5611f7a53dc08383a502fe06946b58428824f037405a406d90ea2ae4624803f18b613fc03280dd02ae138c015864700921cec60680af156a01b405ac1510c4902261138f5b10161e3a036c2130c8e2a4c0e48221181e2dfc38082f306e601b43da87b303261a2442e89471316330c1aa86331b2900f602d803d17f901b61098221181e2dfc9e182f306e602d201fc02b0c8e022483e827918b621d462480490e76303455c8047015e2ad4625806d17fa17d401f8e6d007a1cec7368c1100be018c6068047024e0ba439d8c0d181e30440238a930b06280c51b887706da0dcc1be941f07762dfc5d88213052e0cc4587846119963a52093c703182645c42718fc925360c6c714403d98221c0c54987631826303c64c85831406287c51b8e7f2b025a54754851105520b5c01e896f0d461a940e5403f8056191c0368bfd0bea022483e8c5b10ea3124024873b181a02bc55a8ab9007e1d8c6098c0f2dae1ea45c88a371d5221dc5d8836d06e62dfc2b3833108ca21c46ab9357261a004c0a89781254213d438b8ffe807f01b403188751572316c0238127285a47f401f8548824f022462d88751892012439d8ab9008e00ac323819102a2049c0f4419198b621d46248049268e316c43a8ab9008e31240158647009202240c881e901a6070a0f4c05f00c65a64791852b22e1070e43a8c49009218920c8c73b008e4e4c27a86e3024f017c38c969914823c8c40896d680db018c02488751572316c0238c490c02016c093806d203e2612036cc5b10ea312455c804900c6016c09380890042180439d80af0056191c7d7856d2dae0ba43e0910f01a607f4bed97df273201b421441278c021cec0938faf0ae23c1426b91fc824f011c9c9901f1da61a32044cc5b10ea3124024873b1572011c044860100b646cc86284f501a6049c7698faf203e1a32093c02100be018c644871921c622846d7984d10724b6a044c8750056191c0448bb118b63124024873b181a2ae40c881271821064602f80632c8632241498f6f02a2188c31284f501a5049e43a80af156a0df4015864717fa17d4624805f00c61c0c6b38a59024e304c43b929b146e138c4d8862305e65fac432886102a22dfca5282651c99049e43a80630056191c3ea8e37114e421c81394a522e62e62044c02b0c8e2ff443a804900be2ae462d8047074a22a4173841f1826590c60888a511b6421c93f8a591cba229c14f824304265b32024c02b0c8e21d46248ab900920e941c98b7f0112049c35a8bfd0bea316c1e18c0d015e2ad41798bb1129631ba0a4d087204e3e02093c02b0c8e2ec434b8875015e2ad483e8403004237cc8438a4508823b9468e8630811321d40578ab50056191c55c8049074a2ec41b6814880931a5c43a8ab918b6011c0578ab50056191c62480db009251ec795806517fa41f427f85930bea152c3ae8763181a304c607870118e61ea444793d714960c747c640498092316c43a8c491572036c0578ab50056191c1738089181e049c3ae805b181a2ff420185f5038606445bf41c3883e00ac3238bfd0bea1c0460982e710ea2ae462d8047015e2ad40e19087204e1fbc6318d6104262e64121830d08b23dfa0e1c8db1aed0646607870105e60dcc6364127808e3cfc041829701f5022601586470092) (ReplayFast.packedGroup 6 0x39f44a481f30e12030c11140d1801e00246749062819705bc3e640c9801e0024831875b0502223456380c901961c4411a9213011637cc5258979270633a463c40cb8192003c0428bed0d9e1b4c0a9902711ba2fd4545800920c608ec1408017030e088c3cd8f5d149629344bc8ec114263c9474d8bc30aa24c6c5a080cb0ba2022a065c1b506f61bcc93e86388193054c007902711ba2fd400490630eb607cc06182230f36003c813800920c61d6c0f980c30446054c46e8187010a2fb436786d3111a2b1c5fa823b0502223c5458017149a29447608a13121a3a6c83081cd1e4a154413e8bc303f64c6c4a88955168208740ef81b505a60ac41ff849281871c4411a8738801308ec007808502a6409c46e82810e02002430d808b0f5232041fd8a4b149a2914abd8ee91cba3b049e18d5d1b4216940fa80c317da1b4c139828b09ba03243dc823b09621d32064c4c107620be451340c39cba17d436f865f129212c417c84830e99002611d800f010a054c81388dd050200240f980c318f2032406586cd2242304a065cbed165e2fd2064c3e507d60e2c464846f1b222e0c6a740c3801207cc18c823b001e02140a9902711ba0a0406186cd0bea1b7c36d8a9318261ea46ae80cb13ee32d41fe83ff19f62934131888f043a1a8c0c94009874208ec007808502a6409c46e82810d96002436685f50dbe1b6c5498c13019231e406583e507d60cec18388c881971ea438088912af6292c5268273043a3ba44a48ec112a600dc4e793c31aba28ec27284e705064c62064c7a906321c041828e252c2e060c1f28179144e2244abd8a4b149a09cc7748ec112a635740648b9c80130c6411d87010e3a003c0428153204e2374140888d0d962fb45fa8ac70da61b3c04387a9165e292c5268a451dd2397476089911356032c1398953137e030c63c8e252c2e0f940bc80c903f200240e79341039a03443f38c9f0e9618d42d740d1802e47cc46a88c908660ef2064c88d04f24c84c23842c8187003c0428bed0d9e1b4c0a9902711ba2fd43d4823b05021c744468087149a3b04065827312a624e4528890d149639747308ee9165e1c0400b86cb012e1f9c46a843301860ff4141882b0dee124a061c1f9147650440038359104e0d4204bc7492642504203cc0c301921dc2007c153111a0084477876100f231e404b88c9014e0a0427980d10116003c4c189a301e207f49fa40d182a6223401088ef0ec2028c279860100f2025c4648281002e1b2c1d08d650a7200d4a3d8a4301a21bbc22496372cf658fcc1140d18042029c11184630d064fc203cc0a3072a054c446802111de1d8414080a7012e232421d83eb002e1b2c30084f32c5a00d46b180d122be091c43387110e2e59ec125808b22a24ac403c842d154d092e3b084f3006a232401080a70632003c2998a570f820ba4457824d0fce4a2c7a091410f21091e00b915f1192008405386cb10d63d5c1828d2b0ada022c09590010fce339a068c7610042029c111954924f6295c69e80051c22022c251952e812f00840538153111a23bc14080170d96028c0118601012e088c123830d1da2034441a9323049639141ca8f3d03d60d942e184330d2a1a346ac814d0d2e29143898df52a5d092e051860100464a0ca1386950b8636c2068c0a3048e005c1408153111a0084477809701a1092600b888681a3028c3008ed1061a088c0118021014e005c3658761072a13ccb168f3d006a09249418e4506ca07ac21983cb07ae05346ac80d1229629144f1952e8493180434a96370b6e3d02123c021014e552401080a7050231e4220801702a6223447780a3012e088c30080230d961fe493d8a57257a54bc3a98cd7048e0edc18389e5020a1c4c4958df8848f005ca2c8246812f180401186cb2f7e1f9465380630f8209a4bec8cbb133a1e4404b814d0d2e15ac045921b1be6004c2198a4b105e398463c86ad0bce03ac697424798f20a042208a591cc203c40fe8e0515fe2d0211dcc0f03fa2fc2113c01f1029054e0a9855a844730445f981fd8daa1b3405380210109064600b82230145054e0a981910ec207f2111c601133a370a0fec0a70daa22343ad877883231d8414081530322232401080850d3a1b3436582850eca2f0c2ea81c303d21ea43ad906283d3475451941c3802e391a0c8c021010a1b3400b86cb11a2233423987e704ce2034408828517e61e6c64f87651785054e0a98761111a06443ad96d683232fb46098c0f002e1b2c010808511a223342398267102230443b28bc70a323c74332852482a71b2c24a828111920fac5f686cb004202142fa8c0f0322054c3b08b632fd6186c7678a2710ba199c5228997077e3cec23b82368323303c380875b1819054e3b08c1317da008404285f50502005c3658153182211dc4668c790fce0bec6998d6508e9054e1f580171f321fa45258e5d1aca3d4a0a4c3ab1889049e23482e48243201c21794411199010e5e391e5181d00ee30086b52c86051426780430075041e2ea8bca815f1874ac5406d81ba01b202dc2911e55002e42c82f705f21c94005979880931afc6ce403f8d7a3cac35a94a502a6255a01ec50308fa3aea015c12710ea3124015864700922ae401f8c5b007a13fc03280dd00b61cec6068c1109c601b40578ab517620df4083954317fa17d427a87030242))) (q (q (ReplayFast.packedGroup 6 0x447978187061a21d421790812ab21ddc3e791db049e11b427183e10c56155c04f44578cc6409c43a950d085d112617992e48387004434b915d0082005c46b94930996228429b88a520ae070c3cb8f2f06320f94a5283c70b32112491e844d8c56005c9bc8b2b0e36232a224d0810cc61bc42248b6317b60bcc2f7853b1a963d7c5a244498cc61bc4008869917562d745438be317c22f7c1798bd7148e4df4045443d91922e8a217c0a7188110b62aa85510ee10b26795837e81130224164886707b510a63f6924287f30fe4194441983964bfa207c71926b90c9624182f90649027641a881a8133027404c440599be226c2024409914e10166dc82691e550ffe4678cd519550d3e40388d90f7a38e41a788cf294a105c42f8cd51f610fbe17c833e805f34fc206919f11b6117c9c388a31e561af435f8295005d0e6646d87b711b6533219ec407060e0e6419e403f8d7e00fa0d1cf67108e068c1f5c16f00310ce62e787f11041081e96285050e7a081c19c840886ff05449a3837e870b0c3423580cb81960f8a181c3fb06060bcc53e43258bf226c20d4c2cd03521724009406b84de09a403580130abe50ac1c2429788b639da0dec7b30395059e03681bd057e011c0b382970c061f8a15fc763064906f60de82be874b03cc24140978e0247ac04b857f0f3a175a159c8230b0a19fa09cc0cb07b50216042802b180d026e1f382f5134a268c4bc899306520ef472d82b3031e026c0ac813882e321c493b974d02e10d2e2378871061a2034554835d03460d2a1cfc31330310e765258a451cc2347445891b487171e4c3c792730b864e521bfc1510c46189427f8efd00c9096e0a8825a84db008c1368315029a0f8c915826f002500ee66f86b500760c54751437980e6115a1b4c7011b2a0adc258435b838a10621a8c0170d2e1a7404286011672189201dc6b500762274136431996fe0c64073835086b3003c285435196ee29d45bf42778ec213ca0b4ce9b15de15542a340e7802e4c6a024c27702d22e8c0108c071e4e0f945dd8c150d2e1afc0248f2b04f20a64149829d06a23c24615835918661c241bb836901ce004c0c08bf70bea2db417a8aa51bc225244d6835b22b2103c339437790f25d321b4c27718562db417a8021180e0ddc3f3836917a231345fb43698a8a2e240108c0717760da4109916711c50dde42688510ec6178a1acc807287e514a1a8cf2b05260a6402486bf04ee05a41f2802106b238241a8880708f2514c26f8dd086b321c40b88879199d0d4661984330d2e0d44615870916da2e8c17a8021180e2a944a4807106b50d460108b2282d305a4a51434f88e611c4009880d0f7a0d4466785c1069e1e421a8c7bd10be1e3c1a7c3c911450d2ea6c931f06d50cee79c8be48663086421e8350865713145394325852e0c5c009431b85f204da18cd241166d0b961728bac85d31aa41bc42e5906e2ec400b931b03c5080618680230c02005c65387e51dae3f2c785820128f50a165da8a7f176222345dc82e5177e00840428ef105d22ecc14287a50e021ea46f68a4d148a3b044d583191752175464f8e2109d6139479287f30fe2057218ccbb1002e4c6c4af42e999d222345d8822317560c645d6864517521cec281875910322c1475a80950fc10b96446822317562ec44558f8513d245da16dc2711ece28e47b7416198ce0d5a00ac441002a0ddc0b042ad867e271a04cc09906a504fe0c384a1027d0aa62a692c8851f0e84a2840ff91ba005c0e280ff0d85088e14788c50446005c32882a3a6362f0a147c63d04450a26b1695d6850b2ee45d98b2f17690a0e7ae88931be639cc6ad42659a3a26ac4588265115909f63688d1d135622c415c93710cea06343534265857219cc33a818d0b5a1a9a12fc09b02b204da125c1871d1204fa09cc13912820a2a123c0171ac908ee46f95668447513c00b931b11890036006840d04bd08067918269029a1e44417856b002507ee2d3821d2f5d07e600b8dd8839f5d4c00b91468323005c6bd40d18ade1e42054ca03143e365c7b98661076245ea045c7011362251c884894d1f92280c50f8a132a6e13044d68f730cc20aec2a3404f88de4012007c04f1e5a06440fc8009002e034405388df1b02002400b86cb03f2034405388df1c0223240a98223001e00848318703009e4ef47568a45153e6004045404f8012005c0278ee3009e002436581cf204e029c8c980d1073a005c443801701523bd439689e4839f013c9a48008809f022c00480170d96013c81388df1c02232417a83f1010a054c11181cf08c6418c38181f903862c0c3328a0c83f3288c00441cf8012013c22990268323114c004404f80120e9c0a980171b1a0b743ad89771c0600d47dd947b030e008405386010116223436585332c6e13f4282977700ca013c6688dac81a30344a97415380121b2c6d29027014e073c0a9801f07ea1c440c8812d2a7615947a141cf8d9600246d28f2c82a754bc4558009002e55242978d8d2a8d0346ae2800e8193258c145400f850a304a004c00f002e002483180c921be022a064c153001e409c46e808501921b346098a930db61b7c0049063050203444ca8a4b1e762dcc54c8df3069e199c35186a50402064c464821d086e36fa068c28107f608ec064800f010a17d400490630eb625e40688c7905e6) (ReplayFast.packedGroup 6 0xc6405e80eb0c3604145d384e311863b84172428980760694162847308e2004c144801702a2309c37f8357062a04a40588433001a23342dd82cd07c209a43c082cf05be02f491e810485bf1a5c0e78319002e02fc06989cd0666472c16dc5e705c90b3e04281cf02a2005c04a8e43020a273405e869d017e3bf4032859d09c63af430d8ded2202356c22a8b64859b0694162847305120c540948151016200341e4879101aa4abc77e8095020a02f2162c8d719bd0696144801702a2309c18a8129001a13a40f396d51e560b1400981a52b5e3bf4644964307921e42162c2c519a632943c841e78252003400b8151184e1bfc058803b0866073c0f3808502a627341ce869d1a0637cc17241e7862a054400680d3012a02f420181a503ce274a144c01702a2309c37f8315025202c401d8433001a1f9c3c381a907c211cc0d295af24e60f9405380d30022073c04289cd0d3a2c7a094c017051204a424e8f0c8513117c053861d039e0a5c01d8085002e3f2c38b856907a61e543c987e710121e5c11a820184525b5a094c00d0632117c01d861d08ba0a5c0a880b1002e0c541ab8c2707c21bfc134878b0f0e080405e828700ca041400b83a9110e06fc56b81290a7a1422143c151020a3dd404a4201810a10cc77e80d300ca1bac0598def1eee3bec3bc40b3802e214c2ee95168163005c1838fcb0166101cb358edf01622ce2059c03b010a01040e78017060e3f2c219800d016621942f5815108fe3b7c1f292c50822145c3f382cd0352020423980a7115e296452b8e5d1a7a26bc0f6864b2592081c2a6858b0b12054c339869d0a4e010cb0f854083db368c0e740b3802e0c1c7e5800d194e279459c80bd034a02cc0d481ed07922a9a0f6c3ad0f22519496241a99026493a059c78b075a4b142c6858b0c5100ee00b8601194e00ec30082970bfe15ac359947b0d2a52ac13481a907c2219c567403b80460084219800d09d21204927803b1bd2008c049403b8042029c00b8601194e00ec0e7869728f65f640f683e51126291468e8286801b005c1868289001a008430080a701663f2c76b915f1b861ad4359947b040205340e797e704d223bc48496d724360f84838843307ca4b147bb8def212a1de2143c00f116102ce0068017072a221c3ad8761161500361868017001a11bc1ca873510fe0d9405991ff0f9a099602f816f059d02ce059800d002e11bc186839506ca0a2443f81511f965bfc0558d911b8a1892059c00d0512235c66f80b283cf05f421841c381aa0b6a04fc1e701963d8204ac1510dc500366748095039e0a2400b830d013e232c0a881c30512005c1ca8885012a073c04f8ce92c5a0c344658151014e3f2c132862501a60032132c6bd11364bac69a400d8512005c1868fcb2c5a232c37f8151001a010400886250c463bf4055964308d239141f284330792084cace89e114b21f9c72e80430e925cfc5da8bf1212a2d220e1c71b09aa0a1c311409f8442027c00b83951c060d9a0e0cc11181e2fb43848f52813f0884144830d012a073c01f8011010a029c00b962d072a409c375836306ce0704af190710376296452b8e5d135e027c8af8271038617ac73d8456813f073c00880a70512061c04f84252ab1092e38c839e83834664a86409588c20e441258643002e0b7c04a8264833306640e04265802e0e446aa82df08b20a24186826511961c4cb7f849e84cb079c7b083e329f6102c00c409585120c3400b80950e22232c138838a8497118400b8d8d08c2223404280a7189e5b5c34e80170722355422c8485111a029c144830d068a0ebc720824b0bea3f2c1328a4511260f947b396ff296511a600b91e088c3223431b445b9eba22445b183fb1761115e7e18ca507c10036472800c889b0bd4099894924a50a5603e80850bea4204008818710ea26c417a82f3087a0c64059842f204e543452c8295082b397432291e4852b01f404285f5210226c4179831910ea0bd421e80b3204e0044217950d14b63b0452c8e5d05ee061c14a8319104658b4397432f835e11142484325804a009c197429585a60c946cc962d17910a1e03e80b3204e004443a842f050e543452b8a0f135e239437586c5030e0c3400b8697113e1afc35e803f11961c6c26d84df052a334c02685cb2c5a17a214ac0850256006c33a80690bea093c5fa8bf319c62fba143c0b300fa0c3400b800d050e3cac35f803f082a232c451871b052a0f84034801a850f0044838830d008222844be8f2f089902ce008801711ae02ca0e1c69708b61e5c45383e510ea070c217801122ba198c020902708ae0a1c3f78fdd217d0a1e2c388ad14b23974021869f050e2f245418b5b17862f2c34887010bea4f8c4a48c8f05f20b8a143c8ad14b2397402183450c1a5d144568a5b1d821754414828714be243452c8e5d12f219145d68b5f15162fbc3d382d3032608245878a0712b2087449a821b088a001c17b81f51a420334196445b838621d421780110cc6115c813845b17da2f0c74b8bf088b7116c4568a5914b6397476088210df2010a22dc7ef216e42fa22bc011179d027e0088bcf0cc6004404f8457114e5294008818710ea10bc52c8a5714b639745078ec12152208481385cd210255643ba91db0a9a138c2ce409f8022061c331845714b2295c52d8e5d141e3b048549027113a)) (q (ReplayFast.packedGroup 6 0x195c0818081034e02cc6d28807017b186c07280bd149503969e3845a817b3ba472e8043017a2934760811f23d61ea49e1810681ab19145e440bd8f4a0a0c5d940b3802e0eac4428887106a5d62058c3151ce2309a056c867062a134c58340ab80be2aac07240958162025418a886700764014134815101561e34635856315a60192055c0b1012a0f641e6831510ce005c01d9005016a09bc0a8800d0156004c05984d1015a248c2028c890dd618a44608173016e06aa056c095062a02cc26880b110ce005c01d9005016a054405640b3816209bc05580130f0602541ec83cd062a219c00b803b200a02d41348151001a420c08884f509f201940598211017a05dc13b80b71d7a06ac46e86ea817b02f40dc810a817b005c05b8ebd0c4a23740b980d48167025418a80b10f0609a408884f900ca09bc055801307b20f3443380170076401405a8151001a248c20286eb118202dc0d581730c4902ae05987970156025418a80b104d200ec8028151001a0c6400b80bd0a4213442e2862911aa1a5c79580a7039e054c9fd8836817b02c43c1809507b20f3418a8867002e00ec80280b52106044427a84f9017a2234108811d11ba32ba08ec0170dd6172c420883d110102f60e7801112461bacaff40b381621e0c04a83cd062a005c01d9005016a054405e8011124610143e486eb016604442e584f50bd102f605887830f2e02ac04a8315060e219c00b803b200a02d40a8800d0632073c05e8abf1ffe23540538235034902f64338fb102f602cc00b8ebd11ba210437585ca8167134431140ab816202541e6831510ce005c01d9005016a09a40a8861d002e02b427c8abf18d602ac03288e90c4a05dc440883f2a4502b63118ad70b3616343c640ab8c3a005c27c8abf18d601944749285107e220204ac0170076401405880b504de09a40a88fcb1196370c3c580ad07ba02cc12d86230c4a0dfc97585910156148c04a8a390dc202f4375811c812b005c01d9005119602cc7e58095016209a41bf852302a218940558efd1b86188c9758591015a1e2c05a826f1246187437581c7023b172c0d58012816700ec05683dd200a0544058826902fa01942cb8627016209bc0598013002e00ec80280b504d23cac05683dd02a23f2c59c80ab14161b8405e80d58dd606aa05ec017094e12bc44240b3802e00ec80280b1016a09a479581cf015a0f740be80650d2e0f94465878b02a2370c7e5800d0632020405e80bf1672034c50586e10dd602cc6f78f7705e613ea05ec151050e02f2056c0b1002e00ec80281511f9609a40a080ad00ca3dd400b803b200a232c7e580c7815a049205ac26f04d2008cbdf947b0026170491580c707b244c2058c03b200a005c05880b510ce49ac18a40b59f9605341f140b18076401400b80b1016a3f2c05683e2816b02d401d900502a2219c18a879501a3134c31140b5816200ec55580d1016a322436340b5a00a36e43c792c5294a52ac4338717015a282a058c0b5016203462cd858d0f2102c601d80b5155602c205ac03b200a02d2058c03b200a054400b80650162309ca2991ad157e189a058c03b00ca219c7d686c7024900ee006801700760f541eb81a11f9602c40a680ad1196050406a81a9024a04741628c890d7a13a4068411d80760f5c058801707aa3f2c05688cb001a068406a81a9024a05040a6811d0d8e157ca328790823b0354006803b07ae005c1ea8fcb016205440a680ad028206840d4811d039e232c6e183cb0632342405381290f221e5ca328065053e0d040d2cdef189e3bda08ecf230f220474094c56f213e1634314411d89d2170466d40d5802e00ec1ea80b111961bfc7e5814d010a05446e180ad079610cc00683190c3a117cb358d8d014e37bc22487788163005c01d83d51f960f5c65387190c02155c03084bd0162187406a811d03cd035600b8ca70162117c30080a7007602142f5812b19ca1534813867b135e295c8cc40b180760f5c00b8ca70c020f547e587190aae018425e81a1001a06a47c9858109d2375c16281e68077005c01d80b10252329c38c82711dbe03547b7840f2b363f0c14b95ad1472004440d40d5807604a476f82710e32005c65380850f2e32940e780d5052e117c20587c7014e328479187e7040103560948edf194a1e5c1f282710e320074058803b086603540d295ad102216046eb81e7846a36da0d2c1cf02a63efc053419b84e24abc3254129802e06947e583d3078e1c5c0948151016200ec219800d03ce004466f82c5204e186c274819b0512226cad24289802e0b14053800d1162296c7608a591cc23f2c38b9643114e017c3cb810b01e20a243ca87e70592388c516428989a628ba0cdc19b1449079e00b81a51f960f4c38b8129016200ec042800d039e079c3ca87930fce06a43cb8473014e2e4c52b8d3d08b5079e0d281510076158c2698ad6834b04a40a880b100760214219800d002e0c541ab8c270dfe06943c583e10512073c0f38a3908e615bc2e08dd705990a261f2801702a2309c37f800d0632004466f82c5294a227c053858b012a56743148e43139a296405f8d0312f24caa0d2c01702a2309c37f8357062a04a4058803b010a10cc00681a508e60b140e7828911ba0b3616686970d3a02544e642cd839e1bfc18c82cd017e034c16d8d0313990b360e786ff02a2) (ReplayFast.packedGroup 6 0x6d407683e507ee10b4211916d282a362204ac00d063200540e780c706de1104008959d14b239847278095002e306c7018b48812b21d41d7800d0632006400a81cf00fa021422080112b3a295c45590270bea031c04a869705e6296c7608187004628a460e873b2151031e0208019002222acac68b6500730f0c39d40238082006400888ab0f2e008c357958d0e761d6401c40238f2e006403e80850bea003418c84410022567452f890d14ae296472e8e610c3622ac8138187075e21d435691c1012a0d2434b88a707ca124414a86fb0e76070200ac00d0632110424280d114b2295c52f89791cc234f44868023018e03c407082f31be60dbc68683030d2e0052070c01901c2118a078c0171aca121400680d114b2398401180c70032118c1db8f4a81cb28b45e340c78032118c111800d0632028c5438bdf148e19645ae8f37002e1402011c485001a0c6422080d114ae34f452c8e5d0446006463f8023018e028c5ec8a8717c22f7c5eb9577111e22449728f7322da1a941fe82ff0859031e00c848501a2295c69e8c7f14b2397400b80c716ca3594aac40c7890a034452b8d3d18fe2234455801701c2031c37a40e1802e2d8c7018d02818f0c1c063828e8047088c4558019001a005c43a80e3091a14fc83780c7060e0edc74a9281010a1804011886b19ae04143898df881a3003400c8358818f038449586a0816b3dcc0b440b38032061c0e784630402029a019c01917c61a040c38bdb014602145e0803316ba327c02081ce8067003418c82f317ba2f7c00c8be1150e028c0429081075e061c5f180330d0220845108a1f1dd239744a48a0f21625dc45878f730bfa38fc1f68969242d02c65f18f8317b502ae00683191c86235c05380190022061c03e8b9314b239840788d0305e6039452f890d14ae283c4bc8085090e02ac2fa864912921c0c5a540ab85e634345f98bf5175a2d0467187eb088249b43208a85055e1b9a00cc0190143088c5ed8bd70c922cfc00b8645013b4c6c5e0409585e60dbc6e989f91f02399c52c8a570692075c4bc89af0cea19cc050818b099a0cfc4a1825f07f204da01dc39b06310066006803b012a1f9c04e85eb0c0202140a88f67108e05bc09580190c3a0b1464480a723264b245c9854d22ae295a00cc03b013a054442386011ece04ac1f281a3010a17ac04a81cf02a600640558da5014e02cc05892c881671e5c7be91988163029c0a987e70a9a02c433d4019839e054c04e8601010a00ec0a888471ece04ac1f281a30bd602543f380170032234405388ad14ae34f44d781ed055219ea00cc03b013a05447b381cf02a618040428847025605bc1f286030bd602543f3801700321e5c8838d651122292c5228e5d1356010c1a886748033073c01d809d02a2211c0958601010a17ac0a992c90a9a19ec4d68a4f13ce39747b3816f0032020484f88650336081c04a87e7002e18ac19b80df110e20d46b28043252a1e9424340ab908e3d9c0b781c2813b02543f3803b002e329c04e80ab062a309c0a0814d028e1e1c40983db01661a5c1f280a7204e02d435e8e8d039d02d6a5286c68167005c653809d0156031c61340ab813a00ec00b8fcb0e2e0f64055879309a602cc555914c8167027400b8fcb07b21c5c055879309a6158c2a68ca7016a04ac3118085012a1f9c34b86c7058a029c813867701634ad445640ab8076027400b8fcb07b202ac5558c890b361e5c04a87e7039e1a5c0a986c71d16083a055c6230f2e027400b8fcb079e0c1c6538095007613e427a84fd0156322479180650536189405f8b2b016603444249523032e02c400d40d1860e02740958095001a0c640e787e702a623bc010808508b6292c5228e5d1356010c34e867505b61f42059c0171f960c1c91e8b2a81632aa465d40ab813a0f6401d80aa813b005c04a803b016202743bf83df05424abc31184f92575027600b803b012a02c47e580b3013a034431340bd817a337a068c4f9015a019205bc6250c4e13e4363409d802e329c01d8095016202d404280b31f960c1c1788717097e1f9c0068319017e2cac08181cf02a602dc068826904de1e24032857509f212e43118ca90a221a5c04e880726ca06ec16d8b651bbe2d9a04ec5c70a221f9c00b81071092027482d4107814e0c642fa81cf10ea22b452c8a571d163a344ee8949135e0a346ad863b0cea1c1c1a480f302b61dc2068c71707be1e4c67a80d0816b02d464940b7802e3f2c1838b5f0076040c0e7800d06322b1c05b936505b5040e66f88c1017b227c7b48f2a816f02140539027001a2fb400b8fcb060e1c5c04a87e700760c640e78ac70e9e3a345d688ad07ca212482d8a5707be20d469e826903761e940328bef09f232a2059c017007602540588fcb060e1c5c653800d016605e40bd80dd02e609b445380b715a6138c27a84fd0179039692483551f362eb205ec1cf010a1f9c0728807017a1a745738ac7178e303c60987a927c103960e781530fce029c37581ab0fca22b44eb8779072e22ca059c0170076025405880b309a61e2455586288167005c653803b012a02c438b8793016a017c7e5830715a618940b084e309ea1a5c7958177016602f405386eb03561f943bc822b2dad02f60e780850fce204c4038225243a0e9c05e40b3802e3f2c18381cf010a1c5c04a87e7001a)))) (q (q (q (ReplayFast.packedGroup 6 0xc641ba82fb046e303c5f688d700821fdc606870114a5010e0438017168a4c6c0088bb1001a232403a80a7087642fcace8a591cba380c0214087968a073c1118bdb1762003446480170756380c13b8d41181a38d460785b30f52292c77493c309c6021c06f8165012d021e00b931b178e380c60687a9181e00344648bb10b66292c77493c309ca1c049518d5d004202145498b632ee207d43038ec52ac62fb203ac44f168900ee177974a8067235c3fb4023868a00cc01d8a23004500ee5f68bc300764d94ba0403b868a00cc010800d002e00ec38882350eb6030c39b953b213e170461d403b97ea2fb45d68bc3151600344648021010a005c3d38bef094a48f446b81cf158e021c3d48ded149a3b1401d84eb1d8204cc09887f10c723882019c021010a0034464801717862fb401980111b1a55a413b81cf175a2d7c55d8cb7168100ce5f68bf300420d1400688c9030e2fd42ea8033175a01040e78ac70f3607a2020c00d002e235c1ad403397ea061c5f68bf30042021400b936508a62d045f78799007631a49a4843316be0dc4019403b993e073a019c45300662fcc5fa8bef0f322fb42ea8187151600344648021010a0bec6638219042e01041a980ed01de00ec28a8aef0aa6283c2da404197e62fd42298bef0f3212140c38a8b001a232401080851306261c6bf8a0f1d8208cc6718825269215441288b5f1bfa19fa01dc21704321c2407680ef0a2a01d473f85fb0aaa139448f8a0880672fd40c38bed15162fcc00688c90042021417d8017001e1b3c36981cf18d24d242198b5f06e2331c10c821704e613745149109130614540768352804700346eb880701fd00665b180051305005652c82ab1c55003600a8033039e13845d68bb1001a0eac0f1400d803201f4042801509c22eb42fa8bb5176e0a04006831900460bcc00b888511ae341c0534033802a006400b888d05ca0e9c6bd8d8d1dce07e430c40238046005c01988e909ee214c82d973e806700545d88b59175a008cb9b8011002e38cc1d0882c8047005400c801700462ee45db8b590082073c3cd8d650a0d008e00b802300822d7c5b18f512fb9008e011801900663bd410680b305ba0212019c223003237bc5ae89e92b19008e00c88df08be11ea00ac2230046028c0428a47002a1c7400c800d06322a1c5f08bdf17ae00ec0088041030e2f8c5ae8bdb0d020bcc019808a8077008c5eb8bdf00322f8454380a3010a291c00a8f070e3a003418c81cf08c600ec0c38be317b640b437680b100664a0476c808b1bda04fc5268a451346287c2a9855505fa0d341a38219142626aca0785468077006400a871d039e118c0118be101463c1c01d80a7091a22e437693ec8077073c0518a47001a0c64ab486ed1fce2d72019c5290046005438e863d0065008e04a802310ea02ac5e1803b1c6610ba055c095004609dc62840958032008c01a800d063209dc04a851912f6029c220870f04c2304204ac02304ee21d401d842f1c6634ea01dc02304ee00440e7800f0032005438e8463001a0c6400b844101ca3efc6b283fb2fdd008e01180150e3a006416e8085030e3c1c242800d0632186c01d8bf317da02540208b5f05e602ac5e18e231442287c50e8949141e031c33782328157010400b8333263602aa063c00d063200ec04a804116be0dbc17980150e3a2a2c00c8bf3006a0b740118085030e3c1c242801710ea347467d8cdd191a289c5c98b0f15de08cc2fd85fd0ce210bc03a88d7247a061421f819501de2d0204ac03b17da2a2c00c8bf3002a00d438e82dd0c36008c04281870c1a3c1c0e78087158e4a045258a4d148a327c09f8ded143e3ba4509953713564d0499081688077005401a871d00320b7430d8023010a061c3068f07001a0c6400b803b039e02541838d65030633ec0218143012f07fc08640958bea1c74242845b149629345228ee91cba10544a48ec1142654dc4d58da119ee4f0c9f18f7305e64c8433080970a8e2da201dc0150e3a006416e80850bea00d430d8023030e3c1c0068319075e010401d8c1116c60bcc4a489b1128e44245088a211306280ca9b851d20c20aec8e08f730192096201dc041002a1c7400c82dd010a17d430d8023030e00d43068f07090a003418c80171916192404a931b179a2d6c541803a812b010400b80ab06662cf2011c61b002a1c7400c95a700821abc006831906de0bcc16e8085030e00d4783801710ea1e645f98c4d00462f3421788d7066500ee179808a806b48846078bf1002e4c6c6a34015807621d400a842f006a38cc9e5803510ea00549bb842e806b025443a8015085e00840428019018e073c068803517e62fb45fa879b2502287c79280e1178500d643a8015085e00840428095018e073c0688019001a0c6400b8e0301c200d4521861b0bea34ec28c97ef05e619148848c1081c31d6c39d8d790a0607940ec8ad681a300640c3801721022fbc2318c0d183e322c0478bc926362d1a063c01711ae1f645f7923d011e2d1a04ac22317ba2f6c5eb80172bae1924b7c8b3e80770cac60d4015890a003400c88ab002a073c008807d008200ec00c8015001a0c6422081cf0022567452f890d14b2398403e861b1156409c0428187002e21d406382f3252e1ab41a4836f012a2fc45f78bf317da0cc410b87090c82380c5a08d21150a) (ReplayFast.packedGroup 6 0xbec4c44009806a005c004800f003e00342ec8028801b003400f80190012003c0508011004623943228b45076e5b5a011c01700123604007400d8212002400780a1002214a401c800d11be3c840118319011a0c14232822f0b4200c2006c0390212029c0068029803200ca006c0190012003c05080110a520034464861d096a00a4168831917ea2fb422585d51b8d00a600b8009001e08e469c401f801e4d24004401994460022007c0091446006401480090622073c008800f0076471401080090622073c05380a300220034464850d14ae5bd44418601001a0fd400f812d13e900ee00c802100120c440e780a7001a232485f8b63007622b2014c00900320c440e78021014e0044294800d119200a4a86958d0077143452b402980320024188800f039d006600c80110a52002443a8029085e4d94177402980320214008800d119200a418c803b039e3e1c8e2403b803200442948009002e3d441774029803200440048fcf1a16191445580328033021401480188073193400840298012003446488e511d2237c0e78b63181e2fb460980a7000a295c78f40198022002400b8bed20b65d22008c0190022575a00cc02900320644004403180120e4400b836503323aba00cc0110012288c00484e10446243a008c011003200a400b800910a600c4019c00903221de2018c4e1001100a611d800880332f0c008c011178e005c0048853074e002400b89771dce349cb6b4011801200441c881f9001200447e781430012005c6c693651c0622cc053401183fa002400688c9002e0c6400893651ea2416c05381cf11d2112c4588a57000a039c5ad82031165004600483a703f2050a004c01900122eb40f183ab001200440fc8ba8802300648ba800980760c6443a8009085e004401483ab03f2008c5f840298022006400688c9007621d4004842f00fa0f9c18c8435002e2d0469089a3000a073c46b833305dd004601d831900fa0dbc00688c90052398400c801100ea21d4004842f0042186c042843519e2005c72785f506a603cc0198b4902861d949bf81cf0d3a3ed4018813d129100ce00688c900760c6421a807d06de00a4730902510ea00242178021010a17d403a8cf1075600cc4a4874503f2025a019c03b0032397403a800d19e2005c3228e0312920eac0fc8bcb17921d0c6cb402990ea0024217800d003201f446483e70042021400880750076186c5258d17039e235c00b81c504ce27243f38319086a26948b080390bea0dbc24782d3132a396c09a90e119e200cc0208b4714de119c38089b1140600a2020c875001210bc006801900fa23241f38021010a292c68b844f039d00e62278b40801300ec18c800d119210d40088d6d00fa00ec18c801906de003446483e7086a00e402086d10dae00245a08d2119de026a004c0410012073c455902700321b6436b86d1007200ec18c800d119210d4730807d06de01d467883e712f20ca404c908b0212044c21091a917ae339c49b90db2ebd010601c803b063201f41b78075001a33c473088c9211603ac1f38979065202fc7ec810f14be0eac4868dfb035a048a01cc07d007200ec18c836f001a23241f38979086a398403a8cf1065202641928019010e266c52b8a5f121a19040208f4f0c1a1a1c2fb870520b9010601d831900fa0dbc00688c900320f9c4cd8a5f121a37ec0d689791cc201d4678908b01d60ca405f9210807300e400c801717de023c5a3931b01a900e601d8319001a23240208fd900722962020c8ab0012409c0e78041014500e601d831900fa0dbc03a800d19e23984924821312f200e446483e7086a3f640878a5f013a243402c403980760c6400c807d06de003446483e7086a01d467881fd1336296452b8a5f1cce25e4002890d0426073c24782d1013a3d3c01c8142813b1d6c00688c9075609140f98ef880fb01d45af8019002e5f7498d80ab16b50106008800d044e01f2019c021007600cc020409b81363ae201dc017007602c40598bd7013a191400c40b3803202cc32880b1002e0a8a059c63d003102c67a7803b80ea0064b16803b239502ae00c8075238900eeb168011003200ec51540878876425201dc00d11920bd4055962d002201d400c8017007648f47018087014e23bc089808520525c4452c8a5b1dd239747608db501621914b8581d1179102c63f78bad17861e9c5f78ce7172e434409981310d61021e01d80171c0648f4055962d068a004403a8019001a2324010808511ae073c007869d050a001475589f1143e292c08f8ee90e02558c6d087a91bda2f0c710833909d6175404386fc807758b401d40abac5a025e7ee80188087181c02540118022073c4bd80a704ee18dc03a8019001a23240078d0300863cc2045c005291901d600b808b2636575c04583a3002e157444380df1d7e08fc1848075012e0d0c0a8830b1eb202da04ac0210109022e00c824702aa00641238142810f06cc07c4075802e037c91e830907d2054496f404b80961a6c33b4019803201d2021c00514ad00660218011039e2fb400688c9072a0e8400c814880eb010c3b08248808701d45f680430c9a58b45e3407597da010c084800d046e31147308a5900ea56740534075808604240068bed188a260c0438075039d021e00688c9002e00148d08b631aca2f1a03ac00d119200840428bb10086)) (q (ReplayFast.packedGroup 6 0x95c099860709ba0a2c27285131251035e217809d087a10ec3d187a10e06028404f807505ea035c0b08993077a396c3b6866b27dd0586217809d087a057c05040d78876035c0afca571c75035e17a8993135e0ef472d80d704ae17ec303415d8e3a055406a879711b2056c03e8d3f1bce012471b415b8c1a00e2007c43d0602003a0aac099011e1e6401d414f8d36053a0a9c75d0e6d053e34f863880a739fc6648a031cba35f44d78a0f14421c8c3ba8ce315de43444118555240a073402940559b32397c78f4027804e20aa029c2a700a90146029805080030bdc000402190b6008208ac8db022905363318572810b1a4c042414b8d1a02120a4c68f0109051e0a68084828b1acc04241438d6e021209fc6bb010904f634280848277051404241398296021209bc6b5010904d635c8084825b15ac04241298ada0212092c5650109048e7358084820b1804042405d8f361fa42ea8821143e283c752809503b6017450e8d1d115a1b649b8810520c20e0c13f853525e9009e013815c80ab09ec38f405180a20152000c00102c5048694f841a81eb03d41d2401f803e02da03cc757029d00960128078823f036409d40699d1e01a208ec8e114d10466957860e82271d74bf841118ec60c5a016c02d007100fe189803e821f36a401d410da9ce01f2083d5df085d041632d809e807b00f428181e530c9040e5b7808706fa2ef2080c381011e016404c803b1ed65e1c67140039fb2000c52b4009801241e2024c009009103fe004833a81f300240db40f180121512038c00900e103be004842a80f7002403d40ed80121cfa073c0090c250396004916481c3002425540df80120b5206ac00914c5034600497c081970024bf940c980123c4a063c0090a1d030e004961081770024afb40b78012562a059c0092a6502c600491168157002455a40a780122ae2051c0091bc902860048c14813f0024552409d80122eea04dc00911e102660048c32812f00245c4408f801230e2046c00911d9021e0048c3e810700245e8407f80122fda03ec00917c901d60048b6c80d700245a7405f801221ca02cc009185500ee0048c2080730024624403196260ae410e40178012005c62440218ce619e40c793f6802f002455c8009005a008404280310072005c02c8485100e207c0158c15187e30845fb850f16da408438085f51126292c5288949121a191417a803b17a210f41c98763008e0eec8f9402d80122ae4016958a80b300240158c2a80770024242850f1126292c4bc8b6d18561c045528b890a8a0bcc73e894903ea07dc01d84dd036639d2020c5f527ad00ee0048b890bf617f42f7885b154a12142878b6d0a8a4e0c34381f503ee06d426e8e74803f00240118ab8802f00240188039100e0084042802b177630fc6108aaf17ee30ac2fa8701003e1e5c79180170012408430b93d6803f00240188039005630845dd8c2b0e0200840428bf70bea201c55788e1182a007c30b803b129a47c44d6864500662f442a685df2e0204843c882eb0025007e0048031007200ac6108bbb18561c04010808517ee17d40388807155e2e2461f9021269e007c42f8b6d0f1a0bcc2a6894d135a19ca01dc009006200e40158c21177630ac3808021010a2fdc2fa8807155e238430b894d135a00cc2a681210966433a01cc807069e23643de93331c7200ec20f80391a5100ee46c933300761ef41a78807004205f4213829905260ddca2987171ba251f201dc7bd11b20d3c403928711464a94485803987fe1634a1d401f900e4d3c42f845f200a34dc19e801f02da3c8a018c02b00122ae400480350062312201ac0092a2500ce0048021010a2fdc2fa8071187e408433940318f7600f2011c3930ec6011c1dd401b88c6116a00cc01908de0c344388021004601fc018836b066a0b0c1ed83e3017605bc00d403180460084041846f006a0e12011c30d004211bc011803310e200c40f7886b007600e46c8403b88de21c49ab8393253247cc3f3830d004200c4127801907ca182c01d815f0c3e2bac3279499169500ee0048c3f186652646104039801211bc438935707264a6429b91f3061a008404f8ddb006207bc0f0819f26ea20344794033a3fe00cc09c4023803211bc186887100420dac11091ff00460f4405d82650035008e186846f003221c41b283871ef20dac110803b045a4c3401194d9069600e4049403ba2563eac8334023801221c47bc830d08de0d941c9838706da00641d78345004202148f987e7101a004c0c0802308c6116c5258d6f10ee143c01d40239846008c616403b8012008404288ab187e30cc6108a6318562eec60a9021169e2244a4c81b5149a3c6450982b115de0de201cc5bb109d006600c800910e20c34237836507262ae200cc46f061a008400c80cb07b50066010830d08de00640198035858e12cc8f94033a3fe09d402f87cc803311bc1868021006209ac00c4031a9f600c200cc30d08de008404f937b003247cc29b800915723124ac5838f0232126441a88f280330024186802108de027c9bd8871034e004c5548101071e046400c958b0eaa407a018c3db07d60f8a014c2f90859008e00487e7187e21c41b2836b06da602200fc78f00d61e3200cc00911e6233a00bc8e108be102c1768f55195d00464078012801f00245528ba3186604d4098842c801b) (ReplayFast.packedGroup 6 0x28405a8115020e04dc36886970166023c097807505e601fc2fa92e512920204244843313ce10f473d80bc816b01840788163016a041c08680b3021e058c047812f00ea0bcc08980f100c204fc03282e7115602cc69480cb00ee00d40238163011e0db403f80710bda0204bed80e700c6056c7cb813c82b7219c38b814707c1044e0b680a0816703c40308d29019601dc01a836d022601940df815b114d0206097816300ea0bcc07c80e52076392a030c16300e2058c0b980f102de00d403b80610eba236c03f80810166039a040c5eb0bda35cc03e40639eb6606a030c16300b203c40b788db020e018c03080cb006a011c097807505e605dc24c82e1021a1c4404080f882ef03c40b7817300c6032c03b8035008e0db499b84ad114d05be0b781738d7a00e20b7c077114104f61348b07052e04f433e4161825a0a5a01ac1630069038e7d486ab1d05019e09880668083010403f4077819601dc0b0836d01e20bb405b80470ec64cdc14f824c819704bcb5680cb00e901de03b80b6816b34a4077407780ee025405a816302c203943ed80f1014204bc03a82f300fe01c42fa89b113b6038c01c88db008e03bc69492af093616547a68d7310c213647fa88d081c702542fa80470c7a01f407782311a5203ac2ca89d51e9902d60788077016a033e8cf8038816b058c0b08077015304bc047810f00ea0bcc043809501421e94522809500fe17d40518a2680ef041c2948163011e01d404f8161021e1e5c09780f106da0284061807701f2038c79780e5019e02a42f786d123b6392c6a98a5914ae296c02c81011cba26bc5078ec12a6e09ec05a40a98bd6011c3cb80a900fa04dc6b9862300ca138c173829f1fb6090c4fb821319f6364c02c40a98a52027c2f685f30be2016407b80a91afa283c9e187230fd607d41568e54819f0bcc4d88a27128e3f2450f8a5713ee284c4118e4b19061c8c40b87770fd6474c0fa85aa80ef03c40978161021e058c08380c3011e01d4644807700da04340b7813f019d05be05082f302db17bc3688ec900b1033e0df80cf00fe01c42f680e682cb44dc6be8d3d136218bc44893051f5217dc02b8323137613c43934163825e0dcc05540cf82763b7c0bf8123019e04a40424161825e02ac1b980a100b604bc055837306e201ac023875d0932003c086415d808e1d7424c803882b705ec7de401191c20bb49698edb00210556092814a82630ecc3b182ed059504be0158096821304ec04240fd820a443206dc0a701af1d74023849881ab04ac1f040d18ea21522065c37100d5020638480cb14b201c47b5406f8e2a3c52034c71309fa1cda026c575009a435202dc0830c8a01fa000c0a7006a056c03e800100761e5c281847d1945013612794a507b5012e179843d0032025a000c15b0001003e31e807e80031c7406a815500fa34fc38e80d500fa05743cb8001020a04dc00780438c4a041402280430c4501160a596830109010e8658f052e620522007c137114e041421780a1294a01fc6b9800f010500a603a809701e24caa007c09900b200241f993b2800f028404c807f27660162000c71d01aa01f404c815d02aa1e8c3d080a10f2e003c0218007005201bc1528013085e1b4404e8443116a295c4d7807d0096297c4868a0f14b225e421e80990e0601ac00080d726c2104c183935b1e560a44034400180d60a94009843d013a01f404c809f01a2042407e807500020db41b0807f044217d473d804c8053028421786d1013a110c45a8a57135e297c4868a0f14b239744bc843d00fa1c0c04f808100de01ac02d810900ea00041b680590052020c15f841701b6229a014ceb700fd00064bc87030002190410481d5128a1374014804482130c34209838880b701ac03e842f09d2035c9b08413060e4d6c02d92cc81af025c368809d013e01d40788f810002190426e81d480df0424053404b885e1b4422188b514ae283c4d78a59087a026404f86970d3e4d8410481d500ea251434f8703008a19a4647802980522522022c06f0ef6094c26e804b06362522003c0430e3a035403e800f087a02840ae842f0da2027404c87a30f421c0c04f8797008a154c4568a5914ae25e4507877b01ae1a5c34f88a726c208240ef83e500ea24d44b48259000e0bdc0e68327065a0dec06640d78132154c36888ad14ae26bc0af8672808b010c050815d085e1b4404e871d01aa02643d187a10f321e5c02c8f6b14be243406b86d11ed6295c4d7809f029a362452c8e5d0262106402289cf043a04bc33a815f8bea01fa0a6c1b3035e1d7a098c52d1b2d035e04e809f0d2e1a7c45381df03960f944b9828b088a06bc873404382ba0024217400f81420574217809d02be0574217809d08760ebc05086d10e3a035404c87a30f421c0c04f8797132626bc09880430ee6059400786970cda229c1f283c080870574217809d08760284368809f01321e843d18131116a296450789af13260ebc38e80d502aa1c0c3cb877b02c6095412b86970d3e010c02588a7039612fc09983b9076a0a2c06b81610b3e242c041814d040904c64d789930da21ffc400876d0ed604c434f81cb051604cc33d885b0789003e33a800f27dd059642d86710789058e3bd867304ae17ec02141318ffe20043b58677026604c43af41618f421e8c0ea81cb0e060ef41df877304aa))) (q (q (ReplayFast.packedGroup 6 0x67408c8365260612dc7fe87930b1a34a2033c5d509e1018e38887c3000e328c057404f9e56590a022c0771a52590a01ac105026e13d409480450c51007e09b801e802700d40a481390025007e003840d009e590c00f8122809f001c20688a72c860424094812d0f060c5414b9270809b016404b82f301fd01263678066808f047c0494043826a0552003c007007100fe3b48c89194a0f74095814128ce19ea00fc13b1dbd001e003801181b602da006c2f707dd001e0038011001a00fc00f8170807f00ac01d80590e0200b400380ab013a004421e83e705ea0254050809f011e01fc03885f5136225344a489471406287c4d68995196a45640219771007e10dc15b87f3042a02ec28d90d10c0d00fe38085f51362280c01f4043826610e201fc423007e1eac34881cb043a1cac28e8d96807f1c044a689ad1362287c5018fc90cc220ac0a786390af219ca006c02b00b200b400380ab013a0044050803b012a1834001803f011e01fc02c8097087a0bd402184350e020f9c04f85f525ce01ec55189b1001a11344d08975042e280c07a80f30c820ca46cb80cd12621caa01fc097005a000c01d8701087a027404a88d91bce012471b8d9d1e0605d403f80a7016e17d411e80eb001900760d98b9e8023001c83b801110c221a40a8801d007e02dc0268271009e029c02380631912590c9648fc3294a4edc08b4063807e105c0b580dd021653dc11e404f88de013c4238813033e08841b5404d816e14a40039077005a02ac306802b013a013403f404384c633141984011800e41dc01680ab0c1a02dc294802b013a00ec03f8011014e01640268cdf06be032c44f8f2b0d7a00fc13492090166025c02189831406018c20483db0fce02b44dc8d9680c702742198d0908e61ab47cb8a2501d61c5c069823c808700b405580cb19be227c79582692412025c17986bd20ee0d7c05980590e0242cc0f982bd008e010c20480bd10260344120830e8087011c68484731f2e02e40548042802314a483b80ab012a18341b6801126f60c34237938b03d603b4026c03b00b21c0404a85f5011e028404f80010132018c3f4851d0a360134514894712923f245018a1f196a284ca9b89e701c20aec9a08546809b026404780590fd20004380809f05e20bcc17b82f9012e0b8c1d8846f1366256c0268a03143e0384214821a809b35f45078fdb009a13c2021c2410a9100a63d58e1c800f076c003802d0052041401580f0805300b40158075013a001c21e83e708760bd4050803b016e01c403f9173212a296452b806b12f2264c05d812b01ce00b403a809d087a0f9c09b8043010a0524312812d01260d7405f819d0c2200a2003c1db000e464c0a881050bd62194016802b013a01d401d808919be4664138809b14ae1ef405189af25923e5c04b854d2bc619ec0958846811300b405b8529000e464c015803b00ea027404f810502a2072443485eb10ca1834000809901ca3e0404b805900123dac6838a5914ae0be47748a0f0eee1dd41278555044207c417181f313661cca003c1db005600ec0168075013a02dc03f8071000e03e42fa80c914ae26bc0518097061a022406accdf0d2e3cac44f867504d20352051c0a31f01032645891990866032418680ed9f5a0b22003c02b00e201fc01d802d00ea02741d780b700020264072800714b2295c4d78a0f01f617d4647894905f2041c2218445021a15542a980ec821b13b43ff8774820f00b403a800714b2026403f80fb0bea252417c809d191e297c4868a57141e3ba4000809f075e14a430680090eee1dd42aa833f05c625944d98ced240a1c9c18f831d091d03ee09b8089814e35cc31294a501ba022207cc13719be026c3de88a701ae5292078c09d00ea01fc01d843d05ea10ec073c0a325c9035e0928085002b005409c87e48197337c6b9835f294d01de35e810500ee010e082804281534c442df80a8816717949db80a990221e42044c8a50112229a03bc125008a01da044cd9d013501de082862480cf1b4c1454063a102027c050803b0132000402c87e900a500f60508f6d085d00d6096814a802b04ec06b9007028d000e1b680f1025e032c03b8163013e01d4179803505da01fc0088095020e028403880150c8a00e405b803d008e1d8c1d980fb2732019c087933700c6016410f88e7053a021c001843d011203e400080b3276500560b18071002202540838035025e01d41798077019603c405b88570dfe04c41d980591eb6341c3c78098802303c401a816300ee032c008808711ce019c05b401181e200d4176816300ee032c073843d002202dc3b18131076603ec02c884f1eb6087c38485e1013252ac044401182c601640658035002200e401e80b68023058c03a812f05e601fc2fa894914b2292c07380f1019601dc01a8011020e0bb404f836d021e02dc023876301f6093499b80a1054a07cc13c80151f524c149b880a881cf058c03f80f1019601dc0978075006a004408386dd0005004617688e1024e00443b180b681af04a438b878c816b11444028219098d02a60ef81d5039625a4145825d1f46296452b894909ba020610b81dc80c300149ff4035807200d406d8163010210bc03080a88167059452b408182c6018445580cb006a00e406b80c280c303c403b80611a52229c059810f02c6028c0b180f100ee) (ReplayFast.packedGroup 6 0x1d5c38887bb01d201bc034850500f20504b8a401f82be252200ec02b014200ec010809500a600c404787a5149e27cc5268ec114963ba452287a90d3a01d404f80390c1a007c04e80c7241a07d40138099002a00947ed8429156617f42fd82e3076224bc4d98049003a1bf42e98066804f023c02c87690142025402987a5148a26ac5268ec11496397477487a92786198403f80330c8a15e42618ceb2409007e015803b00ea00c404780210072016402987a9014202543d28a4b003e29144d58a4d14263b04774809f0c1a54dc6ae93c303ea009c04c805d02d1009e02980a1012a1e945258ee91aba07d472e8a4d1d821ea433093c32a6e1c042428a4513561a7404f860d0ed2009c03f80330bea36ec90284c3129202942bd40278baa00a42728026806300ac010801701ca028400b800100a601d404a869d002a0102010c02b00420182005c151061a00d4005806d24360f74032817d00260214094812d008d008601080550056014c063809d085e028403a803b013e01c403f80590e0200c452c8a5714be397469e890d2f8a00dc197828b0886201453c944a80631c0440f93711626374c15c803d006209cc63f81b112da292c52881f703ea0b6472e890d06d2125c28d8483029a00342fc86a927ad00fe0589172807b1ecc3da879716264dc4a5688ad0062053414587e7032600dc0718a510b9a243478d40378c5e4c147d481ca804300ac030802b00fe01c421780a1007600e403a8053013e183402c8701008a0ebc0108037013200249d9822914ae041469e8050806f0ebc2428037148a347445891990866054401f869d0bea4f5c179827c806f223c7ae8697008500861d78701090a014c04f80010042291468e88b1233210cc0a88037007e1aac2fa8e5904f9008602987b30f6a1e7c00083af0e02027c7d4819312c2008404b82f3016a097401e8a5914ae252434481f5010100f69b886e5043900867d4804b0f661ed41d7881f0c1a00f434e86450042224a01ec105007900de3cf83af103e12148cc8151007e191401b404580ea014c21e80450f3e1fe4026403780961b4434e87b30f6a4dc415c8419006e0a2c4f78188800f001c0814033800e00ca00cc007003101b60038a0a80c7001c08d4061800e030a02bc00729e50156003808c80a7001c0434051845231c438093051bea3ea434b81df039625a402786cb0dae1b640a5828b0a9a45b467082b51bfe2842027cf6b15e6295c90b91f6809b1c0400283f100c2280c52b81b11006387c3fa8fa103ea12c201bc6d11a3a22c44d587b30f6a1a7402b804b13960a2c7d1818d006e09f2010c209128a07543688701004227c45018a5710061fd445884192f9a0a2a010c9b70e0235f40108ed5136213c45cd84dc804326bc6bf8d7d00420c8418f920525b90116003870100ea021c04f843d05ea00141f88a0314ae200c3fa8fa104e601cc145893312d20114026889101be06c45258a4523de25244c8965f02b2603a026c3f105ea1ed40258fa90d56291422a8a891322056483d4045800e021c03a843d07e2027c022804b1122037c0d88a4b018207dc774812080971ed40de404587e20bd435580c508a9010e082800b007e0584042403f806a002ca55867d07ba09a418a80650252050c042403d806a002cb8a40378bf61a742ac8676806b05143df80d6805f212c8a0878c804b039400a8a26803f10040fb920c802b001c17a804a801704ec7918014800f002c0038d3f0071002e003802b0016007c21783990071007e01c800b005601fc03180db0132020c02c802b011e3d947bd80a0801700ac012800b00ee10ba005c02b0016026400080390c1a00ec02c807f003e1b7404c8001011e01643f788ab00761c0404f80a1007a357c579810100a6476c07b8d5314ae296c0e982af04f6146c4d78a0f1d82151a00fc60d005601fc04780a100e2357c71791db01ee295c160807a801700e4015808f00b21fbc45580250076027c003848501120284038800b115a296452d8ee91cba3b045878213003e1e5c644953702ae1c0402882b30e41007e00f803501b2041409b800720d2229c6948f29024a010c27f859d10be16ecbac400b805600e4050803b011214a404780590fde0094380807f0bea3c7c631805514b2295c52d82130a3a146c77489af1d8243444d8807f0bea001c038838d05e2002c03a841d2d7e405c027400b85e2183404f800705ea002c006843d03e6271c20684590496035401f88a6804b00ac01d80590e0201fc04f808f000e025c022800101321fa401b842f012a17d4036807500060bcc01291091a6626c44a38fc90c1a00bc28e851b1306284c21e868b2596111c4da9204804b00ac04b806d00ea0bcc00180950bea023c02c87e90e02001c03e804d2212251c42e8fc91406146c65a897f09de3dcc40b802506520f94077406d8056001c20e80ee806f00ac0478059008a02643f48001012e00ec03f809f000e121405080711c5e2bcc05a8d530202296410b827b1cba0b5c9f1896d12e21a2401b8d06808b00ac0038045019e10ba022c02b0076022404b805900fe023c003803900e2029c048806d00ea0bcc7658137003e0112044c02b00fe001c057807d0c7a028203dca0f0fd501de0038eb110e2236c23288cf18a6001c46d838d08ca3ac443888cf0b924eac409904306ba)) (q (ReplayFast.packedGroup 4 0xac029888f0f2e054a001c6970d3a03f2000c00101560014001802b013a02841bd806b02ba016a002c0050156005c04a80012102000c01580070036005400f8a4a800700040018005002e00641b688e108ca0bb46bb84bb00ae05d4031972105da238408e812710f2024a002c0a7016e05740158059016e00ec01c807100fe02842178075013e014c00080030a52001404e80c70222008c045843d0012026482293b28013002452b8d3d1be61a5c34e81050025002638080010006207c58994ad116236ac8cc828b04e610cc245800b006e1a742fa8a4b148a293c4a489ab13e6003433986fd0a9e07ea002c0390002000c3b1816680030014055802b012a014c050869d002e000404c801500b21c240204005807200ac00e807500b2028421780530012027402a8005087a01fc0108099000233e49d940218e221eec0138ca30052017a002c053000a295c01f400980b20284217809f00a600bc1d7807f00e2008404c800100124ecc3848a571a7a447c0128961009d0086010805f004d00967d482e9004900be02c80a100a610f40028a5700fe4ecc04c87110f76328c05b40278eae1eec0138069062900a618687570e221eec07480270e7200bc03780690a0a218410587e500ca3bf408f40278eae1eec6e1806f02a1009688f81928043) (ReplayFast.packedGroup 2 0x168039002200ac05080530006025402c8001000e023c03a803b0e021e945978a45063a01fc2fa8a26800700ac02c80a100020184001800f00f9000e000802b011e10bc3f780a100fe1914041802b085e01fc7158a571a7a029c281802b00a6000c23e8004800f00e4008801c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398879 : (runProg 6 (evenMask 217) (s2398879,get4 s2398879 0) p2398879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h84 h107 h112 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398879 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2821,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z875 84),Z3784,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1499,(R Z4134 u115 115),Z1499,Z1499⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z312 71),(R (R Z3099 u108 108) u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z3914,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1585,Z2306⟩,⟨⟨(R Z522 u107 107),Z3325,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1234 57),Z3985,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1731,(R u57 Z2490 57)⟩,⟨⟨Z686,Z3572,Z686,Z686⟩,⟨Z1394,Z4070,Z1394,Z1394⟩,(R u6 Z1920 6),Z2733⟩⟩,⟨⟨⟨Z35,(R (R Z2880 u52 52) u64 64),Z35,Z35⟩,⟨(R u84 Z926 84),Z3828,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1523,Z4150,Z1523,Z1523⟩,Z2161⟩,⟨⟨(R u1 Z379 1),(R (R Z3205 u122 122) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z3931,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1622,Z2335⟩,⟨⟨(R Z575 u108 108),Z3382,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1275,Z4001,Z1275,Z1275⟩,Z1773,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3614,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u84 Z1416 84),Z4086,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u7 Z1962 7),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2899,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z995 84),Z3866,(R u84 Z995 84),(R u84 Z995 84)⟩,⟨Z1541,Z4166,Z1541,Z1541⟩,(R u44 Z2226 44)⟩,⟨⟨Z424,Z3246,Z424,Z424⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1644 1),(R Z2376 u112 112)⟩,⟨⟨Z612,Z3443,Z612,Z612⟩,⟨(R Z1320 u122 122),(R Z4022 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1846 u108 108),Z2606⟩,⟨⟨(R Z787 u112 112),Z3651,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨(R Z1452 u61 61),Z4102,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z1999 71),Z2783⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3896,Z1032,Z1032⟩,Z1565,(R u44 Z2243 44)⟩,⟨⟨Z466,Z3299,Z466,Z466⟩,⟨(R u84 Z1194 84),(R Z3967 u115 115),(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1687,Z2398⟩,⟨⟨(R u6 Z648 6),Z3517,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1369,Z4054,Z1369,Z1369⟩,Z1883,(R u84 Z2691 84)⟩,⟨⟨(R u65 Z824 65),Z3722,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1479 u125 125),Z4118,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2049,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z882 84),Z3791,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1509,Z4138,Z1509,Z1509⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3103 u108 108),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z3918,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1592,Z2315⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R u121 Z1251 121),Z3989,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1742,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3578,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1404,Z4074,Z1404,Z1404⟩,(R u70 Z1935 70),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2884 u52 52) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z978 84),Z3835,(R u84 Z978 84),(R u84 Z978 84)⟩,⟨Z1529,(R Z4154 u115 115),Z1529,Z1529⟩,(R Z2168 u122 122)⟩,⟨⟨Z391,(R Z3210 u122 122),Z391,Z391⟩,⟨(R u7 Z1116 7),Z3935,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1626,Z2343⟩,⟨⟨(R Z579 u108 108),Z3388,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1292 u58 58),Z4009,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1799,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3619,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4090,Z1420,Z1420⟩,(R u7 Z1971 7),Z2764⟩⟩,⟨⟨⟨Z189,Z2905,Z189,Z189⟩,⟨(R u84 Z1001 84),Z3875,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1546,(R u44 Z2230 44)⟩,⟨⟨Z440,Z3256,Z440,Z440⟩,⟨(R u71 Z1153 71),Z3955,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1653 1),(R Z2381 u112 112)⟩,⟨⟨Z619,Z3460,Z619,Z619⟩,⟨Z1328,(R Z4026 u115 115),Z1328,Z1328⟩,(R Z1850 u108 108),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z792,Z3668,Z792,Z792⟩,⟨Z1456,Z4106,Z1456,Z1456⟩,(R u71 Z2004 71),Z2787⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2944 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z3900,Z1039,Z1039⟩,Z1570,Z2281⟩,⟨⟨Z473,Z3308,Z473,Z473⟩,⟨(R u84 Z1202 84),Z3971,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1701,Z2424⟩,⟨⟨Z656,Z3524,Z656,Z656⟩,⟨Z1373,Z4058,Z1373,Z1373⟩,Z1890,Z2700⟩,⟨⟨(R u65 Z832 65),Z3739,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1484,Z4122,Z1484,Z1484⟩,(R Z2063 u112 112),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3805,Z896,Z896⟩,⟨Z1513,(R Z4142 u112 112),Z1513,Z1513⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1610 u64 64),(R Z2326 u125 125)⟩,⟨⟨Z554,Z3352,Z554,Z554⟩,⟨(R u121 Z1258 121),Z3993,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z703 7),Z3589,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2888,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z985 84),Z3841,(R u84 Z985 84),(R u84 Z985 84)⟩,⟨Z1533,Z4158,Z1533,Z1533⟩,(R u44 Z2177 44)⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1124 7),Z3939,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1633,Z2351⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,⟨Z1298,Z4013,Z1298,Z1298⟩,(R Z1822 u52 52),Z2579⟩,⟨⟨Z751,Z3629,Z751,Z751⟩,⟨Z1429,(R Z4094 u112 112),Z1429,Z1429⟩,(R u7 Z1977 7),Z2768⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2909,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z3879,Z1013,Z1013⟩,Z1552,(R u44 Z2234 44)⟩,⟨⟨Z450,(R Z3260 u125 125),Z450,Z450⟩,⟨Z1163,(R Z3959 u107 107),Z1163,Z1163⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1344 u59 59),Z4030,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3690,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1462,Z4110,Z1462,Z1462⟩,Z2019,Z2792⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3038 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z3904,Z1048,Z1048⟩,Z1575,Z2294⟩,⟨⟨Z484,(R Z3315 u112 112),Z484,Z484⟩,⟨Z1216,Z3975,Z1216,Z1216⟩,Z1715,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u70 Z668 70),Z3547,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1378,Z4062,Z1378,Z1378⟩,(R Z1901 u69 69),Z2707⟩,⟨⟨Z840,Z3759,Z840,Z840⟩,⟨Z1488,(R (R Z4126 u107 107) u115 115),Z1488,Z1488⟩,(R u57 Z2072 57),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2855 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z3817,Z916,Z916⟩,⟨Z1518,(R Z4146 u112 112),Z1518,Z1518⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z370 1),(R (R Z3184 u58 58) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z3926,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1614,Z2330⟩,⟨⟨Z561,Z3375,Z561,Z561⟩,⟨Z1269,Z3997,Z1269,Z1269⟩,Z1754,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z717 71),Z3602,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u84 Z1412 84),(R Z4082 u112 112),(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u70 Z1950 70),Z2754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z990 84),Z3860,(R u84 Z990 84),(R u84 Z990 84)⟩,⟨Z1537,Z4162,Z1537,Z1537⟩,Z2185⟩,⟨⟨(R u65 Z411 65),Z3242,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1637,Z2363⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4018,Z1312,Z1312⟩,Z1837,(R Z2589 u122 122)⟩,⟨⟨Z766,Z3639,Z766,Z766⟩,⟨Z1445,Z4098,Z1445,Z1445⟩,(R u71 Z1991 71),Z2778⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2927 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),Z3883,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1561,(R u44 Z2239 44)⟩,⟨⟨Z457,Z3292,Z457,Z457⟩,⟨(R Z1186 u20 20),(R Z3963 u112 112),(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u65 Z1681 65),Z2392⟩,⟨⟨(R u6 Z638 6),Z3498,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),Z4050,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨(R u1 Z809 1),Z3710,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1471,Z4114,Z1471,Z1471⟩,Z2034,Z2797⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3083,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z3910,Z1057,Z1057⟩,Z1581,(R Z2301 u61 61)⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨(R u57 Z1226 57),Z3979,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1724,(R u44 Z2446 44)⟩,⟨⟨(R u70 Z676 70),Z3566,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1385,Z4066,Z1385,Z1385⟩,(R u6 Z1912 6),(R Z2725 u61 61)⟩,⟨⟨(R Z866 u20 20),Z3776,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1493,(R Z4130 u107 107),Z1493,Z1493⟩,(R u57 Z2080 57),Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,Z3786,Z876,Z876⟩,⟨Z1500,Z4135,Z1500,Z1500⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z313 71),(R Z3100 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z3915,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1586,Z2307⟩,⟨⟨(R Z524 u107 107),Z3327,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1235 57),Z3986,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1733,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3574,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1400 u20 20),(R Z4071 u115 115),(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u6 Z1923 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z929 84),Z3829,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1525,Z4151,Z1525,Z1525⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u1 Z383 1),(R (R Z3206 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z3932,Z1105,Z1105⟩,Z1623,Z2337⟩,⟨⟨(R Z576 u108 108),Z3384,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1280,(R Z4003 u115 115),Z1280,Z1280⟩,(R (R Z1796 u107 107) u115 115),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3615,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4087,Z1417,Z1417⟩,(R u7 Z1965 7),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2900,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z3868,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1543,Z4167,Z1543,Z1543⟩,(R u44 Z2227 44)⟩,⟨⟨Z431,Z3247,Z431,Z431⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1647 1),(R Z2377 u112 112)⟩,⟨⟨Z613,Z3445,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4023,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1847 u108 108),Z2607⟩,⟨⟨(R Z789 u112 112),Z3653,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨(R Z1453 u61 61),(R Z4103 u107 107),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2000 71),Z2784⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3897,Z1034,Z1034⟩,Z1566,Z2276⟩,⟨⟨Z468,Z3301,Z468,Z468⟩,⟨(R u84 Z1196 84),(R Z3968 u115 115),(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1693,Z2399⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1370,(R Z4055 u112 112),Z1370,Z1370⟩,Z1884,(R u84 Z2692 84)⟩,⟨⟨(R u65 Z826 65),Z3733,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1480 u125 125),Z4119,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2059 u112 112),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2836,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z884 84),Z3792,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1510,Z4139,Z1510,Z1510⟩,(R Z2112 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),(R Z3919 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1593,Z2317⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u121 Z1252 121),Z3990,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1743,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3579,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1405,Z4075,Z1405,Z1405⟩,(R u70 Z1938 70),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z981 84),Z3837,(R u84 Z981 84),(R u84 Z981 84)⟩,⟨Z1530,(R Z4155 u115 115),Z1530,Z1530⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3211,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z3936,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1627,Z2345⟩,⟨⟨Z580,Z3390,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4010,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1800,Z2570⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,⟨(R u84 Z1421 84),Z4091,(R u84 Z1421 84),(R u84 Z1421 84)⟩,(R u7 Z1973 7),Z2765⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2906,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1002 84),Z3876,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1547,(R u44 Z2231 44)⟩,⟨⟨Z442,Z3257,Z442,Z442⟩,⟨(R u71 Z1155 71),Z3956,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z622,Z3472,Z622,Z622⟩,⟨Z1330,Z4027,Z1330,Z1330⟩,(R Z1851 u108 108),(R Z2617 u52 52)⟩,⟨⟨(R u1 Z795 1),Z3670,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1457,(R Z4107 u115 115),Z1457,Z1457⟩,Z2005,Z2788⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3901,Z1041,Z1041⟩,Z1571,Z2283⟩,⟨⟨Z474,(R Z3311 u112 112),Z474,Z474⟩,⟨Z1204,Z3972,Z1204,Z1204⟩,Z1705,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u70 Z661 70),Z3525,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1374,Z4059,Z1374,Z1374⟩,Z1892,Z2703⟩,⟨⟨(R u65 Z834 65),Z3746,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1485,(R Z4123 u107 107),Z1485,Z1485⟩,Z2064,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3806,Z898,Z898⟩,⟨Z1514,(R Z4143 u112 112),Z1514,Z1514⟩,Z2124⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),(R Z3923 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1611 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z555,Z3353,Z555,Z555⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1747,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z706 7),Z3591,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u84 Z1409 84),Z4079,(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u70 Z1946 70),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z88,Z2889,Z88,Z88⟩,⟨(R u84 Z986 84),Z3854,(R u84 Z986 84),(R u84 Z986 84)⟩,⟨Z1534,Z4159,Z1534,Z1534⟩,(R u44 Z2179 44)⟩,⟨⟨(R u65 Z405 65),(R (R Z3235 u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z3941,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1634,Z2360⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨Z1301,Z4014,Z1301,Z1301⟩,Z1828,Z2583⟩,⟨⟨Z755,Z3632,Z755,Z755⟩,⟨Z1431,Z4095,Z1431,Z1431⟩,(R u7 Z1978 7),Z2770⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2910,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z3880,Z1017,Z1017⟩,Z1553,(R u44 Z2235 44)⟩,⟨⟨Z451,(R Z3261 u125 125),Z451,Z451⟩,⟨Z1172,(R Z3960 u107 107),Z1172,Z1172⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨(R Z631 u69 69),Z3491,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1345 u59 59),Z4031,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1866,Z2684⟩,⟨⟨(R u1 Z804 1),Z3696,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1465,Z4111,Z1465,Z1465⟩,Z2025,Z2793⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3050 u107 107) u115 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z3907,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,(R Z2297 u61 61)⟩,⟨⟨Z490,(R Z3316 u112 112),Z490,Z490⟩,⟨(R u57 Z1220 57),Z3976,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1720,Z2437⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1379,Z4063,Z1379,Z1379⟩,(R Z1904 u69 69),Z2710⟩,⟨⟨Z845,Z3762,Z845,Z845⟩,⟨Z1490,(R Z4127 u107 107),Z1490,Z1490⟩,(R u57 Z2074 57),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2857 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u20 20),Z3823,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1519,(R Z4147 u115 115),Z1519,Z1519⟩,Z2148⟩,⟨⟨(R u1 Z373 1),Z3198,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z3927 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1616,Z2331⟩,⟨⟨Z565,Z3376,Z565,Z565⟩,⟨Z1270,Z3998,Z1270,Z1270⟩,Z1760,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3610,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4083,Z1413,Z1413⟩,(R u70 Z1951 70),Z2755⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z991 84),Z3861,(R u84 Z991 84),(R u84 Z991 84)⟩,⟨Z1538,Z4163,Z1538,Z1538⟩,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z412 65),Z3243,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z3948,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1638,Z2365⟩,⟨⟨Z607,Z3427,Z607,Z607⟩,⟨(R Z1317 u122 122),Z4019,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1838,(R Z2591 u122 122)⟩,⟨⟨Z768,Z3641,Z768,Z768⟩,⟨Z1449,Z4099,Z1449,Z1449⟩,(R u71 Z1993 71),Z2780⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2928 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z3884,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1562,(R u44 Z2240 44)⟩,⟨⟨Z459,Z3294,Z459,Z459⟩,⟨(R u84 Z1190 84),(R Z3964 u112 112),(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u65 Z1682 65),Z2393⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1354,Z4051,Z1354,Z1354⟩,Z1879,(R u84 Z2688 84)⟩,⟨⟨(R u1 Z811 1),Z3718,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1476 u125 125),(R Z4115 u112 112),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2038,Z2800⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3085,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z3911,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1582,(R Z2302 u61 61)⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨(R u57 Z1229 57),Z3980,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1725,(R u44 Z2448 44)⟩,⟨⟨(R u70 Z677 70),Z3568,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,(R Z4067 u107 107),Z1387,Z1387⟩,(R u6 Z1914 6),(R Z2726 u61 61)⟩,⟨⟨(R Z868 u20 20),Z3778,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1494,(R Z4131 u107 107),Z1494,Z1494⟩,(R u57 Z2081 57),Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z3787,Z878,Z878⟩,⟨Z1505,Z4136,Z1505,Z1505⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3101 u108 108) u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z3916,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1587,Z2311⟩,⟨⟨(R Z525 u107 107),Z3328,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1246 121),Z3987,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3575,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1402,Z4072,Z1402,Z1402⟩,(R u6 Z1924 6),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2882 u52 52),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3830,Z935,Z935⟩,⟨Z1526,Z4152,Z1526,Z1526⟩,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R u1 Z385 1),(R (R Z3207 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z3933,Z1110,Z1110⟩,Z1624,Z2339⟩,⟨⟨(R Z577 u108 108),Z3385,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1286,Z4005,Z1286,Z1286⟩,(R (R Z1797 u107 107) u115 115),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3616,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u84 Z1418 84),Z4088,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u7 Z1967 7),Z2761⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2902,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),Z3873,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1544,(R u44 Z2228 44)⟩,⟨⟨Z433,Z3254,Z433,Z433⟩,⟨(R u71 Z1150 71),Z3953,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1649 1),(R Z2378 u112 112)⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨Z1322,(R Z4024 u112 112),Z1322,Z1322⟩,Z1848,Z2610⟩,⟨⟨(R Z790 u112 112),Z3661,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨(R Z1454 u61 61),Z4104,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u71 Z2002 71),Z2785⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2942 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3898,Z1035,Z1035⟩,Z1567,Z2278⟩,⟨⟨Z469,Z3303,Z469,Z469⟩,⟨Z1198,Z3969,Z1198,Z1198⟩,Z1696,Z2401⟩,⟨⟨(R u6 Z651 6),Z3521,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1371,Z4056,Z1371,Z1371⟩,Z1886,(R u84 Z2693 84)⟩,⟨⟨(R u65 Z828 65),Z3735,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1481,Z4120,Z1481,Z1481⟩,(R Z2061 u112 112),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z886 84),Z3801,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1511,(R Z4140 u112 112),Z1511,Z1511⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),(R Z3920 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1598,(R Z2323 u125 125)⟩,⟨⟨(R u44 Z543 44),Z3339,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1255 121),Z3991,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3582,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u84 Z1406 84),Z4076,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u70 Z1940 70),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z982 84),Z3839,(R u84 Z982 84),(R u84 Z982 84)⟩,⟨Z1531,(R Z4156 u115 115),Z1531,Z1531⟩,(R u44 Z2174 44)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3937,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1628,Z2346⟩,⟨⟨Z583,Z3403,Z583,Z583⟩,⟨(R Z1294 u58 58),Z4011,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u44 Z1804 44),Z2571⟩,⟨⟨Z739,Z3625,Z739,Z739⟩,⟨Z1424,(R Z4092 u107 107),Z1424,Z1424⟩,(R u7 Z1974 7),Z2766⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2907,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z1003 84),Z3877,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1549,(R u44 Z2232 44)⟩,⟨⟨Z443,(R Z3258 u125 125),Z443,Z443⟩,⟨(R u71 Z1156 71),Z3957,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1659 1),Z2383⟩,⟨⟨Z625,Z3479,Z625,Z625⟩,⟨Z1333,Z4028,Z1333,Z1333⟩,Z1852,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3682,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1459,Z4108,Z1459,Z1459⟩,Z2011,Z2790⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z3026 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z3902,Z1043,Z1043⟩,Z1572,Z2285⟩,⟨⟨Z477,(R Z3313 u112 112),Z477,Z477⟩,⟨(R u84 Z1207 84),Z3973,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1707,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4060,Z1375,Z1375⟩,Z1895,Z2704⟩,⟨⟨(R u65 Z835 65),Z3756,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1486,(R (R Z4124 u107 107) u112 112),Z1486,Z1486⟩,(R u57 Z2067 57),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2853 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z3809,Z911,Z911⟩,⟨Z1516,(R Z4144 u112 112),Z1516,Z1516⟩,(R u44 Z2128 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3182 u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),(R Z3924 u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1612 u64 64),(R Z2328 u125 125)⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u121 Z1261 121),(R Z3995 u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1749,(R u121 Z2523 121)⟩,⟨⟨Z709,Z3593,Z709,Z709⟩,⟨(R u84 Z1410 84),(R Z4080 u107 107),(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u70 Z1947 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2890,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z988 84),Z3858,(R u84 Z988 84),(R u84 Z988 84)⟩,⟨Z1535,Z4160,Z1535,Z1535⟩,Z2181⟩,⟨⟨(R u65 Z408 65),(R (R Z3236 u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1635,Z2361⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨Z1303,Z4016,Z1303,Z1303⟩,Z1829,Z2586⟩,⟨⟨Z758,Z3633,Z758,Z758⟩,⟨Z1436,(R Z4096 u115 115),Z1436,Z1436⟩,Z1979,Z2771⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2911,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z3881,Z1019,Z1019⟩,Z1555,(R u44 Z2236 44)⟩,⟨⟨Z453,(R Z3263 u125 125),Z453,Z453⟩,⟨Z1178,Z3961,Z1178,Z1178⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨(R Z632 u69 69),Z3495,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1346 u59 59),Z4048,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1869,Z2685⟩,⟨⟨(R u1 Z806 1),Z3701,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1466,Z4112,Z1466,Z1466⟩,Z2028,Z2794⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3052,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z3908,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1578,(R Z2299 u61 61)⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨(R u57 Z1223 57),Z3977,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1721,(R u44 Z2440 44)⟩,⟨⟨(R u70 Z673 70),Z3563,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1381,Z4064,Z1381,Z1381⟩,Z1905,(R Z2721 u61 61)⟩,⟨⟨Z854,Z3763,Z854,Z854⟩,⟨Z1491,(R Z4128 u107 107),Z1491,Z1491⟩,(R u57 Z2076 57),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2858 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z921 u20 20),Z3826,(R Z921 u20 20),(R Z921 u20 20)⟩,⟨Z1520,Z4148,Z1520,Z1520⟩,Z2150⟩,⟨⟨(R u1 Z376 1),Z3199,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),(R Z3928 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1617,Z2332⟩,⟨⟨Z567,Z3378,Z567,Z567⟩,⟨Z1271,(R Z3999 u112 112),Z1271,Z1271⟩,Z1763,Z2541⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,(R Z4084 u115 115),Z1414,Z1414⟩,Z1952,Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2897,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z992 84),Z3862,(R u84 Z992 84),(R u84 Z992 84)⟩,⟨Z1539,Z4164,Z1539,Z1539⟩,(R u44 Z2224 44)⟩,⟨⟨Z417,Z3244,Z417,Z417⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1639,Z2372⟩,⟨⟨Z609,Z3437,Z609,Z609⟩,⟨(R Z1318 u122 122),Z4020,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1841,(R Z2592 u122 122)⟩,⟨⟨Z771,Z3644,Z771,Z771⟩,⟨(R Z1450 u61 61),Z4100,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z1994 71),Z2781⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),Z3885,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1563,(R u44 Z2241 44)⟩,⟨⟨Z460,Z3295,Z460,Z460⟩,⟨Z1191,Z3965,Z1191,Z1191⟩,(R u65 Z1684 65),Z2394⟩,⟨⟨(R u6 Z642 6),Z3501,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4052,Z1365,Z1365⟩,Z1880,(R u84 Z2689 84)⟩,⟨⟨Z814,Z3719,Z814,Z814⟩,⟨(R Z1477 u125 125),Z4116,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2040,Z2801⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3087,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z3912,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1583,Z2303⟩,⟨⟨Z506,Z3321,Z506,Z506⟩,⟨(R u57 Z1231 57),Z3983,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1727,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3569,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4068,Z1388,Z1388⟩,(R u6 Z1915 6),Z2729⟩,⟨⟨(R u84 Z872 84),Z3780,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1496,(R Z4132 u112 112),Z1496,Z1496⟩,(R u57 Z2083 57),Z2819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2834,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3789,Z880,Z880⟩,⟨Z1508,Z4137,Z1508,Z1508⟩,(R u121 Z2107 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z3917,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1589,Z2313⟩,⟨⟨(R Z526 u107 107),Z3331,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1249 121),Z3988,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1741,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3577,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u84 Z1403 84),Z4073,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u6 Z1925 6),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z950 u115 115),Z3833,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1528,(R Z4153 u115 115),Z1528,Z1528⟩,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u1 Z386 1),(R (R Z3209 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z3934,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1625,Z2341⟩,⟨⟨(R Z578 u108 108),Z3386,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1291 u58 58),Z4007,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1798 u107 107) u115 115),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3617,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u84 Z1419 84),Z4089,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u7 Z1968 7),Z2762⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2903,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1000 84),Z3874,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1545,(R u44 Z2229 44)⟩,⟨⟨Z437,Z3255,Z437,Z437⟩,⟨(R u71 Z1152 71),Z3954,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1650 1),(R Z2379 u112 112)⟩,⟨⟨Z618,Z3454,Z618,Z618⟩,⟨Z1324,Z4025,Z1324,Z1324⟩,(R Z1849 u108 108),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z791 u112 112),Z3665,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1455,(R Z4105 u112 112),Z1455,Z1455⟩,(R u71 Z2003 71),Z2786⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z3899,Z1037,Z1037⟩,Z1569,Z2280⟩,⟨⟨Z472,Z3305,Z472,Z472⟩,⟨(R u84 Z1200 84),Z3970,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1699,Z2422⟩,⟨⟨(R u6 Z653 6),Z3522,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1372,(R Z4057 u115 115),Z1372,Z1372⟩,Z1889,(R Z2694 u115 115)⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1482,Z4121,Z1482,Z1482⟩,(R Z2062 u112 112),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3803,Z889,Z889⟩,⟨Z1512,(R (R Z4141 u112 112) u115 115),Z1512,Z1512⟩,(R u44 Z2119 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1609 u64 64),(R Z2325 u125 125)⟩,⟨⟨Z548,Z3341,Z548,Z548⟩,⟨(R u121 Z1257 121),Z3992,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1745,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3585,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u70 Z1941 70),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2887,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z984 84),Z3840,(R u84 Z984 84),(R u84 Z984 84)⟩,⟨Z1532,(R Z4157 u115 115),Z1532,Z1532⟩,(R u44 Z2175 44)⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1629,Z2348⟩,⟨⟨Z584,Z3412,Z584,Z584⟩,⟨(R Z1295 u58 58),Z4012,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u44 Z1810 44),Z2573⟩,⟨⟨Z749,Z3627,Z749,Z749⟩,⟨Z1428,Z4093,Z1428,Z1428⟩,(R u7 Z1976 7),Z2767⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2908,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,Z1550,(R u44 Z2233 44)⟩,⟨⟨Z448,(R Z3259 u125 125),Z448,Z448⟩,⟨Z1158,Z3958,Z1158,Z1158⟩,Z1661,Z2384⟩,⟨⟨(R Z627 u69 69),Z3481,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z4029,Z1339,Z1339⟩,Z1857,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z800 1),Z3689,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1460,Z4109,Z1460,Z1460⟩,Z2017,Z2791⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z3029 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z3903,Z1045,Z1045⟩,Z1573,Z2287⟩,⟨⟨Z480,(R Z3314 u112 112),Z480,Z480⟩,⟨Z1213,Z3974,Z1213,Z1213⟩,Z1710,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,Z4061,Z1376,Z1376⟩,(R Z1900 u69 69),Z2706⟩,⟨⟨(R u65 Z837 65),Z3758,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1487,(R Z4125 u107 107),Z1487,Z1487⟩,(R u57 Z2070 57),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2854 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3816,Z913,Z913⟩,⟨Z1517,(R Z4145 u112 112),Z1517,Z1517⟩,(R u44 Z2130 44)⟩,⟨⟨Z368,(R (R Z3183 u58 58) u61 61),Z368,Z368⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1613 u64 64),Z2329⟩,⟨⟨Z559,Z3373,Z559,Z559⟩,⟨Z1263,(R Z3996 u107 107),Z1263,Z1263⟩,Z1752,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z714 71),Z3596,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4081,Z1411,Z1411⟩,(R u70 Z1949 70),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z989 84),Z3859,(R u84 Z989 84),(R u84 Z989 84)⟩,⟨Z1536,Z4161,Z1536,Z1536⟩,Z2183⟩,⟨⟨(R u65 Z409 65),(R (R Z3237 u59 59) u61 61),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1636,Z2362⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z4017,Z1307,Z1307⟩,Z1832,(R Z2588 u122 122)⟩,⟨⟨Z760,Z3635,Z760,Z760⟩,⟨Z1440,Z4097,Z1440,Z1440⟩,(R u71 Z1988 71),Z2776⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2926 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z3882,Z1022,Z1022⟩,Z1560,(R u44 Z2237 44)⟩,⟨⟨Z454,Z3291,Z454,Z454⟩,⟨(R Z1184 u20 20),Z3962,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z633,Z3496,Z633,Z633⟩,⟨(R Z1347 u59 59),Z4049,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1874 u5 5),(R u84 Z2686 84)⟩,⟨⟨(R u1 Z808 1),Z3706,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1468,(R Z4113 u107 107),Z1468,Z1468⟩,Z2033,Z2796⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3909,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1579,(R Z2300 u61 61)⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨(R u57 Z1225 57),Z3978,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1722,Z2444⟩,⟨⟨(R u70 Z674 70),Z3564,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1382,Z4065,Z1382,Z1382⟩,(R u6 Z1909 6),(R Z2722 u61 61)⟩,⟨⟨Z863,Z3775,Z863,Z863⟩,⟨Z1492,(R Z4129 u107 107),Z1492,Z1492⟩,(R u57 Z2078 57),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z925 84),Z3827,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1522,Z4149,Z1522,Z1522⟩,Z2152⟩,⟨⟨(R u1 Z377 1),Z3200,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z3930,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1620,Z2333⟩,⟨⟨Z574,Z3380,Z574,Z574⟩,⟨Z1274,(R Z4000 u112 112),Z1274,Z1274⟩,Z1768,Z2548⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u84 Z1415 84),Z4085,(R u84 Z1415 84),(R u84 Z1415 84)⟩,Z1958,Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z993 84),Z3864,(R u84 Z993 84),(R u84 Z993 84)⟩,⟨Z1540,Z4165,Z1540,Z1540⟩,(R u44 Z2225 44)⟩,⟨⟨Z421,Z3245,Z421,Z421⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1640,Z2374⟩,⟨⟨Z610,Z3441,Z610,Z610⟩,⟨(R Z1319 u122 122),Z4021,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1844,(R Z2593 u122 122)⟩,⟨⟨Z777,Z3645,Z777,Z777⟩,⟨(R Z1451 u61 61),Z4101,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1997 71),Z2782⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z3886,Z1031,Z1031⟩,Z1564,(R u44 Z2242 44)⟩,⟨⟨Z463,Z3297,Z463,Z463⟩,⟨Z1193,Z3966,Z1193,Z1193⟩,(R u65 Z1685 65),Z2395⟩,⟨⟨(R u6 Z644 6),Z3505,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1368,(R Z4053 u107 107),Z1368,Z1368⟩,Z1881,Z2690⟩,⟨⟨(R u65 Z821 65),Z3721,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),(R Z4117 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2043,Z2802⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3096,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z3913,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1584,Z2304⟩,⟨⟨Z512,Z3323,Z512,Z512⟩,⟨(R u57 Z1232 57),Z3984,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1730,Z2488⟩,⟨⟨Z682,Z3570,Z682,Z682⟩,⟨Z1391,(R Z4069 u112 112),Z1391,Z1391⟩,(R u6 Z1918 6),Z2730⟩,⟨⟨(R u84 Z873 84),Z3783,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1497,Z4133,Z1497,Z1497⟩,Z2086,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398879 ok2398879)
