import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 17249050817) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 98967321215016) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 14967087313)) (node (node (lf 1433735) (lf 3424567) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023044291) (lf 132506789404841)) (node (node (lf 1253401) (lf 3342715) (lf 1253401) (lf 1253401)) (lf 170428463513638) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 8120885321) (lf 8892402629997261095088))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (lf 1450199766641705027) (lf 15772459235)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 16644784248) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 8855486620552901755048)) (node (node (lf 828750302635278472) (lf 10201636888) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953542185) (lf 114912858317001) (lf 110621361574202983892762670)) (node (node (lf 12953329821) (lf 17046757502) (lf 12953329821) (lf 12953329821)) (lf 106115557138605) (lf 120410684874907) (lf 140754200363192))) (node (node (node (lf 110512261243017) (lf 3162395) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 83418980732527781374738436) (lf 3277151) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 1071985919098699946)) (node (node (lf 981886983952621714) (lf 1785989) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 14430134467) (lf 140203773452463)) (node (node (lf 1351717) (lf 14362484822) (lf 1351717) (lf 1351717)) (lf 4362592303) (lf 121510733455517) (lf 139104127525053))) (node (node (node (lf 1286277) (lf 3408169) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 139650862661696) (lf 3020251173) (lf 3020251173)) (lf 8412670172896167501956) (lf 128108608643271)) (node (node (lf 1237015) (lf 3342703) (lf 1237015) (lf 1237015)) (lf 1387141674337476628) (lf 7315628109) (lf 132507057873101)) (node (node (lf 14832345237) (lf 1187975) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689390) (lf 14967070927) (lf 140203706269886)))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 116559507521576) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744801) (lf 14966988961)) (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 14631485526) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 136905372803301)) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (lf 170428463366166) (lf 14027448519) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 5704851481) (lf 1859795))) (node (node (node (lf 1613957) (lf 3178765) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 15235326147) (lf 15504007363)) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 1925227)) (node (node (lf 102815008792731) (lf 12080685108) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 132505178595529) (lf 132507192090799)) (node (node (lf 2617548835) (lf 11275477032) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 990912328639266970) (lf 1040491))) (node (node (node (lf 237585) (lf 3178785) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764072) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 55528894308389) (lf 15302008932) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 16980353237) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 125357748158536) (lf 4094009381) (lf 4094009381)) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 2080563219) (lf 3457393) (lf 2080563219) (lf 2080563219)) (lf 101716973740197) (lf 15906480331) (lf 130307900350637)) (node (node (lf 2214846491) (lf 11275395112) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 52232641372183) (lf 132507192074449)) (node (node (lf 8412526037914533249156) (lf 105563317338136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 17114587351) (lf 141304359002305)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 106115288670369) (lf 17248690337)) (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 136904835899561)) (node (node (lf 101715094462601) (lf 3473791) (lf 101715094462601) (lf 101715094462601)) (lf 3825639449) (lf 14966972619) (lf 69826572574823)) (node (node (lf 10625473221738958618640) (lf 15704580202) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187757) (lf 122610379350219) (lf 2039929))) (node (node (node (lf 319495) (lf 3293453) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 14161633475) (lf 8634112179769926238370)) (node (node (lf 12013756563) (lf 3211601) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 139653278580836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 12885991488) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 16174948557) (lf 140203907735759)) (node (node (lf 12013838499) (lf 12483436602) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 368645) (lf 3195173) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 1044961022799544484)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 62129856946225)) (node (node (lf 95119098552483) (lf 15704662122) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 139103053717709) (lf 141304358887647))) (node (node (node (lf 385041) (lf 3326257) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 14832738501) (lf 132507057823949)) (node (node (lf 4228112407) (lf 12483354682) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 122060220809414) (lf 132507057856689)) (node (node (lf 2751782947) (lf 14630977560) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568176) (lf 122610245099727) (lf 17249067249)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 139649252048936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 1153043565163184288)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 15302606948) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 132506789159081)) (node (node (lf 6789122479188201341064) (lf 1187845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120705081) (lf 16040845519) (lf 69826572574767)) (node (node (lf 10805829785) (lf 16644104312) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 121510733373595) (lf 140754200363192))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 195720318328868)) (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 14228168788) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 14698586323) (lf 131407411994799)) (node (node (lf 15235080355) (lf 13422960712) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 16980353243) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3211559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 7822338331541218279556) (lf 196819964190790)) (node (node (lf 7822122132367603810436) (lf 3539303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824083) (lf 6241787981) (lf 68726792429613)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 120960574963908) (lf 13577312605488510795824)) (node (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 69825364418639) (lf 140754603065566))) (node (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 14631469140) (lf 15906250925) (lf 15906250925)) (lf 127007486189767) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 1695823) (lf 139104127590605)) (node (node (lf 12819112095) (lf 13422878792) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 999917328870719638) (lf 141303419314353)) (node (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (lf 106115691421881) (lf 140202699612319) (lf 17249050873))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249018097) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 17248805085)) (node (node (lf 1695879) (lf 3473719) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 170428463513622) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 12819095703) (lf 1785863) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 5839069209) (lf 9445818464107209818288))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 117659824472116) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 15369789635)) (node (node (lf 10134659219) (lf 3391811) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 16913219708) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 9150634525732254580904)) (node (node (lf 828750302635262088) (lf 11274616837) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953542169) (lf 14027448525) (lf 132507192090855)) (node (node (lf 12953329817) (lf 10200743953) (lf 12953329817) (lf 12953329817)) (lf 106115557138589) (lf 999920078253867210) (lf 1040509))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 97926090784102505085681668) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607917) (lf 139653681234026) (lf 132504104607917) (lf 132504104607917)) (lf 129206375243971) (lf 1941613)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 55528357404707) (lf 1785873) (lf 55528357404707) (lf 55528357404707)) (lf 4362592287) (lf 139103053766861) (lf 140754468831452))) (node (node (node (lf 1417349) (lf 3424553) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 131407277777095)) (node (node (lf 1677910035) (lf 3375473) (lf 1677910035) (lf 1677910035)) (lf 1387139475112755220) (lf 14027432139) (lf 132507057873069)) (node (node (lf 14832607389) (lf 10200743943) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 1761367) (lf 132507192107217)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689374) (lf 17114587355) (lf 141304359002361)))) (node (node (node (node (lf 1204359) (lf 9482770506747171700928) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 117659019165736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557171361) (lf 17248805025)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 132506789388489)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 14966989007) (lf 62129856929895)) (node (node (lf 1318945) (lf 15435874311) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 8120868889) (lf 1859763))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 128654940913716) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 15504007331)) (node (node (lf 10403111059) (lf 3293511) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 7449976939)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 16174948559) (lf 140203907735783)) (node (node (lf 2885984291) (lf 12080021521) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 999919527894007962) (lf 1040443))) (node (node (node (lf 368657) (lf 3211553) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 138555109113976) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 6241394717) (lf 15704342533) (lf 6241394717) (lf 6241394717)) (lf 1116998273120764056) (lf 6241820693) (lf 9372026984762097385646)) (node (node (lf 55528894341157) (lf 15435874321) (lf 55528894341157) (lf 55528894341157)) (lf 8523341883) (lf 14832803997) (lf 1153060608667254972))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 1071984270166999238)) (node (node (lf 5838659603) (lf 3482023) (lf 5838659603) (lf 5838659603)) (lf 103915996995733) (lf 14027432133) (lf 139104127639757)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1540282755446259734) (lf 132507192074417)) (node (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1581121) (lf 14967038111) (lf 141304358969585)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 140752388325584)) (node (node (lf 663569) (lf 3277119) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 88520954912905) (lf 1105925) (lf 88520954912905) (lf 88520954912905)) (lf 8120639541) (lf 16040714443) (lf 62129856897103)) (node (node (lf 106113677910173) (lf 16107044871) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 122610379350171) (lf 25233924152))) (node (node (node (lf 581639) (lf 3326221) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 139650057355316) (lf 128104447385737) (lf 128104447385737)) (lf 15235375299) (lf 1876069)) (node (node (lf 14161240211) (lf 3244369) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 128658296356966) (lf 97318524526761) (lf 97318524526761)) (lf 1044945627757707400) (lf 131407411962059)) (node (node (lf 102815008776339) (lf 13422362629) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 16174948553) (lf 140203907735727)) (node (node (lf 15235063971) (lf 12885426193) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 1567303803253391388) (lf 8389501021))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 14631305280) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 1062975421309026468)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 1053962173398221003) (lf 68727060930637)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 121510330785941) (lf 62129856716849)) (node (node (lf 99517145063587) (lf 16107044881) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 139103053717661) (lf 141304358887615))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 1071983720075411622)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 15906480325) (lf 132507057823917)) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 122060220809366) (lf 141303419347153)) (node (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568160) (lf 140202699612375) (lf 141304358904001)))) (node (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 10920724715757726105608) (lf 102266661453876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933327044768) (lf 140752388227232)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 15436824678) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 136904835670185)) (node (node (lf 720660063086346376) (lf 1089553) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825541145) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 12953329823) (lf 16912449543) (lf 12953329823) (lf 12953329823)) (lf 139100906021045) (lf 122610245066955) (lf 17181909176))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 117660227125306) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 195719848296484)) (node (node (lf 29139004497941) (lf 3195229) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 14362001413) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 14295916739) (lf 140203773485263)) (node (node (lf 12013887651) (lf 14227767313) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 14832853149) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412634141899923931268) (lf 196819964190758)) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 837768498751226002) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 120960574963860) (lf 1657386792661942320)) (node (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 69825364418591) (lf 140754603065534))) (node (node (node (lf 1433745) (lf 3522869) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 963853893275631750) (lf 3539321) (lf 963853893275631750) (lf 963853893275631750)) (lf 846776247694688404) (lf 5436465223) (lf 139104127590573)) (node (node (lf 14966595743) (lf 14227767303) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 5839167561) (lf 132506789224625)) (node (node (lf 6912532515) (lf 136349643374616) (lf 6912532515) (lf 6912532515)) (lf 106115691421873) (lf 140202699579599) (lf 141304224751809))))) (node (node (node (node (node (lf 1204357) (lf 141303956250817) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744825) (lf 14967087265)) (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 7896134315035445444742) (lf 136904835915945)) (node (node (lf 3825410071) (lf 3416479) (lf 3825410071) (lf 3825410071)) (lf 170428060712982) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 1785991) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 8120885273) (lf 9445818464106941382832))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 14631206964) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 15369789603)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 17047437438) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 9150666052579047833768)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 132505178595533) (lf 140203907735787)) (node (node (lf 7084274890716363292816) (lf 10201735192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 999920078253867162) (lf 1024107))) (node (node (node (lf 7379382255801213173892) (lf 3244315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 130307766132933)) (node (node (lf 99516071190675) (lf 3342687) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 2214830107) (lf 15301910628) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 14698569923) (lf 9372026984762366017710)) (node (node (lf 55528894275619) (lf 1786001) (lf 55528894275619) (lf 55528894275619)) (lf 8523358271) (lf 139103053766813) (lf 140754468831420))) (node (node (node (lf 1679493) (lf 3457321) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 117661166649416) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 131407277777063)) (node (node (lf 2080579607) (lf 3408241) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608667668) (lf 13758980293) (lf 139104127639781)) (node (node (lf 8117414157133615939732) (lf 10201653272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 6376054855) (lf 132507192107185)) (node (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588751483038) (lf 14967070879) (lf 141304359002353)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 1035923583082487942) (lf 14631108648) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557105825) (lf 17248788689)) (node (node (lf 139273) (lf 3440955) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 132506789388457)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 4362543157) (lf 16040730831) (lf 69826572574827)) (node (node (lf 35736342749209) (lf 15436144742) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 8120770585) (lf 1728691))) (node (node (node (lf 73735) (lf 3244301) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 131953475846196) (lf 97318121808009) (lf 97318121808009)) (lf 14161600707) (lf 15772442819)) (node (node (lf 12013723795) (lf 3457353) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 136354743648356) (lf 62126769446957) (lf 62126769446957)) (lf 1044949476249747652) (lf 131407546245323)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 14027432137) (lf 132507192058063)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 1810525) (lf 876603))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 1062977070778040516)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497287824) (lf 139654620758136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314768067) (lf 68727060930661)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 1116998273120665752) (lf 5704818709) (lf 9372022478413690945710)) (node (node (lf 88253503491431971867082756) (lf 15436226662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 16980353229) (lf 2089087))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 5838725143) (lf 3539313) (lf 5838725143) (lf 5838725143)) (lf 99517816152213) (lf 14832771277) (lf 139104127639725)) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 122609976631447) (lf 141303419347177)) (node (node (lf 8412526040113757855876) (lf 116558433779736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356260913) (lf 17114587343) (lf 17249067257)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 31339370061863) (lf 136350717116456) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545776) (lf 122060556337312)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 5436416069) (lf 136905372803273)) (node (node (lf 101715631349909) (lf 1089543) (lf 101715631349909) (lf 101715631349909)) (lf 4362543145) (lf 14966972615) (lf 62129856897071)) (node (node (lf 10805829789) (lf 16107233392) (lf 10805829789) (lf 10805829789)) (lf 139101174472891) (lf 121510733439179) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 8338874188302428700867) (lf 59930162274341)) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 131956831289446) (lf 106114751783085) (lf 106114751783085)) (lf 1044949476249747592) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 8855378520966094717072) (lf 140203773485287)) (node (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 14832853205) (lf 8389369917))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 1679437) (lf 68727060930605)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 117112149942421) (lf 1657386792662171728)) (node (node (lf 125905424130211) (lf 16107315312) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 9298154428528259072156) (lf 141304358756543))) (node (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 132506789404901)) (node (node (lf 118208171532435) (lf 3424633) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571364) (lf 15906611405) (lf 139104396091597)) (node (node (lf 10805829787) (lf 12886007872) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 118211594469526) (lf 132507057660081)) (node (node (lf 3154452519) (lf 126454038577176) (lf 3154452519) (lf 3154452519)) (lf 11806208975238511067168) (lf 122610245099679) (lf 17249067201)))) (node (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 10920724719606218145800) (lf 105565196386356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602263833815416992) (lf 140752254009504)) (node (node (lf 1204243) (lf 3473729) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 15705260138) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 828750302635278484) (lf 1187973) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639529) (lf 1712209) (lf 69826438291535)) (node (node (lf 106113677893785) (lf 16912539772) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 122610245066907) (lf 16712007864))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 14631256122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 1603340847750348836)) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 131957099724906) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 14362386518) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 14295916691) (lf 140203773485231)) (node (node (lf 15235113123) (lf 14228267092) (lf 15235113123) (lf 15235113123)) (lf 4362592315) (lf 121510733455565) (lf 141304224653501))) (node (node (node (lf 1417361) (lf 3326247) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 196819494158374)) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 6241755205) (lf 132507057873125)) (node (node (lf 14832378013) (lf 17046741118) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 117112082825364) (lf 1657386792527724592)) (node (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 1576312102153994270) (lf 140754602934462))) (node (node (node (lf 1695889) (lf 3359031) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 118211393151171) (lf 136905372803303)) (node (node (lf 963857191877664902) (lf 3187075) (lf 963857191877664902) (lf 963857191877664902)) (lf 846777897163456660) (lf 6376005711) (lf 9298240007368016167116)) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 8120885333) (lf 9445818464107210014928)) (node (node (lf 6912598055) (lf 138548666662936) (lf 6912598055) (lf 6912598055)) (lf 106115691421857) (lf 140202699579551) (lf 17249050865))))) (node (node (node (node (node (lf 1335429) (lf 17249018049) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 17248805073)) (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 2214797333) (lf 3441021) (lf 2214797333) (lf 2214797333)) (lf 1396149973103722518) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 8120868937) (lf 9445818463007429755056))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 15772475619)) (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 126459138850916) (lf 35737416622121) (lf 35737416622121)) (lf 114912455598217) (lf 9150666052578913616040)) (node (node (lf 1270031589472165906) (lf 12080021509) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524279119913) (lf 14027448521) (lf 132507192090831)) (node (node (lf 1335331) (lf 11274616849) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 999920078253801626) (lf 1024059))) (node (node (node (lf 7379454313395251101828) (lf 3277083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 130307766132901)) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (node (lf 7084346957107568115856) (lf 138554572243056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 864792845361676440) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 14832804045) (lf 140754468700348))) (node (node (node (lf 1417373) (lf 3522857) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 14631370824) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (lf 103916265447603) (lf 14832738507) (lf 130307900350669)) (node (node (lf 1302559) (lf 11274616839) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 6376054807) (lf 141303419363561)) (node (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287591070) (lf 14967038159) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 125355600674856) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197728417) (lf 17248788641)) (node (node (lf 270353) (lf 3178813) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 136904835899593)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (lf 3825639465) (lf 13893198023) (lf 62129856929871)) (node (node (lf 35736342732825) (lf 15704342535) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 122610379350227) (lf 15168323762))) (node (node (node (lf 188423) (lf 3260685) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 136351522422836) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 15772442787)) (node (node (lf 14161207443) (lf 3178833) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 138553766936676) (lf 62126769446953) (lf 62126769446953)) (lf 936859236700815496) (lf 131407546245291)) (node (node (lf 120407060603027) (lf 12885426181) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 68725718556749) (lf 1702429936700964922))) (node (node (node (lf 237573) (lf 3178789) (lf 237573) (lf 237573)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 1062977070778040484)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827363070096) (lf 139654889193596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 6241361941) (lf 16107044869) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 51132995510293) (lf 1974385)) (node (node (lf 88255274378863047984037892) (lf 15704342545) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251527134608856825886) (lf 16980353181) (lf 1720444884026638398))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 131954818023496) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 1044962122311188646)) (node (node (lf 87421443301523) (lf 3252619) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 15906513101) (lf 139104396091621)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 122609976533143) (lf 132507057856721)) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 96716463925156082222497824) (lf 17114587295) (lf 141304358969537)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933595545760) (lf 140752388325536)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 4899512329) (lf 136905372803241)) (node (node (lf 101715631349897) (lf 1106053) (lf 101715631349897) (lf 101715631349897)) (lf 4362543129) (lf 16040714439) (lf 69826572574799)) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 121510733439131) (lf 17181909224))) (node (node (node (lf 1237127) (lf 3211535) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 109963645616186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 195720318328900)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 1044949476249731208) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 14227767301) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 14430150867) (lf 131407411994831)) (node (node (lf 12013854883) (lf 13422362641) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 14832853197) (lf 68726792364093))) (node (node (node (lf 630829) (lf 3162407) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 126456722931776) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 1892455)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824099) (lf 5436448837) (lf 68726792429645)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 118211393167559) (lf 136904835916005)) (node (node (lf 711652314142883974) (lf 3449251) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571348) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 10805829783) (lf 13422362631) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 122060220711062) (lf 141303419314385)) (node (node (lf 56628003282983) (lf 128653061865496) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 140202699612367) (lf 141304224751857)))) (node (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 10920724719606218129416) (lf 109963242962996) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 4765294659) (lf 15504023779)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 16107913328) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 9150666052579048063144)) (node (node (lf 828746454143238280) (lf 10200743941) (lf 828746454143238280) (lf 828746454143238280)) (lf 8120639513) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 10805813401) (lf 17046683655) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 122610245001371) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 130307766132963)) (node (node (lf 46732801187861) (lf 3162463) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 1062978719843958954)) (node (node (lf 981886983818403986) (lf 1785861) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 14698602707) (lf 140203773452495)) (node (node (lf 8338730055520019054755) (lf 14362001425) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956091) (lf 139103053766869) (lf 141304224522429))) (node (node (node (lf 1679505) (lf 3375401) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 138551351017536) (lf 3288703019) (lf 3288703019)) (lf 8412670172895966150788) (lf 1612349146650951718)) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387141674337476644) (lf 7315497029) (lf 139104396091627)) (node (node (lf 12684861589) (lf 1105937) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 990909030104334484) (lf 132507192107241)) (node (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 864796144299262110) (lf 14967070935) (lf 1153061708313116862))) (node (node (node (lf 1302663) (lf 3408183) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 132506789404873)) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228177943) (lf 7449747535) (lf 9298240007368016167084)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 5839167513) (lf 9445818464107210014896)) (node (node (lf 88859811084653856798556166) (lf 139648178307096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744829) (lf 9371950412022486253726) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c23b857698832df462089370b0e24cc5bd830b020a247c07080410242068c18c892e98832dec5be8105123e310449d85811266310c0208c45863a248a621c30b16fa041448f80e10242047c0d180d3125e0c944934c4181c214dc2b98b7b06162df4082891f0c1604740698313124d2dee5bd8c3f987a249a43ac875103a23cc3c94c3d96fa007c00e8c3b8f2623cc40e887505c52dee5be8105123e03845c8893b0afa160449b893301a62dec4a78c3d023e047402081a3187530f65be8105123e0cd419c8c3b925e2f6c4914b7b8ffa1fc45bd4c3996fa041448f8335067224bc4918bdb0f26253c479868b103a250c4648c1e986f11542b04c3583de0c02619c27b00d92f6e00f801b055e1e4c5bf821e96fb254c5ed830b16fa1e6a5edc953020a247c5be8bda98631c445f04bdb803e00743cb8c27124e0b8c43a881d0f3621841a18345125e2f6c4914c2f867a1e625becb7d12a530b6185879a98570c2c3ce4b438e4a2d0a5edc01f00362f6a5c8c0e1172130a648588c6984f0cf43cd4bdb97b6086a612c33d0f392ffe157821e97f32d6c46348939072237c4494be78a3a18625f0c4670cb12f0e310878e91830ccc5d348bf91fa22fa41ec2d1071e0bd240dc077103620f240bc839102e23042ee4bbd8f161aea5cbc1390b552e4649f8b758a7e2ffa4abc423090d0416073810101c2246400c893b020a254c2c58be1126e256c29b8bc30f561e8c3d4892b12ae24fc4a585bf027204c42ad80d715ce23d61cd87c8820b24ec08280e1172224bc5cb8b7510ea23d440e886117792e46070893b17ce251c5c88933020a040400f801b07d62df43cb8bf90d361a3c491894305fe086c6098c1e97f31e6c3cb869b17f20d1a611c13906dd1bc6378806c98430e943e34867904a219a431c8f710c523d65c888f512652f9e5c8893308f62f9c2ba4bf997c6248c00f801b03f22fe25c8c589172224da60fc021003e18ea60ec4550c99306e378878698331bd45fd4c178e22196260ac7110cb5304e5fe8860982317ec607c73f0fb1303623d866a973b1f6c5ce87dc98170a740454c098cfa1e5a603c4630cb130166008898911f223c1c64bbd803e006c3cd83411779300e19b879a9803241443a4bff8bbe15ca5bac01f003a2dd43cd4bfd920a23225fdc6f700d92fe610d830115d6217a5fbc5e90fb92fd634a879697e711ec2bb4bf188a215625f4c87d1216225a47ac79703de2d8c5f4481f903e23d2420c8fd10812fbe4848bed904e23c43c94beb91ea23dc44d4be9928e1a6c0fc892297cf14fc49f4be59136207c47a879297c71a6c5ca4be18b162eb449b4bdf830e0f9a5eec2d106d1210e47f884297b7007c00d81f9043e251c157867d129d2f66366863897af0b1420d4bd587360da25e9c7310a561e0a5e8c8f9179f2c8432d4bcd88ae01b25e5c87904362f264108864978f17c45e2c4cb0b552f0e3d18957127e14fc2dc8bc18bbe16925dfc6fb00d92ef610d892297771a141a0879897731cac3ed4bb78ba21f0a481c90512052ed6403879697672e2c4394bab90fa209c5d54bb1866e1e625d7caeb10e52eb629b85e90ae52dfe5bf88649757217c10d4ba98bea15e25d3c2c508392e96384866c974314e45d04ba3899a16aa5d0c5b50b4921ee412887a973f17ac0454b9d8bfa1ccc0454b9b874e01b25ccc7f90f352e5e3f787fb16f522de48288b6972b0cec3ce4b93919a21e25c8c5370ae6177c49f4b8f8b9215625c6c8f11717242c4844b8996b623c25c3c75b170b23d447b88e6970717cc2bc4b8188ca19625bfc8eb11f12df63f687f916f7256c3d189569113209c4444b7988f62daa5bbc455096d2dd619b82e3124d2dce33b879696e31b943e24b6f866e20143cc4b6d88f619ba454c8ef11512dae29b857496d31fd42f4861a96532ca443a4b678cfa2d96401879696c711ec341866f0f1215d25b0c37f05bd2d7e18781f905c62d7632e887316b7242c4684b5989e201b25abc43f0c752d563f6879a966f139c59b4b538a6e15ca5a8c6510c9e13cc22c4b458a2e2d125a7c7410a2e022a5a6c2570d812d2e10186850cdd2d26396808a968f1c8c3604b458542022a5a1c7eb0fb12d06274827300d92cfe0f781be967b09441b74b3b89d216a259cc30d055e07e40e4865b042e2344485885e966f13a43e14b358f1a0d6c2d24b338c561e3a598c6250f1d2cbe3988b2d8fca1f62595c8c9165324144794b2781da03ac58f4b258602196c591c883164323ac46b4b1f83f607f456fcadf00052c7634d8796963707043294b1987ba17f43f04b178a7a1e3a58ac369030e1692589c1390b492c461e98368961f23e4586c637119b20844664b0b81ce0c0a584c1f906012c1e27a86b8960b207443a82e09607189c3c74b018ca6193434881e495e3000c0e58af095ff170c0364afd873e2b9a57dc6bb0d8209fc274806c95f30a740df4837906e20ae02c8813902620aa57bc70b0cb52036406800295eb18b426686be95e7000c578c059101a23f44144aef86022bb64788aeb921621f2574c7e30fb52b9e37686eb00d92b9626585f70b452b8e168838f06d12b8623d857088e311c4263843495bf01dc40888ff106d2b7641b807695b710a421286b895b315042a1801695af080c3374ad5889e1572569c0d30ab92b4618983191439) (q (ReplayFast.packedGroup 6 0x3346012815f1831333e29c8aa2999b0094014855e9997057c2ad4ca386320c0a648cc9113b2328c46b4c91938a16e46484cc98fd61e5a663c2af0eb90bc617886509923277402d8c90919723dc46548d7938a16e446b4cc58fde1e6a661c805181133061f98be90605325e35b85aa91af016c46b89d913ba324604d80970c361fb464b48d791ae27025f6c71b117122863d189dc90fb2fb443e48879142221a62cc6b706dd2746058813a92171b941b248eb8d9a313246bccbf13ba271429f805b1982235c4e6857108f626e447587930b0e32444de48eb8a7e15c424088f1121621f43d289d10c4e23ac1898c59135923ae3d289d101c223ac64b4c59923a258462c878e91d71cd466148d79982038465f89dd138a14fc02d85710f462784475879311e2235c485870910fa330e3f083bb060523ae02d809b012e0c644da87f50c35235e23188f911d6235c32c4cc1938a14fc02d8572997f16e44e24cbd8fca1cac3ec4cbb840619b265cc6770cd923a647588e8996f1fe430d4cb585aa1e3a659c7fd0c3532c6377809b01321fdc3448786995f14dc2b84cad8c3e078433d865099571b1431c4ca986062c9c1804ca78a6e2b82652c013027231ba1b2c78d099a2bd41b285aa994727142da8ca18afa26f264fc6cd0c6d32761928792993714e43c74b77813602545bb405b901e016a64cc6970f2d016e02d89dd192f1e8c4f04c959216238a649c74b0d71324604b809506160c4c18f89ad134a323e069812280b7172402d4c8d8e16196263cc46318f1321605b8c8499170eec3ab87090fb5322606682fa990f0d24069834c990b10dc2ae4c8380be1e3a625c1c90c7130a6614887c96af19dc3a549b18d8618da46ac0bd05c522e60fc865a80b7312c02d488191ee2202442c8f711a918c60e482df17262d5a2a6c2e30a9a18ea2b5c6270d71017e00880130c61017630f878e80b726f44e08c83137a025402e809700b604844d2857f1381016e02e89c1137a025c04a805b123a180c2b5857f134a046c06e80130f2e26f44e0809b012a01f44b0805f123a221422f857b13721a0c24684ae910b1a3c2bd89b88ad70cf42b54823855e087202ec9bd1382320c4de85d70c06270402e856b8afe269202ec0e1137a270404d8097012a01e44b0805f123a03fc0088013014602ac056812306160d141a189a9136a01744428823117215ac2bd8463137212d4347845f095d017603d805d060a0c0c0fc83bb078a0ef44e689e113621f6c1b7873504b5320e2be89d899031e6c1fc807b00f20e6c1ef4c7f855e1d5a63ec37105bd31ee0d9878e98f31c2432c4c778b7e168a63acb2b0c7131ce2dc87c698e31c043e44c6f89a216aa636c7e50f89227e3f287c2904b209444f4c6b88ce1972634c71b0cb5319e0738c65877a0c0a631c7fd0f8531863fe87ca98bf1b0c3e44c5d83f2197262dcaed0605316616982d5002d1b2e3658c57888218da62ac6c50c6d204647f8810906f20dc03b4c5384d2098c1fb4c5186e60fca627c32506e60b7a414c82900b1313621f8636901f178c4e2480d901e2032625c5df138930fe05e82e0978f14fc5e343b3884a139422f43b18766019c1d84c3d8a7216925dbc7ff18762e6c37a8bb698771f1c3e285d31831306e2988c1a987302b407b4b9b87522e6a5edc4ef09d619325cfc72f040e19b25becb7d1723173437c87c296fb2efc5a44b7b8342173c30b4b498f861f142e78b9a95ff2cdc2674ad989ea01b42e78704929f13c422c493389e2117a497c72f0f09249e04b809b0c35248e01b803b0af22602489c8650df21bec489491f8c3e194248cc8650dee1bd4489c82700da24261d487c690cb1f0c3e283a7104f171457f45298e6214a43c2481d867e0bfe0d18120820b2df440e892305fe0c9c082892690430e9417b456788f219aa17fcc3f020b0bfc4978105123e0cd45c8893b16fa03842be89370346310a17fcb7d05fe24cc61d80191226246440e82ff008e24cc4918b7d065a041448f80e10b0e24dc29b8573187a249c069855b0c0a046a17fcb7d05fe249c40e8923065a30f217fcb7d0ace24ec17f881d12460cb45bd8105123e03842be893718860664413832d1232244c00f801b17b61e4c4a788f90cfe14cc4108865043e0a943c2872f1691209e40e892316fa312c4a3456796fa2074491832d01c224644898019189a251c23d85750aee1e2456c85e70bd62f6c045894f0e5e081c33f866c85ff2df440e8923065a2e7c49d8c4b128e159c5bd801f00362f6c61c8793129e23c447c8533104e208448488650436087c17f82a50f0a1c2439587cf12b52e7e5be881d12460cb40708919122631344a3847b0aea15dc3c48bdb187219ac5cf894e989b2df440e89231897007c00d81f9043621944108c4591f21e4a5cfc72f0e5a2e7a5d3c1a3174d310e069811c903b20744998b7d172230ee2c0893a97f7057427a8bfa903b2e4449d8b7d188a041448f8041103a249c5be801f003a310c61d481d96fa207449d8105123e0ce402080e1023e034c622c57d126d232615f8240903b2df4082891f01c2010419c811f018a04840cc81a3125e31143498943183e232440e88f318930c643c94c45988a12d43048576988b2464489801908ee11cc045801703a63106100823c915b23ac4564b7b96f62df46208c44988f) (ReplayFast.packedGroup 6 0x1ae44c0870697d3194c4bec1af12f92d860e48b6096fb16442e0898100d92686066899d85f20bdc13d81e6933314e426684c50b22116c2ac49958d061e724c8c321131b072416f4989877a0c541f84985899a10d24c0c6b904e61b024bec26f03c925e61de831503f20c044bacbe907e125b64008b7c802f254400b4969927a25b24b2c93912d12586498896492b325644b0495f92aa257a482c95d120924064a6890091ff24d447f48fd925223f2477c92111dd237e4a488de9187251446148bb924a22ea455c92d1155228e4a088a2811724740454895923a2252445c91b111500d60118034805724540154971804e34ba48bc28f1ae5011e01180468087008c021404580460112045c9170115003e007808a801b0034045400b8016022a00bc995002d25b64c0801692d325f400b496592ea005a4b0c99d002d257e4cc8016920b268400b49019322005a47fc979002d23f64b6801691df259400b48df931a005a461c989002d22ee4b48016915725c400b48a3930a005a44ac961002d222e4af80168103020400b407f80fe005a01dc03b002d00e601c8016806b00d400b402b8056005a041c083002d00de01b801680b3225402c4871912a21c242ec89510b901de46180768007230c0014869918622aa417c8df105d206646f8818902b23bc40a485391de214a42bc8ff1175214647f8850907f23fc41f483b91fa21a241cc8fd10ad108648284209067241444547af92021eba210c8a3084101de41d8076905f20e403b405990660162416c82d00b120664178058800720640014815902a000a5a6c62f16990f3e38883ce964f00bc5934b1f80622c7a5fdc09717f5320e0588c82994b151c65249198ffe24626bdc70b17c135e61a2879e87c719e41f14bd5868a34aa5cfc2d117a92dee3158b9e969f20045bd4b4780762d3a0c8c627168d03060478190803b007406042b181220ac20e6c01f0399073e00f81ce83ff00c40ff446f806611ba221c0210885147e049851e969718ac5a54d778d1e1e72697c26f1a5d34ce3fd8d329aeb0cdc41e4d73813235ca68dc3331a35255e01d8956929f00a44a74933805224ca61cc0371871123601d848c890b00ec242448980761222245c03b0915121e01d848688bb00a422e4047806a011a29ac09b0a69035e01280d681b7009406d40d9804a036206ec02501b90b2604c82c8858f026416342cd81320b32167c099059d069604b81a4808700d40214045806a01125a2c03b168903de01b80f681f300dc07c40fd806e03f207dc03701f5083601c820c841300e410440ff806e03fa22cc02908b1037e01280de8597026416541ed804e07b2105c0390415083e01c820e88bf00a422f445b8052116a230c02908c107ae01381ea83cf009c0f341e9804e07a20f2c02703c9334e2728cd2876700a41d94d7384da0b2a6b8c06b077135be26585a29adb132c35f4d6b8a4212ba64ac805192935a61ca8c729acf120c3394d65834618726b1c6df0f89358628c850b0f09357e3bf850d0f0d34fe69f8a629abb1ea453f4d5b8996189c39b86b89ab31a143ce4d57808212d26aac4cb0a35354e29f85709aa30c445854d4f88f612b247bc041024521de47b88769a9b06041b44d4b8a6218625fdc7c517f61f1a6a4c6e10dc601b26a3cae70f8935161278366906b20d403b4d4384e6096a6a0c4f10ca50e2e146828b060102ee05d838b05c1205e40b80769063016446188309a7f160453b4d3d82c2185269dc77f09de1e1269cc6910f39341616286991a092046408800290df118c2bb481385620164409886e977b2ef41b34d3786e20d9a69ac0b705c1229647f88a49a670e543e24d318d8a29fa697c1af03d534b60db81b506cd34ae02081209a5309bc1b34d278e6a1f82692c1fb0cb5348e6848a86912714b430a43cf8e261c5403b8893079d348612b83669a3f0b441b34d1d89de12ba68dc1e11079346623985709a2f17cc3f04d158a7e1e3a689c3131441341e2318d069a23066c09b81889a1f010440e4d0d8b02298a685ca770b0a27b2684c7a31509341e28e84ae992b1a5c3cc48d1992a23423cfc69b0f3d341640485330f09340e1b7836702aa2bea37fc6c30eb91bc637986f08dfb1bf403586fe990702cc64148a791fa229a680c06900ce1c0267fc5390b7e1f1c61e8cfd8b4609fc0aa8b3700d90f8e30f84790cdd0f861f1808507c133ee14d825a99f3174c2e8806c99ef17342e7806c99eb01a403583ae99df0be417a815f01b12d465a889238052194246bc923130a235a674c315173b0ef418048d799d2235c3f58b9d0fd633bc3998cf38bd21f62677c8d719d233b43f58bf5011617f40c18cef0a82121c2bb4cf183aa193a677c5fd19c7060c2b9492399d2235c3f585630be614fc3ee87d91686248c399808b02fe060c2d285ab0af2170c6714ced8fd63022605c039181533ae39983db0fb533a62fd8b2e99cf0aec399878499cb0094014855c99c710ac2684ce18d121e5a66ec985011532c63448654990314dc2ad48d78fd6158c04c809b11ae32c444f87c713921b0c1b88cdd0fb61e1434b89a9190226b466fc30f19b132062b188d719021f1a66ec7eb0ebe1e5a66dc30d19b3072466a8c4a886316942d3843109a1335e609821a906b23f441a4cd597260b7a669c42509a12fe632c8bf90c6d))) (q (ReplayFast.packedGroup 6 0x160c4ff4f258afe27fa791c53309693c86211848c9e3f14cc30e4f1d82aa0ee278dc303160b2c1443f4f1986d209c41b743cf989633640fc88c7070a2d6c575865b060a0c040b883ce9e2f0de44bc4f158eaa3c4e5c287929e232d6c32d4f0f82ea1852786cbdd06da0a646a14f0b83c2193a784c1c91dfd3c1e3c48edb0c6d3c1638686371e0731fc780cbfd11c93bfe4658638933314e475c85b51cc216944cc85a89d8317243e187c704fe3b0403684ef0c2618742058efd82f60692760c15b02be3b02578c1c515e138263138e089df723443ab4ef9866a20f277bc73f0fc13bd63f78de69de705f407b4ef18c5218ac4804bcd8ab615740b18bcc9ddf191c32484f69b7b1e2c6de4eed88a239f2775c00d001e00da774c1a302453b9e2c48a709c2b0c9c70a4ee58e4619b2771c02500521582770c5750a2a255a76fc58d0b062a4a76ec58d14c53b6e21b8558938b0e9c3e189418b7227144a08cf69db314c430e4ed78146035a76ac0b710e93b4e16187829c4b177c7124ed18b9216d4551426196520b820d5c1ab04c20912767c0b910293b3640386129d97201c6f34ec98d9a1d72763c0b71d713b1636687549d871e4c5504c3f864630fa760c7f90b92158430e86170a1613ac3cb84a50a693afe640855d0b8e3af624e8ebb8846116a75cc5390b6a156a75bc5b912813ad62e787c6995707246554eb3900e2dca750c8071bf1378e6f185cf1d413ac62f585e71c393abe2be8a089d5b072410d4e75812639d2755c58714f12efe37c8bbe9d5310fc62a4ea7851607244e34de98b02299a686c5491d4a37a2493c57d1a19016e02d89269d4b009401489390b92158202dc0970136016c30e4ea38b923202712c5b91c493a866f18d47074e33da74fc5c90f8d3a762be8a809d3716e42ef86169d33147c02c88b49cbf187c72f4e978b162a0274ac4c50a693a4e193832114b93a462be8a4e9d1f0dcc6ff4e8d9bb22a62745c5b50a723912744cddf0f253a1e33e879c83e707cc32d4e858ab23a0e21284e508b53a06730855e9cab19e472a4e7f8b7e15626a0c6211a8239fa71ac1c11c6939fe31086530c9e1d9c3458adb08b139f629b85589cf703442ad4e639cc6030273cc4e50b5139de32786530d1e116273ac0910eb539ce33b879c9bef0dcc6fb4e7188c610d26d5cdab0b5139be6408e61187939b628784d09ccb39942d14e6b8ca625f435f4e698cea187c377864e90fb038443e83029ccf18bc3c74e65830216a2731c82f109939860a980a501ad397e33c8c0c9cbb1b943e44e5b8dca194a72cc8f91642197a577c1f915de1e4a72bc9ad0016003c00688fc9cab187c60e4e5388aa247a728c5370ab922f62d98819117921d643a82e09c9f003445d4e4d801a257a725c6210ca5392629c855a9c8f189c3364e4588aa1562721c44f0ab138362df87c30f8e14e47068cfc9c83110441b4e3f8f8e1f1437d88269c7b18843274e3b836a096271cc3bd14c138de23d857485170234048821e850f0a1c14582169c6b10dc3294e33887e18f2718c9450dca1bbc4a6870d12a138be555870d155138b652c870d14b538ae2e289089c5302f4713cde71241389629f8cfc9c4718bc12686ba86fb0df4710c0bf05c1387e0bd84189c3b003c00580389c3700fc10e4e018ca219340d68e009c33188437486529c2f187c33a864e9c2b0724709c87505bd38460e4863c9c1b0ea45cd8b3709e616a4706855e99fb1f1c3e18cfd0b492d266f185c30b8a2d22707c51119a533fe2df87c70f8609fc29c8ccd19fe382c0af806d166e16a4706c0a51b55382e29c85bf0ab53826391866a86f70c9c1bd4baf975e3762703c463182d38164e5898b106d32160e48bfd180218ec64282e29c0719443268e0184fa07926ffc2af07e10dee1bd8dfd838e0b7a57fc6e515fe33e43e14dfb855e1d6a57fc6fb0c421f1413d82710ca61aec35f844f0a262bfa6fcc68f0f2d37de157832107e137d61a187a09be70f2c1814df18a2e12126f7c61f0cee19aa6f6c61f0c9937ae34187969bd3378c2e985d116932b9c5a44cdd938a33724bcc2af12f1379e1a1879a9bcb1eac5524de38f861f1c1d48ae69bc32cdc21a84f309e21f0a5e7c1f9179d377e6ef832d064a28026efca05064e28726eec7931bb70c741898a009bb30dcc4c84dd78f5628f26eac2490d79374e2858515096937461de837907e1373e12b8d029b9b03541d182f693c70c7c18e89e29b97060409e4dc98de201b46e3c4570ca5371614d829f037d370e10386729b83352435c4dbf811214446dec6c1130209626ddc7a70f4a290a6dcc5150a2210d26dbc03b006e15d26dac18501f936ce28a848c9b631e9454e4daf810e145407b85749b5336a46d6cac30d922ac26d5c181027536a631b8ab09b4f18dc4614d8b9b162af43648aaa9247009c4914da59432317455d4da3804e009417c4da18c5e367e169878e9b3b1d9c3b686b89b371e9c6ccc7a31495365e29d862d0f1d03e60c280f89b2b11442574d93830a03fa6c8c6290cd5363e169878f03660bd2023c095008d363618a831713c5362e36386cd1551362607389f09b0f15740b08558962f0b5458b4b7d80b616f45be4d858f4e28f26c1c26d0d753606212844b1a5d268600882d5134135fe034813a9afb009c01282fc9ae700ec01c86729a5f) (q (ReplayFast.packedGroup 6 0x35f601180271af93d2e0048007000a0b9c4af87930012001c00282e70626257a660c009000e00145cc88fd126233041b8838506e6256445587c50dbe25347a587a912b93d660e48c7598ea1e4a7a3c1871e8d3d2e3e286df00c6001c675825b165e022c1ee87dd1e8f06041b54b2f8bda2cba788c18302313ade2c588ee9983001c0028009173223f44988cc11c5325740048007000a0b9c4af891d0052009401185870b1615f447f892112d214cc0918bf70bd212bc0cc8b450fb133060048007000a0b9c4af83250b1624841e280250046048c08f818b01c233026c9cce512c935f6162824097332e644ae8cd585a21eac4964b99973217a45cc878d0fba1f64399873119c6022a5ccc009000e00143c6806517321f743ec87330e621c9404584d102fe16ac4514b99927a009401180051b262e6408f892097330024003800505ce16144af43238012001c0028f5885cf0c8c4948005000e00241738f6712c10b9e191892905ce35f4168806300c20fac5cc83b4985b19ac337872f04110b9e6168795064624a4168892d0012001c00282e70f4e36bc4ac4c2d8012001c00287970fda1fe44ae89078f462562191c009000e001419189590ff21e5c002800700120c8c4ac8f3b0f1601940138c2d128a39dc33b86910d121b9436188df1176005c4a6870b120e24c45afc2af03f23bec32d49079e76241c49a8b5f127130b648389351e7624e45af8907126a3adc79d8939087e00140038009064625646168cd512a2235c7b9867d0d2e25741b888df11761f140e486df0c762534463871b03f23c4266ac907126a3cec49c8005000e002466a8f711c4f0d143cd4cd58e9e241c49a8f3b127218cc002800700120c8c4ac88bb0d42072466a88cf10f60b7c1b88daf9eba1f1a66ac43f05ba1e2c03180610012001c03280051c2232ac36189010f861f141d783590d761afc39b85b9099d241e002800700120c8c4ac868f0d361a0c34a879b128a22ec46f80170616072448388cf18961b0c3e2837105be3cfc43c81f912622f245aec2af042d241e1858f3b1272219c43d82e3017a389c49882af03f2085a191cf3b127200240038005120e0c8c5ae88ff0d1e1a6c34a89451176005c0e487a30d9a18e44ae8cd9119e0e1443d896105c61fbc7144b5d931a3cec49c8009000e00143cd8b5d070a25845afc5891c4d2d7679d893916ba251421f8323120e002400380051e96005c3668b5f0d0a22ec0e48cd51c212d7e5ae848f120e3dd43504b5d891e241c75b86770d2226343cd8b5d1d6e1e340048de716be15cc2b88c39010e121a5afc78d001200146d785eb090e30e42ba4b5d85ba1e3448e87a312ba2fdc2f485730ae21f641a380f3168926363f68f5e86470c2c0048007000a1e6c1918921061a258477a8f5e864700240038005064625843f78f5e920f30ac3c58923128a3adc79d89390052008c0048007000a263425987970f3a118c23d88df120e02f44908345068622ec49881c9070a07e45ae82de920f00240038005120e22ec0e48b5e920f3adc3c68009000e00141a2834112620e141708877120e3d1c2d688a30bbe16947798b74931b24d44c68879119a3db4492879d1eeb3cec49c8009000e00141a28f718b1223ba7b6c78b1246251479d8939126a10fc7b2c1c90c753d263368297041126363c58923128a3cec49c8009000e00147a480bd12421e741a18345126222ec1c2898c9e930024003800505c20e145da89609d6f00240038005127a3cec49c8f63000e00140048f4911fa3cec49c8f651d6e256401280231ed60d0c49883851eda1e5c7b980171ee2062c08d8d9301fe060c3ee8f5e9ee71a247a589449ee33db43cb893d1ed6001c00280091e9223f475b8959068624c41c2834511763d9415783f7113621dc44282df039225143478677126a237c7b7c46718b93db6003800500123d2447e8eb712b23dac1a18931070a0d1445d8f650f161fb4401879512ba005c49183c5128a1b347b04f6b800a009401181231ed3047c0cc80fe9e933adc01280231ed224847a4833d1dd13da679d8f691271262615789889ed315fc49e4f67900e300a7b2c30b000a001c0048eb712b22d547afc7a312b93ade3fc879b0012001c00288a31ebe1fe475b87c7000a001c17382db06b63cfc498878d199a24e400488fd061624f41b887c30d8601942f185a90bc2257426883c50dbe1b9400b89451ec224941a28f638afe23ba7b0c1c9055e3bfc44d83f09ebf001400387f91d6e1f1c17382db00122cd44514f5d8b72228a7adc5bf11453d662fc88a29eaf07e445d4f558bee228a7a9c66d0ce63d4634184849e9f0f543f787dc9e9b1b3400b4f4b8012001c00286970d2a22ec31889349e93018c03082d1067a0ed46be4af3888210f45794f478f1600a40048007000a009c3d388ab05a223f41c287a30f72257436187eb0ca6005c36689449e8b1b0c366865312893d0e39b8dbc9e8314442d44f3f800e001479ec3a5072a0b6a79dc78d19c91b6636c83870f713ce60e586389e6f1ba4373806c9e6b034c17b4f3380d2019c3824f318d2a12da797c46b08da2b7a796c3ab075a01b25acc7c50f860eac1d68b5898671f143e1864f02c630ca795c39d073e33e403684f30f8533fe67f85bf0f8e1f0c1ce839f09e601b278ec27b1e393ca609885a89e4f) (ReplayFast.packedGroup 6 0xe343c8879311f22c844a28395112225343ff8028929b25143728d7c805300a401386550ca6188430f894d15be1a92448c94516e235f21c6c34f0012001c00287a312b20e540e483130f2623cc60082e305be3d640a68005000e00244ac83eb12360064361826b071a224441886cf12a21ffc3e24ccd87f625743d18009000e00144ac8ee911de33347c3c58b127133360048007000a33327c1c5390abd3ba619f8ee8999b17246664ce58a6e33927aac589126924b649683fb0f5625721fdc009000e00147c18f550fea0fec3ed4f85910e0c127aac3d707b23d540454f8387f63dfe3fa87d89eef100c30b4ccd914614e46664f5d95d60c127abc5f90b450fee1fd8f4b87b21fd47a2c5ef0fb90fee1fd829b0e7a25340718009000e00143d287ad12b23d2c4554c6983f20c745e8cbd10f250fee031800701161cc428c873f0e76083c12d8009000e001446f894d0e12038c03180650fea0fec3818f4b18d12c960fc8f4516493d2e1ea839506cd3d16071830b061e368c49443fb804600240038005004e1e944ac87c5074a1f7447e83bb07f60fe411b88bb03f20c3c5924f3f87aa1f7279dc7a512b1364e2d188a298d31eb449647718e2e17643e74323900231ca0a4c3f502920fc2173c7e70fb1038e0718009000e00143b88d9311e22bac191830301c21e347a58009000e0014173895f1e7615f449c432381c63d141dd832312ba2e663f387dc95bf002400380051eae19e463488de8647002400380051e8a0f144b08f3f11463dc42dc8f4481c7002400380051e8a038c191880112c10c8e071892312ba002400380050ee2364c4788aeb004a008c1f583c50606182c7bb81231731038e0048007000a175c19180170ee2364c4788b8b124625743d4890111f6209457588f911d223cc5fe8f4501c61e3448d891500323dfc36186e5128a3d7466687c712720dc479f8931078a3df418183010f9e0fcc31c86370e2e05ac0d4843d15bd3d760048007000a3d747a24f7f8012001c00285d70ee2364c4788b8b124625743d489011e8a1e2c3e287c31e7e3dfc49886b9078a1c243e74f8186b209627bfc00900ca14442c884ce9efb0aa41c587569e8b0024003800505ce257c4ac87a711560b4447e83131b2623cc600890317fa3d143c6878b0052009c79d89390f461e944ae88a31202178c7bd8931070a0b843dc854f0b5a18dc2d285a3128a0d8432986ad0fc13dee1ea87f519ab178c3ee4771800e00240028cd50ee225825cccb9911dd3dc640087c697330024003800505ce257c3c68029004a162c5cc4ee9804a008c77440e38012001c00282e712be009401180e306160c6418f8f7112c1038e07180050012001c075896901c23de60048007000a3dd65ba88a281c73cec49c8f7501c63de27bacd930012001c00282e712be3cec49c878b00520094011802711e623c46008aeb06060c141dd858b0afa161c490896911fe2fdc4ae83c50796258445581a305a2048c47e833f017222ec17181c903f225144a486790ca13d5e0048007000a19e43498f5711bd038e0048007000a364c4798c0101c625743fa87e7126225641de88ab05a223f41c280b905c1038e7ba893119aa0f140718f798606221c47d8d9281c71e3401280230012001c00280e101d6038c4b489210ae6182c08d4f758012001c0028801120d3d2e2b989689e8b002400380050646005c3c58e298052009c7a2477185ce257c012802306160c7c7b843238012001c00283230ee21ff44ac47718ee23d7a66ac009000e0014173831912bd2e662ae8964924b095435d47718fe20c8e191877112ba1f64491c009000e00142f188a28ee3249466a89230ee20024003800505ce257c1a48f3b0d322e62492c009000a001c191878b0ee2248c4988e2911e22bac7a5866d11be23ec412830b0046009c1e287a9060224040fc892504760a941f883711eea0ce447e83851ac625627bac2e71ee93dde07082e7004a008c08d8f7599aa0d2a7a5c30b03de3ade1e283009c531dc41858d938012001c00282e719831e4c4af43238ee20c2c0048007000a0b9c4af8793124624c4191895d0e121dc418588f911e22c846608d7d0e12002400380050e46196446f4cc188c62bac5c58009000e00143c683c506061f3c07085d70ad215e44b443238e121dc41858009000e0014173895f0f1a246c48a80190e561ccc39888df0116059c3c988f911e22c84575865b0cb2118c19187dd0776060c2bc8d2503fa0c0c49e80eb1e5d2e6649c85871269248e0048007000a0b9c4af878d00520094011855d1272161c2c5857d11fe24844b48533095e068c08d856f0c351dc60048007000a1e346c98e290012001c00282e712be2e6447e8313000e00140048b9911fa33047a588f9164223cc5fe878b0046009c49187710d1a0b1434c8681128a08dc49a88df03de10fc634865b0c6e240438486c30d760a5c1074771800e00140048b9911fa3d2c4798c010f1600a401388bb0ee20dc416f81c9128a194c36e8d7d8f5225323b8c007000a0024173895f1d6e3304003800500122e6447e8f4b11e6248c45d8f6d1802002400380050f1600a401387710ca625140e482df06e21f144834923800e00140048b9911fa33047a588f318021e2c0128023124625146be88bb03920b8c05e8f719dd224827b6c1a30839)))) (q (q (ReplayFast.packedGroup 6 0x2b7e137825892bb00144ae4955900225524c6c3a502ba1f1a4aac3a51b5d25360ac84189293055c09e49458626384a498c931000a22543768949000a225457383ad12731f9c3e34931800a225457383ad129a257c4aa86df002e25144b0898d007200ec4828793127224c24c6c30b065e0bdc06788ee926324144a2896111e22e2c4984955800a225457383ad05a222ac4aa87c70fce1eac482495d8e121c446b988de92ab001444a86ed1291254617b82fb0676079a4a6c0050dda225457383ad0ff21f1c4a4c8271145251644a8920927b1e346db49398e121c4446f89358c4e19ca490c005124124c600288950f5622ac168839b125a1bb457383c50f9e175c451813106da1ac441385a6925b1ea448045db8bb60f243e749298fce1f0a491c3850f710a1e220843d15e107de0fb82870cb524864008de2923b189c39c892492371cd43ed491589fe147a45bc7e50fb516b63b186188aa3121c2bc443986e63362155c7250fb50a9e21c863a851316e43e1418f8fca1f720c6c5a301c7146435c40618e7617dc3f0402985260b2a013c7e10ece1f72012c7f90f2d008e468875a80330a2414283f08013188472d400787360bea002c0291262008c1e2895d000a002400382a70fce1fc44ac80170012001c00280190d8e1b3471489010c42251200cc009000e00140c7895f031a1e4c479890311f22c84030892901c6009401382fb06e223a40148931078a25741e183c10776246c48a80190f72248c3d285ad0fc2240477187090e6a24e478a875711be16c42d782ad0cb220ac27d8adc854f008c0148931078a25344ae418f805224c41e2895d0fda2532011c023031b018449480e30616368a011c061125200a449880e3004a00240038005004e008c43f88831102221c5fe88b71642226c47d879312aa0be417d833b067a0dc445d88ef07e60fc415382af055606340c78951123a200c60488df19c2251432e8551124225922a8c91b122a006432e865b0a062b7441584410c6e138408385509243002400280071812237c672893d08ce1e5c34a88fe8047002400380050046226c40f8cc1060207bc18180e100c224a407180250012001c002802705f20cec19e88bb11de07e4073894912d22d8c67289350b1224e2011c30301c2018449480291262038c01280230012001c002802705f60dc41f9818b023623bc0738f7912d124760308929005224c407180250012001c002802705f20bec19d837111760fc40fc82af12922d9c4a84381870237f21fdc38105be019613183f080c71a04336406180c6018416e802900ca0ee4496895d000a0024003898d12d217a41fd892115be2474014893101c6018c0048007000a0eec1de88ab06ce3d543f04adf804a008c0cc80f3023524760028009000e26344b4892d12ba17a4014893107f62484186891d114614fc5ba857101c203cc181888711f62b7c3ec8b4517ed2b7e0048007000a1fb4660492d800a001c004890700cb00140048007131a25a403285df11450196014893100ca25741e280050012001c4c68969061a24b43fc895f0f2623c4575830301c2372a496c029126201944ae83c507f6248475280050012001c4c68969061a2b7c07083031106221c59088fb125a15c42318b2511be33040048007000a1e6c1a28c5d11752c96071847b126a161c4aa87970cc21e3a496c0050012001c4c6892d12d12b7e0028009000e26347ba896890fb0a841f3406587f624840028009000e26344b485e90fce1f643ee894d054201944af887d15be043c0798ee90c352b7e48e80250046046c2bb8199168921f61fd8921005224c41868025004621f408f40658012001c0028b55068a019445d498d87f6248456f8009000e00142b18f6b068a22ec4c6895d164a38c24a6c0291262038c0308009000e00141dd83bd0fba1f6c45585ed0bde178c4a64b258fda248c3ee83bb00c9022e12a83db06dd01963f680650fb21f7438482a1164a2524604873f1bd6022c29a8199196d38c656f898d12ba1fb40048007000a25643d387a51156240445185e30fb21f7439d873d07ba022a4c6c009000e00144838009000e00144518adf0ff200a449883c50012001c00283fb1242158c7b5834511760c342dc898d0f861b0c718830103f225245b98c09128a3d8400b4e318ff216e43e186c3131a0024003800510fe220c60088e905be07244a28e310dde31fc00b4adf95be24e40048007000a15f44af4f5f861a0f0c07683029c430e0c7104c51861a0ef46284f558536022c39d825a87f70014003800907f6257c56f8f869dd314340454dcb925a15ca4a6cdcb01160a6c1b743fb800a001c00483fb127a00942bf894d12c935f63cd87970d220d1a4c6c009000e00141b8838512b21fe43e343fb99ca0fec49c492d8a7e228a1fdc02912620014003800907f625641c28101061a02f41708879119a26344964ccd8d9a1ee2496c02912620e1418682dd0012001c002879b0f2e0d1c7b986910d36005c4a288eb12690fee080802905ba1fe4752879b0f2e0d1c34d8f54805300240038005125a00a44aa83fb12b20e543fd8dae95bf00940048007000a253675c88a287f70fec7af4891900a1a543d04029925a038c0128027005224a41c782fa871b08243394029925a0fec4ae8009000e001466689070626002400380051176) (q (ReplayFast.packedGroup 6 0x350225dc4bb1f3538161938f589b0310a46c04947928e381221cc32108710e0619083809b7f14646df4dc38c56370a71dc62f1f212bc639a8934936b0a5c71d480f8a1e203a321c643136906ee0dd8af095bf06bc56f4ef381563bca778c6271de13ff602d800d0016003c46f4ffb80b60034005800f12c1159e2b38ff980b6002c007800d1a05302e02d8c0a9b6f00346db4ff7872a1f1a7fac3cb06013fce19e8d769fe300440ed8cc09fdf0e147f6c30d05bd3fae1e281f91c613fa61b889449fcf0b5c3c74fe58a6e1e3a7f1ccd30b452f2e00880d691ab00fc5e588d496df1a245b74fe1817a0c441704fdf8d223f5a7eec0d31fb70ce417c4fd986660bd27ebc3450f393f561e28e309fa706dc1044fd1836e1e3a5d2c1ef17493e167c288d89f9f06bc0f34fcd980e12ba7e5c2570d753f260698c80970714fc5c14c45919a31127e3c01101b93f1619c80d311ed0f3e36683ce9f871c943f983d50fb53f063f48c209f7f111c2ac4fbd835218e27c3cf870e413eee5fe863697572eac18242e598020b927dcc1ed037d3ede29f8cdc9f6b0cb43c94fb38da220a27d8c315192307e432d89e191b2221c75b480f8856121a04dc6df0f85025e053878e80b7025c02d89e0812f025c648809b101e1852450c14b07e5016e02d88a09f5f0e141704fad85a21e3a6c0c44f1b013eae3a586ba860f0c641834e1d855238727d4c6d5055a1d5a7d3c3e7036a0dba5ffc5450f1d2c4e18b80bd070a2c147d249d98a8e2c4a195c03f06562ffa462c0591189141606c82fa80f313f4282875480b7016c3fc89d90fce01e27d2c3c5161532fe26685a2991709643604c5f99160fc24e0c2af07ed025642480c080f301e44f0407d95d62c2a03dc39b18bd01e665f809b012e01ec03c807d0c2a02545bb89c09f3f0be40518cc09f3b10bc243426784ce0fc2790c6c30ea21f241b883f0994304e41b64c358d9218e25bbc5df19b927765958f06939b0dc417249c98852117a4dec1390b5126e6214845a936b10a45d949ad87ce0d9a44ac3bb1869025644a89cd0afa16044de89b9135a27246488094935b19e45bb43cd879a1c643e749a98a76390a4d2c1230242028c07f4895936a016a04ac7cd0ac601f403c8097013618542ff8ca10afa16142c089bd134a26e429c8095135a0266069855a812b1f3403e8079012e026c30a85ff0a7223cc5fe8099012a1e8c4ee8e0b0ab2031c21b8447112a18ec0e081c913521a1c101823a9943158c04b809500f21e4c185857d0b0a26f44d281230242031c07f49b5936a3e7465049b5936a22824eac4b51e4212da4dac8f117163e7c4da809b012e32fc3fe861513aa175c7d1c7111f430f143e74f9f900222827cec097012a01ec03c807d0f260c2c02d87a30b0a27744d28801024626d406983251cad3e6e373844d0d72145c21a4f99858a1dfa758c67b1d613e5e1d48ae69f2b0e6c68f4f93802603627c8c2570d7d3e2617c82f502be3e227c7c2d105ea3e361cb839900d93e2e169862505f20bd4327865102be13cc7c4c27f00d93e1e40d88e095f318bc356827d15f233ba7c0c3db0e7a1f827bcc25506ce0a8435d4f758d0a2e527b9c33b067a010a7b5c2af0f262e143ab4f5b89ea058c0364f558bce146a7a0cf3d0b9e33dc60c839d0f893cf63e387c3073e306279bcae7075a1f1a796c5330c253cae102866c9dd70f643ee4ee98e820f5c3ed493d85a60b5449e4ee394be2e745244ec185aa189c1698d0305a236f42748425085619ac3398209195a3ac634087068c7b14cc404861c8043008400f863c9d4b1e4c5958c549cb714e47a08c3c81f302bc07c4e3f934a0034007800b11dd38c618683009c533894180830303f2039c4fa4e2596122a32054c2f90152330270ec2ad106d2d6629c8cdc800b00145ac4cff800a33fa709c0051e5538360028f2c9bfb00147584de3800a3baa5dfc005177d373e0028f369a8f00146a34dcb800a3892619c00518652f360028bcc9b9300147604cfd800a33f26e0c0051c7d2d260028b4890cb00144324db7800a38726d7c0051c19368e0028dc895ff001457f4d93800a373a040c005010135ce0028dc096fb00145be407f800a01fa01bc005006d020e00280828073001401c4d49800a36da01dc0050075340e0028d7297f700145fd4cf9800a33e2378c0050de133de0028cf699df00146814ce5800a3522660c00519dd30ee0028c3a95b3001456c4c19800a30625dbc005176d244e002891292db00144b64b9b800a2e6a48cc0051231209e0028826968300145a04b01800a2c02036c00500d92bee0028afa95cf00145734afd800a2bf265bc16302ae0daa1e7c30f079d2ece279845a85d7001465b8f5b05d61e3444a855909e6116c6608c1915ce2ecc3e3892d0fce2412660c0050f1a3d6c6db89690ab603440af88ef0f8e16143fc895e996f00147ad82eb0f1a020c37286f909a2364c002808305d61b9437c84d1112a2efc7ad878d00fe36dc2ad815302be16a43e387e70bfd2ece13f878d17e21c0249ec00512790bae7ad82eb11452d8e27284ce95e309c47c0495d84ee0b2a175c0050f861f2479e896115e2005c3c5807f16c6175c49487f9120a257c75c895d078a0bac5d987ce85d70dc405b82eb11fa0c941704b638f1a169459a8b2582aa04ea578c5c918c5) (ReplayFast.packedGroup 6 0x330406c806703cd43fe13a82c8a1fb1a1c33850fba0f2156a87cc1db05f143de39f87411bc543d6474875ca1e714fc54d50518bca4142878c1b7036208ea877c2d505a62412876c4f50ff643b420c815d00da09cc1b5836702ea0b642dc813ca1db13d413c806d02ae32dc1b4828f05ae0b2436f825aa1d70d0420a8417057e057403650e9819e0bda873c089010e01b409e84cb0ef20b3437e82808ef31de43b6828087470e8c1d0806ca1cb13cc03650e1a1c21692871c539187a43862d18131098a01b286fc39d0f1a1f14139894901660db286ec7890d8226044da50db8a8a151c46f50d987e2301660282de9a8b0e746a249398b9224e286bc7e717ed435618f831913d13bf630e8efd0c2543463d68a3ca18730ec86190d0a1a71a5466450d18f8a1f0c2e88e0c96c332ac5c98b60a19f308413e84f50e0143360ea8650a197074c17a50c98f8e1f0c861c6f51c1937c63368df10cdd3d163f990c30e661cc400683d91e89431e129800ca18b172449450c38fb21f6c0c385ed07ae0032860c78d03ae0eac17d50bf8ce619b433c8484a16b1d043ed4dc7a16a0eac1d68dc6a16b1e3417d90b50aa642f65df87c8a17714dc29c8a88a1731ddc30b50b786da05fc09e50b58f1a035417d50b387260e4403650b18cf2159a857c7c9215b0e7c855c39d00d9371e3c4806d177e371a854c789169a1aec57e827f09d21c1a853c7e51e79321e17a8c8705f53d063fe8f409def1e2439f87e10a2a19ca135c5ed1ded099e135826680cb09a403250a5827a01b40bf839d2147092c1b3505f86c6417a7cbc0c70ab5016e02d8f969eb7016c7ad4f7380b63dca7c4c05b1f113e3e02d8f8e9e6f016c79b4f4180b63d0279ec05b1e793e2e02d8f8a9243016c490400580b6001267fc05b19fd384e02d8e129c1b016c7064dfd80b637f25dfc05b177d373e02d8dce9a8f016c6a34d0d80b634326e5c05b1b9530ce02d8c32979b016c5e64dc980b6372267ec05b19f9370602d8dc090cb016c4324daf80b636ba6d1c05b1b452bfe02d8afe9b27016c6c94d7380b635ca006c05b0019002e02d800a801f016c0074cf980b633e2378c05b0de133be02d8cee99cb016c6724cd180b6334261dc05b18752b6602d8ad89833016c60c4bb780b62eda489c05b122525b602d896c9737016c5cd491980b62462413c05b104d2d1e02d8b469683016c5a0404380b6010a022c05b00892d1602d8b4480db016c0364afb80b62bea573c05b15cd2bf602d8afc92930db41b3817f1291053616f82e30c76053426f882ca143072c31c826b05bd36de02d8db70016003c006803b0ce1427e02d85c10b7a01b284ec78d0a7614f484dc2f903a600da84cc0d302b6057479a878d0ab5425e13d81eaa12b016c70687c5212709f417d4e4d80b6003c726509189e613d42af508f80b60784785865109e63e22846c57d152d422e30b861b09da14d280bc5e917ee1f6415083df202e05e42bb84a10c35422602d85e917ee1f641ee8b450ae215dc2a180f6a10f200c5fa4f8d80b63e32842c27f04fa0bf241fc83f1095420e34184aca103016c57386baa0ff016c1cf839d06ae01b441384c50b4d16b63b085ac9c9f016c0078e4e9a9b144c66bc53f0b562e0c2d181572025223e05180f68a07061c6a6426599ae18ea0b8c30f03f2072431d88c7119e2d6c575886710f6196c32e8301060a07dc10b82df05c6140c0b8826507da053441a888ea0fb1e2c3378d9120f70a7c104507980b6171c2e5806ca0ef16f42d45075a0de151c2a2907392b241c63d18904a0df2a94836c7a3154541ae56390698f462b22833c05b0016003c49850658d7e1ae414d8258a0bb016c006800b001e22aa67bc05b20b241741d58cf6a0c31ae483086bca0c70ef418c8ca8a0c318bc82fc29904b1417602d90590b9e351a82dc05b0b8617147068d46a0b3016c79b87c29693016c3fd8b48a0af016c22a8e450c9a19446c384f504fa01b264ac34119294156287842b099d414e00a84c904b5414602d84c500da16ec09585a496db1a1c5b6504f83aa3712826c2d905ae23f2825c7410fc1404e0be90128ee7185c3b98614a09305640d250478cf219b2822c13106d9410e2f3904188ee32ba7d2c6991f4940fe3d18a30a07b07e40fd81cc91430e1c15683f08f7323ec41288f312060e2445087b8a07720a47be8834a073068c30d50378bda40d639887d8a0671a643c35031808212ba817c1870c3140b60c180b486130f2c184502b8a6a184a304c05b0c1206846728782a053080c11e5027887e2fe257cc05b099a1314098813900da2be404050258e363ec2798c05b0d2a14cc448861306860d040218f31096a108c4995023887e40862338bf8a03f139c268501d861a319280dca45147e280c52089af12de0f3a80cca3f0392280a80bc18307bd405652286cd147d404e055813aa007016c3ee90030fb1378e02d800b1bc53a3e6ec8c051d1d40462fd900f8e761f62806c73d0fb5402e1508746960b2c14585500980b60034007800b12b1401e2469005896612d4275845ea007060c5a250018fda1f6266dc3850d9a336a7ffc04104813e96020823e9f370a7c6dbc05b1b6d3c163628f04897718b425d4f61862e3e923a2c05b02a601b23a1c74301121d127acc3211ec10a1e00f82869e5f00cc7974d418dba))) (q (ReplayFast.packedGroup 6 0x169a8dfc011001a302c09d82990b521e340df4e5b8ab631ae0a9813a88032a5c55d8c6b14e90f961f28401010e004472d813b02a639227e8cfd10ce50f962008089010e46fc283851123920f9430984090c29472630987f507bd471e08f812102b203728e2cacb158e2b0450b8ab923871c2c63451bf880217848df51c197361f228dfc087002a00448d285a6a37b12742b851a5827601a40a884592093129430a4dad8f920ffc3e14b318bee169a200c2d7209214e45989049080200546d6869508b613948d24dad8bc236b28ddc62b1fcd439e19a8f349b5b10048248e5b06ae1f246d6813106c614e400a80110b4612f4265850708b601b434c86131012439c0eb89dd232646728d3c7a9157d36a65958da8a3232aa438d8aa69b5b00542fb8dad0a0e46063f88612a09317842009049002a1a2c22c84eb234e46048c850498bc2005420083b308be13ac82491818ece184a4eec9dd159d36b62fb8731209127765668a19156236b47028a3288030b5c4ee8539166217842004c7b8676432a200c2d72302277429c8e5b06ae04c41b180150022168c25e850f08b601b465784a90d36156c63d8400a3732abc4cd89db1572285c0b88a30a357277c4cf8a1915622aec1e78a32880302240438281059a10042038d75134a035a4eed18113ba1a3c2f091aaa36f29cc8daca952367160c4fe51b1841a06fa4eed18113ba005422f83b308ba13ac24e86830bc246b28c9c7a30f4a2b0a8c0c2d72326189464d85e1230146be54a8a850afe27f28c0d19313ba46ac24e84a50cf246048d6ce3b0e86146a8d5d1a70c9218944ee82d7002a11648c884e51c76169c3a183630cca06fa8d3c62505ae34528c9c9dd002a464c72d91a7097a167c283845b2303184c30a8409230146a65098aab158a381451651a7a326469629c91a2a32717844ee801508be13ac8c986130c2a102440551a38bc2168a8d0c2f505f60ce406c519f959e46763d48ac0a3373574543517995162a4462a8a8e93bb0b5c04480150bee464c4ee91790c4a1a3c32486770d221e3c1068539037e11641b184e50b4d45e62fb919313ba0f5416b801122f2396c29c836306ae04c42d1878f097a144c0d989b90fb21a6c8735179802a17dc8c989dd08be0ecc22e84eb20921a0c8bc5193a31612f4857518b8b4e0d5c3e449dd85ae27743128c9b13ba192431285f705ae02248c98c0f23361a4c10681bf06c6462c2d3519b802a116427591790fb146565118a2f0b02287a8c9c6490c4a17dc1ea82d701120eec3e9878f0a7e464424e84a50cf21a4c22986150a3608340c584cb037e0d54125806d02b2067c17d9193232a297c5658ab9142e46661928aeea32b46548cbc7a5157d46566ef879311f620948978a4f0b1627a28c9c9e51446161451751918c92189416b801508b2139427585a70a360d8c244918f8cce06fa4eec5f713ba303c34e918d894a184a8c5c5130fb1461e8c38a2e93bb17dc00a87d313ba41262d1853908be1174275849d0a3527761ea85f705ae021c21b84cb0a0e0ecc29c8eb90f1e185482480d3230a461c4ee9189958e297c5608aaf064a3a924eecd8b0f4a296455489dd1939461e5168a2b144e2b447525185957e460e3d28acaa30312f416b8015002245fc2d2836306ae04c43e4880b0d1e1a6c3c781b321cd45fe29c845f0d1e42bc405517d873e01b28bdc5e502f218528bcc2a1223a185430981790fa600343a184cb1c7545de040807f0106393401d80370a7215d48bac58112d145ce098815f06d945c62da8f2d0a66202475c90490c292c7e58f8300a2df01b42628d72a2db0b4435d86e119ca41167c69044a2d7060c0be836ea2d305f405580fea2cf14e45525165824634e4023516383920c8410d5161901240e28afc2d906dd45762be85df152d32fe2a28cbea2b7078419982fc9d6b0b4c16b8a3306fe292a4b6c8011d6a25b28acc7890c3e15d42b985151f39453640481a3066a456420e88c1057a0b0c8ad86170c364534298804700da0584091515b8bd6179c88f5159866a068c40483a3074214c476c861b1eb617ac2f3911f057a106c8908782a23f003488f4ed990123b628abc3ab0dee1f12003c2d1000d455629c8e5b19a616a2763cacd06260dc43c988f318023b1c17051538b7e14e46e087c30dca2efc0aa815f1cb616a4669855ea2a31e0c3be828f04da1a3416350e980da0e8c874502983a640a28a7c4f107454536299861aa2971e2c17c512b8c3e080c895514983ba0bf28a3c5710ae6120c0798de29ca3034c72851458ce619c430f86a6a287187c33d866c9bff0cb46ff50fd88f643f2858c61f2161450630f867920ad44fe65586c51e0522de39988b6a27b011411b513b8aba361c06b51398c06156289bc5ed05cd44d615c823680c71cac0315133890200ea898c58b0b0e27aa897c38507e5448688e9120a25b3e6c337512b8cf619ba894c4810ce5449e29a861ca24b2e6c3e5512385261e0a890c1870a320a8488fc00b001e241288ec519030e0a84006511b8a86150448251198e721cdc6f1485390a620b288bcbc90439445639587f30fbd444e2669064a223056c0d2510f801e002c0068968a21b36dc7fc86610f1215e2885c16101b1442611f823d04ea0b2a883c06d08ae1562882c06902b2440e29a8614a20318ac31480369983) (q (ReplayFast.packedGroup 6 0x35ba5abc68916ad35be2268d7f0c82475c1f28d6f030e36fc0078dad0d1e061c005800f246a4a02939c00b1c9a17cc9394d6f889a35fc32091d707ca32fc6d6849d0d1e4a4c6b780370aee4a026b7c5471ade002a949c17f00fe151c2d24dada4ca36b422c528b82a218526bfd28b07ca11346bf91fb07d20f942268d7f252347ec947c5e3244b14e491285a4a5170f942268d7f23f614e46d384c50ab631ac61e85e31baa47041f05243a4521e4c4798c010f560b8450d522990ea28ca8c5cacd20c31e8c5654dd5a3c249e26bfc3b32392369c6bf92170b4636fc28c89c900d641826bfc3b31afe003c2d4845f0f1236b603590649b4f0a846ea9060889b0f946d38649248636b422692290f861f241ce839f072a01b4272918b0faa0f9a914cda71b5a19049148539244e4552943c08312be16042ef910ea4530f946d386491b5a11349218641250e1a2433b86910d1e49944de928b251a1514914528d925a2412945c9bd07aa48647fd800f20123ff47278901002e4a2690e8efb855e1c2c3638efaa50f0f946d386491b5a1134921928725124a149169280a5134a1c4ec925f0a8a4a02943c53f0bbe497e4ec923d0b45113604482990526481466989bd0b5202041ab8131089a497a942c00b0a2226f62a389bca4d349a44b452838a7e4a064af927f92ca48fe2be89689b5b48fc6d69206a4fb2b3491c879299130b54644527b8f4e290293cca4b24ef1e9c567527594e22a4c2c189faa4e71784007800b24e3443c937c57d12c949b63a48ff8a4d725a44af92698b0223fa91ac53f246934fe9058d3ea4cf493c5434f77880a3dda932c4e5084a11622bccde312ae15e2931ca470f562b32712ce25141549861d182faa47f48fc1f0525f850201b292ed20b149d496e52492598f562b3a92bc7ab147549565429253952a49462bd8a72a49f29d42bd8a96a49b482c1928a4ea4972b0c3638ac8a47f178c91f524994ee298c923c58313d9491651d858513cd490e0438cd3239149063d48a58a47f0f9491f85450a8e481403f83dea47f16942d1817f19a6392604483de9b4f369c724915506ae1f2491f83d5237d48fe6d38e4907ca455409c923d06c247ec91f83e7010210a464d523f8a72178c2d1523d99a61094041523b952e29d42c08acca033406450d5239862628ca91bd021157548d62f8800f00163522919c49d245d48c63d38a44a45f108c242522598d6156a904ca691516160c4f951cd86720bda724cda722aa05fc6358e489b4f369c3e187f9239a0ecc6d3918b0f861f5490483e52336462c3e187d52392177c2f092252425369e90483e51b4e46fa916c5e1001d0e36342838ca457002c00b52298b52489e1b0878ea44b003c005892ca4472594910c95f243f15f48874da7876647246d584372432003c0058de3201211744b2890111862e0c364910f1b4e231c5ad857d1c9a1a54341869b002e393c7fe921d83f22bda904d1cd07660f9490285a902720d849048080a4372b441868a5ca41715f42c38a64a39b0f9490583b323920fa41d992191afe473290cc5f70b46485e2a28547010535fe007800b1afe117a90acb250f91482e1d983e5240a481c2d1920b2419484e54b857d159948460aa9012a41b4834907c7ab0f52290a906ca4b0f5a2b0a62acab115863154564520b8faa1f0a635c0a518d54826214878ea40f36ec52487ad158148162a285470101480e542857d15294806536858714fd478e25284eb08c13ee62be8a7e9cb701a403583b49b571274211845c87cb0f946d591fb001a3ee472d4d8f8f2a363a72dce5b1b5645541ab87c907ca47ec8f151ff95a21e4a72dc3e51b5647ec72d800ca3fb29cc2c08a94a3f7061c0bf8c3ca3f30c4c75251f7834201b28faca7523e7160454b4d8b9b1647cc5574e5b9cb63ee631791d69cb702146d585390022396c8aa4dab87ca00546d58fb90c4a19248c891eb001a04dc0c385a719a6131412b84590d7619e4345874aa3d70b5c14e91e584a206fa8c8c3db07ba00327dccdab05ae0f9400a843708be0ecc22e806900d638ec254849d23ca061c88e800d181609441ed8dc323221a6c8df88f523d63ee28f9cac10d8a2b1a8c8c187001a0f6c1e882511816175c71d82d700220eec8f488f501ba47ac0df81c103da08c434c85df01fe047c8cd91ed232247bc8f8ca930afe27ea8f7d0d50f25464647988f117fa2e2c31d91910f9d47b68f38acca3d71e243e483570b5147a671d91bea3cf2ac45618a6115920c647524da9959e36a48bd51e59c76462c2d3813723c700341ed91bea39f1ea455451cb8f522af28dfd193233d45ee50c8fb514c136ae00a801122f61e24320845f076601a46d585a2a2f70f948e584a5239e19248df8cd323ae45ec00651e19b36477e3d58a48a3bb291c51c91db8b16279a8ebc2a105321aea8dfd1bf23ae061c88e800d18161ae414c81bf0f1a16a40aa87c90bc647528ecca19159a28cc1938a1915762bbc56651d78b4e04ac0068c0b053206fc3c685a2a39f0f948e5849d002a117c1d991c900d246fc035800d05421ae48e78dc323ae1a6c0f68f6707c1475e8ea87c90f861ff4400869f03a633d28eacd9b233d474e4048782a2bb457454351d1a34e2b328e7c011027647362f185a6a397005422e84590c4a192403484e5237f46fc8e4c18702fe) (ReplayFast.packedGroup 6 0x2b46c68da70a8a47ec21484251ade0f9427884610d3615149139307261246fa985c5e10a354c26699839d07ce4c04978878ea60f209c8df4d8d9ade02b41f284f1245a4c2498386410c9219dc3488e770a72427c6c692eaa6130f942788d6f245a02b498386410c921a4473b8539213e36343c782d905ae4a32983c3e5260b13c42da845ea5e30b44978522d8d121a5422d43538b7601b43c7836106a616ac916930185320a4c14052ff8af62a4a913c54525fe489a6b7c0ad1ade4c046d3c429084a151435f91d715b60d8c2d581871b4d4c061f285b9015a35bc2a291fb085210949808545244d4c0e53d8a8b0afa2ab2980d1bf25ff0f6c2fb800ea5fb093c35f5227a44e16aa97dc51b001d35be1f285b51add4be65588ac9193e2b3a5bcc68d0d32116a2f8cca716f217c46f151fb830e47ea97bc78f05b20b5c6a452f58c821e3a979cab315de2842978c2d703d14bbe2f992ed168a1f628c4ca95146235444fe4d558bee1cec6aa4fbb9b1646243c987a511e63eec5544d8d87aa0f6c1668d8d0f1d4bb62f98d52a46b0b4491a4d6f87ca02b42788933129e190433c868b1ade16ec03692e725d7475c12786bb0d7e4ba6265874aa5cf16e48df52e58afa2a5c8e2c7a3152939e60c18de29b7f209c1ce8dc09adf0f94499894f0d161a4c33c84a5093a12a43248641015a13c41ed83d5059a35bc6df85bb00da093c6c686bf0b2a2f0a6dfc3db07aa0b341ee84f10bc616ec2dc806d1b1a1e3c2a3859501fe36fc1a491c7034a186c3e991c50a36465c8c892709b7f3e34140824b250136361af8353050135be2f992cc815b0f942788d6f0c82192473c91d71b7e36340564dbf802a11346df8187001d02b60568e791ade19048eb83e509e24b9429c8595129e1ae435f86790d161d2c90b824d25914b961f285b507ca02b473c8d6f0c82475c1dd894f093a19e4349868b178a0fa40c18577259e4764958926325c715f492b52e1a562498c96fc57d25af495c54b4bc58b221ae428c874a815b39e46b786410c920f942788bc5089a02b46c6c5b51ced2f162c887d70d7102b673c8d6f0c9219041f284f1015a11342dd85b50b7201b44a784a9094a19e43498bc50a8e165435f824d25012f1603691d707764b5c5e2818302f20f641a481211b1a4aa496d92af25bb1e9c51c52db8f4e291a5e2d1d71ada2f143c752d9801638fc2bf8964a5af4b3c1ef903907464ad496ac2f505fa0b5406c4bc585b627445e2800aa5a719046ad867b16061cd49198fd30ce511362a2844ca5a30c7457752cf8f1e368416a807e815b39e46b7864123ae0f9429f878f089a4b3484f8573030602b46b68036889b004c266844ca59b253c965c49d1aa54b262dd806ca58f0b4c16a8d48a4e7020493952c58f5628da961ca83152615ec53852c1947228dc2bd8a3aa57f1ea490052bd82c2058c17d5299810e4a6295dcac114e62a5455c8d7b158d4ae61d1915aa56f0a843ec52b58806101430d52b3837e0202958ca390f562a1a957c58b0afa27ba956c7e9122540e63fa90389eff3dfc1ef51f1a3e22a0a6d3c519001d35be73c83e51ade16446d381870b6a13c449989c9002a36fc0074d6f87ca16d46b74d6d849a00343178d6ca557368403f4d8d9bbe363452e52a995722b2c5778a16a5430e8c17b51238542448a94dc8051da54a6604483e8a52b15dc80985aaa443320c09d444d889a16aa8fdc08702fe334c2d54e7987ca16e49034d7f8ff6379a6b7c3b31266004c22685450b552d5e5428a950afa2b2a226c15702fe04ea1f2c3e5089a35bc73c864123ae2d5c227853923f611549108d7f250a020c47f92910d1219dc3a592990d75488629c8d7f0fae1aec1af878e9aff14e461e836117850d5672e839d073e0d5403684e50d7d2d5e2268e790c82475c6b783e5244235fc0c3928516ae19e4347868b0892020c3a592952502166c9554b579afe061c6b7844d1cf219048eb928524420f9493292950a32003c47f8b57252135fe2268e790c82475c3248d6f07ca32fc4ec8d7f2526259404180370076131473b8e4d0aee48fa910ce790c8235bc22692210fae4a5435d859b25330d7c5e152219ade0f742268e790c82475c32483e5197e27646bf8965010600dc01d84c5170639dc91052359f1a0bea73ccd6f253214e491a87c9073a0e7c1ab8e7900d948d6950929923f635bc94d9235250a11341f292a9088e41ca955d2851a914aa68fd8e83252a146489092a78f464022950c5e3253548d694c91fb0a7235bc1a7844d07ca10dc15083d107b60a648eb891d246a4a543c58139098a3a0c1b6849d094a3e5c7c6855b111e032c5b5806d073a3bf495086950d3646e4952c7a3254746ac56452a190161a648dc92a10f462b32950c7a3253f2a5c94ec58513fd4a6e94c91fb1ade11341f28cbf13b230f404088c301060d5c3e4900920e20f942268d6f13b232fc040808323f630f41ab87c920120d84871824f0a72168c21b83d512c2326c35987d92536233447c8c490fda257a94dcf070c761b340e08779002d4a666b7844d07ca0ecc8e489bd1afe48d494a87d70a32003c22e8083252e177c94052978d2a1a0c3a552958d721af43c483630b5148d61508adb010135fe2d185a70f120d8c35f4d6f9afe35bc8fd844d0c82475c91a83e8a523002c9435235a522))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfe3d48ab2a6fb1dec20d5313a6263b7c2c28a648297052c1fb53738b4e4dcc09d5269801649a29bdc515090d4de629f85df0b454dde3638756a6eb202c2ef86129fb30e8c7ec53738a8e168a97fd2ff15054dc629f84a5093a177c30a85770342404c2d2536f95922b345618abb238628629b6ca8726d7161c53a4e919d2229429b4c0ab006d38e671c8a4a975314fc5d4536780164a4694888fea6c70de46ea53618bca169c0ba8618a6bb034487d418d89960632941c54725054d5686391f081c7132c071532594660c945304249a4ca11646d686b90d7e4d9403480110492021c3a552df893a115493192b124224b7a98fc15513a148462ef9210a5671e3c16982d5259e020493952118a7e16949088576a55f468c2f2931f0b494a3e2ef8d52a347132c8d151f18d763e6c959874a86f324a41bc4f578fc24c242d3437986f217e47ab85390a7e151c94784a50c2a0664685d1f1255e342a947c45924ca01a4275931aa0931ad412685a7025601b27abc3790bf216947ab84e5012e4a3c0ba8087209211548815049a0924992947c5f926490de69478378a4e741743d39008a48b119c47c8b2118b9490e1a48118a34b28ec52883bd1c490de604b86490c8202b42f192430a8e1f743f080270fea3e5c8d285a724ca144c33c86931ff6393c006905d1ffa40241bc8979002d490e2f180970c82168c2d29265094a18540a889d10f1d3e5e3c68dc5240925360af894c90a7291c50a8ab7158a3c5c52e456ba4ca36b49b2800c86a717dc939418190a6073204bc097244206042a3853923c60ecc22f80692636060429c845f00d601a41d985470f12025c91083530d721afc124906486a7025c0c08539076648842a3845f00d204ec2d385e3241909867fc8dc31a05060604b92210302399474184a50bca3c3c2d24181812e48842b5835326ba49143e4922512420dc42f08eb9016e4c9c0af84c51d0601b470684a904ee09ec0c0869f26aa4cec93182611f2e435492153559f3608dc185924324c5060604b9221248a1f241a992251d724c9c2628e0d0bc20dc40c093630016003499ece571c9a393c94fce15118549169ae80972442117c22e83b300d212a42d185a9264e404c2ef87c30c16046c8f892450f564a7a130c96111fa327418c82609adf028c01b4353812e48846b785e119a616a4993931708be0d4c22f845d00d201ac254868713a204ec80980110f861f24400860b075e046c1a6899c812f481c04b87890a72151c499845f23c60ecc034806b0d721afc83282492637179498d532986660be2124c13b218e14642d34097a60a025c2f2930f0b4a129478740978ad6481c9ae9305015a10dc9b085e10bbe4cf434e869f23164d4c25484a5012e18bc04082490ab63e5c06693550f260c4c511858513c9092621b845f076601a42d4932720264d543c9915d0616047c9578d08812f4d4c982843726ca0ecc9a99365098a462c2ad8249053e0a549aa8793061608dc994806d03a2025c040532982b2057c30e8413101509269b284c526761aec1249328a6cb1ae414d86bea67b481c9ae93610bc215ac982933d03021a9c22893630016003483953638c4e1ce499d86bb04924ca42ad5361a60a168c91283b2a6bf1eac51f535da60a178c98785a30b4a12941d9861502ea48929add3570e224d663d58a44a6af1eac520535591e62ff48f092f8a6a740243d1911ea6a30924040934f840206fa9a6ca2d06260b8264fc00b193d4d2e99d8080993f402400688c3193e005a9a4c1d1037d4c7e042874b263d4d1e042874aa68b1cf412486baa68704d403f5341948e1e9c56541818d0e356c313933d1d06116c98786b920ee01a439c818123f54cfe69386271ab6246c2fc87d115e21aec14b8ff8a67b189c6ad893308be0ecc03586bf1cca431c83253378fc24c242d1532f83ba0bd2996c5df195d4c4690d9186a613144c669456ba61215ac91091f78ffa026a6d3c3c5146915ae984856b0f1214e4499845f08ba0ecc03586b90d7e36748328727265a431a2b5d305265e15ac7328e83033618f22b5d3371b4e4c242b587290e4e478488f456ba61215ac252932f26221144404863d1da647da99dc62f218e1aea988c45f076601ac35c86bd0c5e4c4412c532fa60a4cba99cc62f049a1afa997d32f266f2de434c84e508ba4cd6993855aa6673994262931f2663179461e531f825604d498f806ca65f4c242b5867f1b4e366c6c6532d8bca4632995cb2b0c754ca6036825901960202993c5a3262a16a22b5ce830d461c8c2b55325815a009a991c7f30fb54c7e711807ea63b237c4b088bb1156257c18c931e9b4f369c98e532198d60bea98fc3bd15dd4c762f1930ea637169c787813aa63345745665317a2aa382c98ac18118d54c26984920ca62727bc2c089eaa6230af48e94f698f56291a4d0c12313423da28b8cac30f4a2b3a6b7c5a31ade0eca1f2c0990b460f948b8530f9d06116c27885a2a61b29241df8a5ea61302b4983c5e3004d4aa60e48a30a44316fc4994da7894a369a8fdc00b0275369e2f187f1260a184a6c6ca491596285c52f831d077a4aa26b7c5a3244a0f960438cd286a701a491040ad87ca13c40568d8d0a8a10942148da723f635bc3248352a44f29bc548858313f11c6e38d87110e1a2aca38dcab50e362af26b7c3e50b6a) (q (ReplayFast.packedGroup 6 0x17c24e0c53f0f1a178c30a87dd0fc2062c3fa8d291c76169c098806d04960d9c1b88b57232e377c3c988fb104a1e9455e8a5913822842694c78d26121684208c25706dd0aee04b80ad05a2104415d84f10aae427c7c68d2924690aee20882bb1d72033406a80ad049214e404b902511ea41c4741907311ea47a2838c2d108a23e3403690a320e5409616892f49f2f0b441c790e68be3428c03642bb882214e42ad80cd0132025c47a80ad1f2e0aec2f8867f1d064c3c7329379204a4c4c4af50258bc240922f8c0ad012e104447a82bb0a72156c7cb80cd0be23a0c353930f1cca1784838917711fd41c6168862b03a6080c8f245f1857614e42ad80cd01aa026416884511f1a01b41b38bdd048e092c09b85f112be23bc2c28968857714e42ad8f97019a026483891811d061a8c022930f1cca4de42f0926b05a2074c006825104020aec1b382ef046d460629c855b20e2035416884a508a246047c6806d06ce093c8df50719f2e033406a853905a21a742288f8d00da0d9c127824b20e6178c92f4f97819a035416884571f1a01b41b3824f04963d5e83889588823025c056841109e224cc4a78f8d0cf21a3c3458bdd0272470a68dc00d04024792208c097015a4b7c68d84109b5304dc2fc8f569a3726f447a8249274114163158087010a04dc3a4836f036a19ca208cd1b08ba104422f806b00d2025c47a80ad25be26f416893031f2e09ac6d4838f06ce1414040825a8a0b0b441c78367137a06bc2824da98d0e19fc21b880b1b5246342f090251176240446180171e0a2582812c2d10c564e627cbc097015a4b7c9819379137a356c71d891d2445282600691e51b8a0a443c144119a36117c035809711ea478c22e80ad25be26f421b93791f2e1a648c093a908220b440f381af06ce0e3c5044411886e025c05692df11ea26f468d845f26f23e5c22e869923c646049d4806905a2409431e8809071e068c8c6836701b2178417e841123a60a6c3a64a09941236a2812d1811b524de4504d1a7141215f45468a0b14a240945474a0994fa2824527902514fd36a66d48acca75338ec9404f97812e02b496f8d1b08ba12a422f806b00d223d46d591e3137a10dc34f8f97274347a48395303826e17942d34f97a6f226f447a85e30b46169c30a86130f1204dc3fa87e1034a4e847cb81d3240a48643a34f979b160ce438487891f2e0b2c11b81ef260618dc4638b5b0cb62adc9d3ca7d274b15f454653a38afa2a2a9d0cd5526ca38ec9114d1b812e02b496f86411a361a2433b93a0a57f0d741288f5716624afa9d0c9bd11ea09249cd91bea73f481412d5393849246fa68dc649012e02b496f89bd11ea0b4468d867908b201a4275850504d64dd2919c53f0c921904919939ca6eb192470b880b0c82025c4de93750c264d842f0923327264e743c751e5a3ca00329cec2611f2e49b29c9d36526a54afe2fc800c84d726f42f1826b0b4e349c8258137001a4024838c7a51201346e04b80ad25be23d468d868b08b201a49c984eb00d6190483892bea7330034128836f0b3a1e3a95fd379247748ec95f91d0a0e326f48b78d9d26ca38ec393936120e240229c9c68b08b213ac8c0450585a20e3c77c8504a303178c8c04d1b812e23d432080ad25be26f48e186a508b2346c275939327314e6e71d808327294e664058613272f17848df93958d724d943a55393812e02b496f89bd2386116403480ad25be26f4352864905a2468447a86410bc6169c1ae86bf271a1e945659391950a4e3e2c38a72a71b480455f51c38c920b4434984531f1a48d41b38bdd0e8a093c125895f1176240446f91c3002d4b7e16884e507663e34324836717ba48d409c8745049e092c91e4097812e4e1496f922127014e2e3868a42a7132ae45638a1714be4e1e3888fb0a6374c6c5674cd5943228cc66a8a60a70b025c96f93850ff2454a9c2d2df012e1a3c4a793818ff21f0a9b1c7110cbd4b7e96f8dd4a68b14e4993915519a64cd60438c6a99274d940c68c92a637292c55d8ac914323c5c53052e38a724cd296fc0ad0492025a80dd01b14354b36359878ea56721cc575885299ab1b3421c49d185f60bd419e80d88ad71e342d48e6513a109263f68cd4812f09242dc8249012e15ac33c92cc8ad715ac931856b0492025c95992cd8b6a253a959c49d08aa4a3c97152738f4e46969c18a3899d31e4c1968dac90a707e4674456b8492025c3248641015a16d42f1894f259a127425286930d1615ac2da85e31d8e214c565456b89e216ec03685e30ad61f742da87f5240e4d146aa82cd050209349398ddf0f2623c45758d8d25ba15f48d25273a4e6151c967800aa4e701fc939456b8bc615ac3ee4ec7a072342a757c7a7140631a4520456b89e216ec03682710fea0ec42b592069b5b3abc505456b9aaa1afc2ca92b286f314fc51d424986f248341bc92630492025c33d867506f24d8c3e492df0c821f241b887c3100215ac22b8e0d1b5a368e6ef93590f2623ec41287ab1b46280a6d6cec7146515ae6ad926508b236b42b5806909d6004498d4da3946a0f146ff4249812e0de49b187c925be19046d1868d0492498c29c87c9031a121c90891f50f5628dc2c08a3a9b471f0c3e492df0c92190435287671b3a1aec93282711b46057c70552e3a5624b8c9c053838afa28ea9c0d08d2561) (ReplayFast.packedGroup 6 0x230c45d8e8903924caa135c235012e00ac870824f0b4a04dc2d184cb13b2089c05686410c9209ac3499265059a0d9c14082d7056615e493542cd8b46132c2d2813721c2093c35d8f9b13b22cd49a893491c9a23fc7f2917484d7025c11a802b21c2093c32086bb0c92168c265822704d60a043b582950e963dec166426b846a025c0158b35178508d611a80971e8214148df42358a0a46fc3e48097005602b415d822723a609ac28290251c1e16a4098869d1cca46fc1ce806d08a20d7425487430d3e00442f085df001a08048b482a3046a41c2812c2d72386092c1b3839d04ee0e448c5869f03a21a7425484370f1e06e48124505805602b42825223950e47e62c589fea3d32a3c2c08a6ca3a7025c01586411fce09aa8e1c5a30b4a1394098806ca35b0f1452c5071a38e342a135c02b012e497c70789bd1202178c1654227812e02b41138d5b123a09ac16b8257001a3d8e09b836e84d7089c13586270056025c15d8f6322ee41c4343845d05d61e3a838c43722ee41c24e0c02b012e270487051959d06463e4de90729ec7089c7b180970c4e00ac8c0d07322ef0b643c74f639ab602b499f8735093a345c242426b844e00ac04b826b05ae2f0a135c02b044e025c48e86790cf6011c6ad82bb04d639743e18395073a0e7c1a490e100da182c2ef85e508ae4a1488789a51ec62592135c02b044e025c48e826b17863b3616c907284d702b439a8d1725a5089e015826b012e089c33f930f1d06399415d8681137a45dc22d806b03da3b328bfcabf155228ac70a8a10a2ef10dc838c95f11fa230c45d81c9064e311431d42278056025c056822722aa04e428291bb25193bde28a85190ce5089e135802b012e0aec21b845f08ba0ecc6d5806b0d0e26f473285a303da089c9468ecd8bc22cf616b8a098c564794103800c85971ea448242278bee0b2c3c582268597282431591e50cca0982135c02b012e02b432086750596455409c850504d527061ce87c89117092c0df45058bc64cda165c679012e00ac320867524ca26f473285a3044e09ae3c782d72145089e3c782d706a500ae04b834f057610dc29c8547044e09ac165845d07661a5434d85051c7623f4461802b1116436c00b88bb079e05c2282c227270214122f8c9df133e2ac450c8171146514162828547059614e4113826b08ba1a54839874308be01ac15d869b03da01a46d583b323c61e3404b80ad26064c2c2f8935307720944403836f0b3a4632282c227015a0922165c539044e151c29f80970d1e49941658e3b1a510b2e11393810f12089c29c86491cee13ac03580690a7e09ac347848924ca1a2404b82bb015a14141248743059517c63c6878906d234b42ce91ad23c90b2e3c6878926064c2c00691e504a234b41b783b90b3a3b32135c6770d061172113c09705963d0404b82cb0f921f0c13585390be20ecc2a38789044e1ae435f939b0fa23bda113c26b0be21a7c04b85391b560ecc8f18547057602b421b8a09167a1d0c981930b138200344b8822f044e0a8a59ec929059528264af88fd1186005c8fc8900859702b404b85f1059614e422f806b0576117434c81ed00d236ac1d991e3167a4c0c5044da9a552285a504c78d0f12282259ec53925050b2e13585390be211742548dab0766478c2a387890576025c056869f059641cc9cd874326064c2c9a989c104a2080411782a2859714fc29c83b30a8e4ea429c845f00d601a421b8da90a0a2cf44e080890bee1f748c287f507720b2c6969025846e0c2c7dd9186967b1e344b883670bc60ee43fa86128a0b151c7ab426b8a7217c422f806b1b560ecc8f1845d0a8e025c15d867f0d0e07b413587c906e20e542829303167a356c71d891d26792cf698185470f12428c9ce85e12049141629c845f00d60aec22e868703da19fc6d583b30a8e1e2404b80ad267e2cf447e88c31a06005c45d890112c21c2489f426b8be214e422f806b0576117434381ed0cfe36ac1d991e30a8e14fc04b80ad04d64ea42a3878d0f12428c282939d0a7e14e42f086150c2641c440550a38102020c03f926c84d717c429c83b3012e02b41354d1b878a295a2f8c5470a7e14e42f886791a5217c468d85390cf2116427592650cea19242a3853f0f1a025c0568e3b167a4c0c9ba92330bc21854838c1a31a154096812878d0f12169c28d835d231d40963c687890cca14640df8ef786ba169a59ec78d0f1236a459e8d2d1dee479268dc5390a8e19e429f8d29012e1f2429c867908b213ac93286750c92151c3c68789015a38ec59e9303246617842d3835d037e199c332930a967b1e343c492bf06de06fc2ce86650fc117c632485470a7e14e42f88b3d1a3634a64b288ff0af625a268dc0970a724994981845909d601ac034853f09121e343c482bb015a346c504cd290772202430985e1141134a6981878d0f120da4696859d23ca184c3b3930a9a3714e493280971c764c0c15d845909d614fc24486a51382178430991ad0fea46548c28d1b249a1e4a68dc8f916424aec3d2938c967b14e42f8845909d614fc24492650c92151c3c480971e8224a498186a527361d0c985926b13831e343c48d1a8be314e404b8453215e14fc2a392810d16114c34984a50f1a0aec04b80ad138217c42f085e50b3a2cf400645f1894a1e3404b80ad0c2a184c8bf840f0342))) (q (ReplayFast.packedGroup 6 0x108c2d5815700da4bf4976922ca49b0b448d0522d96ae1e949168a8e8ef319243208ce9044e00ac27887790d1e39dc93285450b56055c03692fd25cd48f67c682d113a11de601585b919d2089c01584f1015a1de4036813102c632dc1b4878d05ae0b642d5923d099a132c12a8d49238701fc9264779815a00ac3208779238611247d591bea49b393491fc00d24e1470e674864124ca48ca3bcc227015a009c3248ce9044e00ac278868b24ca11642a284230b56055c09b806d247e0e746e087770ece470c3bc523f99d200ac278868b24ca089c22c85450b56055c320806d24674bf48df522d9f722afa910c52b261548560ee82f8a3e32a545398be11571474e39887df0eee146a7d5d2fd049e16642658ccb1e323eac1b551c3848e4bea8cac03b006e15da8c7c80f0ae146062d58ccb1e320b6491e51758cee1a0c230513d8d121a5423050b984e21afa855cabb14322b0c5308a4b243a41c6591885286a742cc1b5422786a602b4124802b0b72089a432c7fb10c9409620c87950825089e812802b0b224c14214822718b140961a986770c8240940158591272d40961a9802b09e21a2434a85b508c13dee51b8a0714d6214c52642bb85360aea7abc58715010d4e01585b906a6178c8df4ce98b6a00aa1a9c353085200ac2c8936518b10d4e01585930b1e02b404b83532442209c2df92f519960b644b2895f1a9248fa1a9c4f10b1e16d422f92f505b20b5c839807f06a5332e16b824b06dd31662f085e5001d31165408a910afe27e25bcc2d1071e0cdc1b3828f082928265478a0914fd2cd61ad92f1050128262bd89c18afe27aa113d365237d00ae01584250a8a089c2d14907964a4c82282d0b90c291176674925c846b0a043bc877b0c31089e01584250a8a004c11a82270b52399490a4235844e00ac21484250a8a16a411a87c8879f1f2422590aa844f178c11342bb852e19ca159c581151509ae18c831d140908d61ad878e844f00ac2128429037246fa0ddc57d150d06e62a28e65031a4d94007402b8056025c0568227046a06e48e1839d266e46fa0dcc1bb2702025c11a802b044e383c2d4835b026239940dd834f057609ac59982b30bee003416692f50f1e06cc0dc843708ba1a6c8dc87a51456273c4c78ab3155228441e78abc88bb116c350806b07723bd415c834122790b363f58cea8567089c8df42ab951e15fc4fb426b9c1e26f47ab4235844e06ec05687c92725089e0dd802b012e02b411a822713b2168c2d290e113822cd409b827b04d64b343f0426b89ca48b4265809720e618bc5049354844f06ec9c080ad012e31141138235037609240568097188a463c13580ad012e31140dd802b0a22141474186831f561e3a135c0ad012e31140dd802b0c8219dc0c68fab1785089e11a81bb0056025c34486951d0611742d4835d0d7a1c943b38cff044d08d60dd802b012e02b469082350f9209ac4ec85a321c20204041824f177a09243a592970cee3a0a135c0ad0376092405680971a420b348c74235815a025c69081bb0f92089c3f582aa844f06ec34480970d2a46520ddc235044e00ac04b82bb015a10dc13581bb188a0acc48390250a0a26f42d48e6512be23f4040808306ba0c4c3c986bd11e61d2c5fe87d10f86327a483c0ad012e08d41358c45120e14148384907846a00ac0c68227056602b404b826b188a1f247bd42b3815a025c11a826b188a00ac66582b316f213944de85a906ba1af43928767120a1f0c48342b3999602b404b823504d631140dd802b05760aca622ce3b0b3e1042159c371056614144de895f11fa4a7c45d45058f16167c62c42b3886e311427283b3215a45d439285050d760acc127839300d945d6622859f1d9a0dbc12782550d6a01b41c982b326664a12665c26b046a025c0568d2119962de42729071937a1f244ac87a30bc62412690c2d71a41332e11381bb0d4609ac11a8097057602b43e4843719961c9428293230565332e21b918f09ca167c1b4836b05b2093c159806d034218f20ddc26b046a089c0158097015a1904324818d03761a346659025988a139485685e30af331142cf8411031a3eac1b7824f04aa01b40af90730af24a127d5c2d906b202047d54ccb9cba332c7bdc5e30ed74e54166c59f1d9a0da20ddc6490c8209ac11a8097015a06ec72e82cd0d161dac665c2d704ae34b40df476b8bc6463c2cf836906d60b6412a807f250e23fa166c235037639740158641031a19241358227012e02b43528455059906ee320826b046a00ac04b80ad0ed61a2c0dd8c4509ca167c9328411215a3b34622859f06de093c665806c988b16a41ae86be837700ac320818d012e1c942fc85050d764cec04081bb17851dae324864104d608d4113802b012e02b4352845508a642b40c682cd859a4e542cf918108230b5c2084579830a02d2166c5f90a0a0d4c16b82cc8a0b17e416c813901164a12135c235044e00ac04b82bb015a10dc4ec85a30b4a43844e084e5099604dc127826b0a0a2de43b5836705ae41344af8081062615e23b5c24f026e276459a839104f61dac8f8862f20e51dae09b8f811c9a2b442bccc45193d141613582bb046a025c01590e1049e169409b85a30996089c05684370d3e14141b38bbd25e21dac140450593b22cd41c8827b056618bc166cd931b8a0032159c95f11fa) (q (ReplayFast.packedGroup 6 0x29c441387c30f920e7c0368ca112be151c4ec91390bbe4bfa725c591157e2adc071802b0ca628542bc8a2f0b721f0c4008a5d1d261daa2c8c0e30056194c2bc81c10b2207540ef88270f861f241b8839f00da32849058cd785b2151c3c74ca18a8a493426086071ddd1646071802b0ca615e44f087430d4a25f465081d9035a209c3e187c910020dc41cf8ddf059e01b43c9852d11f613dc41284bd0b220eec3d49241157a37fc5084ca18ca615e40f2827b17db16e43e449e19e82038a47ecddf0f5246b4979476b83f227845f6459185ae0dbc15181370019163e16c8ca08af323d40f1882681c700ac2c791bf0c4223f43b58591196e24142a38cd701c615e48eb8187223d32de2a292828ed71dac071857923ae061c92148fd8c420b5c71d825724e2131426586bb03b201b43a5813123ae10423b5c76b0a8a151c4af476ba506335c4af4591a37e1884015859105a2194c0ed926d178516468df86210b1e23f4071857923ae061c953457981c64e54266859f0b36164426284110af21daa47ed1bf0c42163c01588fd11f22c8483587a315721c4432d81ef196e15142a390752736095c26585a1250d32de310928319ae4e6c4ac84c509960b5c12b8cb7037d23f68df86210b1e1e4c72585450a8e4e6c26585a1251a23f2725c58f0f2646fc310802b2506335c9cd84cb1c9623f40ec923291fb23f403f8081232a0c9c8f8869311754a3612b928788221aec8eb874a996f076435d90e100da1d2c8eb8cb699af0b6409c8ecd13b216ac97591d7098a132c0368cd700154a0e26684350d72145c9ca52719c76095c0df84cb0d760a7c3a5526d8a8a14e429f854724fd49ae84f855ea2eb0b4409c917513b149a62398434a4bb1514926c5a50b4604c4260806ca417251447e516f84b648143c750e9a3a6168a766c13913b23c648e94be9a3a6185a238c471010523560158652881f184c20786148b1f00ac34691bf0b1e18848e18925223e482c31091c3124a447c09b8be9082223525f4c3bb23b12356329822792fa089c0f2458f91aa46fc310868b0d1a00ac5f482d10ca6078c0ed8ecd0a060e647c6916f098a1da427b858f0f1d3b3631089252386003c9b34dad866a43a25f4c621124a470c5f48af50d7e167c953818708223b341b748d5a37e188449291c30d161a340158dad24862354905c2d10ca6076c9264cd78306482a46ac621238624949218653026e18840e0897d15ea1afc92e84c503ca01b493482d7082245cc871916b07a605e466b88d4a4d325f492e81e500da0b5c0b1836ca4bb09ec0ec836d05b2257a921c00b1c9936b68df86210d1600ac6d6865303c6076c1688621124a470c92191f1249b2f0c2a2854700fd490e29f9232a417058405a4dada37e1a2c346802b241636b28f8c00d001e49a26d6c6210ca6465c8f88daca467474c87051f192fa1aec38488f916421e8c8f8520b8c421a2c346802b17d214fc8e18af5090e15c2492c7291249474e2db92c88aa3003c6f18550a387132c39386b8a32f14e48cb4dad9b5a1e4c90583271441466629c802b232f16d42ac518f898e020a8a8c4c7001d33ee67d9150a2eb16ac2738f8d1f772f741b6829904b5235655b8a83142a29c451789fb061e07e446a4d9da31e4de2674cab9142e2b2c52f919914612ea613d83b88ef3237c4af92d11175091e29f85ab0272092c123803b08fa2722113c27b06d502b63118625006d025e19b899c8057127404b802b09e216d48ba4097805616e4056849d044e025c69387e126121cfc825802b0ef2481c98289c98a8a003c09b85aa812f00ac2dc8227005613c43bc8ebd1392025c0098545084a16ac0ab901302762ea42da92e0939333a43bc802b09e23af411383b31392117c2a2857116ae16ec03692fd0f4645c26a0c57d14f51de601585b5093a19e43208227005613c493284590026151421185ab02ae1de4809813b175235023bcc06d0a8a4bf42b88b5725861e94900449d805616e40568d9d04921de4674802b09e212746ce913d08be151400989c90766089c9214d9d99d2127401584f11d7a36749768fbb16ae49cc9a04fbb815a00ac2788ce9093a117c2a282271d7a367497685bb00da0ecc2d5801323c6272421b813725fa470c34f8ec700da3eec7c681dd24993eee5ab9197230e4c447dd51c3a3a61fc400787330fbd367601584f119d2127422f8545044e16ec1d985ab0026478c4e48ebd0ef204ec94a808702ea186c8e18d9d27291de601584f119d212742dd806d07662724919449d8ef202b4124802b09e2089c674849d270a15142128779227a004c32092438b56055c09d8087272a48323bcc02b0b721de21e5c3cb1c7148b652187a91495335e02392428ef312749c284490846109467482270ef2335c6a0cb5724e64b0a56dca0b11722a323bcc49d270a10942a282270b56004c01581570276021c67484230c822b6c9ca8779230a49cc5ab4adb893a4e142128545044e16ac009802b02ae04ec0ba8ce9084619249168d4115b61da430d522d8b561de48e1cb5724e647423bcc157202615da24ec0ad0ef2092424e4ccb8f1a165c78c449d893a16e4015449d8ef219046748227005613c4056925d093a129422492ed245a35547c085bb00da4bf42cc8ccb1e320b648e1525d8ef219046748227005613c493284590a8a) (ReplayFast.packedGroup 6 0x1b5c31b43e58b721ff4864438189e612721bdc5b507ca15620fbc0e30e9e46fc3d887a9139e263c4a58aa9156628ac5088e0503920c9c3618793005623cc5fe8c010c76273426f8a7f029a29643ff81f704ba0dec4138a43072a1f2a0fbc3270db6237441880bf05c505360e483270f2623cc5fe863b1c0a137c47c8b21179207dc47d88251802053438e83810792099c36d88dd1c4220c21c0c327106a236c85086da83e70e0c1f9414d83920c9c3c988f317fa18ec21e88f91642300470281f30702053476782e2939b16fc7c187c9016e2732631c15103492ca63fe8f2c93db00ac2ac49138b6a3cb2202c53322c108c60e48c34838f44c476e89ec81c7071c4898231159a071c3b38a61080a188437280e30ca6292c0e08233146632745948c4e978303347c14405846210143498acd23ea483429f81c701c62efc2e28131178110161188c63159210146d190aa9bbb06ec54b4da384622b340e3876701c62efc37c86470df63bbc91a8a87019e47e2202c23114c2318c5648a19055e2b3455d8ac30e1628cc64e88f911d21d5c36180e3241908ce9429286846310147b48767038e377437286210ca610146d1869303aa077c119823120ca209c2628e5d00da057c0ad8f832476048c6854da38ece071c6ee86e50c42194c63184051242368a943c1e3104e39726d1c6e517da0dc46d1928584f61b9431081db1c1a1314832522d8f5628e273fc5391cfd3776202920c92272004489463f8f5648b2202c1c701c61b9431f8bbf0df2191c09885c5073e37046ee82d11f1e2e7c786840523d60f9c938c0870bca10c26eec1c701c62efc2e2813118c61b946ee869324e14a063d48fb8a4e347449bf871b0f5229b451583130f2623e45908be1151e14fc5e04ddd838e038c63186e5234e1c6c6ee88f916421ea450888b91565318e0e386ef0b72318a726c7a71495071e0e38e4d24f149b629f85749d3b3a745484fb99f722a3a935c6470dce3e22569c53915a5491651b8587147148ee2ef92198a7e354c2b9920b901e47662d185ab0b76404a8c7c313143d45be2c589e4a1b7436c65a88de9ddf14e406a926a9c9b071c8f04ce9943e160451147798a7216d404c47678c8a1272200c7a323bd071e0718647237e1b9c6e781c702620b447c692bd06a70db43588eee838f038c8df8dcf0dd21b9c3b386470c8a18fc2008693231604c40a186c31bba23cc47c88f1120630044748b8b23a60d4c6748e4d13be256c4cf8acf143229848ec8a3315920abc1c28fed198e0f0c1e08757038e13fc26c883686a742cc77786b1099a0d4c1b6858f07760b5c3bc4e4d8262202c7d185d71862056c5f44ce99c9a1e8c6748fab878a297a200d18b0262100485991d318623bbc35884cb099a0d4c1b6858f1e8e0f4416b92909ddf26f42d4878d0a8a14e429f836d04ae4a02618d0e10b4e1e34358836c967f0c4c518440182622b443c988f91642474c6188401167e15648ae4b3f8a724572200d0e10b4e1e3429f90750d622cfc2004c3195a2474c3c988f1171623e4590880b026230c435884cb0a6a3e8c2eb8eee9f4741ac3d18ab91f46297a777c13121c21e341b68e9382b61862618c5a90a7e41ac3d18ab914e630c454a4e4d959e29844918a329c970e4413983669b3b14e42ac47778a7e36723b3c0e30dba46fa292d09f1879089e113868b0d1a038c01586530a4a076c3b383db07aa0f743bb8cfba50a27623bbcdbf13c11d9e01586530a4a076c0f182d1044e038c3b38f8d071e33ec3bb84f71c9645bc1b74e4b9f1a12f41c781db027204dc1ae8e4a99f7038c726836f04b633ec90284e30b51393609c813706ba36fc725c68b0d1a082c4f0873301020a8c260877b1ddd27860078ffd1c9a393c6f18ffb11fe00ec5c18c49248a25a23b3c2d122de0d9a292c02b0ca6089c34680e312fa392c0f285250fe20794008897d13c20f6c1ea83570ece0b1c59887310a0e1e0a4f0c1ad05ae0dbc098813717523a4c00685f713c13a4e39982bd0545149616b802b0a4a0db43bb81310f1e01b42d084f69c971a344be80e304f607642c78dbf260e1d9e1dd83db07ba1d9a6dfd18f24311d9e7fe8e4d25a2393a2cbc8811c6116462fb9034844f038c3f8822689db160c71f42278056194c34680e30b22089c0f181db0b2e3e341c784ed19f61d9c1ed83dd058e490c650c7310f051d9e3b380e2844f089c8e949e18e621f7a113c68d12fa038c13a827b03b22f4c113858f07b60f7472645918056194c2c881e323a51d9e168876706dd165e1688fbb0b2e1e3a2c8c59101c5149616b836d06ce04c41ed83d5232201b416387310a4a1e0a113c2270ecf164c01345918d1a25f42f191d304ea09ec2c78ddb004e0eec1ed83dd17a6393c5778ffc81c700ac07185910c42194c2bc88fd0ece32dc4f088271cba0e7c03684c5137a4e6a4f0c62104f64bac7d58e5c8ecf1884346876712fa1aea47ecdbf0f851646071802b0b2227843c486230c4a241447e869319421f0c4ec85df2272499a650ca75159a16fc2c38a8693c3164456680e30056194c0e08579146623f40ef88271fd21f2247ec59113c24dba2c8d1a711fa1644071802b0b721f0c3498789194227642ef9139247532863128623125923f607185b90f8623d440088fc8b23038c01586530b22392c34981d503be)))) (q (q (ReplayFast.packedGroup 6 0x16148e25135834601040918121014603cc1898a310a7e1eac6a98a4908ee11cc01d8e151bc608061009134a61b11448cb4fd98b6a14e48f98fd9232e38549b852fb82e64b261898302a57f162c4fc524d84ae06fa48cc14d1016038c8c5869d1232342430487a314be28c446e8c9c9a1316d429c87791d72156406a84a51df924668c589190bbe2e5e9268d0892334a1c5cb8d09029a246294ed17d0c2524668c5924d231647fc47c8b2120d6246460b4b97972e4a1a94acaaf24f31e9c51f524d8afa47125cbcb9723c147ce68c92c69a83077429f81f7258e4afc7c480110c5e4ce4711935125d12e5e0a6880b01c6462c34e869f172e29ec6a08a8b0a7e38546688f8f067226c25cbc0e3029a462c34f869d101634242be8b97238a1e4c29f830b19a23e3c70ac1dd03a6474c92689d920e533462db852d0c252e5e2be91c511e62ff446d88f916420f9438d86591233118c6a943e58a7e07dc1f289d90c2e169487091a320e605d41cb81dd26a618bc8f58d2087cb0b442dd85b723a63e340ee824f0b1e46821bdccd10f8505360a683e50d3229d41bd8acd0bbe47ca1f2c3e5029a038c351837b159a177c54b915d0b6a18f40d1929c87cb038c0a6837b15622b348bd88f317fa236c8cb931886f70f9448c837a93bb1ffc3e5841d033a30621bdc14d24f205341f280e3159a0dec5cb929513ba385434c8a8714ea495c8f9529593b24c4465f90b3120a4536370902c9c2b2b3470a89dc972f0f945cb839123a5385634c936a972f05345cb437b829a0f941c78e151f2e27fc2da931106f62b342c68a749c2b0f940a68acd150e15f42c58a97229a27fa0d9c1e7036606bc9544b97a5f645c21f2c14d01c62ac45cb92950b720dc456683e514664c9470a879310ea286447980b717fa236c7c1869926d90f961f28b96a52b2e5c3fe8c729d2723d43b68f3c972f05340718ab1159e4c346cd8acf0f4a2b0c5cb90e30dc624942da89d9187a4a54482488b85ae222a5cbcacf0f4a2b0c5668a87172e4b243b6876f04fe3a4a964cacf0f4a2b0c65f89d9120a2a1c56692c9026e169498bc53f21192e5e56783710f4a2b0c0b18ce5124a4c5c7c684e71c7641d45cb8904a62f28cc992879311e630042c382df14ea072434c8a18a61b05345678e4d029a4c34988814d22e14c464ec8cbf120a095c16b8d2106da05fc0988ce525914c3656791710f4e4bec5255309a32e2a1a97dc5bb23a6339497d824f124a1c9c394858f223e241409b92ff85ae0db297dc24f124a388c2c78904972718ec5c98fec9c3f061c70f52f585320da228dc4bd09ee1d7c28d52f38b7e30ec04d87c3183233440aa91551f054a7e5fe88da85cb0b94479523ba1660f4420c506180220362742c33303ba08da6d1d3171b39017e02f917685673a0c73f414d8566053490643538b0e26ea0a6c14d0b720d4a24ece850b450d4e3fe8f3c8567368c0a6d1bf029a12747b4414da0c2038c0a6869906a629a492b82b286a712741a9923b0299495e2da93791d06465a91dc6990b0248ec92b5295826e4b2224ed06101c6053434c85390b6a367424e8e831e5233921a9c14d06a61a649624353829a41841a98699231e23743c949eda16648d21a9c539252a427c1a986e113d90d4e84f928d208a01b41b18eef06a61272830d29f20c13f3e2988fcea52b1b8c94a52f1833231aa973ca4d0b0e293a96fc7a514fd4b4e84f85250b4613143a28f82a59318bc8e192c90019444e00a862d22254b3621f8a4ea5931ca499d428183a209341404f6d867e3db2961c62d099a260295fd195258e03147ed52bb8dc63a4e672813123a63a4c618502d898a38ea766c2d91d9a40b400552a9a08a131435f49258c5a13348e1892513914a9e09885aaa08b0b44822806ca53f053434c87a327214a561cb82c1049e0774140435385a23e341a9414d829a3da47a092948beb04e416c8ecd178e0dbc2fa82550015364e31782d71b254a560a69060a52338ec69084c5216549a616c8ecc8e3b1c742368658a1c7427c87141f78c5a1334934414d83ee053494886e30eda1dbc672909f25294a5e84f853901aa156a94ac61d02b23ae2948d19902994a16047809107e945f62508d52829b07dc0a68da3250d05360fb8da30299393e0058e4ea26313ec32c4d45a46a35148be4aef9c1a1f220a6c0e3029a18263d18aae829b4a1418e81f701c61a8c2998fcf15de177c2f285e117d205348f087a314be402440490b30e520af41e8860908312fa64dd857d137d05363a78d0907d61e4c47c8b211dba23cc5fe8c1f0d520532577c0e30f2623e45e481f70d4644c4577879311f22c842998fcf0f462fa452f528d9f1a0b4491ac36906ce04c48554aef9a121e4c1f588f916423b744798bfd183e14cc7e786a90e9e05363d1814d146248d457752878f462ae27e7c6e100563f3a942c7a3142d2616316898497d32fa438488b8a46b0eec98682d11f1a0d9c6908369049e079c3a282fa89c3138431b51f98b1627f2898c091011a3b4e0fc821c97d314cc4048be90dc63b4a5f4c06d03422fa2855c24f00d93f3e37084c50b6e13da76ec03300621972767c82721c1368e2dc91f6939b131427b49b18b1627ca46ec8f317fa465c46dc4371362127236dc26f1f9d07de0fb83e5237d0dee29c837a8daf03842bb44df8882) (q (ReplayFast.packedGroup 6 0x2e844af89110bae1eac3e78a470776104202ac53f0bbe3b3c7b4404f809e4dfc1f2804f029a3574071869d0702030c2dc8ae7145227d4194879311e62ff4361858b14fa14e475c91971e0e032c22393571fce237a027c14d01c61a741f2838101861a7c2478d5d0b72287438d8b4f0d8608448e5804f0f26327419489e91002015474b8d0a80ab177c94e404f91e623e44788c1f17fa23a45908aeb00a6012402780550c6e1d5c3aa8edd182e305414284fb0a3e107c45788b5114e20d4438846f05620c641e18ca89d2f3ae48cb8ff726892d3e89a8eb9232e39848aa4a1d829a038c34e83e50702030c6ae86c315ce050c50e848f1d2e307c3c98c9d065227a45a788010bbe34346854c1f8e2223cc47c8bfd11d22c8460f86390c6e39d43aa8c170396135c74c4e9793f20ca43c988f317fa236c8cb8e96943b28b44f2858b1442465c49084a9143a419c19787929d3313ec74c4d5d818600ac5e391971ab944d68b78a209abb44d42c58d5ca26b1ea44fb4bc7818600ac5e391971a152f1e5e3802b01860f94071814d0d3a14fc89a91c1098a27342d484a11de615d289ac0e3029a1a745e380c3005614fc0fb8d410bbe4abc2d28c6322fa18527edc24f0b1d170e2e190ad0f89030e1f280e3029a1a7434f8b2701853f3614b81b5041d2fb609c8082964f0cfc02085b91002068c30b8e9b0bca2692061cb270186469a593c0c326fe038c0a6869d164e1a7c1c080c3239601041f291350d8a29645158c9d11e623e45fe8b211f9a1eac29690ad14852c9e0618bed26fe1b0c0a680c3226a472a061c3e501c6053434e8b271fb6030a82dc5c30f853f6e7ed8afd1ed13f6e2dc802b1a8242b47b440c3964e0f942dc8bed15ce1bb40618f689223243c48888cb110a23a482d40c3833e04c461881650bc21794061924304aa0db43c682d70b523f66266808097db2fb41f24b279fb63f641f28b270d862bf48a74b2781c6053434e8fdb1fb22f1c1c083e500563504856935723fe1c4447988f911e22ff44748b2115d6307c73a8c15182e118c90887ab146a286c51d871d08d60f1459392c89fb73f645e3838107ca038c0a6869d14b628b4192879311e62ff446d8fdb15fa4d627edcd41215a4d627eccbc707ca038c0a6869d0d3e3f6427b87c90d863f6c8a7d357226b038c0a6869d0d3e01041c0906723fd43960688eb8a1c715f451150678e2223cc47c8bfd11d22c8482dc7550a3a3f327edc19f00ce01040988c3102ca177c2f280d10f8e181c4d2830b0f2623cc47c8bfd16424e9c7e6c71111b63f32683c7110c72231c5fe8b5b11ca196468387549fb313dc3e49359033e019c0988c3102ca177c0688e9c89ef2b9c3e443818702469c1c0814d07ca038c34e8e1509ee3da2703c53f26f2177c27491f3265e1c025e3c5b907c924c675a8e1487030f941c083a5064518fe19983a50b7e209c2e281dd25a90e061c08779232e236c46688f923dd0e061f28bc701c6053434e869f0702342a2b5d1a1002204e4786422b997e01a457783ad05ea0bec11580c902a624c42d3862f0d6206fa27bc5b900d22bbc1d6806705a204c46a2904518620a6412b85e10bca419a1c0c33900823ad470a863f1c1a0e04706852d07363ad402085b9095e123427b86c30f7a381c6688db30a8a15ac9938fda891b12f4260848c8c7f16e43e486c30c7e07748728e068c7f0bd4168863e9c0f07040ee863900da231c2968b5b095e3a7470393a69c2b16e4573802b1c2a1f2275ac339019e067c47b4e158b72416470687bd1a8314b44e64bc787ca038c0a6869d178e1a7a69bd05b20b12f1e5e385df2596465a5e3c53f0bbe16e42d2937907662f1c6848d3723de3bcc47c926d0f522c842318c17156534de29f85df23e616e42d2937903ee13147068aef0dda2b9c3a2812f05f6074c8ca4d09a57e2a025e3c53f0bbe47cc2dc85a526f20ce45e3920d073623d409882f509d207740364bc7867214fc2ef91f30b7216949bc84c51c1a35043a291cc923307dc48281390bea2f1c1e983d1223d20f64c090e28c1318bc12b82d7037e07bc32d92390e120c041dd8cee8a9f421484f43e58c120f9493e814d01c61a748c5860907ca153c34f883d13fe16142c58a97150e177c48c483d829a038c8c5860907ca153c567869f0ef22a1c8ae857d152e14fc6cd8e151df1153e6248a6087cb18240718ab1231623cc5fe88db07ca2a5c2be930887cb038c3048ab111e62ff446d8acf029a2b245ec92f911e22bac48186cd23161a7434f853f0bbe0f9451987a70396292c2a791bf03ee20f44ff858b150e16d47408ba0907b28cc19f81a30082048c0909239016e03846b7830310ea3ad412b83bb1a6d153e519895b13be29849928385124621d426e814f0a9e22f21f2c0e3029a18245678ab115922ff45ec81c10d3e0f94199883d1b350f96071814d0d3a177c3048ab117fa236c567869f10161e9c6848a4b07ca46fa46ece5111ba111c96348dd9ca202648a790e68c13038c46e8608936326c453d48dd91ba4a1a48cd30d1fb1237648c814d01c6462c34e869f0f4623743c99135238a480c2c285390b6a27f404c8b3ea26b177c89a89fd0b160ca45429311146144d62ef830b2269237656388f91642305c231928f238a15f446e8a84a63318542529196a6234c343bc8fd913fa) (ReplayFast.packedGroup 6 0x31247484e0798923fea6e5c53f0ae6378c07991ee980f1c2493988f91642301c97643b595f609c41da44a3809e1fd44f082270fc2128c939456b82f2060c09044a38776009c34e869f009e14fc8de81f7186215cc9768c0b01c2378c25182931b961e4c8f7830b15a215ac0e982369b9723c457587a7194628d26aac00b001a3d344614ce38666074c17e4ca986664a82583c4c5160d2c8e37e919893c3009c34e89858b6a2e844928175263124962da922491fb0f5c1ec9008913f0afc2094227844e481a12cc527010e2cc49459372846b40c46854227809e132c39d8027010e09643458d2f044e1a742938d55094611dc11a468b80d213d49b94235810e132c3c48ae50b5616ec307901318d608d212cc027044e132c027873b0112021c34e86b90d7a1e24317825915ca16ac033860d202631ac985860f0ae6128c11ac11b1a15089e02785390b6a2b92013c04f0bc6013c11a8ca90d16009c4c2889f044e188439286dd1f02249435d924304ae325a3f2c73307ae1f7a22ec46708b91db63d68abe88bb214c5918c5c804f08d402780270d16178c22e468b8dde1f9222ec235004e013c345845d113e1db4113c8fd044e1d7c3ec48fd8eda013c345868d0c4618949838ceb192e0f5447e476d809e1a2c346876d0fe6089c3118625260e325c1ed88fd8016278244fc89f009d117631087250dba3e0449286bb08ba095c47e91f1192f0f74934807e91fb14fc58c85508fcb1f9447e445d8c42470a013c04f0bc6013c22e802698df05d40a891fa97a705d4635445d809e08d43b389851c0e372c64b845d07b20f5c5e985450a8e3d1493f4bd397a6184c2d185310a56338a5e9d1d30b7616dc37982c317a631ba22ecc9707761a2c346845d11e22bac7bd85811c29389627385aa9c2b389418e8a0a9c0f1c9436e8cde9b9708d46d7c767232d350661e8f8302fe31aa66fc62123ae0d8e35d8adf0ca508d602785e3009e009c11a804f06c60f6c1ee9243113f26142c8483d899620f21b1c04f06c6178c02787e5113d1aae2da8b26893b0dfc66f43e599ca470a1b1d341046b013c11a87f30bc60d8c64b8d3f0a663b1a1b1c04f046a1fcc29c85e30b6a244c24e423587ca013c65489850d560d8c11a8c970f4a480a1f2c04f130a08d464b83e51f710d8e8ab88271d2508d635589851952013c29c85e30b6a2e8448980990b4604dc09886a3034a18643b7876909c61f7c7c6806d06c6077411a4c6d801a003c46146ab9a82013c4c28c9719520f946d7869918da1aac7dc4c6d98da013a6d7cd41009e261464b8d3e98db429c41386f7073a31b264bc5f3192d35066d78699130a4bcc1f28d409b5f013c6aec5390bc616d424e4d419aba1aae74488f9164235043d28ab91462285c45c86ab1c0935765608a2b14b20e148bf4d418f4a2aba654c04f130a32a42f1889f8b72227a64bc53f192d31be8fd800f18dd227e3ec875f113d338e8a884d099530f949034c97804e4bbc618c5f319c5307e0d08618978f0cfc20d4b4f87b6364c0404b278a721694514cc6b0abd06e631684cd037128763c48139192e163a4fac5e30fb126c635d878b06dd26163f8804e9263019c77749118be61f6246dc5451309229e1ee9191001e002c4b247af81e200da2b5c5f3232a03c42b943e5809e1c941c0c5e3050f1fc43ec4285964223a438a865b050a1d5a0a6c24f1fb62bd448240e381720a1a027c0e3009e053456683e50d3a1a7c1c08b27100227fc6e58585152d0e06071804f15622aec0a68ac9159a267c4ef83e50d3a123c34f8a6107022b0c362870b0f5e15ac5199325193a3a9478a88f911e2135c4748b2115d61d5c64682a9083e229a2b5cac314c216e45648ab1159a15ac29c9197013210dc4ff832f1d4915ae5308acd241a2a1c6808ab115922b0c36285b907360b4446d89ff065e31d40e0856a91b70ce4703908c8f5f2b0c38586c514c2267c4ef848f0056465c54387af14664c9464e8ea51e2a23e44788441087a23a45908aeb0eae323415488a789f6147c45788a7106a3d7c23747af8b7223d49064381809e29840718ab1029a2b344cf895b13be0f943d8869d0d520e043618ae7028624445199325193a31d447981cb17fa236c31b9197150e030c22080b900b221d41b987ae92230f94071814d0d3a013c56683810dda2b9c34f8931252e488a1c0ca610b7200ac8cb8d41150e2bbc5199325122227fc1c080bd14960dcc9144911959229842dc802b1a822bbc5198c9d11f620944788aeb11e630045fe9325232e2a1c558899f12b6277c080838114960dcc1be90a1245202e406186cf1056212c628901d10e305ac06045c59fee36ba02ad3271f05013e1f280e3029a1a7434f804f155a473c02a8a270b8a27cc194879311f223c44748b8b10e22954400891105624d7a488c8010b7200ac6a0912490e327cc19485b9154e2aac38887ab147e0e043618ae70dda2bf41588757026230c42eb860b0f9e05941f68ed48b8b2aac5538055144e16e43888b2714aa32744788b8b0f5628fc1c08ae70dda2bf40988c310bae3e821c0c5b90056350485740559c2a019c75a92971361013e0278055234d0ac657385c515fa1f1a061c639050e18da02ac04f156e053456287110702030c1f280e30d3a2f1c3618ae70dda01546858eb9232e398406584a9088e))) (q (ReplayFast.packedGroup 6 0x138c29a4363804e025c34787670a0a48646cd8363152a29cc6e7858318da27f265bc2d31fe131b619e80cf033e459207ec0fd01690d8e3108653196e078c0ed906509960d8c9028cb501010d8e3a58362812f31b404b82cf804e0b3c34d9218859f14fc01385050d4215cc2b891f323b211dc23990030f1e1fbc3ca82750c5e3abc6c742759ade267204bc027012e1a6c90c8c6c81eb10fc53a409798da14148ea86a10a7e009c2b8847308ee47cc2b991bd1b421e3c8ec80f5041635bc35986b7012e0f8415182cf04ea09dc17d4c6d804e31b45248a85152a3cbc3f687d90e1215ec539869b142e3d9c52f8feda0e222e2797c0270af629cc34d8505159e009c7b393889e370cec5aa4c6d804e31b419d8b551b35372e5488a810af629ba6a6c06900d613142db8ecf26e531b628280271b361fb47b387d90e121e9c522901514062d7c51a48fd8fde1f743ec873b11f92fe60058c6c8a0b1414013920716862fe434a921924cd2686069833d134134de5348a7b0af62a2a67eca0b14a2288c190863097f3009c9038b4323c12f4e40186950d2e011c1a181a30242186c4d2818326f927862dd80dc939b15ec9234979834604844d28183082d257e0d68038912f15ec51b488d8a722d4c9058cae905b004c07b45058a7216d45d0850517a6156a3b6d25115091b265248a73142e117452f469fa21e0034005800f11fe15ec4b2469d82f2186a31ac4670d92409a25cc5390b7e33f221ec6f920b508ae1878a2e844f1f645fb8d4d2015038e2da85a2804f089c071822b0ece089c5238027158a2adc027862120ce1b94956865314ba08cc5178373087a25e450a443d8c421b943298dcb03aa209c889895f20ca151c2628f448457089c11580e288431eb4523422b84564284113804f0e761cf412c92428457089c523876d044e29748508aad004e1a7434f8a47158a2adc027873d20ce10843c4878d0a8a14e429f854715062a4c4af843d0972074c1158ae7234200ac577837112ba0ef426289cd0d7e169c2558243036a049411b835106160ce444689fb11022c2a25cc95f034e2a4c39e873b2486059c52e8709148e275c4cb8953145e0dcc90d83bd112e3c6c797865911a623645fe8c01110e3fb41be8e310382030c0f786c3037e1f2467a9048887b209c2ca86ed2671108683384b90842419c11390a1009e2adc5568027148e2b144f08a930b72297451783730e7a1cec92181670e12275c4cb89530b4a168c31a812b098a1ab40d3806d0056486c12e8d9d077a225c5418f1b1e5e2fe432c843d0882234c40a8c0106fa20b2210d0670972108231accbf2686169225cc04f0fce34da210d067044e42840278ab7004e2b144f08a93148e29745178373155a1b0c01586cf0da21cf439d924302ce1c244eb899712a616e465f85a50b4604d425c895f034e486c1de8d9d15063c6c44b8f2f0cb2234c6008fed06fa18d441684211029225e15481fd07e2196c5ad889693c3428402789e121ad038e3b68a46817f02fc0714f1b81d602e478d50a1a0ce0b9c0274b07960e34ba833c227268140c637d81d90ca53e0e28984d09ddf296c4298a12844f013c01382271dde3e063f385b905ce3a4c7c1854718e61f745928f8120153e0e2dc87e719f93e0628985a698b70ef462d4f7b863229627a6ca8d0e162a42263c0870026131c09d85aa9e8b39742d2827b1e0f05540364eef844e013c3f385b90c2e0b9c39d873d18de169c775c6ad125103d62b98eeb01ea378a775c1f71d8f00dc2b944e195de131435c44dd89ba1382757ce5b09a13a5e28b8513086a020a749c087010a1d1a724c46325d9089e11392069b1b021c72446ab9096030212cc7f51dd5089e11386ab009e18840138ec70d4a096439e8d8d0ece3a4c74b92029b1b1aac3848ec71d5d337e6e786ad0b763c1a483c00f001648fa355c04f044e3b1c48386ab0fb21fd46c649078c421d9c04283630c8e373c37485bb02563b3c65f85a70f1a151c35891b100fd1aae02782270c42009c76386a504b21d9c3ec87e10fea0eec66f86ab1816191c2dd8cbf1dde3d143c68547120e169c35881bf0f4e22aa7a2ccbf0f1e16940588da126393bbe74488fb104a1e9c5228a03143628d41c28dfe84b31cec2658c0723a60962767d1d320a2168a763c04f044e18843b38dcb0d26474c65f80271d263b1c24392ed1d9e151c777873d23e201fc0ea86531b9e1ab4783c12b0b4d3bbe02782270ece372c34991d3004e3a4c76387e119be1aac3738535038e067c30a4ecf844e1d9c6e5869323a6009c7498ec70b4616942628535251601b2763d1a30a7e3a6693992029d271d9c7458e930d49353628b8d4c9d2f188429f81f70ae61e3c6f1817d01ea00dc2d581b10d5a194a137c26f15e93a4e29c92d31b97077c70c4ca388ee4bb21b1c62106c530c60ed807e980f132c4c046ab9b9e337a113c027009e1a7411386ab186224446039202922324449014c31809e009c34e82271862301c35592729863013c11387d88d5716d45d0918d0c2e05d43554c078fba2786150853f186215cc5a28d4d1bc5089e02787f5044e297c6248227009e1fd452f89e1240623c457588f916422ae429f92ed0ae6118c07086590e121f841dd8ca2844f49ec1139206894718444d24227809e1fd44f0822709461cf46038dcb1c2b) (q (ReplayFast.packedGroup 6 0xf9626592a707c93c7e266825700fd1e8634787a09c83107414984169b33390450d8ef50bc6449c6cc8a489c83390477a85e31e3e449e2dc87f920b2483278fd16f1de9390677a85e31b5d34e60f08f8b15b7090411e8291041d238e4428ada912f0cec69c46c98d922a52432c5b90ff21b943e1479f86821e7a210cab10dca2b0a141c4210bc60a0c205ca410f562aea141c4210bc617842f291271476292c82e8283100e10042dc886508160c8a141c283149628e416e8a35080216e43fc87c30f8e09fc1d7814302b6225c36187f9149626bc495896f1e3e1874522851d0e2248343728a3f0eaa239c47188cb110a2e2c31b8f390e3a176c72051278842178c2f0917d0b721fe43e187c7224e102e5cd84ef0c3a102c3cd51278ff216e43e187c704fe0b7467a83af02b645fc89387f90d861eac9068a610dca2ac421c8b1d143145fe3fc85b90f861b7c906517d884245be2f19150a2cb14cc64a804313a9455e5308c3f13fd45463d39258a01b0f5c806489186862242892c00b001e44928a7d2b31bb144d6005800f001a23fa892c00d12c933f6532837319f933863fb8ce0a14b1a246644f69857e077c7ff4421a14a16e477a8421157e3da456690a10fce1cf439d92431a16446e0cc8616a19316ec6e74d578a66355a852cef526813ce63688f3886ab1b941aa413f802204fa7b5c32d1ed537263fc8dc89b4716fc6d147c18f8234ca618c74f18612bfe8a98afe97231ff48ab8941219125b6400896d17222e6a81dc7350fda1f642f186270bda1f6c0c38c0b0ce63fe414c86c123ae13a482a4b1f860603b40758b1e8043008481d4919a236246264fc00f193d3b3609c8ecc92eb0c344ba413fa14a04fa5e9cbd31be91dae190876a9f770b447dd4fd18c563f42886cde3221942a612b90a8a20b058488250ed9aee45923e0c7c121d92be63588af89e632014798509580d64252786c2d11e1935560078d5499bf179466f4b7987a22de2238d21708e144862ab9344a1f3061c94950a785ae479283ec01520f941de3c691f291bb14dc46e4b4f8e7a2d3a742c2bf1d0930c632b8c3083ef15140fb444d889a32fa823c61f208d413e312904e931b14e483b4409881226321e5c34f079532262ef8c888fcb1fcc3f250318c4a40c2850c5e305cd41c616e921aa0cf1e44989505b85a643e2829c08920a541361ad931ea0931f5c890456d85a2413207cc56d01f12d8e2128b629eb709fc7ad4fff867e3ffa80dc08f01220fda71ec6e51c79006638a80190cb51c7e3898adc878f0f1c38f87cea02b07f432d4f5d9eba193a77acef50ff22aaa4c2c7890a8a2d42282c4e90e01025e2dc850518e61f0c13f898519ea025c1d750038fee1e5a800cf8b03c2090411e82b9041d3fc619b879c9f17076c7c54b05817a0c445824f83a36629ca631c61918c6169a7aed2651e5f4d9456f86be9e4b0d143cc4f1b9b1a1f8277acef524b6009c7774df5900e37d277ac0270f4e3bbc6cc4baf8c1a2ebc25b4c67862e319a777c7ed0f2d320e0bb81a4975f12d4211930493d30c3418889e8956b09ec03640d9814a054c06c4aab804e1e5a521ca13148a2ad45558a2d14b62ebc7774a27947e280c50d8a35227e290a345ca270d8a28aa0aacc830026151c7c185aa812f05540ad84310b4e141c30c4027804e025c34587f90b7231cc3e1827f130a0ebc715c15b0c2d261663985b91c562e6c59b84ef26c24dca345c097004e14163fc85b918e61f0c70684e909de4d843454259855e436204bc09714821e9c55c4097812e1d9c8cb8505012e261490380270d1e48643f687d90ece1cec24588db04921fb43ec873b05421a3c68382591dea443c00692d892eb25d47184ee39bc6002c8e34985804e261404b868f2431261604b8767232e26126d7c7ab1465367e40381a30686422c04389a4930b009c04b868f25624b5c44b868f0f56499a04bc097130a025c29c85b5232e48947418e64812f009c6ea8097191314fc47ec5730ae21fb48014097812e3754282802719121a6c6cf8a49155e285c518830f03f2481c47e8a5f175e3b8a6cfc0270d361e9c80d4c89a4aa322493c4d0787be33560bc908a99133754013850524621b343d38a3b147228dc21f90210e12400263dc00b11852f0692d8d990f5633545584b23a6b22b22477cac70e222b3a446c087268d131e27a8706893b1b3424e44a9950e112e7928a96859f2abc5678da91a0d025e04b8daf059d0d8e3128d9e859f0b3c1b18f1b004d0d8e16780970a0a2c8c013833b0d3614e428283631d064c3c01585a308961c1c2ab908486c7009c34d888d067614e4282893106c612a4839862f05a6074c63d85590b7a427c1d18f8926a24ce497483b489532f0416a80cd242a427a1b1c8db098e122a167c097004e14143508363059e2c8c29c8da1232e10dc0158451088e12a4361870704fe09f44d08c8912d2230c45d88ef0c6e0c6c07381f91eba231a757d35f15610d8e04b850506c62c8a618c71b0e162b0a1b1c5050d4214e48cb802b08a2111c383827f04fa32246d09072812f0d8c0138505012e09243f687d920163d9c6c6409786c6009c04b868f0ece188490c82490fda1f6439e873b0916236c75783df19be4b3c329854718613abe77a8259001a002c8878e3f0b0623fa6c7c00d24550d8e1b1920698db) (ReplayFast.packedGroup 6 0x474c92e86190912068428d806c8d3f2f4c2f2920887cb32540238fcf216627b44bc878b0f1a18c41f292ad25b10ad615a8f41100637d431892690d3e03ec68892d90a561e143be82c323a61c1492e84bd24411a7e31892ad25b214ac95d877c8c6317842f292d8856b200c3448c950c6214c4859869f0efe0ad4161897d03ca1d3616b83668d3f14c485986f30de21dd48e981a1026225340b242b58d1232c415a864e8c631e143be82c30de2474c0d0861c856f0aac7a0869f125a0aac4018d99249218c434f8f41056e0a4c14c874d136246fa617cf8d06ae3d6c27485a69363486c8a68fcf0c5a3e342c780808e9b34ec3bf8f8d208a163c033930a856f0224245874d08c23e342988803185e0ada230c2d117ba0d9c09881390db6274215bc0890916200c3c2877d051e0adc2308f3323a63bf2496c729237d1d7e40187970e9b46fc12a8fcf08c244f44d881390e9911863708ce508c204c48af874d9b26236c040469fa492366415588030d3e4b5431882d1125a1da43a683e724d2184c2db85bb1f1a48ac91e474d8ebe00ac3b4808724a6122c3a68179229a3f3c46d86151f1a01fc7ed91d2925b0aac6cc92490c621a7c96a92670a6214ac3b7927b07ce002c007800d223e4a34496527b9f1a0b4409b927b06da16ec8e986db049e32944e8526785a2200c98483e724d2499c30987830b6e16ec8e9930b84fa48f2984c8030d3a04dc168926717ba3c641b787830732474c5a09302a60f318c2dd81a50c3549ee09b89d9260649c42d28f1f0f121aea318c2ab1e823664924834f24f61e8c31853058ed6395a318ca8714ea29845588a3314320e148b686308ed7393c7fd800f0ed63ff2910c48924414be61a3879a8d3f17842f2869ea5eb2a145398a578b1227f2527ca4f14ae2944526902314a94ba654a8a8515722abc8118a72a5b338fc89a858922494b565b282aaa4cf0b1c136827706cd494e04392ad0e991dae3b5890083d709f40f5524fa3a64972924c2ab1933200c64c523b802a380a589cffb2012443c892911f1c7e2c4c72b4d99855611663448b64856b10a422c42ab8f220aac141c2831b310aae92985e10bca0aac40392490c0a16dc2dc91d326a60ad491d52498556201c7fb924e89db443c2769134a4130d0c622c1a3134925e6403834312f10aae15585b9249d27068df88658c42093c6e786be85574b548df92530bae4b5493388650ff24b5c90482ab121e237a155d24911960aac6228ea91382299296bce270d421e5a96ad24f25a71fe491f4865887a21948df443d8ff210f43e34865a4a6179443292d31786399c64982d9099a41ca969c5450a8e16742cd9073169a21f420852cb808a0902963d2b10c9a13a40365225997e2764310939b244a169a95fc1e324794ace2e191bea563194413e864ca07f04dc81f9302a4a7170c927cd23249e494a74ac179010e472474a8614a49f348c3d1924ea55f0b645e152ada54e04dc934841100fd4a9e0428087224d40fe30a84e324e1170e3fc85b918e6170c856898f89de184a4a5d03f146520de4a5898f139e20da4a1c943130e271c41b52a189ea1c0a94ec53f0ae215cc23b84731cce14fc8ca8d6f0bea0f4476647c18ff61f047fb529783f22812949c6971fad3f9e3128fe6a5134bd41b64feb957228c452f8feb142d02b62b9857101e211cc0568fe71a91354e2178d52a417482c35e528781e215d293dca85155e29cc21f91b89ccf0b5c73352738a7e15c42b9927308ee49ea92cc53f0ae215cc40792589be70c0c6f98da6a4ff4d6c3d58da70f9d49ee779901f8b56407c2d25241896610a48024fb19f6249028d6c6c518fd3ec638d87a915663ec4508516d861a0c54500468b8d1628b24b0c30d0605237e8b687a9235915b616c82d7120215b445d890512c21dac46f52798ed62af2939c53f0ae215cc21592599de616aa92ac27f0771494613f8b3aa49713cc230524784f63de291fc2b10b85324e3108c93244a16a2915c6db06cd43ae87587c0a447132c90b85a8978b488c5e252258262373a5e2c6210dce13145e292172729488e373902c91a3234455d516d8e361f3a8a6c2d10c5e095c90d916d0e4e003409b836d229a3e3250ec1390f12287490585aaa4371ca412a916c992f022c0069191192d485636d81e704f6163a908d389159d482e2628f8c96771c1c2638b3a8a5f14bc3c351ff8c4a188c00b890112b222ec4b0928911bd47ce03491f2a3f7193c32884f3247a47ce0338702a1b7151c2a280171202256445d90db251225828bac62105a2076c9264db585a245d409c8db51f760bbc05a51e5937a2412468ca61159e2b245618a19249630c490e88d118fd2f1631086e7098a4d949ca8c93178a12ec2d58139273515e631086e50af24786329802b0c9d475616687eb0b2246cc88751cd8116018464b8ffca38b022c0308c971ff5096e78c825aa38711ac32c51bd82620dba8d9c5f923630f743ee51a78fc637066e0843d887a42b28ccc2cd0fd6164445391250bf21f72781cf0318952c7e1e2830d163d45fe15487568b87170c3e14b4f87ba325a045cb4f05b204e40454c97826e104464b4c7b87b646441ee800f18f5325e04285f9224e325a8bec3db07ba3fea8b7c69b1fad449e26689c8969f1cf412a8b4f0c5a133436048a787b6229a5ffc62d17fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x443c28d8e3e8557178c2e1824907b63d3c3f687d90f2e1a443b3820d048e143430991d305561e2490b81d911150aae2898fe70b5604e434f8e96848f0f741ed83bb1cae46448be800f00163ff48048e4f0b1e005a0dec5090c3502b603585b721c1017e14185df1dea017c4038de724b24a74939405f8506177c77a853f0ae2170c056805f05a21e3c21791bf05a21e3c6d08a1d20e502b62ef853f0ae615c440190870f2e1e6c3bb880f0d121a5c8e985ab048e4964087861b0a561dbc3bd8f9d166a1e3a02fc2830bbe3bd42e1853f0ae615c40568d2312960aac23b8473056a017c01d82d70f1e06f48b580f722de112c46842b581c214fc73390731ade17d416c813901e23b344f483bb25120c0c1b8887f18023f84254915685570a0c2ef8ef50b8646fc14185df1dea14fc2b8880f0b5604e43bb91d3048e170c0568d2308c6399c8398d5315ea1b04361870905561e8c55d8a75204e2ac2155ca731572409c55740ad8a7e177c2b88fe7055602b42399273255e00ea155c53f0bbe170c2b88777101e16ec4e091d285071e4414182ab056a0adc448869522ca17847508f30856f0ad440382ab0f3e0adc1688d75071e0cdc5bc90ff0f42107417b86db034603641b642b7856a201c6b482ab056e0f4c1e893530bc2149c95a879a856f0ad415588070f3e1f0420382b71b160b3a15bc2b5100e0aac3cf87c1080e0adc1b285e126a6095421e86c3059f0d3c3cd8343059d10f63a6929115ea41ca1b2c2ab056a201c3cf87c1080e0d3c9348cd1216627b469090730f360d941a186c3059f010c9528ab9158e46e421b82ce880f0ad44038df905550ad61559087056a10f420391bf0ff216e41cd87c6880f4b4c230840708e23e3438380671fb64c2a238c5b7098a4c0c4de887d07ce2d3414c90730c5a1b02203c2d1080e18bc3169073027228742f085e526a621f414c920b251111863108bc5080e1ba48e9904504aa1ac498183e6880f475c975840725520f9c8e985471e3e4c0a21ec471056a0b4421e846107363e348df85b7242213144de84890d861e8c55d8ac914c228645af87091b262ffc4824489898a26f481681b920e510f623882b50556122434782d11fe635dc21e80110a8e04e478c8db4887b10f416891ff0f1e436c0ed91fa89132f149464471856a2f8c1554407a3ae4bac1f391d30bca438215ac34f05560ad4246840709161224238856d08964a8a238c7f90b721f1c3e18471073a42b41ab84e903da16a43c491eb2409122615582b5080e122c246834f25a61222203c2b507760aac2038705a35e15ae3d1856a891b0ad41dd843d091a15b43d1863195762b245308a331432163e1c282af03f225d22b6cab9159e3fac50b88ef179e220a2b5ca87152e298451989ff0a370e14582448d856a10f4155848b0919128e944858f05ae0202245c041068a15ac1f380890945112e6c5871b0f462abc5638a5f14623c0c50b42b5856a0aac2038d230916112a254c7a313f9122e15582b5080e1e8c8d742b58916021404482b5069e0aac254848909471a6c0208f25068a128c4ea44a9856a0aac3fc85b90f8e1f0c91f8d7906e21b0c7d88a61156228cc50c916d19b1122e24582ab080e12368d787a30951122e15a834f055611c48b78489a54a4842238c7f90b8648fc6bc85e10bca395c88f800d00161daa203c7f90b721f1c1cf90ad0a5a3bf215ac2ab0d1e10f415a847100861e5c2448089010a18c44ea860d0c0e2764203448988e20ad421e82ab0d1e122c106848d16261784934848889170ad421e848a88e310f41558471237e095428d92050ada1d34040456d8c42133422492832192324a28dc2d7209e364a238c2ab056a10f4347848b091a2c4c2f092690d3e11c42b681d523e6146c3288d2d08a6222c036469f8c461894041456d99e211c228dd1f324a911c623884490105123634785e5026e49a407d81890f2e183c30892712606114c24684ac89170adc58985e109150ade2f292ac856b10f4155868f056a0adc2b680890c62101c00982d902724a2478c836f077201a48e984d10a35101e8ff870505ae09441b3836f080e04c492a864e8c63022431082550c620a7c34f87050e9b0b64611469f8d3e3482382ce0308920202318c2550c4233bc16c86308d3f0b5c20390a68c6309543108d930d82380c21280808adb15b46fc443d8b7210f22b6c20d0d1e1fe415b93530bc249a4244848b899648942dd886523a512268ff848b0ada18c422484530c96122404146318ca2380c4be874c8adb1934327844912fa15b41b3448b8916194432691f31751122e22484530ada020c203864f0913222c381440792fa46f45d442b78bca04dc956819924d240fc8ff91d31996460495842b58d1e01047928345056a02144d2860b24d203fc8e342b5a212083c0ea8d2d12ba0902155c79105060aac15b82b505a235d41c7833705ee2dbc20380d906da325436d44079bea25e434b8046856b0adc1558f4110060ad41e983d1192a011c34f92d90c6214ac8df87272576122429585e10f0a0b0c20391d30c310ad61558f41056a24b415582b508b202247a0848b0ebd146e128835d273e16a215ac2ab1e820adc15a8c95008e1a7c318925325b21c9c8df43e5951629a45538f6f141d0ad61558f41056e0ad41f291be891314ac401929b0056) (q (ReplayFast.packedGroup 6 0x303a2cac5b50bc609247bb8b548ad7160c4b4431b88ce07e418d80e71f0a3172238c67d08e1146e39c8f2a8a2b12141b240978ff2025a251c2b708560d9224dccc1133911fe39c86c0859b00ec01c80810b1e19c4313874884b703f412d83dd0491096e07e805f04b619f43f582cd0b2211c63958db684b7096c07e83d50491118600a800d090a1d046e1444b867a2652203c3db20950b2e39f847f0cd5096e07e805f20761fb42f182490fb2303c2e183db0e124644453917d2012003c0058901002e1b1c12d86850cee1a0c7278c7b226a31fc7808ea884b73bbc07ec05f01be03f4314862b0c4e0b2c09b818704b50b2e06f85e100be03f43c582cb0272002c944805f01fa189c8df87f90b7242b459b89bc859718ac31482cb1de103f602f80fd1986101a12dc08500fe0b6412d440781be179407e80df080e11842ce853f0a8e15143c6805f0bc2112c2cf8683240a00d43e0446181fa101c06f805f1692177c2f0844b0d0a19dc34184a3008e1f02225c5e10d3e0d9423085e10a36126a203c0fd00be037c2ef84070d061a14023920914121ea42384407976a03f606f805f01fa19f41f2840716f61794006440780be03f406f85e50cfa0f9434f84070b1e002c0aa874c880f19f41f2800f0e5e122c401844b0f090f9628a85190cd503f606f805f01fa335c2b5801505ae2ccc68a859d0b3e02140c384110e92101c7a883e48ad7017c2b58cd70b2a151496990a28b2b15ac06f85e525a6017c66b878f21461fe42dc8c73215a413426085a88ad703f406f805f0ad61e342a2853f0b3a16542cf8085030e0dbc20881b50e923d4a2cfc00d04a20dbc34f82a10d0612146e14595a0ea15ae02f91bb00be15ac33b80fd01be46fc2ca84a3923a1ce412a86c10b3e133492884a28b2b17949a9425b84b60dba2b5c05f01fa037c2f283650d3e126c8df851b8e720954360874d099a00ea24dc5e518b2002c2c7448b852a0a44336444b8c0e1e5a0aac297053619b207ec0df00be022477b85150a3219ac34280fd1fa61e3a07ec089010e1e3490b859d1f4d037e02f8b6700be0554313861f0c5618a43c587890936201c5dd80df0ebe122c040807f12ca443c3a48db70d0615ec89a40df80be021c24680830272276490a85bb126635d422580471b3e037c07e449b80be055431385c30c5618a43c4849b0ebe3cec778449b80be05543158629010e022404183e724d1112e293851a82ab170c02f8155237e1dac2658737180e485c874415580be2d9c0aa4259849e1b8c35d415582aa4aca0d9ce2f1561055602f844b002200540aa8683237614fc24281b3001a1ce413041b380be112c0aa91bb0a7e1a0c33b86850b861dd412b82d7002a004409b83d306da42a4332849b037e30bc1cb81b282ab017c2e1844b0eea095c16b86db0a7e1a7c1e9813706da0dc4465815504b230bc8168f8c84b3017c34f817903060eec00a801109361e74185856b04b216543d18a328b2b16543d18ac914c21e8450c45958f462ac212ccac7142e28c45578a5f1b5209622b5cbd50e09126e0bc81830776017c08b804709363a544f0811a893715ac97a415580be1dd434f81790a7e0054008815519be38ec327864d0b2a06b430a849b0cdd232e12b82d70eea1a7c09b836d02f214fc00a8b4d0cd619b48548595090a06b448f8891893618523bad2ad08c11b6e3ba844b80be112c34186db0a8a151c29f8d288f83482496c46db80be112c33b85c3015a48cc3e086db13b23f6c0058f5b12391b6e36d873926a51b6e68184cd1a5d112e2e1805f0db602b491988910d3e49a4225858f0dd2133400787391a5d224602f86db0f834a9c8bb807e8f431b347ac475f82721d7c4ec477b80d235c23b5c4cb0ed51dd616b8b3300bd1dae39b8b4c8ecf092c1b6475f9c4a329236dc5450a8e163a34fc36518162d143364635a5123b322fac2a10e91163e01c803b0cdd146e23c908289db003c0068ec6891b120c2b8448b8c5218ac7634489855e25d2238ca8714ea16244ff444ba4d24ab448e800f001a00ec22544619b261ce4006444ba25a098221ec47520f910be5408a870e1a29fa203c66d040e06d47b18db687cb19cc13081b51ec50d963378f9b0cd5045e34284851696045a1b0c4750892236a0aac61f090a05545a842b78a26143c33542b58cda145c337415592be19ba08bc485007219ba02fc05f0bc63bd412483dd0fda1f645a287091e9e170c0aa87970f361a3c34d86950556149c39d86130c361bf42dd802b034a045c25742ab87ba0f6c8c8917d001e2fe40058ffd2012393c00b86cd16bd055602f85e31dea170c3f687d90e1209241ee83db19120aac0aa91990b222d0c8ea91352322003c5fc800b1ffa402431a890082ab017c2f18ef50b860aac3f687d90e1209241ee8f4f19124b5c15a82b70e76144c2868d8b18c6293c97485b70b76474c6e58155247a07040ee83611196221431c83e486c3239c63f87a514210ade1ee83db226a4644453800f17f2002c7fe9009221e005c3669022856b178c3ec83dd056a144c28693068557017c15b90a505550ade02f85e31dea09241ee83db1e9e1fb43ec8c89059e13b4289850d18c60adc2db85bb23a6151c95f42cf867a2d52155c05f0bc60aac77a42b78b5604e41b0869f0f1d0ad61ee83db0776395c453917d2012) (ReplayFast.packedGroup 6 0x6b410749138fd23cfa434c33905e9215643488548aa315f44bf454f87ba46442a7443f887e3a92258c73f0e12490c7fd8b47001e00345fc85510632240400b86c51d4a3dac78a84371c9e147425845f38b5617cc2b848d586e221d2468c85103990dd63998b2c84bf0dd41f8825f06a1232e1ba882a907b187c85f4705890a19ca2fcc6770c3e0d92258c6870961129e37288d51c790ede20a841b21660e8c13f815b076d0dfe67e8a2280c71a1c4654027804e018c2f187f112250a060c187e082eb17cc2d5413b808208ea08bc9ab1d4e269a031c5e31742018c0528eb880c717e429c85e30b6a168c2628063004e3a2c08b8ba1197e2b940ba91970ab610dc955813b248631ac94683d5193e2cac70341758bf2178c5d080271d16045c29c85b515ca32fc09d8063232e10dc382807f02ea185425385e3022e14e42fc85b515ca2d3c0138ba102ea185c3fa83b10c2a14740318e8b268205f476785a30ab602dc7308ad102421e4c1a488f311f22ff460088e9107a1c243568281054a1d6c1bf934c8e0b395c6f18bf9248640240068bad1aaa00d44b48c9f0b0a23347028e3f11f222ec64e881d1ff504ee042873d027602043178704907b388c36186372529203e7ad90928f830d2c11c413b810a022c09d475fa0e22b44517470580d2019c6978707099a4d2a328c6932199190e189831f13c917e601385390b6a178c5d08e8b022e168c37e919719a600ac04385270a1e184c30a84b50fea05440d281131d7117de33c861f256117ce287842b203d16f6749817f0fc115ae19f8d2a86ff2b1c516837f148911365778e0d21250a1e23a8434826b18a43158080804f018c01385e3022e2b2c96d8027089a018c045856b01632d3c92140278bc611340138725050d009e2de844d0bc616d465f8ba1016214e42f980270bee3b3c09a86e9071a01fa2fbc5e3124a17ce2f1844d0b6a14e45728ba1011604dc6f18bad23e116f629c844d0b6a2b942f185a3098a14d45d08f0f0bc614e42da85f30b7a11322f9d257089a16d429c8ae5011647c22deccbf261e2c9a2cac1e31c3115ae39d84cb169a15aa25cc7e91a1911860af8380889b178c05885390b6a168c407932d0bc6045c031918523d21e942f1811723f90b0616081dd04810e3631281d90c9d0e065df806d0f9209ec32742e986ba2d043e442cb8672423a06bce130f8d02c605880d7059617cc17485b51a4e189c29c8ae50b4a35040bf82bb0d3d0ba606b80b10be6349c165844d0a724c3c2da8b751742060c51442cb8e6a189c2f98407107a2c6488640d7816217cc29c8b7517424cb4055817d090612045a3803b01ae464468b40b18a7202c42da85e317422b9465f8d2702fe12146058af0816302c429c85e305960e3417485b5022e11842d142e98e561f6417487f30701118630f82b719a619348f992c6871b178c05885390b6a2e842d18e831a821f7482587e10fe21cfc6378c6d0c290e063f0875f070218a434f43818fc20f7c3af829d090a19c2174c0870f810b6e314862b00fd0b2e2da8d5d1b3a0aee322802a822f1f9c25c40b18162045c3958380822f14e42f181171fce16d429c925f0ab1045e2f181170a72465c0158e8318ee1bf2111c2d705d5045e2f1840700c614e42da8ba10b46276409b8117226a443c2c09242822f0adc3158dbe81c70e1443a406380c6038c3418eee80c7322403140d7a3b2134480f80692025018e07185950a72018c313873501ae088c2fb85f9022e3fe491782bb1bde170c35d42238e6a189c693875f089a1214578866b1fa20a741c6411780c6035c071853916061cd431385f70bf22df42308ff90abe4c9c0538fd881af038c058c53916061cd43138e6701160b642b58d030e0a449a031c0e30b2a14e45aa82cb0c3e19dc3c7806301ae113c111875f203e48bc28a80b10cde021408b8fd2844717dc2fc851481af14e49588651213e0ba40d8855f014e0b6a031c53901c6187c3c786772376469c7d682d90b1e113c95886510c9a380c84f82231fbe157c03191f301ad0b2e0718ced0596465c5aa80e30a7224b42de8643261e004c00a86290f1e41f419d82da8b7b465c1658e8301c617dc2fc922f0b7a4b8a165c0e319da465c7418b5501c614e449688d1080e4c3c31482cb139123465aa9197125a14e407191bb1d0617dc2fc922f0b7a26f4468492d8f2a00ac67f86fc91a31e5c1b287d10c5200e433845bd8b7a16fc4dc86fd00560d92465c2050ce11f063f0817f203e16ac3d0c42b1b211dd6242866a8ebf1cfc78d474d94be285c5578a491d1e28c2382c5f70bf2003a071c7ed01c5190e211930e8ad714e42fb873b099620f42d5862d17d91546005800f0069153e005800f002d0aae31090568493031c2ae42478a720264069833d0a9e0cf4569802b0f39038e38280e30a72399c04591b3048e389c58e85e30fb21cec0058e3f226a003c2a8856a848f092415580e30e0a48fc32185950e9a1f6439d82468e9b17dc12342ab81c614e43828e67011648fc8d986430b2a0b446cb8bc305561f6c03091c5239a1c24804800b1c9e35545af8016855727d4384873b05551c162f18aaa8db73a0c2e186bc8c87038c2f18b428b873a0c32186c081c714e42e185f70fb2144c07146c98d922ae22e1c5390b6a465c2f18fe28b3f33fc73f459d8bee))) (q (ReplayFast.packedGroup 6 0x250481c89f59a464b948c549e5830a18524f0c183113e27846b784450a5a12ba4f0c183113e06143498015126714b425789330c2927560e982d3074a46824d2c0ef067e01044d2808701e6065c8008fc513aa005480349d5867e26940cb88f7019e03cc0778041010e275456d81dd0a5a01b24d2c33f134a068c47b49a581de0cfc02080d3018a033c08489b11ade2694259847301fd26c600a81d31f16310400680ff08ee40124d2cd6f088a0e8c03682bf136103be19f80410d0e40a44f080ef1bc611e44d284b50966034c0628d6f0a1a11249208c0d01fd03be343833f008240a40778183032e01fc47b8475019e12d425984eb113f0e8c44f806c93c3081415c823e93830b5465449b1935a083c11f49ad8112021415c823f1816104a4d2c33f008223dc25a84b3033a13ac489c3a3229201b2488c01301fd241e3e184ef0c39186e28685190c35240606a80671202241c17d81db20f22442482c53b120924462b0855b089e241629e8904920f0354033916717992406877844f12622a9247fc0d5067a426409148fd8b062a5a46fc7f90f8a1f0c3e9c5cd1c191b8e3718d5900bd1b8e1a08aa501fa38e4530833b14662a1c1a289ff14960dcc5828a97146629844ff8a8701fa292c1b98c3f10e62bac4e0901c8be70b4417b8f8f01aa09f403645e384b62a922e2c61f0cee0ad441e45bd8f1a390a2cec78d0bd223f20dbc1b70f1a1e2c15a866d0e721ab4732800c8b231f443e9818889631cec39a848685d318846e7865303c6076c83284e700d90ace49c892902be2efa137c26f2225088e01391bf0a7201842df8c3d0b4610c415985bf004e465c7058cd309ca111c8908153014a021c04490ad04460ba44d6416d82da05ac1814061804e4744013919f00c210c42ef80f5250210c640085b90b8906ce21b8e7e80c3018401391d080c301840d985df0bae10c446f890f103e47bc3c98ad10ef23852218c5df004e47d474580f48367009c8df80610c3e10c42ef802703664742218c53922a616fc89c8da308ae455415d813107010c5e013920c80c3009c8e880610bbe06ce7dc87a901eb009c8ae408b950e03d45584061804e4834013806123962b22030c027233e16d403085b50a72175c0139139086e47b404587a9157e29640bacc49012f2e347d0408ba3da06cc716870d078a2afc7bd8c4911e623ec5fe88251e4218da030c0d71cfd009e03085e3004e017c12d903b012e481a030c5e302ea018404380890e7612c47bf87e080c3018404585e302ea1f643ee873d24860f742189340811701843f38acb01164b6a113c31713f502c63108f0a811701840ba808b016101860ba85e300c2403c113454f8dc6360c3bf44ed84f209fc20c422782ea018411342b183c6193a113c027044e0ac474c85e30a7e2fdc1ba84ed03062dd2158c5e312221f7421882b112423fea158c3eb0bc616e448887dd05620f7c218c5b921423bac8e442b1856241fc3e5406182ea10c43fa80890962021c1ef80608963132c39d85e3169a485c91985ab25862fb223ec00f1b1d10c60ba87f50fce089c2188a5f0f4e28d2218c0270fce089c74c8b7501c210c43d380270fce089c74c8b7501c210c496e83190f2623c4575831901c20c0c1dd8d170e7a417407991da88630c645248c5b0f25089e013808b192e2d3c892800f1bc6002c01d8b83243d05d6218822702ea11f42c88ac488fb05d41138431157e1d3c8c1859d0bc6153c7c0443f8a3a331a113c175044e490c21891b30962481a218c175157e1f9c8c1417582ea36ec21f91b308624bbc5fb443f82ea089c2f187f1086214fc2f9843f08fa16f429f85e3004e2b84900447d8fe22af40138a7f0be614fc3fa85e3027204dc27692ed1ef6145c23e847700761e4c68b8a6d11e623c41dd8bfd15d615cc47580e115524b241b18a2a8b7b16f427685e319464862453c00f00160034480443f8f4a05d2218c02702ea1e947dc41758bc626942188bf702ea4bba218c9a513c2089c2f190a10b721f742588b4508622e0c9bc85131bc510c625882270bc6009c218843f1f022cbc483443f8962089c21f921f0a9f178c3ee85b92142144c598835718e510fe2f184b10b72428401391250a1a184a218c4b10b72089c2f1859d087e002c6398b250b4e2cdc21844b18bc61f742dc817f23922cdc938443f8bc632f42ce87dd0b72428411380272366229c4898dc122fa153c67d9191001e2fe42588319120210fc47f49a58fe21fd43f389b113c239244d249b18fce009c54285e313ca14fc4d849e5804e1f9c9014979855e07d473183f49223178c85082a10fb9089e11389e51b750dd695b8bf6844f178c4bc89e9004e27941ba8acb044e1ccc48842278bc6009c113920293d31d043ec43758bc642841ba87411f0127964bc85e307b61f724f0c027240525e63f38979230917ce29f85e30be527468fc8a8492f31f9c4bc9206938303845ba49b195c24e3a4bcc9790fea178c1ed84071a2e1c2497684631362296455989bd8cb22e2462449b18fe21fd43f385e3080e25e497684630f4a26965608ab914be2b1c6248b89191925e63f391850fce25e454787a5152925e601387e70afa4b7c5424969832e2f1a4afd2bd13a125761b9835082eb14fc0c1817f02ea2e0a276c00b09d9253638a9014925b06d410449259ffe) (q (ReplayFast.packedGroup 6 0x3372166c54d226a005c007800d001612248878583059a38fa244c5371a910b3617f87ed223e1e54006800f0e9e002c1668ffd100e3fec3fc9009067a0d1472b8e4f03f20f141c284888a9b0bfc2a688a70f2a00943f69352914f003c006800b114e41cc0138cdc914f15343a782ff002e0034007800b007600d46f18965103a24e44518dc9215a38345cd88a7075d259600b82ff0b3e1d3c2a6800f001a002c3cb8de300762dac2ff85c90c2e46342b081151b91153617f80170a9a3fec66293530ff622ae2cf8cdc8a9b0bfc4ca8ffd0f3a1a6c727854d270e447a2a6cb5505fd005e17f800d001e002c01a89651156443c2bd857f226a38fc00b8ee308962cc200bc00d0016003c01a803b05fe2594455910f0af644d445d80170afe38fc1858343067a0d147fd8e571c9e0abc5a0868f0d06230c7fe81c903f2085c4308bfd180215325a0c2ff001a003c00589651156443c2bf8e3f068a00d401d857b226a40145938b3180be337245dc6951e4522ae007800b001a2d0a17fc2ff1f6e0bfc006800b001e490c887857d16b22592453c0d1033e046a451c9390b9209fc494481d8a5a365217fc00d0016003c6a4924305fe0034005800f1662005c01d80351bc6443c8f8857d0b0a259471f88ab1cae228c3c9881d034623cc47c8e4f02362ff46008b21016e034445d84b3095e0b8c29681c1039201b45fc86791c323ff490e88a691571de466e48a39ff6490c88785851c7e0034007800b0afa259417f80351bc61e4c47d88251156046c0c58b35201244bc1e2911f004e228a59ac5c90ab522ae05b80d110ea038c1b8837312b222ac17585c912721f241f38ae71a860d9a45dc43708aa3d9446142ff801a003c005803b006a378c18582ff1ff60c941978e571c7e15d408f910f01a649ba17fc00d001e002c01d8de305fe22ec2ba881d801e003400580351bc6443c2c2881d1c7d0bfe185800d001e002c01a8de306620bfc71f4b31a4860034007800b0076378c59889650afa443c9368cdc9663490c006800f001600ec6f18b3116d62cd2598cb3124862d04007800d001647c45a1cb7723292d06006800f001600ec01a8f22966b0034007800b007600d48f885330cfe12d2131c58104c52cc60278cdc965f17247224b2d80ce093c8404b2b8ffe358a437c3c506061f3c07085d710de26f2449c5c7112526c6020833901e603c44d8803a8adf15bc0c28364943b0b4c61c913314392c9e30f8def164b41ec3374b19808612da589c15d03492c1685d855a8f3f201c3cf44259eb6058c316865309e2109485c806c95cb14ec227855f1eb6194a4cec1b923c916f64e1802713bd0d8e29b8b1706c61e3c7d68d49089e0ba42de48cb8576465a3d0ca61004e294a3bac6271f590b6e1bb88ca826b1e8409a82b70ee904d631582db026a020c6db449b933a028c24d4ad38c52108c6164abd86da0d9c0bf887c879738e41e58da6955736245444aa79512293e533858313e128a61e583008cbf26944ab8087111d11960fc84650e26197a50ec1850ae1283e5308a331f5e2b3a492c5370aea15c40c2892492ab25544474a09948a305c5204991913e26444d249e58f522a724f0c3c514a51d9e16b876693ab196454d49c1a65e01b24d2c5371dc22d4a4c8c537124a2556043818512ae32ba492c88f01ee156c00985d108b5227e29b855d2276028c0098b5326f615d23ccc8db18f24b0a124c53d04911b3e3678fb28e871b8c55245218ff2379c7138a6113222862285c7c70dda2502250c05f154911be55d81f9060910a60e486cd1dfd107e20f846e84c742ec2ac42138c721d5c7de8263042606021ffc7f9047f1f143e1839d128108de3428798841f1e2c3c68434840303144aa4109867e0104492823e806f00dc68740ef8a8215d201bc4a111ba03c44e0810913aa00dc23985410ae203bc25088dd1382042407889d5006e11cc1d280f3008208046f182b910023db2100c0890a16083c2578e85088a01b2084c1090a42128407980f101de269434d804f138204f419f804107fe08043a182b9053a08dc74281d300da00dc22284c308e610a421a47439bc60fa423b838f05a20db4127825700da00dc2228d6a840303cc078833f0a8200dc0e982011df20fa21ffc3d71bc611dc2fd89e1202241dc2a083ff219600da290c109134a03bc250869311ba03cc0788699067e010437e889f006e14840e991e31b560ecc1008de30e8617ec81c47438e863d524f0c5fb0ae1227e4e084a111ba03bc4d2869b009e1a4c020801508e61504214889f095e11141d1806d03ba3a14980820e93830cfc067893d833a23da44fd1e3086a138c28384d2885312842a0847301e601043c584291a3212bc2858c0b1d0a14b46d64109894203cc078833f008227042908473095e14b419f810911ee06744894109867e033c084889e8a4324f401b81d30402378c23b84af0a420e8c17a49c1894203cc07880ef067e01044e08109033a27846f18913088a00dc0e9820093c302244f08015088a083c742806c93c324f484d49c1894223744d286931b5603cc19f804111ee033c44f84451ade074c1008de30bce24ca250c33f09423f14069909d032e157404c80ff09e22702250c33f00821284622404f804e013a250c9a50d360cfc0208183032e061447b80cf113e01ac4f084a113ca) (ReplayFast.packedGroup 6 0x74c040913301dd0ade3c682d3226615d2143c3a5066603dc0c18177082608bc17a878d1439083e2a385450101064e313800b09463d0a03fc61f211d016e342828680730ccc01c805b09e613d4107807f074a0bd40e98192850f1fec5d841519002066c817841680ff00e402d84f309ea083c65684ef0666054403f80150406074c31581bf047a1bf435785590a6e19b43398687090a3bdc207423d8d020b1411c420f819a14f42af4193810214ec2ac415180720ccc17b82f5019a074c03fc081007214ec02d84f309ea156202dc3331b9a0e8c4e0403986661e2c16982d50072163c03f805b0326113c2798f331226034c17681508327016c01c807f05aa0b4c3c5858f0f1a0ccc65686fd058a064c27484f5050e157c06982ed2595064e02d803900fe32b437e82c51e660b54169878b0b1e1e3419983a3122601b406982c1008a11d4143866b09461d841db405b807201fc16a82d30f16163c3c68333176e016c6568d01041e1c04489827d01a61c0415f8241047201141028475050e19ac15b8749004e134a02dc333089e13cc6808701122609f4069815080730b4419986810d0e1a1433d803909e63af411e805b1a02244c89080d3124a064a175c8f317fa483c62a405b8bf2016a11ec6870cf613cc22d86810dfa3ac46c0805b0cca034c0228e84807300e4107c4f5097100e633d86870d020b5416882d30f1a0ccc1d180390dfa340438082eb12260afc06980451d0a199c332820f047a131c269863f0ab1131e94c8801082908f63c6878b004e1fa42698db90fb100e61d186850d0e0b54169833300b60354069806d008a0afc74282050cce00e446d820f099208f400544b98f1a15621dbc41d02f20eda11ec19b0826061c6578193a0ce2a8203fc05b05da0b4c3c680d515ce034c06686270666163c0a8807f00da0afc120804508ea0a1c356866a82a313cc223806d008a232203fc6270a361e3403584e91d8210d41438669008a08f202dc62700fe064c28d805b21220542204c4f30abd064e3c6853d0a764ca40e9858e82a30ccc84292b919521c1c3918ec080b701fc19990850c4e1b94573805b0dd633e441082fd19c617cc3c682d505d62b7c2af84470846170c337873704423e6c0c9816502fe104a03fc333210a10240a8807f09722b9c02d86eb19f20bf40b285f3045e104c0bf83e880ff102433d86810666421431384c70e0e2de427987370abe002c58b878d0a764ca40e9807e881319ec34386810666421431380890e72081420484c70e0e13cc2af853b0a6e1c12204d0850c4e1bac67c88210f1a19cc75e855e82a31a0433d87810666002c39b8b7915ce016c204882102a2338c5ee82d505d613246de4b798cf61a0419990850c4e131c3838ec109e64ca42af81d30a7a14ec6814781866642140c98ae71226131c27985608dc31c8c31386e10f02138c35c4b77825616a2397d0b307a61062396c72f0e5a002a5b7c8011736105a26cc4d9198d2dae3138ee496b31eac54b802715112d3e4f78a651697162453b4b43804e2a7a3e0c7f51dd104ee09d87c084db09b41644b139626184a5a0c0d3166926c623989b08f431eac3d04b318672010434981e105963e2c69c891f05aa11242c74a7b8bfa17ec0054055a13e0152531c02f00620c124f5c33f17ad25967a587ed201a257e00585ed201d0dd630690d70bd20dd44b68d8d1a0d183611f8bbf0b9e0e7c3e342f18d1e35dc22a8df91ee612dc3068e450ac21e2417849598c421b943e1864d12a313c461948c38ea20fda45dc8bb12421fe416e88c3004925262c48a66918704042a485890f360d1c342805f14cd22ee3fc8921163a040416e92f88f071f1c2e78d468d7b294c7468a0c88671af457d8783086614ac26748ab92521aec35e85cd0c5a133a453cd8d0fb614643ee40838ff2020a433c08907cd1fae3e78711153d17e606a8ae68a9b15642ad84f30e89020e1cd87c70a9a020c01385bf01f915361cd87c50f8e13d424b82d1002215346a3806d1e1a029484a454d80ce05844a8408387361f143e384f5092e0b444a4827319f201b44af8161035e2542040c083010201fc005450b85a20e6c85b8f94892f0b441cd87c50f8e2dc45df86fb02ae4af40ed8fba891329944f5857f14c511f60138a9a88e317a41ba442987561f12166cd3114f500ee37286211cd5005e00b823e806b09b411d401795fa142a005c03b1c7e0b3423e800b001a003c17f80170912443c01a8ffb0852447c23890d30fd633247138c271ffa44d43448e4f1cae07e423388c30cba072446988d917fa219c31d849722c500d601d8e3f0016003400782ff002e122401a920888530bfc214803b1c7e0cf41a2800b001a003c00b82cd08fa200c60493050f4625642e4809a885300ec71f82cd08fa0bfc00b800f001a002c01a8de31d0e047c06987a312b21ff42e4929301364c1201dc2cd08fa002c006800f05fe005c244910f007600d42c188bb22690b3617f82cd08522d543fc935288530b343cd82fe859b0b3400b800f001a002c21488ab12b110a6166801705fe153489a800b001a003c244910f0b0638fc6f38ffb068a393c157833d1cae0c2c3a7803b070a229c7fe85f91186355421487a31136239c62f911e914f005c17f854d226a002c006800f0912443c2c18e3f0f2e1d3c32b92d71196)))) (q (q (ReplayFast.packedGroup 6 0x11862f7800a85b30b640404421949618cc35484210e4e188416e864d08ae393456787050b7e382c2308e5c8e530b7c43c8bc91006201c564832b14c11c9e3938a4b0c421ca4326864f08ae113c0ef81d500da0204065855b0ba64542394ca4b0c661aa4210c42124ed1c9e52585391bc91c16310864d0c9e3cbc4be86d196c6144c35d45c19562170416e91670da1170655886210e0a399c5e182d90102113c3268dcf154a17042668f288e0b14e448281d51c7a41ba368c6211cce2f0c70182d9089e0202334c2b50cde37c4917923a8ccb1c9c394800a8c7f132402e46078e2644c43aa4601810e219a2fec811087620aa2fcc4ad14e517d66258c29161117ce168836c8b872c2450645ad9eb616b22c7c6bb0a261afa2b7c7371acd150e35d86c109d2133a264c5430a820202263c187001512e65ec8c1316b90bbe3c48f8d05de156c278855c896b42b43fb85d11e7912a619e80d3023d128e34d802484273ce4368821289371e8c539442f86da0d9c0bf83e688270d146ac440f89ce41521dbcc8d15390cce608833307ba0f6c005433398221f7485a85fd00150bb685987fb21d50bae0a0855b1c860b060658080856f32fc4ec808085472aec5308a1910a6292a143c54517450a0612b92fe84eb202460f426187b209061eb800a845f1fc481b41d18a7a14ec040878908aa194201ac1d1006a4d22112c9f90b0a2a42110c00b040e431c39c82a2840318ac1038dc50cd9065e3148481032715c42f3817d8aea15bc2b840a3a0ce49d2021c039008627ec051853d0a7614dc0408edf03b629c433c8e528147010c4fd8039228229c40518ede808700e4021867920ce14dc0514141a0f2441a07cc1770c29010e01c80432282028c83340ab8c9e19340f1845700d902a606a85cb0ab5028e30f805d162e065a021c53d0a7614dc040906703b6394a01ccd0b0326050401c87890a82150c0408225014619e40ed8cb72256397c327830b00861c2436184b50a3a1d8c78a8d088147342c0c98141007208942a185410a7e1e2411080a90aee311c2f5800b04c21ce405140a99a16064c0a08039044a1e242a085430102080433f8d0904421a1c021853f0f1a03e40be81b5035a199407b89e30152021c0bb834d126602ac22f84cf095e1b0428e8d8b1e2a08bc2c5842e845f27fc38689f682fb00e407c8d0b0326050411287890a82150c04082010cfe0884343853f0f1a19cc07b8709008602040a08087010a05dc0c1817d0e92278c499841108be133c257851d045e02ac7578b231e2a1b344e8422f93c60d343c98f9f11f23cbc47486c30eaa2c8a110c1410326342c01c87890a82150c04082010d0e010c33f82250f1a17a45f9822115e219cc38490f71e9605dc0c189e3069a24cc86b8f9f08be362c0d784af22d614741178f1513f1089629f8aa08443199414080f68403401433782030085079e4a0861320b21f0c277870081570e944008c210f8a442c40789408073342c0c985750ae206142ef85e9007203da051c9f10b16466a01cc14104421a1c68581930aea15c40c280130146080401c80ab05aa00441128575008615c40c2801301460b5400881c705f6079c035845f095e181c300822d8f9641ba112c5710aea06140e3878f04ea189c1a683f915c64832110c1931a1605042b88575030a004c051820101560b540e3807f200a189c0218221044a43f428c90f7001617d414d836f2419088600981931a1605042b88575030a071c802804300fe189c051820101560b547cf82fb265208a487e851921ee002c2fa829b06de0884706822d154208be2c592dd150908b625489fe844314b46a7843705d647bc5504201838e19fc396807f200a19c40218229044a452a01ccd0b032615d40a08571030a00e40e3c61f0cf201fa01cc0110282064c01c827d0442071c343870109e613bc25640398072342c0c9857501460b540088571030a08040e38d010dfa069417d87bd1eb6241c706420185aa00441a6849a8073004c0088d0b032615d42b88185028200e402182010cf2088411684f31a3908b605182d524c1088613e81e6840301fc30f900480ff0f941b2403985aa00441998039038e1bf433d807e838f342c0c985750ae2061431391190ce608146fe4197943a0ada054c78d0151064e685847b0283071c4fd8ee71505046631380890e6e322a067c0cf1506249c9bc8a76819f033c493858726f22992067ca710af64de454940c98b0e299a02dc3d3001500e619983a5007203240cb805b0dd62b9c376819d019e36b417e8ce305a20b5404082010fd21eec0b281190826417c0bf83e90282133423f4119857208bc116819302fa0462100c41d082e0ae4117822d1e22064a0cbc3a506660b143ff8c19118205744ee405b900200e402d83a51f8213d4077816122b63402077c06d057e3db202dc039074a0ccc02d867b1a0203bc1688c2109ea244c03682bf083a105408981972532302c74240ef80b619ec19983a5219e0bd2064c78b0c5218ac100882080b700e402d827d03c20a1c380405b874a0ccc17e80cf184213d403682bf0482044c20e403980b600e468580c901de20041d280390666308427a910b05fa0bdc67189130f1644cc0ae866f04421072064c801074a0ccc16a882105ea032413e806d050f13d461040ef874a0ccc14382b705ea) (q (ReplayFast.packedGroup 6 0xadc90b84cb0b56055c09c806d0976020216cc2d705b126860d186148acf002c39b856691ff0a4c87f45ed8ff2167a254c6170c3a17b429a42d5968641aa124c0d3067a011c47f8c8f095205dc1248a0701fe268416a84571e6a2ad417c4a078a6e281c613424989520cf464781770492394407f4a279d0636045d986b8943f0c3c6424a1d83f20c3c7564a1394260e7457e8cf90f85284e3e385d31a8d0d16347802486670ccc5a18ac914260d145634a13968641a21eac3d5082d03c60789100940f0cf404c860f191d18a63148661250d0d169ac8345153d28160c3869e93f316d42ef8fd7172a39ba2bfc57f152d0dfe169837e8dc7009c37146298c5218ac04049e980d2340457749e382be09ec17983ae834b069401391bf241a26463fc8344929329643d48a608fc728ac25ac7a914650d162cf825a834b270423883ff0fc6069425a8949216a118211bc345046d25264e0847107fe1f8c0d284b512670f6c23044b58fba303c4f484b187ba002a1ffcdb1154506960d28a9c85db0abc0fc830d09690696238817113821f8c54f82ed01062a6c5128a530e16069418d840b1c4e2a6459c8a0c834b270423882ed14a605c43f18a9b153e29e4258860d02e21f8c17683ff11ae34044f881a521ae15fc54441a58fc60f741ed81a50016186c89b42ed8fc63fdc69983d509ea0bb246bd16f25ad12d60e48b39042e1c2442f87db15d60eec58444b1941a1c2c3d28aa30106289459c860d153111c64f28aa488171fe43064375853a0832117c4b51d9612d4205822f2526389c199c7ed0ff241aa117c40b06ea195c29b822f02e228b452d8a130ff20ccc2589279159108be1ba840b0a7e2a7c25a88030a7e195c8378541045e17a42388487001603cc2bb440b896a102c46b87f91c4d235e20585370e9e0dd432b84b50a7e1fe496b84b10c1a2702258c79700761a82205c3750e9e195c25a854108161e6c46b85e90fba1f64258900b0c36145c49944b18bd24044258908b1267043c2bb48d78a7e41ba205c53f0fda41ba1bac4b50a7e0dd42098a9a86eb14fc46b893302e22a7c29f8a0d066614fc2058a5286671fe4012817106660dd4350440b92921fe43cd830b004a14dc29f87f91322183433b840a932326440458ab103922e4c1b883730f8e292c86f894093230f143d5899106e21e0c3e3894121be4e2c5134991855e43640e49019002e473a4a4c53f144924ce25a89330a7e41b2499c53f21e62a945b38eef0bd21fb45aa89331822043c8454925878a436246bcecb096922de043819b0bd6422a2fac5f50fef186c2868b128d7b0a8400545fb99aa17d6845815d034917c62fd90348b871cec39e800a896b14fc29b89488867080c5b6437f85aa44cc408431b82e237243cd417182e20dfc18d417182e222dc5db8a7886370c6c21987f7218510ce0b888b714f10c6e0b888b7063612d453c431b916e400c33e8a9b02e222dc53c9003116e1a5c50690030d2a22dc53390030cfa1a546708991116e27c418d8b59147505c60b88d7f20061a542a488b7129105c621981710b86235c2a490030d2a15ec5a7417182e20b3c21945c3916e400c34a8a66886722dc801869514ce1fdc2e18c27116e10ca2e1c8b7200619f434b8ce11532283454d8aa514a628940fc831513ba3ada219c58913e10dfe3fb8c2702e10a8e2b88575124a0614447855c82e322dc67081711531086e1388277086505c6801867d116e2a6c3fb8ce120061a5c33e869506fe235c2fa87b104361af41518973136628140fc830f145228d40b884b525990a8e10d86bd20061a5c186867d06fe235c34a8ce10f62170c50c82a310a612d404585f08b8722dc8018697078a170a35ec8b71449086e45b8a250fee338480186970cfa1a541bf88d70bea278c4418b21179221fc5fe8a0503f231740e4830f0d7a086a4f1c8b720061a5c50689dd91062c845e4887f17fa07e462e81c922c61af6249863a8beb29a450f8a07149a29ac53a81c9061e07e41e28eb70bea21fc3618c0118fa1f121bfc8b720061a5453388b719c22a641bf84b5200619f434b86bd1476288c5288a0b229e2a3235ed0030cfa22dc54d8ce120061a5c45b837f096a1af42338c5d14191af64698c01144a1af451e437f9e8222dc80186950d2e33849608a7914ce34dc2bd837f14a122de801867d0fee4bcc02f437b987617241bd8b34896b1fdc25a8c3a816b02d4040418f916e11840c749d98fb6061c3ec49d187b210624a4ca79129227c24e0d0d1153925464a887c285230a7c148877e8a170b441cd800706da02940a9850a80ef26bc4b7807681fb1b1463f88e7103e3ed489f8a2f1436289407e84371e0903f63e6919701f924ce3f685e90fb2198c2bb415da11601a40ae902a924f0f6400549058346202420e48c9804e2832460c2bd07ae106a433c44f0ca520862e48c6090232c9433547818df62ac23b0d0590f063d6c46f46fb804e2a621bac7e3004a1a3c1ba403b80761c1224bc2d305aa02021d6c49707560eb45df82e8892f1f9c37d42e9928224a2002c4970dca41645b8800502c60ba237dc7c50f8e1bec4a042b18df60ac2230c5ed08c10cce6f590d70bd211c41998c111a0d1c9e19e8e728593105c20e829305911c1631086e516e21f0c0b1806d04f6109473b403b8dd61f0c59b84f10075) (ReplayFast.packedGroup 6 0x2bac4128f5f16164b241f980eb018217f442544018f06009c1748271226e22aa10dc0270dbe1c9404d85cf1282173410d8782879b3a8c3c187c302be2b9a0f9c3eb1bae1f3490684010b7232fc3c887ab1472162c922857d13ce28ec29f8ae11a9a290402783cb03e64b4422f8a030f26010447c84b709662c8429988fe83671eac6eb84010b722bbc50d9381148e28e440087fd146a2914192879311e22e2c57581b3248a15f451d8ae114820cbe388886e83671eac0d98dd683e716e431084a71e8a06ce2ef938282d71eac3e6920d1bae10040b585bf0f920dc44908a350a72382c99381f3098a0c940d941f3816e4c9c43a84c503672bbc50d416b924228d4361805515ce28fc87289e7065e1e4c4798bfd036618da03bc4011bae16e43e6920d23ee0f143e783eb09c2286c2008dd70b721f34906895f148a49fc1e6862712f228fc448879311e62ff479c88fb104a1c5c1e2892b135e25bc498885910b601dc79080e902d607cc2fe4979894e39740e08fe892631c441e2879311e623c447d8bfd15d6209475b8f211f7a38140ff44e18802375c2dc87cd241a257c49589af12de2e444908a45146a0f2c93f8fa10c4e1c2438b84e10d8600345738a3f02861e4c63a88f311f223c447d8bfd11d22bac41286371be63adc03284371f7a24c451c8af3088203a4010495f8632248451a46bd892e0bea13ac2c50a661a6468287870dbe1bbc37b8c1915b209d40d085191c3e1af420c492783be2502492cb411233371c0ed80cc921717ac0798bf291ff118c504489788c21f722fec6390c6e07142fe489195a21e4c56888f115d637ca3f7c6611f391d163fa8d648d632cd42e480d113522efc0a0838d018d191e0c291188a1314d428485e7195d18d6066878e8c170c544bc421380ae084a2e2c0271231167618689248b37009c4ce414d804e0532175c0cd05d5159e00a8ad2866f033419b453d92160b62100c2d30401065e2a081968567172459442838b920aca09ec027050503765a481a4819b14ec06e4081819a0202096c12d010104ce0998080818f031c04040c5818a020209cc1390101029e0538080816702cc04040dd8a7a0202052c0a5010102be0578080813b0274040401380260372008c011027903de00880f681ff004407f45478e7a1cec17f451ba2ea1322254c0d10b9630da1d8c3b10d223bba244c2d9178510866c28aa282cb0ec4348816482af17040ab44178d220aae0e882aa825f01540978aa487631b9402a812f20dd0d867d58ace856b29ec0aed1b1001505663f7900d0fb21f7439d8926825f094c0db89650fda01546e786e70dba1884453812f033e37e4023815d095217a423085ef0fae058414c86c102362444267412f825e25943f68d7c825f1ba46e786e50dba04bc0ac878d05a20b4c44b8965059e167415a83378b960baa15aceef0d1e12244e68a91152a2a3451d8a0b1e2e2942129c7ed036e0f741ed895e82b304bc6e786e70dba0594347864724d61e5495e84a902b6056417d420183b606fa0dbc7ed0fba1f6c39e846082cb3bbc0974135962e365c040412f80aa1b94837412b85a2188412b81db1a4247ac21740fb883a23fc20b40cf8a36159a02ac0df0dca0152065c1d5269d01560138dd4801b1b7437491d31b9e1b9c02a80cf09961ab4065800d0a7e177c57085a50a6a4a2a006c00d040e04ba065c0cf0d5a132c0658055002a1ba48e98dcf0dce1b7431081950bca414429f883d035a03ec5a8891f112219aa07dc6792205033e065805501b61ba48e980df0c424de407d812b0d8226d409780872162033a097c015107904ae02a873719be003207dc25308fd032e02a86e923a6373c31085392346032c5bb85c481971ba48e985392346015482886b1001a081c2ac86210576192c0db81be80ab1ba406f8dcf01f6015404080cb1d71015629c84cd089e015207dc0db0dd2474c07d8081099a0d8406740fb8dd2373c06d80df025e474c2a385a50bbe009c97040db8dd2474c06f8dcf0dca188406d80110026151c09785a523460bac2ef85e500be19dc65a85150f1e37ac05388070c160ec40b240db8dd2474c31080db0102151465f84cd18b20bac02f867702aa11fa06dc0df004e373c373812b01b60b4c0ed8f89067a0cdc1f080fb00be035475c40fb83b60b4c310878f0cee080468a85390b36261407d8567032a0622095c6e923a6037c6e786e70c421d140958eb900be19dc0db878f0b42171439b90dd0569036e37491d31b9e188406d85390a7e017c33b859b0b4e132c3568135197237bc21081ad001a247c0ca88908b3717942f0859b0b8b002c863847e81b71ba48e98dcf0b5216948d190510d5a177c005842100be439406d8eb88843005410385c481b7037c01386e501b6232c2008157884228ca06fc0df02ae096a06fc0df1b9e04c401386e90bbe474c2f285e10016095431a84cd05b245cc5038acd152e15f475c8a86945307044a24a0781be17942f08dcf02621ba48e9800b0c6a133416c825522e6177c37287a31596202e54a857d1d722a1231ac525240a16a2292c411223a2d320abcdcf02621ba429c909f0b52133435882d906da45cc5e640df9b9e04c40ab828102c6009c37286dd0dd2149406f86e72166202c71541579b9e04c414382d90dd20adc0ab80811eb605842a3863482af))) (q (ReplayFast.packedGroup 6 0x692008c9a905b20dbc00880a50166156a03bc0770fda02e43cd83431dde1a3c5b9845904a606dc1d88621114e475c0ac41678bd2050e2b881bd211502e605c814300ee17a4777868f004e23fc544414392ca1fb403b879b16e611643ec87dd2016100c30d40b980ee3bbc34787ed16e6116405c8253036e0ec43108d8d23ae11842fd40b980ee3bbc34787ed16e6116405c85e902ce050c74985f482cf1fb484440b98fda01dc5b980271536009c52980771dde1a440138a0d00ee3bbc34887ed16e6116405c8a8f15223d34157816726ee238c473416793de01dc777868f14ca2a540b38b4a817301dc777868f004e299c45d80771dde1a3c22c845d0032102c8db92271df635ea04ec7150e3d01de03b809d0fda02e439587410e7e23140acc4610016021c66a40b9813a1fb477781590fba0a8405c87310ed21a7400540b98fda1e6c7778077013a02e435083410bf6021c3fb415982b2027203bc09d00ee0566230873d034901de04e87ed00ee05643cd8bf51bd61f7495a8527201501de04e837905421bec3f6802717ea37ac03b840103ce10e400c8a430f422a6c50682ed14491006200843984a60692200c7ed00ee37ac04e8709004e00646c28a5f15723fb450b43798fda1f72167c2a11cf102763f68cf30fda24ac04e8f671dde1e6c19d82cf004e0de446f847c86f3195c35081711b0a1b22167c09d0fda1e6c19d830b1dde0b3c7b3892b00322fd43418379018610e40db8ae914be2ae450b8ac7077a100221cc09d1dde1a0c0138a9b0fda2fd40138a9f0fda24ac7b38eef0f360cec34182cf06f20c2c06183bb004e10e43b08aa28873009c5068401804e38a44418b21243a2a721bcc7ed1256405a061c7a70031027601388df153602743f6879b1dde237c06183410d420de40db81a48187009c512809d0fda3bbc46f892b004e030c34b88d7028617a455341438fbe36342fd40c38df602743f6892b0032009c5338a0d14a62774429409d834a1fb43cd807708722ba44ec913700160f5c1a387d90bd20eec1858eef0df6009c3c1840106e21b0c5738f5b0286067c0af861d094a12ac2b0811b14f2038448880ff013a030c0138cd91449030e50089a712ce0c0c61480c2887301dc77786950fda24ac00c86fb004e1d1c199891b141a25943f6892b0032009c4988d850872297a498c0270d9a2a8a3a3c7ed125601dc77786950fda1e6c18580190df6009c5128747141924ae3ed89330fb1246e3d38a3091bf40ec0d2474795462a7c5b08a9c86f30f5c1ec800b08c214ac95a8cc483cf020c3f68f67114e237c0b882cf08c21f642fd81e706f21bb43a3403b97b614d2002c005007523fe0138a4e918b1fb485a8896824311cc23b80411362047c09080c50332074c62082fe9177009c54e489190120b1444848aba0f23cb2448c533206521be295884a90b71fc4675817388c21f62082c173020a23142ee45fd8bde17f242cc5e70bd6002a425c7f319411c162e38c808bfb0f6488a450989c215d2078c4e10aea15c407980f100fd13863c48ad70991129e1d083a308a20c6a234c4610fbd117e0cd89d08897068c40489ea884b1fe467b43cd8d0a00921bcc68300490cde2258248863741e42b040ab8c9e02ac0f181db066d0c5e6d08080861b3d9c29b8e7d01523bf4144c4eb0a1107960d681e483e7125c3c741cb88f64a3a03cc71100f106ce311808082cf1fb418d40b98fda4b5a03cc321192101de3f68b1c80531a64673401980520064032c317138100a65248dd5004e361200cc029124228d40328a4b0fce086c67b8a451436006452387c32076129c2e685c914821c243828a39147e22ec59c89e71c4e280a00cc06514961f9c0138921005201dc4a085cd003228fc3108b71094e09c413d873b0d7e1094267401980ee172451c806514961f9c490821b148a28d467b8a1b061a24ac4d7896f0f2623cc47c88fb17fa300459088251c421e0c25383710e121cd439e873b128a21d4520905d038a02e432c80c30032059c367883508d2203203bc065149600a449440659bae16e401489212702291c032816b0f9201dc50d8aef098a4de48d240779472375c16e8cf50afa0de40d9406580520a246eb4029924228d457381430dda25043728a3f0dbe1b0c2708a4712be01943f381cb077600a451c83cd08bd00a62708a4712be1b9451f86df0f2623c457586c315ce050c03287e703960eec18081ef0dda00a463a8cf7203223cc5fe81c1189a15f451b8a3b202e04ea032ca45146a1e4c4798bfd0c6e23ec41288f115d62e2c47c88e918ea26bc4b78a4b079605ac03b8df300ca28e40b98079088200820e5c6c30dca28fc2708a4712be1b7c5228a350f2623cc5fe863711e22bac47c8b2111d231d45738143135e25bc67b8a1b039607cc525891b17ee290451d86071ebe008426b8f150e12129a0f9c79311e22e2c0b580770bae07ca270ca3515ce1bb44a086e5147e1b7c52286c30ff21e0c67b837102be056c50d84e1036e292c1e58dd71eb23ae45018a3900be22ec11b89e689c30f8425387d70c2d129e0138d851492086c51a84010d861b9457381430fb21f6c2f483bb08bf28ec0138d85149228fc3c18371148a33dc50d8f591406117c523903b11ae279c18d88bb1471117e186892b135e25bc3c98c7511e623c447d81cb17fa) (q (ReplayFast.packedGroup 6 0x96c2da81b9018d075e567880714c228cc1c281d723c22a920ebc1c1079643620a2c1a500062ac40028acf0186201c5308a33070a28641908621025629d44ff81450ca607043944145834a000c55881450bc603342278488828b06940018ab1000a3752061c00315620cec06140eb94ea379c79340c380062ac45b984a0800b1fe457f800480071d3c0d286a9025629d450c804712b6267c0618acf0ff20a2449087830ec20064530837114660abc0e483211bb221e44398c01119a2f24575888911320a9c195821713fe02541e58a97203a07c40fa83ef01c203ac0c5811b101a000c0af884910da0ebc438825d028a09144ae40c38186075c2f191971549075e2f184370e9e06940958a750d9a1ec431980b3152e06fc0eb8209157618dc23388c716b63692104c1a504ae0334136812b0166189c5138fad0f1e1cdc519820906be0d64917800b087219bc0cd902483af04ac0d2863301662a5c0df8e83086e29d436d870920422aec31387370d7e002c5d984f30e0e09e429d8fad146610e4403819b0e5d06fe21b863314ea095436d87090e7248da095c12b05e20bbc3fc8807100610e40d28a331baa0b44837805f0a723ae4054919708a2111c036928d0102093c1ba862f03ae06fa177c4011466300c1774403886e465a177c7970d2a0bc42008a33034a1d840958acf14322aec0fc8ab11592298418a84b903821b345af8709263606943cd84a105a2365c177813504ae364c1ba81be85df0b4431782ef01020bea200c12b05e21e5c34a8403080210e2201c7970d2a06944908ac905e22ac40958a19159e127420542f18256100c0d2412b85e204ac5b942f185e22d9c3418025176a10e2178c683004a06943138a3324ee006416881d9154904ae40381a50c4e1a0c0128acf08ba28cc17884650dce1e9c00c8f8d05a204ac1d886af1e9111965438ff313fe1a0c32781db164e11ec2bf445d8d06009456780c316ce069434180251bd6201c21c86330b82178a21cca6115922b3c50c8cdb1561102e56782dd034a4a8c201c12f0c421a3c60e84a088030de455243c18d761afc28984ce836b19bc0da881087630d9c55e842f053a19b21bcc59f00bd0d0e04480850bfd0d06551825b24b50cee3cb88cb15490cce4648a18861b2a7c3868a9c85fb30c455d41b3836619042ae42ed91de2ae2144c7f9002d094e33b8dec847f1c8c35d422f845e4a242d285a90a22002a117c137162908b619a8c4283cf06f40f18bcd0aba0bdc2278496837b0be40de82fc83b3326c12d41c785b201720dec78b15ca125a0b0ccf9075605820d9c625036505862e98cf9177e078c0b082fb0f16219c24b416199f2078c2e98bbf0aae194c81881b282bb38dc07981c70ae1050e230815c806b0764312804501ee021c4ab86771ce6193c1a3827921e2080c01a40b38a6e0254059814302c2180c2e385cb16a632bc76b8ebb0ab9058605981430ff2025403b8e7d19020584211845b00d22f2c6b78b7520dd058604a8c810a6e15c42ba85eb111d050e29b809502c215c42ba85eb0286223c38241618f2e058429b8ebe82c31e5c0598537012a06f42118ebd0cbe01a43308160837b1e5c0598537012a227c6c38661090205865e580a70f1d02ce29b809501661e5c3cd830d0676171c35081430cc205820a1c5370ae215d42f5888f105a116c2ae40b38a6e025405985710aea17ac301888f190102ce3fc80a5016614dc0cb8497037a050c64041bd832e125c29b85c708b615740a1cb33010102ce0599197028506de03b906e82c312040f940b38a6e025475e84230b8e13ac24b80b30bce1fbc3c740b38a6e02a47b38b531906185204ac095184e0cf461280b30a6e026472880d30c1e180c2e390ed1d7a32ba0acc25b20dd02ce059825b012a309c0a1c077154a1e8c3fc8aa281731e2431440b3812a01dc61387f91ba902561178095016602e43fc879b25ae18a40a1815902c2064e3d5801882c31fe411f89912496005c97b84810ae237840b041598ff2389c1178ecb00ee29845588a75146628640e48a8702b238cc467887b0a4237641b88a4b0f0631cc11f924b25ee1f1c24084f50ae2058621a85e709a5056603b87f90d861f0c2dc8aa482871fe475185c9022a18741448e7c817302cc76580b90d0a0292087c0771ba902e604a833300ee2f0403b822f012a02cc350862925ee12042b885df20dd02ce1178077176a00947eb8dd501722b3c9c480b3233d02e603b822f012a00941998fd71baa1e8c1a791ab22e202ce0cb862725ed02561178077012a00943ce80b30c3e064c0cb8483007641bc2ef8b75021e043430a8eb923a6253c95840b3804a029603b906f0bbe1ddc2da805e812b02543fc8077014a232c83740a580ee19dc02f906e812b19dc7ef8047045e01dc04a8b750ae615d48ac85e712ae121c00a80a50166067c30280b90ca62c0413d822c81732efc83740b380ee046c30e81610026172483740a58a6a13bc0358b00812b1e6c117810f012a175c0a140958f36043c03b80a50816252c03b8de706663f7c33b80e10f36043c052840b061604040598acf14c22aec4cf89df14ea286423783850c620abc43f888311020f0c1e08c011642226c507846507ee20d40a3809481673e8c4878881060a0c0c1e292971a35029603b80191baa3a6c6f2407780ee) (ReplayFast.packedGroup 6 0x7bc0218211022e189c122878d092e07dc4df826d890219cc2b886470ae909160218211022e189c0fb89bf1a2a270a0fbc57d0b0a07564dd80d3134504660478371074a230c4d94043823219e433a867713ae010c4d58327136e275c1088091011a16040ef89bf0ae215d42f591190f26451447c81ef222d010e33b89d70cf226dc31380430b0e077c4dd8fad01a62cd44d7814d8f4e276a08cc679136e19dc4eb86750c4e199c08c81d5029a26aa08cc6630cf226dc33a867713ae189c0ea89ab03ee046424b848104d907de4eb82d303ed075623189d70c4e0c9c0ea41f78f1e077e2c38581217626ea0eac9d313ae024404680930f2623e44748bc9115a1d7414584990d8638d208cc78f099210b4242850f130204620a6d17505a23eb409a84c917d10206040855a815b14e429f8ddc800b1ec46cd919320de0a9c00281df05b2075471d8401029a474a002c7b11b36464c153906f048a00145438003159a07dc98b8003159a33940568d2107a2447c26591a30ed62d3455d81210e120d620fbc003159a1ec483791931b36001483a81f7015b42cc07a80ac83ef1ec483a8003159a41bc8c980551562366c1538ce50d8609140028a8705d60f4c168927d11e62ff431b8437011607dc84643d387a648cc62c825507a20d9a1e9c4cd00062b349618e4b0e120f44824911f0b461cdc0908abb06b331a450c42eb85b204e41b6827316750a9e83785bb02620e4c140907507ad05361c8814c848b17941e992ac83bf18b426681b925fa474a0eac4c503be42cc036824504a635b40a6400580062b343d8906f000a07543c940059b361ec48379193000a015455886c311e62ff42018636800b0014316862f0272077c200898d213e42cc0a641df8c5a18bc09c878b0d6e1314859836c800b077c1228005098a132c85982530015001671d800483bf0b6416b84cd000907560018acd24720c7c3bc89fe837f0afc03640db950e484c001c0030e86000c06d84a3159e06fc56481a5082e2ac436681d50f3e29841c2869b20de16d429c9197054e10dc586887883ab000c06d8be31465036e06d83e4837f326400140db954a06fc55881d501b606920eac0030b6a07541ac81a483ab07540ef82ea837f465c29c85b50c66069474191a325c639949bc800b152e06fc36184019c76166a1f2c74300050f5e2d4822f099a0b621e7c6f10de64d721afc1a3120a14ac6af87851ac216b21acc62123c10d163fa900d0fea0bbc7a5873b00150cee2be8a8885e31fc4399889685df1f6c1eb8172857b1604544424387ca2812075c24301d50a9e3ce855b061634d2137c627047d09b62c089be84cb009c4c1425d9002343212dc2bd1012068c482841b1eb6448a0ddc06b00ce1752090c027157606ec54b8ac903e62ac412d8acd009e267c2de91d30b7216d45678a870d9a162c2c389ff14ea0484519923924fa31d40fa88f311f223c46cd9193038202fc21b8c0116422bac30485c5141d048602081dd0672048456d8015200906ee013825b159a16d40dd425b8b6a009c371800283e7009c0f9825b04ba16e4567425b804e013c12d800284bb1ec4013825d0c4246fa12ec0270f62474c3d2825d158647841c6827b029a39320f9c0270b6a2a1c132861f004e000c8e981df03e6069212ec02704b90996566857d0b0e2a5c0e58a7484bb01548df425b8d22013a129c137162109161e89365098a27b210bcb850eb9082632692b10e0507d6587879283e701548f041f181aa2efa0f3c5b5026e4cc20ebc0c70ab9056613d815f00d9055e837825b1ba905161a28dd5068a0562097c90b0e6e44b2095c6211c7a1b944be864d01d71b4435f40c38c4238f43728f2f0c9a2d8c229844901122b7c1e040ab85b21e3a01fc43d092d003629d855b0ab2034457383ce800b166c97e909e800704ac53a8003159205c40028b67001a09244ff80a511f900360958a751432000c5648b67157605c4567880314662d943448ab10392003454b846701d6369453088d318023fba006ca191466000c564800516ca1a2455881c916ce2aec401812b14ea1e6c185800d13fe227c01f843703f20992006c0050a6e000c5648b6715762d943448ab1143207240958a7502e22b3c4018de714c20e1450f8b9310c2234c50e84931b4900160018ac9100630242504003834a000c558800503ae04bc00680ab002a030c403874f034a000c55880050c4204ac0a2825b05ae095c71d86bb07824994289877b04a63de43a54145825e06940018ab10c4204ac0a286771eba094a0a2c4a1025f1d3c0d28003156200140618807001a02ac3108157025e05144be931b036238ec35d85130e960a847bc8f1d0821055e5198ab10cee055a0a2c0ab002a06940018ab10c4247843298457028a095c1e0414580062ac43a781a50c42030c3278677100e001498d400d8156005406188070e9e06940018ab1000a1884095800d03b60b4c32786530cee1e5482d82f5028a1554244931a828b188432980151cee499471d8e5a8157030c0d28003156218840a2800d01562a9412d91e1041e09bc0f940ab819a240405581410f2a078c0f38653089e0202006c1a500062ac4097800d154905160d28003156200140a281d7825e003483741458186201c5308a1914660c8415781a500062ac40028621028a075c552825b1d72))))) (q (q (q (ReplayFast.packedGroup 6 0x16142c589b7137e26ec2998bad0bd241045b487e502ee0bfa097c12f13b61fe401c8379138504be03b80dd8f46277a061c75b01071c442de4047870a406a021c05f138500e601c808301ba26cc10c89ab03da010c3c6878b009601cc0268071009201bc01c8837042202440468093008e274c0a28e89018623e447d81c111d22f24412875d0eb6087480d86c30e1207bc1b986530ce626bc21181c6808f08644d5804b00e60134038804900de00e441b80470cea05c409781918f4a276a0b8c219135603744d981ed038205c44ed8385180a406a0b8c2190422010c0d880470cea1e2c701864b0ffa2542023c2191356010c0258073009a01c4024806f007220dc108804681bb08644d58043009601cc0268071009201bc01c8837042208c44eb80dd13a60644023c943008e276c0b881b103d1064606e89d30cea08c44eb81ed008608440c886ef13b61e9c06189af03820b642b3891e832303744e9823113ae07b40c840dd843226ac11889d703da012c039804d00e201240378039106e051406e896d13b508c610c89ab03da012c039804d00e201240378039106e330c4e98eb30289086601c804305a2019210bc7a913bd07de2c689b683db0c3c4d5831513660c747b389d6808700e4041804303820c740614047864e07241188c130515010e01c80470086276a0eac58d1346161c0ef83cf1375037604880930d8e04aa023c0dd13ae011c4d58327025e05c44e9804b00e60134038804900de00e441b81450cf226dc0ef805c825f04bc4e98171864e012c039804d00e201240378e6912860724061412f864e012c039804d00e201240378039106e04bc0a2c07300e201bc02680490096250c7538c13195504be30f817081bb00e40d240478072011c041c1a513ad011e18e804703ee26fc03f89b70396270a03fc5870b1a0752023c0390086276c17d8371074a0bac4d94043809601cc0268071009201bc3d288368073084402180dd01063fc401c403f8122024c38487230eb6274a01cc9d7007226dc02385870b1a26ec4d183350346323a01cc9d7007e00e403f89bf03ee16144d18335094e3cd203fc627032e11ec29b8ca7259e01fa01cc9d70c4e26ec01c857d137e11ec0978c0c8107010c31389b3028a275c1968083138e05c44e986dd0323385c0e080c282e3024404980c30f26070447c864f11d21bfa041c14513ae26cc04189db0122024c7da88f911d205c476489d282e302444d9814513ae0cb40468043058e3ed20a2c04318562d9c4e9807713be26cc1228117878a4a1206ec08313b60244039807100de013402480930096045c4e980dd12861b343ae89ab01ba239c431830f1d4d04ae10b879281bb037402186270c9e01544e14117822e010c313821116d6055449641178e4626ac04189db0086189c039807100de0134024804b022e250c0b8814503220a3c095419186e202440478bc90f4e22744d78cef15f60eec1c989b306420fba0b8c0430106276c704819108560b643d389ae828b1c8c04189db0c4e1e9c4d7836d0d76339409889c282570724048808d043103764d58627042201cc038806f009a0124025897d01ba250c0f481ed035a09f4095823f13a504ae04189db0086189c04880930d9a19b438487591e12239a06ec1c10106276c4d58091011e03744d9838506420fdc44d88771fdd045e36e826e81bb26ac108897d022e070404189db0086189c06e89d71c0219b439a81198f46000a08bc1c10c96020c4ed80dd13ae189c4e18027000a2bd435f81170a720514932411781561eac4d740dd864e030e3c98b7f0515020e04189c70c4e010c37280dd0562030c4a088f4818738f408b82b10dca193479780c309ca499467c8aee822f15e411940dd8422010c04189c70c4e1b943268e3d025625f46ad86bb0d7e16f439c84e50f56002c4d785b90bca14f41aa8d448107010c08c89d7185604644eb80dd136605c44e98091011e045c04189af048a0fd41df85bc848b010c3138091011a226c44e886311d2091208bc0430232275c06e89b302e2274c31986270422024404989ab022e21845e48863180222744738dd920361d7473a89af06e21b0c3848b2d0f9219ac35c8827081d04660b889d30c660844048809305a60c743c988f911f623a45e488250eba39d408b86c302321f12169c2d3100226ca169c17113a6010c3138091011a0cb43c988f911d22f24122ce75174a08720b8c043042205c44eb82450ffe26cc1968043012202343c982c791f22f2410e828f83de2daa122c6270e461b7c35d86b90efe1df42a7828f09c60b1c5cd8b2a81bb03744e140438086091418e89d6848b010c185879b048a201c4d58321136509167b383151365010e025804d00de01c403980490086250c048808f012609144eb867d13a60b4c21289db0d9a3d9c03b89b300061d744768825078a0fd2169c211048a275c33e89d300960134037807100e6012402189430c4e045c43188e705a6276c17c8091012639d43ae87090d861aec9c0827112810d6676489da85f31fe43c142d38122024c76442458f2623e45e48043042202440468117043a0a2c0f781c1048a1e4416982fb05f20dc458182eb13660cd44d180390b0a42ea175c79317d6406a169c78d092e09b44df85810afa26dc4dd82a7888e1572136c62704d90916048808d043a) (q (ReplayFast.packedGroup 6 0x269c01183cd13ad008e025804d00de01c40398049004620dc3d485bc804701fc3c988f115d600fc0f78023135e3fd42de4023808e26cc01189d31f86277c0b383951655011e025804d00de01c4039804900fe00fc0f7808d128e2f443848fcd0046274c3c988fb104a23c45758b9d203608fc4d7837107760d9c5de82d10dbe26ac02389da811b008c4e9807f0f2623ec41288f115d602344d981170b79023601f81ef00fe02344d78ff50602277c1dd87f31771023601c89a70d020b1437087230c4e00fc102825900da20240d087850e5e08ca011c07f00960134037807100e6012401189430f2623ec41288f115d623e44748091012605343ae87090d8a1b344e789db011a277c08b89211365023601f81ef00fe020c1dd830081071f9c3ed4023807e01fc04189d3011a023c01189cf0c421e4c47c88e91cea1c247e686ba8047020c4e9806f00e2012c0398049009a023c4a3803f03de0244049870b00462bda047c03f03de01fc01c89a7040a080c04789b70f2623c4575830501c2077c2c089bf1bfa15ca047c08d1caa26ec0e38039134e00fc101808f028626fa047c4c908f60572046c6c30106274c03f8091012604aa041c07300e201bc02680490096020c36e86ef032220da041c083136600e44d3868d007e07bc03f8091011e02344ef80b107760fd444d8881173a085a046c083136600e44d3868d00e601c4037804d0092012c04689ab1e1618843d4883681631fc41488896810700e44d3868d007e0b14404808313be02c44378f991f360f6417840b18072269c404808313be030c0844083810626ec01c89a70d1a20241628c1b0162059e3d189da821307544db40b18dde2e6c41040838072269c346803f00e601c4037804d0092012c2be89bf0b0e162c4db89a31aae11ec4a380830161023601f81ef022e0f142cb889a81070b14682829f021100fe041807f0072269c048807300e201bc02680490126012c0b989bf0362063c0fb89a30346086485d803f0d0219ec4e98167128605344ef87930e1a23e44e788e904ba0d6201fc173043242ec4df81f7134606c40cb803f138e187c35889db0f4e4bdc4d7403f843a23e445681b102e626fc0fb89a30072269c0788463032e086485d8083136e02340498499086e075c336803f171e276a0ebc62b03ad00fe47c88e911e62ff401c89a7031e07dc4d1833f036201cc038806f009a01240258709007e053441b89d3186a070411e421981060d4c4db41f7810607da0c7c083136e26cc0c7858d1345063e0d88173010626dc1a989bf2176063c1e283bd13be26bc2f48407228d063e03f8091011e0fd444d8881031e0384181418f831e15ca0d8c21904de020c4db858d1346161c4dd81df00de01c40258073009201344a38173137e068c0d885e9175a059c81c87e501e608ce295800a836300e44d3833f0346277c0d889d3058a24141198b9b21663752119c5c71db1086604189b70b1a268c2c389bb03be01bc038804b00e60124026894702e626fc03f8091012609144e982191366068c0b3823313bd059e3fa8166843309144e983bb00fe1e44039807100de0134024809300960f144ef85e9175a435c3f080f313b61c242a382191e2909161dd8039134e112c4d983c5077a277c10bc0dd135d063e2ef89c2822f01fc08b417381060a2a0b8c1610abe115c2278e0d0d79050e01c89a70afa26ec0e891408107050c4e980830e12053603f8170828b1b1478a40838072269c04189cb0d0e01fc048807300e201bc02680490126012c823866d1286189c3c9883711f21b1487a4143809601cc0268071009201bc01c89a70106272c3438b6b106e085c29986870fe21cac673817281871a642998ce708c2341444882c50e62002c0cd845f1eb61862041c0831366030c2de40b1936602c44ef80c3878a08fa058c9b3016200e44d386990a66030c4ed87fd031e339c06e83df08c205e465940c380fe2f9406140dd8fe2216c67587310285030e03f8091011e0fd46e883bb078a26bc4ef87f119d6225a058c9b300fe00e44d380910126274c06189db0f2623e447d88e9104a1d6c3ae80470e161b0c36680b11355030e03f8091012608fc3c983bd078a23e44d789df11d21f9c3ad87091255020e03f80910126020c4e9879311f223a40614083810626bc01c89a701ba276c1ca87ff04e9037601c89a7029a268c3c8814501b9053616282448107020c0a640b1939e271c34980b081070a3c1308b9b0752020a147c7ff0fd2274c0d889de810700e44d3808313a61a641628c190a5d020e03f879311f223a40418e7484c300e44d3809101261eac4ef87e90f8a1b0c10e88f911d209843ae89d284c31fa434c82c517f614a41308418851716044db426f936608fe03f823e848b0cfc7d241b180fe06c211fcc4917d64a12119c711170e1e4a118d0ad127104b6096806c843b01fc3c9412f83d204ba10cc6c7106d07b6298880911820f64230800b0c3213d442541e99fba074c066412f81a63f740ee90fa80ff01fc18c89b280ff0c2c01c89a7025e26dc0ef858d0b0e268c4dd8313135601fc04c80a90b8e244a097c039134e0c4c18f89ab006e268a01cc12f13ae0c740378071009601cc024804d0072251c09789d7012202343c988f917923b4a0e3c58b134506c638881719e2639d20a2c9d70b1a) (ReplayFast.packedGroup 6 0x142c28f8a3d116205344c4422b941a07f4550832d055e0f143d483f1153a0dc43c14229941a07f4550832d153e1e4c47c88e915322a8c36687a718fe28f4384821d925641ba046c62f011908663d58002834b0a240d242039cfa080c64041fd83fa01dc00141b7836e41ba0fed06d036f1fe40db81a500ee005c6eb8002837b294c00583190f260c6483783ff0e7613e45518a0d11e623c447d8c0115d620941818301114203840f79143153606f45d68c47019229e20e7c8fb104a1ee43a88148837b0c6418081fd03f60c0c5518a0d0c662a2455580ed018615f44288a79039e06f47f78a24842f41643e98d46842702243a0883c840725544d241f78d8a29520f5c0cd0abd07a619c914883c71cdc36040858112021428a41df8ff60d1a0ebc7bb1cf62b9a0eac3b104ae09cc38041cb8ac2157467c90310199071e3c681e8837b034c19c81e1037906ee7458aa282371ebc08d41b18c5e1afa0d6ca251f2a28f2062c6230c4a03120c8c9f30b0a2a2a0c7cabf062628aa0c0c11d023608a41a4417d959a2f4455d41738e2a45fa0b3c2e721ae1cf439d84b0820b083c09c85a8813b376c1158a148047008c0824025804a008c04e415d8046084a0a6c02305b5050e01186ce827b008c0128f86826700940118af28257008c0c0412980460094305411f8046204a08bc023163d042e01280231c3902fe0118025017d0426011802520c503ee0118025102d00860118025004103c601188bc819f009440a40c3804a008c56e40938046009441a4091804a008c40d408f804a008c417407f80462062039c02310610166011805880e3008c4154061804620a201bc5b5027900ce83c8c8080631a1c31380ce805b0184016890b006217a43fa8bf321ee1f62018c061005a072c039906e805b0cd4030802d00e6068c46e80370f2200c42ef804f012241dc1d1808f00e249b417b82f5021603ec2598baf07664de2018c33500c200b4039807f071e00c43fa906e805b068c016863c806301cc0d188dd006e0cd40198030811f41dc047407f80e61082038c02700c211cc24b8dd504a60b441c7847308ee002c1e892891a3e094409c406f874a0b24038842880c301cc0308027066a068c3fa8421071e0f52030c061012614b406189a1016201bc03f40c3812601842e380b080e7200403940938746024c03080b1951202be2be8a7880c3068c030877901220e8c19192e51a4501863bc83350f2217842f2800b015e02c40308921240502c63d1877922b902be0d1853304b618f2049c06f21cd01ce1d28037066a068c03940918a5a16dc30a408f83460cd417a82f703c6076c0628dad0992188c22284730a5a10d4273861480ff068c46e80d321ce08b41d08185122243ec07f80ae80e72e443e28071883a09e4164406f892e1e3406982a6806706ec164403183460cd430b81171aca179c296800b07463902016c53322c2096c42c4025806200944cb802d062625aa016c025132e00b44bf858512c600c4019807312e600dc18e8966805b00c4019807312e600b40128997012225ac46e831f12c500ce4bb8025132e01c403f806f011e00b43a7807312e600cc4c587f5175a17a445b90f704821f7a048c0250626265a03fc99312ee00944cb807f00e1023e01685370066262c2f3848c80ff023c037c99f00fe01ba047c02d0a6e01cc4b98033131617f42f4848d0fca002a03fc07312e600b4218898280e700944cb807f004a265c039888711f63ed2039c08f110e23ec039408f804a265c03fc31914c501ce012899712ce01cc1f591ee80e700b403f896b00e604bc5a082d113361e9c4b7407f804a0242039c02d0a72260a038c58112fd00b6012899712f600b42c58962805b01c44b3897b004a265c019898b0b0e25dc016855080e300944cb831d006300944cb80b10f2500be23d868709c22b82016c68708f603c2012c033131600b44bb868300ee0092016c02f12fe00cc4c58031005a01fc2c189631d96104c4b9896700e2217c0394071805e25fc2c1896300e23b2c4b98265133e00c45758983048e3f544b54071805e25fc2bd897a805f00cc4c5808f1bd625dc0178963012600cc4c5808f1bd601c460480b2812716244bd402f8066262c0478071130e00c4016802f184e25ac11b8967061e07245d5407f932600cc5b3898a80e3260c019898b0cee009c012c99f004a01ba019cedd11b2221c01980710f360c2c5314033932e01fc018802f0186264c019809311b20c4c18c831d063e221c4b5897312ce258c184803712de25dc7cb858712f5030e0618963063e0422061c071006200bc061888311f20c244b7879306160c4c18c831d12d625cc4b3838f174d045e2f5911a80e3045c40087f500e2266a08bc973011e265c18c808f132e04263c988f901872c8476e4033806200cc9b140b191e22bac5314093806200cc3888e590f2502464cb832514c6221c47d8c48811f09944cf87a30ff2266a046cafb04ae0ed203fc265133d01ce18a882280e31e8c4cf406f8f46266a026c0d31f8a04bc02083390332125c488811e809719e430f847b181a19bc256891f035a1434264817c809319fc49782931771011e09484f68087095c12781330252130c036403f92e207ac35d403994f6451a011c5bd02ce008c4eb89c30bda00e4011804313ad00e62de81670072))) (q (ReplayFast.packedGroup 6 0x187c60e82430d3e05e430a817902fe0b3c384809d12fa1b0c28e8bdb0ec6056430b836d0b220f847b8925b24c63c54918414b88aa03340ed891e81f3061407c4129819a15642ad8451058201b2040c0cd010104663f385c91e6d043e4ca81df1bd503de4d4855b0ab2031c06884570c4a0e02062c5f119d60ad200dc01b03fa2a843c988f911d205cc47d8825164229e42d885af127e02cc05e80711f520ab438983f7012621242c580c0817b195c01280c30eaa13ec4ea40b391f620944788aeb078605b41f9401b83fa2a8400d8a790d861edc36386cd153a2a64310879311e6300454c8a0d03fa2a842c3854b14ce1a4c78582e11449029e5f38754812b1ec48378db10fe21c9410e40918b1629e2030c32d03f21e4c57683068037029c19682af0f2623ec41288f911d2007c00d87b318fd007e1c4814a80370cb43c988f911d2007c1578bc900360f0c030401f8da6136200dc01b003e087a030c28d07760cb43c988fb104a23e45e488e9055e02ac04780910126213445a80610daa0e1c66387a50f460fdc28f813d018207e404a40ab94f21c4c38b870f15362a942be8a9d1a4e17a454440a7865a1e4c47d8825055e1ed41f840a580e21aaa04ac3311c350166062914a805701640154085977e03440e5407795aa122202cc077023100ee51580bd13ed00de04f83028027004c3d74035841608341ba829f1b2500ae015801900ee0862015c1a500ee0d0401a802b14e6029401b402ba10e00aa01bc03b236900d65b3802b80ee00ac01d8035233e189c01b8683154614e44cc8fad021d00de0878037154500ae03b802b036d011628f8059116900ae03b8acf006a011424d82ed232e021404a86fd00562ed49c4409580ee0bb45678035008a126c0429197088e10dc75c8539062e1eac8dc40859d7200ec03b8acf17c61e7c34d8e6114be0d844fc8ba12312175c440890f1f41011601a803b13fa123c0598583152900ee01a8aaf0076104c55c80771fae1a5c176916f14e6025454a8aa317c2465c94f88d28077285c01a8aaf00ee2b3c0228ab903f200ec6f38805158e30544698aa30a72091c50f8a308077011401d8077159e021412486952711021652f8a17157207e403b8acf006a2abc518856d1faa1a544ee8a7280bf18042a14045999e3b2c19b8a31142e0c3c01d867d158e00d45578da900ee2b3c0808a5f06c2467c15791df0c4e16740558383008a218443f8899121a2d741fa81ef02da09b454a87710251011601a8aaf00ee2ff460082e3016e157421b8e110d8600ac0db403b8f3a0cf43cb8df5061600ec4018ac6807700d403b83610e9e1d348cf856d036e00de31391970b6a14e40f391a30156108c1b2403580ee055c01a805f14be00dc33b861f008a1164563803b0e4e3f7c51886691c020d8450b81ef089e0abc4ba808515460dcc7e981d9149100ee01a8a9502ae3e0a01bc0a700ee00ec0b2862100ee00d455180370a7206e43c782d924b5029e56080770f522b3a02fc077036e01144658bb4808b00d454a81570ed900d622c8035150a055c539809514ad00ee02f81b6806b01dc01a8bb5119606da01ac53702ae01dc04a80350cee1a44101856d237e172c0d98362806b029c0ab8095045a01145a98caf01ee021c0bb82330076185483c92b1071a00d42ab8f7506fe203a022c7970f3a011430185e70bd6080c00581550916081c100834721e2032a053c22d0f2e08dc3018c811352029c31a423796a601dc11981971ade3ae4837423382ae0292116c077159e18848ce41bb86e600620abc0770376055a112c0270c4e1cd4336866b08f211d42a182971259078e31380ab099a078c23f89c88447196c7d4903c83eb0f644b441af9bca375c525416f81a205ba0bdc7bd0b92057c13f806d120e13bc309817b09e6156429d80cd035e44447e08bca835f184c0bd815f00da1d140698113075e20744958b471b6504fe0a085c90f2206bc09f80a301a213dc60c879311e62ff40fa8437232e098c53341f5a2f216045368a691d4a29ba0d7c5c90f91054e5588ac31d4a2b2209fc9390b9204fc8cb85592176054c23841918b0a27c20a9c585035e2b9a09fc6c3028210dc09f8ae701a207d40c8413f888e13cc21b8e9f0ffa050468081530e02019406387b10f221d9c16c8223027d054e0c882251d4a2a3c2c289f6828302dc2e4879102a60dc40af822d165e15640a080a307561ac415d8de910ea288a116cbbf0a7224642aa822b1449054e2e4879102a608b4597855901461ac432287c8845b1e2429c90bb0aaa194c2c28bbf035f03444f84153850617243c8822d0f1a42ec06687c90b0a06bc5df80d102a627fc1b687ab13cd08b62e48b2f0ab2028c32486b08457072c05b87890aa6194c3e481c106e20b943c942298f12156a0b7c33f12790526066855a80472a941e281fd15420cb483787fd153e0abc3c988f911e223ec4748aeb104a0fd40b780230e321c5c07d4023865a0abc1e2814918fe37ec181826709b613f4011406f953208a4529806f154629e454f81fd15422834016831d14ce1e4c4798bfd11d501be19a81a300dd08a654f8a0d03fa2a8454c8a79055e0cb43c988f311f223ec5fe88e9104a08a41158aa5029a0dc41d582e90d86317a0a6c93f0f8e1f143c189410d862a7413e827318fe331c75486cb0e1e) (q (ReplayFast.packedGroup 6 0x18dc26b873b0e7a0a9408f800b03ea02ec4f840bd814e2a944b6814b1545027e04f80a7814e41b2055d0ab0781029e05388010f8620040538941074e1f12053c1fd154200b451287a315462004053801b064e0ca450689f1034602f430b40a78f462a8c05381a10155029e36187a3154620040488a9f01ca1c2447c88e9014e173c055409181ca024407587630eca202437a8c191736173c0d084190c3203c615080ef830e1464005409181d607f455080f114ce14cc40480ef1aca27c45db809081df07f455080f114ce202407285c9128229e41d382c30b1615f44f88a8903461014077841881e307f455080951546049c0788113025a07f424786a3012a2a8c40487cb238214c43c3840d1db1044e0fe8aa10226112c0474113812a2a8c404812b0f960e548e082c501ca0a84097811307f207b40c383e8825f0254551880907fa04ac3e5412d81ca1cb40cd8095154604ac76c91c0825707f455081278b923aaa089c8091a964702078c095022503be150885881d7025455140e581ca2a8c40080eb05de11c2075c0e512422a8a072c7b1028241ba021c255049e010c00584bf20a604b2067c021003502fe4008b9b16de10540d081be817b20042e789410b9a0e9c07740ab95ce279202dc3d100b502863d38aa2813f027c552408f8b1a27c2016c08f154a1e8c016409f8fea0bbc3e08f4b0e7e002a047c141005b2a8c40083a5005a3a7c53c402183fa2a84010831d141900962968d64804300840128a7902e6294c0fe8aa1063e27c4069812f0f1a43ec1d081e880b3074c1798148804b0084016817314a5008651281fd06262a8200fc1e100b22cc200dc1fd1d8500060fe8aa1063224fc366808f00ea007c3c988cd11d22c8400081fb11e623c431b86391a4a19744818aeb03860c041e18025114a027c666801b09ba00842a484910885027e1c483ed00e2135c3ae40218d9a07f4550808f11d2331c506875d119a18e47de8021144a07043d18aa502ae23c457587a7147a0b4418c8305060203841f6801b1fba2eb4555408f91f2055a03fc09913e100863668325038a31d200fc1fd15421b3462488f317fa01d431c88f911d22c84303828511e22bac4818319127e007c663875d055a008426e8ccd12460fb451281cd00fe0c0c42789f101ca024a010c6cd189223cc5fe863911f20a1459088e912060c6404787b5016602f401088d0811f1b346668923071204aa00fc1fd15421b3462488f317fa01d431c88f911d22c843038637050a23c45758903063224fc26b801f199a1b644918389025601c458483c30185007e36681fd154231244798bfd00ea18dc26b863911f20a1447d8825164223a418c87b5016602f442888570042088c00d87530a92007c2d94021989223e447486cd1642181c4788aeb11e62ff418c8f3901c6053c010407583fa2a8462488f911d223cc4818bfd127e0c6436680751f523b1431c8637011e135c51280e3124602fc0a780f0811f07f455086cd0f4e28f454d8c4911f223a403a8757011e0aa47d480a111e22bac4798bfd06321ec431c8db120de1cd4075408f83fa2a8462488f115d623cc5fe83191f7a027c31c8eb70776071455287a5144a2a7416886270e6a033a03aca9b03fa2a8462488f115d623cc5fe87a7147a0c64366808f0e1e2a743138075034e027c31c83bb038a289405582d1026901d60fe8aa1189223e447486cd011e13fc3ae82ad127e1e9c38b8aa50e1e2a7403a870901422a6c4788aeb11e6240c5fe8a3d063218e431b80eb144a038c49180bf029e137407840eb8c4e0b7416881cd109e20e40ff83010776033e3f08cef04aa1182050c1fd1542312447c88e90d9a31fc66384ff011f07f455087a50f46023a04fcfbd0601023e62488fb104a23c457588f911d223cc5fe83190d9a3df4390813d11c205b41e1885d07ea0c041578fbd03fd01fe0e081fd0f4e28f416883eb06e2059453c812f190d01ce34982aa80130ef40fe8aa1034a23cc6008c4f03821e9c551832506e60b8447d882511e22bac47c8b2110662ff40bf834f07f60fcc1f88df7141a0aa43d6806500e62a643108e3d0dca002433d86931536299c03f80eb06a101fe0a381690142049c4238843011e00945c04073828e0dcc49f81c500e606ac1a881690142049c42288471082033c03f8143087618da039c1fd15420c9449f886d10d620ec03981430c6e10ec067809f18c905fe54f834f02fd06960fe8c9d154105fe51e87a715461eac55287fd0436019204ac0951b0905de3d8906e82e707f418c8aa0805b07f455085870b16299c01689f082cb07f4550858b13e2161c533802d14a6312447c88e911e62ff449f87a7147a0b441c482690d9a137c03888b102ca31fc48a8cc682cb0dc40e08869141905662c589f082af07f46248aa082ab0b443108657006a45d409a414b804e05061a28db0822725b4551410f85ae4932042c6790c3e415c04284550bee0c6a042c1d108aa17dc33c891f02960794823861f183a021422a86f10ec6034458c408583a2115433c891f029625f429b878d0c3e30740898085021e398404e815506de0a0c0a092628227074433c814b0a6e14ec29c80cd20de19e422a891f0bee079430f8c1d044a084c8f9820917962f6c25b811308c2224a0aac55303a211542fb8679123e052c0f2904707c6) (ReplayFast.packedGroup 6 0x73c54c80c100e605548978a2480372a244788aeb03fa2a840168a5312c20184512801b141901f60fe8aa1005a294c18c8011175a410c3f080e1030631946f183db147901d60fe8aa1005a294c18c879311f22c8400889bd1172118c5068075238611b449f81fd154200b452983190f2623c45758011154a01d40848a3d0b0a27c4020881d04622a8c1ff800100e62a6203aca89217615c2023c1fd1542294c18c879311e22bac5c589e10e2205d44de8303065e15a4544403f819a3efc09440318e12391c186402994f2021454c8657005a294c0fe8aa1063200a433f8687153e283403a8793154623e447d804711d220941dd803e805307f4550802d14a60c6453c80851532195c01883bb00522a7c03a8793154623e447d88e9104a020403e8a0d007f00fc6ff8aa506e224e2040c02d14a6021454c865700ea2a8c768801112522a941f087a9153a1f2448e90ad07ce05e4449407d83fa2a840168a53010a2a6418c8a9f0f2623c4575865700ea2a8c1dd8011194e2a2403e87cd0f520f8454e80170c4e2bf43758ae7010202a40eb8a251aa227c2040c78d03aa033203ec657010a2a640168a5300ea3b445518011194e2a9449c87e702f602ec06b8560805329e4008853305662a8c0148aa50fe21cac3be88ab04f21e12018c02d14a629e40428a99006228340238aa3000201be04a8a9e808f07f4550802d14a60c6400882b3153e1e4c47c88fb11d2209401f8b99154900fe0168a53055e07f455085c9063200444f08dff07ea0dc40c587c90c2a1b0c21f403183fa2a840168a530632021454c8011194e195c01885330a5a2a7c03a8793154623c45758047154a278401f80e122d231944b08a3d173e2892023c939114643141188d271c1a34041d7403f805a294c0428a99006214cc54f865700ea2a8c0088ca70f522a7401f8a13017500fe0fe8aa1005a294c0188533153e27840428a9906321e4c3d48a9d0c4e195c03a8aa311f62094768852d0a4e14740088ca70c2201bc1f882a5008e337411082050e72012401f813a808f06243d58a3d215a011a037c62703fa2a840168a5306320dc43e486c31e2a1c240378cbb019901be0fe8aa1005a294c18c813f166900c60fe8aa1005a294c18c801100de2a8c76886150c26062c3f38793154a23ec4f088250f520fcc54e837109ee0654018406f810a2a640168a5300022a7c0148aa50fe21cac6738468803701340c840118022006c0bb4049819a3efc04040298f6241b2008caa300362a940088f411bad006e04b8a8903fa2a846f481fd154200b4529831900221fc42308533005201245068a9b03f2033c4788aeb173a037451e401183fa2a8404b8a891bd207f4550802d14a6006c55285ef08c22a7c04b8a8900de024403e8aa30f4e28f40008a990106161449589f10c0602bc06684a904a20042041c02d14a62a7c03e8aa300022a6400d8aa5012201bc0418e450c061f6a041c1fd1542025c058407d80362a9403780910105006e54f85d7005a294c0fe8aa100362a6c38881748037006c03781fd1542025c54480910f561ea451e8a9d1b26028200dc02d14a605cc3d18aa303fa2a8404b8a89003623c43d48a9d015e00b43d58a3d0122189c596894100de364c04b8a8913c22cd403e89f1017b003406340a1819a02ba04bc0970bd241ba04bc0970142029e5c88a248143025c0168a5300123d0451e40978bd22a946eb834f005a294c0fe8aa10bd22a9442c806f06320f1404b81ef052e06b4718888711f6006a04bc5e9154a00b452983c50bce216404885d7019e23c45c58fa1013e0954186406f8122175c0168a5303fa2a841dd8187012e022414e8299014e01bc55285ff06322fbc04fcfa10fd60c3454d86272252150a037c1fd1542029c54f8097077617a43ea83db151228f40378a0d013e2a6405d8de8813f027c05040bb83fa2a840168a53147a00245128319151200043c98aa311e22bac63389f11d6a085c032406f83fa2a840168a53153e0024512831904221e9c551809f0f2623c447d8aeb104a319c6ff89f106e224e403740a7812e0eec0fe8aa1014e1f5405d8a670a6600a40248a0d25a22a6a05dc1fd1542029c2f482bc814f00b455283e11e8241b204bc187005a11841f340918a32029c3848091012e2a942f484610e661d0414d873d15362a741ff8a9f03fa2a840168a531512027c54c86c50b023dac5338a0d017606b41928ea5028a26f421b851d08c608d449c85c9218a05ec2b040bb83fa2a8449f8319189226f40a288f109f611ac5758108813f00b452983ad0c1a28940048a3c812f00b438485d713c21f3c487881f019d02460168a5303fa2a8418c87d1154a1c242eb802d14a6025c00d402d81ca00b404f8aa501e20244400906c814f0a8426340918122027c072802d0a32029c1a18749035e005c83740a7814e027c01680e510b20a5420c81af072a41ba053c09f005a18140d78ff720dd027e01681fd154217a4544819101ca00b42308741153607f455082950fae1fd438481a308360cfc6348a0c805b00b451281fd15420c4c0538aa501ca02f454c81fd154200b45128091153e027c54d879311f22c843fa8709129a31a405d8aa30226170c79f80648227248474940bb941a07f4550879311e62ff479c88f911d2300438483eb127e1b347628db10eae)))) (q (q (ReplayFast.packedGroup 6 0x151414385a923a64b0c28c862d049e4bf413f836b1e8e0a840074055804e3754098859900aa04e4316806100de35cc583406f8056009c6ea805502720184557862d0b3204dc565866500de003c39c82a126ca2ae436184f50e0e01cc9468b3f0f2501ce47988f917fa2c8431b84370f3101be01580271baa015409c8061159604dc3328ac70e122abc316859902621cdc28b8ab9009e236c21b84f100da4bf413c827d0d8618dc46388cd17fa2d6c47c88e50cb61e4c3ab81ef0616085411c8a1680ab00ac2cc80271baa04dc0988acf05ae095c3178b4d03621c2433286c309ea3d6c02a8ac700da48d4557827d11162d140f78c0b0ed6143455c804f182a234c4428bfd11ce18dc3aa8437092a17e2030c13702621514266862d01be21949b2806d0976002a02fc02b159615249bc9202809b00ac5ab40479c16000201fc5bf000100e60138000806b04e400040318a720002016c5c310f900a60b183b8804718bc087400380062b32010ccf9007d006e05e8b04802f18e462981328023157c0b884570c962bba004c62f1f9500060168a53004228940048a3d002e00440008407009a006c4f880390992008c55187e721ae303c8c84023809a000400d89f1002e07f4550802d14a600845128009147a0044203803909921e24192879311e22bac4798c010f4a3fbc54e81c11a4e2254087400183fa2a840168a53005200845128009147a005c02683250f2623c457588f9164223cc600874f00222a6c00d89f100462a8c00087a51f5e3fbc54c8a9d016e070403780310fc2170c07981990ae6060408784c880630084512802d14a607f4550832500521e4c008874f009a002451e88f115d6005c0118aa300022a641c288fb104a0eec1ed83dd1bfe06f2011c16721ae0b9c74983bb168a1b5c4b0401b83fa2a842c5801a802f2a940168029002e283403980471535005e008804d03fa2a840168a53004228941928aa5078a00a43c988f115d60c0c070807915362fcc4f286271faa07bc2b78211001228f43d18aa31716158c3a78017004605d438480312252027c35382d904ae18fa010c1fd154200b45298021141a0cb43c988f115d6018402f8a9b006a2a944f08b08806b018402f802103fa2a840168a53141a0cb4014879311f22c8454d921d153a00d4168804d00ea2a8c0008a990a362f0a030c1fd1542006c0168a530042283419680290f2623ec41288f911d223cc5fe8a3d035e1e9c4c48aa306e2018202fc05f153a279455280750f4a2a8a03ac1fd1542006c0168a530042283419680290f2623ec41288f911d223cc5fe839b00c31f9c1d6814d1531017e0268021141a158c0fe8aa1002200b4529862700c22a8c1cd8167002e1dd45528023099215040ba82571a421c2402f406185a201340148011005a294c0008a990c7e095c0308bf31cbe45ac88c406183fa2a84064801a804300a40398a9b004201841d68aa5005a011a030ca9900c228f401087ab154a1f9c67b89c080c300840fe8aa1005a294c00d82d10736055c4798bfd00c20bd419c815880c307040ee8639128201ea010c02d14a600a4551802100022a62010c1fd1542006c010879311f22c840398a9b009a00440308a670d2641dc03782cb02b101be026802900221e24310806f0ae101ce02681fd1542006c008802f019101860fe8aa10b0e006a026c1fd15420cec00dc02d14a607f4550801b14ce01345528061144a002451e8073153e1fc406282bc80e70184512802d14a607f40398aa3001228f45508a7900421e4c4798c010f4a2a740008faf153202dc03a878d00ed01d60398aa3005a294c53c87a5153a000454c86211fca2a240fe8aa1003637a2039c061144a29e40268aa5002200b452985c9218a1f9c0048a3d131e08c2037c463076d018653c804d154a018454c8075154601cc0374075a18a24e408c839b00c901ce0168a5300022a8a030ca790042013455281fd15420eb4551842107fe02541688a9f0f2623e45e480611b9e172c1cc80d500e60bea030c62114f201842e390790b96165422780aa80c318841688a7900c201cc32982fb08ae113c06a80aa80e7006c5338a79005a294c0e081e103b62834066832b00fd01867c684570ca6076c17981ea809b00b45298a790052013454c800115463b443d48a9d00c228940398ae711ea375a039c061144a07f4550802d14a600a40268a9900022a8c00d8a6714f2035475182bc80c300b452981fd15420f140148319009a2a643c988f117161ea454e8a7900022a8c57588f317fa3b443a7801b002224fc0048f3912c228f4070806109ee01a4555832f190215dc54d8483220901a603480d10ac2003422d406191e22bac4b088fb104a23cc6008371215a0fcc17080b309aa040c0a380a4809b07f4550802d14a60c6453c804d144a00243c98a3d11e630043d187a915463b4454e86210dca39741b890ad05be115c58d404d8f46006c53381fd154229e45518925011d00a60168a53153e01bc5518f41147a0024053401b94f200440148a9b00362a7c15980ea803707f4550802d14a60c643c988f115d6011c55280750e1201f4544801b147a00246338853144a27c40268a0c803707f4550802d14a60c643c988f115d61c243858a9d00fa2a2438a871311f6209400887e10776006c07680e7012621241738aa30002) (q (ReplayFast.packedGroup 6 0x3db202fc09f010e0244185805f0c86068c05780331b9e1ea4015403380ce034401990fb023a03fc06640af86160244047805f0c86068c05080af0056373c0aa80410d26149c47b8dd31a7902be050805f012225b432181a3017a1aa48f980eb029e190c0478091015e05562c380a2829f01b495085230c29017e048809f12da1e8c02f40bd811e024418582c50d1a053c0268311017a00a20a7c08f01220b1418580bd0c85037e06f80c901ba03ac04b40139f8e004a0a6c801128218720a5c2fd15910526857816a828b038c3e4412d81c604b2072c03501f9037e06f80e500d90506075800a827b1ea4037413b86d21e3407e412f825e01ba09cc0e311e904de1888028826b10ac7364133900204a2098c06f007204be3d4800280f30bdc17d81e100f104b60648096825718946784129938a1f12093c55b023300c408c4121807e00c40238119823e04642ac411f812e4c5400041199c1e334c99a80fc822700c42ad411194b607dc52c410f859a2a02084c319062a01da083c33f083a057c08e40bb8eae136c3ad4053806202ea028c05300a1041629b82a280d701ac226401192320042081c06710c900062d4800081fb169400040f582620002078c137000103be260800081db179400040eb8bc20002073c5df000103962dd800081c716e400040df8b6e000206ec4cb0001035e25e8000819f133400040cb898a0002064c20f0001031629f800080a301440ae40c18e1a03f205ec80906bd02ee3fe837a816b479c001401182c20042058c625019502be3498f68815b1894328401f8672007a021c257008502ae2e88eec815318ac21940a79d2201ca052cf7b00dd028e8c780588143344c027409fa472000a04ed3250005025e2d18000812b169c000402b8056063a048c02b0ebd023e015809c811b00ac0be40858056028a041c02b23510206015907080ff00ac685407d8056477203dc02b230d01e6015834c80ef00ac50a40758056254a039c02b14b901be0158abe80c300ac562405f80562b2a02cc02b14e101560158a92809f00ac541404d805628ba014c02b13f5009e01586a4804700ac55b401580562ab2007c02b21aa089c52e4005800a0ffc01391be800b00040138dd5004604dc00782d90272095c31780050d8233bc0048af90996016c1f34005804e3754011800f0272095c0028599002a06c2002c0271baa008c09b866505aa013c00782d902721e8c02a805f0d9a00a40028a610e1200b43178131009a468c356800b0b463714150827d1a423dac1dc833300b203d202ac137026207cc06f8e3b0b420132027c02300aa009c6ea8137001e04e416c81310052013435685a3223a348413f854d009d0136317902d031a01b400592471b8900a60138029005b00ac8c540298a7e14e45cb8027015900560138dd5004604dc007813900aa3d6c3d18d21000a00b2007c04d004e003c0018dd50046018402f8acf099a18b409885930372001462c8a6104aa11fc3608abb0e1231243618545099a18b447c8073164201b432c84f31ce1003e0138dd50046018402f8545099a18b400a813702621e8c02a82b703721b0c67282d5005223cc47c8bfd164218dc21b84351b72118c0078c1704aa11fc55c40298056009c6ea80231596015400a82b70f2600a403592c301e24a34189894a80bf2abc3d18780809f00ac013918b01ea348c3d1805e809b009c6ea8023026e00a496186650c5a133497e86c300c215142d180550f46000c55880050b6a2a1c2c3857d14ea2a5c5708121157601cc8bd4029804e3754927802b004e3754011813100da13342c981b909e6462c01487a300be465c542402980da06e4279919701e9008e03780271baa0b64011836d0502093c10791d3045d008e02680271baa01d43d1807b00ee009c6ea804d00ea1e8c03d800306e228cc01180271baa013403a87a300f61dec03c80290056488c15b820f004e1e8c5198a6105b2013c036815f016a03840c2800b04aa0dbc1dd8961110e23ec93e404f8056488c10780270f4628cc530800305b2093c78c827704f609fc35d83bb21f2302c313804f15764b4419980e3047208ec05b834b022202d2014c20f004e01d43d18a331baa01ec03c800306e20b64014807d1e3202dc1dd80b50f2603844788aeb259101ee013800480f3009c03a87a3000601e4002932480f3009c0268dd5071e01da03ac02b159601e452f8319004e01e40268dd500ea01de1cb8f8d07321314046807680f301340138dd5072242cc2628b4d00ed01d60158a5f14622b2c1b8804d004e37541b0807500f6008e5a6808d0996058c51480271baa1044317802323d6302c5ef81e700f2169203dc02b00f62b2c0138dd505b2083c05a80e112c2220444d83f3020e27f43d7880a80f700ac43a8aca80eb00ac5188acb06e23b52026c02b004e375416c870900ea131426586b30d6a1ab41b7836d23ae016c16780f106e23e3400581e702f21d7c03c85a502c600a45d4807b016a02dc03e87a30ae6013203ec0272452000a03dc02b00f21d7c0138dd51f8e222c0f7807b0f46078c0be407b80562b2c542858b030227f203cc02b004e14fc4fa4075804e375403a85ab0b4e083c12b81b11eb60a0203ac0271baa0b6403a852500ef474c0824075849e3c641b682a104fe1afc3c480ef0b5501be0138dd5099a) (ReplayFast.packedGroup 6 0x1b940144009805a00240018059001900b600480468033189c0718049003203b40758b2d005a002c1cf80f504aa4a2436080cf05b10026000800926d900a6071803300350026004800125cd00261e2800880331ce439b803f01da002a004c00d0052000469f8c4911e22e2c3d587cf0032175c07180c5003603f406580cf008603d401a90ad05b22b9c55e8008808b01143ad404981c6189c01f8b2d002100fe39c8737001603c404a80cb0d5a42ba014c0490002003401f8029006d0166010819280a7050c28f810b0eb900a60148587258900a638887090b0e29ac3138028805b2b9c016403f9a7e48b43888a7d0c4e1c24014cb2d01ce004607180290196033c856806d002203d4140403381962bba014cb4d0259009e31086e50066038c0a2805f019642b2010c0e701c6031400d80fd019603d485684f6801b0194006812e8037039c07180c5012d003600092010042000400680e701c6031400d80fd06ae03d485e401b8c1a038c062803f0f92025c07e90ad073e0d6c1ae926501e2035c077805d0016004431280b1004e4b1a006c00d00021ea404e8028801b0b441cd802101ce038c0628139012e03f4274800d0e0201ac13e801b05e9012653780011ead011e02c80550002021a01fcbbf0f7a03d409d4037800234fa006c00d027100860008d3f004100a60458152804301640438054803b418406c8f0c803727a41cd87c905a2000400d81150c2a13bc29a85070e020224096824b085d006e7c9906100230324072400d81ea2efa000c0390b92000400680110ffa14cc30e819f18321f0a008c00d000217240088537190202ac73e80d1088e031c00d85c9190239f422380c701a202ac0368537003a2b9c317824d0d76039c65380fd111a31aa00dc04900da0b64856824b06ce039c30084d1012d004600d80110062000c00680010b9200740c9401b825e004600680010022004c2e4801b146600dc0108028806f2cbc22a84a9177e08aa010c0310b922cd405b80d111aa13da00eca1317e2075c857401b8002003400d85c900622cd45f880d115ce052200dc5c9009200c4008800d0026172459a8bf1215a04fa006c05300360004001813d0326172401b800c803700042e48011003a158c29b8c811cfa034401084f715ce006c67a83af04e200fc310858f0a6a039c30a92f101f900fe74189b90d7d0076010801d006200442e48e5d06e2004c59a80b710ea33a200ec0210002040400880130a921e4c47888fb15d6209401f8a3314c2011c1e58a4b12c20dcc6288875028e21c441f801c808f172403484f715ce0dc443a80b70ab6158411480cd1d063e4201fc021000205ac006c5c900d2003427b8ae7007e42b200dc5c92176399c00d403f8196044c71d80c6804300042e4803f004100de0188036807f00c402480378ab203dc22b8645215d008600880130b921e4c4798bfd004200a605a80311db5008600880130b9200c459a8559016e10dc03d87a9155200dc31b4001810a0044009800100e6000c010803f00a9008602680290b923d8443f8c010f5201bc0188b35016e00840dd82e08003004401f91ef000223c2010ce61008e057c1ce8bcb0041011e27b828100ce0082000caeb014202142e480110062156459a84471cc2000407e80dd01da002c04c816b008d026604c82d92511028600885c90062156459a8e61015d0216008803f0109026601885c9215a028459b8e131d02000201fc0310b923a8c0738e6101f9004604c803f0021011e530804713fd00fe70685d1073600c4065811f007d026605f8010809300c409340479496319c54b403f8ba2044a008c03f01e600fc0088031013100460088047009102be0008e0f01f901262e480af0092156c2b090c108a22e44638404781aa004402385c90092172473e80ab00da14dc07381190ece025c7798c4719a502be48c8b2e808f011c057813e802300fc07c87c9002202140698b41017a1582008c1f1002103e67e480f90a6e15643e48bb30846041207ccea301aa42f2079c4f701aa044a06fc0f50be502fe1cd8120817b109c5d940478262172402380d509ee0e6c70680310196047a057c00f0146071c5a040a3821209ac03940a18062044c730800101fa139489c40378b921b0c3e488d50261007601b801c813f140c0a0408f8f861f1c13f809701fa2cdc78340878af6013a009c0050122004c099405fa6ca38ec00580c901da025a019c0dd020638ec06f402d8d72032c036402b9002038c3e54013805a0c2c048808f002600ac16289051eb62024043844b03463b643b9861d00da061c295876f020e302c11c909701ce03fa016c643026e0132015c039011e00ac0098091006624840164033834600cc37e402b862600e44a58013011e024401581a300672004043870109de0532015c9210121004e0578313002600ac01c84b48027004c05080af0c86017c047809106161b743738dcf0dd206740b780d10a6a41e401980f90239004e0578313011e190c02f80910616152404f8dcf033a161c05186930026438a04fc0af062600e43f14013808215ac04f81230016004c0af89ac815f02bc3778004815f001402683110052017c047809106162efc37c83a9015e20042e78f6d0572002c0a881831a1e14d2057c0910df2023c18580be813f03cc2b5405f8072017a043c2bf04fe))) (q (ReplayFast.packedGroup 5 0x39c2b84015803200745258009000e00443c988f115d623e45908c65173a03840f78015002e2aec32c846301ce15da00bcbf3005a1ce442c40158012001c00880010f2623c45758019003a292c5ce81ef18ca0f2c5588a8712b623ec41288f911d223cc4198c0117fa008c2478709071600b455d81fb0e26038c06280e701fa0494790825f0c6e18e400a816d016603a41bb8016802b030c00a885106fa40f2016c47b1269008e564801d832600660088021000d0046000801101b50056049804700ae00ca008c193003a01d40398055005a00440268015121e220444280190086008a00cc019000d00560268001009e00540308073000e0024040803b0bb23e8201dc0750032008c247803f10fe234c01d403f8bb62ff46008f391c42011c15483c7008a239c442803e808b02ec02240478186024c038814318ad00fe2b28658805b007403080070e220064011401d8002029c02393a30022011c00e802d000e00fc47988f911e230045908b8b15d615f449d8a230122388400c8a8d0cb201242808174809301241e492fb0f9d012602483c7050a177445f8142809303ec0ba4047803a001c000893714ee004451080910f2623e44788b2115d6006453e80438e3a00ee8e18116803b00b400387110076007201fc57d0f260c94511403b8e2200649d2401d8002006453e4011800e0e6c0718139002213dc35780de80230e6c16880e3027213dc37680f500224a2404f400780ca00242478001007e158c00e800315862a1c5648ab10d8a001c519809d1c0a1e4c0a98a1911f2110401788e916420bf455d87550cb2181c0214007803a2984001803f0ac60024247800105ba001c18c8abb15920bf45618ab10d8a000c3c98c7502a6023447988f903522ff44748b2100a246b432c8607039a215420f401d8002002401f801d0076472c09e87a914b22acc5158091193a00f64788b8b15d60cba01dc34f08f600bc02381310222043c3458e891bbe23cc47c8bfd180223a45e491cb0f522aa450882af03922d7410f81ef007a00ec3848dfb0a3a12bc21b863a807719c433980b900760b8a023c083008e01cc0378015018201da023c7a9155228ac7028a10805f11ec01780a90d0e17ac42c81970a12018c16c9369053621f41b7401d808e0004004803f000e1c6c8e5813d0ac6123c00087a914fe2aa4559801d11e623e45fe88e9164218dc3aa8c170c0e1104021c41f0a3e22a4459401d814a1e4a003c39b05a204e46808043000e0bd400e810d1216311c71b8b3d0991010e0218138808f1b0c09c404384fa141400d403f825e00d60008ddd00024a02019c8af00a500b60008e9c801b) (q (ReplayFast.packedGroup 4 0x240018a870b1627fc2c38a7500160192004c00112da00044908009000634fc03f920f001700041ca81a31002038c01580251aca1c04293805b09d90026000880101c6006c07380170c26138c09a400792420002001c001100217247fb825d006204a44b68e9f04fe14145cd811f0811000601c8001000e04bc00180010ffa038c06280e7011d001e3fe80e30135000e01b800101c614cc3fe87c70f8630640ad861c8003000c005800f00120f2c009800103262aec9688a18800300340058009000e003c00886210dca0004349812b002a38f44ac864d06e233d43df89e3038211241c0815b003201f44a28dae8033010408d400d800e003c0068010802711ec00b401180ca002e00380270012003c00380110032004c00580a280330044007801d14c22aec0a58019137900764a491cb0022003c9bf803d0f2500563e489270c9d0046004800f000e19e4025819708a60b64856801080170b441cd80010d26007c0f0807901b22e7c2f992890c022f7c48b8fcd001608ec0c18577093e02b47868654802319e423d861f005e06d41d8400f801e000e0018193000e009c097400f800237740c98007004e00d2003c007003a000a003c009000e004400a8091001e09ac75a8ae70051005600a8a61000e00443d58021146900662318017818a) (ReplayFast.packedGroup 1 0xa000c00480008007000c003813080131ffc09486f7183225044844003807200044b680011242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h91 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3306 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4032,Z925,Z925⟩,Z1618,(R u112 Z2463 112)⟩,⟨⟨(R u71 Z309 71),Z3575,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4119,Z1105,Z1105⟩,Z1786,Z2680⟩,⟨⟨Z527,Z3872,Z527,Z527⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u7 Z1976 7),Z2802⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,(R u44 Z2231 44),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z4052,Z978,Z978⟩,(R (R Z1661 u41 41) u49 49),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),(R Z4137 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,Z2696⟩,⟨⟨(R Z578 u108 108),Z3904,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1386,Z2038,Z2832⟩,⟨⟨(R u112 Z781 112),Z3978,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1518,Z2320,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨Z187,Z3441,Z187,Z187⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,Z1710,Z2570⟩,⟨⟨Z443,Z3754,Z443,Z443⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,Z1883,(R Z2752 u125 125)⟩,⟨⟨(R Z632 u69 69),(R Z3922 u45 45),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1419,(R u121 Z2104 121),Z2850⟩,⟨⟨Z845,Z3996,Z845,Z845⟩,(R u27 Z1539 27),Z2362,Z3204⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3509,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),Z4101,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1745,Z2623⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,(R (R Z1292 u25 25) u58 58),(R u6 Z1925 6),Z2782⟩,⟨⟨(R u70 Z677 70),Z3942,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R (R Z2169 u108 108) u122 122),Z2887⟩,⟨⟨Z886,Z4014,Z886,Z886⟩,(R Z1582 u91 91),(R u112 Z2410 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3310 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z945 u91 91),Z4037,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1623,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),(R Z4123 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,Z2684⟩,⟨⟨Z554,Z3880,Z554,Z554⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u71 Z1991 71),Z2806⟩,⟨⟨Z735,Z3966,Z735,Z735⟩,Z1497,(R u44 Z2238 44),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3372,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z985,Z4057,Z985,Z985⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z403 65),Z3645,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,Z1841,Z2700⟩,⟨⟨Z609,Z3908,Z609,Z609⟩,Z1391,Z2043,Z2836⟩,⟨⟨(R u1 Z795 1),Z3982,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,(R Z2327 u125 125),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3469,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,Z1722,Z2583⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,⟨Z1212,Z4164,Z1212,Z1212⟩,Z1890,Z2758⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u91 91),Z2117,Z2856⟩,⟨⟨Z860,Z4002,Z860,Z860⟩,Z1544,(R u112 Z2367 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4106,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1758,Z2639⟩,⟨⟨(R u27 Z486 27),Z3829,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1297,(R u70 Z1941 70),Z2786⟩,⟨⟨(R u7 Z688 7),Z3946,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2188,Z2891⟩,⟨⟨Z895,Z4019,Z895,Z895⟩,(R Z1586 u91 91),(R u112 Z2414 112),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4043,Z951,Z951⟩,Z1630,(R u112 Z2481 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2688⟩,⟨⟨Z561,Z3884,Z561,Z561⟩,(R u27 Z1378 27),(R u71 Z1999 71),Z2811⟩,⟨⟨(R Z761 u48 48),Z3970,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1509,Z2304,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4061,Z992,Z992⟩,(R u65 Z1684 65),Z2537⟩,⟨⟨(R u65 Z411 65),Z3690,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1184,Z4152,Z1184,Z1184⟩,Z1848,Z2736⟩,⟨⟨Z616,Z3914,Z616,Z616⟩,Z1395,(R u112 Z2051 112),Z2840⟩,⟨⟨(R u65 Z826 65),Z3988,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,Z2348,Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3489,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,Z4092,Z1041,Z1041⟩,Z1730,(R Z2591 u122 122)⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,(R u121 Z1249 121),(R Z1901 u69 69),Z2766⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1449 u25 25),(R (R Z2142 u41 41) u58 58),Z2863⟩,⟨⟨Z872,Z4006,Z872,Z872⟩,Z1562,Z2372,Z3245⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3551,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R Z2645 u123 123)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,Z1309,(R u70 Z1949 70),Z2791⟩,⟨⟨(R u7 Z703 7),Z3952,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2217 u108 108) u123 123),Z2898⟩,⟨⟨(R u27 Z900 27),(R Z4023 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1609 u64 64),Z2419,(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨(R Z974 u52 52),Z4047,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1637,(R u112 Z2485 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4133 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1822 u52 52),Z2692⟩,⟨⟨Z574,Z3900,Z574,Z574⟩,(R u27 Z1382 27),(R u71 Z2004 71),Z2815⟩,⟨⟨(R u112 Z772 112),Z3974,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1513,Z2311,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4079,Z999,Z999⟩,Z1696,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z431,Z3722,Z431,Z431⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,Z1852,(R Z2747 u125 125)⟩,⟨⟨Z625,Z3918,Z625,Z625⟩,Z1415,(R u121 Z2096 121),Z2845⟩,⟨⟨(R u65 Z834 65),Z3992,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,(R u112 Z2358 112),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3500,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1741,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R u121 Z1261 121),(R u6 Z1920 6),Z2771⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R (R Z2164 u108 108) u122 122),(R Z2882 u52 52)⟩,⟨⟨Z878,Z4010,Z878,Z878⟩,Z1570,Z2399,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),(R Z4114 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1778,Z2676⟩,⟨⟨Z522,Z3862,Z522,Z522⟩,(R Z1319 u122 122),Z1958,Z2796⟩,⟨⟨(R u71 Z720 71),Z3956,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,(R Z2222 u123 123),Z2903⟩,⟨⟨(R u27 Z907 27),Z4028,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1614,Z2424,(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3307 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4034,Z928,Z928⟩,Z1619,(R u112 Z2464 112)⟩,⟨⟨(R u71 Z310 71),Z3577,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,Z1789,Z2681⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u7 Z1977 7),Z2803⟩,⟨⟨(R u71 Z729 71),(R Z3961 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,(R u44 Z2232 44),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,Z4053,Z979,Z979⟩,(R u65 Z1670 65),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z396 65),Z3623,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,(R Z4138 u45 45),Z1158,Z1158⟩,Z1835,Z2697⟩,⟨⟨(R Z579 u108 108),Z3905,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1387,(R u112 Z2039 112),Z2833⟩,⟨⟨(R u112 Z784 112),Z3979,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1519,(R Z2323 u125 125),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,Z1715,Z2573⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,⟨Z1204,Z4161,Z1204,Z1204⟩,Z1884,Z2753⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,Z1420,(R u121 Z2106 121),Z2853⟩,⟨⟨Z852,(R Z3997 u45 45),Z852,Z852⟩,(R u27 Z1540 27),Z2363,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3510,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2626⟩,⟨⟨(R u27 Z477 27),Z3826,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1935 70),Z2783⟩,⟨⟨(R u70 Z679 70),Z3943,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2170,Z2888⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,(R Z1583 u91 91),(R u112 Z2411 112),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u91 91),Z4038,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1625,(R u112 Z2471 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3591,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4125,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,Z2685⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,Z1375,(R u71 Z1993 71),Z2807⟩,⟨⟨Z739,Z3967,Z739,Z739⟩,Z1500,(R u44 Z2239 44),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨Z986,Z4058,Z986,Z986⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3649,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,Z1844,(R u61 Z2702 61)⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1392,(R u112 Z2045 112),Z2837⟩,⟨⟨(R u1 Z798 1),Z3983,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,(R Z2328 u125 125),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3470,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1724,Z2586⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,⟨Z1213,Z4165,Z1213,Z1213⟩,Z1892,Z2759⟩,⟨⟨(R u6 Z648 6),Z3929,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1424 u91 91),(R u44 Z2130 44),Z2857⟩,⟨⟨Z863,Z4003,Z863,Z863⟩,(R u27 Z1547 27),(R u112 Z2368 112),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4107,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,(R Z2641 u123 123)⟩,⟨⟨(R u27 Z490 27),Z3830,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1301,(R u70 Z1944 70),Z2787⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R (R Z2196 u41 41) u59 59),Z2892⟩,⟨⟨Z896,Z4020,Z896,Z896⟩,Z1587,(R u112 Z2415 112),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4044,Z952,Z952⟩,Z1634,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3610,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2689⟩,⟨⟨Z564,Z3896,Z564,Z564⟩,(R u27 Z1379 27),(R u71 Z2000 71),Z2812⟩,⟨⟨Z768,Z3971,Z768,Z768⟩,Z1510,Z2306,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z4062,Z993,Z993⟩,(R u65 Z1685 65),Z2541⟩,⟨⟨(R u65 Z412 65),Z3691,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1190,Z4153,Z1190,Z1190⟩,(R Z1849 u108 108),Z2738⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,Z1412,(R u112 Z2054 112),Z2841⟩,⟨⟨(R u65 Z828 65),Z3989,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,(R (R Z2351 u45 45) u48 48),(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,(R Z4093 u45 45),Z1043,Z1043⟩,Z1731,(R Z2592 u122 122)⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,(R u121 Z1251 121),(R Z1902 u69 69),Z2767⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2150,Z2869⟩,⟨⟨Z873,Z4007,Z873,Z873⟩,Z1563,Z2374,Z3246⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,(R Z2646 u123 123)⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,Z1312,(R u70 Z1950 70),Z2792⟩,⟨⟨(R u7 Z704 7),Z3953,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R (R Z2219 u108 108) u123 123),Z2899⟩,⟨⟨Z902,Z4025,Z902,Z902⟩,(R Z1610 u64 64),Z2420,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u52 52),Z4049,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1638,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4134 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2693⟩,⟨⟨(R Z575 u108 108),Z3901,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1383 27),Z2005,Z2817⟩,⟨⟨(R u112 Z775 112),Z3975,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1514,Z2313,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4080,Z1000,Z1000⟩,Z1699,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z433,Z3743,Z433,Z433⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,Z1879,(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3919,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R u121 Z2098 121),Z2846⟩,⟨⟨(R u65 Z835 65),Z3993,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,(R u112 Z2359 112),Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1742,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,(R Z1263 u91 91),(R u6 Z1921 6),Z2777⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R (R Z2166 u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z880,Z4011,Z880,Z880⟩,Z1575,Z2401,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3570,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1780,Z2677⟩,⟨⟨(R Z524 u91 91),Z3864,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1320 u122 122),(R u7 Z1965 7),Z2797⟩,⟨⟨(R u71 Z721 71),Z3957,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,(R u44 Z2225 44),Z2904⟩,⟨⟨(R u27 Z913 27),Z4029,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1615,Z2425,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4035,Z931,Z931⟩,Z1620,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z311 71),Z3578,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4121,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1794,Z2682⟩,⟨⟨(R u44 Z537 44),Z3875,(R u44 Z537 44),(R u44 Z537 44)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u7 Z1978 7),Z2804⟩,⟨⟨(R u71 Z730 71),(R Z3962 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,(R u44 Z2233 44),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,(R Z4054 u45 45),Z980,Z980⟩,(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,(R Z4139 u45 45),Z1163,Z1163⟩,Z1837,Z2698⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,Z1388,Z2040,Z2834⟩,⟨⟨Z786,Z3980,Z786,Z786⟩,Z1520,(R Z2325 u125 125),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨Z189,Z3445,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2579⟩,⟨⟨Z450,Z3757,Z450,Z450⟩,⟨Z1207,Z4162,Z1207,Z1207⟩,Z1886,Z2754⟩,⟨⟨(R u6 Z635 6),Z3926,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,(R u121 Z2107 121),Z2854⟩,⟨⟨Z854,(R Z3998 u45 45),Z854,Z854⟩,(R u27 Z1541 27),Z2365,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3512,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4103,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2627⟩,⟨⟨(R u27 Z480 27),Z3827,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1295 u58 58),(R u70 Z1938 70),Z2784⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,Z1471,(R u44 Z2175 44),Z2889⟩,⟨⟨Z892,Z4016,Z892,Z892⟩,Z1584,(R u112 Z2412 112),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u91 91),(R Z4039 u45 45),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1627,(R u112 Z2475 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3593,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4126,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,Z2686⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,(R u27 Z1376 27),(R u71 Z1994 71),Z2808⟩,⟨⟨Z745,Z3968,Z745,Z745⟩,Z1505,(R u44 Z2243 44),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3375,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,Z4059,Z989,Z989⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z408 65),Z3656,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1178,Z4150,Z1178,Z1178⟩,(R Z1846 u108 108),Z2729⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1393,(R u112 Z2048 112),Z2838⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2329,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z4090,Z1037,Z1037⟩,Z1725,(R Z2588 u122 122)⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,⟨Z1214,Z4166,Z1214,Z1214⟩,Z1895,Z2764⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u91 91),(R u44 Z2132 44),Z2858⟩,⟨⟨Z866,Z4004,Z866,Z866⟩,(R u27 Z1552 27),(R u112 Z2369 112),Z3211⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R Z2642 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3832,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1303,(R u70 Z1946 70),Z2788⟩,⟨⟨(R u7 Z694 7),Z3948,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2209,Z2896⟩,⟨⟨Z897,Z4021,Z897,Z897⟩,Z1589,(R u112 Z2416 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4045,Z956,Z956⟩,Z1635,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1810 44),Z2690⟩,⟨⟨Z565,Z3897,Z565,Z565⟩,(R u27 Z1380 27),(R u71 Z2002 71),Z2813⟩,⟨⟨(R u112 Z769 112),Z3972,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1511,Z2307,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3382,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4077,Z995,Z995⟩,Z1687,Z2560⟩,⟨⟨Z417,Z3696,Z417,Z417⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,(R Z1850 u108 108),Z2742⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,Z1413,Z2060,Z2843⟩,⟨⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,(R u112 Z2356 112),(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z4095,Z1045,Z1045⟩,Z1733,(R Z2593 u122 122)⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R u121 Z1252 121),Z1905,Z2768⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2152,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z875,Z4008,Z875,Z875⟩,Z1564,Z2380,Z3247⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3564,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2674⟩,⟨⟨Z513,Z3860,Z513,Z513⟩,(R Z1317 u122 122),(R u70 Z1951 70),Z2793⟩,⟨⟨(R u71 Z714 71),Z3954,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R (R Z2220 u108 108) u123 123),Z2901⟩,⟨⟨(R u27 Z903 27),Z4026,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1612 u64 64),Z2421,(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u52 52),Z4050,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1639,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z368,Z3617,Z368,Z368⟩,⟨(R u71 Z1153 71),(R Z4135 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,Z2694⟩,⟨⟨(R Z576 u108 108),Z3902,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1384 27),Z2011,Z2823⟩,⟨⟨Z777,Z3976,Z777,Z777⟩,Z1516,Z2315,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨Z1001,(R Z4081 u45 45),Z1001,Z1001⟩,Z1701,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z437,Z3746,Z437,Z437⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,Z1880,(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3920,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R u121 Z2100 121),Z2847⟩,⟨⟨(R u65 Z837 65),Z3994,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1535 27),Z2360,Z3199⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3506,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,Z4099,Z1057,Z1057⟩,Z1743,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,Z1269,(R u6 Z1923 6),Z2780⟩,⟨⟨(R u70 Z674 70),Z3938,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R (R Z2167 u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z882,Z4012,Z882,Z882⟩,Z1576,(R (R Z2404 u45 45) u48 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3572,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1783,Z2678⟩,⟨⟨(R Z525 u91 91),Z3866,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2800⟩,⟨⟨(R u71 Z723 71),Z3958,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,(R u44 Z2226 44),Z2906⟩,⟨⟨(R u27 Z916 27),Z4030,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1616,Z2427,(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3309 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4036,Z937,Z937⟩,Z1621,(R u112 Z2469 112)⟩,⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,Z2683⟩,⟨⟨(R u44 Z540 44),Z3876,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1988 71),Z2805⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,(R u44 Z2237 44),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z4056,Z981,Z981⟩,(R u65 Z1675 65),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z402 65),Z3642,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1168,Z4147,Z1168,Z1168⟩,Z1838,Z2699⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3907,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1390,(R u112 Z2042 112),Z2835⟩,⟨⟨Z792,Z3981,Z792,Z792⟩,Z1522,(R Z2326 u125 125),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨Z190,Z3446,Z190,Z190⟩,⟨Z1032,Z4087,Z1032,Z1032⟩,Z1721,Z2580⟩,⟨⟨Z451,Z3775,Z451,Z451⟩,⟨Z1210,Z4163,Z1210,Z1210⟩,Z1889,Z2755⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u91 91),(R u121 Z2109 121),Z2855⟩,⟨⟨Z856,Z4001,Z856,Z856⟩,Z1543,(R u112 Z2366 112),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3515,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),(R Z4104 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2630⟩,⟨⟨(R u27 Z484 27),Z3828,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1296,(R u70 Z1940 70),Z2785⟩,⟨⟨Z686,Z3945,Z686,Z686⟩,(R Z1476 u125 125),(R u44 Z2177 44),Z2890⟩,⟨⟨Z894,Z4018,Z894,Z894⟩,(R Z1585 u91 91),(R u112 Z2413 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u91 91),Z4041,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1629,(R u112 Z2477 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3598,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2687⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,(R u27 Z1377 27),(R u71 Z1997 71),Z2809⟩,⟨⟨Z751,Z3969,Z751,Z751⟩,Z1508,Z2303,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4060,Z990,Z990⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z409 65),Z3689,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1181,Z4151,Z1181,Z1181⟩,(R Z1847 u108 108),Z2730⟩,⟨⟨Z613,Z3913,Z613,Z613⟩,Z1394,Z2049,Z2839⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2346,(R u61 (R Z3129 u45 45) 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3488,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1039,Z4091,Z1039,Z1039⟩,Z1727,(R Z2589 u122 122)⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨Z1215,Z4167,Z1215,Z1215⟩,(R Z1900 u69 69),Z2765⟩,⟨⟨(R u6 Z651 6),Z3931,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2135,Z2859⟩,⟨⟨Z868,Z4005,Z868,Z868⟩,Z1558,(R u112 Z2371 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4109,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,(R Z2644 u123 123)⟩,⟨⟨Z501,Z3854,Z501,Z501⟩,Z1307,(R u70 Z1947 70),Z2790⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2214,Z2897⟩,⟨⟨Z898,Z4022,Z898,Z898⟩,Z1608,(R u112 Z2418 112),Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u52 52),Z4046,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1636,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4131,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1814 44),Z2691⟩,⟨⟨Z570,Z3898,Z570,Z570⟩,(R u27 Z1381 27),(R u71 Z2003 71),Z2814⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,Z1512,Z2309,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3384,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4078,Z998,Z998⟩,Z1693,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z421,Z3708,Z421,Z421⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R Z1851 u108 108),Z2745⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,Z1414,(R u121 Z2093 121),Z2844⟩,⟨⟨(R u65 Z832 65),Z3991,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,(R u112 Z2357 112),Z3178⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3498,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4096,Z1048,Z1048⟩,Z1736,Z2594⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,(R u121 Z1260 121),(R u6 Z1918 6),Z2770⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z876,Z4009,Z876,Z876⟩,Z1569,Z2382,Z3257⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1777,Z2675⟩,⟨⟨(R Z521 u91 91),Z3861,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1318 u122 122),Z1952,Z2794⟩,⟨⟨(R u71 Z717 71),Z3955,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,(R (R Z2221 u108 108) u123 123),Z2902⟩,⟨⟨Z905,Z4027,Z905,Z905⟩,(R Z1613 u64 64),Z2422,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u52 52),Z4051,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),(R Z4136 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,Z2695⟩,⟨⟨(R Z577 u108 108),Z3903,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1385 27),(R Z2033 u48 48),Z2824⟩,⟨⟨(R u112 Z778 112),Z3977,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1517,Z2317,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨Z161,Z3413,Z161,Z161⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1707,Z2568⟩,⟨⟨Z440,Z3750,Z440,Z440⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,Z1881,(R Z2751 u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z3921 u45 45),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,(R u121 Z2102 121),Z2849⟩,⟨⟨Z840,Z3995,Z840,Z840⟩,Z1538,Z2361,Z3200⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3508,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z4100,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1744,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,(R (R Z1291 u25 25) u58 58),(R u6 Z1924 6),Z2781⟩,⟨⟨(R u70 Z676 70),Z3941,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R Z2168 u122 122),Z2886⟩,⟨⟨Z884,Z4013,Z884,Z884⟩,(R Z1581 u91 91),(R u112 Z2409 112),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3574,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,Z2679⟩,⟨⟨(R Z526 u91 91),Z3868,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1339 27),(R u7 Z1968 7),Z2801⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R u44 Z2227 44),Z2907⟩,⟨⟨Z921,Z4031,Z921,Z921⟩,Z1617,Z2434,Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
