import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457789 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 15435874321) (lf 10805829785) (lf 10805829785)) (lf 12685107373) (lf 119311374549144)) (node (node (lf 647185) (lf 3162443) (lf 647185) (lf 647185)) (node (lf 3825541157) (lf 109963645616186) (lf 3825541157) (lf 3825541157)) (lf 97926681079912863791333380) (lf 122609909481630)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702697) (lf 1032312) (lf 11879702697) (lf 11879702697)) (lf 120410416455883) (lf 61030211084387)) (node (node (lf 102815008792731) (lf 15704563818) (lf 102815008792731) (lf 102815008792731)) (lf 105015777091751) (lf 941365585509941392) (lf 2056371))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 801734203301724323) (lf 117657945423896) (lf 801734203301724323) (lf 801734203301724323)) (lf 12819325111) (lf 8191345281055680184474)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 126457259802696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 7181459491)) (node (node (lf 84023517546408279781031942) (lf 3187075) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 7315497035) (lf 1126030764565946538)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 66524279119913) (lf 14698602707) (lf 210015244632126))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 11275075624) (lf 125906229502117) (lf 125906229502117)) (lf 1548465) (lf 53332555767837)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 129757741613220)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 15906480325) (lf 15906676941)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 119311307415701) (lf 3547567))) (node (node (node (lf 630801) (lf 3211583) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 983136) (lf 3154468903) (lf 3154468903)) (lf 119310502125705) (lf 130857387475110)) (node (node (lf 88520954912905) (lf 12483338298) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571364) (lf 16040730831) (lf 131407411994831)) (node (node (lf 10805829783) (lf 12214255633) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029098) (lf 122610110881991) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3211553) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 983057) (lf 2617548835) (lf 2617548835)) (lf 12685058221) (lf 12765570287955625001034)) (node (node (lf 385055) (lf 3490125) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 12483035194) (lf 92919941079177) (lf 92919941079177)) (lf 125907571876035) (lf 1585320401457348640)) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686313) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 1089660) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 5704933443) (lf 16846250203))) (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (lf 12819292319) (lf 9224371956382669815962)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 13422805064) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 6778806309)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 6241755205) (lf 1941613)) (node (node (lf 6241394717) (lf 13422362631) (lf 6241394717) (lf 6241394717)) (lf 11511308765289616048152) (lf 14698569875) (lf 3195139))) (node (node (node (lf 1630343) (lf 3211577) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 11275272232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1450145) (lf 68725718556701)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 14362312790) (lf 7315234853) (lf 7315234853)) (lf 7896134315035445444742) (lf 6913024071)) (node (node (lf 31338296188949) (lf 1187845) (lf 31338296188949) (lf 31338296188949)) (lf 33538661720085) (lf 5436465223) (lf 69826438324327)) (node (node (lf 1302559) (lf 983047) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 972894631594852500) (lf 3326217))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 102266795671606) (lf 127005338443943) (lf 127005338443943)) (lf 14161600707) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3260777) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 8121016393)) (node (node (lf 6789122479188201341064) (lf 14228168788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 14966972615) (lf 16040960209)) (node (node (lf 12819095707) (lf 13422362641) (lf 12819095707) (lf 12819095707)) (lf 9224227823600260169882) (lf 122609976533143) (lf 3227925)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 1032209) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 12765570287405265141786)) (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (node (lf 828755251310133384) (lf 12483231802) (lf 828755251310133384) (lf 828755251310133384)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 120409073868947) (lf 1105937) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 5839151123) (lf 68726792364093))) (node (node (node (lf 1122437) (lf 3178801) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 10201579544) (lf 99517145063587) (lf 99517145063587)) (lf 12819341497) (lf 68725987057755)) (node (node (lf 1319057) (lf 3391835) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 125358553464916) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 7315693605)) (node (node (lf 118208171532435) (lf 3539325) (lf 118208171532435) (lf 118208171532435)) (lf 12550824099) (lf 14027432139) (lf 68726792429645)) (node (node (lf 85837127663781805736280084) (lf 14362001415) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416639145) (lf 1531274456545771588) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56627600613411) (lf 102266661453876) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 15906218155) (lf 126458467762266) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 61029808365639)) (node (node (lf 10330428900450345598984) (lf 10201636888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464594523139899412) (lf 6375989323) (lf 69826438291535)) (node (node (lf 6375612447) (lf 1032199) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 52232641470535) (lf 3260685))) (node (node (node (lf 1417361) (lf 3342661) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 972891882211803272) (lf 8120999977)) (node (node (lf 7969822190145161576584) (lf 14630821978) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 1712209) (lf 1941681)) (node (node (lf 14966841503) (lf 14362001425) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 999917878962077846) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 100065759117336) (lf 12013838499) (lf 12013838499)) (lf 69823216672815) (lf 121510733439131)) (node (node (lf 1433735) (lf 3342675) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 7822338331541218279556) (lf 7181492323)) (node (node (lf 47832446984211) (lf 3449251) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 1679437) (lf 131407546245323)) (node (node (lf 981886983818403986) (lf 11274616839) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772715033) (lf 14430150867) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 109962437656616) (lf 125906229436579) (lf 125906229436579)) (lf 1564849) (lf 68725718605901)) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 14228095060) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 130307497435301)) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538930286643) (lf 14027432133) (lf 15906726093)) (node (node (lf 14832345243) (lf 786439) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 1531274456545656852) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 3522875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 119858847760436) (lf 56628540137507) (lf 56628540137507)) (lf 5570617411) (lf 121510263619740)) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 14630764634) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 15973802182)) (node (node (lf 119307280507029) (lf 12080685108) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447589) (lf 7449862223) (lf 16040943823)) (node (node (lf 4228112407) (lf 11274616849) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1540278906820018198) (lf 3211535))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (node (lf 8486322021408760414342) (lf 128655075131446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 15704457322) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 1621351947657871400)) (node (node (lf 50031738707987) (lf 15301910628) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947558) (lf 114912858317001) (lf 811059)) (node (node (lf 53328528777241) (lf 786449) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 119311441666201) (lf 3424537))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 15436226662) (lf 10805813401) (lf 10805813401)) (lf 12685107357) (lf 119311240331416)) (node (node (lf 253959) (lf 3195211) (lf 253959) (lf 253959)) (node (lf 89462576903014139050622984) (lf 116560715481146) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681115943859833552900) (lf 53332690051105)) (node (node (lf 117110136348821) (lf 3342703) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 1032316) (lf 11879702697) (lf 11879702697)) (lf 129206509478091) (lf 61030211084363)) (node (node (lf 120407194837147) (lf 983045) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 1728595) (lf 1728691))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 9224371956933029675162)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 43435608825923) (lf 106993846205060452603936802)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 12214919222) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 14430134467) (lf 210015244501054))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 125355600674856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1548449) (lf 68725987057741)) (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 126458199326806) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 129757741613220)) (node (node (lf 18143619768341) (lf 1105925) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286629) (lf 15906611405) (lf 15906676909)) (node (node (lf 14832345237) (lf 15436144742) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 121510330671253) (lf 3383707))) (node (node (node (lf 237573) (lf 3277119) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 12080578612) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3178857) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 1015904) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 8121016421)) (node (node (lf 119307817394325) (lf 13422362629) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163571348) (lf 13893198023) (lf 131407411994799)) (node (node (lf 12819112095) (lf 12215001142) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029082) (lf 119311441649815) (lf 3391763)))) (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1187960) (lf 2885984291) (lf 2885984291)) (lf 12685058205) (lf 12765570287955625000986)) (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 12986944728738600452128)) (node (node (lf 7822230220957683957892) (lf 3424627) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450157) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 102815008776339) (lf 1032197) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 5704933395) (lf 16846250171))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 1810525)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 117661971955796) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 7315497029) (lf 68726792478821)) (node (node (lf 4093878293) (lf 13422878792) (lf 4093878293) (lf 4093878293)) (lf 12416639157) (lf 1744981) (lf 3219847))) (node (node (node (lf 1122313) (lf 3227961) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 11275305000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 855787295642878112) (lf 105180088500219139439820828)) (node (node (lf 10134659219) (lf 3228003) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 14362329174) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 6913024039)) (node (node (lf 10330320810210796666888) (lf 1089553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464596172608782372) (lf 6376005711) (lf 61030076833839)) (node (node (lf 2214846491) (lf 1106040) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 990909030104334484) (lf 3178765))) (node (node (node (lf 630829) (lf 3178821) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 109963377180726) (lf 127005875314855) (lf 127005875314855)) (lf 945866985711370435) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 15301804132) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 8121016361)) (node (node (lf 7969714099905612644488) (lf 14362001413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 16040714439) (lf 1958097)) (node (node (lf 14966579355) (lf 13422960712) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 999917878962176198) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3424547) (lf 1204357) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 1187966) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705591) (lf 122610379350219)) (node (node (lf 1433745) (lf 3162451) (lf 1433745) (lf 1433745)) (node (lf 828759099802173576) (lf 12483264570) (lf 828759099802173576) (lf 828759099802173576)) (lf 125907840344261) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3375481) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 981897982156300482) (lf 13355938164705535279146)) (node (node (lf 837756402579759250) (lf 1187975) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 6107586627) (lf 208915598770268))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 98967321215016) (lf 125905424130211) (lf 125905424130211)) (lf 1564861) (lf 53332555816989)) (node (node (lf 1450129) (lf 3440987) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 6778560549)) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 13758980293) (lf 68726792429613)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 12416639129) (lf 1531274456545771540) (lf 3293443))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 109963242962996) (lf 56628003282983) (lf 56628003282983)) (lf 5570601027) (lf 121510666338508)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 4899528773) (lf 61029808365607)) (node (node (lf 10330428900450345582600) (lf 11274616837) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608667668) (lf 7449731147) (lf 69826438291503)) (node (node (lf 2080595991) (lf 1106046) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 47834326425623) (lf 3293453))) (node (node (node (lf 1679505) (lf 3162439) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 12214599734) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128323) (lf 69825364418591)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 15436021862) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 6778593321)) (node (node (lf 7969822190145161560200) (lf 786437) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680295) (lf 53331750412361) (lf 15906513073)) (node (node (lf 8191210140627843104918) (lf 14362484822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 999917328870719638) (lf 3277079)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 121510733373595)) (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 119860189937736) (lf 58827026554915) (lf 58827026554915)) (lf 8412634141899923931268) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3473785) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 5436448843) (lf 130307900137643)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 14698586323) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3506485) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (lf 1564833) (lf 68725718605853)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 14228111444) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 15839568068)) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339638579221) (lf 14832771277) (lf 15906726061)) (node (node (lf 10805813397) (lf 1106016) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 121510330785989) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 3178813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540203047) (lf 12080382004) (lf 56628540203047) (lf 56628540203047)) (lf 6644359235) (lf 1826911)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 15301640288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 15973802150)) (node (node (lf 88520954929289) (lf 12214255621) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447573) (lf 14027448523) (lf 16040943791)) (node (node (lf 6375596055) (lf 11275477032) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 1540282755446259734) (lf 3244303))) (node (node (node (lf 918828892453732484) (lf 3375433) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707362447494) (lf 12214796342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042054213) (lf 122610177982670)) (node (node (lf 117110136283283) (lf 3162479) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 15704490090) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 1621361843396739112)) (node (node (lf 10404224882845128286226) (lf 15435874309) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835947542) (lf 14027448525) (lf 679987)) (node (node (lf 10625473221738958618640) (lf 1187936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 119311307448473) (lf 3490073))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 155655) (lf 155655)) (node (lf 725166411895472272) (lf 15704342545) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665325) (lf 1794139)) (node (node (lf 385031) (lf 3244363) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 117660227125306) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450159) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 1089656) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 5839167571) (lf 16778936498))) (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 10201333784) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 9224371956933029609626)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609451) (lf 13422755912) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47833655337027) (lf 1876069)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 6241787981) (lf 1126029664986939562)) (node (node (lf 2214830101) (lf 12482723847) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 14430134419) (lf 3162371))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 126455112319016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1515697) (lf 68725987057693)) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 1892455)) (node (node (lf 31337759301653) (lf 1089543) (lf 31337759301653) (lf 31337759301653)) (lf 33538930286613) (lf 8707854109071898132676) (lf 1067481769849749676)) (node (node (lf 14832607389) (lf 15704342535) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 990910679573217476) (lf 3178761))) (node (node (node (lf 368645) (lf 3309887) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 12080611380) (lf 127004935774371) (lf 127004935774371)) (lf 14161584323) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3211625) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 1032288) (lf 7449468971) (lf 7449468971)) (lf 114912455598217) (lf 6913040457)) (node (node (lf 119307280490633) (lf 13422862408) (lf 119307280490633) (lf 119307280490633)) (lf 828761849185206420) (lf 14966972619) (lf 1076488969238724782)) (node (node (lf 14966595743) (lf 12482723857) (lf 14966595743) (lf 14966595743)) (lf 9224227824150619963546) (lf 122609976631495) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 1015825) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 12765570287955624935450)) (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (node (lf 828759099802173604) (lf 126456320278586) (lf 828759099802173604) (lf 828759099802173604)) (lf 125907840311491) (lf 1585320401457250336)) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (lf 1450153) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 120407194820755) (lf 1089662) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 6107619411) (lf 16846119099))) (node (node (node (lf 303109) (lf 3260715) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 10201530392) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 53332555817045)) (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 59930162520101)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 7315628109) (lf 68726792478797)) (node (node (lf 6241361941) (lf 14227767303) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 51132995624981) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3277113) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 11275321384) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 105181121517887267174711324)) (node (node (lf 10403094675) (lf 3260771) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 14630518874) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 7449927751)) (node (node (lf 10330428900450345598996) (lf 1187973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 7449747535) (lf 69826438324303)) (node (node (lf 2214846487) (lf 1015815) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3195205) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 1613893) (lf 69825364451407)) (node (node (lf 83417800140907063963435012) (lf 3359083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 15301836900) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 6912811049)) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638441930791) (lf 16040845519) (lf 1958065)) (node (node (lf 12819095703) (lf 14227767313) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 999917878962176150) (lf 3162391)))) (node (node (node (node (lf 1335429) (lf 3506467) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 138003676373211)) (node (node (lf 1695889) (lf 3227987) (lf 1695889) (lf 1695889)) (node (lf 828759099802157192) (lf 12483280954) (lf 828759099802157192) (lf 828759099802157192)) (lf 125908377215173) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3408249) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 981871590655615122) (lf 10200743943) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 6107586579) (lf 208915598770236))) (node (node (node (lf 1351813) (lf 3375413) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 100066832859176) (lf 99517413499043) (lf 99517413499043)) (lf 12819308721) (lf 68725718605909)) (node (node (lf 1712273) (lf 3490139) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 59930162274341)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (lf 6863008549520194945170) (lf 14832738507) (lf 13429720636300764741676)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 1531270608053633044) (lf 3326211))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540153895) (lf 116560312827956) (lf 56628540153895) (lf 56628540153895)) (lf 6644342851) (lf 121510666338460)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 14630715482) (lf 12684992677) (lf 12684992677)) (lf 5436416071) (lf 13208364209366475784230)) (node (node (lf 88520954929301) (lf 11275378728) (lf 88520954929301) (lf 88520954929301)) (lf 103915996995749) (lf 6375989319) (lf 13503516619794991923246)) (node (node (lf 4228112411) (lf 10200743953) (lf 4228112411) (lf 4228112411)) (lf 105016045559979) (lf 1540282755446358086) (lf 3326221))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (node (lf 6715398561535624495238) (lf 125356540198966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 15436054630) (lf 16040452267) (lf 16040452267)) (lf 58829040083011) (lf 8120770601)) (node (node (lf 1269787) (lf 1089632) (lf 1269787) (lf 1269787)) (lf 34638307680279) (lf 53331750395977) (lf 130857723101360)) (node (node (lf 1318945) (lf 14630469649) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 119311441764553) (lf 3293463)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 109961363914776) (lf 12013854883) (lf 12013854883)) (lf 11732412989545260630046) (lf 120410684874907)) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 13422559304) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 3506553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 5167996997) (lf 131407411765419)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 14295916739) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3522869) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (lf 1548473) (lf 53332555767885)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 15839568036)) (node (node (lf 7896026205551489900678) (lf 3506559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538661834789) (lf 15906513101) (lf 130307900350669)) (node (node (lf 12684894365) (lf 15301640199) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 121510599237829) (lf 3482023))) (node (node (node (lf 237585) (lf 3277117) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 125356405981236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570650179) (lf 53332690034775)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 15435874400) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 130857387475110)) (node (node (lf 119307817394327) (lf 12214902838) (lf 119307817394327) (lf 119307817394327)) (lf 101716973625493) (lf 14027448519) (lf 16040911055)) (node (node (lf 6375858207) (lf 12080021521) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 12617996332616565440534) (lf 3260687))) (node (node (node (lf 253969) (lf 3424585) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 12214829110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042086981) (lf 122610177982622)) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 15704506474) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 1621361843262521384)) (node (node (lf 10404368998033204142098) (lf 15436128358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437233557518980268054) (lf 14027448521) (lf 203416228479026)) (node (node (lf 10625756950164884652048) (lf 15301640209) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734477227884572) (lf 119311374647496) (lf 3162395))))) (node (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 15704662122) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 51133398278171)) (node (node (lf 647175) (lf 3342667) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 119859250413626) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 1585320401457348688)) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686313) (lf 129206375243971) (lf 59930565173323)) (node (node (lf 120407060603027) (lf 1015813) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530086) (lf 6107603027) (lf 25233924152))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 125354526933016) (lf 55528894275619) (lf 55528894275619)) (lf 12819292335) (lf 9224362949183415074970)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 13422788680) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 7315693667)) (node (node (lf 118207768879251) (lf 3391869) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 7315529805) (lf 1126030764498567338)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 11511308765289750265880) (lf 14698569923) (lf 3187075))) (node (node (node (lf 1368199) (lf 3178809) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 128654135607336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1515681) (lf 68725718556749)) (node (node (lf 5570256915) (lf 3490145) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 14362280022) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 7449927779)) (node (node (lf 31338296188951) (lf 139269) (lf 31338296188951) (lf 31338296188951)) (lf 31339638464533) (lf 1695823) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 15704580202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 990910679573217428) (lf 3227913))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 12080627764) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 46731190542357) (lf 3228009) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 972891882211819716) (lf 6913040425)) (node (node (lf 119307817394313) (lf 14227767301) (lf 119307817394313) (lf 119307817394313)) (lf 846776247694688404) (lf 16040714443) (lf 1958125)) (node (node (lf 10671579287) (lf 12483436602) (lf 10671579287) (lf 10671579287)) (lf 9224218816401005428890) (lf 118211661586583) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3293473) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1187964) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 12765561280206010400794)) (node (node (lf 9961593105864873607174) (lf 3244369) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 792726454291169416) (lf 128655343566906) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377182403) (lf 1585320401323032608)) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 5839151171) (lf 138004414546106))) (node (node (node (lf 565253) (lf 3309867) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 10201563160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 860289795624386718) (lf 53332555817037)) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 14227865684) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 7315693637)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 100344827939109294114947140) (lf 68726792478765)) (node (node (lf 6241624093) (lf 14228185172) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 46734814781461) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3309881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239321546787) (lf 100067638165556) (lf 30239321546787) (lf 30239321546787)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 7449927719)) (node (node (lf 10330428896601853558792) (lf 10200743941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 5302214727) (lf 69826438324271)) (node (node (lf 4228128799) (lf 1106044) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 1761367) (lf 3244301))) (node (node (node (lf 1286289) (lf 3227973) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 117659958689846) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 15301853284) (lf 12819243183) (lf 12819243183)) (lf 972891882211819656) (lf 8121000009)) (node (node (lf 7969822186296669536392) (lf 14630469637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930775) (lf 8781650092566125297862) (lf 1941713)) (node (node (lf 14966579351) (lf 14228267092) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 972895731106496662) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3522851) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 1302663) (lf 3277139) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 47832447000599) (lf 3424633) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 1053962173398221003) (lf 13355938164155175485482)) (node (node (lf 981886983952629915) (lf 10201653272) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 102157552558725185994768402) (lf 208915598639164))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 1564857) (lf 51133398294557)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 14228062292) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 13134568224772871192612)) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 15906480331) (lf 15906726117)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 12544200348022960848916) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 3506491) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724199971) (lf 117659824472116) (lf 30239724199971) (lf 30239724199971)) (lf 5033746499) (lf 121510666272924)) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 14630748250) (lf 15906218149) (lf 15906218149)) (lf 5436416069) (lf 131407143297191)) (node (node (lf 84122774184073) (lf 12080021509) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 7449731143) (lf 16040943847)) (node (node (lf 6375596059) (lf 10201735192) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1540282755446358038) (lf 3162383))) (node (node (node (lf 1679517) (lf 3227975) (lf 1679517) (lf 1679517)) (node (lf 8486285992611741450374) (lf 126456051843126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 15436071014) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 1621361843396968520)) (node (node (lf 50031738724379) (lf 15301640197) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 53328528793625) (lf 14630920282) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 119311441764505) (lf 3408153)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 116558433779736) (lf 12013887651) (lf 12013887651)) (lf 11732696719070832476190) (lf 9224371956933029675210)) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3539321) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 6241755211) (lf 1126030764565946570)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 14295916691) (lf 210015244632158))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 125906229469349) (lf 119858042454056) (lf 125906229469349) (lf 125906229469349)) (lf 12685025441) (lf 68725987057749)) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 14362083414) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 15369535652)) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834773) (lf 14832738501) (lf 130307900350637)) (node (node (lf 14832378013) (lf 15301927012) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 121510599237781) (lf 3514795))) (node (node (node (lf 368657) (lf 3162431) (lf 368657) (lf 368657)) (node (lf 88859811120685952419553286) (lf 126455917625396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6644392003) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3424615) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 15704342624) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 15503769766)) (node (node (lf 119307280507017) (lf 12482723845) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 14966989007) (lf 16040911023)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 119311441748167) (lf 3293455))) (node (node (node (lf 385041) (lf 3457353) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 12214845494) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 122610177917086)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 1015928) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 113813212455107) (lf 1925227)) (node (node (lf 87421711769747) (lf 15704342533) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579116744491030) (lf 14027432137) (lf 2056403)) (node (node (lf 10805829789) (lf 15302008932) (lf 10805829789) (lf 10805829789)) (lf 12685107381) (lf 119311374647448) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2457789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c48a89170f721eec44e8927118a2e8c5e98967020205bc0b68bb300b62c242e485c70c5614fc0df807b04760da41f58797130d2ece5ce8001129e04344c18787122a1ee444e89170f7623145d18bd312ce04040b68943004e110c1b1878306520c9c2e4848700492e8e017802b12d62e8c4b385b912e618fc4c34ba38002253c08681010b3205b42e385ed03ea18ac32d868912e52e7600083b9129d2e663e188a50ba92e1e3c98b79971224924a3cc0d12832dcc2ea48bf923222a2413cb410ba9018e49a88a4800304344c18001022e256c60380628f7b023c20e87dd11fe218a031c001022e256c4c18115021a262c016802b0052009c3c38915123a1ee43df8837113a1fec5e9815312ce018c4ab834f16fa0c3c4af8bd908420ec41c789530dd61bc437a897b12ee258c13884950d7e1aec16b824280c71e1c48d87bd104e244c3e1893300c6251c016802912820c8c5da83ab081e0e2c3d187a1181a093433881fd100e1e9c3eb8ba3011e25ec16f826b17b50006086898312d6000445f895b07462e64017802d005620dc44e8b7d069e257c3bd8bd90b6a0ec44b38b7912a522fe4c183a310ff00b40158311173900064c188bf12b604344ab8bb506460eac1c58001074a2e1c4a946858e6e1af2000c983117e256c086895712d62ed44c5840f00c6251c0158029000225043c38913122a246c48e87c30f721ef43df8933113a21fc3fd87a302a6076c342812103fa1fb4490880696f31bac37a8b788a9b152c2a64ba386462e8c2078389075a2eca45fc8bf12d52de65bc897a917f22fc4c54bcd805e00ac5e64c0b864a0ffc1b048bf92ae25cc014802b13060e743c3891d0f7e1fec0a981f512361ef443f89150f72227448987c31266043434287a30f3e103c209874712be0ffc5e489530dd622fc36c897a97930edc5e448bf8dd625ec37a84bf12c51a16017802b0052196c34286830cbe16e44b789670b4217b42f985f50942302a3f0c8bf0f6f023c3db87e098630fc41e74c2f8b1a19743054c2d913a24a44614c2b8ef616d2614c4610995309e3c68784984b1d443cf4c2386220d3a610c74100f5307e39b8774904b24644124c1d86c208545894c1b982a1e5a60cc4950d752e1e219826b170e25ea60bc7c312661e8c3318972982b2c6c41c4c139636227a5ecc42117b1304613586da981f262c606c6630f45302e26c8962981312fc36c4c0787220e941d1895312ae2e4c1358bb512f610cc5c3c6e90dc62e1a602c79f18072e2446047f7805a00ac014815306a62fd43fb4c0185ee028a5ffc7bb11892ff645087970f7e24ba59fcb3f12652fee318868897f3199c346854d8a9a1e7a5fbc7fb0f7e24743c34bf5925220da469c92911a52fce3c3815317e324745f7c8c90ff52fb624a86be97d71d2436a4be98f76245a3fec9210ff92f9e3d185590f412f96047817d0fb21ffe49187fe97c7198c5f0c78717161e8a5efc5d50aae1e7a5eec7c312661e8a5edc28312a52f66195838897a700bc0158bd297af08fc35e4bd5892e01ea5e9c5850b692f463de8826979f122c2e24bcd8c7e16e25e5c21705712e1e4b18b8712ed2f26186844a978f24545e2c929124d2f0e31887b9124e1e5a5e0cb8910692efe10a843306c12db6017802b16d92ef632d87a2977716642f74bb98cbe1e8a5dbc65b0bd92ed619183ab07112ece3758952976319e42f94ba3928e25043c389130f8624cc3d187a10ab22e8a5d7c23f06c12e9e5d3883e975b1d1c36d4bab97360d2a5d4cb950f412e9e3e18ba592261e1a5d1c753011d1f063e0883c97430c341494b9f973222725cec34f173720dc5ccc7b9172f24543c34b9597161e1a5c9c323075a0e2a5c8c7bf11412e3e45088c910752e36494889c9717244c5c4c93512652e1e4a18027047e0d8419483270d7e12240124b858c621e5a5c1c943004e2e06197832d0049208e488882296ff0f34428c7c310a12df61898b7b805a00ac1a74b7992c62dde25f8b6a96eb12542784b739152246449c4b718fb621de488887696df12543604b6d8b0e16d25b5c5990bea17ba5a7cb4f106d2da625f86de905b23fc4164b6786260fc41a548db926a236a5b2c40900f52d8e228851d09f612045b0c881124221aa5afc6bf0d7a15043a1807a96bb1afc35e854109310bee2b582fa96b70ad43934b598eba028a5abc7570e4d2d56349872b0e1d23b649a88ec85f70bec0514b53831206440c78b53004a0aa4157807b0a02028a5a9c189031e1414285807b054e028a5a8c511056a00925a7c92912292d3651280e914b5238648288e0969703742d94b498696088c3604b47884a0f8a46bc7bd11ad2d1608b837a968711ec2d84b41914a2cfe3e1889a966700441168b32967b0cc4199802496771c8439382d90a6e01ea59cc7d90f5701b43d587cc8f4b1e940084b378a221c9259ac011166701b43d289210f952cc64898b2f926a20fa596c4a10ba92cae19283ff07c52ca620987a0964f15a42f48680964b12fc2f54b2384b2096c590c011011e1ea449187d8963f1f640474b1d8f262c6e3dd892a9633118c38f4b1784ce028c05780b113ae2c561da81709627168c2d280249623099436f4b0f825a17ba586c4bf161709ac36f4b098f0616742cf8101004a08c41b24b07847e1afa582c033019a06d40c9809100f5) (q (ReplayFast.packedGroup 6 0x1bc4278849513fd332e65487b113c6218c5078a130cb618ac3c380b30162244c48a87c30f7224cc49387a30f2e103c65ac3eb0895218e05880af07220e5c1ce89df13ae17dc08081728f63284c5078ca90b32196c31580b3016202540488cb5072227ec33f86150f621e5c1f5844b0842279c1f88cc913bd1ec61b5898f016602c4052807100de249449387c30f7224cc461879f0f461a1c34482eb081e15340e7844b011e1f743d88863083a0efc2068cc986461e12663cb790f2d32d665a8787141533165bc879e996b283c509865b0c5602cc05880950122244c48a87c30f7224cc49387a30f2e103c1f5867f0896185c30a83ab13be0fc465a89e699871a243cb8cc1978a230a65fc32d0f0932f6188834a99770cac1f04cb9825a2eea65bc23f052932d619583e2996724e43cf4b7196e2023a658c9130f8624cc63a4caf81d20d3a656c9391087246442148df9232237a655c12d076605c2654c07300de1962653c071129a08641214ca5915a23244224ca3914e24a44844ca18b0a12ac23d85d5168216c264fc09501221a025ffcbff122d209e4138c90993b018c4894c9b822e175a64acc95069932663a38774992f16142d84c9580c620d2649c40f0f4532462c285b2991f07dc3464c5f816602bc1c8839d18bd323613886e0991709c436f4c89816602bc378829513b5321e331879e990b304c3cc4c5d98ba282a641c31906f531ae05980af05292c6e58d88d498bb31ac3dc8915044602cc05786f118ba276a635cc6b13b61bc45054c818b1e1e9263fc63f0f2531f6395879498f716242c58b3498f30c9c194802498ef01bc4a6836106d20ca40834c6b941631ac5018223016602bc147824d04d60a545038a130722278c3c389130f8620fc634810d07221e1c48987c31266242434983b7077a277c4eb8311022e1df44f985830dde27ac25f85f30cb631d63cf8c738e8e1b623d4c9230f5131a61c88c6896732ce40474c6986fa0c446344c7186220dea637c7170e22148427d4c6d81ca0d32635c6e3141531a61db89de8f971f2c0364c67816602c41c88397089610844f14c658f2e318e5e3878698c32c7448b4c5f852609ac4f14c5d852a0e443c34c5b8b0a316607485b28f4f0e8c3c347a58f4e1e9262bc4ab0ba9315648e8b910b65314e04787550fbe22f44804c5196b21b62440c9211101313e2318533093931362cd862298971a443498af30eae2be2624c797124a1f0c4998b28988f035409b4c458762310e13582928a7b14f429c86ba98831d7c13786da987f0ec41c34bdb898e2f6a61dc53f093130e62d184c5186e1b642f9875f0eba04d40514c378046131436c86df0ebe09d260ec65f15a9305e2f684dd0be5303e25e86d8977717dc5dd4b598ebe2d6258bc4890d7d2c26183829492c708c43dfc26105211eee4c1810d0f762c244b387bf12a60e6c1d0895b12ae2ed44c5840f181e25ac58b86f512c5303e5e98c1711352c5e4a489430f76260c3df89530736256c08683a112ae2ed42138429014610cc1c88323071600044a780270bf212ec60e85ee914308541b047bf93062c244b387bb0722043458b8957072e256c5ec895f0f7e25ac60788a112c530d6131838a9143260c0868949128630ea3dfc313005a00ac5e988a10f7e20ec1a883f1130d303e000894f00aa1eec4c18b1712ae0e5c4ad8391021a17e40b88c37087617bc3c18388962f1eec1c88b1712d62c244b38bd3186a256c1b7889b0f8624cc6078972986b260c000894f021a25240138323172609ac4bd86e312ee08fc1b280fd16bd2c5e4c18b090002253c58b85f912c630e437786e912ee30fc4bd4b1793062c240868b17187217bc2d18c349873258c374897b098a30d64b180270dde25dc11f8b5c962f1eec1c88001129e04344a1802700aa05c40b780f3162e17bc3c18b130462110c1b04b178002253c02a87bb072225244a18027097612dc012823108920804145826101452c263dd8391130600044a7810d186a1eec1c889830002253c086894912862c242fd8963162e255c1cb86e91872256a58bc001129e040458485fb12c6260c3dd8391162d30fe11f86bd187b1d9c36c4b179292009c3778977047e2d7c20583689613260c3dd8391021a25244a18b0912ae0e5c4ad8b1712c630ee3748c3992f609ac1c6838b084e10a45c180a309861b7a58bc7bb13062c244ab839712b60e44000894f021a250c02a8171040210ec1c4838d0f062e0c58b8487096a13a42ad846a96130e44000894f021a25244a1802702022c240b685c90b8e06fc29f807b0476110c1b44c378f76260c1cb895b072200044a7810d00aa12dc0b88b8308760e2261ac95307360e844ad895706462ed4080843306c52f6e3ae86d88f772f6c4c187bb12ae21fc4ad810d0f0e24543dc883716fa2f644af4bdb93061eec4ab887f12b600041d9894e97671ca435d4b9d849a1b8244ec65d0d111eee3dd8b9d130600044a78bb30f0e244c48a87c30f7224cc44e8bd312ce04042fd897312c61ba44bd8c3517b6256a61ac983021a0c8c1c5826b0dea254a5edcbdb064a257c4c58c33882630325edc36317b6262a603c97f0e5625da5edcc0d08260ffc4af4bb38002253c4b585f712e6259c4c18787122a1ee444e8bcd130d2e8e5c689148f772e744c18001129e04344a48943004e) (ReplayFast.packedGroup 6 0x111c3c389151252249c3c9862b0c622ab40c483e3038e0ccc0844db9889606cc6dc83e49b771c846dcc2b31b15356655d8ab70ff629b4557830d0e8e26bc4f789690dc62ac439b8d590eea1c8449c857f0afa0ab4159891900f6028c48b81ff1a8a1e1a6dbc48908d5362e36d86d9043a12f425c8d8a9b6b124c3614db38e7a1c7c29986ba9ad31e1c6b489149b6316345554daf81be05326d6c7390e7601ea6d5c1ad0f2d347668e808e9b530b4415c4da78c861e440368da585920d2a6d1c6451b430fe43cb4d9f8f2a1e4c1fc83f70c8601b26cec2eb05d20de26cdc41b1b3319a43d14d9781ca0fe41a64d95835a0d326c9cc9b0ef60df26c5c0a3167a362a6c8c13103e5362e6c583e28fa701b445e87d29b1f19ac6c6c58d0ba9362e0c580249b1318c45564d879aaa29526c2c10d06f9360e32187929ab7356c225829306622ebc13e82f107c91ea63d480109ab31d1c4d789ef12d2358c3a48ab50e6e1c841568775056615fc2be807b014606046ac83e290df24444374d8181ba0d326bfc88d10db248c4364d7b8e8e1e746bd4d7d8942176a6bdc5db09421b726bcc217049135de02a81689aeb07d4225421d843a086c1f04d7389421b626b8c6310f2535be5b98c9a9adb2de43ca4d6b89721b626b4c929124e1e52628c4bf089635a46ad877f18a207942f94d698f061b7c5ed85f304d207940514d6793de25a41f5840308020d2c55c807b0446124c3ca87290d8535963bf85ec9ac71e343c58aad156a358632f8d5f8e921e7a6aec2b507c1356e1f18baf0895356659e8d5789121aea6aac23f18153546126829299af12dc2f54baf83be06cc10247fb8ff62ada589c4c10bd51fee1d8832b070e09ac5598d490ff62aac4d789ef07620cac1c3826717b204d4051896904c604cc01284c1025a287c589826b15661b8c186857d15622ebc2448a5508d61e9c2b3850b122a1dd45568aaf12521ca455c863119ad3536286846a9a931ba454b47fb8ff62aea452c58d15591fee1d8832b070e09ac559826304ce2f644d789ef12d235243a38749156a0c346a68a550dd22a5c6a887fb0f4e287a3fdc96913de26bc19583b117b20e1c13382631a921d1c1358ab30e922ad41868d4d14aa173c0868d51143e2abc2ff83a3123a23243fd8913126a229448b8919118a245449489270cc6176c2508d5303ea0544346804b0ae213ba6a9c9ef12d2112c1f5840308022ae43ca807b0e5215fc3ba4d5186560ec45ec838704ce098c1868d4d0f16049402a8d2d004a0a5405184b5167615f427582ad091209226a6c78b07fe2cac22583e103ce06cc15680a31a9a01ec39c871e9a930ec4195838704d62acc131826717b226bc4f789690dc61ba45588a97175e29546a48cfb0f4e287c09280551a5a009405184b50912353e2be84ea975f0ec419583ff175d3536281850d00f600942018d4b830a0f8a6a4c663155d351e24986ba96770fa41f081b7167535161c8839714aa0ffc2254c218e863082439c92110e5350e3c487209a8309ac1c34d3f8632104c1e74d3d84e20e3a69dc787193a176a687c92b118a191468787969a73106c33987a29a6f13242ae856b0ee934d61f183df0f1634ce17a82b89a63198434685490ba934be1b283610382041a696c42902520e22695c78d15292d765ae8d29806e1afa484c9090ef9349e11986bc9803011c6004b438b0e2d0a692c313062229a2691c9cb014534860f685f29a3f1a443498af09a3b24843eb4d1b88c61452651c77d1946175268cc033006e172a47dc92111f5344e2508d129a2f023c08e87dd11fe1fca68ac3130695344e08685d89a230c445a24d0d8e561e4a63cc94d132631e260fc0b501661d5c60f489f9232227a58ecb1d113d235648c88d48ff324643fc4cef8ef616ca431c863141521f648c887c90c727cc30b80b3015e01bc03988630cb233b45018c4513b61bd44f58b258bea2c92431c9e3141e01bc03988631a1a1964509878719de18ac48a89171252246449389390f26344c4f3878d1a21344e39480b5016632645944d118e5233bc2d08d1119f227fa688c94d13261e1435d848f1679343e0d3868890c701bc03988630cb13436501806f00e61964676c6e30dd227fc4f585f519d9342e048806f1a1303640c94d0781d216e25c0c94d13262e02682c32b0f09340e23d85b89a0325344c98c790f0933fe1de844a99fb02d40578993012a13bc2788487099933ee5c5879e91531e4c454892a99f302d405987290e561dd43ab8a0699ef099436d4cf5940633b63748cec99e7103c1c34cf18f161e12677c07300de195a454c91911521752676cb7513d533ae11f89de96eb02d40578b7499d305cc4eb4ce78f721752672c5990bd51f6e3ed808e99c713543434ce1811e1f7447f880d03f5337e207844a99bb300c3444cdb918a1a3a62fc3a518be276a66ccba706f5231e46488c6964b16645924cd7924e1e4a66ac48f0d75334e2c68c9a9837306c1a54cd18f721a22667c7290d7932a665489da99970fc43cb4ca9988a280a3e1c3eb0f2d1ee603188c08c2f327c30b8a0a8f630c941f14617812a024433f86150c2e184c3d889e3141e284c654865b0c56218c6658437087a1e1c0498071122624543e187b91266249c3cf87a30f261d1c209872913ce0f8c1f283310e3e0ae2666c0b5015e))) (q (ReplayFast.packedGroup 6 0x1ed63e8806c80231ed400847b38f6600423d7c7af00211eb63d6801096b71e2c5ad4b3b8f162cea61cc01d187130de00e8c36964700fc5914c518f0e2b82627c0491a6d311e3c5872097d71a645f54c3b865a34f2614c3b31a5921fe1cb887e823f00f408f42ff81560bfa0fdc0a903f507f605481fc81df00ac077422f805a08ba090c03d0241047601e811c84bb00fc12e425f807e097a258c041096112ce02084b2890300bc2404b63805e2d8a23fc02f08fd120e017848280a300a4028404f8052013a2bbc0ad0aed014e014805281db00ac0764be3859a35e25d7c3b71aa92eae0248c2896b300dc61d4b51808a311a266c0490999132602484c889970124265405b8086016a2c0c0b50b0104160198104820f00cc083410b8066042a02bc04300ad01660218058840b02c410242fb80920bea593c1ef164d04de02281368273011409c413d808a04f209dc045027509ee023827a84eb011c13a413f808a04fa24cc0370931092e01a824a84f3011c13c427d808e09f213bc04704ed2cde3c48b36893b00dc24e449b806e126a24fc037093d092601a8248848b00d41224247806a091a121c0350485249e0588bae922f14cc68d49059a562b62479c037189d1fee1958d408faf01540b8443d898e1b82084c1090ff62ac2084c10915762abc21e8ab7135e27bc211842501461084536840f0fae2f6c5f18aaa8ff7042421e89ef135e10945ac8ab70846028c36c84bd0fb31bbc54b47cd86f232b43d0443d821210845368abb135e27bc21184250146103c5598ab70f9a2ac43eb8d49155e2adc2be8b9508791f3655b84478dc62aca21ec7a1181a1e8c3a387491556196c32f8ab509762ab4287856e8213111c54b88f3156610f408487fb14da26bc4f68967135a27bc4828ab1156e1f5c3ab8b5915762ad40e48ab9155e1e1c48a89171252246449389390f421e7c20c86670cbe023c55687d90f1a063c4918b2b0f9a29546cf8da319cd2cf66438c030d1924163778ab691e71ba455b483d920a23ca272c28909d5111e223843d09ca0fac2208ab90ff629b455b84431a8a2cf455883ff14aa0c445a88869107a318c6b34b3d956e1d5c55a8c6318f9111e27286c5099e10f408487fb14da2adc3ab8abb15722abc55a8b3d07221e1c48b891912721e843cf84190cce111a59ecab713de26bc272843d16b20c343fd8a6d0212112c10081e1143e31441ce8b3c96a710643d04b4980aa05ca272c7fb14da2acc21e89ef12d22adc371876715621f5c27283eb07fe100c2008a5500f60c442498b4896a3247c3c344e595662adc3718ab1087a1d9c4d789ef12d213943c086bb0d7a1224249823d0466009403d81851a69139655b8ab30dc62ac421e8767135e27bc4b486bb0d7a1394249823d00f52cf65578ab7155624ce5ca8c86887b0c3421e44e58d761af42448233167a352c012443d82121fec53689af13de25a455b843d152e1bbc3748ab115662aec55787d70f0e245c48c89390f3e321c32d865f15562ab45ed878d0db61b64272826904ca131422180a3004a063c6c847d787220e5c6c344e5935e27bc4b4879f190e197c5558aad17b61b6c36c8269098a028c59e818f07c510f63fd8a6d156e139421e84431a8a1f5a41cc91910711f5e6a98ab689cb2aec08484e5155e1f5c3c686d9155a128425f865f15561e7c2c689408faf26bc4f789690fad20de11e86bc89cb2aec3fd8a6d156e04244d789ed12ce26b44f7896915662ae455784e507220edc52a83110f0e245448b89291232249c41b89391b461e843cf8d9b1ac61064333865f011e2ab43ec89230f9a367c6d387290f2e0fdc036872d156a1c8438f8b5116a60ccc1f144e5955e2acc22581f509ca1e346b18aad1266197c318893511821a22272c7fb14da2acc3718ab11aaa29541cb844b021226bc4f7896917562ad434c8d590eea15fc2724d5993de25a43948c2103660f9414b87870e222454477c92911dd139622587751ab208f403d82031ab6139435d4d59852a13943614bab8e6e1c8438f877505660ab42ad857f014607fc03d4b498d86088c5d541098e8e1fec53689ef12d20c3455b810907d60ffc201843d0886100452a8d4500f60c446ac8a970dde2ac43c38c21122a1dd44948539106e2d226accab70e8e354e6318d52907f246448b878682132aec55c8ab70ff629b4557830d0e8e27b44b389ad13de042426786ef156235641c883b70f0e295448a891712260c444948919126a249c49c883f1b3636746dc8ab50f16362a6dccda30e9a023c3ec89230f9a339c6cf4d8b8e6e1c7c3ba855b0a6216026accab702121bbc5588aaf0dd22aec55c87fb14da0c344f68967135a112c6aa81f514aa0c441cb8787122a245c4898929123224d449388c5127220fc6d18d9b17f2367404787d90fbe248c45e87cd1202367c3aa8ce78e5e1cb403641098ff629b455d8aaf15722adc1868747152e04243c6878b155a2ad432f86310e921d3c3a68ab3088e1b6422584a1097e07d455586890b1a339a084ca9715761d1c4d789ef12d2042455a874915661f5e36d82691b15111e13f89ed12ce26b41c883b714aa1e1c48a89171252246449389391b36023c3ec87d7124624843e688e31b3e1cac37c410995722adc557830d0e8e26bc4f789691ab22acc6dd87291b5a36e41c883bd076e) (q (ReplayFast.packedGroup 6 0x347470a8e318a9a1a1a717cdd91b8a1a22716c5890d3e2222715c5850bad38a618983ef01d60d32713c01d0032011a712c34d033e0f3a711c7110a421c5a710c7ff10560a8c1e880bb02f9387e3a389890e92387c57a80f90db61afc138848f008d387e507898916bd19364c38a0d0d121a34292806d1176193270ec2e517c9386e2b2891698ab31543c34e198d361a745904e178eae1b6270ac6410c7a1eaa709c3a11be30c4c6f84c7b844a08a463d4e118bde17b426284c10cfe027413b43c58c5a161c189839f01d2316444d88a310d21f0430583c50699383e2c4858b0f4938362ca87ac9c1728044e08b389c131bd454f4e0789a21a1a702c5990bee380e09685ec9c031a7c129c593115909461298251164137fe2ba86869bfb088c35e4dfb87421e1a6fcc6bf0d7637de16b82429beb14f42c04df3825a0e226f8c3ed04520d2a6ebc585127224f444f88bf1bae22225cccb99122537be46386869bdb2dcc3cf4deb88260dea6f4c6990e9222b449b879e9bbb15ac2644ddb8b3a123c235481587422df43d18415082e1e7c3bb87871226247403188c70baa175c6ec804108b61b442ab8ddd0fb608946ed88149bcf15742c04ddb8f5a1c2c6ed4de5882e105459c4de3821a0e226f0c1791669377e3f487ce9bbb07646ec8041082a1e7c2ab87d11a3a1fac4068ddf0c161a240bb8ddc9bbf0c4c319862f0f960fb41a88d1501720e7c0774ddd878a07ec1cf8d149bb703043084b71808210543cf855716e212ca6ecc0ad01521a324fbc9f7003a006400d88c89baf231c2ea8dd10d0d3756240801110e1374622d85490b6616c407184d10a4637426e9c3131159369e6d3817a9ba3120443588730f4a1a742594dcf882a345a6e6c7f10fb5372e19682769b9326ec6e3c8ad126d37160fd8dc38f6a20326e0c0410a9e12cc00888789b7f18f46dec47d0b6136ee40381fa9b4f1ffc58f4d9f8b1a175a6c8c68917f218f459c4d8b9b160e6c1d08a4e9b1728cc1cb8a349b0f361c6c58acd0cd62afa6c5c65f0cc62af26c3cae51596197456c4d7986320de26b3c5c908c217ba6b1cae10c622b526adc55f0ad213ba59dc2b5167535663718ac289c7138c3ba4d558206354e20583629a97045c2ed4d499a9228d41d28a189a930e741cd8a149a8b118c3134d3d94f21cac53a4d3795ca18c456c4d3595de1bc45264d2d984201ec24b86c09a570bd417c82209a5329ec54889bb1601346e15a8dad0e41339e6d6871e8c2f123c00b8be30c2e194461086ba97c7171c2e584870c01274e3938935056d273e02480450bdd272e0f7813c938f2bf43958aee938700d469449bf802e1e244a889a29377104c3d149b7813a1a0233ec03500660d9233dc67d013e19ea4d9c09b012e1a024d7c59d0f0926ae1938784934f0d8c1b483270489016e057805a9347166c24785110b961c7c49a86270e7a2c124c8ca23022e29c2491c92313221e4a4cfc037091e25c24cdc5c9038617124cbc3290b3e1e124a8c6170c9e25424c9c133071126463ca83f114b618c452c4981919218c4487497d982a1e524b8c335008a011c1c6496d806a00cc1b449698092011c37045d38ba60df2494c217125125961158b6692a3184c328893500f525361b2836305aa0912491c9230f25250e288846a926b1c7c168872692530b341214923951218c4543402592da0092490c969124124664ae891892232624488490f92ea243a486c9851219242e4c6890a92132604484490792ca241a47fc95911fd23a64a888e891cf25f447348cf92f2233a466c9551199232e4b088ca919325c446448bd929a22f245ac94b1169010e01880428073251401c4867804e219a051c03517c5016e018805a80af00c402b405980620162028c0a700a1013e053804e80a7029c029405180760142027c03b009d014e01d8052803b0074051401b8036028a00cc019014500964d98024924326bc012491993460092488c9cf0049243e4dd8024921b272c012490b93a60092484c9c70049241e4d5802491ff267c01248e9932e0092473c9c30049233e4df8024919b266c01248cb934e0092464c9b7004922f64c98024916b264401240998132009204bc097004901260248024808f011c01240438086009201cc0390049219e4a180248137026c0124045808a0092036c86700d9004643380108f93219c3e4408f917a023a3d9c8bd0f65203e45e880e8feb22f43fa46a391fe1a8a3e8c8ff0fa11ed647f87b48f5f23fc3d748b191fe23a240ac91110291f8e48887e28f5b24443d648af9222239a425c91110952076488881c8fe324443f847e992221fa23e3c9110f8d220e49188829057248c415481b9246206a3f3c9230fcd2046490881090bf248442f4829924220a23f6c9210fd9222648c88888fbb24643ee48ad925224223efc9290fbd032649480c8913324a445848539252214a40bc935102d21a649a88ae8fab21a43ea485990d22162297c8c90a5d225e46488b4912b2324456477d921e1df2449c90d0ef92226485877c902f241c3be46a3919a1a8a40ac8cb0d45204e46786a28b2f225c2cb48119126165a402c8990b2d1f8e44a85968a5f22242974213902a084a3efc81104251f7640982128fab205c10941b1900a06c2064c7e30191023e3ef808e8fa31f74047406d8faa01b23e7c7cf00d9) (ReplayFast.packedGroup 6 0xefc3c38a7b094619146cb81a5145a1a2427ac3b31cc1128e3c38ab707e23454112896506260d346f88b7b0c0a13d43158643094513d62098a7b1392105420b831307e238c404787db163e23ac3d58e210e5a13d4343879f0aea1d2437b44f59392196c331879d158e381451680df0f5a1a7c27a870e933f332c6d1862b0c863a344cf883910fa22fc5f484a29d0f2adc2cd85c689473a341898b7b1be21ed43f583f1069a03743d58965082a105c3c38ab713922bac2cd8b1f0cce171c2e5846d092a2a942b98e8f01be013474384a309b13a3e55b80ef145a02fc05c85f70bae2b1a746c31307e228244f686f10b3627f43c3891517ea0d3406e85cb092a39f637a89e8933f0c4c4cf8e7d005600a40008b7b107720ec5f7814e9cfb267c49c88551996190c1f887951b46105420b8605062639f401e8007007627243c38915123a2fd45f78df11b0205443e983d10d0620bc3cf870505453a2e6a189290d7939f63028e830f82247c41a893910aa0fc43ca87291996190c3158da3082a104c20b83bf0f0e2adc4c28a7b0b363a2c3cf87471b722be43c48e7d057e1ccc57589a30f0a350c196832f01320ada73ec9390f3e1d1c42a8729082e181418987b51006350c14b83d102fa39f406388169d17105420b831307e2196c3338b1f0f560b1439783d115f205d43c48c4c9d0724e442a8ccb0c86368c20a841706260fc468a8df11b0208943d587d307a22c7c4178667054636e43cf499f9996190c6d18e83133e28b44ca894f137f105420b89be9d070c4c3318e8b1d06260c5cd8b7a9d17010401e8d3b13913a0e665864307e21e546d186051d053a2624a85c49d0f34546f88e85844a2cd2741c66310aa105420b83131cf639e43d58df1058a20d41e8806302fa2e0e2c880c10bad267e66586431b46105420b899f158e25ac4d889bf8f0e24545fa8df10f562c7c3338e78933f332c3158413081e0efc2d08b83137e27244d689a10de20ecc2fb812d137a0e24196832f133e17125c1c98312ce256c37885f7076604b44bb838917063a0624785c49cfb1f4c47b86a70e6936061898df1069a1ed405d880302f926fe2d08ccb0c56104c18983f11b02105c20a8da31cf6168449c885507e21e543948ccb0c86103c3028313077e04b473e879f1cf21d1c6dc87ab1be20b1439987c107a2247c0be8787016e2adc4c28af915d617dc70283b31a8626fc4e7821b0719360653d8a6d0f0e17dc48a8bf51b02171a73fc00b001e165a73cc939118a202473c8b1e9cfb105420b865b0cce381458f8ab70f56384e5cd8e129cf724e446288030ffa1f4440386671cf315340fd868c9cef073c3444e7586260fc417283cd10aa216441c89311a2a25943ca8223199e2b6a5bfcdf1058a2dfc41a4e7394820c4c1f88ae10742314448a8913178a214c5c48795079a1e843948705052e1d1c6a18ade9ce31c341514e438cce19a431f8ccb12562fa441c889f0c0a0c4c1f8847313b226645248d1d163e1e1c40c87ff1cd6362c0be8e4300ce03ac35283511cdf082c11744738c0a18fc665892b1072227c18983f1179a11cc1d089c914122c7c3ff8e6b02fa03ac1a885b31cdb08947284e6b8b16038c2d944738c7e332c495889f179a24bc463892517122fa441c831307e21e1c68a8e291be20d344e48a09044a038c2394bdf8ce22f7a734c5570ba9399e33889411849399632d8663147a168409683890be617b4196832f0bf2233451c84c50dd22912731c3a106260fc448a8913178a2fd44298ccb0f2a384c68a8e29069a14b411280e30b5a1f2c3e787ad102e1ff4414869f02fa0a8c1e84e61930a103c32d8663158e168409685ed071217cc2fc832d065e25c455284c51cbf1bb45794e5d8c7e332c49788c7124a2e244958be91072227c20a841706260fc468a8e291be22dec1a6822501c61e1c4e48a0908e711cc718c6671c6111ce68e8473163d396e3498a609cb3347458f8e151cb2394462a4e5981ce0384239c7cb08e61ea272bc6970d2a1ea272ac6631c55394e3a48ade9ca316242c587a89c9f03040904e4d88da1afa725c21b056d373e20b8dce976f210449b837b0f4604345db4e398f0e24545fa8df11c52247446389131712089471e8e39082e10543ce88309c9316145654e47865a0cbc4854e45825a38ca721ca430746285432d8663147a168409685ed0bf21bbc51c4e378b42364413885f30cee389a719c5f9097e17ba6c8c271098e389a418ce3303f6364216fc3130f0e24545fa834f01d2038c6f88e2916f6247446389131712246c5e888530f421e8c334866705be38dc68e8b1f0f8a201c41887cb0ffe38540fd817d0d1e0f4c2ba820f00a20bfc14142df85be0b94174828307a605f437a88010f8e0142720c2e51671204e45685b508aa204a71bc787122a2e3471b4e3d8f0e244c5c487a30cce19a43d0891517ea38a44298b8d044a00b41898e3d10a62e341148225045600b4189863d1c2a31ec3e98b1f115a1d3c3a982e5102611541e683490b6938f671a8e3d0b1216c471fc455115938f63d787ad10061f6c0be82e507a538ee68e8b1f0f96385423e85b89c731e1c48a8bf51c52244c5c48b8d0f3e1e843348667082a38de68e87db163e1f2c70a84730f5a38d62c580e318a911ce2c484730b6137361bd8d9d1b9a047a719c8071012)))) (q (q (ReplayFast.packedGroup 6 0x38444b84d898c7e362222fc415082e0c4c55b8ad51ac6272450485870cbe332c4958925125e22244348b89118e1824305879f0aa61c2c22f81770f6e1f44443880d09fa07ec28d868a92472b341df8ae10de22b6c6dd8e830f8224c449187290dea306454e4e8387e22b843788adb159a36ec68a82230dea2fb454e4dbb955e18d4665892b17d231420d2cdd91c621a2468e81a51b752e6e74880df0cbe38c43438b1f0f561ea428d85930c1120fe56a8c6313ea26d44b78b9b107e3a0a746c6310cbe332c5bc87a2983b18fc665892b124a2fa45c48787183a1e8a73ace5d155a2adc720c63117c9074e0e980c102f92f966318cca96ff07640e78150917715cc25484d89173318c665862b17360fc455d86f115de0c4c1a680dd0b96125445bc6f5155120d64fc897313720c4c1f888351256249441c885117120d341e787a10f462f9c0cf80bb1cea075c5f248558ffe05f241ac31307e2332c3ca852d16fe192c0d181ad079e0d3441c88548c97192c3da88b88d47318c1f886f113f225cc1898ccb0f2a20fc42a86a3035a2e6c1a646a38a5a0c4c1f8864b116e22ec45c87fd00da37c4162872f106a0f440be800b001a031c37586a3102d38861d18e209c4b006c4664e21858a3894077835104163882712c00b01760d44710c6b1045d38766c583a31d2e28526c0c313122a244c5fa8853171234541e687a105923902691c60514f6260c4e48a09145a1f3c3da87e9100623dc74e8ac691ef282c4c2859b1c0a3a2c33c8677084e348a416c01b1219072e53d8e211459013618983f11c490026302831307e2072c026892b124a20e45f4885117122dec68a8df1069a0f3c1e68c0d0f421e8c11280bb05ca19a40be880110061fa441680ef05461c3444487e3001238743d38a08809b181418983f119961e54315864316fe3a3402688f70fef260c43f895a8397181418983f106d6072c49589250ff220e44288b8916f634546f8834d079e0f3460687a10f46089405d82e50cd205f440088030fd21fc441680ef02420a8c38688890fc6002470e80a9014e05420e5c60506260fc466587950c56190c5bf8e8d0fee01363d18939126e24f43fc883910a6231c5bd834d079e1eac3da80bb1b0222343f5808b03a6072c077868d02a201342bb47f799960fc432d86630d0623dc3fb896b1c0a253a47bcdff11ee3a7e3c389c89d3b2e0c077817d06a2074c11285db0bae11643d64e259b4624ac492883910a23892748cda3182a365a70ec6670cd20c4c1f888f71256249441c885117120d341e783cd0f42037c70e48f78cce19a418983f119961e543218b7f0f561f4c58f88f71d221e8449c89371072214c6c083ce9d230c4c1f8874f05ca0f3439a8855107225925bfc31316fd377e6ef80ee9cf727b44b38605156e0e843c38dff86260fc448a8913178a2fd44298b891996368c1e787a30c8619a46c04dcf925e231c3444d318c8637fa404c80917f2155c0fd85db0baa201c2c887ed0239202620a8413082e1f443db880d112207ec346857709aa176c2ea80c51b9d02e651d8a35142a3a5c2cd899912aa254c4ec831307e2332c6d187950c56190c73d879f127224f441c88bf118e3a2c51e88090fce1eac16480b890131fbc4048b1f03f634c2745c5f71d2139ee3948da3146a285474b899912aa254c4ed89d90e8e36e45238e7b147a39e43d587331d16290a73cc7ef1cf22c7c45f8e9b8aae3a662ed85d5018a047274bc65b0cc6381451e46f79332254c4ec8415082e0c4c1f88e970f0e2454489891d178a2fd44298b8917de332c6d187951a2a0d3432182c901be1bdc3da87cb0fa61e7c401882911ee36e40be873507a2089c1514e979332254c4ec83f10f0e2454489891d178a2fd45c488c71996368c3ca8d150c860b246d740b986a203bc05c85910bad36be3d58daf163d34c63468d310a92164408e85da9d2b1d2457949a387220e841cf8ab71c9e22fc41c841314f628b47108415082e0c4c1f88ccb1b4618ac3218e95118623044298b8913461e7a74ac39f074228b450489c913062adc74385fb154a3a543f387ab1d1e08a41a84e9590122c7c0fd8e938ae61a32743c3a11d0e037414083509d2304b41c48bbb071a0cb419785c508c2011a4d1c3bf07e21e543948ccb0c8618ac6d18ab71c9e22fc41c841314f628b47108a091392282c4c28983082a105c20783130e8e36e457c87891cf62b1c7488aeb134617ec6a1871f00b60a5c494850f07a21b040ba85c1189a1a040f7820102d13a46115873306a21eac3da8b1f0fd6155c07780b90bb5268e3c48ab70b36282c4c28aeb1d0e268c07f80f50b8a350c4868497055601ea73dce05025a19e433b8389071a0cb46a182f11c4d393e2098a7b145a38842cd8a091392282c4c18415082e103c302831307e20efc42a892b1272343c73c8ccb0f2a1e7c73d862b0c861ca43a38db90f562be416287330f120f44575817502fa268c6268627016e350c2b2890d04360ac41c681290035388632d86631c0a2b1a6d7c6671c6215343218dc50d19267e38482a291d700ac0148001029d1bde20a8413082e0c4c33386630d061f4458f87f710061fcc3d582c507a205f47278dae8947267c4958be909461e1c50444a3933e24ac41c892f118e24945c48851125a20f45f488bf10fa0fc4189834d0826) (q (ReplayFast.packedGroup 6 0x190c3228e8b147a02e4495892f117e231c404404d972a019430b804d1c8228fa026c99912a6276430286f70f462f9c3348787009a0fc448a8bc519961e543218d808c2f0194317861709463a3473d8aac8c5f18fc5f244a39cea3974251461780ca185c32f8009107e1e1c4b789f51bfd00262d584a3009a16ac25180088c2f16ac3d184a31c8220fa30ac5a9065e1e12035c63300d5184e57c869315d50196032893917d2292c6fd8afe89eb1afc35d832d1bed01960328ae287df1bac56e43c58dea2a72035c1770c15019657f8813137601942d589cd141a261c5258a7d078a28bc1d983ef1c0a2b24317806a87df28bc4dd8a7d149626243d1840f077e26fc51789bb14fa283c4c4879f0e8e1e8c20785ab077e18142cd806b15923a2c71b86510c2a184c57a8ce70e922bea035c3a1141a27343d18415082e1e7c4dd878700d62454489891d17ea018c46383ef0c9a07ec40387ed1d3634721e2ca4b102601942d5861709ea2b5c37a8815078a2b2227ac4f514960e843d3891517ea31b42d5891d118e01ac302864d1226018c4dd8a7d0f461e7c4a883a117ea283c4c38989141a27343a3831313662bec3a68ea30db212842ed81431d562dc24d9c59b0f121e14197832d12d2144430f865119cd185e52588130c2e19ec1e2c9510f3e1d1c60483c48c2f292c40989bb14fa1e7c30b86790cee254450789890e8e1b6c13882731c4d185e52587a7122a2fd40a08813137629f43cf80650626185c4a8c6eb15e9185e2cd83a1141e26243a3895115f62f8c3788aed0c2e1b6c36c827104e615a44d98b271c4e0cbc0f580da97c703741a782230456387c57649518b3626243c489510f0a0cbc19689110a222f8c5f88626937f26fc33d4dbb83d6189a6cac4c50db134a613986da937f17dc6dd462f87421e8c20a84171bf6245448e8be917ea231c1f789bf0c5e1a247188ce099b709cc3704b7182221ea42c788ad08b6175240ac7a7123a231c6ec891300c6245444c8bf50f46105c3cf83130b1a22b42ea88150d2a1b445b84bf1836a033408246838d061e1a1f7c7a3082a105c18983ef010a06941a6481390262bfa418c5f50bd9204e331865b00ca13d65258ac9010e2bd459283c58dea2a9a043c6eb14950216189883080cb2b8c0328085149613d455c87a3078a3aa456a86410c7a021a341c91d118e3762042c65f15ad0196032808514961a0c55c86410c7a2bfc043c0e9073e1e8c20a84170f3e0c4c3d3806b122a24745c68bf5118e2df41a78dd90456089472c87d3010e30943a68c7b10251a0e3418ab890630fbc6ca46838c822bfc3d18415082e0e840358dfb122a24745fa88c716fa37644184085810a292a0d8c4131c7228d2042c1b115720e7c34180e9010a029c504815317e237ea042c605010906c655c86050362283457f866706260e840358dfb122a244c5fa8b2f16fa3854757841313423a8a0d8c6630cb62bfc0d889d513e2168409685ed0bf239f20d8c6630cce196c30283a100d637ec48a8bf516fa385466d81b1132a26c42d0812d0bda17e47144cdb939a3a8a032c3bf00ca336c4dd8d29146a29b44f08ead1c25336e18986690cce198c66d89d912a626645248a3b146a362c3c38413165238d448a8913171a2fd45978dcd1af236740748c59163e0d3c1048e5099b738f455c8cdb0c0a2bfc1898dfb12262cbc7328eaf836200f401f837f134106c61d08dfb122a2fd45be81b09ccb104c53e406580ca39945258ead95723aa63d18415082e3aa457f4eab844a0d3a754c39f01d23aa43d38e59123a231c7184e65949638f671e8ab898db0c4c1f78c6c9c7b0e7c30280e91d5202167328aff01d20e7c333866906261e9c72c8915010a2fd471e834e9d5302b405480a70d1e054c3fc88c49ccb1054333866915fe3966074839f06261e9c0358915123a2e345fa8bef16fa0d3c1128e59007a00ec0a7406580ca292a71cc40f07663992032c06509eb2ae471c8a0909ea376271cce1315fd38de2d0812d07120e3461d832f04e625c471b84c51761384e3d18415082e0e840358e131bf6245448e8bf5118e2df4418c9cd1061019632d866300ca2adc50f8aab0b4204b42f685f90dea2a5a032c0651c72336e05680a914121a3c27acbff1bf501961df806509ea02b40548cda9d4f16847014e398c0a38e4516894f132a06c271cc6630c0a38e4563896b136206c271cc65b0c0a168409685ed0bf22bfc714c3a11bf624545fa8b7d03620b7e37a89a883630e8471c82de80cb0efc27a81b100c913d65f48dfb09ea28b20d8c6631c2628b40d88ac69c270e843c38b4f1c5106c62d080eb07de103c32d812d0bda17e402d83b30b4204b42f9819b07121e04196832f021605a40fa81b102ea18a4233891080cb2314753806b139228b41d9806480d70e84709406580ca0e8457f406580d601941df89bf1cc13a9e3318ac91d4e00bc01589830b720e845c78b7c9d4f273420a86670cd2196c7518d1d0f56201c0fd868f0aea28bc2d0812d0bda17e45534ea587e61e5416283cc9d47105c20a8b1e9b871a2434381fb0a4e370a6f5c3191bd53a863d18415082e1e5c3c986871c620fcc2938b389d3b1bc437a8a5d1832294a74bc5310b013a464ef8019003a006c47f4e83901a07340fd4e11978a332a6ddc599025a0e341c4832d065e) (ReplayFast.packedGroup 6 0x38c43cf87a312962514013879d05d6343c4aa86889d830acc3904ebf8f063af600b8015002618ac31f8d1912411aae5e286ab0f253aee3ab8c088d572e3445686ab0b613ae61a786b50b713ade2bb81f90d1d3ad601b8017002a004c01a86c10e521e4c4884eb3802e00540098787121925560e78b388063005c00a8013121a00c401a89c312f21bc475689549d631b6436f875f04e93abe34a86970f493ab6186829492fb25f41a6483b90760d3a64ac58501d2325464d4b3588fa11d459a4ea9902e24925a0c58519362d0462c4e9d83ea1a222b2c5650c4d3a6e1d287869d1f1cfc39e807a9d0f04041b14e7b80ee01d43a24e79895a12bc5904e7588c21332739c6611a950b3e1f182cf07d139be170820f054139b63bc834a9cc7147423f4e6193f6006c00c890e9667089c5994e5d87ee396639987949c9f1a5c18a88ac9c7b01043d58e3c9c872cbc40b837b06f21a6c0878113164539061dc8c0a9c7b15540ee8b1e9c730dec173837c9c6f037c18b834c97ab171c2e481c517a92d966aa8b649c53015427649d38f02274a710c4911011387e00d801d008919b63368c249c3b1d5c36d4e158de22ac2709c4970d7537fe336879e9bef161c3054b4f81d21e9c5a7834c9be3082c16082a29b9f12cc2ec420d841a08ba6e1cdfd06a136ee64e87869b0303a40a74d758d362222498c92510d2182242cc859126134de5c888929a471a4c4444cc18b0a28ea3f0ccc1163d19d63f086749983395c40b4c1d88ce158c2644be588da03742da4be3808200f42ec4ba98d3222b25cdc06d11212c9e32289bf87ea1e5a241c48310de1f3a4d1c8c51a1e34c43e5499f917e227c7158143192122e62368c96902b267c40a8a6714b628cc53189a3137e196c32f866314b2295c2d088b914c628cc3758b2714be362c6048747175126fe4d18a6314661e8c49c8937127a2fa45e288c70dea294c53189dd12ae296c51986eb14be26fc3b3875f0eba3a747488a55039218fc3c387970f260e941f983f51b8526fe5198a630dd6297c4ac87871b160e9450b86db0db209c413984b9097a011c4df8e909347298c52d8413149e268c32d865f0cc6296452b85a1164d2dc61648794964f277c51986f50dd6294c52f84bf1872322c2f9813311fd268e5318a330dea268c52949bf865e30a24d9c72f0f29268e2078a6314b628cc4d187470ece1db43cf8e9d127224dc49e8a5517d22f14463863f0f0e1e5c344839107d635d24d1c413149e28cc53186eb14be1bc452e840f13ba26744ab895914b61b6c36c827104e612e425e89691d220cbc097838907221e1c48a8913123a2fa45e28b89118e343c750863f14aa12546fc499f902a29924c4c4630a66126a45cc6f514a5205600488b9102908de11b86bc92a3330434748b991722932491cdcf199522e658083a117ca2b941d0862f157634dc2cd88b891ef1f1c3e7483f88da20d62c385b0902b002458144a5894a128a409c495101316642fa85c48fdb17dc2e342118422267a37bcc1519951a8e60a834c8c9b16642cd8d868c2f12542e444a38b1e1752239ce0513e1117e6658cc10d0d06962c285d4817321a446040678cb63132032c5630a2901366dd861e801301940268a4915c200241c8839f072629ec0338ab701722b5422f8e8c81732b8431f8ccb125e231c4928b8910a224ac41c889f07e20c4c05c87a30f420f3c1e68be70cd20b9423940b9945a28244e4898315c20c4c1df8417082a39840d28e3106a216cc7368ea280cf0134524806500120e4c1cf8ae107e2072c0338d63199624ac492892f10722e2405c4225892a06c639b86ba80cf0134524806500120e4c570839f039616ac1c883f10626019c49c8937107222fc5e288531996368c315864303623a9469183ce836301340328a490012019c49b8bc515c216ac4d14067809a2924032800907262b841cf81cb07e2019c665892b125e20e405cc8c70f46105420b8a091392282c4c28313034a38c434483511a3a088c115880715d607ec0cd8b5e80cf01340328a4900120e4c53d839f145a0e4431588f7158e2b84322864303961e8c20a84170f3e16ac50489c913060fc41898e4f1cf220e445f87e70f5608a41a88e8f1d0d00265708a4907e20c4c00484a3156e307431f8ccb124a21445c483cf079a1e8430b87a2801328244e4898315c229241f8831300122b546b1865f1d1a332c20b841512562494497883910d22e244638b67069a37c41128b9b03490136032804d137225cc4fc8a410742248c3028067155e31447398417082a398a033c5ab0742181441a84170d45013603283f1062601341d083a313b2266450a80b9147618fc665892b124a24bc41c88511712231c033865f147e06c43d083cf079a185e1728e42817301341d183a11332276403283f11c3a02e451f8631199624ac492892f107221445c4864c817316ac1d0895313b20e5c1d1839107e20c4c30b8939126e20e45e288531996368c3ca864301723a941e783cd0f9e1fa440e8e20817316ac2078417082a02e230bc3a11c3a0e8c4cc89d9072e362c1c883f10c2e332c4958925125e20e4428864d918e019e3d18415082e0c4c71886870d1206947518d1d06a2206c403888b03f6019c034819d0aee0f443778e6e8c2f1e8c20a8417081e1e7c2cd85ab142a26644aa89d90c56))) (q (ReplayFast.packedGroup 6 0x9ac7994cb5996a3cb467d4cb5996a27bc0b589eb1e52280c2e780b1015e02443a38ce90f0e1bd41c88c5f13b6275c608817302e23cce065813e99d3161448980631e5a175a5d9c46d17661e4a65ac0b5016632d431589fb141e198c674891519f62f143a387931e5f1ca43ba4cb582d627ac7948a031e5a32d42eb85db0b061dec2508ce9122633ec59787470b9e1bbc37a89ff13b6304436e85c513c609342478f2f06f933a60b589eb1e52280c2e780b3016202bc04887870dea0e4462f8f2f13b60a4c4eb802104d604fc0b84cb5816a02cc05888a7117e22545e28939123a1e7c3d18747081e1dd43948a0f0f0e1e541c88cb482d73ca46748f2d13fe280c2e780b5015e01cc27784f10942118424e8f2f0f0e24544898bf51712018c2ea85db0ef604343d1840f02d6275c6a589e317020e3c1358f318de2276a0b5c0b1015e024c048809502d605c406e81011d220d3c11583bd13b53cbe05980b1015e024c04880950722317c4eb817102e6032c09f8101117a09c474882930742276a674cf29140602d405880af16ea13bc27889ef094211b42c28f2f114e22545c6891d0b6a1e1c06e839118be33a2797c5850baa3cb633189fa9e570e440b88c5f13ad3ca62e786c5016a02bc04a86e9179627aa73ac1010b8d2f2e2778e7509e11cf639e848d0e3e15ac23542ed88420eac03a8f27036a06ec59583df08961e2c1768bcb06c13c9e1d583629e4b0c941f045d38ef6174a791c38b1d0a0e22790c021020d3c7e3c582b50e493c5e1b2836103823c5a78ec32506c23c6e202840700f53c66193836506c21af435f81c10a823c5e16c807a9e2b198c3cf85d50aae12ca789c4030312071a788c543038a01ea706c5931c19369e1928e868367187c310878d03be06cc0c94611913218246fb87a30aa6075405d819f05d61f443ed8b1f10061eb472b817b063e22b20d1c6110c1207540d18da69e1f09a436d4f0d87e20fdc20e885f0f9515ce69886870d1215cc0d38b389e17278c00d8019003a24624e9c329064e25a419289d31e13119c36c4f0780da23e439a4f0588262ca41bc8747173915962cd8565189923a64eb801b003a00644744f038f060e1c1c581ed027103461b280d11a5d128e22784a296cb024c04880950b06166c2ea865d13ed004e0098b649c3f004c70f4e8f80263a3a5eac01317a93a2e0098e8a9b23004c6c84e278026389a696c0131a59346e0098d1a9677004c59d409980260262673c01319cd025e0098096808b004c0224971802625c204dc0130135011e0098046939f004c4e74049802601224b4c01312d130860098c209b5b004c6d64d2f802634ba5afc01316bd01ee009807a9e0307140dc83e49dff150424d4efd8cd61e7a77dc2cd056d3be63c083629def06fc1024ef5864a10ba779c6630d0d2cce23e847516653b063ab86dc938717642aa85d692f30ec421087fa921b089c18a834e8def0ec41c64031826a0e22013c6f716cd005e3c587631d8100560f381388027270c4bc8031004e005c00a801312193bc6255858d0cba1752777c66f0f45243648683b10de22332776c3f901ca0d4a338c67118493ba62c68ee89dd71d243d04ee98cd6175a773c1f51aed3b9633587a29dc7163432e85d69dc318fc64b4edf8b0a176276ec61f0ada1c7a0e8c1cf03a21e8a763c3b31d7b04b45ec4e8585ee09da64ec62b0f25263618e858b1159152e347854b0aed261608b8e2a930318d43cb49758b0e18d42d949598c7e332a4aacbe71b9908a61148e848ceb19c425485d485c311d43d640358f462f9c33a40338cba326a013c98505c225540198035004e25641ff8366928b1d3468e467d88360dec0ed87a2804f005c00a80130cfa2514013495d8836044c1bd494b8f0e32742ec494592ea3af44c0403786fa09346bd40278cfa26344ae8975072e0c444a58945004e1e1c48a8913123a2f145c48b2f118e1e5c3c98da31b3638c41fb8729006e25e43988ec6806f00dc01a86c29db7166c2e54d198cbe1e8c305840f02ea0f8a4b0c3fd0f6a217247fc4bd09d50b86170867d802e0054009891085c325844ae8017002a004c4ba82e111fe261433e8d189d7b005c00a80130c7e3af42cd892085c326344b0895d08260c644aa894b128a00cc00b8015004e004c01a836506ce24341c883eb0f0e24544898bc510a62e245978797164e3a941e68d9b17ce0de432187cb05c23472218c36508620d9a76cc3970c5d3b5e22884fa9a33318c68c4e778cca39da76ac11b0bad34664ba8017002a004c3178ccb124218ac4c0859b1a313b4e597837c9da31ed442e83fa9d9f205c4894ecd87d635a233ec95507220e5c33e89589d970ffc1f04d99882e3662292c5230a4a325a764c1af0356324275fc26906020bf275ac3f11ad13ace133842707193186630878692ab005c00a801312aa24424b6c22d069525564ba89551d660e4401849559d7e2634187894b128a009c48a8913123a2fa45e28b89165e231c3cb87931d6a0fac16589790e6238c44aa86691d9225841f88b2712b21eac6f28b1f064625b43d0895d07223672764c98d1d7e2fa44898b89123a231c48a8bc50f261e5c1658eb512f21cc44aa86691c622cbc00b801500262434187894b128a009c192832b11fe25741cb8da31d8f1eac762cb1f1d8710646ce87a092ab) (q (ReplayFast.packedGroup 6 0x284c06c858319f216645b240d994262c140498091012a2dd46668e9100ce008401180d913ce0cd479c8ce91256282c4eb83d797d21e9a06cc3dd13fe284c5ba8095012602445828ccd1d22019c247802106a62e041eb83db01b22c1405980b100de1e4c315844b0b960ef40824b8187ba27fc5098b75012a024c0488b05199a3a44033848f00421e044fd835300de03643c9862b0c6217142e589f7020a188c2fb8c9e81b327ac4958be91eca282a033c781170203644f1806713ce0ccc7a3406793f6024c04880951e72104c4928e8d171227dc60687a310c6019a666c3dd13fe31e42478b0696eb2dd44f38ccd14153ce61f88794999b2c141ee89ff016602bc0498091012a317c1c88f6298bf2c141ee89ff1ad23ad41f589df047e0edc1b04b7593f60d4c4f58093012202543c2878d13ee18c4505879312562fa47b24b6593f627cc33189eb0f2624ac49788bf118e338c2ea4353960a0f744ff89fb014a024c0488949012a2dd424a8f39097e282c2fd86bf160e12844f989d704463a4462f87a7122a244c5e283531712018c50986630f26321c6068d690bb6352c32182eb03b23c32582c3dd13fe27ec0498091012a01cc4ed8f851406282c37a89eb199a125479c84bf183e17ec25084b913e6275c28a8e9b122a244c5e280630f262d9431586310b9627dc582862701b21e12582c09100e20254039878d0d022c143104f858dd6282a7c1c5d319353de610b82449eef17ec2e34f75856a1c821eec3dd14253dc613183869e83007c0854ef5877617ec0808b4899f327ec0498091012a18fc3188f7713dd32a62578e729913007c10a8d2e98d3008c24e4c5d86220df21eec6a5016602bc049809100e2025450583dd1d223bd448a8913178a2fd459786f10dc61bbc6548cf913b6280c4f589e313ae317c1888c5d069632bc1f589ef18d20dec1be840f082609344f3828f0492028c50783311eea0f82634c10d022e2ddc4f94c5d99f2275c65489e314161bbc4f586e314061bc44ed8ef512262cbc05980af04463224147824d18d2045c4f98c090eae3172762c9fb1b460e8c4c780a5129235a43c983eb0c863cc43d589e3062225747624f31816602c41d8842108953bd604a809301220f747488a0b0f4e275c67cc3dd14161a9403886f113b60ef47b88c8887bb282c05880af07ba27bc67c89151eca1e1c37189eb0722280c62f89d7020217ec0b94cf999f232a44f14e5987e63962654ca0b016602bc37886e3195133e60488093012a283c4fd8cf90c6227dc5e28a0b01620dac77a878d0f1210bc5038c7d0de20fac5e489da9deb0f744f780910126025450789fb19f218c44fb859b178a282c0588f31140e31f41f586f113b62f2477a87849e630f744f780910126025450789fb19f218c44fb859b14161b8c501875713a61e1267ccbc5141e1e4c50586e319f10f765078a0b13f618fc1ee8937178a1b8c3c98cf999f2280a1eeca0b13f6283c31f807300de16ac32c80b11e820ffc1ee8bc91e610f7650589fb0126024404a840f0f4230343d1874713e6196c32f89f70b421e3431183dd1f0a1e4c68687291a86281a7a0ca0f13f63e0c4f18f410e8e321c7bc89f29e83282c3718f4114053e0e4fd8a0b13ce366431f80b30162024c048836b165230cc4dd842f0e8e27cc3338f830722112c1f587971f0b24ac5f48f650dc627ac6048a029f07104c18c89fb0c7e282c4c780a512921e1c48a8913178a214c5978793164e3a946ce873116713bd6049809106463bd27c0c02102093dfe66387a09efb31fc4f748a98cc6161431f88a89ef714b4293868e9d27199c7494f418de23d027bccf7914153dc67b882489ef31bc437186ef13b6280c58689ea9eef166c4fb4f7593f6024c04880950f161e3450389f70c6234327b9c21504893c963c68f249ee302cc0578295042a0a4a7b7c295052608541244f6d88ce132a7b5c0b501663cba7b4c7a31ecf07642eb4f65816602bc0498091012a1e1c37486ef0dea0e4450189ff13b63d8e622829513c608fc1cb8e909ec319243cb4f5f8c8e11dc2d84f5d816202bc037817302e2032c0854f5b8f161ec26e5c3891b960e327acc6090f2613cc394871e9eaf045433985d69eab0ec46a04e698ab239a25efc06317122f7a7a9c5a903221e343114f5184720d9a7a7c7530f413d363c5871e9e9724e449b889f178a2ecc2d84f49982625d2685c6e91405036606c8d0b1e8f0cc445e4c7793ae0e441d183a513be276c11f8c769e8b144430f4f4388ca1e127a0cc1113b53cfe096816898570e8c5a780e918553cf60fb86889e7703cc0b44f39816a02bc24a84ea9e6f1ba44f54f33996e276a6d5c7310f250d4e5fa8bc507f236ac1a94f2d8c121c0c3cf4b9b973615da794c88d0aed3aae0a486889d0318d43c9421d843a09d206ac0d701aa1e12674c0b3015e09ac1da82929927324c5da4cb5862a3aaa0b5c16b13d632d437789fe996b05ac7948a03196a0434674878712262e240318f331e5a1e7c3a38e8113de16146b985d49d033cdc2ce8e809e6f173c04a8f3589921b62799ca0f1e52280c65a810d19d21e1c4898b89122a2f1405a80b30c561e4c3948f2d19321e7a795c46d0d7533a605880af1e5532d60b589eb1e52280c2e780b3016202bc0488cb50f0e1bd41c88c5f13b6275c149817302e2) (ReplayFast.packedGroup 6 0x1a2267ac2970e2133b6132829099d733146864ce98ad20252670cb8910d21e8c3cf860905d6154c6294ccd94a20c645274ca78a6a145264fc585192b3aa43c94c7b80ea196263cc0d30325319e03380191c3d309e6c48aaf0c6a2b3260fc53f0cb1300609585ec97cb099c1c34ba380ce006c00e801912212e7e2668b4f89da13bc29c849c966707b417d4a1380aa0a52507c0550525282e17c809380ce024a501c3191e0927fe3bb8dd093df0cdc4f749fb87462d3a004c3370011278e18889e293270e546884655865e264a329c65300ee19524f9c3f91e1927be13f881493d700b459949e7808239e239ec02d18f5094601f825089ff13fc39e49e3872a32524efc0a919c1276e2ce8d6693af25ec705497d8e82384a4b4c5991d15252622b8dc091cf1d7c78748bd87623aca45cc4511cc50846162821090270bc472543dd8ac63db21c1c2171df505ae276855d09e102d6033801b0032007447340b3981e02c200ac0d3002902c60338019003a006c4b440af949209ac579409580ce3002049c01b1c4d024655c8b031caa2b22033c067141501be31f838280cf019c4f788b91025019e45e89db141e27ec03789eb012a024c048816b1d2202cc05880af00ce18fc39480b5122a244c5c68bc517ea2cbc4a4897d13c60c441ee89d7077a0a541498223049a0d3c06e8d851aed0f7604a8093012205ac74883dd13fe03a465785b90446263e23686c292fb0254049809102d63a4466589e70f863cc24a4c9fb0c7e0254049809102d63a4405a8915178a332c4f387c318cd02d6033872913f618fc2d583dd00de27ac04a8093012205ac748898f016a02cc4a4878707220e8c4eb8f5d0bf227cc2c287750e8e284c64386631272375c44f833b0b6522f650789fb00ce1ca440989ef0c7e0254049809102d63a441d0827f07ba27fc35e86bb0446329c236802713ce22f448a8b8d0b62160c2c3897c917b0254049809102d637ec748481380de27ac1ee8c1913fd198633085d48bbf12542e5416b87ba27fc0b58239102505ae0b5806f13d60f744ff88bd0912309a0b5ca0b02d6177c4ed83a513ae0e6c4f18391016202bc0928f3a90270f744ff88b90d79177e0b5839107ba27fc05980af196d05ae505806f13d60f744ff85df13e6284c0b58c27092a12244f788130bfe31e42c288bd07721e1c11c8ba317c9204e50589ef13e627ec05880af02d61e1c2ff8913077203cc03189df02d1177e1ee89ff00de27ac50185df091231e43c28a030bbe11b440989ef13f6024c04880950b0616844fb862d10c72e7c2d845df80de27ac05a80af0bbd204e2e7886300de27ac1ee881313fd280e1ee89ff00de27ac45c86bb1406307a64ec4131af1280e45c8a03193a2e5a501c3dd13fe01bc4f5809317ae1af44ed82390dd609d45b48a02993b2f145c68c2708da1e044fd83ab141e18fc3cb85b907d631de06e83628bbf13c427585df096e340260fc49513dd2f961ee89ff0d7e2f941b24a07803e08e469740a586621e12039c5990f0901be5098a0b13f6309c4c780a5012602444a48095141e019c7b2891512262f145c48c1f140e245c396872f00de01cc64387a10f3e27cc32d86670cbe27dc2d0861f0f1a279c635cb271bc901ce03387471ed501be037807310c619642de816a983f282c1ee89ff183e342a62fc65f0c621a1a613c3dd13fe22e435d4b81842a1b7a5bac66316cb176c5b98c0c960b0c8c09683af071522e63948067141d1e6e010819280e3085435f4067942627ec505806713de01c44f9863f016a02bc3c988a902d624ac25085fd113e22e427543839e96321a038ca0b070601c403389ef13f618fc1ee89ff016a02bc3cd892b113e2fa43c38b0501ba16e42368f6513d613c435f85f906be31da582c39107ba27fc05880af06ca08fc4ed83a50736275c79f89e28f3727ec0338f7c87071e6c1c149df821a39523cdc391012a024c0488e9100ce27bc4fd863f016a02c40578a0b0746275c7ae879b1256227c45f8be91eca27ac2fc89f30b0a324464b80dd08da05a468984ea8f3727ec03389ef0c7e332c3cd89e707d6319a4becc2713ed0e0e505806713de27ec1a9c63f18c101c603389ef13f618fc0498091012a282c4be8e9100e2279c19589e3072e3182038c09501260244505897d1d220d4c4eb806700e201bc1df840d1d6a025404980911d2202cc05880af00de0e441cb89e3065e112c085838302d125f603389ef13f618fc1ee89ff016602bc19189e30f2624ac5f4878707220e6c799435380ce27bc4fd863f06a6277c19189e3073a31821a9c06713de27ec31f83a318c10cd61f8897c820b03a41ca834c81b3123c2e5406794160d4c06c8a03012a024c04883351d22275c4fd87a7122a2f144898b2f17120e8c0828b051426019c62f879513ce0fdc76283db8cce30921a9cb05077a0f744ff8105160a0f6c11988bd01b203d450180b1015e0d4c0b943db960a0ef46358b0487af04041dd8364866b0f744ff833501b233d219ac10518f20f744ff8b05047e0cd42e0836506ce0e44766433587ba27fc5838b04820b03645018ced07ba27fc2478b05160e0f744ff848f0b3a0cd42e585c500420364501806f020a0d4e2fd8f36866b0f744ff848f01b22c1419a86bf19fa17ec4eb8ceb193a0f5c495433581b23cdc50140d986a6))))) (q (q (q (ReplayFast.packedGroup 6 0x40561d5894ca027319c09984c10091404623084c8a01f2bec3a48af4a01b0eec1b14193819a064a805c2af044118960f881e90c4318843bf8624832706d40c94c31862630c2804c585157e2b1c5378ed914ad3bee77d8a40a00f3e24802c3ab06c1400e542858515053fc67f88ab0a0030ee47434e959d2a2be27ffcae90e922b9a7fecb031592198c5714ff39fe62b027fdcadd0cc62b0a68fcd1f15d21a645734ff995962b947708aba9fef2b1c3318ae09feb098c1104ff38cc62b6a7f8c63f15b53fbe29c84989c870f547444e199c86205c20c8e189fdb0b2c59c4dd1864a1e3439087391b5a3b346e84feb83da079c1f44fe983ce034c09f440d80ee01e42064d1b8f16346a7a2c7890b4e3d127f3c23f076e0da2485c01b12153e0e45388411f053f9664b85b10b0e2af27f1c48509d614c42354fe180f63e247c84ced846233b27efc53f1f113f7619088169fb71e14193832900913f661198b5c9faf0ca41938fc29fab17dc73a4f3b84760da26f0c1011e7505de0bb8de09fa70bdc13a4fd19f861b827e7c3f11e7221641e74fcd865a025a7e5c7fd02f53f263168c589b0b17d46c24fc789722c2a7e2c12907193f0e26280489f831b843ae875f00353efe09a8429071d3ece2638429084e3eca7dec4c50dc13eee1d88f8c9f7310841f14f5584d60ec45998f549f6f13cc235490b803200744854fb58852025419183ab084e319c1c54fb380363e927d8c7630ec2319a7d7c75d0ebe319a7d6c81d0f9d3eae2888e629f5333d41f04fa786460eb46a04fa5898a131c00c8048804b007400c801b00493e8e19183ad1f193e861398d910be51f163e280529f3f0c8c1d68be49a5f34bc083807504893e765e28d709f371b6c13980b29f3315742644f9784720d924f1cc050d1525865a08caf13c618fc320863d045a25827cac585194525163a789449f270ecc5ec4f9181fa0d8a7c6c26b07153e2e31a860e9f13102c204807a9e07161c3168c549bbb166c626861f0312142403d4da79e06098c0234d59852e1c82667c23106c132f636d8ddd0dbd2fb624b866f84721b021eac59915963e245f68ac30db61d1c1ea892517123e321eac599197a29bc2cf859d004a3e245618c4117da1b6c3ae801b0f060f5456086f1147a10a461f43d58b323e245618bed0db61d742ce86df09922b241ea8a850b3e19bc0124cbd8b323e245618bed0db61d5c562875d0b3a1b7c264874715962b241ea8a850b3e00942c18319165224e449b8889178a1a4c560866f9832125439486bf1e7208e452b42b18562006a1eac5990b362af44f889b112d61dfc7c5891512262f1444c8b8915963e441f58cbd081e0f543d08be70f461d1c3378ac90f2a1e5c394852d0c761c84562872f0e9e2ce265ecf8b122a22644898b890b3235645608f9107d62f142cf859d004a1e0c3bf8cbd036e2b241f48795042e333a65ecf8b122a2fd444c8913171216646ac8ac11f220fac2cd8da70b3e167401287830efe3e4c1f4819503ce2d7c111821504720e3c52b8cbd14dd3e4e10b82a91a593e462cc8acb0b32166c55e8ac9157e1e0c3bf85830c6234627c7c403080201ea6acc59915963e3c7c58913171224545e287830efe2b246ac83eb07c2103c32687a29ab331f43ca8ac50e521c843ab8d589f1f166456585990b3e167401282b5158a086c7c5891317123e343a387490db62b0a7c6c64d0f3d2fb62cc8f891586167c2ce8025042a099451e86f10dea2b045f68a989f17369c3c34f898b32167c2ce80250dd21bac3718a99147a2b047c2c23317d9369e2cc8f8514de0e5c6d38a569f0b0e442cc859f0b3a00943c18f8514ae0e8451e82631f0d3e161c885990b3e167401287831f0a3e1e21083869f0b0e4410a8c0a9b4f0e441ce8a2107fe369a629c7a117ce314a7becf6d14861bac5734f6d8dc61bc45224f6b95da3c463788a4a80cf019c7884f1780ce3c5a78ec0671e393c660338f189d1f019c7474bd580ce2f526c8c0671b2134b60338d2c9a37019c68d4b3b80ce2cea673c06719cd006e033801a8033019c00c401d80ce0072610c067184136b60338dac9873019c61c4b5f80ce2d7a02bc06700ad0166033805885f7019c17d407b80ce01ea7b2c2cb1da13b3e2c28ecf0f0d3d8e2c4858b16453d763ae84bd0db93d1e56b8ee516053cfe03386510c9e01ea79dc5990bee172279bc3af00253cce16a82489e630ed46f9482d80ce00744164f1b8f121c7a786c5410a86172a782c067047e2f5c35f85411e2d3bee539825515b93b360338f1a8027019c0098e869d8b0b6416b8368934f03f41dc89a69d6718fc6864e978bd617cc2fc81369c4b019c00e8e249667019c1c586df16661b6a745c021003e127473cc0790491398e392871f05ea0ada725c0670036006400e88ca9c4f019c24a8e890d761afc4cd854305ae01ea70fc56308ce144a709c0230a1a0ae2705c133071d34ae1198d2a98f3079c63c4bbd881e2ef26e8c18907cd37062078c0c9b131b8c52f4d85897617aa6b3c74914c132861ce8a4e928f16144a341318262025a5cdc63f0cc632842c28939126e24f444f88bf178a231c64b8c910baa1e4c3cb8ef308fa06ac25787331735156e2ad8e969a2724dc5944d1188260c641bf4d0b8246025a662ccc50f25340640a8a5099fb099c61f4cf9933e) (q (ReplayFast.packedGroup 6 0x410a827c313209d3f262c38fc89b0b16646c24cb5874232d2176c32305d936461398d90a14b109c8524e238a3a388a6aec78b1ab9423e3c5908e9f2f0c9c7cb4e138142384a76bc51d1dad019e16c8066a2c70c4c31f8ea91995284e1de8a128da31e7c3688ecea2c3198c6af4f1b8e6e3c6a8afc0bb20e1451e35d91470d79457612086bca2b732b46f5515988820a528abcf19047e452a8aac29f18dd454e3e18b4a990316446404f1984723c628a8c53f0d75453e6658c1318b545362568beaa2970a54148830304f9452611c8b5ca28f409482dd05b07061c920dac4a10ae2139a083c747190d033606681b5020d45165268deb14692d2e187877b16960d8a8a1c8151519450669b85b0a27b44f41b0513f881e264a89ec0cf020d44ee17b827ca0af415c5774a07864e281a467c019119d44e610a80469983330451e426d86463ed41365049a0922a0a89bcacb0e922b1289acd6714cd44ce7ff8aeea2632ad43a48aba87270e4c531512f822e0e641be512d847a0b6a64fc63f193d406611f9018a25706dc03d5129847641d2893ca8d224b1ba45404b37859a2cda891c1e303da05c2818c3b720614486183844aa1632a0c8588d7914d9392e74883f11c953cde1918f36919f006c00e88cea23f422c57d50c380ea430a4a1c5a7128544760938044a097412c76d47c98f9221c288dc63d0b71446652883a31435445e178821b04f940ee2fd85c49eef166c7bb4da78b42369a7efc5f91bc23f7c243903a9fbf37848878fdf2001369e2d385a91b4d4456051828a98e30e5c63841bd856a08820ddc1bb037a0d8a66bccd72075444e1d884210719444605f80eea21f17ec73a4fdd9c1e3f743d24f1f8e723c7a886c33107cd442e2af8544a2130bcc1f151078626205a882c58514d9398600e8e60a207007c0835101876219567b8865520f143fe54c8663153943f605680a90d1d3dc61968f70a1f712ac6a54341868216d2635ce5918d543d639d90f4a1f3101411d832506c143de72e87caa09b3c6c826801a9f571e240118faaa09b1d6c8264f1f8a123c7a6eec7891bb9243e490863f121d43d62028309055a43ce11d82daa1e3073c3454b3b86622cea877c1d10d15323e03687ab11222c7c2bb8c8e9bbb3cfc6ee4e2580323892874c78921d143b634690eb911615da4dfc649137d43a61f183e10312439275bc88b1d6d439e086814ca1cb0ab403d50e38a561e4a7b0c3f91ec136ae3218daa9ef30b347bc50e18c923b243cb4e238aa23b5a2e8ce2308ae12c427d888310e915562aa85d108b212c286fce6f0e2d42fe1958421217d43760868150a1b712dc02450d99f6a0e2286bca8d0e922a3a86ac83d1275434e0928044a1a303f41b450cf951a1bac51b50cd94a60e5c53550cb94aa0e5c53650c38b36040c86150c987e20c4c1e650c787420e9450b50c59f1e3ee2168c40105a20f827dcc32b1f712a5e54b863f153941065c48bdd1ff63bac8204b87970e1e82861cf3f0b9543062d386230c3e0624282807aa17f0a5c1f050b3925242cc1214fe187723f82416c01910593c6e28787591e3526ce1fb89b2a17b0fdc3cb50bb8b8a172c0808600a173142c00e4c7b80f231ea85bc7b107ce0bcc15c50b597be275a859c2d507c942c651d825514d942be02480450be142b61858f8f05b542ae7c783e4985b30b464b50a994e618fc536508ba1162b7a76ec7891db9429e18683b1089542963c08cfca147045c62e50a184ce0bf284fc58518ad427631f8cc49dbb169c0268edd20b600726aec3311ab9426e3c6862707b21c92847c331211d42665228749148d425e2c28de8a12b01140238391072e0e3448c50938ad215b4370500b8662402c137c26f00354246154807aa11f0ad41f4508d864a0ffc800508b8c7e2ad2805d00b003526de05089b6a11309cc1c35087a0be2aca842d0691591417e82f8af4a10704a46335081822e37aa83fcafb158a2b7c7708ab481a7034c0224bb18b422ec283eca93151218fc541507b83de41ea7fbcff7160141ee0f386209c93392455d4edd8f12143c76e5079808a011c37b50779512198c542507586460eb41b0507383aa05f2838c3d1079e0b8c151506f8dd229da5bdcb7b12ad41b65598aab18ae2a5a835cdd913f141a655f863f1555419e18c8a7aa0cb04644f3506395962aec53f89851461407680e8a68a0c3032c022505f8c7e2b7282ec3b706c9416e38f82f50e4941661cb83a31431415e5458b2914e9415649b89baa0a72a344dd8a76831b063404b4fcd865e3f32828c23b06c1413e1f883d0a09b0ac46a1504b8c3e411c3134ccd9a4a3332136c389070e01141368c66a093104c536504783d6064a732ce651525411653a839714b9410e1568724a0832b143318ade939f1e141998331139d40b6192902ca07f2a446658a62a07b2ae42c28ac8a0770c9c19489cea073293c6b38b28a05f027c8175019875a406281bca85022e286a81acf891fcd401e1919006a0670ebc80c501586464052818cf8906c540be050842ea05b3b341b3502b94ea0e74513502995521ba457b50278e0a0f327e7c3131f9d409629984630931408e7c48366a0432a445318313079d407e475894ea03b400c5428c9b1435371e34c8dc71dd5406e40a8a9496fb2df44af501986460d926b3cd6714bd405e53f839714cd) (ReplayFast.packedGroup 6 0x499625e92638af213aa930c15912c60ef402a8ced090a1504022924d061a3ebc2715035a06a124c583525f95ea2bb43718afea4bb40648ab496382ba0ef402a830d141e284c10a925b1f1208c492e8045090a01542bf896309d549761de8055024a15fc4b1823109d61504186877505260be413e525ba4b20a4c225838504f94966050809d06020a4c04a844aa4af0ef402a8b4909de13b410185391e773e2479d807a92c70ef402a9257024e12ec25b812b008a258c6335257877a015418682931426085492b9253185204941338c67096a4952929c27d01420274929525786520c8c13e809d027d4956022813f0462098c1485253899a4946010813e85c32adc53d8af3158e0b84570524f83da10ba926c123040235da925c77f249312e47f152479a8209ac5994fd1824e3f427d5ca691e72293a019c58d00650cd6548833514c52cde59b8faaa48b39243328acaa4870e743c352418d3e22b2241d1fb0905485e90b8ab6a47f05f4838523d852e46a291dc72d0e5e1f3a484c01d0032006c484523984721af291bc29f079948d6126837ea46708cc1464ca7831e329a3a1c7430ee948c623685b8a45f2bd46658a5ea36f00648db522d870648ae409828ca45305f410583d0a44f086c13a4c7787560c8c63b52259426085413e522394de0e5c52b5219872e48624e1c7cf0f961eb44e181191c7148860be83d0a43f2b743718adaa43b0c8c1d68f04a4370b3415c4edf808200f476f89b0938734743d28119138548661888ecea42f2a9423d8aea8cc300843304e9795021bbc5454661896e3a5a170caff15f21a642c2863f141227244c18aeb23b23acc64f892b063a0c6c45f82e10cca1f6c4f38660a42b0c643554ed596be08f403d46658cca3b52909c04901261b7a907c03d1a2d152631f8585122a244c48e8be9171a018c4638d0f192206947158be30d0e1a242a4920ea0cb161448a8913115a018c34e81a520ca38aa908c1cd1a2d483e0e6814313bd483655986e31561482e56e86e9153947d68f591f49c133824521520995ba2abc54e909f157d481e0a889d4a40b15f43ba503ba07618a2901c6e30f4e289a714c5fb1c5148066108c18a3ff0ed402a9194a1430c0c85050a3959228bc5328a7d0746428a650d0591942285a8fec23d051940ee2b18467194d1f5e1de87d69db7166c81d8edaa3c347845464b6191722d8476b51fb8a52148c34351f995f61a4c57651f7897211aa6eed1c31bb947d655091f38dde2b9a76dc59b0c462fc476d4bab97561aea8b6c69b22d941ce83983d0a3e347ac37486eb0e6e2f5c51c51ef861208ec14a4c998ae232628f6c6e914a547ae37186e9153d47a60808368a3cf1b8c57651e586120a5416b8774a3c70eec78251e194be0fc457a51df816a1ba448351dd8dde41128edc30708960a1c16d4cff840233fa8eccaf915d61cac57f51d78dde1bc451c51d58de229028e9c2690db91016192902d080a0b341f34f8392562f1445f8f831a951d8e3b18f0ea3a313248d751cfa35a119c8d74d2f9a5e25328e6c7630e4d472e26186d8a393027404b8333059d3106620801a998f331c3cf510594de44142ea42cf859e0fa28e3c2f105ea1b6a8e2c5690ada1b624c9cacb14ce29fc4c98a30a3870ab439d8720a3831b5c3ba51bf8ece1aea8dec5670ac632328ddd1af012a0bec36d50d58e1e43543d051b9808e012436f51b7803a006c8cd50b98142027c2d390b90c3d46d652e831114e946ce25c9164a3632ac45608aef1fe606928d7c6df14161b628d6c5670ac61b628d5c6db0ad61b7a8d4c6990e2135b66b687a2a34f008c6fc51a59ea60abc15390c10131468e1568e8f0e49468600a8622a33f016414a5105a20a29ba082c311020944c635f82d70d752ce60748350940b44c4559497f92fe27145028b38a33b25dc4de89fd1671466e02480450be546665328a7d0622299453e8a2f232f0e5465751958606099c1495193891237e2884d10907cd46463958a60a31f04d4633518d8f2e1e5488f872b1fe1462e181829296372c6c35b518998421aea653c629194e188a5f2c32b08562f928c3c23d0d8546163468c031abd30d60968c34893f150424f5183891a1aea351c6a30f2d460669b8c58a2ff15545f549618622161464d88a717ea258259fc63f0cc61e8c59f8c9085c3227c44485b1063a0c6c170517d91721ada78fc31d0f593746192878d056a45f46e887590036063c1f38f1f1d99209e2c28826a2fb1d6c1598dd0a2f71d046a35179864a08e40de517780ea09045af51759d9a1e3403d8189216d36d63a08db49e3b0c947668f1d06c6090407e807a859f0b3c15c47c980a61f24240517383f21a228b8c7a30f3e103c3a38b3aa0cb046c832516f8d9a17526e4c3191b912ece31f8b8d178a2ecc7705153971a2f148a988ac920f006400e801b120d45b62c784ad194545ae183823d142545a6249807a9ab31d1c6ac516781d619042d946118b0e18426dcc74f1b71269e20589a6a1831e348604f8b8b0e3e2a76ec5111db9382e1978e0a85db101c1764ea19bb23a82308c02b0c21323e6ec8c8e92c30e544b045739bb215ca4ffc04113fd399e2578e6684db0eac13650b7864a42da4d3c075134d42b603c90ac9fb3008c7ec516580463ac219ac3130669335e3c18cd69fbf16647ef50438f16))) (q (ReplayFast.packedGroup 6 0x2e2432f879f0e8e018c48a8b8d0036007400c804918ce3f240198921004a17c405885f523bd493600e801b0032010c0498293051e0e441db83b1077a088c7488f0b11d20c446574ded9dd219ac6f643e5913e3f22136c391003a006c00c804301260f9400e801b003237ec1cd8e9104da2462920c58f2481233600e801b00321e8c6068bb90cb6009446485a123350f965d088cc87bf0f943c083dea1f32aec31f8b02a173493441a8ad6824f04ac0938c4100893ebe2f481ef235d1846308879e9f170fac4c04e339c6630240958fae9c171dec1d1834c9a572c2c262826b2356304470591b9065a30ec695918e9e6b0edc7824eab8b0e18b43c38eab0b653c261ea85c69a2f167424785cb00ce1b025e5c3b721f102f62af90b8801b2f145c6858713021e4c2d882cb035614ac3e587b500da1fac43888f91e120034076833f1796345c456400d801a02f435584809e132e342c385b10a56226423d846f0e6a2f2c07680bd017622b43838f8a97972e342d8852b1cd62f2c3d24d2f8cc629fa4a6cf09235a3cd2065c94d019634ba930c5a70b5246e41328cbca4bf42a453e525d804632f292dc4611d61495e55f8585155d251e3318946914b229409f8aaa9a7b34f453e49c7938e2c0a92acacf15ae1cac569499193222af2929c9750b6a4936553847b15d9229609f88a4a44b122425c8b071d61476e36c875d235d101e20383dea3831e4c3cb852122e706847b24c4d8f1a3132828d05100f545a61268c5ca297090403d50db804642be10a8cbc8c6718cc8b95087889e12c2745cc2715ae2b8c3168ab89a2f3abc34f87349797393c18a8735173f1a844564a0b88ce14568d68514913b07bc34044b38f6e21e42c28e2b0baa345c00684b28bcf45ac8b4424985260a44183824889bb3044585842905f5112602a83bd2316048c1868ba11426024c100844900ea0b5c16682d5047a476c89181ed0bf605a40858e8b0bce1b5c26e91e48bcf13ac3b586d888930154091830d077a2e845098265089201ec12485e7227212e424484eb0ede1aea2f3c3bd01e24932224c07700f215fc1248493184247042754123877a015409190af008e462c67685e700f60c345d08a130892024c100816901e62e7c25c9138889315fc932875d0a821dd2180c78308d5011e1de830101ba011c1948bcb06c50b8655c8ac915ae18b444e4047877a0c0406e8055141608c40238ba083671214170801c808f048c1de830101ba35dc10090af1e760154023848503660254170c4b524c506ce023844902460ef418080dd1aee282c14281f5215e3cec02a925d0bf617e45da87bf05ba0be44db8b9f0afe1dd423484670e521ce42a181b305c2361c92f8c270f2624bc4638689243d2f2e18080dd02460ef42218d769417048c1de8d7706d210fc5094301889217e42fd83bd00aa0c042508a0b24ba2f2c5638d4f95861b8c5604bcb97962adc57f8ae11fee18fc4134bcba41a487c2c28bcb114e2e342d990870c7e479a5e5d1b1034a1b8c3318af69417112418083bd00aa03cc0b18bcb1a9e08c41af8049096a00745d08285141609f26a7c30d14250c0618080f3215e0ef402a830d0526284c10a8b9e860342bc6a783010142048c1de8d77061a1efc21d8bb4a15f048c1de80fd040635da77ac3231e09353e0918055077a08040b4809d061a284c3df835f141710a467f47bf877a0154912829286030ef402a87bf01e6006479d83010526282c2bf87750a8213aa5e5c12300aa0ef40b4830124b20d7c50947bf80aa0ef43df8b9f877a01548f7807b077a0154186857f141e13ac24280468893048c1de805502de11243eb80f304022e7c6a787bf1dea42bc5e590af1a9e048c3eb8201235d2f2e5e584ed0a7247bc03d50af82461f5c02a83bd02de03cc2248b9f1a9e08043df8ef5009212e400e88bd1796452c11d90358afe01ea77ac5f1096e42ba6a7c12300aa0ef40b780f3077a0154186857d0526284c2778215096a011a5cfc0551ab6048c3eb820100aa0ef40b780f30d021efc86d8055077a048c3eb82010f7e1a045cf8d4e8f7f08c43df801a9a9f01541de812302de03cc080804716d22c148ab8b4e973f1a042d185ee92c712dc25a86808bcf08ec1838a1288930ef407e815984062d2209fc5870b0a2af2091c12302b20ef402a813f013e04ac094820122ae3bd42248023173d11260ac83bd027e08045a48123025201540f6914b06be2f2209fc12302b20ef402a813f1692495c2f38c67097612d492a801f024a09f422482928bcf056492b8123077a01541808a13052608c41339253024e12dc2f385e9233504fe0918159077a015408080f301fa05546a7906112c613b425a84b718ce465409f4d4f804608c478c87bf0036495425d8b4e92c741842428f8900f60c1c92d412382b20ef402a918b0246319c25e925709de03cc2b08c11181204fa091c3bd00aa33b40ac812303da080404b8b49097203f427784ed0a7205767c4912100f505661de805512c633b40ac809f02ba3e24930926882b301541de8963231605642fc85fb18ce12f49358f891a9e499c1b44d4fa316319c25e9035188a04fc010849d1a9d49ae4b1805524c249928c5c269231549a60918097097215fc275415d82b2258c1de805519da05741b4925918ce048c0f68097089612e4933c2850dbd) (q (ReplayFast.packedGroup 6 0xad488651578ea610543d0510f8c6224c46b850799a86387c39142538d36094a828c59f0b3a3e1404b504b890e139a7e6c5ef1f5e17aa7a3c6bd0d76090424b807a9e870b5c1224f2da38a46ba068c78301a13c367e184c700320ffc212818b0f613c2e3c98b029da72a7432f8aa89d832bbc56d865f159d32164ba863519090c0618083609d2310941f04e61884a0062725cb331f4d16a6518839d14fd169e2d485a7012d35be2f985ed097e180a690c1f11a412326815878681371634464409981361c642a085431ade0edc04c8e2584ca377e1188ddd861a0a326b7c0fb0b3e172a04cc09901361c642a08537012e16748fb8ddd02020d7c02c83b722b134667da8fa68133026c1db836306c203ec1188d19012f025c04c4d19876e026c1b0823106c603ec74387190a82150c29b859d23ee11ac2e28fc30c012c2640381fc8e330edc6aa8f8920a1026e1db8327065246e438c809b091e150473d8f3b02020d5c584409b86520c9c8dc8783076e0c3404d85370a8647dc2e5810106ae467a04dc719160e39ec194832723720edc79d807b020247bc02c84b91879026604d8099003131b65808a2d15aa29ec5488ac70cd616346b789ba93a724544898bc517121e4c7a38ac88e3331b41ab83270f06040c08080fb076e46e458489d300f60c1c14a8059097247dc38c86d896131504243807b00b22c224e9c7630f0614dc4e9846b23ee1b5c02c829098db34643b18f0d18d937761db83632062019c2a085ca9a331e0c2cf859d20ba08c48dc4c6da0621d5c4e94ba38b9a172c2cc860096e72e8c39b8aef16022dcc6004c6795de30063778aa896e71d5c36c84a11c3a09344b88a7f1602303c5b94ba3861a25044b88a7f0eae2c043ba8e1d049a1b64250855d0b022dce2248c0914622b2c1ce81170f0e252c489877b1da525063ab807700f21ce43ba853112821c8c4d1c8131c3925c61358e1c92ab1d7c3ae801892831e2c673492195fe331c5804919a3a60062488cb951375243e542831914dd242e3bf8c0092130ebc6f94907820601ea474c9131712245444c8f2c83470c6c18e87ad09f2068a467c21504e923362c38c9491973b945b98ee8919319ac4a08ee4916b3cfc88740138f021dfc73a8de10a7e004a433c227001624341a581ab1bbd113e3d48e51089e16d2416c86912491b4e1dd8055047e478c78c91570d7e0ca424491b885f73044695826b16160bec0f6838b098a3f3221fc6310eee2f1444c879306f71c1c304428b9e7e412a136c03d007e31744d042258f3e0bac3d140b594fe3bf453740b19e861aea049cb8910d2346201cc647003b1cb43c940198032006c00e8039242602d2024d1fb0b61010e5da88148073009471286eb1059009600c801d003600941db8954804b20b400e801b00323a44012826d072e244c48c8b8911990096748828b0072007400c801b1cc2242c8ef882d0f0e244c5c488c90f3e196c33180250b4246da01cc90b0036007400c804901261d1c01c89090e920dea01cce61105a242c3c38913165e2e244668f0b0622367400e80190036477c36988cb122a2f14464895d087e2fd45f48049116a010c4338039012602c43ce830d1d8202d45d18751051e493468e822312420d2c1fb89a30dc6241c11288ce86f71b7405a40b18e8e20b43c38913165e0dec087837912ba2e2400e801b003222d443380390f462f9c32d80b1016a38647b18ddd12411b4e416878712262cbc188895d171224544298bf5003a006c00c88b500722ca46f5841318da35e43a38d9d17ce2c7c05887ff105602d40e98eeb04b20f4c69f82c3054510fe00e801b003222d443380390f1a1e245d188cb121236e4594428b9d223984416890b0f0e244c5c488cd1e160c4400c801b003a477c4648b2f122a2fd40218c67012623a4145890f0f1a19f4369841311950a2e1de83eb06960d3411180dd051610fc0b448cd9cc2242c00e801b0032233483c490f8036007400c890f12212556021809317411b4e416878712262cbc1bc837b1712245400e801b003222d401c87a1181a2f9c3a38dcd0162031405a86d31159243e730882d12161e1c4898b89121e233620788cc921f242c730882d0f0e244c5978b89122a214c5fa8e91003a006c00c88b5007241e478583110cfa243c4658e4b23362ca42098c33069a02ec4aa490f92e223a41de801d00360064021809307c2243c15c8307059a0a2a8cdc01d003600644658e4b1a7d243e00d801d003241e478589711d22477c464890b21d214642848e61105a007400d8019121e166c3c2490f86221e1c4898b89165e19f448a8bc51b46247446388b510ce00e4490890f06a61e5c39483f70e3e36bc3a38b5292e323a41de80190036007474891df11923984416890b0f0e244c5978b89122a2f1445a886700721e0c187926920f225c47858ba31b46466c33e841924ce46dc0128663190e15243a38db91242377448452699cc2242c207919b8f06007400d8019181a1e8c012865b2335499e474891d118e244c5c48e610036007400c80490072319c32d86810f3e1e8c5dd82eb121e49928efce61105a242c3c38913165e2e2400e801b003200e4302865f177219fc3cf840f05d641e478583110cfa477c488865f123a231c4898b89122a2f143188da324cb38c4931c9df0d11477e41687871226) (ReplayFast.packedGroup 6 0x4a668288e26a52f07b409c52959356025a778c21504853346318865d19a23bc2949cb891a714a46135832f071d4a3e0d583451ec935fe2408d7f0aed4a365af840b10ad4a2e06e80daa1c71e1c48a8bc50c8e438c431528983a207ea943c669250b07443444f3d8cd23cf2006cb8d001a25d2941c31701c60d3a810c1d703ba408242ccf3910b24322940c5f51c4d442e8858130a4ff011493ec17f01b5498626885b0a4b7042c3c25225804648928e4c02324b53f1e2d092608cc3168c3304c35865a30d2484c18b239108861938220916b166c45a4407864a101a2cfc32312110cbe7e380fa8217167419740fb865a042a04bc0fb012d06160c2809682ff05fc04b418b8316025a099c133012d03c6078809681eb03d404b40f381e6025a0c8c191012d033e0678096865f167c04b410b865e025a06bc0d7012d02de05b8096804300840854199804206620cac021032904ee010813a803f007c0ca4137803e04da09cc01f027142561db9094962b015458a527b866633c293ccf4b0f3d49de06e897485fb0acc17e40d581aa04ea110c2390441265e4cb89af012d32fe87c8ae48c2b1e2430a8cbf012d49d626e8d2aa4e718fc62c49ff91523bcc4ff8c9e830f061c04b52719e3203dc1b151cd94661bac52f401ba39a006a145c59b0f121444247828a973316145cc8786a39b0ac48e6526f8b0a2f7a431c58510c50cce1988332a27b01d403c83b7047644f479d4549922615245c48224a4db069c0d78688a4d702645eb5269864a33c2819c101206533163188cc4a4c702240458754a423198c31f8ee111362e3444f8b89118624ac3d182251a621e5c73b89f2a357198c44d8b8d113e2e245ef88c31a1e34e41129262a21713147e650c1a37646ac8e290c0a1a33ecc21486df1e5a43061c28fa0a12b102c225504983e246ea729cadd1ca62b927e1c9550db93c065398d2f9a5e29ba653c78d194d396e2be84ee86530c9c1944deda38a1a026f1c2f704f534de2098e8c939f20b4305480f9f92161c69b432986460ca47e18eb08c331e2c4e743d9803204a42148dca85a3412455d4277813e02743b240db81b6025a10fce5b14b904be2508b9c824b06e478083e3043e0ae2022c12f008902f605e8815146d02f605e8a3f148228cc1d18a151b160e4419584211be628f432e858d024a292c3188277114e378c7714277978a22643cb860b07d605d41ef41259b1610841c88a3307462854195812504ee422461483870032255413891cb212909de1c88d8b14660e8c50a832b084204946f98a3d017a28fc52283d904ee0ad410d82d084ef362c21080bd14660e8c50a839104ee42521ecc2f105660b461c68a47021a29343a48dec84ef291451f832b1be628f413b838d021a04a4526867b0dd2006451c857d096a37b43a387490ade143452340bd94660e8c50a8d8b0722205451b832b084202f4092c125071102f66c58a33102a28dc210839106561e3430c83d91f720f840c4818f12520b4486890c12112203c18582a90032255484a80bd0ee9430635e8f7c85a3108419582d11b5a3084521880f0dc62912407d089070e09c415c43d98c3229045268d8b1466205451b842107220e8c50a832b1be628f4331878d072e0fac2018f8f149648442cd880f07b21e54492892f1712231c643868d0e8e15c422085371842187c0268f7d0d0215a436c444188821dd21ecc72907b214242998a470e561aec52143d98e52166c3c6861f0c4e0134340855f0ada0f642a28723092e426e523872b1485203e51983a3072e29045268d8b102a28dc2108391142a0cac6f98a3d07d6292c908859b1f1e146420086190cc6254c4ec8999101e24e449b88bf178a1e546d1872921361f2c3da880d03f607240e685d71902081c84a85052182122c8858680a1370fac3ca87291366291c284909a901f198c6438c0d044a074420e88650fea203c04781fb0aae343c45f8e98a42328f433189d9133228ec660863f0f2e24ac4929211125d18665208a4d1b1628cc40a8a3708420e441d18a15065637cc51e8663072e27644cc862b149618641f58f8f0f2e193c4958925125e28ec6609211913e22fc5c48bdf118e39ac715822524221a2230cc815146e362c3c68fb90c323412933c48f0d8143466ae8edd2129348e6918a4688c70c9c231485787764342307c3d310ae183a918d23109d5493652b866314cd329608b8399193632946f55213898a3f6a8a4c023229102c609280b1012d46161938329012d03de07b80969fdf136c7f74e4b8ada1a02723c65f23092d96331810d16c9118e3c083250652398c231809690af225c42b43338666025a124c2491c8e3d521d6c26b075a392a124c26b04920eb41918e4a849309ac36f84b90db6255401182489f8b0ed47e2424984d60c341d882490852377402c91a79e6633fa65ed1ab0dbe32f480891a6a273008c00f91390d79478e3ac875b0031477e2d28784926324c43c951b9864a0f9a8dbc77f233f1c842b38724887b1d8421e45a58b4a168c04b517387622f6285cc0ff038a171a7afc587118a230c44f8bc5113242e45a18b6d1ebe1e4c4c0860b13fa45ca8cdc7471811331632f8cc4a32f06e403d40f981f2025a7a9cf8f07c53d2618891969e8b3d147a980969e2f3d2474045418d7e1af42a08f16a2b306ec102510d8f16)))) (q (q (ReplayFast.packedGroup 6 0x1d74607411da56a047425c8cfa823b4ad408e82ef12aa336c00c42ef9cf24aa463991911a7647646a082ef1f6a426c3d3891517ea3a9c3958965151d3a9e95e92b925824b0a69dcc8b1a824ae41778fb5085a24243c686d924aa271c3a391d917171e1c5c58efc98e70eac8ec80fb1a760bbc7da8389081e271c3c38913171231cc3d04e799a7603ec95783b307111eee4aa80950db9047695a8e7901f6128469d8d4125720bbc7da909b257a05041b591d90f0e24544898be917ea2e2403189c7240a30345cc8d0f0bb61754207803d018a1eec0ec811d0b1e0e243f783af0fce1ea48c880ef196939e695a8d4125720bbc7da909b25524af48ec8787122624745f48b89118e271c90286f1257d34ee67d84a11a820bbc7da91d9021a4ae44e392051a7533ee6a082ef1f6a1b643a392b9138e481467d878723b1350625f8c8b1a8204d495d4d418e52350417784bf19161694722805725523ed45bb85f3256e196c95e91d90c7e1e1c48a891d171a231c5da8687232215c407492309a8312fc64585a51a42255436e8095087315f421c877485df1ca41d8826b1eba0cbc6a08f8d03da00644aa82ef232a474c26f87749b4f133c6d387871f6a09ac73c84291f8939e67da8391182d369e4898b891fe61e7a60bc0591741120e3c3839109052e4e1868f2e8ce31c6481881c30cb115862658747138e4af41d88da7117a4b2495c8c8712722fa495487650ac215ac8ec91f30f4e4ad48c88323176a2e4c2198361051213bc33887190bfd19c627784eb092217fa265c8bd07620c3439491d90eea3a9c6d386711db2305c2f980590aba132c14a858121b2008c73c4671a57a4aa42b889c7117a0ec495c91f3240a4ad42bf857d255e00640e486710f4e46441918f890e322f2489e81bb00f519c64e38913123a2fa45c488c71a1e089434392bf0a5a1cac4bf867115e13a9e394830d117a1dd48ec83b11d4e47cc95a8a13141e15f413192af0032048c8d351f3a5724af44e3804f190e1bbc7ff4ea797b23a9c76cc6790cee0062753d2bd0b421ca47538e050be617e43ba91d9256e157474b92ad2322347c8ec83f106261ca431f8ed913f6458c6658f7d1a7a4aa42c185850b0e24bc95c9255118e0c3409688bd25921dd42b886870cb6305c95a91eb23e54b263b2856b0cee17ca963cae70e562bc2656d081195a30ca962c63500191c0e3818608a5871e1c5f492bd123a231c4898b89257e4ac44e352c18cc6271a95fcae90e5a1cbc4fe89771a1e01b43e58891257e15dc2a689c6a57f27f44de8ae90d1a07dc4e38945190d4aee4aa8d9502654ace26284c7026a31040994b9f86362e7a82acb110bdd1c161da87049d832c442f785eb02563cb2588cb110b493a0e2d292a9024e13144fe8977137a0e443828d3d23b241148c280f30402036c0b6818d031617dc92a8e8b15164adc00689c71d82415263ac8e70031049e26284c7024d2eee9548bbb025625546ca86dd04ca44725ddd1d9138e411495481231776196c7608fc70be52eee1868c7525522eec7f892bd256e27f44bb89bd0e5224dc49e800d118e49543438bb10ae21fee4aa87748e0b04b45858f8d098a03ea241c4cf23d62b9c37a8a4315d21cb439789fd12ee26f495e92050426013c32287a30f3e1f2c3d5840f0e9a25147518d3915161fec69e404fa57a24e45f486ef12ee084c3229205127a231c8358ae924761f1c39788bf094a18fc24184cf23d62b9c4de893711de21f442186310a5a4ac47da827f07221ca418687050282013c74181c912aa1dd42b8868d09b2073c0e684a10bae1b743bd824d04d60dfc69e4e838e5e1ed4406806d110e1f2c252894503f61a3474984d512fe17543bb8c811a630a6c637470580b2310c4644213a562481495e8213127224dc49e88bf178a231c377879720d634c4343868909aa25dc165926d0bb61ed40a38e8284274ac47da9205257a1ca43cf874704261a1c2b8825f861a1dd2109d2bd240a1e7c95987a3081e08949588fb50722133c46288c3118e227c45f8be9178a1bbc3cb91eb15d226f44bb89fd15ce1c143808213164e368c7648a8b232204243fd908d1191084e39682cb1f6a09fc4bf923b0f963794768841b1ed2208c64083430672097c10952b1a40a4af43c38913123a2fa45c488c71a1e34c495d8e3125614af695e8adaa57748143c3852d12262e243cf864525624ace3a686ef15d14ac63c38913171208943d1891d118e018c4bf81d103b21a3426a85da92ff4aac574873312fd4aae397872b233948162e7866324093ed61c892ab2562426c95991d9073634f419192bb185225547da8bb521120e1c00c91cb84e2472c8695205a57a3fca7dad2b1213647641cd8d3d25664aec7da92ab064630a44aa87290872481484d86f525692efe2cf8b05177e3a1295ec72b15bd4aee7be91d89ed319cc7b452b9958a1cac56052b3a562426c9599190a56f2ad43958ab0a56b2a8c3958a9ea5670e848ec52b19ed64762957c4270852006286cc32321b14ab67da859ea5574ab495492ab213546468c88a5ca55b292c51792ab874a4762954ca2b0e56289a185c30b00f54a9e32f8910a54b4a940f3801ea54b034c0f38194893714fc24d52a396660e1a6d2c3f71b4a1e52950cbc51ec14a7e1cb83110cf90ac61588132a53b0c3494dc55b0ee9) (q (ReplayFast.packedGroup 6 0x1e0c2e2497f8f9209045ea85c906c6123c8c247c986ca1f241b4487f81de002c8af47f98ece1b6a3e4cd1723091d9631890bc8c4b18ec3e745d1944603a4556456d8dde294a2b0c92b1272366c6dc44cb8c621634887870b1929120e86f8bea84bf03cc869816e843b12dc825414b875e3a1a08ec747198d013e8ec8047823a47ac95e811d009e347c26789c704be1b8c57489bd13fa44cc0a589151236244c48e88ef11c22e2446383db1abe3bac32f8669008e4aa410e82e705c62fac2e88716843b36444bf8d1d0c8a3ada023d2bd138e04743718ae90296244c5c48d5f0cd20f6c5978915178a013c7be825f257236440238373232241148da8d3d1b463b0c955414b809e04743718f7d029608743c343c781ea05ba0fcc4b7090e38a20a5c04f1efa097c95c811d07621e1c1b992032322052c95790d91f3e463a0a5d191255204743718ae90e5e27f40278f7d061a1bac12f92b9138e133c95e8c071b221ca404f80a10a8e15f43ba856d0ace361495b8ff1078e120c0fc80e70996227c3fc897519de16cc2dc92551c5a160c3e492c9021a052a265c11d125624e48c68eeb07d6103c5e44483823a1b8c7f892b715d21cbc4fe89bd138e133c95e8c071b2248ec3e5886f099605240fb8d1d0ac224ac49c84828ac3227c67785b91c5a1202265c4cf1b22301c08e86e315d21cbc4fe87ab111a15dc3e58ff1009e44cc4de89c7257a278c34786691186230468e8bc51712120e8c691571ec90f1e0fa89271dee0814310819b24aa1eac7948e4686e70ec42fc8055186a47fc65585a50402380c6ad801884ef0dcc456425f938e481495e84cf023a013c6038d911efa1b8c1868ae913fa44cc3978d5f126624e449e839117d2231c10e825f07d61e449368ef30d121eac0fa888d089615dc2a392ae84bf013c7be811d0dc6271c95e9133126648145748d5f12722fa410e8937178a0c342e787290f2e4634315863124aa166c12f877504ee392c1e387650ace187c310878d03263ddc00a8560878f47fc45e90a52341097e603811d0dc62ba43978d9113fa4af44e392051abe24dc5e287970c8a1eac3e5863124aa013c7be9133126624e45f4821d127a231c42988bf137a15c42be857f0d1a07d43b584cb255e429c0868f8f0bae176c6d3877b190212bc7519236843b23240239044839b19743188915122624745e28063118e1e5c16588990b1a175c936868921fa22b430581cd01861f2c1e38fca842718ec6d0411da58e013e8ec92bd009e271c3a3821d013e047469e825f0f0e084c7da839d256a1124954425f8392364448a891310fe2f145c4925516521e7c3d08da70cce103c20c8cfb12fe368c8c84213809e271c10e811d1a7a1bbc3c3904509060e447da839d25722eec74186d71bbd013e95e89c7043a04743948b9324aa084c315863f256e166c12f8da7009e4ae433c8d95164a4ad4639929d18ea188212fc09d084a1e340c78cfb0c46464476c825f2571084e5c99255043a04741098787122a244c5e28b890f2e303c1f584250f1a063c67d83e323220ccc12f8d952571084e10e809f023a34f43948fb5073a0c349548775040211242ad8581256a14ec109907b0c4a4ae433c8d9503e631d667b818c9727087404f811d1a7a1ca4318887f0f0e3ed41ce8397061a4aa48c88775089215c42c092b518be14e410986ef11864ae44de897713fa378400692b690ff197c3188913123a2fa45c488c71a1e38c466d421d823a1ca44aa92bd043a495431889c710fe369c63a80191d4e4ae412f821323224ad42be8f5d0eea2e4c22288cf18153a9e63a8bdb003131d64aa8729257a271c43f8da7043a495432f8631023a34f418287750ae2317c4628be90f0e0e447da839d072e09a49549191141e423495a8f5f256d21fe08e8d3d257a087492a89550cbe26ec49e88c712224af43948fb5061a1dd42b88c5e843b047410e8da7009e4ae443f92b518e6255436c84c718e9303e08e8d3d1b4e0c6420992bd0d8a1e1c48a8913178a2cbc7618c0e90ff047410e8da7009e4ae44aa8c0888731dd42be8018809f271c95e8d3d240a30cc12f804f1222464495a8fb5073a048c954421d8e52255408e8d3d043a108c00c854717b64ae47978439256908763c6872912aa047410e919104be4ae42d08d951cf20ccc1f18f8f088215fc2ad853b0c4d097e69e8397138e4af46c89205126621fc3c38915122624745f48bc517122cbc0319293118e343c112826d1bb225fc6dc855715d2352c3998dae843b1e343948955023a34f419283ff16560f840c48e7925723a9c05085471e5e4ad47ae857d04be0872797c9c7240a4af4109804f0c8a336a753c0190d020c1415391a50eea14ec03d4e7992aa36540c88bdb188133ee3c6818f1655336e6c88d9b19f5303e5f387a31b2219a44bf805d164e336c6074da7951e336e3958a8a981f2714629411d823a303c66d8c111f6a271c8ec92b125713646398872d15d135062b485630c3d34ee216890899b734ec66d84c501f635046c892b3071d35068ec8cdb098a03ec69d8135071e09ac84d86f5023934ee7d98cda99f708944bf4cdb8db2303e8ec8c0f2572047466d80fb098a1bd43778b0b1485336e08e91d912aa303c95c81351f7631ce37a909a981f271c2e789550e8e04748ec86ef1b4d047695a811d05df) (ReplayFast.packedGroup 6 0x1ab43e787ad115a163c51081331a81086e5e28f3907e21e5c29681ad059200b46e1885317ea0c4c1d18d970f6a1f4c3258f07100620bc3d3822720e2244c0be8b891b3100965e28f3907e21e5c296862b035a0b24394802d0446370c4298313145a358c570860512b2368c55b87d3105e27bc524820d061a22b410d8a7b07620a54146805904c62dbc57591d9044e31f476e9071016e009210dc1ad005a2f1479c83f10f2e14b41648dc30f6a200c4298337077e34fc063817d03a640847bb42118762380a107c1ad178a3ce416483f10f2e14b40168dc30c7618920d6cbf506260fc41a8802b1a2a370c4298bc51e721e5c29681ad041e1a94108821b0f6a3c1c40187eb058a0e8c4568709079a0f440ea80bb1f1a05f2162cdc3178a0fc43cb8f390a5a2fd418983510056083c35281ad04363c1c1088853160212bc53d88ad08260b12257c3130422370c5e283f10f2e3ce42968bf506a200ac10786a5035a086c7838fad0d8a1ca468a8391095e28b4074839f156e29240578c19182d12be0a0836b178a0fc43cb8f390a5a2fd41898351005606b46e1821b0f5621242578d14858b1c24864421b97ea0c4c1f88351178a1e5c0d68f391a2a214c1628ea507a2075405d821b0c6a2ce40be8801109615945808413095d15965fa831307e20d445e28797035a214c79c82c507a202ec75281d5043618d40be87ff167218fc39782110e5234546e18337074202f41458a250c7e16ac207862b15ca3a2c56f89b91dba25c475180fb20be3cc4733906885170e5c539421b97ea0c4c1f8835110a62f1479c82c507a202ec0ba8ea503aa083c3cb81ad0e52037468a8391066e0a2c1d08397074602f407787e50ffa05f43028b8514e63a2c10d86bd0d7608cc24780fb01b6434c512428b97ea0c4c1f8835110a62f1479c82c507a202ec7528797035a34545808ab708260a2c07787e7109212be4f783a685172f1479c8729041e1cbc57c8c190626214c7528b01082629ec20a8bf507e20d4416283d1017605d40ea821101ba34541c88dc302820e7c02c8a491f3e25c410d82330d764654579848f115a1a7434d80fb1642036c2a38045003108461078bf506260fc41a88bc50f2e06b479c8d151b86214c1df85830b5a02fc10882bf0e5e0b1475283d103aa181c0be88010fd203bc1d1839515f22adc56a8a7b05161852108c0bf0b5a160c0d6862b0a5a037401583910f6a1fac077814107460e541cf8ab714f6292418685cb0b8e123c24b849501f6016414a823d046601ec6b18601030e04cc06d420f97ea0c4c1f88351178a1e5c0d68f390a5a1ca40158d151b86214c02786ff042216b405f87af01de0e8c1ca839f13922c045758a7b149239744b887d315e620bc01283cf209e41c46f2800f041e12bc3028d62895f1d443e587770c9620441ed84af1272237c36a40258f6a200c55b85830c5605d4303817d15aa07243c48edd0c4615948268681004a04cc45e47af978a0fc43cb8f390a5a370c42983130fca1fac3fe87b51cba0b147528aef07a2105c303817c84232fd418983f106a22f143cb81ad1e7214b40158d151b8622b410883a301be27245758eaf21ed084618988ad178a3ce402786ff17ea0fc41a88797035a14b40158d151b86214c19b8dfd15d626f45778f07074241141628ea5017a25c41e88ae701761a7434d87af0f66200c3f5882f04223e364c080ee9bfb2f141f88797035a3ce4296802b1b86214c1898e5d1c9e1ed43e988030fd620bc43f90710c6a37f210dc783021608cc10d8ff49bfb2f147b083f10f2e3ce442983130b5a038c456817d03aa37f2108c415082e08449104dfda19230c46fe82108c772f141f887970c763ce42968dc310a60c4c7c68fca9be337c48644fcb841a22b2590c9c913062c827d6cba915e53e7e18683b105293e363038e0d0416413a106c2c91f5a0832679d1c52091086e14b821b19e60f327bbc39522b626ea6fec08902f9370e5048bc51f3e2f141f88dc313ea2e144fc4dc380c2017403f808100be01f46e1919d1f1a27b45fa8bc507e23ce43cb804f0c563b746fe859b072e18544f04e118dc6275a6fec6b116cd370e7c689ed17ea2f141f883131c2227d45088f390f2e1ca431580091b8637f42cd85cb091e020403f807d00c2017402f8397074627844ea8f7713d203ec7aa8fb49b8703746e14fb58dd2275a7cfc7291e713846708863113f137f66fe8b669f1b2f146658f818c7e27e271fcf5514010836356820c88a7114c71f400d95762c0c31a8a11131627440064e458b4a3912742c323160a3a146f94f5f890e3e042e44f2f935e025a77bcb5d0ece1afc23086d89d6f29fc1cd8a4c9d4f0cfc6774b478f1a063c5a34e838f063d442d24e6d849e0df209bcb2516ee07bc09b4e4786464012026c04d0d02187a714c31f102d380e135828c9bbf422484183889b4f0b540e0807a9a830ec445e83891db24abc6a085f29b432de47404d91892613c20dacc9708da1a1c0da81a49a7b04c493e4d1786661e1267dc3232366461266dc737228d32ae080897e98eb1c8439285670a2510ae1f0842d0856006208ac11502222c82639cf2b0b6109be2d286d90db6131c1374c0f8b0e2ea2603c92b0632104c421837897ab135c3434bbb81ee036a5c9c6a51a6a1b8c5b98af696e30fdc5b88e6c938f))) (q (q (ReplayFast.packedGroup 6 0x1b6c2628e1d0e8e2844594865f13ca27d43c68fc7048d1fa62a589e9010201fc03e806100ba017c36f8fb48f674144744454b941a00143c380ab13b21ad44ea8005014e02a448e8bef118e437405589d90d6a275405480ad13f21a34347854b0cb618c431f89f113ea27b42d088308d6b0c3435a47af847e0d8458b91848d6b0ef450746ad821a31c234dc18500f5152e0a889e1000a029c054854a82a305444f889f908e711cc341c0050d05054605589d9076205444ee8005014e02a4506869b0f0e279448e8bd91d7a2fbc0a9469b800a370c5cb463b8ad24aba0a8c0ab13b2054409189e906461ba471f44738cc628420a8c9d50156276400280a7015205444fe901901ba2fca0a8c9d5000a029c0548473021a2fdc0a8447381562764040807f00fa018402e805f1f463842002ca0d0c7627741cb89e1074627544fc839114220014331847313e227b475e863f13ca0fc434d400593f218ec4ee8a11015202b4346839713c20e8c4ea839101562764040807f00fa018402e805f118a230c46088bf000a2e244f287a30f3e25e475e841d13ae27c443287f50d9a3a62239c65b0cc611ca34dc0a9015a25443cb463b8156276418683910c7627541ce89e10d3628041358d1918863d7402c469b815627641c8863b13aa0e744f0808100fe01f4030805d00be3bd4371919c8c7702ac4ec812313d21a6c7c486ef0c7627f411f88568d3702ac4ec812313d201dc31dc0ab13b21bbc4fe8c2117ad18961978f5487af0f5c118810a8c2b03ec24389c68c0f0cac7c340ab80fa01fc02f808100ba018405589d70dd6282210cc91d118e43f20a9c10d240d02ae02f808100c201fc02e807d1412181c0a989dd141202ac13f86f513d2185410c8df909120ccc4f28009142118560a989dd01561afc5068489066627946fd8dc31229092e24385c482a72824055827f0dea33ec4f440ab80be0204030807f00ba01f4055824b233902ae5048e7d015609fc0a986df0db21d1c4aa875f042a2844467861513e227e43318c0520d5185605480ad026a2ec42d28e4516d635bc4fa89f913da196c31689e2815702ac50445418ece3062055c0ab097e27c40a98a110a8217ec4fc89d50cc637641d28bff0f0d1506713859b021627d411c821513ba1b6c1d08747171502ae4f684bf13e216140a9917b0972128411180ab014e15044ee8241047201ec07b86250f0e246c4898bd11712018c14185d9049a043430a46258722354a30ac4bf13e212e436d874712aa28440bf8efd01b6169c4fa4541897e27c42c284a102a6088c05580a7074237ec48d891317a22e2403182830bb2093408686db0e8e28443d0840f06ee0e3c4f0415394121bc40a989fc848f329c81d8c410321054e504815313ba0e8450686bd0d7e1ca437a89e9092a27b43c38915178a3e043c941539412017c030807d00fe020402e8607048e037405380a90a820e443c3891d17de2d7c0a980fd13a9181e378919c848f283430389d5074a091c1b383eb1ad21ca435e804e8c0f0ee41b242479412091c13f80a701521bc437a89fd13d21cdc67d917b1d761aec35e915d1f1201ec7f089f1091208e407b89d506c60e9474d83ab123a27845f7854b822e0542123c24704961a144fe424b8de22822123c27f1252152c123824b042a01e416b875720f21b722b2c7370a6606c22a5c27f125206c435c85338eae350c3918533095f387c70b43d1890e1722164c6e315ed0b1657b86e315dd086e3758af6841f0c8c793420da30a1c62044c54b0d1102165c98b0081070edc605404d9e7e0132003c337102a021413f8025035a00b46e18853178a0fc41898ae5170a3ce43cb82c90a5a1ed41068803115a020c003800b041641ca042c025178a2c9c5724083978a0fc43cb81ad10a64324618820b0c0e001a012c005035a214c5e283f10f2e020c01290c9041627bc5e28f3907e21e5c29681ad059200b46e187cf13920c4c106863b000e22b2012c1ad005a2f1479c83f10f2e14b41648dc3004a001404187b5109a1fac0a08bf50626104c4f7820d074e0d3445685ad2221020e3228ae0800b00940d6822317ea2f141f883370f2e0014322808513de02f4186828b142608449054005978a3ce41f887970a5a06b4164802d1b86214c18987b50f9e1f4c401881d105e002413f820d115a001410780070016082c1e683d1082e05f2003c1ad178a3ce416483f10f2e14b46e1802d0fa620bc3e7881d0f6a200c4298313045e31f483880c702fa02240ea8df0800b00140418007137208bc5c28c7d247d00965e283f1004a002413f82c504362e144dc820e84372f141f887971d1616ac004827f1e7214b40d682c9005a370c4298bf50626288c56683a31b2e38dc3d387b50f9e086c4898803103a31f425742c5978a3ce439481ad04461af416244af971208bc6cc9228858b18140128bc507e21e5c79c81ad171a013c37f82c51fe21ad4257863f18562892257cbf507e2287c1d18e3704350b165e28f39009e1bfc3028025001209fc1f887970a5a06b4164802d1b86214c5fa83130b560b1482c834d010a1ed43e9820d0fd620bc456887f017e086a162c59b0b562f1479c872907e21e5c315804f1dba1e2437f802500121814186852d035a0b2401682231b860c4c1d880fb051a098c05b821b132a28945138da3044e) (ReplayFast.packedGroup 6 0x1401d8a3b12a64b1451f41ad807e0ee41b180f3024605940d68a4509723ac20d6c6e31485059601f83b906c209048bd8fe0808f139c0b284ea807f048c51a803d07fe28dc18c803f1f12102c6108d46807f048c5258f8907d600fc0238a4682a318fc52040479efa1d5c2bf87390881010675d8f7c807f290c63e869312563df444485831c66330201ec12307723f7c2fd8101211a400451e8365146e0fac16a8f8914960c6445a8491147e17242e6858d0efe042c31585430a6a08e43cb905b1486348c495403b939200ec0238151007a26841cd839d1332048c4ca403d808e00ec4e48219138200f44ca83a50c4a266201ec151064600fc01d89cd007a01047ef9033029626c41f582d5116a26d42c685d913722f0c4534151808e0e4401d89c9043227044ce83a1072e26644d0832f248d011e0a881ad00760bec4d889cd139208644e08ebb008d06b601f8219138200ec0a889b1164a196c17d89bd097e27244e689b91d3e244c5c48915178a35c44da8ed913a21e7c3a391d3106105464dc8e9f075a244a01dc9c9135208644e0803b007e05444ce80990dea26620a8c9cd043227040d6899905be05444e4878705bf06b44cc8219138227241cb83a31342212c4ca426d8406112a0d6c2df1391054648a8913000e2cbc4d2897904d900ee01d89a9108a26f201dc9a90432270401d80410d7a1aec23689b902a225542dd81ad0ae237d426c8bdb10f626c41d6c0630fc106b601f86bb091e1af44be81ad0eea0f54186844500f6090c0ffd18524e105464d48151007e1aec24786bd12fa06b401f85bb0ffe266411e807b03fe11ca0d6c03f0d7a088c4be89cd13923e247c7899d134a06b440a89150f0e1e9c1d645bb84662002239c0f902fe071a0a8c03f0d7616ec2e185bd08e61af44d489d107aa26e479f8151136911ce01f89c9072225fc4ce83a1074626641d6c9c71329054632f89c9043227043c387ff17c205444898999081e26c45978bd71a560eb21eac23d10010bee4e4803f07aa4a044d841518b1a27246dd8be2807f272417d899502a2266410c89c1007e26f423987a70f0e1bbc4ce839d135226841358f5d1a3111ce10c89c1007e26e44de89ad122a244c5e28063108a3b7c4d48ebb138a3acc4e6403f82a226644d68219138211cc4898b2f00c600fc93a8ede88e7272417d899502a226643d38787133a0e441ce89d485f711cc4d68219138205444cc891300c63b7c3fa89a9108a26f459783bd05f600fa422c6ef139100fe01e89d1007e268468889a502a226644228baf075911ce0a88999139211cc4d487870dde271c4de49d59dea26824e3c2191382272442589a1072e267447bc23f2519212e1358c1109ba3f144aa484582a226644e889c9007e00f46888397134a2ebc4ce4473843227040a88999139201543c38123061a2674622847282a3272437a89a90de226f447b827f135a05444ca8787043227048bd803b007a244c48e806317de3b7c0a7884b097e302406e899d0dbe1d7c67d8f8920460d8c1d588ce82a308644e0827f13921bd44d486f1137a21fc4ce88f702a209b44a8832d232603ea0a8c2191382272437889bd0dea26a44d68841108a2f1444a8edf097e05444dc89c722721b7a4e3c9ad0e5231fc4e649519852252e4aa8f9a90ff33ec43f48f793920e6c1d283a1134226544ce88ab864621fe8bd91771fc1212e01d803d1b0120c63788998900326643ffc6f513911fd625f85f91d811f8601e80410bb6198c4e84683876a30d22eec23f076e0c3478c8295051a14847f390750f5e44ec02c81611791148611f840b16bd086610c899d13921ba437586e3135226644de8507847e0edc3d78db51f11086610c89d088e70e5c4d04219939208644d8847307460e5c1d08995134226643748373135111ce10c89b1007e01044dc89cd1d3e245448d8913004a23845c48b2f134a2fac136832b138a33c42d285a122e2197c4da43ad84da267210cc9d1043226d42c6803f007a010433585dd114e22ac5c68bc511c22fac4e289c90dd21bac37189a9133226f439b8bd7183226744d689cd0b1a00f40208635129625d41a28796848f00143188d710f2e182430582cb0a4206847834219939226e44e88041007a198c2ed8895123a1b8c4de803f115623845f589c50e6e3c6c37486eb135226645eb899d0f0e1e9c1c88397132a268402a830d255e3e7c8ff8019040204a467f8d7722f6369a0a9c31b1e3d02b600280631c5604645c4926f0f4608941ba87e081570c8c1d640a9a49a296a053c2b5055a062c0c0850700f502065948f010f3d01fe66583f1125620e459c407d9e024412030c6bf08c22d7202fc6471b7900a6002802911ee014a02ecd731b1d001650489f9048e02ac4ec805f00c201f403f808100ba02b48ce86e31402099437789e9000a029c054847313e2169425f87870d06247432d8bef0bd617cc2fc815282a3169471940ad93f22844506821908e627b44f883d5015a4a044f440ad88e627c4123824d02a22784002808100fe01f403080a900ba02b402f87870d06244c48e865b0cbe2cbc46389f50d1e18ac64e89e5189a063c73c8fb48fd317d424a905113350866002863f04321e1a2a5d1390b49091e4fc847313e2152c4f4815113c2001405589d90f0e1a0c489865b17121fa43748a01098e)) (q (ReplayFast.packedGroup 6 0xd841b1823902aa08540b28f7d097e3f020b2c5f9025617c40adc4bf1ef905562d2821502b605540f8844b0eda30247be415b8bca168c2fc8161169d055633f90931ef9054600683b902a21e0c2d28361046a3f820a8c03d001a17e40aa816502a2080433f815b1ab505460aa800d0bf217bc0b28155001a00f47ef86530bf2048c1dc812b0cfe356c2af815709ce0da40d6807b02a2071c78c848901a506b61dc8ef906d200f4091807505a63b1416692a5089606b41f3902e82cb055400685f90bd50556006803d0bf2048c1dc84bf096e12ec0b282af040601ec2f68155223a08d41b442af87720b820b2c3b90cfe17a410081f102da112c07e830a82a331a4122403d801a17e40b282af1f120eb41e785a102a200f41dc83d100320f5418785ef021a0c14225840f19b10f561dc82af1f1200342d081231c660f548bb8f7c87ab3e4403d43d18b4217e433b85ea879f04ac33c85f0875b00342fc8123077212fc25b82e185c203cc88e816c855f00342d08e33024645ec7be40c1800a00ec4298319165226ec2098deb1d8619f42ac8dcd011e0314060882f115a34fc1e982c31ce1059600681230772059425f84b7055e03cc170cf191ef90abe00684b7230a0ee4221836282cb05942d085f9055e15fc277815b82b617ba157c2030b4217e47ef83b91f12196403d82af06d23be411a85ef02b631e488e8d4509d90abe2d085f902aa17ba0b2c2010b420b841578ed9003215f40b242af8f1a0c941ff83b90846442479282a705660abc8ba8363032205847f142e18f1a0c941ff84b70976006421191091e4a0abc0c841658bf217c40ad84ee82a707c448540ed87de2902020c0f306c5003600680410bf622d420481648083001401d800d02a200f409183b90282133c0208787122a244c48e8b8d17122cbc46383cf05c2421488f8d3901da3b0c9208153155e2ae433189330c8a190c3a6894513be43b20a9c00500762e245978ec31a72018c767926f0b0a2f4c35086990f6e1f6c43c84450f5903b688f908500c62e243bd8bdf02a62abc0768ae282a71dec3318c0d06ea175a076c00500760c7418d877b1a72050419b8bd30c7e19240a9841906ea347458f85d90fca03b42274153800a00ec18e877b0246050419b87a10e9e251472987e510fe03b40a985b485c31e1c48e88c7122624545e28be905c20eb418c83d107d60ffc3cb8a92879f1e1c48e88c7122a2f145f48913099e0f541f58f8907fe14241e782e10f2e0eb418c8a92879f1e1c48a88530c5641f418c841312220f3c32d81750c410f563c48787123a231c4898b8917d2133c1ea845515562abc170866318661e8c83e840f064a2d1c8b890e907c63d140c88963090a250a22ac4cf07aa0f4422a80dd06c60da41928327230a2cdc39b8f4288ab42143c3891324de2e2469c8915171a2f4c2c28063099e16d4236852908aa0c3c18c907d168e13640d8815289b30b7420c822500321e8432d850f0e8e2d6c7a24153800a00ec18e831b0fb62c7c0a9844f08ea46c222ac00500761e1c489926f171234e448a8b8d17a616140318b2f1d863b3c2298d1d0f6e2c7c43588790902395c34884458232373a1eac787123a231c5f489130c560b841e8c787122a2e345a583ad807600143c38913165e2e2448a8bc5171a19f476183ad157e2b8c4b9926f21c61e5c3c990e11fd90eb6002803b0f0e244c5c48b2f1d8619f448e88c7122a38c468e87db163e21ac3f883ad12d628f4564835307a2162c728811f1cd90f465c685b10d56114c2958480875b001401d878712262e245978ec30cfa24744638e311a3a21ac48a8b8d1d9e3bcc2c28bd3192e198c22a8525015a1202170cb8915562abc55c92930cc60d92020c141099e00145658abb15ca262c65f8b030f0e218c48a8913123a2e345e28063118e1e5c78590e1248a0b2c29587ab1b8a2234044400d82a200f40a08d8700820b8456c800d172d0b860a0803b114a361c7458787122a244c48e8be911322e2446387a3044a106c1d68ad715922ae45718df717be3c0c170819f13bd0eb6002803b06ca2abc566897325890d9601d82251a1e4992020c151007a048c1dc85fb02024234020816506ca0fac7c484910b9217343bf862b0a8614d48bd905b05aa34d44dd8a93009e35a216fc5fb02c90b5649b8bc50f2e3daa10cc00517a608620d0c3cd07a606840e942199d923d920b2c041200105460918151146900f601e839b0246054637886eb14ea21fc53b403fa30a1e0c2fd803e807b048c01e8a4102a217ec2fc8a3b1982292c187863f035a33ec3948a451efa059464a4151824600f45208a3502a229320d6d18519f6355c7be41658d321cdc52341518246010451d918502a224dc5e28cfb1efa122435d872918fe292a0a8c325146e30cc4dd8a3d0cb6335a020d1850f0600fe08083d0807b048c52581ad0246059401f8a35007a0b5410c88a7126e010416f8a3e8083048c51d815100810b7e09183b905be28f452682fb9dd20dbc77242df897e228436f40418246290c16a8a4d00821e4c49282df0b4238ca16fc03b1476254c51e8cc11ed202b43318a408083290c51d804f0d5e1a9c0208dd1198228dc18c914084330b540918a43147628d40a08bc504320b7c3c9804f1d7637446609215146d0b7e0a88a3a85ab048c7b68a428433) (ReplayFast.packedGroup 6 0xc343ab89411ad608321bdc91511322f143188d7106f6073269ec6e914f5348e3718a74907746144cb4111862e044406f883a9a3b29dc2ee89e68f4b231449589391a1e1a1c3c987970f4a149c4134d1595fe29f49218a2e99d32f1444c8f588c7333a431c863512ce1362674c96f155a191c26c4ce1802a0f7a66ec8ef17ea2ab456a80e90dde2b3c1d187770ef616242c58e0b1b2e0d3c1fb8ce1171a3372670c22312de11b423b86c309d201b439487370bde221c569820b0e221c542a98ed699bb2ab40748e8b0b71336611f8f050d7e461424480591d5932ae1888e3885230a448ff8018994f2474463891317124a1a3b8c771089532964598899113e2fa44618eaa991f17d47214c8187b61d345784b6f847a2dba63cc59925010076321801c98d708943de4c698f16468a629cda11dc93136010911c84f708ac7a4427984f209ec6f182f9167516de017802b0b6d30d632f8b8910d21e8c11283db0c1607543de4b6d8f52330a0cfc939113e161c0cf85b116da14ac41349fd9d6227f436f4c318d5624da3d7c7af160e124c7c44c2b87ea1eb260bc65f19ba26ea4b0cca512c1184645388bf171a24e464b85b308ea18424e4c939139224f231bc18b07c5067e49b88991272227c31b85b3033e182a602cab91d162d0a5b2c40f16c92ffe43184548a9b15342dd90ea85e30bc49134327864e3d425fbc74122a12fce03d8f8903863be25f1c82b0bc92f8607180eb13852f462ad872297870ee48f44b15898235321e3c0f5223a05ba0acc0ff077a056213ec27d222e1d6c39041e7897a396a0efc1df03ce05c21dac12916290a4602a83b5178601ec0b584870522098c86983c685230a441698292978712442bc84f09393227c45f89c8976317a41c94b9b864a3b2a5c9d0af0d792e2e30586339132229a035c06b017218ca5bbcc09164a2ddc3ae8fae96bf07842254b5d8cb618846c34b4f83e233a216ac32d05a92d1e07d81331e45283650684fc9673220422a4b3783aa182a59ac10b0b951fb62cc87ec96471664664414b8646052a590c0970b8d2c7e0808cab1f2e042a393c7610e4d2c5e050809d23a128461af85ca941f172c24b8f8887af1e0c1eb4a0d91061792504c4c51bb52806500810a93d7125c4f54a0184ca49724fec76722711d0e03a874305a62d7a4bfc59902020ebc2fb897e93f3452c80349f580ce172a4f9cbdb12aa34a400c49f181fe071a4f7c1ef16a127b65298f391501177e82885de93d71d0436149e98462020a325c1af0c95279e37188c893cb318c4ef49e195f229841cb8a7893bf013c3c949dd95fe31f457549d9888a1e8a4eac7810efe34f24e8c793164e0e4e397872d08a90bce6c58a49072629ea110c4c7098a0bcc04b8221086308e435f42f3898e131417991bb0f021dfc09881e901b50bce3c082390861088604b85c1044207b40f88d648443006404a82f30441273611c8e409393231c0da425b872a0c4449c8937127a210c5e288c712ba1d943cb85730832367412d87cc85570aac03d4365918a0d924e3cf790e4127162f785c286b70d7c1ad8294934b22cc49589390c1618244dd89a4938717a422a40ad8b76115201dc03b015900160028b209383001478349bd800a37124dcc03b000a4b1208ac03b000a045201ac03b000a00d22b0c03b000a15824dac005251d1ef601d80050f7926c601d91aa935b0014908444f8076113a0d1c0050076068a433c00510cd08a6002803b0451184601d80050c2112ce01d8005096526a601d80051669269600291c093430014832499d807600144e14999800a48ea4b0c00512c12656002920e92c700ec6404945807637524a1c03b1fb9242e002803b18d522d60028ed0914300ec647488d800a00ec6294177807600140bb487b80763aba431c03b000a2512422c03b000a3862418c0051735209e0028f64900300147b147ff8076001467047e1807638323edc00513e515ce01d85728fa700ec00289ea8fa300144f347cf800a38f23e5c03b1ca11ee601d8e0e8f6f001401d8e3a8f6b00ec0028ea28e7b00ec002873c8f5b001401d8de48c97001432547ab807600146d747a98076277a3d2c03b1d411db601d80051b99004601d80108be300ec3d445ef80761eb22f4c03b0f49179601d8005163d170e01d80050fb516ee002803b1a39168e01d80050f6d156601d80050fa1023e01d8005011d14c600287b48a4b00143e9406d800a01b2274c0050f9d136600287aa88ab00143e544458076375a128c00504a10fbe002803b1b710f560028b2287a322fc87d86e5144d0f3e6108f46875b3da43dc8e76861712ac413430187fe3a42170d1d71c110b561c59297070d0abe2c6866b194908d68338a9082b7414c57b415796022a445798aeb14f61a446e44155951a1b8c54541519e42418201ec3ff1eb500360a88f89024600347ef803d22f60fac74585f91efa12fc60482d50e8e255409585f10cb61e7c69a4151801a0ee40ad8151096e0aba0a8c3b902b60da40aa8151001a17e42f78157046a0abe8c28360846b121427485310601056e0a880790246056c8bd824480834614020415b82aa003401e8123047208540ad8f7d0bf212fc2f79093025619fa0d6c201025605b20adc23902aa00342fc812302b617aa0b2c42307bd055601e800d1fbe048c1dc87830b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2656a8a9b00b21bd43778a3f159e0edc1868cb691ef2b540068a9b0dea1bbc51f88f7159d0ed61da84bf160d0ed658384c515360ed45848a3e876b46141db8f05076a2b526adc6f5147d1fe65388d8f0ff22c1c139c3ab098e131413882731f4a011486c47f9960e363c5388ad5191609ac13985a5147e1bd43788a9b159e1fe46ad8d211769363e53883231ac63efc9578b07098e3f0a583cad515a21b8c3758b07159d358e1d58323070d2cee2d282b5236d15461758550865b363c2078b3b065a2b4456a8ad91ac60ad456b81bf12262e243d087470e421cdc5e74d639ac62a1a6c7c32d15a22b545e78b3b0046358c5438d5d211e06dc7478c75092e06c26b1cad715aa041c5cb80071ac6296259dcb3b1ac70cb45688ad518da1b8c8f88a3f1f0a2b3a59dcad7020e2b543c58a8715b229640128b96865b1b1437f802315aa2b64196840f15ae041c3c3891317121e843d187471b0e193493d8a871b1629c47d98c8c865b2b641968a7115ae1b1437f8d8b150e1d5c59d432d95b2363c1968c3b04e20e1c56b8d93150e2cec15a8d629b270e4456a8787122a001c1d58a589b1f2b5436286ff0f021e2c56b8a87020e1e1c6c5891514e2001c1388a5907560e1a6c5c3190826041c56a8acd12221e1c334891317122cbc6b9cec31119358e7f58fb09a0f07640ee8e2a8497042c1258b2099bb0ecc1958dde98eb439463a469b86223b0a2a8c2e30aa1029e15982ad014e00642818e130d352ce615982ad0f162b540e4929f003229c42818e130d364312389ccb50f71154638887130d3e147c2a88b3909f506fe08381be98fb108c7304c77957a29c451189911b2531b656a86f50dd61bc454d8ad1009a2b3a613c18500cd304639884d8961f03347dc4b078bba28fa2a0c5a515aa0eac5038540914b2b54083878717d225bc5668e8b0f491f0e56a8a3f160e2b5408389d30f0e24545e288a518221f0c61348a58b06229495685f909762c3a613cad5020e274c5568787122a2e346088c770b65304661389d395aa28fc4e98b06979f1b8c56749d387560c8c6aa89d322f627e2599c3ab06464abc225915903c24362584c6f515a92c1e37a8a9a93eb042c5e78b20870b1bbc54d410795aa0e1451f81070a81274e51f8ad50a831bc4567410795aa0e1451f83a51446041c51f854115a90e160838ad5070a2b3c4e98a71073a23dc51149d3820e0e1490e8ace870b041c1c88ad50dde1b8c54d8ad113a629c41918fa7070a3e8a4e9cad5073a048c5114769912202221dac6ef159d0a4649390a6820f2b5452c83a1072e0e8c51f8a23020e29c43b481598bf605641da85fb05210ed610083b48ed329c43b4884b15a11da656a86d38dd22a6a083cad50746288c1cb8a71074228fc0838ad50e0a2b4437483731535041e56a839714e20e8451f8abd159a1b4c5688979150e001c49b8c11020e2b62369c8a5155a3a2c5668abd0da622fc31c86c91b0e1752369c92b12721e5c1a283391922226c40b86c7190e2b6231cc89f11120cec64845d19dea1b4a2a0c6f50dd62a6c43f8ad089cb06ac45a4377800e2e5a1a4c34b18fa0c445698a7115aa1bc43718a3f12e22b4209fc5ab067a0d246138915000e2a1c56a8bc51ec22fd45c685ab12de1e4c71a813f0b6616e475c85890a563b1c2748a2310de3374240433194e20ddc48a8007150e2fd45c685ab25060cc43c8813f1d8e1744677834e827f2b5448a8bc51ec22e34489896f157a04fc7f290e3192213a419f881708a60e0634e85ee866324545e285ab06610dde48a8bc50b560fdc198cc270f2d0536568891517ea2f141888da506620964126896f15aa2b643758a3f12262e24597929f062224545e28f61123a2fbc2d586e90d9e1b2c54d87a1102e1ad41bb88010f721744511814d07b62c22198c96f15aa2b644898b89165e0c44761929f122a2f147b08b8d18ba0cc41ed8acc866316ac2dd85e50ab2115431c87f321c61e4c71a852b1a0e047a0dfc78715a906f63c3891317be438c056417f877a03c40b440d5866206f2026cc190e6e0132033cd5307bd01360338c19070230845998e27092a2c1c4be8f850bf64a0489887290f0a239c272832f0ff212f425c8a0b01aa03e40bf8333009a177c31581bf0cf631b40f98ca10f0e103c4e9406798320e046108067166612544be8f852262354c47387f90a82139425c80f90bbe19443c744e58702125435f8c190db21b7c3b484e48a831e043c6854123ee03e40c280db03da0f7a3fcc955016515068d6851680cf070403385de8703125435f8381042a150227ac65b1b0e1e3479f8eda87030e0459992811c4e17ec24a8df919f6306461081030b9606e486187372262354c912878501b61e3c09e8425080d0e0624a8381064613d21c0cc190e6e30845998495226227d43c287f91bf2040c86185cb0f1e06e46a98407070210b44aa86da9aa7471c15c47f9983209c43fc4b33a0a2125489886bf1aa63bc42a0c5410db527d6951849522621afc60c826b04e23bc40858cc91c4e17ec02b89f50206025c924807a93eb27d477c4385870a2cca6adc4bf0b4a04d40998489239e11aa6a9c4950862042a66cc3b719b135363ab87749643042c5904d47923a231c6538e310f7935165f48ca706c9350e3948c210f2635c47d580ff040618ac7898a709a83) (q (ReplayFast.packedGroup 6 0x405c5804b079ed62bfa56ccd3516012b5e2308fee817b02f452446218c42041a314c629020d2b5660c84950bf641444cd8c2095a70c143ba4ad194fa42a43c940cf819e036a4f7d11d13dd279e4f387871a3a0e745144acf80f603dc811903104892b3607d918514f6298c012c9bb004a24da147c28f077a0162021c8bd084e010a55ec22513292ab64bb86e312f52a6e532863114b5146e3988f9d221e230c28d8686950f367c2c680c31706224c44b860a8937042c04b8b2109361722538c6ef14d520b6416879694b3163464a49db8bee03fc4ed40cf819e1e1251fcbc513bd288e29c84e30b0127de18b83088c6f0ccc31b40a78e42029c38f49ef81e2036a481c5a3120509ce37186e914ba09cc52949d5a30a335c25b89ef16d5274e45f87a4932f0d5c797499192721584643496f842e486a0b1c16322b124065f182a0914b334c55f486581f2275242dc5a524f51fe67ce89368cf70bc47e983de8a832d8435b44f781de0d42184c4f909ee270a16dc30905b512be191838b19123c8a1c2c4d91e510d267bd8d8281832f9c18c80c100161db2151c5f50c2d09ce2fd8616837f0a8c0d040118022201209fd1fb08fd04ee18b85ee820f2b6456b813b15a609cc52c8ad5020e04fc56881bf0f0e24540038a8712262cbc5c483490e9e089434d87a11b0e29c42078ec712f20cac51f86f1159e27cc61c8135187624242d2818b01b635946b785c11bf10d265668ad715aa041c09f8ad10f0e24545e2827314b204ec6d1896f15a600744d9806d112213640038a87123a231c4898b89065a022c3348d9b03a229c434689791ab615da196c8f70cce179209dc27314b22b5c56a8107027e2b440df8787122a001c543891d118e244c5c48bc5159a25bc37f878b15b2368c3ab867b06921e541f583f70a4a1364480832d1b5a1f142578b5705660e142f287ab111a1f6c2a38bf90282103c1b58541003207d40c081f31b2a04ea1c2c13f15a22b5c56a81070f0e0cb439b8385159d12be09f8ad1065a1ce425747c58cd2498c3cf432d92de19ec5668ad715aa041c09f8ad1037e1e1c48a8bc504e629640038a871b462b641a4879507ee13641f587f91d160cb43ab878b0dfe24744638913165e2e2400b871f0e42029c59c8fb914e20c4476185e5111a151c5fc840f13ee15040fa81f308ce04348b486e086931fe4745832d04e6296456b8ad5020e04fc5688787122a001c54387570f16470c5e287290e3e0d2472e8acf009a156c3e2434984e6296456b8ad5020e04fc56881bf0f0e24540038a8715b21e2c3ab87290e3e244c5c48b2f0ff23a2c19687211672029c00b8791159a19ec5e28da30dfe24744638bf512de13a429284d91382208c432885b0bca22342a38bf9081e10744fb81f5069207cc1158227021a097462e485b95ae2b54083813f15a21e1c1c2cad912262e241128d871d760e123fcc67b027e2b441398a5915ae2b540838787122a001c5438757159a2f146d18ad90f1624744638913165e2e244b78ca70f261e5c718872905960fac38f872109b20ad42f280a71f721a6c538467b827e2b441398a5915ae2b540838787122a001c54387570f162f1456685190c861e4c394871f1c3e1b620dfcad9114a216c0f8865b15ae04fc568827314b219ec0df8a87000e002449b8d2b137629c20dfc67b10b6072432d8ad704e62964566896f0ff22b4c0df88f7922a244c5e28b8907de1e7a3fcc8a5027e2b4442d81f103d609cc39b908f0f161fe43ab8ebb0e3e409494e90b30d852296567885b03de07c404f865b15ae04fc568827314b22b3456a896f0de21bbc51f8a9b252211245388a230f4e244c5f48b8915b219ec3cf8ebb0ac22b4a42dc67f027e471456846d3937a1a322a0cd5d06660f8c1f0818b056627da1eac4c70db104fe56b8ad5179e04fc55683d5037e244c5c48ad50a821b4a404c2e70f791fe63c5832d0e6e06c42478497066631d40c28f528f8b1af43ba830d04851f0e94d871e8a832b6424a81b110122b4c6c38d5e87ab06fc315813f155a2b5448a8bc50f261ca43718acf18321b4a104c209045d0cc61128d46829b0f544b187c516fd04fe56a8acd04e629640838787122a18fc5e286c50f261e5c1fb814d066204fc538433195aa041c3c386c504e629640a6833084e709cc583447b821e21121fdc4191e9d09d6165885b111623d41fd80690356069c13a8734876b0ffc192836706c60edc12242758b7211ec0444273876a2b4c3628ad715aa041c139878712262e24538833715b2362c54383250f1609d46c388a522e2265a13ac3b515a609cc5388ad715b21b146c58a870f160c9456a81070f0e24545e282750e521e4c745832d132d09d675d878b0eae005c390871f056a4a7413a8f0d0dc109ce5838ad906d62b5c1da8ad3066e25c451f89d30f86229432d8d871d76363c2a0860304e617aa1dacb0715aa0ed455e8337159a2b5c083878712262e243fc8ad91b0e3034452840f1f4e274a3fcc3b5160e23dc4c88ad515ae041c3c3891300c62cbc5c48abd159a2b646c38c0d126635ec1268c768f5f1cbc1f98d68876b1fe41b583b5159a2b545838ad7020e1e1c48a8bc50f5e28fc63686f1155a2b3c63f87290dbe44e475847af8ff20dac47b8b090dfe2c1c56b8ad5020e1e1c48a8bc5076e1ebc4ef8b771d15) (ReplayFast.packedGroup 6 0x1e3453183110c67341453d42cd81ce0c3c68e8aeb0e5218cc3278703211a1e3453182cd062229ea381ca91046a3cdc1898a628c67039c1878d1d15d61ca43198a91046a0c4c1d98a1114c518ce31580e70ef634745758af913061ca48468a6306220c5418b8a7b1d8e2b1c7fb8aff0e5e0c2660c8703154a0e4c18485e90c1218cc25242a98c9e194403d8241215a0aa48169267012d039e3bf80e7046a20b43c6859b13a520b657c8d1d15d6039c53d877f15fe2b84318872d0e5e0c44531831d06360c643bd89830e522c0432f8f4703360c24413882d0c111dfe68e80e714f60c4411a877b15d62b844c18729156e2bfc31f877f0f1a2c0432f87a5113e31ca3bfc0e714f608d468e8aeb13a62adc5708aff0c7e28b43bf8ab715c22bfc31f831114c60ffc516877b061e2fb47418367158e3fdc6c3898502ea2e2a5f6cab715c22bfc31f877b130603742d9889f16022d2e32f87a48eff16843bf8b0093a70c3c3c2477f86222b844c18ac71fee274c4c240e7861e347457580e70efe0eac5a5862b17da33e46644bed875635545fb89f896970eac57f830f0e522d2c6648cf91aaa042c5f689f899f30cdc57f8a2d15c2260c55b8a070b4a2b1c7fb8b0117661e944618cf898d715fc6c84b2387562c8a5a5c3ab15c218c431f8ab70b362c8e6aa89f9092e171460c8b230c011dfe0738aff15c2298c1898a910efe18c431f8d9c8eff2d2c531831315222c0421080e715fe0dac516877b15c22be43bf8c6b18b2367655b8d938b363412635c31315221de41878ae11306226c5c6889f171223b4461892b1e7a1e5c1f783eb0f3e0f8432d8ff7052e168438b8bb189e6187a5a5ca6306262a44580842101ce2bfc516877b061e34745758ae115f2260c394862b16962adc939889b171a227c5c488c3125638c479e87971ec20fac1c98fb907c216ec0dc82dd0cb225bc29fc53f0d852d2e3158a6306262a441b58a2d061e2b84394877f059b108432786511f1e431403d83e1059a0aa493381908eff2c0418b831506262bfc397877b13062d2a073caf915fe1cbc1b58a2d0ef62b844c180e70c561dfc5318313062a0c5c548878d16022d2e32f87030612182444c88c3126e3cf47188c6b0f451dfe073830f1a3a2bac39483ab0efe28466aa8f468eff31ec237cbf717e5039e57f8a2d0ef634745758ae115f2260c6c98a6316960fac1ff84091f12102c548917b06420c7c552877f156e18fc3cb892b113e16cc2d880e708de2ec23bfc77f092e28446964d9395f22bfc3978a2d0ef62b844c18313062a0c5c548878d160218c432f87030612182444c8897118624dc497879f1e7a0fba381caff0ef6084c1fc8925124221a43814d8f92fa3c825a5cd1d15d60c3c1d583610472083c57f8af913061ca46c78a9106420c7c5a5819b01ee0e4c22685e896972c0418783ab06c208e45eb820f066e1dfc57089831e8e2adc790863f1696418444f8389095e1e9421490c11fed363e10783ab17b20bb4830918313f1362e32d8d6e9b0f46e4884896e9b072f9c2f24d7f813a25bc7484d7b95c2197c2c38de88537218c3d042578d260a6c11382570fb9359633c86770031356e14f82590fa934d6086812d1caa2b1a68ec6a523b133f630f9047020d33a63728af299bb226466e84f90c11337644c88ad1bee0c7c0bb4cd781c200ba645cac915fe2e6455c4c69897e322c7224b81897e2e048ef42f585ea0af2615c6350b0e33a2602c1190be12f860f5801886f7163448a837b0e5a3e725c9c33707462f3c0038a2e83c7161c754898082a7078c0f687d702a6027c5c98be1050e0a248914be19dee1af25c9c6df0db640448df4047890a15fc023496184e24a8a17bcb0505ee167a0d1c31903451846335861090cf16144334003862a000a2a4c6630a911e3e2c39252807f17d401f412580ea0492053c5d1014d195e03a8c688c0b181432b467f8c0a1e3a329c6050cfd06663028198803f181400f41958c0a0652313c6050ca5145e30285168a27181428941978c0a065a083c627020d187e30f81068c47188c083418d831a041a0c8c191020d061e0c381068a17142c083464f8c9e041a328c651020d186e30d81068307060c08341898312041a0c7c18f020d187630e81068a0b141408346798cf2041a287c50f020d19de33b81068a03140408345118a22041a284c509020d169e2d381068b431684083459b8b36041a3c6c78d020d1e263c4810683471dec0d1451b8c86146a308c58d0c21219e33189608007000c433469b872e1a6a567c0231725242e6d5890a93ab4614567403f807e275243fc605180916761f98c2a80ff0c4c03f43bb877621fa1ecc59d1ebd07161d983d8824b071409240138bee004a464c8c915d52ab68518afe93df16944f749b5955a260a053c78b014d148e2918d7e805700ac5f049a981f649fa08ac3af1d0900060008114887f00ac4da42298cbe10fa016c02d045105761db815c805f00bc4d4440580f210124a2c02f1289109e2138cfc991f173c6474cb7a55e3372500c59914010c06192830088570cac215421d8bea0872644c3ab21b131de1db8f3a968718b45a14c758f16470a2e8c78b1ee90a8e2cc82a287770eec2e8473f8e7e4572636d20b15c12f8e9118ac6979f44645484b83a19a2a9259cd04515d52c868658ab69613))) (q (ReplayFast.packedGroup 6 0xa045488a4915f22bcc74a800f156e02c468e8ae1005a0dac195804700a2161c3c685830f09014634c8de91112196c32f86690cce23c449c878d0b423bac3de82e30dda1c5c2798b630c3e18ac8a04047958e3fdc84b402d9a3a2bac1408a9115e629243768aa5142229ec05880470832106c2078255001e2adc57c8ae11306067c5318aff0c7e00b402880eb07f21a8a028c72d0e5e0e4c4cc85250b761f1c419866707b6014417f8de912721cf44128282805b03a434c872d0c7e1a8c8c083f90b1616241c9802d0b7632bc5e083da833f2a4457c8af30d32003c55b80b11a3a2bac57089830e520cdc1ff8325127e2b3419383670482067c5cd87b112de34cc57f8ad30e5a15fc03d819b0312209c0f1419f95222bcc34c819e959b0d7435e493f95220c941ff833715f22bcc34c800f156e02c468e8aeb15c2302c1b1893f019a361c0cfcaff0f1a18fc32f8d61033e078a508ca7b14920e441cc82f3145a24fe8bd8f1c808f29245798a7b04aa3a5457c8eeb0f9a24e41c8839905e6237c51683ff064a2fac4e68f1d06c61bb425080f3008e2a92140ca4915f22bcc34c8e95001e2adc0588ae11306284453d841304aa2bfc31f8dc71efe2ca43e683f5127e0a041c98d5b0f7128465248d1d15d61ca440a83ab0d76397c552849309123e240ff89f8801f34745758af90e522bfc397872d001e2a444e98a10957b363c5a34a1195e62bfc5708c190d762a9424b8a110dda2922508caf31306177476a8a630336001c26c89371dd60f6c3da4a0f95e6458449b86ed000e29242ee8a6293a72a4457f8ae1009a25f466a89d3041a28041868ed51a4e298c07c8007126e283c5638c4f18662c2c53d4a0f9a4e2f6c4738df500321dd44d48747165229ea4e9c6bd1522274c11c881493a733544be8a9115fe2b844e98ac71fee2b3440a8f4722ee025c7c48d551fc2083c1c88a2d195a29ea4e9c10b19aa1aec50789f301f6274c3c2867f0319283e0268bdb1bea042c66a8eb1102a24ec7ed88651e8d274e08589f3026603ec04e80db0f0a170433f8d650bd9003e57f8d1d15d602c45708729001e01344be86bd1f1e335412d8bdb18fa37d43818217842e283c4e989f2842f1af411b8217188201ec0c083de941f3ac449d89d3813a062c4b783de927725545698fa48e0720dc76a8d27184d096e66a833312fa3e3c0268af913062b1c12d8a7b05522ebc5008837061a3b546938a63189e061407c899100ce036c421840f084a043491a8fc2855301344be8cd504b61aec35e804d0552404486d8eb0855302843ae88cf0db5096e7c786bd08422c5c567896f07be062c0c2895523a201ec36c855d0e85003e57f8d1d15d602c45708af90e522bcc74a825b0b361e340078ac71fee458449c88430e0642345d782a9145a29244808325164629ea480c255225d1c0e8b08937178a24e446f88bf15d6260c3948a631b4637a41c9899912c622bc2cf8a490dfa12ac5f585db049a0964086911314f5003e5798aff0e52173c007870288b33064552400f95e61a641df85ab13061ca42ee8a6319aa0ccc0078d27016e06442418939126e116444444838f1a166c3cf8eeb0cb6103c31183e30c9e3e3a22cc6990e5a1cbc5e288ef1b460e4c29888290b2e117422c8482801f298c396872f0b56260c39488dd178a2ea46d189010726002c00788109203238449d879f0cd20f6c77588dd11de1a641df89010efe117438b49018f1a166c34c83bf130623744708bc511de24ec3cf8eeb07b6196c334877f0e2e31bc27988870c3e01b41548da314c51dfe171890084b72bcc57f8aeb15c21ca46b089371752094c2c1858d0b2a2b1c12d87039492167e60c82a38dda2a9212dc63115e6358449b8bc50f2e0fac57589830e5217745318da3072626642f488af040e167c66a833304b60a8c3818a2d0d7617dc07a84970b8e465c06d42a384fe1bf212dc6310cbe2bcc4c1813320c2447453d82a3145a096c5524703927a231c318865f15e6260c12d868914f607d421090a68b3f01e403a8ed48a5b2a4411a8313243a298a184c19101b50bde0c883e8859b16843c240e78a4e14b42958c2d1de502c63bd877915c22be44c180e702820b3455b80b1152208d4190831915fe1cbc396863f05ee167c5638ff719ba229c46189371dc60c24580459f95c22bfc31f831314c60ecc2cf8b01081e197c3bf87a285ef2bfc55b8b0115c218fc1898a6307660c6419081410ef61de418791530efe229c4618d991a6a38c4381859f05ee16846b28b051852103c7d08eeb15e51c0e3bd8ac71fee2af42eb40b1816229ec1888a631a3a2bac07383b907fe1ca44e6804123063c72058c2cd156e039c68e8aeb15c22be439487030f1a2c0457f863f1d8e2b1c21083b3061e1dfc8b08af3196e0bbc1c48acf01611dfe3bd8779127224dc44f8bc522a616cc3cb833f14c51c0e57082cd156e18b40738ec71fee2b1c1b581410ef61de44c18aff160226e445388c3126e2a1c7158309844a38c47b48994859b039c3bd8d1d15d62b8457c89830e520b34381877f211a298c1888315062e29ec7638ac71fee2bfc3978631061120b64be8f8e8eff0c3c548823506260ecc5318e8702023e247cb849716691c0e1668d1d15d6039c187859b0e062a4411a83130766298c7438101141d1c0e2cd80e7211a) (q (ReplayFast.packedGroup 6 0x25540288ad312fa16023d8c1b705160bcc186873d14ee1d745ed877517c63c042b88b3c8e7b117c69e8b828bc3143c38f449994f629f41868a4f08961784780849917b641ba2f0c3eb0f3e331c49b90a9000e20b4534449994f6196c780865f20de073e2d088e7003204ac0f985ed0be6063c0c185f7098a103403d8499230d06de1458a7b14fa0bcc38b845f170632843948c2104061cf44928b890dd229dc3d88be317b6239c00c812b036e1e84662840f1aca073a0dbc71714f629f422f8b83051632843748a7705e61ec45f18bdb0e6e2784610820303361ca41868391036e112c2078c7d0bc11ec653d8ca10e2e0a2c39e89251712308410182f3061a0e446438c0d036e337a39ec72914fa350c56845e18e9e1d345278ccd14d23eac1f88e8d10b23f3c4928d6d0e1a075c40b85e5018e21520dbc39105e629ec6508717051630843a3873713c21d2453b874f0e9a080c0cd872914fa293c1d183eb086607040db84030f2a29a44958925125e22fc5c488c71b321ea42e187f10e7a2f6c36c8f0f024e00640b685e103e51cf622f8b8314f60a2c52783a317c63c0434684d51d310a2e53d828b149d1c5e22f8b8323ba29ea384c9131712197c3188d4483bf04ac100912303be19e40f947079e823132307c7890e3d117e53d8ca105e601545278391061a1ad414a82150c1e117c61086b904061c1c3b8913b0ede23fc224470794f63284179860f15aa293c1c8845f0e522b4449588bf1842080c53e8b210382100c5a48d7714d217e4086900917c63c042eb445f95aa45ac17c86b500aa0c3414a821514e61dd42b8857d0afe29f492f844900f644ec101844b0382100c5a48a690bf23c0422f460f85e629ec65082f9072201541868b390c1e3dba17cc6b5061a0be43df875d0891183e02a91e50afa112453b86e314f5179e18680a10afa1fec3df45158402255226ec189020d134602a8489023a179a10dc21b1499119e19b83a101790ebe63e83e2871317bc4474303a112463c1c442ff8f1a0644311418b831a062c33f42099c52250a0e7c18303e5034e0ca80d281cf1a7c073417785ba0a820b4c4190b7504561ca8a2c80cb119c03240e78d4200aa05cc5871c5a222435087090e0e05dc30740b1919e1b72007c00f160100b630480b90d1100861d78f190229003e68e8aeb0e52039c531800f247205a2007cd1d01622be40078ab7005a039c53181cf15d6008410483291fed0bde8e486ba84130ca43948f2b041105a668e80b115f2003c55b802d01ce298c0b481cf0e522bac01086bb08da0bdc7fb820885ef1aec5ed91df122e19fc140828f097e2b5c5ac893b0cf20634310428f9d6246bc09a8c8884132b1c2c28c9702fe226a0e7c20915c105a668e80e714c6003c55b8aeb15c21ca419286bd0472073c1048168839f161c2c2878d23be2b1a0b4cd1d01ce2bac39486bb08da298c35e8239064a003c55b80b115f216c444d816923be3fdc0bf4169801e2adc0588ae10f1a197c2c3817f15f1039e0168d1d15f202c4007802102d22a440738bdb156e073c2c185870f1a0a0463e8287031e19e431486230a6a1452143c3330f1a006462091c705ed0a0e32d86791aca1a1c4aa857115a50a0661b8c390cf227ca0e7c0e715c2073c32d865f18721e342d08d16839f039c55b8ae102fe226c46081cf127224dc44488990e0e082455b8ae118b2182451685a11c662a945ea85b0839f05fc460889b156e1e7c3d182250e9a459c1048c590d12073c3d440e7956e2b844c18ac71fee1614073817f113623041048c97041611143438e770f3e08942a684d10e02328a104c63f15fd05fe5c488170e021e7a0b4c02100110476101817e80433474575802d0e52003c55b80b115f208240108ac71fee1614575872917ae298c57089830d7611b457f863f088a45043808c868043103c0288ab715c22f6c695801914f6104c54882810d761af457f863f004245ec2448f8f0e0500862a5826500a22f6c00c830d17ae25bc1438289023a13147e6860319fe08040958403004205a208ec90903161e341ef8df50cbe0fac08e877485032b8436d8b690dbe1d1c2628aff0c7e09ac11989090f1a161c32f927884d70c341478ddc84131ca4575805117ae298c55b8ae115fe18fc1058bdb0412006453d84dd04d604d437b420b95c2260c5638ff713b10826570863f061a2bac3948bd714c62f6c00c82090e8e1dd46048df484131cbc13f89830f423dfc49c83eb07e20fe441c8a911332109440e8cff145a0e547a482090f9901463af826906061b743ba8ad70d7500b668e8aeb0162003c016805115f22adc57980470b420a045d78a630f1a09fc74a8ae115fe082c53d832b08420ec41c48be51ee204d40998d65059e006428581890982187c60f846a84171a644c18283126e3bac1ed8d9b0832168c2dd85e5110e0e4c7b083f901d624ac49688391c5a222441e83510f96082c63742838c7e1cb43978983171a2f145d48f610726266426c87b9115e0a0c77583db1b3610642f2428384b2260c49c893d11be231c5f586fd09aa134c2dc86870d1e03a433489bc85032a4468e8aeb0162003c016805115f22bcc34c8e95156e2b8457f863f0bba298c81f916307e224b42c58589198e3dfc41e86690cce067e20a85a3000a221c8aa405195f22bcc6bd8ab6805b) (ReplayFast.packedGroup 6 0x1a3c2b8877505f2255441241fb85e606dc1cb8a67061a018408a840f18fa10947bf85e70e8e2e0c3ba86e90aba1b6452f419d8f2e24945c48d9b125e231c42884130632312469f83cd0e8e0b943ba85bb0ae2201c347819d03f502560db839714ca2c840db839714b60bcc533830d00c204541c8863f0f2e24944978b89118e073c054865f012a16845c18e330f7e02842218298812b0bcc0db839714ce018408a84cf0dde1ba459c8a5f088610cc5ed8094839f1e7c64c8686812b196c32f81ce80c30254179811500c22ce41c8830d02a607063778b82812b2b840e08aff00c2298c59c8729012a0b5c590409585e60454584834315c22bfc531839100c20c340a98729036e0d1c39c8dad040603fc24c845f1ada1e8c1f583f1126e2a447ce878b0ca2025222fc65b0cbe193432887890c3e26242e6434785e60454584834315c2070457f839100c20c340a98aa514c6260c59c8729028206dc4f0861300960d1c46888d911ae23545c488c7125a158472e8dab1b461e8420dc41908361eaa1a3c6b70dca088c579828d1d82099413484c51f4a03d40d6404b95c22a94188898307222b1c7fb804a86872b840e082f3022a2bfc1c88061061a054c55281b714c60c444c18b390e522c2416b8ab70bee2b1c7fb834713c2184c025c9911112235443e858f0b221adc1118343044e0a546b685f10096106420d88bb0bc90d1e563872907221ce46d682030932117c3fc8c0c85af18fc63f892b11aa227c2d885b90eee0d1c35b42578f12188a0e1ca59158d07061c882f3022a01841868153242e2b845528b3915fe2c240e081c30bee166437284d715e6317c4738d6503af3b0409385ec838701841c882f3022a0c340a99217038217dc58481b714c62b845528b3908f211b457f89830e52230c4608bc511de2e2472e87931b4635c46cd806d0c56221c2e680ff1b5a278430983ef0f3e388c38741c196120e44179811500c206dc531830d02a62b845528b3908f22bfc4c18ac71fee070446288c3118222fc5e28b89252639746d18c0d044a13641b785e50952176a0e0cff707220bcc08a8061061a054c5708aa5038207d426b868c838304540308b3905e6298c1c8830d02a62a9457f8ae1036e0c445848ff70382134c563847108f2260c39481410ee2103c6b68c0d01362dd41fb83f91272117c08d811909d211546d689bd0bde278474982570b7507067fb8ac716120e44179811500c206dc1868153154a2bfc39483eb0f2a35b4495836f117e057e26985da82a701547b782d7052904560db8ca1022a298a078c11b02320012063cc9f11a62f144568e5d0f2a36ac6d1858f00da0d0c438847f0d6d02560c4910d038e169c0788511020d018639b815f05e606dc063839714ce32843d887290722359c1868c2114ca080c04a8b2100c2054c225839507d60704528816d082635b405481271d81054e10184492376054c0f681e903e205b406e81c31e2e20b4311406187220bcc0db87b1018e32841cb815f14ce359c53280951842080c0cd84490e8227843a7874d073a075c00c81c90f52018459082f3036e0e5c1868ca10722112c1f58a5b0bfa18fc16c865b198501862248fd918421d1c0f685fd0db2365436d8061051204720ebc0c705e606dc1cb815f14ce359c3a38f0e812b30841018a6508921d041868a670e52280407f8a5b012a17dc52b873d126e2f147ce87950ca20fac2e5877113e240440c187ba812b308407f84491402080c0b690b913361dc435c81ed012a37720afc0c719420bcc0eb8b2102be2b545c1415f8e6e075c59081b7018e0e5c65087b105e60e4452d8a6714ca308407f830d099e1ca438b8cc5140219442e585c70d72245c2478ddd052a09940af818701b61e0408341d7836e031c1cb81d7018e06dc1cb8a6707223284207841314a20e56610820308061dc214cc5f900aa1f5c419817300321c1c0e0925883af299c3948a65170e18fc52d40c78f621a940db82f30722298c1888395145a2c241868c210e821cdc57f8203093227840cd8a2d13061ca413f885518fa2a4400383f11e723f3c42c89371ada24ac0eb8299053e0a743d08be7107216ec2f2870d0fca2064444822f0f96031c27b485584060c34394844b07d6100c3b387951ada2a44492865b1fee21645c482d9052e1e8400c8ebf1d2920ce09587d78bf21f5a16cc20119fe04ac16c912b03e520b67ec85a68f631ca461087410e6e0a2c57081b7072e296a145cb0913c20bcc18680a1036e0a2c650839714ca1ec45ed87bf104b1c5c5c147b184062c24050809f036e0e4452b873d126e2f143c9879518fe18ac1f58b2113e2112c2178f9d03111cf66068c33081e29447c7844a8e2f1ba452f428b8722298c57f8311072a28b4101828b0932117c33b8bdb15e63a547758699170e24dc86a862b000e13cc310818915211266207841308963e3c548445f9fee2b1c3d18d6d126e0fac1a283f1178a2cfc5488793156e062431589f08517197c6628e9509962f6c56341b794fe0bcc38b830d08be06dc14587470eea1cf453b8df5036e0bcc186828b0e8e2072145c1b708be2e0c53d828b14fa0bcc38b830d149e32841c887b10932103c3d08937000e1ba45348a7718fa10944aa881d8eea157436c47b194f6328410081f5036e117c5c1871705e61ec483787fb8032)))) (q (q (ReplayFast.packedGroup 6 0x9d60f9806106e20bca078c09501723fdc0f98b09036e298c1888061022a0bcc0788777068e0be435a8af3222e37a42398af881e303c404a8aa50eee02e47fb8ae116122b1c5318983036e1d1c3cf8939126e22fc5e28c570bae129457981190eae278457f86a1136600746d189c281e30f5404a8ae103e60bcc18680610eea03c43c486bd1bea14f4007823d051601ea078c09500c20bcc57f830d0eea156c1ea82fb154a1ddc05c8ff715c207cc5848ac714c6260c0db83910e3e278434c86a10d3e264457988bf04ea175c33a85a701e2187c08382dd0abe2f821eac1f3012a01841798b390c26312c1b8c78906cb4a7438f42fb8c561ddc04a8ae103e62c2405c8ac705e6018408a8141036e1aec35e8bf708da08f403d865115fe2c84137c9b11dc108a61b886d483e7025457f80b9036e0254531811502822c241378ae10c622b1c335858d130607cc45f866505f624dc49e8bc5113208a47ce88c71b461d9412387311c5d09be04a8115036e298c18880b916122b1c2c68141111207ce49c8ac70cd62b843188d9b06c902e604a839105e604540308471017205dc584830d14c606dc0f9826e86db1e24288871e84df0c3413787748687109467f41f395c22bfc3a391e30eb212a4100812b152231f422583eb068607cc0c786310cbe24821a1cae115fe196c33c8631124109be5708aff061a298c2ad826f00ee0d0c54884a91a6e1d1c3c48ce686871e2c3b58ce684df156c2c0876b01421c8c88b828d1e9a0e0a0bbc30d02cf385c4a08de71a9902e65848471012a018408a82f30722003c0bb8ae106862bfc0b3826f0e8e25543af8cc5025610946b280b884df0e44179811500c211c40bb834302ce025457f8ae1001e2c2418687751b2a15c41ea8c7d04de112c1f58795125e231c67b890918be1e32137c30d0ff631f4620801908963ccc1348ddc82cf0c3410089550eea3654221843b0666059c2af8c410ca606443c683e282cf25543ba826f0db2075c2638de702ce1fec03c8f6e86870bcc0308177012a003c5848471036e2a442098ae1061a298c57f84a907e23f3c69b8d6d0e8e05d432d8775253a1b64310853b1bcd05de5848095036e298c74a8177152212a404a8afe82ef025457f8b09012a3a54579800f13c211c45528a6300c204540a081b705e62b843728aeb077e1a642e78311130633141b68939126e22245e288ef1366368c00e879318fe1c442988525068639fc41781771ac90db666286991b360f6c3d08d5f06da106432d85e50b76220c40383430f2624b441e870f178a0f6c46188dd17d61354253868f251201a427d43438c5618fc1a18ab688e30bcc186809514c6018408a81b707220d1c17c86b508e22b843df8a130eea445c130913b0bce15fc5848aff05323ccc24c800f1d2a33142548a9107be06440fc86611642196c84e44a9800e344a24ccc47152234dc239c7890e410a668b58ad500f6080c14c4471840220ca224d1172229006e22f85091cc6041c30f81eb00351006156904318fa186c85543fd8a1e31f21cbc6410c7a0ff4298885c860f1f846ba85ee84eb08cc132828c83830c1c20082ad225902e60c781f2802f005c3c485d10e3e143c288850918fa0064051cf8f0c6d02560e081b7072e02e45288275012a0fac1798061022a0e44186844918fa33fc4aa80190ff609a475f80a31bb9112603082f3061a112413a445f8ec217820e9c1d30e3d0706179827500c20d1c08a40b985e609d40308115068e2e0c8ee8275036e04540a0839705e6299c53281c1164202541f5830d00c20d1c5c1845f14b618fc22483f30632104c4ab87fb19fe33cc0f486bb1a4e37d481285a50eea3534690874713c213145948b870e5a2d6449c80b90c41117e52d863f0826295c80489471362134c64b44498eba20721a3c449013e179a0e0c2f3077e09d404a83eb00c204541c8845f16720d1c0e0445f861a25f40268cd50d763b54693820301fe112c81787fb03da11cc2de816c84eb06dc1cb8a5f012a0fac030811505e60e4418686e90dc62e0c59c805505f245ac3df92590eea080c81a42738b4623e42dd863f18fe0b2c13a8735164e1ea47bd41fb8f121c7c63a81d38a1201ea04ac1d30e8e025417981b7072e018408a81fb19aa349c08580f504e6297c02686bb092e0c343ba83cd9bce1b620fdc1b7072e018408a82f316721bbc371830d0eea2e0c52f857d0891074e04a82f3036e0e5c030811514ca074c0fd8bc50f2e18ac54d859b079a335469380f50b961fb4139849714be20dc03d86bd0406061c311810713e226dc70d8f8f070614ca1e6c1b7072e04541798b390dde1b8c5c18a5f068f01542fd81e708910d0e2cd8cd51a4e0bfa0fdc1b7072e296c1798a6700c2045449b8b290f3e294432d80a90c9a197c2fb81fb19aa349c199911d032203d406d41fb836e0e5c08a82f316721b8c0eb8a5e83a706dc1cb8a5b14ce074c49b8b290f3e294432f878c83a706dc1cb8a5b14ca02544ab82f314ce045413f8bc510a61e543cb8a9b0c8a1e343c48ccd14a227840278413165234fc4cc839315aa0f3449c88230ffa2e0c14e829f1086074c374825d1a2106765c4926f1a72179204acb2105e606dc1cb8a6700c204540a08391061a025452d8a650c7e1e5c492892f1712231c718819d14a207ec2258cff03ea) (q (ReplayFast.packedGroup 6 0x17e3718af48057250c3c38915171a2f145fa834116f6252402f8909000e397401588ad09663aec58689df2152447c2d688d080571ddc34b802a89672f1476788ad210a2a142c3879313be116e39483978eae005a02fc34112921e1c48a8bf516f624744638913165e2e243628943099e2c0c571805f1d7612fc3fa8b0d23f22c445178a7d233222b44fd869b12ba089c11687cb0d3e17941cb8e3080bf2b8c58187871226018c5c489151ffa40f456480911916089472788ad007649bc7b4845b000212ca015c69500be00aa1a0c787122a2f145c689430ef21dec1898311062a0c5c4a489691cba3d8401785b1068216d431f90a9009e2d346348ff911f242124b4ca9312f229f24a4c9491d762c1c378804f06a629024a4c787160e1bc456c8a410a9228f2227d26f089d250e5328a5b06a61e1c5328a67009e152452b8ebb0cb90d361a68c150f3124fe2108a9082a70c341de815292130fe432480eb0d45240e39483eb00c23ee247fc1891b5a018247cc8d900ba18d430848f18f0e244c0318b891ed206f202ec75700ba23663c487570db2387425c827101f6169c3c248d78f0e19944dc891491a30c445e28bf5131a22b401c890d0b12270a466c78d1a0922ee3778a1c915f1bbc5534893861a311217bc2f716b21aea412c6e70de62bcc5bb8aa4901322bc57747d3958a29e4331803a8177197c3c3891317121e7c3a682251772245444c862d0b0e3c0c6a38df70c12329c5cf80bb09f227121f2c3e511651f0653c8911151d1df63318b990f0e12846584641901229d2082c31101d22e345fa8105069e243416386b30f72446c22a463d904a29820a7c0e90622224c3be918117222fbc3e0863d0c8216d47a4822d0fa600a4087814e915f2b6c53a92a71515228e44d88a3165e1f0464e8f49049a22ba45cc3b10e0a016462148af844609aa452c149193921f60c490aa90bb0ee410180fd02e5216633c8f2c80d338c434386890a9a01a43d448558b4238ca0d4c1a90f5120de1d18d808caf4abc18144018802143c32b4833886e47f2416d2af1bbd20961d18a2a9047287c1d18a54903b196c32f85a10bd520660e487bc90133fcc48840c181822ca2403c5a11aca04e23fdc5870c5a024a01dc5851712366c01d47ed94e6229451241398272188c0c780188faf2a245458a8316862a023e8d07720391a7e2e789131712244459484130cb61a7a01bc7871226018c5978911206e00dc54247bb807e1c623d8cd6b066505e686380bc81930c642c38179021e0384064478f94aa161452b47838b0e36c23b0c1191dd11d7e4888a030cb6307430f473d8be21fbc2f2811f19550e0612c82a50fbd094e1298381115900ae01586a9069d1c9655986eb14751c5e84f84a312891c3631687078cbe161c48a8913123a329c5c6889917121ffc46380490b621824112866d08a22832369c56500a20e0a024c63d00910a7625687d10bde0a743a5888518dd1b0656f8d5f15b9113e5c4822500c62e342c28f691caa06944568dbf0bca1ef4190831f0dde2654227854d02861a32350c9610b4d09de40082768d3f24544898b89165e37ac060810d028235ba332c7f712ad19865e9896a8683234c5c688ad06821ada32ecd8914b902ce69486d9016612e469d464d8b0a1e847b49219101117664c689490bb118ee2c2803a8c370ad431b461992061d522b1d24113390bfe2d382fe82770c5409d45138ac6144a305c18907c517ee3ab8d950c3117e656d86ef1539179e284810700c301840c791e281ff062427f85cb0b8a03fc30045e1a37a1c9a2e6c8b90e2916f65ca85619dfa1e7c32f8abe89ff041c70d862289ef1a1c26bc65d0cbe2b2a253ca7f094b00cc565449997723b9455f44718c0211c2239c6e315b911c65d185c708ca3bfa21dc9af252a0d9a1eac5991fa90f2e2cc810b07ae0b5613182d4871f141404b40af8dca02ba0cbc19701b50e1e5388a7486e307747b3436f84e20b5217dc5f5253109464c185c304a221dc36a86ed09610bce3bd83cb0c150b7670289690c7632e209cc50f0c3d008e0118333084209c41c3838f076604e2145c0231a362d6c03b851284eb008c05084ff0571007e5cd83ff07be007c3c6425b8c6a2c743c742298e2a1c443a684fa83e746146678096836f1e2482d8cfd06d1057e3c485090e4903661938363021603648c2411b86c21e0c3c091850d8233f42449024822b1e04083861f03d63422078c635119902e60dd8c20812b122c18687751b2a15fc29d90ba80c306241b68d1b0321012e04a80b91fee2b840f98b0905e60c345318061022a06dc1c8804b00aa0d1c17c86b50f7e1dd413085710afe2bfc0788e950f1209f2078c79f095224f454888c71f1e1a340fa9258809703c404a80b91fee2c2456381b7154a012c3a3815f0eae046c579415f80961d1c04a80b91fee2c24179830d14c604540db800f02be2bcc4aa879f126e2f1457f84a90f2a2a441f5834282bf2c2404a804b0e8e2a9407880b91fee2b1c08d81b68097025455280f101723fdc5848ac700c204540a081b705e609d44f0804b15e63a5408dc4ab196622fc46f82290bb5012e0078ae1158e0c3453183110eea2bfc2b88c9f156e012c575825b13a5012e5638ae1130626447fb8aa5117e012c23c815f06de046c6068d6d127a0fdc1fc88c70da5) (ReplayFast.packedGroup 6 0x2ddc56441cd839a2bbc1758aed058e2b6a175caed0d8a013c37f82e11d762b04335858d15da2b6c3188787194e1ffc48941cd839a2c1c3788a41058f318c6b841cd960e1bc417086a7009e1cc44a98ebb147a0734520421f86622ee2054c2eb05f2299c2b68a4f14ba2994377847718c2294c13d8a1714ca1b1452d86430c8a1e1c6b489151226234c4778b8900c6366c10f86ff1d76295c0548d4b126608942ab8618843f29744ab802b0b56298410f85af10c621ac22a82c70586173435b45af96521c4416188b488ef11dc5d245ad8e3642aa2b6ca650ada2a6c630456d94ba255c532802b0e62296c37786a714a62ddc52b81cd839a1e1a23bcb2f1712293c52e8a650d8a1ca4027872b0eae005c5288ccd0893104c33e8d7285d70bac52e43ad8566201a17cca5d05ae0bae3788a3285af189422d425380c62e242c68ee51dfa3da433a82eb0c3104162c3825280bb2454017c0e9137100ae0158aeb00ba2bcc01780618dca2a92017c05d00562bcc580806100960dac5708ab714c62bac17c802f06e60412017c5cf099e2bac57986911602012c1b5839115fe18fc5318a2d073e2924186802f101e46042d082d70f1211dc2c4858b145a1a4457f863f1306001c03f88c311ba24dc11182271e7a38c414687cb000a093443a8753068f12c436a42d795d62bcc3488b0115fe18fc0078af913be3a5416b892d19d62e1c41e86690cce1c4435982e300fe1ef217cc69115fe2b8431f89831fee2b1c2c288311cce458c3d18225075a1ef202ec061009600ac57582f900c2012c0158b0107222bfc55b8ae10c7e298c575862514920e7c516805d0012277c548892b17b222fc69a4061805601845528aeb19d200ac5808ae1156e018490b8aff0c7e298c57582f914f60c4422483470b9e15b42c187770b1616242d681410b5e1d5c70e81771b2a0934394927b0f26301c54845af95d62bfc4c1800f13be24ac492892f11aa210c5c488c70d6e366c71882270e7916b65808aa515fe2adc570863f15d628b430180e91a06227c451892b152217ec4ef456d95d62bfc2d89141113e184c625892b19ee365442d903e868f2bfc570863f158e0d1c137c58504dd1126552814f15d50be6552845b029f1bcc52440618056018455b41059d8e0024548406180c22bcc2678aff15c218fc5318aeb0dce2924186856d14f6041451682f902a6015435a83bd0f7e284c3ba8f6f0892098489d82231e6615c4890802703ea2a443478c47147e230a082caff062224245808aeb0d222b8431f898301d2053c351858b0b120fdc0828841118624dc4ae8e3110020de420c80050f6e2e3c486456d95fe2bac5318ae100c22bcc58086e714921a4431f802f0ada28b41b98ac70b0a327c35791408adb2bfc570863f028203a440786a307d60fc454884210f1a0a461488fb8805f0ec41868aff0c7e298c575877b06260c5418b8a910ada49cc2d89167145a00bc02a82bf1edd15b61b5889b113e30d4495878d13be1e5c481879288ef341454840618d8a133c57f8ae10c7e298c575898300c229243128a7b062209ec51680e9068e3aec007861313be325449586fb0b16162441c88e3121a17a21a3caff15c218fc7fb8b41158d09ee3128153068d018657f8ae10c7e2bac115806114f60c444848c1b07ee11dc75d800f0c26277c078892b0b4220e4719827b145911de1888b0115fe2b8431f89831fee2b1c2c2886713621aac6df88c3126e106c3d140619602133c57f8ae10c7e2bac4c1805d001e184c4ef892b124a24bc46a889f10722e2446386b708ea11f431f8061069e16bc64a40618ef604ec62c91671016223c944808880bb3aec46c8ac70c220172015c061156200ac3ec406180560184025856d08ee29722b6c061009600ac2b6847788ce116c8fa4473944a3b1c544445b9126212c02c40618056116c4bb8aed1fe22b6c52e8a9f0f0e18bc48a8913123a2a2c5c68bc525422e2459788c713be1e5c3c986ff0f160fac1fb872913822bbc23b8f7b194e38c438385b900c203a47dc87a90d3629d222dc02b23ea00ac3c38915178a15b423980070bf21bbc31f8eb315522a044ef87930e0e116a239c02b115d0cbe5718b031712366c4c38ffd0c762b22015c02b00960cbc52a8ab108ce1894223432f8056012c1978aed1fe22b6c52e834108ce0e8c3128a2715ce0dcc5778ac115b625dc7f984450f3e1b343638f94865f00ac025832f08ce189402f82c90056012c19784670c4a0e8c239837309671b8c514447380560cbc02584670746189423983410dc618fc1868a2915863fec0a985850d56230c49b81ce868318fc19d833917fa33ba197c65d14ce012c259834106560cbc68044b3809631a458681788683296c532863f12ae012c0548a570f4a22fc3788e55146604347dd402b80562ac455c8a550f0e24540038a8302121bc451d402b928600ac4bb8aed1fe22b6c317878715162454489891d171a2f149508b89118e1e5c4ef879307d60fdc37f878b0e5227042938aef21c614ac7bd8c5f194e38c456085b900c23aec0748fb915ce1ea41fd8a748057250c267802b0f0e2454489891d171a2f145fa8b89118e017c72e8f6106822dec3718add20be2bdc1a98dab194e38c475c838501d226f434743418f0e24545e28f611cba2e343bd8315062e00bc371905f0b61))) (q (q (ReplayFast.packedGroup 6 0x25dc01580ef1fe62b043c38933122a244c7ff8749178a22640038b8915161e8c8b8840f021609842c6824684c31e2c1e388ff1f1e42ac1f182ad066601ec2888651020d03be0018adb15da2bbc01b8f7d061a1e1c07781f98cbe11da077c00315de2bb401b8ae715b600ac7be91eb02a61e1c4898b8907b6297448a800715162cbc51386eb0b32173c4bb81f901de147c3bb87790d9629d44ae847b06f907e65778aed15ce244c5c483db122a2f146d188ef12ee44cc57489df009e1e7c3d0801d136619a42a8919c82a717d41868055077a1ad40ac81f904c103be3c4800315b62bb401b8ae714ba00ac2d58bc517ea001c54583c711fe147c7c7910d14ea46d445681531192369407741538d6a054c13e40ef95da368c489891d17122cbc46383db07f619f42f28559233a1f9c40d8e7f0c8608bc3c98c23017e03bc2cb844d1ef60ccc0a182c707c5147e3c683c711fe43121c0c3110d2213a429287e1105e089c1c040038dc6000a20ec5930c6213f430643c78f1a193c39c85e6865b18c461a42a18cb618a212ec8ff07c6442463e8d6500bf143c314400380be00dc57b8b97172a00ac2d5803714be147c56e83c723ea17d47be8007151a1dec0018225045229dc5d38ec284530ec4210881d096e1952001c02b0b5600dc52f851f0b9e2f1472e897b15ba36ac6d18531078e2fd42748f7d061a000c73f80070de21154440882909b223f441088ef04ba0a8411487c5065a1e1a114c7770e561c5422e8228865b24744638913165e2a343c6897b09b221843f785310ef60cb444689d715e2103c20e88ff06fa031408f8597089a2fe4199814307c60fac70540038cbe1f8400184770f4d0f1e01585ab006e297c28f8add0a522e5a130c7bf04c20f1a294d1f50bea3df42e7897b178a2fd40038dab1b46397454684e90a5222b435386a90f260d3c31580dd1e1114a64bd8311027629dc22683b10842195228fc97b15ba3fec5618787122a244c48e8be911a62f145fa8b89118e343c6d58e5d044a13a422a886f0a3e1ddc3bd858f12c6089c001834b0dde228423f8e310f221ada28fc06317123da485a445f9aca18a20dfc259037d106e20790a6858f103c638427b895a04ea02fc03700bd0926126826a839b2a144bc8a6e815319ac6694037806e2bbc0548c00835f09340628c5c815300dc572898b15de2c0c054802b099e06bc13f8b7304922ddc3c3804f15fa29fc56589151226247475a8d690d260c445e28b2f17de0fdc1fc9241115a34342c8864304f600a422a8a311326217c2f4833d16fe107c17382e30fbd06be56c8037839a02a401581af08be25dc576830d05ae29d456d803716ee059c6b487871d6a0fdc1fc891512262a2c5e28b89165e1e4c6cd869b0c56190c16384d9065a2ba201bcadb05ae29d457689770d8a2b047f9864112661e1c01b8915122624745f48d69178a2e2459780632526231c4c88d0f07ee1e4c606869b0c32190c20d85571ce5117e0d781cd015217ec015830d08be2ddc0b385f90f0e00ac5bb82d7122a244c5e28bf517122cbc72e87931b56368c3158a710622366c34d8b7b09b20cb437789ed058e2a8a22fc2d70056166c3c38665122a244c48e8bc5000e2e245978063118e397401b87930f2a18ac1fc845f1b56115426c851f14e2366c34d87ab0b760cb43338be70f3e103c2ab8e73150a2b143c683970e7236b426e81890b59147e3c38915178a001c01b879507f20b5c33284d908aa0fac48e88c717de244c0318b2f171209fc267827b0052147c6cd869b0f5616ec196866717ce1e7c20787470aae39cc5428ac50f1a0e5c6d687b10c15147e7808a190f4608945bf87da88bf1e1c48a8bc5000e00dc3ca87931cba244c5978b8911de234c16b8665005616ac5398abf0c964a7c28f85290bf20b5c539831104f628945a281170b5e0df456f824d1c3900de3c3891317120b5c1868729009e0bac3c4894108be35345448a8520ee33345348581190e303413d80368bf706bc01585fb16ee22ba2fdc2d71ffa1e1c4898b89165e018c3cf8747025e09ec457412f959229f45178aad025e352a2d7c69316aa1adc38a874d0adb089c3bf41af8056073405485ab035e2bb4521881515160bac17086f516ee2b6c576897715823fcc49987871ad22454489891d07ee0fe45e28bf51712018c4638793044a190c2b684550a62258c2c887eb196a03bc4508bf90aae050c2ed42c78f1a0b1a2b6c06317123da45ef919c85d71ca41cb804e835f06bc0158b7705c10b1e1cb88070e7236b421182b310f906be40a81cd01521b1401585ab160e0b1c3778787122a2f143ca8793035e397448e88c71226018c5c488d30de2254c51e8a4105d636ac22a8873067a1adc3bb86951e290cf611386a9067a258c45642eb835e14a432584e90cc621bc251813e858f1ca40278757002e1bc451b41cd839a0b1c5778aed061a2b6c32f84770f0d0b1e0e682eb16062dcc0278b03058e2b92175c78705d6073448a8bc500560c34377856d16ee17e40b38d708adb0c3416b891300c62e242b084990f3a11dc3f6827b1539059e3948167009d11de48e88c712262e2448a8bc51ae218c439481ce8663018c5c4858d0cd63bf45ef8f69044a1862175c787039a244c03186ef05d62a9a17cc63700310bae57182d714fa00ac13d8a2f0066) (ReplayFast.packedGroup 6 0x3b540c290c482f70cac21083b10b323b1c32a8be51ee233c466a8da91842100c853892707bd04464898b890d8207e43c68d9281670ddc05940bf8c2e1ecc06e862b0d4502ce5468a89152a1ba454084950362435c4998c791509022e3c487c28053108465d4011883a09aa001ce5d1b56368c26c4001800600445638ff716022b845318aeb15fe260c01585ab00021b141328a91051606bc57c8613005224e449b88d5107222fc5e288ef1f3a277472e8dab1b461e341f5806d0a62115443887eb067a1adc0458a7b062222b4920834f222211fc2698d4a81172bac01585ab05ae10841958a4907c21bcc14b85cc8053000c0158aff15c22c040088ff7158e298c00086c504ca2a4414581af0c262be457589830b561e8c112879f0e8e1d34014892b125a249446a8839107a21a40458a7b062234e444484cb045a170c2d1808f0b1e16443f28887105e17bc113890d0d6e0d2c76b83f707f21c548888e6f1f05022e5488ac715d62bfc1b582d70f7a29240e481d50de6008c552808b0c6230ba045c78d016500a65808ff70f3e00ac57f8ae1158e1b141328a9114c60a2c0d78af9130635c41f7859b0f1a34e43194001958e3fdc5808ae115d62bfc4c185ab15e61a443728001001e2be474a916119d624e449b86430c8a23545e288ef13ba39745aa845500da0cf4438917c8003000454886e714921b943488ac71fee2c045708aff130616ac12487330e621ac405f8939126e24f441c8843178a22644638da30a6200a43f5808b14f60c44456834f0b061634888913f04c1022e4c184550ffa2a445528ac71fee2b8457f815901de28b4318808b022205ec61740bf8f4645c4207810b017e09846d183f90c8a16344928229183500063738a490dca2a945638ff716022b8457f89830626001c1c288a7126e29ec1ed87a3044a1e7c0ac890b0d9a28b449585db22da20e4000822716cd06be37f81af124a2e243d19171081e042c13086310b1a11da145c6c515d62bfc4c18729001e1cac17587570f1618c42c6871f09e618244598899112e22fc49b892f044a1e7c6d1824711fa39a43aa42659602298c57f8025102a0b5c53d4249877e06bc4928b890f4645c4207810b04c218c42c68c9504530c4461a41af8f2635c4315803681df166c28f40bf8e621ccc22a872b077e0f6c11291710b76042c0e8826119a20b1a008c00315d600ac00880a3904a2922008c00300562bac0088af315c22c0407782291522028c3098af914c62bfc4c182d714f60c445bb8aa5017e18c432f8d71198a32547ce892b0e9e1d342ca85931082230c49b88390cfa0014113834b07ee15ca05fcaa506222bfc4c180bf1256249449788d51072210c4448b890cfa06bc132824907ee25b2132caff07f219146cb834d183628b406e8223077a17dc13581ad1d8209a41328fa4849308ac22a8667045906be32184790aea1adc2978223044e11740d7422d90c62d4c2dd422b8f1a1e8c3cf840f0e8e218c6ca8cf708aa0ccc0c885191ea502fe18885cf15fe260c2d58e5d1b5634346d1862b08aa08ac0b48939126e235441c88890d6e0d3c05f8453102105a66cd83ef0f3e1e84333816881471d5c70b878b00be2f6c4128d9518fa0a2c524830d0ec625040518fa48453000c5318aeb15fe00ac00388411e7224ac41c8b6712ca088c52482d714f632745bb824881df2bac57f800f1d7620941fe8a4880232c045708a6315fe16ac36286910dca1b9c5528a490bea054c077800f15f23a540088cc5077e08a4495892d124a235441e8b8923522d541ed8d5f1dd62d8433486b7045a15b2114c3bf154a173c57f89831cba36ac6d1852500da13644178879045224e449b88df11de46a45aa8e6f17d6153c22b84b084530f6c6af8eeb0cd208a42f2841914f503be51686e714921b94552869114c62bfc4c186ff01de00441df805f0cbe35c46628f9d12561d443a986cf108224dc41c87a3081e0e0453d83110cfa0df42e185e5021e0c1c41582270fba0d2c16182a487030bfc880857d0439004651686e714920c343728aa50d22298c57f898315220cd418980071e72037c49b892b07b6366441c888916ce088c113838514f60ec414682670022197c2c98225000900462e785ab002235942268380870b001c42084a90d9e32721c0d1011b0a4aba0fbcaff000e24dc3d18025081e440453d40ef8dfe1b9c52486e515fe260c35880ef1522017c0fb892b124a20e45c48eed058d07de32f8aff0c62260c0778a910e621ccc3488da3048e0ab41638937127a231c0fb8547011a0bfc53d83110702222217fc32b22e6109c8c741f793062bfc1c28c5e8117022c0fb83850d150b1e123865f0c621cc439983db044a0e1416385e5118243ba156c8c512720f6c11282ac81df1cc4399800701de24dc12383db1b321eb47a785e4835f173c2d58b77002206bc135422b8f1a1664111822b14922ddc135826904ca3594311861f05fe063c8e7447790d22cdc3ff443d8f163ee433d86e1087a3ef47d28c7d0c6d107653d824d19390ff61868166858f197c5c487a310d21cc4399863100da091c44385e51b36075420e8c34855b1e8c1c290f10bc9017e2cc878904c223fc63e867700bd091e3998c1081df0fc4189864501ca1a8a01bc78d0b3623fc13083fd020d000e0018adb15da2bbc01b8ae714ba)) (q (ReplayFast.packedGroup 6 0x257c5468a8f0f0e329c34c89151236244c47b8b8d178a23845c4866702221e5c77588730b763a9c37482e722fe22b2029c30d000200dc35286ff0e6e014c4ab8a5514ca297c52887870c7e0d4c0fc8915122624746538789171a2f144298b89165e231c593879707b6455c1f583f3011e15644e0882f100614ac7bd81bf0b6207d43bd858b214e05f420792af07a60a5c8cf405380021cdc37f830d0d4a0294189837715ea2ae43c38915122624743868bf510a62e245978bef0b421e241ed8d9922ae023c2ac85c3103e200c3f987c70166002c3e187590eb6478c6b28135175617ca005c27f099e014c00540b38f1229f47328deb165235640d0400b8626173c13f836b06e628bc4fd8837195e0fb4090800b045d029600087370dfe2a0c83e878703621af4693870d122a11b411e8789171a16e473180e9204a143c2848a1b077a0a6201bc0370002298c0598815152229245798ae116022bfc0d7800f1d2a331405282a2835f2924062c7370b3d02ce13f8af315c22c044c18aff0d4a02cc1df80c5158e0b1c57c800f1d2a458434c8939126e237c5e288ef1b4600744d981110e22136441488e51cde2fac25586fc818b02cc1df8af315c2260c57f85ab0b9e0bec0bd8a7b035e0c4457c800f1d2a1a6466281cb127224dc4218889178a23bc6d1801d13660444388870f00da20a422e8e6f100a03141be41cb998a1a6418883db1b363bac11684190ab20444495892d1072222441e8e7f0e221dfc16083f7069504466d1801d022105a648a8913178a2e246d1816881670c345798ae115fe2a4400388c3126e02cc5639161190e2be43a387370eea30642b8855b18be183a059ca9115fe001c49b8d9915e60f6c1f8852d0b56173c02f8af9001e3a5434c8d5f1ac23bac79c84a9081e10544958a7b0396168c41c8889220238dc226880480bf166439b81b11a4e335424b81f71daa196c32f8651030e095a01bc0b30436017c3c38913171202cc40a8001219e090c57180370515090e059881500be0a9407680010f0e433c4898b89006e1e1c4898243067b2a8437a8a4484872e243758a4722c228f201bc7370f16090c2cd8037078e1004328807a854b02cc07691cd000212540d880b3102a017c3c390cf12262cbc5c48915178a0a943fb80a50b7a1c2484c834d069e0c444809136814b12542cd878d014a37e2152c36b043e099202fc0b3239a02cc10d80b3102a017c11bc08715e9017e0008c7918da433c02f833d0f0e24544898237178a2e243fb87291b460d346b4879307b60d3c1fb86431b360fec05642378002433c19e805f0d4a2454489891d178a2e2446387f7069a0f6c1a78d9b07f616ec47a82a5046e35c43b28c5f1ac2149c39a434f8dd628d21a6cda315e229dc0b4c9b3003a05a422a4237800216643c686bb0d7a335424b830f12523e3c03d83e7046e064219ec36b0f0e0cf410fc9131712197c318821e867b1664466405f800231e402f8c6d00022e54121c65f0f161cdc5dc879f22e2103c3a38c75014e090c9338d2d0666100c1f142c78e6e0b1c152ccd506650a2e57a8ffd1abe2bea059c001061a02cc5338a6514b60a2c52b89330f0e07e43a38d670e6e1e2460c87c2851702cc1458a5e837f293c52f8a6514a2333481c8413193a37ac37f8ea5037d0a2e000826198f247b2059c00101662c0c57a82611ffa1e1c4898b891abe2bec39b8c19017d09860598af5000231e405f414d8e6e022a05fc6e9154d02ce1868001016602fc0a682a50f0e0a2c24b848f06660b1c814833d04c230842cd830e858f1cdc6788d2702150a2e15280b3029a000405f830d036240a414583bd03621e1c48980bf061a0984820859b0f1a103c052839519aa0cf407a864f0b950a960a68001016602fc2cc81af058e40a43c3848f092e02fc186833d18420a94187c189061d0cf61998f8f061a349c152878d03220f9c88483e3222e20cc15c430f8f1a194427f42c7829a0b1c81443078f0e24545fa8bc50d761afc3948c21044635c43288c2301ba2e8a163c14d000208a405980bf035e0c3414542a583f231b2149c6510c9e01ea145c78712262e2448a8bf5178a000435d86bf0e52088c3c9862b174603745f88c23069e29dc5398a79061e07e43a48482845316642fb8228835f0c343c587370362349c66a849704fa0ccc7c78ed5030a27bc1f18059086e0a4a0a6c001016609fc267849515aa06c463c87f70f0e2454489891d165e018c5f781af15ee2b945188afd159629fc4c98699022e32a4188837d115a490412c8591029906be00080b3017e31e43c3891517ea12540d8830d04c21e340d742618f0e07e472985bc835f414424a8c190d7e1e146108223061e19441a780dd0bbd04464d98454817f0c3405f8377224d02fe6928495036202fc3fb8787122a2fa40038a89152a29a45478991150902fe8288ad50bea323c3f480bf18420fc45b78a89152a286c03d87a703f2193a059c30d000202cc0bd81af0392098424a87870d7e247411e8bef09ea407c0888ae515fa2b2c1bd82658f1a30648bd8c2103124312130c1c9035e05ec21083b1061a01643008293232a3e7c10a896f021608a424b848f1f1e3b540c283de8453266c8c441c9865610841d883951a4e335408590d301ea036c35d8185092e3b520d7c78b0e6e06c46938cd5092e) (ReplayFast.packedGroup 6 0xde48a800714d205a4547402d8eae0532005c001006e002c40a808d14c62c0455b8ae115fe18fc5248af3005a2be40078e950d3231fc5c3892b125a249444f88df107a2e2473591a907b645846af82e30cd21ef412883111c5900b65708aff0c7e2a444c186a5005a24e449b893d113e2f1495088c718fe1e5c1f583f7027500b6548878b0e6e2b8457f863f15e61a941ed812114f60c446cd8909005a0444563820b037e321a016c5870cbe1e7c11287470e3e13cc016860907ca1ea2088c78b0b4223fc08884031f1e07ec284875b08bd04462d0811102f904861ed836b03ba161c32f8c350f46089446092850f79044602983051ac90236005821b001603b40058237006e002c40a87250f0e00041a9808d239a24545e2863f0f2e0fac1658549171a2f3448e88c712262e245fa86a51b4604ec0888ac315e229141a68ec7072628a4074871324e5044648a8b8d178a18fc3cb8ea71b460b2c4898b89123a231c7188ca70d4a07f40888c0f024107f648a8bc50c7e1e5c1f58b8d06d6087c3c68029125208bc2d885b903fa3b1c3758cc0845f1ca44c741fd81d2067e3758a14811b205451b86eb2285002e01b800b16022adc5708aff0c7e2bcc5318001011a0efc0cf8af9001e3a5434c8c7f170e3314495892d124a1e3441e8b890e221c3c1ed8c871abe0b8c2798ac70cb619a43de85e50b4218a430f83111106062463d8e2d00f6146427d419f861a2b8457f863f15e6260c35287370f16041453d83110356067c5638ff7041611143cf81bf881e1d1c0df41ab835624e449b889f03973f244dc41ab8cbe18fc3cf81cf0e8e30ac461419f8f161cdc2d0817d07d63e3c60d85e7044614fa0bec5a111fe1e2c029910d0cee359413e8c7d0eb60bf2082c737061a2b8457f863f13061a940d08ac71fee16140718939127a111444f88bf118e0c5418b8ee100921c5a071c36b077e06ac0e7832d118102365708aff0c7e2bcc5318001152240fc18983f1000e009c495892d0d4624dc111883d01c636641ed868515f23a5434c8d611dd638b40cf400b806e0004352800b15ee2aec5818ae5131643e4533862f0f0e38d454a8915122624745c68bc511de4a8459788c71e161e5c16583eb1d4e04ec57e8699072626645d4885f11021ee408285891c9224140528a7f04b20de462e81d9083e02343a58d3082771bfc4e085270a561a1c2d8865b0b06161c02940359572001c541400b806e000400583bf021200d43c389151236244c5c68bc511c22e24031866102fa2b7452d8ae3157e495c7b090e324de07040e58a7303ba394c56f869913662ea432684e9229a04ea0eec7370355072e3c3891300c62e247b48915178a3d845fa83fb24322dc40de41c1971a18d462d89b883571084195878b11fe06fc1f4908f0e8e1c742d382a10f3d05f601b80350f0e244c5c4800b02120efc18680010d4a05f40d5828b0a9207e40888a5683571e1c48a8b8d0cc22474463891300c62e245e286ff0e6e1c340d58af515923ff40488a7d181a08941ba89a0835723fc31f8797039e0fac32d910d0b4e014a0bec0370016042401a8787122a2e34330891d118e244c5c48bc5000210840be828b0c7e0d4c2a487970596295c5618ac507d60fe400e90a700da1ba40fa876882fb10844898b890dfe1cdc3c5870d037e23fc3a390c5211e1e7c28485a7054100d65ca800b006e04240be803515be394c4b98ae314b62b7436087a103ba1e1c48a891b123a2f144708bef1ec200e44d9853108aa20340fe81ab14e60c441fd8ba90f9e1ee412c8bea83570efc763917308e62d348734035821205f44b98ae314b62b7400087370f0e244c5c48b2f034229cc18883fb253e00d431a858711ae19b471a8844806b1e2c2e785a111fe00d420781bf0eb6359440381ab00a506fe47f908f0f161c8438f81fb06da0acc287840305f106863c587370382108417f80a522022cec8cf82751f1d05f62e7830d00021a943c389151236244c4708b89165e05f44c38a6515ea0f6c0d08afb0d32357c6b08eeb0cd2103c0d78a7d06223b0c13b88ad0b462fac2c488790dd212c20d7c78d0b420bfc05291011f1e142c260848d08d5068648e88c712262e2437f87370f161c342d088ff0342196c0298623035718a429a8f8e83431e2c3cf81cf0e8e18ac1d6872082fb247446389131712246c4708915178a2e342e783bf061a07e463f863f179a16843c68729194e1e5c71881cf07d60b2c32d8053014a04445308a4f14be1a64775801d07f609dc45a85a317d606ac43c86e9210e16e2088c915178a31fc31f87970596244c5c4891d118e38c46538b8d179a23bc9508ea7069a048434c87491dd62ea40b481110f7a162444082e318dd04865e6863f138229e42958f7b07f616e407487a8814b1084763829080a71e3447f86290a22143c19983ae801700dc029800b0f0e023c0528a5514ca02ce2a48a56814b1e1c489806317120c4c1bb8af515923ff455c86d10349023e5418a930a922a12029ca5b15c60ddc544400b806e000435280530016255c52a8a6514be294453087870c7e0d4c48a891317d21e943d7872d178a2e243338b270f5a3baa005c0a506ee2bd457d8ab90f0e2454489891d17ea2e245f783db1b32455c775808f0ab2170c73286e9103e1fcc3e3800b154d0296541907d1526))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4013c70b221d00462c38b010cbe2bfc3188a630d8a2a4481f800707e23a348b189251082248423b87010021009601180170002002c4be8ae11602197c57f863114c6009440a808d15222be40078f8f198a3e743a3874d0e9e230c49b87a3004e2b1c2658e7706221ef2013c40f009a25f45ed8d950db616043a1807b004e0bc41ef818503023102013c36b103227ca012c04d15c2197c5318aff061a116c53d8d3706222a440488ac7004a2be400784cb198900963ab87370f161f0a00bc02315fe2b840128ab70c7e2c0453180010016005c40a8a91011a023c0078ac71fee31fc2c288a912562494497889f117e2e244638ee118b63da41128e0700d1005e57f8ae1156e18fc531898300021a9400b800f18fe24ac497889f1086231c008897901ce29ec563831113fd00461868a6315fe2a4419a802701d2088c5168a1304220042012c00100462c040058025102a02340a68a90804b166c000804d12fa298c57f830d1daa116c016865114f6003c01b8ff7004a01445484037800225f476a86510b362bfc5ed88e71aca00640c186210c46245c3c685cb01ba0cd2011c00b0002008c52d8ae312e62b9401b805d102a2a240468adf01fe2abc0598c51157e070448a40b38f0e2abc2c38ae30c6a25cc48a8913178a2e245978e8104261ca41c988e90166196c539832b13e63b1c7df81350a9635ba07fc0230002002c572803700ba290402683c481671a6c94f88631bfe16ea02ec97315c6296c0598aaf0c6a161c3c3805d18a902ce4b98ae314b60004362804d153a116c539878706222454489800717122cbc0318a890d364a7c0488abf04a616345ef876124822e7c4e2409192fa3e3c5ed82c70a2e31f450480910ece1c0a01bc02315ca25cc5718a5b0002002c01b8aaf0f0e24544898bc5000e2e2459780631ec22a24059808d011e2b7c55f925713663da40de869b037e29ca059cae30f0e24540038a89155e2f147b08913165e2e244b9801712f22b7c0738a7313662afc92b869b11e100de0118ae50016000401b8815011a053454440378b360004026897d12e62b8c52d830d1daa116c016819b0ca229cc56f8787122a244c5e2800717122cbc4d98a89253e1e340c480ff0c46196c11540238016008c4c38b0314ca00dc32f80b315723c0c316878701d21c1c4898a2f01762e241df80090f46212c73240b380462c0c01b865f0002002c0268aa70f0e244c5c48b2f00c62ee43cf87470166044637a8a4a8167103c026897d061a3b5422d8e651f1e024409783bd04d902464be8ed500ea36541638cf7184d00de0118a651606261c000800b006e2ae43c3891512262e2403180b3102a2a4c046808f15f62b247fe903d012249bc60682251ed2170c3de8311173e046492085ee81671e1c4898063165e2e2448a8ab91606261c186801715f602cc4b48a930d360c440738ac9207a0244920819d173e3012073c8e71aca0492059c91317122ae46cc80b30efa2b22059c5a10d3e04ec53e403780462c0c00580010f0e244c5c48b2f006e2054046814d152500de2cd8001009a25f41868ed508b600b43288a7d006e2b246198a9300a31e3407f403797b6239c6b280190306188c310878d1416280c549402380161b1408880230f0e24540be8b8d1576262c0e58a66804700040058051006e02340888787122a2f140478023157643e45338afd1c9231543cb87930e5a0cfc16580e71159008e3c3802301662952011c78703b2008c33281cd194e05a20eccab50a922b120b4c1691a5e23da0e6d0a902d2422a011c7871226018c5c48915178a1e341958421039a1e5c1f58fb907c2063c8e389550046006436c84c30321073631f908b210a259c4998663181a1d1c1f786d903b235f20dfc42106561e3468285a704e2258461d8cbd076600548bd90c4811f2f6c1408c7d050e027433c8124806f044402888150002002c362901b1a022a0c83e895f0f0e0d4c046891d011e05f43948037118e0a042d0828313e603ec09a8c291add04460288001001625f40268787122a2f1404681111f1e05346b887290552335435e8bdb18fa37d410b417d8c6224744638bef12262e245f4865f0e121e7c1128ca71c6223ac30c88f70f490536026859b0f1a05341548c210ca203fa0a6c78d0502345a088c0010016014440a804d146e1bd4540408d8aca24a434240518002002c0888787122a244c48e8b8d178a2cbc03188c7011a2aec87c8a6716e6332c3cb879325420fdc7538afd152a1ca4396897900a229fc0be814d1f92235a0bec98b1c922b2c9228b9f0ac505361418124811b00043c3891d118e244c5c4830d03f2005c04683bf12f20424332863f06a615243948051039e196c0928ac5039a05a452b41258f1a2f6c2d08c7d0032063c3148623024a14d432c408d8f0e24545e2814d14aa29442a48b2714ae04ec046414d922a2fd45be8007006e023c09dc6251171005e3ab8737002e1b4c3424111861a0004005897d009a3b54500845b0f0e24544898bc5165e04445338b7314fe001c54a8f8f027635c43948cd51a4e0ccc07c8703030a103c35680da827701344828651061e03fc114830682231e1c0cd8001009a25f40fc8651005a02343c6818909ba03fc311806510b102363c38913171224545e28665006e29445278a611b322ca43d7801d17fd) (q (ReplayFast.packedGroup 6 0x5a2012c001074600d446e893701c225cc55f8a8915be495c5578e6707e21a647759107124a3d844d980250f5903861ed80e122ae36642e1887701f6198c8b0908b02d103ee5628aab0d322fac6af855522c503865429161151d00d601a8007151241dc5479003068237a206fc4670d6a098c1868a1300aa45ac1d180b30e6e037c5818af715ca2aec65f8acb1c92038400b802d09ae229c4618e2b034a13dc08684a10ae2134427540e195962c0c1318813152a0384003916309ae229c36481a481bf1cdc233830d1426015435a916b074602cc35280df130e3ff45648ae315ea2ae481e80fb077e005c3168121127211143bc863881f72ae44c38263061a204c54980e1062618b42228efd039e1b1c6e988c281bf1cdc37f84cf0746119c05986a5061a0e8406f897b15ba2b0c5598ffb068218fc22286f9190e073c11288e3118223ec937875481bf119c1b580df077e042400b8635005a229c49b81210cda158424c8abf0ea6341c3de402d971a19840164017802e06c206fc73708ce1ad4131830d142601548b5881301be0c4c00388c3126e03842b080f509321b1c3668abf155e1e747ca40f589ae18c40e740e18f12057c82d807b0a22434c08e40df8e6e1a944af8a85151241dc541907d068211145d988c3039d02ce1b581c915aa017c81480af82fe31b48938007114e230c49b8d9900fe2b0c5508ffb15e2321c112874d0b861fc474c84d51de606a4346407f8dd22a648b08aa280bf2b540e4830d0e6e06c466a86bd1a4e125c86980f5047a042c76a88bd056e26a48f18bd10355010e00084670746012c01591f502b20462017c001009602cc5318b0115e602bc0218a2d073e292403f805f02f604240d080e9005d017e0598b0115c22bcc057804300fe197c57f863114c60004516839f14922f3c81f83f11256248444f8e951f92017c55b407f80020e440258a63145a0e7c524830d038216945708aff035e2f3c06f8ab70c7e01fc111828d052a099c02c8d65033a17cc09a81330032142c04640df95fe001c49b8d9907b60fc41898a2d0b9e16ac02f82fb15f2003c02c86991dd61e547cf840f082a24ac11191010b8620e44448351089a037c3f14043815e02cc5798b0114c60004025804302822b8457f836b1d8e2a440048e8d000e09fc20a8417126e0e9c1ed85bb108d010e1c88b011d8e010c548813b001102be0598ae115e62c045318001009600ac57580af145a0e7c52480e10cbe03ec030819d0bea08745b58ce50afa04ba07dd10103ee24fa070ca63000228b41cf8a49009601840ce85f519ca359421380fb0c2a19441ec40af872204b470285f7197215a40708653013a07940f88171071a372c02a827f015e2a92070ce051aca010e0968ec700862a42059c00100960dac09286a501fe02cc0a6895714ce299452d8a5f142e2a6c32f87a50dd2227c5298c79104632942c389750c1216c40a480e10a3a11444a2868909021a74460886b04120cb20a6c0b3000203fc09283a3146228945178a29129e197c318819b104600b437488c3126e1a24112814c816700041c8804b024a03fc0bc830d038216840de8a5f04c202cc02c8603232a35942f585ed026a404a059c001009605e40d785a107220c340e0819d016604d40df81330912023428592af0032099c8fe86bb05761d9c85041c184c648ca0dfc1350e6e1e248f181ab06da1c842be82b0816716840598d650be506f6000804b024a03fc0bc81af074628c45128a29033606f441141af884206ba0dec001074628bc31f8341129e16840bc830d00962f3c5c98959126e24ac49686e907b6455c6cc889f107a28742e185e502d239ac441865b033a17cc40e8135037a28ac39b91e309c61b0c1b68233026506f63a486991c5a31bc14f85ee83571cdc8f18774833b12dc25d92af2201066e00083a318f206063748a1c81ff00040258ec701fe297c680837323d903fe000804b1d8e04b405980ff028204941c8846706e604ec6368027804e05fe05f8af4804f18c40c08af7151a4784559922f1d1a197c66383130b0e078c492847702fe009a0c0c631224a001c49b86e91552455c7698169800e24dc4618923029b0744034413b8d061694186812d1aca17cc09d92af0ad613042ae80fb0eea30840c389ee82770dcc34185a5025a35942f983dd061a37cc88087810982187c00c8bab17ee0b62097c1350ca5049632e802b01fe00041d181198966289a07fc00100960e440968e051d8e0b7465c8569255e37cc07d89db016635940e280190c0a0c342068cfe8167012c45e804308ce2942058c631155d02461e28a40811b12dc6db4035806a295202ec04d19aa1af426480b080a302d477e8b29150900c62168030806f36843cf402f95fe25d444d88ed0b0e2bcc4c18af9001e3a5434c8c85102e1c3c1fb83f9062a27da016cb8d005e25d2012c6470e5a1e62011c78919b5005e3c6849309123e3c8628029031242440c84011978a23bc3c9870f0c562ec2005c6eb0dd228e2000c0170046009455b858715c22c0432f8aff0c62298c00580010022023457c800f005a31fc6628f9d221e0c5418b89250e9a1d3c49b84f9000a21a43d181d51bed00460118025156e005c5708b0114c6260c57f800100160c34008897914f60c4401687370f1606aa016c5870cbe2bfc57c800f198a) (ReplayFast.packedGroup 6 0x1e017808b15de2b040038ab10f0e152456d4007805e022c577800700562b04335897715b618c43c38be90f49001e00083ab06463554045802b12ee00bc5608a8b15de2b9c56d8ff312661e1c3a387510ea63ffc4898be90f1236b45c48d0f0f4a001c321919d057e074a045c02f01161b8c57b8ac3015e2acc3c3854915b902be000832315863df48fa830d0e3215fc28c878715ba3fec48a891317d224cc6878bc517121d1c72c8007044a1dd44eb87391901022e3718a8c805f00bc025407f805626042728974805f00ac03f802f0f0e2454489891d171a2f145c48b2f118e022c5738aef15b62a2c4bb8a7520ae2ac47f891571b360f6c18c8c9d1bd61d243cb8273100211ea045c2c9005e1b8c4bd808a80ff012c7be80010646109c8fa830d033a048c1628787123a2fbc80f8915178a2fa48fa802f01162b6c5588ff1008e0d4c4ef85a11aca1ca42f9813500fd022e3c3891d118e244c5c48915178a2e3448f86e3151a2b745598e5906a618fc5938d991c6236ac26c84550d5e1ac435385e5121616c43d0877b0f720b9417487d480ff478c21c40718a1e15ba01ac5e51c0217c2017c04b1efa00bc03891f502a6202400086e315ee00d44f34071800200bc8fa87bb00bf193c7104055800204041ea86510c9e31da025d1e715e900be0178f7c808f00ac5778adb008718c45a540358dc605f456e402fa3ea00042fa83230e320674016849116d6339409a86530abe139a016c0010bea0c8c213819d1aca3392015c3370001009e21e82b302c9009620b8eee804735c43c98635155d00765e68966802f29bc2a48a6c801304346c540078ce6105c3d140038c6a273c3c94001802e0004001804b05ae02f4531839f145a0e4400380170002000c02582d714c600245804007800e2a4200bc0010006012c16b846702f20e4440a8a51000f32dc3038f930eba472a001c02f0002012c00e8aff14c62c045798ae1158e3fdc00b8a2d073e29240018007156e03a431f8c91229e226c5488b89020a458457c4007861a2b845798b0115fe008c5e288ef000e2a441638af9001e3a543ca8f9d23520fac3c690be80472b1c5708b0115fe230c49b9161190e2be43a38737183203d4045400394c60004579804b00562bac3728aeb0d2216ac4c18aff00462a440018af9001e458449b8bc5018e0ce44ee40238d220c4c00383f122da230c49b87a3184a1ed4485886d125604fc46a8839111216442f882270d6e0d440728246802f008c017801d1fee2b1c5798b0114c600040258017154a009437680bc804b2bcc2558ae115fe009457c800f1152283c55b81c915210096255814115c22bfc02f8ab70b0a18fc1858105128e399c1a280eb1522105c20a8b6c802f008c017801d1fee2b845798b0114c62bfc000804b0722009440a8a9108420e5460c8ab70c7e005c57c8e95008e0ce466340178c7e005c090802d126d009626786a502820dac13f83a7109a22c437e4023803a2bcc575806115d600ac000804b02b21b9c05e40038d220dac07782490c62163419687310e6624946d180030f2e0ab419c8888803b007452f91ed0002012c017801d14be008c53386e314ba285c52b8a5b249a29944ab8025092a06c431e913522c224e449e88bf118e009c01a8ee304c900d6000804b14b6051c3448a9b04c9009e0008179092a06c431e9161126e23bc49c88df179e009c2c680350ca2193c6108b6f00f500d634c905100020e44025830d03823a242ef8035094213846a886d4806b125460c872918421c3c7db80f8804f458449e88c7126e23bc49c88bf0d32399c6f485d70baa3d5c061831f028e2fec14e402594ae296c9268a6512ae1e3c2ff88230c7e1e944e488bf22de321a011d1ed14ce1b8c52e8a5b0002012c1c8802315aa12546fc8d0100e2181a011c4cf14ae4934532895700020e443c78a551cce18fc3d286eb113e22fc5198ee11922175c2ea84a30a46037408686cd1dce278a00ec02f00020e8c0218023144228945188a290302198c000804b0746253c51780250c7a458449c8937117e2f145c98da31366007427480270b1a09942c28822804f37a413d85d4804b133c33180010746253c51784670d4a0c3402587371832208c2c283410c7e111411280e302d22f3a011c0430d4a000423383a3005e012c0598025004640a423383a306d602bc0848c6d02fe0d0431f802712f62b0c5508ffb15e226b422284d3190e22a43808f94804f009c49b807e804f18fc5c68bc50f2e0d1464886e91531008e00083910096119c0218025005e0e8c05985fd00461cdc18684210f161f0c8f1812904023f140b882890d79008e02180250002012c01783a308ce02cc636802700450096000804b005e0e8c23380430166037c0128b0315ee2b9455d8cbf1c922bf41a086991112205c495889b0f2e0d142d940258002012c017804301be119c35a824d099e0e8c05986a5004a3ff45648ae315ea2ae4145900f15f640f449c893d0d3237a444f88df118e1b5418a833b062e012425689450b6900960008467009647fc35a8263008645ac01780df0572093402a84cf074602cc1868391004a0cac2108109072a00d401688c3126e03d47298560806b1e341f082cf1f1e063c0d98190804b010c3528001074600bc012897b15ba2b0c5598ffb151a417c1a08445044a))) (q (ReplayFast.packedGroup 6 0x61c30080db17b6178c14741598166268c2b2413b82b204ec0428787122a2f140b4c9df02cb3fc43778a9682b3001c04281590d8a319c3c3817d0bf1056e0008a01076e17dc08081d7035a4714329415982b6056208ac0010b3604044d390010b96262408a415b98c600041db81650b3604ec0278085000e277c3ca862b07d6056c08090011df2172c8c2898909fe118408a861f0db2060c7254165810a0b8402a815b8002021402c8007076e224c5d0824d0f0e244c5978c67010a3a5c64e838682b30214170413b8276056c3948159010d056e003808502ee0b820acc085000e0b840a6c001061a05344a087810e31054e55d817d155d02c631a80b08277021417080010276021400381530f120edc4b8830d16e625047c48787122a2f140ac87291b5a1cec3c9815b00b22e84676881316ae14444ea415b800218ac042878712262cbc5c4800710ae08c400b907d0b4e1d7a0acc75706c9054e00087570f12053400d8dad020619444d38470803700043c4801b0e420db47bc91852046040c1558096829b00043ab809906c904ee0428007019e0b82099c3190891033e00085a10eae1e244738cf71c2e36547d2918502620634067412f800216843ab87891356365441d412980020eac3508cc8822700041918d190e32140424885790c9e1512054ca1b14d202a4542408b80020edc7c48361011608c411d89d481a300042d3823101a1006e2cd878900f2193c00d40b3a2ee0002043c0870f0d02160008007010a04ec0068787122a244c48e8bc517122cbc0318bef203e044c094812d025e141c0998017029a02cc5728bb31575053618c8acb157e41a4562808112ba218c4e84017802e29fa099c7570aca1a1439b81b105e20e0c36e84db15a504be3c38915025e02cc5728aef14fe2aec87c8e49242902ce0598017802e29ca089c001010a001c09d800d097e3aec0898c090a0e27f2089c78712262cbc48a8bc5000e277c0278cbf20fa42a40118deb02661684089869e82770004191813b02863d5407141438002048409d85ff06460eac4b082d700ae079c0658c88827f000419183ab12c2385c177894b097201160228c888277000419183ab12c212fc58681248267289463f8a1e824b00045ed828e810b0004003804d024a00345bb8787122a244c48e8bc511de2e24597806317de407c094812d025e04cc08b831901662d1471c8ae515de1044593808513be013c57e86430f2a1a4c3d783c309b21c4438a85530bc904ce0008007009a04945bb800d0f0e24745f7901f12262e245978063025204b44638915178a133c53f8a7314ea3c0472c80811b562c9c11288a10e9a1f046a086f1146904be3c38913165e2e2448a8bc515962afc5608a6f121e39646cc8dab164e104c76184d91b0504b65188a25143230cc5104129952a286c83b8a69150a1e7c64d8d4b0e8e12845ce85d2824b000402680ab07d63e246b4857f0e52013c3ab84408157000409083230756258402680ab1c8e0bbc12282d316650486000832312a104765eb80008237161c639410580023c646b88b850e520fac66a804081f721fc55340f981f2038a043c915178a008a009c0010772004a01cc0010e6e1e241b691850f0a48e42d34007800e00e404340c78b421e24057408780022bd42ee80868073000401c80070bba086a061c0c70181022e0008511036d00e600380c3007203ec04540ff8cc2259a07dc0010bba1e1c48a891317d22e345c4806309321584209879d01f603fc07c800a81ff00042ee80e30f0648248368bcd008503ee539895b008503e6000832307563554900408b8072030c00080070bba002c3c3891317122cbc07c80e30102022c37586cf193a28d207cc0010bba002c06084950102022c0d886eb213103d61e7800081df15141c785ca81d700041d58f1910ba30844fc86bb091a097a071c0e10bfe015c635800101c2015c1d58f8913f207fc24484f102d6038c35d40e191560002060c00107560c8c2cd8d55184227e424b864f183242ea01cc001000e17740058c790072030c0608786807300042d080c3000e1a942ee800b0042003463c8787122a244c48e8b8d178a2e245978bef118e038480f89bf01d6043407780ed1b320d4c31f87971c6203d401c852b069228ac0a185b881eb0fcc22a89c10b3a0a6a077c0010e6e1cfc0d8917b0d7a1224231808d047203dc0c380da81d737ac8a286eb14ed002e005833c81c32acc16890b0818300042ee891d17de244c5978915178a2e345f485cf01d6030447580e08183244c5c480250e12030453940eb80020eac2ee80eb140e2d1c077901f0816010c1079277155d03be000901f00863c845578f8b041d03ae00083ab06462efa074c5111cc503064898b2f1712245420980c081cb00047c4807b0cb20904000811b06d10236000917700f5008600083ab0bba16840108f1900ae2d1c24484b7011a45ec35d84eb0a163e24071c773166503860218a731df63272021c02b0085037e00085dd06460eac6aa89f91842125c3378cd5168d031e00085dd005e166419183ab1aaa30844fc84970c9e172c3378abc8187001c05ec001151a1bac2ee8a36815f3324000402f80020ee42fb8b1e800f012c0178007015e2bbc3208a8a815f02bc16440b38f0e2cc484040af800e00bc3c3891317121b8c045cffb02b5) (q (ReplayFast.packedGroup 6 0x22fc774814512ea4832045c00106461c6400383911aaa008403285dd09ae18c46a791f50b1a15fc0458d1f009e277c64a8cc51f3a249486b893710d20bcc24c408b800218c41868dad015a4abc3ba87470ac2331c49e83eb118e3a745e4406580ca008404580c101c6002a045cf7d00cb00042ee921f0002177416280010bba47d400080210bba02440038391029217fc0328d4f020e142404541078cc605e44958925125e227c45f8b89118e321c502863f0369022e03c830d0f121ce40af905b2455019600080210bba02440038391029217fc1868f89011605e4492892f1712231c083806511e6139c2b8857d255e05542254107829203441868107000218ac63d865903721d145f986290cb6073a0bcc04f13be31fc2238ff0820f00047c480d10646041c77c9129019a01ec5ae81bb08361e8a083c001020e187c00a865b1925022e00085dd029203442ff832302f2144428788f3099a139c3b78671011505e600087891f1203440bc8cfd041d05e600083230ce105560fa868d0d1e198c834414980020c8c38c864f027a180416a89f4827b000419187190c9e0f2c18684910b96171409e835f06b60a342708263012e04fe282846a827b00041e583230e32193c24885cb03e6141467e90a508d612d464492af16be0062048c001024647d2010c001000e0084048813b9a920034005413594820e6c539413380023f8403a80e4823700042d0805b005e17dc0098e751bc2269c0ef862b0c9e262403d89df23c624d2048c0010042001c2ee809101910446539839d1449032608c839d1a4629da048c0010bba0084012c00d23e900860008007072200940108f7d01be02445038b470b4a332433f87371aae002a048c0e1001500860128f7d0042002a038c5a10cee2c4a016ca41074a2892012c001004a001c2ee91f500020c8c21380bd0bba0c341c8819d005a01c4058921f0122347c02789df124a2e2443482c51772331432f82f301e22812048c0ad0e521fe404840bd8002463c64440ad8afa1d643ba409180021ca46d68d71081624bc46382c51772197c207868903ea1dc2038c0010bea1c642bf849109cd00b60008373033a133c2ee8323084e0e442d0802d1aca17cc09a80190a8e15f401f804f01221d1c2b38071124a277c3ca862b07d6187c31080cd1df101c690f8b891a3e01c4495889f058a007400088ed11b62e242e78d990f42103c20a87b50caa358c2e18883089a093443b84b10daa2bc45598c6f07920a7c3e588168123000401f830d0eea15bc73d85370a1631dc8819060810b1dec190831f19de36fc2d8814908ea0e240444071809e2c9c4ef879521f218fc845864307e636644b38090807f1d640384035807e0002012c0bd02a9005e79a8000800f005c0428007154e027408840078002005c0428007009a2ae45818a93130e1b1404e83bb149628bc74d891512262e2459780ad004a161c08d8a7d1cca0c6409980c9173e2f9c76180348237000404e8cfb009a45ec09f90070cfe2e0407140ad96062b8c0568a7d18662ca48cd8ac8815b027402680ad01c5021600b8aed010a22ba089c6ef15d9021600b808515722c0c54980070226161c5768ae30cbe18b43c38b950e0e24545dc869311320bcc456411395722bb45818ae30f0e2454489891d1712231c6cc811314fa0cbc2d0869e82272e245718aed1606261c1b5813f23f202b45648ffd089e3032056c00106460eac4b085a70169021600b8aed010a22ba048c4550f5a0a6a042c001002e2bb4003808501323c42022c001075604845bb80ab06de015c7c4894b015e0bbc9258044810b005c5818a93000e2b8c042865f0122244453e4091800204fc1d5812116ee19fc1b7810b015d0216581808514fa244432d8b251ff90216000859b075604845bb811301560dbc02b90151f1202bc925809680bb22dc5264017800e04ec02e86c50f0e24545c680170162021c0a987290235005e02e8787122a2f1400b81790f25005e042805d000e04ec3c38913165e2e2448a8853171a056439486bb01d605c4236907f002e3fe407f872f0e5a0244632813d082637ac59489bb07ea2f9c3a781db015904f60158a8304322a12048c159027a41f202ec007010a04ec04e816b0f0e24544898bc51712018c02e87291ae202420bfc001013a1694909828e82f7103c3d1906282f304ec042800712262cbc5c48915178a32fc83e817924be3274594824d175905e60008a970f2a0fac8a485a7013a0c8c1d580b501d602e483487710dea103c6068a4082e3000407586bb204a45242d3809d17b60a3c61b921305ee37d449d818b0cf21882075c0012292169c05983ab199211bc075413d8e5218ac65f908b0f2203ac92f841316520c6481340eb80021aec81291490b4e02a405a80eb041e033431091c50d0207bc64440eb80021aec7c4853d091a11043ae804512a902d600083ab06462f6c8688302815300041d58323013a016c075882d17b617f204ec00117ae336411f852110ae308202ec00102d6056433f897d1f1202cc03d8103064e083c9358cd5230a477c7f080a90002056433f8cd5230a477c08580b312fa01ec0818601025a171c0dc80db027a027c04e805d0e8e014405a84a515c902a60548a9482d700044be8f89016601ec0818327021649ac32885cb01b2171c24783b9230a) (ReplayFast.packedGroup 6 0x3a5a03ec165170d01de010809d010a01440038391005a00dc2fe80db01c2013c63380a9061a03bc03b80f7093e14dc2a180ff040203ec03e816d021a3fa40f681ef16ba33fc31083eb004635b449585f91d2e0b4420988bf1caa29ba07fc00101de008404e808500a2001c1c8802d006e17f406d8c6701ee150c29b849f00ee02a407f925100fa05b40b78443020e0da207fc00101de008404e808500a2001c1c8802d006e17f406d80e1009e319c07b85430a6e02a48c280f3022604347f48b5d01fe008c49589250bf23a5c45f8b891dc626ec5374113800205b4221900c820f0a2436d40ff9bda188207bc0ef061a00843ba85390a7615c40328085253a001c1c880a9005a00dc02885fd01b601e415d8077013a038402780f7040203ec03e816d1fd222745ae86210162008c4978def0bf101f6070804f01ba01f4011819904b624945ae82d117b901f607085a708d612840b4892b124a22fc5c48e97236201f44dd86ef21fd03ee00080f31a1605b207bc0190d0209a475f8fc3081e3e643cd8b5d0c421e8c5bc802281df0004010809d005a00dc04280e1000e0e4402885fd01b6013c0548f8901d639ec3a28c770cb208ec8f780dd04d6058413486d90ee210bc4a684a1081e07c40f4862104b62aac04d8c6681d700047c4830d0eea1604050902f057a2f2410190f300f5036e000830d02ee36b407e8203212a05b43b1924e80a3000401680370042027404280e1000e0e44054830d0132053406487750e8e255400083d701d6319c000804f01b6122c85d862b0c9e01444ef40db800204048c28d0b2002036c1f5818d0f2a01465bc805081d70004027820102023e2463b8cff081e07a40e3862b170e319a064c00107ae04040648c770b02080c81790948193000429d8539217502160008021013a00dc01680070722133c00685a90192044406c85ff010a1d5c0754085800e00b408880c9004a18fc81585a9009e277c4958925125e227c45f8b89118e03fc3e887d3025a1a4c1ce8085193e29ba075c0eb01de12e470b40ef80020c344a08f8901521b6470e84df05121dd41b480f71b5903ae000830d128202745d091ef102603ac25c9079093a1dbc27840eb89da13bc3b7853281c72eec00040d9800202a4186809d0132350402780d91f12083425c8d6b090e1dac36f84eb05ea0a2416d890706d10366000810b0afe12443ba8747198a193c0774037800200b400380371a920034010839101b202cc0178f1902b20ca47f091df0e8219fc0b840d98002001c01680371a920034170405d94960e6c53e40378002001c016805d0192008404e839101520c3401b805902ce2e848c5829501ae180c0128bdb0032038c82a8fd701b1038e2d2910a81b3180c2d28d6f20aa35942628fa504b607ac94540d78002035c06c835516a207b40f08bc881b300040a680990b4a0c3404e871900ca02fc00c86d702621e14245867f027d035e00085a501ae46141aa8bdb098a00642f98d2103ca2f2206bc001029a02642d2830d013a1c6405f86d70f0a17cc33f8d64817f000403285a51b2a1dd404b849b0a76288c2e540658eba15ec3ba40378002001c016805d0192008404e902b0b520e4405485a5061a12fc75d8b77009e0094032918511ce30245ed91af0e8e348401b8d6f03c242545e4815d07d612148c691f7125a13cc282883d16aa331456f40378cb600dc6b240658002001c01284bf019202741c880a90b4a0c3403282ef017e07b409881e1212a2da40ae8f211fc60a2482e40658b4a01946b740c994fa0e7451740658cb63aec25f804f00ca02fc33c919b006d02fe4aa891880cb3aec02785a5013e1d742be86771b2a1dd478b8e7b01ba065a02ec00100420274016812300ba319c0008007072202a405c809d061a2f6c09185a500ca461447384c51b2a006470b8d210be61d1c67f865b0cf20fac3cf8939126e227c5e2918d01f62bb205cc12b024e476a032c0010246001c1c880a9013a019407040a99c4a0002032c001013a0c34091816717b6001c1c8806512aa00646ca876304d203cc6ee8363047610cc15d8ebe80cb169403284c51b2a17cc3a3865b0cf2331401b8aae80cb000409180f301b605d40f4818d19fe008c1f5892b124a227c42887d71a7e0e1a02ec0010246056c02a402d8042001c16b802d00ca048402e402d8002008406482d7000e0e4405f80d901c60564054802d012202e405887830cbe19fc66480d7081e10a45dc895512723d2c36c88bf165a2aaa06bc0011e322ed406b846508d230f435d40b9800202a4059832301d604a461087410172102c5f981ff041e1dc4066842919e6473c31040e182262a9a06cc0bf00420b5c0a182e0817f000419180070722355405f897d13f102fe01080c9000e0b5c1c880bf06de042c02282e0817f0b5c05f40c98042001c1c880c1013e27ca060c0010646195a05fc12105c1024652583a5145d0086000802115ea001c0488a2f074a292c2ee91e68123008457a80bf00020034070800102463df2032ca4d074a28c2012ca6d073a287a010c021004a0192045c00102021f2412082930002036420580f480cb000409d8006804b000401085dd004a03240034021804201947be80f90015019600085dd058a0004015802100ca17740488007243e135c318808b136a1e946a78119113e)))) (q (q (ReplayFast.packedGroup 6 0x340938421020a08140f09172802b012c00a920d1efa003400e89df178e078a023c04b002a48347be800d000e0efc3c5801d008e353c0db81e3122a2e345e28c970f2e1e4c29581b4808f00340258015000e3df4906801d0f16025401080a50b0e078c48a8be9171a2f142db883500461abc0234015a3ea3df40068007017205e40e4818101aa074c2bf8097043a00540f18913171206541458b02832b001c7be91f5017205e40e4800d030215fc0e98097043a035400a81e31226018c48a8bc5009e06543c68d7103e506567be80d5000e47d405c8051024205e40e4810b001a06042bf81d3012e087400a81e312262e24041809502ba35fc4938195020a04745de82c4802b001c0e48179012a00342108015020a429449382b907bd076e05d8ae2838b2ae40068a2f000e02e43c682cd15923ff44c24171800e044c04a804d001a02e44be8155016601ec00b8101055206f407786b9021618042e441318722003409880070172025408980db1a92049c790906103b505460038095001a040c09381bf026205445ec4017812a02cc4be807b020206f409380b9002e477c0928c371aa607140c2817082ab02e400b878b0aca1cdc3ab82f103620e5c38f86dd1b662c64289411d8f1a193c282861e80bb017408e89eb184204040aa41b7800e02540068b0f037d067e489806317d2010c253415f836e172a09cc00d033e28a206ac00701a71e2c0af81c9010607740e94085812a1e2c2d382b5221a357430e872718f900c6003878d001a07c41cb87290f2618ac31f813924ae196c834925f19362892000c0b9012a049c08181a908422f640188f7907be00040694073800e02e43c58073001a496c15a827106de178406a80850855079e00381ed03d1029e0f38c7c804f025405385d1004d05ee010817a83af3d740f3857d097a233c27585c101dd01960038095001a02e40e4818102f20c3404c806518fa07bc033414d83ae05320f4c78b0172166c1e388ff1f1e060c7bc81e8834302543c581a1084a186a0f9c00d0fda2afc3358ae4805302540148f79035105ee003878b001a014404a80d111fe014c7dc803d0cb605ea0f8c78b08460acc0e04015800e01440418095001a10847dc80150dee0a14493844a83df249c08241ed8b36001c05c83c7030106de327865102aa01f403d412d831a06dc096870504e2091200fc0b90f1a166c3c24001803e00020f5cd87000107a621d800083cb07cc00041e393ce00020efc83b000107764cb800082c7058c00041db895e00020ecc9f50001075e6a0800083ab092c00041d3876a00020e8c4310001073e6b18000805700ac3d241cda4d200020e5c02b134907264f48000838b088400041c1973600020dfc20f000106f6193800083772f0c00041b792fe00020dac02b043106ce0ff8000835f177400041ab85be0002041c083000106a6723800083430c04000403d807a00020cdc73f000106661eb80008297052c00041978652000204bc097000106368198000831746140004187a29200020c1d1b90001026604c800083031c64000417997960002091c123000105ce77c800082e3101c00040cb819600020b6c405000105a68f7800082cf45e400041659fbe00020b0c02b1169057e87a800082bb42dc000415ba11a00020acd01500010556816800082933e5c000413fa00e000209dcf89000104d67f080008263281c000412d960a0002095c02b104d049e176800082433554000411993560002089cbaf0001041e6058000820b2f24000410387560002080c103000103fe080800081fb03f400040fb9656000207bc323000103ce01583a881df0d9c00040e186d2000206dc363000102e61928000812b0ffc000409388120002042c359000102061ae800080fb0904000405d847e0002028c3b7000101061dc8000806f000401b85a724d100ee70a8a3a806f000447f82b5221a3b3439c815e803b3fc4371905e801b000400683b9000e3c7419283ff06c62734079848d0e821aea006c01d05c20004006801d8002048c0708001000e0ffc1dc908d0246042419281650bf247d400e8587005a013c4ef8c6704b6249406e8ef9012500b60008587000e0ffc192878b16e605dc0498729124a3a0200ec001000e0ffc1868343024642341dc91f512aa25e405485f902ca0424175879312562494497889f117e231c00e8c67005a00dc7f98a9f19c646c201bc6ef14d643fc01d8a98805b00042d383251b2a02e40798308804b0004003878d07fe008447f832f1f7229f2006c00d02423df2010c0010b421e341ff832504b9001e0008025005a001c6a4800d00b63adc02e8021072200dc09a80510bfa217417080b31e32308403d86bb0a7a1234079804102e6145422040518002001c1c882e101663c640b5897d020a3e2403d89250082080c5c48cd50ee2103c24c40258002008404e8007072202a41868037005a021407080510b5240ac08880590c0247bc14a8077004a18fc03e89df0f261ca40bb407d800e16a44958925117e2e243e886ef025a0e74535407780020274500814d0936013c03b8747198a01f432789f480fb000438c807b06ae19442e340778002280404c830d0eea02541e64051805a00dc010809d010a03841868007072201442fe80db009e319c03b874712aa01f42078cff07d646344928b890102) (q (ReplayFast.packedGroup 6 0x10a014c00715e600a4012c025149100a6005800d000e2a44575801515c218c4580865f006a2bcc13f802914f608d40ab8413137616542c98939126e210c5e28f9d1b562c9c72c824708aa21242f482591af20dfc0798147182d00a60038a9101ee00a40c08519006100d6003800b16022be474a8cea8063001c005800d16022b8432f863115d61a44563858d0086399c45f88891b1a2a1c62b831f095a17a42f8888b0f6a15dc6068c0309ed00a607b81810e7201e4028830d084e02f43ac8503245a1c8a00ac00d000e002c5758b0115e62b8400a8029156e18fc018893710622f14563802113bd00c6003878d012a00c447f8021007a37045634031800e002c05c8af315f2003c74a89df1dd624b4207883d247a0f82014c00715d62bcc00c8007002a1e3400e8a7b0b36056c2d5809501722bcc5758691160201440e480830302036c111864f078e07640f28af9001e3a546bf8163023a041432d840f18fa1e8c86a85470cee24e456388d507a2150200ec15b012a10847dc81ef005100560038af315d62c04548801514f608d400e80350062006201ac00700c22baa018c007001600345708ab70c7e2bac34884cf024628b401a8939126e24f444f884311122f1446389bf18fe36ac72c803100da1abc3dc88910b7209644528088806b001c005863f08262bac6cc83db0f421d4c36785a30b762244018892b125e227c42188c7193a34440a281470b7211f40444031800e002c5758dab000e002c0068aeb137e396422a401d800e2bac579801d003100b6003800b01fe010454881650bee046c02d816f125604344218d10804b001c3738aea803b002c0068007002a08d453d8a9115c22bac5808af304fe00745638ff7186645b40ab8939126e16444218bc51b56396459384550a4a17a44278259193a344408b80f2803b001c5798aeb00c200d402f8180802b001c5798aeb0032001c00a8a9115d62bcc0308007001a002c5708ab70c7e2bcc57586911602048c516801d158e3fdc2c28831005622243d1899f0782330a00ec0070016133c08180f715c22bcc57586911602173c0ce84271aca02f42a3857d007e2be40078e9513be33ac5c3892b0cd2103c20a88df0caa30fc2d1844d049a21e41a34015800e2bac579801500331b9c5244015800e2bac030810302790036003898280172bfc003c019130e002c0068007077e2c0c00e80150226292c04886f5154e013455c815102aa076c57d4015803a0064003800b160600345178987077e2c1c4b48979002a0e7455c8ae31a2a02ec386401d800e002c00c800d01721e3400e812914fa05c40e28895123a345200ec0070016006400683bf160e2bb44b48979002a2ae468a8913065e00940734019800e0064005803102aa0254016803b030e02cc00e878d02ba06240c88c212306023201dc03b003b003400e80311a9200b400580190d8a021c05887870e5224540a986bb171a20fa01dc019001602cc8bd807b005a003400e8057000e02e43c682cd031217fc05380fa806300640a8802d8032002c0b88007017200644be8f8f008e040c06d4019803a006401d800d005a013c0298d4906a600c2029c0070016003405c810317b225840654031a3aa2b6a00cc02d003a2b64170800d00ae002c00380b9012a02ac6a48b7713ca018c315878d003200c40c780530142075a029c00b000e31f48058f79038100c6003809505c2002c055800d00ae02e407d910903ae31f200cc59b000e1e340ea801903a6172c0b68487032100662cd80070f1a002c08085c1012e47dc25c8fe30a1601ec63e80fb0382063c1538018805b0074016803b001a002c1708ebb000e1e2c56c81b71a921e1c0318085006100b600e82e100163aec56c800d00e6079c6a48062803b001c089800b002a001c084897900ca014c31a802d13ca0074006902b073a29c2016c635001600b42fc405380a2001c3c68081001a014406880070f1a002c02c8ba1015225e404a80b9004223fc0bb8053007a060c6d6849f0e36272c5a7846b01c50196003800b12f2014400a8109012a003405c80650c6a01f402789df13ca24942d481111e2e1fec06e817280fb18d42c3800b001a001c05c83bf0f162dcc75d806302221fec32f889b124a23040248975130210fc3c9406380161b143c3817d1226018c0f94065800e002c2678051002a1e3417580650f2624ac49288bf171201f4040c007012a003405c810701b603340f5407d82f6001a032c00d00a20344005800705d625e408486c5077e18fc32386491fe242a4512811112e61e1c6b48915122605844778063058600c4073911f157e495c3498715022e2e7c2ec40319226018c48a8bc50016001c0108030803b003445d8a26802b002c0a6806480170054003800b15ea1bac0898a4a8017005400e8151014a001c0898725001604c41df80ed0f0e18fc48a891d02722e345e28bef11d61e5c3c982cb0e52355c03e88350a5601fa03ec007012a02e43c68081037a03bc0c8807d02b902060038095001a02e4066808103d6041a040c0dd010239342dc40a5802a001c089800b012a07c40cd82790e6e45ec0b38d5700f606cc0d08185003200f421a80ac8097166c0af4047820203d200ec015001a001c089800b18f203b407c801f1a921e1c48e813917de23ac0cf40159efa011c00a8007012a) (ReplayFast.packedGroup 6 0x3aec4ef892b124a210c5c4801914920e64004808f152100260008015137600246f540198016001c0088b0100022adc570863f002a3aec4ef8925171229ec6cd8af9125e231c718822d11c6133c362827f0df5005e003800d001600540008ab715c218fc53d8b01028201040918855158e3fdc2c2802b136222fc64885d501ba1284009809501c21b7c10a8eb08027001c00585850c7e29ec5488235186230ca008c00700222a9407b8aeb002a3d540a740118002050c00a4001800e0054000804d008e25f409d81bd160206fc53d810b016601ec04e8a4902d600445168013158e180408b82af0b8e232c54881b9081e05540334013802a0004026804712fa04ec0de81bf02d60274059807b17b630dc092817f1bea219449d8737002e19fa008c00714f604d40ad802f031645945488ac70942104c04d4001800e002c006800114f62b845808011145a00645638031003e004a00cc00715d6028c0058007001a00540098001003e16640e68af91602003c53d8ae1198a1d343a7865f1f3a24dc6cd85c30c2635c449587a3124a21a40d188890fc2081c3a380b903020c3404c8b77017d0006009801500220b5c04a8103003a10845ec81a90f1a3de40008ce08027001c0098a4915c22a445808011145a2bac00c8a7b046a0e64010801b195a2b1a010c00b001a0e64209865f137624e449b8843178a0de46418dab1cb22c9c127810f08aa13a43f0887b1b91006e0038011145a292453d83991522104c11a8aeb002a04bc00d80070016166453d85f5026e07545db862b147d00660038013149200445758015020600641b7810b008a006e3798aa48033005408180f7024203042cc809f0eba131c0578c8d02b2064c04b80190cfe36b458a850d09161c8c7bc813e803319dc038850b0b7e1882009c011000e002c00a8ae11602014418682d70152036402c918b174205a414a80d70c0201da008c0070016006453d815b15222b8402080ff002a2c0400880130c62197c4dd8937178a3e743cb89df0e520fac3ab81bb02e6271a009c0070016004400c8a7b02b62a44580841315c2006c0098ac71fee30cc6b6893707d62f140d587930c560452009c59b01fe0054020815b16ee17dc00981ad005a016c0b7811912aa09347e8401b800e005439491d90eae006a008c00700160054580815b003208d45708041061a02a406c814d0132003c30980110c6233140e18747017e03aa008c007001600540a6800f15f2066404c8ae1160201040ad80d9061a29ec548841301fe01545638ff7019230cc6b68775126e0fac3a3895519fe05cc67980108033001c570804101fe005407b814b031a0b5c0ac8c2901263dcc0968fc1039e0e2c5808ac709422d9200ac00700162c040108025003200540108007001600343c58095156e18d42c380b9077e2c04570865f0ff6226c49288c1009231fc4c08689034e04aa00ac00b000e00845808025000e006400a805d14921cdc60c8e5f15490066003800b00422c0400c8025801e3a540144019800e2c0400a80210032001c005800d15c22adc31a81b108da00ec41a40198016001c0128021160200640078029998a2b82012c00716023a5400cc007002a1cdc60c802116022bcc00c800700160034563866b0b1a2a94570802918ad00660038a91002a037c0178a7b046a00645164021800e00940108b0115e600cc01a8af9001e001c34c80950f1a00fa01ac037004100ce0038021160200dc74a4025800e008400a8af300ba29241518495008e012a010c007004a2bcc0108af916023a540078035152100960038b0100423a5400a81af14922a4457980c314f608d420982550f9a001c1c88399011628b2010c00700661d1c012801500422c040058007158e2adc2c2806f15c100ce01c8014804b1e2400a87370b3604640ef848f0a2244c47314021800e00945808af3006602543c6802115f2003c74a8699007f2b84003800b01722adc31f8c7f170e24b4207883d1f5100ce003802516022bcc548803315f2003c74a803595c2001c006800b0d322adc31f8c7f170e24b4492883d17121c441ed829f07921ed43e58c948067001c005800d1522009455b8015035e29243528b0115e61bfc39b80c70f1229ec11a8255082600d459487cd126e0e441cc8bc510a628b44df8ea515c231fc4e0851901ca00cc03a80fd031605240744035802a1d1c01c4033808204ca012c007002a00bc5708025145900660038015035e29241cc8af304aa00645804025800e002c00a80c3035e29245808af3004a00dc3c68af9001e3a5434c8033170e1e4c207892d038220f467a40338016003434c83bf0c8a190c0198937178a23bc3ca871105860582019c0070172120c0c486ed18421162012c007002a06bc5248a7b07322bcc12a8b01152208d400cc4130f9a031474a401580160034003801515d62c045798ae10c62197c01a80250f160efc05c809500322adc3fd889b124a31fc6d5873300fd00660038aeb01a60062018c033005322fc0214025800e002c575801515c218c4580865f006a1bfc5798a9100522adc2c38157004a001c006800b16022b8455b803d154a03dc2c3865f0c622bac34881230086146c516889f111200c40358975106a0c8418f847519ae17bc2138733110a02f4887854709f900f6003800b001a2bac5a1803b913e))) (q (q (ReplayFast.packedGroup 4 0x1b6c6cd8187049a170c05b8c9d1a221fc41cc811e800b001c005800500023fdc5708011158e004c53d8ab7001218d42c38aeb1602314c01e86111f3a0dc420c8985118624dc03440058016001c009800915d6000455b8ae1000a005c55240058016001c5708013002229ec0008ab7001218d42c38aeb002a3aec57c861316023acc078865f198a249418e831b12621d3c3a68b8909f2366c0024013800e002c006801123b22c0457587310e661cac53d8001156e002431a8587002a1b14570865f007a072c552889f1d762b1c0098331077e249403f40178046304c5a14009800e002c0068b0100022adc570863f0012485c00b8ac71fee325c44f802a802f001c0048aa515d6053c00580070012005c02c8001242e2b845758ab7002a014418683fd019e0a5463f861304462c6a00bc00700162b840008ab70012485c31f801114f62c040a0801704de2b1a00bc007028200245528aeb029e002c00385cf15c2000455b80090c7e004453d8b01002a09fc1fe80cf18fe2be430980e7125624944978a91046a210c5c488c708262ca464a8d9b1c62218c2c5884701e61db2004c007001600340008ab715c218fc0088a7b16022bac00b8a2d00122b1c7fb8985117e00aa004c00b000e2bac0088017145a00540008ab715c218fc53d8b010b42) (ReplayFast.packedGroup 2 0x37449581751186227c344883503ea11b40e886bb0362477c610867f0806071a007c007002a001404e80b30e52003c2b287571c3a009c4094009800e002c00a8005013a065c2e78b0100022adc31f8a49059a1684140878d0f1202d45488af9001e29ec2098c7f170e24ac49287470e9a1d3c4218b891812)) (q (ReplayFast.packedGroup 1 0x3d2c45388c3113e08947b481a51de60124930854c8007001c0058b0100022adc570863f002a001404e81970012161c313865f001e3c5c63f80031f3a) (ReplayFast.packedGroup 0 0x3800d0016000455b8ae10c7e00145808003158e3fdc2c28bb30056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457789 : (runProg 6 (evenMask 217) (s2457789,get4 s2457789 0) p2457789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457789 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z771 96),Z4003,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1509 96),(R (R Z2274 u112 112) u124 124)⟩,⟨⟨(R u7 Z287 7),Z3661,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u52 Z966 52),Z4078,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1716,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z463,Z3824,Z463,Z463⟩,⟨(R u96 Z1194 96),(R (R Z4166 u124 124) u127 127),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1880,Z2701⟩,⟨⟨Z609,Z3930,Z609,Z609⟩,Z1353,(R Z2059 u112 112),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z840 u113 113),Z4022,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1561 96),Z2324⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4107,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,(R u57 Z1235 57),(R u6 Z1915 6),(R Z2748 u113 113)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1390,(R u121 Z2102 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z889,(R Z4040 u112 112),Z889,Z889⟩,(R u128 (R u96 Z1628 96) 128),Z2342⟩,⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,Z1277,(R u70 Z1950 70),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,Z2158,Z3339⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3608,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z4058,Z925,Z925⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨Z425,Z3789,Z425,Z425⟩,⟨(R u7 Z1122 7),(R (R Z4144 u112 112) u124 124),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1834,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z564,Z3912,Z564,Z564⟩,(R Z1317 u122 122),(R u71 Z1994 71),Z2844⟩,⟨⟨(R u71 Z717 71),Z3985,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1476,Z2201,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z795 1),(R Z4009 u124 124),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1518 96),(R Z2297 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3677,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,(R Z4082 u112 112),Z980,Z980⟩,Z1722,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z471,Z3835,Z471,Z471⟩,(R u120 Z1202 120),Z1886,Z2707⟩,⟨⟨Z616,(R Z3936 u126 126),Z616,Z616⟩,(R Z1371 u123 123),(R u57 Z2072 57),(R u121 Z3148 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z4026,Z856,Z856⟩,(R u96 Z1566 96),Z2328⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,(R Z4112 u127 127),Z1035,Z1035⟩,Z1751,(R u52 Z2545 52)⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,(R u121 Z1252 121),(R u6 Z1923 6),Z2753⟩,⟨⟨(R u6 Z648 6),Z3955,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1401 u32 32),(R u121 Z2109 121),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,(R Z4045 u124 124),Z896,Z896⟩,(R u128 (R u96 Z1633 96) 128),Z2348⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,⟨(R u6 Z1076 6),(R Z4130 u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1794,(R u52 Z2597 52)⟩,⟨⟨Z539,Z3900,Z539,Z539⟩,Z1286,(R u7 Z1965 7),Z2817⟩,⟨⟨Z686,(R Z3973 u124 124),Z686,Z686⟩,Z1439,(R Z2167 u122 122),Z3359⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3620,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4063,Z931,Z931⟩,(R u65 Z1681 65),Z2392⟩,⟨⟨Z437,Z3797,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R u52 Z2655 52)⟩,⟨⟨Z574,Z3918,Z574,Z574⟩,(R Z1321 u122 122),(R u71 Z2002 71),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z726 71),Z3991,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1480,Z2214,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3479,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),(R Z4013 u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1001 u116 116),(R Z4087 u124 124),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,(R u57 Z1220 57),Z1895,(R Z2722 u61 61)⟩,⟨⟨Z625,Z3941,Z625,Z625⟩,Z1375,(R u57 Z2080 57),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,(R Z4031 u127 127),Z873,Z873⟩,(R u96 Z1614 96),Z2332⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3735,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4116,Z1043,Z1043⟩,Z1768,(R u52 Z2554 52)⟩,⟨⟨Z513,Z3879,Z513,Z513⟩,(R u121 Z1260 121),(R u70 Z1935 70),Z2770⟩,⟨⟨Z656,Z3959,Z656,Z656⟩,(R u96 Z1406 96),(R (R Z2138 u44 44) u58 58),Z3324⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,⟨Z902,Z4049,Z902,Z902⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨(R u65 Z403 65),Z3775,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1093 70),Z4134,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2606⟩,⟨⟨(R Z552 u44 44),Z3904,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1294 u58 58),(R u7 Z1973 7),Z2823⟩,⟨⟨(R u7 Z695 7),(R Z3977 u127 127),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),Z2181,Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3641,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4068,Z939,Z939⟩,Z1696,Z2399⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u116 116),(R u52 Z2662 52)⟩,⟨⟨Z578,Z3922,Z578,Z578⟩,Z1330,Z2011,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u71 Z732 71),Z3995,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R Z2221 u123 123),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z826 65),Z4017,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1552,Z2309⟩,⟨⟨(R u71 Z309 71),Z3706,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,Z1741,(R u57 Z2499 57)⟩,⟨⟨Z490,Z3861,Z490,Z490⟩,(R u57 Z1229 57),Z1905,Z2729⟩,⟨⟨(R Z631 u69 69),Z3945,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1383,(R u121 Z2093 121),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z880,Z4036,Z880,Z880⟩,(R u128 (R u96 Z1622 96) 128),Z2337⟩,⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),(R Z4121 u126 126),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,Z2586⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,Z1270,(R u70 Z1944 70),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z668 70),(R Z3963 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1413 96),(R (R Z2143 u44 44) u58 58),Z3331⟩⟩,⟨⟨⟨Z189,Z3596,Z189,Z189⟩,⟨Z913,Z4054,Z913,Z913⟩,(R u1 Z1655 1),(R (R Z2381 u112 112) u126 126)⟩,⟨⟨(R u65 Z411 65),Z3782,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),(R Z4139 u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z557,Z3908,Z557,Z557⟩,Z1306,(R u7 Z1978 7),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z703 7),Z3981,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z3384⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z948,Z4072,Z948,Z948⟩,Z1705,Z2421⟩,⟨⟨Z454,Z3817,Z454,Z454⟩,⟨(R u71 Z1155 71),(R Z4159 u124 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z599,Z3926,Z599,Z599⟩,(R Z1344 u59 59),Z2038,(R u57 Z2927 57)⟩,⟨⟨Z752,(R Z3999 u112 112),Z752,Z752⟩,Z1500,Z2258,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z777 96),Z4004,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1510 96),(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u7 Z292 7),Z3663,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z972,Z4079,Z972,Z972⟩,Z1718,Z2439⟩,⟨⟨Z466,Z3825,Z466,Z466⟩,⟨(R u120 Z1196 120),(R (R Z4167 u126 126) u127 127),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1881,Z2703⟩,⟨⟨Z610,(R Z3933 u124 124),Z610,Z610⟩,Z1360,Z2064,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z4023,Z845,Z845⟩,(R u96 Z1562 96),Z2325⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1747,Z2511⟩,⟨⟨Z501,Z3868,Z501,Z501⟩,(R u121 Z1246 121),(R u6 Z1918 6),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z642 6),Z3950,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,(R u121 Z2104 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z4041,Z892,Z892⟩,(R u128 (R u96 Z1629 96) 128),Z2343⟩,⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4126,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,Z1280,(R u70 Z1951 70),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z677 70),Z3968,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2161,Z3341⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3610,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,(R Z4060 u124 124),Z926,Z926⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨Z431,Z3793,Z431,Z431⟩,⟨(R u7 Z1124 7),(R (R Z4145 u112 112) u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,(R u52 Z2649 52)⟩,⟨⟨Z566,Z3915,Z566,Z566⟩,(R Z1318 u122 122),(R u71 Z1997 71),Z2845⟩,⟨⟨(R u71 Z720 71),Z3986,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1477,Z2205,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),(R Z4010 u124 124),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1519 96),(R Z2299 u61 61)⟩,⟨⟨(R u7 Z296 7),Z3689,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4083,Z998,Z998⟩,Z1724,(R Z2459 u64 64)⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,(R u120 (R u96 Z1204 96) 120),Z1889,Z2712⟩,⟨⟨Z618,(R Z3937 u127 127),Z618,Z618⟩,(R Z1372 u123 123),(R u57 Z2074 57),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3519,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z4027,Z860,Z860⟩,Z1571,Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4113,Z1037,Z1037⟩,Z1754,Z2547⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,(R u121 Z1255 121),(R u6 Z1924 6),Z2758⟩,⟨⟨(R u6 Z650 6),Z3956,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1402 96),Z2117,Z3320⟩⟩,⟨⟨⟨Z141,Z3583,Z141,Z141⟩,⟨Z897,(R Z4046 u126 126),Z897,Z897⟩,(R u96 Z1634 96),Z2351⟩,⟨⟨(R u65 Z396 65),Z3769,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),(R Z4131 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,(R u52 Z2598 52)⟩,⟨⟨(R Z549 u44 44),Z3901,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2819⟩,⟨⟨(R u7 Z688 7),(R Z3974 u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,(R Z2168 u122 122),Z3372⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3632,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z4065,Z933,Z933⟩,(R Z1687 u113 113),Z2394⟩,⟨⟨Z440,Z3799,Z440,Z440⟩,⟨(R u7 Z1130 7),(R Z4150 u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1848 u116 116),(R u52 Z2656 52)⟩,⟨⟨Z575,Z3919,Z575,Z575⟩,Z1322,(R u71 Z2003 71),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u71 Z727 71),Z3992,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R Z2217 u123 123),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3481,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z814,(R Z4014 u127 127),Z814,Z814⟩,Z1547,Z2304⟩,⟨⟨(R u71 Z302 71),Z3697,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1002 u116 116),(R Z4088 u126 126),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,(R u57 Z1223 57),(R Z1900 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3942,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z4032,Z875,Z875⟩,(R u128 (R u96 Z1617 96) 128),Z2333⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3737,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4117,Z1045,Z1045⟩,Z1769,(R u52 Z2557 52)⟩,⟨⟨Z516,Z3880,Z516,Z516⟩,(R u121 Z1261 121),(R u70 Z1938 70),Z2771⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1407 96),(R (R Z2140 u44 44) u58 58),Z3325⟩⟩,⟨⟨⟨Z164,Z3591,Z164,Z164⟩,⟨Z905,Z4051,Z905,Z905⟩,(R u1 Z1649 1),(R (R Z2376 u112 112) u126 126)⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1802 52),Z2607⟩,⟨⟨(R Z553 u44 44),Z3905,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1295 u58 58),(R u7 Z1974 7),Z2824⟩,⟨⟨(R u7 Z697 7),(R Z3978 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),Z2185,Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3642,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,(R Z4069 u112 112),Z942,Z942⟩,Z1698,Z2401⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,⟨(R u71 Z1150 71),(R Z4155 u124 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,(R u52 Z2663 52)⟩,⟨⟨Z579,(R Z3923 u112 112),Z579,Z579⟩,Z1333,Z2016,(R u120 Z2901 120)⟩,⟨⟨Z735,Z3996,Z735,Z735⟩,Z1490,(R Z2222 u123 123),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,Z2311⟩,⟨⟨(R u71 Z310 71),Z3707,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z4104,Z1017,Z1017⟩,Z1742,(R u57 Z2502 57)⟩,⟨⟨Z493,Z3862,Z493,Z493⟩,(R u57 Z1231 57),(R u6 Z1909 6),Z2736⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,Z1384,(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z4037,Z882,Z882⟩,(R u128 (R u96 Z1623 96) 128),Z2339⟩,⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4122 u127 127),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z524,Z3884,Z524,Z524⟩,Z1272,(R u70 Z1946 70),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z670 70),(R Z3964 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,Z2148,Z3333⟩⟩,⟨⟨⟨Z190,Z3598,Z190,Z190⟩,⟨Z916,(R Z4055 u112 112),Z916,Z916⟩,(R u1 Z1656 1),Z2382⟩,⟨⟨Z417,Z3784,Z417,Z417⟩,⟨Z1105,(R Z4140 u112 112),Z1105,Z1105⟩,Z1826,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z558,Z3909,Z558,Z558⟩,Z1307,(R u71 Z1988 71),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z704 7),Z3982,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R (R Z2195 u44 44) u59 59),Z3385⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3652,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z949,(R Z4074 u124 124),Z949,Z949⟩,Z1707,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z457,Z3818,Z457,Z457⟩,⟨(R u71 Z1156 71),(R Z4160 u126 126),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R Z601 u5 5),Z3927,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1345 u59 59),(R u120 Z2040 120),(R u57 Z2928 57)⟩,⟨⟨(R Z760 u32 32),(R Z4000 u112 112),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),Z2264,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z787 u112 112),Z4005,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1512,Z2276⟩,⟨⟨(R u7 Z293 7),Z3665,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z4080,Z978,Z978⟩,Z1720,Z2444⟩,⟨⟨Z468,Z3830,Z468,Z468⟩,(R u120 (R u96 Z1198 96) 120),Z1883,Z2704⟩,⟨⟨Z612,(R Z3934 u124 124),Z612,Z612⟩,Z1365,(R u57 Z2067 57),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,(R Z4024 u112 112),Z847,Z847⟩,(R u96 Z1563 96),Z2326⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R Z1028 u5 5),(R Z4110 u124 124),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1748,Z2541⟩,⟨⟨Z503,Z3873,Z503,Z503⟩,(R u121 Z1249 121),(R u6 Z1920 6),(R Z2751 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3951,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R u121 Z2106 121),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3578,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z4042,Z894,Z894⟩,(R u128 (R u96 Z1631 96) 128),Z2345⟩,⟨⟨(R u1 Z383 1),Z3760,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,Z2594⟩,⟨⟨Z530,Z3897,Z530,Z530⟩,Z1281,Z1952,(R Z2804 u126 126)⟩,⟨⟨(R u70 Z679 70),Z3969,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R Z2164 u122 122),Z3351⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3611,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,(R Z4061 u126 126),Z928,Z928⟩,(R u65 Z1675 65),Z2389⟩,⟨⟨Z433,Z3794,Z433,Z433⟩,⟨(R u7 Z1126 7),(R (R Z4146 u112 112) u127 127),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1838,(R u52 Z2650 52)⟩,⟨⟨Z568,Z3916,Z568,Z568⟩,(R Z1319 u122 122),(R u71 Z1999 71),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z721 71),Z3987,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1478,Z2207,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),(R Z4011 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1532 u126 126),(R Z2300 u61 61)⟩,⟨⟨(R u7 Z297 7),Z3690,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z999 u116 116),Z4084,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1725,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z474,Z3840,Z474,Z474⟩,(R u120 (R u96 Z1207 96) 120),Z1890,Z2713⟩,⟨⟨Z619,(R Z3938 u127 127),Z619,Z619⟩,(R Z1373 u123 123),(R u57 Z2076 57),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3522,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,(R Z4029 u124 124),Z863,Z863⟩,Z1572,Z2330⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4114,Z1039,Z1039⟩,Z1760,Z2548⟩,⟨⟨Z510,Z3877,Z510,Z510⟩,(R u121 Z1257 121),(R u6 Z1925 6),Z2761⟩,⟨⟨(R u6 Z651 6),Z3957,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2124,Z3321⟩⟩,⟨⟨⟨Z161,Z3585,Z161,Z161⟩,⟨Z898,(R Z4047 u127 127),Z898,Z898⟩,Z1640,Z2354⟩,⟨⟨(R u65 Z399 65),Z3771,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),(R Z4132 u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R u52 Z2600 52)⟩,⟨⟨(R Z550 u44 44),Z3902,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),(R u7 Z1968 7),Z2820⟩,⟨⟨(R u7 Z691 7),(R Z3975 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R Z2169 u122 122),Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3633,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4066,Z935,Z935⟩,Z1693,Z2396⟩,⟨⟨Z442,Z3801,Z442,Z442⟩,⟨(R u71 Z1139 71),(R Z4151 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),(R u52 Z2657 52)⟩,⟨⟨Z576,Z3920,Z576,Z576⟩,Z1327,(R u71 Z2004 71),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u71 Z729 71),Z3993,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R Z2219 u123 123),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3485,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2305⟩,⟨⟨(R u71 Z303 71),Z3701,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1003 u116 116),(R Z4089 u127 127),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1733,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3859,Z481,Z481⟩,(R u57 Z1225 57),(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R Z628 u69 69),Z3943,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3563,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z4033,Z876,Z876⟩,(R u96 Z1618 96),Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3739,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4118,Z1048,Z1048⟩,Z1773,Z2560⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,Z1263,(R u70 Z1940 70),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R (R Z2141 u44 44) u58 58),Z3327⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨Z907,Z4052,Z907,Z907⟩,(R u1 Z1650 1),(R (R Z2378 u112 112) u126 126)⟩,⟨⟨(R u65 Z408 65),Z3778,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),(R Z4137 u124 124),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1805 52),(R Z2620 u59 59)⟩,⟨⟨Z554,Z3906,Z554,Z554⟩,Z1300,(R u7 Z1976 7),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3979,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1456,(R (R Z2191 u44 44) u59 59),Z3380⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z945,Z4070,Z945,Z945⟩,Z1701,Z2404⟩,⟨⟨Z451,Z3810,Z451,Z451⟩,⟨(R u71 Z1152 71),(R Z4156 u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1858,(R u52 Z2667 52)⟩,⟨⟨Z580,(R Z3924 u112 112),Z580,Z580⟩,Z1334,Z2022,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z739,Z3997,Z739,Z739⟩,Z1491,Z2251,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z4020,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1555 u32 32),Z2320⟩,⟨⟨(R u71 Z311 71),Z3708,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,(R Z4105 u112 112),Z1019,Z1019⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨Z495,Z3863,Z495,Z495⟩,(R u57 Z1232 57),(R u6 Z1912 6),Z2742⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R u121 Z2098 121),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z4038,Z884,Z884⟩,(R u128 (R u96 Z1626 96) 128),Z2340⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,Z1274,(R u70 Z1947 70),Z2785⟩,⟨⟨(R u70 Z673 70),Z3965,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),Z2154,Z3335⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3602,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z4056,Z921,Z921⟩,(R u1 Z1658 1),Z2383⟩,⟨⟨Z421,Z3786,Z421,Z421⟩,⟨Z1110,(R Z4141 u112 112),Z1110,Z1110⟩,Z1830,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z560,Z3910,Z560,Z560⟩,Z1309,(R u71 Z1991 71),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z706 7),Z3983,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R Z2196 u59 59),Z3386⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3654,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z950,(R Z4075 u126 126),Z950,Z950⟩,Z1710,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨Z1158,(R Z4161 u127 127),Z1158,Z1158⟩,(R Z1875 u5 5),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R Z602 u5 5),Z3928,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1346 u59 59),(R u120 Z2043 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z763 u32 32),Z4001,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1505 u32 32),(R (R Z2270 u112 112) u124 124),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z4006,Z792,Z792⟩,Z1513,Z2283⟩,⟨⟨(R u7 Z294 7),Z3670,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z4081,Z979,Z979⟩,Z1721,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,(R u96 Z1200 96),Z1884,Z2706⟩,⟨⟨Z613,(R Z3935 u126 126),Z613,Z613⟩,(R Z1370 u123 123),(R u57 Z2070 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z854,Z4025,Z854,Z854⟩,(R u96 Z1565 96),Z2327⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,(R Z4111 u126 126),Z1032,Z1032⟩,Z1749,(R u52 Z2542 52)⟩,⟨⟨Z504,Z3874,Z504,Z504⟩,(R u121 Z1251 121),(R u6 Z1921 6),(R Z2752 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1400 u32 32),(R u121 Z2107 121),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3581,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4043,Z895,Z895⟩,(R u128 (R u96 Z1632 96) 128),Z2346⟩,⟨⟨(R u1 Z386 1),Z3762,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),(R Z4129 u124 124),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,(R u52 Z2595 52)⟩,⟨⟨Z533,Z3899,Z533,Z533⟩,Z1283,Z1958,Z2806⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,Z1434,(R Z2166 u122 122),Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,(R Z4062 u127 127),Z929,Z929⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z434,Z3795,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1846 u116 116),(R u52 Z2651 52)⟩,⟨⟨Z571,Z3917,Z571,Z571⟩,(R Z1320 u122 122),(R u71 Z2000 71),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u71 Z723 71),Z3988,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1479,Z2211,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3473,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),(R Z4012 u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3691,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1000 u116 116),Z4085,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1727,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z477,Z3841,Z477,Z477⟩,Z1216,Z1892,(R Z2721 u61 61)⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,(R Z1374 u123 123),(R u57 Z2078 57),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3524,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,(R Z4030 u126 126),Z868,Z868⟩,(R Z1586 u127 127),Z2331⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3733,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,(R Z4115 u112 112),Z1041,Z1041⟩,Z1763,(R u52 Z2553 52)⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,(R u121 Z1258 121),Z1926,Z2762⟩,⟨⟨(R u6 Z653 6),Z3958,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2126,Z3323⟩⟩,⟨⟨⟨Z162,Z3586,Z162,Z162⟩,⟨Z900,Z4048,Z900,Z900⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨(R u65 Z402 65),Z3773,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R u52 Z2601 52)⟩,⟨⟨(R Z551 u44 44),Z3903,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),(R u7 Z1971 7),Z2821⟩,⟨⟨(R u7 Z694 7),(R Z3976 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2170,Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3635,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4067,Z937,Z937⟩,Z1695,Z2398⟩,⟨⟨Z443,Z3803,Z443,Z443⟩,⟨(R u71 Z1144 71),(R Z4152 u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1850 u116 116),(R u52 Z2661 52)⟩,⟨⟨Z577,Z3921,Z577,Z577⟩,Z1328,Z2005,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u71 Z730 71),Z3994,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R Z2220 u123 123),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2306⟩,⟨⟨(R u71 Z308 71),Z3703,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,(R u57 Z1226 57),(R Z1902 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R Z630 u69 69),Z3944,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,Z2086,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3564,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z4034,Z878,Z878⟩,(R u128 (R u96 Z1620 96) 128),Z2336⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4120 u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R Z2566 u58 58)⟩,⟨⟨Z521,Z3882,Z521,Z521⟩,Z1269,(R u70 Z1941 70),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1412 96),(R Z2142 u58 58),Z3328⟩⟩,⟨⟨⟨Z188,Z3595,Z188,Z188⟩,⟨Z909,Z4053,Z909,Z909⟩,(R u1 Z1653 1),(R (R Z2379 u112 112) u126 126)⟩,⟨⟨(R u65 Z409 65),Z3780,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),(R Z4138 u126 126),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u52 Z1811 52),Z2639⟩,⟨⟨Z555,Z3907,Z555,Z555⟩,Z1303,(R u7 Z1977 7),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z701 7),Z3980,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z3382⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3645,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z947,Z4071,Z947,Z947⟩,Z1704,Z2419⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,⟨(R u71 Z1153 71),(R Z4157 u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z590,Z3925,Z590,Z590⟩,Z1339,(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨⟨Z746,Z3998,Z746,Z746⟩,Z1499,Z2253,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z4021,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1558 u32 32),Z2323⟩,⟨⟨(R u71 Z312 71),Z3710,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4106,Z1022,Z1022⟩,Z1745,(R u57 Z2505 57)⟩,⟨⟨Z496,Z3864,Z496,Z496⟩,(R u57 Z1234 57),(R u6 Z1914 6),(R Z2747 u113 113)⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u121 Z2100 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z886,Z4039,Z886,Z886⟩,(R u96 Z1627 96),Z2341⟩,⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,(R Z4124 u112 112),Z1057,Z1057⟩,Z1780,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,Z1275,(R u70 Z1949 70),Z2786⟩,⟨⟨(R u70 Z674 70),Z3966,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2156,Z3337⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3606,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z923,Z4057,Z923,Z923⟩,(R u1 Z1659 1),Z2385⟩,⟨⟨Z424,Z3787,Z424,Z424⟩,⟨(R u7 Z1120 7),(R Z4142 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z562,Z3911,Z562,Z562⟩,Z1312,(R u71 Z1993 71),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1475,Z2198,Z3388⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3656,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z951,(R Z4076 u127 127),Z951,Z951⟩,Z1715,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,⟨(R (R Z1187 u32 32) u56 56),(R (R Z4165 u124 124) u126 126),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1879,Z2700⟩,⟨⟨Z607,Z3929,Z607,Z607⟩,(R Z1348 u59 59),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨(R u96 Z768 96),Z4002,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1508 96),(R (R Z2272 u112 112) u124 124),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457789 ok2457789)
