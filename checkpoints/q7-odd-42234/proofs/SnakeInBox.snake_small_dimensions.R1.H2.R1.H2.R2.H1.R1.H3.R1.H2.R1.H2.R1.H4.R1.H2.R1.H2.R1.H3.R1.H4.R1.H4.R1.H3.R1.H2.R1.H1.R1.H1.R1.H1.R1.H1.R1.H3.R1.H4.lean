import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25233924152) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 136903762026697)) (node (node (lf 647185) (lf 3211535) (lf 647185) (lf 647185)) (node (lf 828759099802173576) (lf 12080021521) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3178813) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (lf 972888033719779464) (lf 7315693637)) (node (node (lf 1286173) (lf 3211625) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 138552693194836) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 13429720636300764741676))) (node (node (node (lf 1597587) (lf 210015244632158) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732412989545260630046) (lf 12765570287955624935450)) (node (node (lf 1695919) (lf 3326231) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 15033171985) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3342663) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638579221) (lf 119858981978166) (lf 31339638579221) (lf 31339638579221)) (lf 129206509461699) (lf 7449927719)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184565) (lf 139652607492186) (lf 136902151184565) (lf 136902151184565)) (lf 6107619411) (lf 139104127590573))) (node (node (node (lf 581639) (lf 2072801) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 51133398294605)) (node (node (lf 1812127763) (lf 3522851) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 10330428900450345582600) (lf 3391829) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103366442524836) (lf 128655343566906) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 8120999977)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051498) (lf 136355146301546) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510330671253) (lf 16040911023))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 15301640199) (lf 127005875298467) (lf 127005875298467)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947542) (lf 117661166649416) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 13355938164705535279146)) (node (node (lf 10625756950164884652048) (lf 139269) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860085) (lf 12617996332616565440534) (lf 811091)))) (node (node (node (node (lf 548871) (lf 68726792364093) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 14362001413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 136904298930329)) (node (node (lf 385055) (lf 3326223) (lf 385055) (lf 385055)) (node (lf 58827026554915) (lf 12482723857) (lf 58827026554915) (lf 58827026554915)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 47830836387863) (lf 3211583) (lf 47830836387863) (lf 47830836387863)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 6241361947) (lf 3359083) (lf 6241361947) (lf 6241361947)) (node (lf 11511308765289750265880) (lf 125358687682646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 12396576851988690042896) (lf 15906726061))) (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 122610379350171)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 15435874321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 7895918115861830975622) (lf 3195211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286613) (lf 128655075131446) (lf 33538930286613) (lf 33538930286613)) (lf 1053955576194228418) (lf 16040911047)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (node (lf 106115288604825) (lf 136354475212896) (lf 106115288604825) (lf 106115288604825)) (lf 6107586579) (lf 61030076833839))) (node (node (node (lf 1630343) (lf 2040001) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 1572871) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 82814444134824463330082835) (lf 3211559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 1585320401457348640)) (node (node (lf 119307817394325) (lf 3359063) (lf 119307817394325) (lf 119307817394325)) (node (lf 846777897163456660) (lf 13423345736) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 1621351947657871400)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (node (lf 11584834533905444192282) (lf 139654620758136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 118761551593620) (lf 131407411994831))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 15704342535) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3359031) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 7181492323)) (node (node (lf 120407194837147) (lf 3440993) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308727) (lf 126457259802696) (lf 12819308727) (lf 12819308727)) (lf 6375989319) (lf 131407411765419)) (node (node (lf 123705863954585) (lf 10200743941) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 14967038103) (lf 2089209)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 9150562459341049888920)) (node (node (lf 1302673) (lf 3195157) (lf 1302673) (lf 1302673)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 69825498701855)) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 15369535652)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974297) (lf 138552827412566) (lf 101717107974297) (lf 101717107974297)) (lf 15101206735) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 2089213) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117047) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 16643981329) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 12886425658) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 130857387475110)) (node (node (lf 2214846487) (lf 3424633) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433495704) (lf 128658162139236) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1531274456545771588) (lf 69826438291503))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 14227767303) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691389105) (lf 68725987057741)) (node (node (lf 84672462880915) (lf 3162411) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 123710025212113)) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930791) (lf 15033958496) (lf 34638441930791) (lf 34638441930791)) (lf 15906513101) (lf 61030211084363)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 104466222637226) (lf 52232641470535) (lf 9372022478413690945710))) (node (node (node (lf 1679505) (lf 3227913) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 16912449543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 3211577) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 7181459491)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 139651399532616) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 129758144315562)) (node (node (lf 123708011454617) (lf 12080021509) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 119311441764553) (lf 2089191)))) (node (node (node (node (lf 1204359) (lf 16980353213) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 1433735) (lf 3211543) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 14362001425) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 12886392886) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 7449927779)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (lf 5839167571) (lf 15906676909))) (node (node (node (lf 1105927) (lf 2089185) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866551) (lf 1810525)) (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 8265145767599913156766)) (node (node (lf 31338296188949) (lf 3227987) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916265447589) (lf 119859250413626) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 8121016393)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (node (lf 34638710399003) (lf 128658296356966) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545656852) (lf 16040943823))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 14630469639) (lf 100617059377319) (lf 100617059377319)) (lf 106115557105825) (lf 105180088500219139439820828)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 15101321425)) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (node (lf 34638307680279) (lf 16644571256) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 61030076801099)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 104466155389082) (lf 1540282755446358086) (lf 1941681))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 8265136760400524181660)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 139649252048936) (lf 11879702701) (lf 11879702701)) (lf 114912455598217) (lf 6778806341)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136309) (lf 125358553464916) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 8265006124671624741008) (lf 12482723845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665309) (lf 119311441666201) (lf 1892535))))) (node (node (node (node (node (lf 286725) (lf 2040025) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 119311307448473)) (node (node (lf 253959) (lf 3244303) (lf 253959) (lf 253959)) (node (lf 828759099802157192) (lf 12080783412) (lf 828759099802157192) (lf 828759099802157192)) (lf 55530236715075) (lf 1826911)) (node (node (lf 30238247673875) (lf 3195197) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 972891882211819656) (lf 7315693605)) (node (node (lf 2214830107) (lf 3228009) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 139652204838996) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 15906726117))) (node (node (node (lf 1597603) (lf 210015244632126) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 12765561280206010400794)) (node (node (lf 927837191354318982) (lf 3375385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 15033573472) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3375433) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 61029808365639)) (node (node (lf 14832378013) (lf 3391859) (lf 14832378013) (lf 14832378013)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 5839151171) (lf 9298226494919463764140))) (node (node (node (lf 1122439) (lf 2072769) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12214919222) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 68725718605909)) (node (node (lf 3422740499) (lf 3178789) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 88520954929301) (lf 3424597) (lf 88520954929301) (lf 88520954929301)) (node (lf 103366442524820) (lf 136351925076026) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 6778593321)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455804051482) (lf 138554169589866) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 120960776315076) (lf 17114718415))) (node (node (node (lf 237573) (lf 3416479) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 15301927012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1597507) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 12886278184) (lf 11879702699) (lf 11879702699)) (lf 4899528773) (lf 7181475939)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437233557518980268054) (lf 119860189937736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 13355929156955920744490)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860077) (lf 122610110881991) (lf 811059)))) (node (node (node (node (lf 286739) (lf 208915598770268) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 136903761928345)) (node (node (lf 647199) (lf 3358995) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 12483436602) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 47832447000599) (lf 3277119) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 114912858317001) (lf 139104127639781))) (node (node (node (lf 172037) (lf 2089183) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 121510733373595)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 15436226662) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 123710025162911)) (node (node (lf 7896026202252887867526) (lf 3244363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638464533) (lf 136351656640566) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398221003) (lf 16040911015)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614182553) (lf 138553498501216) (lf 136901614182553) (lf 136901614182553)) (lf 102157552558725185994768402) (lf 69826438324303))) (node (node (node (lf 1122313) (lf 16711950529) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 1572999) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 53332555767885)) (node (node (lf 10134659219) (lf 3227943) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 12986944728738600452128)) (node (node (lf 119307280490633) (lf 3408215) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 14228652116) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 1621361843262521384)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (lf 120960574849172) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 15704580202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3408183) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3490145) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639143) (lf 128656283091016) (lf 12416639143) (lf 12416639143)) (lf 7449731143) (lf 130857723322570)) (node (node (lf 106113677893785) (lf 10201636888) (lf 106113677893785) (lf 106113677893785)) (lf 11658617006051033448476) (lf 14430036119) (lf 2040039)))) (node (node (node (node (lf 1204357) (lf 1711436585126035516) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 9150593986187843141784)) (node (node (lf 1433745) (lf 3227925) (lf 1433745) (lf 1433745)) (node (lf 10994736881380318609451) (lf 13422960712) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 84023517438318590189256710) (lf 3178821) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (node (lf 136901614297269) (lf 139652339056726) (lf 136901614297269) (lf 136901614297269)) (lf 14027432137) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 17114833121) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 1187975) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 16644186232) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 140202699612367)) (node (node (lf 18143619768341) (lf 3244369) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363446580124630417428) (lf 109963645616186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 8121016421)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 1531274456545771540) (lf 13503516619794991923246))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (lf 12953575609) (lf 68725987057693)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 15101321437)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930775) (lf 15302393956) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 104466222637210) (lf 52232641470487) (lf 1958125))) (node (node (node (lf 1417349) (lf 3178765) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 16912539772) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 139103053717709)) (node (node (lf 99516339658901) (lf 3227961) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 128654135607336) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 106993846205060452603936802)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 130857655943338)) (node (node (lf 7084274890716363292816) (lf 12080685108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 136903762043093) (lf 2089175)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 1695879) (lf 3227927) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 14362484822) (lf 129204227498147) (lf 129204227498147)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 6913024071)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 128657491050586) (lf 101717107875993) (lf 101717107875993)) (lf 6107603027) (lf 16980484301))) (node (node (node (lf 73735) (lf 2089153) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 11275395112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 53332555817045)) (node (node (lf 1812111379) (lf 3391779) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 10330428900450345598996) (lf 3277139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 8121016361)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (node (lf 33539064487963) (lf 136354877866086) (lf 33539064487963) (lf 33539064487963)) (lf 121510599237829) (lf 16040943791))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 14630838362) (lf 127005338443943) (lf 127005338443943)) (lf 12953559217) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 139648178307096) (lf 7449468971) (lf 7449468971)) (lf 8486466157489772093574) (lf 15101305041)) (node (node (lf 50031738724379) (lf 3178845) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 16913006716) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 61030076801067)) (node (node (lf 53328528793625) (lf 57349) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 1540282755446358038) (lf 15906513073))) (node (node (node (lf 918828892453732484) (lf 3293453) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173604) (lf 10201735192) (lf 828759099802173604) (lf 828759099802173604)) (lf 13624729795) (lf 9298167940976811344028)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 100067638165556) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 6778806309)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772715033) (lf 126458065109076) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 8265006124671490523280) (lf 12483338298) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021045) (lf 123709622493385) (lf 1761463))))) (node (node (node (node (node (lf 155655) (lf 2039993) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 136903762026649)) (node (node (lf 385031) (lf 3260687) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 12214255633) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460909) (lf 117659824472116) (lf 12953460909) (lf 12953460909)) (lf 972891882211803272) (lf 6778560549)) (node (node (lf 1946378261) (lf 3260777) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 16980484331))) (node (node (node (lf 873787397950718084) (lf 210015244501054) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 12765570287405265141786)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 15301640209) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 118209782145171) (lf 3424585) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661834773) (lf 125356540198966) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 5839151123) (lf 1957999))) (node (node (node (lf 1237127) (lf 16980385985) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 51133398294557)) (node (node (lf 5570224147) (lf 3195173) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 12886147096) (lf 15906218155) (lf 15906218155)) (lf 98531217785703672605851654) (lf 53332690051105)) (node (node (lf 119307280507029) (lf 3490133) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 138550948364346) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 8120770601)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (node (lf 11584834534455803985946) (lf 139653681234026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 17114718383))) (node (node (node (lf 368645) (lf 3449251) (lf 368645) (lf 368645)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3506485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 5436416071) (lf 6778806339)) (node (node (lf 87421711769747) (lf 3375457) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835849238) (lf 123158724870216) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 106113677910173) (lf 1089553) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 14967054551) (lf 679987)))) (node (node (node (node (lf 548883) (lf 208915598770236) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 9150593986187843240136)) (node (node (lf 647215) (lf 3522835) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 1572881) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 47832446984211) (lf 3309887) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 15839568068)) (node (node (lf 4093911069) (lf 3457387) (lf 4093911069) (lf 4093911069)) (node (lf 106115288719541) (lf 128657222615126) (lf 106115288719541) (lf 106115288719541)) (lf 14027448525) (lf 130307900350669))) (node (node (node (lf 303109) (lf 2089151) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 139271) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 122610245001371)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 15704342545) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 7896026205551489900678) (lf 3342667) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 131407143297191)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594024) (lf 139653010145376) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1744981) (lf 69826438324271))) (node (node (node (lf 40134926082057) (lf 1843393) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 13422362631) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 68725987057749)) (node (node (lf 10403094675) (lf 3424553) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 1585320401457250336)) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638441930803) (lf 14362869846) (lf 34638441930803) (lf 34638441930803)) (lf 14027432133) (lf 1925227)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 990910679573102740) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 3424567) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (lf 119310502125765) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (lf 7449862223) (lf 130857723322538)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 2040023)))) (node (node (node (node (lf 1335429) (lf 16980484317) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 9150593986187708924056)) (node (node (lf 1695889) (lf 3277077) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 14227767313) (lf 102816082665643) (lf 102816082665643)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 84023517546408279781031942) (lf 3195205) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405347) (lf 139650057355316) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 6241624093) (lf 3162479) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719529) (lf 123159932829786) (lf 106115288719529) (lf 106115288719529)) (lf 15101206729) (lf 16980484325))) (node (node (node (lf 1351813) (lf 17114833089) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 10200743943) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 16912449553) (lf 4094009387) (lf 4094009387)) (lf 43435608825923) (lf 140202699612319)) (node (node (lf 31337759301653) (lf 3342673) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 6913040457)) (node (node (lf 6375612447) (lf 3473785) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399027) (lf 138553766936676) (lf 34638710399027) (lf 34638710399027)) (lf 1531270608053633044) (lf 16040943847))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 14362001415) (lf 100616656707747) (lf 100616656707747)) (lf 12953575601) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 128653061865496) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 7969822190145161576584) (lf 3391835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772698647) (lf 15436611686) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 59930565173323)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 47834326425623) (lf 1958097))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 17046683655) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3277113) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 136350717116456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 1876069)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813353) (lf 119860995244116) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 1941613)) (node (node (lf 8264866511433774596240) (lf 12214255621) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 119311441764505) (lf 2089143)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 15704342533) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 12765570287955625001034)) (node (node (lf 1433759) (lf 3277079) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 14630469649) (lf 129205167038635) (lf 129205167038635)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 6913024039)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703145) (lf 136354072559706) (lf 106115288703145) (lf 106115288703145)) (lf 5704933443) (lf 16980484269))) (node (node (node (lf 188423) (lf 2072825) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 12080021511) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 53332555817037)) (node (node (lf 3422724115) (lf 3424547) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 9371954918371161129118)) (node (node (lf 10330428896601853558792) (lf 3342675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 6912811049)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (node (lf 34638576115755) (lf 138553901154406) (lf 34638576115755) (lf 34638576115755)) (lf 121510599237781) (lf 17114718439))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 15033171975) (lf 127005875314855) (lf 127005875314855)) (lf 12953559201) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3309873) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 98967321215016) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 15101272225)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 17047224446) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 13355938164705535475786)) (node (node (lf 53328528777241) (lf 1105925) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 1540278906820018198) (lf 1712305))) (node (node (node (lf 253969) (lf 3326221) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 11274616849) (lf 792726454291169416) (lf 792726454291169416)) (lf 111063963566275) (lf 9298167940976811278492)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136297) (lf 128657088397396) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 1335331) (lf 1572869) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 136904298930389) (lf 1144050660230742198))))) (node (node (node (node (node (lf 286727) (lf 2072701) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 123709622395033)) (node (node (lf 647175) (lf 3293455) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 12215001142) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3162431) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460905) (lf 119858847760436) (lf 12953460905) (lf 12953460905)) (lf 1663051) (lf 59930162274341)) (node (node (lf 4093878299) (lf 3309929) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (lf 53331750395977) (lf 15906726093))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 122610379350219)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 15302008932) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 6715326495144419672198) (lf 3162443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538930286629) (lf 126456051843126) (lf 33538930286629) (lf 33538930286629)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 6107586627) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 2040033) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 12483354682) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 68725718605901)) (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 1585320401457348688)) (node (node (lf 119307280507017) (lf 3539285) (lf 119307280507017) (lf 119307280507017)) (node (lf 103366241058964) (lf 139650460008506) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 1621361843396968520)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (node (lf 11584825526706189451290) (lf 138555109113976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 120960776315028) (lf 140203773485287))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 8486322021408760414342) (lf 15436144742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 5436416069) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3408225) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579116744491030) (lf 125357748158536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 1187973) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 14564384919) (lf 203416228479026)))) (node (node (node (node (lf 548899) (lf 208915598639164) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 9150593986187843240088)) (node (node (lf 9961593105864873607174) (lf 3178773) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994520702001000833058) (lf 1573009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 47832447049751) (lf 3350935) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 15839568036)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (node (lf 101717107974313) (lf 136353804124246) (lf 101717107974313) (lf 101717107974313)) (lf 14027448521) (lf 130307900350637))) (node (node (node (lf 565253) (lf 17114833145) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 1187847) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 122060556427466)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 7896026205551422750854) (lf 3178833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 139650191573046) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 15503777959)) (node (node (lf 2214846491) (lf 3408249) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 126459138850916) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 51132995624981) (lf 69826438291535))) (node (node (node (lf 79790579942186610048679940) (lf 1144052860462039232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 13422878792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12953575613) (lf 53332555767837)) (node (node (lf 10403111059) (lf 3457321) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 123155503644696) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 1585320401323032608)) (node (node (lf 7969714099905612644488) (lf 3473751) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772796951) (lf 14631305306) (lf 31339772796951) (lf 31339772796951)) (lf 14832771277) (lf 61030211084387)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 1761367) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 3825541157) (lf 16644104312) (lf 3825541157) (lf 3825541157)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 3506487) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3260771) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282290327) (lf 138551887888456) (lf 12282290327) (lf 12282290327)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 123709622509781) (lf 2039991)))) (node (node (node (node (lf 1597573) (lf 16980484285) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 1794139)) (node (node (lf 1302663) (lf 3162391) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 14228267092) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3227973) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 1892455)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 125358956118106) (lf 106115288719513) (lf 106115288719513)) (lf 8265082710607389065360) (lf 15906676941))) (node (node (node (lf 1613957) (lf 2089209) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 10201653272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16912621692) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 9371954918371161194702)) (node (node (lf 31338296188951) (lf 3162451) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 6913040425)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399019) (lf 139653278580836) (lf 34638710399019) (lf 34638710399019)) (lf 12544200348022960848916) (lf 17114718443))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 14362402902) (lf 127004935774371) (lf 127004935774371)) (lf 12953559225) (lf 68725718556701)) (node (node (lf 46730922074131) (lf 3260715) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 15101321433)) (node (node (lf 7969822190145161560200) (lf 3440987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680295) (lf 15705047146) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 59930565173291)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103366643761306) (lf 52232641372183) (lf 1941713))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 17046757502) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 9298167940976811344076)) (node (node (lf 117110136316053) (lf 3309881) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227842879504) (lf 138549740404776) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 119311039013061) (lf 7315693667)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 123159530176596) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 8265006124671624773776) (lf 12214902838) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 123709622509769) (lf 1892567)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 15704563818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 12765570287955625000986)) (node (node (lf 1695903) (lf 3293463) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 14630920282) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286643) (lf 117659958689846) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 7449927751)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703129) (lf 138553095848026) (lf 106115288703129) (lf 106115288703129)) (lf 5704933395) (lf 139104127590605))) (node (node (node (lf 319495) (lf 16980582593) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 68725987057755)) (node (node (lf 5570207763) (lf 3506467) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 98966247473176) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 9371954918370892693662)) (node (node (lf 10330428900450345598984) (lf 3375445) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 8121000009)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (node (lf 34638576115739) (lf 139653412798566) (lf 34638576115739) (lf 34638576115739)) (lf 119311307415701) (lf 16040911055))) (node (node (node (lf 368657) (lf 3326211) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (lf 12953526449) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 100066832859176) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 50031738707987) (lf 3342685) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947558) (lf 116561655005256) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 10625473221738958618640) (lf 1089543) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504349) (lf 1540282755446259734) (lf 130857723101360))) (node (node (node (lf 385041) (lf 3162383) (lf 385041) (lf 385041)) (node (lf 828755251310133384) (lf 11275477032) (lf 828755251310133384) (lf 828755251310133384)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 12886376500) (lf 12953460911) (lf 12953460911)) (lf 936859236700815496) (lf 59930162520101)) (node (node (lf 981886983818403986) (lf 3178857) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136281) (lf 136353669906516) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 68726792429613)) (node (node (lf 2617548835) (lf 1572997) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 123709622493337) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28643fa8a2900c62784016802b005220044d689af136e21b4431886912ee273447088a9066631040a087e318aa0784459885310fe241c635842105ba0b8439385d7104131564f089db0d1632fc4108ccb0f62242e0478421110a26644854a01986a000408589f50ff228645108a011001240e4de8902800328240008c55186a28841c28c6f805a00ac632c30b18c900060008cbd13e9319e11988f98f061c3a2b0c55f0ac1000650489fd0002210c512400193fa00046374857805e00ac641406587de0d02000c029005630d4510837f100226dc43488a9028227f408389f100021fdc50c8065082e1cec4fc89ed07de0e746334065900226bc43189c1135a21b44e688f913fa019403180031046209463587b10f4e21fc440885310ae213448088d314220a44362880f07d60c4c1e44963873a3202444c96310c3023c430888899a30f841e14ccf8b421a1430f49419282270c4b34ccd8fca16d2665c7af104133261858332998f05dc1ec4cc58f2e01ea656c7830fbd23364d988cc992b2f7440740018002325408589f5186a28846568caf870e0e144f689f113fa1fe450c8373195d28064d7886312822802661c775101932be4f1802718ce100c3998a15046630a2654c4a70e191e6e3cd8cae9403323c5028739195228025eecbdd11c533065ee8942997f1a2c4124c95992a32f63fd8a0898cf1ccc6334cad805600a46564cbb904232e66268964914b00b4015802902820cdc65888a4996f0bbc051486590ca25a24a2c945101e21a44e44c039806273265ac63f0d91325650489f5192a27f2659c68f0d9a15862b088209963270c4704973938625ca657c79d00f532560008c94995b20040a08cab936e32664b688a8992b32541bf8c98992b00ac0148141115221a44db8c9499531ccc39d8a1517aa27b2653c4a70e2132963d38726994719b4650c4a30b85327e43289b0915726ec4554c9d83aa112a64dc8250ada208a64ac8010fda2882456c08f02c622041adc9bd115900060db8101026e0d6c085800088630fd41e9400193fa27d40ec8c951422000420884311452326464bc68b192d144e289847c800327f40008c9990922882000c9f513fa28444218801135a21b44e68063000232640b088ad10ae24243fa8a290d16209441082e1084132665128a11100226bc43188e1135a21b44e689e3005a009c1d98c2f13e20e343fc87f506e22864514873b0d1627b44108259060e09543d287a708c228742008403054e2ffa64bc801189e209264ac84d13f9324e2ec856b104132461fd83d2991f00bc01588ce991b08cc3874c8b895201ea467c5990b69219e43388ce99131ab42918636990f12742e14c858f4201ea1adcc3506b5320e32685b898cf312c50a435b86b6282462a8137144227f42088159005a00ac1ac87f31452105c4fc8beb18cd3206183846098ff203c63ec9af18f7270c4e04c79935e18fc43189c1101d31de62688de86b70d6c61b4c31805e00ac6184c758d062092623c42b17d50d6e504835b026e06dc6238c5498e71a1c4124c6f907628a2623c06300021fdc3f98a191452311c1898161115a215c4408c6b93c2276c40089ad10da273441288230ada31aa623c35f187731bc474435b8202311c1ad810b187627d44f6823f08220dc41ca89fc98e3318c1974c3b86b6042c4fa8c3b026e0d6c08589f50ff21fd450c8a290e4231744114c6f90da31b64d6880098d71ec4047486b90d6239a1adca0906b631563fd89f486b72824623813706b6315461b4c69860e0a0262ac9ed0fee315450c4c6198c2250262ac23f005a00ac3998a1513fa0c1c62a8c6793e231961998c6391c231864318c5f935e200262ecc4f1001316e434894498b325144b688e498af270c4a04c55873a314e119827a98a3208c627c9ad189b273c4e64c4b84660d02624c63f101d311e623810b13ea30ec4fa873b0ff22862465c9ab1195311e5048c370e761fdc50c4c458782310e43688f898830c3461fc02d00560cca61ec4a70a0930ee3f78a20987325344d989d2986f288461ac84913f9247e4d5891e9867129c3894c318b3616d260ccc1911c1235e4cc88d6985f0c341f0832e985b100403d4c2b924e26ec4894c298e221c3c2aa879900f5309e388870f0aaa12aa612c2a50ee5308e3df80a298431ed43b94c1d8fee307423d857509ae028c294859305ca152c3ef4c1f8dc61ddc3ae4989939e262260ec57905e6028a28ac16f02ee05d460e802505320a7c03d8515014530760b781750a32147c03d82950145306e23f85b09833270c4d7497d933e25f260bc0d30b65305619782130e25304e0d483d298230f4c607c1d50c6530360bb86329817042c1b04c09891a16c2603c24706bd30164a48c0390da24fa5fac011043a2fd2600c66900f52ffe3b68773059e152c03d4bfd91022fee035885710e92146428801097f314943b84bf780222fd60358851137621ca5f9c9ad17e3273c474479390fe26ec49747918f261e4403d4bef8a462fb6359862e97d70fbc1e94be9882e208a5f3c51f08f92f96125824d17c700440478855137a22025f0c881011d2f7e4058bdd90ca27125edc4790ed52f661cd815497af03dc2e44bd5894e2f4e119871097a32f3c58c8bd106fa08cc5714bd186e60d045e7cb1906f22bfa5e6c033019a06640bc809100f5) (q (ReplayFast.packedGroup 6 0x1fbc5bd8b7f0e661ce46eb8b7916be37544268a971bca11741e94de58386065c0fa4dd5860e01540f58283198a08c46ea4de390922dfa6f0c73916bd377e2d08b749bbb2a5c503846110860f6c1f983f11702203403d87750b261f7a6edc4c7093614026ecc16b07a5375e5bd8a97140e1ccc39d873916f22b9c5af830708c20fcc1f88cc51bab01ec6e9c4a50e1937461ec83d103362ffa6e7c37306f22c0c1f784609b9b1e2c3b64cc58f3233126e5c3791696109458e491b9376246a6e4c313082e0f0a223cbe916311116223809d0889371e4008d450bbd36764e289690ca636744074dc5883e1a744124dc389ae15c42be87de9b830bb41544dbf8cea19cc03d4dbd8d121b342ae85d89b770d141a081a501f9309e6138db9806e1c424d1c9a30fcd36de113870e996f011c65b4c098b3630226d7c30d06162c5a2f9c5f30b8d356637086e3177135364dd887e9a8f11e42944d038fce35342ec494d806600dc2e5485390a6250e6898aba90a72aac4298ab71a722acc5538d9b1b1618e44a68aa30cb62a5c2cc873f0e822a4c53f8aaf101627144d98943136216c4400847f1a06351c3038a7a929b214c69c8aab154e366c2e7806d00e218e4361894d0d0126564dd8994929b2adc559881d016602c4057809114661cfc3a08a9314fe2abc405884f138a33ac4d98a87136220041b9837f14f6180c6d748539a722acc5538d9b1b1602d405786390cbe19945518a970b321cfc54988311ab22aec3d2868b1042274c4d98943129a214c2d84db1896636c26dac08f022222144cc889c9b670c341974db1820217726d7c15502ae032c0974dad8616302a6d5c777101532b605a80b30f6a32b26d4c6011879369e66085b09b4b26cc4a14da3938a202a4bac9b312e9229e4d988a69b431f942d94d9b9b36218a492c9b31249366e54d8d1b1b35367e3fb8aaa9b371fdc6cd4d9d831a1b226cdcaab151e01b4038884d1b0e1a026ccc021019e34c26c3c7330e722a9c54985f11b0d365e06f85b89b2b0ea42304d93816a02bc51980950a06141424c84dc9b23313c4104d89901636244e24d8f829e29ea557c0b501661dd43bb87df0f6a2aba6c6caab1b0f1ce46c34c7f87b631fa6c5cd1b00e201b467d867c9b1326cc4a685d89b0f30f45494d8584662a0a61ec0b5015e30f26c1c15714f5220e441808e9b0313943634d7f811e22144cc88b703bd35f620884609af732e43644d79870e340c53f496b92da25aa6bbc02102ee34c26bac4a10e1935ce2d08d42992b32541974d6d8d521b22699c7750e1d27361f0880e8cff344c33f486d87b6203a354c06312c919fe354867f012a024435f865b0d811aa635488639a722aca354c6a9012a024436986bd0c521fec5438d33157619fc34187ff109e35b4431845308ae20044d6886d139a209420b83d3151535c605a80af0e8214142538aa690c719fc3fd8a871ada1aa46998ab715761a0c31c8801016602c44d689af10da218c4e689c1104a203c2088d6f87b611826b6c0b1015e0dcc1bc837f150629ec2fa8d6b81ee055a6b4cc35101d359e61a88209a8f02d4057873f1a8d35962128a8a9ac71b244078d6198f6259a699c67f012a0244332866f0d791aa6354806d00e21abc699867c9abf03c41a34d5d875a03dc1d8467f9a3619fa6adc2330505356605a80b3102a1f7a6abc7a5104135564e988209aa7037c1994d5193a623b64d988ec92f726cc4bd4d4993ae316c2d8467f9a9201c403686810d4219fa6a7c95112da23ba6a6c94b1386268a6a5c599097a12342ec8c050b61352604a809100e201b436986bf1a661a02432c865136121a64348d369a8f14145494d4580c626b26a1c10b0bb5252649f810b10da25242ed4d3d9a7a0cc26a0c7a50fbd34fe2cc85b09a7b018c46f485390a6176269dc411104934e64248a8e9a6f16642d94d3583b61b32681c0b3015e0dcc1bf8d029a6720d45474d318a5218da697c0b3015e1d041418a7e9a5b1a2c4104d2b816602bc1414d298b462142693c64d101534963bb880c9a4716742cf8bf6914723a44e788a29a43042c3fb8a9a9a3f0e545474855937a2152687c3731a1d34761d48a8e97fb2ff40474d1b90862a3a687c3630616343a68cc10b06c5345e18583609a2b1d943af85370a1d344e41d8a8e9a23036c19848cf81be233a687ca83073a2a3a439c87300d534361bc8a869a1702cc058837306f211842128a869a13203c683cc7d10012f7e5ef89b09a0b20ec55d4d03850209745434d018b3233fe06f85b299fb0e144004cfb909a2a3a429c4b308fe13fa428c85310a133e625e85d899ef26dc62d85b299eb037c1984cf3811e1ecc44389611335249e4dd892699e311e42a384ae99df1b843718bbb0f6a2f02676c80f137e21b44e68be899d70e54674c25d050115462a8854d0e19339e2a984aa99cb1c4450b4ce399c62da43a18af099c71cd439b8ae499c31a1c5ce4c018cd6300266fc3a903e2055266ec4050685308e3e08c2299b7094c13f4cd98eea1c3266bc6850d91335620b8cbe99a728743bb8a14995f315c4d74c83944a210c4fe4c8190da25242ec4c6b8c9a209462ac80b186b31344df4a01997e25de61c85d8915326cc4a64869980a1762031c9cf1291000661a8a210002042c4fa8caf186a288450089f10002042c08489f50ff2) (ReplayFast.packedGroup 6 0x7da133c04704cd09ae023826a84cb011c13244af806e12ba256c037095912c601b84b0847700d411d4239806a08e211bc035046d14560588de48a27151c6a34457806e33c2227c45708a621fc5bd87f716e6115c2158b8310922dfc2128b1d14a62a5c213842901461044503844f109a2ddc65f89d3136626c44008dcb06fe14545818ac916f201941a180e9133e089411780f3004a2d7c03d84cb092e144a4e0c05502a921fe22b842b170621245bf8425163a294c54b84270852028c4268b7710fe274c4d989b113822de428a880090ff104441187a50f4e21fc5be4dcf936226cc4e98cbe9847148c3b549c18e662dfa43fc411197e20945b9868710fd263639f8b5e91d30d7c6a8882291031ccc5bd487f96ea148c64483cf0ee521d602a850288af21fc5af898d16f6115c4748dd5163a294c54a8a0514a22a5c4cf8b7910922dfc28a87bd0f6a308c421884d17062df40d68b8116ee20044d789b1138626cc4e089d31046208420e868f0d0e023c5ba888102ea26f45f58875160638a47168e4a982b34b465c86cc933f1cfc6f1498d8e72378a473c99f131921fe43f8457182a0f6c22d83f5170221246ea8b1d16fe11746e78ddd16f20fbc581830b1bd624444738d071be537765bf87b516fa341c692487f982a1c5c26f845711d2375458e884916fe20ec421884d0f6a2e0c5c08b7716fa37741b98801136226cc4e9882310421074347887e9bbb2dfc54b8a53182a115c61183071baa2c74474846103ce2b243fb837f1bb9384e20e882298e301540ab4c159baa2c745bd8457152e281c4248b7f0e661f4c5bc851518e20f6c1f783f307e22c0c03d830b094a30526f5c9b9100131c64248b7f16f61ccc5bc84570fa6294c54b8a070e1a1c3c63884a5046201ea6eecb7716fe2dcc6eccc5d1a59115e183845698e31c34387849b044e3764012445791d2375458e884916fe115c5af873f0e722de45bd883b109a2e0c5bb85151bd6200228ac37306f2384a22bcdd5163a21245bf851508ae11746e78c7091c726cc4714c719bba2dfa28ac83b170621245bf8515109a2ddc4748a53152e281c63883a9073a2b245818cfd1bd726c44d989d31a5a1fdc5b94c7187a20f4c2308deb1c86065c12d82570fbe38ec71948e184621c3a28ac83b1706375458e884916fe23a45298a95140a294454b8a07108621345c08b7718e20dcc1ce8b03061620044d789b1138626cc4e088e113a638b441188211c4a10743478687011e2dd444089bd10ea38a47188775101e0f9c035877916fa1db43b5851507a531c66ea8b1d16f61ccc5bc8de716060de423088e914a62a5c5038c7116fa1ba472687df0b263922726ca97140e1dd4662819707aa0a14400875f135e262e4e1898a9c9311843ef8e4d0462392403d4e4d850613e438a4c718f061db43b587df05460a742b785930146079403d4c158e2a084c63848e98f4a375458e8a97140e0c1c4248b7f11d20f6c1f783f308ae11741f88b031b9e01ec1858e4d16be1cfc5bc8801198a26bc3ef89c30a9a238460a4e4d96fe1e946eecd071bb938364d989b1100123a641d8b8310862e044248b7f1baa2c744268b77060e1e9454a8a0514a22a5c70684df0e7e2de47268373073a200458189af136226b418589c31366273c4e089d311d238947138e511c9e2df2728ce2d0f56023c44089bd10ea392c7144e4f8f061dac3ef856f0a8a165a726c84916fe383439f8b79109a2ddc39c883b1706210c5c08dd5163a0c1c54a8a0514a211846f381d916060c2c1bc8801135e26c44d689c31366273c4e0896913a623a47168e251966389c0478881110e26f44b08875133638a43d98e4b8ef61de40354e0d96be21345bb8843170221245bf883b17060c1c3d28dd5163a294c54b8e0d16fa1e9c3d687ab16f621fc72187df1bd637fc12d8e3307a137ae14080551bd5390e183858f1c8521fe1368a95140a29441b9839d160620044d789b1138626cc4e089d31c4a023c440887f137a26ec43a897f1c521ddc3a44e4388c2390c12d873109e60a02721ce43014538364218b8110922dfc4268b77060e1e945298a97140e38343ba8e3b1c960dcc40089af13862704405863f16ea05bc1e94e4b88c239260f58dea9c8f129438a4e458f1a1dac2a3870c9beb20046fa89ae9c87070c1e94e41839e0f4a71fc5a116e538f606a813a9c771e1c3c4807a9c730a741e84e378326203a6a6cd4d011d38d628b876a9c670b141544e318ca220240358e2f85760cba716c6531c570fa44074e29901a202c1f483e70ca201aa713c2e105be0d7a712c41f1c471a444124e2181b60fa41984e1f83260cc270ecd430fca0d8a70dc20d07a121ee035896110f538663498e178b42176270ac63f16e9384e6f38b029c2304041b14e0f8ca2202a42ac855002138363b6829d0fbe0a8c2c9858f00f6028c0b383d2922f26ac48b4e0b85460f42704c0d30661381e4988915937a2452702c7a5103e177c25987309c07083411d4e0180aa05326ffc20f07a137f631f880a9bf708fc13d4df99872350a6fbcc35101937d64e189c1101937ce54b8a0707b60fd41f983f1065e2e0403d8213094a20343ba87149be31a1c6f7c7a710411e4e3c9808e9bdb0a941e84deb87a637942304de989361c326f3c23300c9375e11f82809bab2a5c50383950ff2))) (q (ReplayFast.packedGroup 6 0x14dc3b24e9f86b6234c14883c70176058a74ec2db115939d605d8e749d3715dc2894cf799ee200274cc6eb0dda2f8a74bc6411c953a5623f85b49d27193c3258bfa9a470e0c1eec30d07b9251e10a82191a450ee631d859b061a0e0406f8cff127e251c488886b0c3e0ee41984e918b3a167c4284e8f8b522162746caa914ca2ff2745c74516cd3a2627086c69d0f1bbc122c5a712a5090e122824317c518f631e8e858b0e1b1a741c2130e1d3a061c188009cff1c4438682cd046d39f62a8859687bb0f7410c832e9cf7246c4894e658b32274c4eb8da51152399449b4c81990226b273ccc39104139de31d85b29ceb058c0728893115d39ce20b83609ce31ba43d3895313a22082737c5710b2d39b620d841917f9057e0af8bf69cd7215444c81109cd3224c43b4e67815a02a43664a9f953e007400c801b12dd39964b585d91cba1b1a731c4930022246272ec4710aba16cc2d880d909c214e472e4e61861a254a718ce3102c1397e37086e71c9d397624989131236214437684c49cb710646da4e599136220a72bca471cab254c4e84e5383be217c45b4e4f8082158c2628011124139363258e4b891e16c2724cb070d0a2c12721c8b303bd38c61ad8be09c5316842ed4e038d9232cc3258bfc9be72b8c1c18afe9bd737ac1be838315f537ae56e837915bd379e6f38deb172a1a4c5c34deb8d0e1a2c5c24de7975a2e4c3428ba09bcb0c4c1af4de3975218fc5ce4ddd8ae615ec2814dd5854a374227bc4f70fbd372e07c84030685370e08585de9b7336e456f8387158136e61bf837d1579351e594877716492f365db874115f129de662807b09521c4a539cb2b1686291c5e44a6f854a38ec3b64a6b9c761daa533c0a10aee1dcc4f382a694c7074c0964a5f8af6137252bca571661296e20b8b1894af291c58c4a53978a1ddc5db4a4f812a024435f4a4b806a36e2523c4171049290e04e86be8d7700d401983448d6f1aec04f86b689fb128c27e405b815e016a51fc4a10a4a172c3b589e70c6a1e345e64a37959a042c59049cf939e28dc4054a3b944e19f42e14a278b92069c2e1467f8cfe198c5134a37901a0f84584863f160d287e00f8a1e94672f7440645d58baa0d8a4eec20d13b928c610d8c2e944f189c33389e700f5287e0788a1b868a0d0c1658238939f273c4054a0f8a4a11f24f3c76b058a1dca4eec2c1046d273e59d863f1671009650580249387281c4e749bd93fe270a4ddc9f7137926ce51389ba9363284c4d949ab944626aa4d4ca2b1351269e50f89a6934b280c4d249a393e6268a4d0c9eb1341266650d8998930b285c4c2498393de260a4b8c9fb12e125be507896e88631094218496d93ce25b24b0c9e512c1010e01880428073277c01c490f804e243a051c0351361016e018805a80af00c402b405980620162028c0a700a1013e053804e80a7029c029405180760142027c03b009d014e01d8052803b0074051401b8036028a00cc0190145009652b8024939f294c01249c3949600924deca43004926ee53980249367297c01249ab94de00924d4ca770049269e5358024934b293c01249a3947e00924d0ca37004926665338024930b298c0124983947600924b8ca47004925be52d802492db28cc01249619462009204cc0990049025e04b8024809301240124047808e0092021c043004900e601c8024921f2774012409b81360092022c045004901ae487806a8023243c00848a1921e2282047c961011d21764b0885c9173258445c489f92c2227a379c9990de521e64cc887890bf266442f485b9332216a4acc999130922364d5888c90b326ac42c49559356260a479c9ab11e5231e4d588c6913726ac44d48939356224a438c9ab10e124a64de892891a726f446948c5937a2312448c9bd112122f64dd88bc920f26ec48348d19376234244bc9bb112d24de4d98936910f26cc44349539386268a445c9c3111525464e1895491f7270c47d48c1939e230243ec9cf10f924464e78952910b244444240c99222032247fc91111fd24f64b68958927725b44a847e793521f9a49cc9a70fcd24de4d287e6918326843f346f392de1bca45fc9710de516ae49d85aa917b24dc2d548bb927a16aa446c9390b55082645f8208911722ec1044887917a0822442c8c10411032644680c890fb222c064408f910e023a43cc885011d01ae43e806a90ef21dc035485f90f201aa008c85f0021217642e801090b7216c008485990b2004260ec04918392f9601f8be499e320045d44ce78092370a652c6e9194931be1bc8c6e822700f408942f781560bda0efc0a903bd078605481e081cb00ac072421f805a087a110c02d0441045601e8114822300f4088424f807e093a128c03f04a1130e02084c2898b01042624493805e124a248c02f09211256017849480a300a4028404f8052013a2c4c0ad0b11014e014805281c700ac07149b18582380a4cfc39d1bcd21fe01b8ce689bb012426e44d78092135a26dc04909b5136602484d880b7010c02d4597816a165a07dc03301f503f601980fc81ff00cc07f430981660c220f9c0b103e507e605881f880af010c02b41fb816207ea02cc04300b107d605881f4824f01140934129808a04a2096c045025904ae022812a84d3011c1344263808e098a097c045025d12ae01b84aa847b00d411e41f78162) (q (ReplayFast.packedGroup 6 0x106420d830d0f4a39445e087fb171e38f45d98a3f0c061db43b5805b050a277429183c70e2605642df86330d7e074c0f3814c9c7b086c3bf833517f6217c5f088950ad6039405c85de947f2dfc5598a2317663c4c51f80f501d6170c3b689ab09520a6c03d4dc7882e2cac56b8ed7156229b45598a210832106c2088617061a0f841d988fd138a274c6ce8ef5139a20344108ef70c7219443ba87a51ca22fec5e082b70efe0f1c5d9815902c628fc3198635016e1db42bb89ab041e0a841b8811d0035261e3478eb30ac2194472986cc914b1d5c1484747805600a4000813c8b0f106420b841b061a1a3c34586c510f22f8445288b1113a2fec15b83c702c63b0c71e44b59b8e271464f84b510022ac225acdc7138a238c4e4896b137e31346218c9f115224941f0830d0662105c4008b2b096a194c0c58ed70d9112d640083e11b660854518830d06620f7461f86170b0e18e432884b48b0f105c5958a6d0832106c18683e11d66023c5f0898717f63a7c76b86c71042161c3d387469b8f273471686390ca23c146e388e3124a22a464f84b49e27171c5bf44b59e0a0c3461f83dd10be22541f0833101a62fec5188419083620045bf8a6d17662f8434785c70b9611fc2538b6d0b0a3c4406a804d1e1a12d42744f1196fe039456b80bf017217d42ed8b8e9e0b0c341f08ab1152a1d045528801135e32c419880d30b96129c77fc7451521371e1868dc71dfe00ac0148001187e23964728c9902793bfe6e389d311fa273432883e1101a38b420c841b0c2e0c3477f803d000e00ec5368801135e26dc6588c9907ba3bf409f887b078e1b1446c88210ea60a4277fc9d307c220343ba89cd0ca238b420c841b0c2e382446f886b13722004782868b1a5a1e947288bc11dfe1dfc5d98f098eda27743874f058c2e382443589b9082e20045c787fb16553bfe4e988210f4a23f43ba841b0c2e0c3442f88b10eda0a141e381631dfe031c4604e0993a623f44e686511c5a106420d830d07c236cc1ee8efd042a2fec43d83c717c2236434782911ca220826e3c9cd0ca238b46e38e0915ae28d44f4841908363c126e3c30d0d16371c7848a2118c630fa6e3c041007a371c5364f09939a19441f0880d1c5a185c7844f0f894e170a786cdb307ba3c2e10a8bf69e131a2c47e841908360c3477b8ef517f60f7415b88df078e018c0b18f078b4a03042ed4e09939a19447168419083638245c78a0914aa3c1640089af19620f745fd8be10d1e3bd2781c7fb14813c0625085c29dff21ec4c886f70f013bf618683dd0662217c05d88b102c538264e68639082e0c341f087fb16562c7440085f5135e32c470485c69df7002c00785aa9deb274c4b488b51dea2f8277ccc631a453bde4e98969116222ac43c88b30d1e3bd62b081df0d993bce0d986c89de30c341f082db078223f447f88e3139636cc518880d042634cc5d14eef861a27144df88e3126e310c1e183c1040e1d6c14880670432058c06c8334988b0f7415b8c4511bd3bb6576830d07c22ea41c18cf1135e26b463d88fb189a20341e088230eea1d4c14287a50eda2e9a775c75b05213ba607083349dcf1a3c348864d139a271464f8ecd15ea2004772c8db1bd53b8e10082209d9b185c32689cd138a238c6d2830d07c2215c766838314da2ac45f0835b1dbe058c07083350b663b8610a8ec49dbf167c06c85b29d9b19344e689c51b4a215c4e4896b137e313464f88e3061a0f844008db31d4e0f741988a6d1562085406c8ecc99271a6c6494edd8ad6176276dc69b12ee332a76cc383061a0f844d789ad18f632c447d89cd101a348c6d98ea70662150c10a80d90b5e21cc43b8859118222ac46886ef02c60a441e34ed78d163b563fd8b8e9da719344e689c912d626fc62689c5193e238c6d2841908360c341f08db31d4e0f7461f8331042a03644008a6d15623b367668eb38d1e3aca766cd4d1d9a2f82768c6e3161d3b3e6a68be11d263b3c7628cf69d9f037406b8ecd90e6121442a4ecb8dce1b9442a4ec98d163aa2763c7a7174d3b162ce859f10a93b0e06081149d7711fc3884eb9841e0a9a72dc41b1cb53ad640089af19620f7475389b712d626b46268215065a3aec20d8419103e21ba701c5991725236e34587fb15d121be75a81df1c050b561868801135e32c419980df01b20f747538c3f136e25ac4d68c4d136a219c47d8823104a1a4434782d51d7235345f0886f1166236c439835b1d26077c0b186cf0792161c102805105ee09c216ac2d505b60b7c13883c902c61d14457887100a13afe16d8bfc917f254c2da846b117d3ae640089af18ae3ae2196c801135a3134412868f0d22208c4d78cb11d4e23ec62b8215005a0c3475f88fb18ae086410a821b005a0c343258e93128e21ec5f089530f5a1ec416d88bf08d60f0419685b49d7f3adc75f859d0b623b0623589529d7f216c42c88b11106058c16d83c89d7b35345f088731d26123c2dc4ebb900226bc6588ea7135a313462b882110461a4434784191d7335344418be110e63a4c24288591d6f167c06c8cf6890b167424285b09cb30d847138e5902253ad645988b51a9a3a4c759c5610d8d3ac63718b8c9d5f399c72986c89d5b167437789369d570a6c3b64ea98b32176a753c30d07be03841984ea5803a00640234ea3866206141e14ea18ebe) (ReplayFast.packedGroup 6 0x1b3c0a088a712d13d7e20c868f0d223d44767c0df07020c3467e8ef9135e26dc62b8cb11932310419982151d9e00f401d813c9e9b3d347aecaf71eb7210c5714f4d9e9a3ad675a8f599702210c5a54eb59eb22ac475a8e669eb33d447aac8250832106c1c18ef91eaa3a044d789b7196225ac620886f9e8e21ba7abc0ad01522ac43678eb590ca3a0216ac3831d6a0b527aac383100230647534f53908626ca77cc3831df13d465e38f4f90862d627a6c68b0ff63d2e5c88f4990862d327a3ca711e8b210c5244f4395b2210c5624f4196de3cfe4218b489e7b0f8c40682b707813cee20d841917c139ce1898e729e73209420c841b101e202c3638eb307c614f45fe4f378a8a165a79aca830032007400d89a29e6722dc0d881de9e6304cc3644e158c9a3852797c41908360c345bf8b9d1bc629b4558859b0d0e27344e289bf139224dc4888c4d12d6187430f88210ace1d6423a815b10c221e449688b70a22077c29886ca8c3326bc4d688fb189a0f0c30c88249c872e541d98ba90e822e8c7218f2f10d6272c4e787750e8a32a45b24f2f87c22ea43a08ba3172a390c6d982130e8a329c5b24e4396ee190c4e689c5193e33c20c5ce671d661b246a6818b1c853cb678b80d50d0e3acc3638be117f6215429885a70c3938260d1815698c72e746838a9d14b228346318e0d1c113cae31f8687139a30d44124ce18c9a27344e289bf193e31344008ce110490046288892d00d628b40084f299da62dd45bf8f278c7e3c8a792c1b70182058a791cd0713993c860de81b3027d3c762c284bb09d13bc668389cd0c72318c1f08b830e822edc186833101a6172c2538c458e8a2dc2456caa11422297418683e1188a27144df88e31886313419883c31046209464d818501763bc40dd88ac988b0c341f089cd101a150c622895f0312064c1e1833111c623f24afc65910be2572379cd0707c21d045508a11061a27344068e0d11fa1bcc0c988df98c60cc2379c543061a0f8432c895b12be2574455806b07ba0adc3bd88df078e058c005800d018e1cec37988c09e0b0e147824f198036260a782c2b71e32039419a82011e093c6600580bb066a3c1638182209d7f0c344d789ad196223ec6268db30782208c15d8ebe9dfb185c5958a2114da2ac443b885f112622c43fd8f19171d32f600d89aa93233b5c595404d911a0c341f089cd101a19446228991104a274c4e889d7114e238c47d896b187e0cc41e180bb1cce2fec026887693231ffc3458cbd186e3c1434883e1101a31144e68651111a0c344c8885f000a00f452088b106c2058c47588fb078532f63458cbd1dfa3c163f68a989dfb1a2c44689911d471fec52a488d861a0f8475141158c2e0c341f081151dfa27144df88e3193e310c6268c3f1b660f7419883c3078232fc4118825042a02ec16d869102c622bc458889311ae0394148875b126e22340048f0919fa2ac277ec617061a0f844e6880d0c7219446228f051e3a3c82026cefd1262224c0264f1d9e3a288478fcc6f13e9045630b830d07c20d2c78f89c5137e229c4718c43189a30fc6d983dd06620f0c1e08cbf1046209410a80bb05b61a440b188af1162224c44d88d701ca0454148875b126e22340048f090152029c09f4f1f8c2e0c341f089cd101a18e43288c451e0a3c7c790c82513a627444eb88a711c623ec4b58c3f06620f0c5fd885f01763bf44988895009b022c0db81af01ca1b3409f804d0b113c7e3458cbd1e3b3a144c88f1b900229b278ccf0701ca058c19a81b7042a177c2ed846f10b13a8e71689c5137e238c6218ea29e2f38b45ee8e209e131a3c348830d07c226444e289bf11c6310c626833107860f0441180d51d3926463478691061a0f844e6880d0ca231145fd887b17c22644784882313a6274447188fb1dfa0f0a784c30d07c21eb416d83c10f0223f44718a30988b0c346224e699cd2039277bca95140a185c5bf838310023a1618683e1135e26b463d8cb111f631344e68e2d0786209432886911df9396e4e4896b0d9136f63288e84912f36f4659856b03be177c2ec88b30b4a225c0884dbd8832105c20d887910c222dc49a81df0d9a162427285df0bb2031472d48b595be236c51c89ed14fa0c341f089cd1c5a20343288f091042274c4eb88e3115225ac3fd8ae9116a22445fd82bb1ded22d644c88b517c2077c6de4f098eea38b456f88db147227b453e87a51ca22bcc3fd8ae91dea2fec3bf8f0915dd3bd644c8ef517c222a42b58f158bbe176406281108b0f28e44f68a7d0832106c18683e11e2a20044d789ad136e31ec65888fb189a32644e68e2d101a36cc1988651057603542c3885f10e621ec41088b111a2264472881630f020f1c10b82909e2b28e44f68a7d07c220044d789ad136e31ec6588c4d12d62734716880d1b66194415d89869def0cd407280b90b4a176a4c3cbfb130e2f826dec6cd1b7a15742d281110bbd3b0e3d38bba947f0dcc1c1838116fe371c45488e3082e2cac76b841908360c341f089cd1c5a18e43288ec312ce259447d8c4d147e2082761c38107062b5c5588a6d14422dfc71e860316da3b0c4488bfb1e22086419a4ec3916a2f840ef8e9f8b0a1b3271ec3831e26034c1378334947f0ecc1f0880d0eea273432886391c5a2dfc6e388a911c6105c5958ad71dae2d645588a6d1442)))) (q (q (ReplayFast.packedGroup 6 0x1fbc52d4e1f8b4617626e3cc4d1ac32d54678cdef16ad3386015802d0669318e4e68d610d8d28fe0a98155033e07da45ac5990bb122b67628952912f11c426246f39092019a1eec91112c90b56033818b907a21245ad41158aea14a2042ce1f0c5d019e042806715ea2ea408a838106ea2cac16a8b7f03162e747978f2a83172ea432689cd139225ac4df8c4d188627144718da507c20c340c5882510460f0c1e08c9b0d220b6c766418b956229b45108ba9061a106c20c8ed703163acc19a85b31dc23cea16ac06715ea021408a837507022ea41f0899105aa378c4e689c5137e27244718c4d07b9161e25384b58f061c3216ac06715ea021408a837517520e044c885ad07c20c3416a89d313a2238c4548c7b11f627347168651096a3cf477e83c2896b019c0428af5022a0b544e88c7b175216b451f42d580ce2bd4042811506ea2ea41c0899107c20b544e689c51392238c1eec96b104a106420d8ab114da2acc511830d03163acc36483351a9a084c10d88b31766077c0c08c2885ab019c0428af5022a0dd4595838106e618e43fd8b8f1752194c3288991104a106420d88210b5a2ac45368a2107c20c346e38ef511c622a44488bfb04320cd47888e3c822b2ea457a83e1061a045425a8b7f19c219344e689bf188631341e183c1104622d44124115956229b45108ba915ea0f841868115173a378c3438f2b139a106c20c89c5137e27244718911189a25ac617833107ba0854796818a80cf02140338a5d14222a8457683831c86185c16a8b7719e23bb420d84191db10b562d683830c2e22b420d86f280cf02141f0830d0b0e0e0c1c28a7d1472225c573864d139a27144df89c911c6310c626896b00ce1a1c57582d510460f0c1e088b585b63b9a44bc587010a16b41c189ed14fa0de41c283e1061a225c4e989d111c631ec47d89cd1c5a203432888b51e7a0f0c1e088771126231c78248b58b5a106c20c88b4912f0e0c7728385147229f41bc8deb07c2225c4e689c5137e27244718c4312d6019e412841908360c3475986c70d92062c79d8d4d066a2314459892f03be019c03481830b120f1c39f8ee2912f209420c841b104216b451c8a7d0ca2194c3fd8ae9116a27144e488a912d6225a2c3cc5d010a318c2c38f2715d5161e51c89ed14fa185c2c3882519361a44400888d07c226bc63d89cd101a194475f4c63810a3a1463184b51e563bdc5ba4e858c9a3c8a25acf291da612d2631c0851daa1a1c08a8c631002283454e8e84822b16b425a888d0b5a12d408a4ed58b5a209425a8f2718c53b3e3ca870e9d6b2f043718bb2810b02144e98c9f1d6a2bdc7408bc69d6b02147a78f5b13a6327c7404085810a0ee2751c73b17490cb63a28b64810b3d440428af7065a291c59687f90e762ef2042c0851eb5387e0e78634810b021470f8ece9d3b066406680fa9c3f1d044218ea319522d4a3cece1f10010cb67a8868b065a2e4474e873b15ed0cb67ad879d010a0e1440089af19621a1c19683850d060c341d98eb50d163d242f88ecf8e8a3cfa75ac665129a170c2e386330c5e034c0cc80cd02f211e42a38331013e02441ed85290f22206a3cec79d01090f7e18683de8f3b1a1c437868b0f3a2bdc5c883831d021fec4d68b2d17e2105c6f282471d3b1fdc5de479d8d061994319862f02b225343458e9d14fe3b945748abd10021fec2fa89af15be171c2e188fb1b9203d42a383db00f61e7440d4e9d9d0226bc47d830d1d3a0f0c1ed881b1d47210c3ca874116a53a76345841710863a4e58c88db8ff62d32042c08507730ee45d548bf861a0cc41e183c101b206ec74e43b990862d42042c08511b60ee47ae48a781be33da1dcceb51eb220941dc88a7173a193c32588be9c3f26dc4b58e6691b71a1c437cb9f065b210c5a74085865a02147ae886f11b63d62655c78b1035236e327864b1ea222fe06f8381104a106420d8821061a33f477c89af136e315c658896b18820ccc733821b042a3b3c43d808719961eac4a388be90df21bc7ac43df87be387a437c64f1ea2209420c841b07063be474089af136e32c44b58c411cce21ba042c639061a1a0c0428af515ce18cc0ac868b15d228e44f68a7d0d1e1a4416a88230d8a23f464f88010ff637aa362c3c907860ad416d8e9317c10b5620b88db15bd021616a8f5907021b1406f8085014e2ac40a08cab1d01021630b808485ab3d6430b82d51d462ad44218a8c9d473d44347830d07063be474089af135a32c45f88c411d263d9c20b8a411e750b563458ed505aa29ce3fd8a9885ab1a2c347861707063be474089af196231047498a731d460b52539cea31e750cb61d98f4d065a291c5398adf163a2a147b28f54865b0c34348868f0d160cb453e89ed14722bd45738adf1bd6200420b8be91d6e26bc4d68c5719622fc472c8de51c4e037c67f8be1066607fc762432d865a3d647ab86171ea20c3474089ad17e23d847b3c2d5007a00fc1b38a4085ab0e0c74089af1962310416a4f61882e296c4218b2c9e9b3d347b08f5d1ecb3d64453c8250832106c4538f509ec7085419948a78702037c4538cfd1d9e26dc4b58eb29ec30cb47ae4f5f8f161c4a196c32d1eb1344618683df1a210cb61c0861701be229c042cf5f1ea2037c1c0868f0d220c3467e8ecf135e0214658832d0665229e05680a9014e) (q (ReplayFast.packedGroup 6 0x26bc4d68cb1189a2fc41998a471046326c1b0835f03fe06fc713810317c23b2c4564609945600dc0198017002a004c7ed89a319fa26b46268a470d0e3f0a1d0c013002a005c0f8883f13650b5e3708d0283e327ec41d89f705ae07c44f986090742288a304c9f7107607c44f98a2b0d76105c18989e513be20044d789ad193e31ec47d8c4d17e2208c5238c9b06c20d7c71381bf011e236418984171e7a00cc00b8015002600d41a28347073a0f6c4c1880d078209047aa829083e31b0c5158017002a004c0f8884b13560f8420b831313ca277c0138df5100226bc4d68c7b196223ec62689cd1e7a208c5238c9b0c320f7c2a188bf12bd07c6019803106e60ddc1bc89eb144618240f842d7907628ac4fd89f7082e005c00a801314260b5c4d18fc5139a26fc6268cbf004a3f8c3f68a229fc71aec7f142d7907628ac4fd89f7082e0c4c4f289df0066005c00a8027002600d41d08345068e26ac1b983db100226bc4d68c7b11f631345f8880f1e223cf41e08e2519360d7c328887305ae35327f4c3791d093f9e233850e9f873f0c4b74fe38d86341c7f14ef38d1a3bca7f2c10f0bb53f8e5098017002a004c74289cd138618e44a64fe190be24141f543a1806600d41d04fdf918226b27eec3db1be93f6e01980351fb310141a346bb86e60de435d89f287430e841a24fd787de0f42711c41b1c4514ee29c853b1a7d3f560ca81911a6d3f4e12d82fb05e93f461f08df49f9f0964216837097bf2f7c4004fcd97f63f2e5f08fc9883a389c4114fc785461db27e2c017002a004c31c864d129a270a7e1c6650b951bf663d880b18ae254c37e85b09f830ccc38385b89f7f16240ee86ce9f73292c50b4fb1806200d47dc49ef802e00540098fb1135600c401a8a4b142e1d044f74fbd83aa073c1ea49ef9f7227ba7ddc6e50dce21427dcc307050528ce519833091cb23941994d3d8b32037c69e8d429f6f055c0a981c503ed3ed63c2876a9f67123c2438bf69f6321244ff4faf918226fa602c5991a86301467f4fad83b21b227d5c5770c6907260a681c903ed3ea61c388009f4f17bc2e3478d8f1e1e3403d4fa5874e3e8e07b83429f4301dc03a87a29f3f12fc2608be29f3b101c204807a9f3716542814f9988ee1372344c6891b853e5e0ce83d69f2b0f4c16183d89f270b5c102828e9c670f4c1eb82eb1c653e463f1832e9f1f14cc2484f8d9546006c00c89b097eb085c5fa4f8b87ce3e263bf880c9f0f1b9c18789529f0301045fd8f809f0b2fc4460836106be1bac081810717c93e0e1cf8064824f072c0934f818ad207045f04f7d86c20b741b14f7b81aa0c441984c8b8b8e17240d48c8a985b372c6164f7980aa14027b7c4a319e93c8e00d801d008907c60f881569e2f1a5c6654ed9909a2d4a699cd330d8a3c5c1c18f6f0832106c7be8ed90c863c8a76cc9fd14922a341c18ed910013c5e4268b589a673dbc3628f171a663de42fd8f7a9a6721345ac8b4b0bfe2b141c083e11d0226bc63d8cb1101a34cc6174f179ede1b147be8f1713fe2a3c5ac8b4b0e822d4c7bf84a71e1e18e433889cd198a271438a88e3042630ba7bfc74516913df642686c49ef73dec5b6874317653dee3a08e8a9ef32dfc7bbc74116f13dd6254870c9ee7166c30f4f71819603ea7b7c6c51edb21044268b5a9833037c67e8c1906613dae10082b305213da626285dc9ecf080c1104f659d060cd27b0c5990bb635144004d33842634ca7aac8fd13a63d527adc6eb126d3d5e4258a8c9eab0f043a988229ea3274c4548ea8939726fc488861c91ff23fc4e54f4d98b624e27a4c59915cd3cfe79f8be09113196c2e3469f91121a7a79fcecb11813cbe23d857509ad3cb623f80d30b6932163cf8c84940f00cc01b8a070cde1732795c041007a1772794c6e912a53c9e03589349e2f0e0c5ac4ecd8fee2d32362cecd0d8a212457f4f118ca63c261f2880e892b125448b88769e0b25a46ce8dbd10e53bf64548da51d5204cc69b4ef988fe34fa362cecd162a2c24362868b160a2c4456e873b1def1fdc58646c58d8a20944e98c9f15ba2c4439d8b0d10021fe46f54ef585762032778c77b10191b1620b8afb15ba2c4439d87f9161902e618983611cb2167c05c80c10d8a33da777caff10862c4a776c4790a8e12b2771ce9d0b953b360338ee31d993ba6115870e9dcf2f24772c84916b93b8e57c8ee316b9396e72d89cc9dc73b8c4248bc89dc72eb41c18e851de13b8643888769daf11fc76ac59b0b613b4e37788589d9b019c749cbcb1ceb210c5ae44b7896e387a71ec4a719eb17c42e14ce18bea171a452c6650b8d019e033804d05ab21245a84207840e2292026c04d00ce2124571404d85aa0f84033830d009a33d47958849169619344e689c5137e23b46218c4d0786209464d8823037638f45468ce09c7b00f401f83670fde2902670c30d137e310c1e082db078627144718ce1011e21e45f088d911623bbc2cf8ec502c608547744bdd97ba273267ac8491c7922361c08cf48de72f74198404d85aa0f84033830d0b5a1bcc76686870d221a2c71e8ed31d26223402689c5137e238c62183311cea0f0a749c3751d253b4e34385ad0702013418683811e2e1a1c1f089c511c633845468a491e113b362d68e3d1e5620944e88c7b009a0dd475fc7ef1631390e25385c89c7b) (ReplayFast.packedGroup 6 0x1e546c1901315560984080865f100226bc6588c570126024404a870d0e1e11fc1098d911e6a363c54b88a501a6170419b83db103522964528d8b0b8d363e05880af0b3216d406980df1b1d36465498c8d0e8a29fa32fc0b1015e4052130c261152e404c55585cf016202bc048865f10020dcc6bc8a7b0ff2214e0ab8155019604ba32fc5990126024404a89af135a315c63d80630bb6373c7649019153e2a8c31c88530cbe16c455b8cd988fe33644054261816a02cc13086391b16196c3328aa3156e1a2c80d89af1b2231ec3d2880b1adf1dd43ef42619b062a4c8098aab203235bc2ed85df0fca12cc80d89ad1b222fc43d285cf0e7e2a9c3fc87310b862a1c11f84a104c20d8a80dcd831526404c55585cf016602c4057809110021d141b98d7904c229fc1408a7b0042097409781549adf360c54980b5016602c44a588a9127631ec4e989b70e7e2a9c41088250f4a10443ef87750f2a2adc400880d151e0dcc6b74d83a026360c4299019154e2aac2e780b5015e01c42818505096611dc2578261100226bc4d68cb100c617642ef87e50202406c53d8dc30ff22a1a80ec74114fd406e05880af0126024404a814f02aa034c07b8f350666086c68e8a7ea03302d405886830d161b7c5514261816602c40578093012202541b98d7914f605540ab80cb025e03dc4b682611e6a0a041c18a7e9b07404c55580b5016202bc61e85030a0a2a5c259847f0b32405c4a5893b18ae26dc2da880101a60dcc6bc8d82a02f16648098aab016a02c405785d90bba1a0c345810115461b7c31c85b118ae26bc400901586e605546bc8a7aa027173c38b80b5015e025439c8f991525404607b85c69f33140c7cc8504a01f1094806819917d540361c68342a0170fec1e845d58fca1752804c1a710fe008407e5007854a1dc27ffc345068206947ff50058682400e1fb83f900f540061a283410e1e1c440d285551fff0b3c03d4ffd8d1620842ec856b09893fee1e983d903520b0c03d4ff987e605bc0d54ff7927a275a7fac557035201ea747c5a71d1d3fce4a8861d1ee620942b381b901760614170887911062f8445888591d96058418c89529c63189430e81b9031238c27f8c5cb0e160d1a7f7c3e107ce108448388729fdb36f436386c90b0a06345fe4feb950e006c00c801d13753eae03589930f01387e7d58632934329ec00d801d0032268216bc30b05ad30b62328e1e8027004c6164f9d80263e72791c0131e4532160098c848f1b004c3c64c8b8026322a752c0131d4929de0098a7694df004c5374dd58026375204cc013013129ae0098a6a8cff004c33f40978026025a022c0130089026e009809a808f004c0234049802601226dfc0131b7d33160098cc49ba3004c6e84e3b802638ea6ddc0131b751e6e009879a9803004c6004c29802630a203dc01300f52ffe0098bfe8f23004c3c84fe38aaa12b27edc69310413f36301814e9f8b151c2934fc385820a9a5fac68b0d8d2f76247848717e9292e3da8730942f17742b485da93df085c187833287330e541b84129821604ea013cbdd185d005e3e58fc6802b072c09440139496285c4f78027002e0054009839913793ee625e89ab8b421a142ec46998d3220921ccc39913560e543a089829f630fa406d833693ff1a6c66549ef93de27fa7aac8a91d9122fe13282f1117d373e2d08dce9e171e9c4114dcf8d26176a672c1d91c0128ae34988249447168434285da9427193469f4a0b8b321772503c62f0afe1daa501c1e1036b06cc0da882493f718e440549f7862e167c4a9455f8d9e157c2c449f382163aa24f5c3fb068d2796321880e93bf166c32185b2804f009c4ff40c981b203224a6c64d1399252664d8e58920b0a8c1ec48bf85d21db2456c2f30895212e151843b07b1086610c8f0a8c131a6c25d85d887db0714097404d904a326c34f40378b3633da01ac6851a8500ce2cd8d010d262522013c0271092288a013c04d006600d401389f307de0d1a013c017002a004c013803680e71eac6a6403793061d047dc4031883e0d840df8824804f27dc1f68027009a00dc501830700621cfc50b403186f220044d68bf1061601cc0188015006a18243c1827d0eea08fc6fa835f07b610441e882e9055120fe20f810706c11aee4008d450bb918661b1823f1c0900de31c8379061600dc0198031002e00540098035060e3ec413e83a9047e268440089ad17e20d8c08580250c32284c32689c30be2171230cc037006216542fb8504804f0fb441d8a2b13ee009c4268a12804f0de418589e513be009c40089af135a26dc63d8c4d17e225ac407880b1c5a389475983e70eea182450b877d1f99182601b80350e290fb600b801500263d4a1d0c687104a07fe30f841102b20f4a0f8c3ed10be241205cc4cf09fd01364fb883b13f607c41d081ff13d628ac00b8015002626ac4d98fdb13460de402680b9108a284a05cc41713ca277c0138801135e26b447d8c4d17e232fc7118823193602e2026c0150026005c7ed89a306f228ac20b8313006600c44e18609142601341d48c3b06c204040a985f51002373c50546098026005c00a89c30bfe281a0ffc017002a004c4d589b303fe270c3048a130cde25320ffc013002a005c4d98fdb002e005400989ab134628ac01b803519ca037c1bf8417062627944ef802719fa))) (q (q (ReplayFast.packedGroup 6 0x28ce3268bde93f70f84519465f81be0ddc198410790c633ec5518093012201b404a8d131e6a30f453d8cfd13f626bc4d68c7b189a37f454f810701f63a744068c6507b62a2c5478c0d07a61a0c208842b104a2aea083ca8319f62a8c61e8a7b012a024c0488d131e6a197c5558cfd135e0e1463d8e2d135a2fc46268a4f016602c405289e310162034632865107b60f9c5458a8f17f6118482384111aca10ac54383611576041c82d88229507293c68f8cfb187a250c553865f1556025404980911a263cd453d89fb154633f44d78c7b0b96129c3ff85c70c2626b45f88c4d070a293c1d787f315762a0c4068a8b07ce3f2c686c68f199530f65278d1d12862a9c61e8a4f1a56089c4b6865f01d62aac05880af1a1a055a695ca4f1a3a34ac5274d7181ee0e8c1a24d1392862a9c689865f1b19344e4a18aa7149e08cc68985bf068a0d1c1b98fdc9a27250c5538bd3149d30f632f8aab1b0e250c55384a1149e2f4c4a18aa7094230f42e585c30042197c555806d01f634363019016987b250c55384a10cbe293c68687111b26180c53d8d8513f727ec61e89c49a1b197c80b8aaa8cbf344c32f4c3d993e33f232fc65f151630f44314c6587c2203261eca4f12862a9c05980af0126024404a8a8306e60a0c140823304ba343479a4a83949e250c5538df51fa20f6c5418a8f04660e741a0465f99f62aec61e8a4f12862a9c05980b1015e024c04880951ae21fdc54d8d3915660984309865f150e04bc68e8283029a084c11980d31e6a0de46324d718fee2aec67d8c3d0126024404a8a9b0d7e35c46bb8a9f0b4233ec5518a9b0d162a4c40589c5139222a44b58d810bb135de4a18aa7012a01c46568d769ae333ec55180930122025431c863f181a2a7a61eca4f12862a9c67d8aa3014a024c04889e3012a36a461e84a72036134455986030e222f4c2598a9b14f6084c79a8d7919fa26bc4d68c7b066e313403187f115761a2c4058d2d197e37d42ef8dc30ca20b840de8fee949f250c5538cfb1546024c048809500e229fc82e8aab1a722acc3a28a931ae2406c2688cad0c06132c53d85291f5226bc63d880b0c7218fc54f862f0fe2293a82ec943154e1cec39e8ab31b522a4a82dca2f014a1ec43d78be0a0b317546a15057841a08e282ac3fb1035414e30185c6a0a303dc2e54aaf854a1db24a1caaf1285413e07b8346a03b007c07f4d9f8746180c07b8c709a5f13043444d2186160d8a687c95312952abe37a80b3015e024c04880951a722acc5578f35203a26bc4d68cb117e21d0439990511b3e29fc5558a8714f635e41858d0f065e0f6c690836106c6104420b823f151609f405183d09a1f367c53d9051150e34e4559873315561d0453f901d135a2fc405980af042634bc13e823f1a42343a7e5ccfb154638b41c28a2f014a278c6fa880b07b619448238bfb150e0c2c41f8fcaa08f02cc0588395084a118280ec095012602445578f351a722acc67e8a7b1b3f2abc69c8ab3151e1bd4037874114fe0ea48238d2e955f34e45598a8f016202bc6cf8a97155e26bc81d88010e662a4c1b98aab1af229ec07b860302ad3e261f18f88955f367c54b8d1b156e31ec69c8ab3151e02d405980af0e821ccc39f8a7f15562a4c1ce8281155e20343fb83db15360d0c130872f0b7e13fa6cfcd1b156e34e45598cfb154619346cf89d118f61ccc4058aaf1555367e69c8ab3151e02c482783ef1b3e258c80e4d9f9a722acc67d8aa3082232fc6cf504fa09e2a1c828cd3915661ccc3fc8aaaa09f33ec5518d3915662a2c66a8d9f95361ccc6cf504d9ad2208a825cd27152d362634585990c9a3622824c5430a7a1b3a74fc68f1d3d411e11d80b3015e0a0c1058280a08b0a0c140820b0475136623d84d8a08702d40598d6ea083007c0bc503f904a40f60de85daa07702cc05780930122025440087390e7e1d141b98aab154e29fc6758283150e08cc1bc8f34a073195c40750378caa12242d85035816202bc036815702aa032c07f50338c3a202c28387750ed540c6084869d0bb53b762b68edc9927018c6268c92a05f08b41a3502d8f62208a815c9d313a2369463d8cd90b6140a666089dea04f190c76a50258e722aaa811ca7b06e60e141c38a83189629fa666c5250c5d0486090814c98330e1460c80df199940860ed86c8a03f03a40a6501b816a02bc25384fea03305dc1eb50178e722a4a80ac73b14fd404e3be880a9c6f191c4054337996231ec1f48e37066d3c9e79385889ec724c42c44dff8c86202a6c8c1770c693596185830d1aca2a1a6c5c5a11caa28aa6c1cdff04c522960698cf68cbf02cc057825d07360a022ebc30f1ec509866c18a9304c21cfc55342619b062a4c8098aab04c2040432f8801135a313403189af18f628bc052809313c6229455b85d7203220944108411037a1e941708d8b0eea37d440583db032a364454b85990caa18242ec8be109662fec39883e707c61fe45418a8b151e37fc4cf82629b233c0480c85cf012a135c39887f90b8e2a1c0858a4714f62a2c0758dff12d9362e05a80b30fbd175e4528ab720262aac13081010cbe20044d68c4d135e31ec05a80b30c72202c3ba85d71a8220822ebc8a5156e404c55582610202197c40089ad135e31ec31c880b0eea362c031868b0bae2a8c32d8a97202e363e23f870c914b) (ReplayFast.packedGroup 6 0x24400c801d00360124398501b80da199c331807aa02f17d42e4501583423e8a009c39101ee004a801c2cb04753fbe1668346997b01b400e8cbc9fbb01b41198c8d0e2215547ff4fcf9646091c5d24fcb98ba28aa7e1c06d2005004e0368fa3068a004c16581a908193e7e3268daa9f1f01b43c8876c9e3301b400e8f189eeb06745594e4183aa3902796c021003e12bc03c823a9e4f171c2e585fb095919b6036866d0ce201ea791c6630c693be63b8876b05da0a9a75cc06d0036006400e89709d4b069c1a14e8d80da129c787870d0e22289c2ab82cd00f53a06011852105512ace0e58ab29cbf1f5c36f4c75882231d272ec16f07ad393e2088cbe9c2b1ccc5864e11909a2c226ddc7a7161d36c64268afe9b5b0dfc57d4a018b3228026d4c1d101a1352e326868b1a9616644e989d113ae36944548c7b12d634fc69b85d91016203c5fa848f032213043bf8f269b470eac6384d9b8ade3cda6c2c9d117d135fe20b831306cd35e608b80969acf359c4054d5b857e0c2269ec2850ebd34e612b827e9a67359c6d54d1b8af6024a689c2cb07a1342e6268911104a208430e82e10ace33ca67dcafd06262bea65bc5490a5132be34286c698c316645eecfaf10152aee31b862f033a05e255bc0750d012ace0678178955701b400c8f22954f38545bb864317292a8e0d2840e936701b400d801d003226ca54dc4dd152f1404281854d095d2a4e02a8282951f0154140409180da0242545c7e11cb929fe18e8a7e80cf0c740334a4f8616293a543c3771b5919ee036819900f519de33b80770cf52a0e1f48fee94ff09b46994a7b805a2f72533c0411f3d251e016894680cf20740334243807e090a527c3771a7928be0548d7e93c7286474649438f2e3dd2431c46d1c9d11d623a8e5e902715fc53344d9872a3f3a130c4671f1d081e15b8206824f0ba475c41078aea136205ac20d1f8502ce0678126816314042b88504815f01b400d8019003a2662052c06d0036006400e89bc802b033c00a409595ea09745dd409380da32da048c01b1d4901c65c08bcb1d922e42036c06d10c501be326881280db01b454b8a4f150501b60368a7f151e01bc4218ab680df33ec551807115260254049809104c23cd405980b1015e041c326877500de26bc4d68c5718f632c45f880a5016a2a1c185894314f60ea41418281042608fc19980d31c2238024a1c095012602441308f3512862a9c06f8d530b72084c2f5c47f0e2902d604a80930122098479a89cd151621b482340a599f62a8c3268095012602441308f3500de26bc63d89cd151621b4685406f820e1dd467d8aa30c9a16b44a1807115260254049809104c23cd451780b50166278c4008373070a29ec81a85f9153616643ef883b0f4a2aec696868b13a639946d283210b6501b668d8ab7020e1dd45418a97012a024c04882611e6a0e0c13680711526250c55380b5016202bc037806d0e1e1c3411b847f003e03fc55589af18ae02946bc80df153629ec2fc85030bd6053a555c095012602441308e811e692a0e0388a93128632a4553496d894e172a052ccb118ae0254049809104c23cd467d8aa3145e02944f185b50b721f94325864f128e0cca130c943154e09841168aaa84c309840388a9312862a9c4b6849b1a25098669c8ab304c22a0c53f838714f60df45438373016202bc08c901e9557250c5538a4f0e1d2a0e130837312862a9c05980af1ab5098669c8ab3151e01c45498943154e33ec5558a9b18c22aec1308d13094e126c54b8a830c1e16644b6839f100208b46578d8498c32acc5558a9b151e20d455b8c611af12a0e5598a9715362a3c67d8aa3016202bc13088010c1e26b41cf80e900c62a0c0a64aab92862a9c3fb8aab149e323480a4d9398c216c26c6c3131e51361e20b8de49af3041c3ba80711526250c553870d1af2129c54b4d8592862a9c3888f2d068935e64a18aa719f62a8c083864d0eea363c69f4d77803e08b46dd407180e22a3a695c64d0b3240aa656c0d30b7101c6424883b10862aec5598cfb1546344c0498091012a2adc81d89ad189a32b428980711a56208434186870c5e2a7a6b2cf111cd934ae08387a5208501c667d806d00e2366c34085bb04c132b65598943154e32b48124d1f8d0e18fc3634d1d98ae34fa689c943154e293c3864d058d16177c61c8cbe987b007c07d4a4f92862a9c3ba8795020e2ada090c02102f1041e5478d0519f62a8c69c8ab3020e2a5c0908a9b0c9a02d4057880b1b1209844e284b30c1a369477c84fe902740ac696412190c62a3c4098107152e33ec551864d12862a9c05a80af149e27146d28c9f1002048406985b908fe40ec54985050e2217e419f902282430dcc4a18aa7016202bc1a2823314fe0e1c1be8a7b02422a1a527ccfb1546041c8254813949e2a3c424881295070404764481386e6025404980911e6a041c54b8cfb1546193405a80b1015e2acc1c28a7b151e40d440989c51b4a22a464f903b152617e454d85991a6e34fc069847f029a36c427f4813951e33ec5518107152e19344e6881315160f6c6854a4f820e2a5c67d8aa30c9a368c5278ab3012a024c0488f35020e2a5c67d8aa30c9a250c51789e315062a6c2cc87ef0fd61fa45438aab15760c2c3458d89126e39943918d2c9507293c3f68ab2949f041c54b8cfb1546)) (q (ReplayFast.packedGroup 6 0x8bc1a0514998ca2c228a3c5790a2545161618346a2870f841e3514185421db21b5c22904220d141b58268a27f0a6c3b8513b82d205cc89d807aa27b18bc89a8634a2773aac04b513997222ef467c8b6e99f736bc67d5137882e2c7289ac1cf219d44ce4268b5c943f2d1420b8b2c87db055c50f83ed02a544c677684ad0aa618ba897c01902f1445e5a98dab16ad0f3e23c877121a62f6c1e7863703aa445a896cb2506f22c2a895c29d0ee1441e22581d5220d3ac67588b88816702cc2f6512997222c4c5968a8715b1449e5a189cd16214496330807aa2472e042cc8b90a2432bec6dd8be8a23f069c0d48346a21b027c886511d871e0d1288dcb3702162b0a88cc3910689445e2bf801ca22b07440e680d1012d444e1f08afea22337cc5ac510fa0e60d0a886c0a10899442e63d9109901e2d6a883c09f039a144c31b510599560ff41ff83cb00f6151c3b851039f860d1a880cb2506fe2b4287fc0190aee364287ecb710e722efa87dc7530781426618690988957151c23c84aaa1f341cc1a350f796862c4418683c2a1eb1d1c4f450f3a18e2cdc6a18ac29cab1ba472a8f0aa1e31b145a350ef989a43b2620cc4113f143b65ab8f0b16a943ae2898479013536ee6dd8b0ca1d32cbc1bc8b14a1cf11dc26b50e597861e9c5de50e387460d0a870c3f51035437e4e88824a1bb2f3c5ac50cf819a433a2f1c5e309ad436e0ea81cd0c65436617790d7853e084286ac43b087a006a869c2f305d61db2868c1d5039a18c2867c19902f133461868cd0a19b16645c38b8f163e3fa45824fcf9f9e2bb2865d07321930e341a050c7966e166459a4e999d322de2862c39f1f453b0e7618bc0a1872ec43d38baea1830e9483450bf874a0d0285ecbcb17221a2c5d54f859f0a2e2285dcba50d162e2a85ccb55216f12f45a44d599ab22ec43748baea16b2e4c5d68a13170542ce5c7868b17513e163458ba29d3319345d14d199016268e5a589998c9a2d42481c54d095512160b781a507ad110e7c288c1083a3a62012c077003a006402181a3033a069c0d48485135e31ec22180251ff625c2242caab10020dcc1a1814d216900960128639003200740488aab088627341b889bd071a268a012c1a7035218e400c801d1fd6121485b897110020c4c4d789ad18f62fc44e689bd13460d0c1cf839d1342260c481841721161fc43f980af004a091c68c49038032007439d8c0b1205110e0d481a70c72006400e844306d20d0c79a89cd12e210944de4443834e06a431c8485003a00644b88443089a27343f889a3015e0d0c39d839d1e31121600e80191fd6069c0d490b71002067403b8ffb090a422c21580a4890b01d40d4819d07ae0aa403b8ffb082226b462689af18f618e400c801d1016208c41287750f4a1a0c3b58527090a19844d844859fd601d40c08077003a006401c8961121e0ecc0b786330c7230043338ffb034e06a44d989c3082242cc3478691216e20044d689b7193e31345f8882318b628cc4e2880f057a1214345890393321fdc84244858f622f844818bfb07d612141858edf17ca0d7a85bc37306f20d0c4d150b3904a274c4e889d7193e31ec4b590b2a16b268467e8f34a16719344008d27101e1b1c1bc853d2085322615e8bfc98d70a74859807b02de322415182a50ed618dc31a87750d061a843588c010cfe3fec845801d003226cc20889c318d626c2859c29d00ee42ba858c5570ed542be03d851d14d542b63b687871c7639767e18e5c8397072c067812e8827104c20a8be0a117006c8455059929623ac82c50ab9c3e144c31a48df8b96034c46f50a99a7e16c42cd8b84a14f125c27f854508f9429603d907320ed34e61128d38a14717ec74650a18636230284fc227184d42762fa9010a13708bc1a4501781ee405a0afc15b02bd42661f08c6511fe0f0a84bc8ab02c11b5e31d8cfe81f7172451380fa8da71b5c36985c2a12b0bec13c5093823a0dc226ac4d5009142461cd805b029d423e21283d2a11b141c23e508b803200744d45089918e21da843cd3d07a1421600e801900360092841c07b0952170a840cc7b1bf941fe2b884d6a0fb17fc33685c6a0f71eec65dc2fd0fbd293e65d86ca83e330146a98a4f0c9a193c325821d03e141e62cc8d0280e71eb4039507781e60d0a83ac3fb20aa0d0c079879a8c47190c31150738806100403d50718b3618ec67b506f8c6618bc0b7851d00f538e61fe8e38a0db2b141bf8b1885570b0c155506b850a1db2834c2250681419e116871285430a8400d506587ae07340bd506387e60fc403d506187fe0ff403d505f8a122ff26aec3411aba0d1a82ec227194d33ce4118c9b19e5416e0bd807b039a0ff414c83d0a097411c577873b175d411e399874115e13fd65da874115ed01b60368ff49ff701b47fd4fff80da3ffa802c06d2009400603690009f3b01b47ce4c8580da32123c6c06d0f19322e0368c8a94ef01b453b4a6f80da29ba6eac06d1ba929ae0368a6a803701b400d401980da006200ec06d003936fe0368dbe998b01b46624dd180da374271dc06d1c751e6e036879a980301b46004c1d80da3072614c06d1851015e036805680b301b402c407b80da01ea5ffc06d17fd1e460368790a0870af47f0503b8b323f7c40050358b3a167c5f250258f7e133c3985023973e28ac5e5501f80da) (ReplayFast.packedGroup 6 0x1fbc5ae92cf166103f6066819901f94b4e57c8e7315bd305e3f28c1706854b4639a8b48a59f2d4c58c8b4d13fa2a346a58cd49d4b100c75252cd8e7a2bba965c6c5167d4b267a685b0a58f104454352c596a64b0e39b8ae2a5830bbc1355157a2ae2eda95fc65b0bfa170a95ec2c705920d1a94ac01925290fb607b83a70c0a0fb295dc20b008d4ae625e868b1b853d267a48ae8a26f44dc59a52b79b762c5295ad0c3176d4ace5be87a717050dd61ba8b109eeb18bc7ba8636a563042c1bd836298c3193463052af846a1c4a956c5790a514476119911ca55740ec5a652a9833601ea953c22f22f1366659f87391665308e3e68c2297ff07b436f40cf819e366431b85490c6510365ff82c308194a960e381d102a94a8e0878d16a21f0e7488750b18a3a42c2950c30108c14a7e5a28b8117222cb42cc831311814a7621e91ed012d4a262159288a5371e64662816f23fd44be0e18197225d474659a91d11bca2c7275ccf3507c23ae2906c523253248345f752718a4649c294cce3b23cd4a5e1c18a30a52b006c00e8984a5270c2c46f5291a3362f0a947c5a517c934c6897801d1a61009600d8024a51b10ec6ea8098a36b14948da528b985e2bfa944c43b087a0292926c6c724994a1e4d78c7b250b46345ad51f380ea47ca941c0f321c5046e08d8044a50303d4829513da27a172a93fc64b0b7149f657e8385158549ee174820f04d549e630185c2a4ef1e4440d52758c0e0e8c07981ed18e149ce117807aa4e3279c91f509584a64252937c0a304f1345e1bc8d16a4db0a94108526b833e06841a15269872a10941b85267817e0392932c6032021428674890a110a1401e3c39006a4c715cc2ac42eb85d60f4a930c30d1181497e14a83d0a4bb166458e4f8d803a3e3292dcb610d162d9292cc0ad01521b3a92bc4bd1b8549568319230a4a721345d44d659f123592923c789248d49461fb914aa49f3e2c4395141a3ce006c3dd9140a49b2cec4e68b08a49714944f350078a3a401a4d8c9c30c9a26c26d4d1ed1b520062924cea500f5397672e807aa48f0fdc181829d248b08bc168524383661b2a920c1b50d9534d60358bfb126a2f842c48d34a47f406c837523d9f8648c291dc7870a3a164c25186630ab13c6600c8f18a4733e7440d52378e46176291ac6cd246724bc2c44f098cae3c22918c3d307a205bc9144fbf925e3efa917c84d15c548b64268a8ca4571fec58c5229853a01ea913c84d16954896600906ea0af1504405503987d240e2809c65120253a861609056923b195c7ea880e8ba33a8423684c30a1e24a448e45698ad2174423784c283e7070c0cb81f2a4470c2c4a952219f261d928f5c42523d547be4c58c7b1b5647bc60f521f8992012290ecb3f0f4e2d0290dc0f10b95486690c8235180232aa90cc2cb0f1608b47ce851d1df1485e47389d4a33346646b04bd78c062f5a90ac1190089484e0798348a4232cfc39d8ae0a41f319457f520d833a18da905cb0106f22c6a904cb0306f22c728c1c097137a02641c69182a3e703e48f9520787c20c341e0520587060e1c55f5203a0c6423a900c3f1058a0f428ffd01b0c6547f68fc8b6ea3f7091c1b251f996be19345b251f7a0aa08d460051f59f860f4a62acc55104547ce80d85caa3e318cc317816f0a3201ea8f7c6390a0e18ba8f6c177181a3e541e98637203644940d485490d0147ae14283d0a14b0e7c8524cbd803232f27e3c7bb1f8d382e8698e0aa24b197489251e99a2608da8f3c5230f721daa8f2c84d15893bc61f38ef0a3c70f9c40751e18b86172c07b8612a3bf0b2c80d51dd909a2d528edc51f00392ade03c8ab6a3b30f4c1eb82eb0551475e64989e2a3ab0b2c20751d3803a05d431b4a5b94b62d728e8cae7048e2c728e7c7b717b5473602480450bd9472e182906305a1472683183d49283250469f51c7935e471663d911716b5470e3029010a3832c8c3268b1ca337466c5d351bf860e0e5423051bd821634828ddc59919f146e658c91b786fa2b8a8dac085140e0bb400e51b3909202928d8c635079a1dc26e3cdc7135946be57887a715e546b62cc8e70a35718bc319854702de01ea8d4c045008e0dcc1bc83711375097e86b825f0035469e14c8210a34b0a6403d51a3854a0f628d0c3ef2189467e5a9919d8eee2d5a8cdc64d16f9435e86b801aa3332d443458b4c948702845215197a27a42ac289809f219d46568ad8b7aa32745945c8515ba2b62ef28c8c34706820e9c07e518f90762d628c6d113101d462e2cc8b4a888f111c5985189821639ca8c3c5ff202146165e18b8d174e284c5be518381222aac1b85181968a2cec3268b34a16742cc5e44e039c062e0a8bfc0f520f9281e2918a06a2fb01140238398a2f72cec3458b36a2f30e3c1a05177a0fa0ec28bacb4b16b62d445098b4ca2e706e40b15171878e0f0c16c8290a2df05a403d514fa29e01ea889d113166145b639c8b26a2d730fc4f8516996f62dcc67c8b5ea2cf399c5505165970e19345b9421fa112087a8b1c313165545860868a66a2bf2e4c5c18b2f13e62b6a879d0f3162d032e0658044a2bb0c4c58c4a1b8762286a8adc64d17490bb63b582ed0ee145661bc83851581455e59e8be91649455659f8a47164d454e1118210a2a33f340a983a903ed453e3e782970ed945360b98096a297))))) (q (q (q (ReplayFast.packedGroup 6 0x32462cc8d5917462edc5da92b50c9a32446965007862e2162720c73715f10f2e3ff841305ae36a441b83ca9b530a948e990ad0f72006c0ba83d7200e3f0a4dec3090fbd0f2e16b883d07261ffc20987ef079626f48fb880523a6390404f8177221636a40699005068214741ed90191b2121a62cc886887971ffc20982d723a61fbc41e83a5248e26f40bb8e41013e442c1e58da9217e401406983db0f0e14748d890198c722d2c69b8da5138a4422720c1770896006487f83d300da479a1e5c177013e442c6d4833f203239041e54da982ee03445318da8a21703a408b80d0937b1ffc20982d723a61fbc4de918b2215474e3dd82a32159442e29282d7107a1ffc2099249013e02148e986390d0639041ed8fc30aa6283c25985d92216252a924c01d08964a6403b923ca3ef3a8411c82cb20314346858807a879705dc83791ed0c6e0f2c28e9248872720dc1c94e5d8f2e374a600c22d24d90e4e3ff841305ae0e4c3f791911802008c1168c2900ee447c1fc816f1cba0f4c14f844b013e14a48684c01a32230048b0519180ea08d461451619f8601ec0b791d898031e5c6004c9190da2742600c70d0a8e3002607d005079f1e5c72343938ffe104c16b83930fde4c0c25a87831f8e1c3c1168235181e48f47e1807b079e112c720809701da36a2607c51d1803127c2a98d91137920be7e19005068608d4079807a87270fec4178ec90726303c40a866b180247dc8c881772032324414a91070e29303e1fd9055190a1e7c3d0816f1cba3244719829f181e112a1c9cec907f60e4c974834123ee32140b78e329d931e2c8fb870e85af2d345aa8b510ffe104c16b9161107a2d2c5ad8aff106e2a344fe87a50b322d7434587b10f4e2d5c3c19303096a3f1c3b5876d19b2029423f894b035a3b2450985d9016e24fc3918a67061e230294ec4ab0e19458694e89d316a234b48b052f99f2a0aa294ecb4b0b320b5c6d28aff107a45d423f84b516ae1fbc3748b19061624da946c64f03ba1b22425c43d25191f3e3e7817710954a360ba91a3013a1ad494e8f558a4a474a3e7c7cf05464a34292877285af20f457f8b5b169a20dc5ae8b4b16a61ffc20983b316a22d5432682d713fa2a346a58cbf1de606f47aa896885af166476d89fd14922a346a58cbf1a5a0b8416b890aa59f209441084110f4a375216bc68b0b321c7c16b523797062eb47018bcb165e294c326830b17b9458641b8b5c9d9314941528096917f043c8b0441388264b3c5bf8b8f17762c445d4859926362f2485988bf0dc21ba45d98bc125f22f1c3268cd92056252c91b8820917f4b3c98d8bc9171e2d0c2098b11261242cc5d4931510862dfc2cc8bbb178e395c3268b2b071a4ba4436894b13a23b244129305020210445e083710f063f7445f531596fe2eec5d99315171e166476d8ba914da2ac45108d4b1042209498e894b263f1c7c2ec531d98ae31ec7268d649caf0c4c72b531b90764c2266cc64d18ae31ec66c8a1290db315c63d886d12a54c5e05a876c83f31f8418e864d231a07e463189c5005e36944548a8b0bb1269600c801d00362692986c5a3097e340a835c30104622a4a209d309109a104a735c4a500f521d63d2906a8b0b181c2ca887488274b3c5bf8b4317762e3c98b930910861b845d986e917821e0c5d48a6d1562288430b8bc70c9a0f8437686eb0dc20c342cc880f198227144df89c91b4a22a4621896b14264c6476f847f10a2216442a87151166244c4578213261a14e454584930bba39ac2c28f250826334298bd2cf16fe2d0c98b9308a633038432785b2a62f2ea45c78599261e4c564218bc69fe7166c7f94e518f5a39428a8c05522a144163c59104a0b7007c82d53138d86019a311c59b0c45032618880c8a01f0fe48074f399cce3ce27f9c02b1fe534d67338d3483e30ddc0f84fed9cce3fb26d4c1771b514546301915095170104545505ba0b605fa53fc81d14fd3b6e2608eda98d71fcc635520d8d6648328e5c0792395460e04d9182a32f17048cb509f8046427a848d09102a132be31d8cae93f70c344fd40c98b3e0322940c66725014a363e7928ca2870c348a150ffa1fe303236bc59b0dad175e1c185d6a6230c7486e4cdd871a33722f1c57b0bc53a060508e809fcf14cc7f350098b8240227e2c4791f8901b6167806ca61f0c343268faf13992a4e1d48a92a61b166467f86c70d9e1a340ef530b8f161c3a984d2cf16b14c1e410872320754c163458deea6071e0c8f35301817645c297fcfaf23194bf69558b58a5f71e2c96fc70d25be1c3a97cc78b24321c3a97bc8171c8e3e7297ac2350e1d4bce2ba8502a59f20f43f692cea5e3354473952ef88b60a0a976d2e904660a0c13f82fb04d54bae1468d1490db21b460b4d298b4a34a2974c22d20014b9e2a9870c998327346608d009b47182c6d152cf90924b3a972c4bf19494b8e141827f05fa09aa967c847259e2d6a735c4bd0b32238c4548937066a46ec2ee86eb0dda03640df8e6aa5c308b461352df89564b7617680b50ee14b3e59887ef106e4b3c5a58b510c9a2d3458c8b5d0b3240ac66a41f99b4e46320e3c1ab038e07e24ccc99923194b6e259858309f54b3e42392cea5b30ddc56252d798c22d32967c83710922d444248b550fda4b3a968d2d116a54b56165807aa59f21245ad88491696) (q (ReplayFast.packedGroup 6 0x1edc80d86671c76029427cc58f0a464e0221ec7b7271d0dae41d80cf17de05cc41587b7227602920b9d37d019e48ec1b5866702e50dae1b58179907605e21b5d37d06d61fc441d84a726c50dae06787cf013a20ac31990cf0b950aae3ec82e30ed905e641b8b5882e738ec8a740cf90761fd40bc937d087a20dc41884a70c72471441580cf02f2199c80d866326fa10f424c85c109fa20dc25381730f7a451c3e287c30c6e44bc6cf93ae82e7033c0bc901b26fa10f42e081730b1e3fbc95e87de82e720ac06781790cce406c331937d087a12642e084fd196e13e404e87f102e6070c04b8d9f04520dac155834689f3126455985c10cc6406c33381f71a623f347f782f909f21f7a27ed37d106e3f0c3fa910326864e641a1822f045205dc0fb83b1008601147e6443d82f2406c33380cf087a3314957443d8fea20dc418937d019e2f5c27e8179906e4df40bc80cf23e620ac317931d2759033e41d883726fa033c0bcc4a7273d033e41d9387203647b406793870c721fd441888372389033e9c3901b23da1fd49be93870cc6199c21e80cf105620dc0bc809f0fe24ebc7bc8055270e406c41b88310c724ebc18180cf0fe61374011826b05022d641b991c682f34df43018d3102f24e8c55d443d90563fec41d843c9ff74df494d8ca8887b20dc9c387f5087a20c427ec639238910f6067882b26fa180c27e8663087a4df441b80cf222110f60ba843d1ff5444630180a50b1e141427d8055099e4eba27ec62f0c6630340ba91db02f2006c29480492682164c27e41798b1e4cc2067c837106220ac9be80a1013a20ec9c386390cce406c92f87f502f200840678cb7219e45448e28cc50e2a084c118911116b6463494589c4a2a307dc301915082f3497c9c38667013a20ac55d931d106e4df49c3809d1056497c55d866702f24e6c3f887f50c7220ec41893af238a3de63018f78a4bf4e1c80d883b106e20c43f887f523da497c1ed8b59179e4e9c5a9538790564e1a9d9c25b2763015413e53afa0962d629abccc5195147168e289af26ad4eb641b939f8fe24e7a9d5c83b01494ea61cd805523cd45468a883ad02a14e9e3998bb9177a1ddc6fa8bbca74b09f413f8301075d45be8b791fe9fdf01b47f75271a4e2212c00c53a38c064cfa8decb9115b22c4c596838523794e861d7827aa73f2d4c9b38b589b5b45646d68abea73b08c413d539b8aea11ec65b5387a4f24df24e0c3a9138149e693c9386a4bf10ec92f5399887a05d47ca4c2b84c230ac7f3429f9f860a7a9cbc53f0a721b1a9cacb4524c22c4a9c9c4cb08f9171630185c4a723212c65e538fa67248fa8a2c0b5228944ee666862f0c6614740b48e3b22754e365b4873f175d4e2e418938990762d6a9c3cee30c654e1639a8ba2a61b1bac986537d90764df28b9d173078d4dfe77684ad0ede15349bf5383a6da1ce439d8783191a2b929c0d35b0edd4dfe17187dea6fb20dc5ac87f126ed4dee39c8b54a6f30c0c11782829a83160c6a0537796aa4dd639c8b48a6e72ee46d58baea6e32f3c8e3d1c710014dbe39c8b00a6db1ccc39c8b66a6d7321403d881b05961c3a9b4c0f706914d9e3998b54a6cb1ccc5da536396aa4d863998b52a1ab0c0c14182cd0fbd0a7e00d829f21aa0f429afc3a31fb94d76057873913494d6e15f87dea6b305cc65b535796b24d568368800a6a71cfc89653518602118413a82d0a293452459d44d389a600726cac1e71b29406680c8b52a69f2f045d98777178d4d3639f874115c94d2e5a993498e822b8a9a3c74115d94a2e471928b16613dd626584fa95673dd42948cb700ee2aca9a2c25b0e614d0e88183f705820f5a0d1c1a310a549c635987cd24e14d0600c801d0085068e0fb819f0346171a99fc0eb0b9141664e28c7b115241646e1533d9dda1dca99dc3a524a11f2e3e587729ad335a4410525d963e49742ec52f9a5f20f62543cb93162a2cbc5438adaa6730a743c4876ca66f1cb43ef5237962a2f145db86e3246d485e14c83d697cf1d7490b882289a7134c5f3533596160c2c592533396f22e245db8f8511694cbe9979254a66315d427d532f80f2197483742d7908e0b5a996c6e90ebd4b3628c855899c7338c5b392cd175d37de6fb8824a6570a8c6e8532986120afc16483d0a64f3fec3195325981a0a7c14a91f101314c8e14e878d0ee14c8600a8632a63b47b4386931b8a9601ea92ed25d163d197e185865ea62b44948375309a16e2d328f6c711059a1c327aacf5502ea47b48d180969eab027404f8f54a567037c19a5299a5662dea5feca1d14d22ab45fe526d942a29845528bfca4930ddc6a951f7989a295c5ae51e785fa474e12c8280a33b2ef439a8bb485af1fb416b518b8a261c52175c2eb07ad442e3bb8b0ea213203c40692910eee3a6287fc2fd050142fe662870c996f18dc65b8632a15b206c2ac90608963155425842d790920b5a7a8c49f0e191bce379880e9e9b3d3467f4e418ad232920f8c30b0b32350c4a58cb103e1300e326868b104a300c69b43cb9ea237ba1c9c63702de1a0216bcb4d169620dc16b8393107a0f2c5aa8b5b16a22d4c326919d101626fc6268e41260a2d5a16bc83705ae2d2a648c2610e110b5e5aa82d7107a0f2c1d2839316a216646ac8c9116b6193443689d116ba362438f8d2c9923324480cd19d16b5) (ReplayFast.packedGroup 6 0x31c426580f30a0614042a69073254201ea8a3c25b05f60a0289dc4cf2273162c27f512fa23a4bb20a2c14506dd4446553863b173d4346867828108c20db413550cf8142027417d82810126118284dc3a900aa31c4281850103d61534395d073213601ea27bc045025e089412a827e86df0ea402a834306de116c140436f87520d141128343221e01541398da318e20dbc12d872b0e5e429c86790b10122162c27f855509ed368e1d4845d0685179e010812e86df0ea402a8da3029a31c42f3836f10761ff2867c3a900aa011495d8e0108b20a02858c11703ce38025fbc0bd03222fda837c6011d19405607c83a70c0a40540ab4ffb8fa6206a7f4cb1718ca2bea01ac5a100693f9611f87309f9b380c27e8b929e570dfc4004eab8dde254a24ad39709293a2e20f92a28f9f1f3c5bf4e3987b64a4a012c839004937460b1917098470a149964bef846230a25f6c7790ef621da4d3c01d0032006c4d347cd95c60e1c56247c7851a0f02012c8370049104e11f83668727089c13d40258fe60092067c7990fbd0096067802507261fc420946b5824e09ea206c16304020f1a1c9c7f51076103435a80cf106200945a5839316aa2d6c5a88b3116323fa439d8aff18ce2b8a1c9c40d004a1ad41c987c70f064c5c38741c9841e098a012c40d0726072406780251c724e443e6852317da18dc55b816f21a10096206920d2512103401287cd18462fbc03690b12461009674581c9081a033c1c987b71eaa26cc6e8829d20de009485886809d1707242068e39a44a20b471c4d9195263636105826a881b20ec2064d5f963e0de458248bf86f222fa50bc87710e6216450b810d1ef934c60b183c6881b10345ac4cb7974a1ccc5d147c5871e3f72206c7f5019e20c43f8840d16ae2d345a5859926c62d545ad86e916a22c64598864d0f8a0c4c3ba92fd25924bfc8db847f0d6708cc38a440d969a2c6441887f1081a4d8c1d98b5516a22d6c5ab86e90c9a1acc5e7906d26be46da359ca8d13fa200497e89af0616315c63d880f10163f543594c5384664bdc8bc4abb85820aa2505c041007a282c52a4a179a9a21440868a1693d7034c4f548bf861640ea3e7cb6d091a2eca1c9c0cf07261fc416b47c596b62c6418992d68d5f2ccc39f8b3c87270e4c41d87f316990e4e8c787f1019e20c41c986b50d5e166441d87f516aa2d6c5a887cf0f8a26bc62b88bf14262ace3c18d8e8f8b1bd440087390e762f3c40083730f8a2d2245fcb571b1a2c623e7c83b16611ad63f886b488770c4c37e43938fe2033c41880a103921f3c21d86b5117e2acc38685130aa60e4a559ccc50f2e05bc99348bf814218cc317816f0f27144c98e46b590764d8a359c77920851abe41d8b4a8d1b30a4118807a89fb1a347f241c98d6a1acc0e493aa86d700f46da429f8c9a16644d789ad136e327c62b806312d6367469b88b51d523cac36386c90aba1e4a0fcc599135e26b44a980630dda22d445f8ea8839320ec06786af03921f3c16986830fe2104c418840d16a22d345988b5b16aa166414f873309fa2bfc0fc930e853f2d6c5a8864d14922d344d789ad136e327c1b58c5700c625ac6ce84c1053e34da27ec73310021cec9c183730f8910f60d88db4853f3aa43c986c8839320ec41b86af169a1fc435780cf0392104c21e868310620a7c5a584fd10020dcc5aa87330e761f165a98ae305fa08cc141827b00aa09649aa44fd935e26b44db8c9f06d6018c4b58b551d522d5c2608c5700820b4c3748b5109fa19343648d9d1a6e1e4e0d88133145d13f63fa929e853f033c41887f10d5e07242098b4b0b321f144d789ad18f62d5414f8ba716822c3c4a68bc2853f1ba49ca829f0c9a463214fcb0924c22cea0e4cb590d5e2d340678831087610f435787f10d6a1e4c27e829f156620041b9904b05fa1fd49aa812f00aa2a3c9bc828305d2094c8b083d100ee0cfc0e44ab3905626bc63d8b5b26c2456c9b9482b96f61ccc5bc429f8d6a1acc72e9191053e45823c9c7c5019e1a0c5a58599087a137c16989af135a26dc62b806312d622d47548f2b22ce2d44415864d14261b1c36493970aba16240d88792905720c45ad443d819e1abc3f8843d10551f0e5d2873916c910f65ac86af169a10343e1843b0766033c418831d0d5e1fc435a86b30d06212c559880106e64ba421e8cc707a20f6404c8fc30c5239f43cb849f259910f621d82e905c61fd49aa8c5308792ace2cc89af135a26dc64f8c5718f6018c4b58c8f02e644e48b3864d14263674407880b272e410a425d36d271920ae9bb84128f872d643578b4d0f861f1640087f5179d1f0e3e180cf10621a0c35787f1169626bc4d6806302e61abc341859919b244e23e1cb59019e20c43f886830d5e2d2c3fa9371179e47f48c9915b100235148dd436b935a018c1b544fd8f8a10ec0bb8cc707a60b8c7e185930fbe01b42a58d9089f33a2c577443d80b6183442981f7032e06841e9440d819e2d2a1b5c8b5169905ce5d28b7716ca46ec5c340cf907220ec1b5901b019e1edc3338e3b1d56492c0b98831087a13e43e18097081a1db405a8d5e89f310f49be80cf0f6e0dac80d86671c7613e4755924b02e648ec418884b24e213f49a080490b8216f4280443d86d6033c31c882b106e20c421e8b590fea2f3c94388008f87033c9be817306d6))) (q (ReplayFast.packedGroup 6 0xe44e189b11466203c3ba83e70ed6261c3d28e128d7b21347c691b3197a20ec8458801135a2fc4626801d0036006401c86170d0e31cc35e882108220b848be8feb061600c49288f530d0e26dc4b589ad189a26bc63d863f1c5a49c6759925f945e1b22928d1b3197a20044d68c4d0d0e20843d28063135e315c00d801d0032012455586d7006a270c84285ed203e17c49ae4fdf8dd23f7a926c01d003600640218091050209f41b9839d072a0ea41098f351fd626841858d529cf3373c3498e78a497369436b523b8fd61f72745c801014a260e1b9801d0036006402180911d1602bc39d89829d170dcc00e801b0032010c0488983003a006c00c837d0ff226ea43ec7a50e611a6e62793048ba701240488730819342144d68c4d01921a6c41040c9a10a26b45f88e8b189a269c18589af1d560de400c801b003a2584487803901920d8c1af810d083a2f8442a86f112a6174c41040c9a10a26b45f88e8b189a269c18589af1d5626e41bc8019003600744b0890f007248ec3f086f124962f8442a810d1a2e39cc208897125f2056443e80c901a603544e189a110421a4c345896f1f1a17fc444524b989a384a91dceab12a6168491d8be1083a3df42e988289d57168c755523b9252262c4a98d150b4a081442a5237a10a34b43d29237103a006400d801d009202443ff87310ff948de00e801b0032460c912c4111b1b1fec65f9084930731a44c147dd8c0a01541d581a3013e02747cc87dd151e3634141521f970619345e55111a2223b545cf4ff39fe62082906c3db13c947f64248b4ea3b71f941c2833099bf0e747ee4cd7873a4942311c02510762d3a240ca9d004a2ae205ecc7b18ae166c4f2880b0b620af40c8854110e6217c03588951232264c24080bd01c60c9466b8cdf12a502f600680bd0dfa124a240cc570b3616c42a08951091a12043c08cd701c602f405d89530eaa188a66bcc570b62150476f8cd710a1474e3458685165e009459051cd8aa619f22fec5fd1111471e5298025225d47164248b4c9a3b34744a551b78c7e2d6a8cacb87172218fc5c2518da3822cb28b0cb870b322dda8a8cb5d14031a2c5004e039c0600946ef48ad87ae0f440e688aca29f10441e891469bbf377c0a18b72a28f296c5984d479a8e2cb289ccde522360d92529ca53179544be5cb8b9f0eee2e6a51bca37170944465b7848d1769377e0a18dde95472d6c3218b4a83ef3e5455183d2834306840e181f6a1a327144ab8a4713fa2a3431f85a10c3e1874858c80b101e14dc84ac18720853cb68a5807a9cd7181499f4db5846a01ea6cfc465098536465538b9f175618ec5c04cdf9f761bbc3c04cd79f0e0c3c3c08a9b8de2254a396c1d30d7113c643089210b323aa42ec8db5001a1312219d06b1cd508ee2658145893613fa08bc0550752451c023830718d233ac54982570122079c08b823b00ea0b3416082cb04624d4495281d1085210cc421884d0c0617e40a680d301fe3cb40a2872d09e243520a2c68109fe160c3ea84110eda436c91b8de7104a274c4e889d71b4a31ec4b58a9b170205145d54a9b954e493211dc055008e0c1c1d48c691526095c08b807b04762a6c95d84cb093613fc3eb870c95370ea407390b0822f01dc03c859304761294662933709fd011e1d48055022e364466b91471a722a6c03d830718d22a4c66f809103ce0534074804709964aea66fc59322761efc2aa87de99af210c17d44f797022e445cf863b19ad0dbe24b801d098e44e217dc2fb01a60dba17dc4f70bf2180c303860b075201546cf84b305f644bc41d8cdf171e37765c587331711337e66f8b7f178e2ea4859864d10d1337e4158cb70b32337c4a58c570b664654326936499bf4ccc45a87330d162efa17dc4f71b3e0ea402a80e902920bec6ee8225067e0124263801d18d209cc66f826a9bbb0c1c5494d9f86de03a46c883a900aa0c1c1408a930416011a6c8c117075203cc0f58e0099bf10bc6ca4a97875201546c8828085f7045c02a83a9029a0bec867833f1525011e1d4805526f201ec1d48055060e164c54784ff092e011a27bc117075201540a984f7138203a40f38cdf1b3e42546ee90d1222243446cf81171382079c02a83a902a603dc9af9147003a2a5a888cf990a0215349bc807aa1a3045c4e080550752054c07484f719be367c0f390951bba0124265801d09b23e64971822f2137164c03d4ddd8bda13248e64d9f822e01541d4815301d20ea402a83070b1e0a0454985030416131c0234cdf80aa377408b89c103ce01541d4815301d2337c35c9095243e01541d481171382079c66f86b909ee367c84d5095844a425400d509b80aa0ea408b815301ee1fdc3fd92ed152d367e35c8023003a13643fb92e3214e49ca66dc4c9098e1ae635c80250d7d2a6e1178301152513de1d480f3099b07ac6384145828644442d941438b3616645c24117822e05141d480550286027c08f811d03ce4bb46cf84cd00462a6a266c1450752050c0f38c71022e047402a81d125c60cfc4b1414386de045c0a283a900aa03dc07480f302861334065909b0a02131c2648aab025e0bec8e944cd804608949748cdb003613dc2668a96a137032c24b907300f60c048684117828a0ea402a9147022e2aac267909b01d21fe43fb812e822f0ea402a8d39028a045c0e881e7012e) (q (ReplayFast.packedGroup 6 0x3cb64058bca9e33095c1084f0588520f4275cc42900313a2e5e48b8f1cf22e7273acadb06fe2cba734d101100125de2d089768133026c2aa855724360e7404c89a984ae089426ac30704f5026604c809b0aaa152c04b9393135203dc19f8059073a4bba04cc39d06860d04078822509aa025e04b809889ab0e741a08225068603c47d1809b0aaa155c2a5939308fa170c26a8e6883c322cc0f04e698fd62134309409b873a372c8398f2c8133026c04c80189bf32f2456b8b9d16562d0c5c786930b4237e452349fb935e26b463d8c4d1016408c5c849a9873a0d0c887806d0aaa172a1b2ce7522662eb43fc8b2f1792213c1b287750f0638ec3c487f71d1626a44d7880106fe43a40238ada93532f2c63d8dfd174226a490f880a93532e4c1838d8d0ff22cbc80d928115b60dfc0858801135a2fc473484991352443c2e38b1509da348411f8a4a9353034c07c80ef034a2c5454389a913f610446f68b469cd3172c8f980d3162a2a1c4fd84111cd13a2e5db84f3179130e65db84f38e7e2dc21b2d13309e608fc18387b50fbe36343fc8b2f17921fdc3b58b930ade3cdc08b8adb06fe042c40089ad17e2018c1b28363187210441898ba11cd349545a344f3860e1ed43ef8d8d149615c42cb876d09e613ac634827d096a0e740514d8d8f6a1e1c3ef85450ed5355e3e087bf003132f65e38d69179131ae9d893a098a331745234c399726288c5d649c3966e0c4c58f49bb81f201ea4d9cb5513631cec57149a78d0e389435e8fec84c7082c13149a58e7e2d224d0c59b17b926165158c391b9d25de34989771455260e80d926492e3085c00589ef065e0644734496f96ba00945a7496190aa3b1423285b4929318fc3f08c7b12a2202c3aac7550c39243e80d913c8e4b00f401f8d2114811af641082e11049174e5978fdb163d110622080188743028422543018b86171c2aa867a81930fec832900a815f313448883a08093254462683a0803300649d5908a803346cc65e8e8b060202bc2e980190d7a1fe47f58301015e46cc65e87f70191010e32a801d8ef2202a00cd1b3197a3a2c4d68c4d0d7a20843418043082201240528301015e007400d80190fee42146968fdb1f1a4cbc4b746bd86021af405745d3a36632f474589ad189a174c18080af10461af63d2901e8ba702940248f3507de00748d98cbd0d7a26cc74589ad189a26bc18080af0036006420885d30f4a208434187f7246e0f448428f8d1fb625bc48789a705524644392490f853a4c52392d1ef1309174e00c801b003a0c042e980ae809346cc01c8f19003a006c00c89710092104453f84171e6a460c4dd4049803a006400d91b3197a3a2c4d68c4d060202bc024809110fa208a35ec843014917b69cb85b088b317ec7cd430180723c648d9873b197900e601c80a484f30afc13e4043a36632f46288e8a8073006400e801b00720e742f64039a36632f44c18f35109a3e348d98cbd1076422c00e801b003225844878039100226bc4d68c7b196231345f886bd12de1c947f5830b04f220fc180897100860fc41fa906307b626cc297832f0cbe203471689c30eea0aec4398459134e39444118821083a1a3c6a64459a036147491f86350d060f3441087a50edd010e00e8019003620ec8458f350d7a46cc65e8801135a31343928feb04f20c044b8896f08b2010c4d391b3197a20ec8458801135a31344d78cb1104620ec84588210822007400d80190d060f4414e8307247e49344e140439e6a09e422c801d0032006c41d908b0d7a46cc65e8801135a31343928feb060225c4098804301221d34411841107a20aa416093a488b320ec845801b003a006402480910f4a11644d387a7129111664268f8d236632f441d908b100226b45f88c4d0e4a3fac1858e27003a006400d86bd060225c44d7896f107e32c464f804912c2010c48780390122116440f83071496210c05789b30f5e09f49268d4d0426270c19783e71e0a1ccc4d285872529252639880ae88b31e948d98cbd100226b45f8836102060d7c41f8c4d003a006c00c8961121e00e44128c9b0d06407c0578443206a4e3c4e14301a36632f440089ad17e20c2c41f8c4d135e23ec658801d003600644b0803917d239cc20b8d111bca1e947138c9b17c2407c1ad88d3015e3c94785824b0792372415a829084f33cd48d98cbd100226b462687251fd60c2c00c801b003a26bc6588043155602444d0830107520f6c19783310426034c13c845902991c964268f8d1076422c00e801b003248948be43018036007400c83011ea517b6021809118d10c064d0884d1f1a46cc65e883b211620044d68bf1189a26bc79a801b003a0064024896100722aac1808411104632fc4128c9b1b1a1e9484286830d223fac2f6901f06160d7c72c85f5015e1c944fb89c2860320ec845884d1f1a46cc65e8801135a2fc462689af11f632c479a801d003600644b0803922fa3fac1858031060225c475c8c6b17d2105c66a833101762522180c9a10752007400d8019008602441e889b105520c04160827898d7007400d801912e23ae46e449b18036007400c917d1fd63cd435e896f1076422c42683d1246214bc28e829d1f1a46cc65e8801135a313400e801b003226c491f86830d72355c63549b1861620044d68c4d17e200c44d78c7b1c5a26dc4b58961121e) (ReplayFast.packedGroup 6 0x44dc16b52d7989a371296ac1910652410a703c4931c0e1622966cc290806484a95dc0dd19ed415e40089af18f6195482b8d92a55f212459852a3836a077a94fc691253706d436450218d22408205ecc57017a277a87bc1bb038243da47fcc6511fe481a94ac5f11d194a4e022816501a13c062ff85c71e0203aa945c4e10b61434634590d08fbb21243ee4bf780562fda91dc84724753d3e3dd937e85cf1ffc53f42ab907a3d3a0bbc2e7055503c63da8a6a812f03c404b416b82d6025a0b2c165012d05c60b88096824b049404b40e781ce025a075c0eb012d03a6074809681ff05dc04b40cd819a025a05bc0b7012d008601080fe82ff00840bf417b804205ea095c02102553dfe7bf8ae2a3530e748d44bd980aa2f6234ac695021e3aa2944cac5006a2d32019c64300650bd615182f4a50f2b14571837b16314a062d88b4aa4e737fc5a5526394562d3292fd21f175949363268cfe951736245fa8a8b18c144a650f912882db05b404b5249a5d203b41a147cb95ba1cec586401b8f96006a8f8c5250942243a640c599190220023e5c2a10f95441e2cc8c92a12b00941759023220d364e2cc8d929eeb126c7ba40c9834e36fc33280f10582032280ac39d22950a7e4d6829f189a1af2735c18d032a1b226b5c099191904be07b83a700b6405409787ed07da12a47d192d5068904be84a83a70c0a35ac0e28e6b202e04ba88cc0f72231359e31f8d66a3bf022404587b2a3a71a2c3268a13127e315c6d28c4d12ce271441286bd1b7a203c7798a82a3631a2c49f8c571b4a313464989671b3a371435e925ea353100c230519da036170c2e390ab094619ea7dbc0f71f6d3b1e5d28ec7175944de1d2860501ee404487191df068943ae77685130ade015497950659aae1cc245cc8b91631417e5918e79a3a62c7a07dce790c6e43ac07d4ed18b1e140a73cc021013e4d62205c1a505960cfc20542ef85de09a2663d19d16dd2666069911c91734b6457f46bf96b626645a545818a16417a21ecaeb0b362b9a1f8d13717050f3604f809d0fa10c165768cbf15d103460688096841f3b44585412389663f92022c123008904661d28342803f49346f9801f15c220ec362401f860a2bac9268aed15ba0e141bc8df31bd629f451c83b3084a1fec57486850b42007c8328af70c7e04644b389d10d9222e43fa8af8823331ec4a8880f0c3e0f6c0ac83d4803f37ac3fc83731bd62b741c28abd1be6109400f87fb15d20c145758af107e20464152820f079904666f98deb084a0c149268add070a2af41b9811923510fc617482a3079b0dc43fa8af302022be43d38e7882332bc457587fb15d209941b887f50202047457c86b70e720064572858f098e39e43d287a70b021484579401f803e04641e64305a49a2b741c28abd1be637ac1b980250d8a2b842128305003e046466383cd86e20ba49244305a49a00946f58df30d8a2b842128305211e0f440b789dd079a1fe4387904a879b331457787f90e662bc2182c305249a2bb40128af91bd637cc56e86c515c20e143fd8ae90d160de41ed83f320c60fd457b843d07e20f3440689bf139231344b58d2d0d9a1e942c1845b198a495222dc45b0fbd0f363ba83cd0a3a151c57987770e1a2bba1e6c775004a18bc31a80850d7e15cc2bf83cd0ab21dbc254908b95e61ddc57743f195ba0e141bc924d15da009457c8deb1be61b1457084250ff62ba41ed83f515ee10f4831852f07e20c1434589ed14fa28e445c89d313a222a463d880d1c5a1dd4845887310be22dc0ef81ad0362176c69481fd235214648f8849d24c61afa845c3db101a1dd47788af30a3a46c245cc68b1a5a32fc35e81b50842243444f88b9011e077c2b58d9d11523c5221ecae90d1629f451c8ae71e92193440789c5137e10f44e44305a49a2bb40128af91bd637cc56e86c515c20e143fd8ae90d160de453e8a390c72210c57b830507b6418c4078663138a26fc4e48ae71e9210f66d288a9189a324c4b58edf1d521af421e86c8860b37cc92680250d8a2b846f5842521160f444ee83050aa61c5492ac7f920950c166f98deb249a2b7401286c515c210941e889dd211e05bc845884315ee18e45768af906e61fec574868b0d0201ec92a830505322bcc23091a903b21b244b38c7b1b562bbc928c4a10e25422e2ab806d211549364268df2a4931fe413252138746484a724cb051c921a2c0128b149a9f042c1bd8d431a9e39ca704c0f31c113fde7fb861ea46f008c9705225893e01ea40bc233191a321440b9212a437075435c51ef81e60e441a140ed81da025a3d0c7a125e9240e2758902a36715fc35c457b9b6a0d020e9c57b03a60062849c39b2125460e8018d94a2fb1ee43dd8018a2a7042c4c243a1813e0e8289ec76d0af21dc2482c4351209444607a81a90b8d425630283a701ee054a81bc09f01421122618c59b12d2259c6d28c7b12a244446048c31206e202c4f2861f154a4252225c3d707a207342254d678d0e359a845c3d3240242160ce807a81df03bc04b5083a0c60f4a832c3f507a133361859248981b33346068096a05340a46ff41f5a4d607d2811c2a507ad407e3d884191045272e31f89cb1bf90916375824484f3088c13c91529fd7132c7cdc49909f53e3633690829ea71c3c3868235095201ea79bc0f90ce2171a79ac2cd0471)))) (q (q (ReplayFast.packedGroup 6 0x274463d880f0ca62fec439863f225e013c82592b51bb2274c64f825113ae25ac47d88a914c2160c2c785930d9a07643ea89ff085a46fc08090630bb6177c9bf87e51a52130479d87c684a339a417d912c83631a1431f89af135a26dc63d806312d6203c15e89510b42176c73586c924b2254c30f81b1018621cc1dd90968413192471541b3a6b2013e403804f26a24d3a027d19f109a4cdc403804f0f7a294c3d28251013e1fe46a38209100206cc217837f262a045c97e4209835a4dc440389af135a30c463d8c4d225e2fa4410882326fe1a3c208841d26fa4cc4716910a8367201c02787bd14a61cfc0d98d82809f4e0440388b70d8609443fc8807103a08248978d6f0c72013c04e842902ea4df4319910b26ba31bc9974d6f900e082489786c304a235bc40089af135a31ec626880f1cce0f6c80bc42902ea0f4a6b7c251013e201c3fc8d470eea10bc1bf830725fa1f7c08b8d9b0b2e153c04242098d86094404f88070ff2351c3ba863f18622004217837f06f20c1c97e910b0fbe045c2c18597262a347c2a682090e7e259c9978a61142a2a9480b80bd262d30c6343863f135a26dc64f8c4d12d63674759936484a31fe43ba88071aae213499b8251225e18fc41d8a5323064dfc61880190fee4cbc637820922164c542c790250fbe35bc22f826300c930c66ab8775109a4cdc403883b14a6460c9bf8251225e1a1c31f87f91a8e0bfc3ef85831a3e25a464f880106e610bc1bf837904b64bf48858a8f23424c546189316a307201c3fc8d47109a4cdc128912f1aae1a1c52389d712d6314499b8775100e10bc18387df0b06347a733c8070ff2351c9bf8313082e4cdc38b8801135e26b463d8bf11f924dca128c7f9109a0094128804fa6fe360c4038a53266e351c80c8cd518de013c628910b262a10bc1bf804725f909460128775109a355c40387f91a8e094421380190ab61fdc9979387262a163c8c14251804a21343fc8251221631bc6c1c7f7265d31be4038d4706f2294c99b9371203237646378801135e26b44db8c9f18f631345f8806325ae25ac6ce86bd0e4a399c9988e510ad62ec46e1877f130d09460128775109a355c40387f91a8e0fbc5f583d102de1fdc99793250142156c9c39315204a163c1288d82a70f201c5299019266e0824027865326c94c9600c86b905fe0a5499287df0a9e01ea9bec17517d54d969b88e2526c94dce64d882526e21a44998805d1e224df49b95381909a4cda9bfcb4126fb1ddc59e537394d233ca9b8c77d0ef22ec29b2c6bd2661313e4008c4f1fb549ae6ab80930e61460e22a87dea02b016463441b3a33e21340d94d6f860e35ba799c09b221e069c34049ff860e0094403877510924d3c3ef884d23061fec99b92fd0b06201c52984d9072a4cbc9b29019262a164c2c7842d003206b44ff8cfd221641cc4b1901524d601ea4ffc80714a626b44db8c9f189a018c4b58d9d0d7a1b1c79985430eee4cc44ff8bb8a3071dd4183802509b2212442687df100e4d3c1ca87fb26ca4c545498a8f0b1e09542168019008e460a9b2d32f266e201c529804f1a5a1cfc861535d8d621ab400c5359975e1ddc5dc53519092467a9a0d1891aa3354466a533f8c8602f23a8c7510c39471e36292ae9e672ec43bc877b154a28544038d9d00d621cc49a8f330b1215742b089ab238d3cce5528a611762201c36386cd0c7e076c897802514a601cc6964a9b862a2a6a674c84916a522de41d8a52892b355c3ef41b389be4db45d78bb10ef21dec5528a1514c24cdc40390190412013c329882110e601cc6e287f91a8d013e99b89d3193e1cfc50a82090ca640644eb896b22ce2ec45f688710ef622a425b864d092a137c403936d175e29844e8898b124a23b431f8543267e10bc13683730eea2d4c1838ce90262013c45b81ad1aae1f7c2c186cd09d206cc0d884b30bb61cc43f2823f04ba0d9c6a348b78ef6217c45b806b125a21cc25b807303be1b3474f84e5266217643f08d291b7b0a2468a4ce980b233a47344209a67e406499b820913a627444eb88a918f625ac39f880f22ce36f436386c909ca285415e8e6b0bbe217c09b8f328413201c99f842f20324cdc3ba88210f4a082436385830e7e2d4c128c3070fbd082699b901910424d0441286bd100e4cfc21784df12d2259c4b58da51152327c63d873f101e4db45d88a61142a2a945d787530e9e2d4c1048f111c5a3f5459e910b089e1fe48d08e6884131de415e8807085e09b49988bed10e639b47f0841f207e232c6948327063e0944104533fa0324cdc40089ad136e327c626896b1b3a36f49a88eb3267d4cde99b8ba2a6a340644008543135a31344108653267e4d063d5873f17614cfe40089ad189a1af441289b712d6018c99881b5037a1b3427285dea663422c5d8877f17f9422e3bd877724d940662e7868b267d10be217908b20324d3c1be8d470ff24cc299fcf85266f1ddc5d35331a032412c9a7503f8d3a40fa997cb8d0eee2e2280cc84920314c5e5be877716f14c565b5877716cd10be80c88491fea4d3a216c42d085e0062885d10b16154bfe424934ea5fb2b543bb8ad0a5ef20046278c72a5e71a1c62846d18da2170c27590e6a5df154c2564e2f87ce38bc40652ed98f640e2971c379061600c2970c3070fbe21346cd4d6d8c7e1a146b68fb8a5b3) (q (ReplayFast.packedGroup 6 0x17ce378877b0be51b4636a86d097c716845a64a2194da28845f1457f907215fa653c7b70ed928c67948bba906f0c1c1ca82828be723ec74387570be51afe30d8e8f0402450a2bfc02518f60f84403857f172a203c41d8e668be7057c1e3457f98f60f84624883b16a10b5641b82d4895b0aec8448a3085ab3b9442382d518f631943ba84ad1d0631ec1f0880f0c721afc658830d1b660cd4069831d0b8e181442487ef117112b66748c7b07c231248fe8c7b18ca013c1f0880f0c721dd435f8cb1061a0ecc8da8ca7066a034c2e585f30b8e18042568eed1e9e44c403b807922163c8c042857f20820a9c99e4ca798f631941f0880f0c723e2c3a685431c5a312446a88fb061a00b410b86ff10f6217c46c88b122e205643198683194e39ee3f783cc994f105c72b9207018e329a688c37725e2291a653cf6b145b02240b146bf909231ec403831d0766211c35f48d5951a235446bc84915612356030805d00fe020402f807d11aa49b46588c7b18ca235c040807f00fa018402e805f06f22a143fc873313c5235e3818c2e91ab235454a8cb118f60f841868c65101e1dd431c89e111ae020403f807d00c2017402f8379070a2a1453c905315221fe44e649e181a63d924e6c73913c5235e7418c2e91ab31ec4e6864d154223547ab8ab091ab32c41f0830d11aa16642d78a9906621fec1bc8a8491ab235c18683e10c8631ec63287751962315c4a988d501b20cd410986ff154a3a5438a48d5861a254c63d8c6500fe01f402e88fb13c222bc46a8163040e450a4f0c30d12a628b44f0805f19620f844638a311b660de45428ca710b21bb45544ca78dd62aa63fc8aa894631bfc7b348d798f6190c2408c650ffe01fc03e805d11f632c41f0830d070629fc198920719a203642d7816312a622c446b8206911b0e041f0830d185e084c4468f7b146234447868a5114c21d146538a4c8a67009452c446988d23b0205ecb831796190c55c8a2914ea02f223ac46b0c3a22d429984750ac6124c73d84c4a3c744dc02c9378a3871d146548b70a36f03fc1eb4cad88fe32b25f7d01b0cce2fba8d9cee515f20e0c5e4519f965e0df457c5183864a3682120c24106c544be08d80d0a12f425c387510b810a1ae43175051880e414286bc6e70632230212ec25d04f543060118f30a16f0b2c0d2807aa12f089c118807b02da47fa84acc351bfd422e2528504a03302d40508fc49fe334fc23f86c725b622d27dfd30b0f164b743868fc5094a126c05080b51e61140625985009f6f08ac03d4f9b8f064b7a7bcc0f717ad3cc63b687710af2149a21ac3d1086e10d400c4109821204145f14d8f9b1e16c277ac0a121cd347668e88b49d7f166c7944e6b927e018c6e74e67a36e2d3a715c0ed01a137ee37a87ff179a1ccc1b28bbe9823304417586330c6a15dc00c4c1182ea30426c1c0a104a6435a6b7c3e71dea3e42645ce9d03ed2f5e1a2823519160d0a4b7c6850d1625ba2fec0e500164c0208ccebf069617f44e981190fda2d322fec02516ba360c16b4119804a2d7416b8b5511da22a408c92bf16a21a2c6b78e2b17ae406c562810b1b86350c2fe83a5045e4cec1a08b31059237ec6bf45fd86962b8c94382470ba90466454834b16aa00945ae82d70bfa18e42e0865b0cca2d445ad868b1ade129c5a98d8313a231ec40783db02324b0a6b7c34b05ae2d545a49257158a4b6409745fd96aa00945ae82d7238617f4345884716a117f645485fd11da0d2c0128b5d158a042c92b8b490946180424c807b0b8e025c7338229166235bc8c48d7f06824a1c11f82c904f517f60128b5d01f2199c2e385fd0c0a18045a88ac525722d22733c34b004a399c7e18e6b02de42541e94e6b86963f0c03d8fa521820a645628ae3250e453c08591fa9ccf128c25492d09c57172c2e180f70c022b1485b8dc29b07358452b8825259e104491e851d0f0e198c31a91b501fd35be1b983a723122b126a3cd6f080f36fc2038d469adf35bc64280f908123fc26b7c70d095248e26a3cdbf046a0d1c6df82350cea32142e0871299a71a147988a2298df18fc8f14c318c9221da529cacd01be2dd24ffc73f160122de4e289d31c4a39422e8c63f0b42272c3ac8bdc879b212458c43bb87463eda17dd221194909462648f9a83670e447d1404fa33e201c97f81b326da213499b81b3009e356440384df1076294c1dd87331762298455292b504a226bc4da89ad136e262c4be8c4d12d634346f78f0b0d0e1a4417d92fd079a0b7416c8ca50ba21d921e6d371266235343298fbe85f7213499b88071076294c0d98733176209444d68c4d1bde1a446868bf1135e31ec027904b07764cbc9b882fb0ff6442c89693351a8e38b47e4908a84a3013c0d987332096201c1e6825110011f5607581528f8f132424c8f78879b0eec3fd932e86af0d5c4a943bb909a201c41d8a5320324cdc26f81b3009e334c9b8904b0e660c1c5d88aa5256a1dec6f78dd913a6275c1b98c9f12d609441dd83db101239ac5fa86c917f6076449884610b12156c21643bb900e013c426904b03661ccc41d8a53266e4ad46ec9019176237bc4e98c9f04a2274463d83070b9e1dd440786390c7e44bc1dd87df079a46cc3e387d10af218ba3e3d3a9264213621ddccd303661ccc5d8877b26e22a9442693371076201c52990191bde) (ReplayFast.packedGroup 6 0x235447d8cb1061a2b345ca83851c423dec67e885f10ee0adc4d688b1118e34941ad42e798f631943ba804504261c3c173435b989a0884711840c85cf185c01c8c7b07c221344078c65008a315c027874d05ce3a64383835b0c9a3064567435b99620f8456483851ef60ada173cc7b109a3194027874d0c2e00e4033826d07c2203c2a18045057600b446a88fb19620c342d682e722b20cc41ef885f10f612b444a88d912a617f405f82b685cf16b463d884d18ca1dd41f0880f0c72013c8da874d0072019c30b83070a86011415d802d04262354186839504f6095405b82b7146a2b3c5688e2d042e1bfc43b885912a6168c3fd8aca856f31ec63283e1101e150c02282bb005a235447d8cb1061a0e14710885f10f6257c7d588b111b233f410b9171135a058c6268e22807331ec16a8807109a31941f0880f0a8618e402282bb0eea00b4109857f11aa23ec1868ad71bc62ea430b894d1c5a2dfc43d88d9056e2bd4256830712a60b9c5958395050609ec02c825518662ecc9a782171a4a46d48b880b700710b9e022802d18f631941f0880f0a860aec46a885f11620b5447d831d0766372406381631e4a43dc688425d872a097215bc31d04da1b12103c3df061a2354022802d18f60f844078c650a8612b44a982bb10f6236436188fb19620cc42d7895f040a186c0038a510daa45c204ac04518f6319415d83e1101e150c01688d511f632c4186929705ce0e0c668833107be3eac1ad85af012908160228c7b18ca0aec1f0880f0a8600b446a86bf1861064e01586550b5e223443b40958c36257a022ccb1061a0f8419a802b1b66235447d8c7b18ca203c2a18193040a1bd4103804510be3eac4588895012a0e144a9875707820f1c0dc80bb1a62058a04ac8d518f60f844078c650a8632c418683350056081437a8193008a3eac103857f05aa23ec5e480951656254c20b82b6812b0c3416a820711aa31ec1f0880f18ca150c65883350056081437a8193008a3eac51887170eea36cc1b98b5909822b5c06f838116fe2bd404a8ca920291306098834b0afe0b545e48c7b07c2203c632854319620c3419a802b032623540228bfb11e2081437a8fab040e36cc1c4835b98f6319416a88fb061a254c53f82b78eae481a022ccb1061a0f8419a8c7b101e064c6328db30afe0b5447d82b71e7a0f1c0dc80bb008a190c9598163115e23cc1ad8bc9082e13021adccb1061a0f8419a8c7b101e064c47d8c65056e0f1c05d8f3d03720114321816306b619341038db30afe23541bc85e912b621345ae8a4924561fe479d8b4d1db62d524adc64d0b5a201c5d68a5d0ff23cec8ad87fb1db645922f4c37912b50116658830d07c20cd447d8c7b18ca0adc1e380bb02b23cf40dc8205101e064c3ba80d31b66201c18e804507060de41c2801f01ca223c45581630c2e31242f4895b9646213458c45e98bd22d2c4268d908bd31c3c38682270942034490a91e5159d0116658830d07c20cd447d8c7b18ca0adc1e380bb1e7a203c0c98db30afe0b545e48b7f082e0114072889111e2130653f8388808b31ec6328775040a0b54654830d11f63cf42bf8bc916b2105c595841919620f8419a82b7078e02ec0ac81b9040e034c6d9837311aa04c41c0805915ea20dc3fc82270e1a479c5dd84a112a61bb43758a2101a2156c0228018840f0814658830d07c20cd463d880f032618e463285430eea034c6d982d511aa23ec1d985af017e081c158877b056e3cf41e381b902b2186c0b188af1156224c4ad80e50cb204c41c283810d862f045bf8b9d15ea47c4789870f195218cc11386130bd20342103c0bf0b5e064c31c854301a600ac1b9885f112a0394098838506ee0e045bf8b2b16b22bd418385cb0b8e128425484a700b20a0c1188227109a01ec6f1861302da0494068420599620c341f0833518f6203c0c9863918ca150c3ba80d3005636cc2bf82d511aa23ec027874d040e16bc05f8a2d01ca0e141bb8135070229b45e48bb316fe2cac5ac8af51f161fe443d8bbb11b200e41e1914322e239b400782050f5e130430b8de31f4e3a2a260c7af10e61f844af88bd1a1a13044e9897b0e4d00e642f88b10c72056430d895f02c62e7436181ad236a18cc70f91410d7200e409284d8945b31ec1f0880f18ca150c2bf88d511f60c3444788951156217c7c582b71e7a2edc1e3841b0c36058a103ccb1061a0f8419a8c7b101e064c6328543005636cc16a88d512a6081c1c280d514da2ecc7dd924e840f0c344a98c7b18ca013c3a68cb107c20cd440781930a8600ac6d9857f05aa235447d831d145a2ecc5308bb71f5644b415b8f3d0ff20f1c5d780bb0dda1bac42d885d1162225446c82071a6327940724a2d98f60f84407819318ca150c01588d511f60c347c58f8710be21ec458889511b217f48b88643145930fe361895e945b31ec81c83e1101e319447d830d0b5e03644a98163037228b2103c4190836081c6984a2da40e334451682068d7f31ec1f0880f0c9231942a188d511f60c3435f8c3e99d33dac9034c3f895a254a2f9c8d518f60f84632880f0c9217cc5f6488d9da6254a36acc7b18ca16b43bd83e11a4a203c31c85430d862354658830d187e30bc19883df12be034c5f68e870b8e231c2ff85f3000e28d444682208be7150c46a88fb07c20c342f986bf12a5))) (q (q (ReplayFast.packedGroup 6 0xea4547413f8202345a056cc9f0be502ae546922d154212b4041808100fe01f4030805d00be186c40086830bfa26b44db8a99189a25ac3fb87f324b2278c55c863f0c9a3c2c4118a9d152a2ab43d2938e814f029c64c80aa814f029c055c9b70be502a60b5807a814f020403f807d00c2017402f8c5b12d602b455c84810fe61fc454c89e3014e29e4054813f10662ad40558739152104fe550868522cd02ae2d0808100fe01f4030805d00be157c6548a950e1a190c60d40a98b42192454280ab14fa020403f807d00c2017402f80a906162a049af855e81531ccc5528083010201fc03e806100ba017c3c18bfd1fbe2002053c649150a020c05380a9027d02b64b5808100fe01f403080a900ba02b402f8a8d245a2a8436692590d0617f4343863915322a743fb863302de18bc4f186bf24024c6a35fc62f0c6605bc0558a7d0e662a94387931d046246aa32cc5ff20fa03d47c646498ff62a649168aa10bfa186e041879c8bfb1a1434584808be7020c40044d1810201fc03e806100ba017c4e64083951a12b42688a8106f22a149168aa110762ae42f9922d15421344540883b157202a405686cd06f22a141c2808100fe01f4030805d00be25a44b389651152020c626882510421fe43fd842113c62a64486889f0e3e3c522f9c68b14e513462688a7906fe2a1455480ab14fa0dcc040807f00fa018402e805f1fba157e399926c89a302ac53e80471522157c839873f09a22a9411992128abf02ac53e8047152201dc268c0ab14fa1cfc5528cc51919130607b8d71045e41f2256c843156902ae03e807f00be020402e80610156278c260873b156108f620290c8828312642e140ab80be0204030807f00ba01f405584ad24d902ae1ef8eff0282084c05580a7047a39743f58ab10fe21fe43fb8ab9150a2a641be8801136a26b44338c4d04e208fc39887a51aae20844118be91fb61a0c2088a89153a05d4993423d89a22a6426584cf0966050411e8e5d0a521fac3f887f90e522ac455c8a8506fa17cc6408a952146157c8b345f38d061a4c3458a9d154218bc2ca9125058e033a2afc865100105062608ab10e822a942608ab102822a041c1855f156a1c3c38887750e8a2a442538a95100226bc63d880b151a19342d7c84d1541157e2608ab100be0204030807f00ba01f476785ae8983212454641418982017c030807d00fe020402e85af0abe034c05380a920020dcc40089b7193230a40a080f314f116be3a0926c8abf157c55a8fd91519157e2af8a79070e08f41a383db1bea1dd4387804e8abf2a341cf8344847b08f4260c7eb156108f6546823d014e02a43a08745154a2a443c18e5d0fee1c3438792f520e601ec8528a99093608b40768a7906860e1c7d4838d136e2a1464c813f821604fa11ec23d095a23e455244ad951a1d0446b43df91ae2a3211ec26d13ba0f7c11e82cd078d10363c183c687bf09b44ee84b50e160f1e3da876c86b74c2c1ad87a10f161c3496e8fbf0a8e12ac6df923886b73b2490c43318e662efa173cbbf0e662eda15dc73b177d0ade2af86c884bb3b946fd8bc8842b0a741eb4207873a0192102c5fb1945064e03d866d194106261d580f71f46404489b85c92222473204accc50f3245fa044ccb105aa15fc01c8bc901122be48d99297176e02540c08ea7198a470c5c1409585aa0c742bf80391792022436286c319620f8418691b30662011457c82151a464a5c53a802d11aa31ec632880f0a86217c7d5895d0be6196406c8192811315fc01c9133012a09b42bf8039008a00b446a88fb18f60f841868bad1892319440782bb0a86217c25688b112a60d6c044800b040245ca04ac57f007231ec7889133175900e663d803904da062481c82048073097463d83e10072203c658831d262637cc0338095040d062612e8c7b07c20b5401c880f18ca1dd402288fb19620c3413682050ca606241ef864922860e149888b4f04022b145a58a4916a217fc3fd8b4d056e0b9c5a9420598f600e463283e1101e150c02282bb005a235447d830d10be12b4458895306b6106c52482050112002c206435b98f60f84407804511f6481c66882010c36022212ec2d516b200e616a808314da011401688d511f631ec1f08c65101e0aec2a1825d0072481c100835b04da086c7d58757008a00b463d8c6507c2203c2a182bb11aa21cc2bf830d063a17cc4a986c51d2230fa1adcc7b18ca0f844078543008a0aec01688d510ee0b54536830d095a1afc0448952807301140168c7b18ca0f8440785430576235401c808304ba217c47a889505aa04c4658830d082e29fc25683890662254c2d7926684bb0b543299252810700e40228213196231ec1f0831d101e020c32983df012a007c18385e9109a2a4c12e87c2810731ec63283e1101e150c02282bb005a235447d830d10be21dc43d88b1118e2364426806704da12b44a98083040a0224005820107820f1c20d81628113011463d8c6505760f84407854311aa00b443d88d910ee231c42f88b111f60c341108d2522e2031c0b18089037233a2041c0050106001c52e8221189234946e842e793c2222215bc2bb005a23ec63d8d250dfe45c44a988d90b4a168c42e403998f60f84426803900ce09b417382b71892297410242b798f60f84403880f1b2216b4033826d18ca150c02282bb005a) (ReplayFast.packedGroup 6 0x1a2c235853b095a124a27bcc4d16e62ddc5c092d70d1613a205ec13109be210c02e8b9317062eb4514925f179620046c989af135a26dc62b8c7b00c625ac4078f2d123a3f3415e854117f6394c49882b68013213402280110262002427b8ba1108602f462f44f78262210c0028ddf1bce364440089af135a26dc64f8951189a25ac41286bd083e14cc5cf8b9117022eac7b98c9320e213dc0c28a2e8a67017400284e916ee2e54508933e89d3001435e8d9d24e1117e0278df482970174647814a885f270c01841e587820f240c38f2482973f548214045808e011456f401180220df4022c7410be62c9201fc6a70d560062008c0470022210c57b40118022011c0a58adf001210bc0f2894b13a200fc22f8aea807f011c5738045007d117e02387f715d21fc457c843d9b9e0d4c515403f808e2bbc217802515f210f440589bf0fee001457389ed15d23d2481f84ad0d1600fa21ecaef15ce013c38086f7007636a47a48ae106264b220f2c42f008e2bbc5738adf026231ec0f2843d1016013c3fb8da91e9210ec570443d808a2b9a217c047208e2bba0f2c05d000a2b9c4f6933f15d50046008839f068603a4069804702962bbc0088adf00122b9c1cf83411d423cd422f8af103ca00945fc8af915e61b8c42687f710862bb45748af7085e31841a68c0283cb00145778ae715be27b4575843d03ca24fc03187f70fe221345748de7179a1a5425641e595d62b9c0f289df15da211457b445f8e662bba0f2cae715d610f473b414b80220e7c1a082351cba429201ec4fb029613fa008c04715be00241f78ae1062600448398403198a374a008c047080a2bdc83983db002200f457940458c9a00fe4268aec807b412c3da85930f0e116a01dc7f7209500465778d250dc6271482589370fee3d22004c60301ee431483984a30b9100162af8a6d14920024008803b000a29041be837f1472011c51a4005800a1fe4532403b8022157c536800514ca011451e4011800a299400887f714a900462d78a5d002200f44d640098abe29b4526800514ca0024524803f007628f404c8745147100ee0028a6503ca00ec2af8a6d100207960028a650abe29b4022c3790e0d01060f58460807726b45f886be80130024526861b14c10026526800514ca00ec020870f0e1a11fc2d78a5d0012355c2f080450b0613a43fb892314aa00f6031803c808b00fc38684a10e1e250c52480450fbe1924183845f00f6492411b4009949a16bc004803f0e1a12843878943013e39f40228a49007e17842998a39046201ec0f28724808b0014532803f0e1e084c4a18f4514e229242af8a6d20e6418c22d8a3d148a1ef402286c5135e200467e86fe8bc3089c2f0472581de05940d54009807e1c342e085bb0e4a00245264725949200fc2af8a6d06e62f5c51e8383070a28e437fc6ff146900262af8a6d000a29944008533135a28e45f88c8d0ff20022324c2310bc100fe2af8a6d007e28d40028a650c9220041bf87078ff2290201fc03f0c931924528461b8abe1cfc536403f8c3628e42af8a6d007e2934400873f14c2292437fc00514ca157c53687f914820de451e86d584664b3201fc00514ca186c51c855f14da01544008a49008e0c1c51e8ceb007d186e2af8a6d0e8a29343a08a610c3629444008649800a29944d680630c911afe3fc87248c931fdc505461b8abe29b41c38383146a28f452485f39cba464485245e1947214ce2af874514d900f601e80410bbe288c345853314e90f3e1198403185100165248005147a157c53687390e761ccc5268a3914c2021e119839d18960f3c839403f86f22902002c55f14da001452a803f06f23c0a01fc00514aa00444d68bf10ff61c92008c55f1e3500263928a3c800b001453a883b1491001e61982311b7d00162f98a590b4200fc01e80410d2617844a5894f18ae31ec4be8ca514d2001453687390e761ccc5268a3914c21e0c6468ca9147a29447a385a1007a010432186bb13be0ca44074005808200fc2f98a590b4200f434985e1129e25f4652894b12a231ec0438009000e00144ed884714ba20f4538863f0c3a187c30d8dfd101e1dfc3be81870021186e2f98a590b4200f402086930bc2253c4be884714ba20f4538803f194a252c4a88c7b13b617f602e863f1bfa203c30e861f057a14dc0c38faa8be7157c53685af14ba009453a8041007a1a2c2ef893b136e1ccc530803f129e25f46528a690f064c0c39c873b149a28e46468a3d100233f41b98379146a29245208055060e10b441b93a90032079c08e8d951c02397485b45af909a29222afc8491491134618a9006895b01740318ea9021a313488388250d7a0d6479f448182da03421efce4916110b56152829d02e2059c28d807a815b027404f8435089502ae76f810d1cd5029e957808313a6274447682d52251020e5f4905f1041020682f925c80ff1c4423b8c2680a71954725402980ba00a4770805280bb01741ef407d8be2129c5134061880e172c2548f9d068d017e183848080bb017455c883b15190176546807d00fe017c040805d00c2029c4f184d1152219243ff881d0ffa02ac54a8083100226dc4b5884d1542496432684ac8157020403f807d00c2017402f85f11d1a157a053ca8d014e2a243248a850fe22ae43fb8a99015a274c66a85ae814f029c20880aa8903)) (q (ReplayFast.packedGroup 6 0x186c3d2917d115a189c1ed8f55082241345ad40fb8fd60b5c05386010b8e2124066906f0fd220f436292af0cfe45f40ba90db03ed033642480a70fd603ec3f682d720de062c3f48ee5019a18e410f40cd8fd60b5c300919d00f2170c2e390ab0932465c0668fc3053208a429940fb8fda1fac16b80a720de062c300919d0fd23b943f780fb0fba21243628b310456087c31c83a50b85087e027821f101508ae3f582d70c021fa43f780a10b1e0e8413493291f2a08ac27d849901fe0a6468991a68457163c263857d01fe1f7c16691a681f721243f687eb05ae029c837818b009e18043f48ee501f6087e4df8c4d2331068e5a8896f169903ee405880d0c720f6c88986490b8d029e05382c30f32029c38683010586029c387823100b608ac11a821f0fda1fac16b87ef094216ec2e083ed01a220140d18a6301f604b20d1c7ed0fde35e442481a287db1fac16b80a709420b0c3878231045608d43f480ff238d0c0616180a70e1e08ac10f87eb05ae1c3485584a1019a15b2161c21f014e1fac16b901b05861c3485584a90cf615b2161c21f0fd60b5c80d82c32156200c18043a58a26442a161c7eb05ae406c40185c2843f029c3f687eb05ae1e0c387821f203646d4503910b0a3a01ec16180f9045a12040b6872d23fd0b0e3f687eb05ae029c3c1821f2036281c885851d236a1c3c2af807b0fd208dc8e3923f02de486c8d1421f814e1e0c38787e9046208d4160822b05962fe48db91c6814f1fb43f582d70fd21fbc10f85af0f72136c0538789074a442c8958771227e4abc96e927b05860afc242805b0d8a0fb41a39009141e025a242c80504f50e9610f85af22fa1e9441e87e91dca1fac3b483a502ea0f641eb841103aa0f6c3198639209a331a1d2c21f0b5e1da47768525014e1eec3d2883d0fd60b5c73d87e91dca4abc5f489d118f6200c2e185c90c720e944249284874b1fac16b87ef012e08a41088269074a478a053c21f0b5e45f43d2883d0fda1fac16b8e7b0fd23b943f7901b010a147477687690bc201ec8b791f301ea121434192af014e291c5828b01161a1a9c4e945af843e1fb43f582d70cfe1a5480d86ab221618bc3b5890f0b5e204a355c21f0d2a42bc3f582d71dda200c51346958f12279c3b68d9b26b519fe3f582d7271e4ce433f90af02de18d460881a50bc1087e3f583ab043e2e949c28b6487571fb48e2421f907a1fac663805d000a1fa4772868b0fd635643f682d71cf61fbc0278ce304da21246b089d313a225d44548c7b0d561a5496c83ab241e202c40692af0c72194c32883db16a6170c23f90eb0e12442c109802d05720284439844b24f609ec18182a903fa087c69492228d4f22a492b86a68d57181434ac695158e2b4c353c73515a11a5634590b91b85192674e8c108c5b128c2ac461b8ee21f4c3b945e18b96171c3008eec8b5f008c7f1456d9006171a2afd0970462089c396862d00f603bc068453b998a3d4a299c7e90fde112c86c83d089f340fc3548ef289ef12f443444d187de3c12249d34d09f111ae33689bb1e4d10062d086931a9d09068b18b4281c745545df40c197922d0c5dd8bb316561b8472b4009873e03048398009008e1fdc07191912095038e83b807a818300243fb80471cba412a05ec05d000a23ec1898be9148e105c7398fc9006215b472c808f018a030446c89531b920f2415a8eea808b3a8c576400990760022008c0e906850026004801113061004862401180ba0014004884d008a0044023839f0262137c05e8843100226bc4d689b718ae31345f8896b092609048c992911b8a038c7e48eab08d62ddc5c0868b1bb2194c32887ab00e628bc91a446b80ba00146268bf11f923714031903b220e166464786f10dd2218444189210a762162071d2912326018c62687e5192611ac5bb80e3175511ae3f2868b197e0d642ed40e380ba001418b83150fca3714098831d191e195c235841d06b235345f085dd111e038c4b0446b80ba001418b87e502620c7441187ad00e6223c2f980e309a216d2120c801136e25ac4d689af18f6327c27b8241062611ac1ed83ef101e2d12249c801136e25ac4d78c7b193e26b426f849307b641cc1f7851d0a6613dc407824106262d12299c801135e23ec31c91810626105c62883c30d0605643184493900226dc4b589ad189a327c26f853309262dcc5bb84f70d16335441291810822405c967923107a6303407f8cdb092e283a249c4df0a6611ac24980d30685124e8c98801135a441c6268dc5135e315c647859900c6137c2da847f0a7e124c1899181202e157c25a84d08abf0b4c20e86bd0032208c34185230f4a309460644d180ba001418b831511062f842688961090e4cca249c05d000a20044d69107189a37144d78c57191e16640318bf11f9240ec2348d4d10c22f84489892109263b2c370853b821a3da2299c801136e25ac64f89ad0c7213dc235c801135e315c60b8241800a017440089ad17e231344d78c7b18ae00c47e48241170e2eac508910720ae203c405891d1911090602e8005100226b46268bf11f9200c44db896b135e3acc6a6888317c2244c44d846b14122ba45c88a330a66167c7628113048114ce62b85b10dfa11a42a0849288d701740028801135a31345f88fc9006226dc4b58eb31a9a244c4d78c5720762fd42cc8c8f1a7e) (ReplayFast.packedGroup 6 0x190c502822a94ab28345ba865504550cde67e8385135e26dc6fa8dd918f60cdc4b583e70f5a1eac00e885094a3162c9d480188c831424320861c949b26dc4b589ad189a4a7a3ecc7d908c1292668687ab1771290664585c714821722522c231186529062a9867d033a304a00ec65100390bbe35e888c84d3425451540218042046a133c26704d20bbc1788dd48b6f00bc01585b6947b1a1c6268911104a1af4686861f0372223251cc5e11ac5061605d818502c128d637e89d094630f9433f4a2f8d0e35ec5234a2d833e07ea451c361114604f20f8cd4f03e121ce4a588a918ae274c69f85b3090e21ca0c4c9d30312275a510c17107a5285e4e8895113a6369432285b3030a187a507c073043d15862b083ed24650ba66a88e7283930ba40e442658416099223cc4790e19282e3cb92e6940f234c24249e781b20384463476f9b361dba4f0c39f26d1054e075811b02a5133607a84cc93b719cc6df866520c2416c90b49cd8ce636fc332829b218113361d484cc9377065c06849a784d649ec3dd876c877701541d18e090775261e2678ed08fab04745ec458b80aa0e6c2c5807b016212644c38255242a1f524c3c27f058e0a022c5c4a30b1614124c1c6391b2506266d288a9031125c64ee91e892df028404e86b88813069c2048342829f07a46bc814e92c30dec603495f8c3e25764a8894a8b030a2c143858092b71a0c3188de6929f247c240494d83aa346a4a3c6530d91212642485109263249c10f492396c61a145b2490f8372187a003ce3d00fa3214003490b812e171a479c5cb095241ca449c815000d21264948484868b03dc1d1823306891ffe25487fe8e2701d406782c7185111066da90ca887f10fc220440b88161c4a423c0f5035520f6119838f181d1ffe3cb87148fdf28a450c87a714391fb611282068fd73f0c1754649832a19223f4c7331cd11e76683860a8c7b2f0458783791651182e027880a8c0b2f1c6928bb2810b008c04e901b055202142e58fbd0a3241840d29063081d0eae07f8634874f07dc412437590163c44101c77b0ef2087a0d4cba9171e42cc3428025173904be6f58af506ea2caa055c22d1f05029e41e884916b621244238b510c7a04c41d588470fd220f442480a70fda379c73d8ee50fd627f45a78b551cce16840978b4b111202ac4ef8aff10ce034c1d388a906863ee41ed8b49101e182c4e4818992d63fc2097c0a710921fac5aa8b4f13fa18f409883ab108e1fa43f68de71cf63b943f785ad025e2bfc1018b4920de48ec962412f8c7a181441e8847014e1fbc8088fa501ee06240d485c9025e128c33e463d908e1fa442487ed107a2d6c1d580a71bce39ec77287eb0ffe224c5a7879d16a218fc5aa863d15fd224e4248ac48f3b0c741d588470fd221240538e7b1dca042c5a78b51144622a44e990d0849b0ddc18589d313a2275c4768c7b12d620fc637880f0f3a1074713824d11d121e614d807a8c7b0c2c2d08e71006a23cc61b894b0dc231ec4a885fc840718fc101894b115231ec4b489d3101e31bc43c4203861618fc47985a1096e182451184fd040627444eb8c7b12d638b4637863d1d5d080e086830b197e1af427483530902238c449851304063e4419983e901c913a64b484e8815702ac2d08edb06164c34479888910ae1bb437081f70a26371435e848091e716846c58953126e107c4a5896713a200d427448d79d421db246ac51309010cee19f833b0505157e2af88b090cf255c4e289d30c3e18745238866918f136c10f44ad87da087a002c0050959017602e8a20917301747d548b780ba394a457c00500ba4cfa084c00500ba0422026c00500ba0132456c00500ba22da2c0c05d000a160244fc05d25a92236002805d1215222600291b0910701748e9487b80ba25c243cc005134d086602e8005043121de002805d17ed21ce002805d1fe513c6002805d09e121a6002805d1f65219e02e90b083f301740fc4865800a017450b486180ba2fb20f8c05d03e10dae02e836a90bf0014694485d800a398a42dc0052141216602e80051ac9215602e8fe090a3001469a469f80ba001434f484580ba0014679415f800a01740af4073800a01740394443800a0174221483380ba352a409c05d2085201602e90349007001402e8d0a8fbb001402e8e308f7b001474747a180ba2a0a3cec0051fd91e66002805d14f51dce02e8a668eaf01747c0472d800a3b12383c0051d211bfe0028eca8d7f01740028ebc8d57001402e8f3a8d2b001402e89468cff01740028e6c8c9301744af461b800a01744c345e1800a28ba2d7c0051e7115b6002805d1cb1157e002885a8a67001442a4513800a216226dc00510a11216002805d17c11206002805d11050fb602e80051a990e96002805d10c10c06002805d10f1023e002805d011d0b5e02e885e8587017443d406b80ba01aa121c05d10ed08ae02e8bfa843f017443941f7800a39920c5c05d0485046602e80051ca103ee02e8be4819b0b347ff40a7908e1fac3f68849014e068c08c40a780ba39ec3f587ef0fda1fa416b80a720de212407d8aff0616033477287dd11722d4c5a889fd16aa2d3456281a30dc2042c688930d255e19fc3d2917d1a5a06b44e988ed115224dc1b18d2f251d03ee3f582d701f6406c06687e90cca1b14957829d0c72212477287ef2672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7844008b9f135a2fc44d781e123fa2e743c58aad08222a9c5cc842b167215fc58387f50fe62c84189873b06c22bac51b82251ae110ae3c5842b15591e2e5568411154e2e648fe8b9d174221bc152878b173e0cdc4d68c4d10461e943b6878304c91e2e43782a5155a2a9c5cc91fd173a2ad43fd8b2104ca2aa455691fd173a1e2c54189cd10362c1c8828e38956b2e648fe8b9d0ffa1ccc21b8b9722fa3732437c86f16712ab65538b9923fa2e74556826495071e2c5414aad804621bc59c8ded2346066c3c68a8f095212d2541c9cd045a48e42548f5e90df21bc8fe8b9d03c2317c0448b07154e2e648fe8b9d15061ccc9c18aeb20ba2e5a553c7f113f647f45ce8ba1154e10445568b9f03c220044d68c4d104a2ac63fb8de6955b2ab48fe8b9d13f62e545d08aa70822325c5288aa9a3fa2ac45ce4aa7974247f45ce87f916422a9c5cf8aa915630dfc1be8379169e2b345758b07080a08944f04aa997421fe459091fd15522ce45ce8801135a27ec5ca8c4d19aa2ab63fb8b84954f1c5c3a68aa716722aa63da8dd4954f0c4c20b81e123fa2e744fd8b9518a2200434889ad154b31345f88aa19f922112215c42b169d20d641a8b4e953b06f40e08ea894fb0d1c1a1823322ed05060a08a7c953305044854a9585fa1dd436cc6d90fbd2a462d28952951f48a479840fb9ce620fc08180fa92630c2c7e442d585b21592054c2a3053a0b5400c85171d0202a23b0c2a3053a47f45ce81ad25c6006459085171d0202a490145658ebe1d8437785350aca24c4287433783c20cda546c4271d712a2604490de950b2e145908acd146e3872541d1fd173a1d1439d874116c62e640368b9694ab05ac1e94a538efa08aa4e7c0fd211d227666f8aea84cb1ccc5cb41c5871a10b423081f5038a02741b887f904c90f3e643890a83c347f45ce83cf15d607843a08b9683c347f45ce83cf15d62d3c1c38acd03c22bac8fe889d17390f3e8fe81e1173a273c5cb83cf16420dfc5a786d515990f3e0f089cf172e2d3c11983cf22f1273e0f091fd173a1cfc3998b631732273c528c7f91641273e8fe8b9d06fe2d3c0238acc8fab24d415b43bb808e180c1dd926483c347f45ce8b0707060de41c28aeb159a273c5908b4f03c2133630184cd0faa180c52847d583ce1f520f0cb2103c247f45ce8a438e722d8a4e7d1fd173a0de459087fb23fa2e741bc8b2113f6273c0f049fb909a2d3a4e7cddf16ea201c6c88b95170a2d3c4e788a911461c6c2ec883b1bcd273e4e289d3101e0ca418f8d37127e230438c86231a5a2e82451cda5126e0c8469b489d8e8a17cc5b1460183222152269c08918bd11a6197830b164247f45ce873303c31fe45cc41438b5a2d3c0f091fd173a3adc3fd91fd173a26bc63d903918ae26b45068b85028642a482b8d3704860c94460846906bb1bb428941e1909a2a9a09dcb99135e32c463d830b1c5e2d3c269824b047e28348fe8b9d17421cec57589ad189a2fc4971830b169e26bc63d9039136e32642d687390e421c745b188231182017c1ae88050e0e294c566813b1a1a0782269ca0d23fa2e745d089ad189a2fc41858fc925c626bc63d903918ae34842698d0d109a2e52269c5ad07da1214180821f14aa227482b880b1d6e15046cb8112866f47f44008b9c85d3043c1b081c11ec1066640089ad1926415c25640858752039c0a6406d99521e0c174905d094e2f4c74686030c02428c94a8711042647b4654877509be1e54662806d0fe21fe44fd80851bce06641e9833709a62a0a0ccc19d033225b2269c2ad1bf236b44e7408593f632a43ca87f121463a3430087f905d233140368181094e2f4c82e826d0c064a54388821323da1dd426f8bef24f225b43418a4301a603bc0cf82a90996134c04283371506228c8a787d904ea1f4c39848a399f62a14406880b18ca3fa48a483e30ca22c445828abf005236b408588a295072cb45898b9115b22f2c0858d1093f732a43ca87f10ff233144a182e920ba129c5e98e8d0c061804851929523da1c443ba841113f625b407784cb27262a0c935852b03aa49e2541d10d1d022a0a4fdc6390cce379c4fd8a6910162a164e289bf11da3134533c825150d01b60d2806d12d90ba674686030c02428c94a84a70e22084c654877509be1e544a18cc50f060ba4116820d0fe2299c541ca830b9601b47cb4a839d3a42dc1eb4a818d06379c80d927894cf1b14878917b066d0ba63fc8ca90f0633144a187951d1a180c30090a3252a1dd42538e7f01f247cc2e5863900da06741a18373076220ec7198df914ce27144058b2d17222b640858b2d17222eac5e582e916890cde5a18b4715fa2d145a08b3715862cec4fc8336939f273c6f18b11004e2d0a4e7c8011bea26bc1ed8c7b07a2273a53fc7b50fbd29f62e185c7094603bc03d427d80aa09f49d98257003229ee075814e94f326dc4b58a4d1d66223253acc9f149a13a2539c775198a202c6fe8fe901ea07ac31c8ff9164129c61838d8d01351d564d7895118f618fc6fe875503610f361e68739165523963998b2481ab0c4408280d511c929b65938cdf0fd116be4b489c513a63674363880b101e16bc29e881294d32f1c5968f2b15b1299e64f880126aa026c6dc4a6598f625448194a618952414252ec59b1b4e204252cc3731fba1f3252aca550c8e) (q (ReplayFast.packedGroup 6 0x2bac3db8783155e1dac05481790fe6009409d91cf0a8e2a3c8fa83d301ce1fd43f883db01a22f3c4008101135e26b463d80630b0e203c2248baa8b0f20c40bc87f3004a04ec6c891950b0e38a434289230e722e9251dc83102f21fcc3db87830ed6141c012813b103a1fd451d8e031b224d544d789510346187251dc0a715d61edc3c18af7155e1dac05488310fe600946548613105a28ec1e98a410a8e3f0a57bc7b70f061dac57580250e1e406425a4aeb8f06329a566c04f14a12aee63d860a95631db4054876a933b039c0684827874a2672224ca23172103762d885b301ba21a221cc7f716aa029c5ac87391692029c5ac87330e762d4c5ea8ae28737029c5ac873b15c60e6c02a80a515720954113827e814b029c5ac873b15c64ea402a84110c0e17e430180a508922cc421c8b5d0b1e2d440d18b4d16964544259871f09fe209c23f89d31b4a45d43ca84b30e3e13fc413847f094a274c8308da5103618e469f4449814e4d7c57f93a90c0e2d443018b4b16b20ecc2248ab110623a145ad4ab98c0e17e40d18b4d0c062d2c3fc8b55156a126c252868d01ce4a4a55acb510fea12d43868b5d16ae1e546f78d2b16b50db602a87f90ff64ea41b68ab904aa2ad451f8155013e078c7cc85930d192ad608e8ab49573015413f83712126089c55ac0a51bb648521b6d3a900aa4a940528a3f0b1e02c41b6850308ee09fc11392149563029c3fa931088d31ccc39c8b0b08d22c02556c0a716b12aa645485ae8b031d7c2c0875c878b05741e248ad811223aa106c9d3115a34b20fac20d157505260a481f4940f281c1474aa79ae62e1a54fd08113a128365068b4a95231a1c5a84a3b8b8628ec2ab85490ed52a162d08d0f0bb52a0e615870894a337f45a84a439c6a01ea506c63b16a127ee07283348af34abc5a145098a1a142446341419b7e050221ace0b0ee21db4225857908690b4618182d080c3172c03084a90e1648e24edc22b1ec522763b9831115211d868248e0e8adb0e447ce91ef0af502f664d8313017a002c2b6413b82762d3a2bfc5f11c8511a63018e4285230a440f2436181ee438a19bd3970921078640a876d053a36fa0b3c3110a2504ee44e8843173e47f44fd8b9d03c204ec5cc8801135a313440e8a8513f62e548fe8843173e2e740f0813b173220044d78c7b0afe2c1c0b38e2d141a2e6c00e8ef1045626b462681711c4a29420b8c86f0d1e12120b3c57f160e210c5cf91fd13f62e740f0813b17320cdc40089af01122ce44db896b135a313463d8b95141a1d343f88ba11c5a290c234880d07b60f9c161822b13360d8471d890d0ec230841518aa7090a186c42287a10ab632cc0988411069605c400c81d902ce075c3fb812a8ec347f45ce89fb172a04ec4218b9f03c22e6440089ad189a1d342bf8b07135e1fc45d08a43141a31ec7168469101a0f9c161899b121a2a143b0490d8d22477c410476186c21d9c09d8b990afe2c1c4218b9f23fa27ec5ce81e1100226bc0448b390fe21e1c5068a43172a31ec7168ba108d220341f3822b1506364431c874d136e25ac4d68c4d090a186c422855b026210447e28ee323910d864fd91fd10862e7c5ce81e102762e6440089af18f615fc583808916721fc45d08469101a0f6c5418d9106c21ed43a689ad17e231343b5876d01521d848478b2106163f2442288cb88220f4a234c9fb10862a0c6c883610afe2c1c5cf91fd173a078409d8b99100226bc0448b390f6a4ce463d87750ed611a47c58b9700da366c4ed44698afe2c1c4218b9f23fa27ec5ce81e102762e6419b8801135e022459c87f117421ed43ba876b135a31345f88a831b220d843b687610152005c4048b95148631ec716874d136e25ac6588a0d04860b0c11588b9119624345538485108a156c659841108422a7c0ec846903ae086c10b8101049e3482553c843173e47f44fd8b9d03c204ec5cc88010fe22e844d68c4d150b2ac435e4a83948604ec5cc857f160e210c5cf91fd13f62e740f08801135e022459c87f10f6a2e5463d8e2d174226dc4b589ad17e231345068a4d1016203c7598775057a0f6c3b5876d04560a9424280a9211e24c45904a4382762e644218b9f23fa27ec5ce81e1100226bc3f889b712d631ec5ca8651101614f455886c6913b20ec5d0486f935e26b463d8c4d0232208219bc13b17321fdc4fd813b17321fc435b4265916e1b320b8cded07a60f440b882a3153d04ee09d8843173d04ee8fe8b9d04ca20ec8fe813b16ea21bc19b89ad189a2e7444e8a42946f0b7444649db8e1e1f7c183823692031dac6cd87de913b2e844fd84a7096a33d45cd8de71bdd21be19b863902762dd48fe8b9d135e31ec40587750e662e5c6548a4282871af453c413ba3fa2e744fd8b950afe2c1c0f08801135e193463d8717101e0f9c41d813b02862c823c5c1030885123620e902c87d70af4480892f131e0fac0348191031a12343c046d587de0d1c1a1839d047112362dc848d056d15fe421857f0ff21e2c2bf86d5146e47f45ce89fb173e078440089ad00c62fc46268b85172a20ec5d08de7197e3764702823f150920d63bd83e31be91e2e3fb857e8dab47f45ce800916c61d1439f8aeb0daa2e5a2bfd1fd173a2e64399873b113a2e5a16ac2e105a915961458564885719d44ed43618f1620d48fe8b9d173e) (ReplayFast.packedGroup 6 0x2fb4583924d127e315c6d28c4d12ce27147599021101e40e41ed8203211e0f441f6819d05a61a040fa87158aa61c525f6c63915ee0c342bc834b15ae2d3c3ba82ef17cb1094331866720c6480c03d83d105820a6492880fe85df3b9c188830f061a2ce43bd87e5186e1a1c3a885090c3a25444b389d120423acc177882497c3372c7a9475196721f9410483e9137e2e3c488875097b31f943438ff710412f5e1eb82eb03e92f5664d8484979f02740fa80ac979b2d3c343859b1ce10a26039882284931b8c14482170492221a5e4c6b10d5a00625e3c28d049622125e0c6f5170b0aac5c24bbb8c5e44d409d4bb38e6a2baa5d4c60319412e7e5a78b4316222ae698287f915d52ac697c896f0c6529961fd81b2878b1d4c1e2807282bf25440af850d0c39057e4a889531ee60c640af48a18be2171a2aecb91167232045c044c58aba1684262892111420444783861e94bf20ec57f47558c86166c532458b821a14ca2bec1cf0031131e2d089af0eaa1de48404497863a0e1431b808915b109f62cd8faf13c900f624b85930079088e2c284cf00aa16547f5830304fa0b3411187df01d6053c6ab41459732236c0488b991be605145aa8aff070a2b1455883730b9e2ae45a480550b0a181c2ca85051f3215f42638a5f173e435423f883916ba2ecc5d48bbb0b1619b45ff4bbb96962a8c68e4ba98c0e01545d4850497672b142ca860700aa14143498ba9974201ec2529360974307b433086de957305149bd4ab189661fec2c2930888931f8422448738d2621ca0f8c59903e1000e1878002853f1a2c14f4a3b955e2ac2360c4c107751ade03a93228c2f185c360467d8c2e19f233cc6170cf105fe30b817e82f7185c0bd46778c2e19da295c6170a55149e30b85268a5b185c296417d8c2e05f231ac6170d6d04ee31a813a8c5f18bc09d46338c6604ea43dd14d027503fe07f813a82db05b409d46278c4e04ea28fc51f0275198e331813a8ccf199c09d466b8cd604ea315c62b027505a60b4813a8c5318a409d416f82de04ea0bac17502751996332813a8a33146409d46698cd204ea358c6b102751a96352813a8d471a8c09d46a18d4204ea330c6610275197632e813a8cb7196c09d45238a4604ea356c6ad02751496292813a8a3b147409d44498fc61122298c6510a6121ce2d0887283e31a2c0f84003800621ea498c379126128c6403910890b3404c42c4a178b36285a4f3c3e31461162e301858a8da315cc36849499cd22a3a44fd1bd1671190651d8c36832717ec0c94061880e018229cc5391c0d04262cd8640805700ac4f340ad9e0a02b2000c001021121a6015889e84331a1c4a4402d805a086240bc3a3102d00be0178868956b01e49a1485d805e2172555c09d1b0509462f882508e570e743954a898c76302251fcf1f186d26ee3398f6e8f1f1e3c97a4365804a0d923e1c7c3169d240e6af8b108c6f49f42bc4631a4162c8221fd12d151d0db69048b0684ff43a477342599fea2ce2113cbcd1dcd078e23b8902803f007c57a41458ff22e62048cb99073602449ba40a58c6204ea048cdf317322bfc1c28ac5014a096412a8091023a2aac90a84c700aa163c27f849b26c102460488aff1be62e640528255070a2b141b9809f00aa28fc3018b4b0ff6068c5a6873316a62ad424d84a50d1a2e8407389ba812302946f98b9904b202446f98b99014a095457f8385158a0dcc3998b5315720db2052caff1be62e641c28ac50ff6068c5a68373275205141b88411014a10fc00c8b5d03c610dc5ad8a89166102961b98b991be62bfc1c28ac5028a0dc402a809f147e02949b04145a752015413f811d1556163c9b08055044e48542638144875718dc09d41e39732078c1cdc7f916a9078e4188b99070a2b146f9837316ba1ce45a48b9f0c062d2c9b0811d0b9e068c2d6859903c6274c4548cf916922e7c55c839b04aa0dc20f1cb510b9e4c145ab930b096a089c0f18a0b1c8a127c25285470f4a4bec1d58fdb0275078e9858227096a1e5408e868d03c62e8497d860d212241840d3881a9743126c0738e00973f21041b69360973b32a42538603144e33125cdc7df05fe213a536cb2d2382202a4cec11b13391fa69aa87e9100229b41bf8ad2847301ec07690f9221e08e201cca4700722742053c0a71d8529a60538a6894fb029c53e463d814e18f25ccc0a721b904be053812e8353029c0d44605814e181250dc0a714350906053824080bb029c02e40c1814e03025cbc0a71d692e560538c6a86cb029c1b24b8f814e32f23e7c0a70f9d2e16053934e96ff029c8f04b75814e449a5b6c0a71ab92d8e05390cc9323029c4c84b59814e33ba306c0a70c190ec605383b095eb029c57a4b4f814e2ea2307c0a70c1d2d0e0538bc0875f029c1d743ad814e0eb2595c0a71655213e053884e9673029c5e34b21814e2db2309c0a70c252c460538b8e8c23029c3084615814e1852583c0a716fd2bde0538b1095af029c56b47fd814e1ff2575c0a717752a3e0538bb294831af41b54a3b942a1ccc50c4923962618fc58445318efa42044e589670a621b1a485ce290b42030c7838939127a187a416c09712164bbc2e447b78e7e2c6a2c3c5a117b90096053918f107600949b087f116a9112637286e710c902a6053906d16b1009641c882d096a2bdc41d8a3b1062))) (q (ReplayFast.packedGroup 6 0x1de43bd8c7b131638b410182d711a216ac239846f05f5002e57b87790ef616b461b877512f231ec7948e2d05de080c005800f11790bbe4be89d510421a446868f0b12f2262c37483b305de0a64239876485df1ba41d98c3712f225f463d898b13aa20847858d0d0d061a4414c87651a2a141c496862f00d607747168af685330b64503412595d62ce45478b4f0eea37c44e88f29048a16842d48b11024a093657a823d995207f639e8b20824b18fc5758df113a231ec40783db151e30dc3ba8cdf15ee38b4101886109b625540fe823d1aea0494126829915ae1c342fa80eb0952171c84280d0849b09b43a541258c7e1a1c5758c37024a032c08d8b2b0afe2b5c1268b208533275c4b5863f0d0e2bac61b824d0d922cac0ec8425237d08f603c80750d19061e3fb81a882bf0d0c1a0815981fa2f5a009c0131559044629e85430a8225045fa40138fca1f8c5e08a8f169e2d0c61b81590262004c58382990af2090418d831302222ce43bd87790c9a08f43fd8b110352057c4a5896713a2288c3fa81871dcd08f659c8b070c463b9c5a7864d061a2bdc1cb8313063604c43f287e310da0bbc4a589671c463acc3fd87e5162206a452085da822309042bc830d15ee0e5c18c831306362c1c0988b4f186e101466e823d0ada034c116801108c614cc3fd8899162206a408885190cd22eea088c7e50c7634dc49f806312223aa430f81b702210a6614c8b2b06162bdc5e08a8f02b20e7c1f78775015600447a8882e8533004c5838159169e2d0c14c86231dce210c59c864d0ff62c441cb8ab905df1f943f189d313a2369463d886d0b66203c1928af68533210c5a78013160e18ec0ac87fb03522c441a581310fca1f8c61b8b390fea3b9c457894b12ce27444858ea9030f1af4759903f06d5004e0ac87e517822a3c5a78b43186e1dd4009818705de468457b830b061e0c4459587fb162206a418b881b16721fd43bd863f05310c5e5e08a8f02b2004c17783159286418a0c3c01317822a3c0ac818705df15e4120830d072e2bdc7d180f711e5061e3118ee7002605645a7877523422bdc185830f06222cac4c887fb173e274c4e888a918f6061c8708b38830f2c445e08a8f169e2d0c61b87751c5a32a41018b21096e136a009c15917822a3c3ba81870cca198c00991a115ee2f941858b2a802715e41208013061a2bda0c3c15917822a3c3ba81870af20904186839717c22bda0c3c63902b21f945e08a8f168630dc3ba91a115ee0c2c187831116561fec58881a9030e10c459c87f50ef60a6665487511642080c28484db0c3a257425b4187908606745e08a8f128619f20acc7e517822a3c5a7877515ae0bbc595824106162bdc1f78465030e18e40ee829902b22f5a14cc77517822a3c177824116560c2c57b8465030e101c0ee911f0cfa1dd45e08a8f05de0904595830b15ee11940c381dd0c720fbc56b87e5169e01e42a9906723b205660ac885b162206a433b41dd8cc6199c03d823523960a648819251012d061e2328bc1151e0bbc1208b2b06162bdc1f78317062a2b5c5a78b43186e1dd482a8b39030e188c773887703ba194c10184db08c6251c1e9813b0c6615dc546494782de03fc1168a770532472a43bc6830c6605bc7a941dd96861de418583130fca2d3c61b85af1152350c58887f715d6029c6f78d6913ae204c4b581dd128d061e41d81868cef257c01a418796860bbc595824106162bdc3ba905516722d3c31f877906262b5c3f28c371dce1a1c2d788a91a862c443fb885b014e35a40c3881288cb2c1c5a782ef16560c2c57b82410eea19dc82a8b390c9a2f04547899f15ea0fbc56b87e508ca2fe41a38bd702b2216c58881a912be27ca42dcb4f10761fdc77380a717b111965838b4f06162bdc3ba9055167219345a187790ef62f0418b831506262b5c5478c370c463b9c42d87f715d6029c1238aa908ca1a0c348868f1e1618cc20e887697f32c1c5a78b390c9a2bdc3f28c3701a603f42d98c471b4a3b9c5f6c6870b5d19de1778b2b17822a3c120830b15ee267c57a83ef0cee201e4218b388cef18e45838bc106162bdc18b831506262b5c5478b4f168630dc403877b0ef219dc3118ee710b61fdc57580a7048e2aa4348868f08ca3c2c208841d07a621de02e80fd08c640bc07f44658fca274c4e88da512f631ec2d985b1194a203c232887695531de46f78d6913ae204c4b5928c90b70c2c5a78c37162206a455489f285df1f943f18bc1151e2d0c4218b3905de0e3442d863917da19dc58386230ff23b9c575886d0ff627440d48dee97db0e346e58a0b0881216e59c877517da0e343f18c370ff22bac66f8af500ae26245838d770ff62fe422090730302403c8068c17040615e4076893f0632118c42d4bf98c1e1cf45908bef8b26422a4c4c38d13112fb61c68b4f0c9a2c1c4c4cdcb088212a42e18ca917dd0bbe4218b3917822a3c5a78af7061a15e45f682ef0c9a2fe2177cbed10862bdc18685790fea3b9c2128b3906962b5c3f28bc1151e2d3c5a182ef131233fc5fccb0717ee250c9014bf79d3a172c2e384a717df1fec3094989861a15e43f18b4f186e24fc62b8da5189a26244b389c52042203c08c83db10420f4434182850eca141c3174bed90862bdc18685790fea3b9c2128b3915ae1f945e08a8f169e2d0c61b87750c72) (q (ReplayFast.packedGroup 6 0x29d22b7c51d0c5d15b64218b988043407401040b9965636b4270812f00aa2bec5cc8373060e017c141820b0ada15bc662870b03d615dc3ec92c10fae02e408b4577965636b4270812f0ada2e7457d8373173215bc3ca877514da27144548cc503d62cb41b681a507e631c47008b170bf204045b1890320be176a2b7cb9d20d60bc402f8055060e0a0c1058b230fbe210c2c1858f0b262cb48c6811700f64b040f58461034a0fcc6388b170bf2417c631456d973204bc5958dad05e20dcc02a8307087e15b482242f180be0c1c1788a970f7e045a2b6c05521aa163c08b8b270e662caa2a2c3070142163c24a8a968a13079c6ab44e1909a2e6223dc16f027511e63548a228867015424d8085086511be2d08fdb0d7a40fc7fe8edd129d0aee15d8af888cb0c741c1801e88c71fd45964455951a0f4a218c4bf09b5104e289893285e703fc31942e585ca0bcc36c4391872220ba202c65d0cc201ea0aec6ef02b90fd6169828e87bb05bc91280fe857f0afc17c844a878710741f643a7909a2ab217bc169014908061bb8ad6822b11ec08a415d8de200aa0adc8fd13a60f0c1e0815d02b61d4c145821f10521a5c1f64187955a002e426800a8223098c398400b955a002c41d8ee6805b18741ee86c880270d0c1a382330761002e5e080131686002c583802d02222bdc54787750e1a11fc17b81870fee2c442cc8d3f040224fa17bcb4f0eea18e43268b391036101455642ab8fee2c42088c02d17822d0c009800b0fee2c1c5a78c37162206a42cc8111040224fc4b282ab1a7e078c0fb86c71de6208435e856109c21d3c68142ab8c9a09c61558b3884033134460874f104102160f5808483c72d3c61b8b1103520e9a028c7c104b60bf439887df03c61c32016c00b160e20740098bc1151e2d0c3ba8aeb014e00b40288271040200f442782d18dd236dc17b8683179237bc17e89d113160fd4209866b0cd2206403d8231052a0b42209c81b0276418428385450eca1f7c14282f307b10fd631480ff10363d4483042f79b6e0bdc0b780ff08f21c3434685530c5d0bde31983ab0cd619a423c8529255a01ec2b780cf8606033a100c77517822a3c009800b005a0144138820107ea206c335866911c201ea100cbc1151e004c005802d00a22d0c5838aeb007a09c44cf8af704da029c5a78b39040209f63fd8b2a84031ba461b827d13a23c2c6868e25083a0e941f68485125a080c81c83e901c227144e388e31d5a24dc47383350e5a080468a427d8c9a1de43bd8c3718ae31ec794903904062184115870712aa09f47858d0d1c4a1074242427d849630dc4e989d712f625ac652874b09ca138c2dc86c70d9e037c34888b684e32ab42bc8bc1151e004c005802d00a22d0c57586e9014e2c1c5a788431672193466f8af716ea4c3c1f089c70b3e16746b4904d11ce1a44347826f88320e9402e892d25d501465a18aeb179a2c1a016caad16862bac0058b07002600b43fd803d962206a48d6402d97822a3c137857915d62bd439e8b2108622cac009803d083a107c208824700162c1c5a18b4f186e09f457b884316721934016805101c20fa437940518ef21dec101886105860fb443888dd0d1e343402882f71ce2274c34a88cd04e100b606f86e90ef219343798f4d07d2167c2ce8203005a0fb46a98c771a1909f62bc8b4315d61ba440e800b160e004c5e08a8f186e1dd418e83ef082611548178347046a3f5c1e9884303ea370459c8b9b0ef2164c03d818102de204c13e4455867a1c3a209c57907de002c5e08a8f00ca0d0c209815888632cac57a837306f604bc56b84139cba20ba01ecaf515d62cac12380a716863c2c47489d306e60dec097897b15ae0fbc65280ab105e0d0c39e84b301d200f4590426f95ea2d0c57586e9014e002c5838013169e30dc2098b2b082e091c55688431672193472a904d17d223a41f289d904de080c5e3870688272bd440e8bc1151e1dd43628aad071a1c341cb8b21094a126c839924908810e5e39e8aea80172f045478b430eea2ab41558b390ef61de4005857905f62bac59c8b4f19521c3459084a9072e1cf457a439795d630dc66f868d15ee0604044822b13a23c2c68686aa86d72bac98289d10e7a022457a8cdf15ed0bee2bc8b39169e250c17d809b15ee02244e887f71622335418bc7f916550bee3878579103a0bec11686c485f735d44a18579103a2d3c3fb8b110d8a3d4c8c8809720e6372c852900d06e62b5c9a08b2a80170aac59c8aad17822a3c0098b4f0eea002c3fb81dc849b1a346db8a5483bb35d44a1906300da2d0c61b8b110ff22cac092899f060e1a346db8af719ce05ac077820d07a603444768411085204042099064824b01b44a18d750ff2418c38781250852109c131906508aa339a092c70f1c3635d44b883d302d63d4a005c2ab16722ab45e08a8f00262d3c5a1877515d6029c092800b162206a498289d311da09348d0899f03ba2b5c57a82fb13122caa17dc2472561093698289d118f6274c4bd88a9151e30dc3ba8af71c5a39c4101886110be255411e8af50e9612f465285df047e092c08092691655002e5758b390eea173c005824c801f32a4590400b95d61ba41d985ad186e1dd466f8af71aea002c6db80b701fe0bbc4e989d1001e24da177c8211e161a0c208863307a6198c831400f8dd2) (ReplayFast.packedGroup 6 0x2e6409781691086138413f8283169e2ce457b837301260c1c0d38775017209243c38e3b03d603d41e683271bee20941ed83e113a215e48408667018d0c9e34186870cce18bc77685cc84932e6409781691086138413f81d516720dcc0498307034e2c8457b843f0eea02e431e8b970492012a18ac41d083e186a025cb4f16420c2c61b8373162206a4025428389c22d3c0ea8b99025e05a44218b3906e6024c18381a7164202e457b830b186e10fc3ba883b04fe0cac58385f5162206a418a863d172e012e106893712ea24942d185a50e12084c1938217050637dc299804b083a107c78e8484862b2c443ba83730f0e38ec0f583cd062a2a7c65f432b8c9a349c4e289751b4a16c42dc87e106561c220eacb99109a2e6441d81d48557161c58841d586e62e64097816901260c1c0d38b21087e0754124c73504031fdc57541d584fe0dcc5cc812f02d2024c05c8af7060e069c5a78b21087e122c4218b39186e2c440d481d512d2259c4b288a918f6313496b8f8b1c5a32fc35e822b06a6121425d85de83ab06a41b98b99025e05a40498307034e2d3c59081d503b2139c36641d5973205a4049843f025e210c57b8373060e069c5908b39169e02e4185827f035207542718b110906122c61b877502621f642088df7197e25dc68283e707d2274c18a810f021a090c10f8e3b116e144c31e8e9f04920fb20eac1a9162209fc1b98b99025e05a404980b9060e069c590884316721dd41ed880d1bee27141a988a90377138c2ef41a780aa4114166828282d302e46d6820115ed051e087810d00b9039e630897318f6254c7c5880d202638b42d1806b064e24642488708818f05bc81181ab01ce149409d40938f06051c09780b9018e0de452f8b151b5a0aac3ba8b9906e636ec1838795198a2c4c0f5809306da05a40d38461109a0a1c1ed8afd082e37dc3fb83de834f07ac08b8a5f162a104454681bb24d61fdc60e84b309ae2c144bb85e702a2069c5dd41bb83a207340ea815101a6069c814863282d3031c6d6812f05562e6405c837914be051c58a8dbb022e0dcc04987f7109a1832049ccc503d61e5458981170f2e0c1c52f8b150eea025407a8b09012617d4582857113a231ec840880d0cce0f6c2e587d9108e439c0b4926a8127331407a81eb02a2444451387d90e16074404984d4828f031c6d681bb06da051c5ce8630828f06ec1b680b9018e0de46d6812f17320dcc7088a5f162a1e545898cc501ea0c1c3ba84791ace199c2e585c70e16128426a828304ae051c1bbc16d01a106ee05c80c706f22e640dd80c701720de452f8b1506e62e646d68411082e2bf4143ccc503d60fcc3ec40218bf2015434a86a902ae006401081a5219d06ee52f8b150eea1e545898c550c9a3842063c2ab0dea02e40978b9906e62bdc185837715ae17a413f83070f2a33143cb8783167207ac1e6863d03022b5c61b877504da1134546857901120f84632909911fe27446fb89c503760a1c146828b1046326c47183ed090a1d6c44788c3126e088439680c713f511360f583070eea118442683db07e61f4c4068df70af226fc34181a911fe31342268285104600647e980a68ea705a431946a9823e1a562fc89c08bd320ec5cc444d83ce365408f82cf2552075a155c77517321e5466287970f0620ec155844d0b5721345a7444d973202e41bc8e10855709fc31e812f17320c1c05080b9055636b41bc8b13089a1fdc54b857f88f218c2226cb9903d609fc050809f01720dcc582857113a231ec405880d1a4e18e41ed836d108e1184226908102dd15c665f8cd508222bf4831846088f31ce458642ab86e62bdc59c830b06ee2b5c0f582ab079a0c5435687f715d6029c78586e918aa27445f386390112141c052816f0af10f36208841708c2418c2bc43158d8606a458888251bee27441ed832907c231ec601857910162c1c0b78639108d0aae3438d67014e174415540b9973215fc09785ab17320c1c05c85e90d861a5418a87a50fbe0f345938e7d0d2a04bc2d58b99060e0c543d287df0ae215cc2c6809f0bd21b0c05c8d9b0b0618c4595856d165a36b44fa8afb06e61fdc39889030e1a1c3c346847f04ee07ac4418853163a16ec2df862f029a347c0808478862b1a5405c8631165617a42b68b2d025e16ac5cc830715f60dcc35483150822208c4e889d7011225ac39c8b17164e2a342148d570fee1f7c97089030b0615cc5fa8d1f0c7218ba354cb2b1b5a2e640f381d90d2a02e431885e90d8615b440e85ab025e1aa48b687518032355c0288b9b1286165a354c6950bd21b0c0978b99060e0f3459387bf0fee1f7c481905f0b0630521e6c0b9079a18c234bc5230ed50c56596830715f6118434b83db0d8620846b489d12382022418a8b168d2f1b0c595905f0fee45b234acb2b017218c439c8b270d2a1fdc481469597322cac6d685ab0ada17a434b89bf189a33140f5812f060e0dcc6968cbf0d2a35f234bc7750d862cb45398a6c8d2b2e6459585ab0ada17a466287830c7a1e9c59387ad0f5606043ba8b2d15f60e141ed83f3101a2c5c4e289bf139222a4626896b1c461784240889b0fee02e43188b2b0bd21b0c57d83851206417c36684e51e2917a659585e915f519f620286778a4618a6351862e8b5702e43189353165515fe41d8b2e8aef26b462686870c7e)))) (q (q (ReplayFast.packedGroup 6 0x2c440dd80b88097028c5908147023e13840d482190c4609fc588809302d204c405c812f17320b4c31e804b15d6029c0ddc4bd1aaa22a44bd82490bbd012e0058b4f16220c1c57b830b10861f7c59c858318c22c1c0258a8f03ba0bea025cb11169e30dc10681a9164222a4025848b03760d4c0878cbf1bee275c1f383e912d60992169c093025e0fd45cc41478146047c27081a90432188c13f80b915ee0c2c0498169025e2e640a387e1022e0bc402f8aeb24f639c43b68b42828f051c27082190c462e640518b210fc2047c0d48b4f04fe2c4457b8c3701721e9441089d313a222a463d8cf90bb612dc575810d0f6a18f440386f11de2007471688c6828f028c5cc8093025e210c59c84e1060e1f7c6cd843d06da2c843f0811f03522d3c10c862304fe2c4457b8c3701721dac31e86f10dde083445485db0c12051c317813b05a615cc2be443d8146024c0978b99087e2e5c5ac83f5a5c21daa1b6c6390fc2028c2708b4f0432188c13f811f162204bc5cc809302d204c405c870d0e1e282c23f823100f6210c3338b3906da0d564448a1284930d5439342199732028c403811f173202e40518af702d204c441d827f07ea13845a7863f16221a4c2d08c37049222a427e843d13a2275c63d8951043242044b58e2d18de17f43be8eae87eb028c5cc816901722bdc185811f107609fc58885a1026224dc426824993a62c443498b4f0c7e3894274411f973220ec5cc884d01460dcc5cc812f02d2024c226824904fe0c1c57b80b9023e0fd2234c5250ed50fd6183890086a310a46ca411f90862d3c59c87a522fa1ee422e81e7023e15e4546846107b60d440eb81750c7e1a1c5c74351969e2ce434186b10c7e2e3a124c7f704fe028c05c8af7014e09242bc845d1732028c403424981462e64403827f0146029c5758b99001618f42268b2115ee024c0b48131017204bc2d58735151e0ecc37485cf061630dc6b3835113a6274449b8c7b13163bc4716801d1016349c3af82d70586092477d88d907ea2f221a8cd670dd2389468688231bde0d4420e8683090a0fb449488b30492202c4e388e70eba31ec686896712f2329427284b90d9e4a8c034850e849318e43268249160d11360978b99060e028c57b809302d202e41b9811705e2017c2268a9715261f7c93d8253258220ec42185450b2609fc59c802120061db4053845d07a215e222ec0891b0900868358b9d00f607ac010444d83ce1aa21f5d27b24dd006e20f851d1df204ec31781cf00350de614e912b151a18ac8e443278a462a32141c7bd1eb6144a0eac249253a18ba0e8c5230d6e19f208dc017155e1dac29185250a3a2a3400c90631441028e27081d501720de40e88afd0ada0fac08d83db025e297c049816917320dcc1838283151a36546ab80190ea2096c7e980a309a90a0e09783eb17320c1c08d83db012605a41b987bf0fbe1634141846103d601ec47083268507024c0978b99060e0fac3df87df0b1a160c0ea92e101720de42708283160a2c240e88afd14be2c542b68b13082232fc4eb832712d62fd468f868d0c7211ea20fc7c90d2d0a0e3fb83ea8307060c3b541d5825e0fac0498169022e2e620e8c3eb173202e40b4813106f204bc52f8b150ada2c4c0e8836d109a024c08b86310fee2c243268417160a2d8c500888909c634fa08bc117013e15120e8c0b9025e0de452f83b30ada0fac08d83db012605a45cc837303a210fc14181d483a30c1c426894300da35d4386868d1b6e07ac07a8461221a1d440e887250b7605421f5c0b906f22c3408d83db012605a40978b9906e60c1c39c87330c6210fc02a82f120d62a5c86787df03d6426a1e6c3a513260fb43268d27057a0fac3c08f110bc24122195c76b2672060e28e807a8237046c3d28183025e02e41bc8a5f162a024c0b48b9906e60c9c6ba8db701d611a4586806d11c241f4386870f161212a403d83070fbe4b840f58e7d1cde15cc3fb8731160a09dc2b88157029a274c2dd81011152373c317432781720de40498169025e2e6421f873f0e660c1c3ef8631161a163c08b411b89c2060c09780b906f2024c0b48b990ada2c4c08d8c7b101e18e449183271aea36dc07585cb19c211a42548b0d11c201ec38781eb02da18cc09d884712de3a6c83180b5078d0c9e05c837902d204bc5cc843f0e7e1ccc3188b0d050701543018987022d09266ba8db705e5046e05c8379161204bc52f8b15012605a44e88be910422bf41ef8687049235d46db811b01fe03ac068424981720de421f87331ded077e62691071b8a12120c1c36d025e02e41bc8a5f162a024c0b4813117320dcc1838283109a2c244218b130c9a203c4df89c9189a25ac75980c707be060c57e81df08c236540ec86cf0b061f7c1788d570afd077e09780b906f22e640498169151a10a42a282490c61060e40789bf189a38944e4896b1886105c1898ced1b920f043d282db0fbe0fb42c188b30d9e060c0ef428381720de4141856d16250a0e1b680b906f21384584812f14be2c545cc8307012605a41b9864d101e26fc4e48c4d12d6031c1ef82830c621fdc54b80a108ba0082141c0b906f2092639c8ef6818f20846a086c68127031c0978b9902d2024c21f8373060e069c0eac73f0c61031e2f484e1169e07545cc88431672024c57b843f0eea031c195836c818f) (q (ReplayFast.packedGroup 6 0x7865a98733029b1fdc5aa41418076210404881410692137c40089af135a3134031814d15fe11e41c78b5316a20b845988b4d061a106c4d585a11dba254c24086e1123e225a0a6c03b1082024440089af196205044d68c4d0cca068c57f8c41029a209452b8b530ff22d54370878510360f6c6658b31169a0c3435592611b664c342d282170a6506ce2928248829b21040d18d610ff2295a0a0cb5d155a00ec420809118ba05342058687069206cc2f8803b10421e940fd81e109d205020fdc7f71ac106ce0a6803b108202441a484df0c6a20044d68c4d08f20e3c5a8840707fa0db427481410f0a206c83083ff0946164c0fd81b30b950ff640089ad00c631344d7895107660ff45a682e1103e018c62689510b4238640e08c930902247c0068ffd0e2e1c8c86187ef1f0e2272006c00d08da1f721fec2e1103e2c1458793050f560ff2203c8410076024440089ad189a11e41c782e1103e018c4d7895107660d2426f8aff147e2d4c5a685a11c3207047c38c93011e266c237874d080e1eca237ccf116ae0ff62d0846f001a0ff2203c6e111390ff628687dc829b0d2401d8665080e13a41fe85f119ea05342e343fd90820d2401d809107fa20044d68c4d1a761382274c6031752171c83080f509d1138620386650076138483083ff09462ea42e58e9d187a2ac2270c66509d213560b783d2880f19943c284071035102e4208b50880f0d8483043fd8cca00ec341863302de13a41fe906109462a021dfcba30e7e2d921b6c665108200ec0488c5d071e1e940f043618a3a04ec049c09302ea45f213ac2570e6109860b784390b96170c07a86128367206c1ff90611d3a16fc7b88905215a145c00c81a5886e075a0a0c5c71d3a06cc0d283fd187a05020d9d277204601d40a0414d9d3a10e2082c1a5033610e42e540618c6610e4369403b80763e743398aad00c210f420582fa80c320c401d8f9d0ce6102c1fd8aad029a21041b689bb00c227f45a98b5d158a2d445988b4d034620047e5841b083216844d789ad21ae324c4a88063090a26ac511810500021bfc23688c1077e1892030c84100763e741b689bb0946018433983fb155a05342e58bbb0a3a1fe45ae8b5702ff2d445a68b550d362002064cb1916a220046a2928880c320c401d83fb1f3a2ab40a6884106da26ec40089ad189a2d740d18a56807703241b0803b01ee01841a38ea1155a06cc40a83c72095032655681b3080e03243fc8dbf254e412a064c1b3080e36fc26a81b30cde199455680c90fe604ae0bf806316a24a2458c40c9807606cc40a89cd012e101c332866f155a053409587f70192451c9b38ba325ee2eda0d9c03b0f0a206a01dc83100750686130876282ff26b49aa403b86da2ab40a6817f036621041b0904f03423a8413a866509c200ec1138c5d08f11386208900b228d09d60bf926506d905fe1b6817f034209d46df84e10ff61352270c2751b7e199431c836d02fe21040d08aad029a3fbc95e8b5d100213845ab8b530dc626bc4d689b712a231344b58479071e2d3440f85a1018e187c46083bf167509d60bf836d114209d21c7cfdb10421a1c5c3427586da05fc0d08aad1ff609d41a1838f24a909d62e385cb09da0d1c1a183b104ea1cc43fe443982763a6c319417f88720db4556814d02fe13f43328dbf0b8216f4953805716ba20044d68063169a140470c44e1935e26b44a88c4d169a07fe2d084790d2607fa0bfcaad26aa21044d68c4d09fa1994270914702fd138627e86650b7a19cc1b6842b012e13843fe44fd81f213a63cd881a89cf12ec36344e19fd609242c7852a82ff11e45ae412b8cde199431a8dbf0cea13840fd8407019204ac222817f03ad13868be8a6b1f1e148414b801889ab0d1c1148347045e286a25dc6850d0e2e4a25ccb2f096f00d45c9448b8d0e3582241c51f0c5111e66398a2b170d11363998ba4887b03dc23c440b9f3a0fec3cf84a90816172a1b8c3cf00f506863ca8ca881931e144e688191b7e491c5b680c91435053621e8aad029a1f343fc817d8f8a4d8a0a6c44d0ce6210403b843d06e6446407b8a650366427424182250b96151c24e921501a206840a6827706e21fd488a903702fa1ae43174483889a19cc07b8479155a2984249447989461712226caad087a0dcc7ce81b306860d0407c807b045e1f3221fc519012d10f605482d30d820db66a3834886a31edc5924349955a0bee4d28b5285a746e455641c1838240f213fc07b1b7e171c0d2881a831730dc240818b123e1c9c39e84c284cb1f941df861e849312649c942198a4618ba0eec02314de309403b852683771d8c3af87ab0a1d05a68348096828f4b745dd8348825f14743b8411f8c86268205cca3b17d5028e24e8307109a1f7c3fb85930a9e2dfa049c16f08d229bc07f404b8146047c27081a9169e0864311827f025e2e641838af7012605a405c83730096015408b82f100be2a5c3ef82531086160c2c98b39028e269c0534147904211744eb857912d6418c36681d9219d012e0a380a3023e13840d482190c4609fc58880b91642012c3d281dd0f6a06ec57541dd80961e94051811f09c206a410c862304fe04bc5cc830715ee05a405c800b03ba2bac6ab882113a231ec4218b3908ba20342bc83db06a1077610c862304fe028c02587a51642051c08f84e10352) (ReplayFast.packedGroup 6 0xcca084c3b102bd032e5bd873b15cd01268dd8c2d10b900ee31d85b10b661a144d58a23195e334c616928b0989001e556800716b9005e31d8066800f00ec0038841002e012404888010e9a2d445a58a0d00cd01265568b5d0092005c01d87850e9a21040038b4b16a22834033880105162d4c1ad870d14b241542a9839080cf1a1c2cd89af135a26dc5268c5712a23134401896b015a16c430e86bd1e2e119c4244049955a0124025803b0196005c420800700ce2e0c5d6859b100218ec4d78c57156616c2033c0490096005c01d874d1082001c4fe8b4b16a2283458c8aff0b361a1c75b8801061631444d789ad149a254c0bf88030dda1bac2af4049955a2d7406580171082001c0848b4b16a22834598859b00ce0fec4d780491359042601d80cb07660d6a065c0170076210400381090196296c5ae8b4b0b362d445a98b190d0e053437c8e5682132ab45ae804b0e9a2a4440089ad16962d4c5a8859b0e6618ec526880281972ab45988b5d00761e1482a80171082001c0658373081219e42a480f126c5032e01d878520aa18e41fd8017108207844008c5d135e2d344a881fe802f00ec4208007002e032c0c2835b02121b1416541098ff606143c28db725f64c2c3868e5d25ba08c424d868d0a4619ac0b6881b021242dc94986b8859700ec06581851661032e55680070076005c065835b0f0a21040488b310d8a36dc97d930b0e1a3974118849b0d1a05b4084868316ba314458c41d7881a014405a4017802e2ab2065c03b0f0a075c01d878501260b2c06590d31939032e83083d5053a032c40d42cb8f0a024c83082150211005e00b8b5305171fe49b341858f0a024c0c281d78cd20d820c2c90520c20f4c1eb8437053a006403d85230cd611ea084c52b0c66032e335807a802f2d749b180071082032c048880100761d3438b8017228e1fdc165401780761e143da876b0a3a11a40498017155e0cac83083d3193a19ac17940cba6c600ec3c288410f6a107c7da84690eda14747ce92390cd6189c315836d06560a6c1608297088a0d1c00c80e9019628b40eb403b80762ab2056c64b0bd900ee5ae80ad007604243ca8841000e2d2c2cd840b0d0e18ec0c2880101222d5c3fc848b16aa274c738873b1b4a36844cc8ae2830b166c4d78c571b1d05fe2cd8c57030902b601d81090f2a210400380ad16ba451c5a5870d08fe2d440a6c59b18e618ec6a440ad8076042403389af18ae001c5a5859b02121e5442080070e1a11fc50685b080cf1e54420880126aa0dcc04882d320ea20bc2a986b280772d5c01d817f0dd20e6a01dc03b02fe1ba40a6403b96ba05fc05681090f2a2104386847f0076019c40093550122205c1694067a28e1f8c3f08795108226bc4d68c5711f631342d8844714ae18e43ad917b10360f6c1e0403b8fc21e54420803b012220044d78c5719622bfc3f087951d9e1c34109847f1f2216c41ed806680770fec82a8bd10c7219ac334803b19ed05fe0bf8b5c807700ec03d417f85161fec14588410ff20b44048817e85a3042414587f916aa1ce45a48c5313610a2e5ae80ad02121e54420828b069a0d4c0488801135a31345aa90ed0f4e0b448a3435382120a2c3ca8b550e76323457142d185a226c21a6c1a316322d345aa8d610b320f2c4e989d112a60d3c706428b815a042414587f716322d3445f8afe85171e54386847f191a1fdc42082d3100226b462681a314ae2d344c1905482132ab40848b5c835f12fc3b9851305161ea44958d148213210400385450a8e04244fe8b4b16a22d5c5a98a0d0b361ccc39f86e316aa20041b98091069a31cc4e989d113ae285c6d2893712a2262c4b585b107fe305c7b9861d0d8e1b2438083fb0a1616240d78b31125e01cc2c0434d90021fe458c8353069a1fdc5428b4c830b25442d981851ee504262a385451082001c4d789ad136e315c4a88c4d12d61af45a58b5116ae2d4c506810915121b1c52685608a8f151c9b1456d974e37bc5d245478ff22d4c5ab86e31082001c5a58545163215b41a4874126aa200457187f706e6024402a8b4d26f234e42cc85471cae2cc22b6cb1910822d440038b4b13fa26b46268e2508de3b322a3d07507f64764334867b068515162a2936286af20141ab45458fee21040d1452b8cd215ba293ca3f13e114866478a088a2f385458542cb99f6012c4d68c4d17e2111c64d8b4b169a0b2c58c450196fa1b8c5bc44fd82ea1a9431944ed8d263142274c599104640fc45f8a3689c327dc43185dc88df1664002442f920a0062215c6a50031101e0b6863287ff166c74b43fd885e043e34e810f1ec10db63c88182854b0a9451042cb85d2389c13fc8270f65066e75588648283191495d40ad800e2d2a033c639103500ee11a89ea800f2ab4418803b108202440a08aff16ba02b4598830d00ce066c5a484a700da001c44988df03460f6c4008cab1b8d066e420803b16ba02b45a88091100226b4626806303361a1c52b87f916aa3ee446d419b815a05040cd937a815b05043ca80ad19522d22056c0ad26f5059e1878166815b05043ca8d751d9e250c036803b0ff2418440d8dbf0856238416382c10fee25c40568ce7074249aa0cdc7951aea3b3c4a1806d0cca206c9b582cb020a066c13f83c70f6a18cc2f181270e6107ee2ba8526828320c45ae8aad0282))) (q (q (ReplayFast.packedGroup 6 0x2bac1748ee7005e012c1a58b0715ee2a3c09e81f18ff6012a09ec0070dc22ce45a7864d186e06a4588859910663b6c98788250d7a13e4446409380a600be0158aad107600ac0178b21151e2ecc174802b1dce2c1c01787cf15ee1fe459587f7000e2ce45a7864d162207c42cc8354805f00ac1748b071076001c0498aeb09be2ce45a7864d15ee2a3c39b8af5060e00bc595813d15ae0bc40d3805500be0ea454b8a930fbe41141f582532582400c2c192a103b21b3c3b68abb12cd04f60038b390616161c7738a8f0dc22d3c3268c3701be04f4379859f0b3a0f9c26288eb12ce274441f8eb3100a0d7c20e805d0d7e31644f7402f800e2ce45478b4f01262bac773873715ea1b84326802f0ff62c442cc8c610e024b22017c007072a0c1c59c864d15ee2a3c3f2830d061e0c442bc821b249a16c498c8ad7005e0154158904484370d2c49f8da5147a2714305880f0b02202a049c83b15ee024c57a87f91656045c56b87f703e3001c59c8b4f0c9a06a46028b10822f1fe40d381168127001c59c8b4f0c9a2a3c10d87f916560c2c2c38c9507ce1fdc003830b1dce2ce45a7864d186e06a4588859903e2222437e8e4d12ce274418a88248057024c5bc802b1319024e049804b00561fe44254093800e0ba4015846f142a2ed474c8ba316162d9c4008e85135e26b44db8b53167a315c63d92ed189a2fc44b5860b101e202c3a6802507b60f9c3ba88b9176e12248248a4d1d66019c2dc809301be423c2f08931164911be015846f10762692237c02b134a212c174802b100226bc63d89ff08de02241df873f0c9a3e7c5b88b330c16202c03384f088df001c015856e889b001c5d58bcb189a389451290bd08de2e42015c02b009611345bc87f911011136003802b00960ba4048844d176a3a645d18b0b0b761fe45d787fb0b8220ec5db45c197122e8c50a8f8503ee208438f871920f11136174802b012220ec015804b0ff21574198802b00961fec22645178e662b4a226c02b05d2145c048804b08ca0e143fc844d0b761ccc326830715a62e2c85d81a70b321bf44b389d1018d16ee3268321063e25146d045178a2e014e3fc804a805700ac5bc8b4b000e2e045818801135e022459a844f0e822b9a015c00705d216ec0158a15176a3a645d18e8510022cf44d789ad136e315c63d92ed189a25ac5a9880f0c16202c1ed83e70e9a20ec3ba88b90a7a2edc82b85412092347c5268eb3171216e404987f701be423c5d785e1091a2c92015c05326ce0ba40298801135e32c463d8c570b7617047c587f70b8a00ac95545c5800e20044d78c570fee31ec81c8f8b061e0c4401791748b83001c5ad805385d216ec26f80530b8a188c0128d590aba013c08f85c10ab917160038801135e26b44db8c5718f632c4626896b0aba3e2c81c85c122d61ccc5d2915b177e28cc8098a4d1d663f044ed80df116e1b3a2e0c007100226bc63d90391f16315c3f2830f062200bc399915b0b61157600387331779014e41d82e90b7620044d78c5718f632c42e0805301123e2c01587f70ab900ae3f086e7005515760038c7b2076254c8c98b370b36202c30584f18eea11c63da811a80a717041748801135e32c48b587170b76137c3fb800717562f2c40089ad00c631344d790bd22462e44038855d0d7a3e1c4a98005220e40fc238800109e100ae3728053005517061748801135e31ec62b85bb0fca0c2c18783110b7a3e2c81c802f0b621fe48e045bd800e1fe459645bb961220040038b1314be2c5414f8b050fee145a0d3c3070752069a174c2e9074d161e1f4865701c21bca2c0c77507b6024c847444982de38ec04942e99db20ba439991dc85d30e9c41c92270fee36c40a28f6d0ff20ba45db8b89164a415c45f810f100226bc4d68c5718f632c46268bf1220e24746b7893124d90ba63fc8f6d1b6205142938801135e26b462b8c7b17e2018c7c590390b022e4c7018b2f00a60c2c45f82e90891160640089af18f640e47c589ad109a15f22bfc801135a018c626903f033115f65a6806317e231342cc9057220e40fc115848512622c622bac8010a4e22bc4d74573800e09620a2c84d028915c639f8ac68adf1cfc5b7455f90c61d8a2a9c00716b5151e1838cea8917122c5db4545971a2ca4345800481771a1c40089ad189a20843d586bd18e626bc4a8863b0b3641c453c8f730c3a293454d80bb0a1a2352295d24b12ad142e5948c5116810e461c88b24898b0c2c06f8c571962197c19989ef05721c14383927f043d001e421800687830f04587413d81be0c2c49c87e71e9a316c64c886b0c96193c2da8ccd043a1e6401481030279122e5d18b2525e62cf2233c1391b0d11165d28f29174d102e2fd850488130e7c0f580f302ad0ffe250816c80d33acc36386c90ac201a42f0418f831e17821bcc3790a461ada1fdc45327390f2e08a847a87830e1456a439b95920e1458143919f0a31421b6c0bd17d10d765e4821886b7166c31d80ae800b16646268e2500090d4e5918aa7159d086610c863302ea00621a6d17b21e5041e0318c4d148e43ca059c62f0c66041c05942d3900226b40318bf118a2446c30c8b3685a312cc43e42cba40a007a0ffcb030b322c120f0c59b1c7d06160868dce82ff3cbc31740079062001a0afc24b0526222a0a6c24506ba254a015c02b0df6) (ReplayFast.packedGroup 6 0x2864115890911321f940b8884513c62ee4208842108920d8c0628113196604cc1e983db23b5000e34387bd00060f7c67e4253805616b408b820f161a118c2448c5e82a72a5c12981528913212c2f88c7b196212244a986f70df6202c199863901a6171a244c30b0ff62c9a231ca19174a42ec5c58801135e26b44db8c9f12e631ec6588c4d12d636748098f8b0d7a090c10f891708c61f843f285a310be085c001832f0e7e21442488eb310121c22231c063189a40fc8eb445f97920eaa148c24b05210c562088d1684b312fc0b3420f8e66213408b8b5483a7045c2ae41b3800e074a08bc1b3041e045c6838623004a20ec566420f9072045a0e9c9af12a60c2c23141b3800e4e2408b41b18ff22c7a0d0c6931ae5045e0d88bb709e6001c0d881b3175a28a45db8bcb0342137c0e9826d06ca1fe43fb8801009e2f145978b93135e26b44db8fd11bea1b8c1858c7b17e232641f383e91d56254c6d58b5d0b4a194408b8029043e2b6c543890709b60c8c790842305ba0b6444541d38362089a0d9d133036306cc5a9800703a606cc0d88259041e213a169c9af01122cc2107c2d3134a00ac32d84fd1aae083c2fd859503e61a8c00c825b05fa4d143fc83af050213bc36942d38056068488982d308be1fe43da914719f60c5434186a50d4637dc54a8018862b196c3178eed11bd0b4e10785fb0b2a1fe48a381f30d061a943518df700321dd483d804e83e7196c36f81f30c6509660d9855283a706cc5a981b3269105de3da876d0b2a1f7c0bb8d5a836706c40d0825903661fdc003884d17461fe45928bb5142a1c5c5c48f850722376440082d3135e26b44db8c9f1bea31ec6268bf100c64b5c4b5820d1b3a0f9c4058cbf126209fc32883150ad61a220d9c2590362068427c87f70ff221344008527135e26b44db8c7b011231345f8806312d63e2c169880b101a18e41f481b32026087c11581d30f6e3894498861b07da05c43478c9b104210442b58689166e2e3423887871c7611ec0b7848883a720044d78c7b01120b4c40683e90ff2149c115821f07b626dc4b58c99135a018c5f88c4d04da137c08b802903a63894498861b07da05c43478c9b104210442b58689166e2e3423884d51c75074e82f8ac1104a1af479087a08367213440089af18f60224169880d07b6202c31c8f8b135a2fc4626898b12e61fe4293802b0b5a2c8c5c3864925c614d429f83bf0ff22c8c1858b3b0056045c5678c0b021610442628363174e08fc3da84711c7637b40d9873102de03bc179932b03a60342169c801135a31343fc83070eea013c15c8d8d083e29fc59d8b3722f633ec58b85971a5a32fc08b82d289f3096442687f7000e1fe485e8801135a31345f8806310421e9409181170add048e0038b91165a2b6444f81231b8513163718c1f0e121d8c3d5840b842e0a6212cc007005606c40d085ad04b22ed4577884d0d8a2cf415c87450fee001c5d18bb5142a2e247c28dd9100237d44d789ad136e0f9c1f48c7b19623134031896b10161af4328840b043e0b5c42f85a5112a175c0728851196615ac09985de8817018c626903f192649b215cc77508e2013a12cc7f7109a1b140d881a10e2e00ac2d6857304b21cfc40089af18f6203440581951f1626dc4b589ad00c631344b9874113da2ba457682b92026087c48d83230e121f843728ffc8647085c37d832310be254a15cc1950a7e1924121868b122e30b419b42598eea013c3da811b0e822b820d8c25916a6001c0d88259176e2ed4183884d17461a1c1ef880084b3001c0d882b917960d940279133000e2f2c12c8bac8573200415c81a1135e26b420587f718f63e2c1048063189a13e440589fd169a191c26285a11fb628ac0e08a0e89f31ddc26244f19692086c5a644c58e2e11be1aa8b4c88170ae40d8884d0e7e1fdc18387f9135a018c626838f08f2207c1ef8353022e2d921efc9b712d626b462689af18f637f431f8775018d0d560318c4d0b421a4c7ed8c93207e1af413f42b98aa6200400381b1135a018c39f8b6f109a0ae2174ca2100310ae60038bab0ff22cb408b8ad9006a1fdc5c841b183622edc15c8b53000e2ed4426825917450b860318c4d0b420ba40e08a2a8573001c5da8717009e1d343fb8ed9000e2e2434985a1176a2e8c31f8801149a200c4d641b1836215cc3a0922f15da09666838dfc83634d2400382590e821bdc3be89ed0fee213457481b115d9050e0a18c728447165420541a185c21fe458a835503422bfa107c5fb0b2a01541118505094645fc03d41a1800e2bec5858b130e7e11bc5ef80071602045c55f8b130e2e213458486510ca620046fa89af135a25cc4c58c4d00c638940d0874d0fee2c141ef8dc31bb21af42b5827e83432c2c4f8802b0b5a2c3c10784c500e6244c10f82b9056a068438444c597d21d7c15a885488df11bc63644898ece47221aacaff000e2c4c2448bdf000e0d52244c007161627c4589877d109a2c2437b87f7160a06c60d8880088df001c5f88c4d15f62c2c58987170eea013c3bb87b502362bf467d83eb882e00c455042e185c22c2a1aac84d12450bc6151835c85d3313410d80731fb50b863a08adc8437018c62685a114563f6c81f860905c209fa0a6c59b029904f64d7802f81be22ba015c02b155a20ec01740938e6a2c82017c0930056)) (q (ReplayFast.packedGroup 6 0x290a05fc65b09fa112433b842e811710941e84001800605e4000848880533e2c8098e2d0455000600180bf162206a47738b4f15ee2a3c1388c37005616b40008717052615e418b825316862e5c01489d313a225d447188a918f617a47c590131c5a01ac16b821f1232225419187090ff22cac18589531d560ccc933849109c6370a014c003005609c45a78ee7017e06a45888af700021c5c1498579062e094c5cb8b43151e30dc2d686bd10421eac01489c5138e25d447188e70ff22cac1858dc5126e174410e8481074a023c2d185a5111e24b446c8513042e27bc384832f1fce0f9c1f4876324ce3e4c82c40299dce06a4410802b04e22d3c5888717052615e457b831704a62d0c61b81191b8a2e7c5954001962206a47738b4f151e09c461b85ad15d61b8439a8001030e2d0c05393051a66274c4e886510ca625d463d898b0bd23e2c60f821f00d60c8c48c8c90800300042bc873715ea1cd43708b1103523b9c5a78271186e16b4141877f0efa1c0c0ed89d313a2275c47188ed18f625444b58e2d05ae00a444a808b16560c2c4a983330b42499c96381a6811730dc10f88ab0af22c8458881a9169e09c4266820f15ae18fc04580d502c2333a0edc825082208040d38e2d07d2194c2d089bf04fa3252000c73715ea1cd45908b1103523b9c5a78271186e0c3404481db129627445958d0d104a1af441084cd10b21c7c56b89c50bbe4c344718001042e30ba129c74d04a626fc62688250822069c31f85a1092d0c5e38b8a8f04e230dc3ba81870eee0ae43da863f0b421dac283861d12ae254449e88a913a2272435e88211c5a08844cb8edd0f650a4e7738af704e200e418b42838766094c4df8c4d104a10440d3863f0b422f7413ec30b1479094e4058dfd0c72045a100c77d0efe087c3bb83b31a1a1af41f681b5034e35b412940bf800600ac54780bf040108760398e1307d9040e71281191042208c34783c2817f3b9c5a78af704e216b438b86e10e6a1cdc5908af501ca02fc0c38b43014e09f46b383b3020627144e389bf12ea239c626932d183e34346f78f0b18561a44384821d0815040e1d985cf04e230dc7c590131c5a0b0c035822b11b2248408189d313a225ec4c5932d183e3e4c652856308da130a081cd0d1bde3c2c34887fb090a107459540bf95ae1b8457b8271186e1d3405f827d0766044c6fe8d67210227143d787b10e4223ac4e888e30ff62cac185803106c6120424281030506234c10b8887065e0ad4149427d95ee09c42bc827d03b70224475845d0e42361a0afc271007209f205fc74d0e6a09c461b8703017e15e4089815f138a26fc4718c4d1f62094a0afc68704e218fc61b80bf0efa1dfc3708e2d04420a3c12989d113ae25ac0ed808d0ff62cac185815f126d076e61b827113b6347a045c08b03b6276c365425384421a1c31f877d0efe343435e89db04a612144b29240851f25a44e98d0d0d7a0a3a05fc77d0efe022405f89d104423434711867f205a121224bc911121e200a003c007092d17f60038b9a8bf3001c49145ed800e29a22f4c0070c09179e0038f328bc7001c92f45dd800e3cb22ebc0071545173600391228b8b001c90f45c1800e46322c0c007252115be00391d48ad7001c55b455d800e42f229fc00721c914d600391808a23001c50f44f9800e456a279c007230901c6003807089ab001c7d044c5800e2f0a244c007109d118e0038b2c8843001c5de440f800e1a021efc007081d0c9e00387a2862b001c5da42d5800e2d12129c687189a2094488877d0efe18fc0358221125a121471281b904a628f2147c82513b6490c2424113834e112454686ad022508863bf8a52817f0f84186865301b61bca001c00316a620ec0018b53109a02fa08bc449034e0c9c09d40bf80062d4c003800317462ed45db8117175e2c2c50a802b017e3e145c488011bb226bc4d690c30f4e31ec4a88089189a2cf44128411034e16842fe41a7849e112484140bf800e000c5d18bb5176e045c8258307100202fc0a9c68707bd02fe0038003176e2ed408b8baf174600ac825936d01ca20044d68c4d1a1a2c2c4d78089167a2fc4568873b0b9e28540a980bf041e1f843f1871d164a20fc3c5836282a7001c5db8bb5175e26b46268d0d135e31ec716898b142a4ad45d8860b009e2084411801d1de21a4416a926c81cb17c418380550752017c26687c702a502fe003800317462ed408b8baf161600ac2d68c7b1962022459e824f0892083c8319023164a4cd44a980e5129238bc05f40e580be069c4d340bf800e2ed471689ad136e31345f8896b1a1a12340188485060249b444888c51df61944110880b199202fc072904902660c541e9420f849e11249014003800e045c10780030c461ccc5de8ba50c7e00943ce415f86161b8412182c30f7a236410b815e8007045c9b387330005094e2d3863f0a221882127c6630f0e0d820e9c63f147906ee34183aa82e311241e982eb151a2f24089c5230755000e0e98117177e317c62e802b0b5a045c1078b0d08c6094c3f280030ff62c9c61d8fc8800700ac2d68117041e2c3423185cf18f63e2c50c8ba5202638b416b82531962090c825830700063bec0448741043e249c468822b132e23244c5824f051e05c44868113100105c63f087770ec611cc0dd4113936e25ac4d68bf1167e) (ReplayFast.packedGroup 6 0x11240f28683011e18cc11bc3ab0a92418a0f2c821018e1e9431c82f10ed906464db896b135a31344da897d135e31ec62b85cf07660c1c0a98d270c9a215c3ba8a4d101e3acc06383db057a1a0c04787fb02322c3c57d8b0d0dd23c2c00e848d06ae21541d28ca50322248439c8d9f0b7104664d78c7b1a4e193440782bd135a31344db896b1d66293462b885713164bb48c18323018a1ba43d38f0b02273ca40818119111a167449382d91a29031642b864d11722ca42a09049091a16e406f85e0811f11241d5852308a90086001808f00422004062811316063bbc0a1c29f1609044e40089ad00c6313418684d308423d2c2ae8f59260e22d2062cb3505aa0a7c59b408f96120ee42698b3a8043000c010808f13e22c0c7778b0d15fa2c3c400864d146626bc4d68c9f0b5e20d43bc8c7b189a1a3c788867f1e15023e04784d30842131440089ad189a3c2c3fd8510811f2cd429a82d513f22cfc5a08801149a1ba44d789b5135a21bc62b8c7b12fa31343478119101e3c2c48d83ed23061ce416e8e4112a50086183800100061bd43a68783004227c45818eef161a2bf4400864d1466054c4d789ad136e293462b8c7b11f631345f8896b1e22203c686901f07b60f8c047830111722364458854120920a442d881d90fca167c8df8163082210b41e482852279008600087830e9a008418684d308423d6440089af135a005c47d8c4d17e23434711901f060222c43fd84630a2239cc5f4887503c9008600087830e9a2cd429a8801096a1c3c6db8017135e11fc1188c570b723be406f84ab0a46147456183a90041000e244800300022bdc06286c50af22bd45758b4f1dce09c408982370016029c6b3814303f908de57a81f58f0608f2089caf515d6000494a81fc818b12241368aeb169e3b9c61b82710dea044c1d980c51622069c5a1800b014e4c1437489d313a225ec63d898b1c5a007477881190ebe08ac46889811f26329425e874a834f069c3fe40c582260ecc5758b4f186e09c42d685cf252a1fec59581f506162d0c00580a70dd2359c11b89d313a223b449b8c7b131638b400e8ef102321d7c3ae806b11a211cc7c988bb018a0d8a11bcd670dd20c2c6868e251e16087420e8301023227144e388e3126e239c77d875f05320acc1f3832e823338b400e8118820726bc4d68c7b189a38b40814113860e2bac5a782710af202244e881131622057e9828d2d16861e9416b41138af209c404489d115d6044c5a180a71bde11744c841138f0612d46db8d750952057c34686830d0e199c20340038912000c08982ba8287082c3fe4113822620044d68c4d00061b14000921102860ee411b82008287000c3628113028601140008801242226b46268237100226b41bc83c396d21d145784379989a1cec579930515d108de3c18237022e093c1bc83958cce01ea0a1c003008a000400186c50226200490887fd0696050c105411380061f2c00182bb00061b14089833388420c5e39d8f5c8227000494a87c32422044c3fd8801135e26b418b8c7b189a28fc3ba8e2d064637d44058d0d06660f9c3288e25091a12b218bc00124221fec08986f5135e26b44db8c7b189a25ac51f83231a1a0ccc712848d07da263c18b8dfd18de347c6f8853d0f010cce39d8ade864738b45dc8b2702073bc400e8103043d0c5e000870d0e1e35d4254829313ba418c03d83d71dd203fa0a1c9ad189a1a1c31f81428227000494a81130f86000462e82378d0e1e0c6398821259e10443d29339147608dc53b83f307a5000e0018488840310842ae8def0989000e000830700062c545848201160a37643d28dbb05af1e0c65489008403000c1008b0c85232bec5868eef15fa33ec89084171b0e39cc3a68f3d052109f694a80008403000494a936e800700040018e93084208042ae8801135a31346f784c50f0632a403e420180061084000929500f905863c1890080fb1ce47a0400380061ff40b08001000601f40fa820121fa200425084a900fa0c1c16b8cc504fa0a4e0b7829285af418c1838db704fa03fc1eb82eb07a649ec1fd82a88527199c21c420182c2080487e420d900226bc6588c7b0e1a1c443ba8cc5042637f43338cc901a6172a100c16100020804001807d03ea0c1c106427d82a61f0a106c801135a31344d78cb118f6000438687110eea084c40586390b96034c74e8cc9164e2c8c59481530f4e0bba100c5f5040107d61838783096a36dc6ba84a9134e418c346816b133a0f4c02c8453050105860008003252a1ff208ccef1043d01f6183807d09a6366203ecdaf094e12d403e8a3f100226bc64f808916762d1c58b8b41041a2cda03ecb9d0be238f403e8119198a0f845228b3b168e2b0c03d8cfd02a6198a001c3070002134c00184250ff6069c0ed81f5094e41744008711136e08c464c8a8121ea05845d68bc51726131c105cca91cba33140b7920283eb076c0d387fb084a0e5418380590c260a048f38837041607d410084a90942418c346816b07a9080651390be83b710941ca82871b6e35d490a80eb01a21c340b584a90d19069e3c184b51b6e35d4254868d02d6480a0b0c9ad189a0d2c41286bd0ada29e40a9863917ee2ac2001c4d3000504667218f0f01a618e43794003967e2cec5a387391666129c25a921d1bb24a5459b40018002000c1d340d5a672))))) (q (q (q (ReplayFast.packedGroup 6 0x2f147018cf7101e202c3bc8325057a05744a941039002040c0a18b028207200409f87f90a4e046c5268102827f2df414f8b8c8207040c73c886e82374704081919a805b00840008003100226bc63d8027005a044c6fe87750fee049208cc63f136e25ac64c89ad189a327c343857710421af45268eb30e8e09fc43785ae822701b43fb8125198a199c130402d8002000c01086c500da2b843a28b32804f10344ee88f88043000c0168801135e26b462b8c7b17e2018c0108b830b8a2c541b2880f10164bb41f39183178a1de43fc8b2f0fee28a47018b931f9a2a6c0cd402180022004183815301b200843fc844f0a4e0a7c3fb8b8d0362040c5824021900226bc63d802115fa3c443fc8026804326bc6588c410ff2008206cc7b50f06046c0eb88f8805b0c1c000800312861a343fc8801135e26b463d8bf1005a2c541b28b2f01122d1c83180d91bfa1dd46ba8db701de09340b58411027e034206cc293041900b64008181000201b40a98667002e009c149816f0b8609842f28632804f20044d68c4d135e31ec293802115fa2bec5878e2317d220d400e8a0e804326bc0448b1702062d0200bc7b502c1000e000800300421b1400b8af71dce2ab45838b4f04e2193457a8aeb004e2d0c00580a70dd2349c62a89c5138e26fc6d2897b11ce313476f932d1a1a4c146f782d90d2222340c5830b1d59009e5a782710c9a15e461b86f5004e274c4e889d71b4a31ec976896b1a4e203c1ed83e70225009e2bc8783169e09c43268aeb0dea34340628b2b061638942c3802d004e2c440f181911a5900b62cd868710421af43d2876b0a0e00b430e852b0bc1009e224802707e6418c195851d0f76117a013c02701b10316686834b0522166c3438a3d104a1af44b2929b1119009e04782ff1791005e0138b5d004e2d440018021004e2d2c3628553002e2cc2013c0210576008402280210666000c01086c5019620040008a33004e1f2c4d78c7b0c9a203c1ed82bd053e315c42b89b712d626b462686f51c5a044c0628b8b0ff60c8a062c9af18ae31ec326880f230638b415e89ad189a26dc4b58eb3149a1bd40dd81191d7e03120ddc9af18f6193440783db18ae022c4ee81bb0b621fec39d8f4883771dd42f5414d8e762af2013c6c515c21cec9654021800600847738aad160e2d3c138864d15d62bdc0008027076605345a1800b014e1ba46938c551ace27144e389bf11ce31343af875d1a1a37bc16c85070d061a444468485075618bc185892902de15ac756807b0a5e143a0a6c307169e09c43268aeb186e1bd43c1804916560c2c0b3814d162206a40f181f71042064620887a503c9059e0b389d313a2369436b88ae82cf1a1c3268821018e1e943aa8966829b1e0c06c83db20c632541b082130e290366224808f20461ab45e489a7151a1eec17a40498f060c1c5a782710c9a30dc37a87fb162206a42cc808d13a6275c0fb8da5115225ac1878311142602b4024408d86960ecc0dd80c703a62592013cb4f04e219345758af7000215e45ba830d07c2022401389c5138e1bcc4e8821311ce03647118d0d11f22d0c05386e91be23c2c756826e8043000c00086f500422efc5c18e93175a28a42e28b151d0a200475b8b47135e26b44db8b5d18ae31ec4c592ed17e225ac2ee880f057a0f6c8c18113178a1ba410188611e52241c4938707029a167470187fb165e092c1af8d21037a108c04687a91b79044e3a688b90a7a150436385b10d06166c04740218042122200bc80100021bd45198aff135e31ec326880f07b60af44d68c4d136e25ac7598a4d18ae215c4c583b325da460c5aa829f169a005c5ab90ed0dd21e9c6f88112802f26dc4b589af18ae1d3400b88b9089214f42a090230d8e16e434180d301be0eac5628525225d01367ac808916690086001800100420ecc227804d100226bc4da89ad18ae31ec4be8c4d00c614840c88ba516120ee45c391612072415c88381f9047a2c8c1488ec7174e1ba47788f2909d2090c972816685231e0c0dd423d900226b40318c4d207e26bc63d90391962123445f8d6f033107e662b86431a0222ba0ddc425089207941ec87a50ed206ec41041918006013440089ad189a008422783b3060e000437a819103f2080414f815302322c120fcc801135e315c29089b712d626b40318c4d18f61d343c18017047a10847a5855d00e2118c65f86bd06b207e211ec64d101e031c1ed8683011d06460018021089e013440089af18ae14844db896b135a313463d8001084a0644100864d14660a7c40782bd160a2e2c5c683db07d200748df806b0e7207643ea4191884a26b4626874d0f06005c0f284490f4a480c410851d0375013662e80210006113c0c8804d174e3b1c50883b916122e942b68823100226bc4da8c7b12fa40e40218ef1043e1fec591830b091a3ca43ab82378e0e092c652404d889e064450883b916122e940008783100226b46268bf10ff62c8c185848d25c60134321859b0aea3c5c75b8442809b173c224804d082207943dd8bc906ba08dc04741e58892468c3b6876b065611a4151852307e60ba20c8c5cf060e000437a8801135e26d44d6897d189a2fc40c88c831dde108468681e5098a1ba46f78f0b0d221fec231830b1f920d5c4a983a5194a16744908739098507964db896b135a31343a68783002e) (q (ReplayFast.packedGroup 6 0x442082c5d31fb62fa459b40958bfe01b402d80950cb235d47748a7a81b303644d688011dce2b5c5889153165503666268bf114cd02fe7498b15150e22b45a340678fee014605f800b26ee002c013800300022bfc2a990a313fa019c5a540418aea2d2a017cc57005e277a01cc17f0e61009e05f80010082000c01c80d9004e1a940ba805109fa0eac32d812280a305d4352809f000221342ca84fd0cba19842028cc50756014402b8177047614a2028c303046229fc8c5402781b2355c02880270cb619842028cc502a6058400c402780a201646ab884d021a006408d87f9075e044c013813d02ba05bc08282ea827b18cc317816f0f25044e12d90fe821b1644351813d0c66250c0b7871300f501466ab8595028616546ab805100ae08ec72e80270e2601ec0b7847b022618ca028c06d1aae043400c8051268a1e0c66287970795043681286a30906095c17940d9909a036408686a502ea04fc27e83ab02471984091413f83d205d4352809f0b2a181c7ba8ba10dbe331432e84051f2a10dc09f8a7f0a520eaa086c0d91aae04340a98019023619842028cc502c30be436d87de8237355c00c87f9023621343fb813d02ba05bc23d8f2f0e6249ac0e483d882bb331436c82e505f20b8c1ef83d082a71644351813d02871c4c202413f85920afa09ec6330c5e05bc091c4ab2639046e6ab87f70236006412d805120ca3314797866108f5046e2c886a30236033c202411b83aa18cc0b78cc4821b355c06c884d0b2a181c7ba810d1cba1c4c013840500f62e8423d81138d4614a2086c6070b2a1fe42c28055099e141400c825b00a20bf43858b9481eb19543bc881081b3250c32d85ff012a171c3878f0101ea3eda020c041017f002c55640bb894a126c8319203011605bc8d280fe8083000c899804100162bfa020c0610766010400580bb017e2d542a98b4b13fa2d345ab859920ae200437487a71db626bc4da89ad207631ec4be8c4d00c60c3c18890391de213a410f8431194902fe0058b550016154c4008041001602ec5a587fb135a31346b089af18f640e45f889b512fa27f458c8b5721da0c2c49880431de23ca43ab8237043d02ee001800100c2002c05d80410aa62d2c40089af18f640e462b8521135a1e0c0e88fc700321a9422480bf0c66036420282b10af9036648280190d4a07a408e81a4817f26bc62b8b4d158a2acc46740bb8f06112435086330c721984202832b053a1e9421a83d907b61044826855280c3000c01c83a68083002c556800b16ba002c00180010072428c0208b5500bb1cec39c8ae48083196c40089ad189a010402e8cc502de18cc3418d6080bb196c6db8d7501fe0182020d0a30cb6008402080bf0ff9010632d87fb0bde1a8405940398016200457f82d30aa5008604a8db71e01005e662819f1cbd002e4268003891200e40108017160e166c5a78ee70d0e09c431f8af70006000405d80271686002c0208d271ace42044e5830f062226fc3d587ad13a2143402e8911104a06e47b940bb8042005c5838039169e3b9c57b8c3704e2000400183070ff22cac18580410f06059a020c59b0d0e09c45a1800b1ace047c3ac89ca802f008401c8001000612245a78ee70d0e09c431f8af7002e1b140138b430016359c84087ab0f5a259c4e888250fee2c442e88ef30616223200bc06d169e1a1c57b8271060e1fe4595830b0fee2c4400b8b43001617446b3403980422ab40108271169e00e4583864d1dce2bdc00080030082009c3fb800b162206a469385991b1227144df89c91b4a22a4626896b1426340481f86bd1d1201a2020c271169e2c1c3268af7186e000437a80d90016349c4e289c91b4a25ac3fc87f716562c441858a8a80730084556800100423b9c00180390d8a009c089857880730004036894315ee09c4183868d0ff2005c3338b2b0fee06a401c82610af100b614f8b4c804312240108003175a01040164071840638dc10f404194220ee4584804116ee019e321859b100204f467b404194222c24000871700da2d943fc8b2310020c2c4d789ad189a2fc4031893125c61fdc5c3821b0b42324c0c28eab15362352016c021175a28441dc8b090002000c0168b77100226bc4d68c7b189a2fc403190390082009c3fb8ba7170e4584778903f033224c43fc8b2280830ee440089af16ee31ec81c89ad17e2313450880d90ff22e9c3fb8b231de22e1c8b089310afd00b60108003000200b4362802702262cea016c00100da250c1dc8b09060e1a3400b8667100226bc0448b3b0fee0982010c0030042320c749802d0d0e01047ac863b1002019c4d680bb189a0ecc41287f90a2101060108e93005a1a1c000800300da3d0440089ad189a2fc40318c7310421e9402087451eb901062088943060e1a343fc851120c61fdc09183a9008100b60108eef1d26320c0008003005a3d6440089af135a3134031811b0d8a009c3fb84c51e9615742e68071220e32fc35e903f090222341858a9b021a3aac289411b900226b40318bf1189a26bc7ac8e931906036426285bd12620c2c3fb8f4b0b9a01c475581df02072a6c2c5402d80423a4c0018001100226b4626802d0d8a009c08982d4805b00040368943060e1a343fc80170cce118c3fb8f4b19aa098416a40218002000c0108027005a20044d78c7b0fee040c5c185c5162a) (ReplayFast.packedGroup 6 0x416584a7096a0f0498289d11316274c4bd86370042168401986670cc63314522807a80671ba4000837300960c1c0338f0f12da00cc25984f51bae1c9a019c4a719521dd4662875d211a03ba010d30513ae25ac4e8898b13a622a43748edb1ce2176c2ec903101860c6409b8cb5035d00765828b091c923bbc4f881ff0c1e0e6c32685af031222a498f8d2c801b4dbc58a873316162c245ce84df160a392477789f100020dcc0ff8b031db619342d7873b1b4a22a456e8a131a6e176c2ec8c2d0a72034c080871f19ca293a003c003000202441c280bf00422b2c5678adb15a60104345800100960e144f48f43001a0f0498289d313a222a463d80071c5a3bc400e8243006616841058599073500ce73882590bb1003626f868b00020e144f48f4308ca1bd4183804b0f0632a41cd85990b7619340fb86bd011a003431b4021817e1bd40008465070a000c048804b0206008402f90fd08ca0e141a580eb089e1f0c01985bb0c9a021450c8b8b16d242ec5dc888303ee138c6968d890e9e41e2042c08513a20362042c64d18ae31ec40783291a6e1ce45b0405f80020dcc025809108ca02fc0108003070a040c306805f0f060c1c212890122fa04740f3909302aa09dc387405f817e0084000804b000602441c2846502063e6a010c0010096000c048838508ca02fc081808500423a4c5df8bad1706178c7018bc50b761ba449b88c1138a24fc40783290b650086000804b0006024405f808508ca017c11f84df070a040c37a80210aba3d2c1dc84211eb2080429f84c50b9a274c4eb86e91ce236944bd896b0e4e0c3c1908311015a12fc42e85b480430004232804b2752024402f8255017e41ac0018085055208fc02a84df070a040c1838373004210942278287018e00bc4b389d102263b1c1c740c787a24be4831817506de03fa010c0bf0dea00041c28003004228645d28b8b16f642ec59f84f90b7607dc35e800c804300041c2802112f227440638a11170e2cec5d3916116ee3b6c1f086e91e1649844df90391de203d433f40c79a1a031c80f8e230902247c088868b260a466c0064111971a2dcc3748ca51bde15a498740c7966e4c145a040218042022459d917b1682431c2dd8e70810b119402f8255060e2a4c02a906b070a040c3c180c71d262efc5d68b830bc62e4c7018085017600bc25d894b12ce3aa445a84e7020212cc2c1843309fd02165c98e9304aa049c5a3808501124c3c25d894b0e3622d2063c78308ca0c1c549805500be41ac1c281030dea0444641855d1e960ee42108f590b9a031c1d980bb0c7603144e981f70fc6228a063cf5919060954183812705aa0214186863b03ee3f6c06387191cc2259a088c7830e9a137c1c2846502061bd41838383022228645d28b8b16f642ec2dd864d03ee1d2469680c70d7a25fc4b28995220e1eca088c465069604441d9844f0176190c017894b13a2031478b838f08f22e1c3d88a9d111900be62b8521005d02ee05d84b482231e0c232805f04aa0c1c549805520d6049c088830d0112259c4e88085071e044c23c87190e3e2e1c5bb881f20f1044e25d863f018d021609792dd00f6149490a808482231e0c37a89f9166e2cec8bd8b350a6a16ec0fb8cd912ce031a081c34b03b62e7402890fd01d700cc3e18d990112252c4b389d11c4603645c58b6921762ee469686bd0f56120444d8f1509ca2fd40c786cc81b31ce45b0930516d501465ce81db060e1e0c25a8d750e1e36dc254921501d608c434684d9054e4a4c8be876f00a102fe0008465070a0244025802b109613340054095828a0002033c255072501463c1917d0fbd010639c8ac6806701f4210400d811227444b38e5b036a01a2005c51715a1000e0f8800180822ab4001883900061fc4020800314be009400080331002002c3118f4b098a10842d086e90365002e40089af18f6188c37a800d14a208243fa877b0a4e2c64038830b00a216a42228f2900162e2a028c30b1d0e136c5f18a9a806701042a980410006297c31180510fea00ca030c63f16ed0146020827d26ed00ce5a5859b006501366628e4700f5010641d80028067190c4538574804f0cb4576400d974e28745c6863f0d0a168440089af193e31ec4a890811b3a31bc30e85371171002e34284c68007002c5ae800b155a002c03083b30222000c03380510e2e009c2a9800d02620102006c00d04e22bdc56b8b07162200cc595400d83c2013440085270d2626bc4d68951189a018c6498355207e28ac35e8dcf1c3200344468103090901360f08b111e962c145658b730c86229a010c04d1605000e033800100a21c5c0138003128601b40058111017e00841d6809501b20604614807b0ade044c160809d0895044e6ab806d12863314614807b1aea3ba4163871319ce16449358970812b01b402d809480430444005800100a201b44a180670e2e009c001868d030219c401080d996ba2ab42939355135e26b463d8aff0aa62d242788ef100e20b845a640bf8222002c000805100da019c01380030226016c1d680bf012b02544a18d57023502fe8a380bf15fe03643498b111e96134c59b411b8bfe214c0f68cc500f63ba438986db1e01044e0058111228e00044a18067004e000c3468671004202fc06c869316223d2c59b84d3160904463fc8050821b01b46ba870f09ae))) (q (ReplayFast.packedGroup 6 0x1fec0214051800214940a340218056017c0108051109a036206dc521140903660008cdf100226bc4d68c9f18ae31340318479071e105c40f80d901b6035c02e40db8002337c04881e102e645a442b802e81b32c8c4fa802e81af00041c68dcb26ad0146010805f109a00040158cdf00ba20044d68c4d17e2035c048808300a21cec3908d8715bd035e0008cdf00ba010c253808300a212d439d91ae818f030c000865b03de100c07c81ab0b9640bc1ff40c38a76000205fc559087e172a058c00101861102048c08d0c1e015c5f78001011a015c1c690730882432c924849b0a0a02c4048870c811b17cc000404380020e346e58cc5088212a43318ca916fd0086015804300be213401088008087000402f802b0dea337c02e884d0ff6002494a8801135e26b44db8c5718f631345f88c9912d6023487a8f09017e040406380451c4628cc326880f1d66035c02185410ec22b5409985b881af0f8c10f88b913ce0a22063c0010f0612d472e870f0936025411680ed06ed02fe73992d30e762c9a02ec05d078502365bd83f123a100860008cdf136e32644d68bf1193e173c3fd80210e8e0232010c9ad189a00842bb80bf16450316000822d205e447c059c0fd0c65008e3c680c50046185420780b2818b00043c680c5094a419c06140c580021e3c03d40c380f21e3428e8ef8817f26b45f88c4d135e105c1b64023800201e428e82ed1df22f24011906710fe18ba05ec00120e615ea05dc34100010256000919100f502463ed81c4811b00bc5918fcf1b0d00be014802e80bf00ac0008b3f0e76337c570403180020e7c2fa8f78805700ac5a9936700570104015803100be2edc59e884d0721017e198805f006200ac3998b3f164e2e2c5bd810f0626105c400903b135a1b8c552405f806200ac02f8733167e2c9c2768b8a80bf0004018802b00be196c8c38733167e2c9c5c58ad3011320045f9918880cf00042fd8a9880bf00c40158801135a31343998051a176038a018c02b00622edc5c4805116f2200414f884d174501460158031176e0144426802917121a4c50a8ba30c7e200464f85ae80a300041c68dcb006221340148a1500562e2459e8bb7175e2e8c7c28dd910021e943d787b1218626b464f8e3b189a36742d780030ca249b41588182806300ac0188733177e2e2c0288b7b10020a7c4268ba480a300041c68dcb1716412c42583070136164c03c852f032620045d290bb135e26b464f8dd91b3a31ec62687a51f12000c35e87df13c61e1c52440318e662cfa015c0410ff6173c02f86c300562ebc5db8b3d142a2c9440089af135a31345f88051082e0c4c6268bf10062291a015c33100be1b0c3fd802b0b9e1ccc50c8b3f16f620044d789ad18ae31ec0448f8900ce22ba044cb3f164e105c1898c4d17e2038c018cfc9193600c2042c02913ca18044ef405f80521fec0158801135e26b44db8c5718f631345f8896b00be2ebc5db8ba3167a2854592915716f23a6480f8e251a1a0c4c6c38e730f4e203c1e688050f15017e198802b0e66286402f403180621a7a033c59b0c86277c86b80d701b9017e40089b712d626b462689af18f6315c4dc8733167e2e945bd8f89146619347888e231d66404c115821f0e021c0c37b848510b216c441187e50e0e0b6c16f8884805700ac8254053800208bc112866d06e100ae000802b0bde3cdc425819300f2026c9b1405180421ccc78b8b2522ae0c4c20b8d87017a091407d402b8082412c3fd936300a2212c072848b00021ccc5df802b0fd10146000884b0136012e3318f6e8093000407b909d0cce198c3954041884200f63998314806700a45db8ba3005f18fc5f6402b8e6604645d24029863a0002010c41b0d31007e6fe880b0c862dda00ec8571409003658f829f1639001e27e86770031000e34e841b104900060008053000620e4000800701222ab2003c83b0007001c556884d0005001e04a800380060004025800704e22bdc7738aeb169e2c440d4801d15ae0e0457a8aad001a007c58380df0c9a34dc660893f0af2313402493051685007e1838aeb1dce09c400f8c7b131602242bc81a71686061c053880d265a0f6c8f5401f96222d3c77389d102bd003657b800115d6012c0158a8f0e6a2a3c37085ad155a30dc138801f0af200345a18187260a274463d80e7063e17a200fc6e1061a02241f0930d12ce27444128ccb0d56216448a89c5066e25d447189370b4a14cc10b8709066a036c110401d89120074001800703522c445758ee715ee00040258021164200a439e801e80532bac25e8b4f04e200a45a181871b120dac58381db0af100a625e8131169e09c40288b070b32193427b804914023b6c19480e10af2106c20c8a3880430074001800703522d3c5758ee715ee09c4000804b06e600843628579084a0a1c6548b070c9a00a45a180a7007a0c7c6b440298c9a02ec062802f13a1008626f86f502620d2c136838911ea25643a5401d800e2bac5478093155a2a3c01580010096133439b801e801b1b841a5820f050618fc2d081d30efa1dfc4df8e2d0052203c147831f126d001e0038b0d26de00040258003000e2c340068b150e662c2c0488abf160a2c247248eef13e2007425384b507824adc98289d313ae22a44b580210066288c1054033800202440258b09026e1b242fc820a8043) (q (ReplayFast.packedGroup 6 0x9d4525809704b6451409341138006124c000800300420e741838d8d20e6041c71d8789022601646348d39024e3084292823882274a0c00041078f6a0fd200dc00100361db42348ea121f203e443c809681b300043da809907e9033618983ea81672b0c58b81a1166d0226000839d20e60d04028822500e708bc11c401b80f2198c00d400380e620e40008089023a1dd401080cd000620044d78c7b101618e44d680ef1bea2c641ed80d907621fdc2eb8b5d020e1a0c0598342800704743ba80cd0112000c40089af18f649ca001c00100e6165404480ef019a0364010811d0fee181c0898775000633147ba81ed01e619846fa83db035640bc0b641138eea451c3c181230bae044c40541239c762e84341880123ee26b208ec02101b20334044807302ee20044d7811d02461c3423f87f703c2175c0a2412398f6175c88b411d8002022401080cd023a20044d68c4d01de03641d8805700e605dc2ca87f700062d7472e813f04764ba452b807b080a05b43418632823b0084039808901b205dc06680ef228e1fdc091811d027f46440004123800201cc30380210fee022406c8177019a03bc2ca81231cba1c343878f7500f611fc116813f03c2050c31c8145900226bc62b9280828700040f680e90dbe050c18487df1aae35e40b28151067206aa0a1c0a1013a185a09fc405027b05b421c4123a28e047600185d7222e044e4df8227189a498a001c04f100226bc5ab8c7b0006202a06cc0cd011203643ba811d100226bc5ab8c7b0226202a02ac0010b2a181c9af83a300aa4de42828555064d047600080d9019a0224077914700e6008438b874d0fee0d9471d927518ba200422389ad16322fc489c82df108a37141fe8b7281b300040668089191a03640278801135e2d5c63d91170227175c0448021019a1fdc00141118002165430383a300aa161469c898709960444074814e81b303bc04480730b2a008438b874d0fee0d9453f8303100226b46268a570d0611bc2028a7f06061ed420f876b022214743a9807a819b0004077808900e600840368113023a036426a812300ae0ec411184a3019a0c9a091c00102460b34167904e82470004336843d00f503660108073011203bc089811d00da013c2ca914701b2015c11184590946048c39487de8247000409180010b2a17ec7f5806d08d503662ca806d027a1f7c3d28d5703d2050c09f863901b104fe00085fb00ce1b7c1148683027e413a0a1c00103d217ec336843d0dbe01ec34181cf108e04fe1ed8df716b904f600080f7257a41f2099c0010b2a17ec32d8f3700ce461c2e1819304520ec40f984a316da3ffc35282c90929048e16482c716d9047600085fb1e6e38ec0bb41138002008403985950bf63fac04480ef18ba044c3d2811b0cda08bc18187df058a3fbc78c8096823700042ca85fb1fd601b4033825704ea08142e1846b09de09e2089c44716b904466ab8cbb0031040e00085950bf6130432d81f31e6e019c35280530326095c6ab821106060b1436c40f5800216542fd8feb01ea019c04b866d257a3fbc53f40f5800201b412b8225040a084414d846a81df1fe401040e7880a1a9417b400396ba37d40ca8801135e315c06d89ad189a262c59883e3169a2d2c001859903321af43d6856481b331541134089909a01ce01087f100e5021e06c880080e71224000802101ea1fe40048801135e26b44db8c7b189a2fc40318c9921ea03ec07380eb01de021c081800d00e602245d68cd9170501ce1898b93170e45945c68083107e01cc1ba400d801a2cba081c7b5081a23e43c184b5039202d439884eb0bf903be40089af01de02245d68bb7165e2e0c2e28e0308750226044800d801a2c8a07dc7f7004103d6000802100da1fe400487f7100226bc4d689b718f6262c6268bf100c6326487a80e701d603bc07a810b062602246058f7d175a2edc20a8f1104ba182c0278bc50ca220343718835076e08ac3af87630ace121207ac001004201b43fc87f7001220044db8c9921ea26b46268bf100c6039c075896b135e31ec26f8b2f16462c9482f8f890106404c78886bd10a21eac2858a710e822b7a077c801135a2fc462689af18f62e4c5c38b89163e270c7c48e2320263c4420b8fc904562f52075cadb159e2b0466a8aca81cf2d1c561917b162e2cdc4108d431b861e942598fe50ba90396646800081bf166c6c7402b80024ba46fe8c490eea0f6c6ba801080430084015855281af035c0484021804220e40159377004200ac07380eb01de037c07289b281df0084064862281cb4a5440089af18ae31ec68c877501c903ae01580df01ba26ca073c02b01be00045aa935f1361039600086230d6611fc8138b4a81c73f7400040e1915e2d2a06fc02b26c503664d78c7b003d00ae41d802180422d740108b550042037c8a380d9005603840008b3116322d2c189859b0e7639545718c6716ad0386000802101be00ac5988b190e762b8c1a28ac501122d3494a937481b300845ae802116aa037c3fe802101be451c06c90ef18d9036606c802101be451c015878318ba1a842e786c3088e295c64d87a50f6211a43b6876b0d3e147429181ad00320a8414b8405080e01ea06fc02116aa1cec010802b15c603763e2800081b31224010c02b004200042108cdf062d008600080210056337c15d405f909a) (ReplayFast.packedGroup 6 0x363483980e300e6132c3988277068101ce1838d8d00fa027c000907300e60d02071c001060e363404f8c6926f2049c07184cb0eda12bc3eb850481c7140c3eb83c681bf38ac00040bf800201f4183809f013229c4027809b0002164c25187df0f4a359c33180be819b3d741be8462816b1efc2c687de8163118c1bf8f42811b1fdc005407d93520002038c7f9001500f60388f408017000c1b9800b007a46e40719362807b002c4d9800102fa002e000800b0842000c03e8f43070e3d7466f803c80fb002c210807d011a0004023904a81131a8c215400b909a002a021cb1d06fe2b22005c00b00860222048c00101ee00041a184030185022600080fb0005010e000800b19be02d406f800280170334005904b01ae0172005c00119be0b9c0008029019a010c66f812d000632dc25d863f011219042d78ddd001636944548dcf026a277c41540898002026c00183731b9603340218cdf097618fc6ee884b0b42164c0448d59009e182c5ee8d67210226fc90e89d11222099423c4089800218fc1838e3b016610b43ef87a5071e35a44eb83db12d63eb44b140438112033408a804301220172028c0010f0602c42018ea5068601440764115a09602260008cdf196e000466f82e70002337c4258001019a337c096800306e604f430780891bba04bc28e8114825f1a2c0a389c5137e27246d288a9189a25ac69692990c9a3fc208ac079060e1e1c09792dd0d69022600080cd19be04b40018373027a183c18390730112051c4e4896b028a045422b84fb0b06163c216814308c1051e027860b1a4e220474c40898002337c09e860f028e1494291845709ba13ec3eb85e70111051e0009073028e2eec80641478bce00020a2c00120e60d0c2f38bba8287076436686cf0d16459209ec0010136198c09c861316fe171c7768bba8273000404d8663060e128c2e585c302720cfc19d827b09ea095404b851908f904e6000809b0cc6128c2e581690a322eea096c001008e212a066c00100061fec06680fb9b72002402e40ef95da0df459140bd8002429403a80bc819b00043fd800319be033406f40e796460dfc56740df80160dfc4728b26819b000466f87fb016b002442540b38b1e1ee43ef400d8fca0c6c18c8da11c9a16c409c848708260ada001c0032716003203fc83907710036001800d0aa501c639f831480431fdc226400d80060b54010884d1d261fe42318c510fee1572001c0210fe201c4006807f100226bc63d92730042000c0668071016a01fc4008c9f001a1dd4386847f01de04b40a287f703c101fe066800300e2008400680b301be20046fa89ad17e201fc001800d1efd01fe00083db027e1f146468bd30466451c66284ab00fe039c8328b190fee08fc909913881bf00346838d18816703340018071004204fc00687750e1a12ac2448405100226b462687f916ba295c341862e80e3000406f800d019a008409f894300f603e40388d070002294440683db0ff229f2038c001004203344a1813f00f603e40c080df001a1fdc3fc9147100226bc4d689b711f631340318c99091241f453e8b5d028643d405983db020a1dec1e28c7b00e1037e0008021019a000c09f80b5128601ec07c86670b96128440089af18f604f4116902f0e1e0f6c661409d80020e7c2ff8f7880732d7c3a28ae6801b21340064027988a2be2006c021019a009c41d8717100226bc62b800d00c2021c08e877501bd0036013883b100226bc63d800d0072202a006c003004e0084066883b100226b45f88c4d135e23ec62b80b50eea1c343fc87f708fe13cc00690b501b61dec3bc809d1a1203ec20b8e7317d2291c1f28c9b0f5a06fc25640fb80522cd40a58b36813b20ec05a80fb0a69009e42680210006033441d809f018e20044d789ad18f63134031809d0eea37f4013412d8a86190c4048b7d1706281459a83f1163a1dec189815a821b1044412915e807318e40018021135a2fc462685e30a6a1fe42e08d8717d2291c11f87a50d061fdc01c40fb909a178c8cd88090ff2170420b8be9062643ea04fccdf0001027600080c7128641cc09f807b01f240bc8068d6b0fee4294059884d000235d43fb813f128601ec07c861301d6171c0ce80d1025a027c04e810d0f4a04142e984b7175902ce0598b46818f00044a19073027e01ec07c80c70cce0d0c2e3839f0fee184a05ac13f0f6a103447c84b5024e02d43fb8ef50e61033607d883b019a03ee00182fa819b03ec0668003100226bc63d860b109a048e74c873f23f103ee07d81468227431400040fb9a0e0004066804f101a0f6c862800100060164010839d0a8e31a411f8801135a2fc461c80030d5e361c1a840cd8246000c08980fb092600943a680210ff20d948a38c6d00421c5c6268bf11456033459b41478006124a091c113028e1dd4091884d010d051e0108003020e124a0a1c06317e23134010871706aa02cc066c0cd163d048e001802101b2124a08ecb8302322dda030c64300c1044e00184930002044c010862300061fe41b2811d0fee122440089ad189a295c34181230eea38ec6fa866107b618cc94181970c22397a091c7b5083e1dac3b684691e5e09d4525825b024e0064181887b14fe1b6c319411d80021ed408e8e3b0f1203e433385cb1fc64cf423b81271495047600087f70f6a1dac3b684691e5e)))) (q (q (ReplayFast.packedGroup 6 0x10c04691b90c4604c40848801135e315c041802b0fe2010c5ce808d00b904263f9802a8003042400040b9817200020b4c1690001004e0098000831f1fa40004149829200020c5cc67000106261e78000830b29c40004183953200020c0c6d5000100a601485ae82ff00a4433417d8fda00020bbcfd7000105ce806800082e340bc000416d93c200020b3c83d0001052e014814a82cb49240004161840e00020afd0c900010576268800082b71e3c00040ed81da000204bc0970001055e79b800082ab48dc0004099813200020a9ccd70001011e023800082a34474000414f956a00020a3cc010001051601488548287491c000413da23e000209dd1a1000104be8818000825b2db40004127a0e60002091d0a5000104866bb8000823f00a440941159f860002088d00f0001041680280008203372c00040fb933e0002032c065000103e64b1800081ef0e3400040f381f20002077c0f7000103ae5f5800081d300a41c540e3868e0002070c3430001036e1fb800081b30fe400040d187de0002066c33f000102c619e8000815f08d400040ab84520002052c22d0001028e1198000813708940004077873a0002038c39f0001010e01587f100e100ae015803d800a154a015c00100ee000c015808d000a04c402e813f007a1fe405191b9246e1fdc40089af18ae036c070809b080a1c3402183dd0871028e00087f9232203dc4a18fc314f9026e0008783198a0fe40b780f3205e38ca046d35f000101de0008003000a00ac01e86070b2a01dc000935f027e3dd472e8fc300f603cc817816b011a1ed48ec408d800239747e1813f23b200043c18fc70f1e26f2041c0db01c101de9af8005136501d62028042805700ac002934a8087010c000405b9eee2b9a021c449008500b60168b508057016c01e802b00e300149b1405b800a0bea02ac001248e112420280438276001c28e87ea807b0014244403b9d321ccc27c4005800200141cf8003105e0fbc1a180ab01d2127c3cb870c8013002c3fe4005800a124c0008009000b0004023803d0002000c1f7884d10764684023844f02460efc42580050b3600743058c39015e26fa00ec0010b36000c1f78365020e02bc3ba89bf1bfd00160008003008e4684426883b10961fe41df8123089e0ae440589c5137e27246d288a912d6007461c87f7000a3e145b38d812665001639f8b1b24b600145b04009a4aa0022005c00107de05c2001c0030086002c3e680a901ba010c5a980030016010c14580a88017000c0218055000200ec1a282330086002c3118c8d0aa630a45e98775242611fc1ed805b0c86297202dc043169500ee00180430076015600587f5237100ee01d8043069100ee00084df008601542a9800b0c46009441c804f0776294403089c5137e27246d288a9122225ac02d87170fee068c0f080db0c3e00ec46085011d6216c478384748077002c31181e10006010c2a980610346187c4e18e29069e06dc591803b1639016e021800b0c46154c0278b4b1ab2047c8ae8b3080ab1fd400540439076002a008c001088201d4852400d8bde3e32005c00100060dcc038800d23723f74001800d00e2002c00891b901520bec015c00124ea044471d805480231224006c84d0002003403880031b72002402d919f019a002c1b9808d01de00ac3068409092604fc9748cc500f61c342a8849f01d200440ab850908b500ae000800306e6124c09f92e9018e250c015907300f626fc00881eb189a35d43ec841108f10036426800b013e000c1b9807d011a01c4006803d00ee39d488080e70c2601e4021864d0106182c4058775020d020e0018e75138a26fc4548c4d069a1cfc075837f163501e6000809f01b220b402780790f4a359c0408663079d020604d800080f3000404c80a3013501de038808d0016027c006803d060e02c4068804f187201dc3d28d5700f210446ca83db146226fc62680830d5d01e60918c5480ef038c005809f001a02c4038808d01a230e403b854b0962020400080e30016027c00680b100060dcc038808d0c1a034401e804f187201dc2ab854b00fa03a403c81010396256c09d801f138a26fc1df86af115231345118a47163d01e60008da302a101de071830700161f7c2a6854f016a0034970800306e601f4038808d016218340688079055a01dc04f803d009e02940f380fb010300f423e84b30102048c3054081938a26fc4548c4d0d5e4ccc0408a470e7e496a07dc00101d235e40a840a580321ae412d8fd320ca104483f812112b602944128c35003d038e000800b013e01c4006800306e6034403e907301c6452c19340e3800241cc18387df0b2e028488682af12c607ac922807a81a3000418381071b1a38ec839928281630004038808d0016027c006803d00060dcc03e83070132036405887df0f4a355c0718c390002013c068849d16fe18e433180fb0c15034600080f71af2431406883db10f6203407dcc350209038e000804f03ce03dc839872b1b2a10440e681ab0c72315461c40b1800203dc039872b0b2e07ac88691a880e700042a7854d16fd0036000800b013e0234038800306e6137c0048e750162039c05f860f001a1ed4039400d800601c407380b1008619348808e75009e182c4e289bf139236944548c4d12d6036c1a6854501d61b8c1bf800d18c22c7a039c001060e) (q (ReplayFast.packedGroup 6 0x4c42684df00ee005c15c8043101627144df88a9189a0114026c00301a20014032815901c10116046800280870014009800305721fe422787170766193432a86571d32470456780e7142220046fa89af135a05144c58063056a001c3fb8581170e4584371876302162a6c2704007935a018c4d78c7b0026000c0058006802f005400b82fa808300142b88ad0802f010c00b8015002600143fc80a90f3a004c3fb80408087005c00a82fb0c72005400980030fee1fe4020812b0bf61654033811b1fd6026c12b87bf0a5a469c3e9862d02ba01ea020c015000a004c3fc80a901ea032200bc01505f6005400981030911005605a80138006005400b86230026108439d87391eba3d040cd8f59009a18ec03f40138006005c3118005008200943fa80430026032c000864318fe4d52009c0410086001400b87f51b72017431180150076428c009804510020f6c63c40439076005a020c0170c46014c321859b002a000c07d80050fea02a40208cf7138a034c021404d802e188c2cd8015000603ec00287f50152028c02688a501c5014e0018015033603ec5a54017802a000c00b84210e763d7407d8552808300146d28c9f13be4d540698150802f010400b89b2807f0014001815b0f0639746f48fc70e1e0c2408a807b014a02cc0b5816500320f4c21b83b0806f05340014033800a000c07e8083019a013200bc041006600540028053002e00dc2cd8643007e02a49aa8cf7135e034c63d8043a41a004a01fc0dd002900de6f08b7a802f014c00a80a3008200140018167009a02a407180d3002e00dc02080331695005e00a80030146013407181670086010400280a900a6062c01986390c862e0c94c8c4f16e617dc03a8db7155600fc00b4075802a028c02687110936129407180ed0d19014e00a80a30066001400180dd0086014c03a865d025e4024388407581460014001807501c603f404140758006028c06c8c2880a7005401980dd0086000c0c580a3008200142ca804d01c61c4407e82eb07a610e41d084050fa2033a026c00301b603640264043800a00cc00a80a300824d544d78c5718f62d2c021880f07b6038c65687108087010401989a28083213400a80330286010400180fb019601740ab83b3008a200432689af136e02ec62b8c7b19321d1c407880b057a1dd46f480431daa1504042404380060344021817101c603fc05791d88087000c068800501fa010c5eb80648087034c0588ebb0b71010600a800301f60174068805302b6099c3c18e5d028e37a403d8165021a05ac00c80eb08a202ca019c033002a000c0cd89b2807703cc0614033802a001400180fb00ba428c94a804501ae03c46dc8801136e02ec64c8747022d005600a9362803f001440089b7193243d44d78c7b18ae000c3a680750c8622bc76a89e51bfe02e42a08701057a22e200ac83b002a007c0a1884d00820054415904b000a00ec3058c7d031d007e02080151056412c00280030766213401d801f1bba050c0c789af18ae31ec69f880f101615040a5401f800a010400a800320962134415803b00161fec2cd818f135e327c62b8c7b0b6e3b5400f8701006500569b1904b0086000c42580770202054c0be81931076001404085930302025c1288015031e26b4626816101a247645e7851502f603e40cf8c7505cd068e7ac80051e861fdc4268f4b0aba27ca092c00301f603440368005128604fc03d87f701e60494071870b0b92172c338861282af001400180fb028636e2094c06d0006066c7bf410f800a43d46268b4b16322d5c5628b4d220e2474087821d040622cc4068a0307b6055c094402d805a2d2a0d0c09f081a1e0c3da81c9096a11c43b587311c8a2f6c0fd419f8cc61464317415781a6004a006c5ef02ae00320cdc0a301ca1ffc662815d81e604ba0a6c0750911050e00180d1000a273c0b941418892002c84787fc822f26b40318c9f005e12e2078c05f0ff900ae01585ca817700140a68ad28173166c0a0407580ea036c224821500e9010e0128043002a1ff201ec0250006050c05d803d022e03440ae808f0cce189c0784089a67202e40c080f31c75020e17580890c65001e001800500a611c43ba880b0c72193410c800722c21a0c8b285c11a862b3a039c0d100ee05f404080830cc606240b485bf0a32156423e82490c5e1b440394199a6aa26b4031800516ba2b1458c81a11699065e3da93390cda17ec033898703b904ae002812a8177000c01e80ba8323261c546408d801602320afd025130e163c267826309fe16fc07140d582ea4094832825f099603fa05ac00301a200140408307013202d4546884d00aa0f4a05cd33901722abc546818101e603520aec08b0ff902ee1278449022a0f5c1e98ea1025a0da405d4143849e112408a82eb07ae0d7414e8394821b03440ae8429054904260028353170e1a4c5d6408b81a2022c750815e811b000c00280d10892023c84780eb0d060432029c427054605da00ac00300ee04040b080d1000a10948478015073209cc23085150dba014a021c0810f0e010a041c1530301015628a80f88087000c0a1800501a201dc183817d010206040b487fb1f8e127428d847d04d6132402c8280807b000c00280550286093c2248115010201ec1e980f30cce071a015c6630cce04bc057807a800b00f401587f5000a) (ReplayFast.packedGroup 6 0x2bac5a7863f0d0e006400a83b301a2004c583835b127e26fc69390130efe0212009c001151e005c0094027806a0086454802e802f03440be808922fa10a407581c301f100560008007169e3b9c3438aeb0af2005c583859b018200040018ee7169e2c1c2cd8687151e14c43fd8014803f00040018005151e2a2400ecda5005d005e0008aeb003a005c57a401d800600140008579151e001c5a7863f1dce1a1c575826d003a2cac12080c1082e291c2d485a713a627444768c7b2102404c7888f890442087c47884db049637941b380e9026e28ba00ec0010af21fec040852f0029006600080031dce2d0c0538d32802b000400180051dce2d3c343863f151e1b8458885a1005e3b6c45489371c2e242c67c8319097e136c299892f0d56162465f8cb909cd001e42680050002000c5478ee715d62d3c0038015160e193400c89d1106631ec588800b0c15006600080d10032112400580eb1c9e2c4200cc00100062bac5a18187014e182c78589c70822239c61183d0802b00045478aeb002600040038015165604ec2d680d115d62a3c3708ee700ee05f40b0808101c2084c331824f031205a45a18187014e2f3c0a4819f01f21a0c2088a8d104a2f9c2ad86ad13a62c444ba86a71505005609d80d1084a423c02a808a800f00045758a8f1dce15e40038b2b0482005400e8019002500760008093151d00660008003000a2d3c583864d151e1b8426f804715ae00744e989d113ae3694476893718f625ac7848d2720263e2400c806b0e021c1c49a85b90496119c15b401d8002000c3268417151e388c68688230f621c841d283ed126a00644e289c91b4a23b44b58d871afe04d409b85b9091e0ada00cc00100062a3c8098001000600145478f091f12087a00ac001151e2bac00a8012802f000439b8a8e802b000c0028001000e09045958579169e2a3c7738aeb04da005458881a919aa4c3406089d313a216944768c7b20263e24788821f0586136c47b824b1b0e35fc08580e8802b00045758a8f0126012c040400780022bac54780130002001c2bc8a8f15d6024c000800500062d3c583864d15d62a3c3708ee7008e2b5c3fd8b11035216644198029126e209477e83b51ac5001e0008a8f15d6001c009c73715e9001e0008a8f012603dc09c4005800230da001c271000300042a980131076000400280030ff2118c09281a3127626dc2f64003802620ec00080050ae60c542de87f9002a3d6442685ed004226b2000c0130fe2000400b8027000a00dc6dc801d0026001c001802d003e1b0c40089b7193226b44d78c7b18ae00643fb810e805b1224001c84d0005007600c80170071000e0018007002600dc0d0883b01a200640008155027e00cc8ec816f01fe33147a880948003000441d802c800300740038e5d0006045401b8019002e0014000402d805a2134019c005002e00dc6dc80190026001c38b808700c220043ba89af023a1c3462b8ed6805b001c009813f1cba01ec00c8005002e015c00187f7109a05bc307819101d5007601b8007002e004c00181a1007d00660038017002600140018943007604540708019024a0ec200cc0030026001c4a181150076038407b8128800f005c00280070c4620ec41c80250f9a00ca003c0170926137c00980070032016c00e87f7006e013200ec0170032016c0028007009e00dc6dc8a33109a00b200cc0170926001402b80130006006401b83b1003a17ec2ca82231fd6128c08a810501c203cc04b80ab032500de3fc8012803b007400b800500321f3400380338f3a18fc016d3471745007600b800500321f34003804f044e124c00987f70ff204cc6fa880107b626b40968c4d1d422d4c8a78741060900660038017044e124c00280570026000c068884d0ff236e43fb879d008a18e400c801d02ea00b4050815e805b004c0018a8d04be3a840bb401d8006034424980130ff2001402b80eb05d6057c54640198006060c00c81810b96053c24c80fe8033000c00980f30b7e025c9c984cb214e147c03d8a8d01d605dc0ba82950031001e00b8227002600143fb801d00b6001c3e6801f005a2002003c017003a016c00280130fee089c0a18db9003e20040228006803b005c24980130fee089c002805700061fe401e8db9032e011200bc0130fe2005c0518c29000603943cb812f0336001407e80d9031604fc00e909f23b10076001801701f6004c0728775000a03749aa89af18f6202c0518797025e034c614813d03361fdc0218b4b205200ca00bc0130fe2005c00e80130ff21fdc0028198802f007417d8037003a004c00b84df0ff201045a5804d800a02a43ce865526aa26dc64c90f5135e262c0278df5032a004c38b800307662d4c5628b19169a2d5c0a2810b0b321b8c15a8a9b0d7627dc2af4043800a4d5401685e280831fdc0094037806e007600980170006113c3fc8043009a190c00e879d00820014880837f0f6d00763218013109a00741df404d80ee013400280770006004c02c8c6900fa1fe4068800b0892041c04780eb07ae38ec258876714c6253423e80de8087000c00987f9002e113c0688005109a010c32180530c161e744df8e7506b6039a029c6430b36004c002800307660d943fb804501ce0d6c343893f137e259405689df13ca21a4405404580261c5c4008119135a018c08440438006))) (q (q (ReplayFast.packedGroup 5 0x241208b4f030a061c5cb800b0c7e1fdc155400b8002000c0038185030e2134773807102762cac2bc841701de01240d48df707b60382004c7f9000f0004556883b00022ab40058007001221340008003000a034458386430b360ecc7738b4f0d0e0d6c49f89bf12ca02b469389e50d92063408f4007800600040058009000e3b9c575819b15ea003c0c380a70021003e000800b000e066c57a878319520e5c590400b80022ab4000800300123b9c0058187014e359c2d5400b909a000477380070012002c0008003000a2d3c5838643096a11fc00e8ed48017000455680030002003c00480071dce2bac04f800b15ea061c008cd67169e428c0fe400f80023b9c0538aad001700040038783195200247738aeb001621340008003000a2c4434985a116422d3c0108cf8801700042bc80070ff600c4595824100262b5a004c001155a0004007800b1dce2bac00480111686061c00086e901a20062008c00b01a20502004c0010016001c77387a5014e00243c181110655003e000800b000e2bac0cd8af503fa129c01d802a801700045568001001e2bac0058b431dce029c0c380170af1003e0008ee70016029c003809f15ea15e4575805f1656090420b824711d200041b9837b01222b5a005c00100221e94007800700163b9c426800300022c44583859900de2d3a008c00f000e1e0c005876b0ffa147407b805100220482007c00701e2002e0008aad0002003c7738aeb002a03440058b43030e029c37480198b5600040018b070c9a349c62a89c70822239c84340158002003c7738aeb0af200545a18187014e005e2d58001000a000c3748b070c9a349c62a89c7137e239c626875f1a1a0a341de86ab0e5a2f7200ac001000600142bc800f160e001c04f8af50dea3b9c575874d0ff62cac1208247082e005c5f488e913a20dec63d88fb15ae3c2479e884d169e349c45c852f0029005e00080070f06003c04f8af51dce2bac3d287af0f621db43b58469050a14744268001000a000c09385790ff62cac20b8241160e2bac5a7864d002a2b5c4b088eb11de23b463d88fb12d600a478883c920421a0c18080231162031405b8162802b01c405e400f8002001c4268031169e003c56b40138002001c04f8af506f62bac12380131dcd003e0008003000e017c04f8af51dce2bac00a80091686061c05386e9001e31544058411138e05dc4738d3c801f000c00286e90766194c328800f13a231ec4c5880d0ebe0ad40a2400f80020bbc0b7873d198a003a00ac001000e027c57a8b2b06f62bac1238ee70af20904009c41711d207d4053400780022ab44268003000a00040038a8f1dce) (ReplayFast.packedGroup 4 0x1c0058943027e01ec01d806d013e031c0938af502e205cc41d8b2b1dce003c04e800d0cda07bc56b8b110b9606ac20084a102d615e2007c001000e002c036803b1286049c41d8ee702e62cac09f807b013e2bd4063812315ae00445888613021610042e389850af20674465400b800205e40008aad109a12240008003000a00245958b4f1dce002c56b80111622009c0008011001e2a3c003801515ea004c000800b15ae00245958007001e004400a8af506f62c4408581a9169e3b9c00b89c5137e41644548c4d047e177c1688d2c802f00040018005000e003c00880150e2e2c440d48b4f1dce0ae41298b4307662a3c809880b0bd218e432981450562005c03d80f30526172a00bc0070016015c06884a30b2644ec27f8a8d0e5e0f4c1e88ea101a9005604c8072801f00041d38001001e2bd45a785791dce002c56b800916560dec00893411621004e3a18b20801f00040058aad0002000c0038b4f1dce01dc03e80bf0fee184c03c400b80022ab441d800100060024595813b0af221345a780071dce002c007863f0d0e291c4e88c7b2102203c305877507b61ed446b816c801f0004001800b00122cac09d85791dce105c426800f002206a46fb83db022500463fb8006801f00040038775170a1ed400d400b8002000c42680070276)) (q (ReplayFast.packedGroup 3 0x22d45fa80ad25161582003c001155a213441d80010006004400581a9169e0024588800716562c1c00786430b362a3c7738269003e21cc84081c1083a27cc4b389d100d1001e4268001000600140048b85004a3b9c547877d0efe1ddc595800b160e003c321859b000e1c5c5a7868702fe36943fb8b11001a0d541d989bf0109003e0008aad109a0004001800500162c1c5a7864d0c4600245958ee7151e003c56b8011162206a44f988a90051003e0008003000e002c5838b4f0c9a188c5958ee7026201c43fb8b110b32222469b80d3001a0344070400d8002000c2cc864d165615e41208a3519a9002e0008aad0002) (ReplayFast.packedGroup 1 0x22ab4426883b00020014001800b160e2d3c32680071dce004458881a90b323364014902b1296259c6d286bd207e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2263⟩,⟨⟨(R u7 Z287 7),Z3384,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1002 u116 116),Z3983,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1695,Z2381⟩,⟨⟨Z474,Z3598,Z474,Z474⟩,⟨Z1200,Z4051,Z1200,Z1200⟩,(R Z1849 u116 116),(R u52 Z2553 52)⟩,⟨⟨Z633,Z3794,Z633,Z633⟩,⟨Z1389,Z4121,Z1389,Z1389⟩,Z2005,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3933,Z868,Z868⟩,(R Z1555 u32 32),(R Z2300 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3430,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3999,Z1043,Z1043⟩,Z1727,Z2409⟩,⟨⟨Z510,Z3651,Z510,Z510⟩,⟨Z1272,Z4068,Z1272,Z1272⟩,Z1890,(R u52 Z2601 52)⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1414,Z4139,Z1414,Z1414⟩,(R u57 Z2076 57),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u120 Z3304 120) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3949,Z900,Z900⟩,Z1579,Z2334⟩,⟨⟨(R u1 Z379 1),Z3486,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4017,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,Z2434⟩,⟨⟨(R Z553 u44 44),Z3708,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4085,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1450 u61 61),Z4159,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2161,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3328,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3965,Z939,Z939⟩,Z1634,Z2359⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1345 u59 59),Z4103,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),(R Z2724 u61 61)⟩,⟨⟨(R Z763 u32 32),Z3899,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1488,(R Z2196 u59 59),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3178,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3919,Z814,Z814⟩,Z1526,Z2268⟩,⟨⟨(R u7 Z295 7),Z3390,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1017,Z3987,Z1017,Z1017⟩,Z1704,Z2387⟩,⟨⟨Z481,Z3608,Z481,Z481⟩,⟨Z1210,Z4055,Z1210,Z1210⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3801,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1400 u32 32),Z4125,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R Z2034 u56 56),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3937,Z876,Z876⟩,Z1563,Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4003,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2414⟩,⟨⟨Z522,Z3663,Z522,Z522⟩,⟨Z1281,Z4072,Z1281,Z1281⟩,(R Z1901 u69 69),(R u123 Z2637 123)⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1418,Z4144,Z1418,Z1418⟩,(R u57 Z2083 57),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R u120 Z3308 120) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z3953 u32 32),Z909,Z909⟩,Z1584,Z2339⟩,⟨⟨Z391,Z3500,Z391,Z391⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z566,Z3716,Z566,Z566⟩,⟨(R Z1321 u122 122),(R Z4090 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1454 u61 61),Z4166,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3969,Z949,Z949⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z450,Z3572,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4038,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u44 44),(R u57 Z2499 57)⟩,⟨⟨Z610,Z3760,Z610,Z610⟩,⟨(R u123 Z1355 123),Z4107,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1976 7),Z2742⟩,⟨⟨Z772,Z3903,Z772,Z772⟩,Z1500,(R u123 Z2215 123),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3183 u58 58) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,Z2273⟩,⟨⟨(R u71 Z301 71),Z3413,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,Z2392⟩,⟨⟨Z495,Z3620,Z495,Z495⟩,⟨(R u57 Z1226 57),Z4060,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1404,Z4130,Z1404,Z1404⟩,(R u120 Z2045 120),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u120 Z3292 120) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3941,Z884,Z884⟩,Z1567,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4009,Z1057,Z1057⟩,Z1745,Z2421⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨(R Z1292 u58 58),(R Z4077 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z691 7),Z3860,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1426,Z4148,Z1426,Z1426⟩,(R (R Z2138 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z923,Z3957,Z923,Z923⟩,Z1618,Z2343⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3517,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,Z1780,Z2463⟩,⟨⟨Z576,Z3722,Z576,Z576⟩,⟨Z1327,(R Z4094 u32 32),Z1327,Z1327⟩,(R u70 Z1947 70),Z2703⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1476 u89 89) u125 125),Z2181,Z2858⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3353,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3975,Z972,Z972⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨Z457,Z3582,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R u57 Z2506 57)⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨(R Z1369 u89 89),Z4112,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z784,Z3907,Z784,Z784⟩,Z1509,Z2251,(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3200 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3927,Z856,Z856⟩,Z1549,Z2280⟩,⟨⟨(R u71 Z309 71),Z3424,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3995,Z1035,Z1035⟩,Z1721,Z2398⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,⟨(R u57 Z1234 57),(R Z4064 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R u52 Z2595 52)⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4134,Z1408,Z1408⟩,(R u57 Z2067 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z88,(R u128 (R u120 Z3298 120) 128),Z88,Z88⟩,⟨Z894,Z3945,Z894,Z894⟩,Z1573,Z2329⟩,⟨⟨(R u1 Z370 1),Z3473,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2430⟩,⟨⟨Z539,Z3701,Z539,Z539⟩,⟨Z1306,Z4081,Z1306,Z1306⟩,(R u6 Z1918 6),(R u52 Z2655 52)⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1431,Z4153,Z1431,Z1431⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨Z929,Z3961,Z929,Z929⟩,Z1627,Z2351⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,(R u128 Z2469 128)⟩,⟨⟨Z580,Z3739,Z580,Z580⟩,⟨Z1334,(R Z4099 u32 32),Z1334,Z1334⟩,Z1952,Z2712⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3979,Z998,Z998⟩,(R u65 Z1673 65),Z2377⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨(R u120 Z1193 120),Z4047,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1838,(R u52 Z2544 52)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1379,Z4116,Z1379,Z1379⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨Z790,Z3911,Z790,Z790⟩,Z1513,Z2258,(R u123 (R u121 Z3040 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 (R u123 Z3084 123) 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2264⟩,⟨⟨(R u7 Z292 7),Z3385,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1003 u116 116),Z3984,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1696,Z2382⟩,⟨⟨Z477,Z3599,Z477,Z477⟩,⟨(R u120 Z1202 120),Z4052,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1850 u116 116),(R u52 Z2554 52)⟩,⟨⟨(R u6 Z635 6),Z3795,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4122,Z1390,Z1390⟩,Z2011,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3934,Z872,Z872⟩,(R Z1558 u32 32),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3432,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4000,Z1045,Z1045⟩,Z1730,Z2410⟩,⟨⟨Z512,Z3652,Z512,Z512⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,Z1892,Z2606⟩,⟨⟨(R u70 Z674 70),Z3835,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R u57 Z2078 57),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u120 Z3305 120) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3950,Z902,Z902⟩,Z1581,Z2335⟩,⟨⟨(R u1 Z382 1),Z3488,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1768,Z2435⟩,⟨⟨Z554,Z3710,Z554,Z554⟩,⟨(R (R Z1318 u89 89) u122 122),Z4087,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),(R u52 Z2663 52)⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1451 u61 61),Z4160,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3331,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,Z3966,Z945,Z945⟩,Z1640,Z2360⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u71 Z1139 71),(R Z4035 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u52 Z1802 52),(R u57 Z2493 57)⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1346 u59 59),Z4104,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),(R Z2725 u61 61)⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,Z1490,Z2201,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3920,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2269⟩,⟨⟨(R u7 Z296 7),Z3401,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3988,Z1019,Z1019⟩,Z1705,Z2388⟩,⟨⟨Z484,Z3610,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1866,Z2586⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1401 u32 32),Z4126,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2038,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u123 Z3243 123) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3938,Z878,Z878⟩,Z1564,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4004,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2415⟩,⟨⟨Z524,Z3665,Z524,Z524⟩,⟨Z1283,Z4074,Z1283,Z1283⟩,(R Z1902 u69 69),(R u123 Z2638 123)⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,⟨Z1421,Z4145,Z1421,Z1421⟩,Z2086,Z2820⟩⟩,⟨⟨⟨Z141,(R u128 Z3309 128),Z141,Z141⟩,⟨Z913,(R Z3954 u32 32),Z913,Z913⟩,Z1585,Z2340⟩,⟨⟨(R u65 Z396 65),Z3501,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R Z2459 u64 64)⟩,⟨⟨Z568,Z3718,Z568,Z568⟩,⟨Z1322,(R Z4091 u32 32),Z1322,Z1322⟩,(R u70 Z1941 70),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1456,Z4167,Z1456,Z1456⟩,(R (R Z2168 u105 105) u122 122),Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3339,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3970,Z950,Z950⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z451,Z3574,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,(R u57 Z2502 57)⟩,⟨⟨Z612,Z3762,Z612,Z612⟩,⟨(R u123 Z1357 123),Z4108,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z777,Z3904,Z777,Z777⟩,(R Z1502 u32 32),(R u123 Z2216 123),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3184 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3924,Z845,Z845⟩,Z1545,Z2274⟩,⟨⟨(R u71 Z302 71),Z3415,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1028 u5 5),Z3992,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1716,Z2394⟩,⟨⟨Z496,Z3632,Z496,Z496⟩,⟨(R u57 Z1229 57),Z4061,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1405,Z4131,Z1405,Z1405⟩,(R u120 Z2049 120),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3293 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3942,Z886,Z886⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4010,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2422⟩,⟨⟨Z528,Z3691,Z528,Z528⟩,⟨(R Z1293 u58 58),Z4078,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R u52 Z2649 52)⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,(R (R Z2140 u44 44) u58 58),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z925,Z3958,Z925,Z925⟩,(R u128 Z1620 128),Z2345⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,Z1784,(R u128 Z2464 128)⟩,⟨⟨Z577,Z3733,Z577,Z577⟩,⟨Z1328,(R Z4095 u32 32),Z1328,Z1328⟩,(R u70 Z1949 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1477 u89 89) u125 125),Z2183,(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3372,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3976,Z978,Z978⟩,(R u1 Z1658 1),Z2372⟩,⟨⟨Z459,Z3583,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4043,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2511⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z786,Z3908,Z786,Z786⟩,Z1510,Z2252,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3928,Z860,Z860⟩,Z1550,Z2283⟩,⟨⟨(R u71 Z310 71),Z3425,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3996,Z1037,Z1037⟩,Z1722,Z2399⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,⟨(R u57 Z1235 57),Z4065,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R u52 Z2597 52)⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,Z4135,Z1409,Z1409⟩,(R u57 Z2070 57),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 (R u120 Z3299 120) 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3946,Z896,Z896⟩,Z1575,Z2330⟩,⟨⟨(R u1 Z373 1),Z3479,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2431⟩,⟨⟨(R Z550 u44 44),Z3703,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R u6 Z1920 6),(R u52 Z2656 52)⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1434,Z4155,Z1434,Z1434⟩,Z2154,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨Z931,Z3962,Z931,Z931⟩,(R u128 Z1628 128),Z2356⟩,⟨⟨Z433,Z3545,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4031,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1797,(R u128 Z2475 128)⟩,⟨⟨Z590,Z3742,Z590,Z590⟩,⟨Z1336,(R Z4100 u32 32),Z1336,Z1336⟩,Z1958,Z2713⟩,⟨⟨Z746,Z3895,Z746,Z746⟩,Z1481,(R (R Z2193 u44 44) u59 59),(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3378,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z999 u116 116),Z3980,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1679 65),Z2378⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨Z1194,Z4048,Z1194,Z1194⟩,(R Z1846 u116 116),(R u52 Z2545 52)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1383,Z4117,Z1383,Z1383⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨Z791,Z3912,Z791,Z791⟩,Z1514,Z2260,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u123 Z3085 123) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2265⟩,⟨⟨(R u7 Z293 7),Z3386,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z3985,Z1004,Z1004⟩,Z1698,Z2383⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨(R u120 Z1204 120),Z4053,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1851 u116 116),(R u52 Z2557 52)⟩,⟨⟨(R u6 Z638 6),Z3797,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4123,Z1391,Z1391⟩,Z2016,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3935,Z873,Z873⟩,Z1561,(R Z2302 u61 61)⟩,⟨⟨Z315,Z3433,Z315,Z315⟩,⟨Z1048,Z4001,Z1048,Z1048⟩,Z1731,Z2412⟩,⟨⟨Z516,Z3654,Z516,Z516⟩,⟨Z1275,Z4070,Z1275,Z1275⟩,Z1895,Z2607⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3306 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3951,Z905,Z905⟩,Z1582,Z2336⟩,⟨⟨(R u1 Z383 1),Z3489,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),(R Z4019 u32 32),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1769,Z2439⟩,⟨⟨Z557,Z3713,Z557,Z557⟩,⟨(R (R Z1319 u89 89) u122 122),Z4088,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),(R u52 Z2667 52)⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1452 u61 61),Z4161,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2165 u105 105),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3333,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z947,Z3967,Z947,Z947⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z443,Z3569,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u52 Z1805 52),(R u57 Z2496 57)⟩,⟨⟨Z607,Z3758,Z607,Z607⟩,⟨(R Z1347 u59 59),Z4105,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨Z768,Z3901,Z768,Z768⟩,Z1491,(R u123 Z2202 123),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3921,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2270⟩,⟨⟨(R u7 Z297 7),Z3410,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,(R Z3989 u32 32),Z1022,Z1022⟩,Z1707,Z2389⟩,⟨⟨Z490,Z3611,Z490,Z490⟩,⟨(R u57 Z1223 57),Z4057,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3806,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1402,Z4127,Z1402,Z1402⟩,(R u120 Z2040 120),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u123 Z3244 123) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3939,Z880,Z880⟩,Z1565,Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4005,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2419⟩,⟨⟨Z525,Z3670,Z525,Z525⟩,⟨Z1286,Z4075,Z1286,Z1286⟩,(R Z1904 u69 69),Z2639⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,⟨Z1423,Z4146,Z1423,Z1423⟩,Z2117,Z2821⟩⟩,⟨⟨⟨Z161,(R u128 (R u120 Z3310 120) 128),Z161,Z161⟩,⟨Z916,Z3955,Z916,Z916⟩,Z1586,Z2341⟩,⟨⟨(R u65 Z399 65),Z3510,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z574,Z3719,Z574,Z574⟩,⟨Z1323,(R Z4092 u32 32),Z1323,Z1323⟩,(R u70 Z1944 70),Z2700⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R Z2169 u122 122),Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3341,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3973,Z951,Z951⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z453,Z3575,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4040,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1827,(R u57 Z2503 57)⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨Z1365,Z4110,Z1365,Z1365⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,(R Z1505 u32 32),(R Z2218 u105 105),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3198 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3925,Z847,Z847⟩,Z1546,Z2275⟩,⟨⟨(R u71 Z303 71),Z3417,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3993,Z1032,Z1032⟩,Z1718,Z2395⟩,⟨⟨Z500,Z3633,Z500,Z500⟩,⟨(R u57 Z1231 57),Z4062,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3818,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1406,Z4132,Z1406,Z1406⟩,(R u120 Z2054 120),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3294 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3943,Z889,Z889⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4011,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1747,Z2424⟩,⟨⟨Z530,Z3696,Z530,Z530⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R u52 Z2650 52)⟩,⟨⟨(R u7 Z695 7),Z3862,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1429,Z4151,Z1429,Z1429⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z926,Z3959,Z926,Z926⟩,(R u128 Z1622 128),Z2346⟩,⟨⟨Z424,Z3521,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4027,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2466⟩,⟨⟨Z578,Z3735,Z578,Z578⟩,⟨Z1330,(R Z4096 u32 32),Z1330,Z1330⟩,(R u70 Z1950 70),Z2706⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2185,(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3977,Z979,Z979⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z460,Z3585,Z460,Z460⟩,⟨Z1158,Z4045,Z1158,Z1158⟩,Z1834,Z2541⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,⟨Z1377,Z4114,Z1377,Z1377⟩,(R u71 Z1997 71),Z2753⟩,⟨⟨Z787,Z3909,Z787,Z787⟩,Z1511,Z2253,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3929,Z863,Z863⟩,Z1552,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3427,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3997,Z1039,Z1039⟩,Z1724,Z2401⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,⟨Z1269,Z4066,Z1269,Z1269⟩,Z1886,(R u52 Z2598 52)⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1412,Z4137,Z1412,Z1412⟩,(R u57 Z2072 57),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 (R u120 Z3301 120) 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3947,Z897,Z897⟩,Z1576,Z2331⟩,⟨⟨(R u1 Z376 1),Z3481,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2432⟩,⟨⟨(R Z551 u44 44),Z3706,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,(R u6 Z1921 6),(R u52 Z2657 52)⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1439,Z4156,Z1439,Z1439⟩,Z2156,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z3963,Z933,Z933⟩,(R u128 Z1629 128),Z2357⟩,⟨⟨Z434,Z3550,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4032,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,(R u128 Z2480 128)⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,⟨Z1339,(R Z4101 u32 32),Z1339,Z1339⟩,(R u7 Z1965 7),(R Z2721 u61 61)⟩,⟨⟨Z752,Z3896,Z752,Z752⟩,Z1486,(R (R Z2194 u44 44) u59 59),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3380,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1000 u116 116),Z3981,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2379⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨(R u120 Z1196 120),Z4049,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1847,Z2547⟩,⟨⟨(R Z630 u69 69),Z3789,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1384,Z4118,Z1384,Z1384⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨Z792,(R Z3913 u32 32),Z792,Z792⟩,Z1516,Z2261,(R u123 Z3050 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3158,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2267⟩,⟨⟨(R u7 Z294 7),Z3388,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3986,Z1013,Z1013⟩,Z1701,Z2385⟩,⟨⟨Z480,Z3606,Z480,Z480⟩,⟨(R u120 Z1207 120),Z4054,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1852,Z2560⟩,⟨⟨(R u6 Z641 6),Z3799,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,Z4124,Z1395,Z1395⟩,Z2022,(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3236 u59 59) u64 64),Z35,Z35⟩,⟨Z875,Z3936,Z875,Z875⟩,Z1562,Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4002,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2413⟩,⟨⟨Z521,Z3661,Z521,Z521⟩,⟨Z1280,Z4071,Z1280,Z1280⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,(R u57 Z2081 57),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u120 Z3307 120) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3952,Z907,Z907⟩,Z1583,Z2337⟩,⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4020,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z562,Z3715,Z562,Z562⟩,⟨(R (R Z1320 u89 89) u122 122),Z4089,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1453 u61 61),Z4165,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z948,Z3968,Z948,Z948⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u52 Z1811 52),(R u57 Z2497 57)⟩,⟨⟨Z609,Z3759,Z609,Z609⟩,⟨(R Z1348 u59 59),Z4106,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),Z2736⟩,⟨⟨Z771,Z3902,Z771,Z771⟩,Z1499,(R u123 Z2206 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,Z2272⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3412,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1025 u5 5),(R Z3990 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2390⟩,⟨⟨Z493,Z3613,Z493,Z493⟩,⟨(R u57 Z1225 57),Z4058,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1403,Z4129,Z1403,Z1403⟩,(R u120 Z2043 120),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3940,Z882,Z882⟩,Z1566,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,Z2420⟩,⟨⟨Z526,Z3689,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4076,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u123 Z2640 123)⟩,⟨⟨(R u7 Z688 7),Z3859,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1424,Z4147,Z1424,Z1424⟩,Z2124,Z2823⟩⟩,⟨⟨⟨Z162,(R u128 Z3313 128),Z162,Z162⟩,⟨Z921,Z3956,Z921,Z921⟩,(R u128 Z1617 128),Z2342⟩,⟨⟨(R u65 Z405 65),Z3512,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4024,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z575,Z3721,Z575,Z575⟩,⟨Z1325,(R Z4093 u32 32),Z1325,Z1325⟩,(R u70 Z1946 70),Z2701⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2170,Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z966 52),Z3974,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨Z454,Z3578,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R u57 Z2505 57)⟩,⟨⟨Z616,Z3771,Z616,Z616⟩,⟨(R u123 Z1368 123),Z4111,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u71 Z1988 71),(R Z2749 u113 113)⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1508,Z2250,(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3199 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3926,Z854,Z854⟩,Z1547,Z2276⟩,⟨⟨(R u71 Z308 71),Z3422,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3994,Z1034,Z1034⟩,Z1720,Z2396⟩,⟨⟨Z501,Z3635,Z501,Z501⟩,⟨(R u57 Z1232 57),Z4063,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2594⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z4133,Z1407,Z1407⟩,Z2059,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 (R u120 Z3295 120) 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3944,Z892,Z892⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z368,Z3472,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4012,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,Z2429⟩,⟨⟨Z533,Z3697,Z533,Z533⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R u52 Z2651 52)⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1430,Z4152,Z1430,Z1430⟩,(R Z2142 u58 58),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨Z928,Z3960,Z928,Z928⟩,(R u128 Z1626 128),Z2348⟩,⟨⟨Z425,Z3522,Z425,Z425⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,(R u128 Z2467 128)⟩,⟨⟨Z579,Z3737,Z579,Z579⟩,⟨Z1333,(R Z4097 u32 32),Z1333,Z1333⟩,(R u70 Z1951 70),Z2707⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,(R (R Z1479 u89 89) u125 125),Z2188,(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3978,Z980,Z980⟩,(R u65 Z1670 65),Z2376⟩,⟨⟨Z463,Z3586,Z463,Z463⟩,⟨(R (R Z1187 u32 32) u56 56),Z4046,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1836,(R u52 Z2542 52)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,⟨Z1378,Z4115,Z1378,Z1378⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨Z789,Z3910,Z789,Z789⟩,Z1512,Z2254,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3930,Z866,Z866⟩,Z1553,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3428,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3998,Z1041,Z1041⟩,Z1725,Z2404⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,⟨Z1270,Z4067,Z1270,Z1270⟩,Z1889,(R u52 Z2600 52)⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1413,Z4138,Z1413,Z1413⟩,(R u57 Z2074 57),Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3303 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3948,Z898,Z898⟩,Z1578,Z2332⟩,⟨⟨(R u1 Z377 1),Z3485,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z4016,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,Z2433⟩,⟨⟨(R Z552 u44 44),Z3707,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u6 Z1923 6),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1440,Z4157,Z1440,Z1440⟩,Z2158,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3327,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3964,Z937,Z937⟩,(R u128 Z1631 128),Z2358⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4033,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2483⟩,⟨⟨Z599,Z3749,Z599,Z599⟩,⟨(R Z1344 u59 59),Z4102,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3897,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1487,(R (R Z2195 u44 44) u59 59),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3382,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1001 u116 116),Z3982,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1693,Z2380⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨(R u120 Z1198 120),(R Z4050 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1848 u116 116),Z2548⟩,⟨⟨(R Z631 u69 69),Z3793,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1385,Z4120,Z1385,Z1385⟩,(R u71 Z2004 71),Z2771⟩,⟨⟨(R u1 Z795 1),(R Z3914 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2262,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
