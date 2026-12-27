import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 2040037) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 3539325) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148511) (lf 1117012018962432152)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 2031623) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644359235) (lf 105784551419033653416149022)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 12819095703) (lf 3473749) (lf 12819095703) (lf 12819095703)) (node (lf 7084382990303170461848) (lf 138553095848026) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750395977) (lf 9298240007368015970476))) (node (node (node (lf 565253) (lf 208915598770268) (lf 565253) (lf 565253)) (node (lf 10920724719606218145800) (lf 12080685108) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200686117023) (lf 122060556427466)) (node (node (lf 84672462880915) (lf 3227913) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 15033171985) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 140202699579599)) (node (node (lf 120409073885339) (lf 3408183) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 138550679928886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1679437) (lf 136905372803273)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911211163) (lf 16107044966) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353737) (lf 69826438324271))) (node (node (node (lf 79790579942186610048679940) (lf 141304358887647) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 16107044869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356162593) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 123155503644696) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (node (lf 104465886920854) (lf 123158187999296) (lf 104465886920854) (lf 104465886920854)) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 3539303) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 186923151409220) (lf 1974385))) (node (node (node (lf 385055) (lf 141304358904033) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 12483354682) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3178785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 15302197288) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 3375433) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 138551887888456) (lf 136901614297269) (lf 136901614297269)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 3359091) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 122060287959190) (lf 141303419347177)))) (node (node (node (node (lf 9518817198302440767492) (lf 1876149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 3441023) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 52233044189211)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 10200743953) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3457325) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 92484965266054652776169490) (lf 139650057355316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (lf 101553310987325458780586000) (lf 62129856929895))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 12885991488) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 122060489179290)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 835601) (lf 4228243495) (lf 4228243495)) (lf 1026932878649892996) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3522871) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 1080992018976014504)) (node (node (lf 123705863938201) (lf 3440993) (lf 123705863938201) (lf 123705863938201)) (node (lf 103366643761306) (lf 131957099724906) (lf 103366643761306) (lf 103366643761306)) (lf 8855446076609906933904) (lf 140203907735787))) (node (node (node (lf 7379382255801213173892) (lf 140754603065566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438613270563) (lf 16912523388) (lf 32438613270563) (lf 32438613270563)) (lf 11806208974138999439392) (lf 123709890977997)) (node (node (lf 84022336846697872777953286) (lf 3277079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622121) (lf 131951596797976) (lf 35737416622121) (lf 35737416622121)) (lf 963880284776317062) (lf 141302345490641)) (node (node (lf 10537361557) (lf 3408193) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 131954281152576) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 130857723322570)) (node (node (lf 11208532131) (lf 3457387) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 186923151294484) (lf 1657386792662171696))) (node (node (node (lf 1302663) (lf 141304224686273) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 14362001415) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 53332690001999)) (node (node (lf 31337759301653) (lf 3359011) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607917) (lf 16644374568) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 7181492323)) (node (node (lf 4228112411) (lf 3490121) (lf 4228112411) (lf 4228112411)) (node (lf 101717107875993) (lf 15302574166) (lf 101717107875993) (lf 101717107875993)) (lf 13893198023) (lf 132507057873069)) (node (node (lf 8412526040113556504708) (lf 3506547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 123709622509769) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 17249018041) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1105925) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691405495) (lf 12765570287955625001034)) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3277107) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 117659958689846) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 53330676293663) (lf 3539287) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455804051498) (lf 139653010145376) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123709085573325) (lf 62129856897103))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 14630469637) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 53332555816989)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 92369177608216) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 1585320401457348688)) (node (node (lf 2214830107) (lf 3277113) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579116744491030) (lf 128655343566906) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 61030211084331)) (node (node (lf 8264866511433774596240) (lf 3162467) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 16644964464) (lf 68723839311931) (lf 68723839311931)) (lf 679955) (lf 140203907735727))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 10200743943) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 3473689) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 98967321215016) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 12684894365) (lf 3178821) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542185) (lf 117661166649416) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 1540282755446358038) (lf 132507192107241))) (node (node (node (lf 1695903) (lf 141303956119745) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 15033491552) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 69825498701855)) (node (node (lf 10330428896601853558792) (lf 3309861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827497320592) (lf 102266661453876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262138234951729288) (lf 7181459491)) (node (node (lf 6375858207) (lf 3342667) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184565) (lf 16644751446) (lf 136902151184565) (lf 136902151184565)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 30239724216359) (lf 3187075) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 119311441666201) (lf 9445818464107209818288)))) (node (node (node (node (lf 1089541) (lf 141303956185305) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 10201636888) (lf 31339370061863) (lf 31339370061863)) (lf 106115691372719) (lf 122610379350219)) (node (node (lf 82814444134824463330082835) (lf 3547567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 13422362641) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 140202699612375)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 12214648886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834533905444192282) (lf 2031844) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 132506252353743) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 210015244632126) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 1867909) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 68725718605853)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 105563317338136) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 1585320401457250336)) (node (node (lf 2214830101) (lf 3440955) (lf 2214830101) (lf 2214830101)) (node (lf 104465954168998) (lf 139650460008506) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 61030076801067)) (node (node (lf 2617548835) (lf 3408231) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 17047683198) (lf 68723570860077) (lf 68723570860077)) (lf 6107586627) (lf 1144046262788374702))) (node (node (node (lf 1679517) (lf 141304359002305) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 1135030266232520860)) (node (node (lf 118208171532435) (lf 3195163) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 109962437656616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1477220814650114056) (lf 123709622460577)) (node (node (lf 14832607389) (lf 3162439) (lf 14832607389) (lf 14832607389)) (node (lf 11511056563710617518104) (lf 13422608456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7449731147) (lf 62129722712109)) (node (node (lf 95119098552483) (lf 3441009) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021037) (lf 122610110881943) (lf 132507192074449))) (node (node (node (lf 270353) (lf 9482770506746634698944) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 1106022) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 119307280507017) (lf 3424553) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 50032947060803) (lf 15638241477)) (node (node (lf 14966595743) (lf 3342673) (lf 14966595743) (lf 14966595743)) (node (lf 106115288604825) (lf 15302606938) (lf 106115288604825) (lf 106115288604825)) (lf 62127843434573) (lf 139104127590605)) (node (node (lf 56628540137507) (lf 3416479) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 136904298930329) (lf 811059))))) (node (node (node (node (node (lf 286739) (lf 2039989) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3359103) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 1117015867454455960)) (node (node (lf 1450129) (lf 3195139) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 2031751) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3490133) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405433594024) (lf 139652607492186) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62127843418185) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 208915598770236) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218129416) (lf 12214902838) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 15033573472) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3424567) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (lf 5436448843) (lf 136905372803241)) (node (node (lf 123705863954585) (lf 3342687) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466222637226) (lf 2031718) (lf 104466222637226) (lf 104466222637226)) (lf 8265082710607389065360) (lf 69826438291535))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 16107217008) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 3162391) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 15302066200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3277119) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 15302393920) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 3422904355) (lf 3359083) (lf 3422904355) (lf 3422904355)) (lf 68723839311917) (lf 186923151409172) (lf 62129856946257))) (node (node (node (lf 647199) (lf 141304358904001) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 12885426183) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3211553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 11275124776) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013063) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 3408201) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719529) (lf 139651399532616) (lf 106115288719529) (lf 106115288719529)) (lf 14027448519) (lf 13429734148749316948012)) (node (node (lf 125906229469349) (lf 3391859) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 118761685827734) (lf 141303419347121)))) (node (node (node (node (lf 1204359) (lf 138555109966004) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 3473791) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216672799) (lf 51133398212635)) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 10201735192) (lf 11879686309) (lf 11879686309)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 102266795671606) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 1612349146651181126)) (node (node (lf 53328528793629) (lf 3424599) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638710399027) (lf 131956428636256) (lf 34638710399027) (lf 34638710399027)) (lf 101553901283135817486237712) (lf 69826572574827))) (node (node (node (lf 1105927) (lf 17249050845) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 13422862408) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 1810525)) (node (node (lf 1946361877) (lf 3293453) (lf 1946361877) (lf 1946361877)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3178809) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 123157785346106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 123708011454621) (lf 3473761) (lf 123708011454621) (lf 123708011454621)) (node (lf 104466155389082) (lf 16644915306) (lf 104466155389082) (lf 104466155389082)) (lf 712787) (lf 132507192090831))) (node (node (node (lf 7379454313395251101828) (lf 140754603065534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 17046741118) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 139103322218715)) (node (node (lf 84023517438318590189256710) (lf 3375385) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 16644243480) (lf 62125695688745) (lf 62125695688745)) (lf 963883583378350214) (lf 123710025113761)) (node (node (lf 12684861595) (lf 3440961) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558569) (lf 16644571200) (lf 35737953558569) (lf 35737953558569)) (lf 8707854109071898132676) (lf 130857723322538)) (node (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 1761367) (lf 13577312605488510795824))) (node (node (node (lf 1433735) (lf 141304224555201) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 69825498701911)) (node (node (lf 31338296188951) (lf 3391779) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 138549740404776) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 6375596059) (lf 3162443) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297257) (lf 14362132566) (lf 136901614297257) (lf 136901614297257)) (lf 14966972619) (lf 130307900350669)) (node (node (lf 8412526040113757855876) (lf 3539315) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 136904298930391) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597587) (lf 16712016089) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 12765570287955625000986)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 5167947843) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 3375413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 119858981978166) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 11584834534455804051482) (lf 1867878) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132505178595533) (lf 62129856897071))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 15033171973) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751483038) (lf 8389369947)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 98966247473176) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 1946378261) (lf 3309881) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 59930565173323)) (node (node (lf 8265006124671624773776) (lf 3195235) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 6107619411) (lf 140203773485263))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 10201653272) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 118208171548823) (lf 3490073) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 100066832859176) (lf 62126769446957) (lf 62126769446957)) (lf 40136939708425) (lf 141302345474257)) (node (node (lf 14832378013) (lf 3195205) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 119860189937736) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 1941613)) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 1540278906820018198) (lf 141303419363565))) (node (node (node (lf 1695919) (lf 141303419248833) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 1867783) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 3162407) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497287824) (lf 105565196386356) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769480) (lf 13060772241828601151522)) (node (node (lf 10805829787) (lf 3457357) (lf 10805829787) (lf 10805829787)) (node (lf 101716973658265) (lf 138552827412566) (lf 101716973658265) (lf 101716973658265)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 3219847) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 136903762043033) (lf 9445818464106941382832)))) (node (node (node (node (lf 73733) (lf 141303956185273) (lf 73733) (lf 73733)) (node (lf 31339370061861) (lf 11274616837) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372703) (lf 122610379350171)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 14362001425) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 3506485) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 128655075131446) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 87045020344130017658339344) (lf 3211615) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 16913301628) (lf 105016045559979) (lf 105016045559979)) (lf 123709085556937) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 210015244501054) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 835589) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260897) (lf 6510321741)) (node (node (lf 30238247673875) (lf 3490067) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452267) (lf 109961363914776) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 1585320401323032608)) (node (node (lf 4093911069) (lf 3506491) (lf 4093911069) (lf 4093911069)) (node (lf 104465954168982) (lf 109964048269376) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 13355938164705535475786)) (node (node (lf 2885984291) (lf 3424615) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 6107586579) (lf 1080995317913600174))) (node (node (node (lf 1679533) (lf 141304358969585) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 118209782145171) (lf 3244315) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645356941328) (lf 117659019165736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1477224663142154248) (lf 141302345441441)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719541) (lf 128656283091016) (lf 106115288719541) (lf 106115288719541)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 3457393) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 119311441649815) (lf 132507192074417))) (node (node (node (lf 401425) (lf 9482770504547611443392) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 15704580202) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 119309428007063) (lf 3457321) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 123157382692916) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 15638241445)) (node (node (lf 10671579287) (lf 3375445) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184553) (lf 14630568026) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 56628540203047) (lf 3441021) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 136903761928345) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 2072805) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 3383707) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 1794139)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 16912539772) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 16644472884) (lf 3959840803) (lf 3959840803)) (lf 113813212455107) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (node (lf 9150418326558640242840) (lf 15302656096) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62128917192781) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 208915598639164) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 12483338298) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 1677893651) (lf 3195149) (lf 1677893651) (lf 1677893651)) (node (lf 4228243499) (lf 1867793) (lf 4228243499) (lf 4228243499)) (lf 1026930679425286276) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3473719) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930791) (lf 105565599039546) (lf 34638441930791) (lf 34638441930791)) (lf 5167996997) (lf 132506789159081)) (node (node (lf 123708011454623) (lf 3375457) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466222637210) (lf 16912449638) (lf 104466222637210) (lf 104466222637210)) (lf 8855378520966094717072) (lf 69826438291503))) (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841543503907) (lf 2031621) (lf 25841543503907) (lf 25841543503907)) (lf 11806208975238779568160) (lf 8389369933)) (node (node (lf 47832446984211) (lf 3211543) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 10201382936) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 141302345490649)) (node (node (lf 85837127663781805736280084) (lf 3350935) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558581) (lf 12885737536) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3391851) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 186922480205844) (lf 62129856946225))) (node (node (node (lf 647215) (lf 141304358772929) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 12886007872) (lf 129204361715875) (lf 129204361715875)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 1253401) (lf 3244321) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 128654135607336) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3424585) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719513) (lf 119861129461846) (lf 106115288719513) (lf 106115288719513)) (lf 14966989007) (lf 132507057873125)) (node (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 999917878962077846) (lf 141303419314385)))) (node (node (node (node (lf 1335431) (lf 17249018089) (lf 1335431) (lf 1335431)) (node (lf 819747502366670982) (lf 3506559) (lf 819747502366670982) (lf 819747502366670982)) (lf 96111964126363120197550110) (lf 52232909905995)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 11274616849) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3211569) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538930286643) (lf 105565330604086) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 1612349146651181094)) (node (node (lf 35736342749209) (lf 3473751) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638710399019) (lf 16644833376) (lf 34638710399019) (lf 34638710399019)) (lf 101553901350691461298487312) (lf 62129856929839))) (node (node (node (lf 73735) (lf 141304224653533) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 14362001413) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 6510321755)) (node (node (lf 3556974613) (lf 3326221) (lf 3556974613) (lf 3556974613)) (node (lf 7449600047) (lf 2031633) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3211577) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 15302344762) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315529805) (lf 1925227)) (node (node (lf 123708011454617) (lf 3490145) (lf 123708011454617) (lf 123708011454617)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 745555) (lf 132507192090799))) (node (node (node (lf 630801) (lf 140754602934462) (lf 630801) (lf 630801)) (node (lf 32438747488291) (lf 139271) (lf 32438747488291) (lf 32438747488291)) (lf 106115691421873) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 3408153) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 138548666662936) (lf 62126769446959) (lf 62126769446959)) (lf 963883583311200390) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 138551351017536) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 52232641470535) (lf 1657386792661942320))) (node (node (node (lf 1695879) (lf 141303956250849) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 53332690001951)) (node (node (lf 84626873552489231146975240) (lf 3178789) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7084346957107568115856) (lf 139649252048936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 16040714443) (lf 130307900350637)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 123709622509721) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597603) (lf 16712016057) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1089553) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 12765570287955624935450)) (node (node (lf 3422773267) (lf 3482023) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 5167980613) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 3391797) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286613) (lf 123157516910646) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 11584834534455803985946) (lf 15705342058) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085573321) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 15033475168) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 6241869853)) (node (node (lf 810733704834072708) (lf 3260687) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040468655) (lf 100065759117336) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 1585320401457348640)) (node (node (lf 4093878299) (lf 3359035) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 16644522042) (lf 101717107859607) (lf 101717107859607)) (lf 100344827939109294114947140) (lf 59930565173291)) (node (node (lf 8265006124671624741008) (lf 3228003) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 5839151171) (lf 140203773485231))) (node (node (node (lf 9887797121271134814212) (lf 141304359002353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 11274616839) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 139103322218653)) (node (node (lf 118209782161559) (lf 3522841) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453641) (lf 123709890896033)) (node (node (lf 12684861589) (lf 3227973) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 123158724870216) (lf 31339638497305) (lf 31339638497305)) (lf 5302214727) (lf 68727060930667)) (node (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 1540282755446259734) (lf 132507192107217))) (node (node (node (lf 927837191354318982) (lf 9482770506747171700960) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 1867911) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 69825364451415)) (node (node (lf 10330428900450345582600) (lf 3227943) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827363070096) (lf 109963242962996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443753096) (lf 15906709733)) (node (node (lf 10805829783) (lf 3178833) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280873) (lf 139652339056726) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 56628540153895) (lf 3375485) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 136904298930377) (lf 9445818463007429755056)))) (node (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 31338833158153) (lf 11275378728) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117047) (lf 121510733373595)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 14362484822) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 131953610063926) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 87046200935750735069642768) (lf 3244383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 17047519358) (lf 105016045559963) (lf 105016045559963)) (lf 132505178579145) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 1089638) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356228145) (lf 8389402717)) (node (node (lf 47830433718291) (lf 3522835) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 117657945423896) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 6241394717) (lf 3522875) (lf 6241394717) (lf 6241394717)) (node (lf 101167352037526) (lf 117660629778496) (lf 101167352037526) (lf 101167352037526)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 6644080675) (lf 3457383) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 6241804309) (lf 1144046262788145326))) (node (node (node (lf 918828892453732484) (lf 141304358969569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 118209782210711) (lf 3277083) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 119858042454056) (lf 106114751783085) (lf 106114751783085)) (lf 1477224663142137864) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 131954818023496) (lf 101717107974313) (lf 101717107974313)) (lf 7449731143) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 3482023) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 122609976533143) (lf 141303419363537))) (node (node (node (lf 663569) (lf 9482761497348356702400) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 16107044871) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 3522857) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557187603) (lf 15302295604) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184537) (lf 128657491050586) (lf 136902151184537) (lf 136902151184537)) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 88858040197222780681601030) (lf 3473789) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 1117015867454570696) (lf 203416228479026))))) (node (node (node (node (node (lf 548899) (lf 2072757) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 3408255) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 17046757502) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 3359063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9150449853405299277976) (lf 15033221216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192777) (lf 1957999))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 12885426181) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 120960977551514)) (node (node (lf 3556941843) (lf 3244301) (lf 3556941843) (lf 3556941843)) (node (lf 7449468971) (lf 1867921) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3506487) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 109963645616186) (lf 34638441930775) (lf 34638441930775)) (lf 7315497035) (lf 136904835670185)) (node (node (lf 106113677893785) (lf 3408225) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844155546) (lf 17046683750) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 110620845065368920025317422))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747504683) (lf 2031749) (lf 32438747504683) (lf 32438747504683)) (lf 11806208975238779502624) (lf 8389369885)) (node (node (lf 47832447049751) (lf 3227927) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688749) (lf 128653061865496) (lf 62125695688749) (lf 62125695688749)) (lf 927851487757353094) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3375425) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813353) (lf 128655746220096) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 131407411765419)) (node (node (lf 87650737709102135901454371) (lf 3441003) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 1531274456344330260) (lf 1657386792662171728))) (node (node (node (lf 9961593105864873607174) (lf 141304224686305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 141300197630113) (lf 53332690034719)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3457353) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (lf 16040730831) (lf 132507057873101)) (node (node (lf 8412526037914533249156) (lf 3473779) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 122060220711062) (lf 141303419314353)))) (node (node (node (node (lf 1597575) (lf 17249018073) (lf 1597575) (lf 1597575)) (node (lf 819750800968704134) (lf 3539327) (lf 819750800968704134) (lf 819750800968704134)) (lf 96114251522628260181950494) (lf 52232909840411)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 42336097181763) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 3309873) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 109963377180726) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 1612345298024710182)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064487979) (lf 138553498501216) (lf 33539064487979) (lf 33539064487979)) (lf 114912858317001) (lf 69826572574823))) (node (node (node (lf 188423) (lf 16980484317) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 14362386518) (lf 101716168319113) (lf 101716168319113)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 3557007381) (lf 3162383) (lf 3557007381) (lf 3557007381)) (node (lf 11879702699) (lf 2031761) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 1286173) (lf 3227961) (lf 1286173) (lf 1286173)) (node (lf 11437233557518980268054) (lf 12483084346) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 7084274890716363292816) (lf 3514795) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738222026805) (lf 139653681234026) (lf 35738222026805) (lf 35738222026805)) (lf 680003) (lf 140203907735759))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 1105937) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 3424537) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 139648178307096) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 141302345474265)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 139650862661696) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 129758144315562)) (node (node (lf 93469629776035) (lf 3342701) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 1540282755446358086) (lf 1657386792527724592))) (node (node (node (lf 1433759) (lf 141303956250817) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15033171975) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 69825498701903)) (node (node (lf 10330428900450345598996) (lf 3227941) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855234388183685070992) (lf 100067638165556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560226109437932765320) (lf 7181459523)) (node (node (lf 6375596055) (lf 3260747) (lf 6375596055) (lf 6375596055)) (node (lf 106115288703145) (lf 131955757547606) (lf 106115288703145) (lf 106115288703145)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 56627600613411) (lf 3449251) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244527) (lf 136903762043081) (lf 8892402629997261095088)))) (node (node (node (node (lf 873787397950718084) (lf 16711884985) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 10200743941) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 12765561280206010400794)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 12885426193) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953832472922519257092) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3424565) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638464533) (lf 15302311990) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584825526706189451290) (lf 16107995248) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 132505178595529) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 210015244632158) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 1867781) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 810733705035423876) (lf 3293455) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 6241361947) (lf 3391803) (lf 6241361947) (lf 6241361947)) (node (lf 105015642742935) (lf 138550948364346) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 61030076801099)) (node (node (lf 1335331) (lf 3359079) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 16913465468) (lf 68723570860085) (lf 68723570860085)) (lf 5839151123) (lf 1144046262788374734))) (node (node (node (lf 1417373) (lf 141304359002337) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 11275395112) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691323553) (lf 1135030266232520908)) (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (node (lf 91880723694654925561987088) (lf 105564391079976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1477224663142154308) (lf 141302345474209)) (node (node (lf 14832345237) (lf 3342661) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 15302459464) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 62129722712141)) (node (node (lf 10773096719422698307588) (lf 3408241) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399665309) (lf 12617996332616565440534) (lf 141303419363561))) (node (node (node (lf 139273) (lf 9482770506747171569856) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 835591) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3408169) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3211601) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 123159932829786) (lf 136901614280857) (lf 136901614280857)) (lf 1712209) (lf 139104396091565)) (node (node (lf 56628003266595) (lf 3391869) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211743) (lf 123709622395033) (lf 811091)))) (node (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 12080021509) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117039) (lf 122610245001371)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 14630469649) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 140202699612319)) (node (node (lf 120407060603027) (lf 3359031) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 16644489270) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398212802) (lf 128108474212521)) (node (node (lf 87046201075363972919820304) (lf 3277151) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399583387) (lf 15704342630) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353741) (lf 69826438324303))) (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 15704563818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356228129) (lf 6510321693)) (node (node (lf 30238650343447) (lf 3195157) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 119856968712216) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 4093878293) (lf 3277117) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552431766) (lf 119859653066816) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 2886000675) (lf 3506535) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 6241689621) (lf 1144045712696787118))) (node (node (node (lf 647175) (lf 141304358969537) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3490077) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783081) (lf 123156577386536) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 16644636744) (lf 101717107974297) (lf 101717107974297)) (lf 7449862223) (lf 68727060930637)) (node (node (lf 125905692565667) (lf 3506545) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 122060287959238) (lf 132507191877809))) (node (node (node (lf 1187977) (lf 3162371) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 16107233392) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 69825364418591)) (node (node (lf 101715631349897) (lf 3162411) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959873587) (lf 12080431156) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 15906676933)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 136901614182553) (lf 16644784218) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 88859811084653856798556166) (lf 3506557) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 1008925627905540248) (lf 2072825))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e26c6c78f096a362e65b88369b13030c1a68d3107f234de69b832c9b0f1c5c3fa4d85865a301419548b39166019a6c1c4b51b03173c4c689bd93ba26f43854d7f8d7626b64d789ac9afb1d544104d6f802604a468f4cfb982a1cf2448c8910ea635ba4c3ccfb0671226e4c3889b13ea20926bdc62b104935e61db88249aef22444fb8cee9aeb32c44d24d73839a09b26b8c8911adf27dc4104d6d8782359a6b5cc1f13e935a63c788370f8e280e50189d5940a27526b3ccbf104935964108d63997e20da6b0c6b5104a357e62d89a69abb020403f80d506da041a6adc7890dd21c2a6acc2f70631355e3c3884a887710ec35a4d558f0e20da449c9bb1126354e50488369aa31ef43a44c299852019a6a7c1d11a9b02b418e4d4b83ea1c326a4c5870d61351e0fa87fd0e1a316662c89e29a8b0cac6a1ca09124727bc4914d41941234fe4f789ba9a7b03541b281069a7703540834d39875e0e4a69bc98f135e249a682cd050656278c4fc892093c3226c4f087fc999726244fc89e292fb332c4be4d359a6a2aba659ccb31a4134d64008aa69a67066435a4d3181861742697c97b0186226c4c385d09a4b349418d4d2d85aa1f22695c7870fdd34a62d585c09a4f19843584d259962244a691c78b106d34862d585c29a3f146c314494d941e111444cc899129934763cc870a9a3719ac41b4d19992a209a68bc5870f9d345625a870e9a271e643864d1186b611ca687c7870e1934360618d0b87da0cb2684c63d1041341e0fa870e923f247c50288ca9a0b0bfc3fe44d38ba6134c078488393e6220a5f5cbeb00cd340e06185d29a031d0439e85270a0133fe054831a98c702b46314cfd875e111267dc1ed0e19228e451805499f3197c3714cf78b5633d605685c297c70fac1d1488191022f8a679c4b50b9d2f0e5e1897e99e327fc44b85c299df0f044124ced85f233ae056831a99d3019c3d388b71342274a673c24b04a2184c308810d022213fc27d8bdc92d727c44b543e5890e14e425343e387ca015c1f14ce5904a27d444d8a0317a51dde2cf877687bf0f841ef4ce386c60ce2670c849109a10846084cdf8a8a128266ecb850bd62da266dccdb16aa17ac5a84cdb8bde17d45b34cd98a8a129a66bc355007e03d266ac66516fd138e2f084e30bcd19460ba818108dd193e328864e938715b42b087f28c1b209c4fa889b1386278439d860d0ff9214620f87b110a1165e3d785970fe5334e20e884c99a30de4667c1ad020d24562fb86e491ef23dc48a4ccd8fea0ad43f54ccb9122269c35a4cc9840a0cf24b3c9dd12cd331e34684c30bc933161fc88389987319c5164cc1904232fe61e89f498a71e3c6294cbd8f52303a47bc9f911ed32ee3358cb987f220ea65bcc2d0b9d32d64f7898a99672fdc2e74cb1940a261a657c067081a22d44e88942995b1ba4655c4b50e1532a646189f111c1320e2a88c8298bb008400e8c5c9173268c447c067111e22e2653c3b7072525864db8a0512c132962d986610c25328e24284c6994304a41d54c9f8ee2017264ec2bb074523f644c88fc99371e8c41b48f993de23e264ccbc110491dde3b887f48eeb1dd43bb4c97883a31525e0cbc1122d32565e0897e9927104419d4c91884e0e92647c66b107532361a1833a991720dc61e89a4991332044664c87857a01d25f8cbf11405321664089489907154c41b4c8193f2245263fc5e90bc131f634285e08eef1ddc02e48d3935e234a63dcc2b107131e6347884c98ef0eb41d24c758f321c4a639c91f140a251a46bc9f111ad31c641d855f107131be0338115116223664f988d898db173c2ae883698d71e5441b4c6985d611c2633c021003a318a632c7af0b321fc2631c5ab0b8923ee1d88824912b225447d4c618ffa244c50289e098bf1a5c28a86288ef71dec02e4c5d8c7a172262dc9f913ed316644889b898af197c2f04c5586b60cea629c89b140620e2628c36b0679313e28b8628923b226448e43df87be0172626cc411489225e44b898298970c74624c983188f26bc48d4c4592c6310e4fc897c9883200451b4c3f8956179a61eca05140530ee34c85e6987318bc4124c3789661c2a61ac5990dc523d64f688f498670e4449ac89b126930c600f801d063925a644b8968985f12e42e7855f0e1530b64c58c2b93de2822614c8b312bb27b44ae4c278dd21ff2612c4ab0e15308e46e890593a22412610c2f9076e0c6260fca05136d30762d687fc98370a6c1294c1988f21494280849712d627c44a84c118ae2304260bc2690ea130564fa8c13940a270a608c2c100e9303e42d8848981b14f43134c0b84b20e9a604c7af180f21544244c05818e03145e44c0386561c34492c925180327744de4bff88561a8c4294bfd825218925fdc0c306592fe60fa832a97ef2fc44c34bf59122245418d4885910a029c441800897e722444be85c297e3226c4bd464f8c9e01725f7c74b0ea20a5429e805c97db0af40e74beb91622fa602a8be7910a22925f2c7890e192f8e43f800897c3145c3a74bdf815e2f76004805510fe27c44514bdb801225d44f8887e97b3281448f4bd78a2a2f5634e862097a7100c41c4bd18782208a5e7c4bf179b14442454bcb874218925e4c1f903f62f1e0048067110627cc4584bc59162019a5e1c8211783224c4fd4bbf890e1d225dec0d50bc5) (q (ReplayFast.packedGroup 6 0x5a4f3ca85002d2796538801693bb2a0c00b49d1950e005a4e5ca7b002d26d653380169367296c00b49b194a6005a4d7ca79002d268653a80169333295c00b499594c2005a4c9ca4f002d01ae035801680d301a400b403b8076005a01cc039002d00d601a8016805700ac00b49459422005a036c06d002d00de01b801680ab251402a4009928a0022033c9a100cd222e4d0888a91532744454488d93a22232444c9d1111125be4e8896e916f27b445b488793da221a497c9ed125d23be4f688ee918f27b446348a193da2282379c9f30de5263e4f989ca92db27cc4b6490193e6240245fc9f3117d22ee4f888ba928327c44a048ff93e223fa479c9f111e5230e4f888c291bf27bc46f497393f237120e3c9f9038d253e4fc8994926f27e449b48b5940a22d249eca05132502664a780989223253c49e48d5929e23520a2c9af028922b64d788ac921326bc4cc48eb935e263a29ac9dd0a690a064ee82808ffb27ac3fe48e993d21ff246fc9e50ff922f64f387fc8de726cc37948bb93621bca45bc9b50de514d64b9853486132444184428192120a020e3c8eb038d22d647481c6828b237c0a24099917a0262456c8bb0131019e45b8066915322d40334055915a0152453c8a700a92236454805480132234004488b91160022444c8890011221e4438008980b00bc6024bc980622f22670c03b19c121fe00f887e9b931e246564c758dd231d26aec37f1c01337e1bf8df899b30d946e54c1990c62142065c02f01950b6603d82d885b701ec16d419b80f2066a0cfc079033d067603c819c85af01ec16b41d7803e075a064c02f019107fe01881fe83fb00c40fe42018062080225dc033097512f601984bc892f008424b458980423062020c07d0b11006e00d80408b1b01f42c6458b80fa162a021c01b008502c600e80b099470a146ff4085810a37222d4c5f31ab9169e01d8ca2805300a466f45a5805233622d1c0850b51133601d84cc899300ec26444cb8076132a263c03b098d129601484a4809700d402542f5810a168a177c0850b4d02d604285a4804b009405a408381060bba176c08305d90bce04182f2835f020c17a4081810206ba0dac0810369011e01a8046809300d40244c1b84e2306a0d8c0810361304601d8c1081bf00dc06f40e1806e0382107c039041d038e01b80e2894300a425040b7804a02da178c08305e107ae01381ea836702040d9420d80720832108c0390421082e01c820a894f00a425344a38052128a254c029095107a601381e883cf009c0f341e5804e07926f0c0811bc10276012809c9b6f14e46db43e580520f92729c5eb0bbd21fe37586ed0012075c43f89f111d939460cc83530889393e0ac865d1c9b016c1f44e4b808a041a613c6e30dba06b43004a03940620e24f1c9f913c6309a724c5150e91391e0d384729c8b15cc2b287f29c871fb42b387f49c830d245fd49c993ba272271fc045021138a60f08240922f27bc48b49c593f22712458c14708d92296716879f00ce22c44f988a51c521d743ad80549c7b126c2454e3b82fe0e9271cc59f0dc538de3b3876900b938d613083a2915f22bc0334e338a121d22718c28904d938be25a89d49c5b190c715c3c9104938a6411882107920f1c32080549c4f0ab4155832a9c4b102c711c671107538862048bea9c3f050418d48ab80aa26844554e1d8b66173a70dc1570dbd38663aa88228db31b643fa4e178fda150c3f94e1582f211c2709cc5b1311376e6ed87c69c23348c65f8d7c9107220c0044be785ae01545f3890c92ab27b44aa4e0f853e0a741954e0d84ce0e8a705c7870f9138261d683a29c0f1e3c68d4e0592ee254e4f989529c0716cc4c5c9ef13161742700c7270bf6207204ec09d029202d26ffc1cb03d137f602281009bf707341d14df9808a17ec0834df78c5e20826faccbf104527de4fc89f7104537ce0fc86ed0e1937c639385ef103937be3328ded8f3220da6f5c269074537a626085e29bcf0eb42354de58d32214a6f0c173028e06c24eacde10e1526de4ea89b69bc71c9c40e4de18fee174a6efc8730b421fca6eec7c91bb7208c64fcc5b13ad2fbe1d583a302962fba3bfc773193d1df63be805b0efd25664f889589bb30bfc20183929baf0fcc5864d379a6e340a6eac9fb1352190c412813b0d69374e2058dd18cfe20ea6e7c7f9137a20e263dc711137731ec4dd46558ca6195402e422f846208bc27a445188be114419c4dcd8b0e1e243aa87c69b97106c068833a9b93150c2d14dc786960bfc1f6832a9b8b278c3fe4c8789a21ac2601c6e91805307601c8c869307260c60e89af13d1370e3d884291095370617087b10fe536fe17c82f7161536f621786a3109936ee54180749b7306042f34c59896a1ff462c870a915f27c44574db7890e146a665c7fd1996173a6dac8531092105c43e4db380ce032445a89d1119136c617c83189b5f02e42e94dad884e0d026d5c8211b5332542e0497f93de25fa6d3ccb50b9d233e4f788ce937b26f45054da385ee33bc1a28da292cb27bc4b24da58dd21e646a54da393f6248c1964929929e24a26d0c013013e347a6cfc7870e9536761bc84689b37066435d4d998956177a6cbcc01131930ae3fe8837185627926cac4ab0b9d364e50587cd13b727744ed4d91896a161c26b4c479306311c18d4d8f87e6) (ReplayFast.packedGroup 6 0x3c0c5868b110be63b6a78fc0af063d3c0e77f86051e063c1454d8f1591522f1446e8f149e0b17cc74d4f0394c63bbc534490592fe3bfc41d86710cbe20e41538c8f122e181417c8db11d963a2c18d8f1b03a602b446d88dd1e063c1448285f304aa315c2f08ed501aa29744434f1d8cde19c45748f178c0a3c5a78dc2f91d960c6c78cc0a702293c5e31e8d7913f6245c4bf82f9076e31745408aad178a236477f8f15822a3c4e0578f11863e170c787c1d31de53bfe2d880a70b853be675b8eff1df23c22786cc0111793c2e390881c9e1320045c24c6d8cfa31b265bc67d196e326a77ccef91e0320045704ef987e63c1c77c8355068618f46bc89fb12fe317477689f513fe26b44fd8cb512fe100c17c8f010cd616ac2e886b10b9e27840178dfe9e033b6c4098f009df318f46bc89ff135a27d461e89fb196a245c4bf83f3080a100c20382f9076e30c46d88ecb1d160c6c0e980a7015a3be2783c80116853bb64008ac29db73b6c2d4880116d23bb458b4ef99e123c1c54b8a631df13c2633585ab0ba239740178ef89e0f3c0c2d48f0510023bbc58b4f0594d22a6c77c4f039512294477c4f01900220742f98b689dff2ba45c683f3080a100c20383eb103e0e2431e8d7913f627d44ff8d3f187a26b477d834306aa2a045568b4b163e2b2c77e85538d6a20dc35881890aa611b423888af051a23841f3812f03353bf61f5865f0cd620d45b880d5067e179c0f684ab0e222e8a77dc63d1af227fc4d689f5187a27ec48b897f080a101c17c83b71b623b2c7458c310636074c0538a81155a3be62498a9d8cde2a72249c8af09262f1277bc0ab01e9124e451849311053bd63358ed09de716bc2d888829de307341354df9880e37e262bc921140e0cb441d80b918ad3bbe1be85f31ddb336406a85e106760cf434b8419001a082a642c3af19093bae2d58b749dd32d3c1f68b229dcf311c6904ee5865a2c7a771c3931dc3042c31244938b5e124c2e04edf900a2e626ebc32d1c4e375c0654a9d99061ac22d4ca95151616a454e4edd96921e3c5a24c23822a308c12a4edb86fa0d9c55a4ed983da296a76bc5ef09e93b562d786ef11bd32160568e51190a0c6a769c25f0e953b462d585d09d9f0ebc0c884449d9b16ac46f4ecb85f20ed4764c0af06353b1e007800b00713b1646c890104aa0e5c045811489bb00fc26e4ec38f322e92637c2a718dd3b062b58db69d7f3ae41c94ebd8dd61bb45e34ebb8f162f4a75cc911141d3a2e17c8e8a9d6f3aa475acbb71d6720045cd4eb18f1e2f4a757c47b092d3ab607888d513813aae4b388d0989702b46258cf49d532014753c7ff17313a962d785b111013a8e31d85809d4303540814e9f8b76221a74ec56f19b21a9a74dc0d50bc13a662dc89729d2f066c35d4e9583e607bc5e345818b021ac2749cae91cea2ec2748c2d508853a3e1b28e8d81aa0cea745c3b303aa0c62100c223044206e41004e8992b22542743c5bb0b72043c5e34e859752161c5ad4e83900a20045db4e598b562824506897f196a396446f4e818f1e322c6a44e7f985a20da73ec62d0b8539ee44c8a0e9cf31ba46c14e7788062fe273ac2d506a2110a739c71b16b130ae3748799185539c650388369cdf1ba45d14e6d972a1ba45c94e6b972a1e645c94e69880e10145f54e678f322e8a732c0b90675398e3cc8afe9cc304445ee4e5f910623140644c298066101441b855d185212f272ec07d00f21ae272dcb8516d219845bc4e59935a173c6ff86b093d30b544f44e57892e00244ab4dff8902153c2e185c1014e13442948dfe9cab0be44b94e01910e236a6ffc49712a2256444086ed097937e62028db29baf231c4594dc592e6281a654c161021a04440cd8ca90191344e0cd8ca3911a239a4b7c19b0a0625bc4734c7391c2066a5c1c97f132d2a1e2d685d0950b2a145438b770cea2d9a543c6650cd62d92542cb9116ea19845c14a8385fe0caa53fcb8d0c5e2dfa53dc6a10d46003a53cc5650ade13ca53ac26917dd29c62c2857f17d529ae15d82bf039d299e1348e370e95299671b874894c301cc2b5875113de09aa52fc03b006e178a52dc6e91a25295e06f85e29487293c5214a5387e6100c5864a4f907628fc6eb4a4b8f121cea524c17f0255290e5928cb9161528965128b96947f100c41d4a3d80de1ef251ac06f0d5128be03680690d5128ae0c180e09453060c071407f80fe012a512c7551729288e5238aaf00b9288655f80c31625287606d833a9433020c14782830e9528566bc8afc94272f044114a1180b204aa502c74913de1e124fccb1f1366073419c49eb839627aa4f9cb1706da2b0a1a5c3ed0696110a4f8c517091527be3a482890ea127b60cc8357089127ae14281e493d30bfc1f6834b03ea0cac4f3cc730885005e521801693cb28bc4f649dd945227aa4e8ca2313d1272e52489e6936b28d44f249b3948e27724d8ca4b13a126be51f89ca934328ac4da4999944226ca4caca191361264e51e89ae928b28e44d04077943a266203aca25132900d650a89928047008c01a402b942600aa00cc0191289009e0138ca28097008c02540478046011a024c0230091006e03b801a808701dc021401b805a006a021c02d0085003e0078074801b003403a400b801601d200bca7f002d27b6535801693d7299400b49e994be))) (q (ReplayFast.packedGroup 6 0xedc6bc89fb122e3dc44fa893512fe19bc2028407157e22cc46c8da7014e02bc08a83971d2e0924779888711be3cc623d85c09d2f0be46bc83b7080e02bc33784051152239c4fd89171ee227fc4d683f31d2d3abe58e8ac91e0a2dba6d3cf711e212a465e0831a843b3df46d38f6713ea30f441b8f571ece27fc4d689f5187a27ec48b83f3080a101c10e83b30c7a28c210ecf6713fe26b47b589f5187a20dc17c83b713f6245c7b8896512fe18f47988051015e0c7c10e81d315223abc7c18abe9d5f25fc4a98ef311be3abc2e34a919522170c7798abe9e630be41db89171ee20fcc20284071e623d7c35a4da79ece27fc4d68f6b13ea30f441b82f9076e27ec48b8f71127a24d4202840718420c6c74581d31eae3e143178da69ed718f47b54f85876e0be448b831b015e20dc17c83b7122e3dc42028407014e3e0c55f8ec51daa220a7c1c7951f0320045cb4f7f89661c427bec3b705f20d547b38f7b93f63de648b8cea9ecf18f46bc4f3b98423cec7b349bd8f4612cc4de8c9a9eef16d42e74f758006022c1d982549ee7086c3e642d185a21d843e44f71803a007c18f4f6f8ebe1f1a03dc07b0f993db665a85d69ed701f403c86b6985320ec2038a3f185237e42eb4f699af2357c3584a7180fa29c2098c04f05f204e4098831f1ecf0e5c0e98254990b0d4c6424f618a463d0e3ff8eb29e6716ac2e74f1d8b0e1f3278bc93d13493c3e1aa8cff1d162fa273ac3af1ce93bf61f9883a87670be41d98f329df715a428d4cd59ec21882291c04d1e86207c43b843915d22e3466a834306aa0d1c58f8efb16fe148c7a64efb971a18f46bc89ff135a27d461e893513f634fc48b897f076e0be477d883b10720e4c1c88c710ce20a9c78b4efb95962ab45408a45171a0be420384051dfa28c454e831f0b863c3c55f4cd5971a2ba41db82f91df6335431e8d7913ea24d461e8393072220e441d82a71e393d960578d208c6318c47b24ca38d6a1ac40b0819b0b0a328a728c3af1ca11d5e2c187570f8d3d9608686129ec703242eb4f6182fe189a7afc19b1152239a7aec0b901e13d6e10483389c3f0be470f4c6f85f20c6c1c98391014e05ac6374f598c5a2dfa70fc3b51c3d3d5e53e878f14ed3d562998be89ea7240412a4f51891215a42634cff85f20ed467f4c8585f232127a7c3971e97090c3a54f439dbe2eda74bca711d2d2c4e2f080d515950136026873695bb0ee4411827507212afe203840517892a46641855d09b52a361f98a54950b14dc17a4a55876206642224a1b9522002c007800d13311cde58285a990022bf2026c04d1e49039e07386b48aa713e4308404d8b520e2475b881f009a1cdc56f8a8d14aa2b743178f4d1af20fac203840507e627ec4fa89ff15ae25fc61e89ad0cca0d0c2d68cf50aa51cde02685a91d6e0d1c1aa8737150a2ddc58a8b8d1582286c41d896f8c6625ba542cf4d16262dfc55f8a1b14db18f47a5496f997e35e239bcf23009a0d541a88347068616a475b8405080e0fac1c4881f0a4618f46bc89fb13ea27fc49e8c3d135a29b433288370cca25fc20382f90b5a237c30886130ab21cdc241810d0b821ad4358852912dd29b65368a9f16262cfc55f85531437197c7828a848a47101420382f916fe29fc5408aad0b5a19946bc89fb13ea27fc46f893d187a26b43088613106e156439b8483021a223c454897111ce140c0cd85230d6d01362d482f91d6e0edc0268adf151a286c52a8add0c5e19947a68d79080e10144fd89f5122e24f461e8db1063620dc6d3c5ad014e237c30881bd1e8501360268f2298e7282425a8da6809b16a40268eb69463397454e86b5115e04e4639404d85f20edc0268f4d146229b454f863d1af227d449a8c3d072220e441d8c71054e19c46194f4d8c5e19947a5cd791e9332fc41d4cd58c7a35e44fa8c3d19aa20ea026cefb07e6101420382f9076e18f46bc89fb13ea27fc48b893d187a26b46188db11d963a2c18d81d3014e02b47a286650b5a20dc30888df0ab21cdc241804d149b140c4b88055149a0022026c04d0a461adc0cd88e1115e3d1e4008a729e8b20045bc4f438ab2120c5e3416782ce023c08a4f4183ea1c4279fc29f04413cf60b8866917893cee0b48f2691ef0754745827911ee088a79cc00d00ed3cde00689b29e6b27fc4d686b48b0319042c045b7811216dc2e84e679cce2eaa799c1d5063d3cc63378a9d1906190468986b89e5f1cd412a4f2d9b623a2c795c1d317b93ca62db808f0ba13c9e17c8e8b0636223404588dd022916a62d48f2597723be64008b9c8b533adc77c85a91e473c245c64f2185f227ec4fa891711be24d41c98391038a1ce412a804f03aa3c6e08a8f15814e0c7a781c2f9076e30cc6388a09140e245c62d89371d963a2c6bc83930c8a3c6c46b88a298670be41db88a9115e23747818d791046191432388a31d1609d461989129e070be44fd89f5122e24d478d83928b530be41db863d1af227d449a8c3d07260e4441c883b054e16a478e49059e0a2cf22d4c63d1af227d461e883b0cde19c441c83b705f224d41c882a7072627fc4d689fb122e25fc62d860518ba3bfc2d48a8d14aa22a45e288dd022a02bc18f85c303763bca2d4c97f1dfe20ec33786710cbe20e41538c8f122e181417c8905068e0d441aa85a91512294478a45a98b52) (q (ReplayFast.packedGroup 6 0x2ec432f8403163e13e41aa8acb162627ec74d891716e219d45d8835515962c4c4fa893513fa276c4fd83f3169606b42018b1f106a2ab45408a450cbe0edc17c8e9b16e219f47c985ab13c222143e3875f0ec2288e7348f73076922162d58a81155a2afc5bf897f080a101c52282f90aee1b7c3268649144609bc78985291f7a171c76a86f111093c4e55f82f91e2639a27dec8d905f2014429485c7014e3b1408a81c5072d3e4e5568a81148a148a589cd791f0e100c58f8aad1502291432f8a930cfa25be74d8b7089f32ec45568a81148a0edc17c84f91226247449a8a011af2208c7c3875f0eaa2c4c5bf867912dd2c4e3158403163e10145568a81148e291432f86471526228c33e88ff16e231f42ef86210c4a036c244810b006e0e5c0db825489f30fcc5a58403163e0edc17c8c210636074c05184f913ea2c4c33a8fc2962724d417c831b01463a2c1f98b4b08062c7c2028407155a2a0452282491d96029c56581ad1d422dc433e85ab157e278476286ef110513e67458403163e2ab45408a450cbe0edc17c8d791046387c3af8e690cfa2dc41248b1289033adc1db82f91ea63e4c7de8bb1148a2a0455684f9107628245038917196a316c49b8d7910463e1c1c883930ebe1d5409b8be91146231446b8fc106aa0d1c56585ed16e212047a7c1671da113e65568a81148a13e41aa8acb0bee17b45af8b711bf316ac1d98a09140e32d462d85cf09623eda1d9ca630b56100c41b8d230f1e1e541d98fb7014e27ec6fc898a89f33d3c1db82f909f209245b885ed15953ef675b83b705f23d4c5d88fc510762824503891718b624dc7b88d7910463e1c1c883930c561d4c3af87550486042c09b8aad1756228c3a5874f11fe15b43198b7f0c4a1a145b885ab1f793f161f584031f8a0d0c1aa8a45155e2a045568b1f15960cec0d680b901aa2dc45318c291f8f282465a8ed09f8b100c1db82f91e9e0c6c0518b1f09f23f0e1248b71159606b47504fc1826e0be41db8f711842074c55688a311fe3efe12a80610c663c9a100c8f5005a08027dec8df038a3eee12a82990f79120665a85b3021e044446f80c9038a175c24088809f733ee418f4f838b56029c7c14fb985f2074c10d82550f9a0e5c2a781670bad30a62d582f9106e348c3c787950766028c05381091bf2012c2678fb713f632d446f85d7090230a27dbcd791f0e2a4a1d9cabf076e0be41d9831f03a62a4c6bc89fb12fe237c2e3847b0de52a4e32386451cd125be31b86391cd113e65408a930b662ab44b784f89863316c3198d7889f320dc3ca8c2103a63a2c17c83b7063630c455f8ecb014e18cc73488831af213e47d9c9f5127a1842549c4051d160be461883b71526281c62d89371af2208c55686470c8a1d545364a9395022ab441b87951a4610142038c2103a63a2c17c83b7063630c455f8fb313123b2c5498ec51af23ed64888a009f670be41db831b18b624dc6bc8e1f1d893d3e1db82f91226247449a8c3d140220ec41b8d231af2208c7c387870f2a2eac3a9875f148a2a045568e69026e3d3a750c3651d413ec644b88e89f5f0b342214f0f835a1b82675c35319d53a461f98e909d57138424284a29b272f1455f8d9289bb02b41aa8ecb1e1e067c2c1849519ae3aac26e48b991721a027d6cdc5107133fe01f85ab015a0d5417c897f119e245c46f85c501e20c7467f8e8b092a11ec05e8f2a9f230d447c84fab8b5a30aa7d4c8371a461e3c5cf4fa792ea01021c6c38d10713e964ed87c69f4702b466b407b80fa01ea7d0c4050ef71e5c41c47798ef21dea7cfc1ad06ca11b27cec96912353e6e24a84d69a7b06b42f68d3c9f3300cc01785d29e3f1e2c41c43b585f20ed478f4f979d362c327cac5ed1d353e4e7c78bb116963e461f98e911cf620ea7c7c35116953e3674d8b3c9d230ebc7484f8b8f9a0eb416284689d272d2c1d78e929f131c2c3fb85ce9b271e5c1658d929f0f0ee47c2c7611045039e5048a0d12fe32d44d68d2101ce3b427becd5f1041088615082ab04410b6645788b3121623d410082d904f20ee44114f539ea616a47be4d939b2620e27c1c0c90ba13df67a98b049ed717c474d4f6183ea2a0a7abc6ed03de1c327a9c04d1e493cee6af86b69e6b3cd46bc4f2f935a1ada790c4b509ad3abe35881650d753a5e2c285310f8d369e0e28f2e9b2b245c18d4a97815e125473445238c8a191c1688e68809b0134784852295270be41db8249080619143238e690766029c6fc8ed094db22ac48383b705f23cea531c3b71226247461e8a01106e35e441187950c8a191c3b08e688eaf10142038abf1cd21d5c7624a5d978a1e2c7a9404d8a4601347804a318b56365210ecc5b124101367b08523009a08747a683b705f23df4536865f0ce219bc335863d1af227ec4fa8c5b124630f441c8a31144e2a2454d8a930be60d1c62b4a31805e00c45288a6906623c1452e4a2785f227d449a8391054e0e4c4fd89171ee2019c4548bc5120e237479085b11de604540e98f1e920b2f046bc421d876e0be4203840507e608745298a27152e298c31e8d7913f627d44ff897f122e30f44d6824915722a7455f8f111462197c335890484930d54675421d880621bc10e865f0cd63df431e8a930492294452e8f0514d12a4e5448a931e0a2a6a124c4030cbe19943358eaf05f2) (ReplayFast.packedGroup 6 0x17e42f585f509ba00b41aa8a51142e0ecc7db8abf13f627f44fa897f122e276c49a8c3d0a460b4410d8f110ebe2972016c2f9076e137462683b309f2246c48e88d314023edc017802d14a202b407844f9880a101c1db82f904923b2c610831b1d1629440e980a715263edc64a8492876719f42ad855119b62af401f82491f3a136a098c2011f020be41db84f913f6245c7b889f5187a24d44fe89db13fe15741aa84050d5a3d1c3ab8eed04361d7c3b087550766232433c8abf1cd224040578131021a0512464c6ad0aba13e44fd89fd13b627d449a8c3d1e8e1d5c10d87610ebe0be41db89171ee20d5441a865f12de19f44648a2292df100c1f98eed0aa63e3452945539dda3b6c7a243b38cbe18ac1d9855284370be41db89171ee225fc41a87c719062afc29188c90b5a25bc6ee82d104360ed45f4496f8a521702464c407080a223c4d188b305f20edc48b8f71106a148c55f897f0d0216ac46f896f0a5223242e38ed50de2029c443496f85f20edc7b8852305a23c4a464c0531f79157641a8405076e0be46208f470eae13e44fd89fd13ea245c4ed8935187a3b2c610831b1d16074c053855d11921f1c3af87551cd219e453648c992fe10142038c830925157617c83b7122e0c6c0538e8b1d9618cc3228a6d1daa3cb227cc4030eae3d1c62083eb0cbe0e246bc8fb70c5618cc33e84f90aa70fcc78344f990e21b840d281ab10022c5c5bc8b6906ce189450e812a876721c478742d9814e3cb2100c3b705f213e42fc85eb0bea0b6426e8201107628245038917196a316c49b8f711af2208c7c3839107261d7c3aa8137111a23741d98355157a18cc7a743b385f20edc7b881371156241c61081d31f7d080617c83b709ba08041aa8a51142e2af46fc8aba84030be41db84dd0d5a313410089fb13ea245c61e824914a20ecc55e44dd80f22a244b78a98840335e431983b710461d547c382010ebe101c7c8888d09ba239c017802d14a229a40cf8ed101e623544c842d9876e0be453e8a4115562b245b78b5d06aa09242d58cff007e246448989e113f6282444a8cb1107628fc41b85cf080e10141f987050aba0b6227cc3b705f21ab47c084f910762824503897f122e34fc62d89371ee235e44118f8707220e4c3af8755026e1d5c44688ab17d2228c46e890712ee3d1c31985530f8a095475280610f2e0a8c46f8115000a029c45d87111b26010426885c48f8b245c0e981c5063e16f446f455380c601947ba811489f31d5c7c0855313ea30f441b87951a46207c27c86330b5a3d1c4fa82f913c224f4308848309ee30f441b8787080a101c5e2896d0a0620042908a05172913e67a3855313ea30f417c83b713f6245c7b884f906aa0d0c2018f9110022d0c5538ac316f206b46148eda8aa735e431985528c6f1bac46f45539f22100c1db88230eae31047a387550ebe3e1c6bc84f906aa101420382f90c8e2a4c531888d11561e5446e88c9120e20dc5048a07141632d449b89db10022d0c5bc8ac31db616ac7c18fb889f3101420383b705f23d1c620875709f227ec4fa8917126a24f461e8c2106363a2c41b8d2303a61e545e2890104aa0e5c099808b17d23b1444186371d0e154a3abc801154913e61db88230eaa1d7c6bc8f8718823d1c20282011cd21e5441b8a09140e245c49b863314d913761db8d7910463e1c3aa82010ebe10145498a630f2a29b475c883684031014201840705f2387c09b89191226225449a8c3d072e20dc3c787950f8a137412a89071206080403344dd83a606fc10f44819d6e0edc7a98481176229145408aad09f213745e0875706aa2b2c2fb85ed16be2dc433f867d116f3afc2d583b705f235e44118f870c8e19143aa888d114e2fa446e8bc51f4228245038cb511be24dc1c88393049a04540b380050ba612d445b4bc189ba2ab45408a45076e0be433a8ea116e227ec2f68917152f0924565475789ba2ab45408a451d2613745568a81148a0edc17c8d790c8e1914442891304922c4c565867f0bda2dc226ecaad1502291441a84dd0eae0d5456585f70bda2d7c5b8867d1f6e27ec4fe897f13b60b442918d29152e348252ec0af1cd113761f98405080e2ab45408a450d5a19e433a8abf115e2dc447085e90bda2d7c56584dd17823eda3abc835155a2a0452283b705f229744fd89fd13ea245c4ed893518420c6c74581d304923b2c56585f70bda2d7c5b8867d0ead29761f98407155a2a0452283b705f21ab46bc88231f0e1d7c7db86470cfa22345b888e70bd217b40cf8b5f159625be05682491912335a27cc65f09f229741aa834715962c7c619867512dd30ce5d88347163e0d545658aad1502197c1db8e9b16e219fc33e8c331d7f27d461e8a27107130ce7c78355159606b45568a81148a0edc6bc88231f0e18ac3af86df0aee191c5f48d9294bb13e45d88aad150229141db82f9186619e433d8ea113f627d448b8935187a308474583911f4220e40e98a5c9d4319ec33c83b705f235e47c386090c6e18e41c98be912222f145078fa098672ec45568a81148a30cc749c88513e930ce5d88aad150229141db82f91af2208c3af8647110a251c4898e93063609240518acb035a2c4c0b5867f02de0e4c5b889391d42248c7724b13876e0be47818f271d7e3e82442c3b705f224d461e83931f4231c40b58c3289f3)))) (q (q (ReplayFast.packedGroup 6 0x18cc2e14cbb987a32ea7f9c42907450ef61de83191fe309dc2214099814e02627f7c7a910f93fb605c8da29fd7099c1d54fe98ab61c2a6bbcd7712913f9e15b874a9fcb099c3a84fe3858210d27f0c26708520eaa7efc62b0dc13f761e083f905ee0d145048a0f1fb7245c491889906320cac10a8fd69fb318cc33a8f4919dd3f5e1e084429fab09b41d44f2b85ee0d141fb80c706593b260ea8f2a877f0efc76444b18cfa12c42e74cfd868a0fb467e4fd3907631c445c4fd187d20e927e7c6e911d13f363308d309f970bdc1a28fc9878202b431e8fc889a716ac0568bc10636244c48d8cb111a6134a623c0ad188e33da7e4c31b122e27ec6774d2f8b5a33dc33a8d2e9f8b17ac2f0491f81e2247c1974fc38ad2179a785c86f1e1516fe2df84d68f3f1e7c4574fc188160cb40b7883a9f7f022c0894f85878e3e127dec7190e053ee6332883b0c260fac7dbc10b07493e963228820916f17e445b4f9f854622ba7cec4790a013e5e7728926942f16b450b493f88a61b821e5c88d127e0f2a7c8c1271f2218a27c9c1270c493e463a383aa948f12d46814a17815a285a51cca4714713e361e983a2948f20045234f75882e21327b9c3cd07453dc63c486e91a8d3d3e15a80829d9f0fc47674e23880e388a707ce0f0f993cc642b88488a5714a42958d288287050c222813d027234820a1c143027e3482793c5f10bc106f633e81bc9e33288c2e94f138d122132788c20708320cfa787c2670e953c0e1fc832a98131a4c6044f0193b61f2266bc78f1bb9225e25a803f015a16ac48c89131236259c658889711a6136c67985c319ae15dc32f862b03121b8c40c86de9427284c18d434b85aa0d2a772c8eb1a0534962d580ad1a4a34c26bac5ab19e635d46a4497d833225f467b4edb90be2772762c41710be213275fc9e113e92fde2d58d3117ee33d2750c17d08613a4e26385e69d231db43b5805c9d0f07d4375832f018a221a6fcc05900ae1e0a6c9c5d31b17365c3874cff896a00fc3878cdb92c2136a644c72109e9312625b84b9178d31064dc870e9867174c4b98988985316b43168cf497eb27ec4114be58eca1faa5e0c5ab015a311c2e24b138b4213ca557c48509992aae2d086e6954f25cc4904aa38f0e1fb254cc14d07512a4e5fa892095130e9414383aa94fb0ec44f44a6d854606fc1294a6382f20202528c427074526d6551800d001626d2520c6250c52056429d805c944f0d8419c4a2380662fa447b40bf97b22784196832b0dd602ec05f8bc8942f0edc3198a03863631242e1496f90ca31e24a3c17b01bd23de2ad88c982e22f123e2c32d05520cba256c5b5095a174a379c71f008a13c2304c6e917c9012e75b83b31ea61bcc0258b990712207c1f1887308060fac5238aaf163e182456585f70bda06b41b2807f08e20a3417183e702b2055408080b901a203343e289f51af218cc5bf88bb0b321a1c61348bb801a003c01b47c596e216ac5af8cb10ba612d45d1404b97320ecc7a983891d6e207c37983e310e634d420183eb0f8a2c7c0258aca916f06b408448858cf2326a379ceb707663d4c44286f30c122e62379c3f308060fac3794609876e0fcc20382f90d5a02b412489131236247444b8a011af2208c32287530c1230f41f98b4b10e62ab454084cf0b4217a438b8b710fd616ac3c385c513c220dc23d84970cfa254c55f488597320fcc20183eb07663d4c3e286f3969621cc37947c59d6e0edc1f9840707660be47a986ad01ca02b41248a47155e2d2c48e8047140235e441187c50c1318245af47c590e634d42d0871709ea1bfc24f87eb0fea1e1c174805d03561b9c372862b0cbe358c6bc46f3963e3e7c5654609955a0d5448d88d3189a00fc2998cd7027a067c47188f717d1157633c88368aa719d45b4404b835a0d94238828d07ce05640aa86e70212168402545238b3e1b9a27cc2e908dd13762d6861289030ba43f843b38002080210dc1bb04e60952100cf0115d106f63ca84b11b1504c618f8f19072d017e7d289fc805b06f40eb40019d6e3d4c356848104023e04016805f0bf217ac2fa8c4d05f20edc26e800106aa294455e8abb076619fc33a88b680030be41db84dd076600044fd89f5122e24d461e8249072620e45288abd02d619d45134001876e0be46bc80010c66191432389130492294455e867f1625017e6208757076e0be47a3805f13f627d44bf8935187a0e441c98fa1107231c40b5878b0f1e289c5e286090b5a237c0e28f310de5017e02f8351068e3d1c1aa865f076e0be43568d7910463e1c75086450c8e1d54446805517d2228c46e8979026219fc33e85ab178a1e5c1658fa11412281c5058d3f11be24dc4ed839107261f141518115000a22ec3e68711096a0102098ceed0aa63e5c59e405f843631041db82f900be04c46208001128e244c74884f8800335e43238f870c8a22ac48383b710461d5431982f9126a30f444283911f42000412a44f99af2191c7c38c410c8a22344cf83b70c66017c17c86ad04920c6c2de84f91e4e2c4c3408393006600bc49c8cb50ba513e60b5867f02de0e4c49c8923065a154c783405f80c6017c03286791e05086e554878f140601ea098c9fb13ea245c49a8c3d18423a2c1c883931f4220e40e9816b0f1609544838f4700cd00b67c08201076e0be435688350262) (q (ReplayFast.packedGroup 6 0xbba8a9c3e50c5218840a691518a8a19728a7cf0d1ab545361038338a06f02b41a99036836b06cc0da814f008a04125f7cd3504ce2fba8a5c15507d145261b583ab039a082a8a3c2430ea145160c1911ca28710b489e51418d4244fe3d98848a27b1ed4425513b86fa11b289cc2c10f7544de26185de81df0bdc2d580c3015a0d245fd8921124e310c46988eb0b8618ac0774a9395262fea89acd35001a003c00589caa26713c4279853f094d44ae42e912b18f144c684d8b94a25f1d4c3a48a24a25b0acc11f512b9a6a17ac34785e11092177c894c1811821449e42e8848a24b34d4217842d183a0034007800b14be22ec40b833ca2471a844268853101e15c42ef5121808a090288fc045047d447615f8dfea11b03742f04ec79d8e178406e80d315de2c545868d1d15693b1e5888af716ce2cf419d80d11a3a2af26ffcd351d8d34963fb8dfe92830f044a0404b8616012a000c21300010ece41983b2809b0c2c02647b985ee34923dbcd350292017232cc7b700e61ee232bc65700b21962651ce5d194525061e489409f0702b47c1404b8426012a000c833000131260198c4887670c2c1d9404d9066013274ac0311d293f263c48e789ebf14148464a1785f2285a692c3491a4901e603c8f5e9a3b0d4c7e44a618ae62982464c6e91a3901f603e88c891ef00cc47b4f1186c63c426d3c2751b4d3bc615b8ef0a0cb072c8324947813e251a88dc4f10ac613d288ccd35001a002c0078992a22f34d4006800b001e2772827c09f209d307669a8c1c9d8f0034763511591aa2612889c9fb104944460e8848d0e052a0e2018a82a21f036c806510d878235661a28d58a217121c25051098eba1d6c5f55107884e0ce2882c63d1a91440e2f884f4a2030edc50950ff815a0d2418d434b87620d2a87ec66f193543ee1db8822a1f309a43a550f79d4a25ca87ac205067143ce0088024a1e3187c1d250ef8f52218c876c417109543ae17b832e9c830bdc72050e9875a439e6b38838a1cb19ac2d5863d1ae2173a557cc89155e13ca871c67121c30ff441d503186a640c286fc665197143762d9867519e5436e41d816d0ba135c66b88988a1b30f1486bc6471049435632284950b81434e24685c6a1a33f7465c4f77859a3dda867c76105a61f22866c6111042430e27b90c2a16b0d3405683c105ee2a4c85a50cb8f2e43262048838a18f223c4d18682a18b030433f85d098db32c461e8c6ca1871d4c3a450c1815a42fe67790bd992a3fd285dc3b1104542e61e18442a16f15442af87c6a16b0fe45fd50b38a2e1882858c7bd0e9542be0c786b484570d04115833aa15b04a41d4497792ee162a855c6331af942a631e8dab8eaa36aa853c633104142962d58d82a14719ac44950a1a012111284fc63d1af942760948626a137373431e89d718b635f284cc2ff1e19425e2d98dc520550c264448308a12b0424083809b01c5424e38882a9107142462c586b8a11f13cc55784f4a11b1dac24e87490ae2122a845c2eb0fd942265858b391b4a2cc2806d00d06790f5e134874e87ab0f541eb805c97db1d0c1498bed17dd421e21490858f6a214a3bdc29f0ef5420e41088250ebe0eec4514f89983e32c47c450818d3604943124e9f8a92056402e45b98b723a7a4a0c3b7078e10344a088a28277160435886b50af604ec5f5507f8d4641f6210884ca0f7107c4254a95952a0034005800f13a10a8641c8c71202e0a845e250798b4221cc3734a8b80aa273c3b1499595160034007800b132941de17b8345065541762c2863b20b941d60cb863f0d6941ce57a8b0315ee12d46c08789160141c65688aff15de2c0c57989e915e13dde1698bea948311dc7bb4a399472290245dca3911751de651c87789d2328e47484ec794723b1a533ca3914cd29d651c8a7480d728e40354a2f947228ba532ca3914c901a651c8068806f28e401b406d947201b201cca390071297e51c8a5e807728e401d477f94721dfa32aca390ca92fbe51c8bee9c6f28e471b477594721dd21efca3907bd193e51c864e80bb28e402e506f82b205341d3506d98b63422835c675106d41a629c8518a0cf052c0955065850a09aa831c14f08dd23262a888c8a0c306fc0ff505f8cfe0ff441e505d8cd61ac282dc3c1105133e62e9855b0ba103be2e88cf901dd41661b1833ea01b403419d50578bea3c2a82ac0dd0675414e391881c920b2414610505190aa212a827c17b01c1413633a8d228fab1f54371504b896a16cc33085cea09302e41a05047818219dc7685033807e40ca822c0dd0681410e3d4884aa08319f464d4fe79fce082a81fc41d12dd3f9e15f8fe6a07316cc81c503d8f3220e281dc4c309dd40e633a85d0a06f0664077503584160ce2819c4af09b140c631e8fc90ff633d2817c427109540b61fe8beaa05719d441d502990aa2132813c5b30cc21742812c5ab096a364a811c63d1a51408628a87ab0e91407e32f884ca03b188480dc5730e9140663d9869d10a5405e0b181651075405642987d71099404e0568ff4a0230d9406a8c92a01f03542f68c7ca01b0af4105500b85aa0f046ee500998b62522803c365035a11a2802c339068203541c350038c562082800c7890f913ff61548ffc9fff07040dc83189ffb0a742214ffb81122f727fcc49117b933e60c48cf89fef18cc4124ff58b5a) (ReplayFast.packedGroup 6 0x488606d85e6a43f1fcc3f5828f05d9487647788a6a39f145c8e75191a3220e8a90dc2d51bb948660a88080a42f003c005800d13c9141628285750a7e122a90ac8fb072618ac7705213847e08f414582f0a4231ecc429520f86ba4532906c059029e482e05a86dea413316c6fb520790fa212253dca7b0bcd1b6e03f810502021b6c2fe5205884e214a8e3c68b238d480e3d682e10fdd322e64586b6a40316ac66551ff8562020a3cfc7a10f3d3e6e2958f9aa36b0d946494e798f3239e27fdcdc310961ebc45d4f558c66185a1eec3dd07b6017210ac6250c420484287805c83ff0f047fe844306320ef410a81ff236a075a383c3f90e0e1bac7fd42a18782252c4fd8a091fae11145e88cef04f20a8409e8f549fbf0f044a589fb088a33bc0c48fde9b0b248c46f86eb1b0947f61b6836b008d298e3738a630db93fee1e0834505ee20e45048a07141e245c4918c5b11320cac1968cef17a20ef418d8fff028214cc7fd48938f32224c52d51fb98b623ea132c265001947e6102872a8fcb1f9437051f78f76214a8fac3d1079e01728f9c2f713c547c627d8bea947b01c451e4ff188220ce213dc27b1fe13d6612e83a29a6b3d645c64bed9a6a2fb274fcd351d3d28e669a8a388ef334d43bc4e919a6a3a42777cd351ddd299e69a8a6694eb34d453a4a659a6a2992006cd350019002e69a800a801f34d40074a7b9a6a29ea3bfcd350efd195669a86549c6f34d471b47759a6a1dd2670cd3519c10f7e69a83de8c9f34d432740479a6a011a024cd350091304669a8c1080bb34d402e43cb84fe0f2a8f7c5a923db2c148f5c809173147a62d785b11791479e69a83a3074a0984090805c9a770da469d51e5852207a28f1c3691d193cde69a800f1e6d36ee69a869d0d3e36ea8f0cd3523c21a8c350800aa3c334d435186a1001a29ec4d951df909644741a051dd976a0fe45a451db8dc21b942a080b487ab34d41ea51d98bbe179c2f880de8fab1f4c3ea4f399a6a003c79c51d78ada47563148c3b0c42474e0a691c0a3a310a41d182bb10a538ee0c28e3aa39f1d3c3a482bb04d501d669a800d0016003c03a51cd857209aa703cc011416381a829c37b10de414a6cbc4b51b92365c2ea45198ad2122428c51cb8c9a18928e4c0150a2609b28e3cd350a1e0174326811b0c49471606d8340a387077453551c182f644a28dfc18102fa179c7a88628a37b04841d451bb84c21d2a8dcc68d226d46de392911ea36b23cc47651b387860b4c22151b1835a1b928d7c8ff11453efe30b861102d63efa8d6c7af109146ae39287f4905f34d441784810ca946a64fd897f1a51469e0c080a09efb1fcc3f685770ea63df43584aaf955e469669a8233008d468e1bf8e3e950b158454251a1940e2f4a8cfc40305fe0cc28cec813101a1b728cdc3672333060c0c2833aa32f0a0c1764ce3840e338a8cac0950225464e40b823ea323090c39e518f8bde3d428c6cd8f197e42ea8c5c5df231312ac464518792e6281c41f51858bde008a8c1c80315f9460614883a2a2ff070c12a517d9cc62c220b6c67f107605b42eb517b9a6a145c2878121025201745f6806a9cc7398c5805179a17645de65f8efc99d330f449e883b106e1844156855919d1333e1be8ccea2eb34d439085a10bea3c2c36e837d06f6011c8b9cc8909e612142d251718e4217d427645a9900616a28b7caf105fe2bba8b6c53b0a3545a61a28d0aa2bf16ac8adcebf104144961a2835115a541c65798af1076241c26d1c6290c420534095402390021ffc40185df0bc23b1c4068da322a6455401185691ea2122427a915f10a6060460e912511760ae4159915b019e011452f81cf03d6016c14991690a35456e69a85df091215a42f08ec71022203440087ff1006456c0238947002208e431281e90a76458e02b865ca2bf1ffc40085df0bc23b1c6d18023091215a442f8f431006210c8b1806f01a605ec3dd86250e8e18ac1d58afd10022cb46bc89fb12fe457a8b1c8bb0f6a0aec28d805900b614ec1f48625074644a604f812a9d8f34d442691291091368e7a18b770bbe20043ff880310be20448b389fb1b463b1c8b14da396ee459c500889913f6178405c85df0b9615a4244851f0a32016402d853d07d245a442187470f6a2e141d188bb01ba034c6d18af315de2acc578916b869a0fb452a516990a61d2c0c082b91175459e57e912399de2d0a763cf43100228944bf91229b47245c4bf8b771b7e3b1c6d18ab9167e16b467a4da38782368c1a283ed063602b455b48bb9a6a002c45d516585721d42891cd3516ee178405c885f1002200c57e8b4322be3a6c06980cf162e368c1f5885322461ed445d51639a6a200c7a1885f00462ddc41089fb12fe27d42f080b910022e4c57e8b4316f2457c2d68e9b01a6033c58b82f71b4627841f583ed0dd2448c5968b95210e22ea8b0caff170e2d148188ac4a2bf20044018b8515fa2d0c8188ac296ef18f43198b76a2b734d445d8a5f22b6037a8aec0cf004a04228add1251eb5008e69a85e1101a217c40087ff1006454c8aa86290c4205ec04f814d1c9e1974095854922b613d426184c1004622ea8adcd351e8620045c98b85172e2d5c84d8b950e920f5c8438571001e25128acc7ff1735008e011842922af098c1d15155a2aa18a4310814d0a8219728aac5610a6e))) (q (ReplayFast.packedGroup 6 0x2c549718adea5f32cd458282f907254b4e59483b315ed4aae5af8b8d1746426c5d852a997722eac5af8b71174640f425a8d41119149de5d78755176949be59e8b3b168a37245a44d3985f234e2761cb3517562dc45d18b0505f216ac6e2c6e91b8a40f2517c073086128466db848700d921ee9538a0890cf1a5c007800b14bd1f9e262803a8bfb027c07044599d862eb2225c3e5142249bc954880d14220f9493786212552211440392ab258613ac1f5848d0fce219c208844b10d6116439b86270252027443d800f0d2e038c93b810309d217f243dc4a5145e13a452f48678c424aa442292c310f61a1c97b47e794220f9493786212552211432f880725564b0c27587e710ce4b4c00786270d2e0e841ce812125f21264392805d03ce0a5a97cce6d17722e8c5d58b5f16e21e6485252d387ca1294274862702524b3e52f8a2ea5534b3c418526fa55628441f292c309d60fac97c8b99255249bc32f92fd25a6003c34392eca5a74b4c25252fda5f22e64937865f07ca4b0c1f5841125fa003c34385a9173649d45ce8a0710754bf61f284a50e4e4bee3138129102a00dc80652a989d64aac5cc92f907ca4b0c1f58721094a003c31086970cbe4aa45ce52f987ca4b0c5ea92f7801e4bc60058944a5c707d430452ab94220f941f584130852108c3108ea725554ade58f834516954aae32f8b9910064b8a508d2b71421112e22a844b106128461f292c325e24aac9748a110c421a1c5cc92f58e4e4bce40192bea5e30f945ea92ef8c4e2846007800b1422129a900c4b524014ade75383e50c4e4bbc1f286270c424bc432f83eb17322e7441d8a0718b62e6c95b85a8a5e301bc97483eb085a1a2434c92f10e4e4bcc59b8bad174a2ecc5908aeb16e60bfc2d58f70a5e7042c51285a9165a36fc92052f1891a42a65db8b710b5642a2977c06f25d21c845cc4149813e251c0a48108a5db2e7441d8a0718b62e6c51292aea5d7289441152e9894a12a40098a1089cf139c29f84a8a5cf14fc3f852e589c2121425252e3a5a21c8c5cd8a25173a20ec970ca0718b6208c96fcb4307822bf296ec1d9052d4b5616a8b42a55b28945cd44eb89d6005495692d50dfa4b5c96d800d024e06143118db70a1e09a4250874b0e2e1ef296dc2bd25b3098c0e752d7885210ac00652d5a55a13ac00a83eb07ca12941eb8621030a0034214842317324b4e39392d1a59a2e72967c39d0c4d4b365708b93172a2c5c965d03d1a823692956c6f925594b2616082b90e954b1e0008b04a55b005425383e500b24ab2962c8730fe14ab695692c3830a05f431152ad80224ab2960c42f085a003295fcf53165905260a4812a9c0f1c5438e8f53164e2ce45948b2f16622cac7038b32a57b3d4c59b52bb987a40f295ccb75174e34545b14ca785f2329a95bca2521f62cb295acaff15ee2c046e48af489d71be427552b397462ba45a58bab176e0b543c487551bb9053e0828107029e0092958c6e90e19481e20e9206a55f4a1441044eb89d601c41f28011002a129c02c92ad8256189a955c3e50c4d4aa69538a0910754a9e69f92a5972a2da45c98b57096a2322951ce6b10714a8643086dc89d713ac00a929fa5364a76390871509494a6e37c8b98a53307d44494fa9972e2e747d48a091a7e2e5494bcb69172637245ab529597762dcc3358b8ea5274a1c5b45271970e19ac5b544eb89d620049385291896a2db2703ce071b914a3e5da8ba111262ea2940cba1096a2d72938c4eb24e2005424684a707ca129402d853f09c21c9c940928aa51b2e544498b92a5031a1c34b83d70c4e0e84940880303d54a06039865f07d6073c0f6820f08221ffc2d4928117762eb44498ba4a50349d45cb8a0725023ea49468b7489d71be427550a9a1522ec2946d023172142a65d590a917194a2e1eb92898cb215d293ecb710cd62e32275d271002a123425383e5094a016427484eb24f94a1e3358b84a4fb0f5c00883eb0c42189c34b8687073a49f44038831004a1cdc43d845908aa10440849277958649dc6218c6316d149f693e8b9aa50b18f45c252838c7a2d9a940c97b187a20ec5ce527d97622e3431e927d24ff16ac5b4527d9b562eaa938c6f924e12f2e5e581cea4f712d48a75279961e2c7458d8b191b9a2c5293aca2524e949de4908b1f159639045b8527598b649ce5e888210c7a2d02938c69d24df0f943104ebd824205541d440bf817e27842048ebca4db15243a4526b8a8a122a934c05d0a1e2992933c74b0ece38dc932c3d52379498e0c0817b0755498615e843481c705ec04f80e2a4bf2e943198b7aa4bb016402d83e6a4b721cc8d8525987fe10045e2525783e61e743865223801a488a291c8730a45453e374914ea4ab0b7c929c41908e149463d587ad1175493e3f887eb055e0a0c38c82eca49b34a42e085ad16c9492e03780710f7524562d08914a49303642f34e61821a3982923c0ad15694916217869510a5490e3aa900aa4830edc87d923f9f6a0e4a91ec0d50bda179463c8849085e3042648c10b192148ee06a923986ca0cfa828c7b120a148de1db8e18a46b012411b5233840e0d02918c42d085e003a917c207067d488691086a324421a840055045885e4112916c3c1088948ae20883a4a45323547ae8340a44f0acc3f8522589ee1842911c00b001e26c277bc1931ded) (q (ReplayFast.packedGroup 6 0x35469b5901d1aa129f659c8ba7176a2bb45a78a7d16454ece40d836d14c54b9697293b18ffe4a6a10ecdc7043a23ea9d7cae1168629f458b53ab96b64b8c56c42f385e60a5a972c44b25363c4c24686f9094e1294972805900b613a43908727267e4eac42f8803109a212c92e869f1e9e11ac237837d03614eae9d593ad90064c2e5cd930b27414eae7898c45970a18f45cd4b2b93ae1f22594cb27166e2cac5978b33188a2ca2987d30f16994db69b68ba49e27217478953a9988634a29d3ca5b175531ce5c68b5f17722dc493e8c73191d45de8bb88faa74b23ec65f8d8e9b8f07d46e353a3a67e37942b884c69b232e945b98bb3171e36445b053a1904a4e06989938115e14e7e34286209dbb3bf476e8836a6934c046a09348a5732ce45d78ba715da2c8c77582ff03ea1ba495c88bca73b01cc10546818fd211c2206c7990dd2232452d883700660aa42ad81711152267c4a18681081a32ac56c804b15e939e65d18bab16be39e45b8539b975a2db48118b88a73337fc45d833ea72f1d543e45395813e00da98ccf5316554ace9598b3526322eda774cee916714ae660092b8a7272cbc1f98b44a4fb49f45dc5365a6ca20da9c8d24f0e95407628a901ca71f0b7414b426584ca4a429c6c265039d416601b803920b1406e28a901a80eb445c03a8efd24454e2e14683e6a6bf01c49af869b0c4948d61b1800b040e3c4416f80cd24694c6e28a86870c414a463a5911d26361ef2742cb9f16b63a1494884d69b6f1894313869d1b6d4e261c8816902294e1e5b58d3115894e165648b1d2502340a796c6eb1e5909e63e682790f8d4e0e1cb8393054a0952622c587096a408c62284d6a5072ca49418d78a6cf002c08f9366a7030f045924f21961e2c5458885871e4122c60a588b0a6ff0e0c080537d961e33cc58c4f21961e3c8458c506382aa418a9bdc057023e01ac13553799cba2a829bbcb3515d22e8c5d88b4b14fa2c7a96ad2d515c14dd617f8b1ea6e707ec0628c489b1316ac17f8d88a6e316ac698409b813600da9b7c7b915954db631e8b86a6d71d2415d874ea6d32cb45e98b16a6cf4d6c02e5365a6ca1e3c58e8a3f16654d965978a3f16314d8e005800d1289096e12d806b0406073a9b0c1d9039d4d7e03787bd1da54d765998d7916054d6e3da825b0e952efe5df9359840e0ce41a083690bf94d5642993550c414d5e95b8b04a6ab15b46db4b0b964a0fe45855353876e0e5a9a8c2650e953b4e08d812500ba3b4c034516f9b7e45ba9a7c33b067200dc10488baa69b4704313534b962e100c5965349966e2e945d68b210f322f4a99ecb2d07e62d0a951cb3707e62d327eac2e30fe13a9e005812a977f37fc45d834094c30fb45a1444b8df2112a423c8470f1e1e2c5cf484797421e645d444eb941a26b42758d491675112e423933d14c23a9c2428487002a4a6c22585450c5612a427387210e4e3f5432c8bbf00ae1ffc32e934907d6108c9515349801e4b463438574a5472e7495692a325de26e49804bbf87d601740908159177e4b427eac0150852105c9a482f30c5205341d0839d00ba0a5c40181e689471c5439084a296931d545a44bbf88463f52530c4870e9e4b245df83a10c520614530534988521a74007534784c21d3a753c1851d4d4d160068866a68735ac6e453418d324cfc6088848a67f1a642ef533d88961be42d2533ba592098499cc74b0e9e14543de5337a6622eda99ac18111754cce1c28472a60f2ee45d58ae917462ec49838b1ea6632eac5748ba317622d2c58287550f12402a423c6f9108d4b4e9698b74a65f18643a485730f794c569899314a0e341c4583532d966a35e4582532b95da2c241248acea653193402e532796a22d9c5b68b6b21362dba992cb031afa2c02991c9f5187a20e45dc443780e210da990cbab176e2e345af8ba3176248dc64f8dcca63f4ad4581531d975a2d845b98ba51b922eca22ac2c11091114e22984550dc94c6e0e7806aa6330ec45a551b190ca46c298bcb7316422c1c0778acca6130bfc7b852c395d22ec45829243169529862b9800e908f211c22592c30c324c240c285a5002a2984007530f875e4c3a98acd791f6a0e42989c3b707622bca988cb2d11f62d0a7b0c923166a2ba45d18f61163d489e1609226886f01cc21b530f966e2c845a68ba5176627a457552efa55a4bba753c07102fa36dc31448479d4e112c2a284a90b4a139c1f2862b07d612344238b990e424c3c5cd52c388960f942d28013258618a2987d2ad254720844fa8c3d25462e72423c013258618ac3148185108a211c34c869d001e0acc3f892ad17362084985c9fb12fe34a45b452ef98b620845cd52c3829a05f4095444b8df2112a275cb1d15ce2d247ee8b0288974bbc22584eb07ca4b0c84e862126161d244238573001e129403689b3261b1c843de530b85822efc03552ef8df2112c27583e525864c249778a610c414bbe1f292eea6130b043a4444b8df2112a983d2e3260b350481e4a1197fa28443105303801615ac84e41ff9ffe07fa91bcb3517562edc5d8923716094c065d68b21174a369457552ff975e2eec5b18bb5174e426c5c8524185f2490297ec5e70bbe17cc4a352ab97564aac5db4e798b5639e2844cb2f21122b52963cb3517724b1c574493f88aa24fa885c53922152e2e5c58b871712) (ReplayFast.packedGroup 6 0x289c3938e6d1db62ca4976838b2401289e4b0801515b6082c51392be96571a5c34d800e92c3005438e820b09362b6c5138e068dfb1a1c345800e83cf379c1328487198a14e494d848d03ce1bf434c86f916561c9c2d4896124ea26e49568b9724e627ec4bf929727352cae37c8b2a8f1749bc5a346fd83ce379c1328487198a197c29c929b08961bf437c8b2b0f163c861b5914c8f172e7495692ed0f164772739c2b706711bf62438cd5001e1a5c37c86fd0e4e3c8237ec65f090e33540078697002a2b6c40a903483cf379c13284870c4e048466a8cc50cbe14e494d844b091a39cc34e869910be212c00793dd0f0e1bf473681e70e4e258499385ab276e3604957c4b516ad079e37e801503cd39ce6f38265090e189c0908cd5198a197c29c929b089639cc37e92ad255e1c9c97f8b970f171e2c5cd52af8dfa4b9a3c5cb95250a1e2c6b24e738cbe003c34b8e730e4e1c747904e73802a2b6c1b3903495b72b6c97f871b17392b6e9e88a09140e283469f8c5b135a4c0456d92ad255d2b6e69f8b8b091a126c56d8ba11ce64db46a441e783ce4ba424c8728a7bb0f341b893d89bcf09942438cd50d0e003c29c844b25363c4c3138121198a379c789865f0df2200c9e9d3d3140e316c5cd8b97172a2bf49e38b429bcf197c43886fd27ba0dec16f8de71db54f7637e865f25cf005440192e6a7b30e8c157846aa5cf079c37e87291db612641d692e68dfb1bf424e92e9a3ea4b9e973805ca2af0b8c2374cc584ca121c662929b0e421c5400984a900b229243134cc5a5361ffc94d87150e4212a402d8265090e33549ec862702424ba422593dd22ae1a5c007880d100633149f151578e461aa4039880d22ad4f76974929b0e421c5413284870a7233549ec8b9d09ce189c090865f089621bc9ee8697001e0b8c66287f107461e1c1d68b9b27cf20dc5038c5b27cb4a1441253dd973a197c9538a091cd620da9ecc69d21e2003a974d29b0ffe099494d93d9090e1a2c390871525d2189a900cb5716d248045c953d984ca1a2c343800f253621b42438627024233142258f1326d61c5434287210cbe4f6436584a900b64f7440193e387d20e8a9eec86d05c61fc43c38b9d10f620da9ecc86d0e2a139c40986e69d8320dc3cc8ec09db3300476c53d585d60d8c23447e58fca1b7a9e7c5ab16e129865308b2ca79b0164254538f85620a5a97dc3cf25cf09649c7529f963e0fe45a5529d968632e458b4e639cc61e645d283c116894a662d58cf2a2af003c1768564998b0abc6624fdd85060e8a7acc259074515962b285730fe13b065a38cb91635331612c82bb25ce017253ec83717562d7c5d18b71142328243748d3f195514e666a901d26d6003a252c2df27b109961328fdd0c41099694d87ff14fa28441328ec119aa4a6c662844b0a723d6434e800d21e21be440693cd0522129439381eaa1e3216c6e14f59942209941d6865f253e1be476dcb9d108e20dc5038c5b25d62e6a29ccec1213a266403689cb1db614e2508c265253629f4662844b0ffe43c45088f59279d43c6760909d19aa43c434e929922ae003294cc99913963b6e94c8945135e005c3aa806b0e3a264c3dd80770f12212c8058edaa5331c544a250f19d82335432f929d0a720e8c131800d0d0e1be4858d2ad17364f5495745399d82427432f89af128a42744d8871d132601dc97d84a3a5322742132d29b14fa112c87893dd17fa18843128215024e0e7c1488265101a2132132c5390946145413285390946145403590b0a7bb112c53e93e10df23f749f150f194fa112c87893dd0c4143c62258a7d1bd61be487893e3a13a25129f0c3d70c3e4f0a9eec53923cd4f6e9ee861f27860eac130826700ba05544d993db26054f7e8789242a7bb189c1cf874ea7b7060c05053d984060b0a9ebc5ab185508c610283390462073a9eac9f5187a4f4e5ce93d1908e20da7eac7b110c63f529b7cb1f26de2dc29e7c6210c4a14e4090805ca11309746c883a303da0eb45d58bb121122eda6c8c25d039d33ee3aa8cfb1c3125866c8896126394f36426884b0d3a29ac3dd51dda3ba2c729e5c873184d4f265a283f916314f1e1e08e18a78b097402e53c384d20eaa966cb1716860fe496653c1801a080c96c53bf8f1234b2595d2ad17262e6c5cb8ae116862e54942878905aa4bbc59553bd801a4b6453582b10fe14eee006820925b14ee6093868b0c454ede5d08b9f26da36aa9dacd6b1c314ece3c4921aa5b34b6400652a18d124a829a6c7a924d14b961eb806d24871d249b587bca11338644fd8d3f0c122e8a7eec6f907c929f694d87ff14f928d60398a349e432e749498fa89d0b0ecc57e4a7d8df24b9494d84a50e4e331495f8cc525361be425287270e4213a4253805907ca139c2d292e5089629f443886e7035a3a14578cb9d22de2bc45964e8586ce3a1253eccc525361be425287270e4213a4253805907ca139c2d292e5089635447908b9d14fa4d22790d3b31d0b4d3419d4cc590064a6a599c9fb13ea34fc61e8b1717a6422256dc9651a7e2e2c74288c914b62b6c9408b6e95b734fc4b28f21275607d425a8ada95e30ecc5818aff15a22acc57781f50f1e0d3c2018d4517a52b567ee8cc494fb29f456a83b326262c0c57f8ad115e627a45774ad595aa2cbc59c8b3315e22c94598878f2485))))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c790868b0d362e345b88bb70cbe38ec1d68c738c7a16ac4128e1319e5232e20687170e3220244654c0b83023ab2465d0211c123c845db8ba3160a302c5b88db90b5640847048f21024e18a428786250c56232c51c91c723ce0fac63948cba0423824790812704c21384544874b16960fac3c388ca9b73049c4f5874f200a143c8038214981740847048f21024e18a47a88e631b72302a803c9eb200a01740ac83a8a00b0a441d44f2180163cda756c15701413aae74982149d474b247064e938c924ca273cc5ed24b5398e8108e091666049c3148f510bbe38862f380d30c0538269648bcc998b46040f24c459ea2179a605cbcd1666049c7c891cb151249a25e6c7ad17dd2cce00788bb1d2510362068bb89423104491c45fd8826455a206c5fd081a197c38b8e788bfb1c6438b840d0cbe1a144048a4515022ab45d18ae916be2edc5d58b05171a18f43cc8893106e07bc5048a07141a25fc69f8c5b135a3bfc2258d091c5a3a8c257875d17b913a65088d1a881b1c5c20684e90bf925a63cc8d8089d320242748bb8916b074c17d81ef116913a6274840d0e2e1c643028a4515022ab45d18ae916be2edc5d58b05171a1ba43cc863d16662c7c2088bcd137226fc6008c5b138a25a44d68a0b1c5a3424412903d106e2a743ad875d02e2250402a82a512e23a3c3a08f9d159640cc2804bcd97562e8c2258a5b095607b42ef923b0c052cce1a382f703ea369444989b9138219bc3388c5b125238b4684832b0eb61d747104b298a2201b256ac511001d29f602d916289d31c5c20684e90bfb2ee45d18bab24fa1e6453e44e9881a1c5c38c84e90c423d4440485e70bbe180c06a8bb917462ba45db8bab16962c1458f879915a913a6206871910122ee4315887709d217f41f58ba3176e2eac5a58b050f32232e9918cee8bfb393c1d283a3029a197402d8541249e0aec1368dfb200913a63158ba315d22edc5d58b1f198a3692273c8871205103627387170e3213a420693cb0b3e189409085fd00b9103627484e70e2e1c645948809273e3d4431284390d5a18142f380b9128e2ee41918aad17462ba45af8bab160a2b2c1aa803f015a03c446888cb180230f4206903c965317b40d687e489d31c5c5948809177229145408aad17462d7c5db8bab16962c149548b710b560ff41fd84e9096a27ec65b90d922122f42594c80909ce18940938717273e3d445fe87190bce177c05c85ed070e037c37d8b2903da0ce41d08423039e22ec288803696532e8c5748b5f23de2ee45d58acb1f1e296c01f80ad1d59258614883e889cf1924326805d0e2e1c6427389610bfb20242fe83eb255117f6174887323ea2ca42379007034a2a241d185fd04ba0a141c5834092c32024324864d00ba1c5c38c89610bbe3d4456d86fb09c12586324864d00ba0ba443991f51e421b442f684112665139e5db87170c56139c5b884e913f631148f744e992c22e8c25a8b5e89cf202438b86490c9a017431584e909563d444b089fb141220946058b3307d6139a599cadb095625844fd8e0910492b6e314812904ba096401d84c504c9258669f844b177113a6324864d00ba1c640f385df0bce1b3c36685ed09d2060491384351176036c19b86fb1b222f3401b44e9870e18ac54481290c3a251c19c81ed091600dc6fd83ad104a27ec69f8adb1745139e2738b0919de2d3a273ce631071112e5d188c91755099600781270c51079e9d886f904ca112c94d81e71e26454a0f3ceab03ce151437c84a925361c9c4b084a7002a004c27484e707ca0994315844b22a618a432691c1025601c403781732486082c372881b10e22e7419f9349108e2ccc9884eab83ce151437c929b12c2129c27383e51d560994315844b22a618a4326812700ba4d1c32c8575001e096432c92ad1cda2e749778847172626e44eb870d03da0b0c16287c9172d40d65a583c1160935ae6b592b087170e2c1054fa994a63ba27a7c07f26fd3c8632686d10d9e13e402e4edb966a2d2c5b891a911f5381e5dc8b35274a2d2a6f3cc790d9e4cfa6dbc6d508dd2d264128821264a302c1e08b48998b26e462d8b05188b33bc5a54c0b960233bc5a34b2990e60ba48fa846f08d606b41c24ae7a5621c4425a8b5a95b74e9c5dc46fd807600dc2f244e185d247d414b4265a536079c30d854508961bf434286990d2e1a6c56d84e909c21c6c39385e311764bcc57382650c9d2b9e32e815907492b6e0f385450df212a2524cae717422c740fa928e944f47d41d346fda5361ffc37e844b25363c4c52481e70c361514315848d0cba015c0a981590df212a43938adb074a4eb237ed29b0ffe292494d81e70cbe151422586f90dfa28d425384a90cba00543938057265e09b48378a268dfb1be452481e70c32197c31585a50dfa4dac5ce93d125de281a524d29b03ce15144b0c7150e4212a21eccb2715b22d645878dc716750e2e15b938e84cb0f6460541e784ca121c94d87ff0c42331413284870a724a6c009844b091a079c1c58f131b6e1a7c34c8a4920ce015c0a386f912c21c9c56d8803188a4c2a56dc85f08de3d3c42549619b6e4f34524438b83ce331432f8265090e14e494d844b0716258437c92f50e523c845ce934b25d9258632f848700261a1437c84e71f5213a43138a49028e2034373438b8cbe123437e8b2b12c2) (q (ReplayFast.packedGroup 6 0x2dc425a80d71412281c65a8d3f18b624dc65587110dda07b47dd83eb067e02e471740d7a3961c7c5af8ba303ce085c5db840d166a2ec43c791dd08962c147bc823116e212d41098323155a2a0441c8d8f106e3e8482083eb080e2d2c32f927d1152019c498890f01d21d4c81986fb067208ac8fc8f2d20b2145406b923481d30edc17c878f1046335c4fd82d7122e32d469f827718420c7c4ea80e906b13de61db82f9155a2a04522834306c60da45a58acb07e627e67bc82a084634774582844b081a2cd45db821703ce08c45038c5b21f64cb43a9862b2066354480e850f26be3c849648a1d269d08c68ee91cb08960c8c5d1821717621e3c2068b3503ce20e46c7883707d62d2c32f8a1d247627e41189058a477145c81990b3247318a40a68e908897085c206860523961c7c4048b5f17562e8c5d8878f166a2ab45409237264227ec4fa86ad1a7e30f42258dc927a220e47d084b3080e22e290dc3b1243547765d1821717621e3c2068b35163e100c5e98a09140e34fc62d89371be620247ddcb35176e2ec45568a45246e2c149968f870e5a43ec65391a90a661d4c09b82430e961d3c4558515120e3eea8e5c217081a2cd41d9912990122c1285bc0cd006d403e375870a9ec342dc2ad89d91a7e2322796d2431aa218a4038864d22511bde7f391cb04124ce2272c5e709ca178210bcbb91012103437b876520421c5c38c87c1176e2d7c59a82171ea52a5e44789790b19267e444899e842f2c1459a82f9076e2ba45d1872d0096367c48b8d3f1ec22a5c5b884b51e5a0d0c1aa8f8f1596085c3c3874b23960ce466c92c91e41085e5828b3505f20edc5568a4510721c44503821718b624dc18f932d15ba208c0a0853315153cb625a8965122e25fc17c83b7155a2a04522831b1d9616ac7cd80a71e5a237a54bd00f152d3d865748b1f068e3d826cfc93914120e4441c82431b3d05960b78164a39707347f351a9876e0be41c84e878dda3a1a79fc1f31e7d05960b280f28b1b136426d85290b19464633f883e8def20248c841e78dee079a8c8c40d0e321c5c5dc8bb723222e8c5d58ae9160a2cd40258f53076e4aa481e8685140e189449b810b25f146465dc8bb70c562e8c5d5932d15d22c1459a89f500964aea8c0c3b719c9103637a840ca1cb47d49155089907620dc8ee878f279141be42388389e9f0f3c144c28907453cde5048a071a7e316c98e8bcb8f162f4498f46dba53e2ee21c1c7170e32103484486fb10120e0c21484270856083c8848f3721ca1a745e5438383ce405434e869f07061b6c00692d91b86098c6fd8863075628a609083e88db71a7434c84cb0d3e1b6c51488631b864c0c8374a29875a1a2434c869d0cbe0fa402c812102aa05441d5862704da146c15b801314520d0405c8b71176e2e345a58b050c7a3b44709ce1319dd28a632f8a291e9e460236dc3a3074a09b4094861f091601aa1c1c6890d321a74265869f0cbe016c54482f50252027430f848b136609746c893bb277a0e8c1c18a290db60eb48c0d36f160944269818bfca1cb3cdc594cb2917a9422638c840d0c561bec40490891d2644244318e4f21ca0fac2138737176e2e8c5748b4b163e33bc0fa89fb124641da884ce931b86458c8848e4f082e405430d869f075600341365109a2c6439421592d72211458e34e91aca213370c13690ad075226cc30d91ad001d43961d2861b2029422602d8a7d0d12218480a88491b8610ac3ec87af277a35bc837c00f1365419e3d787f0881b2014206501b89ee1d02605c4250846003230cc1f51b4a0bdc4928f028b1f0eac1618127001910360f3840d0b1e419c605901b0c324b240c28f20a0cf0f5c13490030a1e14543a581df00ba1ef409092c92785302e8198c0b1365186680d92430a2e186428793db27bd302e0948db917fa18a499d92c90a1e145402e8c0b001540ce28b848b0e9215c4921500387ae09a40e785150e960afc3de458f8b1e2ee2660ccc11071163e404858e91ef1304245458f8b1e1c7c2068847200623dc1f58839140e316c4e28ba317622edc5d586e90eaa35f4802ce630e75400e32f93d11412282c69f89db17462d7c5d88bb7175637246e68b710d0a2e3247bc58f0e3e103447b900303ba40145fe89b3200f189431081210a160172802ce932555400e5e78db9255604840938e9300ba18842858507278226ca47bcba317561ba42068bb1176e1d54556858f108e0e2413781e121122a2409481271366400c1d183ad079e38646ee8cfb169627ec4fa82cd1a7e30f43868d5b27a220e447b8a6ca007090c12c873d1e42272428889fd20061882756c4ab1ab5398e31584f70c4136e60948bfd15120e943148e9302b214ec32e458f881a163c32f93d1140e271462d8db9108e2e8c5d88bb717561ba470c8755075a46422c7c40d1b72163c0938bcf95122f3a6dccdb9266d163e37d858e91ef240447b458f881a1cac0f38ba317622edc5d593310eaa36e47318d91179e048402e858f25b207b46fd8609075a4ed22c7c58f0a0e18849458e930956130c7564d91879e37ec6c84e639cc62f3c094812113660174285862109163a4c25584c11d5b2e348728b709cc7016c02b8a8925d204a44658f209b730fac208930688c71b7423186de979f28e41d248cb979e01b2206c40d1c12408438b88cb1746) (ReplayFast.packedGroup 6 0x2914302871f16be3b6c25a8491092a174c2e78d2102de47bca05c0890b560ec441289fb12fe27d417c8cf7015e278437688871106236c45388c5022a1d8491f80c8a10f035c424940b10fa3a4c3b6908726b63c828fdced323f63c82a0dd24526ea237a9ffc41f08423c828afc63d22bd48fe17f83b121760fb491f5245a00a49149ff88529d9b3b345b854198ada146aa0bcb6d17f62b1aa0acf310c96215c310856d22722132517c071145d504e2168852a8174fbc6f25405829601720ecc11b024a01740ec80689847110c222829b02be308a9fbcaef19ea2ad29f4c35f01c14f362b8856d091601b29d1c86519a54e460ee81cea6cf17b406f534d90ca41f299fc7b30a2a421c7498620a5371b3c63e4e498f6639228e3ce93238e18828ebc57123ad36863758496813f027c6d086290a76189206cc8f709ca22ec0bd80d901ba00dc314820f0e8e073a91cca7d247138867108b3314fa1884312817b27d1388606b8b3327de48e42638e21274548e628b90b32472473a936c4f714953cf637586ed1106312479e85cea40f130c99f51fba6a24d9c03546f58a2a1bd43a44a4b8dd2292a843c51513dd401690388529e9740144104ea7858234c62108d1f801e4d8a573c84d05822246918842f26c51f8628a8a048faf05dc0c0810688ef11dc38547d18a1e49b212fc42110a508a620f885283b307640e7822904bd0ef60be885287070b94234426b81ae2e6438b8ba316be09ac4028bb7077a197c34c86891b762dc45c6940b253218f41c1889113110ef606b8b9904d620141de87d70fa220143d4876515cd1f5e5cc80d704d6458c1dec0d7100a1f843eb83bd1a3e2b9e84392a90e963c841348c64877b1f8440290211a3d09ae5cc880517321c5c5af8ba301ae0ef434c8b71096a36ec3d882990d121a7c34e865f166a1c645748bb715ce09ac5d586e91d4e2c7c17f89251a613a9ea01884a95cf2edc38b86990d122e345b8865f166a2d7c4318b4b253218f48fd8988877b2e644028b3517321c5c5af871915d22e8c06b8bb7077a4fd45b884b50b56458c7538b1f05fe07d47a58b4b10a23c849db87870f522b9c94d8baa9e972c7c17f8ba3124a44a41f686e912422eac3d48f4a988307d437489e318810ef65db8b3517321c6457480d710c2218c5c68b4b0c7a23ec4fd892322520ef47535129a80a2e8a1decb990fc240845d5854d01ae218c5a58bb7166a21845c6871915d22ab45408a45202a0fac894863d11f6280444c89f5126a27ec48b897f23520be477f8351077e3b3c1de824f04a2124a753cea7202a10bc7904ea7885a4052492cdc7124a341a3e8c3830fa2212268fc7e1070531962158db900d109ae3d48765269a4f343a59351272212047ea826a82e718943718173028e3a9a3b9c773184e18842cf859927ed1dce749864d0c921dcc1748c651a3d504629d8628a81f10a4828540d8c362a22a05ce091c6e04847f04d318b5625cc4c488df13522a045c6863d1996375425c86b51da234c40b08078a803108420f9400a81338dc81054078f62212aa02cdc7163d500e217842d2803458c7904f4b8762316c49b90bb07221d4c7a553ff885a3c8283dc7b120f54ff62138ffb23bd4fee006800f12894fd634c93fb27e94fe69fc8b56a7f74ef42729163202a1ec499a53f997264a645b44d1f9d4e003c68f53f795aa146a9fac699277a458c80a87b127de2cca9f9c7b127e310b442553ef8d3206040be93e90c514fb69429310a7d72b845a18dc7162d4fa62728c44a7c706ac37153df86f211c29eec42914ea01aa9edd31310454f369e0869d05e94d3602c805b26994f063d488488a73145c29c53bd8d3221229dbc4210d3e213a757c0cf006d328e6518ed08f871e4c3e18eaf1789035e06b8b98929b253481e53b584c242b29d8c2b7039a084241eca09107939c672a8e70a75b04a403653a7987a42229cdc3f3075e0be46cf538f8bbe13041b1937f943a43d44a2536f8c56282c36f89db0aee1f1a9a4c41926b14ce613481cea66f0a4475153339fc62812998c6490b361b72994c76725cd4c9e203883ea37b46f4090932585720e92991c2f913c14c86490832a936b003c4da531da3ea104c237530b86c643d450e9058a60f06547345303a0424bd697a800ca39f00548e752f58f5a4d42095c12b0c49097e0ec825f052d4bbe1bc81ad08e54bb628b89eea5d32cbc47d8b44a5cf143c1eb52bb8a1e055c02e51a79b72469c00552a98a2e40847048264a53f04843145265a4ca017294dc9e313714a5e0948db918be0eac34d826700154a3e1eb8deb0a1e47d22adc3fb0ab54a2e3d184b90e1545fe0f68338872b0e548bf839291ef145c47b5275a3ea479a79cc00b1e7149be4ba858aa47747d470650d78c7a1aea85cc3d523cd40b66cc870e8c9f193c10a42cf859e42e208bc8d71102045c04c45cd8792435a2add0d9205911fe2ad85cd08fe12ea91ac35b067147e643991dd835a24528e5c3d3106140760b98fbb828e02027bcc5a10bd21b72796c41107453b865708d4b162d308605c80f29663036c260803a93ab167c02e444b965e1e64598440d8b0e2d8a06bc80501ad0cfe34586248463272450542179dc2329a06bc0d7177103a632386451145035e40491cb0e3e2d7c8ee8ba3042e2ec43c7840d166a2edc5828f790462))) (q (ReplayFast.packedGroup 6 0x3649bb872703ce48c456c838d21324ebc5cd8a5d8b522cb451b8a73172e2a945ab8b9d16d24a942d584b5037a29729d7d19d263602d252ec62b1d2635e413789fb13ea25fc4b28c3d1a423e6c52e8838871b2e6c59692ad173a211c5ca8b9716ae0e345b4523181b24ddc39381e72462204c4cf534ba69616a29bbc1e707b24ae29a5d30916594d264fa8826a6132b840008b9c9b0b2cb45ab8b17173a2da495285ab080612d458b8aa514e628dc9b48a09037a3612978c6250c423d4497e52c1972e2d5c5ce8b690b5612d46e7cd8d037a19fc6e74173a132189498d80b502e601bc9a452b9965a3a145ce52b3857a0842952cb970f1e2e72951c87108d54a6e59b8bbb171e2b345a68b0725463212922c5490f0948c65cd8897173947ee9d78b2ca3a74da45ce517f908e1e245d7513981b2267c40c86f499b7336c385438d8dd237244dc8c0118b627145058e19071a1cf27cfc99f1032213437a884927de45041608b329b0b32d469f8d850ba60ca43884dcf8f1e2cb45528a73146e2d0c99e83b1231a363c9d28dcf0ec21d7c5048a070c8e34fc49b88a30e223e7c1c850998a1e421e324862080bf017c410500590be2134424841f08421ecc68f4e9790be334a44bcb57172e2e1494292931aea2da20f3c1e701b21c545c942d986aa2f020f3c0d90e2a079c65e8b9d05b2036438a8b9a85b303643908e9715b21c543918a3714e62d5c5528b2d15c22da42d5880315fa0be41db889715863e245a1933d06a20a844bf891711be435418d8ecb0dd60b627c4cf890d01225e44b82488d0321b4390872300fe0df40d685f9020e1b9484a81810d013e261b387210e4601fc0d685f9020e04243f280cd0c9a0092786c1c900713b6e5a1929322ed267e4cf85e09d2f036438a81e7197a1c8c5968f5307b3200c06c41e781b21c540f383d90e464bca732c8031ea5309e1db85a8964f39b45ce8b6911224a4c85241e781b21c545c980d90e2a079c1ec872115b22d5c7368b9d16d22244952933d0b5612d44dc8dcf12e5112e00980de83cf0f6406c87230e2a1c8456c844b16d22e4c0f38b5706ce12d473685ab1cca45fc6c941e783ce4d2c95c444b81b21c8438a872307b22b64613844b16d12b662f58c7d133f177c7a8822888970fac22581e71725112e20c841b1a3d079e2e58e6d2572079c2258ad916b62c9c58785ab21323692225c9bb1955079e4cf844b0f3216ac25a8ae503ce2c6a613c0d90e2a309c5b485eb18fa177c2b482289c430be42d44c2787b2036438a87210b9639b45ce8b2d254a16ac4dc8e550b51267e5ad879916c522467358b9c8ee71924283862087b3036442d88490f6221348b193f50e461c543908d3111221e1c5b48b931cda0f643b98b2c930f4b0491892f08ee70bfc58b43d98b5622f43fe8c01125232ac1ec428b85160a4423746f590921bd4426474390a24edc3b946fb8b3e192461344a5a4964eda179c3471609079e17f8f0d1a0d036606b826b173203645d88b3517563b7c0f3871f16be0bcc5d88bab176e1d545d187890dd24aac252884918f21bd68eb9138894b2cd44328b4b217627f44e4873b09ee0e3e9cf822925350bce5db875517461e243748b71195a12d44dc8c5b138a1cf45db85ab1c320e3c8a741e784d62ec406c8bab1dbe2edc3aa8b991746035c39581e709ca08a427b8a4b139227f44049236845318848e9862883cf2ec45b88ae917562edc3aa8ba30f122cd437492b30b5608a45b88ba3166a2e3431e915f1042079c17f89fb163e34fc20e835b130d097e061834f065d08a69d19309163d07660f0829681b32e644028bb7173209ac5d880d703b21bd45eb825f0e562ba411487870f6a03647908809269a2e3431e81e684bf035c37a86210c4a2f5c85981d9176e2e641358bb117461c7c5af84a50f0e1ed479084211012097c5b8934d171a18f42c382f2894b143c8fd8e910e8a046c08f8f211366107c25246f583b22e6413580d704521ecc3da8f210dea1cac06c934d176e2ba43c3862b17622e3440481e796e22cd45d18aad15022914582932d05f227ec4fe897f1a7e3b344ed8d291dfe34847ab86eb05a23a5c5ef40d98f6a1ecc0f386fb01b11bd60ec80d704521ecc3da8f21084205743c3862b166a2edc5cc826b17622e8c5408a451066181438f8b5f04be2dc42d584b510122c1499682f305f227ec4fa857d0b0e25fc46f8f890d063bfc37686eb133d0bce2d58b35155a2a045228b05265a0be44fd89fd12fe237c4ed8d2121aa3bfc37686eb04f22f7a12fc0d70e3e25bc71042299732076406b86f50452097c79042298452035a0eccb9904d6035c80287b30f6a3c8476d90b30c4a1884092811b0a1e1d0c3a389b300ba077c40483e303b20bca76dc0d704d62e645db90050f661ed47908787166a2d2c1d88bb117462ab45408a450c5620944fd89fd13ea245c69f89db219e421c5b885ab1db62ba4404921b1eae2c143af835105f23b2c18d89e1114e029c3758886a10f2edc5cc826b01ae4fbc426887d1bce1b3c63e80dd02f64ddc314871f1ea140165a58bb7166a09ac06b900521662f5c3128621248a042c2878b1f247e1d4c8fd5005973240145db826b17622e8c8438edaa00b2edc13580d726ee401499f92449db72dc42d5862b166a2d2c1d8882513f632d44bf8aad1502) (q (ReplayFast.packedGroup 6 0x2da41f682ff0b562144493837706fe163457e8ae116ae371c25a8923124a0a847368cbd1739249e1a18b690b56214456180c317f62484493897311d639b42e98cbd096a0b645ab48518bea17e45ab8ac3096a3e5c5fd458d90da168448a86dd01fe45ca16cc86d0b421b9436e81531d260204038806f155e1fd43f987690f7d04ae59680e701b221b440e812b10a217e42fa80490d5a200c36c8b930b520edc17c87c1146e29cc66e8ac316ae2e7457085ab096a00fc12482d906aa32dc48c89130922134c4b389e1017a16343768bda8db30bac11f8241039247940f4847305261b62590c80322dd21464368f1322c62144698412b81ce2c8406c886d103a17e409585a905f2200c9898a3714e62a945a18ac3173a0fcc4fc412b90da3c4c65e8c0f22c610b4217812a9643039c06c886d103a17e42fa86ad17262d0c66e8b1715862d5c1f6834d0b56030c17f84b51a6d2c0e1a283491571039e0738f42843b244c6a640e7965a039c10e85a9076e2c0c4fa93e49607217c2d4884d07d6212449a8ca7021618a42b68ea6843b08747a145c9940222648b5421d9006087407385c9230a267c2f98b85165a2d0c57e93af158508765c28b930b92036431e93a113f628044bf8cb5113208743fb87f915fa2d0c51b8a73172e2a945968b691a3a2b0c77f8b0315c20d4473a4b038c0a36247cd421d843a3884596421d8c7a08749d04a8d8bde46fc59945c981ce303c3d88cbd1cda216c8b1884d10063d0c095817d0302108421786290c4a45bc29d9419091230ec9f6821d93f649fc46f412b8016003c6d1941900b214ec09540e7951a039c44b821d16423e7a10ecb9b112e2e14596821d267e4ae210ec34306c20dd41bb821c81cf2e4c5cd880301b22a345c285c910f220749888a8d170a200c95c80d901cd225e1b891388b932e4c5cd8a8d10064afc06c80e7112e2e745468b2d0c7a1724581878f142a32fc8e94b03a2de2c0c58e8ac926ba0edc1a48f7a912f03642f98d89133d1726546863d165a4afc7828897172e1e3c50a89fb13fa27d44ff8a3714e62a945ab8ac315fa25fc4ed8c3d135a161c05688390b922a7435d8279092a4c1a44bc5ef0bc2177c9c780dd0986130420c936281cf2e7444b80e71b1317ec022915322aa13d2073c63d254a2da4561929301ce346a590c343174a2e9c9b6939325d2362462d8f050be60ddc8b78c5716312a3659092711cca41c49bb836106ee4bc431285ef128e178210ec63d151a2d3c591821d15d92a3631e8b4311f627ec500892311322a3455a8dc715612c869388e6516422e12a10c8df05412c865cd94210c7a4afc1b5837f164150861b083770c7a2c824fcc35313f136566ca82a0a4e349c45c253b7868a315a94acb4f252a2c22938d2711006399483893110bc218944cf809d2382051c9db4f9fa6da3e7a938d2711735507e2d5941d9dfa4fbe72a8a06a4e339949384ee3926e3b8a938c63d24e139964019139170a41c49f78e64a7eb1e1c68d53ef81b221bc40e85ef0c4a18849788f510bce03748e0805900ae22c420c88bb0a2a15b42b087830fd5399606c9071100618943108e650c7a3ada732d3ef1d6e37840858b2d0b5221bc73282f9076e35e417589f508e224d41f58392a7df16a44378eb7173a2cb40858f5305f20edc6bc82eb13ea270c49a83931bb20fac58b8cd9177d48c615a87bea0e341c443792311006203c408899f0bc208a429d865d02ae054c9dbcb2d1ea638fc6425231a0e218ac596886f24612c865968b2117394ebe17c8d1ca52b34745675071a0e2200c94a80d9103a4dde5968f53267f0dfc642529590064a54988c5f319094c3e64a9030a52b18ac938cb2d24632e7476d8b9aa0e3200c06c907122730dec95f50719dce0bac9794d89965e2e945d38b87168a4e4c56292e920122952590cedb16422dcc94a8acd1b122d327cfcb2f174a2e9c938917716893b9e0f38ee70cb9079e2a481e69dcf05640a9847283cf15043fa40d981b21ffc0f34c8596862cb457e8b9d170a2b0c1f98c849d9f3d4c5974b3787662e72573cfb10b81079e06c88011726036440081e693cf0d1c1aa8ab4930f279c83b48199176002c0a744e590e217e40d6837d23b601c484a43d98dd231620f3c3d903ce03649188819130e2b9c39384e50bde177c763885f20e22cdc8fd8b96966f4c3c59b4ae79f3e03624c3c3d9103248c40f3898717360364393916f172e2b8458b8b690b563dc45ca900523f5261e5cd81e710320f648b7923101b218145cb8b2d16ae2c5c57e8b69096a0edc2d5914f172a40145a183451f363c4c42e8a2f10921ed4218817723b617e456180c309a5206691880d907b2079c3028e9710323b3c789885d1092206c3938b9b0f0e2e5c5968ae11686486c512933f15cd206e217842d172e2cb45ab8afd16d212d417c85ab229e2e543d989869033036440c84e50bde036c06e85df0986130476388bb0dfa206c2168f5a9033036489c899f103221348a19141085e2cca767d37717361c9c51b8a73172e2a945968ae115fa2e145b4928516864c4498982f90b560d444fd8a0111be3b9c65a8899014e39d673a8ecf07de3cf29bbcb9b1f3728dc5398b97154a2cb45ab8afd170a2da49428b43262216ac25a82f91aea27ec336897f12ca32d446f8d211f36174c375940aa463) (ReplayFast.packedGroup 6 0x18144198d3116be0aac94c4c2f8d06266c4d18be9111e0fbc56e42ab92e6262425a85d302de22f46008c2f18b21c3c15590c69a6316842fb92a086e3039c59a8ba316e203643028dc717320dc421c8d37100a2ec43748bab17321bb43758b8d15022ab45228bb7076e18f44128d3113f627fc748897f135a04bc8118eff110223844a88ea70a52161c24b4d3788722e644028b990dd22eac3b28b8d15022ab45228605176e34c631e83b70dda1bac17c85ab104a134c4fd89f513fe25fc65a8935135a408c8bf8eff091a220444388830e0623844a888db03a23a9c2948d25092e174c1c6857b02ce4964653437181ce2e8c6e386e917562e3459a8a81155a29145b8830b0c0a34c45a58e0116be3adc419881f0c7a34dc1b88bb0a2ff02bc31f85c29ce31e3c7384dc781ce2e345b885ab166a3b1c0738dc7176d3cf63fb8f3c93f30f044fc48a58f422292841cf87210545ce185917295270bdc549510f8022443a433c69b10cd3d562d68f5481330bf404c517b8f8245fa637c55f18dd04ee72e813a8db321cc36c51758252469a383c0310e0d34960198d24930f0d144c3517385f24c528b8c8070e6d012e419804a996f12e465b46818d02114a30cc3510c3145a620993d8829305ec0a4515580de4d6289cc15724191d163a2917a905f21cc417512190de45d2011d12b00452fb61348bec80030c2c00041f78dda07da270c05b09c1440637492569a4f18b469350718d324752834c2f92201401617b9168813316c404c4ffd8f6a4f727efc695269922d637688b49f7704849bd4fa985f24d4a7cfc36324a93e76347923c9f3716848b84f9787123ea224ac4390929085e34282169e631a247984f7b80e64722771c5251f39121e24390689d3f0a5474f4ec785f218f475f8d789d730de48904ea78b5633d435886bb0cda066a698c4cf1b8e34c273ac66d03221ad20fbc79303ee1c32732c7931ffa1c3272fc791178934c60738b3501ce1814698872d148a2a045d18b8d16e22c145db90350b560be47b3863d13f627d44ff817512fe3b3449a89ad08f63bfc2e186ed1116222400480af120e23744ab849700a614a49c186bb02be0452700ca4515022e8c5c68b71160a2d2c5dc927d0b560be41d783f31dfa28245038a0d196a237c49b89ad1dea1bac37692f920ea059c7948e009c831e740fd92b09b9f19ac6f64dc781ce3b7a69bc0e71a6e2e326c2c765204134de06c8b71176e2ee42d5863d0f5205d42468b990eca1c0c3a590650572214a698cb8d160a0be45d18b71176e2eac2d583611ecd039e3ff80e69a1b0fcc6c78eb91a713396736897299c317848c785e6992b4e1c58c4b318bde178459885de97f71fd472182f497b702b455e4b3986364c8c4894aa7954e3902073c80101cd2c0e424884d22c61ec45464af184a2340256ccb4f16122eec59c8b91275e2b3a557d11d047d2a8e9b68ac509a735e464a8cf6822f030c1a4878f0b56363425a84d318b219fc68183c707921bac37689891322045c62190d511452a4e056834915250dd63c784031072281c49b8c5b14120edc67286470c8a0dd252ec5fb2345252e2fc85be90a30ec4428493f87e60ec44a589fb1412110c85d8839058a1d4c55143778bf20ddc40e43759f0a43ec45188d711fe0dd2428cd8f274a281c3158ee290371b8c7dd86228b7f0dfc40e458d87e62aba24acb03069a2aca1cac91712ca16fc18f438d896a16ac48b8cb511be0c7c94c85d30dd61bb4053816f1cbd0dc625a85ab274205d44fd8495092225fc65a8d212532174c0b7940a86c31ba475f42d9a64627d20bacda92741039e0738b9a82e721b42d08175103904ae43685f5103a163416c40e781ce036409581730bd6085c1b0887108a6200c40e836706f62bc21b0c0e702e6085c0958b2d146e2e4c5cb8aa516860ec45ce92a5267a4e948c68d8f0c56191c3228753144a1d543b08a0721664c6c84c88ab126e4d7c9b18625120e0a640858394842f17ac2f08e5310ba3b1a0b9c12b01ce036410b887117262cb41b08371100616a474b838d14ba05cc984437196d22d5c25a8b970b562cb458b82ff1b0a453c8028b9486c321c42fa8361103a2e741b8837b1d09114e43885f906fa20721b0c8710bea20741be837b008e3c4c670934d083e24fc22984f10b2a003c2d242178256039c5c98b9716d216ac10b85f516ae12d41b08b17103621746e78b9c86c317e45618b43165a0bfc530834d10a1085e5c98b2d168604ac073836110ba2e74952933d10724e94503862b126e085c2d4437592460bfc6ec88df0722059c6d381fb233d0d865968b43076204ac5cb8b9301ce036440e834306ea0c8c401836b06c227cc57e8ae11e260be412483eb122e3f7a1bac34316862cb458b91fb05fe29841bf837515862bf45fd89231fbd206e09592c11006039c789881b10912abe1d882f913f1249e17f834d1a190d861b5836125712496255857709d904ae073886d02560d0c492836722ea0dc41be8ad922de2cb458b8b6915fa2b0c5ab80c3076e134a492c12b01ce21b406c89250bd6178456c85a102eb163437286dd02a605d40404925965a04ac492836126260dac1918a3714e62a945a189f316d22bf457085ab05f2092448989e11cda32f45ce933d13f124965968b9301ce04ac1a180d9146e29cc5528b43162e)))) (q (q (ReplayFast.packedGroup 6 0x2a8c7b48d790b8a27ec5ac897f196a408c26885ce98a71a7434f885f18a644620bacba5170e05d45974bdf8ffe05bc5ef8cd11a62197c6788b7516de2dcc3c78d63250533c65ef830b1ea6197c67885c51002341a678c80119e134c61858d370e4234c269bc7ff0cbe0c2c68387151a6333e47a94d0797364a149fc83b7113533e6437837b05d6391435481851c2933c65cd928509a62b0a668c16f17be1ffc4008b9b173a4a1476d4c85900232125efc69d0d3e2f7c42f899d18a7107c42587b5100239b25efc65f02de2f7c617c80116d12f7e7a18f0902eb1fdc185863d274205d47b489fb00422f0e4bf8cb51a4a173a042c7f3010a1fb24cec00b001e0034400894493372f0c67b489d883e44f2428c37d0bf63c2a3fec41f0df7216ca034683a09e0cea2e2c5fb008a1c9c53c86a9030605e466f45b5a7de3b722afc5bd06351366005800f001a2682250c35315690e563b292c8871b2d345b9941f1775059e7a1816702dd0dc62a182ee82df20045964167900249fc7638b84826316d425b8cca807b039c06c8ba306e2059c2e2813117622cd43028b990dd220145db83b717561bb4375843905f22dc42d58a81155a2914185816f17724b1c3c7800106ea2c7c1ca80e5007a1d4c87d89fb13ea245c61e90411f4220e42038abf1166220c49780a706b20c6a01ec3b70942039430285ab155a29141ba8b1f06c61e3c17c8a810abe2d7c0de803d13f6367c41185cd1f0a1d7c734403d896a259469f838d0e2207440f68703047a123401e84d88abf42cc0d683630bee011436f8e3f19a21654068809b1176470c9a844a18b5618ac3268e93104a3a440f089fb0e0625fc24685c0872b0c2c9638b3516e22b2c26990990c5642cc98d8625209e3c443de8f211da6046c748416f97622cd41db86ad16e216ac5408a450c0a20cc43293a3163e0e5407281ad133627ec4b28cb51a7e128437086e30bee15dc5af84b52532174c26d816f018a221c440899d113a1a0c00d855f1e8112863268e931d224d6c7248fdf1e410e561db82f916e216ac5568a45159602b487f84d301860d243dc8a93122619143238a1307fe32c43b08f1882632e643748bab1a6e2ee43b28873166a20145db83b705f22a045568a4516e20c2c0988913122e30f44fd8d9f20824cb42e683eb0806012c55f8645163e2ba45f4836305d609bc235877708e2054402e413197321ba45d58d3717721d944398b35100a2edc1db86ed0dd60be45b885ab15022ab4522830b02621d0c56581ad23ba2d7c37d84b521aa32dc3fe90b30dc61894250857702161c0c0e88851063e4cb40538883157e0e546cf485185f227ec4fa89351bb20e323fec62b1d26170c77f826f17bd04c64bd897f126a27ec09845c581ce2e6440280e702ce0dc459a82f916e216ac5d18bb7076e27843fe88df13ea244c48885c510a230bc5dc88230ea604c2617cb3505f216ac4f089f5076e266a4d1c2e503c23ae24cdc86510461d4c72493ff1099214618592368b8b039c59a82f916e216ac3fe891113c2244c4fa88df17320dc45d185c50eca34dc0988bb88e8702b46319111063d04c65048b35076e0be45408aad148a0c2c3028823265a17348208d9f0c8a39a455f840704fa09d446c81308b8b039c59a82f916e216ac46f8a0913c227d45d18a81155a29145d585c517720edc41185cd207a41043ae875b1cd117161b8816710e6039c59a82f916e216ac45e8c0113c2244c4fa83b717322e8c2e28b1f21fe2b2c6bd81ad10e6171458f8b711a621b8c5af87430ace1f7c25a93ff08e2341c1bc8ae88e0b272445e41679d52059a155c5f703461b820b3c0e705562edc0b38b4a8aa3127c02e416781ce2e8c3748bab0dda1bac59a83710d5a2dc42d58a81155a291430288511762059c057864719e243620b3c6ed0dd61ba42d58c2f0ec20b4c7c389fb13fa27d465a89db126a1c142e985cf0aa2059c3c7918c8aa3157c2a887ca82cf05bc341899b13462364447816707de34e2382c705219d30be1d782f919f219146e38c2f12260fcc6294cf9875e0be42d58cef13f627d44bf8cb5126a3bfc44388db12064e0c0b3811502d61742617c3af05f216ac6e3888d1146244c48b88dd11fe220449a8cb113f64e0c0b38f2919f230ba428c0e717322cd41b88b710b562e8c5408aad148a1d9469b8bb9196e4e6c4bf891710a2380405786470b8538061d782f91b8e19149d28eff22ee1e9433f849290a31d940738b3506e234dc5dc83f305f209bc74991cf10a2426431291c70f0e01749818fbb0e95371e45188a7110223bc053831b063e0d440eb4d3790c24f02155c0e705562d2a2e2d40310990aae0738b35176e0be45b885ab12e6262445e8c010ffa24444f089f511be0ebc1b886ad17462a045568a450616181441188fb21b21d4c29982ab0f824f1c7c2923717d2223445188a7118a237447f89552736171461784b90abe33e438981671f5206fc9c145c585f216ac4b9898919e61712617c3af104623ec29982f9185e05ac1f8c3f11a71171617c85ab12e626243fe891113c225ec6658ed1096e059c24b8d390b8a0fc41f68f828557039c59a83af16e216ac17c89e113ea208c3a988df06e22e8c18582ab17720fcc6cf8ec285572ec41d785ab05f227844fa88fb0c56244c6758acb12e626243568a81155a) (q (ReplayFast.packedGroup 6 0xd9c8834e5d9f8e37b2166c803059939265c98b4315c22e6c9d98b949c2b109c87a4ba7972e2e4c5c28b9b22622d5a4dbc9b7174d38069668b9c9bb309a46ec92670f56003409383a926520f52659c5ab196537663d6826724cd375e3e8805c981b1e149228c0c9aa3145c6a8903326d64cbc8a94baf856e08e2576c05900ae1e024dbcb4f17762ed45d78b2315da49dc8bd92e3136e34b26e6c2fb1cad36b66ff88bb1b5a2a524bec66b0c7a16ac677897d13f627d44ff897f196a30f44d68eff1f323bd465c8e751cba36ca6cfca8904d9364e25b900e8e3b04841d5469f85ee0d1438e8aa88c7f1a7c28dc42b1099139e2738252859b200416641958c7e065435a42cd8ffe146a019c2cd0f9100c6019802f0062364a28dc51b15f935ee2158c6496e72dcc54d8c651a3e34c669881291fc1319609393c318c92a6e2148a9a98cb01bc34f8d3718c935b6214842b222d34de28b82649a631ed41338ffd19a3145c3a84b738d3a406428a87b317aa18a453e924507421d3228dceb70a362dcc5c28b9d0c7a2e4c5a19293254a358c6774b738a362dcc6988a250a9a18149398b9316d22e149428b97172a27f42d58dab13b627245cb8b95144a37342c4c58914952dce37d8b6916862e1494285ab19de27ec4ff897f196a26b481885c31dfe39d40518b73162e27cc213833b220e02e466882bf1da2197c9024b73996a2e145a18aa514e628dc5c982f711be1bb47368cf11a6e197c5b983f51e7934de597917527f534c65eb8e491a0f29f49224cf188521ed45f74cd191761a7c5974ccd867645241a04b73868a248c65a8f2b20ee0cb49b985ce81270bdc1fc834515523894196883918e2024c6eb4b63907620dc1f5878714e92aa617b83f9068a508228dc7ff0b522aa45b1851b173a15ac32f86fb16e6502481081210ea6189c72783a507d63adc629cf4924e52d8e554851b0df62f7c5ce8eb717262d8c2d44bdf8a2a4a7ca044bc385ee456a28dcaa90ffe1bec5e186a9146a38ec0bf8183030a393c1d58a890c4e0fa402c81550142146a5e1c7ff155216a437d8b2f173a347c59b8b739d6e2e4c5b1cb4325264a145ca8d6d1bd92cee17b8b16966f38243b48e37042a393c8de41b3836605448de4b2f80de049c31286290a76393c53e865d0752055c8ba851b9556146c00a826c9557145c134806895531bec878885b22c62aa434f8d1e9553216c878884d15374b5c21592f694d317e484a498b807a47b238dc8630e36458c6dd93ff280d1c6e431940110991bee01e91ee8d8f090411e82b10421033621686fa807b181401e865f00ea2dc45228aad17462cd42d580cd0d161a1c3448f211772035c363871b0dd22e645d58805176e28ec5d8878f06ea0ecc41b8b1f1e22282405c898a947721cc17187650f5a1fb238dc68901ae0be45b88ba31d9a271c4fd8edf0d122ee434586871e4216ac32f8bb70e3639c45d8471b876e16ac72a898925322d7c50389b915022ab4522887305c616846ef87f50f0e1eb43a9883f1756209c39e86450c8e092c9458e688d8f01d401e80cd0d122cd45b885ab1746197c36386eb0dda2e644028bb916960fcc1d782f915022ab45228bb722f245dc77e85330c8e2824503891718b624dc56e8dc68d8f2ee4a0e8b4a819b01d45b8803d019a2e645c685ab166a291432f830b100a2edc31e932d1ed22f0c4fd40cd80ea2e345b885ab166a3b1c74180cc82cf0da491740cd973201d601e816700ea05bc34486870d16197c38d87150ffe1fe477c86c7019a20042dac7f716d22e5c6c68b56819b0c2c066880100920c2c5cd8b6916ae2b0c1db92991312320412485b515c11b1e438830b0bea1b1c1d9893f86f6378a38dc7ff0ff21a24343868b0cbe1c6c51d8aa922322e9c5a28ba505324e4c8bb9179107619143238a0718b624dc56e91a91156241c6d3471b8cbe1a2438d8ef910024cf45b48b57107630b494c471b8cbe1a24343868b0e363be476e8a09140e245c62d893710021bb437587f906162e6c99e8b43154a29cc51b8a15076e173456e86451b8d1c6e2fa86e910da1c8440e871b10020d0c3fc8b9b16862a945398a370b1a24fc4f989230e3b1c1c781471ba4462e745d78765154501d603a871590022e4a2dfc7230b7d01d60b787ff00e91b662fa8aaa80eb00f40b380751d6d1b1e06687210db101d6185868b0d0e1a2432f807510e21c543638a690e362a6c5b4871d25a51c6e6ae871b166d29a6534871d0e4e2a6c5b446c790e2197c2298a6906f6207436385f500922a6c90b82df08e2307411f4a9b85f216ac66584b5250239c45b14a69876e0be418583b31dd631849954715861601d417c80cd185e16ac47488eb253229a438a872116ad29a636c85ab11d223ac40093f88db317d42d090530b8b011c84740cd90e2114c0d6837d0bf22144391807f212a042408380cd11760094171841920c516d6391838d86f61b64829407585f201d454d8b75145a29a459e8b7322ee0fcc1d786450c8e3bf45048a07122e237c62d89370b6216bc2de8add07220c7c45381bb110d01d62d582f906160e3447489e112e623ac4fa8a0725324f6c03a87530b8a2a8c2da8ef8954721b439085a11999171659d8efd16c505d65a18ceb1585059e01e81670ffe2f7c5b58b87165e1fdc32f830b26da2e940ba8c531d9e) (ReplayFast.packedGroup 6 0x307409487e694df0dac6a88a6f1d0d2a865ef8b2f1665293e5a18aa10c7a293a550cacd206e2c1a537c36b1aa23b0a519cb43146618f45618a4f13f625fc8188afc949f33bc57e4a3388b22b345838bad107240dc1f588d11db20ce2433c36b1992219a507cedb161127e676093c9107521e62ef85e11282130c79544f18bbe17847a886f685df28cc5378aa116822e3c58a8ac115f60fe417b89f884f713cc278853f05dd06be13d81af10024bca13dc1af04f6200c6428d5d0ffe21e213dc7ff0c0a06bc073865f164a20044018b85174e1cb45ce8b4317262e5c8b78b2d149e28245038a0f122e248c69f893711322bf41f9878f075e34341c88b1719fa40146ac8df3068a065c047827b18452c960d78b251006200495c4b258ffe21e416681af01ce1a6c34b836b100237c468f8ba7040e0cf406a804906720ae415982c125921d4411b82930c3e3032117cf53164906be166822f0ffe06bc2f78b5990022e9a524ca49260218f45ac41af845e06bc4008e5d1c013cae4a38f198c5245b43124e5d845e1ffc4008ba7170a06bc43c82cd1aba200c2d48eb30cbe39745dd8b231db70bdc94a4e5da55a39745cd4eb38bc244dc04f8f18835f08bc3ff88790cb20b344018801174e37c459381af0cbe1a5c2758eb3173906be2ef85e11662130c06e8c0b001a098c10483a3035e0b0a6f8c36b1be1308661085e69d871a5c34d85d91bfe3142759cb9316862e1457e8b95158637b4504928d119e07b48249036835f0a340d74e878d2e1a6c9a24d518846453267cd305119126ee5c98b95137623225accd4927562d624a0c5df0bc2122437bc9470c5108be401822e89d7108c2128d1e845f08bc4008f43103e2e1416684eb0bde33e44a089450dee2e746a8865f0d2e1a6c72e800d0ea63caa6a8ccf90bc244dc78c80d31176351468386210e8a18926a2d0031d462dce14881ea8def0b342f78b731a0e3d042f091370c42189406e8745117513ae11788011e86207c5c282cd1a8a35442758945102e1bdc34b869b001a3cac3a98d071d0e302c9a746f7859a295c80186f703d629f49784a579a0e189431081270a2a1d1459946f784d21bdc1eb874b0672145416087bc89d70b344008f431a8a3544117881f170a18f494b812918be16a440b84c71db62e74759865f14ae42241e084ea9d670b340948c5f25e2179c9248eb29a8b20041178f43103e2e1416689411d8635143a98d071d0e3cf47a0c6970d364eec14981ea9e7b177c7a88620928320047a18d51059908be7a1881f10f2200416689410bde35746f8836b1aa233e452f82691e321a5c34d800d04064d840e78f2b0f0a150c2a3822e9e574b249f04f198bc244dc59780de99f34a5c0948c5f1e321a6c67c800a9e3304a462f85e117fa2cbc759ce4f1a0e3a8c45d4a579ace42224a0cf431002207c5c282cd128201246a88f1914ae205c4098f2b1d6609a4008900307ae1d2c78685150f7a0ad411f4f2ba6fe0814211921294af00441668d451a0e3cac97886970d36131c52b4f2b84d20dac9bf820518164d8434b82149e33251476192970252317c40b88131db61b1c01391e521593b6e06d8423084a37fc19e4d51903e145c6a88d072166189c595812104ce1d441608ed387463b3e14a83e89d87251494b812918be131c2ef85e30d3622ec67cc267259242b414a8c0c92833d0c40f8801170a0b342f9837f19f225046648d451d671d4c6838e87a5e2197c5ce8e5d9a124e9c4fa4d4584d20f5c3a585151ea21ef416093e10bbd332606a8cc899f3145c6a88d072166189c66a8b2b013a06cc08185dd13e2151c254494192822512433c5f31e0a3a34211886696e70b346a88b7304d2400c1eb874b03d6145499b87bc96e717bc4a28b3110ce108c94b4b279e0a03541b68e8d0d2e302c8064a35983a0cf24a0c0cf0252178c62f84c6905311c4235815103610b361668c2e8d3b351441c44a5952220921e5cfb119e90b3640182cd079621bc40086fb094a1ff48b1863f1a3d12964008b93059a0f2c3ff8801094a1a745c244a58df60b341e584a5128220044148b2716a92506208836706760ce4428904f179e0eac5448a351ae520a637d82cd08220d9c19d80b9094a20045ca8b9d0cd63972252c801170a0b341e588010ffe12945c9869d8b522e6c31e886f146e29cc58b8b9d0d3a0bdc33582eb0e4639649fa8f7c8d3b18f42d58a3714e62a9457e8b17173a2b8417b866b068e32dc72c8bf71a36374c56187a5116621449fc9201132224a474344a5859a1bec208836706720cec93a805900b61d9c97392691fce49443918cf91f210f2e4018801059a1bec1e5894110be105c42684a510961a7488e87bb1ce20a6415d87ff170a4ab442f8417109a197c736843916e616a47a183a3075a18f42d5882913f627fc4bf8cb5135a45fc67b8f991da2173c35a8161097201e25b9caff174a2c6417b915e928320041e587ff255a2e14759863d104227d461e8ec317390f2e40086fb0ffe2dcc16687ff10021bec7598b9d170a10e41c48941064610441b38c9324ea02e429083ca92832e4c58b8b970cd618f43c78d1b146e29cc57e82f71cb10f2e31e866b1dea262465a8c4318b626a45048dd518ce342441293790d6a346c64783cb202e0ab44a04ec38cd64f42753c63d0cd620ec5f88d209ce3))) (q (ReplayFast.packedGroup 6 0x28e4856422f8136200429d81af0ffe2e6c049822f10de0b349788a7d1b7209945e7803702424bf432e84ab098a003c17181e7102a45a41d685408bb72e7467c8b948a832e4c177ce6d173a4f9458b89fb1a7e1c3c46481f515c908be3ff809b16b100ee2a48780806f00ec01b85e681371ffc0d78093059a08bc2f785db10a2026c34b869b0c320bbc2a08a5e8137178489b8941128e026c5e78011082a037a2edc2cd045e17bc3ff853b0126176c34b869b05de200c4008d1f0826099c5f79275223a016c28781eb0e9e4b642a388f7259d176e2f785df0bc2130c260809b04d2498c40188011a3e104c6a28bef1e9e12660f58a6a81371bf404d9297082645d2117c7ff0a7606bc04982cd1002126411786970d36186417789450a8300342098bcc85df1a6c34b92970826002a117c2cd25e229f4177822f002a09a46ec8bdf03d6131c0e792fd041e28e4527422f859a08bc2878767175a4aa401d44998ffe200404982cd0a821ffc24c422f859a08bc978453b90060b3404987ff06f606bc400853b0d2e1a6c2ed8a570bde1c9c78586591a3e104c16f8a0f14de098c101858e94df32140948a89075607a45d74a0f808a3ae411f80270392283a52bc37b174e414c17587230be6012411f8241183a37fc15b8203141f47941d145db859a14ec40080930ffe150634d86970cbe2e1468f8a0f08262fbc2ed93e08a77200416680930ffe0dec0d78a5725e214ec2a04a5790020b3404987ff06f606bc2f78727226e3c2c2f08d89128e2f3c20a87bd8826347a29dc2cd01261ffc1bd81af25e214ec24cc80101260b3424c8a5704d20f5c947874b0a2a104c3de40b781420f4405b4a3586923532507cb851a3e104c1339297128a145c5f087510bb71d4c3c38b9b0c7a35945ce4541974e14ee43782eb0e463b9a132c07100de049c034826504da14ec5134499859a454c0d7809325e2341c819894505df4a5c09484150826317c599422f8cba04843148ce10a2e00da0d7c09308221ffc16683671926037450e83391d1a20040d786970bba4e6488e934f05620adc5f783a3075647d430f8de1091611c424c886f174d06be0d7809308221ffc4008367059a3a3464980dd05de2e6c19c822f1cda2f3c6f081ed174e21bc238846d05c60eb48fa8dff27ca141c2c989fb1a7e2e4c81685db1a1e15d2177c5ef166244dc7ad800c845f49d402d850f042a15241eb8fe6835f0b340498367192603742088a1d067229bc6a890f51bfe416428884c50c52188409087ff0cba15042a285490aea27c432c886f05d61c8c3fa40938126039c32f81af100208bc9f68eb6845f27d461e8a43173906be3ff88030b520b3404980e70d361a5c17792bd036608bc0d79318836703541b681b285df1ffc40088030b520b3404980e70d361a5c32f836b141e081c19c82ef067a035456c929b15824fb2177c3eb141e0bbc56c929b160e4b22507c4332731157e1708207047d0bbe06a81b3946a3a320d7cf5310322ada049c1af059a06cc3ff85a91006200450780930cbe2e741778b9b170a27e465f8aa085df1a6c34b865f05dd024e50787ff1002200c2d482cd0abe17bc0d981af166e177c43c8b9b170a12ac0728b9d154227ec69f8093168a2c3456b8b4703ea31d2049ce6d0b96024a560c9fb13ea25fc61e91611bda2e245639031168d2a8631e9166949f4c941d446198a2e2cac3d68fe48abf06cc0d782cd0ffe16a44018801141e2e6c5278b85173a157c2f98618949f2a8432f86970d362e74177cb9b15820bba507c80103660b345938b4310021ffc5cd85a9170a18f45278ac2936b108c5e648678fea1fac15a82ec8c3306cc7838c5307f2186457f8ad122fa2c040fa88391a82296a30cc63d149e2b145588619158d206631e8a4e85df2d0458a8adf21a22bea0d9c1af059a219c40182ef172220643ff87e717762c8c4da8a0f0d2e1a6c0d9481985de2e4416681af10ce200c3ff87e71bd2308c5dd42ef90020b340d7886710060bbc3ff87e7136a1a5c34d8b25036717bc401837f008a206417081b3236e337c08482b7019e3af401249b58ffe17bc4018eb3226e177c2f0837f165e130406788bb14be0b8410191b685df0b340d7872310ce17bc40188010ffe16a43f38de905de2cdc32f86970d362e6c4da9117179a38241f58b06966f2cdc89b85e1165e22ea6f4c7ff0bde200c1bf80451bd22cdc89b8b2f103137a602286970d3620645e682e1183a46da3f3c5ef06d629bc3f38d51226e343606e88ba990b297c06f8de8936b314c65c8a07141a316c4d689b498a718f45778a4f1569219e4338ef89847283c59148679006219a606c9f5187a27e25d6d2fd0c5126d631e8d090d621ad43a985770332480c4ca486790ce20040d787ff059a26d459285f30b52157e7368eb7162e2d0c17b83c107f20d1462b8c5b190225cc2af8824812727d461e89fb124628dc5398aa501262c5a592c2ef14662e6a4dac7ff059a16a4550865f0d2e1a6c75b8ac116822c544da83f91c122c1e3a98c52958318f45a18cef13ea30f465c883b152a0fac5e64aa1966e2a82519ca331685293e9878cee94672c5c5618fcb15f9219e4008b93059a1f9c05c81af06d635443ff880314de2a844338801170a28cc5048a07119e316c52747e794de0dac62885e719c20cec1028629084a) (q (ReplayFast.packedGroup 6 0x2fbc133911d19420d0419c836d145500663ff88011736200c2d480190cb22e749568b69035e16ac5a183eb07f20f045e88bcf1b722c5c4fd8127196a01dc1b581b1067612ac6d741b190020dac5df90f5128a144428284a90915006601187ff10022e6c40182ef00321324265833f2165006612d81b114d2037c52b84a904ce1e14149829513e24b6c8568018836336e44e881b1005637ac53a833f223a247a12dcaa114d2037c52b84a904ce1e14149829513e242b412d4aa19b7227440d8802b04d229d4749833f223a4d82177c0230ffe20045cd8803010a00ac3268e9304c20cfc27582ef1b723b3c4b0826525210cfe74982610c9a1924315833f0a2a0bbc767874e9453494471b874c936f283c4db458f8b1e0e8c1d5828d1451285658b8b9b173a08bc50a499b93361d4c99d92ac9337266c57e45c590e217d449f84530b892a562cd86cb23ea0b748de805c9527009c02e8d9125f6251425f8d1e951b2da43dc8ac293372e6c5b4899b158508ce3908d5d04661c1c3f987f5057637e476948299fc620a421a4a6f8e42357411987070f5a1fca534c6490a1e4ee47f19165086914e684e853925c9297e374873c81bf10d434581271f26037c8e34a57a5924cec21a8e930d1608524c3c3c105aa07d44c34a4996ea2d3c5918b09159e28e61e08a92942b41bc5038c5b1691283e9568847173627e69708838897f165425f8ad525a1279659e8b0d26e22ae24eecaed1d9d232e465849b00d927463458092939736e4039826500d6247e96c871d93d61c744b044d9932a485c26c911914362a5479c80c3015a0d2401f82f703ea247a4d8ce6d16ae2da42d58b6917262bf458b82f718b11a06340868b0bb50e364368723071a252c02449af9bea20ea43dc87b13f1268682783aa901b20342fc86dc93331a1c3458d1e93270bb4141828d07450a262cc8e430dba3a4c74f828892830a4c0f448f79d9e3d6244bc06f00e60aec88e83ab074608ec090896090530acc3f948138eca3822406c6e3203a18923b3cbfd04c60964803806a8e0f445c89a921724462a544ca90b514350b7616e931c8dfb21c4229837d035a17e484a86198e5208d423845db86fa06b453445b584c23a443a74541962e42245b48a090b562bf417b88df0b6a2e4a29dc36b18a2307419d4499a7a228245038d3f18b62f2a08bcb17173a0e24302803197262da456185ab1cda12640188b57146e2a945cb82f7022d142e2d58b1089471d7c2c1805e89334c7c57a8ab315ee26fc25a8ee4881b2e6c31586491d2647d417784150826347c19fc3eb26761f843a9878719822e72177ce93276a37ac0d842cd97fa42cc4a28023173649d49478deb0a861d4c1d683cd08c617e45618bf5122e2bf401ac2f721fd00ae5fe8621263608540d8800d17da3a8c1489002803326644e589d11342005c00c802b132627944ee803513621e3c25a85ab07f22aa43838c7a84cb145c8598e931d3e4d1a117c3f9168506c64a28517216619242548a0513e24f3426541af908e3cdc41c4105a02e111206fd33b04c23a7c1d440cf85ee0d1425240938126049c6dc93c300d1024e03780711a6d0216093842515123a4c19f4077a55a39245cb4023859a01dc34c80e71d8a1ffc40180230126216c58193411099008e34c87ff0046033c40793bd109a10a42138c11010a2a32067c07117fe10ac632924a812701c459740858ada2eb203bc2cd012601dc07386970d36200c40080850bde033c82992be819f2004401865f112e347c0678b9d170a4d945038c5b1d6e18f450a8b2c819f17bc0d9841906760ce42ee82070562011c13d880d105102164008803059a01dc073869b0d2e024c06792bf10de0dec82982eb0e4617cc0428049155d033e40085a90ffe0b3403b80e70d361a5c32f8093112e347c5d380cf0832287419c934f056e0afc66840cf970a2e6c31e80cf1af22cb2067c9f513fe30f44d693650d6210345da40b7815a0c7a04dc2bf0ea101de04982cd035e14ec3ff809b00ee17bc067865f0d2e1a6c4018801216221bc4288721008e02dc642800d04c6104c17183a323ea0f3c24c8e16816f1a6c34b80130252002c8998a4f0bba02da067c2cd00ee17bc3ff809b0a7606bc04988790bbe178442880d3100212ac26184c1013e22ec73692ad128a104c13183a3075a0f341e781eb25b207b475b8b9d1046211c4fd8d3f0e262e4a03bc09b0ffe14ec0d78093059a01fc06f865f0d2e1a6c117886f100620045cd82ef041a01dc0098b2b08260b8c06782c3010a204c40a916908e247d41e8839f0362142c01281050c4e177493540cf8f0e0aec13283a280ef131c067807685df0034209826307460f3c0f592d903da4a345ce40cf90de04a40058a4f08260b8c1e883ab0576021440988150bc611c406781b084cb0eb49f38b9c80ef26c403b89af0946264a117d2ff27a228245058a0d1a7e276c4d68b8b2602292493c40df8ffe14ec0d78093059a4bc453e8803100207ac117801104ca1054209820f039e0e843148ce11ea2037c2f985de84cb08bc00a809b100214ec0d787ff173616a416692f1179e048497e865d0956131c290854d17262e7458b82ef0bb60f241e3840b081228dc5398aa517d508be3ff82cd035e4bc453e809b012608bc20a8413166609b4132803715aa13145d642658252) (ReplayFast.packedGroup 6 0xb1414b81d11ab2491c190402b885610a41f58a1b1ada36b489a92171472265200bc42b08520fac50d92d71ada36b4007800b223244d479c8987002d006601185a9003201d434280e68033200440187ff0046006434285eb1ca6178408b802b10e200e489b9121266222ec209803080731a142f081171e7a3d443248e9323ea2b6c1d18411082613c459981ad0ac61b92015c02300321a142f585e1100200ac01c872102e500e600c80230bd61a1401591370bc2045c45d80391ca6130440088030ffe04ac1f592611fc60acc0d88879136e1c9c1bf911e83630bbc755933b140a015c767833e82571a142f08117117636e413280370cb2098c1d1858f075a080c03b4117824e06045e7403990061ffc59887e701ba302c9dd89eb0e3a0e8a015c01900461a1472985eb0bc2200440187ff1e7a3d4431586490c9a3a4c3148adb024e00ac278803901be28a470040398c52049c50a933304c900ae01180190d0a394c7a88629024e17ac79e8e9315b6193431584ab0bc220043ff8f05010200ac4368a290dca39b42bb85991666021421183a3075a00e441289fb1a7e39b45c988910e1500e65b08ba5177611645758acd007e336a015c02300321a147298f510c52049c2f58f3d1d2612ac400802b07d630444f78b9d108e26ea015c7ff0d0a394c7a88629024e17ac79e8e9315b6200440183a304ca0eb403b836b010a13149bf4019900216a4011801910e200e4015865f0d0e1a2c08b85f5162e347c54a85c5102a45a41d691f50c921b9c0d68a8c822f20043de8801100616a408b8d1f179a04aa08bcb171a3e1bf45b48ac30f720eb41d18267025500ae00c802310e2200440187ff005617d48909331006210542098d1f0b2a1b74372862b1d2606b44cd4031a3ea2f3c6dc80310746049c09086590efa2a4a015c019007220044018023022e01fc015868102562f7c75587690062382420a84d882572e7473589b080630bbc93a402b8712200400c803910061ffc08b8b9b00fe008c3028b1709ca2e74018840d005610541664117803200e440088030b521ffc011838d162e0bdc08b83eb082a00ac7368b9d16d216ac46f81b0805710340154117804600643ff880110060e345cd837b00722f3c09381210dfa045c8fa805d05ca4a8a08bc2ef022d00e6011887108220d9c6498339025600e4343868b273100e61b38411004621c41f28039035a17dc99891f508d904ae15b82b1075611c40d6904e80730d9c208802310e220044018bcf07ca027422981ad0bf23e2430c81088033200440187ff0046006443680390d0e1a2c09582090bea1c842d0881d211e20a4117838101fe1b64a068e92845f1c844148a6f0465082609580230072197c00c88010ffe26645cd8b9d10f62f3470483eb0ea638dc4d783ad237904ae01180390d0e0064436812b0bea1c842d0881d23fa423a095c0230072197c00c8801133226d44008e6d16d22d5c5c98891214902160d7825c8073200411780391c0200e4011880100320214117880301be012475b812b07d62924144862b04110a2606f872310da1894093901d086a498437082e1232504ae06f872310da200440187ff179e049c090901d02561c1c2cc880d0dca3a4c40b82e704820a4c721412b85c2225c3f68e1711ee1e0a01cc02310020064042822f1006126401c812b07d63d0c144862b04122e72144c59900e621b4310919d0ada487a104d2df1122439a095c023003220040428039093201cc4c98209067608bc0958bce841321b440a8817051104ae05c904f06da0ce40f684be810b1c8409540398ffe200401180851a3e108c6dc8bcf003221b426584c907ca407482788170dca1b841a0859f0c3a0824254848b0071132624c8801045e008c0428d1f08460db47ad900d067202e40f68801097f2d5c7368b69204a2e4a24cc023010a006443688010e4606bc06f812b04ba166424c8129203a413c3718c510c923a4c10284a905ce4f343f944998c4a18a474982e713850f963418bce84bb22ec29d422f803220043ff802317be3aac13087691c121d2c3c38b9b173a347c09380930c4a0ea41f5862b21d1037e43687231295006640088030ffe008c00c865f01be4f4a0d7c36b1aa1037e400868b0ffe1a1c68f8803035e099c06f8a6914ae3f8c24c40df87460eac090861b0c3e3b3c29c4019900216a406f8019162e0bdc5ce8b171cda2da42d588df045e06c6504906e8033037c3ff8801100600641f58a0f1739006601187ff010a200406f865900322f3c6dc81b109d601cc25f894507ca15a43108e9304ba13221f2c5950bea200496883e50c3a467427644eb9002021468f87ff100213ac7498259099113ae3b384c987460eb403b41b186d62efc8aa90f5097e251206fc80110061ffc01181b105de099406f8a57058212663c28295140a0cfe3a28a4e84cb0bbc5e78db90242479c1328ecf12c2400c4a242ef80b6192410a425b808a0dfc0a741b180461ffc40088031e8606c41f584eb263614543248e93140a4cec3c3875313f22e720d8c0230ffe021400c880110062f3c090809d0362096c98d85150c923a4c8f38ecf268d096e68f826717de0e8c88e89ca836317d4393836b177e207419d931b0dae297482740198ffe200440180231736006432f86870d162e7468f8541035e4ab424c41af8846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f45d1909f0eaa1ba44fd89fd1a7e272439e82430cd20992112c427109a481426c87450b1d008e07d813b1dbe2e6401187670779008e5cc8b8d1dbe2edc31e8b1f04ba04ec112871b1696008c3d78de507d620248f79035256e33bc500889908860b141148fed187508a62b4856304d618a43f781210efd089676f825d027636d411280710ada15c4955862902524762112c13b1b6a03ec3dd40298276475c6f2841d01b201c407d84c30ad213142b18da30c4218a41148a7d0052047c3bf87ef0e060bb411682250679132662f8bd70992047c32e47678f6636146da4759a3ae28bc6f247458ada20ac310439d9af6034c38e8c3b073a48e4263471d81a63c9a1b9c37304711c1e2d384c70c062024381801523c6079237ec0dd18760034840935519aa1c0c244812b9e1a4112006c18102fa139461d400b80160032011c25d01f604ec011812b0019097612e86fa8147028c6fe40e99f0e03a4841458990a63fbc426425d84ba03ec09d84d90dfa0ef226cc5891e4210ac7c884d88dfb1ecc28a8bd50c5229f40908dd68d030c8c2139019012636b232ec7d10cb916263d988490a2a2f54327882d04c21d3212ec6fb0d023b7c302841717461c6c5db8bab16e22e345d890a904ba427c03289fd1392162234cceb903920842341c115072d1a0676f813b0df61a0458f9205084e213443e87af0c3d1a0676f8b8d16962e8c5d586e9176e18f434091ec8b13426c3aa85888c3f03ec09d861f1e411a0667782f71d9a27ea336ccef23dd19a60f692b08c3f049c2158bce825704ac09380151e31163e902842720521eea142c28504d912a616987590f9101ee03d8c670f921f1c2958f76845f298458b40fb802e01bc039813b0b1e2e345b88edf176e03ec20f871b109a214c5d88ba30f6a447415d8bab2556427c3aa89fd1392292c27b822f04ca47146d1422f8e362ec420f88530f6a2eac3aa8ba3213e27f44e48a4b09ee1e1c4fd8d3f0dd208bc6129070845f01bc3c38073004630948ec40fb9dbe04ec30f842d16963b7c5c68bb70c7a04ec2c7861f08522cd447d8a01113227d449a89fb12460ec4160822f16e20fac58f82ff072645ac0858acb01f60e545cc40fb8c5210a459a8b4b00de12a461d85df01b244a407c80fb02e62ba230fc84d10a61ec443e461b98b624dc30cc3b12429163e14c813b0c0a172c76f8ba30df634c4214858f04bb2edc5d58b8d155a2a042e58bb104ba42a484f87550cd219b44fe888f139225c47718a4a8b1f1ec442941e183c201722a0c33927d20d0229dc7b1180d027e1a0833906be027c070413b802e04ec6dd45058f522f92017c02f1b6504ee34c813b1a621bea09dc0170276107c34c865f17461bec282871b04bb2eac5db8b71171a2ec484f8c5b04b914e6235847123ea0f7414a815107cd141642c841f07a60e8c15d884a8277005c34c86fb0276133c34c85050f820a6432f940f17562e345a58ba3176e1ba48f6863d17462dc45568a81148a33bc4fd89ff196a3b344d68f33096e12e417e82fb1892220473a819112ea18ec848413b8a72201c34c82990cbe29145408b8d16e22d2c5d18b5f176e18f494c8989196a316c4d488251cea0f0c09d45398d321bec28286990cbe503c5c68b7117462d7c5db903518e5141600b91eb0d322eac5828b4b0df610a45d88ba30cbe1a645b8825d18b62e649e38e8284bb1e242d586e91b0212dc25c8aad148a26244dc8ed104ba1822278cb8716aa4a645b343818fc60e02275cb8d160a2cd45db8b4b15964cb48048e5089cb12a431444d98856214a26ad3eb1659132e5cb8b8515862b8496a89ed1685132603885151b4508be1178852897f10b491944a98ad2122478c44a186f2392a24cc7671fe5125639d8c1525d511663aa89fd1392292a0c7c18f14e110c629785290d61103602384ee87cb107c3da884e877b35ec790439da1661894263817b187504c6375813087030abc3a5437b855e1fba19fcf87201246ca177d24b07790b3625584d518410a5e1728e28852737943e9884c851315dc695426588a2294212ec0b903da30141a08b1e84b70b9c12082930fdd08ce236938b08e1059e21681668463251c2f3422f9092107c43e421783423672104c2f50fdd06c617b83c10361033e1e080ce80ef4b7c03b41b19522416a0b9ca2f08623074896412b824e10ac0954037806e2bf2095c06f00e9045e6b3883681cf151425440e3850609b203acd9f075500e622988710bea13cc49f8046806f00640ba403184c21da43a540238252008c5fe402b80b23932011d4111add003e39d823110710036007800d006d006659d8afc802f008c00c885d0d123c4c07384290856200400b91631a3d005e00c8f431002200c2d487ff00461a240738f1310ba21242138ec5042e00c42fa80170b2a1ecc2b686e50c5204a4071901d04b62d0c1e08076802f10ac21488bb0016005c12d802a806300647a18801100616a43ff80230d12217442480e71e26109c1f58ec5042e2a6c01887b30ada159c2fc92ad0efa188431486e5168618ac3248e9302520e841ce8189078212a49e6905b140222649168447224a0b1496e4031884e1a24424842b00561ecc2b68567255a1df440d8b43173618ac7498afd0782416c4fd8a01122e226401c862907d60e841ce80308073125425040318886) (q (ReplayFast.packedGroup 6 0x1cc03782df047e30742344225900647aa0f1c5670ae61b920edc30b0b5105ce1e082d51aee110a0b1c3c107f233bc1508fdb140104961a983c10c66311a07cc923054103662d98fcc813f2cd48348b04804721044218186801b058c0b0832c8017005c0118689001a002c3d9851503b63cc43b9884910c2099401e822d1609002e04f80230d1200340058849109a1ed4790842b1315027e0118857044a003404f81251315027e0118857176e089459a88651696003458f83ed05fe036479080f9013e0dbc05c80d31242342c1a68aca81f3008c42b8225131503660118857044a2cd458f82ff10ca2d2c1f68bb710c22ec4006868900de1ed4429836f183a0acc490894906962ba406c81e3013e02e46858343069a05cc565804501f2267a0f1cb1f166a2d2c5b8803d124e2c14565837303c62e62112c00d1a620ef2005c0230d1231e4112800b030205f463e8c3b0c5217a47a8426580461a241c7422d90121f820edc5150f66008c3448c171d5618a497693ac824b008c3448125013e037400541258f6a504a04fc0230d1231f461d85e90d9e42cc263400d813e00340929163176104ae4f19320824b003404f807100461a243e0812518f2212437a93410ada15c412e8292824b027c0118689024a097437d4125963e2dc42d58bab0f8204945db875517461e24374812b166a0bfc132412b813e008c344812b1eea2d2a09dcc1514bd04ae5228bab0f8204945db8b7117460e74180830307122a0422a87c1024a2eac5db838916e22e8c5568a81148a111a092c0230d12505204fc00d1756008c430886510ae2ec45a58bb70eaa027c092813b166a42ec5d1822d13fa1b3c4e4926d273d049604f812b1756008c42b8bb710c22ec4432800d00e21a243ac8129024a12ac5d181db1372356a04fcbab0046215c5db886117621d544328b4b17461e2424c8b1f013e2ba416a8d2d243637744eb8b35075a2714528824314bd027e4c58bab001a008c4308bb110ae2edc5b88ba30eaa1e2424c8b1f013e27f44e48a5f048627ec69f8dc916be1a242138db91732232c1029390813f008c42b8bb7175621845d8875510ca2d2c0068071013e4f1c6be90bb160a18ac59a835d2212385459444999756008c4308bb110ae2edc5b88ba3073a116617b91ee88ab1d543c489fd1392297c4ed89fb1a7e364c72090cf09cd111e70c822921b20f0c45188ff110212dc3c487551ab626e469f89c513b2297c60d9396873b1e2437485ab0eaa099646f89c713f60992006c09f00461a24790839d088e003463c4447813e3c841ce863f0df50e7604f8f2100461a24430839d05de04aa1cecbab0046215c5db886117621d544328b4b013e1a245b885ab073a2cd485d89fb17461eec374941a873b027c790842b0046218434491f686df008c344861a852730ec2f686f684d71d6c3ae88a684cb008c3448f4a84bb109c426422d80461a24903899e8277008c344813a84531d7c7d2413b884e48142b685711bce4e7a07dc3af1d96371a04fc0230d12027c1148225027603ec5d58b71174600f458f8b350b561ba458282ff13c2237c4fa8939045a2ec43d88c19109e2d2c1f58618845b0bfc3aa8f711c3242ec57483ad16960b7c1b7841f08d508a6216884c844b115463c41db8eaa008c3448c5b138a35f47318a4a82772edc01186890a76505207dc09f00461a24214884c813f01bc011868910c2219442b809f17562edc5d88b4b0eaa04ac08580fb166a42ec91f89fd163e27242169413057e2e8c8e28a4b09ee368a07dc09f0046215c5db886117622eac3aa842901f637945d189fb13fa1e1c3748d3f13921cec27b939f1d5a379a095c0230d12189427286cf0bbd0496011868918764d9c2ef409f824a04ac04f803d1609027e011868928260afc216806f00e6027a095c0230d120494a0982bf05761e1c216885710ca21840378db9075615048aa8bab25862eda092c02310ae21944308bab16e22c7c5d18bb717622d2c2d586e90eaa049459a82ff1d7e42ea092cba31756008c4308bb10f12215c5db87550dd22c7c34480fb23a227ec4fe8ecd13920bdc39d8b0509ee421c1ea40fb80461a246be8e190c560eb424c402983424f7a011c017027609740118edf005203ec3d984c881f700a45c68edf176e18f40118b3504ba03ec09d8f21024a03742178589192e2c141db82f917320e7456580ad191a1292092cb1f1732008c59a82ff01f63c840148b8d1dbe2edc31e825d02760e745658809160a0edc1a480ad094900a65c68edf176e18f40118b3504ba03ec09d8bab024a475c6f283eb005230ec83884f70a222e8c06c812b17621c6c5a5875911f60ec491080d506660cdc50089b3159613ac44c819914aa111c1ab82c515d2076c11c412b88b2427a014c25d0276008c09291d71bca3b7c07d84c30ad24aac314871b1d4200a45cc41259dbe008c12e80fb02763c840068de5044a2c7c06e8c3b0bc203643dd829317321bf453e87070982137c78c8703024a04aa112c25d027603ec790800d1bca2e3476f8bb70c7a008c59a82251876034c56587bb0e362d2c2e488fa844b008c59a82ff04ba04ec07d8f21001a37945c68edf176e18f43dd871b169623ec1d883ed13ea24d41c9810b09c9008e5c680fb0276008c2139205109a1e1c1128bb70d022eac30f87af1762) (ReplayFast.packedGroup 6 0x13ae27585c29617007458540fb85f203ea572cecb18dd03e61a280f8892b1cb424a47d381562b92223c5cb166d0e0637487d280ef207c03b417386a205ca177c17f05dd04a63748446823b0ad41c04069823a01a2091c12300d1036e06d8068816702cc0344087825201a2012c08700d1004e0098024825b004c0964011802204b2070c01101c12d562178c1c969f42f47fb4b4d83ba08dc11c871f009106c61a680ad03612d262ca84c309d92d1e347887c968321948a1893a82a305440a38812933b099c161451b9056146c4ce4b3b90be2274424884d0f6610844ce4b37992a4df42e88cf301862aea3f1d143085e1f8a599c85d166210ac21487e296632174426884b0f6a286a597c63d19e9287650e90f500d1047e08f8068965b17842f385e9098d2cae0d685f70dbd2ca62f48cc6851f1524236846b02a60a3c02e414f80fe443c401814e88ab035422a4b27896a16cc6204b259eda28224d9c62f13652c8e1be885f083a0ce4426884b19b215cc88e4b15951a281a589c10f17d503e607c9076961b441c213885d109a212c34a869322392c2e3098611026611e45ee47078cd625ec621897f187a31b44d38dd51ba60ab43834b0999320c622ffd053071a17fa583c42b0ded0af615e820e82c70d440b14b0396ee42fa57dc97f1fe92bde2018f4c95e721043094aed99ea2b0a575c071034a1a448ed4ae59dee18d45f988cc95bf1d841e18cd695b71a848d64acd9abe3fda4dacbb3169a2b345c789b516c12b663d987b50ded2b5e17b86fc9307260c61444fd89fa47c256ac65f1979297625a8d8b19e528ae19d833914ba28aa568c65307bd2b3e6e586f695830fb44fc4ab984ba0db4213833b03063fea55bc07100de1efa55acc09156a4fcc3e840a1814201a255ad051143640a2557c6f706961ec460747bd95fa2cb417c87bc955710842374aa197e233d22a9c55316f1135626a8b92952f217c8764a95835a21cc2394a93a7e624ea548c2e3083e11c2546cc5b129e209430983ad02160e9a537ca29109529a62348fdd23fe0ce2530c155004a2976008820a94ab0b8c929493b99a63f7c52a470f8dda25cc0e0870e87330e6449d8616831f1ad40c786b094af21ac4184a558d261bda524c2511cc128e68a091431b7a1bda51ac6611ae928be491912894371a4c50d4a298ae60d2a510c75f1cc1286e34a86f69277242449d4a158f561eb437b4a0f9f6620823ddc0710f7527e617f8d0493e31d2c2b6874e93df061437b49ed86c6324a4e8c4231fd5273e2d68b78886b0ea41d1817d0869272e3c7906a93872cf45798b0d17ee2ae24dbcab5158a26dc56349bb963a2e845d489b785ee3f3a4dac5871b3526ce3328d6493630bdc51a44f1a1662ff403444e5813a1392132ccb512fe0994278499fa17a429a052c5ad1fea170486a80ab014a3fe2409c2690751193e6c28765102600c43a4874b0dee49a45558bfd0c9e055c8ba499b8c5e3ecc6fb499990e64f8a4cac6eb1d31262e210841f0ded182e3aa8a4b0c16209a227c44f2431261e7038bb692d32e745c2866516f125867fa86331a31252e0c19094928b10541d1406da39a0ae4035c4150ded01a6034806d00d61bda48fd1f5082a11ba47bc1ad0bee1282465c5f301aa178c74e85e0918318cc5bf48bb8dc61b842d08600912f2afc8c88bc490f724e44cb89fb07260e443088827038a120c29382751cc121e65db81171771020e141808290b30d7c746485790c21a3c42746fb8bee011437d4841927a27d20dac0451d36035469d8179036920b631787f718b6253c41087330c2120ae35186a10ded0ab641b82ad1075206e1bc8c68901b161c317805e900f16cc62c47e79fbe217444e87e38dee1a4c89f47e18b5a19d46c147d38cea25a23e8c42f0ded1ef62c789e112262d0c1d7817489ab248c26a47bb80e610d23dcc3eb1d191e162a686f68f0730f449e8fb88efb217c44e91410ee741fc4ce4769886217023b3c03f152d1d6620883408e8b31547a942f1851e0bc238dca9d0e0f01e435a46fd8c5a16b462546fb8b421c9427946f7933a3c8237ac2eb0e4a377a354c8391cf63f5a352d0390cea39fa34cc97f18511a262fa8688873b0fe41a282f707391a263908b128d031db48dd466982b2196a29fc53f0a8a1b8a32ecc012315020636e86e502a6020231fc57109e5111e27e879b0e75110e43885f5127d001662d8c430b5a3fdc41085c104fe04fc29888a3111a01544608957139e18fc00280b10622110c2238972800b001424b463f988616b42e08531129e12443b184430162023404589730e663d52221cc430b8214c477f84431101187e002808b1eaa13742ab85028c331e3c30c866b0fee363230dc6750b66363230cd0a31955182606c8ac28b9319ac6478c2d1e65163e775800b052516267748f97161515465108b648a833fd45cd453b8d223f12275d11501e9139e0fa84b30f221c42272ca8922960e9226cc1d10641132625784b3178d12665bb8b810c5a2e3a22ace9b067a0cec348868d1839111e377876288870bec3b183bd8de225ca1cec3c11b29026e778809a871f060c1a54373934615420f4c23f047a0b940f4436f86f2011434c823e86971a9400586a885672ec45d186091755035e00580d684cb0a4c13285c2852716b42d58b6484cb2ddc3168b80845b))) (q (ReplayFast.packedGroup 6 0xf2c4018825263e27ec4bf8cb50b86111c5ed43cb903e497c3198b65195a2df21dcc5eb0bea17e442e8b31160e0ee44258a63109a492c50d8693057e0aec2ff8803109a197c7a188330b1e111c4c48c4311d6002c1e58ae3137626dc67b86330aa22df46cb8b528bff26848ef43cb903e002c5d08aff173e2b1492f8cf712f625fc65889fb088e4f1c7388b4487732c1c59888330bd6163c2fa85f9001605bc2ff8f4310061c5457783cb14b22c0495a8a1f151e2acc1dc8af487972bbc17c87bd16b62aec374863307951ef625a914f0f792bbe57c8b5305f22bba1dcc3b913712bbe5bd927b16f9279e4f38ab3069e2bba523cb5b158e291c58d40a58c660292571cb010dd241ca2ffc5ff1f010ee63198c4318b6278c18280a507721d7441345ff966217fc3dec801172917fe0b78b070bea17e42f5800b0f7a2dec2d48ac50ffe2e9418582f9142e2c841aa8b4515c620042ff4b21974a049456247bd960e1ba442e85eb0bf217d459088330bd617e4401880112761ef2590c6e91066163c59088e911d6407c2234b078d5a2b064008cdc955f07d45604a6390ba43c45c04293960e2132046cb99011a0a4a31fc63f0f7d02365cc801716f218cc0468b4321822fb2512c71d0ded1dce08584dc8d4f1a44846410587fa04121c7d0a110490b6642d90f115b6146a0a7c0590b3e1514531408d9732200c5cc801716f216b43198e6d144a2bf40468b9d029e2e141c7816f05b235e21c7c86f21e2286c7ba414f973202345ce8afd002e2de42d68633029e28944378b931cda1ab4353816f152e43c420b8f750f5e1dcc5578b69071e05fc6668b1717ee0bdc5618ccb10a24aba046cafd1732005c5bc85ad0c66053c5c98b95011a37b45f88aec829f2e640a78b9d002e2de43328c0a829f2e640a78c0b82562e120a7ca251732197c4378f7502de053c2d44c0590e60bac6024c098eba37b481e8a23119130162d091aa97eb18e471547238b321c8a3b9c7fd15b61dca591c2f718c200d2585c8611b862bde50d88489553069443987df0b3e247a448c8110675173e2d9862f1c26173a391c86320cd1a9e0a78b9883b71fb472187be829f005c5bc881f029e076c50b8293811a2b0a0a7c293173a1a9c5b487231686053c00b8b788e470a4c5ce8a250e461d4c175886f0fea15dc00b863d16f219947b4429380162de473685ad1d8d053e149814f06a62b0a353c6ad250e18f45128723076e1d4c08b91770f0e2d0c437908a829f053c149ca250be60a4c2df8b1710b62bdc5ce414f942e2b0a095ce6d011a2b0c00b8b79139e200c57e80ad025600644f0897b1fe904ae40f801716f218cc4e7808d15862e4c73686ad144a0d9c82b8b5712762e7444887e119ba200c8298afd03b62b840568a17007e170c0b78985192623547ae40fb807e13aa046caa5146e29cc5128e6d011a03ec58b812b20a616fc5a1885b002e273c5ce8aa9230503ee046801716f218cc07d814f16861a9c52ec3c123dd053e07d8891173a0db400b8b79172639b4512885116ae053c3f08b6881f70db40468a2510b616fc07d46a7973a224408b865f1d36154a0a7c08d144a03540a7829381be16fc42d86a6800b18cc002408d972639b45ca875b0eba2a9453985f90be617ec5c2928516d2005c5ab8bf50b5612d45bc8c05052632cc4c4898d011a310c4a78c0120461844585872f03821c4a07dc81f002e2de431989cf172639b457081db172a29740f681ef01f617e42f985fb1cb630145b48b57131242944a78ab98e5e184207dd10702de289442d8017139e2e4c7368b950eb61d745528a3714e62c8c401881d16862bf4390833d05f24c8c5ab80b901aa278c4898b69131212b407d4a5d944a216c00b89cf172639b45ca8a5d1006207457e872115722d5c0b78ec705f22e144f1912b137234545b4412b903e2e6400b89cf172639b457081db172a289458b81f518122e7442d812a94bb17e42f985fb1cb62da452e8b568257200c00c89e3025626e41f58d571dc130265c98b171732005c4e78e6d15c239ac6a589b9100600644b94bf58cd6396c0058b9c877b0c041de41db83b62e625f9c5f720f1232e33f90da83b7076c4654293852623a44758c0491972fcc5fa92ad15c22bf45cc8347162e21445ab807f1196005c5bc8293172a2da45c984b507022c8c5ce4c059cb64fe2465cd3d1dde2c8c4654bfd8832106c37b4bf595c22d0c1a891ee97e72b0c570835517db16a45cc4beb90e60f74236846b03562f96174805c97c3286c4274bdf97be05ec0084bdfa72a05ec0964aab834a2aaa5eed25b1faa286a5ebc2e723551e8e64d87a31fd12f563d18c36979f19ec870481b835a21cc40d4bcd87823fda5e5c0ad16052eee0c080e0976b19f46354bb38c5a28d23f1c7e316612bee0568afa8e131fe4384832e975f06b41b28470975b125c702858a80c716b430986110c3e044c031850297530d8c2354ba787fa37425c8c79707f620e249dc85d06ce24ec20e93f1057e0ce20b7c16f166928a642f8e97083a212c8cd8a288d4f0db42f980d51d1a005c2f18e9b0ade06143534b8f81b6179a5c5d0170d692e2633890ae800b310c0028ff4836b0da42f881b4970f0bf4053831c9703286c4264b7582d605c497c4b67a1f63ed48d44b619496181c4104b5989a2170259bc97b0b85) (q (ReplayFast.packedGroup 6 0x24dc17c85bd014e25cc08a81690fc51a0e20284071b4e1a0a3f1d1a9194e1f8c6d349919fee045249dc3b705f20e4c7d482a504352276432889d13210f96347886507ca24ea4c8c86510ba3f7c3d986f6927721948a08fdf0ded249e62d83b7104a002c3de88c0924b11ac92e853890f718cc5bc4867950229145e3485d9096212420f8a1a907b1ea43a548298e32422a3ffc7bd148a2a0438a89372352329c127810d16251e2e62d800b103e1e2a3fec27d243a00b23f3c30b13ce2b4c1a48ab08fc7018408a47bd802e30c47a2478b893235e238acc5b1af218cc54f801715591aa61718873035a2a542388e9f244d12f602d80570cb511ee23d86111e6614942aa84971d1212f2344c369209d19de2bf86630d6119ce62d85cc8c17223445388dd110e11e47df45eb8eb630222c4c5fb0b1107ae59e81eb13c916fe65f90a68b4b166c24f84f48b1334a424686b1124a3cca2a4ca0d135a282465a897f1a52319c82e8a411dfe373472c44d582de129e1db84a4890b034c29d4377834a247a0f5c675167d053e31980ff8cea045a07ec3a301ef109421186f6818317d427a84f3090a030204dc72110da168404d80f700b6151c43340f78136053c2fa872110da20742d080f70db21b7407f81a3035229e434486f7090a2a8c3bf84a681ef026c2fa872110da20740a7836d0b421ffc03b88010b4a121400b86890cd203dc07f85e30dca135403981e3243d026e390886d0b4217d440e814f191203fc373854910023e6c372856f01ee03f41b683770ffe01dc00b85190cd2196c02b814d10ce07ac6fc84d509821a4405086f710524f0c04d938c89ab197c355806f1c76487c5ce878709a9152602d854910cd13562c484d51079053e2d0886d0e4217d4023868909ea12140a780c19002129a05ec0c1017a2f1a2aecf332752262229acc4312fe269c4fd88211369123e24785348aa30eb46484495942e05ba223c6e922b510be2d689e2885325ec6589038879720047c08b930f122e521dcc56b0ea10d361db8034867f1eb43a542c986a20b241fd87a10d510c665e788af0f3e1572149c6730cee22ca12ac5030c2108be424884b085220aa0d8ca1b052501de400807682871e4c72f412b8956453a092c3ad076e03be1d1816e81130b0499a407b90924fc450d407790ba01ec425807b16622e5403b800b16f2200c42e893b22563adc0d8884d00322c5c5b486330256197c50d8b931cda25cc4f087fd056a26244dc89f5172e4dc4971882715862b841d692ee80f701dc4018afd00f621741f58417083e1074210916f14362c5c37b8b3b0112078c2b881b1035a177c7368ac3154e2da2044c077083e286c893407790ba022403b842d143621240448077085a10bc37b8a1b10062bf4077816f05f221743f1807b0f5e159c0d88e6d0dba18ac3ff8b9b255a456a03bc85d01121f8c5ca807b0362213463c865f14362da45c980cd172e3f245ab807706d6378a03bc85d01121f8c401807722b103be42e8427161a09744258c7906da1a5450d8693057617fa044c08901de298c58587af153503be04487ff1736200c00c8b4300162de457e807b10ba44ac0d88b690c66049456185bf15c208bc0b787ff17364b7c57e8b43162e0d1400c8a3714e62a940058b79172613545578e6d15aa21ea044ceb710062d0c96f80ef045e2e5c077816f10062bf458b8345067e002c5bc8019146e29cc5528b9313d2050c39681b104aa1bac376834d122e248c18d8319200a022443f434d927227ec69c8a2117a109561a2833f13f225cc46f89e103f607e44a4893913f6244c67e839117a20c6c09c82550ebe46ba0d8c00b139d050e5c98345172e0cfc51b8a73154a2e540468e6d0f1212545b3923f09fe13ec52440ef9006002c00c8b331cda4bac4fd89cf11bd01ee3568ac1077203bc216842f0dee286c42e87e300f617ac2fa88330b1e20048d6814302de3884672414393722e4c5ab8b951b922e5a077c8010bd601ec0b788330b1e17d42fc8b5717262c5c56184b505fe340c4c4899119ca24a449387e7168501ee03d885d077210a450d884908561bdc2b3842707d617ac2fc87ff10064c5a03dc3b9085610a437b885d143621243d787871666109c20b88330bd6163c2fa85f90016111c03d89b9137e316c47580ef02862d948558b6c8287316c0778143138a291c3aa8a4b036242ac5a941b181de12d42e985510c0e35f20a1c81f173e497c6be40efa70a2dba03dc3b9085610a437b885d143621243d78567084e2ccc1f585f50bf217ac03d8b6f15922c7407787bc80f717d42f583b9082e10ac21486f710ba286c42487af16661e2c3c384270bf2002c03d8b51157a2db458883cb0eaa200c0d8931e80f717d42f583b9082e10ac21486f710ba286c42487af16661e2c00585f91066163c1f584270f0e111c2a6860b079601ec5cf8ac7148e2c6c4c8834d195624a43fc941680f71d546e48d7d14ee2dec5628b1913f627f45008677069a25fc4ed8899028601ea305c5f5077210ac21486f710ba286c4248567084e0fac2fc8abb161e03bc4018af4888f182c5ad8b5116ba2d4c3aa84470c6635c2305c7150f16182c1e087bd90064c7a38ac9b9137e316c475844716ca2db48558b6e8c171c544dc89bf18b6253c4e288eb088e32545b28b6d16de182c31986128e2b) (ReplayFast.packedGroup 6 0x28245038d3f138a1c2c2aa8a4a96370234410416781aa059c8f040338f2600ca58ccaab10752c4e431841d109d22363ae875b11451c6e5c68b7124fa19840058b7e85e72ba41798b1e8933282450388df18b6253c4ca86ed10422094308888707920f1c29388a6885326a438d40d9885216cc65b82f7026203643838c5d0dda2aac4438dd3055a22ca06cc5b3212e25cc46f840b1312269c50380d90e3511f64a78c5b093235f441088250c2618443b0875f026a11f42aa80551119222644488dc961f2fe443f4b0d868a0a84491869e960f22044514b019372300462d8a0b21b22f3c57fc8af1145219e43d8162886b3a8c21a427584ea219a3fec2750ff92a2e13a8a8a934309d4689460b934209d43054293934209d4149454993421522002c9a104ea001205ec9a104ea02f22f5c2750bd52be64d082751fa50c664d082750631050e4d08275028513f613a89a109f92bbe4d08275195d03e64d0827501f11c1e4d08706831f26840c7489784ea268444b4ae584ea268476444c9934209d426440a5934209d4052439d934209d41ce4767934209d43b340e984ea03a2135c27504d500be13a802e95c7268413a8dc695bb268472b4adb84ea2f9a1bac27506e91a7e4d082750d3d16364d082750b191f0e4d082750f8522e613a89a11171156e4d082750ab52b5613a89a124b12b4e4d082751cc10a8613a89a105411e7e4d082750f3d02fe4d08275017d2b2613a91e8958f268413a8ce88b7326842dc407d934201f2562c2751891288e13a8a22958326847794abf93423a9255dc27513422b92559c9a104ea2afa558c275134239a203cc9a100f1124e4d08275092529c64d08a7091172684445400993420022444c9a11111220e4d08882910f2684443488193422202557c9a104ea2f12459c9a104ea22ca457c275134222ba447c9a104ea223a454c9a104ea22a2033c9a104ea019a455c2751155015613a8054914f09d44534aad84ea2fa2451c27511452aae4d08e58954f09d474a487f934221fa452c27513422292552c9a104ea339a54fc27517912a6e06f885101352a4625a8cb282c709d44d08afd162e006451b8b4315c2058c5cd430993420c2242bc7b110ad2a3e3f8922705d910362fb840c95030cf45dd833894ef4dd459a4a738e4a13b2531c65f0d221a349e8883b0dee099c5f146a9835a17c4354907894b3218c5484a498342034c08149e790c62b6c4f34a478be2177a041c2af01051c6e4d082ad1baa1c6a510c8650d1e1b82354c5a124b61aa406bc68d01ad287e81c8327205527e60d68bf293cf306437b49e5934e1ac24e6c84b10924b2441549bb86ca107474649b78d1a3e524dac369199126867a38a80932309d43178df7104a1844309827f0a4e04d45454937964a272a498c5ed23611436134826102460464286805c925f01bc03880fd0869249e392908a88533bfc0628428911b25c428140b79af20edc4fd8917016d1ffe24c89cf15d91f8e43d91668fab009c4a0874a8eaf0afc1b747158e4a16846e08a1b0dea301417587af0dee06945558e9f0dc506c64308b0b1b861ebc0d8468985d60de48db406980d20172299c3390d120d0219bc1ad06c617dc38f88f7008a38fc4d180d10b4a01740aa8157045a1bdc2ca8a7916550a2e38c877684eb1d5c55641e58516079209bc8b117bd04563bd82d6812f249c3de8bb9007b316c3de803d21f60edc4128533022a09f400f80970e2a24dc17c8a8116960fcc8d48ca7037604dc45588a3139a43dc13e87350ec508ce2f693ce81af1a4437b403d8f7a025c540803d022a007c38a893718b60edc87d882504fa14cc06b8233235206ec5458735022a007c62d90fb076e2094299827d0e2a228c17c90f68467045400f8c5b21f60edc412853304fa1c5401e80d7111a24c43de80e50872320417c840300961ff41ac831b0b7a25ca06bc7bd012e2ec449b8c81076e207c17c830b071204bc32181371c3e2e341c9834310e606b41f58232807b025c3de8bb118b61ef401e8f67171900f63de83b705f200f45658c81049100f63de8acb01ae00f440f830b07122ba413a8b1f06920cda13ac87306c609d219bc7bd159632041db8cec81af1ef456580d715d21c645cc40d799020be41db8248807b00f43de8a810a9a045400f80970e2a316c1db90fb104a14cc13e80d716fe18e473487ff151500f62cc8873022a07443de8c8118b60edc40f82f906160e2456580ad04920d3418d8ae9163e0d0c175824104721fd40248753124a209c19b88c1165200f2341c101020617dc03f4397835a050454a427585d62ff42388925034a301437b80490abd05062cc8e430fe6391474f87d4822b320417c83b7063e007404b8715126e316c87d88250a6605043418115111a2a2c46e89730e6a0e441cb81690116264208acc8105f20edc18f8c5b104a050487d8db1124e1ef449b827515ba0e5c0b4808b0c6602dc08a88db125e2ee420183f30fc524ee4398bae8fc7012c1ac468399020be41db831f18b616f4412409798b61c543de8a45124e1f0407488ff11ae17345dc8c31076e209487d893719020be40008097063e16f405387e312e61a0c1c94097803e316c87d83b7104a14cc7c28e190e2a24dc17c888d11561ff446e88f1120e25cc0eb893b012e06ec9c447e398b617341db882521f6)))) (q (q (ReplayFast.packedGroup 6 0x20044018027019a28a40f4836d06d6049213dc0270b5220040f480cd1452002c7a285ad1e1218f41f584270fa210b40b78ec722e639b41218b3f08660ee212ec84d233229ba0f4c027028e05bc42d8801019a0c8c0058f450b5207a4390881d0686285c4f941e9804e05bc3c58989100219ac9fc412596863c2431e91671402226457e83c1099503360f48801004e002c7a285ad1e1218f440f85a9019a203c2f78a3915da39b4046897b13c20be40b7825d028e14d2066c5a9004e002c784863d103e033474b87ff12fe27ec89140cd819a009c2d4800b1e8a207c350882b0fa20ce415b81251fee27ec4bf87fe819b009c1e585a900163c2431e881f102220541b391fd066628e4426808d0d4220ac2ee80cd04f614d43ff43cb8bc21a8435187d11122477a0f4c02706da17cc06a8e9b1d1a0cf43508b54828f216c30f40d98c7a28245038a0d12fe26b462e80d8816316b44fd89f513fe25fc49e89ad0b86184c6999075011602c2013c147004e3c2477c863d0b5207a400b8f450cca0f2c78386650b5a18f467783c113ea045c61e893d055a2f3c30886130ab22abc46c8133160505a63328c3d127a20ec15690fd0c2605a457743cb82de005c7a285ad064610e44378137075a3fdc08b89f5187a24f441d82ad0c22184c0b4855915dd07a62d481470f823c2431e87bd1ece281c4fa81e9127a16a417c88011df2388c4f080171cda3d1439686650c22184c56382ad0906044487e86ed116628dc4434147828e07a62d68bec828f3c2431e85a9004e051c4fd897f19ea3e040f4816f076e27d449e8ef9100620041e58fa11c46005c4b48f45106e3bf43188795086b01e46b041e99e12009c0a389f5127a3be440f8803100216a41e583230c7a0e2400b8f451f0216b433286110c2613dc0f48211107620dc15681690f0e1e545028aef087200aa0f4cef9002e3ee47a241479df23e042d48f6702de005c7a28665100218f458d872d104a0f1c1d68e2d1042200c8b3822906ce324c208922b026e0494085809d17be203c26e8147132e253c234897f134e020c61481e91c7e2b0a1e5c63d140e316c4a787bd104a05bc1d680171e8a16b4332861322ce042c9154135941a26b46a48b510a922bd2013c801004d04ce04581330225009e01380171e8a2c5c7848ef90cca16b431e83cb140e283462d894f135a208458d88250c22184c293872d026a09fc0f443cb9e123be433285ad0c7a20dc3c383cb12f625fc49e89fb0c2220848618b1a87973be47848665106e0f2c5c9878f172d0f2e784863d1df2199441b8e6b0e5a389415685ad0f822d5c5c990d521fa1704557849112da263c2818611133624243b189ff04fe2092108c3cb1ac62c6a0f4cb57146e3524545418f815a001206cc6b503320012013c8011e12009c00b8f450b5a3be431e80d9162e2b84561834f10063d4c00c8afd02de02b467a84a512f60eb43c140d981b23be400b881f10a2200c43340d99df2005c7a286650c7a20044018b1715fa0bdc06c80e51f022b841a38b930f1e07d45908d65146e045c41b869d0ec21d7c1e48a0d0812102c4d08a711e5d036658b82f70cca16b431e8ac30fce02b467a8c4d0dfa267c252897b188609f41e48c3d134e063c5cb402783d23c2477c80171e8a19942d488010c7a009c21c8b1716d234bc06c8b92804f07a47848ef90a16005c7a286650b520c2c40087270c7a270c2fd837f008a009c6068b1a804f16b4013801516c609a48998a07099a1eec54640278d8e47944a08027086907a67848ef90a16005c7a286650b5a16a418588010c7a16245048a0712fe316c4a78c2919de208458d8ff70c221d4c1d684f707ae1c9c5618b4306fe01140f48ea3042116267848ef9002e3d143328801106e16247c0878f1725162677c86650bde414c94e450b8b523c2477c816f0f7a281c28585890cca2fb22c4c5ef1df216248298a428b134d9477c450b9e1216a477c8f6713f625fc3de8a07134e262418587270c7a19ac51f850b27ee162458849c386163be4784863d0cd6270c677881918a627d465d8abc831f0ab40c7425d952e217c1b3825d1fe2324c2b9914497db005c7a24b5396063d1230fcb5304b904fe2d68c4318b6253c86a85c1104a35f4248813f114e228c443896b0c3d2fa6443890297cf048c1d24bdb979e0ab4557497992f206720f8c79703e21a725e4cc83115e49ba4bcc8a911cd0106020805512f12f1e0e4820a978b2edc5d58bb117461ba43c48cfa9777327c4124bb992022aba5b0c755138e27ec5b04ba582962f7a5d0c0a7015e2c1a5cfc8af11192e763e8884c8cd73c24617866b0cc23be40058f449737213442487af13152e16210802896fb160c56d433f84224ec419f4b7b86d238fa1bbd2c50b32167c1bb86f6826f0d9c6498411026e48aa5bcc871035a44ea5b7c795155d2d162448b4496db2ab403e4b6593d633125aec1d511452d6e440888c96a7109c4258573019a4ff40c1817f19992cfe12e8cbd167d2d162629242967f450c424843310990d2e039806f06952cf645988f503f92cee4a7898894af0f7c52b4b3394aa1bda598c4b5070113f6127824b09f92c964ae88b2947b01544ab443388661ecc3e84433947a10ca590c1f5164118265bc8609162d2c8686f8d431e051f4621687d0963b1ba43c78f61106e) (q (ReplayFast.packedGroup 6 0x13ac6978b1b09aa1d4c4c28c43075a405c5b48cdd1d4623540cf8c5701e2238420480b9115e14ec3c240858b5227ec4008b43179a2fb2036c8010072005c43d40398b5235e4412816f075a005c09b40379002009c2fa80771df201b40b7808b153621b4390881d0b521ef41db89890072026c1b58a53006e005c7a281eb1fb2030455e4037804e022c01c8017006e3d1201cc7210b422a6c22191210072011c3468691010a3b5a045c06d02de009c03b8ef91006022c2218e848117009c03b806d02de3be48c183b300da05bc8c182f9004e022c00b8f4500ee17d440193811df23fdc4fd891718b62d0c6758ac302ea0dfc22a8b168117200c57e802700ee01b40458ef902de1ef450380170aa63b72060c2f90b1a0d4c0108bc11459022e0138077100601b4221934a80db009c045844310e2207c03b806d0182200c00b8f450c6616b477c8f8115fa154c5b48ae1019a2e4c09289cb162e282400c8a37068e07d4491832f018a1262045c81f004e01dc03680c11006005c7a286330b5a3be4045872722ce27ec4fa897f187a24f457e815306fe01142a9908904222d8c30881af09ee35543ea874905e209020a9cf4516d218cc67b8ac28117009c03b8ef9103e01b40608803002e3d1431984cf0d5a2bf45a1808b1f01030600b85f51536168443688030072030436e86e5010212f480e815302ee3f42060c5f5153621b4390881d0182200c00b80770d5638ec0bc802b0cd21b62060c5a100e2020472291a514f100e639085a1224200e42b785c480db005c7a280270bea01b454d85a110da1c848dc8037127e448402386911912021606086f70a8e2a8a01bc027010a16a454d8803168618cc67783c113f6245c01b40858bea1c84436881d1be20d9c04d406d804e200c00b8f450c6617d403b8ef900da110c57e8b4319de316c8dc8175162e1a9c042417585ee0fe49db406d8b52005c7a28633099e009c03b8ef90d5a01b45a1808b172d01b601385f5237216a400b8f450c6616b443880cd024a2c5c17b8ae1068e08340ba837d041e251c40983a507520984036420f802e3d1431985ad004e01dc77c85e10a76197c53186f7140e104c1338a8c82eb21c42fa8077103a45a40ba853b0ded08361d691f5104a1294584852113f6007405780a715ca237c3758b9282eb45a498686f7143219420a3c20d041e0af415f8a74824b0d9c208813706760ce41e88bdf2786274410540cd804e21c42d480171e8a18cc2d680cd06ce104409b833b06720f3c1e88bdf07560adc6b940cd9cda02345e18b16811733bc4fa8c3d13fa276c57082d502e62e4c95283fd07f634b444288af0f9a1d7c7d3402790062004784802700163d14066808b0b9616a4092885f0b5a18f45c98a37162e00645a19167068a033c68e89fb13ea2804053892311be24f444c86eb0dda220c44388c511b6051c3098175001a0fdc9164175819640140994147918a198c3338aaf01961f12092c12501160334013800b1e8a3c245c9817516ae2e5c84d8b950efa450496f8a33028e17cc32f901f109202242f0417582ea022c0668f090bde24fc6ae8a32849b24f426e41759726022c09280cd004e002c7a285ad162e00645708b971ee22e543be914125be2d0c4f4816f045e1ed428d41258b52022c066802700163d142d68f090c7a05d409282d91b7d05d642d800b1e8a39b43be8cbd0f52197c415822f139a212c15c93810ea61d4441384f71f650496013800b1e8a16b4784863d11be27ec16c816f076e209c42d8753011a1ea44e6408b804e002c7a28f090cd60494072880102ea2da457e85ad0c7a022c4fd89f513fe25fc65a893d135a31742e190231dfe409c30986b5148207a40b088df1d8e04cc17d8888811718f46778b93146e2ecc045417590022da40ba81251f022004066802700163d142d68f090b5209345c9904b131200645a1878b13c605bc8778b94849b2d5c4288b4282eb20045b485a91e1219ac013800b1e8a16b431e8cef07822d4c2e789fb13ea27fc6b0897f196a24f44d68191204618443098d27190e10c42aa827b0b163b1c4ba88d70265022e2d6863d0116310c62d894f0ce617047c282290c2211e451e8496811716b431e8989134e022c2e1897f027f27ec6ea8f851945022e31e89a70d6a262481381611e6612dc05780a71946066c1e388e101161bb444041258b52009c0058f451dda3c24614897b19620334400860916d10336092880f019a205c09240cd804e033409f8a291e1218f4126842702de200c40085a927020be4889891702e9093601380cd04b904fe09285fb027e20045ab413f824a17ec066866b1e1218f409f880111364fe20a3c63d159a352209fc1250bf60334335802700163d142d68f090c7a207c0a38f811a9226a44d3897f196a34fc1328c5b18ba342423e827f1e6604fc3878b6a828f051c613816e811716b431e8ff71ac227ec4fa89ff12fe24f44d68c5d0b86170430886130cee10c46a4808b08f2057c24b8add12a2235c4b588af0266140c3c6824d19f50c26569830884f72da40f4cf3318ce34946934125804e0334514866b00163d142d68f090c7a200c40085a9024a07a496f8ff713ea24d449e861109ee09ec1f58427108605bc76391a9228e39b213dc33b01723fdc4fd8cb5204e2da20f4c125019a009c13d825c824b) (ReplayFast.packedGroup 6 0x481422f8b468393109c1d5814b075a00ac1a08eb500161dfc0ff8209049a082c415801503920ccc80a870300e2179c2f084df098d093675a802b0362042c1d6842706820afc902865f00160ecc5bb8825049a27d2104c1b1084e0d04104820b057e0d2c90242098362109c1d5834100160724199817f202a1c0c246813a83ff052c3bf81b1075a109c19d8341097e08ac1138703091a025409dc00b10662ddc2c78da91049025641585e1240a179c26f87af0b4d00ae213800b005607fc1d1402b802e0254213800b027601cc15d82b7055e4814817910705ea0e94228835f16160d2c06d88090bba035401583870a3a1c64245849b0dfe08221afc017084e0bd41d283ad04862f1217ac0170016109c04a813b057648141578073272a2f7c02c851d06be0d2c2ee848b09361bfc37c82f50fde4aaa1afc0950016042c213813b056e441c15d902f240a197c75a883303621a3c432904f0b1e0d7c131c01700160ecc5d58bb1206a23045798e18827701d4136805717bd0256213800b0276098c04a413ba4c60cca04ac809048602540d88a1b27463ad400b819c812b002c75a8443240a1e1c04a80dd0dee1ebc00b8bab14fe2e8c5d88d7d0eaa04ea04aceb5036e02e400b800b076629145d58b7114fe1c6c5c685b3150e262465a894f2412184c308875d0e6625cc6ea80950859110e00b800b084e110c88380b90766197c0c1882b01c20d941af8b7114fe2d2c5828cef1c0627ea199c3a306660eaa266c2fd0859132e381880916c901a6034874a814302cc05041eb802e212c0f58852897b4bb46eb4181830a060431492bb014112663d886f68613025427f84fb0611121600b8a45166a2eac088810d0859097620e825d109a121419c82bf1055121642493f11055120e25a85b3199511f600583b288ab1cf427e873a850b12ac66d41cb83960a12229cbb904a511260ac83e8888707340ff8dfa888338cc02e4433910a2f6a216c4ff09f62c1a210caad12ed107e1fd90e30d6a2a7422088af16ba087a1fbc4c30ded0f2e38485d287730bf444343b39e8a2dfa1c6c70d0e221bac25d437f964a11fa1bec2a915dd0db63a48a850fdd0dae3c887c286cf16147b7434790c60d1c83d882a868f218c83e89e6868b218c5cd433382960042197c57d0f221f1a040c5a10bd20202178cfff16790b663f686c90fdd07fe5d283aa81f30f0407c82f703fd0b4e4398e3914ad0a2e175828a857b168438b87ea80d301a43a442b990e620bc41889990ee901a613382610a1a1bdc2848f7b00d101ae209806a84ff1d7c57f427b81ae44da074cfa1115e03a2132cde127a908d61548b3c8423035c7ca420f85d62a52062c0c5158908361fb8aae83d7286c43e41b38dda221a0d7c379016604020d1c41908dd067681a8bc4831b020c1d34017802e3d0a0bccc5b129e43320bac821104a436413f8531151505ce0ce844882c717b40d68a2082a71ed44154137883e108437b88610f5e2172092cc0510361802073c2f70f89037e033890e81833764278408b86f2391a042c35b0b3e16645fe8bea80ef0bac977406d855a2bba01cc18d07fa2532013c3c113f628246778823004e18e4446403787f203e2013cbcf110a22ba00bc803002d00661698ade802f009c01b880100da006403f80390116030443685f9103e01dc77c80171e8a18cc042836d103a037c09280e7142a01cc2cc81371c6e06a408481570dcd04de3a591970fe1039e06f86ab0dee039c0d487ad1c6e4b24739874a824b2c6c95389fa81cf04243f286e5097a055c4ea40df8346034408340c190da17e422981ad06fa041c06080df0fae060c23887e924b5037e1be81ad10da2ccc2ed40c18bf206b41be8107116e21b403885990bb6496c373856b0ade039c0ab848b21e642da045c027007221b401b801900fe01b440080771df2121400b8f4501160354042837d116e0304066c6f70b321a3473c40c1835a03541718a9508e22dcc0aa82bd0572073c04dc0131d5d022e00b8f45004e01b42428037003201fc2fc880100ee3be42f0868d0366333c042c633103e058a01cc06d1f02006407285a9100200dc01380771df2005c3948ae11e8a114c31987e3168627d40b983f913e62e4c61e83eb162e272c7468b68803301b401380df1f02200400b8f4506fe084c2fc85a9006e01dc77c8b5700722e4c85389f5187a27f44ed89fb1a7e248c4bf8a370c6616b495288851396330441b87c70f922da40b88b590ef611543858711115e006458b86eb12161a7c54f8325022a029c1e38a12807301b401380df1f02200400b8f4506fe17e401b80771df21d4c0468b93254a00e44fa8c3d139620dc5b4865f08aa177c2f093691ea22d141eb8eae8073200400b8f450c6601b401380df06fe17e42d480371af220948b3816f075a21c422981ad22d22de49778039082a08d42ed86f70d1a078c2ef8f51225d01b62d48801006e009c03b8ef90d5a01b400b8f450b5a18cc5ab8ac3015a267c2e18753011a25ec4bf8c3d196227ec5c98d79104a43740b783ad25be2da466e8ea310e20e345758a630dee177c2b88569225d01b62d48801158602b4036897f1fea2fb2036c80115c216a45618355015a00dc5ab803f103e009c03b8ef90d5a27ec50485cd010a10e4438806d00322c5c00b8f45139e21ec4cf85411fee))) (q (ReplayFast.packedGroup 6 0x1122228c5e70ac6138c263444981aa0da419e444385de3c8c78e824c81433abc050403d947e00f45034017802e399a092c017024910fe00b8e6e8877005c9ab42f3802e0bca219c0170e3510c600b8bc48857005c53b4275802e09d2119c0170465108600b8b74883f005c4c3440f802e22ea1e1c01710f10ace00b82b2813f005c04f43b1802e44a21d4c0171d990e7e00b86da872b005c81a438b802e4f2a1c3c01725550e1600b923686bf005c9964351802e4b1a1a5c0171f1d012e00b804a8667005c5a542ff802e2eaa17ac01707090bbe00b8bb085db005c43a42cf802e21da15bc01710f9093600b8b5e842b005c5b84181802e18020bac0170c05036600b8aca8183005c39540b1802e2e8a049cf1108321d12029c01701622e345db863d023a3c9421c80530cbe19941d980c10f0e28544c38093024e0fac314862521ce143c3a38a7d24ca40d2060c017023a10e45c68bb70162014c79286650766197c31e80d913f627d44bf8917126a03044c38225002e2edc59a83b1023a3c941f98b8d0cca0ecc32f8439160a3d4c97c90311576042c56593570c52313c4da80db036a3112060c0c1042a13c40c0817514fa11241d24215a1f2299c134803102420ea474f821482eb13c40c08a7d089205d2060c0c11bb229f40c086290a1e42e41ea81748303048425e808682eb317c5278c4f03021bda06cc017171a047479286650766197c5db863d11f605bc3278b9880a7005c31e811d1e4a10e439687c122ee036465c90e3106e20ec1568b1f07d605d403382b7155e241c4e987a7049a014c12b82cf23d640d2167c0170c7a29144128d6113f627d44ff819912fe26b4565843123c621642e08ae9160a22d4560424d802e32e458f883b07d6093452288a3078620946b089fb13fe066421f88f9135a2b2c06a91e310b20d045748b0503da107a0bac01721fa2e8a06cc0170c7a0934522872d0f82281c5068c5b135a208441286b1078614b454540b1802e2e345db863d023a3c94522872d0f822dc438d85ab049a45dc0b780b107660a0c1e180d90a42228c5d18cb7056e2824503897f18b605d481142b7a1c60ab445742838b5618f44128d6113f627d40cc819112fe32d461e8c6d0b8617442db8cb9055a00ba06cc0170c7a291421c9035078642e41f5883b0b922824506897f135a408c21886b109a2153c21040b18b5618f408e8f250e5a1f0406c90e3107602c456389f5134a10ec41240b1802e18f408e8f2522ee05bc3e080d910760fac835878716c60ab42d58cb7086625f445f8b9901621d94412806918ed098e308861702d64652126c3c5032e3582115ca870b66024479488e91212184a0ffc4c3148d002e00583b3105607fc1338fe1075a1d34085882509ee210430a42278b66456a104c017101507fe41588451c19047608e813a83971c9402285f7211d072600b8b1e823b047443087a903920e5457b41c9823a2184821416797fe43e413386f7105607fa08ec0170f52059c1a38b4b023a1d944e6801710aa2edc565800b07662f2c8f74167802e047456587a90eca1d2427b800b07662dc42d98d35100a47bc0b38b8319e9047600b8a450f521d943a484f70392002c39687c1023a1c5c69a81cb04123aa42828bb702ce218c4cb8909169625fc4ff81752499082600b87a90eca07243a4811d03962dc45c684f700160ecc2bb880502ce253c4d38d2683971c5c00583470be2072c29b85610a32121c3798703101227aa0e5c5f10fde0abc14182ed008a13cc27a84c3090d04763d487650e923aa408e801716be13dc00583b316e21c6c2d98ba319e62cec0b3c01700160ecc5b885b30e362edc53f8610823b005c3d487650e922a140e482430016059c1a389cd163e2d2c42a8bb714fe072c4158267023a2cd453b87ef07da0ec41c88719127228bc57441cb8f521d943a4885303960e540b7842b21f21bdc0ffc5130ad23abc2f341cb802e1ea44298347180e2edc5a583b1163e0bfc1f5882513ea24d41c88243173207263b2883c82cf005c3d4800b16be2e3406a8a3910aa2edc53f816710a61f445cc87651f861d220b3c017147221545db8323068e2d2c4198a450cbe20ac4228167053221645748b05206a20946b08351039227ec0cb81911292269c48b85810d6215ec45788a91146250c745840f059d072600b800b18b6025c0b781b114fe20920cecd9316b500ae015813b802e2e6204ac59b09dd00ae00b81c914a2109c0158341056e072c6fd8e311d6a20240ce81b1041608ac4f68703091a025481a813a833b005c40481c914a2109c01583411bf60adc13681cb1c62090c75a838b13da06720e4c42700560d040e481cd056e0e7c03a41c9844e072421383ab00560cec1a082ef101227744f6845f236a07fc10485fe844f005c01581c9084e089c11581ff0756052c085833b06823ad4005883305de0ccc096820b00e60afc37c91df0a3e481422f887d0cbe1b04364854b07aa0932113c1c9084e0eac015833b06823ad413184bf13da089c17781eb0e061bdc2b98571091a179c00588330b1e005c5d58bb1118236aa131c1c9084e0eac085802b06760d040ff820905de44748ef920508be197c75a8833101209362c782628413109c005807100e60ccc10541ff884e0eac1a0800b05de0ccc9ce8017084e0cec1a0911d23be) (q (ReplayFast.packedGroup 6 0x125c8bf895504d506661ca85b48323069c0d740759e46313410a843316310026419806d02763c8c17f8c4d0ea6005c004821d00ea0ccc4028eb5059e0ef43ae875b0c7a1c640cc829905c21fd40ba8577075a045c412866f13fe06446bf41999e4620cc00b82ff0162188409d88051d6a17ec38c863d059e076c173826d0bde0eb487383eb073e478c06c8809033117ee09d863d066620cc40491ef072a206487380d9136a0e7a2f7c1bb17c6439a0ddca5d066505d638c81db0fda0b0464e40758276201409d806d001205d417f80b10c4208744048737002e3c8c75a81bb039210441b1833b1aa243d406e80db0be601d437b85110242131425f9151091506ee3748c4d0bde281c81e90fd1c4a102444788af155e25c444685cd079202bc4fd89fd122e3b5446f89c9063e2b040dd8d008bdf1d6c3ae8c4d18b6278c2e6888d155a2afc2f7903d21fa38942048aae8bdf282469f8df2843b05bc09d806d02ea0bfc05886e9002e3c8c4028eb50c7a202439b835f1d8e0edc4fe85b10b5e045c87389c90ce219bc0e9c405032b223c13a897115e105d617f85fb0161002617f806d1e460804004813b10123adc8f783950eba1d6c31e882506962c244fd84a503a63b542854009887218040b7820105fe02c400b806d02763c8c30f83230c42404406c8623001237b450689ad032a224c62681ef157e223475b40098b5e16c4191843902de3c8c62686710cde2a9c0048aef0bfd00262d88c4d1e4619bc2d78671154e197c310901101b2104414c821d0012133c01f817514b6177c4e084ab11fa202467c87370bde3cfa10ec243054a3e341d18eb5075a18f48734009849a197c2d685af0b621ba4626821d18ea26e44e287411a0213dc4b884870012049c0db86f7010e130c71e421d8b5e16c4626847f12b620244418737116a17bc0e9821c8c471ba461588df12e619c43378a09137240f48808aee8c43085421993d68c3f18040b7820105fe02c4374801700da3c8c0e481f50c2a0fac20584091a8e224c52d85ad0b6216bc2d5866f1372270455788b304ea32044e2892912da231c680824303763dcc39b82f321d626c40654615840202c40e492cb05fd1806419813b10123d4a229c4e90161097e0fa825e871f0a942294199866606646268737072a0d4c6b0838f094a19c433783fb01522bfa249c55b207901b675b86151e4a01b419987fb1e460bfc626875d0c7a47bc17d82fd19de27ec4fa89ff12fe30f44d6917f21c6180454e83fb0925187600b841e8c2b3c8c75b91ef103e1fec3fc8ec7043f0bdc0b7802b039101b6036816f05f247ba036c21f00da039421c8f2320220d9420884330c2a11f47928ea91d6a18f419d8197196a26a45048b8b0851185609d88051e4618b403690110866085419180e50ff61fe417f8c4d1d6a00ac3aa8f25000a26244d38a0704563b441568a9d119600ba22cc017078501b6036821f88b20722036c13b10123aa475a8f230c7a087c754873705f205bc0158f2508223ad419180d908721fec79182ff00da33d417c816f0ff23c8c626897b188625fc61e8c13134e27ec5c48825114a0eb441b83a30cbe182e12186098e820a7e27b84be843f3aa439b82f902de00ac79284111d6a0ef406c87fb1e460bfc626862b165e25ec4c08c4312fe30f444a89a713f62a745c488250b9a22941d6830d061e223441c922b115e3784154829f27aa087c100406d9e4a0bf417d82f91d6a1d743fd8c4d0cca18242168611129e269c5038b89153a01b441d46099d6a1fec5fa83c913ea0f0c302c93d1571038e20883a31fe245a42358dfb01c5180e6d280b08c0340f405845ffa60a296a2fdcf230cca3eaa2fcc869239517d60ba85de8be7155429486f68bdf0d0c1aa8e8d01b117761aa80d8832f02e406a8ef5042906460cb819115fd176e4158a248ba3253c2e884ff0c2117464a7897309ba0c1456945cf90c22f821dec2ff0eaa0bba181c6e90f3630da131c94f077a278c181842d04c505e631985ad02f117162ca85f7236116de3d78b128b6b16b475f8ff682070de42398155020516a617c8b388b1f1f2429687cc8a4f09f437b42db8cc2149a08ac11505b5098e3fd8262818f10440634069a1f201a22c5c0570b69162630286aa8b03181432d40118c0a0042096c605025915ee30286568767189c1d945698c4a0eca043c0870765047e08f83b28a2314441d945598c3a0eca08dc11b0765048609083b2824f049c1d945558d360eca2a9c68b0765153e34383b28a831a141d9453b8c9a0eca29bc64b076514d632483b28a2b14541d945298d2e0eca283c5070765145e28b83b28a1f143c1d945278c5a07a200ec01d0c15018e319806287f30fe458641f1881207c228fc7f9161d14762d687d2818f0d9453440c5818e031228dc5b3166102de17c80b6872f21cc1cb451986ca2b3a1c0c5b3070114362948bac8a1700745d04509928a24ba206c40d09d902f662680bc8a0b1994416401f803e2b921b9c71f06e500860108adc89fb106467141ff8d4207fa27dc86319a513d600f87fc89e3218c38a428f9d3e0a3a271c5e91691137e4318a9289ab1c7c4d142dd80b60b7213ec5e9237100b613e802c889f215455a417782ee113a25fc621076512f631183b2890f18a41d94425884a0cea22fceab076511267ca80d7040e) (ReplayFast.packedGroup 6 0x384649420ba3ea104443981cd08b628aa0e6c59f0fe215943df417ba3ea167c1e7841110e60784136817b039a2a041a0845d01c2060c37141e185c60aec3f8417b879e09b406b81cd0dc611747f840e3801200d43a9813b1012104443980d905fe48ac1d181e105d20b8c1368dfb01c60d04232817b209e1bdc06b8c3483c31cdc208887308de06ac0d28011082221cc235836304020d0c23781a50356062407981e1258a167c02e8259074e0b0c09681ed066a1b2c3f685770e2e02c412686e919fe114410a41e180e6447415d8341074e04b49ca40f3840217e475a841110e61bdc721820b0e2e0d0412680b9007e03cc4668c43202506c621f8d83049900d609d88090069023629a853b17ca06c2036c56d097d00de035846c806b00dc004806d011a04ec4028eb5077a21cc23e8f25002e072417f87530e6e0bdc15080350a6a14ec8fa805d05d206c438c80b1040207d41678c02836321cc72187f500d636da01ac1c90e6e0bdc046847d1e4a00dc004806d0276201475a801705fe1d741de8389189a07841f58225068a036401a89191802272405886e9164616ac10a85410ad206c44a38c3f18e90d3609385530ad10d1643981ad06560d1437b855306021b8c2cf91f4868b27e412681ad10e60b8c98e8523046617b405883d904290cae2cc854f0dc50896046847d1e4a07240f0840b08120fac39b8037001201b409d88051d6a0ef443982ff189a1d4c1d683c9111a22bc2a68225035a17f437b8301824e0e92112c873044a1bdc11d81a505ea11b2112c47d05c611ac0ba82f483c31d4c004806d006e04ec04688051d6a0ef415081c90e6e0bdc23e8f25002e0bfc3ae8c4d03c208941d683c910721a744468a0912463b54196830101b226c405d81b911010c06439847d1e4a01dc30a42a18e6e21cc0e482f306921c6417580d91c8601ac40d422585ee21cc4028eb50eb61d7423e8f2503c200d418d80d9035a089415085ab046608542a086e085430bdc7d642258dde0eba0f0c47d1e4a0e2462689191226272461e8bd9107e0cac32f81b1087e27820d8c7f70b6216bc25f84f70e8229b40df8be8806f04ec0e482250876023423e839f05fe3c94741873705ee0ccc626875d0eb60e541508037073a245c76a8fff015e2b8a04acdf3157d023675b82ff00da1d740d881e1011a313444688d70129098e052824c812b0bfc0e483890b5a18cc7928201189a180c0588263137102360d88f25068a005c1de800910e60784100863305fe1d74046881f0b5a01b40e48c4d0ea604bc05886e9069a01742cf8095069e1c5c3018d47049a26e417b83010fc2310c39b8215014a0f3406c85fd01ae39e21a7c59f05fe02c4374887304023c942d68c4d0fea1fac1718ab70dee15cc2b8853f081a09343f08d471b4a085418089b91cf2310c05280d8812b167c4398201031206940d680d9008e0d3c05580fb0e2e127c15e87f5012a0b8c2b886f6869b04bc43985ad00b60ba42c0834d031206b406c834f015603ec1ccc5a11b0d03ee06c80fb04990d36439931d123e076c1bb86f70fb21594371434583623c9417f806d0712005c31985ad068a02c20f0c1b11e4a005c0f0423b8e3221cc17581a50eee247a0f0c3bd011a1c640d886330b5a01b41c4800905fe1d4c058834510e60bac602877703b647d42fe823b035607821a2cf250eba07246268333073e439c41c83c5140e223446b826283630ef403681b1001108c660f92b081f333dc39b406d8392002417f8c4d0ea605bc21580f9043a3aa409d8eb5046211f42d680b10dd227844748913121201b41a282eb10121c8c39b898b069a206c06c434588fa16b46a3820080db1e6c3ce872f00da3d52118c2ff1d523ad43ad875d085605bc0e48c4d1e4a100c1188633073228241a283bb17a628fc638888d0f4219ec4574231846205bc0e48f2508060bfc2158dc5016108c600481c91e4a3aa475a813b043a03e42158753076216ac10a854110e608c424385690a6a14ec02e848305d2179c2ef86510bda1b342259419090108c62d582150a8221cc0e483ed00b206ac29d86e1097e17b4241823087db05bc20183ed23dd0ec60b78403076112261a480d8876316ac10a85411d6a05bc40491ef24ba025c49083b102b20fb424384830bbe179c2f680b901b20d24196448389123bea1f6c16f0216470465385e1127217b448b834d01b10ec62a084bf0ad2052c8e08c7f18890ebe378850a873316b476a88df0de21cd43998ad307310d1649c8a09090503e6112843b0e6e07240b7833307da0bfc7548eb5012e252450380f908fa16b404b89210eba0ebc0e483ed189a41dc05883b10dd207e499185a9122602bc1a2910c81f33ad419981c9189a3c94150903d122e03e2241c3930722043c0868731049e228c41f8679115d0d160eb88ef04d50b9e05884b51a06262440491f30e6d0b8637484b518650b3e1f5846f08d606b417a423b90e601dc38c82eb105201240ed82bf04750026004821d877a3ada0ccc433049a120c10a406d821a043c5cf400980123c9417f806d033106be3088f170d6904c6791862d0b5a02c410a843307522b9c09889a91996349c25a84b90a19066605886e908fa04ec4048eb7033211f42d68f231d6e18bc3ad91ef01621ba46268345068e197c10a8ae7199604c44f084b512f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d40b087f503b61b540d141619e4a18ac43982c505d60ba403f81951a7a058406c40f59e4a18ac439871900fe34f406c80f5058a0ba40ca8161a3de16b4100824d007e0bfc05886e91d6a02b41aa816502de10447fa84eb12f626040c489e1112a11b4111830f02c103d638c8201049a01fc69e80d9007e02c443982ff23de02b41aa816502de104423781890da203d432e88d082cb08041aa80ad049a00fc75a8097076e233410540f985fe02c4374862b042a05dc0b2822b0f0e1f6c65589b9188603e4208816f0463025c8f740f990e624ec23580d906b603e2115c87316261204792851b032b14d429d805c82ef21cc2cf85990daa2ff423782e90fbe0174589853b0a363c920b2c0b1042a12d42d582ff0dd218ac43987f50fd60bac1718787195626e44df8c4311d634a42e9848d01721c0c5e381650b6e3c94145851b0a7505965fe8340822702c409d80a9001221cc01a82ff0ea6168438b82bd0fea0b8c0ac82150226137c3df4113a3f203643c38753180a16843748eb50eb61d743158c4d0a9a16dc2b88f25081a0a2c246812f0a7634a44468aad0cea25ec46b8c3d196224f441f904704561374559811282b31c5c43985a10fea0b8c60291f9008e0af426f85e90c7d03ce054800910e600d43a980f302ee04ec0ac85a10e2e17a43fa84610dc905660ac81b10402137c792801715a23ad41d6824d00fe34f406c803f04620f3c1ed816f0e6e025c0ca8355119a281c2038165107d08c60ac81b100fe34f406c80b10402093426f8f25002e2b4475a862b075a0bfc02e853502c2202439b83e7015a3fc47fa81ed046225ea0b0c5ad007e31341a1835b0e6e02b47fa8a0309d625ec4c282fd05f6307c46a9101119203c40b084c883633e541b18719180a038c024829700b905de12480f30152002443980350ea6137c0d881771f2a0d8c17582c3980a01242af81da8363106422681da82ef092401a80f3001221cc3a981770fd61fb42cc82e308b6415437b41778ea6002401a80f3027647bc185820109be3c9400b8249075a21cc55b817705c60afc49d87f50eee06c406c85a114ae05bc05683551d6a0be418d809712260654503893508424c9a0bbc0f3015200d400487530dee3a3c0368176849304ec07983ad001200d438c8717040201fc1268d3d01b201b401f816f23de0be405683550492246c469820b9f4603c40b0819584020be412489191392300417f80b10dd209340f085ad0b6216bc1a3830322023c9400b819482ef05bc06c82ff01621ba410083ad10e616644cc86e302ee1174230833b258a47042b684bd0b5a47bc0f0c0ad06aa16a2079c0a900121d4c07985990416078409d420b8ea6002405480f3039a00d42db8f25042a056405880170516082c09d428b8b3221cc72187eb05d60ba42b8805d0a6a151433a840d044b4294126420b8b561c5c1268cab0fc226e429a91f507ba05bc72a8736839b10fc17f40f385fe10fc10a85ab006a002426f8215015200d400487531e4a073439b808507ba04ec00b80f303c321cc371838b08c2361a079cf2510e60bfc29a867501e61ddc3f582e30f7d07367928215075a02a400482ff0ea607340b791f50276038c00b820103c2036403680ad06aa18ac29a854519ee19d44c280f3123a136438141e18b3e21cc0d6891501621b8c12687e10a6907361858215075a00d45fe80a9001221cc3a9838905f24c8c4bd8913039a04ec0f080d9035a0d945d78a5505d21bdc1f380d11162061a0f0c74304921c6410041cd875a21cc1ef859f0ca61b8c36e81ad024a03641248200815302a409d40e197fa11ba054c805001200d426f80091d6a02a438b80b10e32080407081cd0a8200d420c82e3127603644398753044a082c04286bf0e6e0d540f04225806a3ad4054871701621c6410080e1039a00242a0824d08320b8c49d80d9007e48d439b835503c218ac05685ad0b8648a44c241e18e6e03640368494839b3c9400b824d05fe1ba432f90a50429038617f86e9049a197c0048a1b01ae3c9410a8017214902a60048873006a0bfc3a980b102f62ff405487870f320b6479282e30b9d02a601a8753001221cc0bd8bfd05fe3ad405886e90eb61d7432f8c4d01c21bdc171893b0fea1fb406c85a1010a1afc36587b1049a1cdc0368f9f14aa11bc792816f04020d0c1d680971372281c9588cab11920c0c41f8215095e101c5588541154e02a42dd85a882f716642b987ea81c30bfc05888730d2a154c3488ab71e4a085415e851b049901b60048873006a1d4c20880e102f60c0491583a30242073402e82e904b20ddc37b857300d90736208817b07460c04439859f03c21bdc2a78507097d05ee2fc802b082221cc8fa859f02f60eac09381cd209e15040d884bf0416141c37b41cd8b3e21cc19d834108b6117410581cd0dc5038e439828a81c31d4c2fc803500563c9400b813b0012038c2fc802b10e6038438c82eb09fa076a070d1f50b3e17e440487371d6a21cc06c820106aa03840d8820b01ae1b8c36e81890bd2093401f80ad0b5a18cc275420b85c60afc3f841b1a3ea167c20888731fe20d0422e85230bb21b8a070d1f50bf200ac792887305fe08542d9867501c20b8c3bb80f381621c5c0d840e190121cdc06c820106aa47d42cf85f9005621cc10586e30312069422e846101e6) (q (ReplayFast.packedGroup 6 0x3e428880f7177d03ee10281dd039e0e84299408185fe1d4c004803500da009c09d88051d6a1d6c3ae808102de03ec03d8f2481f70ccc00b80a99b1e08c45034081810208544028eb5016200ac792801701520bfc12684b50dd21c2c67c838113720fac4e2860b074502a679280170b421c5c15e86e30dba1fd455b85f7056a407437b856d097a20241ca814e8103085440280b1010205bc0158f25002e02a425a824d0b420af437186dd156e17dc90c40a9842a3ad419980a905fd03e6043856881531ba4626870b014b300469f8a0b208203d203dc84d00f61ebc3e84081900a0e2440483e2804f3aa40548f250012009c17f80b1002e0204374865f0d861af434680f9044a0852040c00905fe00d40368027015204ec0588f25002e020436786d701f209343748eb50eb61d742a680730666313407a897f196a34fc07d85ad11be437410a8113014a084406c41138382366463a40fb989a0bfc0368333004e15340548f251d6a1d743ad80b101ea25fc31580170276002435688091d6a3c941998c4d0e6e0e541e190e707f60ff445c88af1eca223207cc2ff01621ba40548f25002e3ad43ad875d00da04ec00480270b3215343158333006a1ab46268717083e03d44bf80f910121cdc1ca83c321ce0fac1fe84e501f60fec45c8b7b19ee036207dc54d00e60ccc626875304020b244c988b9115e1fbc2d5888d0ae202bc86984ec81f318ac2a685ad11be202475a8f2506664e9439b839519de0bf417d83c321ce27f433d83fb13920e3c13a84ff0e8102063748eb50eb61d7479285990a9a01cc3158333189a1d4c20f80f51a7e020410a8cab049a1c5c72180f9037603fa07cc62b032a2f5c4c983eb0376439a040c62b1e4a15343568081049a03e44db80d90b963ad47928333101247bc1ca83530786439c01c83fb117102060388b2901aa020207ccc4d0666153475a875d0eb603d43e080f9140e03cc00240f9989a0ccc75a875d0eb603d45e7903d07d60fec457888d12fe31340798ff501b202bc42c873681eb27ec504849281e716b4374897f1a7e237c05281c114b502a600480270b3201cc03680350ea611f4430844f0f5e04ec5f087eb0e32021454740278012009c35f86c10cbe18ac05485410d1e035c2d68ea90ea6489c792806d05fe04ec75a80b1002e37b420f8a07151a0aec92740a98012009c35f86c10cbe18ac0368333006a03cc23e8537032a02a479240f385fe02c437482150ea603847928589002e2adc3f587e102c20932070c2ff0dd216ac32f8035001231343a9844f0056286c09d8eb502de1ec43ae875b057a1744126898919e5009e01a8009004e03cc792408580b6015c2c04027804e04ec4028eb5042a18ac0368333006a002417f80850a6a0654336803500da0ccc17f8eb5010a02a433e867f106627ec4bf861d189a03dc54481270dee0a6412c88af01fa22341ea8f650e6d02a675a883322ee05bc07b8a89024e1bdc12c80fd075a1162042c5ab189a19d48bb816f01ee02141d683c5111a02a4503894f1f6e184a054c2ad0631021633a80ff104a18144fa40278276201401a862b00da0ccc00482ff0ea63ad43ae875b0152065407086f7053202140588f250dd2005c20f80f701ea035406c80f90672009c15d82af0226177c25580fb028a1b4c3f641138d9e1b34927402786861d6c3ae8c4d0226049425585df0bd20934013873706ba080401f8f570a3a02945f885ea804f2bec01341458dd20a643ad875d189a1d4c07d812505760dea092d3a50dd216b43ad875d022631d40928b15106d04963ae86790cf6019c4578907111a29b41e290d90156064c4fe89ff028a27243078740822716b44dc8b010cf22a3207dcc4d0e2e1c2c1268b010cf226f207cc6e9053231340f68207040203e436785df09561c2c4498679160103e615882bf01b20af43f8824d0aee1b3401f82850bbd03d61a082bf0562178436786cd0fe10386004803500da18ac06e80e101e721845ce40e181623ad417f8f25002e107c07b834103da06ec6b58824815318ac356805b00ae160405486a70d9e1b3423e8f25156e005c92787f1083e0a3428440a988fa3c9475a85cb06660bfc37b82990162005c374841f01ee09641d183ad022e439c41283fd13f622e469f8fe8810b1f4442b406d8152002443980350ea603cc07088311d6a03d437180850b3e166439b8bfd08de11b417482e306860d9402e86f701b201b4207816f01ba285c08d818681eb03cc3a9800910e60384418813b015200d40d680d900da05bc07a841d08322ff422b81db0b321c6438b86dd030205948f740f5a3de0bfc05886e9035a03640d5818910e620c475a8097076e233407a86dd01f208047d1824d02b208542d581e081f306c409240f5835a03640d5818910e616842cf824d00ba3e8c1748ba90401038607980a9001221cc01a82ff0ea618ac07a85370caa16b417480e101f206240d686d10daa036415c811308d60d0c1b1835b04021cdc05680fb02c31c5c09d4113834a02c4374844f0f0e3c941f58411182205bc8b885ad05f2461c33a85df042903e600480f50caa0ba429b85ad006a18ac079887305fe11bc688847308221cdc1b2816f01b202c405686e926462cda070c8730fea390c36a80e081eb3ad409d80f30152002443980350ea6044c12680f909be) (ReplayFast.packedGroup 6 0x26b44fe89db13f632d44bf807306de456c16282db0f9e08542bb84c30be213ca007c10703920bcc21d83431e4a003c39b834901b204ac126880500f505860228073098617c4058836f1c7e13cc53c82c5013a15dc2b087cb097a10bc4eb407b8e3e011426a86ad0ea63ad4176863d1a1227d461e81610f0201ec2a185472075058674881a702c220ec51f83eb02de0f4423641618d5a197c21986650be2145471f8157097d04ae08382ef001e3c943a9812b1d22058432f86650a2a121c0a684be82c3161c6b480b08257003c08382ef05fe201475a8113a13602c202dc3eb051e12fa02bc0450e3e16542fb8e3f14f2386a007cf25020e0724179843b06860bbc39b8f2305ee0d2406c81ad00ae1de47488eb505fe211c32c80b10226003c02e803b0b2214f436f8575046604aa007c6e90ea6016c17281451982003c3158633053d022e33a808a8227197c2a7808b8c66384202bcf23020e0bbc3a9805900ae022c162880502261e020accc4d0c360dd429d854f0a2a0562092c6750b6612d449b41139e46201475a8f2501621e3c07d90a71e0227f2045c1c90e6e0d2406c82f30876044c43583e10115044e1a1843b0392016439b834901b206b47928145025e0bdc08382ef189a1d4c179821308723ad4089871f049a02c43c788391412281c50589231a7e316c4ed8f850f921f1c2c18adb03f61c4419884ab096a02e410a85ed0d1a1792089c3430876072402c8737069203640d68f25028a04bc626807305e6084c21c8113042a0dbc058824d0f1e12d441c8a09140e282c69f8c5b13b61c447c287c90f8e07ec5be41138bda1a340d680b10f1e20e49b78cc0820f1d4c0e482f308760d0c17587190ede1dfc3b88765025e0bfc08381130e6e3c8c1a4839701b1044e79282ff05e610ec17581c906861cdc75a834901b2069c0898145024a14a40588017207a1ba46608a07001e18ac04b84f702b312f4090816e828b0fac201846923ea05ba092c6ad086608544d783151d4d044e00b89b2820f15343a9834308fa1cdc43187af0a72165c3f98c4d1d6a0fac20b824d0aee16640b78f230c5e37dc5b3924113fa0944125824f090a04440878aaf04ea123c55640ff90c60bac8458e43093103ee0ca80f58a2a03ce2a784be81c319c433788350f9a09e43bd80df0229032643983df07c20f4c3ba8ad10b3e10dc91389ef05a502ae083894b0dc102a68ae84a0813743cc04d40a58d121c94175875681231c94175807306dd0206022849b03220dca03dc2ff05de3ad42198e10807307441d68b08806b01ac1d2400980120872013c6cd2511002601a800905fe01b409d88051d6a1d740408091004e218403d40279e4a005c004803500da009c09d880501020bfc75a875d01223e5406c875b01620ccc05280a91a7e03249588c4d0156272419180390b1a47ba055c9fd1416156c41c4039897e13dc3748c4d01561d044838903054606fc45588f500ce07f41e283570071032617f803500da0ccc058813b0012201475a80810eba02447ca80d91e4a005c0548d3f119212ac25985df0bd20932055ca6d0c1102a63ad875d0dd231344e389fb141203d486c8d8f107220dc2a680650aae22340b78a230e8223fc1218a6d04a603f463a81c3075a26e46408ceb23dd02967928f9501b23ad43ad875d0666313405280a91412221407a40a98b5a3e5406c86e9189a25fc69f88df01521a9c2ef81130dee130c13140a9989a17a4079824c814b3ad479283330eb61d746268299014a19ec33c80f5115e25fc44680ab1fe9029675a8633083e108c2d68f2506660c8c6268ded18560f0c5048a0707820e5469f894f241e184426e82011eae0c22048c8051d6a02c4199832305fe313432f868f0a823c9400b8ded1412281c69f8c5b129e10bc2d68633179a1374308830903824ac2040c08101223c92040c081042a002409d88051d6a02c423e88610c660382048c2150b561d4c004803500da04ec4028eb50102197c17f875b0eba02c41998323189a20cc00b8c2b014a37b45048a07196a316c4e2929921b20934446826b0b421c5c479896b012202a436282bd0fea05ec9184091842a1ba46268a5b2516364c0e081fd110e0a8c04886a51a0102a610a80b11bda282465a9299049a1c5c2d08a31042637b45048cb5253209341998a0718b6436448b85ab18561d6c3ae8323189a13cc02380e5015212dc4048737072a0d2c17d850b05fa007c19040a99bda281c62d90d9111a230c5048cb50b5630ac2eb8cf901220ff4064408185fe002401a806d004e04ec402833301022184792801701523c9410a8eb50eb61d7405886e9189a029407d8cab049903ee75a8f25040203ec0b782150eb61d7405886e9189a168438b8125095612dc25c840d01ea123424d897f075203fc81e8a0718b643641358145110e0bf48f741458b5606dc07c86330b8103fe0b78f251d6a1d6c3ae8c4d07f60ff42ad88af13ea223461e80ff20d606dc07c4125989a02c475a875d0eb6085479280a518ea07bc67c8f2507fa0fec2d58eb50eba1ba462680ff111a32dc45740ff9e4a0ff475a8647078a436407f83c313fa19f44e484bf071e406a07dc21501621ba46268d8f1412281c69f8c5b075243641838305033902a67928eb5066603ec054816e81f708544048395029e15a409384bf01f6))) (q (ReplayFast.packedGroup 6 0x13e71686431e75000e1768f231d6a093417782f701ca084c21c81890346013c1e48e2d031604f409c89fb13fa27d448b892313b60c7c0b582ef049a161c61e90cb0cde22cc47788c703ae000c0dc80cb01c20cc20d1cf231d6a0bbc62680e50872068c35786710cde01e43cb840919821d7c3b089a083473c8c75a82ef01ca10e40c88a0d135a0bbc12691051e4506468658e25106e1e5403c416b81621e3c1e18837075a282c23989db058a3c720b2c2ef049a1864058415b8e9200c4287805c828b049c50a806882370294493411380ae00da084c83705121ac205ac227042902ce0e484890e6d028e75a824d05de3c8c21985870c5e48244f2409b9b9202c203dc89d1e4501be4298cf11055003e007813a80b716cc3168ed10b8602e4051403b8242204c0ad80b30a2e0eca01bc5f1008a02d408381090dee026c0aa822c801f003c0e482f308760d0c39b82f70692036403d8f25006e0bac3b7877f0ee21d9475a81a7028a0bfc06c8c4d0ea600ec035816f012e0edc87d924116ce281c4d789fb02d60944127883918e22abc39c8ac111bd00ee0d382eb0ea611a41d6882313ea30f400b8838806f01ec79281c90e6e0d2406c82f7001e1d4c179843b06860bbc4028eb500763c8c17680370342069c37b8e9105be0bfc42389b300b627d461e8e251a46044c32f8539051e14f425f405b9d6a208c1c283ad00d611aa01bc80500f600ec1768eb50e6e003c3a9843b0686016c5038c5b012e208c0b783ad006d016e402807b00760bb47918eb505de3c940e4873705ee003c3a982f308760d0c712806f05be1bdc089828f08da046c201816f07a247d4748853d05fe211c69189b30cbe016a08dcf231e3e20ec17f865f0cca3a4408d856882271d4c1f5806b1e3e20ec41c8c7102de0bfc332879711522abc1db90fb24822d9c74888dd120227ec10d812f122e3c6a037cf2308e611c474f829507d601ac41d83e70cbe19940a585688077201475a807b05de3c940e4873706920364007875305e610ec1a181ad00761bdc16f8165140e044c23483eb00dd044e1a1843b0ea61cdc402807b1d6a07241a480d9035a003c01d86f705e60b7c0b28a0705de3c940c8811302dd064603d88051e4a1d4c75a83ad104627fc4fa89fb1d3e0d0c21d873703920d2406c81ad001e00ec37b82f305be0594503829905de0bdc1e891f51d22150c29e82ff1e3e348c193840b0cbe1b7c2f68233042a31b446f8ed501161bc425e82750216029c456416598b6025c411816f075a104c234406f82ee20e201dc1c90e6e0d2406c843b035a201475a807b05de3c9417b800f0ea60bcc109815d02ca00ec1d6882313f627d44918c3d00de1dac74891f5029605bc2018b6710763e847588c710cbe22cc0c388f501724184198406f80f6201479287531d6a00ec1d6882313ea30f414a8e9f03921cdc1a480d9087606b417782f705fe1e0478f8d230a860c9c32f8b2b0dbe09342f68233042a0b84058403b88760bcc0e4800f0e6e0d2406c807b1e4a0bbc4028eb502ca06b43a98343070601bc748805d05fe00ec2a181a3140e316c0c8838483473aec691816f0cbe0c0436f904d0bda0852037c43b0686072439b834901b206b4179800f00f63c9417788051d6a059403787530326281c0d185ed01ae041c89c8a48834708540bb8bd320d60676180816e83271cdc62d809702de0646853830082ef1e3c058416580d605bc04b8a0702273ac4058410781a602d62f884a080f7201421d800f13160bcc1a1807b05d61dc4431853880f73ad421d800f131611f40e48737069203643a982f306860bbc03d8f2306e218bc6fb89ff135a041c05a865f10560b7c6a4824d0e3e3ae4380812a816b02d43a982ef068610ec179800f03921cdc1a480d9131601ec79181071d6a11f46fb89fd13b60dc408982c505ca0b7c23386f701a6061c0b285470256345c12641658f6e37f442987870885044e3a982ef068610ec179800f03921cdc1a480d9131601ec79181071d6a044c0b286f70162421417f87812136135412641658342085c0698295280a061a089c75305de0d0c21d82f3001e072439b834901b2262c03d8f23020e0dc475a876b0a8e0bfc0958113049904ae022871f220502d63a982ef068610ec179800f03921cdc1a480d9131601ec79181071d6a04ac05a8f75058a2492095ceb50ea611f46fb89ff135a18bc4c5865f10561a8c16f846b08e214e40c4925d0d6e08bc2c3911d049a011438f823e820f3ad423e8df713fe26b44fd8cb512fe18bc0e4873705ee08542d982db22b502d623e8df713fa276c1778e0b109d01ee0d6886508e20a3c16f86f714360aac37185430169003e3a981c905e610ec2a68107001e11f439b82f7069203644028eb500f61a4c0d688650b8a093409585ad0c66059442783eb082e05bc1db882713f627d44bf893507260e44088810f048605dc49882151a42170486a88df09220714285824704e905de2c885610ea21e020b2c6930f66159c01d86e282570b9414a92ee80f7072439b8eb506920bbc626843b08fa153421c8f2300f609342c3862f1bee27fc4d689fb12fe27f42d68d4922fe3fd42e08eff21aa1aec3338317062a124403c819b134223841638881048a0a0203dc1c90e6e0d2406c82f7087611f4179871f0c5a16b40228df713fe) (q (ReplayFast.packedGroup 6 0x3ad41778833008a133c39b8c4d068602c43c7918102de018c41c83eb00ca3c8c17684330cca17c40c881a706e6017488d850f2485064623683d10151019638f84d5008a06b42fb85a502ca01744e58057006e0852031c2f71412281c69f8c5b1f0a173411488251146229c18a895912aa05dc23f87f7157e07e4389404f8e5a3aa475a82ef1066000c26781c90e6e0bdc626800f01660bcc21d8343009e172c09d80b10f1e20dc5048a0712fe34fc62d80971f0a173411488a3114e235c47f895912d625540318f230c7a0f0c18a831302ee1fdc2d78abf03f2071c389825700ca12ea0bbc97f11be36842e3406382de253c39681650b5a18cc4ca80630b85013e10a8177009e04ec0598ea91d6a0bbc39b8c4d001e0724179843b068602c42d5863306ea05940b7404f800602cc0bb85f705e601141a1843b035a42540388ea91d6a0bbc39b800f039204ec38f80b1211e1e3c2bb804e82ef3c8c10a8ea91d6a0bbc39b80b301ca072421d84390b5618f438385c322fe0c546b08825197e0642054c5f1008a02a20a9c261268e01ac2ac8a2681bf145403540a38b0e1e3c4ec89df12fe34fc01189ad1dfe02bc6a486bb0ce20434472819a804734fc4bf878f1dfe170c3fb8e810ce2037a001cea9000604ea005c47d1d6a09341778f23014618bc4068787045e214c32f800a8037105c4b780b11b920852001c003003610ec20b847d1d6a093417781c90e6e0bdc00780b305e602c401182ff21361ba43c48f23100e25bc10a40238316008a03dc07b08f9008e058847d1d6a09341778023042a054c791862f1469054e04d841710ca2e0204dc2670f6a1d2a011c0231056054c7874023882e25bc23e8f7510a6484456c85a30342034c011811900ba31141eb8123093a01ee2bd854a80373ad439b816f012e26e4001847d049a0bbc0e48c4d001e10ec058801b00121d7c3b08755013605dc3c3874b048601ec7d4417782de025c4dc83b705ee37cc03d8fa9194e4e0c1528325080224047bf8aae80f705bc1db847d1222280461c807a821b37cc06f86eb110d037e6f9870d0e1607ec264409b821e04340888aad114e050c6f988870dd612bc385401b85de09340588eb50e6e05bc04b89d7076e000c23e81c905ee313487d832f13f6006c5b3924101360a9c14d8ddc8137044408783b7013622ca00dc73702de3ad487d89f5126a27ec177809713ae0934058832f13720edc001847d03920bdc626800f05e6084c21d8439064a0ffc20082b3115e22cc485801b1f52044404dc08f0dda16d2047c5b90c6e221a00dc2430e961e1c6ee827105ad000e1778f2502ee023c31580b30876000c0d68f251d6a093417781c90e6e0bdc626800f05e60d0c09d801b078e3e143b08ddd13f627d46ed8277122e32d461e857700fa0c7c41b883917a6197c193816f0dbe08cc2f688df042a18cc05384ad02ca220c37882fe803702cc21d8f251d6a1cdc00782f30686006c5038a0b012e276c0b7809b0f8e0024319816481373ad439b8f250036281c04b816f1416276c4e28a09016610ec00781c905e60d0c2be8583013618cc626805512e23ad40e4873705ee003c05982f3042610ec21c834302ca0bfc0048ed5272e140456d829b0e7d026e1098439079218e406f809a803702cc21d8eb50e6e313400781c905e60d0c865883710722f4c0b78645003601f43238aac8037191462680e5042610e400d83c90c72376c06fc1650011006e56d8a23155a1f3444f89d90036259426d407da19620dc03e88388137208c6ee89f5187a432c41c81150816037a047c003049a023c09d82ef1e4a026c2c1857d1d6a072439b82f7189a068c41b8e110786282450383c7079234fc4a780b1114e01546f9899512e216e412a41a385de3c9404d85830afa072439b8eb50166313433a867b042a17b405881b1034626e46008c5b14163e145fa90cb16da20e20d8c32503f633048738aaf0ec20f2455641a38b5a197c2c182f70e2212ac5ac85e512f625fc05c8c3d17b227ec19890cb1f0a2fd4511409b8afa072439b8eb5230205bc059843b0d5a003c179834302ca0bfc0048d7d1c2233044fd8409081634fc04d88b8811f072439b8eb51e4a02cc21d800305de003c1798343009f46040b781ad189a084c21c805f001204ec0b2808f009e281c5058c5b13b63e2c412404fa19620dc33d8679009d023e02f918102de1d543b0875f05ee313421c83eb00d620e4873854d1412281c50583c9124634fc4a789db114e01543e6897115b60a7419880b103ee26542dc88870a06023c30b418b85ca0f3c13081d882cb06b407d806b02ca0f3c1c14165835a065409e850f23ea00ec02e413da6d61bdc2a984be81f714542c580fa809f017c3b0875f00ce2abc4878aad05ae0f245dd87cc80073c9475a824d05de072439b80b308760bcc1a18f230b0e0594001804f0ce219bc09e8aaf219628344d690d6827b1cdc75a8f251e4604f4177824d0b0e31340c586430c822ab41e387611bb5062e21d87371d6a3c9479182f3039202cc21c81650686000c027813d05de09342c38c4d0426017c3af8761155a0f2471690e713fa27d44ed8c3d01c105ae8fa8be6827b05dc177404f85de093479185871d6a313431e804e82731e5c5b7404f809e1adc64589a7134a1e5c3ca8c5b187a3e144108e2504fd) (ReplayFast.packedGroup 6 0x21cc0d68a550421071617c82f702de40440e441c385d61bd443983630332003c103827b2239070675482f9043d06fe1e48647015e12920ddc3c90c8e02bc50141b99d5208220dbc0d51e2208420a2c1211c6e05120d9d3232691064e1e8819283630d34544819483470d945d782b1067100f617f80b1002e1ba401e419d8d32265a0cdc2150b6639f47914199834a106c238419380d611ba0c4c5e90311014654e86b10d6a2f24028807882a7054c28a858a824f035409380ab1e220fda093c5f1177900de2f980370ad2049c37b41918a2e2d1424541898d4e149a0bec7050e7904ce62181331dfe2222065c88301950036333800d0d69032e4628aaf0196039a0b8c00920020bfa0b3c995036625ca0b1c5ed01b1058694c8a410041055631d8768826716b4621894f0b8604cc26e41518a823e52020c52b0081046e2cd849f023505261998353069603642248200827f05c41be41318a82177a077c2150b5603ba079c58f01e5046e287854a820f048402e40ff917220da079c0410f9903be86280d881930bec1dc40b3821e0fc2052c3ef1f5d02262878145076501ce28880f280b70fd410640599eae09d201ec5ad0e5a002462688bd11be461c4e48997080e1cf422a8635154900de28a84be805316645338c1704d205441e8856b15321b8a00ac01500e63d7c136401381b207240598ad70e6d003e11b82390e4a0122001c013007a10cc791803708fa3c94179843b00060bac39b800f016607241a18029008a1c94052868906de046c3f7820310d215dc2ce8eb500b20cfc00b4059906e013c506816f135a47d435c8189045900a6058803708fa3c940148787049a016c009803d0866085402c81c88053093402d8013007a10cc01b847d1e4a08540e480290162005c02cc4b51aa632d469f80590ba900a601e803708fa10ec0018f25001e02cc0e4802905e5016e009803d086600dc23e8f250006072439b82f7001e02cc179843b00b61fdc052868901624ec4615874b05fd016e00182f30276022438c805a811300f401b847d049a1fdc00984331e4a08543c38837141232d467980b080b7000c21d800f05e600f417587ef150a1d240e6403d806e11f400982150006003c05982f308760d0c0d68c05041e206c1d680c91d6a00f4315819505220a1c0448d2912fe27ec41380090e9e442c02d4089891a016e7de813a807b10ec00182f3001e21cc01e8829027500f621d800306860bcc059820f035a00dc23e881b01923ad439b803d23ea05bc04b8a07086e0fac7928787058220fc37b865f02fa15a202cc3290e2500f6439853524ba0cac03540379d6e004c179843b00061f040e4873705ee003c05980e5087200dc792803d02de01640448f23042a19d42d98c4d00b632d450f8a0718b6253c28289908113000c00780b305e610ec1a1820f10360a841cd806b13e239b202dca09042a19d4791862f1c4a10a202cc03d02de10ec00781c90e6e0bdc00180130f8204ec1508130807b004c10a843b05e602cc00781c90e6e0bdc00180371e4a19d401e403785d604744318b8501fe1c643928e6d01620664391898b1035004e21d8003068e00dc179843b0006003c059834300b6016409d85ed103621cc0d682eb0e3220a451d8397142a022406b8a490bca040c00984c680b30d0c21d82f30166003c001803700b63c94175873703920164014c0290e3204ea048c5170e9100a617580290fdd01667548f231d6a1e1c50a87ab009e0684069816f00d611a41d68059030e049c3178665078501667918eb50cbe155431783c280533aa475a82eb0e6e2a1404880590b2600a40b7804f0f0e2992014c2eb00d6299450a87dd005102465428bfb0fba1d2202dcf2503921cdc00b805b02de013c75b405b9d6e3c9400b80b1000610ec03682ff001e072409d805b05423c8a02dc05b20da281a02dc839064a18f46b58820806f0bcc21d800305d61cdc00780b303920d0c39280a50d12249c1b78eb90fde4ec410192b310c621a4048859d1e4a3ad401b91e50e96005c077804f812e468201bc72509aa01740d380368007072439b82f7001e02cc179843b0686000c0228ea91d6a013c792847d0b5a18cc0318f2300b604ec38f80ab020e3b1c8ad816f00122b643a581670e91041e05886e905fe2b643a5874902ce4ec411e823f05be4192055c1a1020d016e754834308760bcc0598003009e3c940318f2308fa3ad431982ef0e6e31340728439042a10cc0328ff5062a20946b08c5b0312262402d406592f6310c4bf8cb1134e04fa031c47d008a06b42fb88651c7e018c055909502ae160434a859b2361018e2fb81ad1c7e05840b1404f8276013c423800905fe3aa475a82ef01660bcc001804503921cdc17b843b0686135438f80631c22348c31e8633140e3c8c62d81ad0bee16940328385212a47d420a819280c71c7c26a80450e6e313403182150866022c2d581ad0bee169471f909500ba02c43eb815506ea0672031c4cf0e6e0bdc62685f10162052479181ad1c7e018c0b0c15701510526374909f0c7a19c433789fb1982456c5648d3f08120dfc63a4065835a0654031c161006d013e7548eb501660bcc0018045001e10ec1a1804f0cbe018c315813b0c7a18cc7918165035a17dc47b81490ad1018e09d804f1d52000c00780b303920bcc21d871f09aa)))) (q (q (ReplayFast.packedGroup 6 0x1ab40dc85cb0a82056c17f8009002e1ba45e8819313fa252450389c9020a20e441b873b07f605a202cc0b11e4a1cdc03c80050372023417f806d002e0164374820100ea08542d58087049a01fc25a8cab1b0226e44df8c590cbe271447582f714be174c0e4824301723cb408083cf23ea06040ca859f08c5021e1008075042a023417f806d099e168438b815301b2011c0848921137206740e48087231213ba043c49f093647d48728f2d02424f14043419d85ee097a084c5ab0dd2310c4e289e318c633dc39d82fb05fa14bc23c802080eb023403682ff0a8201d4084824d01b202b401f819d119a26e40788da514b602e40e481ed0eb1067605686e9188632044e28a5f0e76090c27b84bf0c5614ec0ca85c30efe13843fd8d4e832f1ba40c989b9140e36945ea813e8327316c4e288210e7618ac14f41798b42072a0adc76501f605142a08569090e14ec0ca851702b6098450a9263165904062088873035a0d945088a5502022984236415390e647e40d689f90a9e154c0ca82dd0ded02363b280fb00d6073450a834d0a6a054c0ca405981c61c6402c91f50a761dfc04641098a8221cc0d68e790bda1b842cf8599032a47d403584f880f33c9400286ad03723adc6268737016205bc17c8097131226e450381610212093403c82150b5612d425881bb02f20bfc03680170dd231d40be89e10546092c4bd889721aa2ab20bcc2150b563adc39b8097131206e4084824d016212d494c867f096205e20bac8730e320bac0ba417983721d9439b8109049a21cc75b8097140e258c49082f901621ab43e0817910721e1c3d288290e92080428a8bf90ece072406c8bfd034614620bcc8730806012c0e482010e320bac1b18175833200d20b4c557117101e62a085cb03721cdc0b781091d6e0edc17c86ad02d207247ca80d9015a027c252875300da18ac03c4169812e281c49082f90806013c7e08e2715f1058675b8097140e25241db82f9189a0ccc0df858d07e6363c082844518e21e944bc41099d6e0edc17c80b100ea042410a82ff00da16ac37483a90b5227ec056882703f20362084c8730e2e16843b28035073206942a982e9032a1b8a03ac8730a823de403a853b0efd01e62a080f5097e3d4428b85e701ba4bd406d407590e615047bc839905d2065202cc2eb01c621cc8fa81750efe06ac1958192806b1d940ed4005837200147a98eb70e6e3c9479180b102de18f401a8333072a014c67782ff0012005c4fe86e9198226cc08b89c907d6197c52f873b048613dc1d1821d097d00d67918eb70c7a08040588439006a0bfc03680171a1233044fd89fd13ea25fc69f89c9187a3bfc52f90fd1bda0a943388aef00b20bdc76a40359e463adc31e816f189a00d45048a07141a25fc62d8673135a342441283ad078e091a01ac16f0eca10e47918eb70c7a02c487e808903920bdc71281bf00f200d410a80750212346a03cc5ad0cca20dc15687870e9213dc0d78611033a01e201ac145006a0f448fa815b0a1e1eb41014035806a0582044d0fd08720c8c12285ad0cca05a441d82ad134a2e2c5774035806a0b8c2f940059d6e1cdc7928f230c7a0014199839500a62064004801701b2330408b83eb073e478c21940059e463adc31e80b10e6e06e421c81970712001417f806d002e1ba46848cc1136627ec4fe89f5139230f439e873b21fa37b415284f70cbe19c45778aaf090e12fc17b896d0242089476a805d0a421402002c2eb1e463adc31e80b1189a1c643b2815503920bdc0028089042a10cc03a8aab106e04261f58787039900163e081091412281c4bf8c2900090426332863d106e04243c38179134d02263b28161075a47d4584808903a215143814161828a00d440985290be60cfc03587ad133905563b282eb1e463adc31e8c4d0e32005410a84330b56074c5048a0d155625fc65a89ad05f60bf4811815502c1074e1918389087207bc084820b1349065e1758f231d6e18f4058873703721c640b7835f05f20edc04b890513f627f425289211312269c50381d11392029c0568e2321fa03641bc8eb9047207b454181c9032e092417f80170dd237bc81e8ed503a5092679187650212197c21985e706763364608836c848f1f043968a8b0a5a14c435885c10cbe16b401a42458eca07ba104cc430c6633dc00241ef882205140e683ab0f0e1d1c1048836839b05149e1874b0e92056c04882670a2a0f440f740158eca062c2088231039a4c2c4f8801523e908fe11881cd261647d428884c5093a122a11bc363082208c48728f5f143907362089011039900d60a284870a2a00d209fd03d1bda04fc52d403180621102041c411202248ac1d18de1010611ba119c79f219222ba118c9ed09fa343203dcea900f50216754808480173aa400540639d52018a117cea90b01014e754805280573aa401541eb9d5207aa116cea9086108ae75483c2844f3aa429c42259d5229f2111cea9070d087e7548384843b3aa472742179d520bb2108cea9056d083e75483e6841b3aa41f441f790e607da105c62f02d1082632f8486840717cc24341fd884e45547f041f98c5627e20fbd2c506ee167c91d41db90e628543f587ed0b32076a0f7cbe70ded07860d5819283b70b8c37b41678b5a059a0eccf1d0719073e7548f251e463ad4219828304290736132922a838f) (q (ReplayFast.packedGroup 6 0xedc02887a5045501266218cc300fd00562088765039a336450a400f800a000c00787371e4a052439b800500060d0c43981c701b20d5410082eb033206e438c817501c60054024855f052e02b406b86f700ba00c42cc8195133100562d085e9180a01c40e1870114e5003e00280030e6e3c940dc805301b20d541a982010666003c02c8015015a00c202ccf230372014c0078eb70c5e1cdc06c835f0d3227ea007c0050686000c39b80d906aa08041a9833305d6021c38c8f231d6e02140b7863d016e07440078241040e01242f980710bce037406d86f70a2200f2029c1b901623c9439b8eb7000a000c02c804d06660e54029806a809b03947918eb7064610e4808816f009a3d3404b8213080a101c503835921fa22bc49540599e463c9475b83430c7a016419980530012005c3dc8cc080b33c94808809302de0164026409381aa4044049816e810f08145a64085882208fa03cc7990dd23b546808251110d01c626084c317fa4c2a028c097140e269c79a901700a101664da82eb0e3203542f985e71d1a2ff42b884c50ac61fbc3bf811f01410016002811d05fe02c43748eb700b20e5439b81c10b6a11f2036c6e90b6901660028737037201b402c82150392021423e85b3023a0bfc0e080b113c6248403880d905ce067412684f1040101c6058811d05fe11f403c824d164e01c4100408588fa3adc791862f023a002417f81c101621ba405a4079835a218c2d085f713f247e45ee8e9f0d26286c4c5915680e304dc40d406d8872001439b811d08fa0c8c01580590b5a3adc10a81c105fe00240b78097076e18cc4c489a7188e209c06c89fb13ea13ec036897f11be24f432f8f231a521ba43098a871c3a11ec2688ca90d6501b627d8365035a296450d4059868e001201ec4c11c7900a648b831d0e6d001602c8005037200f475b87371e4a00a4199839500d61d9403682150cea16cc319814f179a1e1c4fa8749127a4892036c7651c1202c46268eb701ae16b45e683f913f607244bf806d00e21a9c2f68ff5015a0362038ce09142a1bdc87c87491ea2144c5c7406d8eca38240c4406b8162313475b82ff0012005c3748bd113fa27d44e48c3d14be04a439d8bcf1bda40f415284ff0c0e22cc064860c805302c47928737189a3adc01e838900b200140dc8029042a19d42d9863300d2093425a92990aba26244c68491129e300430884f70a361c3c17f81330eca057450a874880d33adc3198f25042a19d443987370e2e01a406c80ad19ee00c44bd8765006a24f460281a509ba042c03840698e2e168410a85b310e602c4792873713f247e40d6806d00d210540bf807105fe002400b8ab70dd21fac74f806a80e3105438b876527860794381849f093605aa034d1f913f217dc38b85a1042a16cc792867510e602c401a858905fe002400b817b0ade1ba43bf8e9f09da05342468069140e20fc1f5806b851e0e9c1b2824303920bdc0be40699d6e18cc6218c5b085e171c1888826808f16fc41b4029800a21cc0588f250e6e3adc01e80590d5a06e43e08047049a18cc03880d9015a3fd44bd8981130a307c49e889512ce235401887651c1200a406b815d034a08ec20a80790dc60804042803f01e202e40c3810b023213747aa805d0cf213dc29f808707ae12ac245812280633adc7fa897b182616b40588c4d05fe002400b86e912c2278439d83c707920bec2664029927a16b44398c4d1d6e1d9401a806b142a1c642a68031005201a43a4820107a248ac27b85131f4607247aa802502be0bdc05f4071838a040421782ff0eca3824066841500e104064dc8921038a404403681c904022fe46d283eb05fe01c43b28e090199015e38b85a10bee05e437d804506d215c42d2825b00ba06a402b40f781ba1092043c767007e07cc110871080ff310c0c78ff480f310540d288730b3e2aa48fa806908da439417a40718d22069443985ed01a639e437081870b3e0534117406b942a21cc37b806b05c607843bf81f6808f021c38b887300f201c407b80470d5201fc8fa845b03cd03de03c85e90e2e168443984f30b4a130c11786f705c6078203fc87323f206b42fe80d680e301e42f4887301c60bac37a822f0356078c0f0403d800a1ab439b8f25016205bc0b0816f1d6e1cdc04b898901623c9401e8059000a01c4126807f21ba085203fc1a510e63adc04b892105f202c4792869101ee17b473c80d300fe1b842cf82eb020608ba038c1a510e605bc75b8737012e24841db82f9016201c404382150c66311c06c89f923f205e40428183030a080473b81c906ca1a0c2368157041d021e0d288730b421a442f486e4807b001435687371e4a02c40b781610372001402c8737010e093475b8097131224841db82f901623c9431990dd042a03dc03f8719007901fe100807f1cee34f40e440f79d6e285c06c40879d6e0edc17c80b11e4a1ab438b863302c200f601a82ff0012005c01e86e90c1901e62f485a110e641e436e81ab01ae1dfc171839880db21cc07191f500ed016600281b900f20e2475b8c4d0e6e3c940588059066601b410a85ab07f2072403a82ff0012005c3748bd113f627f44fa83a9139230f417d8a5f174e410441c838f04860fac13783a30756048410640758eca051407d8e0901ee06c437b406d9d6e01641ca833301623c9439b8079000a) (ReplayFast.packedGroup 6 0x3fa040ceb7037e3c943c78c4d0b5a18cc03f86790cf602045048a07122e248c69f88df18b626546f98229214e032c27a8b8681031e3c86588b3155e015c4fd897f1a7e3bfc086407f9d6e18cc2d681bf1e4a1e3c62688370456011c5048a07078e1d7c48b88df114e13d45c38166809f3c9400282ef01621e3c00b87371d6e0d440b78097009e281c0e48837107206dc1b1865f07d6036450e80ad00c2027c3158633077a01f628b84be80f7272c5048d3f0f1e12d40928711017207b40fa8a11039101163b6818a8047085475b863d000a3c9417787370046133c09a4029815a18f441284a513f61fec4bf8b2e802f3c8c0028f2505de1cdc75b80b10f1e00a4002801706a23d4c1008f2505de02c43c782171e461cdc75b804501b218f4056807b06460bdc0fa82f5094a1a741d683eb08da11ac6f0818c80f702b47918eb70c7a0bbc792878f042e10e40e4807b01060eb4252407b8c7a1fe43fd8b2f12f6310c61e8c1f134e43f441c870d17120df2022c5cb000a005c1a882ef01620804792878f1e461cdc6268eb7087203940e29011039207d40f8869d081618f40df80451d02028c33782d106ce2bfa022c1f50f1e01145048a071a7e316c7ab8d4b1f0a08a4375850b00fd01163c790fd008a22cc02b895d00b327ec69f838c802f3c9400282ef01621e3c79187371d6e005c014c2150866186468d80238c7a152200bc213016206e47918f250e6e3adc21c863d002e0364056806102de008c0e4802f185216b4105897a80471cdc0568f231d6e18f4792800505de02c43c78c4d08720bdc0df8029099e3a04011807b0ce227644fd805880533adc39b8f230c7a001405682f7094a0f1c0df8f2505de02c43c78c4d00fa1d7c1148d65198227ec338866f081225fc69f8029111e2cbc77f887f12be11fc564871280ff18f43c7807d0ebe161402f407d8f1e228c55688a7008a25545048d3f012a05da030c2f9094d005e7918eb70c7a084c792800505de02c43c78737189a10e407281c5037e005c12685871d02017c338875f0ec2268455686bb121a26ac4d289db187a01b200bceb7189a1cdc00282ef1e4a3c8c0dc80b1038a049c00b81c8808b38940304017837e18f4109878f087201144eb8a0706ce432c00b8761078e335c13b8b08808b133c0df863d0f1e316c7c280570452228c4538955008a01845048d3f1be62afc4b981770dd6142a030d0cb21fa2aba022c0450e3e0de4109843900c238942058adb1412282c34e892313b607b419687cd047a02e42bb81dd010204aa03dc2ef049a3c8c2c38c4d1d6e28245038a0b1246316c4ed807b1c5a3e14221836715b50166865805880f7389c70740599f0a0162038c5e900e2177a031c37900c501de2f48071026101d65a0802a80db09e408a87cc80d72abc16580f280d3105c4b740598452015c09c801680af3e1411485cd1559014e1a680f50ded00ee1bc81ad02ca1db4748819507a200ea024c379035a0122028c67f080e20ea024c71f022602a201ac3631aa200ac20e823110564842017c41104624c2c2948511098a00f42fa40258136105c6f5882b10a6484456c81a101a61c745f3818714f63d442d185a700f604642c5805c802f2ab456d807d0f99005620e83791d19003e08390e48013177439b4005800a000c007847d023a1cdc015801510c2005c75b80b106660bfc004816f06a61ba406c8f9d042a16cc99189f517a1005e00a800f000a137c0014015801e047439b847d002a3adc0588395038201b417f4015800a000c007886306860972007c00500060d0c00a8737001e03641aa835304020ccc1758873037205d40718719058621cc3bf822703562ff40a08472801f003c10a80b11e4a1cdc75b8015000a000c191834301ca005c1a58333040206e402b824d096a16ac65b802505fe00243748bd113f627d465a8d3f075230f40b68c7505f608d481e40258b56093465b84b506461d9401a8989140e05b486e85d300ea02e40b78d8f0f0e1e9419e8091005e08140124035989a3adc3e08097041201d40b74017801e08540028015037200d42d580b1049a12d479287371d6e012417f8009002e1ba44648c59009726e418689f6809316ac25a800500060d0c0248873035a295410087370eca01444c48a071e66174c86e865f01720234341816f013a012c41c87870e92145437b8bfd030d01466268eb70f82025c104808d02dd00d60028003068600540dc800f042a02c439b8eb713f218ac2d5805102de0edc01a82ff00121ba40d940358e2e47e48cc803480a300540dc800f00d2054a024c87305d60014001881b00ee06b45fe81410e3206e200ac00f000a000c75b87371e4a02c47918215002a03641aa835304020ccc0dc80ad0c7a3484269897b02de30f40aa8dcf05fd00560078eb7002a0ccc1ca81ce802b06e40078433042a3c8c0588f250e6e00140018015049a01247a9805105fe005c274405182de3adc00280030c7a4a646168088809302c4791804905fe005c2294049896a10e40728f231d6e16ac31e8a9102aa172465b8315015e05bc2038405086900560dc800f08663c8c0588f250e6e3adc002800300a23d4c0b7863d002a0bfc00b8621061a045a00ac63d0f8200540448049140d0146267843901ca10cc7918f251d6e1f0434481ed0c7a224c17f815502de))) (q (q (ReplayFast.packedGroup 6 0xef417f83b70dd216b4006c6330365002e058801108fa00141778737189a3adc21c8f230c5e16b400a8389001a002c10a8433146a001c4bd8065127a2fdc0148ca50aa20722003c433042a16b475b8f230c5e3134811819b22fe3bfc0039209141e26244d3852503d211e48af82fb0041001e3af876100aa255c24b800714822cec00e400d8e6e3adc0028038801700442e58015082e11f42d68eb71e4618bc00281b901620bbc39b8c4d0016080400680d919ea25ec4c08c4312fe307c4ed89a713f619dc6fb80570ea6256c1b5809b1056214c56c815d155e0b2c0f981d8801b00141778011082e11f475b8f230c5e1cdc0e29011028e005c006824d018233c4415885324221e1c56c880d01a61d4c2f385a7099500360ff8cf10bb5002e00a801108fa16b475b8f230c5e001405882ef0e6e084c01a81c905ee002c06c8013130600a467a86ed078e25ec621887f03ae2f644d380bb11da003433b80e7115d002e75b80050e6e0054008803503920bdc0df8213082e11f4791862f03720bbc1bc801f049a00b4012800b075a1d7c58484f50b6900b63a9876b1d2237dc8fa81a713fa11a44ed82c51a2d007e20b80ab15b201ba00ac01108fa16b475b8f230c5e001405882ef0e6e31340b7835f05f2025c1db890500c23b1c4fd89f5037e26244d389d70052029c37586e90dda25fc49a82db01b2023c44182151206005410081d5003e4e0c1b3810f0285005662680b10dda1bac44588f111063adc39b809713ae3c8c00282ef04260054016887f039209dc13987cf235215fc56a4039877a0bfc0e08446802f37ac01c93388023001479282ef0e6e313475b80b10f1e004410a85ab007e05bc00b89cb011619d43198a0705fe011c115894f0ea61d7c3b083c90c2201fc45184f7039225ac92182f70a9a265428140178e6e00141778f25002200fc0b782150b5602c43c7813b002e3adc21c8051049a12d40de8d8d0cfe01141de82ff1b9201ac67c89b915de27141528a5e808b085412682ef0b56363433f81bd096a1e3c6268eb7001e080401d805303920bdc0fa81f10e222abc4dc8c5b00ad00ee29a8058801f093417782150b56363432f8eb7007601140c0819500b2003c02e81c90356056490540598ed6143c07d813c80a31cdc00282ef1e4a004401f821501621e3c09d80171d6e10e42678059077a0bfc03581c9008201441008bb5106e20e409f867f15de34fc16589d902e101ae05886e9042a16ac6268eb705ee06fc4f183a922b630ac50389fb0c8a19fc33e82331f0a228a020c2ff000a3adc1de84cf042a16ac17780b10f1e1ab439b8c4d0872072419b80d9021232dc4c489d7140e03bc41c8aef0ef60a943e5822d14be0f241e389c712fe010202cc4cf0e6e00141778f25002200fc0b782150b5602c43c7813b002e1ab46268eb7009e0804021805303920bdc0fa81f1037e351c34e86ed081601644ec89fb14120b4402b8bb500d501664918d3f21d603143884053a3ea003c1308f2c808714d40214051800a0bbc05882010e6e3c94008803f02de08543c78017189a3adc5048a0712fe245c69f8c5b1eae364c7c285cd0452142c45389550192125c18d8c63075a03640d680c6809f01140ca804323ea01740908a4f00a5010e3b5811a807f08540588c4d1d6e0be404b83b7140e01447d08bb501d227ec48b83a906361bac37680a704e90046792800505de02c43c7813b002e1cdc0278043040200441268059007e3adc2d68f250f1e313417b81f503e206fc6a3869d0dd61bb4205806d0cf22abc13a8057014e42f2036ceb70c663c943c78c4d106e08ac0238a09078e1d7c69f88a309ce22ba01fc24d07123c9475b84390392404403f80d90cf219ec056803f1fea25ec4c08c3d112a20e479f8aee80b30e2400282ef0f1e3adc21c854100920ef40cb82fe8023001417780b10086080402783890b963c943c7813b002e1cdc75b8439099e01b43198059039200441de82ff008e330458e8b610cf62bbc69f910080b316b4792878f189a3adc17b81f503e206fc6a3869d0dd61bb420580850cf2223c557895f00b2015a042ceb70c6616b4792878f189a20dc115804714120f1c3af850b114e25540bb4011800a3c9417780b10f1e01fc32f85e90d4e17842ef827d0312130413389d101b603f40a5801080ff3adc3198f25106e08ac50383ad129e1dcc915406d87120014177878f1d6e10e42a08049077a0bfc3748b1d032626e450392e3027d0126040804901be162a024c081079e38d2021c04f0712172c792800505de02c43c7813b002e1ab439b8eb70872012406c80ad00860ef417f86e9133e2c742a081931372281c41b8839027e432c20588b88087036405682131e4a1e3c3568c4d1d6e10e402280810b5a18cc021824d0b8625ec4c0898512fe30f460f89db11aa27ec41b8839110a173402b865f0cf6238c4868aaf033e01b415482cd0e21010e2d680ad04263c943c786ad189a3adc21c84cf0106072417b81bf00fe19e433d8085115222cc55788e71142015c0cf804313f627d446780bf017603b2042c1fb08121a72041c71f04621044271849b261502062a0845e8093084c02785cb1e4a001417780b10f1e04ec00b86ad0e6e3adc07281b7009207140e4824d0102150401d83bd05fe1ba458e8193124226e45038e411f82) (ReplayFast.packedGroup 6 0x3adc3198007042a1cdc002800106662f344fd897f19ee280444c89f5126a32d42d980b105de0e54626832305f2018405980a50b6a029c37586ed011e2b144418293118a3d8a005c00308fa001c10a85b301621cdc00282ff038200ac1b0821e80133adc3c8814304ea2404088821b1f51001e000833300061cdc004868f000e0d4c7ca80d8800f00140008eb700061cdc199847d179a27f44e489db01620bbc1ca8c4d000e0ef417f81c1005608b404f8789149612a40df816f04a2029c21640078006002434780011d6e1cdc199847d179a27ec69f891701620e54003816f240a1e1c56c904501ba07b438687110ff212ac67581630bc5001e00486ad000a000475b80030e6e0ccc23e8bcd140222644fa893513f6245c31980b105de0e5462682f91d96018405985b519d6029c37680d9011e112447280070401002600280011d6e000c39b833308fa2f344fe89db13f625fc05882ef04223c8c51c8c29077a0bfc11180d9277e06d4100400785aa05ca001c00500023adc626873706660e5417780b11e4a1e3c0038003042a0024792800505de02c43c7800106661cdc6268eb70032002c4fd89fd13ea25fc4ed8c3d1722417c41c8bb5087a22bc2c788a30c8e3d92001c737000200240a4800280133c94058813b00021cdc00186ad02c205bc00482151e4a001417780b10f1e3adc000839506661cdc626800b13f627d448b8d3f187a364c5c8905f176a22cc06483a906361bb4053888680173adc0008333016200141778f25003208543c783950e6e313486c822900ae229c0058a09122e34fc6c980c907521bb4571400b9722417c5da8aae80133adc0008395066600244fd89f5140225fc48b8d3f187a2264082800500020bbc3c7883706662e442e583231d6e0e5439b8c4d0032002c31985ad110a2abc459800d155a0efc05787f9019211dc2e3400d916625743af84a320160bc41c6400b8b961ab40a888b901b21e8c3fc8cea80133adc000839506661cdc002882319de2f341de862b0a8201f42a08081006e03e434081df14d5000e00280011e4a3adc626873706660e5417780b10f1e000c003c1c9073e0fe41ce85bd21cd000e0028f2505de02c43c78f231d6e00041ca83330e6e073c40c863d01b233bc873822b13fa0fac32f89db23c63dac22182d504010006000800b0006001439b8eb70162001c23e8b4100ea0ef417f816f0dd20edc00482150b660032004c00b0006000481f8007827602c4000800b000a0bbc39b8eb71e4a001c06c80090402004410a85ab0026093430d84b5002a05bc00783bd05fe3724025914e802b32dc3c782f9012e31644c489b9140e1bac3768e2f1f4202f2009c00701b21cdc000800b001208040088215016200141778f250f1e04ec0018323099e004c0b78041009e19d403f4013816208542d58cb70f1e313475b82f9012e134c4c48a070c8a232c41c80e9156627ec4a9897f0752368463140118016001c004820101b202c400282ef1e4a1e3c09d800100060d0c39b8c4d1d6e00441268013082203dc11889ed1fe228742a6868d098a02e40f684750bbe02b400a863300623fd44cf84a30e5a08dc4bd89850ec2042c0968c1f127a3d5404c812f0e1a1bb45264015898a1a3402480730a22009a009c13b016200141778f250f1e002c00380090402004412680d900021ab400183430e6e3adc0b78097076e258c4eb8a07015a20e47d083eb080e28745a782ef1e4a1e3c41b85cb1d6e22e464184b3065e135c3a983bd091a0642008c00b0006000439b8eb7010601dc0b78633076e08ac32f8070800f0014792813b01620004005800305de3adc0d68011049a001c10a801304020d4403d80c7075a47d401d83bd05fe4d0c4114013816200441268007042a12d400282ef01ca3c943c7800b00060c8c39b8c4d1d6e10e41098359125a24cc2d58057196e36344fd89f50cfe34fc61e909300cd001e00280010016000c0db8006802300040d680b1000a0bbc792878f0276002c0018eb70bee0cdc10083512022031c10a83ad23ea053c000859b016200141778f250f1e04ec0058eb70a6a010c36f83bd05fe197c6ee82191125001e808835080033c8c002800b05de1cdc6268eb7087202c4000847d0c5e004410a8433146a001c4bd8c4300ca32c44d3902701d61ad2003c2150b663c8c75b8007012e3b1c4c489a705b500460058003000226ec7918eb708fa18bc00580030e6e03640048c29040225fc01a89fb06bd00060588f23000a0bbc792813b0f1e000410a84330046346a000cf231d6e18f400282ef1e4a1e3c00580030e6e10e400a8011002605bc1268097076e00042c38e8113ae281c07090e6802b3c8c75b863d009a19942d680d9154220da009cf231d6e18f400282ef1e4a1e3c005800306861cdc626801102de0d441af82f9012e0edc09389fb13fa269c50390e701b225fc4e48b891f4243f41f58ab31dfe22cc50e896d007a01e428b82fe8023002c0019011001200bc100400b8162004423e800505de1cdc75b800b002608542d9801700ea072417b801505fe278c7b889b90402006c12680630c660bdc10a80d919ee030c4bd8bd919620f2c4f04017802211f4058800b002608542d980050e6e3adc0b783b7002a0ef417f86e900190056008889d0015004e23e80050e6e3adc03483e502de)) (q (ReplayFast.packedGroup 3 0xd0c000834b04020ccc1a980d9001e05bc17c872d016200141778eb7072a11f42da8bcd0c661bac37689fb13ea25fc48b89350166002477f8eb700020ccc00282ef012e275c86786ed0dd63134440887f076a228c3af803300be15e413a400985f21e4c3c880091e2a09d2007c001000a109c0fe833b03d6034456c400d8016001c10a80b1000a0bbc75b8001072a0ccc001873708fa2f3431989fb13fa28044bf8d3f13b6226467b80d9001a05bc213800f0f0e2b646c990cf02ba0344008833b0b6a12941b486ed0a16080416a858e8023364c3fc82fb05fa399438584b904e9003e000800517de07aa006c00308fa) (ReplayFast.packedGroup 2 0x27620240028001000611f439b800708763adc6268333072a0bbc05881c905ee2f3431985b513f627f450080cf16121bac376892313b622640538881110623b400486ed001a075c28f800b201500368d990cf00171e4402d40098ebe1d84285400780061cdc003800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h64 h115 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z3879,Z924,Z924⟩,Z1546,(R Z2273 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3318,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,(R Z3973 u60 60),Z1079,Z1079⟩,(R u1 Z1656 1),Z2404⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4058,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨(R u71 Z729 71),Z3712,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1422,Z4138,Z1422,Z1422⟩,Z2022,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u52 52),Z3908,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1570,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3353,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z3999,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u106 106),Z2425⟩,⟨⟨Z616,Z3574,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4075,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1905,Z2690⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,⟨Z1468,(R Z4154 u115 115),Z1468,Z1468⟩,Z2054,Z2821⟩⟩,⟨⟨⟨Z162,Z3245,Z162,Z162⟩,⟨Z1003,Z3931,Z1003,Z1003⟩,Z1595,Z2343⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4024,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2464⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4094,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3792,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,(R (R (R u42 Z2138 42) u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3298,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z3952,Z1039,Z1039⟩,Z1627,Z2383⟩,⟨⟨Z522,Z3469,Z522,Z522⟩,⟨Z1196,(R Z4041 u50 50),Z1196,Z1196⟩,Z1828,Z2484⟩,⟨⟨(R u7 Z691 7),Z3652,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1405,Z4111,Z1405,Z1405⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨Z884,Z3833,Z884,Z884⟩,Z1523,(R (R Z2219 u105 105) u123 123),Z2896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2981 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3883,Z935,Z935⟩,Z1552,Z2280⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3979,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z579,Z3531,Z579,Z579⟩,⟨Z1237,Z4062,Z1237,Z1237⟩,Z1881,Z2610⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,⟨Z1428,Z4142,Z1428,Z1428⟩,Z2033,Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z3914,Z984,Z984⟩,Z1575,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u7 Z1127 7),(R Z4003 u115 115),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1745 u106 106),Z2433⟩,⟨⟨Z625,Z3579,Z625,Z625⟩,⟨Z1330,Z4080,Z1330,Z1330⟩,(R u6 Z1918 6),(R Z2696 u115 115)⟩,⟨⟨Z778,Z3760,Z778,Z778⟩,⟨(R (R Z1479 u89 89) u125 125),Z4158,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2062,Z2834⟩⟩,⟨⟨⟨Z189,(R (R Z3258 u123 123) u125 125),Z189,Z189⟩,⟨Z1009,Z3936,Z1009,Z1009⟩,(R Z1613 u64 64),Z2357⟩,⟨⟨Z495,Z3427,Z495,Z495⟩,⟨Z1168,Z4028,Z1168,Z1168⟩,(R Z1796 u115 115),Z2469⟩,⟨⟨(R u70 Z664 70),Z3615,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,Z4098,Z1378,Z1378⟩,(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3806,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3305,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z3959,Z1048,Z1048⟩,Z1634,Z2387⟩,⟨⟨Z530,Z3477,Z530,Z530⟩,⟨Z1204,(R Z4045 u60 60),Z1204,Z1204⟩,Z1839,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z700 7),Z3658,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1409,(R Z4125 u50 50),Z1409,Z1409⟩,(R u71 Z1997 71),Z2783⟩,⟨⟨Z896,Z3840,Z896,Z896⟩,Z1533,Z2254,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 Z3091 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z950 u115 115),Z3896,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1561,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1695 42),Z2415⟩,⟨⟨Z599,Z3559,Z599,Z599⟩,⟨Z1275,Z4067,Z1275,Z1275⟩,Z1889,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z749,Z3724,Z749,Z749⟩,⟨(R Z1450 u61 61),Z4146,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2039,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z3921,Z992,Z992⟩,Z1581,Z2333⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4015,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3585,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1348 u59 59),Z4085,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),Z2704⟩,⟨⟨Z787,Z3765,Z787,Z787⟩,⟨Z1485,(R Z4162 u60 60),Z1485,Z1485⟩,(R u57 (R u42 Z2074 42) 57),Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3262 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z3943,Z1022,Z1022⟩,Z1617,Z2365⟩,⟨⟨Z506,Z3436,Z506,Z506⟩,⟨Z1176,Z4032,Z1176,Z1176⟩,Z1800,Z2474⟩,⟨⟨(R u70 Z673 70),Z3632,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1386,Z4103,Z1386,Z1386⟩,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1510,(R (R Z2193 u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3309,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z3964,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2392⟩,⟨⟨(R Z551 u44 44),Z3495,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1213,Z4049,Z1213,Z1213⟩,Z1849,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z706 7),Z3670,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1414,(R Z4129 u60 60),Z1414,Z1414⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨Z903,Z3866,Z903,Z903⟩,Z1537,Z2258,Z2909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3095,Z35,Z35⟩,⟨Z956,Z3904,Z956,Z956⟩,Z1565,Z2304⟩,⟨⟨Z391,Z3339,Z391,Z391⟩,⟨Z1110,Z3991,Z1110,Z1110⟩,Z1720,Z2420⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,⟨(R Z1291 u58 58),(R Z4071 u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,⟨(R Z1454 u61 61),(R (R Z4150 u50 50) u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2045,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z3926 u50 50),Z999,Z999⟩,Z1587,Z2339⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4019,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3593,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4089,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2713⟩,⟨⟨(R u1 Z795 1),Z3786,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1490,(R Z4166 u60 60),Z1490,Z1490⟩,(R u57 Z2081 57),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3294,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1623,(R Z2378 u106 106)⟩,⟨⟨Z513,Z3443,Z513,Z513⟩,⟨Z1187,Z4036,Z1187,Z1187⟩,(R (R Z1823 u44 44) u52 52),Z2479⟩,⟨⟨(R u70 Z679 70),Z3642,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1400 u60 60),(R Z4107 u115 115),(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u7 Z1974 7),Z2757⟩,⟨⟨Z872,Z3828,Z872,Z872⟩,Z1516,Z2203,Z2891⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3314,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z3968 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z562,Z3510,Z562,Z562⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1857,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z721 71),Z3696,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1418,(R Z4133 u50 50),Z1418,Z1418⟩,Z2014,Z2796⟩,⟨⟨Z913,Z3875,Z913,Z913⟩,Z1541,Z2268,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3880,Z925,Z925⟩,Z1547,(R Z2275 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3319,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),(R Z3974 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2406⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,⟨(R u57 Z1232 57),Z4059,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1875 u5 5),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3713,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1423,Z4139,Z1423,Z1423⟩,Z2023,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u52 52),Z3910,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1571,(R Z2324 u105 105)⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u7 Z1122 7),Z4000,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,Z2427⟩,⟨⟨Z618,Z3575,Z618,Z618⟩,⟨Z1322,Z4076,Z1322,Z1322⟩,(R u6 Z1909 6),Z2691⟩,⟨⟨Z772,Z3757,Z772,Z772⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R Z4155 u60 60) u115 115),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2059,Z2823⟩⟩,⟨⟨⟨Z164,Z3246,Z164,Z164⟩,⟨Z1004,Z3932,Z1004,Z1004⟩,(R Z1609 u64 64),Z2345⟩,⟨⟨Z484,Z3422,Z484,Z484⟩,⟨Z1158,(R Z4025 u50 50),Z1158,Z1158⟩,Z1777,Z2465⟩,⟨⟨(R u6 Z653 6),Z3610,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,(R Z4095 u50 50),Z1375,Z1375⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u1 Z809 1),Z3801,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1496,(R (R (R u42 Z2140 42) u44 44) u58 58),Z2862⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3299,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z3953,Z1041,Z1041⟩,Z1629,Z2384⟩,⟨⟨Z526,Z3470,Z526,Z526⟩,⟨Z1198,(R Z4042 u115 115),Z1198,Z1198⟩,Z1830,Z2485⟩,⟨⟨(R u7 Z694 7),Z3653,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1406,Z4112,Z1406,Z1406⟩,(R u71 Z1991 71),(R Z2776 u50 50)⟩,⟨⟨Z886,Z3835,Z886,Z886⟩,Z1529,(R (R Z2220 u105 105) u123 123),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R Z2998 u106 106) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u115 115),Z3884,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1553,Z2285⟩,⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z3980,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨Z1269,Z4063,Z1269,Z1269⟩,Z1883,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z743,Z3719,Z743,Z743⟩,⟨Z1429,Z4143,Z1429,Z1429⟩,Z2034,Z2808⟩⟩,⟨⟨⟨Z88,(R u122 Z3196 122),Z88,Z88⟩,⟨Z986,Z3916,Z986,Z986⟩,Z1576,Z2329⟩,⟨⟨(R u42 Z434 42),Z3378,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2434⟩,⟨⟨(R Z627 u69 69),Z3581,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4082,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1920 6),(R Z2698 u115 115)⟩,⟨⟨Z781,Z3761,Z781,Z781⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4159 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 (R u42 Z2067 42) 57),Z2835⟩⟩,⟨⟨⟨Z190,(R (R Z3259 u123 123) u125 125),Z190,Z190⟩,⟨Z1013,Z3938,Z1013,Z1013⟩,Z1614,Z2358⟩,⟨⟨Z496,Z3432,Z496,Z496⟩,⟨Z1170,(R Z4029 u60 60),Z1170,Z1170⟩,(R Z1797 u115 115),Z2470⟩,⟨⟨(R u70 Z667 70),Z3616,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1380,(R Z4099 u60 60),Z1380,Z1380⟩,Z1952,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,Z2170,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3306,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2388⟩,⟨⟨Z533,Z3479,Z533,Z533⟩,⟨Z1207,Z4046,Z1207,Z1207⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3661,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1410,(R Z4126 u115 115),Z1410,Z1410⟩,(R u71 Z1999 71),Z2785⟩,⟨⟨Z897,Z3841,Z897,Z897⟩,Z1534,Z2255,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 Z3092 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3897,Z951,Z951⟩,Z1562,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3333,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u42 Z1698 42),Z2416⟩,⟨⟨(R Z601 u5 5),Z3563,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z4068,Z1280,Z1280⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨(R Z1451 u61 61),(R (R Z4147 u50 50) u115 115),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2040,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z3923,Z994,Z994⟩,Z1584,(R u42 Z2335 42)⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4016,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,(R Z2457 u44 44)⟩,⟨⟨(R u6 Z638 6),Z3586,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z4086,Z1354,Z1354⟩,(R u6 Z1925 6),Z2706⟩,⟨⟨Z789,Z3767,Z789,Z789⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,(R u57 Z2076 57),Z2846⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z3944,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1619,Z2369⟩,⟨⟨Z507,Z3437,Z507,Z507⟩,⟨Z1178,Z4033,Z1178,Z1178⟩,Z1803,Z2475⟩,⟨⟨(R u70 Z674 70),Z3633,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,Z4104,Z1387,Z1387⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨Z847,Z3824,Z847,Z847⟩,Z1511,(R (R Z2194 u44 44) u59 59),Z2887⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3310,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z3965 u50 50),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2393⟩,⟨⟨(R Z552 u44 44),Z3498,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1214,Z4050,Z1214,Z1214⟩,Z1850,(R Z2511 u50 50)⟩,⟨⟨(R u71 Z714 71),Z3675,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1415,Z4130,Z1415,Z1415⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨Z905,Z3868,Z905,Z905⟩,Z1538,Z2259,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3096,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z962,Z3905,Z962,Z962⟩,Z1566,Z2306⟩,⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3995,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,Z2421⟩,⟨⟨Z610,Z3569,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4072,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨Z760,Z3752,Z760,Z760⟩,⟨Z1456,(R Z4151 u50 50),Z1456,Z1456⟩,Z2048,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,(R Z3927 u115 115),Z1000,Z1000⟩,Z1590,(R u42 Z2340 42)⟩,⟨⟨Z477,Z3408,Z477,Z477⟩,⟨(R u71 Z1152 71),Z4020,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3595,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4090,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3787,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,(R u57 Z2083 57),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3295,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨Z516,Z3445,Z516,Z516⟩,⟨Z1189,Z4038,Z1189,Z1189⟩,(R (R Z1824 u44 44) u52 52),Z2480⟩,⟨⟨Z682,Z3644,Z682,Z682⟩,⟨Z1402,Z4108,Z1402,Z1402⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨Z873,Z3829,Z873,Z873⟩,Z1518,Z2205,Z2892⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3315,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z3970,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨Z563,Z3512,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4055,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z723 71),Z3707,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1419,(R Z4134 u115 115),Z1419,Z1419⟩,Z2016,Z2797⟩,⟨⟨Z916,Z3876,Z916,Z916⟩,Z1543,Z2269,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3881,Z926,Z926⟩,Z1549,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3320,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z3976,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2409⟩,⟨⟨Z577,Z3522,Z577,Z577⟩,⟨(R u57 Z1234 57),(R Z4060 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1879,Z2606⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1425,(R Z4140 u50 50),Z1425,Z1425⟩,Z2025,Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3912,Z978,Z978⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u42 Z425 42),Z3373,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1124 7),(R Z4001 u50 50),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1743 u106 106),Z2430⟩,⟨⟨Z619,Z3577,Z619,Z619⟩,⟨Z1327,Z4077,Z1327,Z1327⟩,(R u6 Z1912 6),Z2692⟩,⟨⟨Z775,Z3758,Z775,Z775⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4156 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2060,Z2824⟩⟩,⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨Z1005,(R Z3933 u60 60),Z1005,Z1005⟩,(R Z1610 u64 64),(R u42 Z2346 42)⟩,⟨⟨Z490,Z3424,Z490,Z490⟩,⟨Z1163,(R Z4026 u115 115),Z1163,Z1163⟩,Z1783,Z2467⟩,⟨⟨Z656,Z3613,Z656,Z656⟩,⟨Z1376,(R Z4096 u115 115),Z1376,Z1376⟩,(R u70 Z1949 70),Z2736⟩,⟨⟨(R u1 Z811 1),Z3803,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R (R (R u42 Z2141 42) u44 44) u58 58),Z2863⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3300,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z3954,Z1043,Z1043⟩,Z1630,Z2385⟩,⟨⟨Z527,Z3471,Z527,Z527⟩,⟨Z1200,Z4043,Z1200,Z1200⟩,Z1833,Z2486⟩,⟨⟨(R u7 Z695 7),Z3654,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1407,Z4123,Z1407,Z1407⟩,(R u71 Z1993 71),Z2780⟩,⟨⟨Z892,Z3837,Z892,Z892⟩,Z1530,(R Z2221 u123 123),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3089 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u115 115),Z3885,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1555,Z2287⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z3981,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2413⟩,⟨⟨Z590,Z3546,Z590,Z590⟩,⟨Z1270,Z4064,Z1270,Z1270⟩,Z1884,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z745,Z3721,Z745,Z745⟩,⟨Z1430,(R Z4144 u60 60),Z1430,Z1430⟩,Z2035,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3198,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z3919,Z988,Z988⟩,Z1578,(R u42 Z2330 42)⟩,⟨⟨(R u42 Z437 42),Z3380,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1130 7),(R Z4009 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2435⟩,⟨⟨(R Z628 u69 69),Z3582,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),(R Z4083 u50 50),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨Z784,Z3762,Z784,Z784⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,(R u57 (R u42 Z2070 42) 57),Z2836⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3260 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1015,Z3939,Z1015,Z1015⟩,Z1615,Z2359⟩,⟨⟨Z503,Z3433,Z503,Z503⟩,⟨Z1172,Z4030,Z1172,Z1172⟩,(R Z1798 u115 115),Z2472⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,Z4100,Z1381,Z1381⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2181,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3307,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,Z2389⟩,⟨⟨Z548,Z3488,Z548,Z548⟩,⟨Z1210,Z4047,Z1210,Z1210⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,(R u71 Z2000 71),Z2786⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,Z1535,Z2256,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z3093 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z3901,Z952,Z952⟩,Z1563,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3335,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1704 42),Z2418⟩,⟨⟨(R Z602 u5 5),Z3564,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1281,Z4069,Z1281,Z1281⟩,Z1892,Z2684⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨(R Z1452 u61 61),(R Z4148 u50 50),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2042,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,Z3924,Z996,Z996⟩,Z1585,(R u42 Z2336 42)⟩,⟨⟨(R Z472 u106 106),Z3386,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1146 71),Z4017,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3589,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,(R Z4087 u60 60),Z1356,Z1356⟩,Z1926,Z2707⟩,⟨⟨Z790,Z3769,Z790,Z790⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,(R u57 Z2078 57),Z2847⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3292,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z3945,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,Z2371⟩,⟨⟨Z510,Z3439,Z510,Z510⟩,⟨Z1181,Z4034,Z1181,Z1181⟩,Z1806,Z2476⟩,⟨⟨(R u70 Z676 70),Z3635,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4105,Z1389,Z1389⟩,(R u7 Z1971 7),Z2755⟩,⟨⟨Z856,Z3826,Z856,Z856⟩,Z1512,(R (R Z2195 u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3311,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),(R Z3966 u50 50),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2394⟩,⟨⟨(R Z553 u44 44),Z3501,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1215,Z4051,Z1215,Z1215⟩,Z1851,(R u122 Z2578 122)⟩,⟨⟨(R u71 Z717 71),Z3689,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1416,Z4131,Z1416,Z1416⟩,Z2005,Z2793⟩,⟨⟨Z907,Z3873,Z907,Z907⟩,Z1539,Z2266,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z965,Z3906,Z965,Z965⟩,Z1567,Z2311⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z3996,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2422⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4073,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1902 u69 69),Z2688⟩,⟨⟨Z761,Z3753,Z761,Z761⟩,⟨Z1457,(R Z4152 u50 50),Z1457,Z1457⟩,Z2049,Z2819⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u64 64),Z141,Z141⟩,⟨Z1001,(R Z3928 u115 115),Z1001,Z1001⟩,Z1592,(R u42 Z2341 42)⟩,⟨⟨Z478,Z3410,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4022,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2462⟩,⟨⟨(R u6 Z648 6),Z3596,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4092,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3789,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,(R u42 Z2124 42),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3296,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨Z519,Z3446,Z519,Z519⟩,⟨Z1191,Z4039,Z1191,Z1191⟩,(R (R Z1825 u44 44) u52 52),Z2482⟩,⟨⟨Z686,Z3645,Z686,Z686⟩,⟨Z1403,Z4109,Z1403,Z1403⟩,(R u7 Z1977 7),Z2762⟩,⟨⟨Z875,Z3830,Z875,Z875⟩,Z1519,Z2214,Z2893⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3316,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z3971,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨Z567,Z3515,Z567,Z567⟩,⟨(R u57 Z1226 57),(R Z4056 u50 50),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,Z2583⟩,⟨⟨(R u71 Z726 71),Z3708,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1420,Z4135,Z1420,Z1420⟩,Z2017,Z2800⟩,⟨⟨Z919,Z3877,Z919,Z919⟩,Z1544,(R Z2270 u106 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z3882,Z929,Z929⟩,Z1550,Z2278⟩,⟨⟨Z368,Z3321,Z368,Z368⟩,⟨(R u70 Z1091 70),Z3978,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2410⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4061,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2607⟩,⟨⟨Z735,Z3716,Z735,Z735⟩,⟨Z1427,(R Z4141 u115 115),Z1427,Z1427⟩,Z2028,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3913,Z979,Z979⟩,Z1573,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u42 Z431 42),Z3375,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1126 7),(R Z4002 u50 50),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1744 u106 106),Z2432⟩,⟨⟨Z622,Z3578,Z622,Z622⟩,⟨Z1328,Z4078,Z1328,Z1328⟩,(R u6 Z1915 6),Z2693⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,⟨(R Z1478 u125 125),(R Z4157 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061,Z2829⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨Z1006,(R Z3934 u60 60),Z1006,Z1006⟩,(R Z1611 u64 64),(R u42 Z2348 42)⟩,⟨⟨Z493,Z3425,Z493,Z493⟩,⟨Z1167,Z4027,Z1167,Z1167⟩,(R Z1795 u115 115),Z2468⟩,⟨⟨(R u70 Z661 70),Z3614,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1377,Z4097,Z1377,Z1377⟩,(R u70 Z1950 70),Z2742⟩,⟨⟨Z814,Z3805,Z814,Z814⟩,Z1499,(R (R u42 Z2142 42) u58 58),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3304,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,Z1633,Z2386⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,Z1837,Z2487⟩,⟨⟨(R u7 Z697 7),Z3656,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1408,Z4124,Z1408,Z1408⟩,(R u71 Z1994 71),Z2782⟩,⟨⟨Z895,Z3839,Z895,Z895⟩,Z1532,(R (R Z2222 u105 105) u123 123),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 Z3090 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u115 115),Z3886,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1560,Z2291⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1694,Z2414⟩,⟨⟨Z596,Z3550,Z596,Z596⟩,⟨Z1274,Z4065,Z1274,Z1274⟩,Z1886,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨Z1433,Z4145,Z1433,Z1433⟩,Z2038,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3201 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z3920,Z991,Z991⟩,Z1579,Z2332⟩,⟨⟨(R u42 Z440 42),Z3382,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1139 71),(R Z4010 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2439⟩,⟨⟨Z633,Z3583,Z633,Z633⟩,⟨(R Z1346 u59 59),(R Z4084 u115 115),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨Z786,Z3763,Z786,Z786⟩,⟨Z1482,Z4161,Z1482,Z1482⟩,(R u57 (R u42 Z2072 42) 57),Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3261 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z3941,Z1019,Z1019⟩,Z1616,Z2363⟩,⟨⟨Z504,Z3434,Z504,Z504⟩,⟨Z1174,Z4031,Z1174,Z1174⟩,Z1799,Z2473⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4101,Z1383,Z1383⟩,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3817,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,(R (R Z2191 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3308,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3963,Z1057,Z1057⟩,Z1637,Z2390⟩,⟨⟨(R Z550 u44 44),Z3491,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1212,Z4048,Z1212,Z1212⟩,Z1848,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z704 7),Z3666,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1412,Z4128,Z1412,Z1412⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨Z902,Z3861,Z902,Z902⟩,Z1536,Z2257,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3094 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z3903,Z953,Z953⟩,Z1564,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z386 1),Z3337,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z3989,Z1105,Z1105⟩,(R Z1716 u50 50),Z2419⟩,⟨⟨(R Z604 u5 5),Z3566,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1283,(R Z4070 u50 50),Z1283,Z1283⟩,Z1895,Z2685⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨(R Z1453 u61 61),(R Z4149 u50 50),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2043,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,(R Z3925 u50 50),Z998,Z998⟩,Z1586,Z2337⟩,⟨⟨(R Z473 u106 106),Z3388,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1148 71),Z4018,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3591,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1365,Z4088,Z1365,Z1365⟩,(R u70 Z1935 70),Z2712⟩,⟨⟨Z792,Z3784,Z792,Z792⟩,⟨Z1488,(R Z4165 u60 60),Z1488,Z1488⟩,(R u57 Z2080 57),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3293,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),Z3946,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1621,(R Z2376 u106 106)⟩,⟨⟨Z512,Z3441,Z512,Z512⟩,⟨Z1184,Z4035,Z1184,Z1184⟩,(R (R Z1820 u44 44) u52 52),Z2477⟩,⟨⟨(R u70 Z677 70),Z3641,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,(R Z4106 u50 50),Z1392,Z1392⟩,(R u7 Z1973 7),Z2756⟩,⟨⟨(R Z868 u50 50),Z3827,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1513,(R Z2196 u59 59),Z2890⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3313,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),(R Z3967 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z561,Z3509,Z561,Z561⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,Z2579⟩,⟨⟨(R u71 Z720 71),Z3690,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1417,Z4132,Z1417,Z1417⟩,Z2011,Z2794⟩,⟨⟨Z911,Z3874,Z911,Z911⟩,Z1540,Z2267,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z3907,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1569,Z2317⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3997,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2424⟩,⟨⟨Z613,Z3572,Z613,Z613⟩,⟨(R Z1294 u58 58),(R Z4074 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1904 u69 69),Z2689⟩,⟨⟨Z763,Z3754,Z763,Z763⟩,⟨Z1462,(R Z4153 u115 115),Z1462,Z1462⟩,Z2051,Z2820⟩⟩,⟨⟨⟨Z161,(R (R Z3237 u59 59) u61 61),Z161,Z161⟩,⟨Z1002,Z3930,Z1002,Z1002⟩,Z1593,(R u42 Z2342 42)⟩,⟨⟨Z480,Z3413,Z480,Z480⟩,⟨(R u71 Z1155 71),Z4023,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2463⟩,⟨⟨(R u6 Z650 6),Z3602,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1373 u123 123),Z4093,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3791,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,(R u42 Z2135 42),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3297,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,Z1626,Z2382⟩,⟨⟨Z521,Z3456,Z521,Z521⟩,⟨Z1194,Z4040,Z1194,Z1194⟩,Z1827,Z2483⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1404,(R Z4110 u60 60),Z1404,Z1404⟩,(R u7 Z1978 7),Z2767⟩,⟨⟨Z878,Z3831,Z878,Z878⟩,Z1522,(R (R Z2217 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3317,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z3972,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2401⟩,⟨⟨Z570,Z3517,Z570,Z570⟩,⟨(R u57 Z1229 57),(R Z4057 u115 115),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,(R u122 Z2584 122)⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1421,(R Z4137 u60 60),Z1421,Z1421⟩,Z2019,Z2801⟩,⟨⟨Z921,Z3878,Z921,Z921⟩,Z1545,(R Z2271 u106 106),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
