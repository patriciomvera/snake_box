import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2473495 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 123709890961569)) (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898132676) (lf 13282196226605658701896)) (node (node (lf 963870385950048390) (lf 3309935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855785096552431766) (lf 138552693194836) (lf 855785096552431766) (lf 855785096552431766)) (lf 52232641372183) (lf 132507192090799)) (node (node (lf 14966579351) (lf 15033475168) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 123709890928797) (lf 1153060608667254972))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 101716705222821) (lf 16643981329) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 7181459523)) (node (node (lf 1187977) (lf 3227987) (lf 1187977) (lf 1187977)) (node (lf 106114751766697) (lf 131953610063926) (lf 106114751766697) (lf 106114751766697)) (lf 14966972615) (lf 62129722712165)) (node (node (lf 87421711769747) (lf 3449251) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297269) (lf 16644784248) (lf 136901614297269) (lf 136901614297269)) (lf 48934106603593) (lf 141303419363565)) (node (node (lf 2617548835) (lf 196615) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 69825364418591) (lf 141304358904001))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (node (lf 1053944579064430763) (lf 15301640216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933703852103) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 3195229) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (lf 1080987069898670224) (lf 130307900350637)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (node (lf 11584834534455804051482) (lf 128658296356966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332287234073) (lf 679987)) (node (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 140202699612319) (lf 3187075))) (node (node (node (lf 1286289) (lf 3359035) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 6241755211) (lf 8121098343)) (node (node (lf 30238247673875) (lf 3309923) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 15033172040) (lf 1499191) (lf 1499191)) (lf 12544200349672429617172) (lf 1957999)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 53332555767837) (lf 2089179)) (node (node (lf 30239321546787) (lf 17046683655) (lf 30239321546787) (lf 30239321546787)) (lf 5033730115) (lf 53332555735073) (lf 3227913)))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 1785873) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747289283) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 3375433) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 61030211084331)) (node (node (lf 18143619768329) (lf 3457393) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339772813337) (lf 125358687682646) (lf 31339772813337) (lf 31339772813337)) (lf 12617996333166656798742) (lf 140203907735759)) (node (node (lf 53328528793625) (lf 15436128358) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 139103053717661) (lf 210015244632126))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 828755251310133384) (lf 17046683665) (lf 828755251310133384) (lf 828755251310133384)) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 12886425658) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1712209) (lf 68726792478765)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703145) (lf 126458870415456) (lf 106115288703145) (lf 106115288703145)) (lf 66526963769431) (lf 132507191877809)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 140200551833775) (lf 123710025195727) (lf 141304224751809))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 16643981336) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 56631493189671)) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608782372) (lf 1786048) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5839151171) (lf 132507057823949)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728433) (lf 8265145767599913156766) (lf 3260675))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (lf 6241755205) (lf 8121016361)) (node (node (lf 47832447000599) (lf 3424615) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 16107044936) (lf 30239992635415) (lf 30239992635415)) (lf 121510330671253) (lf 62129856929839)) (node (node (lf 6375596059) (lf 12483338298) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 68725718556701) (lf 1794235)) (node (node (lf 56628540137507) (lf 11274616849) (lf 56628540137507) (lf 56628540137507)) (lf 6644359235) (lf 12986944728738332016672) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782949) (lf 15301640209) (lf 2751782949) (lf 2751782949)) (lf 954875284410613892) (lf 9445746396616225063072)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 12214403126) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 61030076801067)) (node (node (lf 84628054144109948558278664) (lf 3424627) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 106113677910173) (lf 16643981317) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405495) (lf 9298167940976408625308) (lf 17114718431))) (node (node (node (lf 1122437) (lf 3408169) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 12214255640) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 7315693605)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 14631256122) (lf 3959857203) (lf 3959857203)) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864792845495992488) (lf 138553498501216) (lf 864792845495992488) (lf 864792845495992488)) (lf 66526426882073) (lf 1153054011731837136)) (node (node (lf 11208532131) (lf 12482723847) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548574) (lf 140202833862871) (lf 141303956250849))) (node (node (node (lf 237585) (lf 3359031) (lf 237585) (lf 237585)) (node (lf 4094009381) (lf 100066832859176) (lf 4094009381) (lf 4094009381)) (lf 120410416455883) (lf 15973802150)) (node (node (lf 99516339626131) (lf 3408225) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608667668) (lf 15705047146) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 48933972369429) (lf 139104127590605)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860077) (lf 139653681234026) (lf 68723570860077) (lf 68723570860077)) (lf 136354006221012) (lf 16711876792)) (node (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 141300197630113) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (lf 13758980293) (lf 7584129065)) (node (node (lf 84023517438318590189256710) (lf 3359083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437233557518980268054) (lf 117661971955796) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120960574849172) (lf 69826438324327)) (node (node (lf 10805829787) (lf 1089608) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 123709890977997) (lf 208915598770268)) (node (node (lf 88859811120685952352403462) (lf 12214255633) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624713411) (lf 123710025179345) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 15704342545) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630279) (lf 6778806307)) (node (node (lf 139273) (lf 3490127) (lf 139273) (lf 139273)) (node (lf 11216124826914795126800) (lf 123157516910646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279021593) (lf 15302606948) (lf 66524279021593) (lf 66524279021593)) (lf 999917878962077846) (lf 7584211053)) (node (node (lf 864779649745649808) (lf 17046683653) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691372719) (lf 53332690001951) (lf 141304358969585))) (node (node (node (lf 73735) (lf 3244331) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 14227767320) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035945575865442438) (lf 15839568068)) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 128655343566906) (lf 3691405347) (lf 3691405347)) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399003) (lf 131956697071716) (lf 34638710399003) (lf 34638710399003)) (lf 66526426865737) (lf 1153054011731607728)) (node (node (lf 1351717) (lf 589831) (lf 1351717) (lf 1351717)) (lf 106115691421857) (lf 122610245099727) (lf 9482770506747171700960))) (node (node (node (lf 368645) (lf 3506487) (lf 368645) (lf 368645)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 7584145509)) (node (node (lf 810733704834072708) (lf 3162467) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103366442524836) (lf 17047224446) (lf 103366442524836) (lf 103366442524836)) (lf 12544200349672429731908) (lf 8855504637150434525356)) (node (node (lf 8117414157133615939732) (lf 1089560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11658617006051033448476) (lf 138555109113976) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 999920078253801626) (lf 2072811)) (node (node (lf 6641602578041397330052) (lf 16643981319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 53332690051105) (lf 3514795))) (node (node (node (lf 647175) (lf 3490115) (lf 647175) (lf 647175)) (node (lf 7449468971) (lf 117659824472116) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 8121098313)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (lf 52232775720983) (lf 69826438291503)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 139103053766869) (lf 17249050861)) (node (node (lf 100617059377319) (lf 1572881) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 123710025113761) (lf 3326223))))) (node (node (node (node (node (lf 286725) (lf 3162391) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 14228267092) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 123709890896033)) (node (node (lf 1302673) (lf 3162439) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 13282196226605524254760)) (node (node (lf 963870386419851398) (lf 3342703) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104465886920854) (lf 139652204838996) (lf 104465886920854) (lf 104465886920854)) (lf 12617996333166656897094) (lf 140203907735783)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 34638576148527) (lf 139103322218701) (lf 2089087))) (node (node (node (lf 1597603) (lf 3424547) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 7181459491)) (node (node (lf 1319057) (lf 3277139) (lf 1319057) (lf 1319057)) (node (lf 132503030833321) (lf 136351656640566) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 68727060930667)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288719529) (lf 16913219708) (lf 106115288719529) (lf 106115288719529)) (lf 66526426882133) (lf 132507192107217)) (node (node (lf 2885984291) (lf 1105944) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 12913153249393488019486) (lf 141304358772929))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 15435874328) (lf 1417261) (lf 1417261)) (lf 5436416069) (lf 1892455)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661834773) (lf 1572936) (lf 33538661834773) (lf 33538661834773)) (lf 5839167571) (lf 139104127639757)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (node (lf 11584825526706189451290) (lf 131956831289446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66526963769369) (lf 203416228479026)) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171377) (lf 140202699579599) (lf 3195139))) (node (node (node (lf 1417361) (lf 3391803) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 7315497035) (lf 7584145481)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638441930775) (lf 15301640264) (lf 34638441930775) (lf 34638441930775)) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 6375612447) (lf 12214255621) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 68725987057741) (lf 2089147)) (node (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 5570601027) (lf 12986944728738600517712) (lf 3178765)))) (node (node (node (node (lf 286739) (lf 3375385) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1786001) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840311491) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 3408201) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 59930565173323)) (node (node (lf 31338296188951) (lf 3482023) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136309) (lf 126458199326806) (lf 66524279136309) (lf 66524279136309)) (lf 122610110881991) (lf 140203907735727)) (node (node (lf 53328528777241) (lf 15704342533) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672815) (lf 8265136760400524181660) (lf 210015244501054))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 828759099802173576) (lf 17046839422) (lf 828759099802173576) (lf 828759099802173576)) (lf 98531217821732469624815622) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 12482838586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53331750412361) (lf 68727060930661)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 128657893703776) (lf 136902151184565) (lf 136902151184565)) (lf 53332287348761) (lf 141303419347153)) (node (node (lf 3422904355) (lf 12080701492) (lf 3422904355) (lf 3422904355)) (lf 140200551833759) (lf 140202833862875) (lf 141304224686305))) (node (node (node (lf 79791760533807327459983364) (lf 3473717) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 16912449560) (lf 3288703013) (lf 3288703013)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363464596172608782356) (lf 15033958496) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5839151123) (lf 132507057823917)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504365) (lf 131957099724906) (lf 33539064504365) (lf 33539064504365)) (lf 136904298930391) (lf 17181909208)) (node (node (lf 125905424130211) (lf 15033491552) (lf 125905424130211) (lf 125905424130211)) (lf 106115288670369) (lf 9371954918371161194654) (lf 3285391))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (lf 7315497029) (lf 6912811049)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 16643981384) (lf 34638307581975) (lf 34638307581975)) (lf 120960776315076) (lf 69826572574823)) (node (node (lf 4228112407) (lf 1572869) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 12839366271999003951132) (lf 1144052859522465978)) (node (node (lf 56628540203047) (lf 11275477032) (lf 56628540203047) (lf 56628540203047)) (lf 5570650179) (lf 12986944727638820388896) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 15302008932) (lf 3288670245) (lf 3288670245)) (lf 1026932878448541828) (lf 6913040483)) (node (node (lf 1695919) (lf 3195211) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 116560447045686) (lf 1450033) (lf 1450033)) (lf 100949364644900102929465414) (lf 13355938164705535475786)) (node (node (lf 84628054252200188107210772) (lf 3473779) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638497305) (lf 138552827412566) (lf 31339638497305) (lf 31339638497305)) (lf 122060287959238) (lf 9372026984762365821102)) (node (node (lf 123705863954589) (lf 16644087928) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405487) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 1220741) (lf 3457321) (lf 1220741) (lf 1220741)) (node (lf 32438747488291) (lf 12482723864) (lf 32438747488291) (lf 32438747488291)) (lf 127008023109831) (lf 6778560549)) (node (node (lf 5570224147) (lf 3359063) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 1116994424628740264) (lf 139653010145376) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 53332287332425) (lf 1153054011731837104)) (node (node (lf 11476967587) (lf 12483354682) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751483038) (lf 123710025162911) (lf 141303956250817))) (node (node (node (lf 368657) (lf 3408183) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 15503769766)) (node (node (lf 117108525670547) (lf 3440993) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 16107700336) (lf 103916265447573) (lf 103916265447573)) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (lf 136354476007638) (lf 140754200232120)) (node (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 7121298999747529801888) (lf 1843297) (lf 3416479))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 12886376500) (lf 7449485359) (lf 7449485359)) (lf 15906480331) (lf 8121000009)) (node (node (lf 84023517546408279781031942) (lf 3391851) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579666835849238) (lf 14631469140) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 990910679573102740) (lf 69826438324303)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 139103322218715) (lf 208915598770236)) (node (node (lf 96218610196643) (lf 12215001142) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 141302345490649) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 15704662122) (lf 97318121824421) (lf 97318121824421)) (lf 43435608825923) (lf 7181492323)) (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (node (lf 106114751783081) (lf 125356540198966) (lf 106114751783081) (lf 106114751783081)) (lf 16040730831) (lf 16040960235)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 15436824678) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 122060220711062) (lf 62129856946257)) (node (node (lf 1008894837821505680) (lf 17046741118) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691372703) (lf 69825498701903) (lf 141304358969569))) (node (node (node (lf 188423) (lf 3260715) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 14362001432) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120453701) (lf 15839568036)) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 131953878499386) (lf 3691405331) (lf 3691405331)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (node (lf 33539064487979) (lf 136354743648356) (lf 33539064487979) (lf 33539064487979)) (lf 48933972287513) (lf 1153054011597390000)) (node (node (lf 29139809902627) (lf 1105992) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744829) (lf 140202699612375) (lf 9482770506747171569856))) (node (node (node (lf 368669) (lf 3522871) (lf 368669) (lf 368669)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 1679437) (lf 8121016421)) (node (node (lf 954848892909928580) (lf 3195235) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366442524820) (lf 14227767368) (lf 103366442524820) (lf 103366442524820)) (lf 12544200349672429731860) (lf 9298240007368015970476)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 139654620758136) (lf 106115557187765) (lf 106115557187765)) (lf 1810525) (lf 2072795)) (node (node (lf 8412490009117514285188) (lf 16644104312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 53332690018385) (lf 3547567))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 14631206964) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 8121098281)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (node (lf 104465954168998) (lf 128657088397396) (lf 104465954168998) (lf 104465954168998)) (lf 52232641470535) (lf 110620845065368920025317422)) (node (node (lf 12819095707) (lf 1785861) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 121510733455517) (lf 17249050845)) (node (node (lf 127005338443943) (lf 1573009) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 141302345490593) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 97926681079912863791333380) (lf 123709622460577)) (node (node (lf 1433745) (lf 3211591) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 1925227)) (node (node (lf 18143619768341) (lf 3408241) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515577) (lf 14631485526) (lf 1515577) (lf 1515577)) (lf 12617996333166656897046) (lf 132507192058063)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 139103322218653) (lf 69826438225983))) (node (node (node (lf 873787397950718084) (lf 3457315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173604) (lf 16912449553) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630687948871) (lf 106993846205060452603936802)) (node (node (lf 1450129) (lf 3342675) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 138550679928886) (lf 132504104607917) (lf 132504104607917)) (lf 16040845519) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 17047437438) (lf 136902151184567) (lf 136902151184567)) (lf 48934106603545) (lf 132507192107185)) (node (node (lf 6644080675) (lf 11274616839) (lf 6644080675) (lf 6644080675)) (lf 105015911309471) (lf 12913288357382309134366) (lf 141304224751857))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 15704342552) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 7449927779)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638464533) (lf 14228652116) (lf 31339638464533) (lf 31339638464533)) (lf 5704933443) (lf 139104127639725)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (node (lf 11584834533905444192282) (lf 136354877866086) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66526426767385) (lf 2039929)) (node (node (lf 55528894308389) (lf 1785863) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171361) (lf 140202699579551) (lf 3219847))) (node (node (node (lf 1679505) (lf 3440955) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 5436448837) (lf 7584145449)) (node (node (lf 30238650343447) (lf 3424613) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 15435874376) (lf 31339772698647) (lf 31339772698647)) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 2080595991) (lf 12214902838) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 68725987057693) (lf 1925339)) (node (node (lf 56628540153895) (lf 196625) (lf 56628540153895) (lf 56628540153895)) (lf 6644342851) (lf 12986944728738600517664) (lf 3195149)))) (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 15033171985) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 9445746397716005126304)) (node (node (lf 1695879) (lf 3424585) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 48930482233367) (lf 3359091) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772715033) (lf 128657222615126) (lf 31339772715033) (lf 31339772715033)) (lf 122610110881943) (lf 131407411994799)) (node (node (lf 10625473221738958618640) (lf 16107044869) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216672799) (lf 9298167940976811278492) (lf 1720444884026638398))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 828759099802157192) (lf 11274616856) (lf 828759099802157192) (lf 828759099802157192)) (lf 98531217821735768159698950) (lf 55531981545509)) (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 116560715481146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614280873) (lf 131956428636256) (lf 136901614280873) (lf 136901614280873)) (lf 66526426882121) (lf 141303419347121)) (node (node (lf 6644129827) (lf 12214255623) (lf 6644129827) (lf 6644129827)) (lf 7084410014100092207262) (lf 123710025195679) (lf 141304224686273))) (node (node (node (lf 79791760605864921497911300) (lf 3506485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094042157) (lf 17046683672) (lf 4094042157) (lf 4094042157)) (lf 58829174300739) (lf 131407143297191)) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 15302393956) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12470386349580669698066) (lf 139104396091597)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 136355146301546) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930389) (lf 17181909176)) (node (node (lf 99517413499043) (lf 15301640199) (lf 99517413499043) (lf 99517413499043)) (lf 141300197695665) (lf 9371954918371161129118) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719403) (lf 139649252048936) (lf 3288719403) (lf 3288719403)) (lf 7315628109) (lf 8121098341)) (node (node (lf 47832447049751) (lf 3211625) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579666835947558) (lf 16912449608) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120960776315028) (lf 69826572574799)) (node (node (lf 6375596055) (lf 1572997) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 12839492374438441746460) (lf 2072701)) (node (node (lf 88858040197222780681601030) (lf 12080021521) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97322144410151951708749891) (lf 141302345490653) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 15435874321) (lf 3825541157) (lf 3825541157)) (lf 1026937276495052932) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 84628054252196339615170568) (lf 3506547) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 139652339056726) (lf 66524279119913) (lf 66524279119913)) (lf 122060287959190) (lf 9372022478413690945710)) (node (node (lf 123708011454623) (lf 16912449541) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 53332690001999) (lf 141304359002361))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 1572888) (lf 58827831894059) (lf 58827831894059)) (lf 963883583311200390) (lf 13134568224772871192612)) (node (node (lf 5570256915) (lf 3408215) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (lf 101553901283135817486237712) (lf 110016382146554406048989228)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 66526963769429) (lf 1085498367919390896)) (node (node (lf 11476983971) (lf 1572871) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 140202833862863) (lf 141303956119745))) (node (node (node (lf 630801) (lf 3424567) (lf 630801) (lf 630801)) (node (lf 7315365933) (lf 12886278184) (lf 7315365933) (lf 7315365933)) (lf 120410416439491) (lf 130857387475110)) (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 16644571256) (lf 101716973625493) (lf 101716973625493)) (lf 51133264076821) (lf 9298240007368016167116)) (node (node (lf 14832345237) (lf 1187973) (lf 14832345237) (lf 14832345237)) (node (lf 68723570810925) (lf 138554572243056) (lf 68723570810925) (lf 68723570810925)) (lf 136354476007636) (lf 140754200232120)) (node (node (lf 125906229469349) (lf 16107044871) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 53332690051161) (lf 3449251))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 3154468903) (lf 12080185396) (lf 3154468903) (lf 3154468903)) (lf 14027432133) (lf 8120999977)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579116744491030) (lf 123159530176596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1761367) (lf 69826438324271)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 123709890977949) (lf 208915598639164)) (node (node (lf 100616656707747) (lf 12482723857) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 123710025179297) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 16107044881) (lf 101716168335525) (lf 101716168335525)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (node (lf 132503030849705) (lf 126456051843126) (lf 132503030849705) (lf 132503030849705)) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288719541) (lf 15705260138) (lf 106115288719541) (lf 106115288719541)) (lf 1777753) (lf 7584211025)) (node (node (lf 1008911880453062800) (lf 1187847) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 140200686117047) (lf 69825498701855) (lf 141304358969537))) (node (node (node (lf 319495) (lf 3309867) (lf 319495) (lf 319495)) (node (lf 837765199746654370) (lf 1785880) (lf 837765199746654370) (lf 837765199746654370)) (lf 4899528773) (lf 15369535652)) (node (node (lf 84672462880915) (lf 3539287) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959840803) (lf 136351925076026) (lf 3959840803) (lf 3959840803)) (lf 1008921229322190992) (lf 139104127639781)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (node (lf 34638576115739) (lf 138553766936676) (lf 34638576115739) (lf 34638576115739)) (lf 66526426865689) (lf 811091)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 106115691389105) (lf 122610245099679) (lf 9482770506746634698944))) (node (node (node (lf 630829) (lf 3178809) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 14631108648) (lf 15906218155) (lf 15906218155)) (lf 5436448843) (lf 6913040457)) (node (node (lf 954862087519248516) (lf 3228003) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101167217803412) (lf 14362001480) (lf 101167217803412) (lf 101167217803412)) (lf 12544182333624451366932) (lf 9298226494919463764140)) (node (node (lf 2214846491) (lf 11275378728) (lf 2214846491) (lf 2214846491)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 53332555767885) (lf 2072763)) (node (node (lf 8412526040113556504708) (lf 16912449543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602263833815416992) (lf 53332689952801) (lf 3383707))) (node (node (node (lf 647199) (lf 3195205) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 7583899689)) (node (node (lf 819742003734659206) (lf 3211631) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465954168982) (lf 131955623329876) (lf 104465954168982) (lf 104465954168982)) (lf 52232641470487) (lf 132507192090855)) (node (node (lf 14966579355) (lf 1785989) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 123709890928845) (lf 16980484285)) (node (node (lf 127005875314855) (lf 589841) (lf 127005875314855) (lf 127005875314855)) (lf 55531042021443) (lf 123709890961617) (lf 3195157))))) (node (node (node (node (node (lf 286727) (lf 3227927) (lf 286727) (lf 286727)) (node (lf 6715398561535624495238) (lf 14362484822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115943859833552900) (lf 9445746397716005191888)) (node (node (lf 1695889) (lf 3227975) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 61030211084387)) (node (node (lf 48929945346069) (lf 3441009) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (lf 12617969311018801217558) (lf 132507192058031)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 69823216705583) (lf 139103053717709) (lf 210015244632158))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 16912621692) (lf 792726454291169416) (lf 792726454291169416)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (node (lf 132504104607913) (lf 139650191573046) (lf 132504104607913) (lf 132504104607913)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297257) (lf 125359358771296) (lf 136901614297257) (lf 136901614297257)) (lf 53332287348809) (lf 141303419363505)) (node (node (lf 2886000675) (lf 11275395112) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 123710025195735) (lf 141304224751841))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 16107044888) (lf 4094009387) (lf 4094009387)) (lf 99135164195684672269221896) (lf 61029808365639)) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 14362869846) (lf 33538661720085) (lf 33538661720085)) (lf 5704933395) (lf 139104396091621)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709622509781) (lf 206716306915384)) (node (node (lf 88255274378863047984037892) (lf 1785991) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557105825) (lf 9371954918371161194702) (lf 3227907))) (node (node (node (lf 1417373) (lf 3506491) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 7315529805) (lf 8121016393)) (node (node (lf 47830836387863) (lf 3408231) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680279) (lf 15704342600) (lf 34638307680279) (lf 34638307680279)) (lf 119311307415701) (lf 62129856929871)) (node (node (lf 4228112411) (lf 12482723845) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 68725718556749) (lf 1925307)) (node (node (lf 30239724199971) (lf 1187864) (lf 30239724199971) (lf 30239724199971)) (lf 5570617411) (lf 12986944728738600452128) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3424537) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 15033573472) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 1433759) (lf 3457353) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 12886392886) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136297) (lf 131955757547606) (lf 66524279136297) (lf 66524279136297)) (lf 119311441649815) (lf 140203773452495)) (node (node (lf 10625756950164884652048) (lf 16107217008) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11732412989545260630046) (lf 9298154428528259072156) (lf 17249067231))) (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (node (lf 32438613270563) (lf 12080021528) (lf 32438613270563) (lf 32438613270563)) (lf 127007486173379) (lf 7315693637)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 117660227125306) (lf 3691421747) (lf 3691421747)) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184553) (lf 136354475212896) (lf 136902151184553) (lf 136902151184553)) (lf 48934106505241) (lf 132507057660081)) (node (node (lf 87650737709102135901454371) (lf 12214919222) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9371810785588751548590) (lf 123710025162959) (lf 141304224555201))) (node (node (node (lf 79174032212100) (lf 3522869) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 1486230763086635074) (lf 15973802182)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464594523139899412) (lf 15436611686) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1744981) (lf 139104396091565)) (node (node (lf 10805813397) (lf 139269) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 123159866687700) (lf 140754200232120)) (node (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695649) (lf 9371954918370892693662) (lf 3326211))) (node (node (node (lf 253969) (lf 3211583) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (lf 14027432139) (lf 7584129097)) (node (node (lf 84022336846697872777953286) (lf 3309929) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437260579666835947542) (lf 17046683720) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 118761551593620) (lf 69826572574767)) (node (node (lf 6375858207) (lf 589829) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 123709890978005) (lf 68726792364093)) (node (node (lf 88859811084653856798556166) (lf 12080783412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 123710025212065) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 15436226662) (lf 2751766537) (lf 2751766537)) (lf 1026937276964839556) (lf 6778806339)) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 14631223350) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027448519) (lf 13355938164705535279146)) (node (node (lf 84628054252200188107210760) (lf 3539315) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279119897) (lf 15034171488) (lf 66524279119897) (lf 66524279119897)) (lf 118761685827734) (lf 1974385)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 69825498701911) (lf 141304359002305))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 589848) (lf 58827831861283) (lf 58827831861283)) (lf 1035941177349128326) (lf 130307497435301)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (lf 132505178595533) (lf 132507057873125)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 53332287332377) (lf 9445818464107209818288)) (node (node (lf 93469629776035) (lf 1572999) (lf 93469629776035) (lf 93469629776035)) (lf 106115691421873) (lf 140202833862815) (lf 141303419248833))) (node (node (node (lf 237573) (lf 3473719) (lf 237573) (lf 237573)) (node (lf 97318390292645) (lf 11274879016) (lf 97318390292645) (lf 97318390292645)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 16913006716) (lf 103915996881045) (lf 103915996881045)) (lf 51132995510293) (lf 9298240007368016167084)) (node (node (lf 14832607389) (lf 196613) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 139654083887216) (lf 68723570810909) (lf 68723570810909)) (lf 14967087323) (lf 2089213)) (node (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 53332690051153) (lf 3482023))) (node (node (node (lf 385031) (lf 3424579) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (lf 14832771277) (lf 6778593321)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (lf 52232775721043) (lf 69826438291535)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 121510733455565) (lf 1711436585126035516)) (node (node (lf 127004935774371) (lf 12483436602) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 141302345490641) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 16107315312) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 6913024035)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 132504104607919) (lf 128655075131446) (lf 132504104607919) (lf 132504104607919)) (lf 16040714443) (lf 1941613)) (node (node (lf 1270031589472165906) (lf 3424633) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101717107974313) (lf 16107913328) (lf 101717107974313) (lf 101717107974313)) (lf 53332287348821) (lf 13577312605488510795824)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 69825364418639) (lf 141304358904033))) (node (node (node (lf 581639) (lf 3178801) (lf 581639) (lf 581639)) (node (lf 1053937981860438178) (lf 15033171992) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 1220629) (lf 3178845) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (lf 1080978823360118928) (lf 130307900350669)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (node (lf 11584834534455804051498) (lf 139653278580836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 66526963769417) (lf 811059)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 106115691323553) (lf 140202699612367) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3211577) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 5167996997) (lf 6913040425)) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (node (lf 103366241058964) (lf 1785928) (lf 103366241058964) (lf 103366241058964)) (lf 12544200348022960848916) (lf 9298240007367613317292)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 68725987057749) (lf 2089195)) (node (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 53332555800657) (lf 3178761))) (node (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 8120770601)) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101167352037526) (lf 136353669906516) (lf 101167352037526) (lf 101167352037526)) (lf 47834326425623) (lf 132507192090831)) (node (node (lf 12819095703) (lf 15033171973) (lf 12819095703) (lf 12819095703)) (lf 9298023808193998979228) (lf 139103322218709) (lf 141304224653533)) (node (node (lf 100617059360931) (lf 1187912) (lf 100617059360931) (lf 100617059360931)) (lf 46734412161093) (lf 141302345474265) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2473495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c16682d1066e04725dfc057129e00042e9818f177e20725efc74717be1e2a624c503091e1e1a623c6ed0f0d31163ee893b0f15310e1b5831d07ad310610c895a987f259c3b4897a987b00bc0158c2a98770ac46194c3986421d3261bc1d50c7530d6207806c98671d744b34c2b89861372369c32105f90cf63eb883286731d0c422893d1219095e20484ea80b31b4c03640038672059402b800112920cf45de896b0702000c085818702ca046c02c8057129e00b40158029000225241738c2713320e141c58967023a095c40a881712be1f043e282cd103a20fc3f88845108e063c04087dd0fa6166c49d8831185630bc4ad8219053230c633e896e985f0cbc3a64c2d8abe1382615c7b30f0e1bb44c64c298fba24ec3c3425786560d6c1e9834705b21d9c12b8281184306cc11f4bff902e24ac402433d86720e044bb810d0216059406f8057005a00ac0008949132225ac5ff896301e62f64402895f0f8a205c08e833d17f92ffe4c8816501be0b9c4278991005a00ac5ff896b0702061c1948c210ba6309c4cc838512ce0d6c1eb83d30eba0a9c3dc4c278ec225ea612c91d184724c44974c2192d60e040c3811b12a2252c02b894f000225244bf818f103a1f043f78815023a0e141c18999010216c43d18483030a0f6c14d8094983f152c60ec7b50e95301e5ee8844867325dc19c899100060434085816500ae00044a48c071779306e2a48750983315243a74c1792d60c941ce82fc982b07f417f4c0f8f3a1d32603cc0f12be301c4ad896b06561d343d9896f0cfa2632609c79d18230cac3a64c07981e257c017802b065a2f94603874d0a9615244cc897f12e625ac3d987a9131a26542af84e1114e22ac3ee87d5127624cc3c487190ee1303e016802b055e0b341768c0d8d8a2112603c32d176e1d32600c79b0e950ce6001810d0216059402b800112920ce45de4be18b2614525ecc31d05f92eb62a385b10a290ce619c884f975a256a415c5bd0a350e9e4a789490e8e246c3ee893b0f161e24248884e86730ce415782b712be259c4b5832906b60b640ea8c0686730bb45ec885083e30a9c1ee41ed8dc21942001c10d0216059406f81f117c203a41d3896312b6077c02b8003000225241c0827b03da20ac3e28817023a0cf419c8301064e26440168bf312be2f265fd82c8874f037c0f88be101d2258c4ad81df074e264419382fe874f037c0b2810b021a07c45f080e912c6256c60081df00ae253c000894917e60c0c4af82b112ce04745e483a7102e120c4cc87c50fe21d1c040891b04fa300a600c10b021a07c45f080e912c6256c0ef80df005a00ac5f98bfe97cf1ea43a6484f8df202023edc7db109d2f860b28057000225245de897703e2256c086810b0236037c17482eb17c226440ef8c0117ce261a605c32f18130a9c1154be792962544013804f030e25ac197822b05362f9a600c96b065e1d343d9898d0cc625ba5f0c95b03be30044c3896b17c2301e4c1867312dd2f86016802b0ca21b844b78679131a0a9c3818be11332257c1668c05908a300e3ee893b0f1130060ef802d0056198432d898d130625ac1538be117ff257c5fec2cd17f7211c5fcc7d317ef24743a34bf586da01b25f9c31f05fd2fc63ec88ae97df13745f6c2cd115e2fae46b884c97d324c44544be792a2252c3a8874d0ca60f04219850b030a02525f2c32d0ea12f8e28a85a712f52f8619481d504492f7e48d8bdd927a24ea5e9c1d505b107c6086810b02ca037c5e980e912c607c44c881df05fe0c944b54bbb8a9a1d2a0f8c1df0cf619a44c689870ca21b843818999177607c413d878917b724ec5ecc7dd12361d1a0f8c94f0006252404081f10fe620b648c882c977719a402b80030002252403f8bba97a7059402b800112922f4c5de4bd78f522f56192874c97a7077c5d68991021600b401582e905d607944c3896f0cfa263432886e10e0626643c4893b0fba21144b587b317832f043a64bd1978e257a5e7c33f179b1f744304bc997920c0a5e5c95112960c94180839b073202525e4c95112960e941d18094978f0ac45e2c02d00560b325e1c3250e9d2ee60408bb90fe12f0619582cd12bd2efe3e08815023d2ef60798bb910092eee0f8882b17731f1440b811e976f1e744b54bb5916e2ece490894097630cac5d7c7b30e992eb633f896e9757020421687f3110f24644434ba7863a2e9a5d4c7030e712e365c68846974f0dac1ee4ba586420bfa5d1c54b17431ec43a5483b91fe20ea5cfc2b1069e0b225cec0d509d92e6e2a4851497330f8422f844f080a2244494887a972f18f431d847d0d9601b25cac63d0c7611f42084b9189462e425c9c6150d4a1a4a478c92d127a23c25c8c29101292e3e32c8b2c971b24c448e40ed81da03ac5c548eb921623aa5c5c1e903d62dce5b98010971302fc26d4b8781d20bba5c2c1e505d92e0e5bf88b297031f4c42382ca96ff1f744534b7d8fe22dee02f8b798f8a1f923dfc7bf00212dde008805f0f7e24a43f146c5927a2142361c6c50d8601b25bac3850f11115622a83f496e702043e1892b0fe12dc63f8808096df1dc45b6c7d512652dae0fb865296d307f43294b6783920b725b2c1d50c792d8e5b08b070a7e2b725b0c5290a5a2b825afcb5f16c22bc42948af496c314d42918b0696bf2bfc588851f165d) (ReplayFast.packedGroup 6 0x2ef61a7834090df0c14016802b10de257c4b587b50f521e743d98c6b12fe26544cc898d12ce165c158834f059e211c3e9896f11a212cc2f4486f8da60e044b587b50f3a1ecc4bf8c6f133121862618bee80070b9c074896301be000c6368861177a25fa430c96310de1d244b587a90f3a31ac4ca899912ce21844af8bd90702319449d87dd108a2f7a430c02d05620d3c5cf88450fba21841a08bc187020bf2437c963176e25aa173c97717c60b9c0858c731116152c2a4897f12e625bc4b5802f00561ea43d98995131a157c259886f09c1252e10d82d891170c143a842e792ee2f8c06f82e71906152c2a4897f12e6222c1c0896b129622bc3ec884d1782258c1928c6b0da62f444b3494b805e00ac5e5488b8a9225cc2a5897f111626644b5802f0056252c27088af0fb221345e08c1712c52f063a68bc106560abc4af488b8a9625fc2a4897312de00bc0158029188a252c27088a711521f743e9893b11161e2c2c985dd1902111a622c02f005600a46224c8385ce1d2a622c119101a1f4c4548bcb89c2252e2af8817902e265228cc3ef086d0b9e4bb8be301be00bc015802905ce152c2a4897f12e625bc4b587a90f662654622898c85cf14644bb8be301be00bc015896b0f6a1ea44bf8995129625cc2af84e1115e1f644268751005a00ac192832b12c6257c17382cc92971ecc4c6879d13321ed44bf8951129600bc0148b9b0a2e164c20c84a112de12cc223888d0faa234c2f1855b09d625ec1f785bd086e02546418963040a2f2a641c3850ed2259a28cc97717c6037c017802b005225ac3da87a90f3a1ecc4bf89951332263428c854912e625bc622c55f0966138445487d3111623442238c830bc51466017802b005225bc2598c4512e6157c27088a90fa6222c46884470bc610642c98518988b12cc01780291736145c2c98419088e31144444c838b26320620c851a98c70c843a84be398c62f8a63fc6c900d9312e3c386e10e712f8e625899112ee037c2a1851d17c625fa63ec66912b531ee35b8734989725ac28e874b0f6a312c4bf4bb7864a1d4237bc6f70f0d0cde1938750821b14743a840038006037c08680e912c6318c19b8991176e2fce18c831712b62fcc4af4c798d9a1b3c0a7806c97e72fcc63bc1fd130e199c4b74c718d921cea62bc6cd18ad314e1ce8bd8976f00ac0148c52866f0434074896301be2edc1c0833712d5319e5b68848976f043407489630006318c6338c7113322edc6394c7596da22aa638c003021a03a44b18c6318ce31c4639c3050e9931c64b587b50f6625fc637c98d0b2e1e2c49d87dd119e17a4259896e98cf00ac014811910161f7449d8c6718db2f544b54c6b87220bf2634c1fd0ca1319e4b587b50f3a25fc4cc8c658b2e1e2a631c51d0a6214ac4c8897f0e962ef63da896a821b059402b8001129204341708bbc98c3128c39c4c5f888e25ba62ec1fd17e5316e5ee88ce98b300b4015802902320b44627c2e910192dfe146809490df22ac2f587d511a50b9637686ef01010b8e5bf893a821b25dc001802b0052258c4b5810d05c60b9c172886f132231646294c4d90221f644928746987f17a4244c4890f0d21be4b5802b005230c408c880d0fa6211c5e047c586561d3a172c02b00520b944c88c4d18a50ba6498884685cb1e744cc8385187d043600180df005600a462787c505ca0ba44378119101a20443e987d9108e24940868bc1805a00ac5e04bd78b4e1452437cbd718b6147443789730a7625ba437c02d00562e6c2c9874f065621bc4af47c5989e000c06f8c5d0f8a0c14188874d1321238e49888e28f8b00ac014811910161f7442882ed056e259c3e2876313313176627851d0e96316e4c88c598a8a25ba62bc6cf00d9313e0018165005600a462782e5189a046440588110fba1f6449d892518ae25fc62c89990f3a043262cc057129e00044a4878b0f12166c13e8bb898af1ed40864c55865e1d42627c00301be00ac0148c4d189e26643ce89910622314e3a38119124a314646b8810989f00bc01587c5061a0c24188895b12be26443da87a90f6625fc4ca898d189e25cc2af84e1114e22a445587dd0fa61f5449d88d112661e242f5871b0ee1313e2a48be48f8b00bc01580290232202c40688110fba1f4c3ec8851127622a449287c4989b31344b74bb397661e22626c5410a8a25fc3da899097af2f5c4cc4c4b8a8225ba621c6f10c9530ee3ea891e902b24a440a4bd78a3a2f5c3a58990986314743a54bd78a7a150c4b98bad12fd2efe3c584910f11205e3ad897a8f8b1e2c17687470b261d044c884dd173625ca08ec92b102d04363a389908007059406f810b021a000c074896b12c6061c5df897f023a0e041ce89990b2e1f144c8832517ae26543c5893b0fba21143a68bdf864a0e444b387b3077626340168b9f12be2e9416c8bdf1862256a5efc1fd03aa261c32c898290df0b3462288448f8b165c5ef411d92d6258c08e8991066f0c9417e411d92c625ac4bf83370e8e246c3ee893b00ae000461d8967023a205c3e2886f0ec626642cb878b0f0e09fc1c74c3b932a1d1c48e87d3108e00b45cf8bd912bd0cde19b8c4312be30ec016802b17f90cde02b894f005a00ac00089490f2e1eb43a38999131a246c48e85970fba1f4c49d88470f161e1c13f86ed01021fc45ec87c512be)) (q (ReplayFast.packedGroup 6 0x1cec39c869f0dc21dc468bc7970f0d34566878a230bda283c688c54313cd1f4e64b8a1f0b7615e45138a2b0b26156c05380a5010e020c48d891d0fba1f4c49d892f0f0e1dc4370869f0e6e155e2f68556992f16ec2bc8a271a1e288c51585930ab634442f68c9713f60c8c33d89ea992f02940518d1512761f744968c970ee9345605280a30f160e041ed89fa9a2719e44ff4d118b76021c04185569a1f162c685c5491a161d42686c39113ed342e19289fa8aaf155c2e6458f99c21d9c50d45798b16021c04185790afe17322c5c06500c2163c2ab858a9a13198450b4d0781960b32682c533193712cc2f1458f9936163a681c2ed1a03250442ac92110a923a649088e8974f0294051808501062e9c1da83d8974f02940518ba699ff19f450f4cfd9176235c42c4cfb916a24c44874cf9898610842008503170613622c7c0870106019403085570b1e1d5c2e84cf786921dd267ac639142533ce074850499e3338c1654cef8dc21cd2676c4c309b133ae3b08a0a99d330341774ce7814a0284672c3271911338e001884499c31b943c34cdf8dc21e1a66ec32513e5336e196874c99b31ecc4fd4cd78986136a652c0a501420c141888ca499ab080c3294cd38dca33462cb8786999f1e543a64ccd83720b725b6cb6d11c9332e05280a1064e08b21b0c381070a0f641b089f6999313243df4cc78f561e02662c75b1415330e26284c716ed330664d860c997f1e943a64cbd822e2146428893d101532ee3528772818726744a88097018603245bb4cb9856e1d0a65bc32f13f532d61768bb397662152659c6e10c9d10fe283843f02291f0e49587c296fb2df40404cb1855e0bba657c6990d2a118c2274cad865a08b2655c0c7059530ae0658c2a8b7716ec50547e38fc6017a654c30b13e5329e3ea877496df2dbc48f4ca5845607f44f94ca38986328606584da8f830c5c3a347bf8f821efa64fc381193b0d241ec4c9b8b4e282a64cc4210a05325e1a483dd13f5324e6498924992b1a7c351873b143d324e5f884da8fab24cc3ea891f0e8d32461ce83da991f032c165489181021bec3fb88cb12010de6494889086ef0de40338376991b1dd449687dd12762dd2638c4bb18e1322e1918c8983fa08aa5fac36f17e9321e23c84750c71321638382010ca1320e19182fa918f10cc4634c8188f6104263ec43118ee193c28d87070e0a03ec04a4c77804610c432786530e0e081a637cae10a962b7260bcc1718de295c3388ae298df19f43378a6098db1c1c39c4c5f8146029c5038a0f0a96183a626c703142d31165778677167d305e60b8b38988300d401b89710cee30ce31e8984985b0c4c0248118984f2c542a48b02982f2ba433b8a6697fb2fe4572867714c52fe632e865f14ad2fce3ad8b2097c7127c24a873897bf0dac16d4bd18e06193a2eec5dd05992f2e2918c3c929f0a6c115488f9216223a463c7050c9d22ce34f863890e3077c32b486f8832195a427c7030ca1211e1c28c6490672fa448e481183be19423fcc3050e9d1f660ef82fe8faf1f7445985028fa31dc43cbcbdd12591776157896289132ed428142eb924222da02bc00112ad000e49e88b28003037c0018991000203a44b18bf300ad09ce040838f0fea23fc4384057800203a44b180031322039c5f180df12d6015c4cc8747073a2f644af802d005600a448e8923124a1f4c3eb87d9108e20cc40882d102320d240c382fd06060c8c0ef895b04320a4c33d848907b1015e4b5802b00521d1c48e89250fa61f6442388110232015c2ee895e80af1d1c49187d71066246c3ee893b12d6015c4a7802d005225245ec831d07020bfc3c5878918ca077c2cf818f103a1f043f782eb0102261c13981fd188112263d0898c8003037c5f1800313220004244896312d60c5c5fc88470bbb2f1c4b38c6b0646213a244c00313220c5c5f182e5805a00ac1578bfc8003000c4c882e512c625ac06f895f063a0bfc000831918ee256a243c6b70c750006001899105ca258c4b580df12be25dc5ec839d13320e045f18057129e00ac014800112921d1c48d8923124a1f743eb87d91276223c408878b023205b42ee80f3031e200c494881c874f121c24442eb874e0e0417e831f18f90b961728c2713310b964af82e505d507c619481f085d700a4015800313220c445f1897701be03944b58c4d0232061c02b894f0e8e246c49187dd0fae24ec419888f05d61e243c584910bba063c40e87c1118e168a175c02d00520e04175838512ce0d6c1ec83d705260ca462042e5800626444bb8be301be25ac17289950f2e1ebc4cc897f06221d1c01580291236248c49287dd0fae1f6449d888f102204642ee878b070a30ca172c96b0006264417289990f42263433c896e8f9700bc0158c2c8f730d6c16c42e592be00a4015800313220c445f18747124a1f64408811912461f5c447891b0fba24ec4b580e500ae253c01789490f7225fc0c787b7103a26343e087ef05ca1e243c3838b010212342438c5e85cb253c4a482e48f731e0c014802b000626441888be30e8e24943ec88110232061c49187d7111e246c3ee893b0eda037c2e987b90bba1e2c1c0838512ce0d6c4278329054e0f4a2eec02f0052164c2ee851b0832317a173c0810fa21fe2085c7f50f9623242d1400381be0b9c074896300062f8c085886f18e5) (q (ReplayFast.packedGroup 6 0x97411f4db58aca0d5c3ba4db38ee61dc41ab83550ac6017a13ec27f04fa0bb26d8c38d1b5f16743c54dad818e0d5c1654dab828a0b2a085c10b01011fae02f88cb0fd536a635187729b4f181439d4da58e6611e439c4da382ee0f6a6d0c2af01d20c241788cfd0a11367e3cb8d2096f334d41784841832e0f623e1c7c300210a5e14b805f16f2210243fc91910fd09be138826f05d9367605f82ca90fb24ac43e48b7924222dc282486f8dc21e1443785089b371b846ccc4190c9d365e5da8cf2925f24c449787729b2b11cc36d4d938de21e1a6c8c543022d05260b881490335363e1a487729b1b2be456d8663175e2bf26c5c65915f91d4e3da875298ff0d6c5e945018a020bc236bc6cb18fd1b5636a806b0dad220e49488829b1307f417d4d87856e0e141a04d8596ea2a3a6c1c20306051b6603480670db10ec60bf818317350ebe1d8808f075d360649988d30aca1dd409f85e49aff0e342d0878a9afb03a429785069af710d424b84a30e6935e62c4858700d935de2c1858500d935d62ca85e9090a140a1bac06900d60dd26b9c183076535c628f8cec9adf0b7416c815301b535b63b08769158135ae592876315612e565ca8d69806e18f26b3c4790979243e48787429acb072c31d4d6397fa2cd4571866b14c135863638b1896ff01145bf4d5f819628f26aec033006e13ba6adc9c70129356662782ca9aaf0ac41578a8c9aab15242764d538cba2b726a8c17f0a35353e32e8ada99f7184c30a8b40997332e467d8cf28fdf24a43f74d4d87e211626a5c74319f6140a6a4c033006e13c26a3cceb145535060618a23142634f633989fe99b3020407787f511fe20223eec2b10591030e505875b018506ae0828cd6818706ac50f8a0b018615bc507891f0ab6289c3b08a2b19b21f72685c7990e9524ee3e88cd091531a943b842478d3e1dc20d5c93b142e198c4ff40c3944e247c49d8a170aae029c051806100ca156c50185911a16183c28e89e713fe33d450b84c30842197450980a7014a1cec39c869f0d6e1b8450d861b0e9a030c49888b50a0e03a433589f3064e27aa061c8a9125e23cc48784d909b61ddc34a874307fe0fe40d582470185342e3d889ff127633d450b493b94161d9449d4c7b814e029437e8c7a99371aac2008c5f8ee231d426c48ab924222aa49dcc5f0e96336450d8c5f1276247c505855b1936280c2b78761141e289c50f86a31456165c3e88ce09937286c62f893b00ca01842678d3f0b2124ee48f8a0b0ab615cc507874b0f2a1e945158a1f0dca165c3c3893b127a233c64d89fe98bf342c66c806100ca331468585ff0b2227fc2718063143e1b6c62f4d0b998a282c68587611a79239649088e49a7b01940318cc50db6287c04280870e26193c48f84f5133e021c4ff843507de317a685c74d144e147448f8a0b014e02942ad8d3d0e721c0c5158d41141e15bc50189e709861dc449989211156136c0658d0b13dd350648f8a270ab61f762cb87dc9a2719f44f5491f94161d6c48f4cf58cc6287a407c921101d317e3378cf4923f317c48f8a23140e018403285490a96164262fcc5f13e6289c48f8a231416156c6a089ef0eca1da450d89f71a260d3c64686e51a8b287c4fd8d438f661d2a6a0c91f14461d44685c32b13f5317e48f8a230aae342c2e98c5f1a7f1ed44fd4d0b940e247c511806100ca342c2c84d138ec228aa446c9211119247e05280a1198a344c48f4d398cfe27fa689c9ff0cce19fc50b89eb191627ea688c7691415343e6898cef9a72287a48fc91f1a1e27ca48fca270ab6344c50f8cef1a7a1dc44998921123e282c69f856f1a22283a69ec0a7014a34f269fccef144e344c50f8557014e0294051806100ca156c2c8860f0a3a1d1c48e8931125e1dc469ec69f0e7533be4f98a271a26287c03080651a1e33bc2c88d398f6e27ea677cceb1456344c505856f141e33bc688cd110e8d33be505855b123a247c4988921125e25043b88d390d3e287c05380a519de2dd269dc765143534b66968a169a731da44fb4d3781aa0b6a42dc87510b534d606f851a9a670e041ec4d31804210c407e851a99bb10042704beb92622faa1b0c0a501460e041b08cdd07b50d8605280a306c1326e2938c9a9a5f07dc3284d2d8cce27fa5f5c92f0ee124264858908906720cc26c48af915e2fac1654d2b8cde287a694c6eb0842122624487869a4f33f417740ed85de03b417647f38fe60202626c7390cce3132652c319194a27aa692c667142d348e2f588d591ae2352690c6a30ee1347e0dc863c91e323c434a4d1d881a18e268cc69f0e69174634f863a8b171e7405280a3073a0c941ed45798ba227aa2abc58b0af2155c04380830ec217223e9c34f0ee917466458a168b77037c05e458b8b16163e2b78a0a8af3155c2c580870106173c2b785d08aaf155c3e989f30b7615e45138a2b0b16164c2ad8d1b0b1e288a3eec0a7014a34622c7c0a7014a34743ee893b0f0e1e2c370838513ee1ce42c78a1e9a3b029c052892d0ee21a7c39d8d13143d346e2a4874a9a2b020c4cf80b701f9155e2dd80870106155a687c31113cd1f4e2dd8a2b0af2289c2c9855b010e020c3e9830513f6155c05280a307b60f741c083490f16325e3cb87748fa71f4c64b8a1f0b7615e45138d0f144628ac2c9855b014e02943a38d151a33) (ReplayFast.packedGroup 6 0x1d1a706c6c70c7138263c386e11c1233843788b53168a381e36386390e62193c2078dfd892e12f26f2cb19066a37947038dfc9c170e241c38b7c9c131d645a64e079bbe2c142678b2512f6271452e8a7b164607141588ac90eb22c7430a8deb1282212442a88a50992132c7028a97070a0c1c17682ef0fba0b340f080e9069a033c3e488009c0b2f545644e03856e37ca700c74f064a28d26ffc09f013617a26feca5d0cea2c826adca0b1ab521ee46a850310f6178a008c011110121ee1f4848509b61364062843b08ca21ea6fdc2b1114537b63ac8b1c9bcb37946f68757164537b65588a7b15e637b458c487b880a21ec44187bf0c3e10a26fcc38719b137de40387f29beb26cc6f9c8a3127d37c60c68def8f9e20826f6cddf164a2c5c52e8b0518e62b2426181c50a3e28244e2897b1bd224fc6f5c9b317aa2a5a6f4c2b117d20ba445182cd0fba185c30c80cd018a0d2c3df87e30aba100c26c4de59bca2c826f3c81d0319379652e86751631378e52a831514e537864d98a969bbf2c9458b8ddd8b2e2c126edc2b705d9376627783ef0a2d12b625884ad16f9375e06b836905b537560748508861f0c3c528831914610c3e188830f1459374e54f86a5153535ee52f853f14ad35a654889b3155533e636b806d081e18fa4f1c28b051e06da4efcb3b19762d324edc0470086145a4ebca471486198c51b49d1938e2aa24e5c385151d271e4d98a8e93872d443528b3e937f26cc5508ce1153d26ee3718692933f267c5a586a5167126de01a8d6893670e143c549af811e173a2e5c03500660b722e3c5cb0122171a4d5c18101fd268e4d189a7934e14fc2a28a3e934f2b842a18a3693472cbc524854115d5267e35186ab166d263e54d892b14dd262651e80e9152d2576277815509d5255607c82fc9253007c494493d869e1aac4958c670ee524c6034812e89ff13fc178491983662462495c1c5173d24a606a892185ba0b6c13281da9233096c0ec49178a4233e2012c98f004924564bc8918922725d448b491192da2452487c965122524364cb89109217260448748ff93262432470c99b1215237e4b888fe91bb258447048db92b2237a46bc98911b9232e4ae88da90e725a446b425992fa232a020c95510e500c60188040812b0a0412c404f8062013a025c0990095013604c804c809700e4025404d8072013200ec01d0129006e00d80948033006404a402593ae009248cc9c30049245e4df8024922b26dc0124913935e0092488c9df0049243e4e58024921b276c012490b93c6009247fc9bb004923864d5802491bf268c01248dd93a2009246dc9a70049235e4d980249197271c0124873933e0092045c08b004902260448024808f011c0124045808a0092020c0410049023604680248087010c012405f90e6017a008c8730021020646580808f9b232c3e6489791fe225a3f4c8ff0fd11f3e47f87ce8f9323fc3e44879923221e2411c91910451f1e48c87c6904f246441348079232201a3ffc9190ffd1f8648c87e08c4b24ac31248c192562302449c92b112520de49588368ffb24ac3fe489992522262436c92910d920d64948834900724a440148a5924222921f6c92107d91fb649087ec914724c448748639262218a43ac93d114521a643a8868902721d440947f791ae1fda3fac8d70fe922ee46b88ba8927242c24941af921606ba3a1c9170e85236648a8742914b24443a148a3921a1d0a450c9130e85189646d862491332364312489791be189243cc8dd0c4921de4708624899b228c2664825914a1332411c8a10999124e44b84928fef226424943ed90ee0fb23fac87907d906be41281ae8fdb208c0d740818fee02023f4c7f50101017e3f6805e8fcf1f9c02f47cf8fd2017a008c7cf00211f363e680108f931f2400847c78f8e004263ec01d18f931de00e8c76971700f45c54d6d808e35ea698c01d1a612e9e1b58ba69887186c62142e586160b92078c03b01e10a6604e8298831b026c0c6418f8136063a067c02b019d071e01681c681e700ec07940ef807603ba0f7c03d03dd109e01f8426885b00fc216442b807e10aa214c03f085110160178404973300bc5cc4407805e101a025c029009512d604f84b4809b00a40264259814a096263fc32918fd359e0538d668a33011c28c4c81806e3202260c0a7098110d602384348873011c21c4437808e10da20ac037082912f605384bc897f029c25f40d98066036206dc03301b50aae05282aa855302941544199814606620cec0a30339013e020804e8337028c0cd4b91808e2e4207ec04301f903fe02180fe8207010c081410180860402103c045040d104601b841081bb00cc06e42ad814a0ab2105c045041508260228208882700dc2094417806e105a0eec03503b9076e01a81da83b300d40ec4149814605226a6c4711a9935ae6b68d6a84b30964156437f80d60dfa6e8c5510c0d373e25284990e713736399849b0e75372e3398ada9b9319bc56d4dc78cc62b6a6e2c309170d370e1f7865298b7316c2f44dc1865e2eba47bc90b11ed24be49787469b7f0e2c3c44dbd83a608b26ddcbdb19a1212649088489b67074c31d48f3926223ca3f8c5971b411f966da86f301021fc449587e51b661aa4353805e925f24bc48e4db9897618326dbc0c102251aee35c86bb00d91fbe3f7808084bb)))) (q (q (ReplayFast.packedGroup 6 0xe1c37c86f31d3f1d945a74e9d836a08f26fcc3891bf12f86429893f05de1e2c06f8be09d0f1b145e68bdd05da1e2c3c48db103c2166c7434e9b870a3a665ea8aa49d2f1d6c0254e9589862c52749c8af19ad3a4633f8aee9d1f0c5c5164e8d9d16080c28d85b91cc93a2e10184331cc93a2620084dc9d0709e45be46f98a6a1d1c48e8be91d050b1e29a874712362f743c5859b0b3a1e2448e82e91cc2218c5f481bb005a0ac4744886317d207040dd81c5005a0ac42ae88ad19861fac5b888a30dea1be413c887707ca0cfc16384dc9d1339fc74384c509b20f944514e878f921f1c40d87f3023e09e41a24e858a6a1d1c48e82e91cc2246c5ee8be90f0e1e242ce859b070e3a0e3f787f316e21f8c45683fb1cfe1f1a740c2cd019628d273fc4c7018a20fa1fdc4c507f613626fbc2ef04fa37dc0784e7d87ee18fa73dc3a70bc539e629a87469cef39a411d4e7597aa26fa739c6eb159d39c659c86e5166d39be56886e515a539b65ea89649cd70c94518421384261c7a734c4c50c422292733c4c30a093986158834d019a0b2a6f5c04b1bd61d6c730417782ee0f62732c01d00320112731c2cb026e0d02231c69508c61a62730ca6b1cbf38c45ac4e338c7a18e40d88e329cbb047441b823b06863956056811e9c6319fc5764e2d831a179a70ec84918760b2c3a380bf0a3a13b26f5c04b0eb62c045ae8deb0b2e346c5894deb94d637ac7148b010562250442a8d1b16262b5c5ea8aa5070a0bbc0748a4a9bd70c4c5254de984f22ee2649c1af0681012e53d804b162d20fe6498746885b1bf432742d18dca2dd20d7c869128d012e5928e1d035e29741688315085a16742cd8af312f627145048b230cea14d458c8747123a248c48d892517d20ba4479833d17ba235472f8b710fe61fbc40e883f0096221c4568ca109b2136c0668b7b08ca3902456c5610aba2dea443c31510fb0ac4716404b8fc22bcc29a8a09138a25ec18a82b10e7a131426387c703760b343ee80cd0196134c1a5818d16f617ac25484af08ba12c40258b1f053208643ac8e31034e2c743708698885b297418a8af30a6a1d1c48d8bdd0f0e19d458c8b230dc21d6458e8ce10de22c7c58d88c71c5e38c21f4c7470a8628e2168cb23056213d472a8deb0b3a166c579897b138a28246f48e5f16e21fcc3f7887d100e221c51e85370626032c72e82d11cb632840e088a7115a22c443a888f0fb60b2c1a687e315be01241ff84af088e19ac1f4842c85a3032c1898537056217642b0855d0fc60d2c0e082d1108a213443a8bf118a2137461683e5080939762ce82b1098a131c72e89c512f61f0c0dd811d14120ac427a85370626032c1668845109a2f345f88c5115be1384616804907fe062c08a8b7b023e03cc1a58d869cbf0e1c3c486f51bd9397650489c512f617542ec84d30ac215746618e5f1479330e0dd81c1198537a615881c51cc237a472d8a3c9bd339842ea85d9147a071450489c512f60c4c0658de9101a3972730c2b11cc228f40e285370626032c166884d17e213842008ade9cc317542ec84d3147a071472fc313059a21346288e5d985a2b7a6f5cdeb1641396e1898bed81962fb46504e559642250472a8af3141227144bd8849101e22ac158874b0e9a14741828a3d15be032c16682cb185a06ec0e0834d0bb232842708e5707fe1f8a72acaf31ca62c6450489c512f6251446a8941109222ac158874b0a3a28f456f831301960b3416581b9037607041a68e550fc6395c72cc4dd07ee18f272bc4c5098e1efa72ac55d1c75394e33b8ade9ca312cc2a085e2994314dc6504e4f819628b2726c59301be2e6a725ca15139e2df2724c67f15c5387670e8e4794ba390c5904e458cd22c6a721c67f15bd39060c685ea9c7f19fc5704e3d8cd2199c52b4e3b895e178a71cc1b90c7538de18a87469c6b18f431c8e3384ce0762718c6c70e6138be64384bc9c5b0d2c715c1c10591387668d81ae9bcb2b0c1928a90835f37940d78e1d164521ee28f84c31282251445582eb10f62292714c9b31c4f2a945ea8ad69c3b2c945828a7b1bbe38745af875905622bcc52e8b21163a130c18a8e130e8e2c6c48d800317ba140c6cd87868faf1f5c48d4e2591aa178a70ecb25160a387453d4e23936638865378e1f97aa29ca70ecc311bbe0ac457984c30e9a0c1451e80cb1bd62504455884909ba0b3468fc3f71a3d37ae6f58ac89c2f081c01181b1172906be0d78b251c2e29ea70dc6c70c75385e6ef8b050562385c5644e19823e033c3ff88189c2f37ac4a088550e9a0c141928a97131238561c282ee9c27186c37888a31c1324fc3c34e07894610d20d7cde5164629ec0d78b2496c319ec5ab41af9bbe06bc5888a5b062a2d844a08c3b16c61d1a5b0c7870dc21d645868ce10de22c3c7038b0a835f377c0d78b6114be29a42948e091282384661d87c1145938263c386e10eb2299430d8ce114c6381c5334b619bbe06bc704894118762d847088b2096c32d845974e11862a14a43a34e0f881a0fd2704c73d0f0e1b847048315162e14a43ac8747163a246c30d80031636366428141af94ba0ac470788a30992132c58b897b138a28245908529062a1d1c491891b17ba1e2c3c38389070e1b843ac8b1d0de21bcc58d87f30f8e19440dd823703be06ba707c91d127e38245b0c31516c2) (q (ReplayFast.packedGroup 6 0x223461d8bc50fba21f4165892b03762dec3f587cf017e2214400841b0a3a17542ef868b0a86033c00680af114a00142158b708d1713b457f442b8a5214fc334842b10ee1f9434587870fee251220dced705622f1443e834f059602fc5bd838707121d1c57f89d916e213c41fb8aeb0956292406080491d9a106c2234ed79da2288276ac53f13f93b4633f89fc9d8f0ac47638ed1005600a44c88001178a150c769c84d18a20452768cec7128221943e98563069e1dcc6da838707120ac4768803b000e00e44ec85430e8e247449282e918a221f476081170fd60d0c2ec883d0f0e1a2411d4ed193463b3c3ed892712820d3c3b987d30ac636d41c383890e8e3b443c387e509993b461c383890b362dc45bd86a909993b3e4a088650fa6158c6da838707120ac41a787dd10fa3b040dd8b7b0fd60d0c5b8883d0b3608ec3f287869d8f1f4c2b18db5149226844ab89a7070e0e247634ecd8fba21f4765c1bb16ed3b2626580b10a093b1e3a3891d05d221f45bd8b710b361fe2762c40d09d53b06158887d05961f3c0568bfb9036047a266c7651699003e005800f09991fe64a088d3103e1fe45b8488797f6221a755c94111a6206c40a87e9103a166c3fcc3a7031a17a2222c04b088a2ccc53687f918930c4c52647f98abe1f4c499884905620d3c16580cb1499111602584450ff2297c6248eab1d730c4c51f4eab85620d3c75c878b1d56250275cc2b1069e05a41a088651d57212416580cb147d31267558a5f1d823124506897f05620d3c7618eb90f113b0e158834f04f20cfc4328869109224e43ee892b0ee606e42e88b269d833aac52f89c912fe283475e8c4995960c1c6244ebf856224cc4968849114a2f341a0833f035a1a4411d805b0382047c06282ce9d7b0ac41a78eb5177e3ae64a0893f1092308c4318e6110fa1f4c1a085671d7220543f14eb585620d3c3f487ef10363ad43e987730ace15a43f18bcf90fa09245e788449d6b0ac4499892d10922f3475c83409d57297c158834f165e0c54755891d1236308c4318bdd0ee60cfc3c486891d631d945954eab9d622cba3fcc2b1069e157c3e98933125a21245e68bdd06820cfc3c4878b04f216742cd8eb71d56147429b8eb513d226943f4881b0ff23ae275ac51d12660d3c75a83071d653ad613c884905621f7443e82cb1d7206ec268881b114a20ec348823a9d57157c3e9892d17ba1e2c2cd859d0f120d3c1588bcd067e09e41a0893711aa24cc42488ab0f96384475589e9134a1fa45b8881b023e033416784db03463a12755c8ab1c221e2c2cd859d0f1209e442482b11d560c4c4f289a11d693aee06682ce9d6b1fa45b8881b1d693aae4558e110f1616743c4827910920ac43ee8e6110fa0b2c0dd80cb1d553ade2cd859d0abe1f4c4998c3b1d6e29a47478e789d6f3adc29a853714913ae61588e610596031408f4eb78abe1f4c499884911560ac41a787cb1c020c544ec8a2116e204747088eb5823e033416784db03763a12708c4c7018a136a700c55f0fa624cc45587cb126e23544968bdd18762124158834f1cf21f74730887d0596276451081bb018a39ea222c04b070a38442228acb18932f5454c485d8b3e3122222c387070a0e241a7855f0fa624cc49689371156203c4248bcd17ba235475a8a511d6e062c28e85371c01062e4d2895b13d21d1415883fb0fde2dc43f9885d023a201c18d80cb19420b3c2708cd7098e3a1407981a30686047c0c58a570bd611140884eb78562393c1654eb59d6a0c4c51a8eb506260e145ea8a309d6b157c3e9893711aa24b45ee8933109222ac1c3838507120ac41a78bc50fba398443e82cb037603140658eab0a3a3ace7008a309d5727944d08e7a9c233aac52f8a690abe14d43e98e1112653aae1c383891d5627244bf8a0d165e0c547568eb18e8e3abe29e8a3e9d5b0c54158834f123a246c61182e910c61f4c3b988870fba3984165846d0376031426987e30fce1f1c43a8815106a188408f823b06853aae7518ea9862a3a9e1898a489d4b19ac5a24ea38abe1f4c4998c3b10920ac41a782cb019639e45244e7b858e0fee2cd8e7a858f1fbc1fd8b708097012c163875b15113a8630a8a829d372a143758a809d2f2a0c3728a849cb70e1471043fb8fc60fec3e14deb84920d0a661c5971ccd0b1e02582c70eb62cc2456cb2d0dca2caa163c04b1bd63a5c5358b5d14962b5c1638b5901960c4c4ca8a2513ba0ac466182cb108a21345e68bdd17e2396c0dd81c11c5216742cd88ad16e20e1c19f82790f1122b64568ca11d0b131426387c29cb7032c1588313058e2d6466182cb109a31444228bdd179a14dc51289dd1d360d0419f878b0f1205a413c859b16e2047472d8c2d15d9396e0b4818b0bb2047c2638e5a9cb302c40794cc381960c4c29b834d1d0a3a6c5ea8aa519862c4c2cb84c31b2e3192661c1c5167a06e44ca8a2513ba133c5768cc31d421e244a088ab1cb13a863708e87168e1bac3788b55090e2d3a743c64f08622e52661c2b1098a131c6618e870aba0ffc45384e09d0b0c4c06582b1059a21345f8884517ba1b141a5834d0a6e265451289dd1d361e2c3c4859d0b362f5455282ef05da09f407081e10fde2dc43f987c70fc622b41fd42c781960c4c29b8995144a277415887c1123a0ba4730887d059a06ec1638e850712) (ReplayFast.packedGroup 6 0x3aac0028099140a35545cd89e5017e037c6ac8116800b1f4c2ec85d50b3a0d3c3b989470ac639641588bcf0f9e001401d80391036047c4d08341022e203c4324e5985620d3c7314d9185620d3c6c88e59126624b44248c3b179a2f745e287dd10fa0b2c1a0833f18ca1e243c581bb015a09e42ce811f1032206c3ff883b019e08ec34888a5104600246ba8a211d8f150c3e04e5985620d3c3e987730ac6251c76b8e590f16250449f8945101e212442a886311aa2f143ee82cb06820cfc5bd87e70fd606ec0568ec1113a1ffc41e807b00fa05940ae80cf04760bbc3518aa30a863b2272cc7d31cb217544c882e585ca258a6c8c2b1069e0b847638933125a203c4248bcd17ba2f143ee887d05960d0419f8c650f121e2c0dd80ad04f2167408f881910361ffc403883b019e03cc11d8691114a208c0048d75013602646c88a209d8f0ac41a787d30ee6158c4a38ed71d8e1e2c4a0893f128a203c424886311aa2f143ee82cb06820cfc5bd87e30f9e06ec0568ec1113a20d4400807b00fa05940ae80cf04761a8c4d18ec98bd2045c02484b49d8f1f4c1a785d50bb23964755cc5912ad39663e985d5110a2f3c3a389d89c770fa472c83071c762a4a754cec9019e047c16781650376142428283e70f8d3966158834f1c762a4c72c8e639b6a24cc4968849179a398a72cca0112e60ac41a78e590f16250449f884910aa308c43182ef0fa60d040b285631d8139664de8a0112e635d451c4e3b97aa2b126f8cdb518ce36b26bac59b0b3a0ac41a78bcf126624b44248bcd17ba0b2c1a0833f0f1203046f44bcf8b361674158834f0fa61dcc2b1894716f61fac5b888f9179e1e244a0893f1092218c7608340979f0ac41a786f504f21bbc19f86b510ca2124495494785622f3a1f4ca0112e62bfc18a83e9110b0ac41a7891d1236308c174886317ba1f4c6da83410f16158c2ce8ec08213012c1c2810914a229544428bd514d123be2b18e3a910b3a3c34047f7900a207c5b8818d0fed210e3b28a6481df142428180b301dd1a064d2895b13d20e1c1c482b1069e28b42a18747123a246c4928c2305d2218c5ee8c510fa636d43b987dd0596158c12980c1110a2dec3e787e30fd61e1c5b8881b106a23e43f286ed023e1ad41a181bf04750426222804b021231cc34047f78bd235d424284cb01de1422340c04b088a3aa408445e1862a29222efc6f11689124e0e082ce842f02fc10ac215059d042620d8c31070a04244fc8bd513e104261c281090d02085c4da8bd51359085e1a782b110920b2c0608dad0fba06ec495887d178a1d141c38389042e24d4496893711ee2f345ee88d508961e1c2498ec10fc60d0c41a85df0fdd124e3c3838707120ac41a7856307f6178c0408b71095a12bc47787f71cb9112e1c3838905620d3c2cd87850fe62dc43e38b7b1cba112c35386210d25085e1a782b110920b2c0608dad125621f43ee8bc5070e0e141c487d30ee6158c76087e30fd63b343f788f90b36085c1a18869128e1e1c3f286ed0d69085e4248bc51b5a158c3f187ef0b3620d43e788090376203c3fc823b114a1f9434784c907ce1e1c07989430926178410b81168d0321241a782b105961d141c28843126e23544d086810aca04f42f2859714723acc6dbc54914751a06421893711aa24b45ee8bcd109221f41588bc5070e0e243408c3f8b360fec1d385631be217a2340c34f10921f740dd892b05620b2c43e8bc50fd202045b88801104223bc5bd8e5d019e06342b180af0bd6229425684af0c361a02421c34f10921f740dd82b1059621f45e2838707121f4c6da87730ac63b043f18b7b0f9e20d440f8801031a033c00280af0fde22942cd87f90686219c43488d5128e30fa3fcc68d0475042643288d3126625043e9855b0856212c422884d067a000c62887f9021200fc01d8039137a045408b80bf0bb2355428489c0821300043e98563069e1dcc6da888502110006015802900020452084c78700060d3c3b987d30ac636d41c3838507121f9432283a7091e1bb42f48db702120a663b28a9e82130e1c1c48381069e0a640e0824f1a36396428480df021208640ef830285330ac43f187eb0fce205442188f905321ad40e28d1b1cb2142428180e30212132408f82190f8e069c1a14e5997aa2b1a6dbc76515f519161c383890fd22dc440d8644910b0e1c1c283890562166c2cb85d90fd22dc462c881b10122dec1248343023e39646db47f9934210ac42289330fa6158c1a787731b6a2504432838707123aac44287f90f0e255c322c7d30ac60d3c3b98db5070e0e241588b7b0fca09243598343023e02d4005800d10ea19143124885870e0e242cd8b7112ae2dec3548765148910ae49987d30ac6156c1a787731b6a2504432838707120ac45e287dd10fa0b2c7678ec103761f8c05f89bd068620d46aa823b13821a24668441b885624cc61d841b14423b543a3441b885624cc424893711aa24b45ee8bcd126a23dc61d888d1346106a2efc6f30475106e1588747083636b4524441b8e8e0d3c3ee81bb12560ac4165887d178a177c2ad85630835177e4ec838707120ac41a783fb01021fcc5b888ef16f6397435385df0bc61e1c67084af0fef1bc434045df93b21e1452480c10f8e1884225869288570e1c1c482b1069e1f4c6da87730ab6158c76b8ec71092))) (q (ReplayFast.packedGroup 6 0x21545ee87890f162efc2ce8a2f0a6e29cc5ea8a6f056e0bbc6ed827d01c207845b887f31d0a1f1c53a83f909b1379e53e8a4f12022a1c72d855f13da26a44af87750ee20d441a98a2f0a6e379c3c58941128a22ac42a88d50bca178c23387e31c3e29bc15b82ef1bb604140f08e5709b538064f78019003a006c46e4de794fa293c4808a87145e14dc2af877506a60d443b88e5b13da26a44af859d0b36387c53782b71bce1e244a088ab10aa0bbc6ed80e103c2078c1634de794fa166c2ce89ed1352257c7028de6920329f42af89ed1352257c73c8535123a246c4928c2317ba23543ba877107f60d441a98e010f121e2c2ce89011c0b1bd4624490196e202045bd89010d5a1a9c33486fa9c0327b44d4895f07120e1c6f3cb7116f61a9c624c76515050e0e3348a80801300241c18b24986304142f24383801229741c18313001228f243fc55f15e50e0e0048a5d00122c5c004804b10fe25ec50488850d1e2c8450489c512f639641c184cf147a35d44d3c78b127e308c44e487f870a269c7028a9687c71f9c43f83e2977337fc1fd85e50fde04f46f349a7870611165908445126630ec44bc9a70e8d111650489c512f611143ed89270d1f1d1c257c543147911163e9855b05620d3c70e8ece87070ac41a7838312f627145048af30abe1f4c4968bcd17ba0cfc3c4878b177e09e42ce8eb48707084457982b1069e157c3e9893310922f143ee8e6110fa0b2c0dd80c50abe1f4c49b88d5125a2f7449988ab070e0e244e28a09186239ea108caf3070e0e247008535164100260048a6d189211140048a6d1452266459982b100960d3c1c18e59095e2d6c1088845109a1f6c5e68c5112720d0419f87d30ee609242b187cf103602c4526874b0a3a2bbc0248117022a062472a40b182ca02c408f4211960612bc5ad8e59145227844cc82b1069e1f7443e82cb03761a3c499892d126e21545e688d506820cfc0568a4d04221fac7608ecd15b220f403d816504760bbc3108aa7114a0c942648c270e9d1a3e1a782b1059602fc72c8a2913c226643e987730ab6158c6aa84ed09e22c5428e83f7149a2bbc06080491d9a132420e8e3b10fa1fac41e87dd03760ac41a0833f1d8201ec0b487f91a9512be5dc84af112e1f4a257c34f05620b2c05f887d1606396451489990ab6158c70e84ed0fce219428e87ff06821d1c5778ec1015a24940b2815d019e31440248116870711140048b0314da2ccc158804b069e3a445ad8383126624b449b884910aa2f3446a87dd059629341088df1095d08462b18210895f0ac442482cb149a030453687dd037621f451489e113321fd43f58ecd068620f413b823b0c4222942648d1b162908463a5851d15de12bc2f5810515b208445ea82f1154d0e0e5818a6d1d222d6c1a787d31b6a1dcc2b1868f10962114426888f000631441c186a90c5f1d945a844078cd62d221c1ca2913c226645bd87e710fe29343a5851d184e2bbc0248ec307c60e0c56c8bd5154d0f8e7558b71083e3ae4281862f07c6101a761c16b02c2045a75cc4ab083e111a755c16f0b2a2dc2347c55b145227844cc82b10fba21f416581bb0fd602fc41e8d5509da13c458a851d07ee293457780c100923b34264841d0d1e1fd41a18e3b90ca223417584470bae140a3fac1671d811a3e13b823b0ff21a3c3fa88d8912f24cc61d889697731f6c49388978e8e14fc5774009888a012c0048a5f112e3ae4506897f13920ac41a788c5126624b44248bcd17ba0b2c1a087890f162efc09b80ad1d8605a45dc48c585620d3c3e9877308da251c318813b028a0d04165884910c9225e5658385153238fc5ea8b2e8c6315ac3e788c2821311b4158834f0ad622fc46288c3102a017c43e82490d5221141a1811f0016003405a8669112e21d2004c4450562012c1a78109001229644f4895b1c763aac3c58941127e212461188630fa636d43b98341067e158c12487e70ffe209c3188a69145a0c2452a8bd514a118c618b86309d93006c465463184923b2406782cf034618c2764c00b015a0b3c318c631038d3aae182859714b63a3c60c8a689c77256c4f482b1069e396471d878b128224fc4248c2310c61f7416587d306820cfc12281a3015a158c3f387eb0f9e209c41e881b038e047c65d8e8380f608ea71dce59134a27a4158834f0b3a166c71d8933125a21245e68bdd05960d0419f8789015a37a271dc59714b6166c2ce8e59134a256c4f4834f0fa61dcc2b185d519d21d1c68d8a6899d30ac448e891b05d2218c5ee87dd067e1e241298e8280130ac41a78e3b00120c1418a831319d21e2c4a0893f128a2124175886311aa0d0419f8c2305620d3c3e98db50ee6158c1248a4913421d3c754c51d1b6e37fc4ab87e70f9e1ffc40d8ea89cc70b3c05680ce9ab3006c47f4ce98b2e29246db874e801338ec158834f1cb2364444e8933125a21245e68bdd178a1f7443e82cb06820cfc63287890f1606ec05682790b3a047c40c881b0ffe20ec067823b0d22229441180091aea346c502489d9cb20ac41a787d30ee6156c2b18947000a1e2c4a0893f128a203c424886311aa2f143ee82cb06820cfc0dd80bf015a13b428e8dff16f61f9c3f58ec1113a1ffc41e807b00fa05940ae80cf04761a8c7644bcf80ae2f146748962800b1f4c2ec85d50b2e164c2ad82b1069e) (q (ReplayFast.packedGroup 6 0x2e7c49580bf03722b34276857b172d090e4228c29136a27e44b5838707121f6c49c87e501df1d945684005842235ec00480ef000a377c2a48a3d141227144bd82b1062637c46ba8385176e2a5a002c5970b3a0d3c15882431076202418380051cb224cc496884910aa2f3416582ef068202b40788bff016120267358597101120ee2cb8db7070a39ac3a845d98eca2c322eac02b005a0b3a121c59d0f660d3c15883131be2219c1218005126624b44248bcd05962e7c43e8341067e03040dd811f103620ec5ee87890dde1b9411d424386260ac46f8834f048617543e98933126a24b442488f7179a2f141658b9f10fa03040dd8ecf0b2e3bcc22545d58f0a0e1415883131be2165c2cd8593069e156c2b185d50bb2175c62c8e251d5226b461289c09d533aac7058e3f052a1abc42589090e3d38964f88c251409090e1c282b1062637c42cb8593069e1d241928d5d135a258c4f889f3152a144c222855b0aee15ec3e9806d126624d44968243109223dc5e682cb173e227606081bb089511165cd8d55016e1112433c2b1062637c42cb89d5131a28745878d750a920e145db8aa08fef027c04d85e6842f156c27640ef842200243d98d7b10ce03bc4a0893f128a21241758c2310c6235452389a1069e1dcc35787d30ac6156c6da84cf05621fdc44e83411d52085c27647f7869e1dcc35787d30ab6158c6da82b10fee36dc71247f7870e0e141c4834f05621fdc71244ad813e12b23fbc51d1bfe1fdc4ab8b7a9c4b13b405f8215059503be4d089b31cd603bc404413d80b60ac409e8135059e35a61a181bb047520266db875081df26cc73587b3148e1e2c3c386ed0dd635a417586e1070e0e243a8851d13ca290c3f488090c9e10640774d698f0e1bb43c5838707120d3c46989331b6a1dcc38d810d1bfe3b9c2f44867842200243d984cf1af60d3c15883131be2219c4a0893f128a2124611886311aa2e7c5e282cb10fa1f4c44e8773037602fc060855b0ac60e241c384ed1aaa14746ff8ec10fc60d0c41a87f90476228c35189d5161e13247664867842200243d98d7b1366389443389ad1dba2702433c2111af600243d98e25066a3bc4433867d1ad1219e3c38ef10dda3384189878b099e0c940868edb101e212400088671de7306c5024ef193662a845878edd864a306a712ce2513aa3b3e33e89b89c4b0c4c3c587870a56133c7678ce10dda3b6c40788490002219c33e89fc90cf0c4c5cf81bb10fa0d3c15882cb070e0e246f88eab095a38fc72e85631c4a219a76dc38707120ac41898df1069e234c4998dff0fa61dcc3f7842b0ac61abc42687e318a20002767c31305621e2c3c3852b0dc20d3c4c68a1d15d201247678849111a0bac3358b9f12560b2c5a181b903762ce4060864f0c7a10641fb85031d7213244424ecf943a26341a7886512663b3c3b9884b108a305c34f888f0c8a18e41fb8eb89af735ec75bcedb14d53a9e26185029d471d6c5644e3f862632ac43e8b7a9bdf06245be449385620d2c2494d7b801208446bd8ad70f6636465aa867d15d935ee3d487a519d32b4c33e8ac2984b15245cd851301f211162a48d5509d63b8c06c83ef0ab201a43b2849d08b10fa635b863884230fa45348edd1d4e2cbc534834f056230941088aff0abe1f4c4968bcd17ba0d0419f8789088a1e2a612cb2f14d2364459048858f863aaa1f4c3e91c7e297a1f4c3e90d030c54747444584f23ada1f4c445128230ec3a383e91af5111676e83e9134a256c4f486810f162efc2ce84451d8e28b2222ce59069e247461187d30ee6158c67443e99dba106c222821107d1106e2af8e79184a1f4a108c2111d46106a222cedd1b221114347897b141222126c8c4cf08363964267841b1b2112c65a68615167506362f285e302be06342588dee9ddf19f45754eed870a2e1a775c4310c9d05f60be80bc9dd308143284e2d895a38b2773c18d0fd22082772c0df022907fe0ff82fa9dc7052c05c80d89cf739ec3a34ee18f160e1c1c482b1069a36ac5dc82ca9dbb3b7476fcbf316b13b7676e8e3114d53b7676d80090eb62b243d6867b163d200e40180f29db71d6c52e4ed98eb628f26d5c2b11b553b5651e875b149537a615882cb06820cfc06281691bd139ee49288d51bfd36ae1a68daa9cb7063425685e89c831d6c4ee4cab85620d346554e23813e026c04c85eb0232203c4694e1f94ce338442149018cfe2b6a443c75b16b1113633f89b881c30c54443404b895a3902004c00900962a2c4808a7713da26a44af8a7d149e396c7118941127e251442a8c2310c623cc46a8e7b0ac6159470f8a6f056e0e147618b7b0fc6205441a8a2f061a0bbc6ed80e501c202c40f081e306820d143df8b710ede08ec31086f3089a1a4a761c3510ee6092419f4eab87120e1c5b84e7b98461dd41a48a731cf628bc68d8a790a5617940c38eab17aa29bc15b830d170d3aae1c0838507ae0c945374e238012012c545890114ee396c53e8e230b2e346c53c4e7b8b26165c53c854917361d3c06f830514e60c945378e15856e385272dc0091c77379c5434e218f160e1c1c487750ee2178c1fd835108ce2df26f3cde7149d240653d8e3b150e293c4808a2f061a388271dc901149e381618c8a2e9bcf19fc53a490194fa157c4f689a912be293c4808a871cb6379c499892d1156) (ReplayFast.packedGroup 6 0x399c45280e30c461f1a430c313019610044304e758f6a1d6473a8eb512813ae633e8a909d6b307c72c82b10f6a1d3442a867d060a37947768a369d5319e452b486790ce3ada741c0cb185939ae1c386d18dde1e2202cc6d100b1396e3ac875b1639155e2ab8e5a9cc700cc01b89750afe13ca2abc0a3014e155c3084e5b8146029c3074e598eb62c1271fc57f09d938ee01f803b0a0d38b63ad8a089c4b186c45148679c3e219c33d8bf29c47017c44f4e1f96aa386e3ad8b1e9af719fc5744c5981961372433cb590cf62d52004c00910ce31646bd87b314e537c66b48db70fc637be2b186ad0ee136de2b283530ee935ee4338a85187e293a6bac4b30a82394447785e90aca37ba6b4c35118cf1abc3b941ab85d622ac0d58e6698631e1c4a0894511560bac46a8cd71862399a62cc8671c7530fe33e8a74985307946ed4c2587e211c42094bff8cf229d25dcc67b149d219e004800510cd2ede3b28b2496c31ecc56c49a78cfa2d5a433ca6d15b23a445ad87b310ce2d5a3f0c7e10fcd227602d8a4c90cf19f45774843859a138441dc1b91cf91fe60dc8e1a8fef1d6c59246458c421f1a117c41d0c8908465b08a6c800b00241088005045e1ecc56547f5927e308c46245e782d211122edc1691d69175e40d883d0c7606e416780c509a6047c452807b09a306b43fc444b927e308c43187d30ee63b0c1a086ad027618c2121c7eb107a0d3c1588242852b0d3c42287db17ba24e43c387d30ee61bb42b385690d5e382a117c0050097012c596410d9b5a18c2025ca5f0cfa2b82002c211001235ec1a78005009629642af87d3126624b449b88ab101e21245e68bdd11aa04343c48295031708bc52e410d85620e241c28387145a032c29b818b0595012e0028d7b04220024086804b052b299c3d98a54809729740258789045f1b94421413d9846214a025ca5d069e012a086c0050422002452a87b3070a29441928d7b021a165c60d8a5a821b0d3c5338a5d1c3e012e49f8c230ee61a8c42140059af60d3c10882b100120014025810d0f6604f4117855f0fa624b45e68bdd06821e2c5df878902d2112a117ca39027b0d3c158822f158904361a7810d027a16742cd82950abe1f4c4968bdd0f12112e4d089e5088b0ac44968bcd067e09e41a089331092175404087e916e220f440d8ebf098e3a1408f81bb1d750a560868a38827b0d3c158878b128224fc4a288491846218c46a85d50fa636d43b983411d861fdc2b1855f0d3e1f9c57e87ff0d562bdc31d81b91cc504361a782b1027a1e2c086822f8abe016c10acc670fa50436189810d056237c44b989bd1ae904f6189810d056237c41a78941127e212461188630baa016c5cf887d0fa61dcc1a0833f15fa06ec2b186a300bb1fac760883d1d05012e1a782b100962b142af87d31266212451a805b8626323a025c7b300b6017409e8a3913ca268452382b1069e1f4c49988490baa24b45e6893511ee242445587850b360e1c1c48eab0fe604742228215018a033408f834300961abc14a822f0e3e3a143e385db114a0f9426c404b85621f4c4968bcd069e0e24066859b1d560474062811f06860e1c3f48821126621242ea893711aa24d447b844b009606b426888a4888b0ac41a785d5173e0b2c43e8e6103760314225405d869e0ac4189810d00ba26f42af80cb0fa610ae63382ca821b28042af80cb0a6e388a02ec2b1062637c41a7805d0fa624cc49a892d109223dc5e685d5173e0b2c43e889c80bb0ac41898df10f0a166c2b1855f0bae25cc7548afc80b70e142158e6b10762684222893711aa1fdc4968bdd0f0e24cc42483870712043402d805d092604f45dc8a390a661fd41738ee7113e179c38e84b48feb1bb4523413d8abe28e2086c445126e23543fb892d17ba1e1c158834f126621242ea8bcd0fea04f408680cd04290436158834f109217541c38389021a30fc77385e4827b1e1c15885d5070e0e2457e8ce10dda3aac3f48837104238b409e871d0bcd1fd62b287f49077111449b88d50fee24b45ee8933109221f44d0883a8fef28042af87f690770d3c158884905961e1c2ea838707121d4428e8ee10fea2ee2404ceab1cba39a43e147f58ac6157c70586ed15f911161c38389069e1f4c6da87730ac6157c4b98a01137a2bf43578e0b0f9e1bb44108787128a23540868e5a88570e1c1c4834f05620c4c6f8842b126624b44248bcd17ba2e7c165887d0f0e06ec0658a01137a2bf467086ed1cba3aaa215c2b1062637c41c3834f0fa61dcc2b1855f12e628044de8afd0d461abc70587eb0dda20f43c38941127e21244318243973e1fd46b440059af61db41088009000a1ef412185930b2e25b44fd8ac9158e15242898a35088a0c4c2ad857b0fa624cc424892b173e2b341f1c1b9172d090e51a84cf0626269c56489b513f225ac18984cf069e0ac4121842b0f0e250449f884918460b2c3e980bf0ab613b46aa8ac30a3a0f8c563442b936a27e44b582b1062637c4267834f0ea214742a48ac7158610ac499893710920bac46a82cb10fa23bc0608e0b1d9a123c322c4c90a0510ae02489b513f225ac1a787730d3e0f8c4258845111e2f343228eb90cee0fdc31c8acc87c71f4c2b1834f0ee601241c3838905620c4c6f8842b10fa38fc44682eb07c5090e4fd896d069e0ac43a482430596))))) (q (q (q (ReplayFast.packedGroup 6 0x16c1a087891342179a003c34f05621f4c00385670ad2211402d89a114761684649429991163bf414c8809069e0ac445b84f70532202400388450b45001e3e985691ad2159c3f5883d069e1dcc35182b1179a2f742ed833f1cd6001c11d45a385321f4c2b48d691012159c3e788c9069e22dc15885d300b60b2c26984d5118a3b0464985a3068200fc01d886505d6141a462c16902da0d04432885505de23e245bc07d00f201fc75e429990123bf414c480985623bdc5e747f58372174214cc34f0562174c14c88c509ef24cc496884910aa2f345ee8b9f10fa0cfc1a08e6b0f1206ec0b486e5047620f4040803b05de3bd214cc7f5177d06be02e800d0ba606bc2a68299062619f451b429985620d3c28e8bc500ae22641098299109a1f6c62889390c4a00ec01c89a10196045214cc38707120d3c158805b1cc22e7c165887d134206ec0628edb0c4a31d416342138b3e19f463741af801a01740d7821306260e1447c42138f0a0e1c1c2834f0562258c77a8ef9053224cc49a892d109224245e68bdd1cc22e7c165887d0376031427b8ed9042513de1c38389074e202214cc385069e1dcc351829915a21d9456442998f6a13dc5e18298835f222c006838500ba0d3c15888b7035e24cc42482cb017e386c27bcac910f22a5a0d7c385116e3be477a8963070e164c1a782b10ba61f4c3b98d690ab61ab43518631026636ac0a28141027621144268bcd18a20d0c0d7859f1d5620dc11d81ad10ea13dc27e811311f328d43da8eb2916f2b1443c8a92835f06bc6aa8b9b092702dc06c41af8bb22c1202ec00d13aa263450e805d035e15345238afd0626124a0d7ca1d131a27540d78c0309270d3c1588493126624b44248bcd17ba2e7c165887d067e0d043c48bbf037603140b482790fe602043e3883d1ced124e1a782b10fa61dcc2b38569128e1fac5bd88f909261ad44958845179a2f7419f83410f122efc0b4827916e1124e1588243109239a416580c51d99090e43289411de106be0d78313148d06be57e834f0562174c0d78933109233a20d7ca1d131a231202eca1d131a2754006834f0562174c1c483871d3214742a6854b148e2bf45878ae900b6032c2cf8e75109a1fbc4998c51103a1f4c6168569031d00361a782b1001a14742a6854b04862f140d7878b128224fc42482eb1846218c2ea87d30ee635a419f83410d5a1a8c09d87cf103601741898a391bf228ea0d7c2b1069e2f140d783131342255c51c8a3b116e28da0d7c38505620d3c5e285d300ae06bc499892d10922f74769805b1342124c51d4ed3958a2a4c627c7b517a92f1604d89e51402313c4fe41af835e226202bc02b0052015c5e28ed312ad06be3e9834f0ee635a477986ad07121f3c0d78821007600e44d089c1031e399c08b88131179226633e8ada84870d3c1588a4715fa2c3c574805b0196130c422884d00062fc4281843d09b900361a782b11dda090c3c58941127e212461188630baa1f4c3b98d69067e0d0435686ab0d4604ec77e87cf0fd61f8c77d881b107a0c1c77a8f011e0608ec72b807b114a047c006866511313c0e42481bb035a0b3c26988a49e0304ec77e8eff8ba618c277ecc1d13f13bee424805d85620d3c5cf81bb0276175402e42439dda222c1c3838507120d3c1588ef51df2090c499892d10922f345ee8b9f059621f43c38ce103761bb45b8883704760d0c09b8e5c9df327e443c89f084870d3c3b986a30d5a1f4c6b4838512c63bd41c38ef31c161bb43c38941127e2124431824292c7258c77bc87912d53bd64da8879135906be1a787d30ee635a43518ef30d5a0e1c76d82950dda090c0d787869de736ac4228bdd0e321e1a776c34f0562174c4ea898d143a3a643c58941127e308c43187d30ee63b0c1a08eed18070c1c6014eed827611b43f588f90fce21241a782b112562e7c16586b5037602b43e38e690c613a661c28c0395422b4c43cc7b5178511167768e98846708cc4968445180508ce261834f05621f4c3b98d690ad2159c35586a30f9e1f9c5bd881b16e239ac4a0893f05d62294431833f068208cc08f80b1001a141c2108878989f032c02d8c4f1859324e1a782b11d7a3b046498e6a8bb70d3c1588bcd17ba0d047358bbf0bb53bc619f86890f1137e60588e66916f130c2498941127e0bac6118503083e1892249c29509860e143c38ce10dd61bb42498625018a24cc6fc88b69ddb19ec7774ed98d5a3b62770ce1b164118963e98d691db5124e755834f0562124c16781bb038a3b6c3e989331156229426f83e50c493b6e2b485671c153b6635182429d9f21a449c4ebf969a3aee3b28b209d3335ec5a94ce9859602fc70d8b1e83c7078c75b486797e223620f1c867001233a40f18d919d462b5a0f1c1e31b213a261f784129c3715bc27641e383c6386a72ccafb15ce130c0658e8883c730742a582b11db20c4c75d82e1070a2f3c72c8e9903c6250275dc7b517aa38a20f1c8550b42167c7168e5b1c520e141778ddb007613f407581e303c21fcc32288a49d33396c3728b751c531d6c54b4ce99c5233a273ac0490986032c18982b11156203c42488a509ba04541668cab10fa0ffc1f280e31d9538a643380091c3e39d47144bef88022fba714c7b51c522504175874b0a3a15342a58a4b16022c4c2618cf31d313ad673482eb0986) (q (ReplayFast.packedGroup 6 0x2d343358219168a077c430c6fd0ca1179e3ed89390fa60d3c3b9846d0d3e28844c88385070219ac5a2863b0bce031c318469186260d3c1588cab173e0b2c0dc81bb017e030443087d3125a18ec51189930dae1604348486185620d3c16580bf173e06ec0dc85d30ab612243b9892d0c761a465ee8bcd14422764511899313221edc1c086b70dae2d340cb83d902b21cbc08d860d0686164c3c386f30d223aac43a84c90f85122643e8a21132211b431840e186260d3c1588e3701c2247461182e90fa61dcc2ea8cab08da19fc4fe8630834b06942448ad49087247461182e910c61f4c3b98dab021106960d288049013290433a8a48900b201457586771675201633a8e48834b0694401ca370cfe2922109c033006e13ca0d2cc41062606943ed892704262bfc56d85d78a8a1d1a109c00903161edc07981a50fb624e43e9855b069e1dcc34f892706260cd4109880309da13ac05f8ee30bae0d3c3ed89390ee61a7c1c283810c7618942a28b2090070d3c3ed89390ee61f6c49383611c6e1a7c3db8385070218ec31287f9817e3b82312c7db124e38dc75285e780921f6c493884d18a20c4c71b8c2d022a2a8c0c380df07b2360c15281d8842715cc31d89190c7210342768ee30425175e2d385d70972181a2edc049062630b408a8141031e02cc401881c84271db457582130e8e14c456e88c70bae115c3b586fd0d39175e2d38765088b35342ac436f8a2e128428c43618a8a14bc588421395d619a457241a58012062c18980f307022e7c0dc81a50c761edc2ab86d70b0211120d2c90115fd03ce1c2818b001203cc3d881a51c4d078e2a68bc2834b0e1415881a50692084c5d0851d0a96078c51a8ac71586032c02d84c3109a2fc426e83f70802383456641e38f620e041b08e6d0a960d242e9875b17ea1d640f1836f108a21345f88c51147a147426783130196175c2ed88750c2a396458645db898619dc63745d795362b8c19280491dca0bf21b7c05b1479078e3d8874d078631c20d2c3850562084c5d0851d0a9606944b689fb146a2b1c56183130196130c0f18acd038a2fba0f1c7b10d8e1e042fe8d770e76097c31d41a58a9614743d8838106c2078c0d2898512b225e44b881c510c106963d8836f034a1e021b7c7b10eb6315c0cb83d7064a2a5a109cba10a9a084a079c18b001203cc1b78e5f0bae2fca2b9c40f0c710f962b98a0b07c9175e33a85d706920c54158851d1c6e247417487f90591168e2bf85830ae6282c4ba8bf515890dbe72f8bf307020dbc3008573159215cc50587ab07b20a941f2c97d1aed0dbe33a83e4834b18041ec82a51aed03ce0c58009034a3b7c158831501e60d2414a8a4b05620c541a482950cea0dbc520444b897618421b7c7ab0aae0ac418a8349052a0dbc2c18573159225645fa436f8eb62b243d58557136e168c5fa40f3862a0ac40798675052a292c52087ab05620c5414a86c708961e02079c315070a0e2415885d3069a19d41b789dd132a2cf4525853d019638dc48e892517d20ba462882cd037603cc2ad85da81e7032c29e8e7f194620fc74280f28bb70e0452580cb05620b340dc8ad7144e265c31d84458f6e111436b436f8cea0dba222c19708890dbe3d5855706de175e3ad8b1886df0c541c0836f123a38dc29e81e314690dbe3d586c70f02156c158836f0895078e3d586c70f0226dc0f1444b8ae628f2221c2a507b10dbe1748be90a7a032c42141a5870a0e040c58009034a264c5118b5915fe2a8c56a87ab0afe13b42218bf506de12ec30883c509260bf2221c7ab0f02112c62b41a5831600240d282990b26110c71887ab0afe398c2ab860709762fd4244c67f1585110e2c98e310f5615fc7318e3f0aae182c63c878086db38b451241a58702062c00484430cea06945808a0312ea2b1457b87ab0d8e12241b68bf51aee168e25d8611078e31c2244c7ab0f02078e6bb82a507b2180c39d41a5862a062c1588009034a38c43d5857f1cc6155c3be8e1d09da25040a987870dc21ccc3988261097601b20d2c675034a292c2bf8488834b19d40f18e370a8a06920f1c3150562247417481e3059513de152873688870d2433f844289131eac3c086c71481112e0a7844587b21cbc30844438cea0a640d2c1a515da0f963d587810eb63582079c805103e03cc0c7811285332c04109c75b15e5078e05f84ed034b15fc2b78b22831700240f1800714ce0694109818b12b627a41a782b1128224fc4248c2310c61f4c3b98d69067e0d042b385690d3e1aac3e787eb0bae298214ac53d01961f045c682ca8497148c73342338346091411d421392b627a42e982130317062c3c44213869e0ac422541a594ce26944ad89e9069e0ac41c28a5114aa084c43c851d0a9a152c5168a5914b6295c06584c3034a1e142cf8625126624d445588491212328c26e82cf1db61abc12584430e3d069626180cb070e0e241a782b1052a0b3c11987f30102189449988ab05d63ad445284dd0a06069420083e5084221da119c6ed083e1222109ca691d52299a0d7c1a5038d017631881451c720b3a006c76514b9001e0f182b10012174c222800d00ba06bc14c851d0a9a152c00389570626015a003c2b1069e14745e280070626268451c8a3b146e084c2d08232800f0ac41a7851d178a22641098007126624b44248bcd17ba) (ReplayFast.packedGroup 6 0x314421f45cb819614944578ca289f314ec66e4279822a214417842758f661d52109c42b0ee5078637987ee82cb0e34177816d0f15009e0138017002a004c3b4825881cb0d546334037871a03941774035806e00d43398c32826f23643a18bf10fb6137431982cc8157077c11440338a461d1a013c0150026005c01388991219009e4b48b8112ca04dc013896100662e0c4c9403392ca2e0401389611336172c1c282b712a625340558747123a246c61d8c2310c62f74362878913662efc17782ed04fa05b4040883d0065041e2b3877080670adc1c28ec30066005c00a8013006a0b7416f83290692232c3b9833f03c2090c11d40ab8a3a005c00a80131aba2e344ba40278ba6266c1c282b712a6253400b8015004e004c1a7895904ea23fc13c80ab059621144248bdd0d8a2f34499878913662efc177827d06823b0c3e9877302da1fbc236813b0fc502ae1a78385056e254c4a682130fa63234499892d10aa2f745e682ef13662efc1a080ab020e059427c8df68427147400b80150026156c26a8213122509e61a78385056e254c4a68027125e1d1c48e891b18460ba44318bdd0fa63b0c3c489b3177e36ac2368de90c6109d64ac834f13360e1415b8017002a004c60e854b0a9a25e44ba88db01d2032c34841379702266c4b48965070a0adc4a9894d002e0054009898104ea23741a7895b0fa63234499892d109221545ee8bcd1b622efc1a0833f04f22dc408e813712b30c244ac413785960bbc09b80b084eb2e044cd896912ca0e1415b8953129a00cc00b8015004e004c01a8b8305ba0b7c47f83050692236c2a18747123a246c611886317ba1b143ba8db71d860cfc6d88bbf05da158c3f182750fdd21ae1f0844e86b31f3c4358358978710846be4b83806600d45c14b8d8a7a236a2e5c3050616172c4b04b8386560b725c0c017002a004c3b0825894170e246d74295862e0a520a3c1470286335a4efc6ed0b361e1a4cbc34f125d25f60fc83990601258e1c5827d0f11256e00b80150026156c2af8d491225251e5df810a8c53308c314877089af135c16649278cea232a314cbe9114618a426c490b854e08b2480c54b0f8b1ed43e246198c9e194c38382068c2f185c30c87be91f308a411682830559232646c88bb1af923162618525019633c467948c18cde00921fec40307fa2dda45fc875125922de28f84c319e62e0c6504899802e0054009875b04b122162a384ec8d831b0435f806c90fb01a403386dc86e70dc41b9806c90ef216c3a1484b8986149462c48438986149406588af09b9202629585951ba920160748a4c900719645ab47f98a4a328a348c2ef0c4b2e0442945e784ea069c11c45e183aa1b0435f82d905ba054c03645db941e006c00c890a8bab0d5435987728ad7186415988a289130c8417d445d82f203f21f6c2ef04f60bc21f1c4c9083a141a1bbc1fd064e08a20d2c0c1056a0b2a084c7b317a903ce27684ef02ae30d2070c0f30012069440280e1021229220a0c01b003a010a084ca21132214741a783890562174c18981090196016c422884d0fb62f3462889390fa61dcc2b3856915d601246168115031e207440f881516f602c46f54109862628844ec89910a3a0d3c1c383890562174c57f854715d62c440248109126624b4424888d179a2f745cf887d059632ac0dd80bf01822c842b784f107ee050422383a71d56382c72e87c308ba132431083ec8283107420f8884821301241898a2113220d3c1c482b10fa61dcc2368109108a21345e68c51028230b408b80c708da15ac31888bf049220540588342828305040c7881f118215aa084c34f0ee61f4c1898cab09110386313851d070e0e2471b80e10bce147471b891d18461f4c1a7877305d20c546d582b10baa218c1c485d313ca0422070c34f0a3a0ac418a85d3052a03820d2c805034a29242f081a58316002419a80f30eda06941bb87b7069e0e1c1c482b10ba60c4c1f182950196016c4ec8a21108a21343ed800318a224e43e9855b0ad22bac590853b185a061c0c7860b103a164c2d387ef1622107c75343e3801203cc0d28313069e0ac41f18aff0bb624cc42487f90595176e2ed8afe87c70c4c0c58009066a03cc3b681a506ee1edc2ab834f0562174c070854512e22b6c2ed8933109238745cf858107c5176e1a7876d066a1f4c3b9855b0d3e13b40a9837d067b099431d41a581e6062c00481a5067a18942ed88048c4b292428e8387071238dc2f3c91d05620d3c17485d51342279475645db8a3a133c1a7838507120e0415885d306260a54065805b15aa21343ed87b717e2314449c87d30ee61a7c2a88aeb09ea18942ed8e7d09b90cf60d280f3067a20241a782b106260a5402d87db12723aec4ef433d867a200a2f0c67f146d0cf60d284cf01e60d3c1c2838103160ac40048313052a032c02d8a2315aa21343ed87b718a224e43e987730ab61a7c5908aeb0a7630b4312818707b21844305829f097212ec2d6801d049f104432041a581e6062c00481a5100a14742e9824f15aa038451a424f8c4e14741a783890ba6093c2f08a491c6e255c4f28842849f189c28e834f0712174c189824f15fe28044b98e37123a308c17488630fa61dcc6558108849f0c4c3db851d069e174c2a380e115d62c44024869110961f6c19e89390ee6179c0e086a9049e))) (q (ReplayFast.packedGroup 6 0x13fc6ea4d4593d627fc33e8d449d5b19ac4ff44ff89fe33ca0f6c1df03d907d60fa82fa901310944044ea9803e06c45e74e99855e0bc22bcc7990af13a2e01184349a7b37545034d2b9a5634f45114d479a2227da695c9ff13f6351c3d98d2a9a8f27fc4fd8c2f1a8d37161578dc49cff008406c4e5f992e1e226c7c55f0ee1351e33b89ea97d7165c261855f17d6140a69dcd3b1435330e28f8cc29a8306c40ed4d3f810602140438d3b8eca356a686c0a5014208b40d8822a99fb165c2958b8719fa3752073c0e713fd331671b8a1e994b073c31d458f814e029468c40e781ce27ec3da8e7f1445155e00f812e81cf163c0738a03198a289c05380a50146155c306851d0a9a164c51189ff1cbe16ac5158ca5143e27ec651891d1236308c5ee87870f161b841c0873707b2330634f8d8e994b029c051858f0c1a397c2d58a2b01ce280c2ab854d1446279c2c9851d194a246c5ee8ce11a75163e073858f140505ae3c5816b0a09328e05280a1010a020c04387470cce19cc33f8305142e284c4f58c8b045a27cc0ea830b1c012fae5f588b4989b15a43ba4c4b8ace0ffc26c4ba9814e02946264579814e02945d440e79a8e15e405380a50146039c50f8ca30c1a164c6258cc1014e028c2bc8ca30c1a164c0738a1f0aae130c4f3852512820bac67989f31a1a34ce08489fa9a1b13d426785509947030c26785790aae330427a855081cf039c4f78d3313f5039e4f38cc10a4a130c6628a271a1a288c652891b0006039c42e8bdd123a308c5f48579133a029c051809712a2328c072855b0ad2159c5bd860d16e2164c37787869a67279c6608525098633145138d0d1446329448d891d18462fa42bc80a7014634fc2c98d330c1934fe0018bdd014a028c3c58cf3070227cc18e83da9a67156c7458d409a1b1c5c66085790986279c29280a70146030c30689ff0b2634a450b89fb1822130c29280a50146021404180871c0234344f980e919e60abc18488bd087e216c1a48d33170d34360438085010638043c180a50146339c192818b1a1a0f6a677c0df0da515e62bc8d3f144515e64f38cef062227ec2bc89f299df1d14677855b1982130c4f3852509ea133c05380a30e8e246c0018e9913e633cc2c985510c113a963778dbe9d3327ec2bcc7b70af2287a073c0e70b42141273ec3231b1115e605280a10cc219ec2bc485d80062f7442e4e598ec2356a684c1cf05bd33be6778e5913fd32963a38ca51a1139660418085010e356c66084c313ce14946628a271936284c73e8771126622ac26c8ca307ee27bc689c63d03aa344a660c0a7014602140418087140e247c6608a230a963962746c941127e22ac6118e8b98421362687c3f7116533066878cc09cff1edc5c14e7d8d4634ea660c91f140e029c0518cc09cef27dc73ac7691ab539b64f38305062e0c644f78bd313d539963ad8d5a90870c4c4214e6397ba337a72fc0850106021c6ad4e599cb2182272ec2dd016e2f3a0c4c1890bc939662d38d5a9c47388c25a4e378cf2288a718c6a318bd389e3318a169c3b157c6904e0d914637e64298b869bef2f746234deb886a193a6d7c1df0ca530861fb88b30ee10a061c8831d00ce35e40a5814f068e0f4c3b3828118420b626bcc31d05b535de15387329adf0c9c3a644ff8e8213fa4a9c2ff12a60bf26b0c1551902357601080da99f30b7416c815319f10d8e1b1836500d9352616e82d90c7618f40a9847d19f309a403646d184e21b42678c7710eea1ab41a987e282530d7c094815899d30a441da80910e2533762a484ea992711fc0ab806c894f1c142d784a698f30a0c39a486d83f619421c7c34f06aa0e3c43687e2895723bc2f185e5095604fc5be4c678f3a30ba487c9f30036006400e890e98b31eb4153873a91f715bc44246b580be23ec35a4c57870a2dd417686e110e1236e4f3801b003a006446d4c2986e60bb417781e501d2290a1b9cb0b18522aba009c01306e50506009814080b3004c02c46c180261b022f0c0130bc103ce00980f29883004c7454c3580263992619c0131d19300e0098cf88117004c045408980260222021c01300850236009808c808b004c02249db8026276a023c013008d2fd60098d788daf004c36b4bef802635da35dc0130d752f3e0098d6e978b004c62b4b9780262fd25c6c013172d01b6009806c8d87004c3614b838cf2287a5c0c47d082526de0a6812e847b096c11e499b85b60b7c19681da9327069c0f749858b2e178a0e1c507091a1412089c0e70a0a058c08941bd838606f45bb498186460e446c44979837e0acc16648ff86460c0210ac0e90225078e07d82fc806b1ed40f14027842a2e7a00bc17901fd0056391860c802726dc4c28035004e005c00a801312220c9419188fe92e303ec181496d8b3e1bda460c28307b500d64b8896d006a264c5d78013002a005c4db88c1130925d637887888fb3037c3ec496989721cc24b2c0df178125862af8cec92b7130c28349598c3a187c3e3416182c2058c3c54285850a0ab24a9c28d0411249e104830291ff249c47f494d8576131c45149478a4a33ca489c1fb0ca923762af87d29197209c0e348c38a721d1a457c82d03dd22660e08eca806b00d44b848518dca1e222b6c7cf118615b2348c9470f15009e013896c887f130c29280cb10860b2c422884d0006) (q (ReplayFast.packedGroup 6 0xadc5374a178986284e45f8770941f2aec55a8659156d263e4c78a508b23019c2c84a0795761aac55a4a038196030a4ffc0bb025d27ee32e865915d127de5428a810cc629d20a0c0410032050243fc87f162d108e0fc82fa81db130c28f8d4b0e861094211885b01d918963128b86921b010400d801d003224324f7cae50cde2d0a4f5c17f1721279e14780a2933b03ec28a40a38082028a4bec2b718ad038616080e0800f0834003418b8f06062a002c2c10009231615788c4831b37fc0c6438f86ae0e3a070c20d01c1001e3c18006837b00b40de41ab8a4a06aa0c5c2c1031500163c18004918b0c24462495181363b9a48fc9871c9515ce364857292231c1c43648d7864625f22c7c5471c7d134612484d0847b0a2474e41b3836608f222ec0bb08b9162e020801b0032007446b40e78082006c00c801d1221005e05d8016814f29a40fe8b44814b01045bf40a3803630d2050cb0116ba330c5894097902622c2043c55f014502162af8bec81070e146ed40658abe35c2020c9ff008227ea031c0bf09c1010648f808500c6021c03280970142163c20880411952162c50f86db0e261ea468d843501cd010604b80a7014a01043d9873a808302140418087143e34fc50d80411cca289a020c6a30081163e4a8891f07de028404280871952162c2c78a1e92a3025c0428083010e25443d987a9143e289c02086a31a7525460118d2b1426025c031874d0c760cac61781d88b1f1c4c073c64f1c4d028604b879d014e02943ab875f144e286c64a8040812f288c04b8e3713cd025e05089ef1c6e287c04b87ad0eba2e9a04bca2b1c6e287c51180e7141e14fc4ce8097010a020c4a88087144e0104651891d1236308c5ee89eb14361a9c354858f0f121e1c2cd8d5b0ed227dc4f9cdb71c15163e02086e10b1d27ae5118e37143e34ac5098c7b1a49028651180a113d62e0c51380a7014a1eb439d49eb99522e0a050ca23014219e44f3ca1f0f422ea2050ca231706039c5078a23145614fc651891d184636d448d8bdd00821a7c0738a0f1a56284c4ce80a7014a025c4a8867f0cce1cd44f58a170dc231ec05087890f0e286c4f9838b0b36167435486a716f9247e6958a130c7232a450f8e371a56284c31c8ca9143e389c5b58a07123e3374501806300ca34ac50986391952162c36d8a1f0c7a06e40428083010e33147008ccb19ce27cc3ab8a2b14361b9415780850106021c4f380cb06120b344228bdd16ea39da665c06300ca34ac50986391952162c36d863d010a021c71a81b10ca21d5c3894cc59a56284c31c8ca91a26287a5b5cd2b142618e46548a1f1a2613d46658a171a56284c31e8cc519fe018c03286391952162c36d81b9010a020c0438e011c6a339c4f982af199e106421a802116d6280c26189e701960c246be8ce30599333e04280870ca6193c10e8ccf0e2533fe0438023036233d621a8652998b34ac509863919523312675c1b10ca5332e6958a130c7232a467a458b9a56284c34f86bd0b1532de2848bb518c932b600f80d8995334ac509869f0d8e162a5b7cbcf1cba007c4a9458b8082289a2bcc021025d028e7468cd0808327ec0518041144632b44f589ff176233fa020c0a30082280c0738a0f0abe34ac509853516de24cc4558c3b0af2162c05f84e107ee18f416b8e6c8b170c146958a1305ba07544f5831913cd15e60738e79141d028e2bc89fb0082280c0738a0f0abe1dc46548087010a020c70080411406028c4f9830913cd028e1828087010a020c70080a313d60c4c4f340a38b1628ac0848a1f125a2f7449988491156039c507855f014a028c6738ccb142e06e437587890702279c1e980cb19420d243a082ce9953021c04280831c02288c18b89e6814302940508c8a96df010450180e71b1e283a2bccd47010e02140418e010082280c0738a0f0abe0d3c15887771266212416580cb13cd084e29a855f16de1d1a061c34f042501860658309059501060738a0f1a56284c6888a2313fe15e44f38541010e02140418cad1c02030c6548a1700c23554503842109e210346758a2b0b2e32dc68680411a7a037c2848d2d116901860438085010639642bc8d11144632b403080d9016e32dc69ec01f01ce283c5158087010a020c2bc8d11144632b47008ca9014a02843a8822b0a92082c50382fd0702319449f8d2d984634e46a34cad9a56284c05280a1195934562cd86f69a2334b4654cceb145615e46958a13014a028468889f71952288c67389f31a2a26cc49f8c231a7227bc656c1d5195934e61a78772995327fc2bc8d2b1426039c50780a50142021404180870a7e34e4182822d045607540fe8ca91c0134e62bc8d2b142624bc4cb834913de27ec0ea832905b12dae6958a13010e030c69c84f1081a010421a8b6a9a7334ac50980611a72139c5b280d89a7301845f280d89a67355405b8b9a8af327ac2bc8d39144515e64f589ff0cfa287c2bc8d3313e515e64f58ead142e27fc33e8a1f0af228ac1708d151d66077c32886530dc210643c3894105d6351428e85491a7a279a759c9eb1d5a285c4ff867d143e15e451582e11a2a02140438eb30dc2193c3288207004610d42a48d449a2b030c0738a0f0b26165c5038d551a2a2e6a759c9eb1d5a285c4ff867d143e15e45158787128221541758d450a3a15244f38a07061a) (ReplayFast.packedGroup 6 0x29da7f3c2b715453f9605b80429fc7157c5944fe186160c5c5184fdf956a2dd454d4fdd9fb61bac55089b315753f6e55b89b315393f665898b01151230ac5254fd7825a02227eac6ab1a713f4e32d8b469fa3074416c4fcf953619645504fcd893e35327e5c34f06853f2656c8fc7958e33445654a1b9aae286a7e2c38515253f0e51d852d146d3f0655f838515493efe2ac860902e23d7a7dec29f0e6d3eee5668fb991522b427dbcfb70dd61b945a04fb796861bc45a54fb586560b6a7d9ca9b061629fa7d8caef16ae19e45ad4faf96262a245528dc514953eb654f86a315413eae0048ce29f532af43e98a86913b29b444e8a8a9f4f15d40364f799f463de43b84fa59602130c5894fa38fa63e865428d21150531ee5378c7b16e93e7e0aa815705bd0ed604883b49f3b2abc0748a329f372ab4581818b14ed3e6629e852314753e5e1a78a729f2b39b416d43b581260ed27acc2a51eb13e4e1b182de9f232a6c1888a409ea72af45a68b5916a63d4c5434f8f8eea157c57d8da915f93e3655b8a530cca2aea7c5c45d0a353e265608b5d15163ddc69c4f7b9ef62c0a74bce9715153e1e23883f108213e164ff855886e72a541b98a5a9f0739b416f4f81957a2a1c15883409eff2afc5ae818b15113df62908d289ef72bbc2908b1492af034405e40018002255a7bccab90d462aea7bbcb510d462d5a7bacaab156e3dce3358a529ee32b6c57c866315f93dbe30d8df312e93db67b489f703163dae5558ab70cc62aea7b4c00915812f1e5e389669ecf2b444ba8ace875b024c1d64f658de21e327afcf5f0ab131ee63d8a809ec72a9c1858a8a9ec32aec0618a849ebf3d242764f5d87de10d27adcb3f15de19bc5ab4f598f5a1cda7a4c0b91e9124c64cf8772882b105420b802112613d5e034806b06f53d5628584349ea71a8c69c4f51933e2cf45a786a116a93d3e3c587891e621bac7994f4d8f6e1cda7a5c18302f615627a4c14b025d3d1e0048abe977b0ac45de4f4595f6186c57c4f439cda3d0618e82d89e7f2abc2618aac9e433c8457b4f3d92821e2a2efc5df16993cbe5768f2f16a93cee59a8f398cc62b8a79bc32d05b13cd65ae8b130b2e2cc2791cf2316113cce594859716153cc65ab8b0f0b2e2cb2797c663168d3cb65a1842115d13cae5778b570cc62d2267dccfb166e186c59a4f2996662c0c28f8b149e4f2c54599806516053c965888597165d3c8e2cb8b269e43157c5934f1f9e3e3c8451c852b15e93c8628f8525147d3c7e5838af10a6e28ea78ec2af05d93c6e5488aa10cc62a7278cc7711e2f2b1478ac55f15953c4e23a84109e2315ec6aa4f0f80d201ac1be48e180362382225c7b708953c3614d8f0b87320f6a27fc8b510a613fa784cced160928ae0e48a2a9e0f11ec7364f05857e21d2781c0cb14dd3c0607b851a919b0fdc5b245a585ce23342d24efd8b8a170c0514efb89de257406c4ef98862011a77bc53d0a7228da773c43307360e647734ef58d561dc260ac32318293bce0fe832313d639f2470c019003a2382778c0f90a353bb61cd80a5063a0e640a082fe9dcf006c7694ee58e721cc413182a89dc3209c3f34edf8dae1cd276dc7030f421e4a76cc31f1b113b4e21884330032011a48ac01d0032006c48a4ecb840a310428d4ec98e12279a3efc7df00993b060aa80da9d7b08ac114825f05593ad618f84229d6701b420784ea9d5b01a40a784bf0c112f3e5e780db00ce076a49cc81312710aae12f82aa892f125c21a4cf983ae33e431f4e9d8986352a0f0c6f503c139de29e87c09cdb0da41b3806c9ccb15242894e4b946a0c445474e3f875238de10282fa9c0f194470386528ea715343a9433b928224fc47988a506761a521aec35f06ba01b2649c4211a9522463c48bbf112101060208c9299f3010467c4d4980823522009c0410025016602080588d83010436045e180821782079c04101e531060208c40986701046194c038082300a00dc041003500660208018803b010400e4bf580822fd236bc0410dad1aee02086ba98fb010463e4bc580822f125cbc041172d2e360208b8c809f01040274b9180822e42036c04100d91b0e02086c286b309541ac4e27808215ec2bb806c9c471d5c3fb4d7184ca07726acc26705bd351e020801d1ab135160208bf50db534fe02081d5186e18f423e8cf886c701041b14d3d82ae0dea69dc55f1151005639080149a5b010400e8ec893d7010417f865313d61942695c0b701f9349e14782069a4b104c2784d13808215f42c0806c9a232c645908d0d8cda2c7a67fc6591569339e3348a5299c7010400d8019003a21ca667c6611635332e3308b1e84eb0cbc13a4cc5893a0fcc22b4ca981f20c0a4f1c1cb13c5328e0478093086a325601080fe93ff05e44ff472b8c161cac30444a7886612e42534199829e0662641c65b150131ee3788a8298af0c445374bef8f6e35da48bc1830c19109602087330e620a9425d8bef172e1e02201c0f70111050e2af8597122e147c2618941127e251445582eb184623546768cd70a061dc43ba89850806050c21286b31c4530d649f8b7497db0e1415b8d2697530e1415b82f4974f00245384b83808217e40cb86bb0e6d2dfe0fc8c8296d706ac2f24a2b83ee08a2513c0f7025a02f2511c54b0a25287e68b88a8849b093438f4a1b94e2)))) (q (q (ReplayFast.packedGroup 6 0xd3c21f4bf982961ec45fc854b0e952fe656690ff17f20c9c5fe4bf9a1fe43e45fc8ab51e7e30ac5464d5394a619dc5554c2b955e2adc5198aab0a4a1004210866b1afa294c45a832d17d230ac5384bf9959e2b3487f8da71aa643e430983051a162fe48734da7829643fc87c85d321e6439c30983050ec22fe646489cb1b4e286c1968bf89b4f130c30988a310a62e1c32e8a909ae30a9c115822d036235c40ee83dd04ce369a863c421218d232674a8aef162a29345538421119102ae0dc80aaa1ff43ec0a550fd861228d287dc7b10e9943e66a78af89b8f371c57e50f7948e19bc51b414b8ec2052a869cad30cb22b325c7cb27171e2ca20a5d0d3029627bc59a509196ba2c4c79a9090a1a7052c8694d8b9b162bda87acacd0cbe2952879c65d18dd052e0a58acf029643a68748acca15f02e416d82dd1eae42ba878c26500d943be2af8ac4a1c33b3c6c3414b97622ebc19790e121b903b618480ec817302e40a580daa1db29b470a8a50a1d719745764b898e822e2416d50e98cba2b0a6a7cd4f15ed439e32e8a36a1cb2b0c51a80cb09f1438e80a8933114a130c56350e180122fe455a50c1a1822d0a86fcaef0cee29b286ec009156d436e3388a6ca03f219c26c4fbfa03e3efa77acb4715f23bd4499892d05d62f745948b4916163d3c6618cef870233ba86cc0e9087d435e32e8aaaa1ab402c5ab50c1a1822ce2869c9fb1e733ce459c50d196aa1bac5ae50a5a14a292a867cfdf167d43367db86e316a1432e2b7854d09d5432621084c3218f079484350c58f2e363a861cfe51241430632e8ae89007200c59f4cff99fe2aea6cfcb39166e2c9c7908b091b3e334a0a1c7832116362c32c898d143a2cb479881431541421e6be80e9061a421c45e48c9856e232285fc1b10089050e0a189b2a17b19ac52f4fc995a21bc47e44fc59f8a2ab285dcb150de22c3285ccafb0de22c0a85bcaed0cd629aa85ac25f04ca0f6250bc55f142d3a065628e8114e542ce24f8458a1632c345c38a44875b02441d650af84ca053403650ad8946127c1fa808ca1572adc3338aaaa1533fc453c49bb8c3626ea853cacd0ee21aac5694f9586523e5277acb43166a407477a50a596022c4c3fc8a88858f08dc16350a38e160e7c3c950a19c020d3c6714b8b899616645c5509f862a24aa84ecb010a462c4a0e6c4f112420b740e68e26a13740ac5a75099856e0d0284bcfbb1e4240ac5628d3b159542560cb860ca1273e5c3b9506180ce41820c6c18d1ccd42462618e08a11f29c418b8a329c1337ec7044cb1861632c2846c14f02a20b6a845c659161d3c163f18e571e0a1efa0bbc18302ed4226158887497070a7c3808b82a10f216c17945db803a176a111c32903a2088a842cae51b262b9a7ffc32303ea25547ff508395660ac453e508195ba165c570505f813e026c2f549f3a0be27ca83fc38120fb0a9c19487b71cda0f5283dca83069e2ae282fc6b306a21dca696c7711a72401a626c5d50fc5226e3db81f08c8f1edc0ca81f08a07006469644fb8c8e140a246c89b0969109e1ab8c4c87cf123427d83e7084d0cee49f833b20bd3bde77b8a390a8a2b6a83cceed05f933e60358cf8a0ef2aac29c8aaca0eb2adc3788ab8a0e70354278507195762dd4550506f8ad2159c3f14ce799ce2ada830c0d720c141b61a782b1067d381618a8e04a0d70d3c64650699f6e1e22833cadb0abe2b82832c7090e6d418e38487928fa31f443c450619c4e13c20f9c1f30145417e6118da89a8f00646a34fa78ae23e9a822c393208940f62a984ea8b2301ac2c84eafa07a14d4757505d89ee01b282dc9cb15b141662ba86010bfe110e221806ca0af2bd42598adaa0ab199452f505394c219f4571412f825e3d244db8067133505c63d88170a0a3411c5aa504f894a1c4a826c5a90b5a0072825caed14d619dc59e50499532157c549504795da19bc59e502ba0562caa822c29f07b1410e8208add0a7628ea820c5210a4a28da81fc2a706460f4a81ecadb0a7e2bd2801d0030f0d40ee53b81c514b140e65688ce115a540de2618c98a06b2a7c58688c5148940ce7db87869f7b1c2c3d08fbca0632d24536866b15dd23c635188f11b5140be3db8dd0a033406457e502d959a1a94568502b8abe2bea814c5ad0ab1409e572852d1615409655a867114a5401680280fe935f024c4d75023831629fa6a0cd411eae0b62810c18b150a2a045278a2f14de0794375830d1a070e146818b74a03f12fc04884991ebd40767f18af8a0373fac589501996aa157c5964fe39fc62d1a80bc0db05bd40563ba90139f2e2aa2808c77115a21a8c569500f9ce61e1a7e1c0e91c290d867e183610a622b724b0cb4f161a2cac4b08afaa007400c568500d8146050418050038de22b3a4dfc9bf20062ae2805cabb03162a12804cab903162a0a05dc0bb0085401e55f8ab30abe2ab2802c18120093c967928b5aa00b05e42ac4e959d2a2c0a0b8c5ad02e21562801cce1157540062fc83d882e305c43064fff8086011447f4ffd9566165c5574e739ce62b4a7fdc31f05b13fe619f8ff782ce047a7facb0b19e6290a7f9cf9916222bfc2928a489f333e645788531147108ee1a1834104ee08ea7f8caaf1fd61f4a5fdc7cf17f53fbe5488c9915393fa67f48aac9fdb37fc5064feb960e157c5784fe9869e) (q (ReplayFast.packedGroup 6 0x3cbc56b901d0ec21d2c28e876511253cbe3b291070f323cba883c7650e9614743b090eb95ae224e4498ac4a03b1d843de4f2fa03a2b5a5d3cad9174e00145568ab31e5e224a80ecac511262b2c797c537146936363a690eb0f6636347974d958c7236541fa4d8d82961d3487587b30eca1d847958fb71b1a013c8838ab7203a2d0c5a08ae51a4224b45ee867d16ea298c88a8a9ca20f052c3a690eb0f6636340279107221a44560ea8ffb22270f2411651078e9a1ecc0279107221b4434888c66b0cc6299a886cae90cca295a883cd9703aa08b4114829b041543fe5558ab722123dca875cacf0296363469f9100a00744248804d8d8e9a400c3d98f2f06e6052c3a690030f661d943a8851d09ea36347bc8b2921d631ba7bccf6b0abe27dc7bc834f056224cc455884913ae032c1678d1f09c136366c690038ea2147456287610eca2b5c449cacf15962b642af9015126624d44968937115623dc5ee88d50f960fec8018ad10b3a186c3788a7315522f743c49089070e27e44da84c516e2224c7428f05846e32ba67cd0ff16a90dce67c83731e0a42e63da8c109e9f33cc5254f0599f20dcc718c32b21f130c63758aaf16ea24fc61187710d3e30dc885433b86561d4428e8f970986303c3b28fb71862021c5958ab31652186c351832b06763d3c1c08bd91cba075482a40878ea21474261808698632cb480c8f311862291a1f0cb330abe2d5c7948a2913c226645a484c3149a1d948868b511eee433439f82bd1a4238c44998935125a22ac47b8cd70d261a54064845f07c208c47824f978656303c7cb8b029f8b0eec0ea8ffa9f2f2be457e86eb15e22bd42cb8787127e23cc61189bd140225cc5568df10eca2bec7a286a30d2a08dc19d8cc9899633226cbc1cf1a9106366b4855f0a3e165c3e58db7031919262618f1f0c922adc5598abb151a28cc2cb86eb1b2e1e1a324cf1f098619245948a9d1e663fd45da88468c933c7c7cb86eb222225044a288d50c920adc5188a992092165c5b5464992820bac42a84c3114a3a347ee9049147e0e1407485070c920bd27cbcfdd16593ce623d863886e733e41b98bd5064a1d443da854e9c4b0ac426187d31d1a24cc7a78cd112da22ac452897f139228347558e110c3a187c3e14e13878208aa63ad01d14862ece3e98c750ff123263b28f8e86e733e450d8e130ba60dcc55f8995144a2c045898a89154a292c292830901d21d845ae8fc11c2a1894429834b069a2fa43fc8fd908d215b23efcaf9160629dc5498afd1f8a28e43758bb31b8908d611a8b0286e71ed450d87610eca1f7c5788aaf152a29e458a8a3b070a0d3c0658309059621143628c2f06e51f7e3b08a1b11923ce44fa8ab7155a26c479f8a71151a2ae45198e250a4a032c18480e9101a214c45a8115006e0fb474c850703861fbc0f284210fbd3ce63b088c9143608d479c8a81153a290c1a783850c493ce63b088c9046a130c50d8f3914de2a0c5178e250a4a03a445a8507084229d279cc4c30f6a0d3c79c8a31153e186c3a187db00b630bc5284f39869e1ed41c28625146e30bc883462581960c24312423594362be44b98a01137a29dc5498fc515f642e451c834f1b8a0c24429885505d2218c7128941034a2e7c83684c90f1a068c11a859f0b422dca464c8c91581384e50d8cf91f2e2d1c5808b1309863ce45aa911316ba3cd47098e9ea2271e7461790c98cca29aa7cbc14b0c4e3ce43b087651f2d2fe637583850f1224fc4318c2312820d3c64685690ace2fe27eec51f0986157c2cb8e8d1fba3342835cb3316062a2c2af87d3126622ac3fc8a4c9f2f286c7cb906b156d3e5e8648f97161543268898987139e2be480e90c91651444e8898af5160629dc57e8afb217233441a787971b51444e261910d1f6e444449f8c231c4a426c7d1511199a2443e5ba8a98a21b2ccc7bb8b510c36285a85dd0bb1605442e3328a5a9e73286c0a586270ec21d9479c8ab7130e273c57c901d16522c2c864ca8116922a742cb887b108d42ee57a8a7715263f1451c88471a02371279cca1b0ec23ce4835cab3155e3cfc5608ab90b2e384a7cbd01b152a29e458a90bb20d53ce667c87611ce737040044cf995ae3ce40a58f97219239cc1908c390ea242bc2ff85591f0e1d9467c8d950c7139ce554814b1e723e5c3b090c9159e2b145638a8f15b239cc26182b716ea24fc71280eea1931d843d891091eea40c661c91092062272c5678ac5158e2a3c51a8ac321922952884c1d5065a3522883c66b145923265a48b510c3623227cbcf97220b2b3c8738ad297f3039469c87e3102a20d45fc4f979e721ec47cb8d6f22072b3c880cac30cd6295286ccf7315553e5e5638a1b0f621d341828aa9158a28d45618a8f14e63e5c86c4f399e722b5a87fc66315d93ce679c8acea1f3153c3a850f38cc62b9a875c6631659439e3318ac29f93073c5ca4da78a3e369a79cc14b0ec22b14565855f1e3e1d945638ad909863a347e44da78abe2b1c5478ad909863a344234c2b926624b45ee8fc91d2a2d4430d88a493df1994529414b82962d1c8758b3c8297052c4f78bfd9e722cd24f7cbfd029627ba5fec14b13f52fe642a82b71b0e229419f80b109a207ac5d4443f8eca3eda0a5c14b21fe0c1487c8bf9064a0cac1978c1f14362ff455a8a9b161229fc5208ae301d2) (ReplayFast.packedGroup 6 0x130c2af851f01ce0ea436980df0a0a22d43efcbe91846228c67b8b8889332b1c565851f151e130c65c8a34846b052c3b0875b135e35cc2c98a7309aa1b4c0c081410932129456b86d309120c8456384c301be1d4428e85051cba22d40d88c23041208d410d8d1889ab164c78f8a35158e130c65c8a8e846b3c543b840ed858225b42c9801115fe2c444c88a21168a2af426182b101da16b42d485ab1a8e2d6c11a87df0c26186c59d8b4d1cb62d641a7888716a61bac5fc818b0f0e2a8c14d88d70646250449f81f901be089442482eb184614140dc8fa909aa0b3a443c7b7053e1adc38087328fbf2c445a28593098637ec45a903715d508d60088ad481db00445a290a300222af44438afe802325b400880ed046a2adc30d8d66846b16ac2d485ad0b261f7c3ad823515f22c2c2c58b49168e0d3c5728521113a2d0c0c588c51b5226563b28b40918b24cc49682eb17ba399c7ed80df11ad22765858af90b26290c4628109153908d63ad82c10c3608d444e89950f6a30bc0c54bb38c261cf45848b391efa2b8a4cac1090eca40d244ec61b0c5d1af659f86bd16a11f7e567861b01dd03b600880ed159e1f7c3ad8b468fbf1ed457c8b0b09862adc1588875108a0d3c52180cb18e60b2a076c96d002216a42d6859301da2aa45568ce3155e0b0455584210a423a7450d832507320bec0fc8f7281db1d6c076433995ba197458440ed856225b400885ab0b260b04076823506722c4c26188d9117640dc57647558986410446c8d4b117610847338a37021203a45484339858216b42d485ab0b2603b411a87df0f6a164c19c832f0eaa14742fa804f113a245414d83db014a08aa44ec2b10986352c2108f2d1c122bba19cc34f05620b040c58e95067222723efc34f058203b411a82b10fbe0ac458a8a3b02122a544d98c0700c11f7e26190411146352c49f842115de1d94842423596022bc43da823517aa1f7a11acaf102121d9411a4965865e35c413a40ed958a2b1c26182b111b222ec81b8ac2802325b4076875b0021038e531867d15c900460088b0b15f22adc63a8b468023186c3ad8d670ec230ac85d859300222c545878b130dd6345c7f840118e7a1d8461586130c3642ec4b2861f0c3a1cfc2c98eb1058242a478f8bb3132a27745ae8b5521a2292c6948787128221ec45582eb0aba3f64661840501c600425d9cf1f058241ac2af8bb31c4a1bac52349658b262bd45818afd0dd61e1c49f8c2312c942ee1608da39b46002281acb4f069e40d26d1c7b3065e0a9c6e785cf0306368a854cb3d1e422ecc5204c2b8c3630ac6b3c765157130ae3b0861b0e7e1d6c562876518562d3c46e8b2a930f1ce445bcd670e6503b64b6859301da273c5948af9130e2c2c55b851f09860ac43b08b491bf6229446c88d1127e24cc5f885610eb63f8c6ff8b4681db25b42c982c121c603b43b088b7162a2c3c3758787127e308c854875b162522de3b085932176445c5608a330eb62acc2619007116d445e85d876101da164c3ad84c32232445c5968e09166544668689090a1771d840768593155a2bf457a8b030dd61e1c49f8c230eb62596580834f119103b63ad859301da2abc79f8aad1566401c3b08ac1146622de28f8ca1116e229c5468bdd00060c9463289651ccd03b6160875b0b261d8485d810901da2c545898a951fe21e5c4d940ed81da28fc5988a99069e2312076c2b1222e265451289dd16ba292c7e080ed1549445e26188bea22b29346798aa6a1771ecc57890bb1ade002246fc019003a006c46f50ed8a9e1d3a871d0e321d9441e548865d153543b63ad8ad6a1c72aa4158876d05822b14876901b21c543b626188bf159525b60a58b4521461d6c0a58b590eca25b241dc0cb109620ec167496d82962bfc55e82b11622130c452894110ea24b45a289d9144226445a6876116b60d3c3b9842712ea25b435486a71c1543363b28f52a147186c2664561819a158426d4e098dd63822443cb2f1622130c45f88868fcb1bd43f24cf19ad233c2312c2af0c493d662e980049c431c5c7ac428186ca0a026ffcdff1c4137a62488de8895737fc2554d718f6e35c282cc31d222937de2cf8df681c31e0c0704ead8ae241625c1c1551d59001e16080068bf717ec5c144258f6e1092061c2b1018530ce1028c32a06f148481b42238542088a7acc64321991b3e3678f589f970ac47e54f0d86463c326a2c47f1a8931061028c409eab1e848514b7f87322dfa1b0c74506c121ae2508f5488bf117c4354d6189d23582020c269008122fe158855f117e1f4a874c15d023d437e2cb8d92a1bb02b411d414b8eb6052a86cc66f16693fd67fa8a9ca1ab19bc5614f8da1be2cfa7b3c73b1b9a12f26c6c6591481280e54d89ef94a219dc5484373a1d22b3a0a5c3730296152c3b08c1f0e961d4428a87b1060a037c4f78321065a1d9456c8fb71f1a36144a088551c2a43b45508665153927be1b9814b0a961d44182874b0f62307c3b08d8d064e1d947bf8a0321aa3d9c4f78ab69ecf062c5394a0395162b041588a029b1b0dcc0a5854b0a2a037c3a587b10ea2307c3b08765060a2b5c50d8a031ece2aa2501cb0315162b045268f771405052e6c6814b0ec20cbc1959002a03b19ac5765003a1ba002486c4f6793962a3c7b388939a0238520a5c14b11263cbe8018ace9127))) (q (ReplayFast.packedGroup 6 0x2a3c51a84c3128d0046043874502861da400880ed176210fa677c4b90b521ce415283bf1f4e1832671c8410dad25960278964941f1e2c3cb87728933008c71a4143810e1d143b48011029603b42d485ad087e12646718143141d338e0438745002210fc027889d01c532863da8c2e9927013c1164bb583e618e4239806c80c30abc0304ba79486363452348d7a1a62b3a0f9c63d04ce18e2050cfcf1539021e3b08ba7010e37043b48bb12005021e2ca87690eca021c0a585bd0b72164c5d3875b1e56235c07189bf065e1d444a0851d1092013c44e8f71176a06e411481f301412ed650d8c2113ee3c6c7bc8ab3147e0d3c03048d7974e021c3b4814b0b7a16e419288d7176a3db246bc3250ea230bc286804f11ae40340518e1298eb032c1674c73861232d2624c98b13a628645be4c31930627345088b7c985711fc36d4c2195122a941578a89154a292c5fcc3091a0d07e614e81f904552e9e5d38bf9180f3cbc87a8ace97f32fe45d3832d009e06341b94bf9974e021c3b4814b0b7a16e41908bb590ce14343a84ba78ed2052c2c98ba70eb62b6456b8acb13a224fc5d9cc2321de40525d3c7690eb61d945d98ba71e8d2ece19387510a3a43aa5c7c73b0e620a1c1544b6da17a2ca25b5c6a51505050607d814096bf1dd43b9909b0d4a3c824fdc29d045525b65b68634918b231456d8537146d2316299854114711c9e393822a91833854554489d865a063243ccb27165a19bc5704867974a029436948038cee294a071d10d01c62d0a211c7bd0e950e8e1d184228fbf2a6c3aacaa10c9319bc548464595a64354566462f83a61902314c049019609e22fdc3ef1c69021e3a28769010d176e2058638885710ac3ba45d990ce32821f3c3e718850b8e2af85970f160b8c66b45c18a9e1d2a2d5c79919b50aee15d87c68b2b430479d866f13f62b9226ac3a501ea1b4a22fc06900ce1b6a1f0c06703ae2e3219dc66b152106b62ca85990fe60b9c44a845f0d2e1a4c0d6864486732c0c5998e9516ba2a9c4e1855f055e284a0a1c14b0b5a16a424c85ab0b26050c19c8af916162d2454e84c31fb62504175894714850ce640183e11f9e362c2618bb30675050e0a585ad0b5212642d5832b0f6a164c19c8af91616162c5a484c309aa33ec0a14339829616b42d484990672353a24cc32b0f6a21e477682fb0bea2304806433989320ce226ac29f0e0217ec1ee8da51cd912660a585ab0b26130c24c84d50c262b8c54d903709f72ed44d944d589860cec8834499967e3dec5778aa70c26126221fc14b0b56164c5408a7914ee2a2c21f8e9b0f0e2504175903714e910fe0768a7714f22a040a5859302121d9450d8a830c361d52076c0ed087e29c2266ca8d128e28ca21fd0ff156e435c55a40ed94e603b4567843f0296164c266900f12820bac6e38ac3206e2b1a266c14b0b561ec4818443f829616ac56c40ed959e03b453943e1a1162c22076cac7087e03b486942358eca24c2076cac5029616ac2c987b118722b64261833b151d021e0438aff16222d145978b5f09861d845ad8f2501da184c59d875b16b2157c0328e8d116a13ec3c340ed810e1d845ad8b11157a2d7c0768a87046a3c94597875b15fe130c5a28b590676157c551831d0fbe24fc86f84cc86770adc6fa40658abe2fa46118c2100c908d60438ad4831b07546cb80a1845a08a4141820a810f03b40a58593046a021c39e873f0eb60284195818d16522be45858fe3168e147c6078b4906762fa4611862900ca363c6878b34867722d449f8cc31fb633bc3c5418d846a03b4043875b0c363a7c0768235010e02846098613031a13541f08aaf15820cec55a44d59826186c21f85d91f2e13543248b3289ab3f74317443f8eca33ea0c6c0ed046a2ec4050c0871502186c62440878296164c0508b2915f22c2c54084c30eb62d1c3b08b49028604240438ef482872adc54e8e031fb502860c6875b18262ec40508aaf155a2afc5608cff06761922050c75b18262ec40a5859302860f845988b5d16aa43443c3894105d6028406f86d30cb22cf43328c391f8a29aa1f0c14b0eb6164c1f08b15161e406c3758787127e308c69085d887c33e5c26a833b07c1021e195843f010d0cee3ad833a89ab3e5c3ad814b0b262e3c401876520663d4486241438eb6304c5d8814b0b26050c5898b0116622d748688aa50986147c3c3894105d63d3a0a1cc1317621d6c0a18b15161e406c54a908b18622c220a1cc1302962ec42c981431f2e19242618f2909a9050e5c788030286362c54d84c3056e37cc42344d5954e32e45264499856e324a0c6c14b0b2629c453c8a7d09322a143b08a8b0dd61e1c4a0893f128a308c46a875b05d622ac53b851f151206342af8b6a89331d846d14235959e08d430d8d67046a03b4309814b0ec226bc6b98a730eb62b145668ac709320c842448d971a7e082224cc613159a2b2c6d38ad6846b2b3c55480ed158a08d424c84d50b8229e461c875b0f79170611a8499029626bc6b98a730da62b2c06f84c30b26147c28282eb1282403c56c45bf8eb62d7226acac509aa052a24cc75b029617042df82350b2612642ed8a89121a2d541d48eb52191176e0a58593046a16fc2e084990bb629e448a8b0f07523ad488545db829617042df859314e622742ed8b2d07523ad482a489d8642) (q (ReplayFast.packedGroup 6 0x2aa21b2c365068d255e05e8515024e17321d8c7350e661ec471740f7918e44241f08bb1011e03dc1548dd9033a142c7178ede82fb34a45d886510ca61b8438187071da603dc5d2819d0a161b5c31c817d07ee0ec2285c12112ad06762d9854b0a2905f631c88c722120f845d88e2f171e1e940ce817d0ea1067607b85490e92142c2088069033a061409590ae876303dc1c083af0762060c0bd875d0ed2145405e851d0a96446c05f83351ad61e244a088ab09c22bca6ecc0f70c9a081c6ec8f009b8718e43838705186e0fbc00e8653040e318c6e18c7d01f637660c186d29b8734742a74c0d81ea04b436980bd1e96034423d806c8ef7336c3908c3685ab2ec4565417d8c76231c0e782d51a5205f400c87071bf63f8a0bec0f702fa1452317c5b10c0d161e0618aa881fb03f42c98b9b01be18bc80a855b1aaa02fc89c8c0d0b0d18be89d893281fb152431780bf09da156c87540d98a92036427684ef08f6104c01083ef1bb203f40c0851281b315243bd85931cca2e6c05b8efb01b20fbc03484128ef70ab42a48751060a0cbc05f877b1a671da456447958ece2b423bdcad90c5f27444a0884915ae161e50d8a7305960d3c55442ad9a361dec3178d1b0f2a15243a883270f4e44fc027830517ca1ea489a8cdd1aaa1d6c6e1858707de10cc209806900d6036469985930b9a023c156822703be1d743ac8ad9143640e44a08855151e0bb41c28aa88b0f145c28981810b0d370e10e877f1b86104a3bfc06900d6036400f81dc8c5f346c2a4862f081e10343bf8d552282074c0e5806d01a6276a8a0c7790c751dfe5fa877f1b6544fe2a48751064e346c89f862f06de1dec6aa9137a26e34aa317cd1b19ba2fd43bf862ea27f346c3d4913511ad44f66c28aa8a277215489cc8c1151d3f467e8806c86df15241b78b9aa26f02440c085191cc9161e69580fd09da00842c38412a26b1e9468d513380222c92898d117225f075c036512d8f4a442c7b387810e9a097c11083c3055144ae01191298362381a613d0ef158120162678805184d449e4628ae10a7628fa867cda3219d4496208843509ce22123f8cac1155e2a345598a710fe228ca891c3f3224310fc22c4229845608a415081dc8b9f31a45b4839b172117262e487610b9d088e111806ca23f130c582494f83f6253a88ec21b0ca5446e43f8b22a23336240fe89ea8937126c252860ea22f2b64886c32b1bad442e8838093050e38bc39851079b9a38bc39d50ff95de43d633e8a6ca1df1da459250eb93a21e5c80a50e38ec22ac286bca8d1a7229ba86acabd01862a1a869c7610b72142c68750d1865234fa7bccf7915fd21de5478acd146a0adc43b50c99466018453850c58d4e1aa43f350c194aa0c6451a41078d5a041a85ec81105d942ee30a8acc98bf2b1478f8c5e94270adc30a8a129b93372457b4877958e2b445c3861510ed42a63658734a0df19e45554d69823e068c1a14cf19ad241bc67850a38362082a845c63903e630aa842c7bf0f8e1f8c40c82310696096e08f8342847f096c11f495b807e00ec4ad89c0a0d719ec52a50578cf6294a82ac6790cf6295a820c1f7029540c600e8f149edb25448188b5292a325447b68aea9ef32bac2008b3a99b32ab429a8ab299af29d43378a7e92a319b47bc4485971a074c036424b807633620afc55f0986247448d892518762fa400188d51b02335c753824b1c76178c2f2848502bd0df61ea83db06ba39b4134815106f9057e0af810512a140de2af901495f32be432d8af69c9339245305035956a19cc55549138832244a818cae90ce62ce2807d05715f9403632d87c1148135660208d5898af3f8462b8a2e88d32d54542834f1575119623484650bc5400e5a7861516793fde5418a851b522a227f8cff706853f8e71787349b7b0a846de42a3854607441164fdd809e089a7edc66714e91fd63fa8b9e9f8b196c7ed4f979f2e3f127e7cfcf166a3f6e3338ae29f9f196c3398ae49f8b2d0c3338ae89f2f198433c8ae49efb19e45484f7b887e353431c845f17693de633c8ae29ee732ec55c4f7188aa00727b6c66f16753d3e5a68b3b0d4a2d627a3c6730cea295a79dc3f30c9d3cbe3cc874c96ef067c5bb4f299266308c17584ff1ba93c6e19380e28e1b1c344364f15886a127277acb951c6a076403584109d6b07f419389eb1b113a7e5558abb0cde2ad274ecaab15763a6e33e8a529ce310fc1f9849c9ccf07f419386510ca62e446c44bcf979e2482266caaf155a3cfc26640ed81da2b1272dc69f0c723d42712c7510be61d32709c70f1c1310bc3274e03990a006a64bcc970f0d105e23d84169bf70a1c14186508bef17c42fb874a85170a2414586509beb1284252864e9be72c545458aa71b8a293267dccfb15f9371e2fe874a9b4f2ba43728ae69b4739c459f437f80d20dfa19cca8b16a22cfc30a83389b1b12740528b910ca1362e1488712928f2d2c4a38b3688ab10bc22a4d718f5230ba49dcb2b161a2d3c84d893a9a9f2b745708ae919a62b9a6a5c061147d2fae57d8b2b161a2fac5a74d29808a346602386529a2f3be4687c6530c9e0a3c3894cff83f6194a67dc6e515f522b64568b3299ef0c9c6c449478cde2b9a24ec65313ce193a21fc49f093a193a0a5c6510946194a008c0870022169c3b4814a8287114c24040ed958e) (ReplayFast.packedGroup 6 0x193c85f886b086a0b6404882dd0ed226dc2728558839b1524011864f0ca20fbc217850d0b9224a40e684e50ed204bc2ac450d925215240478207135613940e643b18ea215241d884579e7610fc6f543b181da1d4465f8f2f01ee2ec437e86e1089226ba022c0f701da2ec42ad845718c60c847978cbf0a1a15244a6892910ce0ec43b289ab0892011437089af9f1a15244d740458ca2193c10183f3008926be7e3893f11e62b4456b8b93159926ae8028f4b0da5219e22b832101da14344a6892918c6152407f886705fe1c141018e090089253675a84568a1b03dc22b8321197e446c3b48f2f18c603b45d891191356253428685bd18660bfa4d5c0f70ab6115c1908cbf22361da45d890af223203b42ac8765087e26ac17f8203179e0084890806b1a8126ae19080ed12ba380c101817f0911257649080b7179d253619089af1ae612243698203218600844d5445781ee2ec42838be5129a152478b8507065a32fc22b4957a0922a924a6cbb1151e2ec46998bb101ee141c5658be50a3a336c19685ab1762013c393ca3515b22b1c554859701d2211c4a0885505d62ea46ea81df08321c9c32a487790aa142c547477b8046381a30cc02307de1862300c761162d141e5d880ed159a295433b8ac289ab1d945af445797622b5a1d8cbb115910ebe3b48b168207106467e40f781da1ec466d80f70eb6064a07bcba30f6230e466d80f700460ebc30c84190e9a0c143a5854d0a3a2ec408186fd0ca2077c3b28767152e0d943cc850b10b222ec56389890a0d040e3d88c3919b603dc01183af01da040c7c643af8f621c0c3288207051a04f42fb8792837b3a543b0836482071ec43a5854d176230e466d81bd0ed22e8c56280ed0f061e643a68305020506f60768bb1075e03b43d88ba31872336c3a5854d01ee008c30c841907be2ec4501851d06ca412c5798b1915be06f445a8ac71afa28f20dec40111c62fa44a68c4b1e1215a44e28a0914ba0b540de8634875f42ec56841038202053207bc7b119b62e8c5d8810301ee33ac3d88c3919b62ec45d18619020710d424b8093076103de3d88c3919b603dc30c4101958e130c43b40f7885a1ec43a683050e96153466d8c39174603b45d8801f0202193c32987030e0a279c0ef80f70206115c2d68769075e135416f83491eae4484300811b0ef61e6682d8aa88ef72a3c28588531846218c84c8ab51ee62afa300c5ad0ab218040c247219ba62a92285cddb1f3a0bca26ac0b901b6053c0c2445781da1ec466d819286e3270c5ae42d596322c8c3528b1c851726245824193963205c67298a5c8207040c16f8371002612ec5c7410385a6036c0aa878081ef1c0c37087b10e9a0c143a5854d19b630e40768bb10e4603dc3ae8bc50b0a064c306859315b2053482d878d128221540818a02829b354c55a40f7803e21f480b82691a660dea076c0f70046073c31d828b0c9e1c843a580ed0a9a2e52076c28b0c9e1c0c07b8d970642008c0e7863b0e42115c3a586c70d6e1b843649121171a1a7c7cf863d17620b540b8814d09aa02e407685930ab23772076c0ed0f0d13567c98ac5227a24fc6118d8f15ad115e68d8b9482e3139c88b82df1f2644f41a4893f184605c2145c28b01ee073c8848c8500462ec45ca8d1b092e10d41d8c7051dc90a2e07b81cf1b2e2e3401187491f3e2e5406b84ec82e31dcc56b40ed92820bac076414d87ee2d745998b031d2a157c62f40f781ee05c43d8828b029a318c1d8864f0862153a1d8c1710f6203dc3908dc2829b03dc22b843101ee115c1f781710c721c8432881df0d3e1e943cc841905162ec41d88751060a2b243b484d5029a2b5a26ac1710f620b520a6cac51b1e2a3c0a6893288af193c3bd8618876305c43d8828b0a9d0d9688f8af2851705c407b83e10ae61034036863912ba035c3a4817d89e2010416d417181ee2ec461c8cdb0e9631dc30c851d08320fbc217863d0c721b5c36481710a9a4184717813d1dca1b8438191311bbe1e1c4a082eb158e2624284417181ee336c61c861907de18e436b842f07e61d2c63b8bb10a9e05f432887070e4640c4564857502e105f607b8cdb187218643a58c770a9e1d3420c83050a3a2ec40ef82070c9a0a3409e85f70f2634cc56c8ac7151e05344a0913d13a21e140be8ddb10b222ec145850706c703a451a428b89862b120beca3315562abc5298f3f210d053642a82eb020628cc5558aaf1e7e35f2081d05b1bb503de88480f7020630e430c8497086a04f4103814a827b37ec636410381ee34a488481030122023c09e850b01ea081c67a413d8206023c04887990f4a03dc694910907c21b5c036863908e210d42168653040e1354606876a820703dc694910907c22ec4092813d02061b5c31c8f5d1ada024c154413d8ca2052c3838018824b193c382849c820734a406880690f321e9407b91090c9a04f419082070206024c14580bd024a049c22b876b0d6e1a7209ec0d100d21e643d2910907c22ec43a882db06c6053469e843510d6024c21f855905521dac35b8d6c81ef34a4463817d01ee127400c8d8d13ce37ec14583b10d3e1b1c36b86b701a22e8c4c38799027a1d2428782db029a02f209ecba301a231045d88751060a255c06f845d06ca1dac7888a8f15b22b5c5658aa9158a385409e8d8e9bb344f44a088551752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd60088b2281cf31dc3d2874d0d8e18e431d875d0f020dd4896841101ce0fbc10e865298ef1e943a686c70c722f5465f8c2f0b82441c63b83c319021e022c5d10b0553097c15440138b161b1c5d887a507c2004c3d5d10722160aa2009c7ab07ca2e3c3c084bb002503460688088997f1b1c31d87a517aa2ec46e0842517461c1c281849881cf1b1c31d87a5174603dc65f83310932080c0ec826504be1e04073873a8b6b16d47004e5983be1262729c4a50b9138261f789b69c0316dc00c4c61886a125c6304445888a13aa6f5c4a1030200626eece2316b91af618f91188b13013c64440d39582034c536874b15de0b0400487b1134d034e5608337154e1af431c863b081e10340dc81d3039601b404480d309da156c2c48b5d1bba009a35ec337154e2b0415886270d0a1a7c35e86c116ba0d3c69c893310922c942bd84ed017e0b2c6eec309149912660a586531c0e3d7424c4dd38046007c85f863a8e031bfc38080189b8f1e243cb90928767024404983b29b872ba4571865915c933de1c08cf697831e2c06f8327178135ce56f8b1b0cc62c7a6adc5c5003135662a68bdf09da3b146a8c0d301112fe61578bf8833742340cd4d478f6e42526a2c765198a1a726a0c4310a2616bc674c5170a22144a60ac361162229242978aea97bf344c7594a0389da35646a249eb8c7618e40eb840f00d9257606b858109d91de652686e514891b7e4ae851283b7099c0ed46d99bea127235fcef714922bfc29d8aea8bc341c45ab421b8eca086c35f86d884371de410d832905b2178413386de8ef30da436087650db3280c58c41b783ee06da1cac39500311b0e77c864f215a343a35cc1fd13d63b6210dc36b06521de436c8bdf05b2034405b86c3178a30543ab875d19d21ae41ea829b043634f6328814b0e251ae60ba86b899d30f741eb821b19d2194236cc77901160dac194875905b634fc06d86d9211a07c2699ca4d06222a9a688caa10622291a48bc5550a2911e60c18d5081170ca4046847d08e611e423f907301160dac16c81c901120fd4027842f1df2253c00c8917207a26263d48c10922f1ebc0ca891707ad242e3728b52844b0a9c112408b8116023423e8b65065234cc16b804f0c8e242c68846478652444c60844fb9dda3b62045c32905b60b6406a81c909f60226044808a89f70ca416c81c905b60354046847d16ca11fc23983f509d6013c20c842f1df214744a780190c8e1b543af8d3d0a9a3ad43b387651bbe2c945828989147e2a6455984fb1ba926264c48a9715620e1465b4d3d811a11f45b2832908e611fc27582db01aa0b640e483f51df2013c4a7842f0032191c688481d903a063a688c6d50eca3442323c329027e191c2a9408d8652375c7368fd08117023404580189a670ca416d8f95008211f427846b9876a3632237c6fd00d61ae439a846f0ece08f434e4d29967e19cc5774d2786ba0e541ec423d847a218268cc1fd10c12f3e6b7804f179e08aa67ac7070e0a0062666c5510c1513f65378a71143613f443a4b918ec22c124edc79d17a924563b08b1e921f1d84590490d97b626ca470c79f0b621e4a27ecbdd0d8a26cc27e8e1491bf1b8485e48db9a6644f2439c0211df5162e3638c368a0706c410344659a662aa2183cc69028207f45b48b9102fe0bfa13fc03b007a3a644d642598f0e09fc3c541258a621d1a073c7a71b8d028e58f8b190cde2b7a023c32105b500c635483550ee500962b3801d8d4e1dc200dc46509b1006600d801d0032011c051865311be162c01286671a8d009646f801b003200740188025199a198c2c5403181ce3964051801d003600640188c0b024a2ec470041259cea33d44878503060e0abc16088e10036007400c8873070a04944ed891511b6371442982e904b21d6c48690a1059602fc4548faa99eb04240734ceb8f622eea4edc54913b50496675801b003a0064023812499d700446ad4ccd8032028c00d801d1a3132a62648621114531b6196813e98bf1ef468d4c339b822b5a606c4191ba92f3e851822c973b06045ce80fe972711d423d860c96bf2c0c2af8b5c8f2b261c3ca8ee4916f04f46fd8707116d14462888181093925766fa849d0302145a244c32b09122f64101895c94070cb456f813f138719bc58f49b78c9e349c329414196d210c40fe814b18d232a46948d8313c605024d7ca090ec228a24d5c597129b2a9c494c761152d248632784311d0e06c410e8ef49153153470d48678ed22a5a3cac4bd00d60aa2393cad90a1b1d84564450786e20ec63b082d4875f04fc1968506827f2ec45648bb1197e2b5c3b28bb1008a04fc0768ac51f7624cc47288ab146a2b345618ad1080213e430a86a5017e333431a41cd875e2aca09fc0f717622b2c3a885491e5e2ec409f8ac70b2e2b6209fccbf1e5e2ec456b8ad9176203dc0228f2f0ea214743a685490762013c0e682c10a1a3fb42f285e30f2a24fc61187750ee204fc2338a8f12d61c9c19a83588f2b34cc4e8450d808a03b45d888d1119e308c5ee89d1159a22a43ca43b19d6a07365d88ac90ea232fc797804501ee03b45d883b1039a1b8438287070dfa1434011801d1252152449084e50ed226ac3cc8acd15b21e2449f8c231f722b5a286c549125234a4703820322561da456b82d90f320d2472f8ad8839b24a42a481cd0ca2) (q (ReplayFast.packedGroup 6 0x15bc7718fcd0ab237d42d685a71eba1b6206ec79910ee24ca06dc0b701b221b406d40d98ea20c9c5f2876101b1036e05b874b0ea20c9c197875b17ca1d8406d8ad70f7a0c14328864f043e03740488435025b3d7443940dd8ec200646fa843f085e35b43b4869f17023d7c277855b017e40542c3892d1516162c27e8a7881b722a4865856f1dc630942ac904d1bea16b478a40b781b6370405b80dd01b61d6c5d18acd15ae425c49988ab159629cc562855f21c904061bb81011911037605b80110ec21da402780dd064e07f41bb8c890ef6040612f81dc81bb29cc3cc8ac5151e43f408040db8c8a036c197812d194204bc1308c93065e007c05b801103ba019c06e804f129e289c00c412f865e02dc00887610ed21d6c88c812e84c3036c00885b908663bc4130412d865e0a6c61787b507a20f0406d80b700221d843b4875b1d6a04bc3a890d304c2343c00c850f025a0612130c7610eb63d6c3ef90511ea200443b48433087e193c7c586e10ab2156c3e883851d3d04be78f8339142604bc8018abf1496191c552412f825e41ea06dc7610ed200442ec82611eb619440ef80b714361d6c06d8b4f14962d545528fc115121b9463940db8ec21da406d80110b7610042ec8f5b0eb63d4405b84151942105e3cc8dc71551105600880db0ec216ec2008f5b194239ba130c7610022036c2dd84010bb21da405b8a1b0dc209840fd8dfb009e3d6c1158227060a0cbc0dc913d128221247404261802209843b08769209a1c4c0488455082e10542ac45d980221d847338c690122023c38945bb80463be47758cff0ca607f469844018eb61d840088f51016e1da478f840108323d6c2a7905117d60cdc097cf1f143604bc50944019e3e3d44329864f03fa1b8450d8339142624ec097900316022afc8488a88825f3d446cf86151fd204bc1a78a7d142e29e2097ca33156629c48038f3f0bb1036e0448761002241040fb86510e260a1c027822b065e191205bc01118da2f9405b840101b6434c2a740db816e036c3ad8761002231b466d84010f7a2f9428e832d0ed204bc2ac8ec10b76008c88c82db1f2a0d2423d86c31425036e0088c6d0ec23cec130806901b616ea097c0b7017204bc2ddcb67011104be05c80b7080200445f2851d065a31b43b087690eb6008c88c82db025e0d240488d1714251006196801117ca336c63687690eb617cc2ff87b5009e28ac0448261215e1562130c76108a63cea05bc32d00222f9466d8c6d0ec21da43ad8021016e17cc2ff87b50a9642bc2ac843f086a343a05bc01118da1d847ad801104c2007c2dd899b016e31746368769128e100474f4947802231b43ef44018022098400f85bb133602dc62e80bf17ca31b420046479e6a32e2200c51d0eb63d448288401126625043b88b7520321b9481544018eb641447a887610ed221e4200893f18461dc46c78dc92031100643c88ab070a433c5ba8cfb0abe1384200894715d116ee3ad8761002231b466d87bd0c8e3d44196876906920b5c1e483bb1db23d6c027905104561dcc0ef8933125a21545e687df1d3e361c5d4811b0b75284e7a88c8d16a22ccc5608b3f037a2a9c5ae8b5f142532367a88f37191a3cc279bc9bf128224fc1758c23099a24c48018a4b154a32e67d28cb91625323679a8773125a2f746468597115a443c5594c8d952a2c34557901b0dca3232323c2610eb60cb43b48f3705ba054c1bd804f0c8d098619681d11e6e09846494f7395ba2c243378b0e9ecb294c33e8aaa9eaf43fc5ab494790a2251a080c10115512d9e1968b669e773d5c79d91209eaf127c38990b3011e39c27a2c67d15bd3cbe56f8c9b8cfa2972299cb5716ba2bbc59f853319353c4614880189e1728d4539831314a93c260c58a3299af335c5424f018cc62b7a77ed0fd14e53bb60088af29a633bb438980911a613a8e6b88ea29ddb3bf48274ea18cfa29526afcad7158a40dc5654bf1946615045594b9d901e045a5c7c583172d21c63358b1a8f4b0cac56440138f4a1d6c00986dd83261aee6178ac88beb002455840bd817a02222f7ca8d21922ab22c5cea114fd0a0e20c887084430e841ec40f595820ac4545404381ea010a073c3851ec9004e3d2874b0506039c363863b04be18e43d280130e9a08840ec81ff00460f0c3c084e319010a0e07386c70c76097c31c87a50a9a0f943c080130e9a08841e181d9171e008c78940e78d8e1e943ac873b0e66039c047870705220a3c3ad86390c760fdc0dc875d00261d343a583050a3a441c5d1854d0bfa0d94789878100420d2407f8303143629ec1648845109a21d45f88f451abe1372073c6c70f4a3734399873b0eb21d5c009874b0e2a441c2a685fd01cd099e14782830e6507fe883858b0c75076e23f82670d761b5c36e4151873a0bec0a885b50f263b6c38489e7041206540d883db1e862dbc394857d0c1905461ce8c53053e3d5477681ff07aa16c42fc85f502a217bc7de8b9d0dae076c72e4efb8ec2297277bc73507921cc2530ca650d4a2982747ce8f149d3bb614f8f0a998f15fc6634edf8f5e1e02759cb3f0ec22c62679ca7914f6165c3b08a8a97db03a41868bed19e53a5666d804f0a9e1ed447c4e7588ba3dec7d3855891f30cb40ea8c37045a098c47c4e018ea21d342a587bc91f3075447c4cbf80463f2263bc40b00d9) (ReplayFast.packedGroup 6 0x311a478c1b917f120fe7ba883f065e2aa241fc74d1ed61f663d98aa88efb364c4a082eb11d214243ec8c4281fb15240098be51b8204bc07e47138eb62ac236fc75b157e1a8c6b346c18866144a2c7cc710d8e2e5c31d878103a60f92260c569019220fa235c033123a308c2b384c108d61dc223eca070ee111062ce81610bc906262ce8188859b0ad406282cc836f1b044f5416f839606da0b4c16902de3e0216fcd391d9e41b2134c47d0db5016602c890f16b5029e0ca860c80b33db402c8b531dde29a202cc05915fe029c75d82691a7e0ca456a4269968a2d3430d8b530dd626ac19a899113b2288454382b117e62d647a986a3069e24cc49a892d11e2229447b8bdd046e3a144dd903320d2122c75540a793560cd405386530c9e2da40ef86e115462dd415b8385127e32d461183051a7e09a2053cebb16a62d34372805915fe1e0c4d58335014e10c43be8b951546075416f8b74814f2bac5a98b4d0dca10643c189ab1622130c0538aa316ea25041758d7d1491029e321820d18d2029c25186de80b31e0c5a98aeb1eda198c33e8b4514d201642c78c69014e11042518f5d0c721a6c36fcd3d1b16328c181458f962226ac19a8b5315460e1475d8b4d0dca1e244a0893f10aa308c590875b1ea634fc1828fc314910b7e49f8c23141d09a675d8a0e80b32d4c575867d14d2198c5a28f6d0f063aec3be8aa304d21b7c5a98b4d0dca26ac5ba893f1846250442a83850f0610cc21880590ca2077c6ed83051a7e0b7c54340598e26278c02c8c370112280a02cc71313c6023c4d582b7066a2a1c7a9875b144e14542e6858f1aa201646d98bde944f037c17782df86122922134c9ab16a62bac2a38b2f009e12cc1348bf305bd1df65a98aeb0cfa29a43318b451eda31a422081410946362a16fcb53169a1b9419a8b591ea61a8c49a892d12122f7438f8b7505262a8c6458ad484d307545b28c3709ce103c16f877d04d21b6a20ac4150805285e0218a13824202f2507cbf31ea526ae55e8769164111065a2867d014e194a21dc43b088213624cdce611bd1238e1708dd8843713d447141318b2e32da06acc6d0435022606a808882430484044412b8256022207cc0f9011102a6054808880430084098401f803e04c207fc01f01fd261e531867f15c925566108b0092971d9435b8d72928f3c0458d40d38ece034a49dc7b50be92456462912715e9238e7fa8fef0a0a32640748a36915316046ac4879946a29541868a8e90ef2b3c5638a3514aa2a3c8638ac290e718243a4860c90673cbc58f47df96be2cca3ebd05720151dee2e781408de334e46c78a7689ff3dfc37884ff00122a32378cac1160629345368a8b0626032c06144ff80123e6c27f900714e2363c29b80cb126622ac42484e11a3e2fe206cc75101b21d2a36acab314fa2cc451f8af50196030c182831306121d4452f8a99060e153a361cfc11f5d191e5f88aaa8c2b25540fa8088824f049c04445d99b2e034416d45bb8cf63a3a1c1c383149d13fe7848a2e89fb130c29187d70065034e0698a8a8983148c2618833006511563a0853509b5111648a8f3082bf14a448d815f17ba096221fc08b186d10f648a8b56882f2aec3b48b1e882b10c467443d1804610c44db414b9b1a052c6fa83d088033b9c1cd86530db20f4617c8eca87930da41e943778306363219cc2ad02850a6e05b854d174208a2130c22900ae02dc37882611652153413a8ace84c3015c37886e10452174c567832f0f660a9c5e78093130d08a602b859483bb198c86c41d1883e35d20a1c5491a361d4406cc32f0f79015e05b875b0ec203642a4854d009e015c6368cdb065a28ac7a886d50f7a253c08081dd045a050c1a4835b1eb641440e88773125a2f746a789bf0cde3cc20e8cf2315362ad41c28a0e828734dc0e8808905b6389c06b84e700da1154260814283bb1d841e4894b1a79040664483c11db1015e05b80d9009e1524080832f025a07f405b80d90a92013c080832f025a077c6e0876100ae08b40dc8f5b0a921d843ad8f510a9a147466b81dd04c219bc51b8add1522353c184822884c329046d18b091e462a6c1848787045303a406e41dd9696291c59c8f31161e2ba455083090c2a368427f843d11c618d202bc0b701b215240278101065e04b40ef875b1b820a4c82887611eb6335c02b87df0612077202bc54d10f215243ad8f510a9a14743ef805703bb43dc52040578ec20abc02b81dd1d3203a47b941dd90a6215c42a8c23121225046a78db103ba12cc38f866f1b4507764ea8a1d16963cc43f28786825b1dec1144101816e036402785490eb61d84096877b02022b6456b902d03b9087e67a865483bb1d8432886e10ed2105a080c327020104b606c80b703be07f453987610eb615242a68ad70a3a04bc0968a8f055e015c56c89b513f22b4451a8acb158e165c0748f291d321f9442a89411afd04be77e8a8e825b2a3c2a487610a9a29cc56c8a3515962b1c0748cd101bb340474c40db953226ac54a40d981b61b8405b874b0ea20c9c197830517ca1d6c3b0812f15ae1ef438280d901ba194c0968e0681bb1d840ef80dd0b2607743b4879914362b6465a872121ad07764968bdd0f0e293458a8aa7166614ac79440dd83be1d840ee855b0ed2037480a41dd89da3b8c222412f81b602dc5f288a92196))) (q (ReplayFast.packedGroup 6 0x14e42a283111a261d1c152891b0e66349c5ee86e11fbd042e3b6899f044a0dc40ca843109ea174c28a819d0a3a3d3c144810b1dce06146c1812b1fae1daa112c3a11db5042e3b687210622056c50889cd0e8e246c1128bdd0d8a1da455a8fdf056e26cc248827d021521363b6869f133e20fc60f8f4f0a36144c32385470a7203ec66a8cf51dd603e241fc7b70b5e16cc40945398512267c34f85390f6e06042d788128a73267c34f87b70a721c144b445398eda1c844cf869f0a72204e67a8019053e1cca29cc0df06221a6c29c899f0eda05fc76d83710e8e246c11286c50ed2385455a4803886210cc07d8e0301f11fc63b482258eda0b520e4c1c904491f6648880188b43168459347b98ce62cda359c713166e1acc62447138d521a9461846df89ea165c2d08f228d8319fc32345a18d4a2caa0b5c5a102d51abe58686a516111a6e57d86a515ed191e57386a515c518b61cc839b0031135e00882d488fb135c81684d714c20a2418c8f4f1ea211f4084872089f32dac53f44d788fa1c845358a4b06323d3c1898a891ea22b5c3d98c3888fb11f4535830d149511f6530830d051329143528a40847f1edc73683d707aa065c0dac2a500d905e62da879280431c0c31d87a10ca2099c281401f86b60a0418e839118d60bec00f8347051206d411f87b8803f00840bc801e804302ec0bc802087db1e8c64843c18a8e1b02110c1950441083e0b0818e83cf0c2c1578164838718b426b40c7907e031c5468eb50781044e1938306818f2aa4063847d1821031e0638aad146613e455785251f3a0b8479f81e7107e190c4fa89b114e2286c06583090ff2229c45886c50006204c3ed8e9907da070c08a811317f206843f9820f115d11f627c8f9d155e2aa40e880c7155a079c3d4879d0f6a2afc5608ab3198622d4611806508f913e627c81d11d3d13e655484f9157e35c41e044f98782442441f84f90ca6077c32786e115520f041978c0f1582074460f804f129e2acc55d8aab096628cc17080c7155a079c5388a1b01960c2465a842b07020d24323863b172a1a6c69846478a6e06e488e8bf907a621340c38d2289f32aa441f83c103a2307c3b68a331576031c5568431172a06e40ea8a7117f2212455889330dbe34b220ec06511a10f0674e81d1955207446a1424d8f6617020e8caa903a2152c55787b1107e03dc0638a03155907465198aab0a3a0742117c9210ca10746554822f1266031c556883f176229c406587b31566004c55f8d2d0d3e093445887db03a22ad469d8ab90dfa35dc40141d1976229c40638aad0212074431d424d818e2ab40f384e109f20fdc31c8ab4845f031c5568bb114e2032c0f388ab1092138427c83f7156a042431e81d191e22a32063caa90e2608bc0f3883f157e031c55d812d15660934197875118ce306c28e8ac115562abc0e884b3130a31a446786e117ba3342126c0c71d3904b62a68c1c818f20fc0968abf146608bc53887b3021237043a5874d1a362a3450d8aab0932294c28e854d060a2abc7ce804903be2acc13c8e99018e216446a8ab10ec22b04126859711dd04b655a812d157637046a9412d957e08bc41f9025065e1d44633851d0a9a15245608aab009e04b40fe81d0845f08bc1958aa8845f20fc555813f15760f0455984b30c8e28cc1178a8d03ce10745298be50a922abc8718ac1130a165c46988cf05d62f746ea8d9b19a1107641f8aab027e19f455d43c1907e04fc2a68a2a845f08bc1e084e718c50f0641f8321009e04fc16d82dd04ca3a7466d8ed919120404142422f907e0c84555813f15760b840f389f5136228cc631854d0a922acc557822f01fe13c404482f507821b4c64a815b1ad6165c72888cf17ba37dc632825904e50f0641f820507820e6c55443c1907e3dc455842f586420bec5d2817f192903fe190820301fd08be19084e505b60b741328e27156103fe17d8ba502fe03fa0f3c1e7045e1ed4554422f940e2ab45dd81e7940e2ab441f8ab303ce2aec0098045157e15942b18ab10ec208bc17a854904990bd60f38abb0fb21d2a126c013157e20fc28e8aa91b82093455c842d16522182126ca331556294c0248a71151a0c247ce8ac115662abc2cb8a1b107e259c4fa89b1029a12640ef87f11e5209e420c841d006203045bb89b6845f079c55d81091551079e55990e3158208bc0f38563137508be2b289ba83cf3d945548a07155a20fc1978c2f009e2ac40f38c8b03fa0f0417d41e7865e2f9c55f8aab0f061c5c19c8aaf0c8e28cc559896713ea26c45468f9d03ce1b946b341e78966165c6688941127e250c4a2885505d6308c48488d5045e1424282841f0e82132c12687e71aea1f1c1c581e705e90936357824d0ee507465468f9d155e2acc2cb8a3312ce27d44d88a7114360c245b38cd1128224fc4a2885505d6308c46a83ed0a1203940e84b678f0620fc370864f0ca22ca620c81df0fe128ae5f28e9c940f133c50385d3141f1c4c8034a07955620fc5598a0701ee2aec507854b17ca3a6a507c83f1566281c07b84cf141e2f9474a8ab1144f1d941144a0f907e2acc50380f71d39025e26e80970229281e5598a07155e307c5544a0795521ed4501cbd514e228cc0658aab0a4213d45468a1b01d229c41848aab107e30bc529814d13c7012472c827893771c4c55f49ab8b3e) (q (ReplayFast.packedGroup 6 0x31c1d49039127e308c8498ad687532d740618a8a85ef22142a58a230a2e16bc2d98d2b0ea233a478d421b8a962f9460b4193832630020f2c1950031064e2d0821b032603dc3af876303ca15342a5879b0e9a1d5c190832b09ae0eb46c68377097e3d740ba908b10e5064e10d81e50f36064c1d483ab00321c3c3a682f70ca116863cd87610db9064e10d854b0a9a1e6c0c944bf990e12fa10dc54b0ec22c140f2821b07520eac00c879b073a35bc07184b90e123b9210dc76303ca0e043c1854b0a9a06f43cd87610436214c45a89290b4230bc2d545a18f0606f42d08a57145a2f0c53145a1818e0adc3b08c29061a28f210dc761152e1d8458d8763018e07941c087830a9615340de879b0ebe0adc451861b0b42291445e80e910b60bbc10d830d185e29922d5ca3d0437371443b8cdb14e507963b181e504361d844a3421b8b5615342a5879b0436064e3b081930d7629720c9c761041a064c100c4990a02024c04782011e2a17ec24e4193841a064a280ce170931086e0f287610a023d1410d45ab8ec21e6c3d2874c8b432b9c5228bc3153d135e66d8cbf136d07963b08b1f0ebe1d8458e84d70ec2079458d44d78f361c0c0bc87930be204f20f2c4d70a9615343cd876103ca14041928ac88ad328f40658af28a031e6c3a6421b864e29720f2c61b0f0606f428e876103ca086c46c88bb152e13e45168bc314ad13e66e08ac88437031c50d82b70b5629420f2c74d0c36190c3c181bd0ec20c1427c832b143623644508743117623ac42d821b0b261e4c3708a9703ca140432544f9841a440226bc54b172111f63c18008876324cc4a08db10fc90dc654d8a8f0f6630bc4f742898b66267213ac00903a1042e816814d133e1db42b48f4f0f66042c3908d6f1ac5042e23e86470eda15a47a7837104ea15243578421009e0a2428e83b109f2042c4cf866b1b4229840ef8c0a84eb1db42b48f4f133e09d453086470cd611f21d8c76d0ad23d3c1958baf133d0dc63b685691e9e053426b410b8eda15a47a7814d09ae1db44cf85691e9e11f41b885a10216153413a865f14c10dc63b685691e9e0ec41b8899f0f66165c68d86ae8ad33f1423e45258b86356a23ec14d12850e963858732860712e450142d586520a9c1ce8b7f07da05e417d81951d9107463b480c6829b1db40e88f4f14561db40a6872107620dc41c282d50b420a243b681d11e9e267c07b84f9069e33ac34d814d0e4218945d186ae85ab1db44cf81d11e9e22bc1d784f883a340b41d285a10a4a1db44cf81d10e060dc4370814d0e420c0c3b6891b17ba0b545ba876908f90c0e1818746874b1db44cf81d10e060dc41d2814d0e421a7c3db81950ad21b04153873b0976191c4158747060a0c2c1ee8e6d09f115a60ca899f0f6e1b8434f876d12362f745ba878708fa164c5038507832a1edc39484bb1a4d07460e885a10b9619cc32342258b6e08920e8c76d0a0e1db416a85250ba615a43a3891b17ba1da40e845698eda05341818720874b1db41d282d48a4b14fc32343a58d3e267c29c814d0ec21da423e83a50d5e191c2b4899f19ea193c21987d883a31db40a6872108fa0adc1c285a10c861d1c48e891b18461b144b181d0874b1db41b885a10e421b7c294890d06070c4414441d1977e1e2c0e8899f0e2e167435980511b6e0e94181447d95720e963528ab48607274c448414d8eda191c1d28a61029a2dda0e8c6b10d4e2cda0a6c3a507620c0c323899f10c213e43f881d1001233ac0a643a588fa31a2181c3a50a4a267c32b8c4110060c0a32bc0fb133e1db432b8861033a2bec27c46578eda3d3c1d280fb060607f436043a58a4a3b9c3b6843316ce00641d583a508fa191c4cf8b6b03fa29845c085a10f2a195c3dd4b8181f61db40ce8b778cfe3d3a5b5c47d0ca12d9e23e8ee88caf21840e888af09f10be617c8656965316bc2d980188a4b11f4327449183fa195223ec491133e33d423e86af0eda03ec29244918eda267c381837109223d3c67a847d0d5e03ec37086470c9a0bfc181830507021e244a08c3b0e8e20ae2a282888a4b20ac16a4491933e33d423e86af01f6218427c819d0b4222bc5b3447d8922267c23e8861165213e2248c99f08fa218427c84f50c8e1ec46758d6f029911f63b6899f0e060dc437086471e9e14b4339847c829b1a6c530876d051219dc248852502992d9e06383a505fa0c948164b418a5236ea594c76d15f716844578a2b8a4a031a503c60d0e760a947d382d488fb11f448d8bdd0f120e045668e7d0ad111f63b68747060a446423e4a038f4241924b4c5bd0b7200624a2c7331b9a1c52457c76d05aa22bc16085d30ec200224a1cb350d4a2d02457c99f1b8240b21d8c76d07612186190813e909b3f0c409cd01108d042e085876d09ae267c2a6827514c22cd433586468d831b0453045cb8eda1a7c4cf810b1e9e191c3db8d770ad319fc53045398f6e33d44b488128217042c09682890d36267c07b84f90eda259424881d10a4b1da416a449194c21db423e86af0986149459b86a70d5228444c189cd069e0ac416a805b0b961d8442288490ad20dc45bd885d1d56090a085c99f0f6e1db434f883f109a10cc409810b0a1e12443a58f4e8923267c34f87b7109a10cc4098195107e191c085850f0c1e12ec3b688030e42182c144822506e2) (ReplayFast.packedGroup 6 0x3fc32881df0186011c550801f0f06291c85c832b115a365c69f8a67040e0c340478dfb051a066c1e9834906b63e3c0638933056e0e1442a82ec81ff030c5a58c1704c216aa023c0471f6e1b846348c16808f0c8400f876d1f6e1b843278d4903ae03fc08083ef0c72117c6ae8047029a0dea080c7830eda0c8407f8e0118c630e43de85ff0be63edc370864f1b2e3dec21a818902021b4a0c4c783029a0eca080c0bb0ab216aa07fcfb70642365c631851d1872007c67d80c30f0642e445680ff02023ed41dd8bd901f2153a080c0bf1fca2f641c0840105c62c3a07fc3c90a9d007e3b687830186291c7db86e11cde04b44568189161e3cc429581ab0656007c1758283154203fc88681010c9e35244f581d7083218dc615850909e2037c044842f20f1040606181ab1f6e0624737812d0656007c17582831542013c6088101182d0a0e0618a470f0622b4587852b1e623edc3708d991ba9007e73780c30f0604b40c48f311282007c0a689be803f1e0c061876d1f6e39bc09681891e6225043c58381148e22b4587852b03560cac6d388d311de24cc0278c1116961bcc37a8a1d131a27541708bd9020203fc00b8e37003e368c86189f3192a056c139401fa21a3edc19587830dc2193c7bd8d4913d637ac0eb8c2b0ab2007a0d5c0c30f0639bc09688ad169628744c689d51d2e06ac49989410fca282c20b41ab81863edc4ea898d143a291c5a587831cde04b44568189161e3cc474b81ab15420a0c29586e105d60ec420c850901be31ac29bcc6920150ec66598fb6835714ac37083b1061206aa141ca470a5628744c689d50dc20c141928aa1076206ae074885505d63a64141850883131e0c737812d115a1db40618b4b0de61bd45238a1d131a275460d854902860c14192832b14ce2a8474b83b1055e369c42488550a8236b401b87e50fde24dc61188d517c21e1447787e306aa38aa061c6e501862cac0c490b91cdd062637280c316562c743b48e6f0f6a30bc804414d8ed216aa061c7830dca16cc5a785b91d2e030c4688c230e3234e42e540c38dca16cc5a787830b723a5c3bc85d30dda1bbc7db85b719f6426c29b80cb0312053475a8a9f055e0c2421580c306ae0d543568c48829b3edc37086e50b662d3c3c187790b6e33ec29b85b91d2e174c84d81ab161a3bac0658a650626030c0a68e870ca206c477a40c38186172e0e88b1c8b6f172c37285b714c9172e3c185b91d2e1de473785d30dca16cc5a78a191316274c37686ef1f6e1b8419783390ea22c3428e8da70b2e35d40728eb51266193c54f82eb181916e673786e51f6e1b842db8a65163a08a45b2864f03aa0fbc21f8b948357165c4c285e50e3606ac4998d8e8b6f19f46d345b38eb616ae58f86e5163916862a687c489ff38845a443fb8dc62c7200fc01f0ed50f263708eeb1f6d043e0228549160629347bb8f5b154e1dc4499884915b2043c19782c71a7e2a2a163c34f00c1043e2a48f5b164a08c43b080450022434c28e875b1ef61da406383d1021e18e472d81f318561b6c3b8855908b624b449b811b01723e2c5ee8bcd11aa0b1c2d084ff197e3f5c769826b21fe06741c28db11b0e0fec428835106a63122087c01104620f443b0804521a61d6c7bd8769018e0fdc6408559023602e416383c9125a043c5ee85a195322ccc4568b748793031c3ba901106923ed47d1410f8ec2011428e801109ea1da40638643126624d449689371156223448488f717ba23542db810e858f031c5ab900b15422b4c19582db069243843ba42318ec2011428e80110eb61da408985a10b6616ac1fb8933126a24b449b88ab111a242447b8bdd11aa0b1c7bb85b715fa402c27083c915a602fc11845b3906615242a580870eda305c86980870ed218e47bd81f308be30ac1e485591c6a27fc6c18f4b0aad0f2619083c91c010b1e3b480c7010e190c3b684f507ee043c5ab8afd2016138456980bf079208c67838046821f417c2d9810f137225bc5778adb146e062437284d909c21cf426380c90d2a0fec7358231058d043e82f84b30bc617ac0b1867d134a29b45168a590dca166c26c84e10e3e131408786d11756111a2dbc6a30b67299433e8ae68b5715243b480c70a961db43ba877106921a7c3b290111f463d441e480471ac218e22d0c54b165a13d42d08c6e87930c941e4809101f641e21e4c325010e066c1e484bf8c5a38dc00c43c9864a1da404985b90866146c72e82ab07920be424f8559017227fc1b4804687930c943b4848907923dec7c240458a92152c3b680452032145c83384bf0abe168633e8a5e808b15242a5887f010e011413a85178a2e370478b45178eda21fc28b8769018e1f7c0438eb520920e1480c85a110fe1da406380870eda015c81586a310a21b543cb86f08b431d9443f4517a212135e3b280b6897f21fc3b480c7010e419c52c8009075e19f457e43ad8f0e1b8463440f385ba075c07982da8757165c39343a9819e002c86e437f884214bc6ea42f781d210646d78ba8850b14343de421b8cfe29520ceceb914a102560e9822680d7152c10d8d1b00d617b42be8581173639942498e8909dd01ae10d8d1b0f4e1ed4027854b0326337444280bf1dc60bdc1f7841300d201ac3bf837f195a3f945cd836f033a164c7698c17066e1c340fd812f1ea2089c1428095068e)))) (q (q (ReplayFast.packedGroup 6 0x90e1748c23069e1154244824308f6237426a8b2d1b523ac226ac1091a962a6223dc24309121154611834f0eda2bd423d862709a911ee611834f1a721a7c1748af70c7606e43ee83050e9a1ecc46442438912115400882c10f6a090c23d8af7185e2f5460f820088f7090c24482e918460b043138fd515fa259451c846906262962121c48908aa00441748243069e0ac4182832f064a2e7c16584690372032c520847b0c79122622a8c230eda0b0419a8d5f158a0ba4611834f0562122456980ef9b5203ba244c7b10e9a0c146478a3488f72e540118e0888d30d3c15882cb173e0b044958e4f207511561748c23069e0ac45798ac908aa1ed451e82c700b6117e54b8d6f14b911563b6911b0fa510063a884ed060a36721fdc76514790dee03d811e85bf27e416f8a0106f6288404c809b08021ecc1fd81091a3627c44fe8a0513ca26bc0748fc30a5e32f221ec32f080f0a9c6494401984628741a78da914121d9450c43fb9b82279418989e886f728241bd83c9984634e43b2810a86f70dec1d9c31713c90dee6118d390d3e0dea1d8c667123d0dee17482e39c722e7a16fcc230fa60ba42af8a0d05be288417180cb13c90b8e1a782b10596279418989e9194227e216fc34f05620a544f242c39de628520d7c62b035d0a363b089c4850b1d9402b4283997a3a62138cdc1012d03ce27484e301e509b618b8a4c845f0b0c22a41ad8c7207cc36d41ab96ae062633c8aee82a709940a9806c81eb0e0424440d394364082061c4031425025e04b8a8b15de29b47c6840701da269a04bc09701a6030c07a8ad882532c943ad87de81eb093407a40c394da31140c480c314da293418982c115de012404b8b3301a62c5429381ad0dae2b643d981090e962a9c0d5866b01d221645a48c510932045c08a8e33030e02fc59284e302523da20d6c189018629b41608aef012e034c3358b490ae6126431d81b103b2097c5b08f66835729b452683130582034c58a8aef154e19ac07482af1692396417841899f1a0b045368aef134e1adc24383e91232103c3358b490dfa351421640f5837a2c0c58a8aef16662d5c06187f716ba1f7c299806511a234143b28dde81a71fdc0698189012e03d455382af160629340658a6d061a1f7c5ae90ef01ff06ac06340f581a6025c3ef8ad9160629b408480c301fe2d7452682c10626032c3b380c701ea06ae1a7842a81ff03fc54541899516034c07fcb2500221d941d780fe81a7034c76e8ad881a72bbc069840714d9034e7c686270a92025c3a58751021e030c3ac80d306561ef2087c75101da350c1984097a1fe2d5c67590ff16ae1ec43a5913314da2bbc52680490a9606f458a851d160643fc5ab83af15163e340658313093238cc1fb809701d22a9c0848ad881a7034c59f40d9976e030e3fb80c315de0a0c6508ad881872d445ab8b5d0d4603fc54580c3126e235449a88f7121224cc455804716662bbc33184b30cfa2d2438f8a6d01b214740c48b030fbe384468281ab1d6a043c61341ab966628a44cc89e1162a3c9c6ef8769035a031c136827105bd062602380c3126a24245a88b5716ba1a8c577867d14da2ccc3318b4901b212cc38f829301fe2a2c4998855067229340278ce5154e37cc157880506120bc40ef822b065e416c6b540ff9eae442411740c381862c0c07f854d183a2b6207fc0c316061fdc07f818903563d5a141d0f516ad06ae196874d1e5610fc3de41898fee2d445ab8b5d0d462a2c69c8d6a81ff2d5c59f8b250452436a061cb2501862ccc5a88b571c3a0622061cddd0eda2c943b48ad921723e22023c0470186064c56c80a3008e030c0c981ab05c203fc370812d0f6a42e47ad864f185e1944719850101263d720d5c0c30326011c5538c4f0355090e3da874c8357030c023819315b106263b085be818706ac286804715de030c0238aef115a028c58a85270356013c5268b250eb608a40c488f91515030e87a80c28357028c06180470356090c87f879d0b81090e19780a321f206ae07f80470356319c1978751149a2f9c28e81891516022c61b822f84522c920c4c04716ba030c5a886e70dd2028c58a88ad145226644f080ff0dc2193c634865108322a9c0ef80e91b420abc18482f10b32214c3f78c23031106ae061804721fe1d8456f8761193506266f88d6a82c73bec53640a38146058c0c4832f182d06260518163008e303c7ad41638146030c02381631a36306c3ce832f21fd058e37080ff014606243288c1f09ea030c02389150356303c5a889e114522bbc4568b5d0fbe2c0c37486e70966348449b88d51a0a17ac0b185a483570cac49041898ca21ea45f389891a362482051c0471c46028c3a687510a960a12051c1ab01fe1b840c4822f04861d84051418981860cb40c441ab9a36090c0d5878f173506ae07f86e11dd6194406181ab1fca07dc0c442618cfa28b20d5c549048603fc3708eeb0ca206ac0c9876101863554277847b0b1a104c22f863b043a0622121c04715b106ae3ab80470fed06267508ac2829b2bb4080c67d14d503fe061804709fe1d8458d80c3008e13fc3b083fa818710f4023c0c3003e16cc5aa401f803e33ec0618783008e3a5c5a580ff154205345238309055e032c3b680c708d23d8416383851092090a07fc0c3008e3edc370814d0a6d011e73786e11f6e) (q (ReplayFast.packedGroup 6 0x1dd40a287dd087a08d45ad8aff070a0d0406787fd10be038418d43418682308c69c869f04b608d43548b4d0562218c761843d16b62b541c28aa3070e0ba41a782cf04920d0c056811b02ce02bc05f87dd060a0b7c189804f14d2135468c81cb0c7207e45a2840d1146187c30e84ef017a120c0218018815f096c17482b1069e0b3c6118775028a34e41a087dd027610f411a82df10c6134c05783890d520924761834302ce047c40c87ff019e0c5c75f4389815e134c31381450ab611b434f80bf00560c143e786b510021a14067831706120c4c57f8aa315aa29a415384f109da1034207804f1de607e4116894503a6072c3db806d1642154c09380f90179096e17482b1069e0b3c6118775028a34e401587dd046a042c12d84d3015e0e2406783171d750ea6474864a8713308c1a787751a7211b421e82df10c60ac43fd8801102a1f3c2ea82491d862cfc1bdc3430712047a12dc2e905620d3c1678c230eea051469c846d00561f7411a82df1146096c18b80c113b22cec30b8c4c84b70ac44518c231a72042c34282e9069e0b3c3ba814508da0d0401587dd027610f411a82df10c60b041bd8b3b139a2cfc35a83151f6609247618e8f1a320d0c59a80ad0c3e18743e487cd103620f412d437b98460d3c3ba81451a7211b401582df10c60ac42ea856b0f9e1fac40d8801107a0ea41bd823a868304ec1a782e90fba08d45a98317148d04ee1a084cf18460d3c21e87751a7211b407282df05d20b0428084d1005a04ec1068315001236ac77f413b8a0213446118d390d560d3c3ba80e51b52218c09d4501866a0b043b68c23046a1c5c8668b208683308c16f82350a02264421e871715fe33c441a8815084e2d6c1a787751a72218c17482b1000e14bc16784d3018a0dec451825b06811406611843d0e2e34e435580e5069e36a43ba886309a214cc5818007027714bc09d8fcb0a02068c46588388a5f00b46118d390d560d3c3ba846d01ca36a416f886305621f3c3f581af103620a441e88a3038e140405a852e8a6713440168c231a721aac1a7877508da03946d482df10c60ba4158842719e21fac40a8835105214041bd82cb062a071c005852f83463fe21bdcc23084e0d3c3ba8d3910c60ac426980c51146047c0b3837a89a3308c1a7843d0eea34e423680e51b520b7c43182e905620b043ee82cf060a0c5418b802b028a3a3c3e787eb0fce206c400883d0752134c06288a306f60e0412d89e11ec636244ac8b4884b70e1c1c484d104b50dee8368bbd06f61342286c23320d914061a782b106823f2c13b823289ff134c318417f8f3e05fc2a387230c5d13ae25c8d8c82ff1e7c2d888e10a8e2eb4317851309d605fc25c8d8d0a3113be4ec899116e513a639887330ca2193c25c8dfb1d16081a26ac2a7064608b2244c67915bd10f63b08235164210f423dc3171479117e6658b1a887b1d8421e8c231a720ba45cf81b90ba22c6221ec627087908d61718235087b308c69c875f021506be1298ee1035d0b8e04b800d164908d611a80978ec2003404b8c230eda0b0419a8ad91b821d947c4423598461f4c4bd82e3152e27141a7800d046a2c940c98b1705be0ba43b682b1223615942b18549160a28f418481a515921e746178a5d1d9a32a421e43779bea0dda171c00d164a308c1a782e31b5210f63af8b1c85c72b240848b1e846b0ba46118751060a1fd469c40ef867e0d0c0b38e54801b090c006812d01de090c006854d05d2308c5698d390d561a7c566888b05c503be0068ceb0485003600680ef15961ecc4bf89c90486218c174834f0212346c54c8ae1147e2c1c6c3838501d20c24297906d1b8a2e7c65581a5034621640dc8c51117610f41f18a5f0f8e012440c90e9022d03be6118d390d3e03bc71c800d01de308c1a787750ab634e434f824305d20ac43ee82cf017e08d41828c1b058213c4276840f0a3a117c785812f158e2b0c75a8597159e10843be445f8f663d9c1538004846b0034077834f05d20ac4167802b0c4e308c3ba8d3908da36d438b82df10c61ad47618385046a1d945688109153d08d65648109152d03be611834f0eea34e42368db5001a1c5c16f88630562042c34280ef159a260c3d986b51d860e145ea8a9a81df308c69c810b0d0a0d3c3ba846d1b6a003412182df0baa0f244bd8ac90fd61f3c3d9883d100203bc0dc81c5087a2972077c4cf10c60ba41a782b10fba0b3c1d483090626117a02ec309112626ca006cc23069e00343138fd512621d9458f400d98460d3c0068ad301de2b22006cc23069e1dd469c846d0d3e090c26782df05d20ac4006897f164e2cb4072805c801b00345fe8d730eca308c1a7823505d234e434f8fad0c7606e43ee830913ad08d612187830eda0cd41608325046a2c7c5a18a4720162ba42a081431e622c3c79687650efa2d2a11ac34f184636a411a8995163508d66b9876521e50036611834f08f6003411a8b18801b0d3c19a8c231a721a7c17482c10c7606e43ee800d148e402c75a830915410036121834f05d2308c69c869f0c7606e43ee830518360ac4167802b0eea159423684cf05be218c6d480e51be21f3c41a880107520c4c184800d1f5a3ad4532400d8c721034703800d0eca2a5a006c1fd001911ee6118d390d3e0ba41a78b270c7606e451f87dd06260c2452f8eb51531) (ReplayFast.packedGroup 6 0x6ec3d98d1b13ca280448a80cb0abe046449c8770837703bc04e809f143a011c38f81bb120908ce119805300aa01bc038807300a208ee618867713f908ce50289ed038a28344fc89e50a5607041068099013627f424c81df02d204244f880e905050716029807300aa01c4028806f01de31240d781c113f2027404f81bf143a011c38f8907115619c4508863d025a307c1fb89e51402212c50241c1862627920dfc099013633ac4f289fd1402032c29d8119101a06ee16f813b827627d20d7c07300e201bc02a80510d3e18ec38941119da2288408882dd065627e2088ced11442044428e89f906561d42088ced1144203bc08881af075e28720d7c05300e60154038805100de312438b8047035d04464f280bf1da2288404c809b120e203c08c8111060a0c3406f82d913e227e45ec83bb0e9906be04e809f0e3e1a7c350863b142105a633e8a1c82cf15144f240458a3a28345148fed20be165c0228a0482bb03a408b41458f0626ba09dc769141104363b389f481c31adc07083e881df1d9450440e18dfa1d9434e8471198a10b206cc6390c76103c0e581d3115201b205dc765053502d656c827101b1012621080e906121b140018e991afa0f8c1bf88091715002e21e805b001608d45ad8e9114d9002e05a820d015e00b416f886318460d3c1588d390eea094c23687cf035e206c45180bb0092002c0d18ff0816b10f402d823516b60ba4611834f0eea09b46d5405b80b602d4611834f000e1dd417482c11eb2378c00280e10219016e05a8c23069e001c3ba82e9041a016c6d580e7862e28d202dcc231a720d3c3ba846d015e094c01682df10c60ac43e781af1036016a05dc0af10c641b40d18048816b08d40038ad480b7228c024800b03460dec19f4049815e308c69c8253069e1dd423682df005a1fac41e87e7104e1f3c40d88630562071c65d823b016a047c03d81670a19001e057802d027608d416f886305d2308c1a782b100922d4c52380071a721dd418b82951b5a0694129846d0f9e1f9c31880bb1036209c7638cbb038e246c0d18bdd0686282c08f40498092016c0778c23069e1db43ba911b099e00141068d3908da02bc129802d05be218c17482b1147a2c5c18b8dad034a3b1c3e787e70176246c40d88271976039a077cc231a721a7c05781b90c760f22073cbdd038e282c6b440bb984634e41a7877508da02bc129802d02760b7c43182e905620c5c6d687cf0fd618c435a881b107a3b1c0df823b1236047c5ee8a0a80b7308c11a80491a720d3c3ba846d015e00b40dc843d05be0ac45248b2f1b6a016c53481af054e228c05d825b154502ee057802d184634e41a7877508da094c16f87cf103608d443182c1066a361c05a811f016205a402e405b858208340044049815e04ec11a82df069e0ac405d81451492039c0248a49184606e40e28b3b05d2016c57f8313059602fc57581a51b5a03bc22d85d10eee156c4428b210d1613c42069125090e116431d86d70cd62d1466a812720523c52024c235069e02bc17482b100b60c4c16580bf15d601240d28dad037600b44318aa31b0e2c8457f89d90ba615bc34588fb0a3a2c447e180e910b2314445d811707c605743df881c81df2bfc0e281c113b2174c0168c2311322c8431888fb0eee2c4465486b481cf08d40a28a49017629a40778aa30612039a077c7b7064603ba073c145046a2924174834f05620b2c06581a51b5a02ec2e980af005a0b7c4318c231546361c1c2906d048a09243bb863118460d3c15882df046a02bc05d814505d229246d681a50596032c57f88631546361c1c2906d0346091412487770ab602fc53482a703720b0419a845b062a206441c811f02b601ec0b48037003208cc42a894101ce2d140fd8fdc862b276401688270f8e071c1ef86271a49092653482a70f6e06e434f8d77009e089c4f3815b04921ac431d8b3a849300b45fd41458176174c1748c23069e1dd40708145021b36ac08641458f6e0b041828fe101de3a3a086c2b105be02bc0168c23069e1dd469c846d035e228c12985d305d213fc16540e1815e308c69c8253069e1dd4236802d02760b7c17482b1213e0c541658dab0d6a13fc07040bb897202443db85d3015e06e411a8c23069e0cd40a28d390eea1a7c2ad8dcd0e620a9437f84a5093e128c0858d4704921904036840b1ba204342ac85570176146a086c0af184634e4129834f0eea11b401682df05d20ac451e8317052a04320a2c0af037208d4174834f056229240a28aff0196016c1658a69060a101a0a2c235149212e43db80af0372218c1748c23069e0c6c5518d870612046c0a28249167624ac53482a717c61cec34f87770ab61564590431b83720c6c53481c516760514124c4b90f6e09246e68641054a103c6898d4700d90c6e153825b8646324a124c6cb0dae344c6a341458b522c82077c2a70c5a0f6c0ca8019009e07e2067c4b91b9a1ce46e78041002902be17482b1069e0b3c015813b05be218c6118d390eea11b40a2825b0c4e02bc06787cf0d6a206c451868d01dd03866118d39046a218c15888a301c21a3483640cf85d20ac41a78c231a72033c63a86a907f62912067c2e905620d3c1678863184634e41248343015a3b0c0b38775028a1f7406783171c31033e17482b1069e0b3c4318c231a7209241a180ad1d86))) (q (ReplayFast.packedGroup 6 0x28e0b380a3064a26d2051c9c5135a059c04c89cf007a00ec3b089e102d20cac051876911c505a63ad89dd02ce0c144d4827f10a608d40e840a381da1d940514167807a00ec3a889b90a3a152c4e489c50ec21da44f089b102ce26a40b489ad1752215c447809a82d302644e78167135203b460d89c50ea2152c3b282311c81059e04c89cf183627143b489b10ea2152c4e489a1137a147406582b102ce26b408989a50eb60c4c4ee855f01fd059e01e803900760c2413c409b8132273c01c803f01da275433e84b3134a233422340998132026a0aec5c320c505461948bd3022f07541b48b8c81330264086c28d13c1026608b810d0f06269404c89c10cca27545d180090277031c3b489c4822f190c4e280110132270460d832b1369043604c89c10c86043400889c4821b152462a89b4813302644e2409f84fe26a204cc0990137276433389b88133190c04c809b13aa198c4dc409b99d6004204cc76113c200f401f8099117223ac621876513a502663b089e11392165c01d803f0a1214ac4d0407385720aea038ccf314f901be063806f128224fc42a82350d8501be5ba80db0f0d01567e08c0512a9014e3e9834f1266212463a40518c7a0fbc5ca404d8a563682014c00d00521f840264045801a00a401c8b7c801b27e400689e9022e28840228dc114390116037807100a601cc0288055008a247c33189fc808b26bc3c1800d13d2045c5108e2d144a0574502809913da2f94636851d143a026c50680450466027c467838117ba3b6467089f114320e14086409b822e288400689e9013227b46368a1d17ca0574039807100de015402880530a9a3a5409d4099801a27a408b8a21013227c419381fd0e9a026c3da87b1009e33940a88ebc8137045c510800d13d202644f883370a3a057450289af141a33dc04f409982ba28147168a25135e1e0c00689e9022e288404c809b13f20cbc0b3812d0ea2279428e804501d20c245ce88d282cf05745028e2d144a26bc5008a090ed227d41a783850c4a27920aec117144205745068c1f13f105764d78e2d144a1e0c00689e9022e28842e989f9065e3ad460d89f11402057402288d311a227944fe88491846363c34f8dc1143a19bc5088c370c7623c44f6415d822e288400689e918aa27e204fc09b013e08cc62d8c6482a30a1c634413b986219bc4fe411780a60154037807100e6014411d8117037e287208bc9f9027600344f48117035e1edc1248a2902a235dc13387031ba6082a0a8c00d13d204ec3db8249145227f40a88a01054e31c408b81df035e27c40b486cb02ce344c4f2817f140a0574074880b0d8a3a64179907f13d9092609d8151140200344f487b7054e31c40e08a25022e077c0d789f102d2092434f86d7032e27f40b38747125e246c1a486c511360f644f683811e3909b648e891b18462f743b98c9f0f11096e3708723002a18442c9851d17b61e1a124c7b7001a27a4153811703be06bc4f881691aee373439d86e113ce141c4fa82b71a0507063638b97198d05460b481510e8e14f44f24151801a27a408b81df035e27c40b480990136246c49286c518a227e44d7808313ea31fc4f689e5019614f408c413b93f2283409d87a1145227f408b81df035e27c40b4853f0e8e246c3628a090106092209dc00d13d20a9c5068169027628940e08151140227f429f8747123a282400689e9011a27b400582498ed227d20a8c1690a6a157c0a88e788383096c502800d13d2045c0ef81af13e205a43648da504ce1cec23a89fd0c8214fc0e581d50e8e092410589ed1236164c32682af0d8a2de209dc00d13d21b1c62c8c87001a27a41538f66822f27940e089fd02d200344f480990136027c2a2811714020a543a3411793fa15144fc81c104da281409d8a0d02d2026404d854705362494628811701be09c214dc545001a27a43e089ed0ce6022c61b8a10852b19cc49189251422223c6288653023210640658447119a27b2138c2710a290a0e0058be084e3169c504426d93fa14b40b48747124a31440ae89e4827727f429f81af13e205a43a3891b17ba199c33c8a15143a194442786e1027628a212dc52904b504ee5ba813a82bb06bc4f881690132026c0ae41af835e27e212dc233049305a473d41af801a27a419189fd009e199c50a81fd181206ba11dcc310ce627f2119c597135d086618f8d3e838327f4039807100de01540288053076105a64fc81c1143a05a400689e9038228743368a11038b07541828d4882d327b4185816913e107060e083b313d9070600689e9054e0c144f2831113e207042c48a14838300344f4830500e601c4037805500a2014c69f865b186106fe33c89fc83771c1427d41af943a05a600689e90cc20b0a0a8c92511aa417a0a2c31d02a103be065853b185900364fe806f00e2014c039805100aa0034335891e813b0c846a4400d80a60154037807100e6014411d89fd02d23b44510801301da28944f681af037e3b4451081af01de06e40a280ed13da003404e41af860a1d343d989f8813b051407689ed002628944fe820d013a026404d821903be12640d7851d008a15244698a0113ca203c74141af9a8627e2006ca2900262894418800d0275044685a81d881df3b5c1b680ef022227b4029807300aa01c4028806f1892026404d81af13f207040e28a0d0466) (q (ReplayFast.packedGroup 6 0x1ecc3ce84ab0a9235cc05a8b051bbe1d240278a3d163e29ec256894f05c6031c4c08767152e0a2c58e8d3d0612334c0ef80dc85c70124564879d016a1ed458b87a916460b8c49f8787108e1b846348a96895b012456487b3106512ae0248ac90f662b7c58f8c551935067e02788f880930124564408584ce0db2024cc2f14ba2b7c4388adf0092064c6178a5d0e9a276c042819f1db600843818bd1077a1b246fe8738833f19f458f408598261d2c61787910c9e194443583ef1c6501263a28049010a2c6a024cadf164230bc0244085964230bc3a6874b18222f54182851d09560024063875d185e02d46088bd50e9a0c143a5851d09562c5c51e8a9714f6021468d8b051bbe0a2c24c81df009a3a6420c88550c9e250466f4085964630bc6088bd50e9a0c143a5851d09562c5c53d8a97055e28f44bd8af3223615a42e0842b07a20d5c1aa87671dea2e5458e819f03720214683829b109206444998024895729ec54b82af147a29740968c1f15be15a414589e28953194466744a3a25218ea24ac30d1709120e1868fc31a020b42240cb971dbd043636387ad0ae62e5c0e0810c88e33254044436fa26e0dba236c9b31c9a38521bcc3790321113604484ec888f0b5c27844078a2a2e0c24943fd95ba19ac58542638432227204ac2630129097e03390a904be2e32196c1d517ca0cb45b284e705b90fee8978f4287d3035c7c143cf81be38521e6c66914ad0f264638cf51dd200621ddc40f09010ece53a8d39155506662b783b308b2125404886070c120f3c0cc43b38ade3efa1d6c765008e0eb21d8c10b0ee10eb64858b4c87573f845e4438f82fe1e2a1c4c7a1073a1e4a1bdc7711b6e0db635486a703210d864878f2485a70b5c169822c81a7034c063407384660642024c66b14b900e601c8072801b00340244359801a13ba1a1c039001a1a42139c039001a09ca1a0c039001a0ff2193c00d0072421218fc00d19e10c6e00690c48497003412543158072332214bc00d052d0bce006856c83c300e400681e085cf00341ac42df807212aa161c00d1be10aee01c800d1ae90ae601c8e84853700e472b4295801a00e44cd428d8072003437c4287807200347554285801a00e4705427f807212b213cc0391bfd09c601c87c284cf00e43df4249807200345b8423b807200343f94233801a00e43f7420b8072003417341d1807200343f440818072003404041c5801a1f3a0dfc00d0fd5017e006805e835f00345bd4191801a1f8a0bfc03910f505a600680390fc9059e56583ab158d051e1148c1682771b5c4f54121a03a2d1a079cf471c9102be3398aec81473f9c55e409b8cf6297204cc90d00f31d74558403b801a148c5e5803a80ef12943984075867e0d1409c80b0807b1da455f403b828e0d6201cc07513b226e404c89cf007226d401d803d1352022c0d7403d82ce27744da8099139e026c4d28077007a01dc4dc807513b2175c4d04077936a026c4d28099139e01d405189d8807326e403a89d90cf200e201fc1d701e618fa01ec91d1236002c36289b1130209fa01cc9d5137200e401e89cc807326e403a89d90132273c01c803f0c7618e41fb81bf139214fc03c8cf5027602bc2548e2f088e231c44489c1000601da057c07513b2272429f803b0c72103431d8573136a02bc398873502d20a9c1e6806d0bb2076203cc9b900ea27640df89c90a7e05fc01d8639081a18ec2b980af136a00ec09d8079134a074c0368191024102be01d863b037215cc0b389dd136a01d44ec8e6d06ba26a44d880af123a1f044d041bf8132273c0bf803b0c72103431d81b90ae626e40b389dd136a01d44ec8539032a06fc036813b1aa204844428e6d06ba26841b089a913621f04057891c8277072c09d41219aa204840ac41bf936a065404887b700ea0a9413283e103a642d41ee862d066506be33f89a482ff00ec31d89b902d2389c4e2416983a604ee03c89a4821b3d9c3c082a517e9028e1858ef3135901e603a867f13b100ee4da80a3013626944de8099139e043448d86c5000600ec3bd8078821b26f403a89d9134214f404d89a51cee1d1c0e289a8814701d44ec89cd0ce626e204fc2a70b1d00f603a867313b100ee01d828d13c200f44d68ba91362026c4d280a318fe027a051c09b134a0a344f0807513b200f401d8ba9061626c463f89a8813701d422689d880f301d44ec89c10a46256a03ac075137101de01d803f0a12165c08640758146270403a852700ed01d64d0828d13c2028c4e080750b2e01de4e48169025a26d203ac0a3138201d401d803f0a1222e44478077135201e44e4866f0136273203cc07502d215345f2817e80ef00fc05189c1007a36844d6803f0146270414689e100761424175894100ea02644e7867d075a269203ac10d001a028c4e081690132273c4ea8ceb1392149c00989dd00f201dc01e80750076252401f85970a1204c445a82eb1846234c4a088ef19a2268409d89cd075e36044d485d51b422dec1c788fd19761bea09dc01313ba02644e780ed027626a20b4c9a1014605a418287510e9a153c3da89b482d3028c4e089bd0a4226d44de80a3138205a44d4832b217243e20bfc67d134905a626180390076032c08a880b000638ea0b3c75b1389028e0518099139e27140b382851349059e05189cd0cee26e209dc2350275) (ReplayFast.packedGroup 6 0x2440a641ad94ea032c51b418f8eda06c4211409180c6133c75a826e80c7133c05880490ed2031c00880b50abe018c1d780091b8243ac80a9013139624cc4968e5f10922f34097829514e5018e2678091016201243b28769018e004405a855f0eda3dec02380630b26063c31e863903e6396c0d68c2b048e1f442ac893507020e143cc890915222a840a484b30cfa1c7c528829303aa0cbc78783d2831f133c05880490eca011c3b480c7118a02d42af83f7031e3e8c499892d11562f742708b751e0628c20c7c0b1016a018c0038593099e02440248765008e00443b68f7b0ed2031c4629109197e0f444db8411190210cc22d85591fae0064135818f0bc22dd40ce418f8b3a166c119855f128224fc4558c230f961dc43ba8db706f609546244063899e02c40248765008e1da406388c5016a1db42af89bf192e250449f8349069e22ac6118fa10ee2404472d832b05b60fdc0314091809202d426780110ed2031c104824d01220ebc3b2804720e22dd43244091831e1da4063820904ea02443aa80b111ba24cc42482c721ed02463b4809084eb29d433780091b822a12126c0b10abe0932104c0b10abe0824126c93f18461d941d842099536133c3b480c70162082453f88dd126621241638a4084131da400883af0eca433a0c7cac3159a19bc05880b5099e01243b4879904121e2c89e855f031e24b45e689331092031c0088a8f15a60ebc8098a7321fa0a52104c55f127e308c024818f899e1dd4008876920260ebc853414d80120dbc063413f8eca0122058c13f159602c453e8049099e00443b2804b01ab336c06a8056827f2b2c0588a7d0656133c09ac13f04dd02c602784cf122a28fc5658ae1029a09a405a80490ed2031c1a78243101a214c0588109153102c616080490ed2420c06380cb0612018401b8e15070a376c42281df179a302c6c38a5f185a04d4058818f023a207a0a6c601165a0b0451f84cf016a08040248769018e420c1218853127e08240a68a9884130c247e18385006e39ac1a14201899e09ba0d8c3250ea220cc3b28230829b3ad40c54103820600f2089cca1025a0802081c75b0091040626b804880ab0964124403d80aa00f482540ab83c2064202acc3300a901761d38233091901565aa803d208d01364098e14807b2b5c0248aed02022d1c026803d1d6a06c201ec0ab025a09a452580551e6a2c4c5ae8aa501d2040c1968a8900ba00f2081caa5009a04045a380ab025a292c5988055162609a45ae8a6b061a044c19587691b2e031c7e089b7056e040a089c2690ed23dfa026c101168e02ac0968a4b00aa2c4c59882691e6a2d740848dc117622ebc5528a8909320c1407481df009a3a6420c88550c9e250437087691f821e32080ccf91b8242da055c05516262bb458080110ed214840558ca10f6a42e4535874d17aa2a2424c8a4b060a2a9450d81df01d218a2055c0ab15120cac02a824d16aa2bb469f81008157015412682690ed2031c5ae818b0a9e315202ac26916ba02ac5d18113029a03b44638ad70212350c3d983d10a9222dc5ca81b90a06194459186e10ed201520a6c113024304845354113986602ae56b820906ea0534089826916ba01243b48fc1018e013c5808745185e035419780ab12820eb43c440ab94962a9454483091092215461080ab1bb505360a68b5484df0044024420996aa2bb42a48ad718aa04020d8c10116a9059e0d88208810f0fc431c40718d923ce200bc06d1cda055416d400782ce005c0038e3100e1001e00b82691bbe1da40638087052e09bc05a84450542059c003893f05a2036c75a8269016a377c3b480c7031609be00b816704de1e0c6ef80870ed20ebc048ce73018d005e0b38275176209d414b81670eda164c1348ddf016a0b8c3b4832b0ea2365c196910d13d60b7404484e509ce07cc5da8d950ab2005c7a48091011e41e421c82071a790b761958fb505ba010431b84f085c70a5c20e4275809201c414b82a102ce1d8405a82751b8211148408769018e001c49f82d101b63ad4171441d883a3c8a23ec47d018d107622286591e661e0c6ef80570ce21072255c8370491115602482758ec209d220eca5f0516296a1b7c76900910d9633e8a5a85c7198c79942a196560a2c58642978eca1d7c6ef428b8b2e09be05a82698ec201220c6cedb073e0e8400c8bd1175e384c1de8c6082e3196c58c404980922c640c68170849733741b78d54831b2b7c0248b1909f2270a024c18d0ece0374564818d095a31fc53d828b0ad228f402487b3163e1ed458b8adf0966315428e820d0f52446c5798b2312f62c7402386a30cc6387458d8933126a044c455884910aa242454b84e100c21c7c157830907fe0d5c1aa826f052d06360248ac9049612b406ac32b0f661ea40ea804f20b208b40c682a116ca30dc06a826885170124564879d0f6a377c58287a901ba446c5798b170f662c7c5918adf083a3412125c0c700922b243d487b501ba446c5798b1716461e7405a8a7b0fa61154499892d116a24fc455828b160a377c1b2851f0ff2330c423825910ba05ac708824a851729ec063804915921ecc58f82e30516251a171c04915921e7449d428b80922b243d48b230f6a037488d87d3126621245798113147a0b1c54b40dd80922b243d98adf163e03741968c9a81bb012456487b5162e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6a125c3930729091e07b8a7b055e37b43728811196906ee0b8838101ee29ec1ce839707420e7c6ab8ab100321d5c54b87a301ee29ec591843d10a60bb40ef81790e72012459084a9163d05e60248b21097205e20b8c049164205c40bcc489163d05c6024824b164103de0248b210376297472281bb03d62c7c3db8171164a03dc3818247053e05e41de83b705b2140c328424783d62c7c0b88b250e06091a112c7b7097212ec00c8e6d1eaa0e7c14f9000837705c459281eb163e1edc15381d716361c0c1128da50e7213ac83e4171849a2a5c0248b21046a07ac58f804916420a9c12381bb163605440b8424d822e0124590824d128230ec3a38a3d0a8a2b7a126c1eb163e1edc12686e10f122dd41c08ab106b6090c12ac2a706520f52126c1eb163e0124590824704970a9c11a424783d62c7c3db804916421ce456f867f009e029452e42438092391a11ace4314b9066e0b88b1a82e70c7431683d3033605cc83c4231809219fc590422384ae113210ec67315bd045e0248b21022e297418c8a3c822f01245908117043a2a5a08bc20904462c6456481d51ff601245908ef3022e117a111c209060a0124590865b1636088c35c8a9684470124590821d862228f2104c049164211ec53d42018ece2ac20d1c1a3047107ce58b8049095e2c820f8c545147907ae02484891641075e0248b210cce2b7a0d8c747123621742358072833f365c044817c831b062c52741758dfa1cd2087c2a707aa07c46bb817519e901be0878a9d00de0cec528410f833e01bc5288eb900de2a841d7810f001206c2087c70306e201bc076810f0c9e1944719861910d6004c552801f152601bc087854919d603b454787b3031a39cc0d8c867018d01be0378aa11b822a3a037c19d00de192454d406f803e2a4c1968a6f0e2e067c0d88929154e1db402481d70ed201ba0ebc765008d06c64a681b11542004c552801f1526219c07e41b18f06067c38b83391526007c5528d71151d067e081801f152604b4547419d9c522a920c7c8d3126625046c085e30ee21dd413c846705cd05561828d3f2181051633c8b1e814b12e425d87b720fa39b40f88175032e0294111413f8d8e04563398b18806f00dc1a140f785aa0512075c92511aa246c5ee844081bb0c7425d84b90c5a08fa05bc6cf07c9018e1e9872d07ad01163db82a719c635da00ec56300390036567801f158a018c1608ac3001a14742a48007158e108413480b506de031c0048235116a24fc2848bc113a100368818ac3220a007c5628acf12d6018c56582c11a1602d419b8a35025e2a3c2a082af016e156c2b18565049613b40038ac7017e1084006837f01d2368467e884510160bac0f5838d080204544a083550dee011205bd1051a16012419b801f158a2a3c157806315962b0c8828a350a822b3c05a82c1025e25ac05b8007158e43ac210800d1b421d9c67e892d119e07ac568838d0eea00c416f40b7816a1da407e4063832602d4031854d01ba03dc46b8337016d03760318ceb01ba064c05a8063016e235a06ec0630a9a0b045d08ad311ae03ac0978ad10d46037470d8769017e161a07bcceb00c503ae4a580d8816f062c063876901b9018e776801f80c602dc85c801f099e012426b801f01ee305a00fc0f715a602dc09f8201099e1db407b819f197e26dc02881d700c6007c024854b0eca2f5c2d38e74803f02dc07b819f003e0d9456e401f80c6064c09f80b7208603dc0cf8879016a130c02487690eca031c3cc801f1b0a06744a0893f056e22ac42a8c23114a230461e90b1063e188c31080eb04cd04fe05b8321027e1db426780f700c608043a88e250bfe012419087690eca42bc7bd8558827f018c05b80f7033e064c05a874b0e9a30e42a5830500921da43b280c70f32007c46d894110aa2b4c0ce82b7146a2e1c56340f7816e133c03180f704dd04060aa8610816f012408080b700c61ec46b7818f0ed21d340638c4f060a1d9408590931266212409f8a7f149e19dc53a413f899e11a45664101831e305c0c784cf020102de03180b70f6a30bc09f818f182d04fe024818f099e018c0c980b5016e25943da876d00221da45d0874d018e152c182876503e606c4370813e83e7042c50d8d3921ae162c5178a79070a130c70641b1926624b44248bdd16ea263a09fc7b51742152c3b2874d0c9e1944274887d027e008c1f98207011e04f42bc85f70bfa156209fc54b0f6a21ac21a849718c233bc1e183cb1d5a21ca05bc13f031e133c0318193016a01243b480b7018e29cc19890fb0315063e02484cf00c600443b480c7031e044c80981b1093238cc1fb8a5514e60ac451a8843158d06c603184cf0022044c0c78769018e064c05a8ba32016062c61f8a548227307c6278112831f018c65084cf0ed2031c0088193016a06c43d88d6f0e9a07cc370818e83e71944327821d00a106c6267876900c6328480980c70eca00440c980b5008e06c449f8eb5227906c6267876d1846090c7fb418f91b624fc1218a7281eb031c0c580b480c709a4031409185f2146a031c09100c6133c02480110ed20ebc0638eb50011024626780910eda03d43de85c081eb018c2678091064a43e2058c94f00310246267826f00c6133c0488eb500921d940c7810b008e018c05880b50abe133c32280f50fa1063e118818e8123) (q (ReplayFast.packedGroup 6 0xf20cdc0b501760dbc0638305064201bc1b1804c81db0ebc07680410eca051a076c0410ec202d41b784f5012a031c19680ed0eca011c3ad8fc70f7a250461c885500de21e45698ac31f8609820ccc0790011060e005810282c3381c17a8498825f007c08140d9801624fa05dcacb012b040c00f8ac50a9a2e840b0854d17ca058404a80bb008102560b0854d03260dbc19b8799143604bc020854d066e01bc081876d032602d4865840f009e1d940238cb503be025406c4161808229545698c170a9a064c05a836f018e0584563818b14e625746318a35036e01bc2418ad082c315343a890cb081e15bc7628e1b06de169c3b28198828b1d94020412b895608e208bc079009104561fe8a5a821b15ec0204095812a1b6a061cd51018502663ad804080f31d8402040758ed2010202ac0c71579012605a8b5a808b0bfc754895280832b240248b21022a29ec03a8b23022e066c3a3891d001635ac03a8b2300f22c7408a8a7b00920104590811703ae2c6c04c819b0e8e24740058ab112361b145ee878300aa2c7c02286f504b204fc3c48ddf152e0e044c08a5d0cea2c641e48c7d01f6360c09580bd0a2a245c2738e34808b010458b804900ea2c8c590811703ae2c6c0cd8747123a308c08a8a7b00f236d44bd8b1d003a00c402f889f0f0601540d7800b1562249446a891b17ba043403e859d1b62058454b85e91302011425a410d8136166c1244079822a29ec03a8b2300922c8408b819b0e8e2474005820080ab01d4591804900822c8408b819b0e8e24746118b171bde075c58d804100aa2c5c592859d00ea2c8c08a8a7b00922c8408b819b0e8e247461180e512362f744ef8db500162ac44bd81af04923a9403c8a9680ab01240208b21022e066c3a38b17164a249446a891b17ba1e1c02a81610e3a17a202ac049008201d45918b21022e066c3a3891b17ba2c9412c811514f6247461180e5162e36d449288d512f6015413f81af0ac6178a02ac04900822c8408b819b0e8e246c5ee8b17164a277c02a4099821a2c9408a8a7b00ea2c8c02480411642045c04c85c516c61d1c48e811d801635aa086c21d0132060c2c9804100ea2c8c0eb8b1b022a29ec3c185c7021a2ac40058005127e05046f0410d808201d404c815b0b262c8c08a8a7b162e25ec3b38b1d0366026e48e891b18462f740b487868133010404c85cd03ae37d458d409983ae2c6c04c804916421494388886d046902660208e530b9212840eb864f163501e64c0809a80eb01d40eb8b1b0eae0454020875d1de617d203ac757164a066c03a80491642045453d8a970616026203ac075022a082203ac0410eae04540868b1900ea2a5c027807903ae2c6c0248b21064607f46048d0c80eb0124590811514f6075c0cd874712361b145ee891d10c6010458b8757164a166c2ce82af0eba2ac40028385010638544b1820d049208ec08e882d132601d2086c1a115be0124590810d0289068608a81d71636164c02087571bbe2c5c592859b0b3a1d6458e823103762c640d08a97028201e6004807883432bcc0248b21022a29ec0cd874712361b145ee891d05d22fa40208b170b3616744bd82af12c609240d0873d0c4618842b0828d04e2031416682510595068608a8a7b055e2bcc174859312f6228c15c8af3022a29ec0208049147a245c5fc80df03423a62118cb1d00922c8408a8a7b03ae2c6c0cd874712361b145ee891d10c62c9402083810f121b8437a82490476047441682310866090c54b8391092217d2121c91b0d8a34d465842318702075c0248b21022a29ec020862d04962a5c50d8ab119620bb40028075041a264a0f6cb7503da020a0e3c1a1038d07ce3548351125d07c60f08b74822b2b7c08a823114b904561948d3f0092045459041eb863a0bea0d9c11700822c5c024868f1641066e02081f2813f06cc31d40458cfe2972020cac9048e01143db809f0e4607ac59180410ab607c40cd860c83e301140f88b250e1616d20f8c045013e07ac59180410ab6045c3db80491642066c12d41eb8e461c943db86cd178a2e5c2c2819707b218341488183094a0062020c117008a027c39187250d3e1edc0248b210ee224cc61d87470a3a066c308849b0c1e01040bb8f1107b1066e04f804500922c840cb81950dae33d40cd409f95be0124590809f022903de3db8db90901027e3db804500922c8407b8a7b0cfe199c52e8b1b054e027c67a873b1646141c08b8ab1001624740f8874682e30a9c638413f855e258a022c17103d62c7c09f821d008a090a10ecb190377012410e8b20827f03dc53d813f164607ac58f81bb09760d74558800b123a2b7c0248b21147a15143e041bb869206ec34f813f1646045c0248b21147a2b7c2a2892e837707ac58f87b70e6104fe0f5813e816f1edc05b8b970b0612ec366860d078e1cda05bc7b7016e10945e2872f108102de3db80b70f02351c5e241798d2a1a5c310846109160de4227417180922c8407b8a7b08f60e0407b8a7b0ba6012459081bb164a05e4591817103d62c7c25c862d04962b7c54b8ab11aae002c429891d127e079c4b187470a5a0d0a0b8c24d02e2091a126c7b7048f07ac58f417182e21ce20bcc1710f5e05e40f58739163d05e60dd8b25070205e43168a97048e04fe58f804916422b7c09f8424848f01245908661048e) (ReplayFast.packedGroup 6 0x3b20edcbc503b5077666c805483af423c02a41bba13a02d20dbd07700a906ce813804a83430fbc789419f9d1e03f20cdcbcb01d9039e0738a728333156402041938a3606364b48040830733d4634417d8e6a1cc414f80ba80b726cc02d893e800f001c2ef4173800e0d820b1c0071f61028e00380a282c3001c48b415d800e0d620a6c007096101660038058828f001c6664143800e3db209ac007182904c600386be825f001c86a412d800e3de208fc00712a1044e0038f4e8213001c8174105800e3fca081c0071f5103fe00389a281fb001c53440f5800e2cba076c0071321038e0038ad481b3001c5a640d5800e0cca069c0071545031e0038b528177001c3dd40b5800e2d6204ec00715d5025e0038552812b001c588407d800e1542037c0070aa901ae0038afe80af001c543404d800e2922025c0071689011e0038b3a807b19cc5484035800e392c56a401f88ea12f2009c20b12050046470815d0e160062006c5b106460a9c1ce83ed1eaa05740f240078082004c0088035001a1684003804b0eca01ac0088013065a015a003c765006a01f400f8b0f0ec2291c009801100d603f400685a1016a001c19580470f0e2504175803d065a02546cb89b7181a01ba01ec035028d007e0068011002601ac03e80350b42007c75a809c803f007c026801300220dbc035807d01fa00343b080b50656031c03783850eca025c1968d97136e106433e8a5b007a28b204bc0350452414a035c06b006a2d0c0098011009a025c196867d14c5025e0358035009a07745a1400780220034009832b1836003400980110b42001c069800d002600442d080070342377a035c04d00d600d4888407d801a004c1958c1b002101ae0098011065a00d45138040807b03a40984035801a2ec4009401f8cde0132008c12f001a004c1958135008200440268afd001a004c3b280d50cfa2962009c36f007a040c01a801f0326004c00687b5185e3e6a01ec09906de031c01e8035003e29dc00588d110a60ac457a8013201e01e405a807d00d63ad428b8915147201bc2f583091c2a041407f406b802600d401e801f00f20dbc7cd4013808200346e08035002600f400f800d00d628e43b080b506de031c53b800b10a62964189809715e23f0c627806e812f2e8c035c761016a00d4009803d003e29dc0068baf001a0dbc05d80c6806b01ac03e800d006a319c75a8d71025a02d403780d9007900d61b780c7006a33ac0cc403586de1d1401a900b022d00d60068035060a1d4c22a403586de00d45278097032603d204bc36f08fa058a01ac099012e0dbc0638745007a24f401a847d022d00d60358a79001a0dbc0638193006a02d40378a2f090605145414097812e0dbc06390231d6501ae0818079012e1db400685491a8601ac1b780c7001200342a48d430285025e03e800d06de031c08980970f661e7407183390011038e03e800d009a044c04b87a9007a1e7405a80d900de1ecc1b780c71d6a063433e900a81b3001c03e804d06de031c4d98941127e2154175800b14f229f4517852705ee375204bc0970081034e3ab803c812f003403e8bd5185e346c24c81df00de1d34182811306de031c3b0875b016a00f41c28083000e215479e407d80fa00343d9874b001a0104008807d1b821d841b780c70a9a002203ec0410eca010400880d301b201f404b40d9802204b4006409780821d84069875b007a02d41b780c714fa001c04b893f2065034e020875b007a1d8405a836f018e034c81989f7012e24fa069c0410ec202d4006875b007a174c008836f000e306c19c832501a501f62a4804d001a31545b6404d809a04bc56d404d80f2013456e800d016a01f41958c1a80fb013456e8c1b06de031c53a800d00fa1ea401e800b127e214c0268add060a11b46f2407d86de031c53a807d009a2b740068c1901770cbc002407d809a2b742a4800d06de031c0818035120201bc50d8a75146e0e141848282809b00341b780c7009a2b840c98103006a1ed42d0854d016a01bc3a78a37143629d41c28305001637e2026c099009a01f403c80b51d6a01f4006804d064a2ebc2e984f506de031c0c58a75013b305c04ac00d064a375c5d7816107f602744f58205081e0aac0be8473033e0b5c707842f02e501f6006804d0212038c572803d001a0134192836f018e37045748dc318ce34fc05a8a750dd6002c49f8cd0809b01bc03e8a57146e03a4186804106de031c3b0804d016901f61b780c7056e0a2c0068dc101b228dc574896f01d201043b0875b016a00f41c2878b0262250449f885505d6308c4318ba90a0a132c26482c31b6e2054441831503d2069c214834500fa047a006c745022e02540068ac6812b06cc03780bb01da0dbc0638847030624fa006c14d001a3a8c01e400d8336003404a8079029a0ab462f40ed81da29ca0d9c00d15a6439c0a68eb5159d03f606c81bb1475036629381b2801b01e41b780c701da02540048013007a007c562800d1d6a02d41b78013007a03f406c400d802600f4076800d14e50366076809506de031c0038a7301b2271a0a6c09500f20534076c1b7009e03b413183728377150456e41b781da301a0d9c52b146d066e00f8ac481db02640768ac7075e01e401e801f012a1ef468d8ac481db01043b0875b01da0ebc0cd84f5012a1ef487641a18eb6))) (q (ReplayFast.packedGroup 6 0x13dc1ea87050646249a0b8c7b702e104e614f828f0e6d00fe03a803e822f12e4126860c815b411400c40a3871608ca01fc0790092026405a8113052e038c0518055007e034c00280d90d3e045c0bd853902fe188431186870d1a0e145ba806b01da1a7c4a0893f1156218c1a2833f02721dbc31c836d07ee099c05684de82ff056c0768743114a21a44a0817f070a0d1419f813903e20db20bfc8a512821a245ba417b822e01540698049070a03640518f6f0095045e04c80b50226038c0028297007e01ac34f84c3012a05fc459824b038e028c0698f870096092c02a8049070a1edc035863b03d201340bd824318e206641e383cb0172045c16d805682f70e14036848501fa05ec24a41e98f6e2e4c03682a5216a1ccc1488944838f1edc31c8539032a2e4c24283d1082105fe002803f00d6130c04a824b0e7a026405a811301c60a5c051805501b203b434f8133048e0db414d817f0c7214e47c381c1824606620bfc0d9046e034c02483850096001c0f4817f0332046c22e83450a36219420c83a882ff11247c386990c7e23d40dc87ec82f7214c00583e100ad054e0a9851a82ef0c24026415381be013418482ee822f015408d8bbd10ca2124163804c81ab092c28a403f81c60a5c34f827f0c7209fc06980050d3e103c0e080b5007e151c04a804d01aa0d74736805500ae002c18488531f86045a06ac09d09c6139c20780d5054a01b40cb8159022e054c091853881ab1edc6e687330e7635342f8860507b20a4400c817b033100fe13f840f000a1edc34f803f01aa01240bb830304120e9400c41778f6e0a9414f8d1300da16d40cb860a81ab035404e81538f06103c3db82ad054e35dc24289450522210206ac40f081a1edc31d8539032a054c2c08d13090a27ac15280d507b9054e29c8195011e1edc305861102ee20fc39482a7092e140c32a403f800a09fc34f840f047213b40a9863a800b045c14180470d3e001402b8ca5007d030e30c8638807f0a5c141803f01b2030c035826f000a015c155869f008e24540bf87830c720fdc04c81ff02e6071a0ffc639118e353414e81ff05720684640817d04af095c0208198857326dc24e80fb040907fe05d81fe838f02542618ced038e229a155c0f50abe0322002c00501a10a761e88c7d04ae0f220e3cbdd10ea1a1c3c34005800a05fe02c8283008e09bc07180c300d600fc06c81c7053a02540b98f1f0986011c34f8c3700ae03d4076863907ee026405a855f02fe407c3438cd0853b0e040a080d3070a03420fec2a71fb9071e34f8047053a30dc02b806b01ea03242af82ab118e071c00c80d30b9e07f407d88fe855703d4076809502e60e3a0e3c0f50abe0a9c023869f186e015c46381c70dc23f8a0e3c6a9041a03b43c48e5f12820d5c424831b104e01341848bf9038e32d214ec70703f60a7432a8735034218e2137c07501c601541418047018603e406c804b0c36001c03580f5013202d4137855f02a2015c08188bf069e24d426384c5192e397c47b859d0b3605761c3820b02ba225478240f981fa0aac04e40c38506011c06c869f01c6026405a826f0d521a9c03a80550186012c05a80f50c72027420780f9050f19ac07e40f9809603b40a8848500ae04cc00581af127e25d468a82868187015405a80f50ae63474061808d054e12146b280571aa2002c49f80f9012a35b44238b6901a503e66b288c7122238bc00c8735142e1b845ba80d2818718ec02a87830186073c00440c39a3a15cc02a878301ea030c04a800913d602247368dd71af20c14026884d01a5030e68e863901860f2402080f88187231c7178d1d136e00240be80c313d503e61e480f9011e02f4273818d0a2905f667a817d1da504ae13b812a855b03f4155c66b00950a8600480d0852f09bc064403f807e038a0a5c05501460ac410c80568193026405a403f807e01d4051403f807e01160a58056807f011404c80b504de0a0c023869f063a032401f8261002d03262c8808580e2005a022c099016a09bc02687410506011c07a80d901da052c02b804506920d6c1b38e6d06d2015415f82bd013a03fc140806b0abe1dd449988ab09b6136406483f901090a0620784471805052e15880d180ea0152022c099016a09bc141804701b20c746bc82d9039e052c34f8c37063a03b403a8055057e0af406883fb05023f940448205008a12dc14ac7050e610a062b98d5c82970a0c023831d05b2073c6bc8099016a09bc06c80ed0d3e0a0402a82bf057a052c068c13301a20db41ef826682971e84024831d05b2073c61b8d79058203d407680ff13d601ac6ae855f17123f9445582fd008a063c1cd814b02e50a066bc831d18d60a047f285db07f50a4e0c68160851b19dc07e428b86260132141c62704ff0264089427584ea027213cc65d013909d632e804a84e341546bd8a6684df036435180c684d7446452742698e120e220afc59702bd070e39f81c284c716bc1e040419fae0102093c127008109862bb80408247048c020425b88a6010212bc5bd008109462d68040849b16a4020424b8b4e0102123c5750081090e2b88040847315bc020423588a20102118c2b1064d04fe185813e821f0ca408740238046128a114c093116d014e1588052844314f4260421d9e3e2582017c02f068108263d18220840b0c7483c420185ca) (q (ReplayFast.packedGroup 6 0x6c401781bf0cb6290c73b891d001601d455b41bf81323f4a0d8c02f0505068e3a3891b00062f740b581b0805f01e404c802f016a011c02b806b009a032c0d186fd013a06fc05b867701c603f43db8d770d3e1d9c09741bf813a011c68c828c83470264017804d00d600340df8057016a032c05b81a2837f00bc026806b00ae06fc18980e3030603f20dfc0570196026405a81a380ea04ba017c29b028a026412781c3016e00bc4c18b3d166e2cfc5208a9b021614f43a38997125e247448d835506ae308c17488f317ba1b141d8802517f2079c09f81bf0322078441e8787034605e2017c24f038604c405b80af021608043a3892f123a0d541ab8c230762159c0c8802f04c9070e098824f03860a6e6e58af683870b5404c81c3167a290408583170441070e05781c304cb19cc51b41c382160c5c3e0892f123a24941aa8357184631441328025076200040178190815f0264057402f8e8e24741748be9019625e414d84dd038600ba16bc29701f9060e3db82a706460b340c142d59a3203ca15ac04f01e60ace1538c8a8443265c09bc075156900be09b822105660ad401740c38186320431c41378a7a032c09b42d18b2e13f401984191236398c32742cd832a0e6c1ed42c5914e22c436287db01062fe40ef82c4858f0c8c2c442c5837207f2161c40d024d08c63118230857f18b400842bd94a619fc55542ad9ffa13320b0c90d0b260582155ca470a862cb20cfce05033d0aa61318547080d006e2ae801a852f19dc04e416192361b1470a80df02c10806100895e8337066c4bb429597ba1b1446f913c8507320c53f4105820a1d1a140c459033109fe12585128027004c37d426f9fb62a02134c67915c1099e593867315c109963dc8ae6849f29fc121c67314e908de53a8545145d082633e809c83ff2b3432d8ace83e319e451b403d807a2a6a0f5cacd038f19cc56141418b3e05020c3c09d0cee011a080c06d05b601f4080417ba11a1b5a02dc05b01a105d6216846f1bfa05d20bbc00b1869059e2af8d8f1266239445584d909c21cf416286348283107c28440b7816e315c0bb8056827306342894113828a036207bc00b01a102de62b80d2812702644ab400d801a0a5a008ce37002101de1288199024631dc020403f84a2051a011ccf518d23ba400c84b905521cd2006c0e3000b00340358005047200340358077000a00fc34f80750046024c1cc862d07720efc25c8cc71e9a044c24f83bb02f5024e04c8005004606543db800d00d601dc34f81130a72024c2a385130c0e3b1425c8436812702dc34f80050046065429c87b700ea015401f80950126006403c829f00920f540f8831d00ad024e04a80b70d3e00140898023032a14e4006806b00ee1edc03a8055007e024c134804903e2015c18e8f4104aa35e40b381cf08e20c0205bc69f000a008c3db83c70e76036434f80050226008c0ca85390096186c006806b00ee12e430280b71d8a10dc2894023801a01ac03b80050f6e01d401f80d90d3e183430580f701ba12e42a381130c5a04e405b861b009618e431d80231eba2da408841398f6e183425c862d09760f6414f817a801b01dc00287b7007e133c00681410272183425d84b90c5a0f64152829f00da00640a380fb0246061209cc00d0d3e00143db81410f02044c01f819500ea015429c8139073a0e641df89448273133c3db818700ae095409c4187809a065c0c387b70f0202d4005880d038e03f4077809c8283003400287b7007e1a7c0a082370a7218b40ca81eb07b105060068005007e1a7c0a0809c83d70a940f4414183d605020f4c24303d107ae3db84bb0972180c31683d9054a07a6123806c8283012c3db873b054e0a1a006c1410019071e191817102af013c6de806c828300145c781130d3e0822006c03f02ae133c03b80050f6e1a7c0e3800d07920e6c0ca80fb028218345ec8d8318fa12ec088824e801b071c0ab8077000a1edc01f869f001a03e419182a703c7013c0fc89448023078c00c400d8f6e0e740088f55001a18ec0b3897082731edc02b831d01ba2dbc0f5813902cd071e03b80050f6e1a7c0898b9701ee12ec0e3415780ee001434f81ff097207a434f800503fe055c3db8dcd054a090c0364237800a12e43db869f052907fe2678077000a036434f80b7029a186c02581ff0413055c31d807121e107fe3db853902ff06540a340b7812a02dc261817e816f001403580b706d639b41b48367022615f414040b780d61a7c00280b70afe344c19e8112816f015c03a80550d3e001401f8077012a01e402480b70902044c0f886390c76008c7ae826516d2076205bc62d0f6e12ec787860d016e07fc0ca8cf483ff18b43db80b7172e168c38a84bb01ee04e41e282fa83e3012c01f80d9016a002c04e88e7084219ac62180fd03be0c8c153804f045505fe03b803f000a1a7c0bf805701ba39b412181e98f6e18340e3c3c70e7505fe0688095069201dc002869f05624224453884502fe044c41d804c82ff133c3db8b970976160c03e860680ef00fc34f80050f6e01dc0bf804b04a2006414f873b0bf20274786828680ef12e403b417f84a214e20bdc7b702f618b425c860d077e37320bdc17b033205fc043845882ff1edc25c849f1a8e41720bdc7b702f60654091844282f71edc00c84b91a8e01b44ff8557054a) (ReplayFast.packedGroup 6 0x24003806b028a001403a8057019206c409740078012038c0048049000e0a8402b80c904ca05140698005001e05cc02d400f81a215cc242810d0192231c488818d0032048c0cc8d4d00ea13c405f812e801300740138009001e1192013c00f004e364448a8747123a01d45d94027804e37745458aef0a7e1d1c0fa891c804f003c6c88007001e009c03a8b630e8e24740c28a72804f03442b98485021a231c488818d0032048c0cc8145224603fc5b48026801f003c00ec29b14fa03fc3a3891d00160732007c00f000e007405589150e8e377404d829901d60b4414140eb82c23bcc0ce401d801e3774003828b0a7e1d1c48d8bdd0d8a0074055c009013500760688573090a09940a2810d033a00741418847013701d44dd401d918e24440c680190246066403a912312fa26ea007c075001e002415e400f800e026c48a8747123a308c00782e715161f4c613400f922a051403a8747123a308c0078a711b6e3bcc00e400f923a0ba45e38ef3001d026e06880070ae6121413280ff0e8e2474013811d1515009e099814500ea00763a3891b17ba24746118201001e29c45378a8314162dd40f9801d0155003e48e800b151a028c55c4007801e026c024806b00ea03d4064855f0096015c068805502060ac41a7800b004e24cc49a842b127e06e447b80c51416345424380d9000e186c4ba8e6902b9026e007809b160637745998a8b083635aa059c29900162ab204dc075001e026c53e829b01662aca04dc00f028a026c4af8a7705aa2a045388a831cf2157c29a8213123a246c61d818f03e61a9c6118bdd0b3636dc14289748137026c05981e081372ab450789bb03ba259c55b8ab91cf203ac30d891d1246246c04d8be9184623ac5ee859b02fa1dd44ba8883046608bc333827b07ce228a059c00b123a24543a3400f82ce034402b82a101c6083402580f5009203b406486270e2e052c19a800f012a1d9c06c8005000e437c30d8941127e23a461188f31b6a0074018817d0d2a06bc41a88ed0bce310c2108682801f052c19a804b01ea03b406484cf09ea05240698767055e036400280070c36003c4a0893f10aa229461188f31b6a0074018817d0d2a1a4c02f883507d6179c41280b305e1003e30d82af1a2a36c44ba8169071607440be8933126a212445288f7001e1a54095824506aa0b220becdb5003a05f2051c91d1236308c5ee8db50145052e02580f501920154005893f02960254089d0df0225052e02a80c9001624fc505804b1a2a0d3c0a584cf09ea051406c8005000e186c4ba8d3902ee0e041c3893301a601341058849114a3ffc0d283df1049028e018801d014606420fac00b184d059e137816703c30aac333828a82fb00c40c8416780ea059a0a4c391064618541d181f50ece347412e86d706be40fc0a4834682cf42ac005891d112d034603c816704e601240718273008e034416b416784e6070a068c27302ce05f404a80571de6034c06882af0192002c1c28853170e01320bec02f049e1edc01785470472092c13f824301a9059e03c827301c6050c139804704f2012c024817d02ce03420b4c1e11b7e08ca051cdb102d21e1c3c4859b0145059e1398057008e032400588531a7224cc4248b9f125606e407e8ef301a6059c041417d808e032414b80fd02eb0a9c0ba4099813205f2176c09912a90b9e04c8b5e85cb02641be42e3813242920ddc0990375048604c812085bf02647e042dd81323f6210ec09904390b6e04c887c85b302645a740bb813202ea16ac09915110aae04c8b4685370264598428b81322bb2141c09916250a0604c8b3c849f08e43db8547049e092c3058607032e12e428c84371cfe13ca139c11f1f9d093e2a3827e826f1edc38087310e6612e409b416783be07f208fc11f02cd071e55789811529059e0b38acd02ce071a110c747123a06160058aa882cf026412780f304e62cf459c82a702ce2c9c57181750a7e08820b3cef3005e08e43db818501322b8c59e8167161214b4110427381e6093c14080af04e60a0c155874684e70a041538175112e2474611867304e50a061408142850724740058416850302bc01782391de61edc0b38283030b092c1318547030a350406a860708ba12ec14042838ce60a0c09a874685072474611827380ea0eca121c6070c1610c425d81970826124c27941859a821bf4216870d1a5e3b4c59484030a2905d634f81750215059e34f810b0dfa2fba009c48f002504de14f8018816b01040c2402f805e050a022cef30d0100be1218079050604dc017804501ea01ac48a80b705c2015c02681450132011c0258613009202d42af800d01b20ec40038167126a287c3e888f70b3a166c34a863304ee014c1394283808a02dc09b826780ae3bcc14580fc848704dc07141bf851a011a022c137005e01ac02b8045009a026405a80f50abe032c0df842a826f0a6c09b80e7016e090c53f8ae30d0209943338b34848704dc07380b704861a047e78265809e0aca09bc099005e3abc09b8b3d1e422c9c53f87470836099209bc02f1d5e1d1c48e8c23015e099c2af813684eb196c5214265956a24746118767076104de0a283b0805f00bc09b81c384ea011a0dfc34f01a106c6065804c826f04dc0178af8826f06fc09b853d148104de01781b1037e2cd4806891d01322cf40058136837f)))) (q (q (ReplayFast.packedGroup 6 0x1400380e701c5001e0048005000e099c05b4009800a001c05b8ef3033d001e03c8005016e0c14003800f00ae013418980fd01c60a9c3db801d001205c40f187b70dae0b940cb862d019e0f72003c007001e015c02580c901ee025407a8049127e044a003c025000e038c02b8005016e0c143db804d062603f415382cd006e093c017400784de0014182802501ce1edc05b819f054e0b34003803782e2013c0fc8dbd1652006403684b9048e351a012c00f0092012c0028305016e015c026831301fa038c15380f5019201d40eb802500d6157c02981b919250096064800b127e282c68a834f0562013427a84cf028a0364006804f0c3625d43b984d507020e1c49981b91ffe08ec42488a5059e0f7c0608822803b070c007c26f000a0c5c5218005062e199c51b4007800a0c5c13a8a40800b01e403a801d0092015c06480d1001e001c02a82b1069e00dc0ad809d004a156c11c824700d61b5c02080950a423a4c26180c5019a038c0648055069e0ac4076809f000a03643bb8933125a22ac73488a5179a312c118404183d20324005885300b617fc2fe873b054a038a012c007006e094400e8049001e013402f8041001e0074064805700aa002c4298049009a001c01b805f012a3f0c06980d101c609443db809f004a06541cd84990c16080c71a8111081a139c50b8b8c80bf0944064805700aa002c429834f0562034402d854700d6032c16580e3108a1edc04f80b5032a2f3430680d31b0e12ec1c2811b02a6448c0cc405b851203541e780d28083038c3db817e806f007402a80d1001e001c01b82470dae14e40714037801e33d400e80c900ae002c4298049000e013401b80d31dd2006406480570016214c06884b9118e093404a8fc301a6194463484570c9e080c0cc842f024e097c0ec8b8c806f2044041401d80ea0072019c1fb13f500c63db8cf50062065c01940318f6e33d401880338dae1cc439984bb036900c63db824706be045c056401d803a37745458ac10016247457785d7149900760078007003a00c45398a7914e228bc092891b0d8a3f0c53781831bcd00c62e984f5145e08dc3a3891b17ba1b1401880b514e500c65388a1b14de0e144b18036803b003c003801d1b2200c4003800f003a04d41104031800e003c00e8d91000e003c068824b003a00c4110851d0262350406a8573047211740cc8145224100c61e482890a3a088200ec5d301a2027c020801d102e0a0c4dd8031053206ec1458ed50cfe3adc132819d05be0b1431282e305ba0d341a583ff05e500c614187b701a215cc11c828b0a5a3b5433f8eb704ca12140ce81971f86045c42c88bb004a164c1288dd519ea244c00c402584721edc2b98485032e045c24289110032048c0cc912108ae0054043401d8082016c055805b0082034404f85d30c4e2fa461188f3001602cc0cd842715723cfc55780250062148c019805f038a06440d1891b124a2204410807b00fe1bd45ee8c51041e05a43c48a8d04ee060c5298a33109603bc00e405b8082016c09a8bf680b7034402082e900162f1c5558aaf0a5a1d1c02d8a1b151a047448d8bdd155e35fc00186c5155614b404f8ab90ae61edc15384850266065c5198f9d1b8a0bc40a081df02d221bc1b6826c80b72aac0c1811c8083034404f824b00b626ec14580b5033a018442286c51c2a020c33f80df03be3adc28d865102e207f4218912319ea074c0e5804103d20662030c0d1016a067414587b702060a64463867f1d6e0a9c4888019032a3b54176806103720d241ec805108f103ae33f8eb6816b231c1258183079218b414e819501f6360c05a405b8f6e040c0988bf701a2174c3db810300b603ac27a8c2305d2002c0128031084e2f1c0db8aab038a1d1c410891b124a2f743628c51041e041454681e7027e0d0c1c08115023b19fc52941158f6e05c41538485032e32742f741058306294c0778a3280b702cc02d4103849608e42a388851a8203543058fe5032e32b2075c4f501a2027c2e982d915722b9c04d8a9f0cfe060c532409f81c21adc443809e801f01d4007401d973210143108698801f003c5a480490cce2bba007c00f003a03ac07140098f6e0a9c166800881d701ac02b80c9009a032c09781450009026e005893f10a60ac41c2817702ca09f41a1401d801e00740f0826f1f32026a055c91d02090076137800f003a3644855800b00b72474055401d84de078400381450496003c00e805b015704c43a3405b923a002c673401d800e1edc06882a700b61a7c36b8247032e1cac28e801d0e8d016e15380070f6e35dc4a2828f0262013c3a3822b044e247419181b905d202cc0058a1b1a0e28ca013c00b17ed003e00780e300ea003c02d81350e8e29cc0138d9080b7003c003823901a2151c442824b00b602ac6b2838302420884561867f0a8a28b2055c6d7029e1caa02dc2390a8e3b1412588851fca1452007c00701a2093c03a805b00aa032402b80490096027404a800b10a60a1c00780d31f86013202dc1e1000e093c02d807504de009c3a38115036614b41e6409b804e1d1a02dc007049e03440078145026a1d1c48e807500b62b040058a8a80b7246c5ee802718f629c2013c91d001642aa00ec99720ea09b2007c2a702e208e4191800f032e055a007c7b7022e18b41ed40098d6e04da003c00901c6) (q (ReplayFast.packedGroup 6 0x2ec3d5401d803a00260018008803b0004005803d007e014c2b9806d01ae043427884ed081a14743a3891d184600440e78d09198218ea008c127017a44840cc8df50a22060478a4003800600f402d8270800700f4005805300ae0074000804b0dae065c3db8369007e07a465f8011008a00dc08b8019053e0f641c081470b263e643a3891b17ba000c3c58058803b000402b8eaf001600f465f802f0e8e2474611801d010a1dc200ec00100ae3abc005803d197e00bc3a3891b0d8a2f7448e886317d2014c34f863900f602041fb821d005a3c9c00e86a90d4e017c653803b070a38545ba89b306a62efc37a816d00e500ee0028aad00762aba02fc001197e00bc029807f141d01660008cbf005e00fc0f48011008a2c540de804b0dae065c0a385932229012e31c8f8700bd00be000805b0f42213c01780588053000418e802907360f5a022c05b04960f44022805f0332049c36b40118022012a042c03d0016246c3628bdd123a308c0948a0f010a07b404940858002419c3b9834900b60c74033807b02f63fac031867f0702319452f4081800201ec31c8f87197e016c46382b907a2030c7178257013101ee000803f063a021403d407f8d3e18e47c3805f0ab604a4815876f00f6024c1c28b75056e1a2419f407b800218e47c38cbf00ce00a46bc80b9033237d42e4806983020812014c0010c7239b4643840b1dee1c140148cf480cf000418e8061918e0afa02fc639007e1edc29c8251032a00e45c9806c80b743440004059840e023c11482250279015e005803d001f00042b98e6d007e01b406b8d09087e003c08684f109da10340938097017a231c28782b880a700fc11e80e0807b01e40a1803d03d5012e000831d01ba0424128824d097d00f601e80f2808b1edc1e89121097611cc30681950a710046000824b0f6e0c7406e860d032a33d40228011047e08d425340459dce024201ec001054e002c194803d028a042c16381310e8e24bc48e834918460ec40228f210ce6419a022c7b7113609540278195076a02c201ec0f3008a04d43ea814502161dcc1a4803c808b0004022893318761d1c07982a7009e00f407f82d304722212022c14502161dcc1a480f3007b0004027800b0652022c1598c09021e077c3db80ff0e8e246c3628d29206a020c01e40438dfa0a9c5f7846f0e6a37f42164041a0d62b4a01fc3e1000100e60f48251038100de3db8195007d00be0008703063a314c1c48e3f030237ac36c402d954e016c54c402b8d7a0002014c0430409009e5268a3f1462211c51d400b80162b3c3338ac2804b00040348067032e0da4080401d833625ca007c00f000208e40cb836901ae05642788d090585003e09d800080173e5c003c0011f9e054471e8986800b0b04000c00700020014004cad30cf22b0a000c001000f001402c400180f200140098001016e00140048a850b763bcc003400980160006000800500a600040028211000a00040c580750fad00060008009151600145428a79145e049448d8bdd1356000c362891d11e614c44af8007041a190c7798a6f1d4a35fc0748fc3010208ec1058a71105e225453a83e300722e1c17881df03de21bc0d481a7195e1d9c5414009800a06ac000800700123bcc007801d0ece04d43a3891b0d8a2f740f382af123a308c07288f305d2009c10080050cf228dc56e8ae71b4e03a46e28dad13561a8c6708d2102f23a640d3812a803b001c0048ef31ef9003e09a802720dd0026003820d0c8600144c68025161e291c3a38027123a246c55d8c2305d223cc5ee86c50006260455082af01d2079c6e2813f1b5a002474c81df10de1e1c2cf823b01020924416883d035e07bc2f381a908c6003a000c01d060a02dc0cf800700021dec0178263057d00760168bff000e000400e802b005a0624002827102621d1c48e8c2301ca2494628891b17ba0ba410080010ba6083433c8a91146e2b6c0d682af1b5a00dc083881f0052083c08c402d805600145508b57000a2a1427a80010ba6026c20b402b800e047c3bd804a803b092c002823905522212000c0050002004e0168e1e800301e40028013150a000405b8305000e19ec13540138002002e05b8045000d0006002802b003a2d8c0028747124a314448d86c517ba24741748c23000e058c000800b00262cb454c8a3f160e03941578ea503ce26ac6d681d10492208401b81af041e2bd435682150ee202fc04b821680272d8c0028747124a3144000891b0d8a2f7448e8c2302c6190c00980e513be07c4020892511aa246c5ee80db1522096415d401396c600143a3892518a2000448d80030d8a2f745508a47088a2c3c157896303ce028c6ea80130f0d002e003800502c600745b18747123a002c02b827080b72a540af8a9280af0b844c08c69038e2acc3708b4080a72ee4542401d803a012e002827080833a940f3804a803b0014003801d060a02dc1838142803b001400e802b97fe2a1200ec00502c6225c003811f0ef6247448d8c2305d22f74362802b003a010475281e704d2012e0728db513be09246f781ae8083247400580070ef601d4546401d800e047c3bd891d05d200ac0058005165a2a8400e8aba805b19e4145402b805600b42ee403781ca041c21381ae804b291c2a28ae8803b028c007c767169500261aa877304a60eaa003cf97000b) (ReplayFast.packedGroup 5 0x5340dc896c801f000c0718023001e01e403a8003003e000c00980e300460a9c13280190f6e2fbc39d84bb0041004e0018013003f061c07e40138006038c0118007005a013c0198c090026025c00f40238006038c0018035004603e201ac003038500be00180ec8057000c0644001814a0002002c005031d009e06e800080470544000401d997e000200cc08b0001005e151800080130c74000400786520002001c07500f2002400180070081000e0008003001200d410c8003001200d4003802b11ad0026004800704e1002600380030012344402d866d1f21002601580070006002402d80a106222e9a004c00104321654003c0170046005c001830f0002006400b8007054e00243db804f014a1ce439d8cf50042022c23f819500fa112a008c03719e90026003805b00060c140168019002e00247c88011012e007c00e855f004e0ec43b8869f0085009e0018d33126624b41758bdd055a19cc01383111521007e000801f04c2088a00fc08d0001006600b8003061e00040038003060a016c15380190f6e013c0528033045a1ce439d8b290dfa33d416d81db014d00660018007060a00b40278c090066004c037801f00321054149401f886604e2009c0390002022c153808d005e007c00c864d0806102400940398002022c153808d003e19340c9401f800200bc7758735011211dc00f84f0805f1c1425b8734805b00040fb81c8802f001c0018305002e446486040178002001c0018305002e1edc06e8061005e00b401f802500da1b5c038873102121c140348cf4802f001c0018305005e00b4000803f00f61b5c364817b06d2005c2ec8d7900c602e41cd83771ce20662017c00100060c146eb802d0ae60fea016c2b5000d008e01a8002800f001c0ff800102aa000a010c0011cda41f444d83b50522079200eca93062228e2009c25b07e9004654c8311147d000e03c80028017000402d802f004232fc0e786d70d920fa2001c0030026000c005801d051637744dd802d033a0b7c15b803900220a6401188c280230004005800300a60a2c01f857300da035c08684f1081a004464282410cfe05bc75b40398516016c075402d80020074001828b043203aa011c295123500760018009815e0a02001c079001200f400e800b0006008c01681310e8e246c36280390006086c5614039800200fc10c8c3716ca07543cc86d71f0e2e54028803919ea087c5478eeb03be142a016c0031e323abc3ea4023800200f400e800b197e00fc001869f186e18e47c3802d02621d1c48d8bdd00461e6456c80010c7230dc3c486e1136e19440d08c79040d008e01f81e90c7618e403b8022805b))) (q (ReplayFast.packedGroup 3 0xac007806b01ea157c00087170092001c04a81731e3e130c03280051d1a22d446888ab04b205ac7538985003610ec02e4007800603d4001802b0046000402d84f50092003c035855f01fa0a7403a814500ce015406c800d01a60e146c787d1126624b437086f30dea21545ee86511b6200740ef823b0152020c5d48807061a03c2000c00301c6000c0238013002a0274027828d0f6e003c0118007054e000400b873903d2004200ac003002602740df8023009e092c3db8007054e000400b873b0e7207a467a81950029004e001809d008e0a340158003009e003c09680f5008e01ac0118007054e05d40a2822d1b1e) (q (ReplayFast.packedGroup 2 0x2400580030092000c006800901a6003c0358007012a130c00287b70046000402d80fd007e07a402586d7032e051c02680370b262fb40188054801b003c0984009800e00143db80230002003c0048027003a009436b8539032a00a2003c00f00460004002801d00ce00fc0f481450089001603c8003005e) (ReplayFast.packedGroup 1 0xc0718003000a000402d820901f900060008142800b000400180c68003000c07180230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473495 : (runProg 6 (evenMask 217) (s2473495,get4 s2473495 0) p2473495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  intro h32 h45 h52 h58 h59 h64 h76 h100 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473495 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z937,Z3993,Z937,Z937⟩,Z1707,Z2474⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1952,(R u52 Z2668 52)⟩,⟨⟨(R Z524 u76 76),Z3824,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R Z1373 u123 123),Z4121,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2188,Z2836⟩,⟨⟨(R u71 Z730 71),Z3924,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2368,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4009,Z988,Z988⟩,Z1754,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3701,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1200,Z4073,Z1200,Z1200⟩,(R u71 Z2002 71),Z2754⟩,⟨⟨Z607,Z3861,Z607,Z607⟩,⟨Z1405,(R Z4137 u45 45),Z1405,Z1405⟩,Z2225,Z2887⟩,⟨⟨(R u1 Z795 1),(R Z3943 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,Z2401,Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4025 u76 76),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1804,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z424,Z3743,Z424,Z424⟩,⟨Z1269,Z4089,Z1269,Z1269⟩,(R Z2062 u100 100),Z2786⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1451 u61 61),Z4153,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2241,(R u57 Z2928 57)⟩,⟨⟨Z856,Z3959,Z856,Z856⟩,Z1622,Z2424,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3589,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1914 6),(R u52 Z2652 52)⟩,⟨⟨Z477,Z3773,Z477,Z477⟩,⟨Z1322,(R Z4105 u100 100),Z1322,Z1322⟩,(R Z2143 u58 58),Z2806⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,Z2342,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z900,Z3977,Z900,Z900⟩,(R u1 Z1647 1),Z2450,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z947,(R Z3997 u45 45),Z947,Z947⟩,Z1724,Z2483⟩,⟨⟨(R u71 Z308 71),Z3652,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),Z2704⟩,⟨⟨Z532,Z3829,Z532,Z532⟩,⟨Z1378,Z4125,Z1378,Z1378⟩,(R Z2195 u59 59),Z2840⟩,⟨⟨Z746,Z3928,Z746,Z746⟩,Z1550,Z2374,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1001 u116 116),Z4013,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1769,Z2547⟩,⟨⟨Z368,Z3708,Z368,Z368⟩,⟨Z1210,(R Z4077 u32 32),Z1210,Z1210⟩,Z2011,Z2762⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,⟨Z1412,Z4141,Z1412,Z1412⟩,Z2229,Z2895⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1578,Z2410,Z3303⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨(R u6 Z1067 6),(R Z4029 u76 76),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,Z2610⟩,⟨⟨Z434,Z3754,Z434,Z434⟩,⟨(R Z1291 u58 58),(R (R Z4093 u32 32) u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u57 Z2078 57),Z2791⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2252,Z3097⟩,⟨⟨Z873,Z3963,Z873,Z873⟩,Z1628,Z2430,Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4045,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1923 6),(R u52 Z2656 52)⟩,⟨⟨Z484,Z3787,Z484,Z484⟩,⟨Z1336,(R Z4109 u100 100),Z1336,Z1336⟩,Z2161,Z2810⟩,⟨⟨(R u7 Z701 7),Z3912,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,Z2348,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z913,Z3981,Z913,Z913⟩,(R u1 Z1656 1),(R Z2460 u64 64),Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z955 52),Z4001,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1741 u100 100),Z2487⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1156 71),(R Z4065 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2713⟩,⟨⟨Z549,Z3837,Z549,Z549⟩,⟨Z1385,Z4129,Z1385,Z1385⟩,Z2214,Z2850⟩,⟨⟨Z768,Z3933,Z768,Z768⟩,Z1561,Z2381,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3509,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,(R Z4017 u76 76),Z1013,Z1013⟩,Z1786,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1223 57),(R Z4081 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2025,Z2770⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1422 u76 76),Z4145,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2233,(R Z2906 u116 116)⟩,⟨⟨(R u65 Z821 65),Z3951,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1583,Z2414,Z3307⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3572,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1074 6),Z4033,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1880,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z453,Z3759,Z453,Z453⟩,⟨(R Z1295 u58 58),(R Z4097 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2121,Z2796⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1490,Z4161,Z1490,Z1490⟩,(R (R Z2273 u76 76) u100 100),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z882,Z3968,Z882,Z882⟩,Z1633,Z2434,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1118 7),Z4049,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1938 70),(R u52 Z2660 52)⟩,⟨⟨Z496,Z3801,Z496,Z496⟩,⟨(R Z1346 u59 59),Z4113,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R (R Z2168 u105 105) u122 122),Z2817⟩,⟨⟨(R u71 Z714 71),(R Z3916 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2357,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z924,Z3985,Z924,Z924⟩,(R u65 Z1673 65),Z2466,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4005,Z972,Z972⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3686,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1187 u32 32),Z4069,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨Z553,Z3854,Z553,Z553⟩,⟨Z1395,(R Z4133 u45 45),Z1395,Z1395⟩,(R Z2221 u123 123),(R u52 Z2860 52)⟩,⟨⟨(R Z786 u76 76),Z3937,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1565,Z2389,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3521,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),(R Z4021 u76 76),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1797 u100 100),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3721,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1231 57),Z4085,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2045,Z2782⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1431,Z4149,Z1431,Z1431⟩,Z2237,(R Z2910 u116 116)⟩,⟨⟨Z845,(R Z3955 u100 100),Z845,Z845⟩,Z1616,Z2419,Z3311⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3578,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),(R u52 Z2648 52)⟩,⟨⟨(R Z468 u76 76),Z3765,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4101 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2138 u58 58),Z2802⟩,⟨⟨Z682,(R Z3904 u76 76),Z682,Z682⟩,⟨(R Z1502 u32 32),Z4165,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2324 u105 105),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z892,Z3973,Z892,Z892⟩,Z1637,Z2439,Z3337⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3629,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1126 7),Z4053,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),(R u52 Z2664 52)⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,⟨Z1365,Z4117,Z1365,Z1365⟩,Z2177,Z2824⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1530,Z2361,(R u125 Z3186 125)⟩,⟨⟨Z929,(R Z3989 u32 32),Z929,Z929⟩,Z1695,Z2470,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z939,Z3994,Z939,Z939⟩,Z1710,Z2476⟩,⟨⟨(R u71 Z301 71),Z3642,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z4058,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,(R u52 Z2673 52)⟩,⟨⟨(R Z525 u76 76),Z3825,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4122,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2191 u59 59),Z2837⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1545,Z2369,Z3211⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3481,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1760,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3703,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1202,Z4074,Z1202,Z1202⟩,(R u71 Z2003 71),Z2755⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,⟨Z1406,(R Z4138 u45 45),Z1406,Z1406⟩,Z2226,Z2888⟩,⟨⟨(R u1 Z798 1),(R Z3944 u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,(R Z2404 u45 45),Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1057,(R Z4026 u76 76),Z1057,Z1057⟩,(R u52 Z1811 52),Z2594⟩,⟨⟨Z425,Z3746,Z425,Z425⟩,⟨Z1275,(R (R Z4090 u32 32) u100 100),Z1275,Z1275⟩,(R u57 Z2067 57),Z2787⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1453 u61 61),Z4154,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2242,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z858,Z3960,Z858,Z858⟩,Z1624,Z2425,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3591,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1915 6),(R u52 Z2653 52)⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,⟨Z1328,(R Z4106 u100 100),Z1328,Z1328⟩,Z2154,Z2807⟩,⟨⟨(R u7 Z695 7),Z3909,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2343,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z903,Z3978,Z903,Z903⟩,(R u1 Z1649 1),(R Z2456 u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R Z3998 u45 45),Z950,Z950⟩,Z1725,Z2484⟩,⟨⟨(R u71 Z309 71),Z3653,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),Z2706⟩,⟨⟨Z533,Z3830,Z533,Z533⟩,⟨Z1379,Z4126,Z1379,Z1379⟩,Z2201,Z2841⟩,⟨⟨Z752,Z3929,Z752,Z752⟩,Z1552,Z2377,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1002 u116 116),Z4014,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1770,Z2548⟩,⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1212,(R Z4078 u100 100),Z1212,Z1212⟩,Z2016,Z2764⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1414,Z4142,Z1414,Z1414⟩,Z2230,Z2899⟩,⟨⟨(R u1 Z809 1),Z3948,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1579,Z2411,Z3304⟩⟩,⟨⟨⟨Z163,Z3568,Z163,Z163⟩,⟨(R u6 Z1069 6),(R Z4030 u76 76),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,⟨(R Z1292 u58 58),(R Z4094 u32 32),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u57 Z2080 57),Z2792⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1486,Z4158,Z1486,Z1486⟩,Z2255,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z875,Z3964,Z875,Z875⟩,Z1630,Z2431,Z3324⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1110,Z4046,Z1110,Z1110⟩,(R u6 Z1924 6),(R u52 Z2657 52)⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,⟨Z1339,(R Z4110 u100 100),Z1339,Z1339⟩,(R (R Z2164 u105 105) u122 122),Z2811⟩,⟨⟨(R u7 Z703 7),(R Z3913 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,(R Z2351 u45 45),(R u125 Z3155 125)⟩,⟨⟨Z916,Z3982,Z916,Z916⟩,(R u1 Z1658 1),(R Z2461 u64 64),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z964 52),Z4002,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1742 u100 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z313 71),Z3663,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4066,Z1163,Z1163⟩,Z1979,(R Z2721 u61 61)⟩,⟨⟨Z550,Z3839,Z550,Z550⟩,⟨Z1389,Z4130,Z1389,Z1389⟩,(R (R Z2217 u105 105) u123 123),Z2856⟩,⟨⟨Z769,Z3934,Z769,Z769⟩,Z1562,Z2382,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3512,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1015,(R Z4018 u76 76),Z1015,Z1015⟩,Z1789,(R u52 Z2557 52)⟩,⟨⟨(R u1 Z383 1),Z3716,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1225 57),Z4082,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2028,Z2771⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,⟨(R Z1425 u76 76),Z4146,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2234,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z824 65),Z3952,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1584,Z2415,Z3308⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3574,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z454,Z3760,Z454,Z454⟩,⟨Z1307,(R Z4098 u32 32),Z1307,Z1307⟩,Z2124,Z2797⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1491,Z4162,Z1491,Z1491⟩,(R (R Z2274 u76 76) u100 100),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z884,Z3969,Z884,Z884⟩,Z1634,Z2435,Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),(R Z4050 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1941 70),(R u52 Z2661 52)⟩,⟨⟨Z500,Z3803,Z500,Z500⟩,⟨(R Z1347 u59 59),(R Z4114 u45 45),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2169 u122 122),Z2820⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2358,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z925,Z3986,Z925,Z925⟩,(R u65 Z1679 65),Z2467,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,Z4006,Z978,Z978⟩,Z1747,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1194,Z4070,Z1194,Z1194⟩,(R u71 Z1994 71),(R u125 Z2728 125)⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,⟨(R Z1400 u32 32),(R Z4134 u45 45),(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R (R Z2222 u105 105) u123 123),Z2862⟩,⟨⟨(R Z787 u76 76),Z3938,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1566,Z2390,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3522,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),(R Z4022 u76 76),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1800,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1232 57),Z4086,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2051,Z2783⟩,⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1433,Z4150,Z1433,Z1433⟩,Z2238,(R Z2911 u116 116)⟩,⟨⟨Z847,(R Z3956 u100 100),Z847,Z847⟩,Z1617,Z2420,Z3313⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3579,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1905,(R u52 Z2649 52)⟩,⟨⟨(R Z469 u76 76),Z3767,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4102 u100 100),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z2140 u58 58),Z2803⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,⟨Z1508,Z4166,Z1508,Z1508⟩,Z2329,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z894,Z3974,Z894,Z894⟩,Z1638,Z2440,Z3339⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1127 7),(R Z4054 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),(R u52 Z2665 52)⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,⟨(R (R Z1370 u89 89) u123 123),Z4118,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2181,Z2829⟩,⟨⟨(R u71 Z726 71),(R Z3921 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1531,Z2362,(R u125 Z3187 125)⟩,⟨⟨Z931,(R Z3990 u32 32),Z931,Z931⟩,Z1698,Z2471,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z942,Z3995,Z942,Z942⟩,Z1716,Z2479⟩,⟨⟨(R u71 Z302 71),Z3644,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z4059,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨Z528,Z3827,Z528,Z528⟩,⟨Z1375,(R Z4123 u45 45),Z1375,Z1375⟩,(R Z2193 u59 59),Z2838⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1547,Z2371,Z3231⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z999 u116 116),Z4011,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1763,Z2511⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3706,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1204,Z4075,Z1204,Z1204⟩,(R u71 Z2004 71),Z2758⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨Z1408,(R Z4139 u45 45),Z1408,Z1408⟩,Z2227,Z2889⟩,⟨⟨(R u1 Z802 1),Z3945,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1572,(R Z2408 u45 45),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),(R Z4027 u76 76),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,(R u52 Z2595 52)⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,⟨Z1283,(R Z4091 u32 32),Z1283,Z1283⟩,(R u57 Z2072 57),Z2788⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1454 u61 61),Z4155,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2243,Z3052⟩,⟨⟨Z860,(R Z3961 u45 45),Z860,Z860⟩,Z1625,Z2427,Z3320⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3593,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1918 6),(R u52 Z2654 52)⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,⟨Z1330,(R Z4107 u100 100),Z1330,Z1330⟩,Z2156,Z2808⟩,⟨⟨(R u7 Z697 7),Z3910,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2345,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z907,(R Z3979 u76 76),Z907,Z907⟩,(R u1 Z1650 1),(R Z2458 u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3999,Z951,Z951⟩,Z1727,Z2485⟩,⟨⟨(R u71 Z310 71),Z3654,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1153 71),Z4063,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨Z534,Z3833,Z534,Z534⟩,⟨Z1383,Z4127,Z1383,Z1383⟩,Z2203,Z2845⟩,⟨⟨(R Z760 u32 32),Z3931,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1553,Z2379,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1003 u116 116),(R Z4015 u76 76),(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1772,Z2551⟩,⟨⟨(R u1 Z373 1),Z3712,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1213,Z4079,Z1213,Z1213⟩,Z2019,Z2767⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,⟨Z1416,Z4143,Z1416,Z1416⟩,Z2231,Z2900⟩,⟨⟨(R u1 Z811 1),Z3949,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1581,Z2412,Z3305⟩⟩,⟨⟨⟨Z164,Z3569,Z164,Z164⟩,⟨(R u6 Z1071 6),(R Z4031 u76 76),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1864,Z2639⟩,⟨⟨Z440,Z3757,Z440,Z440⟩,⟨(R Z1293 u58 58),(R Z4095 u32 32),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z2086 u45 45),Z2793⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1487,Z4159,Z1487,Z1487⟩,Z2261,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z876,Z3965,Z876,Z876⟩,Z1631,Z2432,Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1113 7),Z4047,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1925 6),(R u52 Z2658 52)⟩,⟨⟨Z493,Z3794,Z493,Z493⟩,⟨(R Z1344 u59 59),(R Z4111 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R (R Z2166 u105 105) u122 122),Z2814⟩,⟨⟨(R u7 Z704 7),(R Z3914 u32 32),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,(R Z2353 u45 45),Z3158⟩,⟨⟨Z919,Z3983,Z919,Z919⟩,Z1661,Z2464,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z966 52),Z4003,(R u52 Z966 52),(R u52 Z966 52)⟩,(R Z1743 u100 100),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1176,Z4067,Z1176,Z1176⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨Z551,Z3840,Z551,Z551⟩,⟨Z1390,Z4131,Z1390,Z1390⟩,(R (R Z2219 u105 105) u123 123),Z2858⟩,⟨⟨Z775,Z3935,Z775,Z775⟩,Z1563,Z2387,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,(R (R Z4019 u32 32) u76 76),Z1019,Z1019⟩,(R Z1794 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3718,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1226 57),Z4083,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2034,Z2776⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,Z2235,(R Z2908 u116 116)⟩,⟨⟨(R u65 Z830 65),(R Z3953 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1586,Z2416,Z3309⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3575,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1077 6),(R Z4035 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1889,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z457,Z3762,Z457,Z457⟩,⟨Z1309,(R Z4099 u32 32),Z1309,Z1309⟩,Z2130,Z2800⟩,⟨⟨(R u70 Z677 70),Z3902,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1499,Z4163,Z1499,Z1499⟩,(R (R Z2275 u76 76) u100 100),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z886,Z3971,Z886,Z886⟩,Z1635,Z2436,Z3333⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3620,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1122 7),(R Z4051 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1944 70),(R u52 Z2662 52)⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,⟨(R Z1348 u59 59),Z4115,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2170,Z2821⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2359,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z926,Z3987,Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),Z2468,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4007,Z979,Z979⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1196,Z4071,Z1196,Z1196⟩,(R u71 Z1997 71),(R Z2749 u113 113)⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1402,(R Z4135 u45 45),Z1402,Z1402⟩,Z2223,(R u52 Z2865 52)⟩,⟨⟨(R Z791 u76 76),Z3940,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1567,Z2392,Z3297⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3524,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1051 u69 69),(R (R Z4023 u45 45) u76 76),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u52 Z1802 52),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3724,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1234 57),Z4087,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z2059 u100 100),Z2784⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1440,Z4151,Z1440,Z1440⟩,Z2239,(R u57 Z2926 57)⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1618,Z2421,Z3314⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3581,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),(R Z4039 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1909 6),(R u52 Z2650 52)⟩,⟨⟨(R Z473 u76 76),Z3769,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4103 u100 100),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z2141 u58 58),Z2804⟩,⟨⟨(R u7 Z688 7),Z3906,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,Z2340,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z896,Z3975,Z896,Z896⟩,Z1639,Z2444,Z3341⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3633,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1129 7),Z4055,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),(R u52 Z2666 52)⟩,⟨⟨(R Z521 u76 76),Z3820,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4119,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2183,Z2833⟩,⟨⟨(R u71 Z727 71),(R Z3922 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1532,Z2366,(R u125 Z3193 125)⟩,⟨⟨Z933,(R Z3991 u100 100),Z933,Z933⟩,Z1701,Z2472,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z945,Z3996,Z945,Z945⟩,Z1718,Z2482⟩,⟨⟨(R u71 Z303 71),Z3645,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4060,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2701⟩,⟨⟨Z531,Z3828,Z531,Z531⟩,⟨Z1377,Z4124,Z1377,Z1377⟩,(R Z2194 u59 59),Z2839⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1549,Z2372,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R Z1000 u116 116),Z4012,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1768,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1207,Z4076,Z1207,Z1207⟩,Z2005,Z2761⟩,⟨⟨Z613,Z3864,Z613,Z613⟩,⟨Z1410,Z4140,Z1410,Z1410⟩,Z2228,Z2894⟩,⟨⟨(R u1 Z804 1),Z3946,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2409,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),(R Z4028 u76 76),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1821,Z2606⟩,⟨⟨Z433,Z3750,Z433,Z433⟩,⟨Z1286,(R Z4092 u32 32),Z1286,Z1286⟩,(R u57 Z2074 57),Z2790⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1475 u89 89),Z4156,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2250,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z868,(R Z3962 u45 45),Z868,Z868⟩,Z1627,Z2429,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3595,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1921 6),(R u52 Z2655 52)⟩,⟨⟨Z481,Z3786,Z481,Z481⟩,⟨Z1334,(R Z4108 u100 100),Z1334,Z1334⟩,Z2158,Z2809⟩,⟨⟨(R u7 Z700 7),Z3911,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2346,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z909,(R Z3980 u76 76),Z909,Z909⟩,(R u1 Z1655 1),(R Z2459 u64 64),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3434,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z4000,Z954,Z954⟩,Z1736,Z2486⟩,⟨⟨(R u71 Z311 71),Z3656,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1155 71),(R Z4064 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨Z538,Z3835,Z538,Z538⟩,⟨Z1384,Z4128,Z1384,Z1384⟩,Z2205,Z2849⟩,⟨⟨(R Z763 u32 32),Z3932,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1555 u32 32),Z2380,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3505,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1009,(R Z4016 u76 76),Z1009,Z1009⟩,Z1784,(R u52 Z2553 52)⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1220 57),Z4080,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2022,Z2768⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1419,Z4144,Z1419,Z1419⟩,Z2232,Z2901⟩,⟨⟨Z814,Z3950,Z814,Z814⟩,Z1582,Z2413,Z3306⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3570,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1874 u5 5) u45 45),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z443,Z3758,Z443,Z443⟩,⟨(R Z1294 u58 58),(R Z4096 u32 32),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2117,Z2794⟩,⟨⟨(R u70 Z670 70),Z3899,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,(R (R Z2271 u76 76) u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z880,Z3967,Z880,Z880⟩,Z1632,Z2433,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3608,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1116 7),Z4048,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1935 70),(R u52 Z2659 52)⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨(R Z1345 u59 59),(R Z4112 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R (R Z2167 u105 105) u122 122),Z2815⟩,⟨⟨(R u7 Z706 7),(R Z3915 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,Z2356,Z3178⟩,⟨⟨Z921,Z3984,Z921,Z921⟩,(R u65 Z1670 65),Z2465,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z967 52),Z4004,(R u52 Z967 52),(R u52 Z967 52)⟩,(R Z1745 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z315,Z3684,Z315,Z315⟩,⟨(R Z1184 u32 32),(R Z4068 u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u71 Z1991 71),(R Z2724 u61 61)⟩,⟨⟨Z552,Z3841,Z552,Z552⟩,⟨Z1391,(R Z4132 u45 45),Z1391,Z1391⟩,(R (R Z2220 u105 105) u123 123),Z2859⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1564,Z2388,Z3294⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,(R (R Z4020 u76 76) u100 100),Z1022,Z1022⟩,(R Z1795 u100 100),Z2586⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1229 57),Z4084,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2040,Z2780⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,Z2236,Z2909⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3954 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1615,Z2418,Z3310⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3577,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1084,(R Z4036 u100 100),Z1084,Z1084⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z466,Z3763,Z466,Z466⟩,⟨Z1312,(R Z4100 u32 32),Z1312,Z1312⟩,Z2135,Z2801⟩,⟨⟨(R u70 Z679 70),(R Z3903 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1500,Z4164,Z1500,Z1500⟩,(R u125 Z2305 125),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z889,Z3972,Z889,Z889⟩,Z1636,Z2437,Z3335⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3625,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1124 7),Z4052,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1946 70),(R u52 Z2663 52)⟩,⟨⟨Z513,Z3806,Z513,Z513⟩,⟨Z1353,Z4116,Z1353,Z1353⟩,Z2171,Z2823⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,Z2360,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z928,Z3988,Z928,Z928⟩,Z1693,Z2469,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4008,Z982,Z982⟩,Z1751,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1198,Z4072,Z1198,Z1198⟩,(R u71 Z2000 71),Z2753⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3860,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1403,(R Z4136 u45 45),Z1403,Z1403⟩,Z2224,(R Z2883 u64 64)⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1569,Z2399,Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3545,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1053 u69 69),(R Z4024 u76 76),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z421,Z3742,Z421,Z421⟩,⟨(R u57 Z1235 57),Z4088,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z2060 u100 100),Z2785⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1450 u61 61),Z4152,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2240,(R u57 Z2927 57)⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,Z1621,Z2422,Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3582,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1912 6),(R u52 Z2651 52)⟩,⟨⟨Z474,Z3771,Z474,Z474⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4104 u45 45) u100 100),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z2142 u58 58),Z2805⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,Z2341,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z898,Z3976,Z898,Z898⟩,Z1640,Z2446,Z3351⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),(R u52 Z2667 52)⟩,⟨⟨(R Z522 u76 76),Z3823,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4120,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2185,Z2835⟩,⟨⟨(R u71 Z729 71),Z3923,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1533,Z2367,Z3198⟩,⟨⟨Z935,(R Z3992 u100 100),Z935,Z935⟩,Z1704,Z2473,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473495 ok2473495)
