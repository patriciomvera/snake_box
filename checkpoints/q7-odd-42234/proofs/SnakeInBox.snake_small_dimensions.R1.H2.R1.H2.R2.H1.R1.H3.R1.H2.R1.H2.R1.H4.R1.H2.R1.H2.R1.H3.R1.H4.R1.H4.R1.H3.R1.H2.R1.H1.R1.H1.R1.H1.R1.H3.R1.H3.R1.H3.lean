import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2463722 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855486620552901755048) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3244397) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 6107586579)) (node (node (lf 647215) (lf 9298226494919463764140) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 15301640199) (lf 26940786647049) (lf 26940786647049)) (lf 34088887451680) (lf 51133398212635)) (node (node (lf 47832447000599) (lf 8121024568) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 53332690001999)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 123159664394326) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 128108474179749))) (node (node (node (lf 1089541) (lf 130307900137643) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860077) (lf 120960776315076)) (node (node (lf 663569) (lf 7449927727) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 122060489179290)) (node (node (lf 7896026202252887867526) (lf 8389492796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (lf 468418346611163144) (lf 122610245099727)) (node (node (lf 12684894365) (lf 3326245) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 16040927463))) (node (node (node (lf 1630343) (lf 68726792478765) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 15435874309) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 14564384967)) (node (node (lf 10403094675) (lf 62129454063665) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 68725718556749)) (node (node (lf 119307280490633) (lf 16644964576) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 138550679928886) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 15101321425)) (node (node (lf 10805829783) (lf 3227955) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (lf 8781650092566125297862) (lf 62129454227529))) (node (node (node (lf 630813) (lf 139104127639781) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 12080021511) (lf 127005875314855) (lf 127005875314855)) (lf 4228341807) (lf 136903762026697)) (node (node (lf 99516339626131) (lf 132506789224625) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 116558433779736) (lf 7315267629) (lf 7315267629)) (lf 56629748359235) (lf 123709890928797)) (node (node (lf 10404368998033204142098) (lf 3244301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579237) (lf 125357748158536) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 6509830169) (lf 3260747) (lf 6509830169) (lf 6509830169)) (lf 136901614182553) (lf 123709085556937) (lf 132506789404841)))) (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 104466222637210) (lf 46734814781461)) (node (node (lf 1695889) (lf 7584211051) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325256) (lf 15704580202) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1597507) (lf 423388948615217178)) (node (node (lf 47832447049751) (lf 2040041) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (lf 8486466157489772093574) (lf 6510338079)) (node (node (lf 6241361947) (lf 3162395) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 131955757547606) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 127558718357668))) (node (node (node (lf 565253) (lf 1071986469458493610) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 8389107765) (lf 120960574849172)) (node (node (lf 1712273) (lf 132507192058063) (lf 1712273) (lf 1712273)) (node (lf 58827026571307) (lf 12483436602) (lf 58827026571307) (lf 58827026571307)) (lf 55530236715075) (lf 68725987057755)) (node (node (lf 18143619768341) (lf 16980484285) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 1008928926708908190)) (node (node (lf 14832607389) (lf 3309863) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 126459138850916) (lf 31339772813337) (lf 31339772813337)) (lf 7449862223) (lf 1908841))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930637) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 16107044869) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022429847708) (lf 123709622509781)) (node (node (lf 29138736029715) (lf 508967238012370992) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 105181121517887267174711324)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961228892078224) (lf 119859250413626) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 58829979639883) (lf 15101304993)) (node (node (lf 12819095707) (lf 3350935) (lf 12819095707) (lf 12819095707)) (lf 8120639513) (lf 62128917192783) (lf 57731139051561))) (node (node (node (lf 1417361) (lf 139104127639725) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 12482723847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911309487) (lf 123709622395033)) (node (node (lf 117108525703317) (lf 811059) (lf 117108525703317) (lf 117108525703317)) (node (lf 3984766962290204688420) (lf 125354526933016) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 47834057990211) (lf 139103053717661)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 59930162520133)) (node (node (lf 725166411895472272) (lf 3211601) (lf 725166411895472272) (lf 725166411895472272)) (lf 1116994424494424216) (lf 8265082710607389065360) (lf 136905372803301)))) (node (node (node (node (lf 1597573) (lf 59930565173291) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 50583239802900)) (node (node (lf 1433759) (lf 62129856897071) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 122610379350171)) (node (node (lf 100615582834835) (lf 16712016057) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (lf 57729259987013) (lf 6376087583)) (node (node (lf 4093878293) (lf 3293467) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913945638) (lf 125358956118106) (lf 279253966913945638) (lf 279253966913945638)) (lf 15906513101) (lf 57731273482279))) (node (node (node (lf 1613957) (lf 62129722712165) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 14362001413) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 3422724115) (lf 1080995317913796814) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 51133398294557)) (node (node (lf 252215324504653832) (lf 16980582641) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3288703017) (lf 117659958689846) (lf 3288703017) (lf 3288703017)) (lf 128107668906181) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 8120639543) (lf 138553766936676) (lf 8120639543) (lf 8120639543)) (lf 14966989007) (lf 57731273498665))) (node (node (node (lf 7379382255801213173892) (lf 110016382146554406048989228) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (lf 4228341791) (lf 123709622509769)) (node (node (lf 46732801155093) (lf 132507192074417) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064422562) (lf 16644186232) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7822338331541218279556) (lf 123709890977949)) (node (node (lf 1269787) (lf 3326211) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (lf 12175328519692063703115) (lf 6913040483)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 62128917192777) (lf 66527500509225))) (node (node (node (lf 1679517) (lf 139104396091597) (lf 1679517) (lf 1679517)) (node (lf 8486322024707295297670) (lf 14227767303) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015844126878) (lf 8265118743802991411352)) (node (node (lf 7822122132367603810436) (lf 2040023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (lf 98530627489893313900199942) (lf 9298167940976811278492)) (node (node (lf 102815008776339) (lf 3293455) (lf 102815008776339) (lf 102815008776339)) (node (lf 270246767524986900) (lf 123159530176596) (lf 270246767524986900) (lf 270246767524986900)) (lf 1679437) (lf 59930162274341)) (node (node (lf 1335331) (lf 3178845) (lf 1335331) (lf 1335331)) (lf 32439015923739) (lf 5839167571) (lf 136904835899561)))) (node (node (node (node (lf 1335443) (lf 495455339819909162) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 8389107771) (lf 121510599237829)) (node (node (lf 1187857) (lf 61030076833871) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 999920078253801626)) (node (node (lf 118209782161559) (lf 16711884985) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 117659824472116) (lf 16040468655) (lf 16040468655)) (lf 57729796874249) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 279253416822489110) (lf 136354072559706) (lf 279253416822489110) (lf 279253416822489110)) (lf 8707854109071898132676) (lf 495453140528414758))) (node (node (node (lf 581639) (lf 68726792478821) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021045) (lf 51682885550102)) (node (node (lf 3422773267) (lf 1974385) (lf 3422773267) (lf 3422773267)) (node (lf 102816082665643) (lf 14630920282) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 68725987057749)) (node (node (lf 84122774184073) (lf 138555110064352) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494582086001678942224) (lf 126456051843126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560226109437932765320) (lf 53332622835744)) (node (node (lf 6375596059) (lf 3244337) (lf 6375596059) (lf 6375596059)) (node (lf 3825639465) (lf 138553901154406) (lf 3825639465) (lf 3825639465)) (lf 16040714443) (lf 66527500755017))) (node (node (node (lf 630801) (lf 132507057873125) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 1187975) (lf 100616656707747) (lf 100616656707747)) (lf 516151) (lf 136903762043033)) (node (node (lf 83418980840616371454885892) (lf 16175177937) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009387) (lf 98966247473176) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 139103053766861)) (node (node (lf 50029859659795) (lf 3227913) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959840803) (lf 116561655005256) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 7181492323)) (node (node (lf 53328528793625) (lf 3342663) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297241) (lf 132505178595533) (lf 128108608659657))) (node (node (node (lf 385041) (lf 9298240007368016167116) (lf 385041) (lf 385041)) (node (lf 57727112241189) (lf 14630469639) (lf 57727112241189) (lf 57727112241189)) (lf 4094107681) (lf 1794139)) (node (node (lf 30238247673875) (lf 1761463) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 102265856147496) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 53332690034775)) (node (node (lf 837756402579759250) (lf 3227925) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 131955623329876) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 486444291670442020)) (node (node (lf 2886000675) (lf 3211625) (lf 2886000675) (lf 2886000675)) (lf 279256166205571098) (lf 6107619411) (lf 132506789159081))))) (node (node (node (node (node (lf 286725) (lf 9150634525732254580904) (lf 286725) (lf 286725)) (node (lf 3615787041520735256611) (lf 3309933) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399583387) (lf 1744981)) (node (node (lf 9961593105864873607174) (lf 9298240007367613317292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128485) (lf 15301927012) (lf 57727649128485) (lf 57727649128485)) (lf 34088887386144) (lf 50033349713947)) (node (node (lf 30238650327059) (lf 991288) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 7896134315035445444742) (lf 6510338135)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 125358687682646) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 130307497435301))) (node (node (node (lf 73733) (lf 131407411765419) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860061) (lf 990910679573102740)) (node (node (lf 1187977) (lf 132507192090855) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 1810525)) (node (node (lf 7896026205551489900678) (lf 8389361724) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040452263) (lf 128654940913716) (lf 16040452263) (lf 16040452263)) (lf 468418346611146760) (lf 122610245099679)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 15638257831))) (node (node (node (lf 1122313) (lf 68727060930661) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 851282596235411612) (lf 14967038103)) (node (node (lf 10403111059) (lf 508967238281003088) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 797232803100295312) (lf 109963645616186) (lf 797232803100295312) (lf 797232803100295312)) (lf 43435877294147) (lf 15101321377)) (node (node (lf 12819112095) (lf 3277107) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119897) (lf 138554572243056) (lf 66524279119897) (lf 66524279119897)) (lf 1712209) (lf 62129454227497))) (node (node (node (lf 630829) (lf 130307900350669) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 12080701492) (lf 100617059360931) (lf 100617059360931)) (lf 4228341791) (lf 119311307448473)) (node (node (lf 117108525670547) (lf 16174948529) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 139103322218701)) (node (node (lf 10404369013426501156891) (lf 3260685) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638579221) (lf 126457259802696) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 1876069)) (node (node (lf 87046200935750735069642768) (lf 3293515) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1116994424628740264) (lf 132505178579145) (lf 136904835915977)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030211084363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (lf 855787295844155546) (lf 51132995510293)) (node (node (lf 1302663) (lf 62129856929839) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750308872) (lf 16107044871) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4765294659) (lf 414381199000682522)) (node (node (lf 84022336846697872777953286) (lf 2040025) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (lf 8486466157489704943750) (lf 6376087639)) (node (node (lf 2214830101) (lf 3195163) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 129757741613220))) (node (node (node (lf 1122437) (lf 129758144315562) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 13422862408) (lf 125906229436579) (lf 125906229436579)) (lf 8389107757) (lf 990910679573102740)) (node (node (lf 1204243) (lf 132507192058031) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 53332555816989)) (node (node (lf 31337759301653) (lf 16980353213) (lf 31337759301653) (lf 31337759301653)) (node (lf 26941189365801) (lf 102266795671606) (lf 26941189365801) (lf 26941189365801)) (lf 114912455614601) (lf 1008928926440472734)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 128658162139236) (lf 66524279136309) (lf 66524279136309)) (lf 4058707078566841499718) (lf 62129454243941))) (node (node (node (lf 79791760605864921497911300) (lf 68727060930605) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724199971) (lf 16107217008) (lf 30239724199971) (lf 30239724199971)) (lf 1135011022027194524) (lf 119311441764553)) (node (node (lf 46732801122323) (lf 508966138500743216) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 16107044881) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 123709890978005)) (node (node (lf 7969822186296669536392) (lf 3227907) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 15101272225)) (node (node (lf 14966579355) (lf 3178821) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 53331750395977) (lf 66528037642313))) (node (node (node (lf 1679505) (lf 139104396091621) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 12483354682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309471) (lf 136904298930329)) (node (node (lf 117110136316053) (lf 679987) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 56630151012419) (lf 9298167940976811344076)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638464533) (lf 138551887888456) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398221003) (lf 59930162520101)) (node (node (lf 1008894837821505680) (lf 3244369) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1531963) (lf 8855378520966094717072) (lf 132506789388489)))) (node (node (node (node (lf 1204359) (lf 59930564976683) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 4094124085) (lf 46734747664404)) (node (node (lf 1695903) (lf 7584211023) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 16711884985) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 57729796874311) (lf 6376054863)) (node (node (lf 6241361941) (lf 3178785) (lf 6241361941) (lf 6241361941)) (node (lf 279253966913945622) (lf 126458467762266) (lf 279253966913945622) (lf 279253966913945622)) (lf 14832738501) (lf 57731273252903))) (node (node (node (lf 73735) (lf 68727060930667) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 95509714816837451367415836) (lf 51682885648454)) (node (node (lf 5570207763) (lf 1080995317913796782) (lf 5570207763) (lf 5570207763)) (node (lf 10994520702001000833058) (lf 14362001425) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 68725718605901)) (node (node (lf 252219172996694024) (lf 16980582625) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 53332622934096)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 128658296356966) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 66528037642343))) (node (node (node (lf 7379454313395251101828) (lf 110016824881924623630434348) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 516155) (lf 123709622509721)) (node (node (lf 46732801187861) (lf 16175194321) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 8191210140627843104918) (lf 3162439) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297269) (lf 101553310987325458780586000) (lf 108807751488355205353373736))) (node (node (node (lf 1679533) (lf 139104396091565) (lf 1679533) (lf 1679533)) (node (lf 1384489) (lf 14228185172) (lf 1384489) (lf 1384489)) (lf 105015575691422) (lf 9150562459341049888920)) (node (node (lf 7822230220957683957892) (lf 2039991) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 9298154428528259072156)) (node (node (lf 120407194820755) (lf 3326223) (lf 120407194820755) (lf 120407194820755)) (node (lf 252230719546621972) (lf 125358553464916) (lf 252230719546621972) (lf 252230719546621972)) (lf 5167996997) (lf 486445941139456068)) (node (node (lf 2617548835) (lf 3277149) (lf 2617548835) (lf 2617548835)) (lf 2287666513556575436826) (lf 6107603027) (lf 128108474212521)))) (node (node (node (node (lf 1597587) (lf 486447590205374506) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 121510599237781)) (node (node (lf 139273) (lf 7449960527) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 3615931174303144902723) (lf 122060556427418)) (node (node (lf 100615985488019) (lf 2072701) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (lf 468418346611163204) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 12819308727) (lf 138553095848026) (lf 12819308727) (lf 12819308727)) (lf 1695823) (lf 468430992672604198))) (node (node (node (lf 1122439) (lf 59930565189709) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021037) (lf 423386199232135190)) (node (node (lf 5570256915) (lf 62129856946225) (lf 5570256915) (lf 5570256915)) (node (lf 129204361732267) (lf 15033171985) (lf 129204361732267) (lf 129204361732267)) (lf 97926681079912863791333380) (lf 53332555767837)) (node (node (lf 101715094462613) (lf 16913465584) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 128655075131446) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 53332488618016)) (node (node (lf 6375858207) (lf 3260721) (lf 6375858207) (lf 6375858207)) (node (lf 3825639449) (lf 131957099724906) (lf 3825639449) (lf 3825639449)) (lf 14966972615) (lf 66527500754985))) (node (node (node (lf 368645) (lf 139104396091627) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 10201653272) (lf 127004935774371) (lf 127004935774371)) (lf 516143) (lf 123709622493385)) (node (node (lf 86321931657363) (lf 16175177905) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 139103053766813)) (node (node (lf 50031738740763) (lf 3326217) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 117661166649416) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 6913024067)) (node (node (lf 6509830175) (lf 3162443) (lf 6509830175) (lf 6509830175)) (lf 101716973658265) (lf 123709085573321) (lf 128108608659625))) (node (node (node (lf 647185) (lf 9298240007368016167084) (lf 647185) (lf 647185)) (node (lf 57727649128487) (lf 14630838362) (lf 57727649128487) (lf 57727649128487)) (lf 4094042145) (lf 52233044189211)) (node (node (lf 47830433718291) (lf 136354878636214) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 53332690034767)) (node (node (lf 981871590655615122) (lf 3277077) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 486445941139210276)) (node (node (lf 3422871587) (lf 3228009) (lf 3422871587) (lf 3422871587)) (lf 270248416591036442) (lf 5839151171) (lf 136904835670185))))) (node (node (node (node (node (lf 286739) (lf 9150666052579047833768) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3342701) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 51132995625029)) (node (node (lf 1302673) (lf 1957999) (lf 1302673) (lf 1302673)) (node (lf 2066251531580122365960) (lf 15435874311) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 34088618950688) (lf 423388948615282762)) (node (node (lf 47830836371475) (lf 8121024568) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 8486430125394151096454) (lf 53332690001951)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 126458199326806) (lf 101167217803412) (lf 101167217803412)) (lf 3984911095072614334532) (lf 129757943210180))) (node (node (node (lf 172037) (lf 130857723322570) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 12214902838) (lf 125905424130211) (lf 125905424130211)) (lf 4094074925) (lf 120960776315028)) (node (node (lf 1319057) (lf 132507192090831) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 53332555817045)) (node (node (lf 7896026205551422750854) (lf 68726725247036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 1008928926708973774)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (node (lf 3825655861) (lf 136354475212896) (lf 3825655861) (lf 3825655861)) (lf 6375989323) (lf 131407143297191))) (node (node (node (lf 40134926082057) (lf 62129722662989) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 15704342533) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429913260) (lf 14430036119)) (node (node (lf 84672462880915) (lf 508967238281003056) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 105180088500219139439820828)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080961229026328720) (lf 116560715481146) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979623499) (lf 15101305049)) (node (node (lf 14966595743) (lf 3326265) (lf 14966595743) (lf 14966595743)) (node (lf 3825541145) (lf 138555109113976) (lf 3825541145) (lf 3825541145)) (lf 53331750412361) (lf 66527500738633))) (node (node (node (lf 9887797121271134814212) (lf 130307900350637) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 12214255623) (lf 127005338427555) (lf 127005338427555)) (lf 4228309039) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 8892402629997261095088) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 56630151028807) (lf 139103322218653)) (node (node (lf 87421711769747) (lf 3293453) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 128656283091016) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 57731139264581)) (node (node (lf 123705863954585) (lf 3342667) (lf 123705863954585) (lf 123705863954585)) (lf 1116994424628740248) (lf 132506252353741) (lf 136904835915945)))) (node (node (node (node (lf 1204357) (lf 61030211084331) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (lf 103366643761306) (lf 50583239802948)) (node (node (lf 1433735) (lf 7584211047) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 16107233392) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 423388398255423514)) (node (node (lf 84023517438318590189256710) (lf 2039993) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 136350717116456) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 52232909938719)) (node (node (lf 4093911069) (lf 3244315) (lf 4093911069) (lf 4093911069)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (lf 15906480331) (lf 1062977070777794724))) (node (node (node (lf 1220741) (lf 130857655943338) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 8389107741) (lf 1761367)) (node (node (lf 1543675923) (lf 131407411994831) (lf 1543675923) (lf 1543675923)) (node (lf 58827026554915) (lf 13422960712) (lf 58827026554915) (lf 58827026554915)) (lf 55530505150531) (lf 51133398294605)) (node (node (lf 31338296188951) (lf 139104060407996) (lf 31338296188951) (lf 31338296188951)) (node (lf 3288719401) (lf 109963377180726) (lf 3288719401) (lf 3288719401)) (lf 119311039013061) (lf 1843297)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 131956697071716) (lf 3825655849) (lf 3825655849)) (lf 14027448523) (lf 66527500755045))) (node (node (node (lf 110512261243017) (lf 68726792429645) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 16643981317) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 136903762043093)) (node (node (lf 29139004497941) (lf 16175194349) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 16107315312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 123709890977997)) (node (node (lf 7969822190145161576584) (lf 3260675) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 15101206689)) (node (node (lf 12819095703) (lf 3195205) (lf 12819095703) (lf 12819095703)) (lf 94300641405253634983526424) (lf 62127843418185) (lf 66528037642281))) (node (node (node (lf 1286277) (lf 132507057823949) (lf 1286277) (lf 1286277)) (node (lf 8486322021408760414342) (lf 13422362631) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015844192430) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 6577340466) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 128653061865496) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 117661971955796) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173263995074) (lf 59930430971973)) (node (node (lf 1008894837821472912) (lf 3293521) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 33539064487979) (lf 8855446076609906966672) (lf 132506789388457)))) (node (node (node (node (lf 1335431) (lf 495455339820105802) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 4094124077) (lf 414377900465750036)) (node (node (lf 1695919) (lf 7584210991) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 100615985504407) (lf 16712016089) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 109963242962996) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 6376054815)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 252231819058266134) (lf 128657491050586) (lf 252231819058266134) (lf 252231819058266134)) (lf 15906480325) (lf 56631493189671))) (node (node (node (lf 188423) (lf 62129722712141) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665325) (lf 51682885648406)) (node (node (lf 1812127763) (lf 1080995317645164718) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 14362484822) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 68725718605853)) (node (node (lf 252219172996677640) (lf 16980517089) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 7583703085) (lf 123157516910646) (lf 7583703085) (lf 7583703085)) (lf 8560262142083443769540) (lf 53332622934048)) (node (node (lf 2080595991) (lf 3178801) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 131956831289446) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 62129454243913))) (node (node (node (lf 237585) (lf 110016824868412175078228012) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 1187847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228309039) (lf 136903762043081)) (node (node (lf 83417800140907063963435012) (lf 16175194289) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 8412670170696942895236) (lf 139103053766869)) (node (node (lf 50029859676187) (lf 3178761) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 1318945) (lf 3211591) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 101553901283135817486237712) (lf 132506789404901))) (node (node (node (lf 918828892453732484) (lf 139104127590605) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786663461) (lf 14362001415) (lf 26940786663461) (lf 26940786663461)) (lf 860289795624386718) (lf 9150593986187843141784)) (node (node (lf 7822230220957885309060) (lf 1892567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685025453) (lf 98967321215016) (lf 12685025453) (lf 12685025453)) (lf 113812943986883) (lf 9298167940976408625308)) (node (node (lf 120409073901723) (lf 3178773) (lf 120409073901723) (lf 120409073901723)) (node (lf 270245118056103956) (lf 126458065109076) (lf 270245118056103956) (lf 270245118056103956)) (lf 6241755211) (lf 486445941139456036)) (node (node (lf 2885984291) (lf 3342685) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 5704933443) (lf 136905372803273)))) (node (node (node (node (lf 1597603) (lf 495454789460115498) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504349) (lf 119311307415701)) (node (node (lf 270353) (lf 7449960495) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 6715326495144419672198) (lf 68726792364093) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (lf 360328107062231048) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 12819292327) (lf 125359358771296) (lf 12819292327) (lf 12819292327)) (lf 5436465227) (lf 495453140528185382))) (node (node (node (lf 1237127) (lf 59930565189677) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 122610110881991)) (node (node (lf 3025491222364862709779) (lf 62129722695761) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102815948431523) (lf 15033573472) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 68725987057741)) (node (node (lf 88520954912905) (lf 16913465568) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 15101321437)) (node (node (lf 3468267126628559306774) (lf 3309873) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 8120639541) (lf 136355146301546) (lf 8120639541) (lf 8120639541)) (lf 16040714439) (lf 57731273269289))) (node (node (node (lf 630789) (lf 132507057873101) (lf 630789) (lf 630789)) (node (lf 100617059377319) (lf 11274616839) (lf 100617059377319) (lf 100617059377319)) (lf 516127) (lf 136904298930389)) (node (node (lf 99516071190675) (lf 16175145169) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 102264782405656) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 123709890928845)) (node (node (lf 50031738707987) (lf 3178765) (lf 50031738707987) (lf 50031738707987)) (node (lf 92484965266054652776169490) (lf 119860189937736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 129207314784459) (lf 6913024035)) (node (node (lf 2214830105) (lf 3195211) (lf 2214830105) (lf 2214830105)) (lf 136901614280873) (lf 132505178595529) (lf 136905372803303))) (node (node (node (lf 385055) (lf 8855504637150434525356) (lf 385055) (lf 385055)) (node (lf 57728185999399) (lf 15033171975) (lf 57728185999399) (lf 57728185999399)) (lf 3825606689) (lf 51133398278219)) (node (node (lf 30238650343447) (lf 2039929) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 6510338139)) (node (node (lf 981886983952629915) (lf 3293461) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 130307766132933)) (node (node (lf 6644097059) (lf 3178861) (lf 6644097059) (lf 6644097059)) (lf 279255615845777434) (lf 5839151123) (lf 9150666052579048063176))))) (node (node (node (node (node (lf 548883) (lf 9150666052578913616040) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3285391) (lf 11476967587) (lf 11476967587)) (lf 104466222637226) (lf 51132995624981)) (node (node (lf 1433745) (lf 62129856929895) (lf 1433745) (lf 1433745)) (node (lf 3837174991453258285064) (lf 15436144742) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 32989107322912) (lf 423388948615282714)) (node (node (lf 47832446984211) (lf 8121024568) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 8486466154191170060422) (lf 6510338127)) (node (node (lf 4093878299) (lf 3277079) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 128657222615126) (lf 103366241058964) (lf 103366241058964)) (lf 14027432139) (lf 129757943210148))) (node (node (node (lf 303109) (lf 130857723322538) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 4094074909) (lf 118761551593620)) (node (node (lf 1450129) (lf 132507192090799) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 12482723857) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 53332555817037)) (node (node (lf 1253401) (lf 16980484317) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 136351522422836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 1008928926708973726)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 138553498501216) (lf 31339772813353) (lf 31339772813353)) (lf 6375989319) (lf 1071984270166769830))) (node (node (node (lf 79790579942186610048679940) (lf 62129722662957) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 15704563818) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429913244) (lf 999917878962077846)) (node (node (lf 1220629) (lf 508967238280806448) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 105181121531399715726917660)) (node (node (lf 7969714099905612644488) (lf 3195139) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026295952) (lf 117660227125306) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 58829174300739) (lf 15101305041)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (lf 8120639529) (lf 62127843434569) (lf 66527500738601))) (node (node (node (lf 1286289) (lf 139104127639757) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 12214919222) (lf 127005875298467) (lf 127005875298467)) (lf 4228309023) (lf 136904298930377)) (node (node (lf 99516339658901) (lf 811091) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 123155503644696) (lf 7315365933) (lf 7315365933)) (lf 56630687899719) (lf 139103053717709)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 131954818023496) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 57731139264549)) (node (node (lf 123705863938201) (lf 3178833) (lf 123705863938201) (lf 123705863938201)) (lf 1116994424628641944) (lf 132506252353737) (lf 128108608430249)))) (node (node (node (node (lf 1335429) (lf 59930565173323) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 1105925) (lf 29139809902627) (lf 29139809902627)) (lf 104466155389082) (lf 414377900465750036)) (node (node (lf 1695879) (lf 62129856897103) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 16643981319) (lf 128104447402149) (lf 128104447402149)) (lf 5570601027) (lf 122610379350219)) (node (node (lf 87421443301523) (lf 16712016089) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 138549740404776) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 6376087631)) (node (node (lf 6241394717) (lf 3277083) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 123159932829786) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 1892455))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 52232641470487)) (node (node (lf 1812111379) (lf 131407411994799) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 68725718605909)) (node (node (lf 252219172996694036) (lf 7449862207) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7583703087) (lf 116560447045686) (lf 7583703087) (lf 7583703087)) (lf 128107132035269) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (node (lf 3825655833) (lf 136354743648356) (lf 3825655833) (lf 3825655833)) (lf 14027448519) (lf 57731273498697))) (node (node (node (lf 6198790635083801870468) (lf 68726792429613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 16644087928) (lf 56628540137507) (lf 56628540137507)) (lf 4228341815) (lf 119311441764505)) (node (node (lf 46731190542357) (lf 16175194345) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 16643981329) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377247941) (lf 139103322218715)) (node (node (lf 7969822190145161560200) (lf 3293443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 14966579351) (lf 3227973) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 62128917192781) (lf 62129453998121))) (node (node (node (lf 1417373) (lf 132507057823917) (lf 1417373) (lf 1417373)) (node (lf 8486322024707362447494) (lf 13422878792) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015844192414) (lf 9150593986187843240136)) (node (node (lf 6641530511650192507012) (lf 2040039) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 9298167940976811344028)) (node (node (lf 120409073885339) (lf 3260687) (lf 120409073885339) (lf 120409073885339)) (node (lf 270246767524986916) (lf 119860995244116) (lf 270246767524986916) (lf 270246767524986916)) (lf 1053962173398212802) (lf 59930430971941)) (node (node (lf 1008894837687255184) (lf 3342673) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 33539064422427) (lf 8855446076609772716176) (lf 136904835899593)))) (node (node (node (node (lf 1597575) (lf 495455339820105770) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 4094124061) (lf 50583239688212)) (node (node (lf 927837191354318982) (lf 7449960551) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 10200743953) (lf 128104984289417) (lf 128104984289417)) (lf 6644359235) (lf 122060556427466)) (node (node (lf 118208171548823) (lf 16712016057) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 116560312827956) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 279253966913847318) (lf 131956025983066) (lf 279253966913847318) (lf 279253966913847318)) (lf 15906611405) (lf 495453140528414790))) (node (node (node (lf 319495) (lf 62129722712109) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665309) (lf 47834259308566)) (node (node (lf 3422740499) (lf 1076488969238724782) (lf 3422740499) (lf 3422740499)) (node (lf 10994736881380318609451) (lf 14630469649) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 53332555767885)) (node (node (lf 88520954929301) (lf 16712081633) (lf 88520954929301) (lf 88520954929301)) (node (lf 7583703081) (lf 125356540198966) (lf 7583703081) (lf 7583703081)) (lf 7969930299079227113608) (lf 436900847076114464)) (node (node (lf 4228112411) (lf 3211569) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 136354877866086) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 62129454243881))) (node (node (node (lf 368657) (lf 110016824881924623227781164) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 1105937) (lf 96218610196643) (lf 96218610196643)) (lf 4228309023) (lf 119311441666201)) (node (node (lf 83418980732527781374738436) (lf 16175177961) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 121510733455517)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 138550948364346) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 2214846489) (lf 3227975) (lf 2214846489) (lf 2214846489)) (lf 136901614297257) (lf 114912858317001) (lf 136904835916005))) (node (node (node (lf 253969) (lf 139104127590573) (lf 253969) (lf 253969)) (node (lf 31338833174565) (lf 14362402902) (lf 31338833174565) (lf 31338833174565)) (lf 4094107697) (lf 9150593986187708924056)) (node (node (lf 1237015) (lf 1892535) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 100066832859176) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 1826911)) (node (node (lf 120409073868947) (lf 3195157) (lf 120409073868947) (lf 120409073868947)) (node (lf 270246767524872212) (lf 128657088397396) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315497035) (lf 468429893160960036)) (node (node (lf 6644080675) (lf 3318163) (lf 6644080675) (lf 6644080675)) (lf 279256166205636634) (lf 5704933395) (lf 136905372803241)))) (node (node (node (node (lf 873787397950718084) (lf 131407546245323) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860085) (lf 121510330671253)) (node (node (lf 401425) (lf 7449927759) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 120960977551514)) (node (node (lf 7895918115861830975622) (lf 8389492828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 468414498119122952) (lf 123710025162911)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 12819292311) (lf 126458870415456) (lf 12819292311) (lf 12819292311)) (lf 5436465223) (lf 495452590436827174))) (node (node (node (lf 1368199) (lf 68726792478797) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 14967054551)) (node (node (lf 10134659219) (lf 62129722695729) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 68725987057693)) (node (node (lf 101715631349909) (lf 16913400032) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 136351656640566) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 15101321433)) (node (node (lf 10805829787) (lf 3162419) (lf 10805829787) (lf 10805829787)) (node (lf 31339638497305) (lf 138554169589866) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 66528037642341))) (node (node (node (lf 368669) (lf 132507057873069) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 11275395112) (lf 127005338443943) (lf 127005338443943)) (lf 4228341815) (lf 123709622493337)) (node (node (lf 117108257235091) (lf 16175145137) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 109961363914776) (lf 4094042157) (lf 4094042157)) (lf 47833655337027) (lf 139103322218709)) (node (node (lf 10404224882845128286226) (lf 3195149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 6509830173) (lf 3244363) (lf 6509830173) (lf 6509830173)) (lf 136901614280857) (lf 132506252353743) (lf 132506789404873))) (node (node (node (lf 647199) (lf 9298240007368015970476) (lf 647199) (lf 647199)) (node (lf 31339370061861) (lf 15033491552) (lf 31339370061861) (lf 31339370061861)) (lf 34088887451696) (lf 51133398278171)) (node (node (lf 47830836387863) (lf 991336) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3326229) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 119861129461846) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 130307766132901)) (node (node (lf 3422904355) (lf 3195245) (lf 3422904355) (lf 3422904355)) (lf 105016045559979) (lf 6107586627) (lf 9150666052579048063144))))))
set_option maxRecDepth 524288 in
private def p2463722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35de4438d758eb21e5a6b9c34b06dd35c60a886869a63136c6984d4b818e352a6b7c0e5070d35b605280a307460ec41e48aa515320464327814c9ad70f8c07583e69ac3078454c4d4b894a189a66ac219187d332e6a58d3f00d6019c39e86ed0d1e33545668d61199535a610c87769ac3358442d88cf1049358605380a31ab2228c562893115a223fc4818d190f760e8c1de8ac1153a2a8411882a29ab302a4053892711c9332e665893115a1332e05380a311fe240c3d483a31ab22b043e287ad0f8e2ab45628a9d09fa0a846b08cca9ab302a40538089010e21ac47288f5116d335639e8d3f157a1a8c6ac8cd49acf10245544d6584ea23126acc6f71ab1358e3eb88b49abb20bc3b94d599ab22b146ae8ad11abe2ab427e8d618152028c47f89030f520edc29e86571531357e3e588fe9abb356456286551ab7353c55646558152028c27e87e30caa14f26accbd51aaf23c45684d5583c21cd26a9c0d106e5354612487989a9f17443994d4d88b20e426a5cd3f00d6019c37a87170de535261d88aa49a8f104c1fb4d458be233026a1c0a501460e8c1e4814d1531350610c83769a7f02240428d3d8e7a1caa69dc0a50146021452c811f024a0f440a74d39820218d269bc53d155934d619b88c49a6717c43064d31910a1e5a602cc050c6534be4778ac49a5b1f1447f4d2b882224b2694c5f10c2107660ec87389a4f029c05183a3076e333230dc06b00ce186c3764d258792240a691c8970f2d34862f886b90c21347e2e888c29a3b17444654d1b87ae0a8a68cc7ad11fd345e44b87989a2b1f1c47f4d1381d60e1a688c4b30ee5343e2fd89449a1b0404685c44f0725342635c891e9a0f20bc682c6a31259340e41c89209a031aec67fc5f50bee2ffa67ec753107612dc3b94cfb92622b3267cc35311d933de4798aa499eb1d4c41887bf0ee533ce0ee80cd025d33c600589a5128f28344a34cef83be257e4af808299db0b8c675c2dd08fd33a6080863699cf23d455a4ce582020e52671c34b0725338640e88170aee153266fc1db08ae121266ec3dd0545336e066837099b303446324cd78826120266ac8f91549334e1de834d08260dba4aec95d00c9334610c8c40999f22245664ccd8542332e1308aa499930e8c4814cc78be23316068861099870d444a24c0589b6129429c4945928a3012660c4e70c6532fe2148922997b03441b84cbb896a1dca65cc2ab05621a1c342815702ba152c2a28bfe93b7282c4ed4447893e162426b4445888e01bc2224cb78ea21d4c5db88a3177932d613082a09967164c2684cb18b26135a656ccad19622bec3e18b6099631f3c3e08b04995f2e0c3d58b84995b2eb45b387c9161532ae6558b630f922c1a655c7af0f622bea607c6db181d32a61de8902994f095c14f4ca5905e1e12651c6f90e693286266862a98ab291441c8a3c988731545268c4311e60e945114c43949a310c50f4c9f905e231a62aca4d18aa310c50f8027004a322a646c4e70e0618ca621cc8d1902285c1ef8ca11886327a650c665193f31a45164c43942200840758c430706327617c8384993707540a64c81990229341e48c811206293264cc231192f1fb43c34c9589ce1e5a649c3c31205324611887ed10b21e1a4b9c3b71205254e041895312e5323e20f83f699033204646c8f11461322e1a58372991305dc2074c8790da01d2642c85911c9315e014802718ad320e266878498eb21c463a4c818202315263fc88d18fb1d443cb4c7b8ea21e6a63cc751111a1eac3cc4c778642025a63ac87300e931ce44b879e98e313243104c6f936a2626505898898db0744239498b941a262a635c439081131a6014802518c9319e267807498cb17c43094c638832248a630c7210ac61a8262fc7170d353176261862098b721dc03a4c598d961a6a62bc7510eed269e50489a698ab23cc5114c53804e00941b94c51899a14fa627c4ef0c6616a43cb49d79412275a626c4db0f2d312e35186848c1f183c5164c4989de1d6444c8796988f263c4d8ca07136131161a6841f06dd310e3128627070606a42c98074988312d43bb4c3f8ea21dd261ec34b06e21204094839298770c0c1594c39891a15cc2a684bb13b6282c4e54c378f121e1c2ca886f00e930d63c487870b2a1342619c2c9105930c63a98831102d30be3a98839102930b641c8bf298571d4c40e4c298b1a1a7a613c109020e2fb2612cae701a22c72611c0c70c213086106878a983f031c1b94c1d8812306e0e8869a983305dc34d4c1782020e4a60ac4b50c19304e124839098231e2c3c287f104692ff6005821b17f9303e36c8074981b209c41682fd0b1a01d2605c321041525ae2ae807492bf25ac4a4c0651292257a604c8870f31301e4a280cb180b250c0054c038aca20aa600c0d317ff002c5fec0651286282c4ae4bfb93b6282c4f34bf989b618ca5fbc86910ce01d25fac84317e710a44904bf189ea2fbe2af84a297db093c1288beb8016020c4a38a0d12d52fa64b5808297cf127c4124be587aa05325f1c7b312012f863df890097bf03943134bdd84460e125edc0eb0c4d2f6659e8bd78762240a5eac7b311fd2f4e118878897a32c843d98b24979f0f1c57b4bcd96ea1ecc5bc4bcb87460e045e4c3b1077a2c425e3cbc7175e2edc3d58bc0978f2f1c5d487b317592f1e3d687bf1769) (q (ReplayFast.packedGroup 6 0x1b9c03a46e58dc61b9403a47018e021ce42cf86329bef01c403984429beb0e141c081a501e137ce20c8b50986b30d401887889be31d4465d4def875a37b61a9844f072137ae112878698ef00fc63b4de985ea110a6f3c34d06962caa6f2c64d0c49378e3a88753176525a650589689bc3127c2b44ddf805a069463a4ddb805a00c43144c0598fe2b445608da309fa02a405186a30d9e1b5455e8ab10be2376c3d487c5155a1c0c602860c9bb731fc6e8c8ff15a13656041810b12de281c4c34d61869a0dba63fc8ef158a35846d184fd18fe1b543678abd0d462ac42f887030c6636546bfc4a50c1935863518da318fe13f43678abd1afe1c0c6e88735155a19b46b04d7f926231fe27e8c7f0d962af46d186a31afe199454c8dd38e0635526e5c34b182d35fe6bf8acd0d4613f46d188ef18fe1b2c55e8dd30fd22b143168ddf155a139c56a80a501461c0c6ec87850c3e18e439a80f703c2372a6e9cad50c5a2b046e98ac50ea2377c55684e71bb61e5a6efc7f51b9d377641c891e9ba72b143d487af1ba5376e44280a9014e24244728dd9905e247a6bfc8ef158a22346bf4dd7866e232a6d7c6a318c535fe4778ac51b46375c55684e70d462b5463f84fd0d962af4485862d1baa1e5c6d789091afd375e6d188ef158a2b5463f890b0c5a37546df8ac10ea2210c6eb8d95094a1dca6ebc8ef158a1d446d18c7f121618b43cb8dd5958a1ea43da8dd39b9e2ab26cac0a90146136c2738d949b6b1eac3b94daf923e210c6da8ac09aff1d4448f8ca5158131fe56a806700d62ac437a8da311de18b405480a314b202243518745126e2b3463f8aad1b5e35fc5604daf8fde14fc29e84c10a1531fe4778ac5159a368c2f886a309ce1ed463f8ac10c1a247c252882f1b5d36fe3308dbe9ba32b343818d4e9b472ad46d18d569b870cdc2424d698ea21ec46b44dc18eb2225c6a84c85990a2b026d1cab511f2364a6b3c7ad0f722b04556864b1b09046654c81191549356e3a88843197534de4438ac899cf17440f0873a89fb019c03584fd0dda1bcc289c9351266370456644fd9ace339c6ad8ad11a7e356c5688dc30dbe2af455c86f90bf213f456085130152028c31988ff09b61f1469b4d679b861b7c55e851315722b146b38da3156a17e437c8dcf19822ab26e7c0a901462964044853d0a7e12fc2854da39ab62b4456284fd15821eb46d14d679ab634fc5684d5b9b9a356c6e186df157a2ae437e8931159a24ac28986a30bf21a1c0a88d671a9e2ab45fc80a9014a028c29b853d0c3e1fec54e8337090a245c0a78d609ab7370c36f8abd15721bf44988acd09fa144c3518dcf1ab60e8c05480a5014614dc29e861f0ff6053c54e83c51531373e56084db11de2b146e3c7ab18fd370e27e806700d61a8c3788dc71b862b426e6c8f11569371e27e8ac10a26019c03586f11b8e34ec5668dc98f7e23fa69dc93715a20ef46b68d3a9b8f019c03586f109fa1a8c6e18ad11b8e1ea456a84fd15821a8c5f087ad159a2b146e4891e9b97051c54c4dc98152029c417883911ca228c5644dc780ce01ac37884fd0d46370c6e2c90115a1370e56a8ac1126e2b346bfc843123d13f628984fd00ce01ac3798d7f11e22b4447a8ac51b4636163d487b91b0936fe3f78c509b6f33045624d8598a22ab26bfcab515721c2c2fc851300ce01ac27e86f315aa1a8c34381511afe32fc55088f31b0a2b426b3c44d08a6359a6acc8f3127513f627e8db715a2370c5668d590fda1ea46df4dc39b6e37065688ccd814e028c47f89030f521ecc3e683a307622b146668a9c9b7f2a746dec3c7120d36ee6af8ad09b7308c45504c518152028c6284db791e22ad44778ac512622b34033806b124e24244998785157a1bb46dac4a5099a2ab43da84e71b67174428d4daf92121e1227ec087011236bc27e8ad11b6323bc45a44fd924e36bc5668513157202a40518db1158a36cc55885f31a7e357c556853d09b613f455a870b0c6536ce35186df157a1bf46a78aad0fb2320a69dcd3b154136c60448daf010e1e3c45a4daf80ce01ac4358daf11462b144988ad1126a1bb447f87a90f721e142668aac9b5f21ac2898ab9014a028c033806b0d4636bc3ea8785126224d45688abd0dda1bf430f873503c22a64664814e9b5f021c04488b68a271d142894dad84621f6c3c44dab9062369a6d4c2a507e9369e3a987749b4b1f6c3c24da191d20e426cec393184e0e424b6c96d0105186e3ea87848a272ae405280a300ce01ac55e86ed0c3636746d0814507461994568864f156a198c55686a30bf21be428949058f522412289c633120e144c3994da39ada241a6d0ca99157a1a8c6cfc6fd1aa9367607b8d9d0dfa193c6cf4d9d8dfa03dc6ce8d9f956a17e431a4d9d953219346cdcd2515a1349e1e58d27153936663dc8ac49b2f20cc48f4d958a6e2ab26c9cbd7154936465528bd715a1363e05280a307be19946bd4d8d841a1dd26c5c82f0f0d362620f89229b0f03dc31a4d85920634ee1d883c91a862a9454c811101d634ea6c1c411124534fe3d488fe8e531ca469f4ccb91d21e62394c8f919961a8c04480850e7a1ca43488d7f15a9360645a88249aff021c04284731246104420c8d669afb02a405187a90f8e14fc2668ac09af703ac0a74d7992062b42665cccb0112021436a86df0e51) (ReplayFast.packedGroup 6 0x3a362dd850a9a2f1d6468b4e8b910e2052744c1cb02f13a1e04480850e553a166f18e8390721dca740c7530ee52a5654a8bbb10722eb273fcb4f16720d4c22f83f49cfb16fc45a8e7b81221caa393c02f005a0e12392c72701261c9273cc08f01161caa73bc8cf11ae2092739c7c30f9a2eba028c0a300a138ce7198af7075e2b5a719c3c5075a2b6a54ac83310862eaa525ca4b152a247a53bc627034e1882394c7290da629da54ac921083e2c743548b1a9523127c2618a8694e700645394a8d9b12247c4218b1e951301c40bc4a87904a296c4414a838f16295e1038a5694ff1f344804a7b8432311253bc68f0dae296c03a4a7381ca29be1c2838305f208da535c5650aba1a3c26986209497292c48f4a67869a0ee410c836e94c7113c1d6847e94bf15942514a5b904a0bc44164a5983c20f142434a5785da08d2529c353089e0eb46094a4b96961aa45a44a47842e30fa00fca4b003d28ce5198a6a946f28bc5334a2b944a298a514ca5314bd285651d8a5a9427293c52c4a0f948e295a506ca2b141d282e5108a0c941328645054a07948628224ffca3f140d27ee50e89fe93ef28a44fd49ed946e27da4f1ca1513d9272650989e2807700ac01d40218042272204bc02f1c65014e1898e7280a300ac029404f8056013a025c02b00a100ce04d8032808f026c02340498136012a019c0330091011e0198046809700cc0254017802e025a00ac015012d004e0098096803f2a3400f4a6b94ee007a533ca73003d298e533801e94bf2a5400f4a5b94fe007a52cca91003d295e544801e941f29bc00f4a0d94c6007a505ca5b003d2826543801e940f2a0c00f49ff94be007a4fdca6b003d27de53d801e93db296400f49e394ae007a046c08d003d022e045801e8083010400f403f807e007a01dc03b003d2726507801e811f023c00f403d807a007a032c9c900c9002e4e4800a938b27244e249a1939226824adc9c912b525fe4e4897e810727dc041494f93ee253a4f0c9f713d927764fb89e292fb27dc4be499193ee26424b1ca0712c525465038950929b281c4a649c3940e27824ddca071375259e5048966929728244a549c1941227ea4ceca0913392616504898492f328244bc4959941225624dfca0d13fd26b650689dc935728344d6499b941a266a4bbca0d12ed25be505896e9347282c4d549819416268a4b8ca0b13010d764e1835c92df26fc1ae496793820d72041c9710105258e4b7808280cb259c032496192c201924a8c96300c9002e4a8800a929f253c005494d929a002a4a5c94b001530f61d48c3c9be31ebc6f84c27806a309a5f6c03717d937ee0208dfa9ab71ed46ad4943804e250a679c3bb19e531ce3ac8c729c5b0f847164cd58f62335273ac3ab1205043601a810c8673027c19c41e3813a078a06bc02501ad036601280d8843b009c10e421f804e087a085c0350215095601b825484a700dc12944f1807213c2279c03909e512ee01484ba987300a461c44b9805212e22e9c0a10ba501260118048808f008c02345d581421752025c0230095035601280d49c670bb47194e73814e39ca659c031196532c60188cb08a17010428545038082140a283c0410a0d142602085088a0b010428244d580621352029c03b00a517be05485ee8bd302a42f445ed815217b22f5c0a90bd503be01680ee81e300b407840f3805a03ca1a1c0a706850d1e05383468693029c1a441e9814a07a20f6c0a503d9013e01d804e83df02940f740518076014261dc2d51875047601e811c823f00f408f4123807a048a090c03d024109be01f826e84d300fc1344125807a0492268c03109a103d601680f4868b029c1a2423d805e08f20f5c0a503d509b601f826c84e300fc138426b807e09aa26bc03109ad134e01884d289b300c426c423b805e08ea11bc02f046d08e60178238846b00bc11a4e35805a38d26f0c5891bc1111e018844692871d443ad875d0016087c4a18a0b133139ce17583449ce307841dd84809cdf06a437a8073089539b62b188ad104939ae026853c9cd301340a74e6790421a7a732c70b16dd398e15c83269cc3132c3c64e5f90c620942c487849cbb072c2044e5b90ba217c03a4e598582101a4b4c9690105395e2ab88249cab0bc41664e538b261e2a728c4e71ae9393e35f843112450c46188830f072139360c9837092cb01944fb89649c971c2c2fc86329c93239c3b94e47834e1d3a722c8331241390e3548b6e9c830d2c08083a9072938fe3a88b729c7b255c4a3c9470015273e50489ce860f0c1c18283909c7710442034e39818e0dc271bc8eb1a7127364f48a0d139938d6060819901e538ce103823a9c6301340a24e2f8412101a716c04d0cda0532715c6a9123d38a60808ae09c4f08fc14d4e25809a14fa711c2ed080d3886127875d0f31387e16484069c3b13043c24e1b8eea23143cc820d065208fc14c4e1789b6385a70cc1d50e71383670687969c2f170c29b4e15854a103a709c411124138462b084a29c1f17e45b74e0d91ce18da705c4cb0f09321e20784070336303243dc86f190d21e643c807310f5274e50589d29c131dd43bd87550971381e3e18d349c0b0d4c22f83f688df01c4037887c88db11bc048846c9c071ee447f4e0191d21e5a6ffcb0317462d2c6fec33708a611fa6fdc5030b5e16f44724df98dd2))) (q (q (ReplayFast.packedGroup 6 0x2b3c5478a4d178a2c341a68f371e1e3f045cc85f30d4a23b434286870a8205740ad82e914ce2ef45d788611056295c7a34f0f92fa3ee45868b7b0cf23d0a4becfd912fa2c345e28b99143a3f745db83b9159e2a3c301834d0836114c20989bb1e4a0fdc1fa847f1ac20dc4040815702ba083c141827501ae345c7874fdd961a250420983b914ce35845d7820d1fb71f5443587869fa71aac7e94fc5977a1d4c5d74a1d88a63d5a4becfc51fb2324c7ed86031dee2c044be8a1d11fd25f61a68eb308a6104c66983f707ea11fc1b882dd02ae0574181833901ae25f44de4a1d943a2a743d487cb0f7e2bec5828663099a1e243c282fb124e21d476b80749fb73bdc56b4fd98cf2180c6548b0d1faf0ee47704fd58b9a20d44614fd382ae1a1a7e8c6870aea1a3228fc0450a3d3f3e0e5869e932f258c4cb4fcd8e7215ec39a4fcb8a8220927e4c199018203ba7e3c7bb120139361a68e4c9f8b3bdc5874fc391f229927e0c6fd16023bdc5cc4fbf90c224b2726c41d1c993ef6430878a9f772c347dcceb312053ede15288269f6b108449082db07e93ece4278a469f630d4c6854faf88a63eb22f4c5870bd13eb620c8fab83c212027d4caa10026005c00a8a0a9c871ae47214a4b971e2aec51c8a7d069a107c1f58a4b1b1220bc2c186a30d6a25846f28b810bf223b41fb878702ba1f5c4a5875b173d3e9e0d1814e9f4b1aa46c44fa3836a02d40b04fa18ea21ec43bb4f9f869a107c6c489210b06106c7cecf9b03120fda7cdc6c512a227ca7ccc01513f53e5e00280af06ea1dbc10f4f95802a284a7c3cf87167d3e4e4818a8e9f232abc5168679069a107c1c98d8907ee06d435e8f749da33b4406b4efb8d7a3bea7c7c8f915fd3e3605685fd0c693e2e44b8bb69f13171439c4f878e063d227c2c64d0cca2b8a640c8110569008e0128023190204c27c1c8f3165d3e06266878c9eff18945bd4f7d899a18827bdc20f17fd3de62fe80b50c693dde26386209eeb0d3420d837112a202bc7b9c98f02c13dc61a68f3706e2032c0b04f6f8bee032c3084f6d8e2618ca7b5c35b12893da6592888d16413d9e4d68be89ecb1d5c3aa89469ec71c0c75a4f618c1233147afc5f50bee251a7aec20905953d6e4a581b5131a05827acc8f117193d5e2098e709eab05841fb4f538136027c1454f5182a21a6a7a7c4b50f9218344738c409e9b12444764f4b882205441fb44ab8bea12ac3064f4991f22e2a7a3c60d1e8b12943c54f4388363cdc1a68c5308a6104c4dd847f07ee0fd46b08371065a0a0c0fa80cb11fe058454789b1931a263c4a589b11e7e0ad27a0c4b50ef5311e0b08c4705693b6635b860712ba3b644764f3f8bea3cf63af88ec9e770afc4134eb58be218d24ddc41303b612022a1cf37069a114c2098eb508fe0fdc1fa8d6106e2020405781f502c226344c7899d129626ec4a8821f095e0ce435b8543108a173c2c24f398be223b279bc34d083a3cd606983709d6b0d34229841307ee0fd41b8847f015e05841818eb49e67005c009803e9e63205c2bb881c9e5f21647954f2d90ca1e2a795c7d50f0d3ca642285cf11853c961a6845308263c92793c2190ef53b861a6845308263b82792c37107ee11fc7388481015e060c19680d712f225b2791c5b71bc13c861248d4c9d6f1a942f988ed0c1a1d543ab87530d0e1a1439984b702ba167475b4f1f87823a5278ec6ad1d713bbe3eb87e9173e22345d146098d761adc4a4441b869a3bba195c37311ce18243bb42e9893232e43b085450a92203c4a3894512ba2fa420d821506560ba278dc5f50bee251278cc6b71df53c5e3e48c409e2b3c1c4768f138c02252a788c85300ca2812787c2b5136225ea786cac3150a257a785c2191a953c263e88b609a971ddc6a583729dff3bfc3c34f078ebe3c162ff88ec9e07104c1b84f018c9e188277fc20d19a53bf63538efb8b961cca77cc20d0f193bde1e089029deb1e243c282fb04693bce5868ee317813bc619b847e9ddf106c776c21506dd274e4e989ca94b30cdc52c4eeb866e2322774cbbb0ba22d92773c9db12b93b062f88ec111d93b963f487869dc70cdc1dc847e9dc30dc41fb8e710902060c05781af02c2035c76fc97913193b763ac88ec9db734e459e4ed9934625143af82b49daf03a43154ed588c611844af4ec581ae25344bd4331842e105419882ab1d893b4e0ae8bfe9da325e44b04ecf8142027439c4ab99572005c009801513d93b063198ec10e653b3625d800b13a13b0624b859f0c221834065850f0af23b02765c34d11d93b2675a815e9d8f252c4c64ec5907a0ba2761c7510eae3afa760c4bb1396274c4a2875d09e53af63ab87550ea200e43068d29096a032c75e4ebf8072168c75ec4f30016276275dc6b71d7312dc3064eb78a9e252c4ef4eb593162fa2759c3c7077a2bd21daceb3076a0f045884eb395ea0eac57b4a678826299a758ceb1171e1c2c5c04eb18dfa1c0c5bf4eaf86a60e42756cba50d522e622d8c5b10b7614f2755c2c9190d3aa62e785c912bd14b6296853111c93a9e08086389d4b3a9457b83cb15b53a961db83b515ad3a8e59d8839166d3a8643d80751d3f133c3c54e9d863e0c8c1054e9b8592396c4134e999cb6209274bc0950b6e20b452d82ca9d2b1f1c4834e938b7616dc2514e91839e048a747c1e10e6d) (ReplayFast.packedGroup 6 0xfdc7cb81609e2b297450d8a9b083e0d346c4900507ea0fdc35786c10d8625444b2898f133e3e8c81083b51d6a3e3a52eca1b15361cb480f8b0d1e2a2972811c3bb01ad40560fa82d70569297657e8a5d14362a6c20f834d1b12248480283f507ee1a8c0c4884910863e6c4a8896512c219fc0ae897b133e23b4100821f129631141ba8497018e40546f2812b0c722bfa80fca1b15361cb480f502197c20dbc0fa82d7043d407e20f834d1b12248480283f507ee2124421818912a225947cd897b133e19fc4768201043e0dbc1ba83c32029138e27186329fbf1efc58241f783ee087a107c289041e09da78ac41f069a362449090050cf60fdc42481891f3529ee4469012841f3f7c20f834d0e5a2a2c5248acb08a636244908fb507ea0fdc1dc81890b0625945018961083e0d3453d8c4506e2214410780af1022252c78a8f3f1f3519ee20f834d0cf6362280ac15d02ae035a144c277051240544998b0ea03b0eec65e501b8be22bf280cc527093a134a80bc6cb0c4936ae3e18daaa02b0a2413b89331fbe2f0a7ddc4a10b6a140a6d5c2191b550a261448fbaa027028404f88c898b721d462d4f539ea6086455f50118dbe1892807c039006a18da806c5d3201701944f750098d1a1a140ae81570d5a2ffa7ffcc0712b93fe625b88451e4d3f063a98ef790621dca754c7d11b790a261dc8ea908a629fc1444ef38dbe3df2754cef717812986068861292d7196c3658f7c8513104c779427785d22c741448ff91ffe106458e8af518c6248435186b90d5220bc58b8b1b04ee2c5413f8ad90cca188431280df01d225ac53088ef16423aa47d7c4e70f2e239c3194a61954228843d487c9163e1e1c26384cf141608a403a496b95b21a8c332862501d2037c3108aa1144222144778b21112e2c8c5f38a0b104e209415f896a84ff0f147d7427798c61ae458b86bd0d461064490900708a62a7c50f8fc10cc22c7c310884f094a252413f88ef16421ec43a88fa10f3209d413b847e84ff114c54f8a6111de2c8444f88a11f422fa40ed848104fe120a803c6bf0846248a802c4212007212c4904d6598f2210c6b28c3ea0032104490428985d22ca47fc893105122c927ffc7031d5323c458c428995ea2c7475482889a571a8c6954ea9875a25f64798b108513114c57a8337153e298450f847f090a105c20a81db05121f3c2e88d1d119220bc4428895111222344498b2316422fa4413894914ae211458f87d70f0d0a262298af5066e12140ed847f082a105c7fe8a9f14c2287c58a897d200223242e78ea91292255c0198289048e3ffa800c7b71fff23bc590497d953e298450f8af5112a224c4be8be91d6e2c7c4a487c3108a232a7fec3c51ff707842424ff985d22c9c75982e912062c9a7fbc75d04861e624bec885111222345918b2110c21f644be88269feb18847f9c49f0b12134a7f8c69b1f9218a27d5c4531f553fbe15a83f49fdb1a8c3124fe989ce146a729ce531fd13fae2e7858111853fa63c58787119e1fac5f384d09f3f17cc3064f9189be3d627bac1df03261cd26ffc4cd183f192c3104a4b841a307a2a1c64f0c49106e36a862485d30ba42a18a3915762c0c6ff8ba708a6106c5258b70932f265c0f14a4b8772107c1a68f371b120fdc24086af0d8206bc7ba441b8c060ee4229841f157628e41a68a67173a0dc4622841b1f3e031c106820f0cf2292a770c98f1366300c415855d1fca08341ba80cb0c0e0584476807d19030804640467b8cf60fda6ffcb0307d624c420983b91bfd150e2a18f911dc23f9c57e4ee19f22150c1748fa50c063b827e7c5890d3d3e462a182e91f9e114c7c88fe78d7236227c8cfa516de0ee47278f911f053f963c3878b0fde13427ecc8f315453f3e7e785429faf227c27287969f9f180c7d28fd69eb317ec3194eb781423aa24d8c8ef11e62ce22a1c2e913622c3c7e78afd1fb2104c2298a5d14362a6c1a683f5054a150c58085f30d4a1a1465c8541161220ac4308eb71609150e52e8a1b153619e47ac85429fc7052c0a6819f03d5150e1a6841308a60fd46b089bb05ae150a7ecc70311e22bfa7e7c60313620ba452e8a1b143a3f3c5808ed9069a104c22983f702ba055c1fa83a51a9a35841b8830903f20b5c7ec4fcf8c0619e4770cee11eb30e9476cc8f315ed26c61748fcf13622df476c87031eb13b661dc8453082629445698a93069a299c20d8f371ac20dc41fb83f508fe083c057832d1db23b047ac4fe189b63dc62f88632936324c44d88fdf069a2de45cb8a8b14922b2c37e85f30d4a114c2098a67175a0fd465c8685054a2eec2a08861105526c633c8fdf069a2de45458a4908a6104c1dc89bb08fe0dc46b083f707ea106c19680af041e26c47b84fdd91e22e227e7c34d0c063f3c7ee8a9314a22e6c2298413077235841b8841b07ea0fdc50e847f041e055c0ae832d1fb13f7630182e9126228747ee8fdf88a63b8e2098ee29fbb0d345cb8a8b1492114c20983b9090211fc1b88d6107ee0fd420d81df065a02bc1078fd981ae25d44d189451e0e0ad27e7c6790c063f5a7e0c6611ef93d1e2da85689e873f3c34b42e985d2246c49e4eff90b21e12174c2e9174e2c0c5d283c112021ea43e387cd173a2e8c4358efe85d33ee458683b905d13c963c58f0f94ae20aa4beca570f0d0ba64be8fb916f6)) (q (ReplayFast.packedGroup 6 0xf7450489fb066e24cc7fe8a14a1bf0f3c11b50dd91ee28aa86dc7030e652ff625b84af17f9291e45187a68b4f18dc2d38634842330fc5238210a1b3085c108c21117fd424e2f886130432435c257837306ee23a41a890930eea252c1738960a1af084c1a78372825f034409750d5915e422a869c84f08562482867c1c7023d04be3e4812ea19724c451450c5884a086c1bb50b589ce17e437c8632a15f03fc857445182b611440de50af8e1a3ad2855cd65003d290e1358323219500b62fc802c825f086485788e9188100be11f829e805b1c2c31a402b83c204ba008c1db12bd0036017800c801f116c22e895e801b0044006800f142600ac01688f7148528fe2fc86f90c6900b60168d19147d429e2f88636a13b1a5c527c5bf104900b6016802f149d41b64438d34945f0f4c1c2402f91e600aa016c011001e003401689fb215624041d183c1213900b6007800d002200b46548a0a805b00ac016802f14430f3c1c2430d861a2882512c1fb03e60dba510c30508fd28661ab85f711d927de39d85a10ba91c9e0568bfe805700340078011005628845128a1906a627dc8538a29005a00bc3938387145e360a393c00d001e00440158a21144a28641a989f7214e28a4016802f070e1044393801f20da2482393c727126e293a853c02d005e422621c8386947704041cb4a1994762862393c727120528ee22c8a2494332864393c02b14420e8c3934a198022003c0069089144a0e440158a21005a0044007800d005e0e141ee90c513f501b63578922806317cc35786108057289422c90d3144a0d2c8538031143228ec8678459074a01b4016802b072603dc0a281d5216a07aa867d0cf038600c450c802b005a073486a50cfa14e433c0188a1900da00b4015800d03d6049486ac147028a28ee48c8a3aa1a72894853803114320d2c1d2806d005a00ac1c980f721a6051a776c4251dd933ae2128ceb06dd434e0ea81eb038642d60df8a25074a0044007800d090242dc20890b4a1a3193c31350cf801a003c0088a25074a23c484450cd858e103a85fc99d043d429e006800f002242fc5148429006228648538a330ca628941a583a5005a00ac22c839301ee051c0ea8480a1970c6c41350c9934e0952863c32508e5429e008800f001a00c450c8a3b0c5a19ac85383e113f6289485f90c31451431612488ef1485430e214845906960e941b7839104ea42f2860c6af197d42fe4998a3aa17b10a423f50bb86960e9422b810907253dee10a8f7aa173109c79a4a3b8022003c0068a3aa16f0e942278cd6a16b10244fb50a7805a00ac006814b029e376e0e081249477284c73a8a2480630044007800d0062324c5094031944a11640184a2f9bb628ea018c00d001e00445178a29085200c451d81e1144a0e942404a2f801a00440078a2f11e228ca517c03114762894008800f001a28bc51b90a713da32f62fc86f91a7128be512810103c20e94068812e806324cc512834b074a0044007800d145210a4018865d145d00c6006800f002228a401886a3197d00c62148a2506960e94018802d0c5628be65e8a2ea16711641c950b1926628a2720c2491c8142be10c8372a15b226c4b450ab806200bc3d48788a15302bc0af5003885e400a233c46701fa0e4a853c031005a1b5431450a582a210224e3c951138d428e3a888eca1431b0448f509f891a153284ec727144126ee22889baa13717cc3085099890a063423f50978af215ec6995095a12612040c7818b1a51424e0ca81911a5142461098f5e86230cbc18888c489c71c4c271508f88322482846c6f91a9d41b6018802f20d9422e16388269bb70044007800d0d461ae46ed8a368ed3247c47687690c1942264818a12a10f07440e5840aa10b03dc0ea8144a1073c6c4cc821ca103053c0a5811703d541fe3aa8757128941f619b907b911a231283cc33714c541de2738d76a0eb17c469c5073829e052c0e081eaa0e3216c412506f896e12bc5ff506d905e210c3c58a3ea0d716dc34f5069838a07aa833c3cb12052496427842b1249419632486249b4f086c6d3506390ca218c03a5061820e252a82fc3df20bb03ac1c1505b89ce33a282cc4ed09de2faa82bc43f088201d282ac16f0d3d414e2f3853ca0a31274285504f833a1032826c2f10819412e20482ef081d41260df874ea08f0c240fc82b29cab1024206831d1ca941161188786a08710a41dc8219207941063e18e80a07f248448f842d085615ec806503d8eea40ee474836ea07315cc25c5037846221944318381070a069403a5035957a00540098a1497fb084c5fe5033885e40c64278920a05f1d5c1a788ec9acb22343d58751108630fc3b98c5718f2359448f892120260b8c0f9857f032a25944cf8bf3043940b64788acea0571924310411d838e04720ddc1bb17d140a61c9830d0729409e2fd84df0c6d4096064835106e1319e31286270352319a810c7f3203f013429d4c098eb230227cbc77f0f0216627c7c4c9183d3c5600a801700793b86267861a94bb1c2c5c1467b8be61a1a144c2770512083c585845314ba19ec586860314362a6c20f834d1b12248480283f507ee1abc36086c3105e210c41982a5160225444b28b051dc22c2233dca5d1e2a286c54d841f069a362449090050cf61b04361895112ca263c4cf8903076a23e457f871511fe) (ReplayFast.packedGroup 6 0x21404384730ec6292a6b6c90f0c41292e04280870112046455e882f1c562ae452589210822106470f8aa89aaf22144518ac51a771d443d88d50949734ec4868a4a9a7731fc08c85650d2e23c47434a4b82322af44f18a7314de2ac447880c71a422ad2289caa5014e028c0438513159a364c56887f714962a841ee82a11a5e23bc1384a4b88b2292a697c0a701460a8c10282a0999b12842824a4b98fe029c05183a5069643f46668d2f047e2ac455a829d14963792697c0a701460e941a590fd182e08fc54c83e10541333605380a3074a0d2c87e823f053a0a8410683e11aa62a62289caa502322af405480a70146144c6668ad111e223bc55a8ac50e061eac7d78dc718f22ab426d823f0ff614f448982a08a27223456288ef21ca2b4227ec271053104662898ad502322ac427e8aad1a762b4449b8dbf159a2b046b28d2e990b363c54c44fd814a13f40548119156234ec568865d0e9e1bdc49b8acd190a355c55a88ef158a37547d74d579a76355a667c34b06e132166428ac91a762b4449b8cce9a7704645588d3b22862ad46b689029a7704648b74c8582322ac4706893715a232141e491511a7532164428e0d126e2b4448080a9014e1ea43e28c84a2af17e43858cc09c1b2b34289888d1a5e24ea548c4c7152136662738e0c89fb046455886cb09f9305621683d98d86248a08ccc15023219a455683d915a2455c6cc88fe82330f645689143156a046448143d9982a144c56a86030cd60f641ef914d91e223cc8a643d9810e02140448fa900ce0f641f08aa521862a72033c0a50146019c0a7814d017e03ca6c3c5f1014a028c1ef8d870299455e60a890311fe2f5c1e387a9154a098454e5057865e415a6dbc685123e150441788249b4723cc2394c159b4617c454c851315aa180c043808500ce022460a86af157245b45688937159a455c552847322ee2a846db841108322aa4204817701e23bc648683829b6f11641d78921105e210c5608db7208a3bc454e4db79b6e1fbc5565177875e0d2c8b95157a2da45164798ad09b3703fc38a86349a4f08ac1c34c159532305456689371b35305660a8aad1a4e1ea447f8ad10fde1f8c56091571589349e6d185f1153202a40518d2715a231fc333914517f214f2693c90311fe349c3d98ac4982b368c2f8851315aa357c60a8ad1158232946dbcc7f122a1f5c8a28db6994b32943065175841a30fa8b9c459182d45c62b28696a2df2ac432f916d9a4a2a628b5c5410d2d350e6548fa882330ec46a183c9023145a6170847e917720bc45d892d082211fa8b3c1770819459641c8774a2c725e406a4d49814a028c1d1814502223522805d00b0ba945864f485d4a2bf210c3b9515d8d7218328a0c6f70df245028adc6af123d45662088376a2af24cc6b28ad499771f0465d515582ee1a7a8a9c0c70269454632f8a98a29f17e4476514d814a028c042914684c3029c051826107aa0a82628c7d918a1452e367893aa2930d541208d4c86bb25341ae5147829e053405f8124994b1294652891ea287450c56288f71b25451605480a50dee1c0c3a78abca28718b447f878f0152028c04487a90f7244f455651418d2e2ae289fc0eb0c4944f629e90510a7d44ee4d48252a273218c26288250b7a128a89bc419165544d621c8406a26720c440a5131834e32cc00d80f0a25f0b244155127870a0e040d29126a25b0e04895c435086e01d2894c38507021e1c3c481a50b2a449e17e80749817207c17d8c0b190d448e89186970d36158c0ba910f224b0b1c2038325104d448e89082c722461a542b1840903a2443a891c8250d3e16fc0ba910ea243103434a882aa23f247c49188490846257288ec409081e06a41778074a2370f741ef804ea2330d445ff46718ce2013c29c4cbb906232ea88bc64d0c4144562cb81a900e93c4e2ff8f129d931a3434281b703123b22889c6290f060e1a888d03b0eed34464268d10831b3bec39987350b8a06344af510f954a00540098017145544363a9883d0556206a885c6cb20c9442601480270ef5441e50c8355129544160328a0510a1440e07280ed02f541ae835869a9387153c4e1898ea2032a6400a80170026282287fc34b214543f61a583a5072143ee2e786b721b543e60ef86bb0e6943de0d280eea0af0cd44af4f5989163d62006c00d20ad3c560068f1498b7003462d5063801a418a81bc00d206d319e0068c669e6700347994ea1801a3a8274dc00d1d353aae0068eaa811b00340464e79801a39e274cc00d1d311ca6006872881170034045403d801a00f2047c00d011d00fe006803e808300340204df9801a37e243dc00d10f51b9600686e4990f00346434e5b801a396a6fac00d1be931d60068c74981f00346074c37801a30da608c00d182101d60068074981b00346064bf7801a2fda7b0c0d103c2435c86281351ec2255c02450f58b2a134a879c66301dd43c63318146a1df16242b350ed85ea0d12875c329053943a60cd8178a1cf0bb416545a1833a05ea0ddc5a10375438600689e317ee11048708a1310c2216c00f90e717c227fa873c3a307920e0c0738a08a1cb0ec45f050e387060e1c1ee8236a1c3003401f88f31456278c5fb844110b6007c4348861105e023401d834508b243841c08237054224cc3d487e50ff628545038a0d111a347a870c01f07be)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab63d88fb2954b1d4c65d41bb814206ea550c64920212a76246903895330b6c64045af86363d72130c5b51999047610390e68233030c08e40a98a7616bc29f40a780ce00540098017140d029606190ce8147037c062408980ce31da043c0151e6501a65be8f631719019e05480a7155a01a456080670fde1fcc3f587d915a23acc5668be31589021611a878a80cf0224043808501523ea403380a3077a4512051c90315a223cc033cd91154a098456a80a9014e2ab40348ac11b7e24c456680a3041a1e1c0528a990cda019c1f08a9d066e23bc56287b7154102960348ac1154a029c5568dbf1562046455e88f1190a2ad2051c089010e02140548fa900d22b040538aad1b7e2ac41a583a5014a028c1b98d53018e2a64336814701ee42ca130c089010e02140548fa900d22b041308429105e1e1c1068cf71ae62a9267bc089010e02140548fa911e632a45684cc9841a12943c64c7f899a18a2054cd4912062b44478890315a223bc47980691582029c5568dbf156231fc67b80a901462ad46c3853d0cda332454c4cf7814e2ab40348ac10f521fbc6e24cc980d22b040538aad1b7e2ac45528119157a32160808f6295931ea43c24aa1905e359c69b88c48cab00641158df4814f3b545688cf71daa2b446e68d7d00d22b043f48787041a350c56a8087010a02240538fa9085235ca053cd8f1562321476a8ad119922a746e68d7d1542029c054806915821fa4472888515921294306865511ce35445624d8f9daa2b446648a9d075a046455e8d8f153207840228f88990b3b545688cc9153a0eb422c8119157a350c56a8261123a1ae42408ab103c23212550cdcd1afa01a45608ed515a21fa43c3820d1a862b541309077123a45045528aa11ae70e946b951419daa451283bced515a2350c56a8cbf15432a846648a9d0f7a2b1432ac6551dab350c47e81191279350e6e6893115a223fc0348ac11b9a24c45688d7d010e021404487a90fa22a748228d429b9b04644a088ef159a2b143da8ac90232250455e85d1094a3fa46e64cef83b633ba743d0071da936ee37e86a90e652b260348ac11d0e1e146be8acd1b76373483b8ac511de046455e806915823a1c3c28d7d159a17446b38ac9105e2b443e58889118541de743806915821e146be8d67159a2b24833c7b520ed3a1e0348ac10f5234fc56887e90fe21f5c5668a9d158a046455e85d1111a3baa6b3c069158220bc4308d669ba31c0c31c4d9391d235326c2c01901dd35f60348ac1105e21ac6b3c26115a935261d180691582029c0518d4915a20f1c54e82311d0d35266648a9d075a33da697c0f71ec509861308ab10232342455e4cdd883e0dc24f1c41920f109860348ac113c62b446be8dd11532021c3f88261014e028c66e82a11a5e23cc1384cdd8112021c0428cc91f520f5c552842908b230f2664c06915821fc405380a319b9278e4f18089010e02146c28d9293c701a45608d671afa332411289e301be35244814cc9999235f405380a31d0f34fc1514dcf81d636e61ed83849b0b01a45608261158a36e46c288fe9b7301a45608d7d046236e430e8cc9070936e60348ac11afa08c469f87889acf09845628db91ace23fa6dcc0691582131c1308d7d1d0e1fcc3c48dcf0cc62a646498db89d0f09845628e03155933761188cdc98a3107c4904261823231446be806915821f6c05380a3010e021404488f5156a23bc56891430cea09845528cc9054608c473a8fa89ba319941f0914c98a335f40348ac1010e02140448dbf18a2133456886631b5a364e6c98a989afb2a746e88e8715a21f445568d7d0cc6419c54c503188b243f26e8cdd11d0f046455e8069158236fc5568e87153223bc56288f1156a23cc38184e71d4e2a927c4cc7f026a04cc06381011bca2ad274ac0c70c493a1e04380850112363c5f98fa89c93081c11b49c7887224b2219c9c70865313662685369c7b03ac3144e0d8592209a704c3db0cc603ac7344dd5808e032c71e4d9399263ea26c3cab50be2136c08c8abd010e02140448ab50a1618cc25091409af339243064d1d8eae07cc3ba4cfb99e2094a04cc421206101a603488f315a2026468c8ac4980b0b8417384868e77160c2be873a85bf0b7c19c4aa98e0e3e2252ac9570065292e3a88798942308f4105465591de2b42289c8390ea6340c3ba8411041a0e0204cc8f700d32a942898a9d075a01a474a8ad080d7211c4ae406980d224c45668513153a0cdc035876300d2301455283ad08b211fc208892d105e381a035c069154a144c54e83ad1d2a2b4404c8ac512622b343e1806a8133223467d406b80d2046455e8aa50a262a741d68e9515a21d8c602845914aa02645088931159a0cdc449889511763ff484c848508fe375c68e8a9903b6173c3978eb7155a25a417184250caa19b44e58e091542361c55a4069954a144c54e81190152029c56a80691496210c41c8acd00d62b22525c06915aa144c54e8087010a11cc5258ac90ea6355c5668d791242205c2088419054a101c5544d79823202a40538885112e239456287dd1279355e4448e069497046455e8aa515aa144c54e83ad08b2292c56687c3066e247c6eb87310909292e08c8aa50a262a7403480a9014e01ae6ab88e5121224f2034cad5154a144c54e83ad0ec601a403588811af2144c4178bf31542) (ReplayFast.packedGroup 6 0x15548ec52598d3a1004496525796422c9c92ace0316293f1e1de8fc6a4a70d2c76e50e5964e2c4459290e5163d494621e8074a49f163c268524d923622e449d524b82de0694206524997da0e42923c473081142ae85589fea48b165c412524380ea157474c5241904e217472d9187a256461a0e3c1cd038e103a91fc32108e548f60e380c3024948ee5dc86af172548e63f58c829d7f31047b786171d7e183291bd06b1bc21a7a91acd330c1a17cc5bf50d984464362919c3bd120148c63f691b8a44b196c912522f8fb6089461a522d8c9e44fa915c64f244e03ac31285931bf20034914c22d07113b4e0ab8ed2a44f03ac86852258fb2466a911c95d1312057a910c6a51989487e20f8e4481df189c53b80eea43b09741d0521b8e7e1cf431052199eae2baa90bc565104948562148480a4270f540288146a42326744b0520f8aca467a906d0e7080d482e0d081e8a413005c00980151465481e3e68b069ea3318c1fb86a31ea148162cb8074868b0a8414f82f30689480e03a9201899e18821e5c3cb120d47fe32f91a70c4947f611991270f151d2e028814b028a1d2c33751978e36465a8fdc8a723f30cfc472517383e60c2416b9172a15b227485651f781ce0e0a8fac439138e0e0c0738c74a3e71ae449189030e0611e623c8734a3e31abc34551ef812a024c03a817b0ac647b41a3887905fd47b646f88d705fd47ae47c8b36a3d31a6c34b816f0aba01d28b9c25522e6087a211c4590eb6108a8f3c8ed0eb6367272cc43b1cb11c9e1e483b115b5108e21483a506960e441c98cbf17e633ac1b88a250326160c393442187fa0fe41ac835b084610845ff51e5844a1e228f1c9371711478619b8ffca3bf088c1c042c5858a0052133c26704b220128eecc5b1259476e20681c902f5476649691d7887a475621d8074a3a715144af4e9f98b63a7a6b5c3811ad60e1a8e8c3c715fd473e273870b16b947365908b75160e2bac7048b62a2d30b9c8b45149875a45228e5c17b00ea072421d82bd080d472645288a70025471e412882b063e22947cc4c0b98162c143dd8ba898171eb43e38b0680cf019c605511580ce445288dc06722354476033911ca24f019c893512d80ce44b2338c0670ce144a60339128801b019c0064c5b80ce316a831c06720c540de033903698cf019c6334ea180ce3a8274dc0671d353aae0338eaa9d33019c74c401580ce0052009c0670025005e03380169bf3019c6fc487b80ce21ea372c0670dc9321e0338c869cb7019c72d4ddf80ce377a63ac06718e9303e0338c0e986f019c61b404f80ce013a025c067009501d60338074981b019c6064bf780ce2fda2d0c40d080e07242d051c58bea17dc5f651c390b620a28e0c0670dae1b4c03a51bf834241728d9c0eb2365054e4b0815312d945963a99164a04b0eec81251bd85f60e1a7cac067002e3e528ddc94712920d3c56851b980ce08c482287890b2a449a8dbcb3504922e7a8dac3b1120144ae033912aa36741741c282f9236306a422451af8d7237728d6c06717ee209a7ccc067002e3e628d5c067001a21ac7054e5d83a239728d4c6250c52196c26951a780ce1b743708074a34b348c4b051a38da61a7a8d0c7031a71467e4158825063e0b2a4bbc977130546760d38382a337019c2668f7d0f0a1e2453b859705f601d28ccc2490f7a1e6a2b0c01d0ac20b328cbc0670aba01d4368919582d21a6a8c9c2251d393b860e38ee0a32323643a7518f90662c8a8c6c1d12311462e3a98d031072377444e87751a2206541718951129227cc5f487090e221b128c4c1c90d35461e0b7840ca30b1eb45905183912e2c8a8c0c7f91b2145fe0269146a2fb0f2456c43b7876e2c428bdcb2707622c428bcc41900d945ce4c08998a2df10ac19a847ea2db411c4d1895ca1531a2c34281b9215145460e680c4a29b1ae43818d450be234cc6948633123e248c86d84b7032213bc427900a8bd316b42f4514588be0d4c1cc5143821e022a8a0d08f162544e613b8b12a2673594592510785d60d0a87fc0b902bd439e1528816a1b3096c14f50cf85f2101a83bc4e720b3225c63e504180ce15942ae816f02ee01d4605808ca073225c69d4e838ea63a0a804c4e70f5e31f27fccb1306a62c427d9c58b0ad13e2637c87329ebb0e946854f33969a086457c4f15874a0ee457b4f0d80de1bd2776cb5310862d32770c0c302f136ce3e084b51b653b563d787ab16cd356e5928b171642356c58a4ec380ce004c78a4db58ea236d2721ce4316e21abc5c7452b8a5214ac2cc4ebf8bea084c6004ebd8b5a161c2f64e97888e1a8434b819d0b261bd2742c1d51c5900ae06883bb005507b60f581ed033e01340a54e53834a112a6e6c5f121fd372e0338015002e004c5144dc58a7614f42c784d69b7f3d5c5794da7905e209454a4d91809a0a826c7c323010f019c0434d878be23af2107c273041d35f6418904085d30d7c1744d67875e45ca6a4c8091d09350e1d48dca916720f46d348b180ce066403a46ef9162025445946eb8dd601c43774d378be64022691c8e9220d33de3e08d1e999b009c86c4bfd804e2ff265dc03920b10a261af82889903216472945538aa644e263bca411e192b563a9913295a30ee47764acd90da3b82562c7c31ff12b062498ebe957b12647614ab58b7e3a5a558c7591a45)) (q (ReplayFast.packedGroup 6 0x4abc97252a18f521cfc3f0820d254208e297fc71711e224f297ec8f32547129495152fb9bc2127c0474d5988da02546ac4f339e662c4a97cc7732555460e8c18b20a0ef2e2c83b8bb6a5ef2d0497acb29171a350c57952f389ce31f2978c0c3231a11c4976846d012a356439f92efa46e37d480b52ed812a378434b4503893a140a975cbbf112e2ee296ec91512792f865a68b5517c22d4a400c3db0705030e061844725ba200296dcd451715200614a88011212111c96284a50f524b6c34b926b002e004c7ca8a0f19eb27fc67a801ea5b712943d492db24d6005c0098f9509aa1fe497283c71f314b6e2238696a593092460448018186111c9628295063a0c5c234869f0d2e05dc200816f011a24b440052af877a0e9459f51b59202338c59f4801894a1ea440084bd00ea0bfc10691b51dee1f8c3fd92daa36b1fd43ef92c890031ea497392eb1dee23bc3d48801236a4abc9444ef79dee23fc7e252eb8e2e23d48f752e78f52242449e87170e7e1d0c97292e725d31f8496552e7874601448a38e32a5cb240474140c3888e4b1406184709513005c0098a8909ad49ae38c88ff16f62ebc5de8bc5235e2e92061c46d11e6030a874d0e91259030e048844701861a5c2368095094a1ea493588f71bc63bde47f8baf177a3bdc5e052a583363b82935c9351ab323e439540c3888e0a5434f8697018635626fac0c1258135666ac846c823f2dec5e28b8b0be249aa061c091254a14cc29884a50fbe1fe43fa87a9253a4a7c49e92c90e2e1d0c10689010746030c0a68a6f018237d2061c0c3023e4b040a751ef9bc649bc54a91eea5a32a5449052c39aca2f02952c4d509b2006c544528f8a5e163c26c452780e201cc224439d8a4e127426a4295873a463400a92c3251e4b4c14a528f8f0235f214ac909052946d66f187a9236a1fdc9378a950ee62484933c429163d46d694392a525ad369e11382fe852b4b0c91b8401125a0e748c6801508d20a543d484a5253a369c8da8b409b4f12949474295a5860e7414a918d002a48dc200892d02de11a418e84a50f5235f41068da709921f7c3f3807524ce497495392d09b4f4b0c1ce8295231a00546be9237080224b46f0869708d20c9400e84a509a601cc6d3893d0e7e4b926d3c807044649748728da717e54b9610687a90fc208f4950c62501d64b949508bc4a5cb4b84968cbaf22ca2ef2961c39d231a0054961878125a14b7e5da8b0b167a2bbc7208b888c7b18f428152c3a5a64b0a966c71712794b0e048829500324b0c2988625258248da961c39d1bc2007496684d2a4b72a5492d8bb0852b0e7400e92c3052a1e046be801502ea074434c8de10aba0b2426888270fb21fac45a4d7d86422846161820a852b4b0c1ce801d094a1ea426b844709aa01c4039912f0a6214cc34b81d1002a022416184691afa0a543fd87f525b6271c50852db9bc64b5c3b98a9524b72efc4188bc2852b074400a84690586022437b912f00321ea496d89c701e6082c11e82950ff24b7c092814b24b64b845c592e3967e41d457852e18e4e240296fc71712814b7649684010d3d4b6e89792d98f524b2a6bec7a90fbe1f8c3f388ff17822ebc5868d7d17794b5e5828ba91756370459b5271a4e22ed2967cb77165e2dcc5bc8b7515fa222469d52c3873a4b3c3c092c31bc24b4c00a81d125a6462400a52d596aa324c56e52d3864a0c7441352c3a5864b4c0e892d0a5a71a640b492d1802a022418e820aa59f007426b8447259b01c496152cb91fe4a72964c7a925354b1e57b91e115b54b0e96192c583a2072434c52c3803205e434f52c1833205e295fc7a90fe209dc5a18b47169e4aa45a852b9a5722c9295ec5310c494aee1a68c8ea5732c8458c8b2320ce2c521cec39d256f02540498470a56b052c0a6819f01e54ace3ac8798a4332e7c5a7921916414ac65bc85f1171149de5bb875916e946de8db8b02a4bf2d1c2f88b44a4b323fc5de51ef8ee6247c3eed25f16e50e7604a925920d610143ee87810fda1f541ce47dda4b2007425287a923de1fd43ee84d30b1244bc34b872124ee4abe1068de30eee4aaa93bc7dd0fee025493b52ada5564a966f192a4a5572eac5c18ba916c24aa62738ab0a54b1ddc6a48b2304322c228f7d06b080247bc2db92a4a54f0ed448052a5925a1ea4252912f254723fc741cbbd175e3a0c5e252a19d4a24028f7d25920d61004496816f080a007400c84a50f521a5c2aa856309a601d43ef87f923de089c94fd299253b2ef45d78d4917894a6e6f192949f173e2c5de52999d66241a94bcbbd1a2e2eda94ac777252723fc5d7529191fe2eda947c8ff177a35245d7528d87ba477a93ecb6b24fa2f0a945cb831752419c5b0528987ba0e0282ccbb517762eb45c4927920b149664849258a50f2ec45dc8b0f1ad22ca2942cb8d0e062e9a931d26317054a0e5cf870317094a065c48703174549fe2738b86a4fb2e345df9067177149ee5da8d17177549e65da84e716cd49de34f840524eb23cc939c26f041549c66be8bb2a4df2f0c5df8ef71761378e6f18bab0eb22ea2936cd65163d0e76105839d04dd49ae5bd915d174949a65c587031749499e11392658f46082a92cd26124b224ea931c7031739498638c8940a4bf1ae45ce525d97862f145df8cf51761496e5b98b7716f233d45bd5259a4b2) (ReplayFast.packedGroup 6 0x4b4c5f384050d420744468439f81860e7c99f839f127535665d78bbd0ea6356269ecb3707562c7a1cfc0c3266e452c24f8295018634f4607839f26b70b04415439f9a7a0a540618c0f0db61b3c2c984d90ff21f7c299853122961274351932f08761ea49b0935b08e6006c23581eb0f520e6c1cf814d01e20e0c47f8b7b17162c9c6638af0a6c311a447f8baf177a2c345db9039167d34f6061859309b21f7c14a914b093e12943d48d3d0d42101460192caa4d7170400b4d3da296030c0e88d3d25a62f9c45280169a7b07443d4926b1a7a005a9afc7ed0ff2134a9aec473265f074499741198232191a8a5c0c3266e452a9adc8f908e607340e88646a6b32ef45e08d971789452e061914b19614d4e96982c1104e20ac2b188b4a6a3023c45a534d880a1a829a2cbbd161a2edc5e092c9167d4c9e59d8833167941b665f934c945f2ef45868bb7178220cc836429581860a549698a2f268939065958af916262d3c5a38e4115b928be00e8a2f156a074400b514b99661fac8a59326a6631a3c41285bf11694c9e65987eb128136265aa8d89164d28be00d8565264d0a560619331052a23c439e81d10e5623cc23a4295852a28bc260935126a64d5e3d4931ca6a70a54517933103a2030c3c08721002e0c7418b9353181e24ac17f535591fe2da45e08d4f17494d4e9669330a6a323dc23653418da201d2517d33103a2030c14a878126821b2c266861f26a21f5c478872b257e28bc23a535181864cdc9a0534f96fa17c45c6533181864cc49a2534d964a365c591534b870e0e041e880f0a6932dec6998b8aa68f069c0d48386a68b030c9a086cb0daa4d1449f4475812611d29a2c0c326820a543f49336a6872d1c0808adca6830a543c080c30b2632cc7f287eb12764cfe3678940a65b082c0465329968a0a2458b52ed87a20e12468c5bf002d0a5646880c3052a1a3c9769328852b030c14a932d0d961b5449f86d50d961fd449e533d839a072499dc0c501154ce66318b4c852b164c26c8ff309a61b5c350801b0529234646888f308d9234606188d1266f1b54365893c88eb025423a53358c8e3b8435053318036127c993532f812607246f086a09ab32ebc5e2915f1781234606184471962006c468932f0d42074423881d10d9e3562997c0c30b26136465886a3094a1ea499781d1266a005c998926aa66b1a8c3d48d3d26631fd43f1926f9bc63f3c9375271960e49c45d44d3d812a07449668d3ca65f030c996ccb1088e006c993c8d10d413f3e92d891e9ac723fc5e248d1833a0a560e4817881871ea414a80c3265a3f3c3c092d31ac6131c8c688d12646023c484932a91a34b4c60c91e90d36023c1608401104e0bfc46887a1116946262c4882a9ac7030c7e792d3265a0a543d4918903a24c8c6b187ef09824c7a6b1d18903a2030c7e792d3052a1ea498788250b7e005c6b1932aa313030c7e792d30f024cb414a87a922e2306434b9189011e15747f29326a60f44ac1c34fcfa65a3f3c997918d265a4cc4983932301860a543d49335097e27fc0478a29266e1fd43f1801f1aca029a99bc08f264d4cd67f9869f080a20aa999cb3d1616430c5925331a31a4cb4061829522e230648f4869705823fcc413808d011e1ea49989326a65f4cb40618295088e4b148aa8697265e20942df80170f521354047931f26631fd43f188b4a65f0c945f3808ca65b463406192d308e14cae009931e9ac71fa46b1532983a211c297ed30f25fa1342993c8ff1f294c9634b869b1fe637d495e5307a5a6030a981cb55164e0d341b852c3975e2f149618bb6a5fb01cc8cf52ed864a2092061d2ed01863f3e4968401087610f47e7807481870a5406192ed0f524bf4263923702ee4c7c3f487d70fe223cc99052fd852a030c3c092ed260e4bf46d19302a64328ac507801f13f64b245035303852a030c3c092ed260e4c0a98fc8ff14254c0e97e930308e54c1e04a831d062e37848aa869f011a10040b784c5260d4c0e98b92fd08d24c0c98f87d90fe61fac26093212647004c2db9154a643284c503801f1d662f8a98fc8f90f5223dc98ec8ff25514c0e3c093170dee4c6c98188f9261e455447b9318a63713141cd912ca63328dc5198a0d1a8a281a98bcc19262b4bec34b53139bea48da90fcb55177a2f145e0921f164d4c1695885f126094c465df8b4117723704587530f8b12127c268530d91fe4c2e5aa8289164d4bc65d18b9f17422cd49648b02a5db4bf40618781089a1ea42368471012a378497692f1125a1a7c208819b02a237d40bc801b11f22424395839b0e7e0e1420d8df709a21fcc94c930996aa2c9c1a683f6a5e34bf423880951bc20a5418b831d08da030c3c092f1098e133c046930b07361a7c1c2816d26114c2e07280e326131114983c2ff00e94bc697e8471012a378423680c30f021ea447988f711f20e6c34f8df5070a4bc2982c833170d4bc647f92f0a6071fac49d530181c20312976d2fd25da11c2954cbbd16d22e2c9548bb68047008c50b52ffa4be2d1c69c8adca5fb024c6f092c49a8f0d346a352f196f62d545de8b8b176e2c9c1a692e58be23b721f4c14707d14a8611692888187030c9788295246e05dc97d8697080224b40b78405231a12943d492fd08e6025418b808d097e130c03a82ff25fe1cac48487a925964a84403822d21ca))) (q (q (ReplayFast.packedGroup 6 0x3aa49ab53d1878224029e7c65f227d4c4e94888ff16d24b6e96d8b7aa2174c4c88553cb906623129e3c411018e0e1a9c2cb5305122c929bbcb5105122c8a8c7d18f16494d9e5ab8b4b0d722d12754c2cf278e24ec3f687eb0f021ea49e5893d213a3aa4413938926ce1a6c39f8625270a4caa9b3d3771d420aec9b353cd82da1a6a754c8a7239200547cc8f951d5228329e5c2cf278e133c49d893d27931c6c34d88cf25d14f1e167893b0fd64c3c73b53c581d218929e1c0e923fd42762b1909c949f158c52752fd879e0e02952c7170c924a92162d30f09a24bf4412882b063e01c400c82c5012622d29e0c71725494efe8ff83e6a54b1a6c9528646a65b39f434b527f8ac61c6434b4ee9904e363c99688b48a372ecc5b28ee924fe146a9dec3f5036e05829ddc9a327654ee602583e505314ede5c28d3915d54ed646482e111854ece1fd83f706160ad29d8c16900e94ebe5968e0316714eb66298a1ea7472cb459a8b310ba24e8a9d5c3e302894ea62739198a74b2cb46608b38a7472cb47f48b38a7432dd45b68cc116b14dde037816d011a0b2a9b4cecf15754d865aa8b0d264b2edc5298b3ea6072e0435c8b6ca5ab4b5458952ffa4220872824c44f165d2a2619b8b048a5f0d4c59f42cfa7424da41678a891e863fcc298852f12821c6c824869aa347094478fc10719752a269d09369059e1ea454493a525fe24b499284110e7e1c6480b80c7270206942ae8ff300ea003429982f505f20bbc78f87ff235a363c14c83a312024c0a78fd3a126d24bfc4968a89274a4c9439f901727021574006871923464e8c00980151e3d4bfe54493a126d2135c223807100e61a7c9bb8178a5c34b84971cb8b25c62dea90ed2ff165502fe05f803c9d4b23d43954a89a7424da416780c326c24e9438c87171bc21a7c9c08ea509ae2a249d4807100e61ffc770892d11f6110c1e7921c9d4b1cfc75253a989ae135403880730a6214cc3f381791dc2006449688f70e86110c0a393a787ce29ba9d2c2cf12811a7635c8b9e858b05e416285bf0d394e1618f855d2712209c15d9384863f209418f882aa74722bc9c4882705764e1431253a1859e24ea9cfc3ab07862b6a855c0131b96029c00a90aaa73b095c105539b8442082a9ccc09111694e5e15d8826a72b05cc04551a38fce39b49ca8ff309a64dc441291a300e222bc0e59366a72b39b465884d7088e01cc4158f43058a467a9c9c22d07014e4659b8d6516794e3e95790e4a67323fc08f52dd8b723782744c71b0e320052167c2cf25ba4da499c935f0ff201c42c493710d3e3d0c74491c910494ce6167937f0a624b749b4892d119e4ce4264841b001a069422182ef23594e3622c8b2aa717107c1fd5389858a209a96ed2dd26ca24f2977c2bf10554b76977935f0ff2162426a93712702189439f92dca6fb3d0c2ae92e926fa1a6a974c16902e64ba403a53838c8e23ea9bec71b12794ce62238824a5df0b3c9bf853126fa13243129339119e1ea4977871b27064e1e13b929916a94ce6167937f0a624df431293810ac613243d49339114e47247cc8dbd1f294ce64139383058a4e1415d9338a70b01d416580e301194e0e07680e500ea3cec4fd8dbd14254e0634b8a730d3d4dfe7f98803114620929bec4d7088e01c403986970d3e3a249bbc019233d4ce60098f1f9f323e547d48f1f13fd4bbe34d932511620304974cf3b01153fe65c68bb919822daa293cde71ff10ed67f98e76859f0ed449a83b526d24d8429385311d4a135c03984470d3e01c47448019059e1f7c3fc853301861ea4974826d11f6072c3909367119e4ce2974d3691d4a111c34f84d700e23a24060801903963b8447c872b012a09ac1d083a3125a41a420888ff028e2d545d28fab15e13a9691b841b14e7072c6fa4527876a4da49b080c30f523fcc26984d50d3e01c449681511d123b842088df70182106c2938a730fc218fc47d4a7394e60e8c4838b551d07381459f452791ee200c1e78a21051e0e821dac7a926ee24f41da85310fbe1fe4252929d26ca1c6c97793650e361c646f084d70d3e01cc0388e891bea006411b852712020e8c1c48eb2876b24f49b284a50f5213549be92e90f523a0c48083b50cbe3a921dac9011d4a44fc1da537d894a1ea447b92caa6f70ec49578b10a6f32d5c22f8b409bb7053c5398ddb02954dde49e936526c31a5c9b08446a6eb114c5a6537388a62d3a9b8cff309a6164c34b536f88a62d5a9b6c45316a14dae10c8b28a6d31b546585367802605e29b2c6cb19614d8634b9325012637829aacd4924b14ce646f8326a65f4ce44918ddd1be54c6e98d914ba29622344448bb2a63723245da8b67171239445dd514b976a225c5dd439f8e321702061c90901850a563f487f509a5030e06193550d9e25048a5829511a24cbc1cf878101864d54607843b26d6005c260849f0f521fb43ea936108e61c8498d9363a5324aa29aad14b073e131c2608781052a2344997849f0186164c35184a50f524d8c9aa86d100ea4d949b3934911f61b4403a87a90fb64da4239936b863a0c5c17f5369a2564a9a9b3c7170d42101420082ff062e11ca9b2c4c111ee23e498e53558d461bd40b786a10dee4d529b1c39f0f020a548a5849f0186164c49e86d100ea1cf49b0c6a1080a10048f64d5991fe3562468c49f1056) (ReplayFast.packedGroup 6 0x1e8467a88270b12111c34a82c100ea18940d284089413306498f4293847a0b1406182930f423aaa149c23d058a435447b87d90fb601443ea8e6d073a0a4c7df8941087610f41f191e900ea1bdc39f87430e2e1c6c2679323221e48248a38a3720ea2822149c23d058a435447b87db1cda0e7406187a9052633d42c486950812103c1778075034a49340e7933aa49b4c8c7d4910f1b96430c7cc4cf5a2aa5072149c2c50faa3064926423d858a0e743d4941f05261f7c3f08ff309a648dc8aa8073047a4c7c67a892d0806499267ad41f058a0a4c3ef93711fe63d0c3d4839d0fc2455498f84d300e608f413284d58e3224f2149d41f058a030c26a923702ea05dc67a94210fce4dc41498940a81f2224462429384b61c6400a826505860a4ca075421a46e05bc40384c900ea498615e8407087624ea67ac4a519e91356a0f82c5073a129426b84d5088e01cc3f391551e861a5c11e8cf524c2099650882650029507e162839d0f021f6ca109237099e05d40bb816f00ea1e8ca0f9423857a082aa0fc08f283d50863ec87db00a20b1447b87d50f020e7425284d1261e01c48aa869f1e861a5c07986f711ea1e8ca10892d12821cfc3a1840307c6053c1058a09146e28cc83a8a2aa84323d43d4941f26731c6499c541f91ee1ea43d18a11283b4a9c509541b96ca32345d0541984320ee4888428f851e0c9a9b5d36b161d505e1498326a827116459e541188b22ce2a01cbb527f310a47225319a74a2cc28f7c2c9081d0e7616280c3073a47bc2c9861f2382388e8958e23260d47be48482c5138e24f41ce91ef0a620b1430e93190e7e4dc298cc781099e4c1a8f7c2c5138e24f41ce862501ca44fc16289c701861ea48f7931928061f7c3f08ff326e23d0c9fc871911be5042a01c0c3058a0e744e393190c4a47bc07294031fe6201c9b88f430e32504c926ca29249a007aa09c22304b62842a01c62523de039407684a5099244ac03a840705820af467aca0f19ea284a98cc62523de039489f931928063fcc401804b26e23d0c38c9413142628347018a06a827088c00a82c304ae0cfc203837b0531500e312931901ca03b489f87a909921fe48958075080e0af49fcca1314120f2c4fd5319a3de039407687fd099244ac03a8407057a4fca8f7c0e501da1ea43c084cf225a44ac03a83a3080e0af44808a12873b0b1406187a9073a164c6588cb322561e043f7840708120e1c0bb88b1057a4c7a3f1c38702860e021cec2c501864fe48aa89c7094a1ea498c84d709aa4a3c1ce807328061fd43fd87e328264fcc89791eea82b1ae45bb5413a2aa271c99093f3225e378c377839f21560b0c1a4914b24e20c9c11f8798a8074c6426a9403058a271c3ef893aa823005413282c3281f1e84193540d8f422092a05c01504c62842a01c7a9094a0b1406193f9138e455498c940325b150265c28aff170e40e4598540796ea2bf45bb9039165d501622c8b3ea80744bc98f532182ea1c6c34c5319858a030c9fc9155138e1e0498c87e90fae1fc43f78fe500e20b3c49f841122aa271c9ed93fd11e61a7c20187a9280608fc1059320a8071ea49ffd14b27fe49f468b8e4517694ffe5b28bb3170e139c3ce5319858a271c98c87811e5624ea508ca1100294c6616289c7127a0b1406193f927fe45543c087eb27b61a5c37b87190e364c64a00c0150586082c13188faa7ff0b144e3893aa7fb44bc04793fb904a0c7c45a53f98b12111c8958781080e1024983817711620b0415e92faa7ef3d8c5c24dab84ee4ddc9c28b4d15f236ac5894e7b812a39ea9fad3810c494fce046808f011642aa9f8cbb917622f0c5878b4127df223469d53d59aca2d32978d31127aa352496b52c9967a3b8c57b451b8a362ed458390791671146e978851b1562345c964927917114b269d192c90492139c57f53ed95ea354458853eba70248dc6f093e9812637d26c0c31f213a3602162c90905894f9e5d48b0714ce2c8296fd2df16494b265b292c915f54c362278b388d3b1a745ba5303a6062e3234ec69d17710b3e1c3838107be03c2162c2cf058a4c3436a8cb30fd64cfa9f2cafd14a62cba9f0ca0d1abe007a986c2c50d461ea447f910ba2162d52952cb69171649a4660510b98c62f12754c923083232fc5894df3883210a458942d79246247c6f9883318c62d4a162c2cf058a0b5c75442c5858a0b3c754892d261a10443d48d3f16aa442c5d293e1099e48dc0068151164e0d3495253e1977a2edc25287a9261e4f843f68b0d255237049f1c8f9167d4f865db8b6916aa10443d48bc10ba23fa45c5869f02a23a0e47c8e82a2174aa49ed8de1261e024c88552a588a60fda162c2cf1d520b1416bc7d50fb634fc5868bc116aa24b420888f720f22cfa162c2cf1d5224b498684110f524f8413987ed058a133c84e800d0a0a250495288ff151e2d545b48bb717822c9c5c5888d069a114c2738c9526120fd447381510d361bdc39f863b083602d4063837505ae250a9f0c92d261a10443d48805119e39dc4138589054a003494c8b55164e114c9e9c34d07e94c363d487f309961fac006930c9d530b3c3d48ea912761f543f693d327b323fc9ec53df82023ec29eec93d27b71c5c34b53d9977a2c345db93d79b822cfa9e9c8f927a54f565a88bbf17422c2413f8aeca7a70b3c49d87d50fd6)) (q (ReplayFast.packedGroup 6 0x17bc162937f0dde412c0bb869302ea23c428383b50b82023415c8a11080e08fc20893fe876b1bbc28385c1002a029c904914b141a39445074295a66e004401f85930fd223c414a801b0fea1fdc0288ff30d961b548e0861f0dae186406184a50f521a841da92871dc205e40df814711e64bc2943ce23255a4a1a1dad3370fd21fd41da538fa3824dfe99c935aa6fb0ae49355337a66e00fa9b5c041007a191a99cc69320954c4e3f487f509b149ee5858bb5167a092493d40119212004297ccb4315f62d8c5298b2ca5472e9c94acc631695282618d8a08802300fc99c86cf12824c4c01f936b2546164c3d4801109b21f7c3fc88ff177a2edc5d78b0d112e34ec9f14011a62600fc99c8c0f25f24dac94a830105a61b3c95186f70d461ea426087d51a7e29345478acf174a2ef45bd8bb716d21d647eb8f1921f2004439a536b807e4a8c9afc6a3094a1ea49aa5339a67224f29aac8ff26914ce639e803ea5474c4c01f86d525f2131c3d492a2a6274be401f868f063e43a473b8940a5f300fc34885930186447416252e796ae2e345a08b7d25c70d4c79c52cb8cca44fa94bcde325f14a563908723002d43a638c871b002d3a9659a86b9165d3396a0a8ba0823f0bd4203403f921200fc24f811f0d2d30b647f8b55178a2ef45d78839211d0a5e46e874e823f00fc24f801b023e0a5c34f8f4321d1201e5978ce515c11e861e38902852f30b449d4293974a04be35c8c62823f04bc4a0811f018600fc24f82930d3e05bc94a84bd025e24b420191d5138e006c0798f430e321c5c00b87a90dee1ff4403825f138e23dc39f87430f420c9c14b92e2825f00fc14984bd093e1a7c0b7811f252a47544e38f430f524a5c3f08935025e0254752412f82de41a4028801b01e6005c390866f11ee48f40a38e3311fe2ebc5b48b7b161a2c9c0978af0a5272ef45d78bc110624a4a8eac92d0986475294bc03f093e1a7c0b7811f252a271c1d58f430dee12243d48de3052615c425e84c3100609cc9898017060224d43959297149a2a3c5678bbd176e2ebc5b48b7b164e2e9468b8c41116643e41098961134e252c50c8252a52f23e47364293807e127c34f816f0526047a94ac4c50525282618a82fe823f00fc24f83ab0d3e05bc7a184a50f5230b4504811f1ab14a4e5de8e81175d047e06184a50f521e0426387db098a23dc03a926122560e0420383a3057223d400b87191202047a930d2a7164e2f1458690c3167d282661687a91412471e47f92c2941300fc24f83ab185a1bbc34f816f1e86030c3d484c1098e1314402931300ea005c19d828f05720c9c208912b04ba39b45044c2d807e127c1d58f43185a1f7c3ea84a511ee4b9a616c4a50f5230b49654ee984ba0c9a616c7a9098224f438b931c851f0ae414782fe979f240426ac3b1179d0eae7a1909d063e005a11ecbb316ca2e1c8a58c94807f24241d582c5073a030c3d48c2d007e08f426a83ab213a4fec06182c524c230b226ac2c507563ba426a935f0b121a7c20188cf1051135677480c3058a0eac61691c7073a1ea426a51c7a25e1a548f744d5a0ee16248eb90770d2a103c163882309aa4df49914ee987560b141ce80c30f52387c774935f0b124a5a774cc2d07560b141ce80c30f52471a01fd0770b1241dc34a91ef081e0b041638075034a00fc7749322a38f49848aa8f43238e284c9e88a0aa4c31a54204525d834a031283bc69f080620aa774c1cf018930b61d5823d058a030c34b869b23d216242b182c1185a4d7c20382c102ea306417c8ee8985b0e741d582c523d20b0434d81750d2e158c06187a9080e306417c84d51d563a7400a44d5a532284a1d5d25d047a0eac16280c30f5230b4791869f1e8641dc26a87f9125a100c46788df24c24f7400a526184ae0c9a26ad07709aa0e743d4892d094a104494c8b27161a50645d75077858a30b47918f4324ba08f41d584d501861ea493087f92526101c16180150e4223fc5de8b6920ee2eba949d25d24c24d7c039839d058a30b4791940d0d3d498626a839d047a378c25287a9252a4a4c9aa936a985b497416283ab09aa0e7406187a926e24cec3fc82bd080e10ec94c8b27177a2f146168baea4bb08f426a87fd058a0eac06187a924c23c8c34f8f4302de497449680c3058a08f426a83ab24c23c8c7a1869f0dde1ffc20189410e321c5c00a88fb04ae505ca05525d894a49749688411080e0af41618075002a13243909338a4c3498499d52e3a47a4e3c0a3890125c54a5e8aa803f9426282c01f890089ab08f4162839d0f521e041d5937f0fda1fac26a892d087610f4750933b261e1a7c7a18403041608fc94b93dd8e424c7294bd40b254e4a5a26ac23d0f020eac9bf87ed0fd60b141ce87a928023c8c7a193dd11f61354a0553138dee1c84989540d82de112aa00c69726763784a11809504de23e49b1537f858a0eac3c0823d12762504496843b26761c6438b871b28014cee34b869b0b1205bc03a50d588b22cea736d37b120128265de8bc11c8a2f121d5c2c5262e3c8c8aa8a1301860e745058905007f00f401f83a307560e84515429399ea01d211ec2c5018608f473690d50526493450482c9002a49960ba840ea49b1f7c3f0937e99eb10ec4964a09847a0a4c50487e71fe65032504c23d05260b141ce80c30f52201c2988a0911ee) (ReplayFast.packedGroup 6 0x162c37a42c58c5243cc310426b97e2023a061c93b0186320450487ed002235645418d6902ea07440e7872323de09ac162840906f21e2a162c1d10f16295c1628234950735640618c810fda00443d48a830f1608ac1358e4103a2073c3918e5d06f30de41d088fa9c833204504801726552a0e6408a0915063902731d34f1ff13906601882b0d2a39040e8840e9c8300540098fa927a227ea6acc0c3190228243f680111a7e35a40ba8e410f1608cc115869b0d42465c8e0855d0aca447437a8a13039a3562720ca09190235a43c5817514ae20ac720855d23d2295c720807503521032720c2f9081935a60098f949ab3069c0624c81914e422a616c6cd268128be1a58d4c9413158c45288248187030c3f593568f471b2c3104645885e4002061d2cd01851906310862901d619d2298c233260d030e061893c8a370be48e040c3818600443658c5918321a5c31086290cbe3f2469f878b046608ac45885591425141e2af801689af01cc78643e98e062852061c0c312790f2e204840d063a0b3214ac94b135d030e06187eb0fda00443d4829518321e2c34b869b02de4d8c119822b00ea156498f4295818630643f680110f524f6c34d816f02ea0a543c58233045601d42aa8559011a284c9b589fb0ca60f2c88042958fda1ea447c8295073b2ee45878bc51f8e2ca214ace6d052a2c32168c2f90895030e3d480110fda1fac36686d1018601d2162c2f90815030e351878b045208cc52b82f9081a101c0bb8693039238d406192991789030e028936311f20f8c239808d0946136c3208645029638cc061428f976e2ac45de40c38a0e2ac44808bb6802303cc4778010807f005c0ba86a0802303cc01f80110daa164c14784d90fbe4cfa008c0f3051e0044061924d1275030e3d48c2c802300fc061801123824ce4008803f051e470425282c50f524d6c77b42c5802203cc01f85930186470430f8e230f521f8447b9260852b2cfc8618b2680230a3c01f859301e6004425287a9088e13643ef8e970da201d49ad8d58851f00fc061828f2382131c1629339007e0a3c07987d9098e0b148e087d50f02004435081770f46508c9f08a12851f03cc01f86a3094a1ea447a935481e7242414a80f3088e00fc2c9801105a21b6c147901909b214c499a935e851f0a540798447007e164c26b801105a21a84607928f2032030c21d935b02ea0e743ff86ef0b82005c19d828e873b0a540798447007e164c26b801105a21a840ba8c0f08764a3c80c80c307390ed65db8b0d175e35a4593439d919e28ba168c39d052a00fc2c980f309b20b443fd931309ae007400d844700221a8c06187a91d2e1a843688ee102f2024c04893fb04d6245c1d0932f26210e7614a803f0b2603cc1689313088e004435184a50f523a5c368807526b649ba168c03f0b260a5407984d700223a5c36884470d42006c25282d102f2024c96c8e7727f50b4607987a9238e0a5401f859301e613643fc844709ae004474b86d100ea4d6c00e9019018612943d4929f2256101c1768a0905a10b5e2148b2685a3233c1da40f3807e0b5c3678295073a0b14260801107d21b6c24f86a11dc223c42c993130fe2006c0bc8091068e00740df8093181e1e0425293fb05a20bfc208800d01e601443d4890f11e6051c28d8e409413282413542d7807e164c0088295073a0b1424f83e926261fc400d86a30f521a840ce817901264fec47982d726210fa601f8c810d9e250414a803f19021b3c1ce82c50982398c33785930f02007424f801b0db600443508179012206fc77080c30fda014413588fb0742457c07983e8a2bf00349a54e63807e164c3c0839d058a127c2608c8100361b6c00886a102f206fc77086cf093a0a5499a88f90cee398c07990590fda250282cc0512755398e00687e29ac72bfc5c28b87166209249594c81873a0b1424f80110d42006c01f819d02f2024c35187a919024fec47f935899030e74162849f002200fc14a84c1093a1e043d48c810d424c742c9819d0dea3b843a28646945f4df4203439d92120e722f7d12b059d0e762f7803f267e00fc2c980c3073a01d40b7911c873b030c01f85ef1cc613049bf839d0fe61ea46b19299145d398e14a803f0b2601bc00886a3094a1ea4268801b093a398c82c93492466495a82cc03f00220a542c9806f261e13442f7935b0036127473186a311f241b45e28bc317724dec5f145ef8fd21e0414a8011007e164c3f5930f09a2006c24e86a1033a05d403a8e630bde10ec46e88cf26fa47b2731c78122564c1c9a5912d01e2050c09d93828bdf0a5401f85930fd64c3c00886a1033a01d49ad87ed0d461ea42f788f92622398c65f8b209cc74a9c58693d71779238657e8249165d141e65f8b22876b1a840ba83b50a0e398c00b45ef852a1fac987803f0b26004426886a1033a01d49ad87ed0f021ea46b185ef110a41644709290a0b32e2c75989011715238692c8e5111fe2da22f7c295007e164c00886a1033a1bd403a8175093a1a8c1da8507002e0ae46c182fe8a0f177c1cf43b591c20cf49354295a66e004401f83b511e20a5436a86d7094a1ea428382c50036127c25f86a102f2024c9fd8de324fa41648af92aa8a0f00fc1da82950daa1a8c06184a50f524e3c93743b5a66e00fc36582950daa4704008859301861ea43c087ef098e))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac2a885a3113e1e5a9d5c7510be223b41ad8359129612bc9c7c4ed09353c36786893ca70f11ac2348d689f2b2fa42ea81db0e6d3c362f3934926c63e5438c8f0ca707459c5094f95a2564e0c60c91710d2e284c2b182c9190210340ba8f94a70730b41608c0322ce10345098693225d4dfe8e091e8a6fb0afc6d34d598aca356295ed1c11c8203b495e537b9c8201d29b1d12b26954cd642e855d0bc613243698598a583027404f8484a0031a6c8b88c5f0c524ba496043e98dee44ac8009171183247a460f8f3b07d24cd2800d1c1058240044145361a3ae216c496535f84ee2d327ccc0131f314d662cf8796a6af216c2ae85e30db216629aac5e30b3149469a58e5924a14d3e006892ca6971024203816f266d4d2642e8011265d4d16383870917d2252435f9341885a248a99fc2471142292a99cc5830ee54cde1608074a66b0b0479d8c0314654cbe42e855d0d9a1662995c039006e1e6a991cc0f23d14c7e2ae859887b310c41ec47a38cb61e8a6aec7a9094a35740794e4985da3922773c4b7109a1dca6a4cddd22ca35246818c2f0afe0b8c0ca85a31dce427a98ec7031605330e6618372a6271b54314892d018e4562988c0d3084e0dda937c1bf032e07a28fec34b11d945ae7ac89d109712a0e6ee8a83185d457e46b80f29e9301cc8fe4ee3878e0f2456b4c5f81ca18a2610cc5f24dd0446119878a818730849358f4901860444430878b1a7e2edc77187f3044a08bc5b4919f181e15747df8075128206940cd862922d61a6a771cb0d16aa2f04430915f08a6317c7718b26a4df08cc6078fbe98bf0be4430822b001a15748cf41119a7e2ef40618b551e922f045db8c5f0716452c3d48453051e345c9888b2702221fcc93741119782308493587a9100a2c3419b88c5119220bc2e1915f0822003423f84830db216641d183c503aa15643c58af1128208ac1bf8669029204445095311959e2a3c52687a9069a351c2098ee307ea2c3418481f905561fcc1298b69134e3f542728152a5e308cc94ccc0f1259317e7a4914b0186308493587a91a7e2edc5e08b55268a2ef459f845f0fe61d645b492a9051e1e6427084e518be4a644178c5b1186205436d85d10a824f6c5d2529984621e2a62fcb55159e293459383531a8e3d740da80b517d9030e7a48c210f52030c417886118b61dfc8a5816f0db610f462f8c6b1caa10346be82a512824a1c00a87190d32150447f881917794a1e38d869a98bf30840618c5b0db605bc7a488610f524a1c3f988ff1282317c95452879842030c62d843d02de3d24430914b105e1ea494c8bb7177a471e3ac90e7a1ce10327a4cc2124d621ac0618f49238e1e2c119822b181e467c7df855d0019471e69f8c2110d6030c3f587ed0f522edc5aa8b0d255240de52993e29e93308449a886b01861fb43d493869bfb1b0c360895c984349ac9788f491bfa30841e79036984334fc6fe87f316d24bc45db9287178222348e38b55178a49ac3d48b2718424c4c5c584e7192a1e743ae823f262211341d080f71b3130861d18c20a62723e497852cd8d4206748314dfda38e34fc5aa8bc5250e2f0458692cd074610646fe52cda5e234fc94391c716aa0a245938b0d1e922f0493592cd1dee1e2c119822b233e284c2ae807501c205b41c180c508220444578833708a60f1423f4f49a5e234fc5db928717822ef498987f316d2419c7a45313a50e34fc5e28b0d17822ef44198bb7111a1ea469a52f19a7e2edc9438bc1111a471c5aa8bc524d61ea459f845f1c424bc4988823125b21e2a988cb55178a2f045678a4d243e2c9c6c490051012314495d929f0b0620bc0c482a5104e20ac4b28563136622d418082b4a5e334fc8e3936097b7198c5ed5037846240dc3c552db822200f296cc82f211d4b363bf8863224d4ace0738388a54f1d6c3cb4c2198a231144178c20a50f4a1c42c87eb0fda471c93592a70f1608cc115919f0aba159403a8e411a7e2dec5db8b0d16d22d54509816d01c2031407b92b311f22e2c27390a6a56703dc5db8b3f11f60d4c124811315e20ecc1ca4e4181da3902953d1c7250e21643f6926b1a7e4a9c5e252ad9806284a953cb2716aa2c341dc8c2118894a7e20f93d2a5230aac4ae528f8d964f3a943c7eb0fda1ea49ec8d3f24df23e4954526b8efa03ca930c63f0c4149661788406a4af49f4926cbf32571471e49d88d70185422e8e0869a9f2f4c8c60c40c38022030c7cb878b2032422c77b90f3181e3efc21e80750aba45549fe50f385f24d4c9bf8fbea1171fb44678a57104d3e5e84580c300221e2c69f8bb721e61fcc112822f16d2303c4a0892d087a01d47cb8a131832486c8b5c6f70e2e4b6a879cd3f177a2edc06180110f16422c37787a9100a2504586901914ae1b3c496843d08760d2403a82351b8217841028b3f0b321554879846b08d200527cbcbf10ab21d047cb515fa67e24b2845c7eb0fda1ea48458bb7177a2c345b488971b822cfc47c8e51171543ce207832702ea0052845c7ed018600443c590190f524a6280cc9c70466303a800c69308193fe611a82f91f8f295c2034f0da5a607446b44ef78aca128c41285bd27f539b689782c90416158c4138323116939068e086289ab313dc2514bf18d361a5c0b7855900e92a0e351916a86f305dc60c904b08121a848e08c2d0352) (q (ReplayFast.packedGroup 6 0x3ce0798ff320aa396a149c80907d2030c0ec87f90f5219e469f8a4d151e2b3c5db8baf16d22f145bd87511fae0a4c59384b50ea23104773903307b2084c4ae896113b63c6c2a888ed06a2252c270849a85272f145bd862f16f61d445aa87a90ff22da425a8773105e35145c582930e2e4724275462f978a091c3d487f916d21d4425a8c41041a35145c5862f174a1ae449187350c2e1044063838903c20f6c578462f8e2e0ed22d4c3690c2510862f2934887d3030c0ec87f90f5234fc5d78b69178a0fa42108b7b23162ef2210cbaf096a4a721f4cd3f178a030c5d78bb70ea21bdc0ec83e908422c9c2d48b550c5e470484591710d2e157403a816902da284c9ab882f18a118be06186f705a6217c62c8ba50e0e2c9c5aa834d159e2a3c52686f71b121a8c35e869b1d0e054464745a9964e1bdc3fc87a926fe217c1a080111e1a30048ca8b3f08220be41a59405255e46d4476862f06e243f45c580c7047e43449dc442187d21bdc0ec87f9018610848e091710d2e4dc42ae937a8843076437b83e90842030c42f934c8843091c9bf43e99a7e2f140618baf176e07643fc8b690f522dec1f48421164e40cc5aa841f096a1d4449186c10eee2b3c1ec8a4d12ba0d343a88a8f04263c6c476442191ae34fc33c87a903b209cc0618a4d151e2b3c5db8baf0ff22da45e28b7b07d22d541af8421174a1bdc2d484eba41e13aa210c7511dce1ae46f8884f096a1d4462084210c1913ae0088c2d09d516a669f83e916f62f1437b81d90ff201bc11685a9174a49a426b86b90d361a5c77082610c8e19dc6c187e28b5307640618baf176e1d4437b91c88843420c2fa81f303ea292c49785a9084206e47b951c985a60d7c5aa87f916d22dec25a8acf149a09cc3d48daf22e247248478c15142621344b281f1133e4c4e10e877687d334fc5bd8bc503b21fe45b480c3175e2edc5678a8f149a1bdc3d483e9164e4f245d288d726260ed29e4c7511dce1ae43a890331d7f12d475f5313964e4c4c65f53c78c2e18340698cfea62730043518c192626284a1f4c8d703b21fe469f8b6901862ebc5bd84b5178a2edc3a886f70f520fa45d286b91882185c491820d278d091e42f8246a32b0b048b3932f142513ae2758075232a4f3450953ab886a4e4a46ec8dd0b31462e30186f710722a0c884889711362b0c542918b16c53dce47585f7210607cc0fa8a4b125e22841fe83f512c6061c7b95383a06625728cad19526af28249ab8014a41f00749075357914e4e229a6cc59127934c62b284a31a623a6262cc0730d9631648b893c91bea46a2997c221057e0bfa989c8cf1e75472634d927f02e6004c8e49396a55b011c291525181ba36e290bcc63169d461e2ae912ea2a3069c03a43e9802213ac46f83e89ffb28dc35c8a149a930de48a880129987200c2ae882a980315945048c81007d200e8c3807489d717949974247886a0d0412343e9a256091c1dacc2d23d1091e160822d05fd076646b8d3f161a030c40187a900220fa460083b516aa330c0ec86d5125a18843d184110cc62e9457883c51f5507665de8bb7051e2c3468b8243048e2d545d7850d16f633f45bd8acf151e293445c8a67066224d45d290f912ba25444b08f1b12f63b741ad894b095e13ac30981d901a9330e5868baf176e2ef444b8d48876b34fc1f48011161a030c5d783b50daa271c593821907724c4a1dacd3f176e30045de83e9161a030c40187a91ffa345c1238243051e2dec5d78cfd161a2b3c5478a4d0a1a22e449a8ba524a22c9c1da8219077222cc25790f9242e25743058cc2a4a32e945bd8acf151e29344e386a3181e0b4c90bd0f90e6625242cf8f9593d23e527fec0c31a7e2edc6008bbd112e0fa45d78b0d1a9334ec59f893511f249a2600cd3f0186200c5db83e91a9200449ab8b0d175e30045aa8a67164e24d4006934f174a1a8c60788cf14a63cec59f8ffd22d735545784ffd87a20e0c1c080dd05da4ab2600c0c3100634fc1f4801126ae3ff45938c0122d649440e88469141235a2600cd3f07d2030c401801126ae3ff4593916b180249428b5cb0d176e2cfca029037849243f27fec00d269e303c46782c11e76300c9c14d498dee24d493480111ab22c346a4903716a93526991843b0582459c5098e1f1e7630042068175218d0fa669f80c3175e1ea433c8bc507d22f6e5db8bbd112e2b3c5268d49051d0fa6061880307d22f6c49e4f0d98020de478688a5114e35a40ba904b21153c3675592171425300623584691ad2158c452934d10512f6e00887a287d30fa40618d3f161a2ebc5938219178a2edc3d482d707722ab45ed88f916f62f143a88acf151e29345c585f11dce1d44888902f11da0ddc257835118012f6e6b98b3e87d334fc5e280c300222ebc5db8b0d10061ea47868bdb0f462bc45d283e904fe2d520ecc065129227bc0ec4da7913e13bc3cb41d997d217540ec43e9a66a1d448959363089a0fa455687a3174a2f6c5788603159e293428683c503c23ff42408329085a369c5c587351f9a2474032916b0ee5369e3258d59183e189c8e080e50582369c50943e9a66a4d8c3d183e9110a22944538d3b1ad211ac59f4f0d9a7e030c5d78bb710062dec4048bc50ea22c345678a8f149a1ea433c8aad1e1a2d548478c63109a1b0c032896114a6279459f88f91716) (ReplayFast.packedGroup 6 0x1ea4626502b8cc61882800c45b1d6d3dce12c82989eab0a3c6c480c301461ff469f8bb717822c9c7aa8f73128112563a88b27151e29345aa8453069a23b463c8dc7092a4c241fa80bb03f20c244a789a91366094c80a8d729ee719a449486cf0ea2004478c87a323ae2dec5aa834d11da371c2f884db27822e2a7aac0a31a7e25040518bc1176e223406187fd0ffe01343d486691eaa20bc6264f559b121b3c4964e1b81d2405a626c8c30b861ea43a8888d1aba31326accbf712590cee1de8b20852321a4029833b235a20ac2dc88b4851f030c05187ff0cf21ea4139835f1a7e2f0470d8af105220a3c1e78d891ab22ef44188bb7111a1d447aa84390eea2054106854127020e127aac0c301461ffc7aa92fc851f2ef44188bb7111a1d4459f9405075e1dcc3ba828f1c422054461857919da167c10e909f13ba267a7aac0a317822ef441887a9200135665de8831176e22343a88a8f149a19e435186d50db2303c5bd800d045a4bf459f8d79143233f41478e21102a122c4a588c30b3e277c84f42919a7e386c5db80a30ea2362406187fd0ffe1ea44a086cf1eaa01c4037934f257a20bc6ae87751ab208341484e1b8186028c3fe87ff009a0f6c69f8bb7178222343a88d890f523dcc5de88311c3540068ba8bb69ee725047b58f549ccf05bc7338802852311043d492fd25c21bdc8b88071269e11041c08387052203840cc90e10d3220841054f558d9e2fdc0088f5512593dae33483db01ce079c7344f558d9e00344948f198bc24c7a788c92d1002039c5fb4f0d814625026acc6510e2e1b3c34d93db1ab21574006934f10d22fdc458816d070e088c9b54ebf845a01d2753c3690eed3a1e6b28ba28d8f01944fa86c69d070b241054d89814624ea698c19f03420e0a680cb791aca2df2647cb891aca2e32630c663227d316642e918697b708dc1038cc291af235c4964a138582103233bc6770eed258e18e840891bb031c69448538be22cba195c0172069076619588ec81e7006407840a381861ea40ec87f901e6028c6f18d3f176e2da45de889710a61b5446e8c951716457c93048dd81e6214c36a80a31a7e07643fc80c30f521a6c34b81511fe6235c496841111ba2d5474192a891bb1b5434d86290c42271c7e4864f2551214e0518d3f177a2edc44b81d90ff22da40618baf159e2a3c5268de301e609cc3d4867916f612d442988dd1a2e3f5c67e8c411d020a3c64a81f3105e20f42708b8b0e2e2e94509896316a9284e5678a8f149a0fac4e38b27278e1aec4ae89a313b618ba46ec7a9018607643fc80f3014634fc5b48baf16f612d45de8bb7159e2a3c5268de304e623745aa8935174a33f46208e81051e345c0f9883d09c2258e33b821d210626647b588ec91bb1ea406181d90ff203cc0518d3f10a62da45d78b7b096a2ef45db8897159e2a3c5268de307d623745d28d1719fa310474081f3105e20f44e38b270d2e4f1c2a086bb22da207246ec93501e5214e5bd8bbd16d22ebc5db8acf151e293413986a3181e0b4c25a8de3253633f43068d171d7e07cc8414677869a084c75f8d0111d918be8238ce086db255c95640a381e6246c0ec87f91172030c3d4880910b600441b68d3f176e2ebc5b487510c5e258c5aa88dd0cee2c9c4298b7b125a37dc31484531a8e233c49a81a502a22e9403a8d31143a3cec5098af1017e028a429c4b51882214c3b9467790b6004433b934e90a70b945478a4d069a084c4768f1b0be227f45c588530e2e3c645d248dd8daa2f6c5bd462f83b21fe469f8b6901862ebc1b680f310b61ea43178b7b11ba2d545ed869b0d2e05442ae934f164e30062298d4697b712d45678a4d1012246c45c86a3181e1b3c1698ba51af2185c78c873503163c4246ec8dd2645258e42d801112c619dc9b04963981e1a3c9ad492fa2aa28da1b6c0f31a7e0db449a926886db030c69f8baf176e03cc37b885b03b20db48b8869b0d2e15742b188cf25d24d5c6b48a1302da4e5c03a436d8ff22da437b862f16f612d45678a8f149a09cc3d486790d46303c36782d3174a1c1c38488dd16aa24bc22987510eee185c3068a4b016623ac2fa8f7303e625341b680d3131e3d52497c6f7181e1b3c5d287090e0e1b643a88acf151e216c442892f11423cec4b18be9131e23745aa87f916d218bc5bd84b5151e29343d48bdb164e0d3447690910eed2f6e46e8b550cf2003411692fd23da2cfc15282bb06a60ff41fa8151082e318435081611ad21594055808a91bb0d0442d8c0108764652317c85b00221b5434d8697125a45c4314855d119e22c4974843b1be910865a5834d16390fa65ad870316bd0a4e34d81511a8d03ce06187a90cf203cc69f8baf17b62f12079c93d0f5207643fc8d3f16d20fa45e28bb701862ebc3a88fd7159e293414986030cf21cb4210862f1716139c0798b551aba344463d8c95047e221404c8c5919823e4431c8b271b1223ac07b8c271f362cfc72681890746323c22683a081e707643fc8d3f16d22edc06182930c5e2e2c27386cb24fe1ea41f48baf0ea23f5c5678a4d01e631ec64a88dd110a3e4431c8c27167e4e1c755862114261cfc1bc4c598d96188431480ed1cb61cfc800462f8d964f6c7f9862e91bb1594698816f0dae1a7a33bc55d11b918be365902a8a43028404d8ab309ce1482275c4e71d4d))) (q (q (ReplayFast.packedGroup 6 0x51b447992a327fd4d963a393650a7d51be34b869b088e48f4a3753ff8ea24ffaa37c667009a38b43a6853ea8db2ed4421908ea8d71064a34c34d203934361a983af1a19519e2238535094216d428554658be2518e29388eca8c34a8ca2fcd0116e9517626d85c30a694a8e49b92a2a6cb14f424e93648ee31dc41ba4f9d9f6a3e728d8d41716e9467635084d70b1646c48ce86f4a8931ed45b04c2f96e630bc5bb52a3a54624fa743cba7173a3a1c5cf4d019a022dca951d2a328922d2c5d3841911e61a6ca128b34a893512490bcbb90d3a485aa24c8f12891516e17c8074a89351245ab8b7d17622e343a885f128b323b41a993e2a8934a8ca24936711e6514e34d81512899512645c945318c6289c5539449168d513635c8ea520920d4c20c83f6a5cf03040cc80f0a5471a8ca2692e725455136351944ca5cf23c4973545791d6308c1c1544b997618ca973c8b90d46514c973944aa8ab318c59452e78d4623cc9735453a89e2d126dfd36f1b7d514683a8af2a5cf51346318bb10ea24b9aa27cc6316f9512e5138aa728962d1a81ccb9d16062e8481c8b34a89b2d3c6318bb8a8972d5ca24d14d1699511e5be8afd04fe2b82a22c7bd1609510e5a38b811eae2b8aa20cb1f10622c8aa1fcb1f1c0e2bd29ebd14b047a1d649eb5329882630f2842cbb516f22eb43a8943e9fd32d3458f8b9d143a2ba2799c613210a148a33bc751111a3904994944328823ccc4238845096a17447f48b4714622acc53a8676a8872c649ee8b14a88351047205329a6522d7aa20c7511e6633dc994d2f317013cce5a1853316b5256613b8b4e801f22e4994913904ee289c5538b4724be29a457c8f331696223438183370c6613bc4ac800f082224b441793c8801f0cdc1dc94410d761adc0075441866e0ee43818d3321f212dc007ccd508fe211c007495987721c0c3518c0f1a66331c87c82d3096e25844ac803305154ca645c9328a87f3ce45c450859ec61ce40638043210950f6139943ba8760d7c499943d16c2498c5b98d45170550f64469293168e4bcc5a15293911a1d44290932b1c821e5c3cc8c57287a0fa45ad8b2d25263ad2a1ec4b518824e8c3b982e503e60d4c84188eca87724c45a98bad0ea224c48f65439969a2be45a88337286f20c4a074d579062355aa1acb4d15f24fbc5955433973a2c0c9f78b34a8632234703542f960a406c57b942d8ea233e2a15c249075a3532a14c9e31671509e1098c46a84b0544702542197622dac5c692f3283f22345e144fd812e0aec02984fca733024c9cc4d5b9ab62c7a2cbc59711054f5e9eb8d62a83b1b2ca0cc65d0c41505e9f28b44847b08f45c388e72835505609180c4a81b2dc45b6940b8e063ebaa00c8f3166d4ffe6b291eca7c723cc5a04f1980263c629ead3d516a5376e07583df0cca376a9f0c9090145406e80d8afea7bb1c0c6a253db912e2e1a9ecc89716ed4f5e64a92f8a7a7309c63d53d1820e0e4a9e6cf3917154f265a98d3515f14f062dc8568a7732ed49cbcb3d14a62c2a9bdcbb31676294c584536b98b624b43c582f9088528861188a20a6c310fc974535787622cea9a6cfbf0d360be40cd8074988f11fc2408303035e311a9a4cb2f1622331456d5339a69e157441253238afe4ce298fcb1f0ea22c82974c22d25f94b861a68edca59b16f42dc84a3011d4af64329197985a465c34b52ad83ce1d3a94ed17109ae4a72954c2ed18054a762b29171259a483a745c7591d154a6e2b18a5aa32b418c8ca529389de49862768c26889330341778448a48b070c0e6814c9ddb247c49184191dd947b69588cf9167947262ae9244a36b2d144708eaf165d46569698827023a1e2a8c5ce5b141145b635c89229f6f106484783f5105e3eda290cac30a422aaa7aac10919753c6600a801713fd3c365a78b471686497c6604e4196ea2db49798b589b132c145298b3698df05846378338875715941d54cfb80de3902626c0e710012ff65c6930318c62d1a24ac3e70705044e089803c860b2244525830511890a3e0d881e281874e0431440a38146030c69f8bae8147028c4a084951eaa0a3c6c480c301461ff4367916d1eaa34fc578828f164e2dec6c486cf0146030c24a8bc1177a20c45db888d0ea22a3c52687ff04e61ea46268b8b0ee612bc5fe85f11a2e503c76e9075060a0d3c1a88cfa97fb2ef45db888d0dee2ff434b4c4da7b62ff62a08ad48f471d4461f8bfd0ee514ce2f88eca892b3c3469f8bb701462f04446828f164e3d546c480c30ffe09cc3fe8f19105e21a424a918b0cb61e8c2998c4ca3172e2c5fb8181105e1cb45788acf149a246c3d4867916f61d443b984b70776034466390c50d8d12564048b270e2e4c8c5aa841309293c666c486cf1a7e2edc0518bc1051e030c3ff82730ffa004478c8809125a10448eb8494a2bf18948af862092b7256c4e8516d8cb6405c3d1915f9f9248da870cb2119262baa868cebd0bda16cc41250918582459a82ac8311a2e503c11f832922ea0a6281ac31b041209c27aac28f0186028c3fe87a91eaa34fc5478acf176e2f045938bbd106240d45d290550cc6195c5bd926917164a4c2f88edd06a230fc87c8bfca0ab028c69f8bc11eaa2ef44188bb72296030c3fe87ff009a313281ac0a31a7e2f047aa8bbd10622edc8a580c30ffa1ffc0268669189b) (ReplayFast.packedGroup 6 0x506a742c527162e2cbc82a92a31eba42dc5ac80f71d093b6e9588edd1775373647888f313c624cc8d08dcd13c624cca4884531db650e45c08ae32886528c8f0841115fe52861189288a87352444f1893308a63b6ca248dcd27c217c4a1c94a106a634347878aeaa94324cc59a8adb23c21c0c57b93a504620f741c0949592523984006543988a651242f885272432389ca4a8f0f0eb2350c59d4e27963a2b646428b109b9b23c447989e3126637346f1802f29224f848a591a1287201cc9a7944905f60bdc8f68e27166e2ba46868b829c4f52845c2940918f20f7471354a18be25282a1cd49113c6378c8a589332872104476d9449294617c4a5294a1a9424a0ca53d3b71671529659b8ae924c634e2a50c7ab20265282a51cb8116622b8c1d78faaa943371c01c87ab18ae17c427784ed11da0d4c1ac835b15b62cec4a38d9b10620c145f4544996da2b846868b2e9db74ac45c48aef25023b6aa1cd49113c600bc4968d790d2d373647889e31266378c47994949af3163443e402f93c652449f086a3181e24ac4938dcd1af223cc478949307be00bc5a79393287100be1ef94a11bc600bca248b8525c62ce2a24c3df294200bc1c18381018e08b46c48d292811390672087ab28913906a1e93d6805f2dd45b98e41259e31e4116804d005d52865da8b7925622eeca2b8edc9af337344f18927181e4f846bc949384661e1a950c5b50a7935e66e689e3292223c44958c0f0d4624cc47e88f31af22d3c95094389af3452ca498dd308a6526c5c28a31156629d46578b8716622b8c5c18a4b1b8e20c456a8353075e093c1c980fd01f209446bc85a3091a2faaa4dd49b27ff4ffc59a549b8be21c0c7b190db1d9e1cd43198c430b920784930caeb15b62ba43d592611495374e5b88b6d1ba62b82a49cba315de4a046aa4dcd91e6373233bcb85195e19dc5c1508596a60d348425377869a524a6e6c9e3181e249c499949127c2526c6e6949d270a4ddc13b89591656527e57c94998f6e370282acb171e2a46d26e6c8f11b562d3c5a28b4d168e2c4c6e68b2a9b5736ac1f08de30a4e23b48f69055009a526472050559bc647b4a4f85f1170a32bc5c390551705527e5ba8b7716e61eac82a549b93c6249c607893327c2526c47891a104ee52761178786a937278c4998de311e25252a4cc5f1170a2e0ca4bced50ced39065ba93d916e63b547205439969a2d4c3d59438a92b149c8d094592927114c79c9442a92324c44f151a196962d1c92f8add23422caaa21d4431631523e4c481609c5338a45b649e391e2278aa46d48d0f7a1ed4585548d96ce1edc57d548b9682294c5875481966a294c581547984624bf2687c5fd1a1d44a61159128a81b1e541cc52a3911a1ed4a064f0f9dba2bb24f1d2a327c2278c5ab8bb9171a3c3c9f18f5b9a1a294c5798b0f07be46e2787c9e3171a3d6c4798b571652104c1a68b7d0be22ee45498b41089e0e949e8820f11da3584675894297fb51e478749e391e64a8c5fe9481126e4f844f18b4f16a62cac446845929062be4a44c7b7236309241d68da19b4235424f1d3e125462ff4a408937290646c4a448b39176a278c5835489a91223a41a9835906b647b45118aa314ca2bdc44687b7211e318c700884910961b0c4ae894509da2cc2a44c4531ea310647a85487a6de423c417932706a64114a39548384620f74894548191e6149ca418a27154e2d3c534925f162652045955485841a35caa41c4190a4e114c7a85481884623b2a3fcb4f24be3b745a8536f97662ed4419908e9eb724dc5fe4f0f90b21e143c3930f1e1d36761d283af15b12ff695193e117fa2d5c5dc8b7d174e2e342f88f5b250a4dbc6468b6b0c6613b427788f3168224fc2f88ad3152629441a98d3914a636745798b0f074608c402682a328fb236c64c4f5b97fa2df45c685f117722e9c5498a5116ae4a8c3b1867916520d34942936f1d8223b435d80690eb61d746a380b51eb5514e44288c899cb104ca344bfda42e24fc6728bfd16962d1c3818f0c97fb4f849518ce517fa23cca3f9453025e2e0459a85f106a651f2a3fc8590f0a1e1c98782330456467a5fec93f19ca4a8c9f088f317f951f676e8ba097fb2ff4a3dcb4b168e497c6468b4297fb09dca298bfd28f321643c28787261e08bc112919ea8ef4c3c3c25475846236e2a39c8ed0eb24deaa38c22b1869511e987919d863e04744154ce5a5464f846729447233a4d9ca30d25f194946769f092a319ca511ca3083df11e646740a8812f166a1064702546191e651828ced19d0d3551869f092a319ca511ca30812f1702343459a5447968a511c1ef88f327cb46e49f2544796e22d14824944707a646e2672d29d19ca24fa94ed3671d51339695193e104ee108433683e1009a23cca298bfd10b24a7450487870a1608bc29e88d311c6209c2d7918097fb149c7548bfd25ca3392a29cb71289e1a8ca294421a8b25184a3884210832407458e54718d723aa2a30c12f15cd51665b88b17143a2b829ffcd0d15cd41268248b2f15c20ebc5b88fad15c14a8e47892a316fa2e342f88bb917621d44a2c8b56a54723c4a3093ff170617c45d48b4d08324a8c5d68abf147a19e49ba908f18c6212442586c312a225944c789b3280251b61a98e0511da0fd47d18a9904a245129ffd2a327fe4f545a753ffa546)) (q (ReplayFast.packedGroup 6 0x11f6128824f1e3d08f6799946b1d0a0d3494e86f706be51b413b9377293e14cc5ad8b89156628c453a8b810f6a174444686771d96525c20989090bea256411e931b0f323f549da90f90e7211f4512943aa93f19b402687fb0b621cac0e781c51c594dde1af9376a937004c00b8015141952461d2947f87762b6a742c35f16f2114ca2c88f31d0951ee00a8a369d8b0e946b9837104263b12a35cf33253a51ac4988b56a8d73ccca35929d126251b62998b8c9b7f36fc5d3546ba53a24c45be5439923624fa94ec91b06be4a741a694391e72511e48d930318c550e61a68679155e2db45b88a2d18c6423c22986a30b061afc47685fd25763ed40a8895d0d3e26242db8161035a1caa9a6c5fb11d933260688cd919920dd2799cf33001e2edc9f0835f288e1b3ca1c87510eb22ebc5de91391f7e37dc9a65447801e50e4a238bc4a8971b448315447801e2edc3ac8bbd0eba1d6c3a88b5516f62a3c5678a4d288e2f0460a875d0eb61d44802944aa8cf1b04a1d5447801e2ebc5aa8b8b16f617c45478acf149a511ca2580d30d861842a25c413069a50ec3608c62a88f21640078b5527c23ccc5bd946b15e2278c1a6835f05a62b449078b0d0a162ff4735c6690bce39aaa1dc95d12c225144ce80cb06e20dd41dc821ea873003c5aa8b7b0a662e2a6d5cb5506be36aa9ffc0d30d7618429f5cebb27ca252430480d30c214f96423821b187d3cce0078b5506be3cca9ebcbc512b22eba9dbc45f28d94afe214901c84231ec410847d78fae4afa88fd005223d472e00c91caa3571fac8d5538b90d24d6a915c3db245547c62f991f0a5e722e49c552498726042408392489ec30eec7b0509398d2424a397c09d0e5d0636767818ca2131f049794211a212084293ac8ef24e940fe050903ea57f1fbc95f4e679cce01d26a4c1771a91108e01b8422a397472c0bf4f6d89de3db29b2c74526c90c163d58304a107009c84150ab802e42aa820c8212081019e1648066841f0d7c107424d8eba093299fc7b1267d388e0398e22a747187c9f553058c064c12917c01d245d484e90981489f131a947c44cdd869a337270dc65f1c354e2e3c7914aa6bf0d349c553518be64882949c6d50c4118f62dd863c8ac302542b0509f8ae6427a898c61f226143be24f90eea22b0bf488a4feb9fd612ea8d0c09d013e121a89cc8610f0d36ae33c8daa8e5f076c397944a8e0b1c14448c1db0e690936448824d0f314156448830d0f313cce33c800f1b5729345478bb716f62e945c58b2724d217c41a6841308a623b47b1875b0eba4c2487c8fa31ef23b1a4f1c85914110a4e05793b2801f278c49988f1001d00be5af8b15143a2b7a007c9e3005e52449f0800f12b236ac1499139169e2dd45cf8b8525062d8c5d490550ba217c43e084b507be3cca89cd49113c600bc00793e112b236ac479829328f622341af90d10f6a4a8ca1e943b1b121d4425a8d51274543464468b2d16c234ec76a9292a0ab52444f1802f001e0a4c9f0895911fa23cc7ae429385262ed26d5cdab024e415433b90b7169e29045428b75173e2c849418b63175217c410785d1096a1f046ead02f0c26148c7c88dd4a16f19dca4b8b7324c642166a28b60a0ab4214592495990c21e14a238786801f00bca4889e327c2003c27e895907be3af4607892b124e0e0c1c080dd05da089c6018827011a4d424acd3e113c600bc00784fd0a1a524447e895911e646847aeccff1c832dd45c29283167217c49db4cff911a114ca248e4114622acc53a8b81166232bc5c194a306a638847948751082a105c67f88ec9c832234a4d93ff0be2403c44687031ec643ec35d8ecf0c66310c27784ed24c207846868d9b01f62cdc3a887ab11da0d6465d894b065e0c144b082e7090525665d18b5314922a2c5da8b7925622e245779281175a1d440f088ed1d7618cc1ac835b0e721c04276894722c1003e4f1802f29224f8400788610f0a1e1c265820d21a23734148866d270a295c413882b0b72414429e804304ee2be419b895922720ee43db828a9b9b21843c284a51b9a2d145a38add19b22c4a6e6c8610f0a1e1c10684a511e6516422994431c4e336456d84131ae5003e28689e3005e52449f08dab05224d7c9c289590f56003a6d5cfe911e6149c8d0845328b2510c2f888ed0ea2486227ec86118421e1a148c29110c21e143c384cb045e303c9a6429187c219b4479804d1d7a1b6436d8c0f1256249c148932f21a213f429f8447105500be47888f3005d0a4e5d192b1171232345b3402f805e278c499949105262d3c5208a8515862dd45cf8b85176a4dcc9418bb3167217c41a98f630c6643ec87c8109020e1a6c0a883f707fa105415782b112c231dc274894a852752449f089e31b9a0a4c1ef802f1b56390482a91b91eba2caca4f8b50a0ab39049f089e3292224cc149802f20aa08c4a4693d6a0ab1a5c98787889ebb0f7c34b91b90a824dec745882f1c164d3a76dc3df27c939069f089e3292224cc6e682931b5600bc7208ebd8cda1a5c75e94669b572d4c5dd875923d90a4e293947f2922278c4998dcd1b56114c3b1829316422ce4209820f21fa35cc73fd1731cfd0a4e229802f1db60a4c58c4edb93c624cc6e6949108a6149c76d8e851b5600bc2f8869b0d2e054491e854107ee1044496882f18b63a2c0cb937b1c5a) (ReplayFast.packedGroup 6 0x1fc48dc4dab9b5636fc6f7c933177136fe5d4908f108624dc5da4dab926636ac5c18937191d36ae6d586790be236fc474875117622afc51e841918c6423c22986c10d863ed44ae898913464edca004dbf9b5617c449b88f31b7d373646488450ba536fe8f68cf91682359459b4dab926624dc6804bfd801e1c6438d8a1f153e2c8458b8fa90602114c5fe88e90eb21d74499893716522c9420c8c63211e212c36086c312ba268c7f74bfd96322c5c2f88cf912f908f63f991b8825f2ff45d2823d164e2d545db8b7b014636ac3a88759025e2ebc5de84fd178936ae5938b8b014649a45db8b7b0be2114c9528633174a3d8c87c8679025e2f146d5894110d61e1c8d592f09b5713b45bd85f1151e2b3c5268baf1d7623b41ad8359128a252c4ae898d082a3e8c1fc82d5054e120c0ed8cba99ff08c4894831585460a7c18a8270999320c444383051ece14ca5fec00f0dee08f433c8cc911ce2ff45428b9f16ea29045618b85169e2c846df8bb51ec618cc87d90f9092e23cc59c810719fe2ea47998b07229241e44a5841512c133fe3ab907f129625744c684151f4638125feccc911ce003c37b823d0ea21d645fe8b4716262d145a68b5119822d0c3f784fd16ae4d9c6524bfd99921d643a888e911ce003c11e8bfd1b5624fc67f890909fa23cc799947299ff2e0c5d68b9d191a2d844798cff1b1136ae0078b171b5609dc98f8b2312122564a4f8dcc97fb37bc4988bfd1e1e23cc73e4f0fa88e2e3273ec7511cfa1fa43ac88e911ce3c3c822948108a604bc5288ad315262d045878f6d075a479a787c82f10b2423c5df4e7d976204bc5ce4def962e24c46d54cc999922dd45c28b4f0be223cc67c8b389b7f24c490b4cc9999223cc5a38b4516962a9c513925f001e1bdc5958dbf16a622347b18d391e1a18cc56e84ef09da527c6138af90f6e1e626dfcb47168a2d2c5538a27117224c45ab9367229a2d343f49460999323cc11e8cc91b7e003c7878def16322e245988a5315fe3ccc6578f5d293e50f26f7cf1f1cfa2cd458191b71bdd39f678f800f199236fca3285f11e1e114c37b86791cfa242427e939725e632347b692f926f63d8c807863326d243ec07b8c4309da3de47ce83df0cda44a47f480dd01ce3f5473c4fe98706052422090689fab316c70e4f9d9c6649249634f7986b60d644a5894513be43e49488ce09cfb3c7c0078cc91b7e51947878e7d1cf636248f6942f1ef250c4417933126713de69798d571a762cea78fccc91b7e519478f8f3387ba003c73d8909046244a4138829b21da0e0278fc23d001e33246df94651e1e47b467f943d0f6a434267fd49f19fd3c3e6df893e9db723b46c194569d8f25d406a4dbf801e24c447986f71d8e3b6ca4f8dbf29153b6e6df8b8d174e4f745b54ec79b7e2e34a288b409b7f511c2f88cf91d4a318a6d5cb1d16521ae4a2a4cc9801e08f458b8bfd126233245b9890911e63b6ca244cc991e62de463c876325462d647ae949f11c12ff649f800f17fa2dcc47987e916fa39ec8248b2f07be294c8948afd04e208c4a3e829a97fb2df420c8b6d145a2dc4557867921a62484a2790070b0625944ae89b311e6262420c845314e228b45b88b2f289a0d4c9db8fa307ea343c0fc91448a672b5467e854c847b06ac799823d01462d541a68b7b171617c45db84131d961d443ac875b0eba2ebc5de853312361b3c49a886127ae0eac746873f0e820a2429e804d19922bc2299c45308260d345478acf149a2f148478c630b061b0c7da943a847b36ac0d5cf33047a14cc47481ab169e1d443ad875d12662d5c5a28aa7144e29a449b8b5308522fcc60a8cbf2006160ca1d44218ea2239c5c18cc116c106ae49988e90e321c6c3968679084206ac5208ac3014e2ee4180937318c6423c36086c31f6a4a7c546c96513662a620d5c6790dee1cb421088e70e320d7c3a8875903562ff41448a8d0fe236fc5c68d4516d536fe847882f0f0a4c3c9fd8b8719822d925feca8d0fd22ff45c38ce59a8a2d92546d085170506ae33c872d08420d7c22288e90e321c6c333893705121fec3a1873d0e822a340d58413203a2bcc47983e122fd06ae20f908f105e1e143c384cb20a21304106822f044a14f41ba80750076031c0b681aa951b1d743ad875111d20d7c5d89375157e2a0451e8bad151a107c1ec8fb528cd19de2118d4c8a6714cc92f835f11da23cc2934533847a24cc11e834d0e5a19e42108533156628c453a8b8d18c6114c20986c10d8623b42fb85f50c0e3ed41fa837512c207d44a54421869a2abc5168b7d0826318c229908f0b063e7211ecf330dee19e411e88e711d210845428b9f16ea29045c28b4f08264dcc87c8f630c660fdc1fa84971ef23e8c1008ec68843239c37b84210cee2d1a210ce7b0eb21d441af84211cfa09dc672944717062e1c5c687f110c244e408e882699cb0d7c210827711ce3c7c3ac875111d224fc672949f1b7e1fc44ac941a9b7f42dc5d64ce586be09dc7f487f11b9a339478744218eb21d44473893106be3c7c13b87f70842527c6df8bfd177e3f9c5d04dbf97621f74631442186be10846df4f1f968a2db45b8827728b2527c6468b58847b08f45c28b750be23b2c5a74e858026005ca3d423d9e661bdc11e8b4724be19de4798aa7144e379c5958459074a42ec1c883930c66)))) (q (q (q (ReplayFast.packedGroup 6 0xa4486d86a30f0e1e141129316852b23f40978b7116ea1edc57e92a316b21c0c45c8b1714e228b41f588c115c20a44479927716ee2cbc40b834b08b20e946a6934d11da0c240fc8ceb0bfa0a5415948c18776078439c88c1090e1214212842708ba4002403cb75162e201c47989f995fa0ee459788e1145d201e02388fd025e2dd42e892a316b225f445c8b1713f22dc457081e10776246c3818679100e30147e68a5519e604047c14a55955e28b403289f50d92374a403cb7115c207841dd92a316b21fbc403842719e60334462810106ee04d41948b2f041a010c68d49f996ea2c5c5578a2d052223cc93b8b2f1b4e1e5c2768fb6900f246c5b88703155e28b433c8ae103c23f34403842500ca27d43648734900f2dc43818ae103c23f341398763118a0cd4479880692fb22e449f4807955e28b44a8897b12ca267c597834b074a35cc1b8821f1f1a093c06b8127100d174658b8b7912622df421487e90ba24f6442c8787041a25f22e8cb7116f224c45be85d115fa430c7c145d196f224c45be8cbf0d7a393c5f987630ba227e42148a5493f309cc3818a71155e28b447e894912ca25744fc8a030fa621442738cc118e6343c1278f828ba32de44988b7d197e1af47278bf308522abc516876307d619e42e88a5585ca25f66b98f828ba3259403289b31406279442887591a2e2ac46d3904709da3382023cdab008e2c8458c8b17163a2c7c59285f10e0618cc27684ef143e2a7c7b18c79184e25f2023cfd5008e498c2e8472f866e1edc1dc90f90be218cc7fb84ed1192231487d860922d23014568845b06a21cba304c96512ba280c4a2885506a23b722e8cb830be22afc51e8ba90c6613bc2768fb72801148e082894a808f3f546d58f7914aa28c45598a75170a2e045c487510f5622346278cf7105e21144238cd1096a17443d58751188236cc291821309c24f1c35186bb0c1224b44ae8957082225148128046989f36ac52a8fd5189e3de262bc55d230e45545194c4f97122e1444687ab14ea2acc51893e5189e2bfc1dc8219066e2b147fb8fa1051612bc988894912ba255c4a2803306a2354a627cb85171231e411f8b5b04e61fec627804d07c2527c14f82a11d7a0bcc6074c4f970229d45598a311ec22b8a52acfd51ef2412452a8b9f189e2c1c1dc87c318ae12d410c91111e9e3d042088d0698af2c1c38190f915862a145208c569b8b076c39c4c578f860cdc10c83b90be22b14849828b0c66032c068803312aa255c83f91bb09161dda627cb9f0e062a145208273189e17443e084b50be233646ea4c4f973e2d8c3fd82730e062b0c5428a410be23d847b1863315d603dc26d804d07c219b46e2801b256929567ea8a550ea217c478f4a55a0923f5462787031a8a1eac62b8a5515360ee47a94a558be21c0c31984ed09de3edc76c83b9066e08642f887ab201e2b1484993eb0516034452a4c4f9faa412479987ab0ea217c462b8521189e41e47b18dc718f213b4613908591e62cb283cc4e71b653cce7ea90491b563de428687ab18ae3ccc14887031ec622342f887510f56313c139900f0f2e23cc7678f6124c13cce97987ab1e66027ca1b8ac69e671d443d5879709da17c49ff8c57201e3cca824cdab1faa4a048248bb485231feca4f8290a0932b2c52485f11fdf18cc27784ed1f6e3fa64798b3c9fab36ac5b68b7516e62de43d58751155e28b46e38da709da3e0c7dbc34b08b20e949244f9d865e23127bccdab127d3d762b2803e9e671eac3a8902f11da4f9475d91189cdf0d2c85d88ed0bf617f465d894b0f2e223c4b64dab926222e47bc88f31b562ee45d887511cdd36ae7ae8f3316ea2dcc3a888f308522dc45388a2d165e36ac1a5845923fa30f435f85fb0bfa3b127bcca9f143e2c8458c8b17163a2c7c8a68b289ecf0e9485d90fd0726468c3194f5da60632fa7adc8f316613cce79987dd197d3cce7998f398d3a32fa799c5f10ea23a1478fd1fd1e1f23cc59a4e858d7232fa737cb8d16fa2d041a58f388deb372c00980a71d0a005c00a832b241227fc01089c92299135e04881750d361a842c58e6f09ae1bd420681a71a9236fc2b4801d059936fe2b282c9011536ae65f8b7c97fb323c5c14991a7222d02007c00f0e3626445a78b1324be2d14546893711e61bdc5a38b53111a35145a187ef0cce2cac69c8add07be1d0c8a38bfd009a23a4a158af897fb46e457c87b71aa12a364998b4f16ae24dc9ea4991801e1c645fe8dab126626445dc8c63211e1a8c4178937176a4dbc1d593fb0aba3f941188b0711e650a24c8c8f31e1e24dc00788e90e321c6c2298dbf13222acc5188b8d2412318c8478419182a3ed418086c1151a0fd24c8c6f70eb2239c38c8d451e3e3ccc4c88f5b1681264622989909e671fbc3f892f8932323a47da88e70dee19e4631908f083230547db86a30d8220bc1fa83f7116a0eac9fd878702a20c042ae823304562a6403a808d1366268c07080ab018a264407b81610c7601dc3ca895d228a288a78fcb65177e1fbca434f0f91e624dc00786f70e3236fc7878b8d1662423c529882f15fe1fc48224f0f9e1e17c46a28cf923da23b45118aa314ca2d04596835b06b2318c8478c15200a1fbc360882f12c21e149fd894b094a15049c74f0f8be233e45a09327211d36fea24941707be36fa73ec3dd1b7f) (ReplayFast.packedGroup 6 0x3d0c2f8803f0d462df46c18e5c99e7229c163924097f315940158c2911fa04bc66880931e8600fc37b8e5d2256164c5fc8a5e99a3005c239918b00e24d8a37ac08d011e022c37a4c9f87ba1fec1a24c4f9c9208dc17c9166945f10e451790911cb202340458da29853154c47e812f005630a449f8bdb8592006421c9135251a10340b78bf7059e4d4c5ed4c2991fa04bc01588f3180e30a464f8381070e0f7c973840d08120b041638473189e024c045918d116a03848e48074993f44ac21a855d189e4fcc0bb85970d42293c9fd4c2991fa04bc61482371c920bec17c9353080d30a647e812f07ba08b462793f302ee165c66183ff149e1cac9fd8e5d0aba44aa2cbc8830b2e30a21ffc17723d20de435083ff0aba45441c14c4f8aca313c44185970b2a45c47a18c579d261caa627c5651b023bdc18f93311d2d301e21c8c07183724341c04c07980e08dc17d93531cb1301e1168a2f981e271c4338e66942b21b4705492f80e201bc43f479384563a0a2a9c8fd025e00ac12587930aa61fa4479897d125e00741158c3700e24d1c21b816f100610241618473012615a4962492f92fa24bc4ad497d80de08cc61b495ba25601d40b783ca925f21b43c2892f10da256a497c589098a164c497495b8be21e142c484c50b2645545148ffd1949255619b940e8f2723f4097802b049623cc2a987e913c622f442c8c810f0e08ac119879326c644ac03a88d108e6397404580e11a911e4e265855d098a164c8aa8a37142a28349ee8a068aa700ac47e812f049624fa274c3df052911ee431855d063e4fec6c093310aa61a840bb93fc852b44ac89683830466039c03a429190c6200a125c439042a23cc12589270db21b6c6079019059e44b40bb9167122e31ac15c935d0f19092e21c89c718b621d443b816f100631ac72a82c3183611ca10ac8612032011e3c580110f0d00ae0158b19008e4c0c65f8b8c808f00ac0238b6d16322e1453a8ab3146223f409783eb12620a4410a845906960e941258b870eb23cfc50c90b921fa33ac128824f129626bc4b082b31e61092e430824b1256303c160935b26a61a4c205424b90c23efc1d58c5723ad08567ad802b808e0a540158b2111fa04bc125847b110a24c48a58861104a209c2ae82c10429092e5cf824b08f73ce45dc424b92622ed44d8870321f22b0c5428a410be211641a583a5217643f41c9863321f633ac083896108f6092c197894b09a2122c699447b958629044b08633150a31dc75b84e90e021ccc4a584d108f628922e8cf5909af0d3c76644d18d4611fc24284110e62327c496402b808e23f4097802b05221344442888d1dde225c5d18ba110b2278c3c38c81104a209c19582ed02ea36fc92184d71cba073c92e44d1852a011c01584d10d7217c47428f690fd23292268c8fd025e011c0158291110a0a542f8941f250a1fa49758e5f117a21644f18c810f0e2f9c4138dcb09a2295c47984d71682527c290cd3915e50a464428931229621841488825104e4c3c16082c918210a4643087ef22721e1426590f3042b475c94c40bda0960b32024c455065e1212015c2950be2011c2e888b900562c743818f63198218cc07b8b1509b61fbc05e87b700922bd205ec8b9017a2bd44798b1127da058e1d682491b2502f62f88b1d0e06330458a87ef0c66136c7b180f7009308544798e2680570a542f8802b017a1d6c78f402b8ba200ac3db82950be231a40248a9b0e0618cc27784ed1f6e3b62024c2950be2174401587b50f5222e4023804902c61c0c7b1863301ee136c842821587c201343368e2d204214f40f684cb012617b2024c2950ba200ac3da87b7008e1d8c0b18a5501a20eec0f08cc719b204d435b80490e063d620b1c5f106960e943818d4d0f2618ca015c2950056230405ecabb147217c44798b351eda3eda015c2950ba2011c05e93dd0ec600ac2f8900f18d24ffc46081631db20a447ec83b9066e3fdc35b8521042a301c30948c189da4a9a10ac95512ba00cc10a828a8a431d8c46084bb12fa27441a88ad100c90a4676c8ff7145d058e2f88c6906960e947108f2106962a6c668402b8be2403c63480d107760784663802b19b204d435b80fb11824f740248ff71d9902f614a93dd11e6011c14a85d1117223f4097895b127e0f843f883eb017a2cb4148804d0cda3d8c59d80f71a2e38b40f6823f01220d1205ec5f1201e31a49ff87630cf20d2c85d8e21189e1a8c35b80bd0c26031c0b1852119a31c0c22c8f6682c70f84026949f0cda1a6c91e814a817b38842f888c10c1612ec76689cb020e02f44c48162989f3884517c5f1201e31a43b1860d1ede2304517495b84e61d8c62780d1077607846638cd9026a1adc46093dd009301244ad84ba989f31a42f88a970e0618cc27784ed1f6e29564798ada945f25144e58fea92fb1d8c7668ff71c423b62460c4ed09221e5a2e8c2950be2011c2e88b1d164a1fa44988b290d72329245ec7e91dfd201e0b7840e8ba30a542f885d114722aec5d18931174e3c3c33bc34b074a19dc8fe45d18be231a42e8893115964a047f745d198d217c47428ad3250a18cc47984ef09da3edc5a0429591fa04bc0238b750ba2223447e812f008e2dd42e8897d100e23f40978b7116ea1edc57e92a316b21fbc38188b9162e29c451688c1052a2b8441788bd293e)) (q (ReplayFast.packedGroup 6 0x6c0bb837918321a8423986cd012a15a2503c02b1266389c47983b5141a1a5c5038a0f003a08ac4848c34941f4c3c93e8e5f24ae20bc993891d0f1608346b992b8940f00ac49988f31c4e0ed45068a07141d283601586a30d9a1b446168e5f141708cc2f74a07a62e2fc44848dd2876b00ac503847325a621941da4a0788f600ac1bc934b26c639e450391ef02de418c1688fe4940f282c51b8a291456283400f8021140e28cc4e487b5111a139c2f891fd08461e7273cc56522e230b488a935a89b34fcc2b291710d9a13645438a5f259a142272fd27d197e4ae2507ca0f141a007c5039067146530468f793632096103c4108c109c4f00ac49981750d361a8435186cd185a447498789091ba6364c7e78dd5a6a60b0488a840c9ba71e2417d87849b7f05d49434db382ea1a6a6c9cbb917623b546c94dab93222ce26d1c34b074a0dc26c9d4211771360e6c1817506f247bc0454d838122024c7ae4d79a09630b49434d5396422ca48998b1e9a9301c403788829a0f28344fd8a0f140e28ac3de8dc092bf28f45408abf12bd33ce19f825d0541338ea408b4a99a3522c5ab496392c61032665c839164532be19f82a0991f0d2c95f458f8a7a14ec2c785ec985f4ee45a94c0f95f22d3469d8b2a980f021c1a24bf9a91a2ed458387cf16c52f6e3508fb30d35278e5d48bad16c21ed44f14a6f905e24a490649e397522ac45d549cf976a2c1c4c2c8311c0d25565d98d3b161123461d283ad15e91bd6496859923ad1a76a208b248b230e946714553966e2cec4188b3c81eb069407a448b96762cf44aa8af6805723c401542b786320a82125c2fd089504be6c0803f0d3d043e2628784807f05bc831402b807e2e045b6810f170e04bc5c6802b235e2e0a015c03f16da04bc5c69303021e2e1c5c28759170229d45598a31005623cc5988a191a12248c60a883f108210444b0895d29422bfc124914918e6252c78d848b0c1904be01f8b85021e2e1c3ac88fd025e00ac498843904962e245c18caf10620adca048d8d25110ade41884390eb20f4c6c68380821f00fc5c28b6d14ea2acc518802b11fa04bc2a99303171a043c5c18c8f0ea2313c4798b31056e2bfc3d88aad075a09247738d4d182a23ac1ff8960856f2cc45c28b8316da20245c08a75156628c41f583dd048e0adc68443ff91da0ffc30642b78ea221344278a1912463054208896112ba438c1c089a3018e083415b861511da0ffe2578d22856f261422c88eb0bea252c12783991a9a080c1d782b700fa0432087c03f11fa04bc015855311e639f45988aff075a11642c887e913c622f442c8c4f19e625f43c3920902ea1a7451983ff021e0df45fc469d898a23449b14591970a09245c4888d0f6e332c1c8455392620854603821512622f6a01fc02b0aa600fc2c889310dea1a745ba8b7316ee2df457e87b1280e0f4c289469d8dea154c0158591126222e401f88fd025e0fac33c88f3181e273c5d4869d1765273e607903914de0f7c4e786b9123e20e45228ac72299303e9758d06939f2cdc931907515d11bd62a9802b0b2224c401f8de30dea2dd45168aaf16e22dcc9ec8b7716fa20e46ee86bd0d7e402449090d3185e10444b09289139e083454e87788deb154c2c88931007e1bd45d48bb317721a7634e8ddc8deb00ac2c88931007e23cc2f883dd0aa622e46f188fd025e0fac33c8a6f147229f455d8b9d17422cd45d3889710723b741ab8355123e248460a90d3102a1a8c360841112c215048aa928d1296122437a4a6f8be2378c6078cd114de17c4528928515262efc5a092eb1eda3b7475d8633102a13b42a68cf79a46277a668cc0f0be2378c6688a6f0be229449428ad315262efc76e883d107618cc87c84ed234933466078cd1174220e45d34cd1981e17c46f1835f14de17c4528928515a62efc9758f6d1dba20f441d8f630c6643e405b84ed12c225744b389db03fe3382607c5f11bc62e745d88a6f8d723b6a338c3571295164649f8a6f11fa04bc01584390b22006436d8c0f044e0b3a2c8c55314de00ac47e812f08724a344798cd10e0600fc9678c59003a00646f189c7105e11bc167820d044e081c4018d79226a16542c892c508e602542858cf70eea1ea429a866d0ce129be537893e9a372e745d18ba11aae2c0a67bc5f10c661dd493c87ab18af1f045b14a6f91fa04bc0158439007e29bc0bb9167079630a61768c1a94df23f4097802b087200fc2a98c2911e64b3c62b816f059e08dc17d89c70d46243446e8a6e99a32e7ca198ba298b32ea45d68b050f6e4b5a62bc3cb081a01cc0378e490bdd30a647e812f08724a241168c0f12b60f2c4e385950b1a05d434b8c571cf100fe47e812f005630a401f8c4f859233cc92088a5002a05d42068c59225500fe0158c291262154c47e812f11e633dc01f8c4f121a33cc668809302ee043c5fc80e1018e44b4039855d2486455444286a31a522dd45b98b2f1a762bf2683cbb917622c3c69d8b4099ef23f4097802b185233cc479893107ba091c01f817719a2024c08783ff17f24a2489680c7082221742ae90770d4634a44918b7c99a305dc23980131f2e102488a8a0887ff05dc049810f17f20dfc8b38e5d07fd2fe60bb80c51d223522087c0dd021e031201fc8fd025e00ac6148cf311e624c42a988b90dea15946688bf90126) (ReplayFast.packedGroup 6 0xc8418e829b105a08b42ae8882831f11cc38d81751b6637548cb412fa5a64d4c2398c2d0e3647a207ac03f0056019c73e893328be23cc07a812f126639f443c925b25a2247c20886a325121024946822d02ee4fcc4ad84bd0bc215642cc412f805639f41ee893328be03d49b18a0d0d9a157493f93fb0d3e04bc41792e71c260e0a07ace7d126636ac33c8b8d177229445498bb1178617c4a0f87510f5603d45df8ab109da13bc4768cf70a6503d64998b8d0be239f46d59363141a01cc36691e924fe1bdc0978520807f00ac033803f11e608e412580f51266063ca2f4257a3fa2c9211cc0f511e600ac499823881eb23cc01f844d0056019c33387ef126603d40d5825720da1a8c9998dbf08e627e41358095063a0b0c490841122ce364c00e8d7d0a16258c114816f00ea1784265853485874c9c8c78833260a2914563867684af0de416141ab97722d045948b0f11a2321a07ac02b1266019c3f788f3007e092c0d5834720da1a8c6df847302460c7412b817722ce03d40624347805600fc479893300ce092c0d5834706f34b4c417906302de384c4b14347805600fc47982c388e61c6c95e9353185a36fa125c667009a0f849228473012a04ba090c7b71a6900fe0158121126623cc01f823989b236ac12583b508b2350c592926d164104860908091012a23cc01f80670056283ca2f812f031f13642f88dab27e24ccc0c788431aca24842148b20831f2ea451e8abf0cee2c7a097c6670ff601341f0913d0e9a451a090c02b00ce04bc49988f3007e199c0c786ef024242ac38c85db06f208e49f982c30812101c93782bd185a1d3a161c41124161d3c3518dab1246092e22c92f48473176c27a8507073d063e0158933007e283485587190ac60de40c793f31c3e47bc4f1912e831f00ac38c91711cf21b349a5412f91e600fc033802b1266517c6d5812f04de4fc426c85f1031e378c92d914b266623b41a5943e831f0d1c50690ab0e320de40c78e1f0592201c105418f8e324fcc11c91711cf21a8c61682c11bb20bfa097c02b0ff601341f09365068a51bc7448270807f00ac03386670fde24cc3a1812f009e00fc04a913d0e8e1d0460c82c2807f04bc3a1802b1266019c3f7803f11e609bc090818f0e320de46ad403f8e8600ac49988f3007d04be3a1802b1266019c3f788f304960244091812f04ae05dc06280f512c5095e048809517e2023412b822514212fc6396867909821e146e9882f185a2fc443f86f70ae206ac490891f032a2ff45168aaf08563e6a5fecbf316222c6483a8ad884d72c84a018bb2825f0b1c135812f19120232097c56509823bdca25812e84d7464c755424b80ce00ac479874312661fbc01f8121031e1c641bc826b17fa0894497824b0f1238bc265942300e92ff66f5826a849724bc125426b84d61304047412192661c6c0ba83790242074c3a49286807f28340c78719007d283638d8d828e8700ac49980670fde1d0c6088ce5012a2834161801b02ee258c825840f089601c4616856917f90b0e6c982c3080e103c403816f04961e1a506c095058e28341918d791912364a6bccd791c3d364e77a84c1011935e64038a1099cb23cc13787ef12663044672871906f2356c01fc563007e1b442108c2c9ab735e46c98e270982132c3c18d5b011d389e7e387889b273f1c3c34d799af21e243c2892f05a135e626084cb011e201c3c38d5ba84621fa403ca57100e0b42672cfa9014e443c7cc8f1519571164643c34b182530460ba8d788e8723cc3f7802b0cce01341f08933182202448a3874306f2049495a4c11868a09c41128e2f21da0a8a033c02b126e019a514ccab14522d825fec4030d3d28ce204840702de05dc72482ce945351145d449f996ea27e458b4a0d858e321a4f1c16f049517be17d85ee93bb1164751411f86860bac08f423b85f608ea0d5cb4108b24bda0c7d209221e44048bb8fa880cf00ac47e8067001f06ac00740678056063c39e806688430b04831882a831f00ac03387190a121c6c37b83eb0cf2063c47984211bc6452c50790ab28be496c6d5927d09b20c049268a0d123e17c420886c111da258c1aa8d39145205bc0bb8695076a205440b842b059e0f7c159820d136627744f193f304462fe42898c5893c7378c24484a30a9a12942d1877913c51086479818f0056019c38d87190dee24cc855945f1b560b1c6c984d9084217c469c83b507be28cc8958803225a0bec8904a3380e61574661882d105e431c71d8a0c884336aca2f84d90be2356c1a588ed08422ea45fa8bb4941f24cc015418f80ce1bdc0158763126623cc507927d2296063c73e8bf924f6358c51488331a6a2c1c57e8d4515f528a65bb8ce51765063e93e8e5f249a4c9c2c1918f123a0d2c22c90c321fa0e946b981f309024b046299169043e063c9084a0f91e600ac49980670e361bdc23d812f261e1a54608847325a6258c4178411141b24847314a079ba61e142c6807490a7214c59844d997fa2e121dacaeb15de3594574403fa2e230649fe803f0d31019e01589331c4e23cc1da8d9300ce496c6f1914b123e1a8c34b8541102a2ecc5dd8d651755019e03386cd185a0b0426c90c708e64d4c6ea9041150d13669a5911d222a1a4c415406798321a5c93f91e909b20054033912505f239b21dac8f31c4e00ac49983b5140e))) (q (q (ReplayFast.packedGroup 6 0x4e4c03a51bb87763c0a290c6650a4101ae422806aa35f08cc03a51a590d648e2272c20d06ed138627084e517d50b7661f88c51a3a0b7413a92fea3472dcc5c886a51739390e7218b9b174e1a945be475fa0fe1d7c4285197a05e0d3c42887618ec223b28c9c42906e1461e82f80eb125600348bfc4c90c5545ee0e7872a9b2b254c4ec85f11d6a18cc6ca800709e545c603a8c5b1c15328e5be8b8d17361a946514c0997822edc6048bbca2cb459c8b28610a2cf17cc2f88b7ea2cb390c3528b9aa2a3088c12c829e9167459410988b30ea63774681932306ca10c447689611e263e6a899c7d90f0944863f7911f8cc2466a0a7c0ed07be19948df814e88af1ed422b511d870644b407682fb00e94466466892ca2232cac6288b1083674aa490741b1836606c41c950f3866e426484250ed8fb646e24d0c5d3043a26844f750e99fde2dea868c3af15e138962ed8e24a16f1f6c82250a7845e30da850c83f10822582849c5d31185424642490a0a10b078c242462f935e277c317502984561e1a4cbc337048a265c24242cfa68e0b3a76fcedf01a9401643788e49bfb4c3490c4ce399c62e7a134d0051bfa447a104c20904d1081610282708b4f25844ae894b0b4e041c814507982c20fea836cb9f1a322e72830c3cf237141465708ad515f94126118878ca07308c4a4a92fca0570bb4166502784620f6c1c05025866a20dc462501fa02631a446288c3212e415a80cc039006a429c53a4333906e0ccc46245a792d2251408385a6a01f1f2c3e68afa9ff70acc40d4fdf818e42223e3cfdf17821f1c5d64fdf9ce63f7c5864ff18f822f04506cbad0f8a2d9a3e0ca0d0f822da27f7cb69096a2eba7f6c3391ff528363df8a0c9fd7013467f4fe597ae2cd2644c8ff19121eb47eacbd7166d3f3e61b822f00e910565e688fe87e7105423f82d507e53f1e96090571292105423f4fb3882a25227d0c0351b293e5e5eb8b2a9f072f5c5974f7996ea34645b94f6197fa2d8c7aec7c517513d6e56b8d3915ed33de67b8b630f962ed26adcb9f16e22d7c6a28b8091b7236c6ad4f57809a43c27a7c90306763d3c7a9cd19163d3d3e68c8c9315d13ce6331901e9e67013414e4f2d90f648e278fc3d5009a33ca774c33f1dd13c56026913c8f8f1f1c5854f0fa762422a0bcc07519ea05e277bd11523793bbe5d88c7d17713b661f2829a9d7b142c29a4e97a55e45ea744c7f323c90ede9cf83b715b139e63ec8dd29cdb40ac7f84e6384561e2a72fd34f001a46f271dc57f0af21cca713c4f90945375659287bf163d36ce0278538858b01c426482c48c47198c3114d9996862d348048b469b270e7c9bf4d9184663cb26c1cd0f11d933d636a886919e935e647583f69ab70c4c4134cf78f661ee45b3445789ce040467490271b32239c47585fd111e1e6c60b845717d9339643d88e505e630da664c341045a0a8a644cbd716713046114878697fb1eb43dc8b6097932f244814bf198b601d449682f90f0d2fbe1a082a305f623925edcbb3170e2d949d48b0895ab0f6c8dc4a338c5203a49b5417382e62f6a507c727120528363e58b608f831f045d74a0b8efa00424fcc0e510fd08e611c801693c72ef45d788391789273e3e287c715f5255627c8534925f077c240487fa60e10d4176840c900f14cc8a34803a0a2163a3a6c3b915ad1d0e2148da28bdf031c7f6453383d6067c0d18624856f301c6c782b68a43037c313450796ae2e9c5798f57165114061ee93aa89174f9c5a74131818e04c223dc459168102f605e840e873f0b0442f882686f323bc0154347857a1032135c88915a908e62808bee825f132c8eb40f59b3a51fa01fc7fb07c23642015c8f1001f00ac47e803f001d019e1da8af2807f00ac49b802b007e03d44798239025e019c499824b1b5631648a58955139e359469d8b0a80cf00fc4798239025e019c0158933068e24bc135912b10fe282c178916684d700ac033803f01ea23cc11c812f068e20bc499824b0fde199c2b886cd0bc2132c2c68dbf0a6a11cc26d80950a161a5c24486f704d50d1e3f7839e84d709ac490891f032a0de48a58347049204846398bba868f2bfc80d8b090c7631cc1c78edc84d709ac59e412f805624cc1a3812f08f644ac441806f212217ba23dc6cd0aba4c848638473063a20b21a3c47b025e21946168803058e20849908472847323cc07a803f005608e45198411087244ac9f892d10d9a4fc41a3882f12410d1e2ae9155230e0eac9f9423991e603d401f802b00ce199c3f7893304721bbc125839f09161784265853f068e013a245d12b24b221fa1cfc7870f0a08ac11984cb12b50d1e8a587ef0056199c27483df00e201cc2b886cd0bc2132c8948349140e1e1429a826d0d2e20bc26d8e8d0dee12248748327054a0d1c5da82c317750d1e8a58921123e0654135834706f329045428ac3170a2dd458385f10856452431d906112c10d1e161812116110b0e3ac881684d72ce457b87b70915092e5dc8bc3161e2d04a4c8bbe847311ec9b1418f97622f0c5878d57177d03d601f802b00ce19e43fd88f307ba39f44998dab28be03d4125818f0472378c26c83b50be23b6c69c92d10d461bdc208869b25ce0e0a11ccb8d17722b4c5498bb117862bcc2f887ab02022efc7b68ab11d6a13b438a8cc8831f04bc0c78325062e) (ReplayFast.packedGroup 6 0x2ae459e4d079a0e2c042fc86869a0f355c8f08ae8986b2bb45ca8b3b157317e469c49d791ee2cca167c6330c6a0b3c7148b750cab23dc59742cfa1f21a947c487050d0e1a1439a859f02be124c0f0898d15de275c84684f281e324c4499832b087203c44e3882f059e195448683810706031c4798379041a23bc4788e41071e2e245c187ab187d0e3e7208eb11c1e30a41c78ab898532b9c69c8b3495732dbc5978a2b9c5200b21c7c38f16661a94694438f990a2ba45728aef18f21d448a7838f0059195651580f1138e21dc4308439059e0cac97383cb121a1952515c4391de10b3e07889c708720b3c62d887501da44748448919122b1e0c31542cf859e03c44e38a2b122a271c4988ab910fa301e2ca862095732fdc523c0ed0c4928de0768bf6922b24c4029832b0872246448a86610702447402582071c92219c166831b054128ae07889c7087244d420681c9121a0e0c88e91030b2a27fe485929293db3b543cc45a18c4218942ca88b0859f03c44e3843900e6243488e40f1865610e449389c90b4203c46148df881e30b3c10382ed01e2069c77840f181e201d41c190e30b26245c3c249c98daa0de2195c43907be0e0c073905d06f203741958381040e0bb447989c901220b345fb801300ea024c498855b1b6220924e4c17b12c6491a009c08f011a022c009432b8872476c89a41638d8220fc48f40a78f7636f2043ce3b0c1900ee443812080432184792401f8bce1fe429e40178fc2291a00ac013010e35a2009c0150026005c010832b216223cc8878459002a004c00b8163003e246c01d8f99075a23bc053888d0fcb1edc0bcc2491b4101064748d50807701047d48163002e0054009803b07ba301c3f887e527e50106478920900420cac00b8015002600ec76189331b960104479910f06961d0c6b380c722020f84335814a8083005400980171f320ee4515834b08b23e644778c13014d008600a8013002e058c00f88ef014e2234478872d0026005400b816302f2526c47780a724121c0c020803b00421ea42c7866d11e627248808d39221d00860bc949b0e5a1e3c01089c991e248240b18015002e004c020803b11ce17c42fc8a3713da19842c787ef13fe42ac6ae9292804323c490488c10e0605e400a8013002e27240108f6d0c6a2ae43cc8c2714552ae6a4d872d11e248240b18015002e004c020803b0ea23c643f7858f0cda440469c8a2b91e628aa0bcc8f124120054009801702c6007c47792bf014d058e4788015002e004c020803b02c6526c829832b0fea23cc88792090e562ae4330853b08e6132461a89ed0a66341c0bc93149a0f005c00a801300763b0c30f90f1253244020bcc0130d3618940cc80c71bea05e49b192851b9530d600b801500262ae40b1949b0fea00ec020866120a60cac29e85c31b76432a55cc8f3221e482400a80170026010401d81632936414c1958a37157219b464291009573005400b8013146e010401d81632936414c19587f50a7a23bc2e1802b1f122ae24fdc7f511de08120b1c8f3002e0054009803b186a23c47fe91010cca058c4fd89371a0d058e478920911de029c27388f3221e058c8cc4ffd91e23ff490450dda752239c82d4ffd91e6443c94c90dc9a0f0f844034c35802a005c0098a37186a27fc25a8931126e372c7fe8f9f06f227b261ac50d11de1fa461a8fa929064b1c45e88f3002e00540098d06a58f005400b8013146e23bc0158ab91262372c35785f31afd30d600a80170026432c00b88f3221e1fa421494851869414e3339052a50b1d0c7d450538fea414a86ec9370655021e00b8015002600ec043890311fe0e8c3d490dd078e0ef405389fb1f521eb414f82311e31437600b801500262f5c86e4ef38cb63bca8f8c06f058246b279ec5fb1e79465e2738dc691c703dc8f242058cca01341f088070126024489e88e3230208141515081a50a2e327ffc65f1eed025e04b805305312b161dc8337043211641a58d4d08fe09044768425084e2b141b987551ffd033e06786108c9b19341ef814f01d64202889c0ed22253c862c98387268e187c376489986a6226457f8f21170922661a98d391eb63c84575480f8b7a14f23b4c549113220523afc5f300da247c30682e7032216044ae895100ca25ec4e88a05101e1da406a8367232e1d7c4764769800e02c43b484ba901f17cc3068581096a129c428919701aa02c405788ed101e47c28cbc60d0b023dbc8cb89448b4b001c05791f10cf616942a752c583be061c24352bf911a1ed4a054a0b9416507295ec5930de14aa632e90169f67105c7d952a786f22e6a942d28515e54a9659a8ae71a1a2d2a942d28516814a8e5c08b8d0d522dfa752cea516814a169428e36a53b2d1c94cc7031c6f38dc6b352918dfa1cd2943c7031ee14a063858f70a26f44dc5a0527b881a101c0e490c6a2cf113420392789c1f383c8b38b6ca4f3114c9c64ea39d462d0293bceaf26860e5a936cb91173620e45ca526188b22cca707d1671c1d497e5718d55170149760f08ae0a4b305949805241a096394c2045217834206fc0f5520f818e1894906c6a31d5146ee8eb84089bfb47246fe91bb163e371c59251c996a62d346e38b4ea377472429391baa4172cd45888adb143a2caa8f4cb1d166a479622c8590a22f1a8c88b51c995d62ba46e38aeea37b)) (q (ReplayFast.packedGroup 6 0x4e8c91b817501822f7494783dd06fe4eac895933b0992130c38c804b0116329c00a4bdd86f227fc09c92a911de104406388f31b56368c6a94a2f91521e9a0b9cb350e062cc2077c1730d424bec07749ff827224fa0b9c01b012605ca162d08f243907ae1ee8bdc82730de409c89fe8277069417c837f088504e609c93a31216106a09cc8f1145e04e436a81eb0cca188420d80e926422eac06f84a512622eec5c388ef1bc62ecc3d591970ee62d9441782c523b104e6517813b11e2199420d80df027224c462b8bad0ea628bc59289330daa2e244778bb5229640245b382c523ae24b44178cd5102a2c2c2a0949f0d2d315e36a81eb0cca188420d80e9264107ae517813b92161b548af4139921624cc36a8a2f1262188420d84a5246e05bc0ba8fc903d64c84477813911e604ec4788e2d251620c47e08db518ad04ee62c88311b6a49c209cc41b145e1b5431092371f9204e409d893302ea05bc0f588f311e2451a990c4cf18b64762190c32104dd3da649b8b3482f31e3c57a8f6908b205e283dc289169d3676425907a8e9b36743a68ad89b3b0eec1e28af481eb367407a8b10a4a72cd49298ba0a4432bac5c98b9f24422c828e9c54923a54c6e13b8af8a62f2e442f98b72a62b2e1468b8b86a623239c2fc8b5d16022ccc9d48b92a61b2cc42fc8b32a60b2bec57f8cc1160d4c0e93c944282371a947cf40c5818a022a01ec11b00794c064778b21069626c297acb850e162e4a52eca5d17214bce4998b4a942b1fac50a52f1961220e458252d798820dac30952b38eba23b40fd879a9f8f0f6c9594285875a113c19b8f890e0a17242e78fc712ae2fa4019824505094b463d487b70f1a08c4586500d8b3a4032967c70316313e9e0738fa6a59b0074a3852c7898a01d295ac7ef23b6443c220911ca50b08c485b8c5b12524aca927c1d10e5522667198898a48f0d0c47252098d461a1a901c0e723ef0f441c14f219e4224b2070c0e10115476e43b94928a4b149492751af8f9e34d28b2c5bf0e5545568d78380a23b0f7c8fb4ee590b23b9288dd1d71f7d443e3f79170a20743bc2dc882681b304cc09a80ad01b1440645288a70029223e3d5888f26b2230a878caef167a2ae45c44829812620a286bcb1b22b62c5a256c947095a2522866c8270b7220aa865c469219906a607481a90c4942c633283df01d6052a2c7cbf71b0216245f88ff28a1724ac638800c83db19b402687fb256a38b400d81ed0126142c2c750138ea212bc25b80290be631e44468dc711da4cac0fd867b0d0a404c05c85a3129626bc4ef854f1062503c6188cb9187542ae3d58fc11b6a21142a7505383f61eac3a886ad0d620b744b0906f134e1ddc97f836520a50b763d593e5108e0b72829c1fb25fe0d2c1b0905504a53ff65b38b6b16c235945b14f339e662d6a7ccc40d080e072423949c3a1f234cc7b78f590cf61a1487d87050e66057c2ce89c29e67353c5c44f2591de2e7a78cc6d700553c1632e8e410c4a3ddc778c0e301153b667078d5b22ca4e8276ac2c908193b463ad8f04856f0d1404882b69d8713347444e5f897e14d25efc4d317be022a720d1a7240538ee0e0874e9c531e1c3c28233099e01d2506c0ed0dc218923e0cb330d4a2cd2046c8891781022e045808c811f23fc3e08a0c811b023c04680149b972bc45cc8b3f17162ae63858ab8989b01c40068c4c9b7b03b43144dbb96f61abc5cc48a9915622a400a4db18e162e6a6d0cb4d1a2a2be26b7cb4f167234345754d6992462f126a8cbb10f862c3a68dcb9717122bbc5d18bc30df2078435487349a0f3ccc76c4cb381da01d2642c669009a007a62fc86b193130a60758c198cbe40424fcd1c118c12466109800521ae0dbc0c88ed0922f0f3c9d58df9138d17b63f98ad48187470406143d38fe6320a1c7d13724f211fa167cb3d166e1eac59c401380261e3c16780ed07a601cc82f85ed071e4e4c027890922790e3e3c782cf01da0f4c03985ed2236244489e40138f1e0b3c07683d301ca0e3c009822718350f4e6fc8075180e24b21c7d05f097e13d43108df9071e4e4c02789090a750e3e25f911b122e14ea167d05f01e20e0c1c3841b0c4a189c88d8df90dd212fc11389170026200c049817d282903c621c8933126203c400c801b059e1e3c60c8c29071e0394478838321c60f4c88d8917123201cc31389f909a605c44018829812a11ca1c7cc19059e1e3c517893112660cac62f80c711e623c41c7882898330b3c3c78a2f01e2006c00c893112660cac21c94a11832013c4788d0712c610246428fbf10c223cc484890b08e61e1404988031965341e21c80f101823bc2642c439081a0f2c0378c84859f23c41674c8580e60bc437689c698bf28bc0788019126610e4871807300de1bb472f42cf859e23bc5c2482996fe2e047588b6d0d4a497a167c829059e3066078843901ca35bc1c18233123237e431242cf865624cc0788a2f1d6202ac49883eb059d20a64998a2f01e224c41958439185211344144a2f81e2006c00c8379139230648aa8c5f145e3c8a614c0f1003210e463580c11c46438a414ceb101560fac41482cf91e6383c6148e0f059e2b945b78c85166520a600d801901ca35bc1c190e307ba0f4c48c807305f60bb443f862524f605440b886a308e602542b388291a3630d46838b9715de) (ReplayFast.packedGroup 6 0x2dd270fc861105e21641628e1f17f240dc87b9412a06f06ac8a08bb5164a2c2c81b8b3ca283450457b907d167145064688bf302f22c8287bd411111a11640908af69c3f216443082c52242323c5d1882f1c3d323e5e1814f164a2bbc59e8c8f16f143c65c287b715fd41ae6608b5c99bb2c6c66e8b489fbb529c9d286351982040456f4f058dc23c123bfcb3515ce34e45c044778456082a162c8f3058a39f443184e91746418c4308859105e23c423b877f202e387e48a888d02422c3c57e915b160124565dc8b75104348ec48f477f81da1b8432e8915260d11de43182c509d2218489588f121022e8c831882f08ee3f742044477858a218c27488612256387c47890811746418c417882920d60b1c4108473039a4964045877f260e03b423b477f90c242045d1882f0f061dfc2518509223e11da835c863058a13a4430912b11e242045d19063105e10347eec19d222611da70fc2c90456387c6be8f989b7b2e345dc8b9b22ae2daa698d23b16e90b16430882f11e639f416286a3123e3342162cba320c6218c4308859105e243489387831b7a34c473e82c488ef390c48f42c591e623c493c8cd1058a1bdc97a8eb120d6170c8588fdd111a248423b88c6a16323cc478814f202d41ae485874e858b23cc4788921082244741624cd199a22ee27eecfdd211e2d3a80bd0f1172d3f7644691b51186456c733c7b716012e8e4308ba310b224fa70dd37925ed379e5a18b4b257e2d1a6bdc3b1167905b60b6808a9abb44a40708382998708949ce4ba390c22164071893a949f159426380c281c7418c52780e311de00ac07692a8949f219443188b125520de2071c865185a418c34d871711e623bc0158e1b2552031c0718861105e0a448a08b288523379c93c80f523264bda071c86520c605bc1488a4f06f247045d18e1b25523c1407190f71da9293e5278cc30e361c64831816f10ca30b400a869f21960a444308bdf16522f1495789029987218442c893897bf20bc4108e1308192e8e527906302de21948e0869f20d62084207840d24960744633863f0e55293e831816f10c22164432908b06f224ea148d06302de219414888210d422194831816f10c644ac4b18e5d149e0052148c2911985293e527886320c644ac9b18e67034e0e0c1cd882889cb24b43c6841109c9255626089548b1f1a347e8854e84af0dcc3098f591ef5053e477814f00562e5c5bc825716ce2ed47ee85218e1635120a7c8ef176a07042908b97029e49ac5d687511ab9053e33288f3167a053c5928521172e193449f86650a422e5c0f581c104ae23bc09c86d50b1d193680b80c70e8624cc5e14521829e2c944798b3d11de2ed45658a490a422e8c4788b890bf224cc33b8bc28a43095c5b388ef176a42d47ee41eb81d21b5c31241c1829e2c944798b3d03822c2c1d3834b11de47b20e0c14f164a19943108a7703d62eb44778bb50ea2189c06388f3167a0d2c0e08bc311e24a4c5c4914f172d07ae3f88dd3240a1e120e0c14f164a23cc3a18b3c829f1994075862704ae23cc092814f01d60f7c3328dcf20ba07ac116808b098606a403a414f8cca006400d852124a244fc118859317bd049607583df00a2053c092864d1bb6133c82e945b0709049685883df0cca35ec0e08521244e04928c3c0eb25d943567f98a9121ea209267fc34b0ea20e9c3d88f0a84af3fa490e87fb009a0f84477838b25162e5c12b876319fe44844788b2516f22e241a590d484af4a2c5cb838b243a01348c388ef176a2eb43a88257251e2c944788b89229e0d4c48f892327aa20bc54a8411224a4a3464fc271193d4a3e12b8cbf230d4a2e8c3891b0cda23bc015928b127d095e8c3891b0cda23bc49f8257172e00ac945d28f202e2c94063874284af461c35188ef176a2eb43a8866d0d5e2de44788b890bf244fc12b521d961623bc5da88f3167a092490e918728264a2c3f790fd164a13a489084cb16f200ac3c28b97105e456a945ca491596461c58588f3167a504c5d6891b0cb22c944778bb51a7622843d88249075a24fc4788b891eaa2e5c947802a9eab1d448a7835506ae0e5c7aa8c7a8cb30eb41a58658a43b23bc4798c2ea30f461c7ee51ed976a2cf4a098c12a30f2f0c477832b164a487431692b1176a2b2c5458a491eda23cc59e941306960e948f3432b8c5a19b44778bb5256a0cac5d68b530ea2461c47991eca43b23cc59e83a5069623bc5da9121175a1d44336914f172e106c6d580c708220dc28afc441070543565458a490e1643045e1893317461a947604dab8cca04e436a841b01d2356232cc2191b4519361ef8659227e19343a48d7a9b4710a41b74cd5a38218843129237099222c2653c0eb20e5256e478895b27b52f7649b83d6948b077c39c495b91de378c44b889f158e29144ad918311e62cec86a834b074a4d34924495b912e0de428d8aed11e64a6459d451b87ba1994075913f1002146c1c24879a4b6378c8a58ffd192a347c5da43d782720de4477887907460f741eb8d531b560d2c4ff92a9283a031c252919317b9088611082a290f304e449f887906f24aa4a0e86cb274648dc0608ca727264a344ad84c30115329e1bc941d027223bc252925b1aa62fcc5ee4c579fe637842d6804d25412f765df8bb117862ee43d58fc090f304e443c837913fe507400892a90d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x402c39c47dd8fba2d2648d8b4911de278a5a4c91b11ee2f5c7514b47926e2a9a5a1c8a901121e9a513cbfd1eb91f765d48839176506360938abf147a2a0454a88b9123624dc0c68a6900561f74902926c93bb1abc902418d952a24dc4788a8d152a23bc48d88f31d462ea40938bab108228f45408aa724c627744fd8a3f09ce3744639810904a22d0c0c6892293bb2a3448d8ea317522afc51e8a811756289c978824918e6277427784ed1a9a45241cb8357128e04244a58be921420cb484c4b4584ee00c25a1c91b10061a8c3ee86650c4a44fc06389150e8627323b0c3550ec12b7645488e4954f2e7441c8ba0951b2e1c41c8b8294d32ddc41c8b72947f2d9441c8b60944f28fc5138b0e947f4bc4513c3c7075a278c4e6c8f31d4524566658b1e90072bb441c8ae88fcb23c4477802b1c1e23cc490891f0fca200c2088195112e1d641618edd06a60d5c40a82a505b207fc0188575122a28d455b896513660acc1808f98922b15d4357854b155e29c45168bfe90072cbc8ad8b328fcb2ddc8ad8b948ef723bc01589148af700c46d08b54895b1ccc39a857d19dd0db64ae806b04361dea031c0630b0615ec2568f2706d9148e3ed80a288af00c46548b5486571e1c714823304563c12018c8ef006101063848dc48063115c5a2802b1692200c0208add00620cac5a7888d0a4623cc5959279075e1f9473e8af88a47010456e8457168a2c4c6638522808323cc59580311172273457c83ad169e09243db888d00823532018c03116a5200e35786a525e62d5a018d22108ae00ac5a48b450dfa00c22d2c6a52119115e479832b2242115c57c8b2b0b4a2c4c1d69279169e092409288f124ed16965a7845715f22cac1248b2b24f243f2291c8f1168d115e4798b2b06562d3c8908b4311e22d1c22b893716964a646468add0bf236ac5a44457865623c45a3912116862d3c4798b2b144e2a9c5a985231696169422b8adc8a470cac890862d16a636645a7432b8a46488447988f1169a148c1958a3f168629a457c8b4f165609243d88b47144e2a9c99f8803229204240838cbb18f529a63fa872d16562d1c102929915b928fe4788b470e0623cc5958b4f169a1d445138aa70f5e139c7eb86391f224f4a401cb4f1656092493c83ad072d148e5a78b5327aa2d5c2918b49169e2234479893316962d3c5958c0f1b5623c494e8adc8a472d3c9ea8b5725e61bf42918add11e22d1c71b8de68a472d345a98b4f27aa2d5c37e888d151a1aac3d58f29144e2a9c534880315f2303c9e48337267e3fdc47c884711922d1c75b8961147e23042914a8d969e22343d58f29144e2a9c53487350e6607840ef81db0b922b7482b8803118a2be4423933f1d6d0cae5a2802b16920cac56e8a8d16961a946cf4f0d8dfa1a942f987ab20261832195c8f1168e0cac6f3c8f316550cae5a78b4d168a00ac5a48521168617cc3a8838b23fa2c4c6f38b571262200ca1a832a9bcf2d345138aa727aa3a649104d998e5a379a4e6c8030b4a24fa401c5a5169636ac5a48b4f1262200c4788b47216a2d0c89092b51399200e5a7893116a622345a691c918f2136c11f88f10b4a0f845a78d99009a19b43fd853b100602541a245a59b562d245a785a5123624dc5ab8a27154e4f544798b2b11e239f45a38b130bf219da6d5c02b0f2a19946978b1316ae23cc595920f0e8534be33281eb07c204e46d586d52526106c9fa8bf70276110c00882f522720a8c0268ff28f2b146c015439591d21e541ca4cab877232aa4e6cb450e5a23c41f08b471a5e07b20ecc21303b240ba2d2c93316ad00c630188ef006223c478640318e5a24c43fa80310b49249625d89cd0ba916965a68b570be62d2c3548ca4806324c45ab85f316961aa43068031144e2a9c75d84af1bba3054492895d1312276c2f986870d0a16940af807f0a9d488649b8b4aa43b08bc37252058ebe00c28dac35101960dca0ecc8e711d607628a6c9a904a912b67b287750ee6084c25647bf966e1efc59e5063a0c638a20b2c64b233500f601e81650189447e32f86251eee037a7eec50f0c19265e1d6899685bb018c16e4457875e115a74ccd652299361e6348d869b7b18b47ee488f8ea2223a4fdc93713f527b63d992d0811f23f404748db8ea227b23b4c34b27a10c663ac876882ff0c6446d417b8f564f92072c8a31d31022e072808a82d705ac045416582ca022a0b8c1710115036e06d808a81bf037c04540dd81ba022a0bbc17701150306060808a815702ac045401b803605ea00cc01902fd346e00c817a99bb2c043578afc99432f8c48087bb16152246352889097cb03a43708ca08df301345f242c59746418c4308859105e0b1470f86f911e224fc66e8b2917722e6c5be8b8d0e1635145b588f308f62d048f292f701ee079c7164cdd97e6435a37cc8f110ca418c43088590df203a48ff893e8df3387c88f82c5174621948318861105e1be4370865d1e0a18942d088f3018e069476a80f51b7a149c8c98cdd236a17e458c46f991e6387c88f82c51746218442c882f01ea346c902921d0df228d455b8b9316662d7422b8ae4a43b4a8c5ad8ce799ce2b8a37cc5f90df23f72902cb1d17e62e9a8f6c7b51f5d46d68da8bf3163146d67ee870b17e62c6a88fc7f1223d45060a78aee9c3f23cc70f50f79602304c5c95037a442) (q (ReplayFast.packedGroup 6 0x8c01d88f309a2174466e8c55106604843bd45d1972a1abc5bb44d1923e4c9c80b8d9716ee2bb483a8b86850b23cc4778284871f1784265853e866739945b642859c3e1fbc3c38785046608ac19984cb00ea13044148285225605ac20442858076008c1424333805643bc9fd4285806200ac4798e3319a230bc20c828519ba318a142c33714c60e3a01dc0230fde00ec14288ef1c3e00ac3c38785099613042748d99233a047404a90ee850b23bc011803b0fde387c01582578f0e1e1452b84cb09823662011c8f10fde008c1bc82851cbe315449987630a1a383c75883330e9a1dfc2688abb147229f45c78b0316e22b9c5c08b1d184a00b435686b101f6095c2e88cd889a31d34707891b0ec6296435b86bb0d4a2adc53c8b0116fe28d45cb8b9516362b9440183371ec603ec397825719b22e4c26888e9094a44cc2268a6e94b31d347078b79145a29c457e8b1716da2b845b7833703c2366c355873914b21344212900086670de449987ef0046397c62a88f3029e31a46b18333165e2bf458b8459074e0cdc2684333829e1a945808b9506662c6a6b1c14f17422c0c7338b7098d324cc3f7802306f2397c4798eb1029e31546b18c6917422c0c733c3331639397e89c886114ae1e14881882a9ac723cc0a7866d06f224cc75880230fde31a470488ef1ac5382669984a50e6651747b84c699c1e2cbc5578b77145a29c457e8b1716da2dbc22c83a7069643f485d83370d0a2b44122909923a5135e6998c6921f63d647b784d71d811dfe7588e0f009e1dfc5b88ae71702331c58e477fa4be1cd439986330b86136c29c84a50c1a4972142c023006224cc13b40238fde03c401184fd0271008e3f791db221e110460d87ef23b6443c0c0820d11e624cc3f780f11bce4ad428688f118aa00c47199279202e383c758877f0046512480c82850d4a134419b8b00850b3ac4767873524be07847ad8adb050a2b926f3d13910c246743c290ef0996130404a811d1b313276075905d0c4e132489549f987be00ac4fc80eb193a41726e2c22900e936ae312862101d22fdc8ea413383c20f140994da18f16131c0454d99904e20ac2dc856699bf3a7445a4915880e11ac23480148fcb258c00a403b8fca180c01d92a7029e1f94301803b11e624544778ac3805611ec7338b92922b23bc73e802b16364fe45ca47e58fca44845be47e5a242053c5bb88330fca1dea01dc14f158600ec3578d96807700ec56186030be619e49f18b2906963b7447789148077053c47988ef1cfa092c357803a9587053c4798bbf0d5e248c2148b2311de39f401d433384e604e419988f307722ccc930834b11de43da199c8f3027236643b1891b18aa23bc35286fd0be61a1c3428ac31dba52642a2854b0eb21edc9958121069e2a8c511833707720ccc9628608958729045618a85167250441a583a707220cdc1228cdf19d642e48e94d99971e17cc47992531e49358e8788d629aef03c40184503812a140a688cb33165e4d246998f890cda013425285c30a7d33be10690ea995b17cc76e4c6788ba075c90a445189b6392a07fc0ff08a13156477914a983b507c5dc4c0f967a2cec6bb8b389693228c4134ac7958e258c34d869f0b6e0052563c175183919361bc864d287121e665688788c9b19743268fe8954f3f249204a95870a08cc63383828527035c002829294d337e421f8df904660e1c6fc82330dd2316c30f878a947f27346fc86d5124e08cc790878a939b271c8898c5a810b01cc43a808482f32c8457a8b250f6e05e2470c7b104924cfc7aa447ba29600ec66e8d31066e11ec35788e11a2e2dda23dd3cb172900ee23d8af716722cec993803a88f711648a5891f10662ecca448b0882f32c8458888d102f106ae23d81aa922b2ee448a8bb492b733e4596491592362ecc6988d9690072b940688b6e8fbb0de486b4211966e2cec3a9818d0fba200c57b893711de2ce41088b2d0cc21dcc48f84a50d461882108cb350ea6299455189150ee6344448f8b3102e612a435f82110bfa330248ac773123e129488b4803922a06341ee8802922b1f7459b8b3b031a144c401cbf316211f7659b8803166e2cec0c687dd0cc224dc59a908f1bba00c43548b3317e633542808b108fbb2cdc59687af0fb9200e57b87b10fbb23bc59c418d9236303c4f189cd1236303c4f187dd169233bc401818d12b628fc54a838b14d2245432c92f111e227ea534c91b181e278c3ee8cef1006256c51f80eb07be0e0c630841110731a8c49147dd92361f745a48c0f13c633bc401818d10722b1c54a8c5514d223c454689371d322a9a677c91b181e278c478891b181e278c54a8937154e2a3494c89cc999717e438680ff0c69329e1ed8ca6981f303c5348d251006256c51f8b49152a246c47f890317ae1ea460583a3077a3a8c48a8c7b154e47cc47c8a8c98f701348a885e70cd239ac29f849d01ba4b6c0a54c0f92b628fc5a48a9511fe1ea4605890307460f241de8803122a198c60744f789ee397a607ce09009a03ac8df8cc920e6469c9e7430f8f360c3c3cb495b8a1a2d2448d895b13c6289c47f4b4787a241724adc95b11e22a32008c0112839256e3ee8b491bc6246c27388f31d462d1c936919925e22f74553929912b6200c804818c968f2a545a390b50fb92ff606f814a96af13dc25f8f389697) (ReplayFast.packedGroup 6 0x254416d8fb507f6118c33f8160813f0d3420f83751246064c6288583004a3584017809d11da027c1e180c9151e2ebc83f9382813f0d344768c51031a202420f83751246064c2c180251ac204ac017809d06be027c5d78a81220a34f416d8fb511ee0fec5d480af0eba1d6c4a6894f131e25ec4d9846104d301b406b409f883e248c0c98c510b06009404e834d206640bc4a88965131e25ec4d9829327661abc04f41f7825600bc6698bc0825700bc04e841f069a31444918e452006160c1348603078219e435a81f71ac20dd401280c712a225944bd89b305260f0c0958ead157a00b45c541f78782107c45c8e452006248c6288583013a1ad4013896513660c2c33f899f069a23b410781f6878309a4301841f124631442c19003013a0d7c1e98ac3004e13cc13983c104ee39343968f9a89e70f4c5618c511086107c49190031c8a2e521e9c3eb06be246c01788b918a220bc421841f12461a8c13486030b06400c722809d069a29345cc921f175e4c2c1d583d30a461e1c3c284f3041a133c7bf83750e5e064c4a889651f3625ec4d9872d0526049c31f867484d302740178bad149a22e45bd8269134626241ec89f5083e248c628834d041e2dc454c8374975b27d445c8c511086400c20f8e4512462b0c1078b9596e206249af830b03ea42fc4d74b71804e3144421841f1246160c8018e45013a0d344a889651006263c4cf89b311da087c18580bb03ea4ef204fc3d9083e248c628834d0c0e032c4768161036e027a561c41f124631442c190031c8a02741a68d6106ea0f0c012819312a225944c7897b13660a4c54cc607019623b404f846188c2118c54c9078813f4a7c95d809f153127d620f802f1172248c62885832006391404e834d0cf201b435a8dbb145a29c44a8896512c225ec4d9820f13ea35841ba83c3052527d620f89230d6a31442c1809d069a27d45614aeda02a4a7a185c41f069a0fdc9af830b20292b0e40188ec957b1a8c8328dba94cf1d445c14a55951e29345f549f58cfe3c4c0fa935e90070b9490881f687530ea47d8409f80fa0582017c34d17e6114c65f882f253e4aec152809f10061d8c0c689f511de00bc5ba802b0ea215cc5b7402f869a32fc5f9882f08a64a7c152809f10061d8c0c689f514ce4aec0c485831f6a02741af83eb157a19e40178a1b1f361cb498d402f88a62fcc4018763031a2af41a68f512576054465f86a30d3e20bc94f82a5013e23bc3fb876308a6107c1a6835f11e623c4413888522021c6c017862514d6031c1028a54805f0fac3308665005e4c0c8049218957b0d3465f8bf3105e114c94f82a5013e200c3b1818d0d46107c47988271056229487786210c5219940638a55a9220dc24fac41f0c063f9c03689f5169200aa4fac937171d200e04f88b9197e114c95d818917e6160c417834d1f6a027420f891b1006314c622837112ca083450188511012063479589f50c06181c0158edd1a6127d65f9809f11720d342298fb5197e160c04e92bb0312200c629896514062144622929f1022267c0fa821f04e601944fa89d3997e114c95d818917e6160c1a682e911da1cb433f86c4900732fc5f9882f013e200c1dd83a50d460d3420f8a55126e23cc5978b37166a19947d28b3309e61892401c3a51236180c49b88f31d49027e65f8453257606245f98583253e0d347da809d083e027c01280af12ca25844ae899f136625e44c4880313a62fd455e8d610776035c8bc860702c201f454c88ec957b07d4107821e93a72de480e914090072fcc65f858308a64aec0c4834d1f6a027420f929f013e00944b0897912ca267c4ae80af018e1a8c3018de501ae0eec62281f5041e087c0fb88431516360c5c4409f86e20dd41dc83bb004e07d48a0896517ea200a04ec09f013a107c22984828ae719fc47644f3818e0dd4106804683ef1dac0fb448f891e3d32248c4910d0a3dc42b98abd0b4612ec4e984f295271fdc28d804b19912a261e892e694df05dc2064a5da3821b5c8534a5987460e0a051c7e101451bee2e486fb0e651cbe397804691233d0c3958696904329a471e46ff8dfe2242401c99f043d1dfe2ae88670db241da3bdc6cb1b7d1d3617c81a500e91cbe112822f00ea05b484545d1914e209c15d9242866724fc477833288f729745748b3720ea2e0a1bccaf316822e34080802d254d0cce39680230a1a00aca2f833306f211ec2e88a5115262b4c5878bb117362ee46a88eef066e34d499f88c9108a211c2cf85d313ce27a44b489490d62055433d45d1982a42441258abf17222ea45828a3d15124c5c35787b71b3a2324806868488f7517c60e888d04962ea21bcc8f10056053c47990168667008ca2f802b06662a2c5248acb16162eb45cb8bc3176a1ec455687510e221c3c3578ee7267e25a49a0895c8667008c01588f104af136452e92f50e1635945cd424b9aca210c410403ba0263f02011c8f300761fbc1bc802304ae23bc162402380461fbc477847b0666092a01dc379007513465778b3d1a1a2e2201dc8f10075092e1258ac3172d11ee1258b7915fa2dd43db847a8667092c2f982858d5e329201dc02311e600ec1428b9b16822e3455c8af2850b008c01d88f3202e0a1449f872d18aa143426883330ba22c045bf8a35172a1c4c4198337207e231a2e8c70b0d5e365c5c344d1850a))) (q (q (ReplayFast.packedGroup 6 0x393c322896500ca26cc4f29047103a33842a0859b112125ae47984e9126e2cf24afc7e910f638a2274c02b123623cc4788b31136223bc45c899122422cb495f8b350cba13a45888a0d1c8208cc8ab8b330f424aa4a0e8a0b008e3ddc83182fd05e2214604593a3108723cc7cc8d7d080d13a6479891b136222e44c8802b11e22cc48908b2d257e2cd42748b33283a133c95488ef0f421ed4273802f181e00c407180470e9a448a274c02b11e623c459889b1123622e44c8912122ae2cb2015c91b11e626c4477802b165e2ccc3578843165a13a44c880231cfa248c2148b1089d323cc2748b1111de00ac59790c1166513a64798843165a23c4477802b16622ccc3858b2f0d5e318c0188851166e2854274893715b6355459a485180aa26c447988f1165e2cc45118e991ed1210e47988f1166223bc0158b330e162cbc6a289b090231ef464a47a591e62bdc4788b311362246c44288ef22422cb43de87a502e6325447393188f4b1974a0c86251eee133c92080c111620af41148e9d24e91e86365800e8e3f2c7c65f8bb086bb00d41ae471d939e3c2458246c58cd236ca33fd1a7196646a2338d1a720c914be2978b548c872d545db8baf285a2cfa303c7bb1769165e1228251160d147606e838288c30fd41fe81871f4500e638e871f002900d601c8a8f120600d45428039151e0ec447b8a64807300d44778a84806f21b47304035806e00d453a8039151e0ec47e140399f2600de01a88f114e900d601b8a790bf200d401c870b0c7500de2308037151e18b47018a6d0a3a4064538451d806e2a3c4b58d19150100de3c78037007200ac230865d0d9624dc545888d0f3a1eac3da8a811efa29b2230ca7d0e0600d401c8638883f0d5433843c382da0312185c8971562124c40a42e5a59e2c7215bc7a90f0a2f1a064c2c9058205c40b3855b00e902860488093122a3e6204dce431d623dc492f407b806200bc70d40799b622e3203bc9e50a9d01663d282b680af1b0475c405580ae015402c807700f201ec2308acf05ca31dc3218ad306162adc01580c901362aac4b583c30b2d026e1858ab708c22b3c172802b019250742528607156601dc03c805700f6015402c8c7701360284273851c8193118456780c90c0e1b1455943c388c224dc567430b88c22b3c7ec80c90c0e2ae455940c98c862b4c03b807900ae01ec02a805905ca31dc2308acf06162a6c54b80c9155e00ac55b86af083e2aec49b8acb1aca2afc4918e7d0785107e3038ab308c22b3c1728a97019200ac55b8aaf01423e22064c461159e19941858a9b0c86107c565893711e6032455187a1153d107e3218ad300ee01e402b807b00aa01641728c7708c22b3c6b2867f083d1f362f789228f43190c5698429074a4682362cabb25323f62321c64308c22b3c4988acb00ee01e402b807b00aa01641728c77083e1eac33fc7b5157e4484555441f80ee01e402b807b00aa0164172841e8c87118456782e500562adc3038aaf156602843218f891575190e2308933159d181e230902c8b2f257c6b28aca85cb1184172452394d218a4267800d070d146e0b5807489e7197c8ff80e91c81118e17885a088c31184481423d879e08f2230c3b1154601ec03c807700b2015402b88f718ee23fc3d483bd153e0e8c1858a9b1a3246e455f44459a7e46e21fdc0eb1b9e08b48ff430b87f60c2a20fca7b18ed0fee1fd83ad1fb10fee96088f308b22a8a1e9c4bf0c410f0e2148a9e87831f3447f43bf90b22d22185c7a1159d085689c821523b621843c2919d1bce16249878df9269d085610a8c2085cb23bc567429393ee1cd2134cba31426165a110c2210d6a1acc4b242219246247c216884d12c907de03a91a718e107ae0b78ac6836f1e143c384cf044a08bc782807483531dd4490820d08224a22095c7fb07c207ac02680df044201d2064c3e101d6417489f851b0177189c0d492bc816724c428d81eb01be111472d807506824cba04fc87b10de4f0a04ec09d01760d7c7dc409d8176107c4918273013a0ef4726409d98a2107c4918583013e009c04e834d100623b4229841f1246027c94f92bb03ea19fc05940bb805e314420f89230b06027c1728027025602741a68a8f08a64a7c95d81f5031225944a8895d140627cc05d88ed0cfe3c6c059827313a502ee172876b10222142059c09f18a20b9420f89230b0602740138965136625844ce8951131e0d3410f8d03276602ec0b0807d036e2bb2051c145029219a4028409f869a107c1ba80251ac204ac04e8c511246160c0c9809f0ec6028c0598951220a263c4bd80c9078623b440883f507f606dc057826902c1032604e812b083e248c6288583069a0dd4012809f0ec6064c0599105014600bc0fb8b3f11da117c06441f7805e0274095841f124631442c1834d06ea009404f8763032602cc88280a31dba23dc5db40c990224a7a059c34d08a63ed2051c09f069a107c1ba892303261a8c6288583105e07dc0638d61005e02741f5860701660324169884105b63ed41fd81b702a219fc0b0898d131225e44f880d70d8a049c1e183bf0e5a2ef45bd8b99161a293c0518f7f008e320c34d82250cea190c06240c98166181c0c98583004a25444bd9022813f0d3420f83751246064c0128d61013e181c0599023083e248c6288583013a0d344ba897b1312) (ReplayFast.packedGroup 6 0x23bc0078ff3121629da27ec85f14b6209c2f482eb12122392274c8f111de003c6c9839f0e52490c0b7869f158e06944f841a991de06a42748b9f16be2e745d084e70f5e2ac20d4c8ef11e22e145c18b5b0f5e00bc5c68a8d27b62e1c6f1802b11e64c541248aff150606a468182c31cf610446f982a51f3113a601788ef09d22ee45d88b6b25d62efc3d78e5089d3015401a88ef1bc60844478800f005623cc0c684e90f5228a4139850b09fa1e541f0908f123e248401886a30d7e1af420892670c42129462b87791122083401382e3012a25747cc903505360d0416681f125fe343c8fe4553a5322b7a275c4eb20122ba2285c66509fb4a6456f8aeb0f5e2ba2274c18d11de378c478800f255613a494b81a9094a247c49086a3082218a4310866507ae37ca274c8f111de4aac0c682cf006213a4351891e89d306344778de311e2003c0158921252e10445ed84a5158e18a431089130cca144c7e443d79f922b1a167c18d211d084601788f111de1364743821107ae21e2108c02f11de3a1c47884d91ffa003c01582cf0422199426bd29900cd0b3e38188ef00561a8c6a78bb509d64502108c02f11e223bc007862121aa3fcc996402f91e223bc007893102721b5448592931fe6360434f88690b4100ae47888f311de00ac5a0802f0422003c09c89330daa2424485929327ea127c16784fd09ae29ac9b842cf8062114c4988b11241634bc964421191e600ac5a0821112662cd2108c8f300562d0449888f116622ccc38588ef005e00c49868b3d13621cb485a8fd3165a0b3c59b82111622135c7868b2e89af23cc0158b41126226c447880138026198428540138cc2004a167c8f3166623c4598802b168224c44d890b5165a1cb498691210fde008c5978e7d059d00be479802b168223c459889b1005e24cc59a81eb1666135c4d888f311e22cc40158b41126200bc0f588ef01e22c440c08933166a4c3410891210fde008c59782cf8f823442108cb3d14462cdc167821083d710f44e481ea8423015401a8751111a23b4817817b11820d447948bfe805f23cc0158b4111e22cc44d8802f0d4608444998d59166a475c485877f16661f0459786210992135e85a8b2c842300d4479802b168200bc35180f1162226c44988b3d111a23c45988a2311de04e459d930d0eb223b41a8834f20ce2cb410882cf0aa623046784211a21e1fbc0398bf0805f00d4479802b168203c45888931167a23c45988a23136208442748b33261a00bc38586451676419c76e854b165a0d441a78947134a24cc59a85530ec6448426b8b2e8aa72cec59e888d166e154c63c8985060a094a322c8f311e200ac5a0821109d24c345988b330e1624c459e80f116220fac477880912662fdc9c58b35104a4fec03a8d4f0b662cb44e18b2f0dce13242cc44e9926223bc09c89c917ee3602108c8f300562d0447888ef0a8200bc00781390aba026667a8074805f2cc4599930d0e161a12015c8f311e225ac59a8173005e2ccc98686a90e5e0154479896b166a00bc59986a911e24c343d289b10c8a2cdc3a8802b09d22cf410881731446026401882cb05820b1c00a81ad105a01d42b8892311da38ac343884f0172061c911482d91e600ac2748b3d0c8a084404c803105960b24160896b166a00bc59986a9124610442148b1101da438a165c82b119a20b204cc8f312d62cd40178b330d52318a017c7a511e6191401584e9167a08444b5891b11e2273c017889110561a8c8e08923058244da017c02b11e6191401784e9167a084488088230596463404c92650061026602a802b0c8a0b2c4f888f309d22cf4108802f104615944788b31166e22144d8896b166a402459693350ea205cc51188ef013a02648038b11011603b44fc807515b6089c105823f0f3e13bc0f08fcd16950b2e479802b09d22cf43228211005e208c48d86a30d26248c208840d226d00be4e788f30c8a00ac2748b3d0422209c412855d0aca0b2c03a8f3b05da0bbc160802f13e20e1c906402f8062022c0178b108597015401a88f3005613a459e86450422273c4128565104e1e944d88b370ea225ac4788b311446060436b89d30062423c426884f12ba0b2c0f88d0f13e203b4a3149f18c5218943308ff285971b5c03782cb02da39ec34d49d39b260b248bd8ef10785273e3d288f30c8a00ac2748b3d042225ac478882f1cb61b5c448908f006205bc5ef47a591e600ac2748b3d0c8a084445287a51412462c94d856310ba1b5c34f8697116205bc2d08629156a19844afc01d21e91e96479802b09d22cf43228211114a25ac59a8b330d521e946ec88248f4b23cc4b58b3516661aa4478930d02e61cbe2a086848c8b23cc47884e9167a00ac59889b111de4484596864516760b143978a090f491cbe47984e9167a00ac8908b2d11e22cc44d887a50e5e257c07686d71323242c31247a5a2ae2cca397c8f3005613a459e8645167622f426388ef058a3b943f4896b0e5e29748e0827714ae304417c8a6f00611cbe479802b09d22cf43228b3b117a131c26788ef058a3b944b588f111221a5413b8a570062209c880918d0f491a56397822f044a45ec34a80751de20312322c05511e625ac59a88f1166200ac8908b2d1362139c2748b3d0fd205cc5118759112e32543de8af7216a3e443cf8efb1cfa2ccc5888a5d005e)) (q (ReplayFast.packedGroup 6 0x23cc26c8bdd031e316409c92711aa6359480480c316cd011e47888ef001e00bc95480c7126600ac49b80470132038c6a9834b023e01ec01883a51e05047e023802f126e23bc47887a124fe003c32e941d1266165444182fd023e22d440f832526964fd208fc02f126e23bc499804711e2003ca0e859511060bdc17e809901c6354c95480c70cba1e8447990d5152204ac7e48ac70521038e47888ef001e1974a0e8a0d07ba038c2ca8ebf224d038e1ee88f111de003c32e8a0d126e1e8493f92a912660eac6c0808b0aba088c946912d19be112204cc02f126e23bc47887a124fe003c32e941d2552026450680b307563604045855d00ea089c66f8f3a8167165403a82fd05f6306a04cc047005e24dc47788f10f4249fc007941d255224cc6a9828900621dec00a82c7249601ec2ca807505fa09a49a59041064a2a1a03dc8ef11e21e8493f800f0ef600541638937255224cc1d58d8125a64494413855d24821d3466f80c0808f00bc49b88ef11e21e8493f800f283a4aa447980e31416133c0db80470656295c3a68827116a4494018828902f100be47888ef001e00ac479802f2242198403d80b3013227e408f81230352070435186210c4a12fc076808b00ea396c15f82270ba249ca0e0c8ef11e200bc04c802b001e44844fc866100f602cc08f81a911e6048c84081c1170a2e0c0e38afe838323bc478802f013200ac007912113f2198403d80b3023e06a409188f3210207045748aeb15ae071e69d8c63110a13a401841c180560404477802f013227e447981231c66116494c91b7072d06a674384d709b1048e47888ef001e00bc330807b0166026408f87fb07ba24fc0918f192382462c72d8501272608b422482ef070a234c601861f1d79048e47888ef001e00bc330809900f602cc08f893f11e627e4890802b0c42189425f80ed011601d472d82bf189e3cec9cd803124f2221411f835307220e641d78ae315d22bac3a8879f0c6233e208fc6d5269e28dc20d409980aa23c4477800f005e1984059807b224200ac479811f024624c436a841b0132031c2939279270234bc2b180f51f921a6c3958393072248649818dfd035a4eb423e4123927e00ac47788f311e2003c0179121023e048c3fd8205210210a401586610f9a1d0a091c7fb16322c746a9820525322b6208fc8f111de003c017912111e6047c35186d50e3e048c9f88d5302732fd4326412391e223bc007811f238201ec36a827700620b0478c86a311e6396c1cf82cb1902300c880927b0d2609bc0e3841105a2508c06280df1246420208fc8f111de003c0178661016601ec890802b11e61894063811f024602640bc8031005623cc477848b1b1233fc98d409991e223bc00781eb0131048e6a9874327e1047e47888ef001e00bc330862500f644844988277006213a48808175231a4902059c6d318e101ee01788ef016623c4007912100f6030c35180ee818723c4477800f0cc2335403986210c4a48dc25f93a3018244ac15e8227108502ce47888ef001e00bc890807b13fe1fd43308cd511e602cc10282770af6030c07786a303521882077c18d123d030e3fa88f111de003c33088f3012a1774414826f023e412c0618535097e05dc15e90cf2845030e2ee84f50b7a05dc47282fb284502ce47888ef001e00bc890807b031a198448f89210d4610446f983d70c4901ee01789ff0fea04e447888ef001e1984890802b11e62ee45d8807b165233fc5878205210101ee4fc9080805f23c4477800f005e01ec09c80c3016620bc43782fd05e20bec93e80ef07020e1c4888dd3098e2142077c8f111de4932059c0c300f604e401788f111de003c0158047041a08bc11982ed05f202cc35180ef0f0a1fa448787d7257249f4313840d0696031c7e481c1123e20cc1b983a7161103be05980c3005e011c1178051045208cc03d88f111de003c47984c70c32187c10880c5121a08d474880ef024508d647888f32286201a108c8f111de003c01784c70186011c1178229046605dc5a240b3818600bc023822900f623c4477800f016648dc26380c11321030e03d802f11e223bc00791c1018602cc91b84cf11622642061c07b11e223bc00791c1018648dc48585a08353378444840c391e223bc00791c112161882059cd6d0f0901ee01788f111de003c5d1804700f647041d5909d1122157403a80b301da08ac1e1816d22f6422a059c8f111de003c0178ba300f6470484e88910aba0eac023869500ea08d45a2937f02de493c8f7407b805e2e8c023822f04660bb411482f9180629bc5a2402f91e223bc00788f3042206a406188a50a1201ec42f802f11224d6c41592ef0062467481a82ef05d602cc02882771bb60e1c8988a5f011502ce3fb890d053500be10881a901864404442802f11e223bc41180b302ea103c20681d108221a6c351892317722e345d8900916d502ce0d480c310463fcc2b2821100f601cc453802f11e223bc007802b0062117c48586210c4e1a8c27e827701663aa428344fd91e223bc00788f30116089c105826f07ba2a4a03dc2110352030c8808885005e23c4477800f005623cc8e08f430aba3fcc41189f100ea3c3c67d80e924961bdc03d8b19162a13ac59040c38352084447888ef001e13a427e91c10a16224434b88250186257c55a450b8352084427e924311e2) (ReplayFast.packedGroup 6 0x2e1455c802a824b23c4007802b11de04c40928b8517262ae45754125826223c4033802b024a095c12481ab16b62b7c22c822084af23c4007841e835723c40158067001e383c098812504ae1ef421184590356478a211d05b0a422b9212bcae116da416c5ac4125826223c400780670056049412b8a2b16dd095e007825715ca148456f425780ce00ac478800f1c1e2ae482d8b5c824b09cc09888f1001e019c0158b6d15c62d6c12b8b831cfa2c6406889330249095e5bf8b6d1c1e12d412b8931171a0e56357860c84af1d445bf8b6d1462383c5c4888d11da286491a87f718f104c647888ef126e095c098893309b104c601588f104ae0e54211800f1462019c70788ef1cfa24cc58c86190261095e1ca8937029e108c44688f1001e019c707802b11de10cc5168b6f16b21ed42738e0104ae24cc73e81310c322c5a219c395126e108c478800f00ce383c01588f311de10cc5ae848f1cfa24cc58a90c10261123e7fe8b610ea247f44ad8d77162910ce1ca8423005611642738937029e22340078433250244245c8443389ce24dc0a787b5111a23c400780671c1e00ac73e8f6d0a42380451a8b1b074a10ca211c39511e2003c03388ef170a2e4c5b18b7508462ea473e8933164243045dc442396ea12d469989331a610e563358067001e00ac47888f311de108c1ef89370729119e0c780c2872b053c5fc846708b206ae446839503562bfa1cac395111a5222233c051170a2e4ca088b07075a0cdc01680f7029a0754242442380ce003c01588f111e623bc49b817908462e4c5ba90c11bdd11967078a4116ea1e9458344239956107e57f839596022bec2908afc85fb2ea45828cab163d095e8a785211c7d04c65dc8b8d17362dac2908b7c80cf24dc0334125971a1d0c58c40b397722ec45cd8b290ea217e48fe40678cba003c01588f111de04c449984d900ce354c1ca834b074a1a8c31280c723260bf2033c93311de23c4007813104ae00ac26c80b3259638dc03340b3883e02cc49988ef11e623c409884d900561a8c8d3861f024a019c6868031084614049f841258cba23cc1fd83df024a32748d94423801e23cc776891f1c46063441490ef26b5107e059893311de23cc478800f0262136432e802b2832189c35191a7072a03ac0338d0d0062140421a93f1123e063416091251f310e566a9834b197e0bf65dc8bb117361d448a740b3926623bc47988f1026200ac22c84d90cba20bc6a481b705f60bf405986a3083e354c1ca834b1a862fcc014848f22822ee45d8888f0c99107e944891f27e102ce32e81311266352441788ef11e213640158621094a02cc1cac4591aa6350c5f99141177236d45d841b7a34e301c03a41319266448447888ef02621fc473e81b7105e0b1492b4131a24200ac47888ef17f204c45c28b8915fe22340d5c459236104c689088ef17f2197401588f3121a119c0bc81ab08ca04c40a7888d1c4240c42cb82491436108c3224131a24223bc5fc800f005623c4479841f072a04c2233d1210cba00ac4798a0d024a2a547208e3300e63d2411984c7225a0e04045803124f20bbc23b8353047e0e42232d0c3160d107e57f8b01160e455c57d4395a6221c2c8e78ce915c904c68908273005623c447988ef072a22345c4914116ce4b7c08083b3008a04c454a439584921e64710879d11ce23a46de8a3116b62b8c1d9839108ce0e5423280f909c1095e26c870b04ae2e5a110c10107660e5a01ac035083d015602a822090f3015452a480380aa200a428c0552209018e01a805500c5210e01a805513b90db602a836c895b00d402a84ac905b015447042dd80aa0b72411c0551f651fde01a805520a501ae02a806a8feb015448c47e980aa00d47bd44e1806a0154270475f80aa00d43af47d7806a01546ca47cd806a015483747c180aa00d445947a580aa00d456247a380aa4bfa2d3c03500aa169a3d0c055006a265a3cfc035203d1e5602a90a08eff0154924477b80aa3e82394c0351a1d1c7e02a8f668d8f00d402a943a8d2b00d47624677806a3b32304c055006a1822326c0551f6d191601a80551cdd0ffe01a83fe8c33015433b45d1806a015482b457b80aa1b1a285c055006a1e8a283c035210513f601a80551f2913a602a80352689108e02a842289af00d402a8ed2891700d483f447d806a01548564433806a01548f3415380aa00d40a9441b80aa47121eec05508650f5e01a80551d910eae01a8f12874f00d4691432b806a015466641bb806a06ea168c03500aa34da165c05519750a4601a8f5e851300d478d4269806a3d9211ac0551f3508a601a894e801700d40054211806a2532102c035128d07ae01a894a838f00d44a241c1806a01545f441a9806a01544b6418f80aa00d44b44139806a01544a94083806a0154041412b80aa2542091c05512c9019602a8064823f01544b040e380aa2522061c05512b9026601a8ec080f700d44a14047806a015465c402f80aa309a008c05517d9003e47888ef001e23cc01787a12552507432e8047246e4e8c0ba8011105e168417e82fb05e2101c03d8f77018248fc105407ba83a12945ee8321284605dc25f8a29252d004647888ef001e00bca0e87a1008e48dc32e92a90022026449b807a813306647bb8e411822030203dc04718aa23c4477800f005e507425287a11266)))) (q (q (q (ReplayFast.packedGroup 6 0x28e403388f31c861bac6ad891f0c324a5449186870d0a19b44178b1d082205442a083df223a10244b1840d07060e0423982ed040e03749228075097a14ac251402380ce049401588f111e623bc22c8077013602ec3548cbf0046287c59090b5162a44844fd8b1f15ea234441640bb8136019c332800f00562c6c65f85ef0e85026e0338665002600fc00780ba80ef0494033803f0026003c7218c63123e248c65f8411085610b403b8b1b16de0f7c46e838280ef00fc009800f1c86248c208803111e2383c03381271d6223cc343868502a215dc204896308e606b403b815f131a263c4bc812b01aa00a43074077807e003c0098e4311e2383c092802b11de0d5c08388ed1ec601dc5ba4067824a00fc009800f11e23ac401588f32102053c7078e4302622b945708ae7142e348404d80670ebd053e0a788f3007e23c40099081024a003c758802b11de2b945758ae7142e17e43548c8d0aa644843438685076a2ba42a0875121a63774715914f18c6248c61a882f109a0d5c2168825018644044c481ad02bd053e092803f001e00ac098cab925322e3a092c03f0026003c4788eb12546497c4788013171a003c01f92a3197e2c6409381251f0a02ee82f80eb01764b2a092c8f100262e34007803f25463ac465f8b1907be2dfc47988ef1c1e2db4631891f12461a1c3428031105e10440a885410812258c2068383070220a423980c705da081c0e681c31db218541e58e2d094a4fec45e8e4881e316cc40740778bf2003c478803f1d6200ac491868708220544204844d04ad019e7218d97123e248c3438685109621240c384930b46019403b4023807e24fc009c02b00260d4c01880f1069623c458c803f163a003c58d88ef12623ac465e8ad9260223ac6608b150cda23cc0bc87fb00462c5c3528e08804700ac0098353006203c41a588f1001e00fc7589301163a2c6447588ef12622c946608b1511e605e43fd8b1b197a2b6402683e10cda44844038b1f012231e411f8344802724c4478800f007e3ac401588f311de23f40098e0f11da019c09886351886008c080903715b211643ae871e804723f47588e0f026218d462180f711da053c01193a11ab618cc09286a5211a1bec58a8d87013104968358b928047053c092802302f20bf43a8846482633ac45c08b7f170a2db458c93510d4a11642c88cab15c63ccc07b8aff024b0f840f64067926223c4007803f1d6223bc078812502622e045bf8b6d00ce1a9495a8f32826324c401f800f216223c47078eb111de00ac0988a41173e2e4c5ba8f630d4a046c083908d092104c649880f1024a00fc00788f3216223c470788ef00561d743ad8751026239f495a8ce3191a4be2098cb9d23462dcc51e8b910b4a3d8c87d8d33020e19da092c03111e2003c70788f3007e3ac4477802b0496512444c87511cfa11ea009c8f311e200fc477812501e204c41258013254a2e02125cd6f1709004e49880f1006223cc478813109a200fc0078eb10056004c446824b0f6a347c1628faf105e2b8c49683af066710447d542c58d4629a42758ce68497154c5ad4131a59624ac82f4013926200fc47888f300250496479893111e2003c01f8eb111de246c015812511da04c45188b8116fe2e145c4806716323b443ae8751111a116481883a522421e4467580f516b6347c30485770d4e1a12098c02b08b223cc478800f007e3ac4477802b024a23b4301813114722e7c58e91e9058a350c1d28cab020e25d4675807b1ae60dcc21380d6826323b401588fd049604c462191e4826323b401f88f1001e3ac401588ef02620b145c990310b2207f408381c7092e392a162c75d0eb6071c0838257a81a18ea125c8f1001e00fc75888ef263e2c848908cc1162904c61d28d430c060e441c981fd0212041c4ba8ceb01ea030c06b837106e6104c0988b930d4e3f44342815f093206ae108898e8263304c03d412580f204942fc85fd0bf62e3c51a8b9324c22e5c8188591074a1934446824f0c6233ac07a85c9038e030c86d85750b5504965188b8116fe2e145c48ed10c0211648188591074a093c67581c70422261c07a80c30b9e1a9c39b8e8f03b6043207ac427125d01e658c85f91635019e5338b84807f23c400780671c1e00ac0928131007e28b44998b7d0c322c5c49b83331cfa340201fc03f1266003c51a8131024a23c40338e0f00562e6c30c8b1b126e2e5c1998d651cfa2e4201fc02b08b204c4092866700ce003c01588f111e623bc499803f126e0ccc73e807921621abc6b28eed123e248c417925b082211ec9469125009a327a03ccbb10ea2294403c8b8d1c1e2f0c60e833327de31e46e3914f06f21fec02684db09da13bc1ab853b074e1fdc34284a513be42aa01fc933001e00ac47888ef007e03d40598b8c81eb00fc49988ef0d5e248c21489371aa500fe4998131024a019c49b87ef005623c447988ef004600fc1a5852716322ca43ee870b00da20bc8c7907508221e1c56c9125044a0f840268271068900fe4798c8f00461fbc478800f1c1e23bc4768edd1da21d740d582c50f0a1e1c26584c1045e08940558d9900ea40d40298181007e03d497b916f275a4244110c1c7018506ae5df90c1164504c60928067126e24cc477800f17262dd40988aeb029e2ee412590c117522c8473e8022826323c400788ef1726) (ReplayFast.packedGroup 6 0x2eba486c5e10a71242e1a888828193209c06488249213036c06248fd858e11a477448f3801e29345aa8bbd02ba055c44148f1920623be1de917c88af115c58948e1887228fa46ec00f127523460078d391715233644691ec917b114c73848b389ae00aa453d14f06b20d6c114899f0eea409410e42a781ce457a015c02b0d4e1a22100c3531c0a0fd410081eb09ae0a9c0d448a5909a213c11a81891af23302403c20720551a561a586948b7f25dc08643a586960e948f291fd1a9a310c0fe86870d0a02d40da849903d626340c2880702bd16ce2df85b30e9d22664128be70ab629dc03a48919312030a447ce5700e9222e5cf93f716e905ae0b5840c8b9f076c2e7403180622d52441c54b0a8a0882299cdf907a506fe5ab80df02263d5c06281bf0a65212e1068fbc9093449441588271f3216e448a482186820bfa407c88b1f39064e7e687350186064c403c42706e1148e3148523099e1e0c9a747fb81c645823f8c00f12790ea61658351075112d605884b48f23003490191bc8e830f44006920322a912ee25d854c8dd70d440f544718dd211c2330c6491c811916038865f01d218ac6d584d28bfb0e1c1c18231277d0f4e1e987908ad70e7c8d3456187a60b122abc3d118d6146e9739088892b1d0447243a98bfa23b2064c2c70582032400a85570ac2146a0e8c3a903a111d642680e2836f1b7403981b723121882219cc5d05890ea60078b9907520f1c58043a9875210cc5c8800f17320f245728d3f15a910ce0078b9908661eb45c989d7001e0ec45cc4433801e23fc5cc43b78cc610cc63043a9801e2e641de8b1a8607198c3fc8644859b34741aa839084730f6c3f98fea835f104c1a683bd19a60dc448083f51a8e1204675847f0506062c18181af015e31ba0e8c00f12062e62034c7d9190601a442c88610ff501a63ec8807092a13346d687d92336198c33081650f120834641886b10f6203c47b81d100d20b3420492d504720ea2166c19d033231fa11ccdcb076e1fc2034c7d9190621ac912919b0cc223dc24a887b101e13346d68ec30cc6059473c882f14ba39b463f8e7b1de20b3411c806925aa0ea48b3852718a244445938b1915b20edc60b43a996822ca45c68af302020ea20e8c7d9190621ac47b887b159a125476184cd1b5a466c33186611cf21e2441786eb18fe3bc427c8e2708ea2d0c2b581d11cd911d623a856110911bae351891f0dd5203e0d2911518fd12563ec919b0cc6198491284cd0f12320c4078acd10f612541158207104221264248629222a413a424cfc90e9a1032410c27725a9125647b87d91906203c43d919b0cc619842668ef501da18a488a8494901f1f64403d19b0cc248944a047fba336198491289388fe3240c5938c4516a91fbe4158827273216e46c747dd914623920e7c1cf1c751e46310862509923bc403a475f81be0ed230ec5230c3a1e2a38fc7b91ca1010e3a8888d0f861ddc1458dc7119212940218e168df7189431080e9099e2fc2375cbc5168225cc579466d899e20821d7ccad16f5001e1188c5b001a3f1a000c00700020eba22ac25108aa0e42335c11f03e642fa222c66712060e8c0078bb7078e11145834667801e2eda272c629018e1392332c7eb099a196c2f3865d0a7e08bc027465d8cb6469c7be464581523c7c00a461f81ce30da307d1d71f7e487489c46098a8a1ab434245ef83be1cd22eec35102bd175e0eb85cf88ba12022d2ce950e8512ee0f589de896b02b41c9432383ca04540a64321896a1f24740426d84da09bc19083231d550ebe1d784ba830b02bc0c2815e8b2f067c0f74553869a300447685f30d0609ac5bb44b18d5a12c42e685450b0914ae2a5854505560882280c1eb135d13fe3588611030a1a1a277c2591d0513ae84c831b8ba601944f7420986360822099c0450265136626a890289a3127c3c240cb8196034c110449784524532248c4ff1c21123e1768df888f71ba463a44718dce37e436a91d723960d1a138c271206a229c413446581d2068c7344433809a0f6c7d38ca6853f13ec2ee853c815301341ea843300ea02a425f829f04b24b6c5fe429f853e0bcc15044338992175c29f442387aa39a220fc7f918f50f8644981c0834f069c8af43df8352269c12943b583ca450c0a343af80ca27421d3c9db01850de69cc8470868b048c5018854863b03ac6fc892b05fb0f6c91442c58116189212bc927278a2fda125c2b109ad07b6373887109924d520e1c0eb28e902ce26780b2830f01bc672414f8226051a0a4c7ed20c10446076811100e904c609d878a824b1fac7c040bb8eb222343cb85a31d1501de62a80768113022400a403784620f3c01b912c816721b43c6409ba256258a046c1950469022623580bc80ef02345de4069803a02448e082cd1e8618a4843855923ae394a033c2f9044e0f4428e403f908220fc061402b8d1a1a241d586ab023d008e00a8089063a11da009c1df03b6523c061400f91de23c4007803f1d62004c092806700462ee45d38b9b0bf232345b5866d0056390c5be8069194634a470480f703aa031c48881488057004c01188ef177200fc5d38125001e2e6c2fc8c8d16d600ac04d91210165008e092803f001e00ac477802314722e3c5cf85f900ee026c30c8b1c80ef23c4007803f1d62004c0158023024a2e3c2fc88ef173e)) (q (ReplayFast.packedGroup 6 0x351a023c453069a0fd46a38047056217fc26b4a1f80620d64479497592ea152c342497591da19ec1ac84d692ab1a8c495945690df403c58587d116cd1fd64af895b1062251a3dfc95f1066256a126c4f113aa2764102824d027119960ef82928cbb08bc4104125824a1efc79641258cca197443781248f57007c481479b8ec23b741ab888303711dee35785f31b6d1c963c2878b0fe6295a1d6c4d512ba0eb44b44537918a15f4464430f83ce1b443a740638f360c3c1ef80050ef5017e334804d0a6e40842f085db012e475c48a405d80ba018a02dc05f00b5000e1a78002837323ac0dc45ef8d7e17ba378c7b720f903fe0eb80fe8193383406443b787f60eda210c06f084119e633c86f08de719e437946ed8cf21bb200cc67900311c8e33c8d1a803719e400d456d8cf215b22b3c6790acd15be33c856e82fb19e40be469f8cf21c920e8c69f03a11a5e34b81d08d371a6c0e84721a72a07420bbc17703a105b60b681d08d1f1a3c0e8455f8abe0742369c6d303a11b5e36b81d08db71b6c0e846938d2607420b4c16903a11a4634881d082df05bc0e8417582ea074236ac6d503a115662ac81d08db31b640e8471b8e46074238cc71b03a11c5e38c81d08e1b1c5c0e846d18da20742367c6cf03a11b3636681d08d971b2c0e845638ac607422bfc72103a115562aa81d08acb15940e8455d8aba0742031c57f00c50b763d5901280b7016c16e400380061fd227fc5f309fd02a633180a881ff1c3407f4379864a0de2492c3bb18cd07de32d81f68fd31fb47e7452394d2148a304c579124912c62f98608819720d42584025804a032a01bc7eb006d1b163628534883f0f4420f4027804e1fa23e6c3db250900a601487cc8f47009c3d1493f8cd2389243fc07310fd19de01486768f230f443c8429f8fbe0a7a401c027100513de32584f690cb0f3c8a847bf8cc62f9238fc7d912a91c166bd895a8d431b9c7c7469990ca524a2dac50d144d14963df895c89eb37544a5433b8676199a23cd35712bd0f0e5e6894c86472f444a542e5893a1492112ceb312d106ce114913a803f0ef400f416b8d32074200fca2907922b640b58b1511ee007c19d41a391f228a20b5ca291c0623dc590401f803e1c7a078c6a103a101e612c83a0803f007c49a8a291d66007c19d807911f22c6458e92cf009a1fe468c8b1f14722c5c9438eb509b603dc29e86f90b86386203cc6571632198c58b85f10cd22c741728a1f024e22e42868eb314520e2c03c8b231d6a3b747b680b71ee224f468c90f909da03c45898359040a071c4c189750216035438280410c261adc49240f190d613b43fc8f1f07160fac1ae81f10f0a28543c384c123ae3f3c403816a80f328a475983a300f224f442d804d0ff244e477f8a15044a13048eb8fcf25b624b406d81a3028901e642d86571632198c58b866905ca1fe475a893d01ee44e450a8de7044a06cc7e780db0785007e00f8a3714523acc3fc8f1f067601e458e88f9127a2c6442c923923e62c5a03cc0f114523acc1e48ad906760e8c7018b15009a19a419180791f51065e5e888fe80f3176c1e48ad90cd23acc0268a29003e23e458c8a37074601e42d88e250a7a129427a85b5032e30cc96d814b018e037c6328b16832f2c4c6f98ea908a6423c351882f0e9e23740ea88e50652120a078ca291d660f2456c833b0746380c58a804d0cd201e419180f11f5101e63fc87f31aa5007e514807911f2007a03cc07903a224fc58e8a370dfa11e4491401f803e01e619d81970e3d007e58c83c915b20cec75981d100f21c2c6608b15009a19a472584db003e1c7e5ea8b24832f2c8c51b83c915b20cec7598a290746460c47c871f24aa4f840268e6b0bce19a489e853f0e3216d42de8bef185a1a643a7819700ea132c7a9471f96322c748f98b170e3e24f458a8a39a47213343318a7710f528de59483bd12a528d64a28900946303b4497490982262422516c24f051128ae20983f4801f003c7c545fd801e17f21d7c00f075d28a60078e968f8f003c3e34a1b801e49a250bc00f274d14be007852e90f3003c43c4643801e190a15bc00f056d282e0078fc493db003c4f64a09801e442a4ffc00f1a0d27ee0078d6893f3003c7f849f7801e30224fac00f21d127c60078fee93c7003c4f149dd801e4e1a4ebc00f2649274e00793cc939f003c82c439d801e0e724e4c00f28090b5e00782d68c83003c32049c3801e4aba4d8c00f2585269e0079308932f003c5f04991801e35aa4c2c00f26151d2e007874a92ef003c8724267801e099a4b9c00f1f0d25b60078e7292d7003c65b466f801e19ba1f3c00f07cd25a60078b0c92cb003c5d24961801e29324a0c00f1281257e0078bbc87cb003c1f243e3801e0f8a4aec00f167d256e0078bc092a7003c5e24951801e2da233ac00f0ce9253e0078b8a8ce7003c339494d801e2dea4a5c00f164d25260078af091f7003c47d4805801e20123fec00f0ff9251e0078bae8fff003c3ff4945801e2f1a0dcc6850d1606e487f49439a322e7a49fcb290d522c7249ec9031a320ef458f493b909a38aa49ccc0b11fd24de6968b2c912322440af4933821613b410889869263003c8b5492f8c4a18a432590f49233150434449138ff23c52488c7f9009a19a489e4727801e1c9c8688b3e921f003c5e28bbd1a06) (ReplayFast.packedGroup 6 0x25a43938a290cae01340a689c71f4e41a432342ad92ca1c1c2fa85f7001e199c4af8961049e0a240f580c3135e1aec8238c2b0b3a077c39b41398be2253c2fa85f70ea632b441e896102720ab412781eb0c5d0ab60d68a4b07320e443d787b101ee03f41d1895112d2252432b804d1fc504e66568961083617c42fa883b18e6345c3d784f113aa27644d68291027215341568c2a8aff257c3a988ec8ae7000c4af87530a5b23d44e943a791f22722002c00312be20f441d800512ca1c1c38486fd0a5a257c3a9896108a6080c00788ed1e7e17dc1d382af056221e21d3c3f519c2105c1d3420391ea286a002c95f107620f43b189e3000614b410188f70009107638d857f00290ff64ae845f145500164ae883d10761d4c417841d056233e4002845f12ca25842f983f507fa104449686a300261cd220ec96512c223b414490f90185080e4af8831107620f4001852d0ea625944b08667001e26f44ae845f11da10741af8d3b139e080c1488289136e030c20b81df0ae60fd2101c2b10405273e3b78e210a0d10764ae87531e7e23b441e883b12c2252c4e78289004a030c20e8374939f1d4c15882130407093c10149bd92be1d4c41e8003107614b4485c8f913a518fe2f8802a8a5b14b41ac83eb0a5e0d6c31f88b391f2286a067c6bb019d18fe33385b791f225944b0894f250e43e427682208a5b0fac254c8f70a5d092e47685ff07ee092c1fa40038ec6278c4a6895f0fea20f441d882f00061b544968411008e00c4229889106f618a4312852d03a212a40a8895d134e003447c84c9129e0c0c4a8437b8062114c4af8667001e10443a9880d0a82202c40e8621055e0ac41bd869b0b6e18fc37b845312ca253c73d8303116e2544331894903c23eac2418739078a0ca42e189690ff223921bdc1a5006210444b081511bea3b8470283f7134e06b40e4895d06b60dec1d0823f11f231cc165894e91231b5449687630d5620344058621034a031c018841112ca22440758141028637a413b83750fc232d2448c41112923eac47b8726901b1a5c53981d090173c8c6f093e90d351aae36a892d082218a4312852d006212a4344c8f712b914b679185891fe64b7434d934f0a5a066c6f444a98daa123ea1281d0808f1b5449684110ec6257c4e391d7087a011c4a4807f129e04cc4a8830308ca18a43128ff309861a5c0e890690c7a05d40bb88f7247a273c3f0825b145d119606388f706eb252c4ae8a29199d0c0e333800f201104ce3318c7080ff1b543a9876312ca258432786a10c4225447f986970afe1c6c00a830111ea199c3d788f91fae272451484670901011e023844d00fe272205ec8f70ccd01fe09386d511f2253c47b807e811302f473d869a80ff257c3a98667001e40244a881ed09921504314881d1f923852023c94b1ce22592001c76313c625344af87f5107a20ec4b2882f0dfa011c099807f09520c0c6aa8301002a1bf422d894d095200c44af87531292000c2ee89c70872344c6fc82ed0141000e4a48301002a00c44a6895f12c2277434081151296000c1d183b911f20e844b4894f04b217e46b880888607259437e845b006225343a98961012613f44a4848f0d02252c00183a3077225a447b866706ea25443318303087a11944964375a01200ae47c894e80071d4c00180f50256047c4c783ab06ea00aa340c439168d123e4a4894d105217744e384391a26123c89a45dd92ba25844a58a2923fa000c07a83ab023d13f66aa896489531bf4018895f12c21a8c35589c70256047c4a5898f0d561d4c015867d205e0dd648588ec805701f440e82ad075600ac2ee88ec80ff04cc3b189e3129a011c018896512be20f441d875312c220bc2548549103a01fc35186ab125a271c09581230822252c4bd89b3056600141a781f506de408c1ba407f92be1bf42a4807f00622584342868909fa18040ef889089fb257c2a486fd0e6e17144a886850d1220742fc8151054a253c35091d7081912a64a680470062259437e876313c6257c41e883b1062258441784a90959119e0ef81db08cd12a64b086a30d5624b44e3812301c610444a589bd038211740ed85cf09060ee419c41338ec6278c4a680470062259437e895f107a20ec4b0882f1136003c44e880b02661a2435186ab125a271c07184110952173c0e0413392be202c44e800f11361d8c4f1894d008e00c441e883b106204cc1f7c8f7139104ce4b286fd12c220bc09989c70d4612b2099c6fd12c2252c25480f507de048c07181e11ce226f40e08485082206d419c892d02661a8c27e44a992960fc647b89c287df1bf400180f501c6047c0e083ab0b9e34ac342404788a60fac4b286fd0ec6278c4af883d0ea620bc02388131472287c3518681125a10441fc404788a6259437e896112be20ec41e880d07d61d8c4f187f50ea620bc40e8a37055e0ac435186ab116600ac49680e30912056c1f883ef0382011c254859b001a25442b781ec901b1bf444d889d101a202c51386ab01c607040ad868d11d60ff250fc687143e23b251cc8eb0d060ff251bc81d0d0a0ac42ff88b2944f226c44e880b0d12056c0ab84668ae7120c157833889bb3f4c0ab8d78895320ec41e811f01c61d4c1fa83f710260abc158815b09ae0eac0e084a909ba126a023c03108a620f441d875312c2252c1a680470ae6))) (q (q (ReplayFast.packedGroup 6 0x258406c82e7073103664a38fab019f049c39383c5029225a2066c00312be05344a482e112d2033c06681bb12ca07844a3896101b2114c22d803111c20cb44a9884109d21cd206cc35f0c060f144b281e1128e258411c803111c20cb44a988331082248c216811f00ca25e44f780d9008a0a4a11cc96503c2258439d8238837705344a482e112d2000c4b289610b0606ec018845304730f140f08c0523c23eb42408417073106ee0018947019a08e406740cd819e0b844b48965029a25240f088e912be2584417894b04ee0d3c1a88031065a06ec35182810cce0334214c411085224b44a9428192960d2c34440cd878a225c24085d708b630142438281019a047c06181eb1346063c159854710390a0609a828106ed06ee4af8965029a25240f080cf05c209dc018832d12960d2c4ae8969000625842728557128222e40dd8427884a109c1cc41bb878a0784240845b0e6a30140dd89bf10ad155e65f894a89cb25244b281e112ca22cc39b432d905e15c42be8583107e254c8eb892d0daa1bf439b40cf829a25241708969078a25940f08003129a033c4a580d1180a0cb42c185810c2d0cb64b28e850b9d033e4a088b9029a25344a482e112d20f144b281e111d6000c4b084e509020b9c39d8485065a155c06783988aaf1ae42748d5489cb000c4a384e504662594417844d08a600c43f889c718d61a8c0a8819d000a195a272c003128e05344a6894905c225a41e2896503c223ac4178d8b0fd6254402284e50aae254c7a2915c8aaf114c01889c9089a155c33744e5890210448a9838685c3167c0a68003128e20bc4a982e109ca00c4297834d129608c453492fd0c3a480400644e591c225043f687871292252c1dd87ed045e37e449691d7099e1392170c00312a605344a488eb128e20bc4a682e112960eec0688831041a20ec8ac892c90771a8c6624831992e2502403c17703a10b860a6894d0006254c4b2894903c223ac4a38961105e08c440380310a5e114c51092fd018e104400684830ae2184417086bb055a0e62403c9c721121a8c611466f91c210e41d3c38307024b9c2b9414d874e053447c866e829b05344a68003128e20bc91c89408cdf253c4b283a7071625cc4758951198202f2253c66d0e810e9e0a6894d0006251c4ae852f0696252c11cc8e10fe10646514823907590536474800312ca257c4b0882f029a167c4a981910d46160c35286bb125a23d44a0800f11720e641d382db082220748b4854103a205441fc80310872068a0c8c0030b3e254c0a684a703220e9c337473191ea199a337c8eb0c2245a41d183631296515c21c8466894f23ac2c0860c879b0a948eb84068323049c4b283a70b9e0ab4475896110ae0e645018a05140226fc0ef89e1138a184430690f9052606443848707094e120424181c1006a0cb41e645cf91d625944b0894111724ffc1cc459f92361fc2233c8f90a5d0536093814d08ce252c00189531436253c4758965105e18d42e789c70b3e1a8c86d45cf81ee25944a7857f12a6286c3018947006214bc22983d10e8243e41568953128e25844ad839918be285417082e70cde014464d84828b3f18cc2cf89c70d4625043068fdd11723d6430444678006254c50d894f11d6251c4b2895f12c220bc87c846713ce27f4255857f10ae173c319859f0baa143c7ee86130e620d8c60245cf869a00c450d894f12ca1ccc02086a3125a475c1a8834f069623ac4b086330c6a042c4c182051f2213b44a88667099644ca2bfc57d0b06436a255c837106a030a233c34b1436253c4b290f906a20d3c0018961038e119c21282e1095611740ed8482895725c40858f6288cf258415683990b0612aa1ccc065140a215a156c8b91281053650d894f12ca257c4b08841107e17bc095897b1d0a1ae42f78127129605344ae835701aa34a20a6c6b907a223ac4748edb0c22248c1b3894a82731ea43ea83988183150434b400591d61bf43434003827223ac002800312be1d8c4f1883d10761d4c4b28961105e03040a6834b069e0d44156836706c6034c06880250b9e11fc240812b0246030c23e89871366042c61d8f63103a253c2a3849311ea119c333830d18e50ab64b282ad0c210536417895f107620f43b189e30006001409c88eb006220c44a589c70d4615fc0a68c23211118be47a894e829b00c44a584390c061d8c4af8753012215cc31783d107360532317c807033a054435189650c5e01d436c86fd0cf518be116862e900f067439182270caf1b6403a462f92ba25a40ce820d0d461d8c301896512c208dc03986ed02ee122401a89eb023e077c78b82928aff0014018876313c620bc4e386a30872000ca2b81388ae710344b188068733370433340918122201c05040c180621d8c4af844d13920e642b9894b138e10e41e8913518d606741c083831c92201c10387910122030400d86d88ae723ac4b28961069e0d4422e845b0ae6063c9ff80c28ae7226c9ff8123018626cc0e382b30a8e30aa1ccc44d0c0623ac018876312ca25240a6894b01a20d3c1a88cc5055b1aec0148612829b10e489a8c6b25ce0e0c1c383cf1c9104e6001857f0be2253c1d3813912ba000c31f857e8273000c2bf85f1129e15cc0078667000a00c44af876313c620f441d882f071604e41568a4b07320e4463987af0f6203dc1d184db12a2) (ReplayFast.packedGroup 6 0x257c4b0844f0306252c514841305261fd44ad8763106e20d41c88f3f1e6e0b1651286c68527060c4a58031048202744a94241926a000a0f9cc97128d060e001819d006220bc0c181f31e56275c64c8968843f054434d41f392ba00c4227852f019e2534001872d12be20bc3df895b12a620dc41a8f3f03e642dc3338759075e274c367870d125a3d2c34d41f392ba00c4227852f12c225a41d68337229207ca0c1c95d0062113c29780cf129a000c396895f12c208c44b483ad0306256c41b8835066e0e441208f3f03e742cc5319099090a208c0618995038e03e41474183846225a401889d712be00c429782310466000c49a81f312a610641d6822b12ba060c06e8fb101ee509406241f392a620bc30d83ad12d2257422789610912131447a8075129e060401f8fb1020e071c1208390830708c44a483ad12ba00c4227852f0726040431740cf92ba000c41781bb030607cc0678acd0faa3cac85b823912fa08ac1d6808b0ce217f48ff894f2256252408080310a5e342a067c1f3030606ec067895112ba000c4178667043e14bc64c8969052608cc11591a7279e252486e894f0c923ddc16242939932264421a84371d41087e0f9882f0376060c333895d19320a4c4b441f392be000c0dd8183126a254c4a582d7145225741a588410ec62584417845920621d0c6d1820d03e63cac33384811826062c10f899d0f29060e0dd895d000620bc3df89530dbe27241738621099e4d3c0dd882f0f7e254c00186df12be256c4e4895d05ce18842678835106e1d8c4a58a2920624044063892d1296258420891d7090211fc4d38377066e060c33542e78dbe192432f894f129234346a18031138e252a16dcde102d506ee0ce8002819f000c067819d93c624d43fa40cf800604943df8ef312a5033691384c70c9e489c89f85930cf24d1c0ce822b1211004e1c1838704620f9a001c003019a033c4a6801305b600c41738947079a256c10188f512ca20bc1cc84a5226606ea1e6c003019a033c4a6801305b600c44a3882f0faa1e1425282e711ea0e66699894e85cf25944b086b912a6114c27242db85b6252c00980cf129a2594417832d05ce1a8c35c89c712a50cb62f8862e85cf000c4a38013105e25043ea8785094a033c306894c85b725040098003019a033c16d896911ea25344b2894f0be215fc9ff82e51172258435c8ad107310b6e16d894085cb25944b0894f1436026216dc8b90026000c4a3882f216e252c13980cf019a23dc4ae88f5129a25944b0894f143617c487c80990afe47f435c8427100635ca15cc7db1156097c19f87a711ca0b943c24013819e25340668003128e257c4178667001e0cb41e68013055a1fc4125c75912821fb46f58153083a0cfc087824b0db61b644958075045e0ae4410424b925a07448eb85410b0e207447282a5064a103a087c69102ee24b408791d682a71fb46f5815302de05dc26887850fd2164c34b41538fda1a6c07886db0db213442b493c100ea16b4030c3412009004e00180cd019e0cb41e6800f0cce25344af84e90062257422f82730eb2251c4b28961105e092c48d8f3f11da286427280130822104c1738417125a252c36d86d9128208c403a88b910420e641528f308027117c70283f500c20abc16d82b1106a07ac00981530e0e172439b44e98062000c4a380cd019e0cb41e6827312be199c3ac894d12ca25841c584531e7e23b42fb824b123605841fa83f700c20abc16d82b1106a081400989a50906094c45f8d1682c310442099479129501862fb83f507ee0abc16d82b1051207ac4da89fd131a0ce442b848300c2076c0b044e5923620bc35185830d7624b44a0841111720fd416d8398879b257c1d78666865b199c067894d12be033415688f905c325a44ae829393920a4a156d2e5129d0a4e124895d075a0e42140c6670eb2242a125c9530d72282211cc4c70f0906ee6a7895081b31f6ca4e40cf8006257c066859f019e0364333800f12ca1d644a48953128e20bc0dd838b12e608e4018894124722544125892d23ae133c780894f15923252125c9510daa42d4015423992a6251c4b0882f08a608e45348df90daa252c169841304960ba41fa8835045e0a944ad892b104108e62298953128e25944b0882f125a10444a083f707ea22e491c82af05b6254411c857d0b8a0e640c484ac847329143998583073106ee4a3896512c220bc4ae89c9037600c452989690386252c5148c0121fa164407a841308aa45a44dd80b5049e11fc1fa8813128222e491c8399067225442be89b509c2063c38385aa837727244ae875912a6251c4b28961105e23844a58a29128203d48b48c1311720e644b485711e62475c152892d0cba37e206cc0cf1292167c4a98003128e20bc03480d911ee25047ed8acd0faa475c3c2892d098e37e447a82f305da3e6404884071bf602545a140d9806203644a5841312823f6c10688f71ae625720a6c95112ca25844a78f911dfa135a06cc0eb0a45033e2cf89530006251c4b2814d129623840188941128e033c22981e10902105c39d80d8829b25940f0859f12a6257c066800312c20eec156814d006230140dd8e71089a272447b8667001e1d6411c8cdb073108e62b883cd1e6106ee2cf814d0062257c00182ad12ca07844b0832d084d05361dd896503c2114c66b40d99172)) (q (ReplayFast.packedGroup 6 0x51a2000c0cf11f220bc00180cf06e60bfc04a8001129a253c333812512a2139c37b893512a6257c3ac800f102239444b487a9029237ac20b82390062455c31c871702ee03dc4ee9241018900064a785f10006033c1b982ff126a254c04a86f712be1d8c333838b12c2003c76e8d45182a00fc3ca898113b6009c39f8000804f27044a78759117225843e98d171b4e23040fd825303d60c2405b802d19c100064a786671a8a25443f585e708ee3f8401882731a8a254460a85f11dba20fc420876307162584362853d0996013c093800109da0a544a582d707720d3c0128351004e0dda000cc15007e25c46a285f11dba18ec00080b708ba042a04ac37312be000c067809505fe24d4333838b001e113c4b4827d0486253213ec94f024a254427387bd1ae9090e4b4894f0cce1d64121827b90222542121c95312d211dc018894f0ec6199c3ac8961105e14342f387eb0486136c27686c5094a13044e98c150f2a09ec0f58351015640a44a5427b8be207c41ca8404848725843338953129e17c43ac89d30002117422d85f112a62584121803f1eda063a121cc1512a5000641f8841156231cc60a827b04fa090c01f90bd08fe25bc48e80b10002185223bc94f0cce1d644b0841908a620444a88125129a274c60a835b06b200fc0e388c109da31cc13d827d08fd113e4a9882f089e04944a68477082e00c223bc7ed006e0b5c03686971bd61344202444f92a6105c01887ed12a637ac64c82d7089e08e4268894d00da1a5a227c951129e455c20244178fda0274822894a880b05dc34d43999022253a18bc317064a12521b9c8f7019d0256001893501290d0e2f984b112e90b162f9896112ea19ec018824182a2103204ac0cf11ee033c00186670e8a025412086cb11f20dca120c003019e199c3a2809512a225341208521005509064af8667129a1a8c0078a0913c6033c00186cd040e0e6416288f90f5239444a7409592a6278c00182410bbe1a8c067882f024a1fac4a68a09012a1b3410382c505ae27ea162c6a3046623e43c49307129e129406385f10c2902563518a090fd602541628399006e0d0c47285bd0a7a14d402784cb052b0f4414a43998aae254a1b9c28912a10b16039806f0de5090616282db05fe09044a9894f129a1a8c067800306e61b341038cbf1246318c4a58411006208cc4ee930707022a2482543738be21c2c631803113ba248c20890a50d0d0bfe12089e285b723e406742c58d46033c001882f0d961b7c8d389e311f204944a7895112a6455c65f8667129608cc7954289a2ae253a103c6cd0da201d20ced30f140d060e3f683988207239c2fb85f50d2e150440e904703f21402067c003033a25740c1894b069628a408189c912be033c4a6800312c220bc3b1820712a61b3c49a842912b620dc41a83911e7e42e4162420792960d2c4b08841107e0b5c81887431e7e289406986c68307040c4e4895f0306033c4a6895d00062584417827513c6254c3df82070d461b34368912b00ea08cc79583870702199c06383a312460bfc21688eb007e28b41c84207905e000c0c1810304ea278c4a9895f019e25344ae8961040e17c44a7870d11ea1a6c34b8667001e305401f828903e238840bb87a909a1081e41780030306040c13a89530f7e278c16d8207018e0e1c693823306e615ca16dc95f105e000c0c1810304ea254c42087bf13c60fac067894d12ba2584208912b0bca101420b861b1cc6166416d86670ab23b74491817706aa1b0c207869b007e31b4213c9a306020aca20bc95f0996162426281d102ee08ac23b92cd1e5608fc3d48d170ccd101689585e5054a100c16d858903a10b6e4af861b0b32199c00785410eb22072103c82f0006060c081827512a61efc4f1895f019e25344ae8961040e1b0c3ca8417054a0b6c30d8667001e1d6476e80350912101440e854103a10b6e4af8417084e10144b18409105231b416d4405880a05bc0bb81750456349c0798e2f057a28441c087e3027e01d42ec87170e9d109e4ae89610912127c24e80351932074476e820902ea199c3ea8a2e882f25744b0840701421034414802302ee122401a8edd0cce1f5430d849d1685081e41780030306040c13a89530f7e278c17f8207080e0284206882900460dce0b7817700ea15642f284c50b31081e17f882f0006060c081827512a61efc4f182a506e63cac30d82070ae60f360b792c702ed0dce081895312be033c4a6895d12c20dca17fc82f0006060c081827512a61efc4f1895f019e25344ae896105d608cc17f8f2b054a0dce333800f0eb23b74491835506ae10b401f8615103a276c0e38547213d09d636789c68207060c067894d12ba000c396895f12c220bc2f983cd12a6105c3fa895b139203e44a589c70d461b94371823318464c1a07cc5f30ec220d441b834b138640c42c888ed1e0e42e401284ab01c60dcc0e38995100609d408180f92109105e1e6824112a50bae175833d1f310f3620b80cf129a257c3df818d03060fac1d689c90d5e21042f9895d12c220bc1e689230cce10b430d803f0ec212944c48615096a220c8544417831a033c4a686af105e105c85b8556882f033c4a686af0be6060c1f5895f0cce0f36420895d12c2248c216803f13121e6a1ccc13912d10b9e2508f4685271bdc34d41838a5e00c4067894d12ba) (ReplayFast.packedGroup 6 0x257c4a3922d129207842408411125a235c63a88d9146203b427b88f50c52254433384a50f5e3a020f6c1c314d225744a08c29129207b44a78d670a5e10e44e641ed94d22a8432480ed0c42316c267934e838721ac534934f0a4624b4038807306fe3a820bec3c915d100ae0e188f90055051688091c280570e8c0e1802b028a3b8c12e81ed02fa23dc11e850d00e207bc1af86031dc609cc1e48ae91a3247320bec6e7009619d43208433099e09641118865053223dc46f87fc828b07b4373825d00e2070c1d1918701d61a045a3922d06f6088c314858909864b6c0629217028a0a341d0933d256e05f4395869686f707b437380eb05fa00ac336871d11fd0bf6264862284bb30a401583c9005624d457781ed00e201cc0fb8d5f15bd07b601581c3074600345a38383070203b403a822d1dc500ae0e181ed0056461c0758b4705f200346fc8543129e23dc9e781330cce0bf44b290b512a100ae0e183a312920f144b493610056003403a80ed070500ae1d181c312920f144b493611bf200ac1c2837a805701c40e18949078a25a49b08df900560dec0fb892d00e204b663a8940805704b401584c906f504b621c803100e2070c4a483c512d207b44a388f70cce1d449b08df912c20d7c4178ddf0b1a2fdc4ad8945101a257c44388f9129e0c2c453402b887200c409d841100e20e8c0e18949078a25a40f6802b11ee4d846fc812d06f6114c35081f712ca286c39c84830b860ca42cc89410ff20a6c472825d04b216e4045855b116d0dee1bd83b7129d0dee4a881c303da23dc333915705f907b62538949078a25a4510823128f203b474f800c8057070c01581ed12d20f144a4918701d62d1c33182f9001a37e48bf41ed8056251c0e183a326c237e447b88f9070a253c07681f700ea00b44a0887103da24b448b855d06f50e161c1862909920032015c1c3070a00aa1dbc8f903850e1601682fd8c5a251c1d186d505fa03b40758949078a25a41c2893512b60edc406854104d6257c6ac855d00190ede07686d508724eac13a855700ea1634261921b0d2d0e1607586d50cea19047f9880d03a24eac2d089c685fb1b543168951128e0e8c1c186250c5210e40068ff30b2a074434b81cb0e7e25048b288250d560c0a0e1c727038603ac1d6922b076e0bf46fc86291fe617244a785cf070a00b491e81d08b9f03dc1c242fd887e0bf22e4c727075a0edc0e185c482e7286c1d88172870b0e8c39385c9075a0edc07581c30b8a2574018905d0822003470286e702a218a42618385044603122e4c43920b917161d88937166d070e39381c3075907760ee85d08b8316b47e481d10d36162490d45ad8c4a18a439f85890d2d16ae25a80d68b3f21f42c9c0751bf218940d2892c8a5720240678961102a14ac40b434386860aac16145879fe618a22c0c6c9025627ca22fc5630d2d091622f8cf90eaa3abc7d88245094115fe3f690488adf25ac413429b85320a6c3fc804a8aaf477c04545478aba20aa29ac16f0a0a3a6c0bb45058aca2092128c8a104a2292a280c8f51289138671087990f2e094427044ab895651dc34b44e9863e005438c86968843158c210844e87c322541f04451915a1142268c4d110491396412839f09a3157403a44ab847237ac202421f843e3812250c109020e21e224fc5c71126230a244c7510ccd05a60b4869a88ef01343f985db0cd239a42d88e4688a3158c412444f840e105e2b183958e2e1a5a1b9ce4101d219c21a4c55d0d2d0c9e0e3806a85b705bc0e842d191ee1492157c7b70f6625a213ec3bb1291042e01c85050bd6005471d8646819f000c06780010fea1efc4a9810b129a23dc47c866700ee257c4ad894f1de625443da8e5084c713b40e3410b905e000c06780010fea1efc4a9895f12b620dc16d894f02160dcc3338759106a0e2c4b0826313ba00c413e82af1259098e4178003019e00043fa87bf12a6257c4ad82db129e042c1b986ef0cce20d41c582d10d9e24b4157803123ae09d421d826320ce2542131c4cb0bc216642ac8725081e05d40bb80151d12098c1a48326855f199c4438759129e17c4396896113a63b2c833835b06b2252c4a8800d099617844f685991a2e23046d38541001608a440e89ef13520abc2e98eeb04a50b46417800300021fd43df895312be256c41b82db129e17c408583730cce221c3ac89610e163b746a2895105a224b41ca80311d960d0c1ad835912961ac400684ab0996071c4f688c0872b475c4e384cb0bc216642b7801d09a21fcc04242d192c21a8c37183430cf600c40a891ba85670ee44a5410b819e23dc000807712be0b6c085895b0fea1efc4a980030cce1bbc16882b286ef07ac4f542b38bb6253c2f882b30d461b3c39e870b0d0a150417fc4510b810ace01887590be220dc4b0882f125a271c8eb894b09961bd42a085550e163b741a783510d0a1a3440e86b1095626244d1815f00fa0aca168c95f0cce1d64000807705b6000c08585db129e17c44ad88370f7e254c3fa8961105e0bfc4e98ecb06b2252c9a784cb13da166446085410aaa1c2c16842ff92be199c3ac800105b6253c4ad88370f7e254c001896104fb1a8c367870b0685042e067800105b6042a121c6b10c19042e4ad88f70215058636786968217253c4a8895f012b419c333403f8d46426c367402782c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c15e865f1ffe306437d862101be03a43be878104ce390410582ef12590af601588f084af197c1f241f98dbe0c747df892d0662077e0b78c5a834b24b42318914831706940cd810b8c523fcc0e84019926a062c08581df00321b7c2a18c1f097e037c07486a100ea197c0db8bf7057e20ac41390cd0ace1c3447a869b273237d200cc10b0dbe077c2a1818b183e12fc06f80e9018e1a8432f81f9046e00641ca41f980ea475c15e8299080e1c3441485690d2d077e0ef83850056252c0c5810b0cbe1b7c60c81b7018e00c4209837483bf00ac1c2894b12ba0d2c4a7895b1392062c085865f14521b7c03b83910b22041c7be895f1e7a25844a38a0b1aae30c4476830903f218c46e38496836f04cc12b91d8831724d401581df1296042c4e486df1452197c4ae82cd0316252c0188413069638e460c418b8cbe1b7c6d5818b129e150c78083e501d2037c0db84d28317257432f802b14521b7c1f2865f0dbe36ac4a5834b12c2049c30189470c8a35645fb841123ae10fc8a791e50eaa041c34a837103161202166c34b12b625844af80cf072233ac166823700623c1c2098c01041e289418688f302ba3a2c24b42cd92be033c1668f0107ca12944fc849f9d02251a166c95f0726033c4a78f3d07ca256c4a889f9128e127c40782cd0941129e7f9882a88831c34164cff50d2d06de16481b6887f15742d6912f01bd077e085865f0dbe077c0158a29120a1bea1f2c6210df6133c3be91d883bf00ac51481de821724d4085865b00561b7c507895d139225244a583e5129e2a847e4843f00de4ca4018443f805637fc3508a29062a4ca44cb43e592960ede1a58d6712910e560158dff0d4228a44bb83150a4e3c0c4cb4315a3ae167c826892c80df3f2403781a508763614299406f9ab23b54037853284773f2416a410b926a1b7c015838513920e5455086491f9208ec085894b129230f44ae410b8056252c2088413021600c211dc6210056252c4a4895d07ca08ec4968411187908ee4a5895d009628a487a801d047623d433387fd190e0c544b443958056252c4ae89491a86253a085c6df0c9218842678f77237620a447a896302150e160158bc886f73f242c34347834a066c199c2d50c510cc634d82d524350c7636f85c123ad0bfe0e881cb2202209217ec8f7128907760eb81dc846f08dc31242d583a23c8c34d4299857a0d1c0508722851b250463a892c825b04b44e34237901a202c31041f191d61a2a0f6c387044e0e1c1168a1683d3157c1ca41df93f2241a0e1c8f5146900ae0e1802b1205070e01581df038607a42088439001a24ac0f8892903da003449581ef129210e40188441087e10447d581f712c907be07582fc83db07b447c894f12a223dc33391570aba20342d641ed806225947d58949230e03ac3148ff3233907a60ef81c303d2250436f892d1ab23efc434886701da0e1c1c183cf046e00748d441e9968e252449a885b12ca24b40f0828c8387077c0e186a30dbe1b546fc843f168e25946cf89488387070c0ef81ef03d210fc22081f703be070c0f781e903e2251c4a888f903da253a0f8c00d087221d42678131826218a20f4c95b12be07c44a381e90cb615846ab896904464bf20f4ca0b128e256c067895f13f2355c0f4896884bb10cc03a41f180ee256c06794791de625a48d7895083df24d40e1c1df038603ac5a384a70a8600344a782fd12a2251c0ef81ed91ee0c0a0f4cd8d25f9070e4a0894912ca00ac0f681e90386251c28688b912ca25240f0895f03be2584496887318ea21c40c080ed070e0e0c1e78969046e392400e81f1125e253c50d825d0062446446c81ee84bb0cc47e6873901861fec394870083df2454206816f0ada1a7c17f41e992ca252401581e903db104421c8fab006107a60f48675125a291c63a41e98386077c496887318ea03b451883870706007486f41df84ba30a40f7825d0dbe077c32d856103d210fc22081f683d3356407683870706088c1f341df929207bc12e86df03be07b44ae829901da35645fb8439001a04ec0f4894f020200b42ae880c83d3192431084331fe6209447a8cdf273207a42d942998dbe2a844a78101005a4044314873f1fe61a5a12ec94103bf07bc404802b126a216c4b289c904ba03ac0ef86a30daa37e4374892b063a1bf44b482990062275c45191ad05da264214cc2c110fe49ec0a889192385077e075896512ba271c9a7892d0a8614bc01882fd0822253c50d8fb1020e0e4470283f5090211fc0fc81df05aa0534623425d83de24d44b2885b005625240f0825d051b1a8c94886d484bb271c4968333006107be4af81ed128e07bc4ad826b04ba30a436f854112ba2524146894f1ace23ac46886f70e161a5a146c95b019e251c3248621094a36d4398425d928207be49a895d03da282c4b281ef0d461b546fc86fd04ba253c94c85f9229e2524343852f01d6054443f425d83de37e421f81ed1416033c4a3825d244e12943bc820d1a2509764b281ef0daa1bf4351893083df25744b281ef129e4a644a481ed04ba21cc63a892918c203ac89f862921ea007462682370fc509764af895d12ca07bc4a79299129203ac50d845903da251c4b0802b138e4d3c496852f006215c417e84111a9a254470283f506063e440fc82ab09ae22420f7c1ed005625944ae8459019e) (q (ReplayFast.packedGroup 6 0x92c0c5c9690f7a370409e414592be1d64067894f143633042fc86d5192a204440a87a912d2150411c8deb100d050e106913882830d3c37540d980021f5443582391fb62b34034802b11ee475c4968df908e2036417982ed11ea3fe40508dfb10522d0a099c7d510d608e47ed8acd00d21b544968bf105f20d1c0cd85931692228c34d863d0b5e1e9a044c755092d000604480190056180c0db8965026618b400088f914520502000c0010266192c01581b71296022401884130daa189406388f906e904ce01581b712960224018841308a60d3400c8965128e258400086031436253c13b8e711292269c0a88133229e13740ae87510eaa199c34a86888267198c015894b0062104c36a823703a21a6c31285630e5645ec06381c50df20dd2044c001005600640db894701121a8432591d7026601bc4a088f510b6199c2c9892d058211c447c82d30ea222e44b2864b1296258451489c912ba0d2c81891fd08aa33fc0a2824f12d21ea41d581bf13723fb44a441338002022400c81b712ca00ac505813311f2257c067894b12c228a44e4895d01ea0d2c81891fd19d6180447a8667001e093c4418814827b23e44ae41338c9600ac36a81330285022600c81b712ca251c015894b12c200044a78a1b011201bc4a085f910b640bc09e895d11ee199c3a8818b026610a44a48ccb1ce2392c22d83a883171a8c6fc892b0d0e0b04120413d90b64a648fe894912d6198c8f88e0d0a6502260db80191436253c4a3802b12960fac00080cf12be282c04485f9205e23b41a8813d08b611740c5854b0a9221e20c5c3d71136205209ec02b1296257c4a780890bf223b41a891fd12ba40bc067896107d6143430188f7001e205c40a854b03d6071c4d789cb18762a743bc836506c211fa044c01914362594015894b12c2180c48d86d5026625241dd81e10112113473880f50279050e60f823b0c4904f6212813c8267198c099862523ae03a4146408980de1b54015814323ae10f426481330c523f246c2808882871b54146807f82de1022037c6d51282216c49681f923ad00060378001005601fc0db81a30c0600ac316801912ca23e40a0c6fd0062114c4a5841312ba0dd450e91e509ba02b42d589bb0b7d01fe00088f90056000436a806f1452149c93c8385129600c44ae8413187a252471c854280df000447c8001005601bc0a081b7128e01fc3278127003225944a589511282216c514895d13920d2c0a1857123ae164c160856f11ea05143d78666828b3c2c6a58969041a20820a1ca291296257407a834b19d6258430185dd018625ac245839f1c1a2264055407f80322594015894b00fe25420a0c06f000200ac00c8603036e25444a380cf12be282c4b28141024e23e44a58a2912ba27241a58ceb0bba12cc2a285cb0d4e16120a0c06f003206dc4b2802b12962544000807f929223e40f083bb0dfa25844ae89c90696479407e8c3d084a2aa40c98485060e063a037c019000200ac36a806f0e3610740a086f7123606dc4b089511296251c067895f1416259403f8143129101fe015894b0daa150c78080e9094a0a343bc841123ae086c2b8807e8287180c1dd81e10e72050c09a80c71eea18a409e84a504361de20a1c5190a2e3a020a0c6d5058e25040a2885b0aba476209ec7351f9a1602037c2c90d361a5c327837a80030504000813d005601bc42d81b71296253c4a38031069a104c229914f1b5215ba037c001028200ac3d5806e8283099c36a8001027a0064015885b125a062c2218de905de0be425386290c4219d40a08143181a233c151827708ad099e36a8001027a006401582370cea06dc4a8894b129e251c018841308a60c0c4488c75134e03a40a88332800304f400082671bf20b0423d86d5003200ac0db89511296253c4a389650ade17e48fe895d11ee3234333426780021b5401581b712a2252c4a78947141617e40238302800304f400c802b0002216c496841123ae10f40fc87ab12a2253c4b28299018e18a47f980e504cd0a664a7801912ca00ac4a8837511ee099e85a866684af156c41241f98aba074409fc53502ea4402000c02b036e25444a5894f128e282c18180010bf2011e8fe8688800306dc4a7801912a2251c1818a0b0056252c09e8001027e31d4146842923ae15c4023821b08ca18a42528778836f00ac3d541a58fc2096c3d3413f82de0b54314862101d219d209ec941003324d400c406f9296253c0188a0b069a453a00cc01911f21b7c00c81f90cb600ac77990110c4212fc037813d006226144a5834d082604fc07480df009a0f540fb8259012e4e6a09fc94b018e25241dd8370827b00ac00c81f900de1b7c32d8621097e4044779813d01d2037c0fb813f11ee35645fb82bf02761fbc105413f83f21b7c32d862100323bcc01584a5027e23dc4a29232827f2c7c591869d09ea3a0209ec02b003223dc7a7406f8dbe196c31084bf0992404477991d7125a01bc0db80e901be23dc18a859f034a0a6417d82f70bb61c5c34b874f05ce04fc09e853d1ee61ffa037c621099201bc7e4831483f300ac13380190dbe07e44a78951057a00c4229894b0826253c4ad8951134e054434d86f711ee233433341f9929e254436f831d11ee199c12b915703f10c764a7895b12a2251c186c8f7059b465c33342bda2ae02f2133c08f0032) (ReplayFast.packedGroup 6 0x36d441781bf0be6119c476424b88720904122c9c70dca090e1608848848320bc6da420191ea017207ac7550eae17cc309819919d6009202ec08f128e256c4a8894f00ba0c344e440ad91da16a4620405d811e25444a7894712b60b34000808f129a25444a785f1128e27c44fc895b12c2001c07a84e300ba00b4725824309be184c0cc80ad0402252c81782408403253c4a6802d0be2184c05680c71a661a8c4a381991c96137c122892d082223dc01889610a5e25748a78109040109161af882f12521dcc7a08757041a0cac3d18389074633b202ec08f0002001c4ad894d13f227c44a3824500ba21144238001129a253c4a585f112c21cb448d861301a615ec306405d8ee600044a8894d129e252c2f8861301a623dc3aa8757129625844ae8a291a861da40e38d3300ba0db2122c6cf000225444ad894d13f227c44a3894f01ea00c4122841112520034228855d0a8e0c7c15280150e3205ac0a883f8848b1b3c000895112b625344fc89f1128e253c07a802b1ab220bc12588f7006225a42f884e312ba0eb43b987570489092e47b85f10ee61d5c7a0820d04963f1c3938cec849709cc0c0835f041a1e8c10e8fc70b9a266c4a488c31b360f8207ac5f112c203d44a581b70e16392c27f84df205e184c0cc8f8d0483071c1b641b78d9e06da07ac5f1087234cc30986a3018e24b407a83868477194c98784c5104a0c7c9fd912f022600e42de8646837f1b3c0a2855d269d06de0db91f1037e058438c8717087a05bc3f2403f807e271a0dbc8af115a02f40db4237a196005205ec7190029023e05e8007011e21846af88ff12061ea443783bd208a2c520efc79f0ba2211c0e2c31b119106fe36781b723e204ca0dbc8af115a00540ba816b0aba207c8ec4193876247aa035c06b032506662f98f1c8327174c2e888ca82c32fdc26841358e1a04ce36781610aba15948eb8075080a05bc76a40bd800e000405e808f1a7e256205ec00717b2240c1e383c9077a2c2c5778b2508721e443718f1080ff218421086cf005613a42ae91d680df1c3436781450d3615740b791d71ab1001e003895f16ca357c5dd402b8d9e24b2003c007005601bc03f8001017a23e4067852f0e6203ce1d78e8b019715040a24007805601bc03f88890002032c0678951129a253c2f884e3000e46bc4b4400792a2253c833866711ee1f6c000894d0a5e25740998d6717a642dc4a48595000d032e037807f11fe1ea443787cb12060ef41d88b1520c22cb203fc95b00fe1ea443789030e0a0ef48308b2480ff23fc4ad406f800227e404780cf03262532015c00100de03cc067895f12a2256c03b802b00fe04d40cc895f00ee256c4a880cf11f2252c4a685f312c228a44e4895d06960ebc1c88761019642e467583111a6a432408f413592a204d40ccc7b50e6104d621c800111f225342f9895112c2032c46188c51a6a171c4b490270e4e252400981dd018e04d428b8612805703cc000802a832727c424f41458e1a058207ac82f041a3d0203fc70d0d9e01fc34d840102de4772079c06f017b02f447f407f8d9e01fc49686970d36475c21e8403261e05d42aa855911ea00542028cc3100a281a05ec8f519ed01be000806f01e6033c4af894f12b625344a885f109c604cc07a87b5017904ce2f888891296258451489c912ba0d2c79e8761212a33ac85d85910b4e128484b8307118d03d6079895b12a2253c000894d12be17c427180cf00de252c0998a2901e904ce079895b12a2253c4af888911ee394433340f5939225741a58f3d0ec2164418884a081e723fc67b806f012b23dc5e4407f98b624a403f406f80de000421c80f312a2253c4ad8077012a1ea43da87cf259a199c4b487cd28f242dc0098c5b0332395204ac95112be02544a8894d0be2257c27180cf12c203d43858d3509fe503c4b480cb0ba21f34098cd9b129103d6067843904ea036443b83cb245e34d44b440f380de000447f84390f5221bc67b92cd0f9a08c485b851b1ca903660ef8274807f1b9401f82331fbd01be00089f911fe00ae4a3895f12a2256c552894c803303cc9738e54800300040158019234a2502015c1b7003200ac4a5800101ea21844a0806f00620d34209845301b20fd4152882b104e433446782390f0a133c2b340d9805606dc03780310032000407a894110c21b540998fbf0cce37dc09884c701b205140c5c8f9029b275c4b4414590c21fb43f491391bd605b48ce869b0bd247ec20e40d98062114c4a5841310c225444b2894f09ce22f46e8894901ee09dc4d387ed0fd205446f580e9018901be00c800101ea250443081b70056252c06c866700de23e44ae834b285625a43f691390f0a08bc2678df9223501be00c81b712ca03d4037894101b2199c4a890b5129d03d60db802b1296033c4af80f500620d340a28667001e1d64600881511da05442a086830daa07420a2c8f5036e03d401884530056252c209834d12be00644b28001143622f44a489a707ea054415582b1029a1b5416a8a3281eb06dc4af8951003200ac000894110d60364333800f028a062c0d180f4831706dc0c5866681eb06dc00c80011282036400780cf12be199c3ac896512a221ac0c98815028a00ac4a587ed047237ac05588f912c227244ae90fd01ea0d2c1278ceb1105064e00c8001036e199c007814512be))) (q (q (ReplayFast.packedGroup 6 0x121201dc019000e14343968001008e25844ad894d128e253c2f8806b007e252c01d89450cce1d4463e8c791182369c26d823f0c9a257402f81df00ba40bc4e980fb06a219a410289a504a60cdc10c804280bf252c4a3800107460eec1dc894912d2013402f8097094a111c3b9882f105501764a5895b00022534404850d0e5a0172044c94d129e17c4098405d92c2253c33387511b4e077c460864d18f205ec2f8902f0266274c22e8351040a2694129833700b900ee023894f00d600fc4a58001129a251c00c80070e5a06dc1f88089007623dc4748765139203d2044c94d129e17c4817878f12b606cc04088f7011103ee4a7870b129a252401684ff01a2336407d90c5005102262f88961139225742c890fd0f4a47f408380888367253c0d9850d12c2256c4a7870b038a25320efc45b065e42644628847035107160cc84ff03bd06a629b81c4826707044d681a90ea217c481788ed07520504257849b0ee615dc2a8403f80d60004023894d129e17c44a3895b12c20fac00c800706be10e401f8133128a199c63c88c12146016c0fd81f5071a0d7405b802c83eb31e44a7870b0be2428c0fd87511b4e230463e835f12c2202448d81f5026a06b422e90af129208044ae835d240602e49048d58840319a44a78961071620b44b48f1107b601343a4914683eb116c1979055213214dc1ee41358596070405c89ad0b1d04ce4a7803f0e1610e44ad8129105e249c703813512d101ae0008047129a253c2f8894712b625841f58019000e1cb444688950cce06dc099894b205e0fc4035896d007623dc47487550ece25746a691b5092d01ae4a7894b12b62234333806b036742ec344406b929e1c2c4ad894d0be2258428684ff00d504ce0038019008e253c442895b111a199c0db91f10dca1c2c000894d0be2251c4b083eb0a1a1cb421c81291ab220bc0c081b300d604cc85783a3054e25220d9c439129e1f1c09acf1111ee252471b895c8267060421c870b0be225841f5806b08ba42bc4a4920301ce25748448109041a0e4c474877480d7225444983e1031e262c03584b70d5a3f440c28614819715742cc404791fe240c023894480bb232429b84ea807f10e436782751ab221a40b7813312c6397438b80148033000400c803f026a257c4ad8947141600c402e894b04d6154c065405d8002001c01f81351416251c03b894d12b6257c067850d0e5a0d7c280826b1aae33f402e8774826b140447f405d9862230c812859d03ea268201fc019000201746f18945007e2584067895f12b625344a386670062355c18589d3060a27dc1a980bb86b20d6c0d9405d8032000402e894d1416253c2f884a911d9017647f8903008f0ec4168402f91ee11e200cc01911ea251401788ff019d00be003801911ea452c4a28de3005e18b41f5850d11fe257c33380bb15620c2c27889d513ee205c81289ab208d00be4ad803f11ea006600c80010e5a001c01780cf0d3a0ef448180ce805f14340178de3128a00fc4b0895f12b6253403b8947129e199c4a580bb0be2011c67e89eb2125011e4768e81095e0502017c02f129a282c4a7894b007717c4023402f805e37246548b1e805f2c9473a88f716790066000802f128a0174067895f12b625344a3894f0cce355c4b48019138e09d4351870b00750066237894522ea10e4844838107b6006202ec02f007f251447f402f8872000401f89c704ea1a8c37282d3005e257c4ad894d00ee251c505894f0e1612c461882a5058900be0178439045a23dc5e58902807f001c000805d12b601dc4a38a0b129e25342f8895f12c21e3c21c850d1aae09ac4b488ed007e30c447b894903fe25740808a19158218da02ec00700ba023e47b84d880d7279c035405d887223dc507803f8fce0f6c400804d070243642b982fb01ba22c427c84bd121900be3e388fe800f0004003808f00ba218401f802f129e04d401884530402252c1a6841307ea0a9447c882b12ba4c3c4258d72840300fc04781350062114c02e8001000e2564402802f129e21844a681bf046217cc7de84a5261e08047df86a30c190806430882b054a00c4208846707e904d60478001000e017401f802f129e2184094894b026a2184372892b048504d64a6807f0be621847df842923ae04d4252823b14c2252209acfbd041a35cc09e412988720912017c95b0cce22344a887b510c225344b085f122ae139c03f802b12b200c420884e319822014229871504e6380464a92b30eb618dc3ce83f5005e0c241ef403f91ea001c02e808f00020fbc4a68951129e17c4430895b007e25643d487db130a25a419b81351c9600b407b82011a66184c35180c71f7e1044241847f02520e8c3a58948840325a419b84a50a1e36446eb88c90dca22ec47b83ac826b00c4015841114c61a2201fc5f110c201fc3858e4b09fe137c01f81351a661ab447b894b005a25844ae8a29069647f487e810919d607f42d3413590c21294288850f1f7a369452b8969104e0cdca29405d80ba023c4a38001129a27c44fc895b12a2258400382010cce092c4a582670d9e1c3434d8151180200c4120813484cf1d4444685f311da310446d835106d208643fb8614826b1b3c0a281350e1a1a6c22f856508760b040ba801502ee101c19293888497023c4a382010cce1d444ad805d000225344f880070496) (ReplayFast.packedGroup 6 0x23dc43083a300de3b8c3a080710dc617842658e630b32290c2ad92db07420de48ca402b800201ec4ad894d129e033c4af8077006217c401588f712964b84333402b80de25a41e28d3512921ea4015407b91ee01ac47b806f1dc61d0443a84cb056e23fa037c7f3207100ae8ed874100e245c200dc05d0032001c00d886100be04a41128eb30565006e1f5805d003a0064003850d0e5a000400d896112b625344a780cf12be01dc2f888f70cce01bc4a583bb077225244b48669009a1fcc1c791d700561c2c76e834f09623a2c16183190a960202015c02b18b605bc8e3406f819e012437889688037017400e801911ee006c035c3bd032d006e1d1843900920e0c1c08ee301ce15cc11580910a3a006c06c405d803a006400380011206256c4a6894f0be201ac018845300de23dc333805d0176252c209834d041e35847658c0119d6057403d40bb911a2024018845312c21d8c48d8215047a1ea44b483370de2426429b91690689017643080310d9e00ac02d8411001a252c02e898480df00c42298001129a253c2f8895b12c2033c4af807711ee199c3ac82c302423b2c4e9896912960fb42f6947908fe12044a4800d1eda15c40ee406b8002240c4a6894f0be2256c4b0801d00321d8c003850d0e5a246c037880910c201fc01d805f02521c2c3338969055e252c023888d066e1bc4464857d118201ac2e9859b0b3a22d43468151219501be1f58001120625344a785f112b6258400e8019000e143439680cf12be01dc47b866700de1c2c3788edd12d201242588e8b05860c644a5854b03fe02061a881c70452279c4d985d31876231a037c95f0002256c03b88f70cce1d64067894f129a1d8c48d89d31d1604844b48049129617c44b0850d0e5a3db461c8cd91a66184c4a48575018e034c1b38669084615ec0ea8335090d01ae4f489eb137e0504568885480bf21843f98e0b0c1d01766b087f30285012621c9478803b0064003801d14521c9c2f683ac803b00643b180070e5a0004481895b129a253c4e4895d003a00c4297804912be01743858d4d229e41d44a48fb1020e017c4a58413041e33ac6b083f500f645ca02fc031042a17b43ec814c80bb006443080070d9e00ac02d800d129626146a187f3129244e45f88669009a04ec0d088e3028d016e2f084cb019501262f889610092252c79f87611f62343408481071292071c2f6899321e625a200ec001129a17c44ae89c912c200641f5801d10c201fc01d81290e16199c4a591e5074a47f43ae875b0696041c35886ad19d6088200ec3eb12ba2724000894d12b6258400c80070e5a246c067895f00ee01244a5801d0e1612c483a89490bda25a419b909908fe12141ee82d9102e206447485491a9a06c43d040498be21d841a590bb0b2240c46a18f3d11da42e408381c704521d644c989a90092078c6e18254808f21848f888270dca1c940978fbe807700644308129000e1f6489991390996475c3078a5710910076367843901b209d42048963003a3952019cc5b124e079c0a3874f018e170c6458cef118d007643a8c6d105200742b4816a803300cc47c8047074601744a38001129a00cc00c800714520eb402f88f517ee199c0df803b0ea217cc29788ec808f00cc47c805d128e00044a6895b000e00cc328895d008e00c429788f50cce1d444768fb11b8e17cc07b84db0e1a191a023c05d12ba251c000894d12b62584003801900661404316850d00de17cc03580470cce1d449f782511b8e31e471088ed14321fdc02d834b012e020438886850cf60b742498155064e1dca040c751031e09344cc84af262501ae446873080bb00cc47c805d07620f1c00c803303260e8c03580070a0218b4286872d000228a41d68b2f1446017c47a8bf7167206fc44687510be600ec59588ed1b8e31e41ad87f700b6025c040871102b619ea04bc70f0b461a12040c35b06b20f7c126832f092606a40ab81f0807710e44e3803b070101ae019805d11f21c1202ec1c30065016624282df0901011e47a8032807708b437240338032001c286872d000200ec023896112b625344a3894f006217c402e803300b201ac3e38969066e232429b88f70cce1d444608ff71b4e23b42e9835b06ed01ae1c5895b128e2584286827311ee2514333875118f2230402d8da711da3b2c1ac835b038e08a44cc89e7135208741298c3f065e373202cc3a3128e00042978a290e4e0eb4476805f0cd201343a88bf70cce1f9c03588271056111c29d90cd00b101ae02982a1054608b42d74033808e256c01d803100ba253c000894d0be2251c4b080070a1a1cb4019809700d6020417e81de812f256c0188453128e258439687c712d20cdc69a88c908fe42644178847082206a4015892d0e261674625406b8716256c4a7894d0be2251c4b0827311ee2514333875118f2230405d88ec806700c422989610a5e25741c888ed2166359c0fe87510eaa041c1348957132a00cc02484970f860cdc69a876b05150126197804921320a3a02ec047129e251c4ad803b0032001c442888d11262254333805d11ee0fc44a583a3000225342f880310a5e257439383ad00be23b402687e7235a1d5c3aa805309420a8411f914480bb253c000894d0be2251c47b852f12ba23b4859875700b9017e3938f6b075901763aa84a0808723dc7ea403f851e)) (q (ReplayFast.packedGroup 6 0x2554496809123564c12048c86b144215fc405880c80df4a0c3dc83e900de4c748e8404980a600744358049138e1b6414a80859dc6240a040c86b02a61fb46f5841d021e258c03bc411125635cc16a8ef880bb21ac0a9402f805e007402cc90317ae283c0c893ae805f00743d5805310d642dc26c402b8056000400e88f716ea1eac69280a71c062b8457e85ed16b100ae0008f82803b001c00e89650002253401589471416014c00188b9005e1a942f986fd12be2584333800f1dba37c400284ff01723aec306831905861bfc39984af0ff607fc1548878805f00040038965129a251c47b86a50be61bf44b0895d19f20ffc308898d0cf61bfc0c2402b803a257c00380010006282c02e800f0cce253401588eb055a251c47c8001129a17dc2f888eb000e25944b08053117227244ae82e11a760b0c03b8127005e252c514859121fa11541278291130626dc08681db00b100be2fb896111720d7c017803105560ac42838291187e1de44f487af096e1814332802880ef2574475896112921c9c0f0839108aa01641278291136d00ae00e805d001e199c4a38a0b12be001c0008003129a01fc015894b11f201da015c001000e00744a6800312be282c4a3805d0cce003c03f88f9128e014c000895d1a7625a4476852f058610e401782a5081a05bc973802b03da195a03fc96512c2253c50d82ad1d6a3db405b8ebb1ee20b0c40a84ed03fe12ea02ec01d00022534196801d000e000c4af8a0b00ba23d404088f700fd02064a78947000225344768f7111ee136c0038965000225347b180b70f1e2584029895d0a5e41d41aa8439129200bc4b4832112a22b043ef881b102a0a944429135014248fc3d3407f929601de8fe895c80bb00740038202805f10e41ed880123ea0e0407386d91d7d007600e805d00a622e40038001005e2e745b98bab0d4a23fc021c5f30c1a1a14399848d0a921454304402f80863464481802f1765010e000805300ba00740218d250be622e43a9805f0d4a240c69683bd09fe23b430881990d0a1ccc05885490baa03544bf89ee80e318440c2867a80bf001c02f906c808701dc7bc401d8086378c02e8053000e00047bc8c891a4a41b448188ff003a0e8c1de87a9181616d47b080710f5a28f447c8ae917061e442f88eb50ae221c436c88ed138e3dc405b90f9169a13b41ac867700f7071c763861280e3014c003800115d623e43c8804d170a21c436c85e3138e24b494384db0a72222c22382d501ee203490b8e308087010c03d807100ba23dc47a878f00a622e40008d251a5a345448188ff17ae283c5968af70746007c1de84790f522cc45118853009a1d4c66490d900fe2cac94388ed1d760d6c1ac90f91582020440a883d0eda047c8b186128103226c44e87d7008244343fd407fa3ea10e41e586d911620e0a03dc00100ef2f5c32a4071800e017e47b8fe480bb017c02e88f9191101ae68c8b7480bf23d402ec05f0e06001c5c1805d1a324a0a02fc007173a250c47a8007173a250c02ec007120623dc0b94053800e2502023c6d9069100ee5eb85248067124400a402b825a001e49a8006804f17cc4af8759019e25841a188ed0d620d641ad852a803b240c49e833a8037461458f401982ea1c6434d401387622cb43e28b36800f006c47c801d12b6006c00c80070002257401586670026252c514834b195625a43f9802710c244e4035820d08220dba013c0cf01e6257a009c01d00560064003801310c204a4018821513ae1fcc4b44013803a00ac333895d12b6001c00d865100320004067895f01e65264297801312d1007600e88f90035007600e801b11ea00cc0139385145205e45f1907a804f00cc514801d000e006400d802711ea218432887f31bd601ac89c87851bee24ac09d84c117e2068401d804717c64382023cb2519262bba01dc04d029d00ce0038019003a009c10a87a90fe62f3a013c01d24f2006c00c8763000223d40138273006628a4293890107860c8c01d8be316722d3c1c88cd3082639fa01dcbbb16a62ed43ac81af0be63b2a013c3ad185e32840134033800e00642f68a0e803b006c00c8007003a218401d8129008e4e6401988f9218d00ce02f807f00663efc72c86e48067475c21e84cb010a1c8c8f7402794fe2c1a00ec01b11f2001c00d8651003200ac00e8a2900260eb200ec01d0056009c029401d80a600ac8a5801d000e006c00c8001082a2f8c3f986510e5a00045d98b3914822c84a08834b072208fc2c88c9301ee2bac026838f23ae017407c803300d724b490e87868067316c01981e70072051c71a896280bb1c340a282e70c8d014e015914b003a0fac00d800114922eec5bc9413167a2ed4592875906960e444768ceb0be61b3c3868102805723d400d401d800e006c328801911ea004c00e802797c60f04583401d9616029c5da4013887200043f985ed0462004c9738c6b081a258c4148c6d00a640d400a829d039a191c2948e891caa1e3200dc019000e000400e805d0746006c015886111ee01ac4ad894d0062199c229888d00e226144a587f3004e37ac89c8785129208bc2608669009a45c496d80db029501c643083a3042a01bc3d48969078a0cdc4a488c90e82170c03886e3099635647de8e630b3210441bf855b09064b6c0ea80a280d7001c00c801d0036017401588f700d6) (ReplayFast.packedGroup 6 0x17cc00389650d4a1bf400684390c2213f406391f71291007648183c7001a0014001880900a622e40038001003a007c5818c9100bd007e2f986fd0d4a1ccc47f811b0af21454342848d0b3a153c5fd85d4803b2bf46488048801b00140038001001a1d8c00e8a29003e25844b2894d12ba252c37e86a50be60d2c66291e523fa02646a681fd0d0a19ec24c80b5036a08444c3810c803f2f2400ec003001a0014029800700020d7c64883ad003e25944a689c912ba25a437e86a50be61a1427e854120e2228c88089d7035a007200fc0530006003464884d8801b0014029800310b6001c000802b001a007c4b2894d128e257437e86a50be6009c67c401f92063e0c2f983b1166a2cdc68c86fd0d4a2ce4451801e80572f244b2894d128e25744a586fd0d4a17cc8fe802792d6007e7e58684801b0014003800106be00344b2894d1392257401886fd0d4a17cc21c868709fa0544635896308e606b4308801d018e296200ec5f309fe184403884b51dbd00367cb80530006216c4e38439000a001c000890307460eb43938bcb0706069c11186ed01ba162c12b80e504e223548c0800b9ec223fa002c00300a6001c0008005001a00bc005801f04ee0074018401f91f200bc42d87ed1bd6256489c8785142a467411784c10fd2158c36d816d125a00ac3a6803d0e550076000805300060014006802f00161eaa006c003000a014c0038001003a002c006894b145200c420982e90fda44e41068d60801b0004029800310b6001400e800b000e3e5c13b87ed227201641df82b90239002e42d82150fd639dc2ae930f269e364401340058006014c000801f129a251c002802f0062002c4a5834d11ee199c3a8890a8017007c0298003000a00bc018838b128e22e4003800111ee199c3a888b3001a15c447c8667129a25944b0894f13a617c49438c8d1eda0d6c1ac84ed001627bc2ea80410e720784333894d12ca25844a789d30be24a1c31a835b06b224ca006c01f00a6000c002802f000e216c006934f0d461b6c27e807512920f441c080670aca4672002c01f128e00044a680530006216c40489c912ba00144a58a2906960074018841307fa0a942b78d73217233ac7028a19284d0076029800310b6010c001805310b604fc00e804725a631b2023d1d708160b04013892c803b216c09f91d7142600aa002c01f12ba014c001885b003a00c400283a3075a011c36c855d125a1044247404790b600349a786db2379001600f8053000600740188947000a199c3a8852f12ba2724000894d000e25944b08809008e33e42fa85f71bda3ec422a90f9049e07ac4c689af08c23e8c1f982b4808f007c0298003003a00c44a380050cce1d44297895d00022534003896512c21c1c38488ed083637b200fc05d127a01740298003003e216c48183c7079234645828ae90f221b642ae82ff008d01763d580530006007c017885b11ee240c1e383c9160e2bac3c880730aba23fc3d48f61009a21948cf40478db2216c023934e80932dcc47b806a805f216c09f802f00871b640fc402fa196475c204840d08d60b0400a80750ac61b6c16d402b808e1a6c013c6db00e9007e3d580051911007642d813f0872271c20686db0db24cda002c0530006216c00388a308a241c428288270aba00349a786db0d1e1a4c0b084e5057e0bb415d846d070e005406e80bf0b2e074a001c01f12be014c0038001000625344b28961003a00ac37e86a50be600144a5802f0cce003c0138edd0dfe0242017c01f000e2594000894d00561a942f98053005e0072002c94d0be6259435286fd12be010c333800f0eb2009c76e80050062054421c90e6808725342f989650d4a00be4358d7f0c3500ae00f80070002000c015802f0062257c4a688f70cce003c3ac881705620aac02188eb0501010e45988f70cce25344b288ed06b616dc35b8086805f00ac00f895f000e0004001894d12ca258400e8763005e252c47b8667001e23e43ac894f14360ab42f88cc11eda18cc40a84ed1872050469989df0d6e1532017c02b003e014c000894d003a21ac4e386a30db61b6403a8233211223e40638d29129d00ae00f8053003a21ac3b18007005600c4297802f129628a413b841306de08340f9402f803e257c000894d005614bc79f8031003a014c4ae89c9000e2584435835f193225a41d689d722923ec430d88f5094a253c50d90951c6e17c4083807a80570074029801f12be25740c18001129a001c015894b145240c41a5802f12d20924333806f0a5900be1a5886b0ec637ac02e8081021e0b9403b8d0480570074029801f12be25740c1800712ca21ac4e380490d4625243378d5507ce1bdc02e401f805e00ac029801d1172000405080a711fe240c00f87a90ec60f1c02190611611010e35286fd0085029e003801d005e23fc48187a9003e0f1c8308b02814323fc3d489031a4a007c1e39050812317cc34280710a9605044c640718be601c2024c86b138e1b6c36c80750466187c844402b803a014c015804926da2d4445c81af1646240c62f83c7161100ae024802f00561d6400e8053117223dc5a79373035e11145904049805e01243d5406f91ce21ac7ed861b041a129481d8d2b0c1900ae01788f90f5600bc00e802b11ee0124029886b000e000447f8903078e01bc0488c99203502461d1886b11da)))) (q (q (q (ReplayFast.packedGroup 6 0xb6c38b8568818f19a42f387d511ee321402684fb0a7e005412f82b9067e1e0c4ff4081959a1b2c32f809f0c4a3cac88f80e91b89001603b801f000a029c481807312c2252c333894d0102253c2f8861912ba0244060c8590082108464089dd002a412c10380188103240c039894b014e01dc00f8081012102ee48f88150d46030205ac5e71221020642c80410e1a1a6c35186cd0da2081c16088490822248c3f48080814f240c053400580ee007c481807305ae029c00280cf1241029e039894b013a00c2023c7bb0f722bea002c0a70d96049447c864920ca1c3400280b50d2e02ec1b982611822011c32340a7814e23ea002c6cb11f219243868004818b027c88f80bf8fda37aa05dc87b033e464205ac6cb0c921c3488f8004804f009c4a640af877e295c79740ad8d5e331c42140a18dae01d204cc6d70da601d200fc01f120601dc4a5802111ee01cc04e803112ba02bc048c0cf17e5007e481801f1296251c039809112ba0d2c6d1876f17e5024603b80211206007c4a386670f5e25443d8807305ae028403982d7129625a432d8091006223e405880b701322fca048c09d00e5007e03d890300e601dc396894b128e25840108603013a00c400f809112ba02b4057c0730e86031c451839f11ea47fc1db894e812323dc00fc9031296251c03989610cce1d4400f894f012225744e4834b0c3217ec6d3877e8123240c4b08073128e252c16b809d015e007c4a786670ea200c403b80210c06029c2fc80b1012225a4821933f155a213449186b500be047c4bc88ed1a82369c1a880d7124a0702048c903129e008403b80731296027401880af014e17e43858667016a0242058c83900e50246481894f004201dc039894b013a00c405780a70bf21c2c333809117e602c404cc5e7014e20bc05d809308d6073c04c862b097e13242b3912f02e2031205dc7f90bce20bc8808e0d11ca0d041e94091804201dc48180731296027401880af016e015e02b882f17e5015e010805708d604540f292130122072c06488d30e9d015e8808057002a209405d8ff31dad02ee1cf888e816f179c3fc804d122602a42d892ac816b196c058ccc112a1029e36580a6815f240c03980770e5a252c4a389610042180c056c7c112bd029e00c8041082e08da00fc9030cce251c4a588b900ee008447c807312c225744e4801f0696094481886191b46093c10d80a7075626e419c90bc814f192436585a48003000406640a18002243a04cc001154d02560008a0881230004920408780021122040c001073901ee00088dc80ef00043f840738002254a038c001089501be000888080d7000458740679a2e411c40b405f909e11d202ec6cb0d2d0166369885d03f1015e88088fc80a7030c44189a31ff5012619f849480571b2c0154047826e0a5a021c8a3104e1f7c2f388e502fe441a01ac817102a411c2a580351a9900960ca877526460b8c11a4021800200943d580211361009600080250fe1009e000896522da254a012c027128e00843338751129a252c021895113ea1ebc0128a290c7e4b5a012c0010cce1ebc3a8895312c2011c2fb85f5004a310410981eb00a6086c02486c1023d014e3618616804b00044a980470bea1ebc6f8884f109a076401240478f5e1d4405640438042009c333894d1296251c0218a2900a618fc51483a3129a252c02b800112a61ec44b480470c261db45f94047818e03444a48669009a321447c814b09b6011c4a740578002254c4a6894b00ae184c16b87711241015e000875112a60dac3bb860b197d014e00085e70cce1d444a6895311d60d3c1a8836106c6014c3d487b112d2015c4278779094a0eec4a4866911f224fc48940578002199c3a88953000e1db430940078ef2001c308405380020d841a8834f0ea225344a9877700a600a4427850a80a700041ec89528087014c0138021128e253402180011296254c16b89210ede0dba029c001004e251c4a589532066009c4a5834b12ba00843338947129a010c3d888f90002254c4a683d906a20d3c4758969128e25340148613129e0d2c4ae88eb129a031c06889490cd2013464283d50296136c023c0f70c6d010e33389470086011a024c5f70052185a023c0011296254c023800112a61d44773894b0092258485185f70bea047c0ec81ea809310c479a4047909e10bc10d903c8087251c4a5804312960d2c09e40438002253c2f886670ea2254c0ec88ed20660f641a880291d4e184a020c16f1cb604fa017c70d0ca2179c015c74f24de1a6a013cca90042006e00d88fe804323d40008095129a253c2f8894b128e254c47b8a2912ba0d2c8c991fd1b4640bc3aa821b00ae009200fc00112ba19644a9401d8d2e1594202400d91ee283a003c6c30051001634b869b04c20462001c3e7074d0006000800700a6000c002800d003a009c4b2894d0d4a1bf400f89470be6216c3068685094a15043c287ed0041007e2f9894b12ca258400f8031069a23dc24488ec803f1a9437e83eb0dfe3dbc00f4027803a1eaa00fc5f30c1a12bc81781ab00e100760018027000a000400e894d0be6001c4b286a50dfa014c00f82150e5e39da013c01d128e0014000801d129a17cc00389650d4a1bf41af800310121ccc27f86110c1a3aec33d868509fa12bc057859d0a9e03544bf89e4803f0014000801d129a) (ReplayFast.packedGroup 6 0x52e2fe8004829336440024023804600120a3d2e9000900de01b8004828b052400241439aba0012048c09106b9050634c8004827f2a54002413d883e001209dca0d000904de714800482674b34002413181221e8a097cef7000904b643f800482532b5400241218f26001208ec5130009046e123800482334eac00241159c460012088d3070009043e4c88004821b44ac00241098122259a083cc99000903b6076800481d703ac00241038702001207dc091043903e61c1800481ab024406a40f7886a001207ac37d0009039e1198004815f08c4002408f84460012023c3cf0009004e1ed80048017002c00980af11fe023c023401b81ce081c30d801b079a0b52079c0050ca603ac9138373099e14c2073c00510b221ec21b816f01ce349c72a40af815e0012005c0050016004c07085ed09b103c600280e10fd617b434c826d01e2285404e8793220201d40b3890881e3001442c8c810d32491a072c7eb018e0394074c2070035039600287eb142a25f4895807502de039c69383ca81c3001450a829481bf001436593ce817f00148c38b4705f210dc05f40138026037c26c40218082008400dc01b0009037e00988f71271037641780430319006e020801a8043008420640db8b3a1fea04dc00501d6198c63086270dae1b4c25f8075260e089c0bb887e8027026c47f80db0025026e03b80050146107c64440138026240a00dc1d10036157404d40db91ee3d8206cc005044613ba062cda10009002e005807a80a31ecc903400b800a240c1d1800b00a21354876890300a2002c03b84d50e4e1714051c0050fc23dac0628e5b00dd014647b800b92060e8c00584d500a23222035c3fb0009002e4818077001601ac002890301b23b8c1d1893911fe1ea402387bb225225f450a8af900ea039c0f380a325b64b6404e40d9878e2c1a06bc00501d62d1c8c382f923fd002e48183a30016034c47f87ad00a205f2005c00500ee240c1d1841f00a2002a069c3c915d5034600283fb0cb615845068259044607dc1a0829a80d70f1c03540bd8e2e02f204ec7eb1c3900ae04e802a819b00146c88111014218a2065c7d5018e228c1df8f2f1dfe16bc08e88f50a061e9a056c6b50d66030c0568056802f228c3f08451104a209c2828fbb034a005c12f85af002a0d0439087dd0e8e1a6a064c075040e05b414940c792fa0012037c0050bce19a42f683db009a332429f859500dd031600285e70fbe19a41ed804d190a436414f84f9016e03741da40c1840e1f741a088a308a2209405b855d02d201d205fc005234e07bc03a402b800a179c3ef865b0d96283404f93cf0c4207dc11383e7005613244c891270e320bd456e40b7915247e400a409d800a179c3ef865b07f61b2c0158a0d013e1c6404e81f704b622a4105834105e21252058d3cf000902be11887ed0c3e36e2008c3531d5e0e4c07e801080a348c4002403da0c2001200fc0050bce1fac42c80511dfe1a643c384c100ea08ac070844f007a00540bf801e8117181c5854047808e2d8c3e88b0680bb0014365805d0aca157433f91a910be3cec04540ad86b6071a054c005013e179c32d81f726fa44f44678086814f160c428409f800a196c2b0408d811a248204ec005045a088c8d3825c81230d7c002405b8d72259202bc6b30d6a030c26b93ba800b001403d40518d9a218c02d40218582081a00dc019082e0052002c005145223dc002801b129609f4028801b129e252c0398077000a28a41dc89690042015c048894d12c201cc45c809d015a03040184057818e1fb442c8239017e1e1c06f822f23fd008600d894b000a0ee44b48051129e01dc5148021128e029c4a88303003601440028a2900ee252c1dc89690042029c32f807305ae027401880b100ad006e00288ef013e01445908077000a28a4759801b015e495200dc09f0035029e32f80b50ff202a437080b6813f0ef400240518346001200fc85922022392002c01f000a240c039894b2182253200fc0c9003e029c03b80cb018a0f8c066806900a2027a062c0cb003e029c56680c900ee1fa437080c5019b283c4a58949129e45dc4ae409f813e2b343ea88a90cbe451c0f3887b00ea30440c38747223d032e47b80a6813f197c03487d500a2027c279823918221d7a064c8f5014f001403b801f120601cc4a5866705ae029c064806d129903264a7812522ae2542053c66712c201cc053894d0be6186409e40a780e6192447c895d195616940538968818f024403940af8fd6179c33480b5190a01341ea85bd071e2fbc03a81e708ed029e36e86e10fd101c647c89d6800b01dc00f80051206252c05388f500e2253c4a491770d11020612f8cae80e31f5404080710e3205d4057801901e21b440ce40af83ca05d438c80930faa179c334871f061e1d3c43d86cd040e412c23580c90fba15a4078407181021f5445480af0196005403886d1040e21ec19e874711c901c645487d5002a23dc03088f5018e01c40b782db1f761e9c5a18209081d01c63ea887b092a0c5c19e831300e2101a065c7d50bbe1c5c0638187040d032617a82ea818f1a6c34b816f0339018645488f50faa018400a825f057228bc43d8fbb0da20b6a030c7d50bbe1c5c0638061040d031e3ea84ab0d3605bc43d40af915202043ea85e70cd21c7c0638a15030e02bc1038075061e)) (q (ReplayFast.packedGroup 6 0x17c020cd9b03810076005800d007a253c38585f912ca24ec3548f6d0bde248c646842b0ff6436a009c00d0bf23db4354870b1c56003401e884f09590016005800d00220fac33389470ea200144a680e912be033c007801312d21ec45568ee700e6003401e86c300c5004e0058667128e0024002801101d2257c067800f003a253c4a685f10ea2004c4a48d9b1eda011c02081c0808f002c006894d008e03bc026c00d007a1b0436180e2808f003400590d3128d01060068301004b02f405d40138016199c008800501d2033c004894f128e003c80489510ff2257c00e85e7002604f405a8c85009a19a449f806f1392024c38b85bd093a32c44729147080a0ca40ea808f00a2120a00ec00b129e25342f8875100fd0016006800b007a0044004894f07d6199c4a387510c0600144a4801d12d203cc3d88aad267e0f144af80cf001e01e402085d7004a01ca020c06713663124041401d8016003401e86030022199c4a38751003a1cb4010895f019e003c48f88150aea434c046401d801a002c0088009129e00144a4894712ca286c0f092990bde25740238119008201cc02c80a100390106005800d007a253c333875111721a8c35e801d12be033c00783030e72434c06d8814803b0164086801c800b002c4a380eb013600144a8804106050026005800d007a00441f58667128e1d4402e894900e202544b487b1155a4cfc1e2808b129a17cc3578ee7012e002422c8249014a038c0e080fd072d002601e800d0ea21ec42f986af012e3b9c99f8aad014a038c061811f038226244ed871111da19ec0dc80b9021200246ee854e812f227c04b87968117002c4a38667012a25a403b801111f2257469d8885001e0e7c04540958016003401e807100ee004433389470ea2025447c895d0152257c067800f123e205435a867d11da1d841ab90d3110502a608d808a812b002c4a38751129a23e404a895c814b4d040064095801a1abc2f9891f109e23b450c8355182a00a47cf408b8c92469c09d86211cb601d42c4912f011501e6005800d001e033c4af8667128e1d44077800d007a1afc35e8063824626cc033405d801600340088667128e01dc02e89690f622ab499f8063129a01c447c895d1a762214007889f001a00f43a88ee700f21c440e08c1501c501e63bd800c80e3002c03b80110cce251c3a8804e80c7002c4b489470cce03ac0ad88f923fe1b744ae80f7025e044469d8e491092003a02ec00b00ee004433389470ea201ac027803d001a002c4a681271172210a027c00b001a1c34010895f019e003c05d40118016003401e8667128e1d44018801112d21ec4556933f00c62524038894f009e423c631884d0d6a03fc0718da70381013e00580710022018c027896900ee00c406989470cce01e44a686cb00ba105c2f3865b227a04ec72d88df015101c6005801112d201c40184063801600444b480770062251c03188f901ae253403cc00b00620254005800d007a199c3d887511dce253c99f8aad0d86038c08387150e260702031c00b0299004600580310cce251c3a88011129a018c4ae80ad25c6253a031c00b001a251c00880630206253403b803101a623e408386f701a2012c3398daf008e105c34b869b0aca49bc052829700f233cc00a40d1801603443fc85e7008e105c34b869b0aca4b9c0528079002a47ec72d819b01f101e602381c900f21c82083c00d001600f44a786670ea2423c631884f109a1b0c4e980c31ee20d6c1ac826282070034005894d22f200c2031c00b0022253403b8667015a253c2f88643001617c40938273128e0e2c09e89510f5e139c7b68d450e2a002c4a3875100c618da056c00b001a00444a680770062106447c806d0e1a02b2068c6a3012902b6005800d12ba00c420c8c630d46087a008c03d001a002c03b803101a6202420c8667128e1d440818011129e17e4385914f211e318c3218359109e1a8c02380d1015a3e444a840118016040c01880d300ee01ac4a488090cce192409d88f90e4e041c4a8800b007a199c4a387af12ba00c422987510c863f5c30085ff0021041e005803d001a14bc4ae803108a610640fb82d3012a0e441278ed10159040e005803101a601dc03586670d9600bc02e88fb008e034202ec00b005e253c301872d128e254408186f700ba22148044103801a00f42298419211e2294631402f8d96192401740d380160034067908e80e7002c0068ddd12bd00f60058960801b01cc005c00b001a00f2042c963081231b434d403d807a002c042403d81a6040c47f87a9007903b6076887b026d034e48188ff001605f43d680d28207002c50740b38c9204ec33040af815e1fb408380b310f603b408840e9804201da062c8f907ce09b409080770c9204ec09f80c501ce198204cc0990c51008607480f7004100be017844081e70164020810d081a1024724810f0736040a045c155029e01d416084a6803b011c06c814701f20074076815d1cba01d4261855b1d26128c395809f0a1101462088102807703cc000400b91fe1ea4028800b02521362005c05111fe002c01d405191ee23fc005894519ee054c028808a81331b4c36b811101ce01d2002c12d0132042a001c00300090586731800482bb155c002415ba45a0012000c0010009055e648800482ab10cc00241538bda00120a7c5610009) (ReplayFast.packedGroup 6 0x340058031083214bc1fa401d801600344a689471416009436086c321a6002c01e895d129a17c408f897914320354309401780160034010803125b2008400088a30fc2005c02480bc800f00340058011024e01dc4a3800101460374007801d12be282c00f8007004b03bc0064007801600341d6895d12d2179c00087df000a25344a785f10e5a1a8c36086c3004a182c00c84a5095e1b1427d84f9004e28643b090d3000d009e106832b04ca02aa012c00b001a27244ae894d0d861dcc3bc8279042e0a0c0268995007e0e5a00fc00b001a0b3c018401d801600340108015a11e00c2009c00b12ba0ecc9ef8030800b002c00280010faa031c03b80b3129e004c2fc80ed0e16003c4ae88d123fe2522009c00500021f540638077234e2b3403a80ed001e004c1a3814a802700040028069001303a406540058016003c4ae8009000a25240088ab9129d0026006800b00ee002400289470002008447b802f12be00ac4a8804b002625a41f387c90239004e005800111ee00ac36580191152008406780150026023c0d282651f7616ec34b4013802605dc042401580021f8436581e9002a0cfc12f8081053a28bc07a849d0c51004e709800c8013002c00289490062003c4ae80111a1a253a002c00b001a00f44a3800512d201dc06f800907d6003c4ae83ad0022253c8a490d300aa26cc009895f019e282c077914f0d6a1acc1ab811f0186014c01a807d08f9004e00480770002228c023401191ea0002007c8f700010026005800d007a01dc06f8947000200c420c80090a5e23d44a7914f18c6423c3a987550eae213c02b400981ae01da002c06b00ed0006005800d0cce0014004800f129a00044a780110016004c29089508027003401e88090e161abc2f9876311721fac50a814100ea0604036915b085621442bb86848003002c0068009001e25343578001019e247a000c00b007a01dc0078001000a199c42c8157190223e44b4826f12ba27241d681210492004c4a887bd003a20944429101072206b4474835709c10076005866712d225443de895d04920eb4130930f0f16083400e8949008a0a1a00ec0390ca6191c08b80330225004e002800110b223e40ab80770fd6179c50a809d028203c4086807507ce050a008c0cf22b5003e006800b000200240028667015e25a4008895f019e003c3ac8e2b12ca04944a88399001a002c00280090022033c7158965000202bc05980f701ce23e4087401180160014004866710b248e44a88289000200140578859001200ec0624001801600340048031000245e44a64001801600c400286670002114c0698041129e002c0094001801600240028667001e216491c89510512002c007800502ae25a444280310012000432480b30276039c47c8087021d0006006800b12ca000413f89488013002c00286670012253c00f801d129a17c4074895f019e003c3ac8025002225440a2881112d10096005800d007a1d644a683eb12ba247c76e86c10d860d544908817082210ac15280c3084e3e62008c00b001a0014004801f003a03a44af80cf001e199c3ac8011006e0384013804f08d20092027c10d081205bc973811500e9009e2f387eb10da1b34265809d02c21b1474684048023002c0088964803b002c00f8009129e001433380af12d20074013895f0eb209ec3f584cd01da0262013c0e9003f00f4006800b0012253c00287630cce22e4018841908a6013c4a680d3004e20240ab896900a22214491908f0d821b0c42889d71f6a007c474827a80a300340058031009e034c002885908320024013894d129e199c412850511f6157400f8951261e35140a481610191013e005803108a600244a780050cce007406980418016003401e84190ec622e4404885902ae48e44b48951102223a4631908f1f6a0fdc0c480a6803b002c004894f000a199c442800f10b2055c412923912d215744a880cd0f7a139c252807701be147c4a44009801a002c333801d01d2257c06787590012253448f804f00b500260058005003a03a44af8667015e25a447c895d0012370200ec00b0062034c0058031002700140ab818a8023002c0068d091299002609c87bd02ca2542002c00b001a00f433389470ea200244a780050bf21c2c009894d0d5e01cc404801112d21ec4556933f1dce025c8ad8c150cf61a1402f8065038227940da854f09da18ea008c00d007a002c00989470012253c002870b129a1abc03980770cce35144a885e700220fac3a887f900da456c208842b085a20bc426812b13a647ec4c7867b02a202e4204815f035a022409e84728027002c006803d0012253c00285f900220fac33389470ea2180c009895f019e003c0398edd0d6a1acc18190d300aa205c40a8065133e26cc0ff854b13a2019c25c87b101f61de2009c03d0016253c38585f907d6251c3a88809003a25a43d8933f0026010469d895d11da20447fb88c10f2e369c4a88091026a02fc0ac810508ba25240eb81bc8083002c4a3801d0026221402080478ad602c2009c00b128e25a499f894f0026259200ec00b129e22e408d801d00d6469c4a480412012254404f80d9011e3a0c4ae8727139208fc51d404180160034869894f0bf2227c4508041123e248c21680468083003401e86b50d66038c0058949129e17e402040478016003401e8949129e))) (q (q (ReplayFast.packedGroup 3 0xb40808842800f00340058947000a253403b8007129200444a785f1001e257400e89510026257c0678a0b004a23b436086c306ae0d5400b832112d1005e0028273004d004e005894f0042005c0098968803b002c01e8011129e001c4a4800f12ba04043938005129a17c46cd8077128e007c9ef80310042257c50588ed06ae0d5400e847d038e20542498636804f002c006894d21a604c40148778803f002c00680770bce00043ef882f0376037422880b70fba1c641a080c0803b003401e90d3182a058c06140078016003403b80050002049c008894f000e27d400789c9003a228c0108031003e0a9496c8826803f) (ReplayFast.packedGroup 2 0x52004c013000200240034013801a002c00380010faa031c03b8207000a285403a800f0026005c0678921211e1044018816f009e00641e588290045005e03b8007000221640ab8042802700340058007000201dc07281530062423c4178043019d001e005800d007a003c4ae8007000a253445c8011129e)) (q (ReplayFast.packedGroup 1 0x1f54002894d0022253c2f88285001600340028077000e00043ea80c7040e004c099800f0012033c00a801b003201847098002802b002c0068009019e) (ReplayFast.packedGroup 0 0xf6002c00680070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463722 : (runProg 6 (evenMask 217) (s2463722,get4 s2463722 0) p2463722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h63 h122 h123 h128 h188 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2463722 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3813,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z297 7),Z2804,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z963,Z3965,Z963,Z963⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2285⟩,⟨⟨Z484,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z484,Z484⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,Z1784,Z2387⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4124,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2583⟩⟩,⟨⟨⟨Z35,Z2736,Z35,Z35⟩,⟨Z872,Z3908,Z872,Z872⟩,Z1490,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u63 Z2824 63),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,(R u65 Z1679 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z524,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z524,Z524⟩,⟨(R u71 Z1153 71),Z4057,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u164 164),Z2419⟩,⟨⟨(R u70 Z673 70),Z3496,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1369 u89 89),Z4142,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1967 7),(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3927,Z900,Z900⟩,Z1526,(R u123 Z2204 123)⟩,⟨⟨(R u65 Z399 65),Z2878,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1722,Z2346⟩,⟨⟨Z568,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z568,Z568⟩,⟨Z1202,Z4075,Z1202,Z1202⟩,Z1852,(R u128 Z2469 128)⟩,⟨⟨(R u71 Z717 71),Z3557,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1390,Z4162,Z1390,Z1390⟩,Z2005,Z2659⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2784,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3947,Z933,Z933⟩,(R u63 Z1549 63),Z2263⟩,⟨⟨Z453,Z2904,Z453,Z453⟩,⟨(R u6 Z1073 6),Z4021,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1749,Z2368⟩,⟨⟨(R Z602 u5 5),Z3375,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1271,Z4106,Z1271,Z1271⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨(R u32 Z758 32),Z3666,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1421,Z2048,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1477 u89 89) u125 125),Z2126⟩,⟨⟨(R u71 Z303 71),(R u63 Z2808 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u148 148),Z3970,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1640,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z493,(R u128 (R u123 Z3083 123) 128),Z493,Z493⟩,⟨(R u7 Z1122 7),Z4043,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1797,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z642 6),Z3441,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4128,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2750 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3912,Z878,Z878⟩,(R u32 Z1494 32),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2838,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1008,Z3988,Z1008,Z1008⟩,Z1696,Z2332⟩,⟨⟨Z528,(R u128 Z3199 128),Z528,Z528⟩,⟨Z1163,Z4061,Z1163,Z1163⟩,Z1829,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z679 70),Z3505,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4147,Z1378,Z1378⟩,(R u7 Z1978 7),Z2647⟩⟩,⟨⟨⟨Z163,Z2767,Z163,Z163⟩,⟨Z907,Z3931,Z907,Z907⟩,(R Z1531 u96 96),Z2250⟩,⟨⟨Z424,(R (R Z2884 u64 64) u184 184),Z424,Z424⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1730,Z2354⟩,⟨⟨Z576,Z3320,Z576,Z576⟩,⟨(R Z1215 u96 96),Z4081,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1866,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z726 71),Z3613,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1394 32),Z2019,Z2663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2788,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,Z3951,Z945,Z945⟩,Z1571,Z2267⟩,⟨⟨Z460,(R u57 Z2927 57),Z460,Z460⟩,⟨(R Z1079 u150 150),Z4025,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1757,Z2374⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨Z1277,Z4110,Z1277,Z1277⟩,(R Z1901 u69 69),Z2547⟩,⟨⟨(R Z786 u96 96),Z3690,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1427 u96 96),Z2059,Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3900,Z849,Z849⟩,Z1481,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),Z2813,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3974,Z986,Z986⟩,(R u1 Z1650 1),Z2306⟩,⟨⟨Z503,(R u123 Z3087 123),Z503,Z503⟩,⟨(R u7 Z1130 7),Z4048,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1802,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z650 6),Z3447,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4133,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1947 70),Z2598⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2754,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3919,Z886,Z886⟩,Z1500,Z2185⟩,⟨⟨(R u1 Z376 1),(R Z2853 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1704,Z2336⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R u128 Z3301 128),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4067,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1839,Z2450⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1382 32),Z4151,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u71 Z1993 71),Z2651⟩⟩,⟨⟨⟨Z189,Z2776,Z189,Z189⟩,⟨Z916,Z3935,Z916,Z916⟩,(R u32 Z1537 32),Z2254⟩,⟨⟨Z437,Z2892,Z437,Z437⟩,⟨(R Z1056 u69 69),Z4010,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1741,Z2359⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4085,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1876 u5 5),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,Z2028,Z2667⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2793,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z950,Z3957,Z950,Z950⟩,(R (R Z1584 u96 96) u127 127),Z2271⟩,⟨⟨Z469,(R u123 (R u121 Z3028 121) 123),Z469,Z469⟩,⟨(R u70 Z1093 70),Z4029,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1768,Z2379⟩,⟨⟨Z618,Z3388,Z618,Z618⟩,⟨(R (R Z1292 u58 58) u154 154),Z4115,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1905,Z2560⟩,⟨⟨Z792,Z3742,Z792,Z792⟩,Z1445,(R u57 Z2067 57),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2724 u61 61) u181 181),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3904,Z860,Z860⟩,(R u32 Z1485 32),Z2154⟩,⟨⟨Z315,Z2818,Z315,Z315⟩,⟨Z998,Z3980,Z998,Z998⟩,(R u1 Z1659 1),(R Z2324 u105 105)⟩,⟨⟨Z510,(R u128 Z3097 128),Z510,Z510⟩,⟨(R u71 Z1146 71),Z4053,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1818,Z2410⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4137,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1952,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3923,Z895,Z895⟩,Z1514,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z385 1),Z2859,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1032,Z3998,Z1032,Z1032⟩,Z1715,Z2341⟩,⟨⟨Z555,(R u128 (R Z3311 u127 127) 128),Z555,Z555⟩,⟨Z1186,Z4071,Z1186,Z1186⟩,Z1848,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3547,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1386 32),Z4156,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u71 Z2000 71),Z2655⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2780,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3942,Z926,Z926⟩,(R u63 (R u32 Z1541 32) 63),Z2259⟩,⟨⟨Z446,(R u128 Z2899 128),Z446,Z446⟩,⟨(R u6 Z1065 6),Z4016,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,Z2363⟩,⟨⟨Z593,Z3353,Z593,Z593⟩,⟨(R u57 Z1234 57),Z4102,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R u57 Z2499 57)⟩,⟨⟨Z746,Z3651,Z746,Z746⟩,Z1411,Z2040,Z2676⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2800,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z955,Z3961,Z955,Z955⟩,(R u32 Z1599 32),Z2276⟩,⟨⟨Z477,(R u123 (R u121 Z3041 121) 123),Z477,Z477⟩,⟨(R u70 Z1100 70),Z4034,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2383⟩,⟨⟨(R Z627 u69 69),Z3415,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1306,Z4119,Z1306,Z1306⟩,(R u6 Z1918 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z804 1),Z3794,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2076 57),Z2692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2697,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u145 145),Z3816,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1462,Z2117⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2805,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z964,Z3966,Z964,Z964⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2294⟩,⟨⟨Z486,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z486,Z486⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1794,(R u63 Z2388 63)⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4125,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2586⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2742,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3909,Z873,Z873⟩,Z1491,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2833,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3985,Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),Z2329⟩,⟨⟨Z525,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z525,Z525⟩,⟨(R u71 Z1155 71),Z4058,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u164 164),Z2421⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u7 Z1971 7),(R u123 Z2629 123)⟩⟩,⟨⟨⟨Z141,Z2764,Z141,Z141⟩,⟨Z902,Z3928,Z902,Z902⟩,(R Z1528 u96 96),(R u123 Z2215 123)⟩,⟨⟨(R u65 Z405 65),(R (R Z2880 u64 64) u184 184),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1724,Z2348⟩,⟨⟨Z569,Z3317,Z569,Z569⟩,⟨(R Z1210 u96 96),Z4078,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1853,(R u128 Z2471 128)⟩,⟨⟨(R u71 Z720 71),Z3559,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1391,Z4163,Z1391,Z1391⟩,Z2011,Z2660⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2785,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3948,Z935,Z935⟩,(R u63 Z1550 63),Z2264⟩,⟨⟨Z454,(R u128 Z2905 128),Z454,Z454⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2369⟩,⟨⟨(R Z604 u5 5),Z3376,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1272,Z4107,Z1272,Z1272⟩,Z1892,Z2541⟩,⟨⟨Z761,Z3668,Z761,Z761⟩,(R Z1423 u96 96),Z2049,Z2681⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2703,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1478 u125 125),Z2135⟩,⟨⟨(R u71 Z308 71),Z2810,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u148 148),Z3971,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1644 1),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z495,(R u128 (R u123 Z3084 123) 128),Z495,Z495⟩,⟨(R u7 Z1124 7),Z4044,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1798,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z644 6),Z3443,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,Z4129,Z1322,Z1322⟩,(R u70 Z1940 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2751 u113 113) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3916,Z880,Z880⟩,(R u32 Z1496 32),(R Z2169 u122 122)⟩,⟨⟨Z368,Z2839,Z368,Z368⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1698,Z2333⟩,⟨⟨Z530,(R u128 Z3200 128),Z530,Z530⟩,⟨Z1164,Z4063,Z1164,Z1164⟩,Z1832,(R Z2433 u127 127)⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1379,Z4148,Z1379,Z1379⟩,(R Z1979 u167 167),Z2648⟩⟩,⟨⟨⟨Z164,Z2768,Z164,Z164⟩,⟨Z909,Z3932,Z909,Z909⟩,(R Z1533 u96 96),Z2251⟩,⟨⟨Z431,(R (R Z2885 u64 64) u184 184),Z431,Z431⟩,⟨(R Z1051 u69 69),Z4007,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,Z2356⟩,⟨⟨Z577,Z3321,Z577,Z577⟩,⟨(R u57 Z1220 57),Z4082,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z727 71),Z3632,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,Z2022,Z2664⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2790,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3952,Z947,Z947⟩,Z1572,Z2268⟩,⟨⟨Z463,(R u57 Z2928 57),Z463,Z463⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1758,Z2376⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,⟨Z1283,Z4111,Z1283,Z1283⟩,(R Z1902 u69 69),Z2548⟩,⟨⟨(R Z789 u96 96),Z3691,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1428,Z2060,Z2685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3901,Z854,Z854⟩,(R u32 Z1482 32),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R u63 Z2814 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z3975,Z990,Z990⟩,(R u1 Z1653 1),Z2311⟩,⟨⟨Z504,(R u123 Z3088 123),Z504,Z504⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1805,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z651 6),Z3469,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4134,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1949 70),Z2604⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2755,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1506,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R Z2854 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1025 u5 5),Z3995,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2337⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R u128 Z3302 128),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1176,Z4068,Z1176,Z1176⟩,Z1841,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4153,Z1383,Z1383⟩,(R u71 Z1994 71),Z2652⟩⟩,⟨⟨⟨Z190,Z2777,Z190,Z190⟩,⟨Z919,Z3936,Z919,Z919⟩,(R u63 (R u32 Z1538 32) 63),Z2256⟩,⟨⟨Z440,(R u128 Z2893 128),Z440,Z440⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,Z1742,Z2360⟩,⟨⟨Z583,Z3328,Z583,Z583⟩,⟨(R u57 Z1229 57),Z4086,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z735,Z3642,Z735,Z735⟩,Z1405,Z2033,Z2673⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2794,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z951,Z3958,Z951,Z951⟩,(R (R Z1585 u96 96) u127 127),Z2273⟩,⟨⟨Z472,(R u123 (R u121 Z3029 121) 123),Z472,Z472⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,Z2380⟩,⟨⟨Z619,Z3390,Z619,Z619⟩,⟨(R (R Z1293 u58 58) u154 154),Z4116,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1912 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3746,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1449 u157 157),(R u57 Z2070 57),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2725 u61 61) u181 181),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3905,Z863,Z863⟩,Z1486,Z2156⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u63 Z2820 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z3981,Z999,Z999⟩,(R Z1661 u161 161),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z512,Z3158,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4054,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1820 u44 44) u164 164),Z2412⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1355 123),Z4138,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z1958,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3924,Z896,Z896⟩,Z1516,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z386 1),Z2863,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1034,Z3999,Z1034,Z1034⟩,Z1716,Z2342⟩,⟨⟨Z556,(R u128 (R (R Z3312 u96 96) u127 127) 128),Z556,Z556⟩,⟨Z1190,Z4072,Z1190,Z1190⟩,Z1849,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3548,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u32 Z1387 32),Z4158,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u71 Z2002 71),Z2656⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2781,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z3944,Z928,Z928⟩,(R u63 (R u32 Z1543 32) 63),Z2260⟩,⟨⟨Z448,(R u128 Z2900 128),Z448,Z448⟩,⟨(R u6 Z1067 6),Z4017,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2365⟩,⟨⟨Z596,Z3359,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4103,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R u57 Z2502 57)⟩,⟨⟨(R u32 Z749 32),Z3661,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1415,Z2042,Z2677⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2801,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z958,Z3962,Z958,Z958⟩,(R u32 Z1601 32),Z2280⟩,⟨⟨Z478,(R (R u123 Z3050 123) u127 127),Z478,Z478⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2384⟩,⟨⟨(R Z628 u69 69),Z3417,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,Z4120,Z1307,Z1307⟩,(R u6 Z1920 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z806 1),Z3795,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2078 57),Z2693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2698,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3817,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2122⟩,⟨⟨(R u71 Z301 71),Z2806,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u148 148),Z3967,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z487,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),Z487,Z487⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1795,Z2389⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4126,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1926 u166 166),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2747 u113 113) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3910,Z875,Z875⟩,(R u32 Z1492 32),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2835,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3986,Z1004,Z1004⟩,Z1693,Z2330⟩,⟨⟨Z526,(R (R (R Z3184 u58 58) u64 64) u190 190),Z526,Z526⟩,⟨(R u71 Z1156 71),Z4059,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1376 32),Z4144,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u7 Z1973 7),Z2639⟩⟩,⟨⟨⟨Z161,Z2765,Z161,Z161⟩,⟨Z903,Z3929,Z903,Z903⟩,(R Z1529 u96 96),(R u123 Z2216 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z2881 u64 64) u184 184),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,Z1725,Z2351⟩,⟨⟨Z574,Z3318,Z574,Z574⟩,⟨(R Z1213 u96 96),Z4079,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1860,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z721 71),Z3587,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1392 32),Z4165,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2016,Z2661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2786,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3949,Z937,Z937⟩,(R u63 Z1552 63),Z2265⟩,⟨⟨Z457,Z2908,Z457,Z457⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1752,Z2371⟩,⟨⟨Z607,Z3378,Z607,Z607⟩,⟨Z1274,Z4108,Z1274,Z1274⟩,Z1895,Z2544⟩,⟨⟨Z772,Z3670,Z772,Z772⟩,(R Z1424 u96 96),Z2051,Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3868,Z845,Z845⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),(R u63 Z2811 63),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,Z3972,Z980,Z980⟩,(R u1 Z1647 1),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z496,(R u128 (R u123 Z3085 123) 128),Z496,Z496⟩,⟨(R u7 Z1127 7),Z4045,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2395⟩,⟨⟨(R u6 Z647 6),Z3445,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1324,Z4130,Z1324,Z1324⟩,(R u70 Z1941 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2752 u113 113) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3917,Z882,Z882⟩,(R u32 Z1497 32),Z2170⟩,⟨⟨(R u1 Z370 1),Z2844,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1017,Z3992,Z1017,Z1017⟩,Z1699,Z2334⟩,⟨⟨Z533,(R (R Z3209 u122 122) u125 125),Z533,Z533⟩,⟨(R u32 Z1168 32),Z4065,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1836,Z2435⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨(R u32 Z1380 32),Z4149,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u71 Z1988 71),Z2649⟩⟩,⟨⟨⟨Z187,Z2770,Z187,Z187⟩,⟨Z911,Z3933,Z911,Z911⟩,Z1534,Z2252⟩,⟨⟨Z433,(R u128 Z2887 128),Z433,Z433⟩,⟨(R Z1053 u69 69),Z4008,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2357⟩,⟨⟨Z578,Z3323,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),(R u128 Z2481 128)⟩,⟨⟨(R u71 Z729 71),Z3633,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1399,Z2023,Z2665⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2791,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z948,Z3955,Z948,Z948⟩,(R (R Z1582 u96 96) u127 127),Z2269⟩,⟨⟨Z466,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z466,Z466⟩,⟨(R u70 Z1089 70),Z4027,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2377⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨Z1286,Z4113,Z1286,Z1286⟩,(R Z1903 u69 69),Z2553⟩,⟨⟨(R Z790 u96 96),Z3694,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1433,Z2061,Z2686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2721 u61 61) u181 181),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3902,Z856,Z856⟩,(R u32 Z1483 32),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),(R u63 Z2815 63),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z3976,Z992,Z992⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z506,(R u128 Z3095 128),Z506,Z506⟩,⟨(R u71 Z1142 71),Z4051,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4135,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u70 Z1950 70),Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R Z2857 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1027 u5 5),Z3996,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2339⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R u128 Z3304 128),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u32 Z1178 32),Z4069,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1846,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3545,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4154,Z1384,Z1384⟩,(R u71 Z1997 71),Z2653⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2778,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3940,Z921,Z921⟩,(R u32 Z1539 32),Z2257⟩,⟨⟨Z442,(R u128 Z2894 128),Z442,Z442⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1743,Z2361⟩,⟨⟨Z584,Z3351,Z584,Z584⟩,⟨(R u57 Z1231 57),Z4087,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨Z739,Z3644,Z739,Z739⟩,Z1409,Z2034,Z2674⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2796,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z952,Z3959,Z952,Z952⟩,(R Z1586 u127 127),Z2274⟩,⟨⟨Z473,(R u123 (R u121 Z3039 121) 123),Z473,Z473⟩,⟨(R u70 Z1097 70),Z4032,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1773,Z2381⟩,⟨⟨Z622,Z3412,Z622,Z622⟩,⟨(R (R Z1294 u58 58) u154 154),Z4117,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R u6 Z1914 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3749,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2072 57),Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2726 u61 61) u181 181),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3906,Z866,Z866⟩,Z1487,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u63 Z2821 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,(R u65 Z1670 65),(R Z2326 u125 125)⟩,⟨⟨Z521,Z3178,Z521,Z521⟩,⟨(R u71 Z1150 71),Z4055,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1821 u44 44) u164 164),Z2413⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u123 Z1366 123),Z4140,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u7 Z1962 7),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3925,Z897,Z897⟩,Z1517,Z2201⟩,⟨⟨(R Z391 u137 137),Z2871,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1035,Z4000,Z1035,Z1035⟩,Z1720,Z2343⟩,⟨⟨Z564,(R u128 (R (R Z3313 u96 96) u127 127) 128),Z564,Z564⟩,⟨Z1193,Z4073,Z1193,Z1193⟩,Z1850,(R u128 Z2464 128)⟩,⟨⟨(R Z709 u143 143),Z3550,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨(R u32 Z1388 32),Z4159,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u71 Z2003 71),Z2657⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2782,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z929,Z3945,Z929,Z929⟩,(R u63 (R u32 Z1544 32) 63),Z2261⟩,⟨⟨Z450,(R u128 Z2902 128),Z450,Z450⟩,⟨(R u6 Z1069 6),Z4018,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,Z2366⟩,⟨⟨Z599,Z3372,Z599,Z599⟩,⟨Z1237,Z4104,Z1237,Z1237⟩,Z1886,(R u57 Z2503 57)⟩,⟨⟨(R u32 Z751 32),Z3663,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1416,Z2043,Z2678⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2802,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z960,Z3963,Z960,Z960⟩,(R u32 Z1604 32),Z2281⟩,⟨⟨Z480,Z3052,Z480,Z480⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,(R u63 Z2385 63)⟩,⟨⟨(R Z630 u69 69),Z3418,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4121,Z1309,Z1309⟩,(R u6 Z1921 6),Z2579⟩,⟨⟨(R u1 Z808 1),Z3810,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2080 57),Z2694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2699,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3823,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1476 u89 89) u125 125),Z2124⟩,⟨⟨(R u71 Z302 71),Z2807,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u148 148),Z3968,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z490,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z490,Z490⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1796,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z641 6),Z3427,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4127,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1935 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2748 u113 113) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3911,Z876,Z876⟩,(R u32 Z1493 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2836,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3987,Z1006,Z1006⟩,Z1695,Z2331⟩,⟨⟨Z527,(R u128 Z3198 128),Z527,Z527⟩,⟨Z1158,Z4060,Z1158,Z1158⟩,Z1828,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4145,Z1377,Z1377⟩,(R u7 Z1976 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨Z162,Z2766,Z162,Z162⟩,⟨Z905,Z3930,Z905,Z905⟩,(R Z1530 u96 96),(R Z2218 u105 105)⟩,⟨⟨Z421,(R (R Z2883 u64 64) u184 184),Z421,Z421⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1727,Z2353⟩,⟨⟨Z575,Z3319,Z575,Z575⟩,⟨(R Z1214 u96 96),Z4080,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1864,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1393 32),Z2017,Z2662⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2787,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z3950,Z939,Z939⟩,(R u63 Z1553 63),Z2266⟩,⟨⟨Z459,(R u57 Z2926 57),Z459,Z459⟩,⟨(R u6 Z1077 6),Z4024,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1754,Z2372⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,⟨Z1275,Z4109,Z1275,Z1275⟩,(R Z1900 u69 69),Z2545⟩,⟨⟨Z778,Z3689,Z778,Z778⟩,(R Z1426 u96 96),Z2054,Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3896,Z847,Z847⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2139 u44 44) u170 170)⟩,⟨⟨(R u71 Z310 71),Z2812,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z3973,Z981,Z981⟩,(R u1 Z1649 1),Z2304⟩,⟨⟨Z501,(R u123 Z3086 123),Z501,Z501⟩,⟨(R u7 Z1129 7),Z4046,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z648 6),Z3446,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4132,Z1336,Z1336⟩,(R u70 Z1944 70),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1499,Z2183⟩,⟨⟨(R u1 Z373 1),Z2845,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1701,Z2335⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R u63 Z3231 63),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u32 Z1172 32),Z4066,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1837,Z2444⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1381 32),Z4150,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u71 Z1991 71),Z2650⟩⟩,⟨⟨⟨Z188,Z2771,Z188,Z188⟩,⟨Z913,Z3934,Z913,Z913⟩,(R u32 Z1535 32),Z2253⟩,⟨⟨Z434,(R u128 Z2890 128),Z434,Z434⟩,⟨(R Z1055 u69 69),Z4009,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1736,Z2358⟩,⟨⟨Z579,Z3325,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4084,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨(R u71 Z730 71),Z3635,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,Z2025,Z2666⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2792,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z949,Z3956,Z949,Z949⟩,(R (R Z1583 u96 96) u127 127),Z2270⟩,⟨⟨Z468,(R u123 (R u121 Z3027 121) 123),Z468,Z468⟩,⟨(R u70 Z1091 70),Z4028,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2378⟩,⟨⟨Z616,Z3386,Z616,Z616⟩,⟨(R (R Z1291 u58 58) u154 154),Z4114,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1904 u69 69),Z2554⟩,⟨⟨(R Z791 u96 96),Z3696,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1436,Z2063,Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2722 u61 61) u181 181),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3903,Z858,Z858⟩,(R u32 Z1484 32),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u63 Z2817 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z3979,Z996,Z996⟩,(R u1 Z1656 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z507,(R u128 Z3096 128),Z507,Z507⟩,⟨(R u71 Z1144 71),Z4052,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2409⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4136,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u70 Z1951 70),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R Z2858 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1028 u5 5),Z3997,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,Z2340⟩,⟨⟨Z554,(R u128 Z3307 128),Z554,Z554⟩,⟨(R u32 Z1181 32),Z4070,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1847,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3546,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4155,Z1385,Z1385⟩,(R u71 Z1999 71),Z2654⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2779,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3941,Z925,Z925⟩,(R u32 Z1540 32),Z2258⟩,⟨⟨Z443,(R u128 Z2896 128),Z443,Z443⟩,⟨(R u6 Z1063 6),Z4015,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2362⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4088,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R u32 Z745 32),Z3645,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1410,Z2038,Z2675⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2797,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z953,Z3960,Z953,Z953⟩,(R u32 Z1598 32),Z2275⟩,⟨⟨Z474,(R u123 (R u121 Z3040 121) 123),Z474,Z474⟩,⟨(R u70 Z1099 70),Z4033,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2382⟩,⟨⟨Z625,Z3413,Z625,Z625⟩,⟨(R (R Z1295 u58 58) u154 154),Z4118,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1915 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z802 1),Z3756,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2074 57),Z2691⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2729,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3907,Z868,Z868⟩,Z1488,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u63 Z2823 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,(R u65 Z1673 65),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z522,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z522,Z522⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u164 164),Z2415⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u123 Z1367 123),Z4141,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u7 Z1965 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3926,Z898,Z898⟩,Z1525,(R u123 Z2202 123)⟩,⟨⟨(R u65 Z396 65),Z2872,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1721,Z2345⟩,⟨⟨Z565,(R u128 (R (R Z3314 u96 96) u127 127) 128),Z565,Z565⟩,⟨Z1196,Z4074,Z1196,Z1196⟩,Z1851,(R u128 Z2467 128)⟩,⟨⟨(R u71 Z714 71),Z3553,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1389,Z4160,Z1389,Z1389⟩,(R u71 Z2004 71),Z2658⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2783,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3946,Z931,Z931⟩,(R u63 Z1547 63),Z2262⟩,⟨⟨Z451,(R u128 Z2903 128),Z451,Z451⟩,⟨(R u6 Z1071 6),Z4020,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1748,Z2367⟩,⟨⟨(R Z601 u5 5),Z3373,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4105,Z1269,Z1269⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨(R u32 Z755 32),Z3665,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1417,Z2045,Z2679⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2803,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z962,Z3964,Z962,Z962⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2283⟩,⟨⟨Z481,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z481,Z481⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,Z1783,Z2386⟩,⟨⟨(R Z631 u69 69),Z3420,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4123,Z1312,Z1312⟩,(R u6 Z1923 6),Z2580⟩,⟨⟨(R u1 Z809 1),Z3811,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1456,(R u57 Z2081 57),Z2695⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463722 ok2463722)
