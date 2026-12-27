import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2268670 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139104127525053) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 119859653066816) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 436900847076114464)) (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (lf 12685025453) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 11275395112) (lf 119307280507029) (lf 119307280507029)) (lf 4279914871868140847124) (lf 6375989319) (lf 15906676909)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 4501284810151336230938) (lf 66526963769369) (lf 1007715))) (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 3837174995301750325256) (lf 17046683720) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751548590) (lf 15772475619)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 44535120453701) (lf 16712016103)) (node (node (lf 87421711769747) (lf 1106016) (lf 87421711769747) (lf 87421711769747)) (lf 105015642841255) (lf 53331750395977) (lf 16040943823)) (node (node (lf 6644080675) (lf 11274879016) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 120960977551514) (lf 8121147495))) (node (node (node (lf 684626317392527492) (lf 1157564759124410560) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123400) (lf 15301640288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 128108474425541)) (node (node (lf 1237015) (lf 1089588) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 120410416455883) (lf 130307900334283)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 14765719700) (lf 17248936173)) (node (node (lf 55528088969251) (lf 786484) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 1135028616763637916) (lf 544999333566283832))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 138554169589866) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 4353927054535982596134)) (node (node (lf 100615985488019) (lf 15435874309) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 7315628109) (lf 68726792478797)) (node (node (lf 6375612447) (lf 1187936) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 119311441649815) (lf 15638077617)) (node (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 122610245099727) (lf 8523833403)))) (node (node (node (node (lf 1597573) (lf 139104060407996) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 128655746220096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 6913040483)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 47834058006599) (lf 57731273498697)) (node (node (lf 119307817394313) (lf 12214919222) (lf 119307817394313) (lf 119307817394313)) (lf 31339772698647) (lf 14027448519) (lf 139104127590573)) (node (node (lf 53330676293663) (lf 119856968712216) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559979) (lf 136903762043033) (lf 811059))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 126458199326806) (lf 92919941079177) (lf 92919941079177)) (lf 9371806279240076607646) (lf 15772442787)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 57729796874311) (lf 15638241449)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552530086) (lf 114912791199888) (lf 16040911023)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 53332555816989) (lf 8523800663))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 16912449632) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 130307766132933)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 11879702697) (lf 129207314784459) (lf 131407411962027)) (node (node (lf 10537361557) (lf 12215001142) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 1761367) (lf 16040927409)) (node (node (lf 55528894308389) (lf 16643981364) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 69825498701915) (lf 136904835801273))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 139654889193596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 131407277777123)) (node (node (lf 6715326495144419672198) (lf 16643981317) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 15906480331) (lf 13429788191944442740780)) (node (node (lf 6375596055) (lf 15436226662) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 118761685827734) (lf 1153052362329948336)) (node (node (lf 56628003266595) (lf 12482838586) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211743) (lf 140202699612319) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 572024230805094462) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 14362001480) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 6913024067)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 118211393151171) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 12886007872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4353710855362368028694) (lf 14966972619) (lf 61030076833839)) (node (node (lf 106113677910173) (lf 128653061865496) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 122610379350219) (lf 1851570))) (node (node (node (lf 319495) (lf 141304359002305) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (lf 292768064398032928) (lf 59930430971941)) (node (node (lf 29139004465171) (lf 1187845) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 3246987285079943315464) (lf 1925227)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 855784546461073558) (lf 6107586627) (lf 131407411994831)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 12839366271999406604316) (lf 7986667575))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 136354743648356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 1062977070778040516)) (node (node (lf 84023517438318590189256710) (lf 14362001413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460909) (lf 129207314768067) (lf 1071986469458690218)) (node (node (lf 12684894365) (lf 12886089792) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 4353854988144777773126) (lf 17248919785)) (node (node (lf 125905424130211) (lf 105565330604086) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 53332690001951) (lf 136904768684216))) (node (node (node (lf 1302663) (lf 3277079) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 55530505150531) (lf 128108608413863)) (node (node (lf 7896026205551422750854) (lf 17046683653) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 837769598262853778) (lf 14832738501) (lf 15906726061)) (node (node (lf 10805829783) (lf 16644186232) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 53332287348809) (lf 1007733)) (node (node (lf 88859811084653856798556166) (lf 125356808634426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 1004422578034032798) (lf 563017031416119356)))) (node (node (node (node (lf 1089541) (lf 4686022498755334094910) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 15435874376) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866527) (lf 15504023779)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 963883583311200390) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957911) (lf 16040845519) (lf 69826438291503)) (node (node (lf 864779649745649808) (lf 11274715176) (lf 864779649745649808) (lf 864779649745649808)) (lf 102816351084699) (lf 122060556427466) (lf 8389566565))) (node (node (node (lf 1368199) (lf 17249050873) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 4280113054993776934948)) (node (node (lf 10268876947) (lf 10201636888) (lf 10268876947) (lf 10268876947)) (lf 35737416622121) (lf 1663051) (lf 4501501009324950700106)) (node (node (lf 981886983818403986) (lf 17046757502) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813337) (lf 14564237461) (lf 140203773452495)) (node (node (lf 15235113123) (lf 12885426228) (lf 15235113123) (lf 15235113123)) (lf 35738221977645) (lf 139103053766861) (lf 545000433883349048))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 786437) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 1679437) (lf 1941613)) (node (node (lf 14832607389) (lf 14362484822) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 4353854988144777674774) (lf 17248919729)) (node (node (lf 1026913085091496068) (lf 12214599734) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1135011022429847708) (lf 69825364451415) (lf 8389615707))) (node (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 3246879176145877778440) (lf 1187975) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4279914871868140961828) (lf 1695823) (lf 139104127639757)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 1116994424628641944) (lf 48934106505241) (lf 1007735)) (node (node (lf 100617059377319) (lf 138550948364346) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 53332690051161) (lf 563013732344234044))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754468831452) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 12885688384) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405471) (lf 436900846807679008)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (lf 15906250925) (lf 43435608825923) (lf 1071983720075411622)) (node (node (lf 119309428007063) (lf 425991) (lf 119309428007063) (lf 119309428007063)) (lf 1499191) (lf 7449731143) (lf 16980484301)) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4501275802401721630746) (lf 66526426767385) (lf 1007699))) (node (node (node (lf 1122437) (lf 140754603065566) (lf 1122437) (lf 1122437)) (node (lf 3837174995301750308872) (lf 119861129461846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588751548574) (lf 15504007363)) (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 48933166964805) (lf 15638257833)) (node (node (lf 102815008792731) (lf 15301640199) (lf 102815008792731) (lf 102815008792731)) (lf 105015642841239) (lf 12396576851988690042896) (lf 16040943791)) (node (node (lf 2886000675) (lf 117659019165736) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 122060489179290) (lf 8121147479))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118009301034107016) (lf 15435874400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 128108474425509)) (node (node (lf 47830433718291) (lf 12214255621) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 129206509478091) (lf 130307900334251)) (node (node (lf 6241394717) (lf 426001) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 14497120404) (lf 16040960177)) (node (node (lf 55528894275619) (lf 15301640244) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 1826911) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139653681234026) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 4353900032388126785574)) (node (node (lf 118208171532435) (lf 15436128358) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 14027432139) (lf 68726792478765)) (node (node (lf 2080595991) (lf 15301640209) (lf 2080595991) (lf 2080595991)) (lf 136902151184567) (lf 122609976533143) (lf 1153052362330144976)) (node (node (lf 56627600613411) (lf 138550679928886) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 140202699612375) (lf 8255266907)))) (node (node (node (node (lf 1204359) (lf 1153060608667254972) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 136352327729216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 7181475939)) (node (node (lf 1319057) (lf 3211577) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 56630151028807) (lf 57731273498665)) (node (node (lf 6789122479188201341064) (lf 12482723847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4353710855362368127014) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 10201333784) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 16711884953) (lf 679987))) (node (node (node (lf 1105927) (lf 140203706269886) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 128657222615126) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 8634112179769926238370)) (node (node (lf 801725406134829203) (lf 1105925) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 57729796874309) (lf 136904835899561)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530070) (lf 6107619411) (lf 17114718415)) (node (node (lf 11476967587) (lf 126455112319016) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 68725718605853) (lf 8523800631))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 17046683744) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728417) (lf 130307766132901)) (node (node (lf 47832446984211) (lf 12885426181) (lf 47832446984211) (lf 47832446984211)) (lf 12953460911) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 12684861595) (lf 12482723857) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 52232641470535) (lf 17248936145)) (node (node (lf 55528894341157) (lf 16912449588) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 53332690034719) (lf 140754200363224))) (node (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1017924579749298371) (lf 128108608643271)) (node (node (lf 7895918115861830975622) (lf 16644087928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 14027432133) (lf 15906726117)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 999917878962077846) (lf 1153052362061512880)) (node (node (lf 56628540137507) (lf 117660227125306) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 140202699579599) (lf 68727329366109)))) (node (node (node (node (lf 1597587) (lf 572024230804963390) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 14630469704) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 6913024035)) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 127007486173379) (lf 66527500738633)) (node (node (lf 7969822190145161576584) (lf 589831) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4353710854812276670486) (lf 16040714443) (lf 69826438324303)) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (lf 105015911276715) (lf 122610379350171) (lf 8389599349))) (node (node (node (lf 581639) (lf 17249067257) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 14630518874) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 4280131071041755430980)) (node (node (lf 29139004497941) (lf 1089553) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 3837319124235667931144) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 16912449543) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 6107586579) (lf 131407411994799)) (node (node (lf 12013854883) (lf 139649252048936) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 14832853197) (lf 2039929))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 138553766936676) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 1062977070778040484)) (node (node (lf 84023517546404981246148614) (lf 14362386518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12953460905) (lf 981897982156300482) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 589841) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 3468384250458863616022) (lf 15906709713)) (node (node (lf 125905692565667) (lf 12214403126) (lf 125905692565667) (lf 125905692565667)) (lf 864795044787617948) (lf 69825498701903) (lf 1153058409375531192))) (node (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 55530505183301) (lf 131407143526599)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 33538930286643) (lf 15906480325) (lf 139104127639781)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 864792845495894168) (lf 66526963769431) (lf 958563)) (node (node (lf 96218610196643) (lf 126456320278586) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 1144036915530088606) (lf 563017031415988284)))) (node (node (node (node (lf 73733) (lf 141304358887647) (lf 73733) (lf 73733)) (node (lf 3837174995301750325284) (lf 15704342600) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833775) (lf 15772459235)) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 1035941177349128326) (lf 15638257893)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091751) (lf 8781650092566125297862) (lf 13503516619794991923246)) (node (node (lf 864779649611399312) (lf 100066832859176) (lf 864779649611399312) (lf 864779649611399312)) (lf 855787295844221098) (lf 999920078253801626) (lf 8389566517))) (node (node (node (lf 1630343) (lf 141304224751809) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 136354072559706) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 4280131069392286416932)) (node (node (lf 10537312403) (lf 11274616837) (lf 10537312403) (lf 10537312403)) (lf 35737416605737) (lf 58829979623499) (lf 4501501009324950700074)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 14832672917) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 589876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977629) (lf 139103053766813) (lf 545000433883217976))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138553901154406) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 1892455)) (node (node (lf 100615985504407) (lf 1089632) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 5436448837) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 14630469649) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 4353854987594686316566) (lf 15906513073)) (node (node (lf 1026915284114751620) (lf 125356540198966) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1135012671898615964) (lf 69825364451407) (lf 8389615675))) (node (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 15369543875) (lf 1071984270166999238)) (node (node (lf 3246879176145877762056) (lf 10200743943) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4279914871868140961812) (lf 5436465223) (lf 139104127639725)) (node (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (lf 1116998273120665752) (lf 66526426882073) (lf 974947)) (node (node (lf 127005338443943) (lf 139650460008506) (lf 127005338443943) (lf 127005338443943)) (lf 96111964126363120197550110) (lf 53332690051105) (lf 141304224653533))))) (node (node (node (node (node (lf 1204357) (lf 140754468831420) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 125357211287616) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117051) (lf 436899747296051232)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (lf 12684992677) (lf 47833655337027) (lf 1908841)) (node (node (lf 101715631349909) (lf 1105972) (lf 101715631349909) (lf 101715631349909)) (lf 34638441930791) (lf 7449862223) (lf 16980484269)) (node (node (lf 1318945) (lf 10201137176) (lf 1318945) (lf 1318945)) (lf 4501284809600976371738) (lf 16711885015) (lf 1007667))) (node (node (node (lf 1220741) (lf 140754603065534) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 14362083414) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 15504007331)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 57729259987013) (lf 136904835915945)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 100617327796375) (lf 12396644407632502292496) (lf 17114718439)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 1810525) (lf 8121147447))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 15704342624) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 130307497681093)) (node (node (lf 30238650343447) (lf 12214902838) (lf 30238650343447) (lf 30238650343447)) (lf 11879702701) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 6241361941) (lf 1187892) (lf 6241361941) (lf 6241361941)) (lf 66524279136297) (lf 14765555860) (lf 17248936169)) (node (node (lf 29140078370853) (lf 15435874356) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 53332690034775) (lf 141303956185273))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 4353927054535982366758)) (node (node (lf 118209782145171) (lf 15704342533) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 13758980293) (lf 68726792429645)) (node (node (lf 4228112411) (lf 15302008932) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 122060287959238) (lf 1153052362330144944)) (node (node (lf 56628003282983) (lf 139650191573046) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 122610245099679) (lf 8255266875)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 138551351017536) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 6778806339)) (node (node (lf 1450129) (lf 3277119) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 56630687899719) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 12483354682) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4353710855362368126998) (lf 16040730831) (lf 1957999)) (node (node (lf 53330676293657) (lf 125354526933016) (lf 53330676293657) (lf 53330676293657)) (lf 103916399648939) (lf 136354006220952) (lf 4501537042519412064306))) (node (node (node (lf 73735) (lf 141304359002361) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 136353804124246) (lf 101716705222823) (lf 101716705222823)) (lf 292768064666533936) (lf 1876069)) (node (node (lf 1220629) (lf 1089543) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 57730333745221) (lf 16712016041)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 828762948696850582) (lf 5839151171) (lf 17114718383)) (node (node (lf 12013838499) (lf 128654135607336) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 68725987057741) (lf 7986798679))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 126459138850916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695649) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 12885991488) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 129206509461699) (lf 129207851638955)) (node (node (lf 14832345243) (lf 12483436602) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 52232641470487) (lf 17248936113)) (node (node (lf 88255274378863047984037892) (lf 17046683700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 53332690001999) (lf 140754200363192))) (node (node (node (lf 1433745) (lf 3211543) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1613893) (lf 128108608643239)) (node (node (lf 7896026202252887867526) (lf 16912449541) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824099) (lf 14832771277) (lf 16980484331)) (node (node (lf 3468267126628559306774) (lf 15704662122) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136902151184553) (lf 122060220711062) (lf 1153051262549885104)) (node (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 140202699579551) (lf 68726792364093)))) (node (node (node (node (lf 1597603) (lf 572024230268092478) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 786504) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866551) (lf 7181459523)) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 127008023044291) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 1105992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091763) (lf 14966972615) (lf 69826438324271)) (node (node (lf 106113677893785) (lf 138548666662936) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276699) (lf 121510733373595) (lf 8121131109))) (node (node (node (lf 1122439) (lf 141304358969537) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 125358956118106) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421881) (lf 4280131071041755430948)) (node (node (lf 10182728842672787832836) (lf 1187973) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8781505959783715651750) (lf 3837319128084159971336) (lf 59930565173291)) (node (node (lf 837756402579759250) (lf 16912539772) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558581) (lf 14832836805) (lf 140203773485263)) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 16980353243) (lf 66527500640313))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 139653278580836) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 1044961022799544484)) (node (node (lf 84023517546408279781031942) (lf 14630469637) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7084346957107568115856) (lf 1053955576194228418) (lf 1062978719843958954)) (node (node (lf 12684861589) (lf 1187912) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 4353854988144777773078) (lf 15906709681)) (node (node (lf 125905692598437) (lf 117659958689846) (lf 125905692598437) (lf 125905692598437)) (lf 1135012671898730668) (lf 69825498701855) (lf 8523849851))) (node (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 11953940561512599404548) (lf 131407143526567)) (node (node (lf 3246879176145877778452) (lf 1187847) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 33538661720085) (lf 15906611405) (lf 130307900350669)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 1116998273120780456) (lf 53332287348761) (lf 958547)) (node (node (lf 100616656707747) (lf 128655343566906) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 1144036915530023070) (lf 563017030879117372)))) (node (node (node (node (lf 172037) (lf 141304358887615) (lf 172037) (lf 172037)) (node (lf 3837138962656239321096) (lf 16643981384) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 140200551833759) (lf 15369789635)) (node (node (lf 3025491222364862709779) (lf 3342701) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 1035945575395639430) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091735) (lf 1712209) (lf 16040943847)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 122060556427418) (lf 7852564533))) (node (node (node (lf 1122313) (lf 17249050817) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 138553095848026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 4280131071041755185188)) (node (node (lf 10537345173) (lf 11275378728) (lf 10537345173) (lf 10537345173)) (lf 11215841098488869093392) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 14765719748) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 14362001460) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 16980353229) (lf 4464643554372395663416))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 61029942616103)) (node (node (lf 118208171548823) (lf 15301640197) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 6241787981) (lf 59930565189709)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 94300641436780481776779288) (lf 122610110881991) (lf 17248886993)) (node (node (lf 1026915284316102788) (lf 126456051843126) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1564735) (lf 69825364418639) (lf 8523833451))) (node (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 15369609413) (lf 1071984270166999206)) (node (node (lf 84122774184073) (lf 10201653272) (lf 84122774184073) (lf 84122774184073)) (lf 4279896855820162596884) (lf 6376005711) (lf 16980484325)) (node (node (lf 12819095703) (lf 10200973336) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 66526963769417) (lf 974931)) (node (node (lf 127005875314855) (lf 12885491776) (lf 127005875314855) (lf 127005875314855)) (lf 96114251522628260181950494) (lf 436900847076180048) (lf 141304224653501))))) (node (node (node (node (node (lf 1335429) (lf 140754468700348) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 126456722931776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 1859683)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (lf 15906218149) (lf 56629748359235) (lf 66527500755045)) (node (node (lf 119309428007061) (lf 12214255623) (lf 119309428007061) (lf 119309428007061)) (lf 34638441930775) (lf 14027448523) (lf 139104127590605)) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559987) (lf 14564384921) (lf 811091))) (node (node (node (lf 1351813) (lf 140754602934462) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 125358687682646) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588483047582) (lf 15772442819)) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 40136939708425) (lf 16712016101)) (node (node (lf 102814874558611) (lf 15435874311) (lf 102814874558611) (lf 102814874558611)) (lf 105015642742935) (lf 14027448525) (lf 16040911055)) (node (node (lf 3615787041520735256611) (lf 11275075624) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 68725987057755) (lf 8523800679))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 16643981408) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171361) (lf 125909316706469)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 129206375243971) (lf 131407411962059)) (node (node (lf 10805813403) (lf 12214255633) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 120960776175764) (lf 16040927441)) (node (node (lf 55528357437477) (lf 15704342580) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 53332690034767) (lf 141303956054201))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 4353927053985891008550)) (node (node (lf 118209782210711) (lf 15704563818) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 14832738507) (lf 68726792429613)) (node (node (lf 4228112407) (lf 15435874321) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 122060287959190) (lf 1071986469257216176)) (node (node (lf 56628540153895) (lf 105565599039546) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 140202699612367) (lf 8255135803)))) (node (node (node (node (lf 1597575) (lf 572024230805094494) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 139650862661696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 7181492323)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 56630687948871) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 12885426183) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4353683833214512447510) (lf 13893198023) (lf 69826438324327)) (node (node (lf 87045020344130017658339344) (lf 126454038577176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399648923) (lf 1794139) (lf 1859763))) (node (node (node (lf 188423) (lf 17249067261) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 59930430971973)) (node (node (lf 29138736029715) (lf 1106053) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 3837319128084159971396) (lf 1117020816129425576)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 5839151123) (lf 140203773485287)) (node (node (lf 15235063971) (lf 136350717116456) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 68725987057693) (lf 7986798647))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 130307497435301)) (node (node (lf 84022336846697872777953286) (lf 1089608) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879686313) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 10805813397) (lf 12885426193) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 52232641372183) (lf 16040730801)) (node (node (lf 95119098552483) (lf 102266795671606) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 69825498701911) (lf 140754200232120))) (node (node (node (lf 1695889) (lf 3227927) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 7896026205551489900678) (lf 16912523388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824083) (lf 15906513101) (lf 15906726093)) (node (node (lf 10805829787) (lf 16643981329) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1777753) (lf 974965)) (node (node (lf 88858040197222780681601030) (lf 12483035194) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 1144036915530088654) (lf 563017031416119388)))) (node (node (node (node (lf 873787397950718084) (lf 572022031244836926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 15301640264) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866543) (lf 7181459491)) (node (node (lf 3422724115) (lf 3277149) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 1269787) (lf 14362001415) (lf 1269787) (lf 1269787)) (lf 101717107957927) (lf 16040714439) (lf 69826438291535)) (node (node (lf 725166411895472272) (lf 139648178307096) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911211163) (lf 122610245001371) (lf 8121131061))) (node (node (node (lf 1237127) (lf 17249067201) (lf 1237127) (lf 1237127)) (node (lf 128105521160329) (lf 126458467762266) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421873) (lf 3984965149814424109092)) (node (node (lf 86321931657363) (lf 10200743941) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 3837319128084159954952) (lf 61030076604459)) (node (node (lf 981871590655615122) (lf 17046683655) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 14832836757) (lf 140203773485231)) (node (node (lf 12013887651) (lf 12482723892) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 14832853149) (lf 545000433883349080))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 128658296356966) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 1062975421309026468)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 1053962173398221003) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 14362001425) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 4353827965996922093590) (lf 17248919761)) (node (node (lf 774711505958748292) (lf 119858981978166) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135012671898730652) (lf 52232909938767) (lf 8389615723))) (node (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 13758931139) (lf 127008828350631)) (node (node (lf 3246879172297385738248) (lf 1105937) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 2213861519564692815892) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 1116998273120780440) (lf 66526426882121) (lf 958515)) (node (node (lf 127004935774371) (lf 136351925076026) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672815) (lf 1144036915261587614) (lf 4612235521360850026556)))) (node (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 3837174991453258285064) (lf 16912449608) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7084410014100092207262) (lf 15369789603)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (lf 4058562945784431853606) (lf 1035945575865442438) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 786439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107859607) (lf 53331750412361) (lf 17114718443)) (node (node (lf 2617548835) (lf 105564391079976) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 999920078253801626) (lf 8523817079))) (node (node (node (lf 40134926082057) (lf 17249018049) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 139652607492186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 130307766132963)) (node (node (lf 702645114753925252) (lf 425989) (lf 702645114753925252) (lf 702645114753925252)) (lf 11215908654132681342992) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 6241361947) (lf 11274616849) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 120960776175764) (lf 16040960233)) (node (node (lf 29139809902627) (lf 14630469684) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 16980353181) (lf 545000433077911608))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 4353927054535982596166)) (node (node (lf 118209782161559) (lf 15301910628) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 7315529805) (lf 59930565189677)) (node (node (lf 4228128799) (lf 786449) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 122610110881943) (lf 17248886961)) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 69825364418591) (lf 8523833435))) (node (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 1026932878448541828) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 11274616839) (lf 101715094462613) (lf 101715094462613)) (lf 4279914870218672078868) (lf 7449747535) (lf 15906676941)) (node (node (lf 14966579351) (lf 100065759117336) (lf 14966579351) (lf 14966579351)) (lf 4501284810151336230954) (lf 53332287234073) (lf 974899)) (node (node (lf 100617059360931) (lf 117660629778496) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405495) (lf 436900847076180000) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p2268670 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8e418880296430d8c3e74b1f8d3a1f2a58ec6f31009175e41f87cc891f1eb429585d7091e154258dc7250ed52c663cb87bc962f0b6c1d982f8962b0b6419b82fc9627182431a4aff89ce2bfa588c5850acd2c3e32a865309e61c0402f4af58a2e2bd2586c73b0a2e01f2585c2630dad2c260fb86a50cfd2c1e38e86d6960b1e7c4084b038c161b6c35c4afb8db62a5a57ac2b300f92b6e41988229567189400b4a978f362a5a552cab3148a1f5c52487dd14962bd45528adb15f62bd45598a450fba292c3eb8a490fc628cc4b0892111b60f341e5805f1606167c2608af710552c0e5598a4515b62bec3ee8a4b071620aa56dcab3148a1f5c52487dd149625843f18a3315f6248456d841715d12bee5598a450fba292c49089610fc628cc57d872d15b52c060f3866095f72bd45598a450fba292c3eb8a490fc628cc4b0892115f6207457b85130b3e0e2c4034aff89d2200a57ec38f0b392bee5598a450fba292c3eb8a4915f320bc4134af78832105c03e4af5956629143f18a330fae16d45244af38c4a1e42578c61f0f212bbe4178aeb8e56208a571c0cd019607ac0f68a919522000a559cab315d6292a55ec0a70f212ae620c85ed10552ace5718a4915722acc130826304b6258449088db0fbe2af451984d1099e132400b807d00be04cc17785bb15c92bb605682fc95d72b8c5248ab315721b2c130896112422bac20c807d0a2220bc4114aeb95662ae45718a490d962ba6417882495c72ae4559826104c6096c4b0892111b61f543ec8a4b1466134426784c9002e01f402f8ae302660bbc20c8ae782b20e72572c39d03021672571cab91566098413189611242236c3ea87d9149628cc2688adb002e2b86099859c95bf100c1ce4add81920c32564c1e706152aee064855495732acc130825b12c2248446d8abb1572292c3ea87df149228cc0988133025601f45578aa300be1b3c2dc85190b312ae655d8ab304c2096c4b0892111b62b2452487d9146604c4099812b15b62ae4557805f0b322b5627a86ce95932aec559839715a92aee56f8ab315922aec2d18a330fbe292c3ec8a4915ba2b843fd882295c32b2455d85a314661f7c52587d9158e292256fcabb0b4628cc3ef871f14952b7656e88090d7e20aa56ec39310121b0c3c84abb9566096c1308abb14661f645248ac90fbe292c56e8adf0dda1b3a56fc6bf1036201256ec78f0d86201440f839c95b30e4c3c84abb92c2248446d85a115b6292c3ea8a49157616ec02f4ac9956609844b0892107222b245258ad914921f6451985a315b717a42f3807c95b32b245258ab307122b5256bc6210f212b564178acb8e3e2092564cab30722096c4b088db0faa1f7c5248a33079a2b5255dc5b90b412ace4b088db15662aec3c783a115922b2c52587d50fbe292451983cd07962b562d08acf8b72017a565cac915662aec3c783a10746258449088db0832105c55c807d0da62b4c52487d91466179c2d14ac995662aec3c783a10746258449088db157a292c20c841700fa130c2678ac895772acc4b0892111b62aec5258ad515721b5c56783a1073e0bb41778acb002d2b3e49089611576292c56a8ab90dae1b4455988db15a62b3c52487d91466133c03e8417157e0e8a56acabb14962acc4b0892111b610641cf83a305da0bbc00b8acf0daa2b4c52487d9146617a42d14ad3879a2a8a567c96111b613442638ac994661f6452483cd0796017a55dcab312c2248446d87d50fbe29245198abb09a22af41d08abf85da0bbc00b4abd8faa29241e68abe95771b5455185bb0b412ace4b0892111b62aec0a58ab3026204cc5578ac31572292c3ea8abf14922a8c55e4ac38da21b5c14484e900bd2ace55d814b12c2236c5198ac30fb22aca55dc96111b62aec099812714661f7c3ec8a4b14922a8c563c82f10092aee4b0892111b62abc567813102562aec00b82ed07362b1c36886d71546133c524807d0faa2b22567cacf026e053451987d914922b463768808959f28cc3ec8a490fbe292c46d8921155e25840918aa315892aee4b0892111b604c40958ab109a22a8c36b8a490faa2aea566c2af03752b2e4b0892109a21334519807d0fbe2b2620b8a4a958f05e44b0892111b60acc03e87350a26292c55e87d50fbe2924519812b15452b0e51987d914922af44b088db02960f2c02f84e715852b1638f86d0958728cc3ec8a490fbe292c560c82f10052afe4b088db0faa1f7c5248a330796132402f4abd92c2248446d86d50da6189c3148017026604b451987df1577292c55cc7370e6a01f255bc85d156b012c424c84910a12ace5518a489087210c0014ab18c4e134436a4aaf8c4e18a400b4aad8006012c42188a7109d2aae416882295531c1402f4aa78ade1eda552c82f100d2a8e37d86f900bd2a862678a9f8bce166254ec79705f12a6e3c78a7e95331eac1f88810952f0ef43f84a958f5a197a549c4cb08d52a46034884711522172547c85d00d12a2e08b8a8a951b0d043dc4a8b815a02aa544c2e10f192a1e23184610d9d1f063e0876f0f7d2a162408662950707dc33f4a8181be15a253fc1fd0cfd29f633b833094f70d344e84a7993a20d5c4cd4a7794ea28942be8a1094eb15cc2bb8a1494e729bc4e88a71869a26d2537c33b068226e2536ca270ae62902535c0250142052409a806b00bd) (ReplayFast.packedGroup 6 0x25044b487bb011a02241998347189931be4b6860b0c5a18d4342868718dd3256657882f192a32ca65bc2030d0532d634b8954995f32546578cb38a6e201a657c9790ade32ba658c69312a932ae64a856f12da1b6436d8975158e25e46558caf907220f44b889510f2a1e7c4224cad89aa168a655cc950db225b436d880512e9325664a8971074a02b4641894506a60bda64dc08d01121a1434a82431281325664983a5192a326c36c853718d532963158790993725840798ca5193632a63ce8944994f0f945b14ca592da01bc028804d116a1f8c4ae80bf0a6e004c05084d50b41326e1d28c951072320c4b6860b1936328e342863499372554641896d0c16326c31a4ca1891a327e387865e993b0e94056833305ee251264dc62d011e0234344896918da1dac631870d191225e264ac96d18ee25d2644c5cf101d31de3cc8c76990706f46418971192a322264bc35501f5325664a8c8312e225143e48333037a023404481c912820d9c1b8823d129224f40ef82d9061e03246494c89992e322264cc2e10619325e04680890d5a090a64acc8312e218b46368c938b0a2562648c08d01120d9c1214c8f8f2a32163d08c8e990715bc64289510f2a06f46488c8312d2323e34387b699071e5464187bd06660d041ab8c8f1291320e3ca808d01121a1434a8c8312813246316879f0f4225e44b48c910f821a146314c918f4a25243d0896906660d5c647c941011a02240fe8238991b0f741f8845507922532645c70f0cc132160de8c8519132504643c1c9128932160468089190a1e843d28969129207f41af8238990b1e5404680890f6e1a14641c24306661eea640c70d0cc131fe34a87b698ef1f5c63b4c7d88e618ca63dc46f090a12ca63cc52d108531de36d87f098eb079c3314c73811e0234638c6d90ed931be631896898db1ea43d6897912d21a846314c6b9072200a634c0c901f1211e454884698cf062c55bcab700d131962e185fe98c7023c0468051009e1c9458d8c618e161d9a62fc27304de10ca62ec0c9061d316e16c830c988f0234045834d0676311c4a84c5981660bea62bc3a7085d2a761a682db074e2a7258dc08f011a20bc58d484f909e012a62ac60b011e023436c876d0e4a1a1432f896898a70e943f94c5187661fca627c40508a9313612081fd129121161ac87ba908721144214c4b87ba0e9422a4c49891a1542623c9490816115a622c3bd0fe5310e1a88b18914701a438d88631132228a620c60b07af1b6c31943d587ae01641ea4c3f907a30f45978703168930f64038805187716fc5c84c398c12182c52c871d14bd30de3ea87f2986b029c0744c3386be30c60fe8240965f0f445974c2f89de13ac3284c2d8e52080433e4c2b86be0ca2614caff09a5309e4118827081e2bd25f2c49717c9309624a8c230cf615b4394872701ce01f2611c015092a19ec33f8729040d3086394876a983f1c944b44c1d809e0144047870b0ed93056510869714a9304660887070e12305260dc685004e00a446786910d2e238c46f8c198c32195260bcc110e0a1c0c60acacf00be304e1e888069823200c40283cf159d303e1a78c0d807e03ea605c585146130266048a190d2e26aa604c6890d162682567c5bb159d301e28985070ed53016206872d1051300e205882698031e9458c4bff86ae1f025fec5870ad12fee0ef821e972715dc5c94bf98fbe204a554c15309ea2aa25fbc2d308a12fd63cb834d16ad2fce2b987ba97e31f7c5dd4bef83ea0cb25f6c7a117d71a343db4be98fc2204a5f3c6850f6d2f96393867a97c71e5c4324be18f2e1ee25efc6850f712f76386880e97b715bc3e04bd98f4a1ee25ebc6990f812f56392867c97a70fc45b14bd191ca1b6c46e4bcf850a017a5e6c56f0f752f2e34a87b8979316243e84bc787d60c2a5e2c71f15b52eee3d58bba97871a9c3e64bc187d62d8a5dfc48d0cc52ef62b787ce97770fac40943fb80d20fec446c861114222325dcc3e510252ede246865e976b186c3c84bb386a61e5c5d64bb186a62d9a5d7c79f0f6d2eb63cf87ba89ff13f427f48658f4a1eea426c069109a21925d5c3b307012ea61ee8b62962f1e6c58b4ba78f1e1b425d2c3dd10252e8e09985a29743117c24d4b998f4e2e625cfc18d01f52e7637f805e97371a3c3dc4b998e2e203a5cbc6eb0ecd2e561de842e97271e8c3db4b918e062aa25c7c6090cbd2e36246863d8c12198a31bc6370ee618f25c5c3ff16b12e260fe867c970f0b9c20a839c970b17ac5c1c73910452e0638c881096ff0abc03e4b7d8b4e17fa5bdc6a10f952de6240865e89ff13fc4074b778b86203a5bac3a5085d2dce387866696e30b841854b6f8b86204a5b6c01d003603ea5b5c7a516bd2da6409850510212d9e3cb87ba96cb0b9c1e4839c96c7173c5b0c7a910252d7e3c987ba96bb0b9c195844907392d6e169845696b30b9c1954b578f461eea5aac5d910252d4e1d687f296a317845a7c4cf0b452d36384805e96971a941b687cc96931c944124b47892a15b25a2c5bd10052d0e2c287d0968316143e74b3f8b0a15a259ec5c30acd2cee2f2856c96731c3433e4b3789a2168a59ac36d16670b4c1204b318e4a208a597c3cf00bd2cb624085689657007c00e82fc9653178c2b64b278b4e1fca592c2eb05d2005a180c3630f990bde17b87770601)) (q (ReplayFast.packedGroup 6 0x1fba69fc835011a022c205836308ad34ce046808b089e207c22c4c518fb63142694cd4516ad344e1a08b6a96a71f6c5a94c6f9a2634a44198971106e2584637895112b215cc5fa89449a5334cc4ba8d1318de25642e185a51a82254469489711a921a9c4b287991a7e34cc4ba83bd128934a64ba808f011a1e4c6a6871f12da1f5c69487931a9535363c9808f011a1dac6a5c6851a8f1e8c6a34d498f9615bc2c5893d199e25826a3c7b71a8b15dc4aa4d4192ea023c04689450f36350441084050ed2253436c8d438fb60ecc3fb4d41928a25d43cd808d011611541d28d3f811e02343f987f90fae1b6469ec96d0e3e1da269dc57b16ad34d6392871f12d2183c4b64d3398de01bc0358d2f8b6a17c268ec1c9043d344e6378cdf80de01ac2fb4c71807e087a637cd3318de34bc5a0897098df34cc66f8d1d18de344c4ba89790b8616941998d3518e225c269cc7d5011e02346944c718f261f54047808d0f721fbc3428c709a6b25242c287cb1a6a1a9c4b24d3780d623e407f809f01d134d63cc87d5011a022c4098bbb07ba254462984549a67337c6378d130b8634bc4b88975107e25244bc87d51a632eec4a84d2f92c2337c4a48d2318de344c4ba8d1d1a5b33dc5af4d238676251266fcc6f12f2344c4ba87d50b4a02340458d2312e21e4c66f8333193a25443f983a5089e0ffc4a683b3128934ae3ea808d01162e9422b4cdf98de344c4ba8d2312e21e4c4bc87d51a3a1694047808d16be1ee43428cdf1a531db4693c6d90fdd337e2b78d2312e231bc689884112c2337c2c0893c9a47170c2d285851a2e24f469187cf19fe2582692c3ff129933fe41f8cff12a9348e63789791a2625d43ea85a506c625444a28d21877a347e3cd87f29a3b31bc4bc85c30b4a1e7c3d587a712e225244b4858512aa345c49e89610afe1a843e58d1b907e346666789509a2f022c04480df1a2b0da40894d1380de01ac2da85f49a230ba43c84d0f8c1e197a686c3dd06152cb60608b2c9a170b6c1d382f89a130b6417c4c8199022092682c3dd104933f60568cfc99ff2544679c18d0afe17fa64ec08b01120ccc1a08359129224f406f8587022531be02680510bc617044b0808f011a20bc6628c6f158e1db43b48cff0d0a1c94679896912a2327468289710f2a25943548955128215f41ab87be9a0f037c5fe4d058d4e32a44b24c9d92da183c3428d0512e2161435386ad0f9e25944a08c9d128934165f38cf78afa2552637c04d00a2178c2e0882f12c233dc4b88c6f0f4a1e844a4896916361c943518685104a25544a0840b1a0315f45ff895098df013402885e30b8220bc66286d90dfa259467b897118de1e544b0808b011233cc4a88d01108a24f408980df129225545378d038afa1eea422c581108931be3ca8c8318dd3406199804d00a2178c2e086fd12ca33dc4b887951a022c6c4b486870f71340619989710f2a2f7a67bc04d00a2178c2e0882f150b33142c287cf0f9633dc39f8a8499ef16143e5873f0d4220944b48cf70f5e252267fc82f198a178c047808d00da01ac027804d158e1db43b488210e4a25a43d787a1129225c42c286a70f9e0d8c1e982e70f22335c67f4c9d8392327267fc137074606e41334c9d8c72327467ec46d0a852a164b687cb0d4225a430786ad12821a143e78333104a0f7467b894903ce2a142b480c1062133ee66b879099f31e740e48b12950b2a144b44cf780de23e418e83150ad21e4467ac467093533ce02885e3009a17044178961011e02340458cf319da1da4412868510021bf41ee840b080a11644b28949129a0ccc67a896919d625c44aa87950afa1ef267ac2e1066633d44b886ad19ed33d6170833319ee33d44a24cf795922502679c5e3009a01442e0882f12c2023c046808b1042115c22a8333074a20041e4876d129a251434282db19e625c44aa857d163133d6342833306d6255449e857f163133ce19986ad0d4e25044b281c90f3a0be2678c1c90c7133be36483a299db023c046876b0ff61d9a675c08f011a20e4674c6a10ed5339e658896499cb1f744074ce383920be231bc1c90c6d3386304878c99bf022c04480df06c2044a66dc08b01120ccc1a98cda99bb18843674cdb927a037c0894cd98f5a312266bc011002618aa66ac68518a9334e624895499a3079c4a04ccf831a17fa559c8f9116a188c5594ccd811602241998359022624f2665c76b0eda1c9437e89690d0e2592664cabb1291331e0e482f695771ec455d4cc5811e023438f86ed0ed1330e4b687dd011e0234028804f1072203c3858cc18e1a1d9a65fc6db0c69315662a8954997b1c3432f4cbb811a022464ac367186131b62da859898ab320c4b6860b18aa18d44b6808f011a01bc03686d9192a1f0c350873d0ed13156639862d18da320c4b6808f011a20cc3e686a112d2123458986d90ed21c3462a4cb98e1a208a639cc8312da182c3e387c918e618d2659c363129132ae1b3832c992b1b6c639883912e93136626893d0ade162c2c3897112b225543ca87a30d261eda626cc830c5a15bc047808d00a2013c6558c9512ea1c2c626897119661a143b6858512b21a144b0808f011a1d9c419870d12f225b43eb862d18da3222659c96d0c16320c4ba87990c6932be5db8968989b25d43cc896d0c1631bc4bc86350f3e1e6434286950d0e) (ReplayFast.packedGroup 6 0x356c4b0858b127a20cc41f897912a2173c6674d5b9b6625b44ba87d7011e02343b5872512f2258455987a9011a023c3b5870d191133d60c6842e975b1f8454c4ab38f7e16d45594abf83922c52559cab3175a324c4b84ab39ac625d42d289450f362acc55f8c5112992afe2d287bf18de25642b38565011a022c45a88f9157e119422f85a30a860e3c1ca8d371ab6113c4bc8dc312a12ace3df8d6318de25642b3856511f201bc6d780d90f222acc67a4dcb8fae25946e4c6db0fdd371e41f8b7a9b5f159c03588b511f201bc02880e9013e150c2b380130f2236bc30d847e9b8b34b420f4dc38faa34826b1c959175a25c46378585162215940728d629b7f1a9c3e84d638b0a345c02688b511f201bc6df8d629b8318243458cf09b7f12545598dbb964a1e426b1cba1017e150a5d6c959011a022467389790f3e36cc4ba87931ac636ec5d687b70d0a32746cb895112d230cc4a08dbd8d3225525d6cd631b76339c4bc89750f262eb26ddcc6f0ade159c06f893d0b0225826b1c94912ea348c67389790f261e7c6b189609b7315bc5b54db79b2e1ee26dacd2316d536ce2da87be9b0f323c4b44ced8f221b3c36884d1036e361a673c7bf0b6a25d43c98c6f12c2339c6764daf802602946564ce7811e02343428d9712d21c943b38daf0dd6339a6d7cc630c3236bc6314ced9b661e943d0894912d21c94415840b12a232746764db38f6e1ee42b785811a46159c6d8c93d01be25226d7c79118de01b403587250d3620ac411867d106e34b4190841e9b5b1f744084dab8d9a0e8a6adcc6f1ab5369e035804d1b3b02a409a4b25916a23e45924d8d80261254074856c9b131cbc4114d6d8f421eda6a5c36b089d33b64aa8c438afa1f023dfcc4312ca36244b887951b3a258463787bf16f225e43cf89551962334e2be87b696f320bc59847bf9b1225c44b0895d12d21e843df89590a5617142b98cd28f7f36746a58ced0e1a36244b889690f42310c4b286090d0e1efc6378b790ac9352e4b48d6d1b1225c43d08c4312ca1e546ce89610f7e257463787ff105e20f44bc89510b9236346a589589b1b25743ef8d8d102535b66c4897112d236744b0895d1b4e35b44bc4da985e21e426b6cd8912e21e8462189650d0e1e546ce896118de1ee43db8d6d0ae625626d3c7a10fbe17244078da1811e0234386870f0ed21bb44b64d899b3a310c4b287bf18de013c0268da11b1225e441387cf0f96208c19986ad0e7e250440283a5086a0f4c4a284150f3a072468489489b1336744b0895d0b921f7c6d087bf1b4a2dec4b487a7101d32ce34286ad1b113236046808b07ba323465984569b4b023c046870d0ed233ac37689690e1e25b2646c08d011632326d1c52b19c1368641c8d9c9b3f17245fc4d9d809a01442e04d9b8fde023c04686d90db61d9c38e896c9b3307dc33e4c43809a014462185c09b2f1a344aa4cdb9a46336c4a44d9587d60c326c9c70d1021362e34e867c9a03160c3e04c43988636144b88d8b19da1aa441e868512c2255468089409b2315f45ff4d8f8a5617142b985509b1b0f74035804d07d60f944a4894d05ce0e7409b80a50acd362e6218d77811e02346bb4d8999a219826c3cabf04c936063cb87b698871c344ae8c430e3e1c744bc89691b0225826c2c6fd011e023441c8d838d4e1db26c0c5c90f4e35f63ef880e98871bf4386895d011e02344b687e318861a6c392876d12f220e44b889610f3e35ee2e4880e98871bf4047808d00da01bc4b4873d105e1db44b086850d4e1aa44b8895512821e842be8c43128935be1f288109ad3182c31a4d358666311c4a2485f90be01a25d9c685176532be38687251a6a32ba664c48d0aad31ce34d865097671dac3468c1e8f7f15bc4ae808b0112013402889610b8214dc6b48bb30216162c199895512e21efc6b789788f7f162c4b8858712b21f7c2b785c50f46203c3868ced0d0a1efa5d9c96118de24f45d989710b0a25544ac852b0b8a35ec63989790f5215bc624896898e720e42e2852b0ade023c0468ceb0d421c743e6876d0dfa259466486a1197625044a286970f3a31ca6bdc58512b225542b7882d10461c9466c89689ae71bf45634ccb811e02343428cca97672ecc4bc8c6f0f6615bc4aa8d730b192ece49e856f176535a60608d6912f235f46bd4d7f8a5615526bec5c90ade161c6be4d7b9ad225e42e480c10ade35ec6bec9590a561ea42aa4d7b8ade16144bc8971127a2ece5d989449af31c3c4074d778dfa1da26bac3f1102535a62b78c6f1ad216144aa89711ae735b46b74d718f2a18d26b7cb1b0f8135b66918c9d129235ac4a84b1b8d0a1a3458d89689ad301ac47c89590a5617146b48d6d0f461eb44b889690b1620b407588271046029c18e87910cd21f326b6c959018215bc2aa4d6b9062300a6b4c9590b8a14ac060856f12921ec42aa4d5b9ab6209a6b3c7b11acb14ac2e285549aab35544b44d2d92c225d46ad8415129210144a8881d18de2b6c4b887a5068234b26b1ccf70f75358600981331959356e4198d5a9abf0ef43cd87f89ab731bc4b8882f106e25d46ad8d5d8e3e20aa6adc79312a216944b687d7188a25126acc4d115620e642d14d5788f619be328866f08d5355630c89649aa71f5c3f94d518b4a2d4a6a7c0c10ab135362958aba9a931f643f94d418fb2))) (q (q (ReplayFast.packedGroup 6 0x2f8a583c57317e911d601d8b0c81a300bc06840d3805e034a15fc085057d0af63108b06831f021415e40b58106063a00ec01d0169073600f81cc81ab00bc06a40cf805e033a0f8c03103e107be01881ee8043008423a4b098c4a2c22292c0870a49148e04385229d2f1f5454b4b038fae2c0a723c2791c8d13be04784ee9a2f162468b4b978d362e5a5d0c03b174133164178cc499771a9465d4c35806e30d224cc03b0931127601d849c893f00ec24f449b8076126a021c035008514a60478528817f009405f42d5811a0b520cdc08b0335010601a8040832f022c0cb4af580762bd2074c03701d103ae01b80ea81df00dc07740ed806e03b2106c0390419081e01c820681e300dc07841dd804e07720ccc08b0331082e01c820a841f00e410742098072082223fc02908fd076e01381da83b3009c0ec41d7804e075a71ac08b1c69374e2728dd29d2b0b9c7134e93831a0d2c2174e9180ba0f6a747c4cf0b313a3626786d49d171eac744c3dd10213a1e24b86829d0b12342ec852b195d3a0e376880495530f2455484589d03065422c4e7f8a32142c3b54e7d8eca14343b64e7b899e188439886ce9cf31f545824e778faa204273ac5d9101d39ce0ef8e429ce30db47174e6f8b022ec272ec1d50ca521760a3845290a31f54730871300d2217445488511cba1b8c370804a9cdb1e3c33e4e6b82f60e72554c8051552201a734c6ef0de2017a733c25b0735216e42d80689ccb09f41334d0f891a343a731c51d0c0539862d78e5f87861fca72ec7f10fde0f0c1e085ad00950a6e14e829b0615396e1fc8e598baa204a72bc0b307860bea72ac1ab0735215e025889910ad394e2ec8e518a561542721c2d90f6203247214e3386da38ca727c6ab0fa139363ea87f0911b22340344847908e000a424c04b1092221a5d3cba70735224645288909c9702b417d4e4987922012723c1ab03b539160d981b10735390e19c830e9c831f6471fc5a70fdd38f61d287f09c770aa41d14e3984c60e6a71bc5e3105538d60b78147032d2fae2bb8bea9c6720fc718c6ad0f9938be35587cc9c5b1ab43e84e2b899a11aa714c3a30736052c561454f8a9e0c3a5cec7011739389e0fe83289c4b0f944e84e239c461eac3d88a309c4727543d489e49c43273c3d889ea9c3f1e8c3d289d49c3b29743d48a289c37080c1984e198b6a201c70bc59d0b320a240a58aff00bd38563ba876f1c25108e0be81811621108621180770841177e1fc85df1025384e06485790aad384624c85090a2e1d9a707c41315e9383615682669c1716fc2de805e8893112421c83289c13016c02e83d29c0f06042124e058812036c1954e038c1e1e32700c9f5075a28226ffc0290ca913be27785289bfb183c3304dfb85c20f7c1854df9894612842fe4df7837a087a6fac1d10ca537be1708deb8f5e2b225bfc03f09652bde3538d38950b00e45bf44379bde20cc5428585086e37cc6f58af69be71cb46f8c417104937be2f58aee9bdb0b24396876a886f20cc21b8a85187a378e01280290a8510de4198a85086e1cac3968deb00fa17b4413817d162120063538658886f20cc69c8833150a209441185eb0bda10dc6f18801083601f46f5c03700762cfa400c41f054a1da44008dcd1bcd37a616d82d9139d379e2c285409bc71d4c29484ed100510de20683cf07a210dc03e88af1722017c40184ed0ed12a16419854915662a145604af780fa2bdc6f14de5883a378e2f688269bc324c403e4ddf82fa15b26eec013002a36a26edc52b0f193766304860b14ad375e0a585a09bab072431a485b914e216a6e9c46109a9373601281551721371624685c5195d351e01280290a8934e62c287ca98c7318c3df897112ca1e545598d4712e1318e4b48d3912f236cc4b287bf12e231bc047808d00da01ac342869512821c94631876b1056188441b867d03fa371269ccd3912c1366e3ca87b69a7336cc3df897112d225943ca8ab30f4616942b987b712ea1f544b887950d0a366a69ac069019e218445088709a570b6c17c4d1b906234d268cc4150661330e1ca8134995f1eb42a84aaf83ce19923dfc7bf0b6a25844ba8ab3198625a43d68c6f0b4a2abc2b7858b127a255465786850f921f0c35389650f3231545e289790b9e34ac68c4caf92ea32bc4bc85cf1a36023c046876d1a7237343cc8964995f20cc56d88270f9a0f7419987ad195e1a444a08367129225146e7c2d915b92abe3df896119862acc63785a5155e1a9c6e789791ba320cc3e54dcf8b4a31bc3df8ab31986258455786a712d225d43d6808f011a37343b3870d1b4d37363d686eb12da1c3c6d34aaf92ea259467689690c12255424687ad155e197a6e4c7d71b91369e3ea8c8899ff1f543f74ced92d21a244aa4aaf92d21c3456d89790e1e25b42e787d512ca1e64036804f116a23e45578d2719d92abe047808d116a23e40288aaf0c4e11fc2a180b9014224f42d186c119fe1da266ac46d0c65330e3508cc30c421efc5598c6f0f223354310854911f201bc24c8d5b8e3a19ea66ac62109a2168c6d38399160d2e5e047808d0e3a2e5a661c6a119aa25b45598d5b12ea1f5c3e58961106625e42e787a9107e25445b18bc119860f944a486191b5f25346b1c2e70f21356e41c87ca99ab2acc6d989751ab61a744b2879919a9356e2b78ab30b4a) (ReplayFast.packedGroup 6 0x13ee2958f3f09f63d227afc58b1ebb0da43e744fb9e7e13ec4e689cb16c6251446083f107ca26d44dc83631e7a1f344e38f5b901e1c3c35089c49eb3329c4dc411d823a2ab227dc52b1e7e0b6c27d89b313621e3445e89410c1626b479e8ca7133d13ee79f84fb05b614ac3c68f5916c629a27acc60b16c63d527abc58b1e6d13ee16d852b1e7e1e3430484fb14d2296c72383f1141a278c1b18f518d421f327a5c8f312f2298c79e8a0e91470fc47738f5113bd13ee30586090a563cfc2a8855502ce3d3c7a585fd09f6228c7aac8f312f2298c79e8f539c8e283a451c03307e6228c4074f4b8a56154479f8f4a9ea323144a48f3c9e9f021c04186029e971694240860b1e96298c7a6c6ed10053d2e30486071c8e203c3868f4b11c625a46ec8f3d140d3d2e350867a9e93292446d8961134e270472382db14063cf4522860b0f193d1e3508a429e7b3cf42df85bd15462cbc4024f459482289c2e28a349e872574007800b001a22627a0c3690f993cfe3f087e7147d3cf6401880707a22a8a79dc86f10bd3ce617482089e6f0dbc3e74f359dae2762799c0b5109621e2798c9bf0b8a26f2797c3a51a553cb67968357069a2662796c99f06a226e2795cf2b068a0d444da4f2b93320cec4cd4f2986a21eea793cf271c49391e1d38e469e4f1f843ef89ec9e4b1f847124edd9dba3c9451985d914493c962e485cf14453b765258a310b8a28fa712ce251db93c8e12a86d29e43150c22f85689e3f291c2d38a3a9e3b17ac2f6800e9e370f7c1d6842c9e33098c7144a6d8f761ee45368695134e15cc4d14f1781921562777ceef132d3c564ef86db13b53c4e4d3857d13413c463db879f0f4a2792787c17b026d3c3652585a7147d3c2e52a869513653c260ba81969e0f2e7402f847d0cad3c1615682b103753c0e10086829e03098c73486d09dff39a43674efd80f6144477dc6d717d6099277cc7db0fae27d277bce1f0f6d3bd628a851108d53bce03880750be13bc601d80370ad13bbe4c08ed712fd3bb62bc8aba9dd71f643eb8a389917183c3d38c8a9dd33b747128ed70f4e2772773c3e507e22742712c8131dae3892770cee11dcb298c36d8a549dc705ec09a4ee194c63b6452a4edf989a25921ebcdd907ad3b764f38bbb139d3b6e47c88a51db3182c3194dff804e37fa76bc7ab1ae931d652a89b314ba279430487af18e917ce03b85f68bdf17cc03c85ee9dab01d403885f69da71d143a886ce9da31f6c3ea89fa9d9f189c3c84ecd82fe03aa759ceb31d973b2c2be858313153b2e50a858113093ace52389930afe2872756ceb31d593b260bf80f09d8f188c33d40438112010a762cec513360cfc4bd4ec586aa0cf44bf4ec3800a001c1784ec19482169c51a4eb9931203244eb4eb39d6628942bd898a926b3adc49a8eb90fdd3afe75e85c10a793af62a181570a793a6e63785b31d353aee072832a9d731fc41d989c10b4e26fa75bc7d90fb627b275ac2770da13ace2b98581130d3ac64828573002d3abe44c85a712093ab65238a2d0aea264a755c9c1137a15cc4e44ea985e200dc01c832e9d4f00ec01c86829d4b195c554c1ab15513a8e4be836913693a8630d86d10ca606dc5544e9f83922c5a74ec9db06d2263274dc5910b6e2fac02f4e9989a213242c88d4188fe14f249ac9351a8227b2723c2db1c1f0d246714c2593a60ba417588f6984713442354beb8d9e09f436b4b738f5e24e25b2c18d06aa10ca554c27903ad24e617083df067a2b2249ac9ef0b4e27b2498c575157524b60e38b12925320f455449258f422faa490c623184924763118c2292331e9c5b949158f26383a00bc8d3002d2446466891092132314484490d91de2432482c8db12092406475890091fb23cc47e48f991ce23e247bc8cf11ed22ae46088aa915322e445448a791c6229a452c8df1149228645e88a09137232444d489991ae226245ac3ff16c901f645a807c911f22d444748819166220201ac023006900ae456802a90fb006443e48af804e391a021c02300850106011804080fb22bc03e400f801e01f2006c00d00f9002e005807c802f246400b49119222005a484c909002d243649a8016920b248400b49019262005a47ec939002d23e6496801691ef245400b48ab920a005a454c8fd002d229e4948016914b249400b48a19202005a44dc90d002d226648e8016911f23e400b488191ee005a039c073002d01c60388016807700ec00b40398072005a01ac035002d00ae015801690fb22ac00b407580ea005a01bc037002d012e447804a80d32264034485591422152425c8a11095000e452800290df22944374869914a21a2433c8a91135218e454886690c3229c4404859914e21f2034c86300d12156430806880972164025485390a6012a425c8550095000e4258002961718a45854cb38f5e32ca6abc6231aad19be311866e984b003c6124c23801e308a571c02f15c5384601d8e1099f702a467d4d8d801e3632613c03b184d305e41e8c1695f71f5c57d4e578f36395a72dc7ab1cb5177e3d585de9c371e6c7304e138f62384a6d3c7a91b4d30760468c1c97a71f845e94b5d882a2d725b9c60f16e5383e3cf87b89c0b00ec7074cf985d2386a665c3611c0931463cd8c50988f1a2c67c4c2d905e332a602c83718092fd63128c2c97c70ccc6234b0d8676)) (q (ReplayFast.packedGroup 6 0x391c7ba8da58b0a2dea451ce471dae228c5328a0d13c6161459048a39c8e3d8c72381c90b0a378c3e783331026203c5cc83f507e6228c6d283631ec23de4504894f121e00fc376885b0446200c4428e0b04da0afa7cdcf531eaa3cfc4d88941117a26944d685c91e7a2ee44cf4f539eaa340c1248f3f1ea626a44d28f9b0d0a34e44d7869313413e6e2e48f9b135e16146bc8b7b13553e6e7898bae9f2b3cac3dc4f539eaa340c1248f3f1ea628f452985c91f2a1a1434a8f979a7229927cace47141a3db45328f498b0a1f3c1b18f489ea73e547a985c30b9228d451d860b0b0a34e42b286850902327c5bd8a369ea73e5479f8f531e7e391c407870f03923e5a7ccc967124e2ada7cbcf991e7e203c38682db05fa02b47cb85851bce378c2a185bf0b7a1efc705847f08be3c842b2817f0bea142c5bd8b910ed20b445034f9986662d047cbc8eb12e230fc5054f959eda1a547c9c699142d3d566818f5504913e160c680f89eab273453489b314aa3e145338f550b0a1f2c34287cf0666072416d860b0c7211b457685429f0b26cc7858f6d86a21ee2681cf6d1a06269c4e08a4706a23e1450a4f918b0e35de06f85669a0735dc7b68f910b9226944df8a3b06a2340c5094f919eda299c4e689b306a2340c5104f8f816a18127c6c1e503c62a426bbcf6d1aee299c4e689b31f170d445108f858d321ee27c0c5870a793df60de8a9c9aef3db41248f3f1aee29244d38a4713820d447be8b9b14853df65ef896110260f947c28a029aef3db41248d771362299450f8f718afa1a643db4d779e7e3df47b88813101e0f94386870f0dfa35dc3b187651f160b447c68dff1f013dc67b88f7c8a4314842fe4f718d0a3cfc409880f07ca1c3c7b88cd31ef13e3630d88e7187d3e2e4668eef14113df679f8bb91ef93e1630c8dff0dfa2f943288c2f08fa1db459782d11c16202a7becf7d1e7e203c3868f850c3219ec24b8c2f1f0d3e2632a8651050e075a7c3c6fd0ec530be61785289f0b238c4b48c3f140d3e067058c2f1f013df679f8bb91efa3cfc7b8857d0d3628627b1cf6314153e06597880a9eff037c1954f7d8d0a3cfc3db8f709edb2bdc1244eef8de63bbc70588029eb3079c6454f2793ca2dcc5074eef8e12186c402828504f6195c36886d508f6144c6144ca78d4e0c02624c8131dae0f944f18301141929d628e85fc89f7204c76b83e5136a0c044dc429f90263b5c1f289d90602280a124c4fb1dba3cfc53a8249149228bc53486a71e920c046538a0c84933b7479f8eef149626cc5188a3f139a09242b88a2084930b6c295897911e631241248a5d053e380c531429f8c361bcc3298803100a0a1470542498a560b6c6248f27141e0d244bb893711e218643e5858b132e28840c6803f1eb2298c3c680f90aa2185430b80c701861204244884717e619fc547870d03be0f8415c8249053d3d663798f7d0ca13c9e18089e50a563d5c55d899698931a7452e8c4914413bbe76e8f3f1dde27044df89bd1e4e15c44dd4f278a563d6479383011dae26d2793c69d138a33644dd4eef9dba3cfc7778f271772280a79ac6a70ca53c9e4b088db1e7a29146bc8a430d3a0c0479a4eef9dba3cfc7778f6d0ade15d479f8ca71e4d3da61b787d29ddf3b7479f8f6d1e7e3da47778ca714013bbe4ae88d71ddd3dee1f8830c9ed3329c7b486071ef63e047bf4f838a2e12627c0c52b0aa212045ee8bf29eff3da4307860711c625a450386fd0d4e194423e87cb165e14d44054f7b8a561bf435386511ef62dec7bec53510053dee7ba8c491ef327f450d88cf12aa3cf27bac8e312d2281c79e8a5697e7186434e867a94eb13ec53a8a49139629945178bf3136129d653a89c91d563dd479687ba9eeb23044a28c3e9edf1a645d74a7594ea299c52589b314622fce1a88bf294eb3b7479f8a751edb25644698813101e0f9438689ff1e7a28ac3878f6f145129d676e8f3f1eea29d445e89410c0e204c40783e50e1a267c79e89ad0c1e26ac34d86fd1ed929d676e8a749eef11ec2354f7585b63cfc53a8ddb134929d679f881307ca3dc41a88a750f753dce30c86509ee3203c3868a0b1ec61c3c52c8f6f8dfa1a6c30c8f6d8ca21d8c33d847d14db142429444fb9dba3cfc27d8a53138629545368f5394a231fe46f896510263b5c40783e513b628141b18f3d0f9a293c38786a1149929b67a989a889f713ec53689cb14ca3d4c4d84a6d94da28b44d18f53137929b6536899913923aac63f4a6d9e7e29b47b489a51ea628ea7b5c3f507e62ada7b4c2db1bb53d9e3c7832a9ecb3cf47238a0094db182c7b28941117a26bc4d68f3d1e5a29b27b2ce471eca3d4c5054f658c163d4c7b1c8eb12e23cf452f4f5386a229b227dcedd1e7e13ec4698a31145e268c4ac89bd1c8e27fc79e8a2b1dae203c4ea870f06c63d4451444fb9e7e13ec51f88d7134a25744df8a3d1c8e2804777cf3d1dde28e2424c849057d3bbe76b880f13ae1c3c1b18f51146d13ee79f84fb0ade3bbc52489cb136229a42ba8e471ec23d2676b89e29ddf15bc7a489c10aea25f47ae8eef13993d262b78f3f1e9215d47a989b310263bbc1f28f609ea73d8c7a98f57132d3d8e7238f279ec23bbe79f837d1e4e3d5c7774f618f9e0d8c1b489829e93292c46d8961134e391c5018f3d148a203c3878b7b1485) (ReplayFast.packedGroup 6 0x3f6a436c6d91c36266c4bd887711fe22f445d8941127e1c3442889ad1fb2268c2818ab50dce26a430d86d11552194c34d89ab124a2682281c86d151e140c067c5590aa2026c06748778b86173c7c889a290c716045af48619e262d7a10bc37d04923b444308333042e2ef41f8834f0666218c7738f5712fd218e1f28c8d1ec21f342c58fcb130a173c45b893b07ca0fcc1fa83b318a2386c3f885ad10c62ad443b48638dce1a9c4c644ff956a13fc547421784920df47688861069e0d441998863042d3f0e3878a5890c715bc1f889e1132623ac1ee8c510b4a3f6c51682ff8ae2287210bc24906fa3b4443081c586fa3b441a8834f07e227844c98fd707ca0fcc1fa82db0766314470d85a50b5a0d3c1a8896f125e23a410b8a1d10ee218c55a8fc3038a0bfa43bc877151e02d410cc51f0c05085e1a8896f125e23a42a080ad0a7a287417f846d0432071410b8ab5096e147c5474fdb81be0cac5fe832f05d20bac29e845f00713f667c880df0bca1784195832f0f1e0ba436882a91e913f5e2e185cf1f2228b2430c48310c215bc7eac2db07663f4e17d8fd1815a3f3e2a08fcd8b4a31427e2c0ad1bcd21861f283f110c2253c4a383630f9e21ae2c289570b9e3d3a430c3e507e20f742c7886b049e00bc0168031121e241c07c8363030a115c3e682b70d0a0882127c3b305b6395c1d78d2b16560fcc1fa8c510b5a02541c18b2b1cae16b4427885b0ba621840df8fc5049d21ae2c7886a9f9716142c5898689ff174c53584ff0b5a3ccc301486b876634ac0df82db05f60ebc59583f307ea314470d87f10b5a0254427884b10c221ac00e80990f1a0e0c35ac6b5049d3f2626485289f8f138c2944c8d921e3d5c47d448385b60ecc6288e1b0b4a16b417d80ad191a120a7e2c851101d120e7e082db16560ebc425886b07660bec0568ab507e60fd45af892f151e174c2a0854508da287428f8fc3015e00fc7dd848309613f0e00e89930132024c2c3855514593f064b78b5f1f7f15f44a94fbd8ae62d5a7ddcd2b075e06fc5564fb988f614f204ac2db075e0bec425809510e6047a14bc81105b60ecc14b837e9f6f0d4452389a7122a1a6450a4f658b1235da5dcce9f14812bfe281855094d7174c7b2424986fa092453589cd118225144e587e10b6a385c2e18bb90b6a200c4038aff1c2d3ed65b189bc9f67201c4028709159d3ec60f389b494d709241be8a6b149225846eb4faf8c32186c5218fad8e1e29127d5c3e51f3d3ea630d86529f4f06c41324fa593c63e8e1868813167b030459e4fa1818215527cfc3a71d253e7650783df13c93d762c48f5c9f370ba417588fc9e773cec5054f979ef2080c2b685e11e913de610184971e913dd6040808504453cee4b888eb182d0a6e186829b1e7603427b2c4ff0bf93d8e4a4893d1a2e25627adc1850bfd3d2e3538a04875f0ebc0e28d2a989318a412c86d098230e9c0c4842e94d7092453587e10fca26cc5348a630b6a201c4018f4b074a1bcc1a48f5314a929ae1248c4914d630427a4c00f001600e2608c9b114ca0d446084e198c321bac70c4f3f8c32386634d865298231ee434c8a1e94d70df453588f312f226cc53385b506a2201c4018e17074a0a247a98a5518221bcc7ad83d294d716d46a38f3f14d60d441a48971182e282a535cf3f0b6a201c4018289074a351c1be8f490b8638642ce859900a201bc5358f530a8a25943798dd29e933cfc2da8807074a200c1be881307ca3d247a986fd0b6a351c4b28c169ea707246954f498b6a201c401828914160f4c0aa8bcd0a812bfe1e88b2f15fe13cc2d08f530a893cfe2da8d471282385c2e1881307ca305c4cf4f2f85f61eec0568c8d8ade1502624c249191a26c45348c490b86173c51785851a722c440608f2f0d4e294a797c7cf1e7e0b6c7238a0d06c63dec4f14c499e5e31245294f3f866e0d2479f4c498d4e3122797c9b11c8e3cbc19b8f3f869e278c4ca858b1ec13cbe4d88e47141a3cfc5178bd313c63d5c4ca8363143e00fc624868516c60f740e48f2f08a20adc1114f3f9c8e3d22646c37d191a25e46eb4e17900e385c4014c8d85b60df42da88071bae3cfc6464dd78b6a201c40182891a8e38646eb86f30e0e017c7adc14b02aa16842a28f558a22374a646c5b5100e200c144837d009a25641e98c8d16c5375e2da880710060a246a38e191bae055402f8aff0b423d4e0508ee29baf0a242da8d470a8a13cc23f805f08c2375a79fc3a50b0a379c3e780ad06660bea79bc6991375340e5018b7313b10a7e353829e92bb0bac3c848d78ad2159c24a84910bea01dc10448a38b123cda124c2491e7e340c4518a49134e29044e0895d11ae291a4aec9a712c2236c2c287cf1a7225745228f3d1c8e280a4aec33305b6292c4ae8a0306c6276476b83f1061a3d1e2e180c11621257652583e510221c3c7a348a39a06092479f8f551146270c4608945139626fc2e4895d138e3cf45dccbb9137125764cc895d13921a543db8c7f8afa26ea299c533000525762e48f5b1a71228e7aa8d0304923cfc7a98f9b1146235c529896511be28d452785c91e7a2ee450248d786a22f2a451cf3f1146294c51a8a510b9231fa451c8d71c8e228c34286971ef23e5a46bc5c911ae257451e8f651471228e79f8e4711463d8c5328f499e9228327b1ce471ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x316662c857d143e15f42b785c90b860b6c1be8ea9134a32347504ea98b860d4450982db06fa3a862da8d470a7a15042ce8599015a0524050813508c2139417d807900d60e9426a8aa3101131667948c8d0f7524d64e889831f2227fa496c81307ca20f450148d787e223466bb89d8917f20f44cf48638de620222edc3a70701140e379865687630b6c1d88c5889f73e7c09f429f81be0cac1978cf905d608147548f97092a2cea124ca65027f20f4505406786fa09247688067139a04fc14f89c1137e17242d3837d1dae204c27d89b507ea0fcc1f289b9194e270c49a87f30bb60edc431429f933227044df85c910260f941f983f51392169c1be89350fe609d41db8f37053e0d6c48a429f9286240c45f89c10a060a7a2fcc3f507e62a3a27fc51f091212d209fc06704920df476889cd027e250c48188bf138213fc2d285ad0b5e17e476b881309f626d41ee83f507e60f947af89b906c6329c3e789c30b0a23443f888639286240c45f86e710c523461d283b508a62ad471a8a8f0b3a13e40ba85f68bf316942e185cf0bf617e44de85851622379c3e780c1015a0ccc07f80f512f922ee373892c912f0b847bd489187ca1ad227fc943120622fc3f987ef16a60ed41db89b909fe3b5c40984fb136a0fd41f985db10c72ad454786a11732271227fcb53137227042e784ff137a2eb42c28b21136904fe03389c904920df476889cd1382266409f835b10c5140e4e48c7f138104fe4be89c91286240c45f88c1138204fc2d285ad0b5e224476b8813101e26d41ee83f507e60f9438689b906c22ef475589bd0a062ad41da87f10db21b9c37189c3138e186c3688aa90ca61a6c4dd8925138922462e185cf0bf226f47c88f2b0f7504fe4be89c91286240c4a288bf118227043f987ef16a60e941da83b71372224476b8813136a0f741fa83f306c20a7c75580df027e0ba4195489192fa170c2e789bd1f223cac43acc7f0f7513fe3f987ef076a0edc27f46b5875a33d2317c9450016003c00688aa89ff27042e789bd0ba6175436c8943120622fc38684ff151e2ad437286e11386271c353861b1d421e4227fc70d0e321c544e289c70c421a8427f45db8dca329c4e144ff8d9e1d8c5f28fc8853f29ac42d84ff10ea137c7c7413f81be0d842298451065e064c1518f970411019e1248067027e3c34628424f8ae628c209fc0670492093c09f834f06a20cdc14f89d9148e3d7c4c5429f827e0d3c19b806704920a7c04a89d71ebe262214fc13f06a20924033829e88bb037c197832b05d20bac46b8ea8853f3c7c628413f80ce092409f824f934e085e04a89a4827f019c124813f042e093c16d83b305f602b41be8ed118a216946f38edd1025093e14b8a46842f0df476883f107ca2764501821706c61f3c2c28edd053e2ee210bc3b31a5606f41d78a471ea6290451983f307ea257c46c891f06fa24d462886d909c216ac55a8a8f0bb624544078685037f3ebc329413f80ce0df41248ed1027e02544ad891b11aa22ea0b2c57d142500864298891004104fe09f809507e2246c4ad89d71ebe093c4c4413f812a0a5c51d40958b4e3142033c13f1366019c19b8351069e27945338f5f132d019e09f89b31496163c1248165052e299c1d982db05f602b41be8ed11c3625dc49b88f118a21fc42d285ad1bce1504518858b132e02bc7dd852d075e215c4418d2b037e0b6c1c0837f012a019c10b4165827e292c12489b3052e299c2c783b306fa3b446288e1b0fe216b40b240218b622a3c28f84890962154425a862f08ba0082258c51f091212c22d8c16b0b9a2a3a14ac6090d1618e20b2c5a512ee24dc47882db1a560ebc17d81bf10ae02b44418de70a8228c42c58997015e3eec29682950706059404a4295852a085e35a878c827f163c1be82491da2085c4d38897027e0d441a4834f148e2344501413f92be236416d83b318a21fc427083af0b6204fc1c0489787ca280c44b8351069e291c468cf571315225e1f28a0312be236414b8a471eae262c16d83b318a21fc427083af1cae16c62d8884b112d0a5e1d982db18a21694797421784920df47688217052e23447e088129fb3003c0058fd7801a22827e0c3330b9e268c6468b41135d3236795835310ee25ea468c8130b9e268c16d83b318a216942fc87bb135e392c6f3429786fa3b4414b8333066e0d441a788d110252db64b888eb1f222ef42f285e1080e3782595c00d120123462e788731f961f3a439c9e11fae264a14bc58f1c362c34000c81305b6173c0008b2b052e251c4ab85851f450a5e70d82db052e00bc1868906800331442fd85f90b9e170c46880010102255c7c88b111276047e06080f8800331442ea83b3075e16b470d82db052e212c0008873023e0e02586cb6d1f82204c6288c8d0bf223a458688c296db3f044098c510b86173c2fc85fb191a23465b688d11f2222da646cc510bf20a5c3dd892e9177386c40982978ba6175462885ad075e2ad414b8a8e842f0df41248ed107ea0fc41f983e5042e266c4cf8c8d135e0d8c18087cf0b0a268c70d88ff127e3f6445d8a8e8a4316b429048bb917624fc1d98c510fe216b47ed8ab49fb3173c7ec880e9fb71b9c35389a89fb31c5c35089aa991b218419983531e260fc41f983f507ba21b64cd897b10ee0ecc62887f10b5a21b44074bbd8b0e) (ReplayFast.packedGroup 6 0x135403e902b82f2168a813c78f0052009c813502986c6175a813c6a70ca940961de87f8a047336445350218a22168280fc0250046064c06d810aa03b16146f1501b867e40663d88adc9ad305d40cc46f7839635a237ac6f70dea017a80bc05b00b21c2a809c7ad202540562468e12979f2014401865302b22f3a809c48d20231a44331500f87960f34705805f09e6200a806cdd70b6a201c40183cb079a13cc02f500b82561682804c3bd05f10a4e0648996849b0e7413d83a283470a4c0d1824ca00f1e641de83490392401631a90038f120be2800c41507353ffe4b0800d001624126adc6211ab53ff63cc83c10dce1fc27fdc5eb0e7220aa7fcc83511453fde0bb80e89feb188c31288f89fe705ac5474ff1861a0a6418744858a5a12142ab4fef83fa0d9c11f4fed815e0b7c17d4feb877a0d2c3cc82f705f202cc057878905ba18d431c86e50dce11bc5564fe9907e329a77dc78f1df53f9e006800f006d3f9638e867c9fc715a428a8ba09fc311f46394fdf810e020425b8952926b11b449a4fdd813e02fa7edce4b0a813f5616887689fa70d447e8c69912293f3e22f847e9f93119428784989f8300b40188d1d12452d363838b4c993f183c64f4fbd8446087c14782be9ee30d441a48a0a80cf0df40338297139a27043098f71107e26e47de85c30b92173c4df89bd16a616942c28de7162214f42b2809f0906037405e80ff026a3edc2cd850f17413ef641f8f8e9f6f1a843e84faf86aa22421dbc5af076e1fca7b8c2971ee13cde79b89989ee327244e089991ee226ea7d2c221043e09bc15f4613852e019c4e588390c253e3e5b689b890eb0d540c684308c270a5c43a89ca83c7184c0f186609f1714f47a5c4611e5f139423f4e579e5a1ee243ac2971392019c43a883d1e5921d614b89c910ea270268ac4fb0a890ec61f28cf4852f019c09f89b31a2a0a5c53383b1069220fc50743b19cae26cc14b8a6712ee24dc4788a4b1e5e283c7ea858b1816265c2e885cd076216b462843b187622a3c1f08f9e9e5f0a5c41f8a669caf0ecc16d82fb015a3cbc4d9829714ce0ecc16d82fb144225dc49b88f114963f442c58c0b132e395c0578c510b5a0ebc7dd4f2f8ade3f3a14bc351052d345609f806714d220e468a4ea1891a156268ac13f13663e2c5334aed8afa28821d7c485075d05160c581450bfd24d6056854481a3024c0684877837a2bb2430c5870a8106fe2da8540827f019c09f8001134e20e4524883f14061f841f2881106920ecc3f886d91c8e2c5c52081bd0d4e06fa010c46d096500060008861027e1f8416d8067004220fc4cf881316c6170c4d18b11018221e44bd887713360cd4186487986961ad21f9c4e50b41008609f800100ce0f9441f899e8003218409f87e100ce21e401085c30b92173c1f98d1500020d2419b89349a2b17243f0834f00010fce1f28ee7140227fc7c88ea080431f8401088130fc20fd41f983e51dce232c4a7890f1306162c1b487d10d4e1a845028d15140d00863f08813069e1f84797880f07ca1f8470d8f4b0fa215bc2c289ff004227f21d7c52d0aa100861f2890f129e232c62885ad0fc20ecc3f8803f07e60fd41a78e1b075e0ec40104f4b87ca243c4a788cb0d423d2c5038c470dce1c5c3728f6a9e5f0ecc16d87c71fa53aa67c889569d433f342414d159732216c1d98c511c361fc42d686e7109d32362c28bb18d3a1f42430c13f0fc20b6c0338861136220ec4cf83e51762170c2e789a31f3e25ec2c48f6513360cd47d14bb190762db44cf4861827e1f8416d8067107220fc50683e506923e7c4ca8b6d0b9e28bc43085891f492db61f28be8961b037c2c48d1491df0bac174891091af181c3c64879827e20fc03343b1869e0ec41d78ab490db019c41c813e90c3170c2e78f65145d120e6f384fb0b39085e6f385f6838b21e42cc413f842e04fc52381c510c10bfe3758650838b04fc6288217135e04fc03387e91082120c19b8a47069e27844c983330b4a2db451682ff042e04fc4d78483066e0d3c52387e110e607144094483948e120c4d74861812a28ea10bc13f042e3edc4d3421790c20d4409f821706a232341a9833b1e560ccc62887e110260fcc1fa83dd12f622f42d28bbd134615cc4364861827e218409f84838fc2386c3f0848316190a7e34d86190dfa194a124ca5f0c16294209fc2db027e29244d38a4706a209242e1829f131623bc76e8f910b0e276446b8567125b030418648ef9316170c4d3835114920b6c1be8ea1134e29dc794485585d211763148790853f03cc5238eb3176109263f0892d00cd04fe3f08067027e204c1f282490fc204fc76b806710aa26c442089e31cde26541b0829f1f223aa4517429f932a1f8476b89e3136223bc40983dd06fa11744ca87e11dae278c4ba88ef101e1c3440983dd06fa3aa451780df177a0a7c19585b70b22296c3c78eff0e1e2982754c3511f7922fe0bd80aa90ab1f8409f881307ca019c42a88be88bb11742f7487982f6168222ec58708b92156033813f1d5102d605a885510f13aa63f0881307ca3ca42be8ea889bb180c26e85fe98b3081434144fb8292028405f413f85b6019c1be8c59135e299409f84fb1e5d3dee0a485449e5f172451d85cf145a170c4398993066e3a862c38ea0827f0f9409f4eab907a2742754c83d13f9)) (q (ReplayFast.packedGroup 6 0x103c03e88c1000a002400385e7113217ac469852b0f62145446487db05c21e6c835905d11f2235c77e505d85c21e3418586070c1e077c34188e2a0b720dc8178824a06f40bc418882520de001481790371d922314838905d11d6001c00488ab067222e4831883120b622f45a583330046009c206820f087e08e2838c8c5205e41bc0028009000e41cc8388900a0e7001c002800911560b6481b88d3106220941ee90191eae22e281bc831206d41c6462906f205e001c002800911561e5c3d282d91062015c3c888250c0e1014206840f119201f42f585e711a622643f38ddaa0df40bc832506b86660cec19b88eb1c6222f2832c837104541860668554a05f23040048007000a40c4207902f002e17b4830502f8012001c00288c5206240bc832890100ee008c013906b0d0a1c94453820f0d1e22f4169823ca0db3064471506b800e002400290651202152475890698f2e0cec3d287bca0cf17a42cc5065881e00240038005106a209c2e185ed02fe05d446d88d320c624c44545063804a008c1b7810aa05f40c4817840f20c320dc413502f8012001c00285e90bda40ba82fc57d11b5417619d88c0a0b70cdc4605059880a209a817c8990a56234a761c7e70f1930461f18c1087eb1f841fa8e589bff10c40a0842c9b030e341324cc383f2101c19740578012001c0028057120240bc6618dff1b02243441e88cd20a63b0c3dd504b92120f94173889a9d870024003800500ae24041a688c09b031fa47618dff198640bc0048007000a015c480884120a636043db83332095415e13086d09a8f16946a34ec3998620dc4668005000e00246ff902f00ae24044558eaf869a2f346f14dff99860024003800500ae24043bc879f0f421e8c47988e3002e20bc41b8725121a23344558dff1056178c7578d209bff0014004800700ae24043d180170f42238c3d289090f3e23cc40f841b083a0c8c2b6849700f9330e0048007000a015c4808cc31d8637fc3cf87a511e6242418a88249bff330c199902f0012001c002805712021e3c3dc86851bfe237c82ac69311ed3b0e66183330012001c0028057120200a4012905511e61e7c7618d809adf1f846b7505599860ccc8178009000e001402b89010f1e00a40138725114e1e8482b865720a9415e0048005000e1c94453805712021e84817878f0e7e37fc82ac8df0d0e1ef4829c029004a3b0a817c009000e001402b89010f1e00a401387930f2a243446f86fd0cad3b0e2b785429b030024003800500ae24043c787bb0f821e543428dff11bd330e0038009000a22ac66188f31d862444825805712021e7c6f1856f1b013b0e0048007000a015c480879f1bc615bc8264cc3a0a63b0c8179053198623340028009000e015c48088ab0e56208c2f588db160e234a829c025000a00240038de30ade015c48088ab0f2e008c41288270e4a1cb439588db114e01f43d0817502fe042c4548353108a24448258b18a093008c0139048a0970024003800500ae24043c78023004e1a146ff88df0d2a412a828c7971795413e0c0817b073d40be03e8df3205d3b0e20c841d1d8541361a68b6690cb0d04432504b917a41261698242a08f126c2b650318e5a40c2822c67b208719fc39482069f471eac7d1504183ce1ebc330503f86e21f3a81cc079093540de41285ed0bd6103403e4057a03a015a816c3bd05f5408e1de8ce29a5f182431940578052009402b854290db045408881710331015e2b78d2f11e6234c46d8005000e002402b890d205a351c2da858b1132233c295886d20461f7c35087a9205a1e3c6a6cbdd0cf521b646980050012001c6a38057121a16d444c852b1a5e23cc45487a911b640b43c78023004e12746a682e7115623243508dff1fde237c3ce886c9a9b2aec4624d2f91a634bc17388c51a8e0014003800900ae243446d902d0b6a378c2c588990ade35344544d2f800a001c0048057121a20b481c88250e4a34ba813c78f062e1f2433f4d2f800a001c0048057121a234c81388db205a229c69785e9206d34be4698009000a001c6a38057121a409c4169039104a1464697503d87be406281cc8d31a8e0014003800900ae243481388db205a20840c08cc32072229c6978009000e00142f39036a07306043c7903900f6145420f903b86421a0a81cc78f001201f415784990d05409e555872511b640b40048007000a229c8139037913214ac6f1856f19b2233a818c72b00f940b60048007000a170c2e785c511e6409c44c4cc3880a102c76140579a8e236c469805300ae1fa42e08cc30b86173c4799027906640b2661c8d311b6351c2d2805300ae1fa42e08de300120014003858b1152409c467856f1986229c24690310f063362818c7ad20623c5c46250318012001c0029030a06b1a243048a95891a2a52818d029115634844664cc391a6330c479903120671c346d3503191a61e3c0298009000e001433e867b03be126403c85150a1e168c09a82e71156390c4624cc38f1e014c00480050e4a19ec24c80790bce143c4158cc30b45409e813856f0f861a8435688df0012001400388a70c12233c3d686850f320b5c450903111e61f543c6852d0a5e173c3ea8609091a2e643d688b3115a00642ac8663018e3e32818d02d0bce17a403e872d1be62094817c41b1d8540b6004805715b62f14413872d0e56) (ReplayFast.packedGroup 6 0xd7c6a3c9011142233634a87c0917b41543e0402580ae00a446f80010012001c002802506ce351a446c5e50acd009646d88bd11a61eb401488df0012001c00288a10d16378c466907111560724467848d111a24340128899214314ac2e28550911b002400280070002015c1b488a9115600a446f88b3115a00647f543fd911a0ff284ec5a51a4122f645e901d11d5425e3ce8e46a0e300a446f8009000e00146a34de38052237c02b80010012001c00283631a8f323c48048f381ce0cc22ebc3c301660bda02bc0530012001c00285d70d0a015c3e089009193114c3af844e852f14ac84e40578bae351c01488df0002015c0048007000a22ac3ce901d1bc6234c838909721422e2c19588c908160a5c3d488f2a143001c00280eb00ee1a8410450978002015c0028329065a102407545d79a8e425c2eb88ea852b00a446f81c90012001c00286370c720a5436c86070c16238c47c871d1ab619f424081df095e086c28e82b70ecd1836237860d0c71427e0ef823ea13b17642aa50998d0a1f026a3c8cd213242744798009000a001c6f188a9203a234c46d85cf031a351c2ff509d801200140039099203a234c45588cd11b64274486882d004a1f3444c852b0b8a233c66c86a111c54276000802911be00240038005077a351c6288c77113623e4419871f213710544124b558fbe2d5284cc009000a001c480909780a600a446f88cf203f1a4c3e048bd8052323c46f40538012001c002901f120222ac029834d1199014e0048007000a407c480802911be014c64788a680a70ccc0048007000a407c48088ab06a222f484b8353117200a446f87950002015c713840b00a5407e1998009000e0014455901f1bc7162c6f1501f91520d3c1a588bd20e22442029c8f300020ffc46487e111b6001c00280091156014c14b4fef906a1f32473c8330f99009e2e1882680470004011802700fb1a947f740538002407c02b80530012001c00283dd08160ffc20388f3026a01f44098b631022172400b889901be2d4419688e703fa1c3c45350978002015c3d0879f11c623cc2058e26a12b16640b0c5190d9d057e0af81611025424e193856ca1230ecc3f8508d869a1ee2757c82b0e8a209a653c36101be2e2a014c029004e3abc4758ca70dfa2002836c7a700cd417e1578208a093002400380050ade412401f88f6a09303e40c688da994f329c4798005000e00244868eaf11d622ac0008029004e3fa440088cd20631b6474b4ca780023abc47580550052009c4198ca70d4e1f3460c8367211a106c20e82d500fa40c473f8ada9d5f233c0048007000a3abc450906d2092417c3e0508f83be0cc2846c00100ae001c412882720621cb40bf82090661420e5f088aaa0bb20dc82e504986a22302757c009000e0014757891100020d7c3549048a0bb102c4124eaf800e001400488ab0f2e417445387a11d5d069614c9082833f06940cf82f8a1070a3c216505d8052009c82e45038c36140a000c001118141fe41c8b7a918b162c086448587720be4137842c8003231484188d30f62121445c8001119a0cd40048007000a378c2b7858b20fd420e24290831171422e3ef85c9177542262c38542a10f1a8c33e508584c20e8a841c5871bc54206280865ea0ff2d9c480507d85b20cd4496507b8566109a83cc261082e0e8a81bc267074117762ee84890aa1315e19a83df18ad235e35287d0890b121446d45cd8fb23482242c009000e00142428901118a1e947374485918a0004466903707d20f9c00280070012235c48683bd0f36236c19a8de3203a15bc4698485119d16c62e68218890b03243d882d9116622b400c8fed05f20c3c242819f108e16c454784891e2d40de00088cd000a001c00488d7121a0ef446d818d118a0cd421748d7800a002400388d7206d41ce15683a291af236c4628009000e00143d88575019200946b2889881331ab41b94001800223ac46288d711e6001c00280091156378c2c588a90672236c2c288d3119e15bc16c90731142306c01f85cf01921eac45988ad003203dc817830f1fe213fc2aa8485013207845484c4b830a0adc625507783ce390a83ac79b0fe141ce1b690718d5a4122000c001118141ae10386828003231446b88f3000241aa837c71310b541b6014802720d941ae0048007000a228483788df0052009c835906d8d0a1a3c836506f8d2a41ae19d87970f561ee2831c7ab07f20c340b48812a0b70aa4133502f8f560fe4062830c97ef15bc5af40018002235c47988c511b60024003800517ee15f447b4bf786761eac5af4001918a235c47987ab0012001c002890d000222a473788da804b00a40128bcd8b6a1512000c36b00020f240118007004e0b4c8248bcd04721a8c200820e979b20f45fb4001918a235c464902f20b622e40048007000a24040038005001222ac19d879711e60fc417087ab004a008c46d800106d60c340608bcd0221416e0048007000a240482d88daa0bb1a7c60c505b91e61eac0048007000a39bc455502f800a001c00488d711e62314455902f0672416c81bd01d002d40be0028007001240bc486883b1172162c81b505b919240661f882e1203140de0128023000a0dbc45181150222064c078502f9192002400380051156351c62848d7918a00240038005205e41bc81b890d20b60f7440f8405081a))) (q (q (ReplayFast.packedGroup 6 0x1eb4047808d197a1d9a676c62d219e1efc02886211dbe4342630cced0d0a18b486786210c4a318433a8cb51ff22502630c08f011a013c0288ceb18c143564b4848d0c52013c31681db0f5a433c30386d9188e25047a490d383be198a868d0c70a89433e3df80510a7a118c867847e87af1e641eb50cf8f7e14f4231854100da01ac03780510c32186c30f8969093613544478955014202e404f85a1127a15a47a189590a5642bc2e28960a19b1cf43b350cb87d6205a864c1330b4134f6047808d0db21b6c69e50c788c611fa627c08d0116313a862c4631b013fe602781db1e9134ce34687bc990325144b48d3f129243143f4808d0116013c02682d9218e25647fc893d067243246408d331a1b115c20283d8990325547fc893d1a7e252486287af0c0e0db44a08691190234fc4a4833905b23432864cd3f12921ebc6868826a18f25a469f8949218a3d5c721893ca18b023404481df03ce25041b686ad0481349616c82db1a4a252285ece45040d34a62a483031a52022c044806b217934a6036806b00de0ccc31787971a51430e046808903fa0d9412050c180da01ac03790bf952e18ba85ec1150226027c078487f83ee08f20f7c06910fe07ba85dc2d30ec942e635683670f993cbe5438f2ea0bf0cb482f832aa16f1e9c6d650b584c61b52566c6290d7a0a1c5668cf4a1670bb41778908a1630f1c095815a9e1f1e3c1cd83a302963c3a857c57919b142b62c2853c8a6713d40ac805e8a6314c429950ab87962012854c80710060f345c850a79fce18e2852c6a320ff07ec33e4c7d8f321b9463e48bb8f3222ea0a0c5210bfa17fc28f8141156d41562f69053881e209a825c73b081a2092824c835169540864a4800d0016003c484501d8c3a187c484500f907a0b4c3b6500d8d46081a801d0210b393fce49e800d001e002c4544ce185b21ec43ce8ce086170b6419a830a9fcf1dcc8014fb3937633644de4f97933227144da89b916e626da6f7ca291bde27aa7bcc04f009a102c20a83d29e930234044823d0f9208e2000c00120193cf6000900e9e3300047f34b4d80022d3237ac0010de93c1e0008f3c979f00045e74e178002385a780c0011f652ef60008bbc9dff00047bc4ef380023d22778c0011f2d3bbe0008f069dab00047774ea780023c0274dc0011e3101ce00080729ceb000476a4e6980023bfa714c0011d3501c60008070806f000401b4075800201d201cc0010071382e0008ef08077000401d4de380023a9a494c001125137160008e0a973b00045ce4cf5800238a261fc0011cd130f60008c3c972300045c84c1b800230fa597c001165d305e0008c16959f00045674b0f80022c3a02fc00100bd2b0e0008ac2954700045514ad380022b4a46dc159029a0e7a467cc1b11b6201c46788391201233e0008cf5007200ec3c788cf0cfe229c4528dc50ade323a46dcc1b11b633d44478de2919f371467a8c1b11b6233c2c587c31b02201c2a28155017d378e3818dcd08fe1512467c9010d0a233c6e2ccf51836236c29e8d8189e611fa6a3c52b1b8933d637e88da919f15bc4674c3b8fbe39d260dc00111b6223c61d48df8002237a5fec7df0b922052556c4e509a5238e13d8d8091bf161477848db800201c401b803b00ea223c61f8911120a236c4018809158220e41d288fd1202237c4718aad0bee2ff4454835919e92ab62ce8afd11d7052c09a48e38002223c61f891111fa237c3cf89051b3e226246fc3eb2095236e0008905111e30fc4888071006e00ec03a85b511b630f456388390bea24042b68017160e22aa46dc00100ea16d444c888f1c16241461f891100e200dc01d83cb11361f9c46d88fd0bea0f942b68b63002d236e00080750b7a16d4269878f111e382c13d86d511f20f2c178889b11561ffc2d28905187e244401b803b11b615b47788bfd0b8615bc66788a891b7000444c87e7120a0b5c00b8ef30a562be45bc8315114e183c3d6878d160e1e744808bc31149234e135828a919f1f0419988cf0f6e1e5c45548cf80021e3c01c803700761e943cf87a10f46242447e88a7002e0cbc34188c1904215b245ec27904c922e60a784549167054c0cb48ad86762f6227ec4fd1fe50a56310872f0d05071e2e785fc8383071c0e08aac80af0d7c1ff8e9480a7000401c803705ae0b6416d89091a32226a014c40b00330d7c1974009819203d2003c0e70655001635687d28003414c01488df00020024003800500a6015c00c88b906d20d946a340558c421ccc82b401980322302012c72f1049008e3f887810c69006602b80530052237c0008009000e00146f1802911be00640e580050012001c3ce802511c6014c1dc82f90efe1eec47580231142236c15d8b648033001400480070052237c079802511c6014c82a8055121a22f446d818d0052237c0048007000a008c45081c9203a234c3ce88b3115a0064350907f2092233c60d80c7007e303c14a84ff043e088c0598473051e2ada851c17701d5015602b802511c610ac02a802911be014c0048007000a428c45ec8bd1201428e01488df0012001c00280231142306c80340558052237c0008009000e001436c86db11f21c74310805520e31a8c5c440558c421c74000805500120dec80e86a11ab619f410282d51c2141560028009000e00a446f800100ae014c6f1c91106c6) (ReplayFast.packedGroup 6 0x18b4062895104ea1efc026805119221504658cf57017d32460098d4099071efc02680511bce42b4451847f10ef004c05f4275818a20fc4a840c584ea031443b89591a2e1efc0268de7017e1c2c4ae487790ee255413a8c830e1a0314047808d197625a43048cb30d1225d4356879919221d9c0de90e490ef09d44aa8961197a24f40c687a90a9203146418cb10f7e1c34215880d128221dc1aa803f0d2e43a44b4848d126b03ec49a84b2a1d31efc385808f011a01b4035806f0d421dac33d849908be004c6b180eb0a7a10943e3832a997b031413a8369197a25a4750c58b1f6d32f6062827506d21ea44b085cf1962022c044858b022625540608ea099632584658857112a932c618189611ec615fc4aa427592e21e543cf8cb1197a25a2138c27104ea10ca65ec68711e932c64b8879f0f2a320c38680c5196223d265accf712c108662e9821899631c2c34286951979320e0628c830d0a18b40278cb112e232d44b4868b12820d9c6488ceba1d2076a65accb112e232ec65a894099070314181842b101a01b40358c830f3e1e9c3d4897112d23d8c87790ed19d61092878c0ad01f543be4b0806d00d601bc173894d1f5618ba876c961018a0c0c7b189550afe32ec4a0803f06aa063408f803f00da01ac03783310c5e077c68e4daf8c1219826d0c70b0f21320e64180c499d71c2c6b14c838e1635bc6d74bcb92e21e5447ac9610f721edc2b78573190521de036806b00de0b9c4a6862f0f3a019a062c9490f5621dc4a0833d11ea33ac4b480c5179533ae3d586090d162c02062c8f5018a25243d583eb19d61c746d6896c996720e46d048f591ea25a4062870d19d632ca872c6d90c6932ce4a487ab10ee250419e8bcb92e22b763ca8bca91eb25243d580c510ee250419e8da110722b72062c94910ee250419e83eb08562034047808d12ea1f5487690e50ece1da434288410f861a843e2896912aa18240f38cb30e2e1c643d583eb11ea022c044807f11622f1c188866305c60b9406084870226000c49e80c510bd32ce3508cb312d143b6876897495bb2b744b850ed8db243ae74b8944a1cb1eac6c94877929243944b886ad128a1eac1f58876a1d30234044824303520902873c243048206a40ed50e592921eac871c34115b94386232849a95bb1e5465887b890ef1efc04680890f3a0cd416c830b15ba077c4ac823d10ee379a56ec08d01120cd416c830b15ba077c49e83710481437e352820f047143760518790a1b71eac56e4dbb8e1611ec6dd50d98f261eda86bc3bd05b20bea5abc35916ad2ece047808d176543563cf808d011201b4035806f0f6e2d7c342868d0d3225a44a08c3312920cec31750d18faa204a79cc32b1e720cba5acc41516b133a6047808d0e4a33a2867c69d0f9943360d883a29b0f0cfc16c8d86a17f0d7c7134aff8a0a2bfa7fcc2ed111d372e3ed83ad0fe136c61df842c9b0f0fac56e4d5589a2166253fc69f14fd33360de82f6997b2e244a04c83868233341ac8db112b1318e0c385fe989b119c24d4b15866208bc195470b80a2318c863870b12ea318c6d9854512ca14f46268b1512e215bc6aa4c63962a25c463187971289318e58a89710c3225a43d08c630d0a320a631cb1512e218644b487a118c6320e3db856f1906372a631c6190c361c2c4ba8b1512e2023c046806d00de30b437e90cc8e171c2c65e865b0c32318a6a2c1330741320e6a28ab28e171c2c6e5870b162a25c43c980510a7a431c58a89710c3225a43d08b939b2e1eda385c70b0c3a187c4478b9312b2361c49e80b919061512691c08b01120ccc08580d71a4625226c3cb1512e2361c1a989449b0f1c2c58a89710c3225a43d08bf699072c544b8861912d21e8430389550d1a123432f870d1ff12e4e0378b930e16187458a89710c3225a43d0861f111e15bc3c98c83127a1eec30e861f111e186458a897100de0d1c4a480e5208d1c2e2b78b1512e225943858d558c42361a641c0d9208d1c2e3f4870b12ca2c544b887930c0e25b46418cbe8e17259458a8971011e0234044804f0d0a1a1c34a89691282189438587670cea076c11e4ced8f1e0d7c1954b93962a25c44aa8b930d1a1a4c6aa4b9392aa2e4c67689789ff3023c0468051218e190432287669b97255458a897100a2160c49e853d0a8202e423190c70c3e223a676cb1512e21e7c3c987b70afa25825c9c7e917261c2c65ec969197a2552385c04f00a2188430c870a997b2c544b8868d0f2625842be8d6c98c302e42c64b93962a25c43c98c6112aa2e4c4b08cbd12d2188430c8dcb12d932f658a89710afa1a143c98d6c972725546308685162a25c43c98cbd17262562553caa70a79224e4498522997b01b4035806f0bc63d0c2d38960992715dc66c4c61811e02343b3881b0ed92c564b090cf19262c544b286190c361a9c6c2897512da25a4047808d18c21dac419897919031c3c6d34c61962a259430c861b0d4e318436c896d1b0a25d43eb806d00d601bc39e8741190242fc4a84c61811e0234036806f0ece1db4419873c962b433c3df878f0c0e01b4035806f00a218b46308ced12d21614868895912aa02b476f848d0c52189c447809f0c5e1e747fc8cbd0f921ab44a0905f03922c544a44ff980de01b403580510f7e433c31690d11dbe18bc67689550b0a256463090d4997b)) (q (ReplayFast.packedGroup 6 0x2240e8887e950712645414b9792f21f54036806b00de18bc5cb8b0912992e5e027896512f23684037806d00d618bc5cb847b00262f2c1c7839500de01b4035862f0f3622c4046808b009a3a5c67f89510b4a113c2a2836b017d2f2e027896512f23684037806d00d618bc5cb847b00261e6c4b0804d19fe16942d3853d0a8a3d0c05f859d0b0e337a5cbcb97129a0bbc7fc4b978faa2c263cd9090955f013c4b2806f0f7e2abc2a2847b111e12645844aaf809a2abc2c580be955f013c4b2804d17620dc405f496d8b160dc43e849418f261fba458c941116225b46de897092db25044588aaf12d21a140278965172e31544b689790fae30044a48fe912a22f2c4b089410e1601bc2b7858b0b0a24f44ac8355031a1ea42e78c2d09323532616c941009e25944aa893d007e1efc23d90f10a893006458868512822abc4b4804f12ca31544bc8303185a2e5c4b687d7011e0234600870d0ed620fc6984c2d8f7e25842e185cf12b2379c2c287d11a6e2c42600c94111622abc4b4804f12ca31544bc87ab172e25b43eb880e964b0fac1854aaf8d222552458c941116225c455789690f4225143c98f6c955f013c4b2870b155e368459282e908f61a6c7c44bd985ce2ed2557c8b112e21e4c4a089490f4a0d143dc49358366081a458c94117b216144ac893512d222c42408aae97f7081c0d98790955f013c4b2869d0e1619ec386896118aa369c4bc48b192822f6449a89690b0a25644b08955116224f42bf803f18aa25e42e787a9096611b465d804f12ca31544bc8959116224f44b08fe912a240cc1aa870b009e259434e8655037a255401f8bfb0cf924d6027896512aa16144ac848d0f5a023c04686a7126a254441f8fe90ed625243868aae926b2554458893d0f7e25841aa818d091a15fc01f893497b3013c4b286a71797013c4b2808f011a01b40378dd11796254441f8b1f0eda1dac375873c979743ac4bc48b1809e2594036806b00de162c31786a71ba225e413a8e9712a109d641f8f6880ff20d47ab404f809e3682028c3711c61013e0288979179601fc49e88b1105a013c7ab8950809f22c45e587bf00a225e4416880710061b64037806d00d618bc13a862d009e013421583d305da076c6008941188e31544b448b1979601444bc883312ea2f2c03f893d00a225e44588bd912a20dbc64c4bd980de01b4035862f04ea252416b8ca90c5a013c19a83bd17b2253417681db1802338c4a04c01979601fc49e808d011201b41b890df04852f666548dca84eb2f2c654807f127a01444bc862d011a02240278d3f06d20ba44a881db17b20c9411c827512812f665e5807f127a022c044858b02252f2e028897917b220dc4a88ca912e230045e588f4983b098c3684bcb979601444bc8bd9106e254460089710f4225a465a86a319452f2e028897917b220dc4a88c0112e201fc49e8bcb0f4a1e844a48969218632d46514bcb80a225e45ec883712a22f2c600cbd912e201fc49e805112f21a14343869512d225048618837129225443d290e297b325c4028897917b21a146168c1c97b325c46008bd899472ffc4a04bd992ea22c45ec8951195223d43bc90c097b301444bc806f00da01ac3178be3195201fc49e8c9906c22f6264cc08d0116013c0268d0d08b1321e0fa832897b32f644a44c8387be3262600c97112c2320c4b4805112f225542be8725104a36cc403806d00d601bc3178f7917c630044a44c8392c233dc3d08ca90f6d22c60288d3d12f101fe64189690c1201444bc8961190e25d43cc807f198a25d43cc805112f234f46518c1c80ff321c4ba8799190625a4079805112f201b4035806f00fe254441b8c1d0d0a18bc0e489410d5a25c47598d6c80ff321c4ba879912c2063403f806d00d622c40378cb30c5e07240e5834b077a40942d685af156a221c6744cb3990625a40288979190e25d469e883312e21e844b085810c6232ca674c42f08660a440c74cdb8e3e20dc668c4051049331641989710b023212643cc8312d2182402889790c5a36cc662882f10061b644aa8689195218cc2368c86997b17148574c1d80a225e4316808f011a1dac38f8c1c99671e643db4cb18b02323a641cc8312a9326e0648c9185b20c3a643c53d1dbe1512641cc8300a225e462a8971190e20dc4a883bf86b23402011c3bf18be008a643c05112f231544b8872512c215fc047808d0ed61a8c4a0835b011a023c02889790e4a1dac35189410ed21b6462a89710f2a320c6488c870c693246028897918aa25c43ca877b0f79320e02889790d2625c462ac83319d109d6036806b00de0b9c3178e47129903162058c2a80a301bc036806b0c5e01444b8879f12c21e54737893d018a1edc3dc856f0ae6336c4ac40c580a225c406289510c5a013c342869512820dac6758c9a80a332a43df80c512a218b4026805104ea32442a0883f1961166e3ea8e3c84eb03144a8883f0b0a256413a8955018a25445a589410d2e3154047808d0d421c743b542758f7e03144a8862d0e1601444b4860904ea32cc2cd801308fe43742a2459b8b16320c03580eb12d21e9c4ac893d101a01bc2fb87bf011a022c036804f009a014431780bf0a8a11fc00a846103b632f41b18b8b08ae253409a8d250fc2166c3c6852b1e8532f64b4806d1292083c7218f4919a132ee78b89489967) (ReplayFast.packedGroup 6 0x40ce345860919e31e7467850258ae23362808c5b30b4140163c185cf157540067fc8a690fb228fa7fcc7d50fbe28f27fbc6d50d9e0ab41324ff5809a0034005800f11353e663678f990da53f8602082389f4f013438f8e690da620947ccc629055609927c6c1e7202100161b6883f000922fe3c7817f117d3de6287846509a53dde00a84cd04cd3da6352867c9ec703941984f4983a23c12794c01301d53c9639d882a9a8305dc6a04f178d3619f2781c70f138d3bf605c80d9021d39e61a389b490f739e44e5485990b221ea779c7a515193b7e20e841b0c5d3b5e071807094eb29d43b54ebb8b4a33fa723c5071f8d38c603389b69c1f1f545dd4dcf84ee0b52615c1f9185537262d28bd49b7b081433e4dbb87e220626dcc48d0e1e2e3a566c04d09a21324095813300be2b340394db78faa2e926dac7d5101d36ce2468b8e9b4326dc17089b49b2f139c26a4d8593e207244ce4d83866a0d244cd4d6d82fa107a6a6c5a30b32053409a4d41814a04d269fc04d104e337c4114d3d937226d44be89b71a6f0cfc698c3df0d6934b6026800b1e3134a615586d69a4b09741cd4d2383f20ca268dc15507b5345e1b383a303620822686cabb132934263f38ce099ef106c6734ceb8bd61cd44114ce78e6e2092671c04d001a003c005890c99bf05f457a4cc58562023e026808e998701342f68f1d001a002c8108039006e0cc20e0c211038132ee3d38ca287af1ac41eb4c1f8672307a37bc6df0ded327e3d38c9e996b0bac75d4cb3809a052402f41c1901a019a00fc01f038132a63d18b5e827f203409f4ca38fba35e264ec581199d32660188f8c98df1e748024c6786a2414205ac083016931564708f98989f0df47924c2d8f3e203a5e3c7ab178d307e3d88dce8b6315c42d845dd8f521772456c79711590ede3ed83b698031bfc7f046f78f3a1bda27fc57109fd12c62b884b097ef146477e4be38f623c5a45dc68b11752f563cc8dc897971c3c85b4bb38e5242925aac7a916a90a5e3d4829689fb021c27e4b978c4a3c0a5c9c7e11dad2c7631490b496370d7c6614a8585ce40024bcc61d1eed25d61548fa692e3143c87049658c8a4312471c1b711c522f60d588bc92c302947fb49598c423fd24aac04d001a002c00788a692a30d2474f494d877a1dfc3b78e0e92930134006800b001e24424a2c0a5214523d6026800b001e00346f147bf935e07f452c470b817202aa309c04d1509023e0068ef2811b0fc45b8404d809a2552035c79b077a013a026c8f50099013e19a8d08809b01ac4ba87bf12e201344a2883312f21f54046808f009e259435387670e1a184c4a8870b1ade20444a683eb1ac6252247ac7bf12e201344a2883312f21c2c30989510f521eac4a48f6321de1e423dfc06b009a184c047808d0f661efc3428b1b10821db23dfc8f512b2184c4a889610afa1efa47ac06b12ea1ecc4b08613009a023c04688f512f22104819876891eb1e8c03589750f26184c4a888f516370134047808d0d0a1a3460f876680d7013403589791b662b02037c3eb00db079c185406b809e25946c289710f3e258430989510afa01b4035806f209a18ba584c2ed0f212ace0c48c668c27184c026883f0c2625160278965011e02346c146138c26251239ec5c90b4e17f2309c9710f2e2acc4ba8b0912f21e7c0268975009e2594047808d00da01bc41e87690eda1aa434d86130e7a25341e48b1c961325842be8b1b1a361f02559c97112c215f4559883717662f8c3e04ab392c225c43cb857d21aa25e2557c7970c5d24f63cb8f2891630b9c20a8328911f037c1b08f3890ff004405f404d809e259436c86fd009a25d23dfcc9d0f81022e3ea8bc081131f6c584404d809e259404589710f7e0134458887f0a8a11ec557893d00de01b4035862f0d561c2c04680890f2236ec4a483391566223c10782ef047a25345b5c1bd162d2ace0278965011a02240e881b304790136045897111622abc385804d21ba02fa557c04f12ca25a6355896c811721fc4b4896100da01ac03787a10c5e022c737893c8ff3174c5cc408b955e22c402789651566074444780b91a461fe40278965155e22c455981d1111e21fc05c8d2312d21e84045808917ee0452559c06f00da01ac3178aaf10fe25a44b088b1011a022455980b9111e2e4c11c81f512aa25242be833b16d52e4e3d08793066636da559c8b115660ccc3fcc365129201bc036806b0c5e1fe46dc8540956721fc4b487a10f2622c4046808b01120454121856f17cd2abe43f89690f421e4c027896508f62abc2a48d9715662a9a3fcc5a50f261fa467f902518a21fe44bc8951129a0e946968c4e955f25844ac857310fe25a43d08793172521fe458804f12ca1fa4385806d00d601bc34f8b9710fe2f2c009847b0c5e1e6c557897117aa25646008c6f0f2230b42a1858d21860bc43928d2d104530b602789650d3e013405f8537218634a44a44c0192e201bc036806b009e2594317870b0d3e19540de853d0a8a163405690c312920b6419d82fc97ab0134673853d0a8a161c05f4aaf8f7e42b45574bcb972e22c402789650d3e1c2c0378bcb09321c9433d4bcb916221fc447870b0a922acc5ea8bcb12e12f5686e8de6979722c45cb8bcb03fa25244aa89610afa36d25e5c04f12ca1a7c3858bd490ff013c4b2869f011a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14647638ef50d0a288401f91809efb1e7c5108a8b0f3e1e8452e87a3146203948a080df132e039c4e68ccb141e1ecc2c18f7d203e125c24a8d2d1f360ca45d9837aa03f1e7c3d18a310f4229744e68ccb141e2a2c0729141069a45ca7bec0e522820d34191831d2132337a545c7a30f3e28c42b085670f4229742b484951f36407c1988181092e27346658a0f069a3df454588fca2d30d94021810c9efb18940068411055627ec7be81ba95170f743bf876f0ef2002c20889fb074e0bec5458380a03f1e7c3d08a5d144227346658a0f069a07f44d98a4b1c0b1a6462145618f3e27346658a0f069a15bc51091750f3e1e8452e87a31462407c24a8f9b0aba15844e68ccb141e07f442c833106ca0f744cb8e0513f63e7c5254e05892e3814208841322a1407e3cf8a210f3e45a452a856f139a332c507834d203d45ae8bc917ca2d31e7c2b789cd1996283c1a687a114ba29fc4d98bd7144129fe30c8a7ea2cf1a7c33f4ccb8f3e1e8452e87a31462332c8b4820503fa080c8b5917723122f9404780e70ad215b42b7817b22ce3e2423d8539015623f28b3c79f139a26cc1a89166a3131e7c3d08a5d22d207f44d98ccb0f4628c43428a21231215bc2c1856901be265a8c4c79f231a27328bbc79f139a1e8452e916903fa26cc1a8820319961e8c51886230c3223f478580e517b545ae3cf87a114ba45a40fe8ccb0f4628c419285690ade1e7c4d991770f3e463c4e6516999961e7c4e687a114ba1e8c51891690f1e0ba433f86830d0a1a8c3938729136645ec1a880e717b72f6c2b4516999961e7c3d08a5d0f4628c468090bf22d645ec2038729231245a4198516b8f3e1e8452e8ccb0f4628c48b58361132e0ccc39391910d0142fe31286830e4e1ca40064d0181ce10241984ccb8f3e27343d08a5d0f4628c424a8f9b144245b485f89b306a21a64665916b06c234028b6c4970812101c8b64ccb8f3e1e8452e87a31462288434c89cd06a212547cd82051dfe332c680cd01132d464651086851a01463e4d9918d86a21f028c5c4950d0546261758205080e3d8a8c3c35f10b146161ff839ca2d70cb419480e7080e45ac24b8d2ca30700fc07b518188f6347452a517f854a1da28b8c68522e2265a8bec1810a320acc8bdc00b001e23f28bcc51903020acc00651778d3228828bacbd7136545ce84c867ea2e33404510516f81ca15b28b6c00d22ad45ae072832722ca45a68a08682a2cf3c2c3e051658e4e1ca469651638ed61d8c14182d4a2c317b407386790ad9457e392882aa2bb1a64680515b8e4a20dc414515989a23fda8abc495092e002c01d51558406189400687391d0d454e007800b001a005a8a8d0ed11ea19ac2b6514f8b4e32728a6c2051dfe15b28a5c6850d322f9450840d5812603528a4c72b1989451e89991458e5a1cac78c51438e6a20aa8a0c6250c4600da89fc509093144f62c68540a277081420d8328a2731ce439d8d2ca26f3c742b65135875a0e02899c415105544c639182c90ecd19ce3398568a25f38d41cf506f8e2a41ba896c361171544ae351900ea253103c41251279be620943958d2c90b307f419644858ebe1d4414541f19bce42b40aa84f300bd07362ce85990256132402f41a5877a0694216879b05f2121410981f110b20732892cbeb12e9448e2c285649ccf0f2c733512186ce1f4288fc7a10f4a277288ed11d13060d044bf511d86b20d1c4e8511b8fca1f8c4f6511988363c9288bc83b1e0d097e12f800ca22b1cec41251138f4e04fa888ca770f81443e1e383c500bd4436404910b879a44261e5805ea20f201c40183cd1699441625d8ab6a20743fc61e91018796371287fc82f21513e0e33e8f830cfd43f61ff832885c70cf417181e1178d43ee09b805f02f20f2c87cc257073543de3cc879b138543d63908723001543ce87986270c522282879c6cf0daa0ab43908fd6a1e3163c75b8b26a1df43bc4d4868f149943be3438695135514ce5298695136101360268532a15301348544001809a000279ec04d1e793c660268f18969b01345a646f5809a1bd2783c04d1e0d2f3e0268bce9c2f013470b4f01809a3c026ebc04d1bad3bfe0268efe9de301347784eef809a3bba76ac04d1da93a9e0268ea69d37013474d4e69809a39a2006c04d0019002e026800a801f01340074f1d809a3c72494c04d125137160268dc4973b01345ce4e05809a381267ac04d19e930fe0268c3e9b9b01346e64921809a248261ec04d18792e460268b909837013460d4c27809a309a597c04d165d305e0268c16959f01345674475809a11d2587c04d161d0106026804095eb013457a405f809a017a561c04d15852a8e0268aa295a701345694b9b8f422e6a876c04d011e002c007800d00761a02875c6ed0da543a63d78e23092a2972872c04d0b6e16cc02f50e382a6150265fc60b197d438614281da9fc301347f050df86ca3dfa7f6c34b1fd9437631286231201435630e861f12012cae026800f165543163cd80af05f5378602685e70bd23782861c825198a0cc2860c4f309ea15126cac7770ede365285bc79b027d42d63118625114142963c78af10c3a22827ecc04d104a208c5c2818108363f62851c04d15461b427ebc04d001e3f5a66fc04d065a19fc66f867ca123168c594859920a305346a0504d813e03a2735c1811cd5) (ReplayFast.packedGroup 6 0x40828cfc05f099239a28cec17d02ee0e8a8cdc2af084d46660bb80a501e1465e02d805d07b146563cd8066a32707241a4821ea32300a43438dae9a6700a41a98d32a31f18642b48567231b14546264169830e17fc0b480f8a30307943888660a2f700348bd517785a61a8c1205173959e0f3c2dd88b507fe04c4228845506c2065a8b3d0031ba61682725c7971c9615128aac5b51e02200c3798b4d029605548a7d0030b42374c2a2514b8ed21d8c15082770d520b5288fc72f1055387e30c81f722cd381630c867b0d061a7c1034b319e561f02538d11d0f811e962b28567092e0374696479f81b215b208ec6190d3e19f2071c119023900a63cf87a50052279470f911f0e4a038c4e88837170a2094894840d2041253615782068f4317b44a640e3805229c43d280e313b6274c34987a094e31e940148a70929b17ac04747a381ba161c2b340e38f4a00a453880e300521e944e987a1988627622b0c6d9152d038e01487a513a61a644cd89b513b21e94014879f13ca447c3928e1f0c321a6c5f28bb320422ae44e785ed16f2278c1d6867b092a19f40fb890901c6159c41583dd1d26161c4bf40298f461de42b080290f422cc44de89a30e4a381482e89ff2296453c412882f145e28944a68a270d3619f433d82050a2a454c2f48a230b4e34824a6c7a3166226f42b087a10e4a41744ff8029134638148a5914f104a20bc4a68a2ea29f1c9420a841b083a27ac8a985150cf61a6c84b8a26a2971e8c59889bd0052268c3d08619144e072434a8621145638142b0872506a21dec3b786350db21b6c517882f158e20941d283dd083610742169153056e142c3b44e058ac21e8439287a3166200a44d189bd10462de441b8a2f13fe381431086191456289c888c6950db6401a702c7a300522cc44d187a10ac21c94415841b083a454c8a58e049fc3035c1bd4fdb8ef61dbc6ea4fd985d60ba44674e059c0a26f2787c17b05ce0e8c735827b04cd38161a8911096631e8401485610f4a207640e85ed0bd62cc440f881b1516330c3c788f4951717b42f58e05040a2a2c3c782e91efa1a0a545c20506622a2c2b18b969c0b0bac00582051ec52cc640e85eb0bda2cc407282eb0016106c8614b31903a17ac2f68725104a3f6420a841b08163b7c89c8ff522aa23d44a48619212e229240ece05103a2cc2702c01122de381420d841d22ad38168b782eb105619e47b1481d903a20ac77a8cf91efa15b240ec41b083a20748aa91571c0a01d43119177064e1a0a702cf1922a137b6174807096d71de46904ae981be0d8419748b38e5a2ba23d0c7a11486271401489ab06a2381450c40298ac21e843d1877f0ede00a44e28a2911662dac2e185ed0bd6178c5218955083607e48b988a705d2437c06283290662263c50383330abe1e440dc8f0f13e60e9c64e85a51fb5332e3b78779077a2c9a5b5c0291166332c24d80290f421e8c514916f16d646342b04ccb8f4200a45218561199627cc3959132999700a43d0856116d627141be87a10f4628a43b7872b15de38dc8c08a5a96d700a43d087a314523e444c785610816281c20a89f307ba2dac4e248b38f4200a43d18a29138a158445983dd082a106c20589f31e3a281c7c8898f16d73e7c52148b38ac21e8c3d080291452332c6f68a0706be2dac52d88311ad622cc2f68f1d07a20b1c0cb845696d71e8401485610f4628a46f68a0706be2714665898f06a62dac78e81f9058e22c44f98b17037a3f825b5c7a10ac200a43d18a2916d6004c8c648b3906235ac40384530bda22ca6f6c7a1005215843d18a291996453c5218af90f4200a44e285610f42263c3d087a314523c742e1818d0b020d4c301851d0f821a144178deca29f00a43d085610f4628a4665898f16d6004c52d918d0b86178c521914f146d46362b6882b01ce45128c4c1f906612dae3d080290ac21e8c51484912272119c5b58790a30328dc1d990f0a273106c20e800e96d71e8401487a314521584009845f199645f42ae8827105627144c7835300820b9c4f9913916d545f62a18ebd017d2dae3a2874d105e2dac11e51399996263c1a982e713e607e418b8f1d1056209c3a2874d105e090c5b5cb6b14b5332e06f8f9106ca3c740fc832e805315840fe9139005104062a281010a7922661b2909880531e8c2b0917d005207f457980c513fe0d343c886230c32005c5138a110d261f042c1898706ca035c42c402983fa00a447988990c4a455420d873b19f21a0c2b18f24913307f401488f31516106c20591571996226434186810c4645043428569122215bc460c34d0f81226620d91571dea2302014c1fd0f1e0bac1748f7d0d061cec17482eb0f1e07f434187391dea00a459491370ada15a4488889900e2170c2c38ff3119e3ffc8a78ce2a2fb07f42b087a3137a45f43c782eb05d222ac24a86830e763bd489b517d8ac21e8c4de81fd0f2223cc3128623151622ac20d915722de17b46655177801e124489b51759f3e263a8b9c2eb083607e47b151398f1e407a84cc41d210f036c197501f8e4a421a7cdc4d10d9d3df624a803a9deb039c89c4ccba2de17ac0054a8b91e60cc47b191392282462c01b48f3883a23ca2b0c79f139a1e8452e87a31462332c507834d0ac22a2c06f80e701ca265c8a08f7d03be08140fe82031dfe023c4d988fd0aca)) (q (ReplayFast.packedGroup 6 0xb5c0548911121a44d444d51fd80f2374c8fe45db85b6176a931c10d063a0452930ca690f4e296a92fd2270f6d48f603d841ea4331e442ce8599015245c2214ca9907ba4884214916702660e2c1ca880922e2166491e840107fe10149278e75a43239d292ed2010b8647ba927d2010b8617848bd90210f56204a91ec4291532459c09991710b320e2c4048395244211b4342924f247a109c90c8072a4b726c4809c1e7202548f63428417153e003c91e524f88221054927879108c6237c73a524fa402170c1ee846d23de170c1ee85e1165600a492751719ba6118403a4429a4420f74214880922ce200c1d2811723da052c21c81bf026a35043e180a91e9616642e1881f0fca1094210807b055e17dc2c3832d066645c440992598efe00a41c089f6a2e345c4533525380ce494687b92589b0b36144db524da446019a924d24d0b3d3c0e78189c49b73294452f8a1d145a36e452c523f93c6272c51791e5983e2652633c9e506762732214d23f24424794214807b05660a94633922124a147c636d8088a3cb492491f921724422a641ee846d0d0a101c91c85c323e2494c8f786ad0d424792917c70f103147968f2922f24b3294c3ce89caa4a715bc20385e10b0a161c0058ce30c5e3fcc595835316bf00a45af51f18b86485c929925523e2495e41f8b20a3e346d490b91f0a4ab1784007800b1c15494e2e186850d4247bc2f091571a5a15a2928d167249b47b42a05249a44248fc2129249054a0acc03d924ca49f475c906524da47617dc3b488411bce47b48b3524b93e228145b68a54a49301ec6e98598a48f117c24c5245814a03aa8e1c9f701122722633c56f07ba1a1491d87690f86488c63386a31e22473a633d2232386486c03389f113ee267463389b6a48729843878a5aa48348ec3b487c3108148fe54c846d0d0a459c0bc92390bce208440f923b22fe003c005923d99c623e445286db0f323b6291dc4eb0a5148e67a58598a46f076414552359c1639d2919c3950f213b6e47c88a50db63b6a53dca7b13c20cd45054a7b94de29ea918c7b918b62782917d1b500ce47944fc51efa43a47ba916c8eb10111f963f287e10fba27d23f2c9fb0fca298a90ec029243a299a913c02914b21e9c53351ed814247b290ec7a9145948662318790a42f3be44fc87e514c1484e8e791df8052395a8d9c4eb0ed12a668d99221001a2a64909921923bd484e30f864d2425477e54c91b32442003420b9167071620246e985990b860bb420883dd08da2bcc8fc91dea40728141de89c2a3f347fc4f287af14b92a668d99221001a0aac15992170c3e193423e86d1243a374c8b3859923f2052c40486a70c260034155861f03760acc00a9229172e0ba436892272446480c2b7868523ea29644fb8a6714be27843878a98a447488c915c7930f362722914c55d0931489e15282b3103e48962948768a44729943cb89caa44306040bc859ca43b004490e521f8f3a18e290ec54123da459a90dc0290f56278290bd217243318a4902521780ee00540089167026a485602d847ea4270bb4157921184ba06ea907c41708320032906d20110263b82905ca4d1796293a770cee114d148068db9200a413019c7ca89f6a40f3b443f089f8a40b0acc15586d0a4073b44900d1d514d147fe3d387ab13b9473e8e78a66a3f347e48fec18102f2167a8fcc011026a16828f9c41d083600328f6c149026946ce8d991ed23f247ca8fdca77143a28b42b88a46a3f301e403d84291a23187c68851f78f2e019a8fac0290f6d47ce03c91b3002a004423f805b026a400a5dfd1b5146229745df8a20a3cb46d487b8067136e27ec6c291e4a3e31a148f7c813239947b68d9807b00f2179c2cc84c10a2647b25d5c2db175518de36d8636a3db005423f861f0f220ba44118837083d45d652189f3140e45d44e251e78052479c51651eb8f263bda8f4cb2f1011479e01487ad14b147864048439100546ce1768af1002a11b48d9847f09ca2a7c8f051e59bb247743cc8638a3c7298c53483d714a947862cc85e10b862c74801838b101247828ded033237a47068e091dca3c31a848da83dd23bf1a148de91d5102547066ec90f7238147765278a27149a285c8edc48d193d470631c83d7138e07244d651bd94d243dc77051b5a36a387451851b3a0060e2c40483dd0d0a46cc8de85c30bc2144458e91cd23aa47043518e1d102547663db91d78f26475a8e0d003071620248de8511163a1a148d985e1239a475428585190b860f748e083ff1c46204a8ebc79514a547563ea87dd14c1474e21e843b0ed14706404807b002a470402e847ea3a3297c5288a65197f1e6465f51cf94be2f2c52c51cd94ce29a412791cb805243628e4c63914a13f0e7e18a5ea38f293c3878a4ca36700548d98a9ea38b3cb43e04c93943e324c51751c394ce29540148d9aa3830b548dfc8410ed146f600a91b30b3140ce5298a5b136240cc4e551bb94d228bc2e78a48a35746ac51351b99486173c514420d841a06ea70ec7a71c3937666ec8a4f0c1e29328dbc7d50fae298a8dac7ad1c3946ce260847ea363294c4e589b1235f00a463351ad945a173c523424f9496093c53351ab8b9e29028d4c6251611469e8d387b10f5e28a28d3c9d50f5a27728d2cef713c2264c60f8a2ca34700a44f087b114594686199833b065a) (ReplayFast.packedGroup 6 0x3c4603d8f10a53722946cd8900a5330bb40ec51ef8f1e18a48f7528784b61e4436887490645495692a842702fa06042b55255882615942f091a5801a495208ad27f0d520c5420a83f30a6a106493f8641008610142db81990a760dd408a928723463acc2da922307ba1a1494c91a513914a6618a8415252b1a147ca51e5a3ca278a943c5e30f2230d42b3528194be282c904c9c90fae3482756c5e30ac9234e1cb85a2870f2b3c1e58f0086470e4c1c3828a862b0fcc191864111a6481475686a706293ab600a8a9917ee06040074315862a234c191864107e61a1429d85b51d5a1aa491192089d5b48143548eac9fa7369c4f54eada4463ab4913806713f227dc4ce89fb136e3f4c4f44ead9cf64a540058ff5165600a4033431591a60c8c32083f31d5a1a9c18a4ead8b2220843674b5793ee2d3e62889c8862b0fcc4698a9925020c8c32092050b4a16dc29d85350b6a43948fd9223062a2d5c756840f1d1a1e441788d9d169e002a756d223083e35b47568173021a08dc0874b57a446234c1918641240a0fcc2d280430e3e1b3c36884cf04ee48ec3b488371d5a0dd46b68110862b481420e840b03323a343c8927905d60c544779153165600d408a8b571fe54a0e1a28b9aa503234c1918641240a0fcc3c88a990a6a43942b3817d014e3a3401b4a998026134454c48d3864611ec4694f11a47645fa469c3230d4e234a582d2230f6d234e4698f1107e616d419183dd0d522c12788c69b0645234e1f990e50a6a14ec2db83231e22060432686410b4a178c40f85e724764a0435587cf00864a0c20684350876003446952838f220c540c08d69250d4a06410881f0302170c3548fd522fe010c6b4841f001a002c7ff8b2b1292498c64e88a89e230fcc9408f1107e616d419183dd0d521a6c3538b05a44e485c911806713ea27cc4fb89fb0e1e2c1293ac9eb019226028b5c2b310453c461f983230c823c44326916b247614343ae8822a2d743942da9283081a49d48b55283a226107c15582a507aa0a2a788c41b22d649e43c8432387e60c8c94181810b223c4493f8a87252f14640074e8d84b200343148e8ca52b2154946c17d02f201c417580aa9d5b3ab49468a2f141a29945ab8994a51b3ab494689eb13ce26045ab89f6a51b1f6c3f9928b87660eb44dc51ef815601c2762cf2d1d8a282a5d5c9f116a628125b7c4f116dd0c8e1f990e525164a0c0c08bab064617dc03d850b0a324a342124323a50617840c083f309e23f3c29a8bab0ad234b4159923b2516439494690c70f220c8c2104baba506170c94583f30b6a485c1ee868523de1a1423683dd25160fcc2da92830b8649cc2788535030217843098bab25273f3c2b49165218e1a0a8bfc2b322fd4a4690e8d7096df3d2c5b7847ea51f07f43414d71a4e6019c4fa89f113f227dc6c286db0c1635c2946c83f1fa94a2e1f984f12506060440f88210bce48ec8bf800f08fd4a264f18a0d14b62dcc4d852878f224a240539286a51303c4943c10d06e54a166718edb801e00340058edaa5070fcc93f92818026118454c527f87e649f6278847ea4f733ec09a527985d20bac03a5277949215cc5175275906e1cac7ea5273a3ae29443cc8a64a4e31edc906ca5114be0f5c532516ba226374c0058a98a22701e40bc8f2f9ba6168a5d5d22724192dbe0098a998b4610a60a6817902690fce1ee8a9908522eac1f98641240a3cbc23d922122d6444c89a8075121a2dbc47e516ba226208456c86d0a22716741ca8bb49e5f218c1e583cd0712017c27286d496df1f543538b6e9d1f0d045cd43f397563a3c40483cb079a0e2c1f9805e9d1f3cbc5d59239222610a491085c307ba3d2c74785a10e1a14648b5839719c61f5436a862112aa1e9c40c4f2f975648e421488211e5d444e5d5842905663cbe7a58e8f8da60e5c2d04bab88522a647978641240a11ec910847d175649c4797847b153248842148641240a2eac5fb800b1fea0f7448687db1d1e23f4317879b16de1a74355911312a92dbe0058b2b00522dba747d22108523cbc3209205153211ec5d58bf7103e2084368923b04ca09dc3b44baba40a0f742ce85991d1e045c09a84cf1136052c404890d0fb62eac3175271900647a49384e8f9d1e002a938c81f08493cbe9388429244248e49398013001614647975273953210a49108f4b0b4204d402d8059218e3fda8f0ceb10f6d3cbe79791e108fd49c621482b31e5e3c42937c9f714ce2db4505526d8f2e1e544e143478c721ee44ed83471319478602e8f989e230acc7918f98885310a478886412466459a5b7cb6f11f946fe57091710b3144d60058511219106960cf81a49e2344d48f084290d4e46fa765cf110ade3b2c05c8540a4d7499c5338c670f7147f68fd87b6a37f46fc214869b244e1aa490b83dd23fa170c911881300ce27ea8fed1fd0851328652f8a1d14b228b43078ca0a413499c90452699f2a473a933c0292436299a0e0c9f714ce07044d75219a3ea473a8fec641153248628dfd167226a102c214864115321e4405482f09bdf27546f789a2a26b47f42148641226a1084212807b1ba646fc40485a10296257409a438193ee272416d8380a37f10a435391bea4cb00a43dc51bfa26a47f421282a5056601ec91d91bea26b10a43208a9907ba11ec8b381172432207c8aa8791242e))) (q (q (ReplayFast.packedGroup 6 0x1aa49138803101219343208685182e1d14368827b1dde052c0aa859d037e170c937856f23894bbe52f89af14b23d644f052ed9662091434d92270d52488c03389f725d727a44ce89ef136e15f449e52e994ce28847e98cd399a6292a973c32901fe0cc2972ca67136627341a88be0a5c327a41f289fca0cf204c9709066a5c7023c696832ea5c31c3c96d52df8a2a126a96ec0a5006d3e767ce89faa5b727cc1f28a06a5b30fac4f351ada35a299a96bd14b0da13f4e533879314d132266448d6f13f23f4c4f75095899e4252161c2c305154b56453890111424a0c48452d3806e00e400c4161899e058292fd1fb2446497a968c9cd069a283a967c28107b12cc65608b30a59b16742d085e71ba54b2e5218bb714294b26020837704714a9e5148abb131d2cc659885e9254d4a961de89e69d1f1c7c4144c258f6e2992598cc25048a190438f8aa104be1aa4021869b022a1a143c88e37104a47ec41b92c91d1e028c053854106ea1634085818516624a92747c90d12022284453891112121e4c74752c98f220bac47788ab120a005c583890090bb052c42e4b6780522d9a612c24522ce47b42a08641022a4ad42f18c250b194b1e1ba810a984b1aa4021869b23da1e446ce80a90296051c612919902160dd441b84550e922092612c30305d2309491188a7002e249448052c5891a3e32961c9eb13aa27fc1ef8deea583274c66c89dc9173055445c52bf88a211541b58e34a57b374c94885e710514aee3ce82faa573027c01b52b78d9e0ab436a529d86760d4c4bf5245a53a1ee26f6c2eb1bd93bc677881f906520cc41b29244a56b20ac9488598a56702244e052b1a472459c9508540a523144c6e9527d9e563c62122c2450b6a4ac49489262a1eb29543ca8a669d9729443ce89c88647279c1f589ce848b49f487a824524e60c8c08a86852562498c02d805d09ca493c2d085c31dc602940088ff719da3b2c4fb89e11726299a920c569013e382a12fc62904be1b4287ad27d048a0c8c958926300b60174272924f0b424aac0e28ee3002243d436982650a8201ec16492409bd304940978de900bd3f8619883291fc200da958d2a90645322650789ff1406481c64452af80ce395c4fb52ad8ad21e440728629006d4aae2cc92a10b414aa67a586af0e3a3372122d27d04894a9e08a8eaea54b27dc4f08a0b18ae27226f4cc4900e1091608a83230e3e1a147a5847f249e1b3c36985a100b601742f1878f048a25d408b8d411f4e0cc441b8da1254a27dc53287db1bd14a968fd92731ded4a8e5178a5b19b2287a6f4c383070a4a2c50683df13c536866f48da0a54305ec8f64323864616d423f92919012306c7044f19a4e61ee2788c20506613bc60058f19011e0cc2191d24f06460454939846d0d0a3d2c23f926900b613c48088ee31a8205ec0548ef10d46489c94b85e10a1a46247884ef18d0a3bc49338d709de31abc3428331040a3bc4948529f97ba1da294eca6f14f626d294bd1fb250b47646dc527f93d215f44f7527b943e296c5db8a2e9883294452f8c4114c949a69398ee0a4bb27c41f28a04a49f3d2c23f84f10b3148ce4fc83e5141947c64fb8a0b07ca473a833c9f507ca2822788cecb13ee27841f891ce9ceb07244e54e0185961da25d5c5e70bd249cc942450d801604d2191c11506463d2c23f805b09e24044833927a87e747c44e443238e4a3d2c23f88251056016c02e90110ebe17a42f381351b3a00440058269056a19b43c843159d3e272211acbab0fe62f547004115822a1a9c08a9233002a1ab40ec83f321ca0c5408a923308c6358c788903908c2117c286924f084e0b4429a9113002a004c1918e750469493e35682a50f224a64191450d882e49a41a38adb0a1a003a919c11507e613c48e85113a246444c2b451d18d4e11fa3b0c2ab054a0a2a11ac5a3072e0e2c145876124fd045611a847b022940de20882e7206d3c4623184610daa481454383970b46060494b4347882e179c0074235822a118c230831507e64394943811507e643942da85350a7616dc231845f08c20c541ee846d0d0a40e411a8f110d5e0b3c1a391d124ba48ca8e8d0e5078a0ffc20083dd0b6a473c9138dd924e6493c2d18397051606f431c87b92393276c19d89c2868f0fcc872811508da0c54230845f0b6e14ec29a85b5207208d42318d63068d3c461f985b508da0c5408a846108be16dc29d853521ca40e411a927308c6005427883dd0d0a1a8c6b19267068e10041e282d1040e4a4c8fd925d0b460e5c14581bd0f6e47421a3c8411e22109a11ad27300261a1420b8415080a3ab4934800f0332468c07887610eba142c5c185a30d5e37641cb838b051606f411a810d068e4722943c25b0da948ce91985a2a4ff1214145917f0e92146c0075269882e106400785e70e56146a08ac3f309e20454931c6a908fd48663db8900a227178469650398302444a797c79105de0bb47054e8d8c821e4208ac3f30b6a0454872831507ba1a1493f864d0d36489c9118e8d07fe0f14168828b04b649a2746c3f30b6a0c5429d927f0c9a488c34d8641022a43942db85350d0a210478890391d1a109c03c813103024a1c7974e8da44e010c1ee84130332498c90c825b1d1a1b5436884cf21ea25247ff8ff3108a240290cd1fb243149565e591b8a073358c92a9039084d) (ReplayFast.packedGroup 6 0x28245dd89de842f094c15691b300bd0836162828b071e3a320cec1c5212a4adc0074001833a09140008cf1042e16642ce91bf264a2bf46e9839115e60a1403d924f0c821aac1064217833a31ac10b4b8fa3ba295210bc24500023d540e2819d022a2e3c10b85e7001a43e64198df29a4b27344e28c8b138d085e0008245033a33c47aa85a102560714864846d0d0a1a9c35686a123a2478c02e83db042e17845efd1c1206508366b1820c842f20fc7ab80bf042d2e3e7aa90c917be178c5c74bdf9eaa2f7a678c001033a091408a880919e246fc99282ed21f133c67aa90c9038a33c42f385e3171e0bb4692800c971f005c34286a70d4220cc45288f7171e229a678cf55038a11b434286a70d5a1a845ef82ed0736097400685e123792f7e35086ad0d4e4324342862b11f223f445388a11ac63d644844001833a00042cc84e523a1000608a8245243233c40ce82450d4e3d2c2d083910da61d140008bdea5d70e6436a4cf1822a091471c880917bf067435382451e96432445286ad11421a84453846d24a23704455419d822a09140ce8bdf24321a14678926309ca4ca290ccb1d0b2e3c12879c8ad121136ae3c785971b5538e61768e3899e333c435786a90c9a19045ef819d19e2091408a868525d6218c87982ed04c639140dd50f3a12a488c90c922721e6165c98a839ca1e7488c86481c521e624047b688aaa4331c7c2f485e31aba097c8f391fb24314bae3208bdf033a33c412281150d0a4bac913931709ca165c782910b176a4c9e911931585de0b9c98a53178b420e4436a52eb8c824254122871f0bd23574368825f00e6238c5da4f0585da4baa6aec5e905de04cc83c913497bf1664272926317be067498b9223048a073412d859d026216642678cf1022a1a146ae92271e0a0e6c5d39299264d3c165708afd078a0a140f786291d363c140064bdf848a06740e6825b0c821b443268bdf264f1d241454bdf833a091457e8bb483df395c480419d99e24cb49138bdf033a4c9c12281150d0a4cc47aa85a1038a4ccc99582111012306c79e83910e8a1d7c99c800d09f217848fd933d267e24bc4b78a5f141629648e783ed07de0fac0f78c8aa67f49b43db533da44e299c87a933ba5a21ee299cc1f305694cde4d5870f13594cce12293311eaa0714678932d244e2f7c1769327022a11b434293330736097400685e1252f4a5c9345333a656498c02e9327265a480412293311eaa168409581c50b8633c49138bdf022a11b4342839107b60b4c8f1920d266e178400681f326654cde9139335a3f64762999cbdd05694cc6993924ea65f494472b4afb9392297c5328a0b15f62942996cbdf264e091408a92cd02624cac7a58a9f001a1cb412e81f305920ad2995d32719e21aba700c72d106e3802994d0c9120222ac01487971cf61ee2993c2450c822c245ef53258b32167427293238256017a8d0c9df07d628225efc245237e3d548648901005204544558e7b0f2e2f7a73dc03700720ccc19d832f121133c6122811519e239ec02a91a105da098c006932182620e8a954c6a3255146866788621048a468498f88cf0f214c5e122931703994686678869b048a01543108e7b0d0a49447a5847f202243240e286d5120222ac01c8037073200a48d0531f85de1e4298ec0291ed933c634d82451e961a1435190c9235233c298dca5f138e22b44ef4c5d866e3172678c46d1156229447c88a10c1633c298cc5150a321a0a98bc3cb10114c567ca8900845708ac15a4d9b9b3622b44ed51a1a3421ee273ace7513614c4e50383eb13b94c468d087bca5d7098c1d14b8f8f5a2094246870d171d482e4ed8a0507d6482a925ca050db62822612d1e7184932065168a5f1902291a908c00d03fe4842664ca5b145e332450f5211a4220032681c9e114160fac8e746699a0627ba122c2450d4219a267dca41144e173c9254669848a4bac33491d11e96016c02e84f1261e16142cc85a1038a3b8c2fb801119f601ec39093108be701ec2f9531184ca1b4a987d2ab0a814c361028328a6174ae482f530994d24c1e4fd919513994c1695591671ba64c0e03c91ec9e4f27ec52e8f2713654c062e18ee88cd3091408a93030d3a3d2c23f805b09e22cc495587910a8219a49805303822a09149758f4b08fe493c02d84f1202217a42f392ab1dc614342a08cfb0e6e4c063e18824a5ff29344d58a07212e271297ec93913c54bce4d48a0516e6276a975c6a70489340e68189a6966316840e28d9c848b2cc42da82450d364bcc91382450d524bac92689f6a5f724e44f052eba4464baa6c8c9b11492287c6c88a0ca5d7489c03392eaa5173b443f9928b13f626dc6e189e6a5f328545128a431a1e2912979c115166214d412292f323ce4394320868525f627dc50e8a59145a123435489af25fa27840f3893914164be43868664a5fb3abc3c88de105d20bac03952fb822a2cc429a92f323ce47ec582c68516094be641b8fd51052142c91d52f58fe64a2c4db8d2113cd4bce7568e370a2e126a976d28b254a26da937c0db1a592cc6122869b166249bc97692f325e94bde23e8b2f1ade282a97aca67182e47c2979cb31244e49bc12292ed10121a1423e8b2f0d523cb48fb87b925e31e5c4db89b91e0635ba8fbc9fb23ee2732937c2450d3649ba7eccfd90f2149be1228b3125da)) (q (ReplayFast.packedGroup 6 0xec01b856a83df00042da8cf124e6489c87285a508da1a145ef81ef23f63ac42318461244e4a1c84641ef97be00042da8cf1244e13c408a846d0d0a091493191b30b6a49cc91390e504b635c43c78629049a04cc0f74bdf800216d46789273244e43940b0811508da1a145ef846108c6168c35791fb1a1e3ac69428ee09a1f0b445588ed304f64afa5efccf1244e00042da90e50b6e13c408a846d0d0a0914931910f1a1e2f7c1ce839b0266095c94d8eb112012f7e939929905da0bbc5ef8075206601c476d4d0fa21e096c71c81d91a1d33c600085b50a6a11ec122922319e135c62da90e50daa16548ee93270499343e168910f051533c689e82ef1d192eae887839e94f31eb4687426988aa1f14227416184d200042c9859109e2169408a846d0d4e1ab435091d11f9e431c00980150a6a14ec87285b507e605842f291131e421e4495b8a7924a20bc46cd83190f9e20fc9454a79a402094c819839f24a2314a1f9c8331dc5058600082690d4e16d435686a108da1a148de800104d21a9c27885b521ca1ab486391d10d42164408a8a8715620584769870d0e92096c13d85f702ea11541f9464d93d2268450c89d3127227f21f9d1b519124c22192c73b18b109a61f980010b6a14d4833847b239a118c22f8015002613c41348ead0bca49cc23686851b5215a406f8791064a3acc949922724e109a68e680010b6a0fcc833847b08c6117c00a801308da1a141348bab0e5a1e448fd927305e2316490691e70f6d09a623d8685243a09a431bc6a31ae10fce08a80010b26439412682e709e216d429a906708f6473422f846d0d0a0fcc7568f1904a60e7c8878cf1108219321f9c1150002164c872824d05ce16d4833847b239a11b434291fb0c6e2eac129839f074a468c939931b0f6e0fcc5324637a0ce004c08a80010b26439412682e71d92468c27885b50a7614d423d91cd08c6117c00a85a508da1a1431b807702ea4a5c35191e3221e4c6c53c8db914c9478e939868500861abc103810d0d060de43a284531cae47865328a5f1b732f545284637800216d487284f10bee18dc140910f1082470231bc0010b6a04542c990e50b6e419c23d91cd09e21a141cf82771b721a8c31b51cda0ce00042c88463256e058400785e90b6a2ac4872827704f6096c78c847b243a05d42d281150d0a3b4c22a908da4e6473453289cb211a28328e6d2732515419e0008115048a419c2da92230b2614d487291dd049a0bbc2368685227a47328eec2ed04ae0e8a8e6c073175648d289ec6851d1a0bb417389011c16468c8f0506780020454122859120ce1e3c884c20d0da9419e2c983a3041b096c87240018002118410685989e3317842f2800e98d716148894bdfa21e0b0c02f420d841a31ac08a800108c20834231819d0d421ab4353846d0d0a2f7c2c287c3237a3b8e2f385e9104a1cb40074bdf841a00042308463033a2f7c35392b09b3727e4930806697bf08346358001041a11840e28ee308c6067435086a708da1a146cd858517bd366e00084610b4204ac23b805f08c608340e28ee3033a1a8435686a708be11b43428d9b17bf2f7c8f14ee38bce43e40074d9ba2261e441628253071e4a641454bdf8d421ab4353868517bd310636d8c46841b0004230820d0b312f9e169835f089d0fce63b8a508463299452f83f314a1083600084610026083411885a1038a48b2475d227255d1936231845f0bc2179491d9315001d09a6913846d252d08c632685e7000211840e2800f0bc60054231819d041a004c2d08ee300b209a40a392ab08be045423d872d11d60b2415a822f046207e48cc810b227923ae939846d0d0a1abc34182051882468c464d1fb24e62f9a326c46d022a00041068461038a118c0ce85a1002623ac771814708f6193402c845f11921a8c42091dd00f61ca491d929e9193485c2e1846d0d0a489c16091e28c9b2324939868518820ccc0148f188583419c407420d841a000423184610b4249144044217901211dc884420d800211842d0812b08c6067410b85e3038a179c007820d08be045439682c10d060aa43518b4908c21684095846308ee017c92291cd09090b0610691e70e5a11b4342847723f61abc02f82c104a60ad40fc920d1b3647f2106c47900be094c326820ca39b4a641cd42c384a60b0a10bc00108c2118c0ce81c50b42085c8e686a30d361a1493e532f93c20fac505532d940a2eec4ed527d88c6358c93e89c914ca297c52889af2657072465f527da4ce49f231bc01503b249cc236805f0516094c00785e1243a47ec3db89c914ca297c5288637135d473609591cd108211dc887532983f20ad28e6c47b0ebe1d1408a93291b72003c8e6847700bd47f64e189cb07ae271a8e6c25304560a2a6dcd223244e1a142f091cd23fa36e2994c47b0d5d29e678c8a7906820d144cf51dd801e0b548e04217a3ba000423081c50b4204ac231847b0d46045410b9245871e1e4210bc01503b2118c22f821700be13ac6b19245262b1ca494fc76905461a0a922c015001e48661039318842f118c90c82c5042e0a2a90cc00f238209dc1cd82e7126a4c628eed227000211842d081c508c6067423d92010256170c23686850d5e49a48ee800f24760b2494f51dda38211dc167805ea383142c28c8768a3674cbc9064cf1a41a489c939924495fb) (ReplayFast.packedGroup 6 0x7060e08c17039a299c35489b3141e0d5c3428a211886292a475d03723f507360e086fd039a305c3548379244e1a1489a88eb25e247c289ac6fd0c36195c7d888031e020a1456750f381ae00da852c14d0b4540de2b78d771d6538c664090e51a292c16292857d122b270419d89d88a4b26ec19d89d289b7213444a84da86b70d441ad897c89b712cc25a84db0a490de632481ee83831a141bc86a9244e4b94911922703822c1453241c1a446489c0e09227244624543db8e3106a23c4a718d2231c612cae8878e568c970f1431fc27d07350de60e6864b0c9218fc37586a90e021bfc5ce87510eaa04ac595910f1d5a0de472bc2e723090de6887812b06f2060420090e50b42400c00784d486f3114422a819506f12cae3428ead02562cac1738e57073a39ac81b92111def43948014e57809a05542a24b2ba446489c5958e571dcf4cbc5334ead82563206872859c9657488c9094a8da58a28b22cbc61f0c3a1aa43428597082a101458485e715192c2620c8415082e002c8794a8d9d62488c03a813315c2168c2d28ee712e22a348fd92811e5a1ef2546ceb116523ab406c856f1d8a1ef49404597a446187c3c786a90d0a3abc2f385e90bc6479c8fd8597106e37cc893862f04124c446f045978c3a1e3c2cb8133049a0e741ed805b02b2135486445978c3e18743c780731dee165a31bd13515c1165e7588ce320422cac4a487931519082e00086570b2e1aa41058b0903ad082e3548aa924460734342827f050a074c6a28a85041644f48798eaf214a206c41b82b50c6e0dd46408de0a1e7105c20c90f2a27b44f454f50f3a44640844aa8b2b25063f5a852caa9150a3ac46a2868505863abc0bd91c10bc637cc8108b2b1fae47ec1a287bca03b179c5754597839a000432b85972039420e50f848d145d165e87286a91552488c14281d30b2e3514542881f082e106496a8791001e0e5482dc4cb0b454076000865721ca1aa45549223039a09fc14281d31a8a2a142cb841708324b54007872b09961da428489788b2f0b0c2c98eae839b00040e685970c36195c1c38fb18c361aa43a28aa90da10e1e1c388029a4b104c208800c990301d4038807311564b8c8794597839a1a143548c170b2e292c4d98a67141e0d5c6218a208b2f48b430f861d0f1e073460b86a90d0a165c52f89af14b23d644f08c8b03be3f841ee91ce8b2f48b430f861d0f1e073460b86a9244e00043428f2d203a42942da880310121d741e683cb00be13dc2cb90831a4a3ec42098c809f630e8c82d8fe09a4b395c3cb89c513323ec469250a58bc247ec8e2501d8c3e18743c785b515c220242ce8161214a23e4453803907163d64198901ca45b48b4578c2ed15e148b635481cd0002195c0eb8285241b16d44044d4585de351231bc1d7050a09fc554839b05860b9c0988636a3fb16943f751e38b3a166409584c500bd3db609991bd15c12c164d88f6d139518de10582b5001d073631b861b19a630943548001039a2c148ee813103023c140c0865705872aa416181d6960b073431b86a900021a1430d8cd3184a489c7528ab10daa165c58281811e0a4c9c1d14b05a4460034005862f1eda22820e6c6370d520004582861b184a334c8ee86570262186c5548ab10daa478c26481cd1552478c0eb805f05da05641d051e3850a074c1d082ef120147760058b2aa16743940e64b058c6e489c3428b0524bd415e17390b2960b186c3548001160a15bc7528c251562126c2b24cd38e46415a650c9710ad9324e0078d2d208d309626787210d9d18de31b8a210d0a3f4c533922719a518de31b92270d0a309465085c3244e29dc64990d914b5324e3db87750f26324a612c6370d52489c34285e10bca30928e6c7b70f821e4c4d8835b132930966128a59135e297c64581df03ce27841738d6321aa3d8c640c4110015309691187b71d66395c3dc8ca71e5518de913868525d218dc8fd8685244630948e68c8114b14736342925ea11b1c6442d46378c6e1aa434292ef244618dc3549227252918de6b1861d0c3e18dc8b7908ca37b093487251b390b6221415f513d899601d2889c4cb001d42360b0856ca0cf2994819ca0b1a42272277bc61d0c3e00e47f04ee794b626c45328a0d17370d5c5cd4ba3850a0f6a31bc971174600ea161c285073d058630e861f006d045652c8c9f14bd00060f786a1022a05847578000848b003c09885a2800300042da81ef02c2000477382c3048a4aa42788fcf08c2168c0a68d41002604d459d921d0d0a18da161cee71e9605842d1813103de00042788ee71f9e14d42b2811521ca49cc2d2846d0d0a4aa43519269249e431c8fd80151ac60764819910f05a20b0c00787270a3614743ae8455030a3bdc3028a46a06749cc77b8a65148e282c516808b13c13b9e34d81ee9b8329644d78a511b822722771ca0b077a2722770cee71f393b6e02192c69d93268c5148a2b13aa079c6fe4eb1805229643d789e08e93298c4e38dc3141107be0b081151d5e07bc0b0800109e21a9c7e791230d5a16d42368685237a07bc3538f4b02c2168c00084f10d5a431c8e885b521ca169408a8a8715624adc94387210e9209ec007816f04d249449458d9a83df04540f781611d5d33c6307866283df000429a816109e207bc6788fcf0ac935c650d857d1489343e36d8a0497bf)))) (q (q (q (ReplayFast.packedGroup 6 0x4912861c5a516ad08ae3ae87510002310c1ea822a92cf0b9c86144b592ce12d44a950c3882a449c8615285801a003c45251bd8b2646f2464d285120a23226d9c70d0e5a2554006800b001e454c47b8db3114932b6286800f19594aa680e92a8a55f106c41252a990463abc94cc72d083a338a464c115250a2324650c5e321ea4074757872d1926178c0be81791942168a942c115250a178c41788c8a50b04544179273250300a4940528386d6115a938c4171d3601ca91cd23924d31674922d1ed0a89232601488c8845701cc115805f246302ec2a2422b8ebe48c412a822aa463095424251f1a39e179c2944fa780b601747d351cf8e3e208a0cec62709a2067289acdab1d5d43d62f188229f4f3e9c02f503781b200da7d3c4c91f4d3e3e12d8f8f156223f27ffd2ab0a893f1e2a0853d09f6459a7cdc9b706a626027c7c25b1a893db615481b1041d3dae09980749e7716e44014f238992442a78ccaa3101135e6503834d1389328e5f590b28377098c0dd4c878ed23f1c36941c1988e273208acc87182e04540e092270d0a328a681c353132d328e5108a6724d2292a643c1c1022a43d453392270d0a4cea574c2ed07412b461508768954f0aac1ce49058b6a30f47a68803172237340a5914e91a74b2c5124747801e3ffa2f9cc3f0e463c8a08ad2270be61d1c52c8a5f11a60452480ccd7263d045608a8c1b0b6a17cc3a391cf0382166470b8f4b0ea247c42da859d0a8a0284404853d0b3204c41e5910b071613ec8f184c10202041c48091dd1a0607cc19748d38b86328a3a3c1c10be6045491387470b86234c5268ca3149d234e2e188d30fca306c16048d38f2a1a142da90a90ea224123a3c1c1244e1d1c50b8685148215f499f4747822a1a140e085b50f2a489c2cc8f4b154d17ce08a922711a61d1c2f98ad10dda00046438ae918861d744014ae98dda321c8864ad193ee2db479d474791a604540e092270be62ba43a389f118362db450247478dda00046438ad100b601742648c4321922c743a388a50c4e467a643cacf0b22164c4754ae98d0a16d43ca86ed120b000455348eb8796096c943878f074117ce2f9811491a704542e185f28e170d7c31b8cb525a517ce37680010b6a16742cc88091aaa200c2a284c90e8a32cc6f483cb23d90ed64f782db138107be50885cf14290456913811503de0ed49228a648a9b35e450d43b583de04543429227038249c4342922703824804407870f1ae247620f7c1150382473c9138685076a29645288a1d14ca07bc4fb85f3145a47ec24687d510262db45c983dd141627842a685588be70ed40f789f7239e489c08a8a650382294493985f3148e28743ea8a59173225bc49788e910262db45c983dd141627841af8bbd1d6614840b5463785d2321a2f9c9f70faa169487285b716a6282c378880f10262e4c38683dd13c231241af8cb51202189c2688e6883df0ed453287d5022a0704913880f10261c341ee87b902660bbc9168f6d049a17cc872863703de05fc385858d0a791ee674d8f9b12021bc461f84d121ca402a1dac1c1244e1a141da93348a9b18f406081df00310ed6913854d240e0454407881307ba1c341da81c1239e1a148ec857d24fe3acc5b68b93140627641b58299206e2ef43c78e288d773e3c4db454d876a07049138685250a0ed408a81c1244e1a143ea880f10261c341ee91d91d3615f48fd8f6d120a189c26886d717d6098478c90b2896b021c0408957091a12d20f7c1ef1e960ede8058c3e876b04540e09273239e489c3428a1f076a27a43ea881317260f7497089d30f6e23ac1af91fb1d6617842f292e303f22ba21dac1c124e6489c34289bb0f6e1ee48fd8eb306660d3429280df171627f214cd1fb1efe3aca0d1d10f226905ae1da8f6a822b070491386852506294453283b714be1b6c4e48115011227da08ac7d514be1bdc52c870f0c1225bc497837d022a322c4088501053205ac03488830db6068c35d43b7a50629940e08a5114b218242e19273239e489c4e4854d13ee0edc8728c811aaa1664264805f024a04a448092930db202221dbca59244e09b452389f712de24bc4748b570b5a0eda2a6c9c914ca1f542e1868521661bc4167800111a6498c94c89e1074a0f1414282d914163b9c53d92310f1a153417d830b145a02b40ef908925914a7e2d686e519fd42363868d6e9b5f1c646d7829910210ede3ea85d30baa0edc7b5884f211a204294cc25b1a8a0a2c4805211a422168a1dac6e7076a393294bc07509a94a567a58544a52718a461292930019456600a862722b14a4e391825ea50b49a452452838382170c939922725031a14475c7b70f7223ac582428b839e0964145527d8c4e13445f552719432290c934c57d23b1498e31384d1184a334c122525f8256168a1d8c355076145ce56782d122e5491652c8a5f0e1e36d2469c2e711a648b47cd87210e46477491dc131246b09346404f9b9d3624043138f9a91a7104c20891dd099e1c8446986d29edb04cc1778f6d16a20e8c2f2826100153a6e31482ed1d3548b61778f6ca427104c20891dca4232c740998900a39f07043574ad1a2162b427ebc00b1fad3dae1db8f6aa26b0e741cd812b2269308e3138c22a30b079438c8daea26b096c02f4db1806600c43314c43899213da580c2bb1b6107364d48b0113b5) (ReplayFast.packedGroup 6 0x293452d8799176e46d40334cfba5fe27ca45dc1c1022a2f1435688bb14d22edc95f48bb838204545e286ad0d4e22ec94c89f891771e9c0e08115178a1a9c5db88bb19f6481c35686a70d0a1e6494c88c7129627ac48589e913de279c2e792c5136e36149658feb13014b2e2c58f5f0ea2000429e92c78b4a4a2a962c7a71c494aa67d78986917704540e087a7178a1ab435388bb24a627c245dc11503822edc3d38bc50d5a1a9c45d925313d12ede2c2854c9177182408a883f085607045e292070f4e1ab435386852552231c4a589eb133a27bc5db848d0e3226dc6c288bb13023d7c96248bb8c1200fc1a78c7d1176386c4248222a58b3e344e752a9822a07043d38bc50d5a49ee3539252a4f336843c6523d835200e22a6d2790acd070608a86a7038227cc5268a5714b61b6c04489c4838348f408a86a71bb21a140e08a6914c24984921927b14d2448c2408c9e838348f408a86a70d5a4aa42a681c0a57f46d498341c19dca07044d9454d822a1a9c356923d0f4e4afc3428115242e1a9c356923d258a4b1c3d381ef0a994b1e3878685022a1a9c356923d1bb24b1494c8bb78f4e2edc4f552c58f4e448c2408c9f257f494c4fa52a994aa27c494cc7a724a54a0600980e8a4f315944b89050a4c73c0c4e6524594361c3c51051c7a38e295291ec1150d5a1a9c3428833104e328480e88230e1a1cb439f800119a616cc2db8cad083a103c0bc91a70b4612e4581923d1d912c0e5268a571606296a91ecdd921a547c64fc89b125fa2832869cbb70c99385e2da8e169e771c1c79d4ae395c618f282dc337139141462cc90510b4540ae206840f23b93f8638481d30cad3ec628984d49f4f367493c8ead80b61352752ca45031a2642612c07924792b5620d882a951b01e400984cb026a168a49cc27915611d7e2678bea870f4a64413426f93e20eb4502426b82e605f4089420b89922b520e7c40d081e338a08ac1cf022a082c0e78c25022b073c1c38a1d14b2045413585e3145a12346f0872d23ce17a42f386a9135e0de43af825f14be183c756826f10491d7e41b8a0b103e1d7c3a88a1d0bc628b42468de10e5a27dc35489af0d0a40ac52f860f1272278486982b51d4a1e3c30e861f1fc1165e7d38a5884d7045478d838714b204540e783790b2e297c3078a1d0d5226bc1358fb11d62278482d8ca11519416e1c3811504d63ec44f08eb114b2073c4fb86a9135e20dc49c8a0a9f633ec4757841d23b93ec620d8eae9f4f3ac497d426b822a09ac80e4ead9f1a2782135c1150e5601ec03c838714ca29640e7837913ee1aa44d7883714163ab48f392fb106e01ec03c85971d5e334c2db90e504d61e4493c8d9d20b509ae30f864304d60f542424ead9416291c4fb8e3707ba107c7c88993159f0d5435a45978c361c7c37590d90cae3ec44144387839e2b3c756820b822a178c1c386a906f240ac2cb820b0e022e748728ebd0a8a02f42c64597822a165c1c3c6fd070d3ab60e78acf184b04546c88c25070f20bc1c34c25822a36446128597041536463808ead1739309630d871f0dd61b4412d90b297ff186c6124acf822a3c6c08a8acf039e1aa41bc868517fd097e30d871f0dd63e9c8f886d104be4b5c7ea8e0104c92ffe2f185e90bce00a48158d9114b629844d88a1f19c628bc307848d0e5a2ffc82e9244a057186c38f86eb1d4a1b425ffca7713622ffc5064d918bc629dc8e54acf839e0de408a8d910dfa20bc5898ac1158e2bbc56785b90b760a0414285290cae1da430e872d1d5e32b426a902a9b2304546c88eae82df05bc0a3850ca26b139c2d150d98e3e1bac4644d91822a36446508029039e1aa41bc8cd314ee16dc5ce913521b2296c53089b1143e28bc246860f255249167c689e2a1b300a434290d8a26b1c7c4644d91822a20dc0e786a90d0a36443c9928099a716742a2817923d9232630d92050da208ae45e8656839f045411581cf105e43fc56787052155073e11588c9022a073c6f08cd3106e37ca669c8c9022a08ac0e78de119a62bea6aeca971391334e66987511be5334e130872d082e334c89a86d28f73378439684170f723574908c2ef2379073e08a8eaf119204541158417083247740e7901ca14b133c54490a51541473e3eb89c91dc641d2651c4cf1945073e08a88c9045629945288a59082e10648ee8751239e297c36d8dc915c216742cc913d02560e2c1cb84c100be12140e789c9188e26ba8e7c4cf24c64842115c11504563c6e4178904962720bc8e7422b91920454115883716263abc6f08c438e5a2092589c8c904560454207840d23ba20dc80e4a89987e30923aeca8913c114860bc92688457232408a822b1d62479c2f18eaf0bc63e444c983dd148e282c4fb8f9f139108ae46489f714ca282c1d68a5118ee08aa137c41d083640748ee422b919227dc08a8a5f0e3e08ac8e78825119204546f085e70b863284516871f148e282c532927314a229644b7892f11d21a1420d82a50556278450e8c8723f6123466c83af0db230fc290863d0ab214bc09d81eb0612210c78d8b1304de213a115c1151192297c38f8a5914a21d443ae85e90bc6207c6f092930d5e28b43af87510d0a2874246863d03be0ad412a90e522b208aa3aec8c914ca297c3a8811500021d7438f90c31885449e2c6854298870674621859d1bd2)) (q (ReplayFast.packedGroup 6 0x331433d540f8a26143c33d540d8cfa145c33f53f1a8164fc2922d24514314fc669693f0a8170d9c6915409a7620e6aa03c27d1a89501626284f6a8072a9c6a282ed00e5500630e861f00e54ffe30e861f00e94c466049311142d4ff68e38a94a6234c445264d0f9e2a46841f58d0ea7f70b5413b828107354fe614381daa7ef03244c153ef946227949f789cca7eb00547c453f38c36096c37a86d4a7e30b9c1b38cab0c260caa9f7cc1f132d4fb60208242a7d74f9c32884e900bd4fa602683a0a7cf19541438650a68328bc9a08a5aa7cb4f8c098922d1e0a01c29f1c07700f24e2a9f0c3711c9d065e1658407032d4f7e7fa917b20da25529eec8e5125625ac55b48dd91ba248c4b18ab6a7b700ec01b856ca75b037c1b493ad1efd109621292e2a7b30b240fc8240a57f4afc4fc53c38d5a4f0a9ebc78f06612a9e55383a0a7ab296c4e58a0d136201bc4f153d383ce2f1a9e8c76d0ec60a9c16a4d539aa6298a9e7c6db138d4f360738d2ca69b296c50689e3269a298222ec2ed08b94f2e41c90b8a7934f1c9898812a76b15942b3897127694f1e65d8afca78b2e7432852d9861a225c96c53c386e22f229e0c3671c5d365e2d18d970b394efe0c68355007e03e29c1d383149946962f085e52349348e17384111a454ef619a833d13314eee19a8c5aa773075432c53b7940e267c7ac8a08a76b25842d153b38aca25c42cc53b185120f6a5f7c0df17dd4ebe3ff910b099243229d6c61306594eae01b803906594ea61f58e76832f115c2288151032d4e9e26785a0a74b30bc3b653a3a1f220cc80e938f22a54e862e18cbaa197203c3ea8a0d2196278a47ed0c911f94e3632b80010ca53466047800f1a5a408482b8d18a4e343e4419901d271a49c44a4539f849a099a9cec2e70651432e53491bb21954e6e81289ba8f130cf40f38789178d4e664d88691143d4e5e87c8833203a4e3c7f953958d4e0bfa9c9c6071ac54e4687c8833203a18bc9c7c5e90832209a79dc5af0bfd3c067808f3b221549c62f4882699570b9c6555079a4e20bbc0999078a71b105c20c8948a717134412252718e6e098493886272713134436b4d1785ce0cac68b8330a70f0cac198836704114e16409880f07ba1c3474d525f99762982544c4cf24be2a229c1ccbb149d4e063ed87e114d14dfe41b937f203a37848158c42a6ff20dc413901d20554df62cb89ae8ebb1d744fb42ff8c360bfa9bdc60925e54de62f385e926de3fd29bbcb6d14054dd669b8986a6e71aec4e652bf941a4afc4d84ef99df228ba277c4ef0ec9339e2068ce6a6e310349b6536f88364db64198c42a6d7336450a53698016003c00688f6a6cf3fcc67b8990a6cb0dc471753638c361bac902536185021da2958c013002a0bc28f7c76509de1daa787c52d0f1905ae3cc816a90a31c5442840238f32008a09cc01102712a2e20d8a8a91d7060478746fb8df623aa7d3cded1f4d46163d39184a2ab189c8f74d338f2e34ca6cfc0291b3d07c602681f09ec70bac7b150e9860643a276ad1551da9496639790f50c4200945c288230bda184c34188f505561b5c90284e91ef105067a7814080471b9c01151f1a56214f287dc77924b13be63d691f084bf2ffc12f4c89901a322211acef9046904e687d8138a36702148d951cd805247327cac0291f292f860148be0a3ef00a48fb4a8b8e762a2a9afc029027d454669691509e1f01dc7874acd8d8a2b32661c5eb1985429e3ce90a69b0f1ec46c353558f4e4d527d3c2e71f4d42962f390a4a30b1a2c8c253058a764c128ecc02923b1460630791809a67160c6995169a2d2043a9aec7af1f1942462f19090a18b0b7c86250058aea4012422c029108917ce02c85f2a4e31cdc9384a99953235521a3c181068d363e0148d8e83e30a240f84cb78c4a32da7a4c61f1e91351e2b88d469dfb161c77e50e98f5643a244bc7ab112d2b760148adc9cdf00a47374eff840a3bfa49ec02912793a9e3148ea6963300a458c47bd80521ef23ddc0290f753b861be8ee0a68710ac9a14fe18c3e3f829adc5b50a7948a628a92289eef01ec7bb4c018c323002903c80d240d38764068e1c955b1184556404d851201329acc083010a10ca7d4c6f31f514d5e2e881890bfd07a60f48660a6ab0fb438c8816a6a71c440f68dfc995b10746564bff8dd62ffa953d2a713b94d46140934f8eda39f42944bdf8ace186c37587910ca6029c0d68bdea69b0fac5e54c798a5e31e29a5c5cf19754d261b787cca683287c9a089e2a68f090c11f82c9041d4d165548ab0a6874cc419f897ca68340544ca533f837a013a99ed2b7117a1b5299dcc2510554ce60a98182a66b1e440d68652a667406c4c5509f9fd618f40de909ea0370f7c80d5331866a0ce44c1501b85c2406a997c34b05f54c9e3458cbea63727ec4fc89cf13de022c4f3531589ea13b43b653118d2226a297ec1150382375c2da87c30a82167429e814900022a8c98252fb80263ec42d152f1866e0d3c4bf52ef936e41b44e652e9893a146a91cd22124714b9660f898aa5c314f496bc5a525e94b5604489cca5a7311c4d152cb855e083a869c9f914d229244ca8a0d139648cc7cf4ec9a1a63b22962d2f313e14afe5b989e2a53328546d38a10a50b372c5074bb780164a1245dc8351805070608a86a70d5a07045e288bb13e6) (ReplayFast.packedGroup 6 0x34fe8b3853c805700ac2f18b11224620cc69f4909a0a213546cb805b1a81143656b872f0c42117483c82ef1202378c63c938a8507179c2f4943c848b188ca17824480570a0c01589091bae20cc35087251ba250fc41188250bd2107c157850d282d375e0158833203a1a84392938f194132b60c5842e994337c48764a9f905605e46cb85a308ca3b1a546c73926751f1631184988f8720cc7a8450d8d02188c91443258e4a2b6a141c02b1a9a0a0c310872f15ae25746b18de309a24dbc77d428380563534141836906ce0c9430c869d12ba510c01c4325850600ac3e18f4b153e1f142f385e9248e0c9402d85b320224c3c28687c711cd0c9623f90c7064a31e23e2cf4b159e493c3118a8d22721e4441383170f8a19fa54fcf4b005635341818d630c46431c92785b30bce17a486480731a311f0e1b4802b0f862a7c3e3943f11ce32842f49434994300ac473943f1c62209c02e805919592a7e015853d0a8645f42d984fb05d6027c54f85e70bd2002c20d8f10953f4bec56d47c386d20c0c015841505ce1f0c3e3943f271e239c68c47c38a7a45f48de922c850700ac6a68ecd00821f0c30c869d12ba00e43e6847b1f12328414147c380563b343e18f4b1f6e14d48b38599038a2a7c4a286a1248e1f34662881f1ecd1f0e0158ecd1df23dac3e185e70bd21a843e6881f10364b8c1028e6d2619239e20d91148f8700ac88c87c311cd35361748af291533b246a647c38056242435287c3287e209c6eb8823227247cc20e8387001622a27b5c02b0fa2150c8be82eb12ba027c336832c9df310546b182e70c4a0cac89d8edf928a4e7a766cea100553b268899419252d36a617391bc9153228445288a91156226c48883551d3d335e1a4897a850738c40ea824305061962650c5e70bd2207c97181f9065e0ca41758ecc98f3179c2f4800e805720cc0154acf88be493a480c5e70e6a133c65185a30c4e3daa440c199029e438a43ec60926b921e642781c318f10bc6009801505e23b3a410c9d9266627ba1f9cf4b0b4109be3cc8a2684bf162c1b940539e9609bc369402b805640741f9871f178a20942f483dd04be1ab485c8dd10f9a47bc8d3858b06660b247f99153001e002c006862f20420324029830c84bf00ac38f882507ba2f142f483f3203a242412f90f912ce49c468c89551fae469c0f3830b0c5d097e015871f104a0f745e285e9203a2414358890904be106c7af937926ce338c4a4874710f23b7a12fc02b178a17a412f871f104a0fcc80e89051212335c15582a5190e1b6437890e504de14f42c5925110fa208477c487d940e279c9bd8eac9043513480d86091b9627aca2589ce84df3d2c4b286d680574074137890507e600ac2c5903f1ba21a9c410938f272224044aa800f001a338c7eb8bb7188223e2410c3f30056162c6e886a70d0a40fc7af826f1212335c386944687e7328469c402b920a09bc4848821060642e4015938f1a3100ae567882707e6170c2f4937912922554005800d1fe61d1c671936922a63f5c1d6835510fa00ac4408579091a18bc657879b18a214bc29685af0b5a3eea567c3dd083a25247f9874719c63fd45678fd6904309bc48491a710424e3c68c93a3272e49c44aa800f001600349b4857901920cfc246939100a60c341ee88270b861562410c26f1212335c76486ad1b421f341998821104e17a44a48ff322a6408481e8ff49043107c41081790b46365c009801508d236a2764c9091d921a9c1b987cc9d9324241378cd70e1a24148d38dd9262247c42f4882702f2168c25c8ec9160547c64aa936922a640848098fd699af2b6c41285e9083d09be48489051be61cb49b7936d242e43d415291ef0d4e1ab477c826f0b1647c492892d684df24244828df326de1cb487a936d054a47bc35686a700ee335c3c8826f2892405c6ce92cd014602fa80dc98d13b627c480d8a26a89b263c51489f320362772a25c99d202627a2a24d1ef0ed20004294854509c64aaa137c9051df2485c1374ead940e27fc4fe899f2026274266bc6ad0d4e511466b426f8b4a16cc294917f0db208d43fa879904dd335e66b89051df2485c92892d71d593be677c8a5a9d5b151495580bf08d23ab2a23cdd9234e3b2467d544592ca0002a21c47b1f121f248be52cda59a1512a1fc5e7170541fe809848d0f0e384a484d07f00fe20d480e93711c6600347eb8d2d001e002c9b48ff3007631ac00b943512aa242435388a528821824a1f544188160d8c79c4909906a0c044849077115550d63509434a87f12349ae8908a0ff20d42f490528e671ccc83f543d89323312a1dc1fd06ce337c7135439a81e119466254378e661b5a546c5a30b32053454654358e4a43b25cbc015001a126439d8b96a867126434042018c4a0bb4006920f0e760802a18c4171e4950be39c84930cf550b60268766a857109c9cf542980ee01c4177939ea84f2fd40065425941a0fac4f154238a2a146433d539fa73e0e8aa10c2a7054619f2a0fc2a9055a19f2a0ec25b0de21b426b0c1331ac22b82748c05b1d21506e8dd8550a833144c2878cb6a26b095c1d04d61a26a3582a0bccc50c262bd433e46b98fba1ae201cc039007619fa549c4931525505641d8b4aa827188c31293daa82301ec03c91130b314c864e182d913b5080633e820103624c848764cc58cfe))) (q (q (ReplayFast.packedGroup 6 0x2832141c5450a7a4aac2c680bd01724fac30e861f1136244414188aa90373c6c01585e3040247ec40d88f6914f1a1c45348f7949a285c50289c30d1a229e1a68be09037323c8ec86931431040678d85e90bce080401581150202477429f8afb0bd200ac2f3810123ba080408a85e315e218fc7aa847b219201ca31fc5450a7a163405e80b9173a4354328453f8e5a20dc16591ee820300ac78d92230056178c8fd85e90bce080408088371be625545f693688203178c10081011eaa459c864853f08f62bc400b88f7124a229a29fc12b040200ac08a8f1b0bc647ec8f385e90bce23e4181841505ce259c7788d1910364c4429f85290c7e017a29fc4771d2214fc94d48f98056178c3e248f594e61a345f0463f858a18fa454c72d1b662edc34389548c7f47bc3b3881f276218fa080c5e30056151429e858d0202041c5ac87c5a3f63b323dbc2cf04860a1c3b3453f85da003412e920f0735143652d8c8f14a510a69118ecc868f1a348f5432188a64b3c22b4315869a1eea141c2db074e0d3472542018402178c141911f06422a6418a83470d36436429a8bde862b08041419259106e188485285e31626447c1908a990e5e00ac92784290b6e43942d98c3f0a521b44624920504ee4f6c8a88767083a05f40b986850d460dd42b38efd0ade3b148ec8a5114ca26bc18a89f68853334c88f4347a23e1884550859d19a605e4549941686431cbc31085e32862328c55c9150850708042f182830c321c9434d8e3717ca2a7ca0b42838402178c3928e37050601dc54f86a312b10a0e10085e305061c9471b834716de16cc87290f5106e3c6c015853f22a2184c29484290a1a106c152862328261d9c6cb890901420a1c2b3908925920c8229fc5e300f6125c546916f115114362d984290c4619ac26a9090885338dc30985b70bc61a0c24a8d971b3a1e421a3c28304021c9471b85e324710c862b788f485070804392802b1e3649cc2f1943120362ae48a884970ada15942c38d8d12c203a42ce8c810022169483c86850d463e548f04259825e365a100c3210e5e18841008283223e208c54c90a509320a5433d8613055e1a8c3a88179083a1b446408259040d0a0e190872f0c42080401585e70bd20d1c71488f9176610a429f828288531cbc310842909a2126414a8613055200943a886d088531884a1b8ed305560092190c2010a1a1f1421486190f221c94411882b153e19f441b83210f6d2b3e88e87ba88531f142868429159e493c3928ec688531c946eb85b5005647ec2868201104620dc21488f48f6f20ac54687b70c46505a47ad27311ea39b679687ba8f6f20ac20f8a8d055e50ca214c50d0f8a2a7c10087b708512a7e03c8a9e8f6f20ac3db841b03fa43b428786808853143441587c5040200ac82885a3085205e48f680a90f6e21641b291268f6f107c54687b69bc731e43dd4dd78a1a08042cc8f4b19a6457a541cb97150601c263cc5250d2647225cbc6230c4a01c23e2c69b0f892a4e32480008f8b1a1428682010e4a1a8c41188370f89256603c8179083a365c2d180150c46119483547c580563c6c93991df11e914363e2869b0a191f1678d8725005647ec2f485e7040249cc3e290ed0f6e2a4c2d290e50b660b14294895923de1d9c40f827d056a08145cb8a1d14a21a5c4d74b979d921eec4d4834513b52a4e2f485e70e4a1f1487688f900563c6c3db82010a7e126434082051e2114fe02180130c4650e4763867d2556168422f82050a7e04d48cc83750b1a051c0854959a4e647ec47c91f5046a299247cc83720951f1601586a304021f1447ad37f14a226bc4fb89c9212e282a3e2c685005647ec78d91d88f6f1cec0fd867d0ce31f14340450d8bce17a45cb86191bae11ec1414485a56627ba100c50d04010d1e2f385e911e908063928347104608047578419080a00aca188b79090a16948fd869b24e6406c8d186850f6e4782260c6231526003a242c69b0d4616642ce8ae1222604ac1c58397090a189486e8959216a229448688ab22222442242d11311ea378c28784c1217e017c91e8484868f080434d85e70bd22e5c73685a521ca16d42c883470ce2002c5db8ce317aa23e2338c417242201ca1a3c7250c460d1c63c8b4904a60b143a882b5000219c42354e6d8bd2179c5cb82010d461a6c0158e6d1f7637840058bb71fae46bc4554fbba1fe37cc039883705de04cc8648aa71d221352736d0ff04021a6c0158347169220dc311927323f61a146b18e6d23ea3be2630c2ed119d0916630853c840308046a58f4b048a179c2f49427248e1c9466290ed1d8e431c03981332021352e30c847b15e23eec3c84245a862493c7a5824484030804a18901b0e4a20ac20c90ed207a44542cc8ae11a95445687690e5235241e2871c7bb23c141e603a81330b46141c2878681040e0b3c3b38289280d40f6311942ea03750c41819133082a0b9c39c923b1a313eee17780389a97503c312913c9943064c6a542018056179c2f482011bae1c9465090ed106e20bc40f8df10a8a14f4788858d05ce08149734f6b8a521d9a788d27323f639b47668ef994be294436d8a649cdb49cc7368ecd94e61eea764c6930d2a2682736ca5f239e29926f8d0e50b66164c12982c50a5250b41cf4dd78bd2179c30c93e70caa0a0c66281d718f211d46a0c1fb0239) (ReplayFast.packedGroup 6 0xd1c29090c30b211486015816f014a04045898a65068e27dc29085a5169d14860528101068e14fa0f9ca1f145e2e34529416f868e08040158115014a1c7c080854d02de38dc54c81f3093614840be8b2883e71c7c55084cf0b6e43948488c3f0a1207ca290c0a502021c7c71b82010a42324a2c8cd550b3216742648125187e37a20b7c0a50e3e08040158115068e05bc2a6c61b0dd62ffc61786530da212be3b388bd05922aa20b7c02b23f602940808b13244605bc257453f9aaa493c934452195320a949278cd30b6e16cc61f8f6a895f00ac8fd80a502022c4c91182011432293434991f4868f08040158115014a0404589871f21660d1c02e86f10a521d9c1678b0910550e0630d93e6868f1cd42678b0b12010c8668a859c858b2e8432842458afa2d7a080c1010bce080401582451bc2045429f42838c223c3a122c0a50202091401585e323f608042f485e70e3e045482e853f26d225541a38ce2848b20c478341478db21b4a080c02b0bc647ec2e182010202287452c8a2d028e08c63ba8cd8828f00ac05285e70e3e080408a81011bc21ee478d8a650462178c2f4811514b20a0c50e8a2d091a27dc8fd849f23ce27241228146850728743488689135e2944164861b0dd630bc3b3424588da296450e8115048a12bc28e876722620a846e0861b0da1091636c86eb1a5e29420a3c2db0fb62874516896f125e23a4611863f14a21824344878d028e31f436c8c3f027618d40e58878820308040158f1b0bc647ec911810117da27f45088a15160e26ea118c5b721ca16cc2c88c3f0a5207ce36982770ecd05be40d91f4828f4a4c03982450a8904d634687c08203281c5148a43160e2712052c02b02de4dfc09a802b02de297c0f98a650fae0404505814713ee0eb4861802b040216642ce8971022e15b40bb80a5228a38dc1ee8380828f04d4015816f03e629941008a5f020204540a385a521ca16cc1908db8828f08042cc859d15c24ecc4b881310b0e15b48a38960826b00ac0b7937f005605bc14181f314ca430c015816f050627dc4e482db03e6488c5058a65075a080408a8a4712de23a408085990b3a2d5c2d685af046218fc98284e51ba64a442a080790a0e16340798147026a017c5ce809104da1d9c42982cf10d226bc00e8f7105f5051e015820102de07cc14189f70202167453292230462045431f93050a8216342cc8a0b0252051c86a91711a2246646e58edb0db237d2141c16f005607cc14185a51416297c9048a64850705bc0158a0b040207cc08a8a5f14ca1f5c08085990b3a04ac40f863f1df235720f9c101105e385a0b7c2c5020208040b78c05106e209c80e840f192505be015816f0b6a488c16285a5020208040f9854d242e161c97a8a5b143e272c699899483e700ac0b785b524460b142d990e50b4a04041008115050614841908ecd03e635c2190cd9115e20c849ed861d08f64f9a0f9c7d717aa07cc502452182de08042da8a5b1492287c50689cb0afa1a344604283882a0a0a214c51d19810b160b785b5058a485c100810125fa00ac8fd85b321ca16949118429106e0b442908d27269d148641b8c0314b6287c4f189cb0d1a41a2214d21725ea23e2162c10111520b12190c1331ac24bec2d185070ece09dc1408d44858b00ac8fd816f0b6a43941628415005610a2162c02b020210a4141c30305ce44cc126872d0e5604c468c41f38fe61fbc69093cf240505be08082010b3216744b881f302de4ecc2b68587014a05dc6968961228a44f489992691a223d2a0b7c201005604540f981010b3a16641628283106e300c8cc816f260a374c95e8c070a8210ec169843f0b1a010c085416f8202167429088371e361674414872b02de49a42a2853d024a13ec0838320850700ac1628283020216647a58dd30a0e139423092911e3647ec10081150b3a488c95a8c251f4e34443c8913d12ca04a43b3805f059e39b2141c2c50202334c0158f1b04020454162828323f604042cc84b911ee20ac3868c8f16050b16100802b022a04042ce85990256207c16288a9906e416240fcf4b237e4c945ce87f58c3e074c32942c5820216640f9859d0262444c0958ae1040200ac08a82c5173a151429e93eb0cb213ec083878f02c24ffc91e832d12aa4da447a862e858b00ac080859d026247ec10087f50589206e343868d142d1fd6014872b11510b160158f1b244604048998ecc856b2d3402f8809050a194a0f9c1010b3201ec6e9807724d21cb420b882a8203179c08085b30a5243942d28f1b005608042f48115056a477452f8a650e5a14fc16281f30fae282c3b389f7075a1b643fa42b5840200ac08a85e7020216cc29490e50b6e3c6c2f191fb10361cb416291ef0ece207c5ce827d24e60ad48ec90ef03f2378a40dc5e90bce206a0f9c5e70e5a105c6f8410182023c6c2f485e70bc60804015811503e6477453289f70a7e282c57d863f22ce11ec23e852912121b649118dca83e7080401581151e36178c8fd85e90bce07cc29f881b92aa4da4671868d239507ce100802b022a040478d85e323f6170c40d828322ce11ec23e81f30eea1e4c95141f38bd2179c2f181f312aa454c492936883e7179c2948909173a193c09480730f760ccc79681f3059208ea484c72d0ece0b1402f812928024cd403948f9949228bc4e588ab960e)) (q (ReplayFast.packedGroup 6 0x320a074c0e9224e1a8488c40e981d2296c46b8371183d03a60748b7586e238b2074c65b13c628345248a69132a41440c690d3203a4d3432d89e31396283419a83eb186a2dd40744c35884617949f240e9986a44d467182611a8a45f40748efca26b14549da4c358aca15a42f285e112c234b461a8aa6a24f278c88fca690f564f5288ec54309e2379a88cca4920a216143e88373183f1a8471991110b0a307c6e8854321a6352c05f511193c638cc4ca8a2f149241440158e8f1479307e35091111c66307c2c28dd121a616143c88f2f014645f423d80be983f44444e58e330c32307c2c28dd1017d307e60f8dd1222b41445244c1f945e26544f187c71492414460f91138e4a3412888c0ad13c626c4199899506e620fc69c87cb145e15bc0649183143d2a6654c8242a0a3414451750a5a3de42948b14c2181ba0364a1380368f3f19ec3cf941289df3084a10872909dd410e2b1817f19893d8ea118cc502fe15a27a4c61920862fca01cca7f092a07f434f8619281a25647b1803905d233e47a493cca1eb0d9c72750dd8a16504286ac83f0b160dbc4518ea10fa600145188a2114ba1a9c4d9848d10fa295247ec19d11f9256e4ad802b12ed42fe3ec90bea187173c2e290bf93ca00ac4eb50b59bce150c23e85c0a14b14a402e82d4a12301642e043ab8e1a36d21d4c3ab075141e653485c914793a967528a08a0a341444ca506b8f521562410c82114054146506905113c541a67868a68a0cb289451785a71445005e00b8a24a0c314446f140178b4a28bc2d38a2323c62b8400b505194d246ec8028bba981b15fc606503d8c46117c822501d94d2422c51e4bdf97be27ba7cec3dd07360c8a7cac499227e01ec7ca4ee1840e1a02191cf9d1dc20c8a78acf1513c53b967728a68a03728d451e86db14713ae675c8a229fc7275c1f58a009f2b1c9c8b14ccf930e289466789fe96e33b845b84c21a84230827b5c61920862c4a1d8c995136228341d889f89c1f01ec16a48f796261c9c47b4d1b8f56204215bc089254a41d2139c24d1a360e7210ccf6b0b862c440608f94830f27642e489d6817f161405f85410a8613c423f801308be3c84074817f0ac902fe2c281870b86448c588809f22fa02fc22f9214830f3b342c287d106660db492880ad09f63eec7078219141a260c4e88a0305b20bf417d82731fc616143e8836d13fa15fc7668a0d1196243c2ff8187056e0fdc0a04fe38b4a169c85683f314010ade3d585850fa20db476690d11419086676685850fa20ccc1b680ad24a23eec7078041042208641de8a49132a278c0c682d907d60bf421881bd056e08f40ef8bc684334d6417d82f705b24c840e5890713a625fc4ec818d0afe3a4c67483ef07da221410c885a9c1f272c4dc8e0f13693eee50789cd13ca435c5344f6ba40e3dac3d58e249f2b3e543d58f6a9de33bc48264c61a21631841ce4f6b9ed627627cacda11f293e9e55384269f2b3c5c96c8f6b936a25fc78dc9d11f56273a769c5851d8a3b4c77e4f179382280c4ec83eb27753c462d290ac9e1f0bb489a4efd8b0a3f8c5884ed38b0a3b4c778c07902fe2e848914ed3a09a03a42a080130b7a11fa766c6ad107234e2762c54322fa027c0098eb596224b7c2b44e8f81921ec42ba8d6498130c0c52a8a690f323024533869318ce4992604c2d914aa29a43cc8e8f18120cd41de82f9039238b44d94c0986063a3c2c58a55141e3a84002883f14ba302463a88a3091a28c2747ca550f3a0dc41b783691366283c4f281c9009e0e941de8a69187a29541b889b306de283c0e4879d06d2279402783bd107229a273ccb9d0fea017a71bc1a91f0531861778c609c2f303c15d80b315690a4e2c582931815121e243848b152137c635287cc9bd327ac4e789b71c8626026f1c17f0be1378630c8b8914fe102457a4dd78f1e11aa2f8c5f1005617da163c1fb058e09026e0c4810c7921d615c83e110e936e654b8a0e9b671e1c8094d9d9b2201ec1538c2f0ec5364673e93a49b1b28c460590ad0fa22ec41bc4d718f1e4a3a6b0c02b13d935764e78089136934d6273805e927324e48ac424f849e47d2697c6f11d6a1d9268cc73715a9334e0ea8b0e998310544134ca38e76208a649c1932505310e2068c4298471cb49574c0788ca12625efca2513b24ccc5014b6f8766347a5accf9f132523ce8b088f2969f04c46cb4b298e021d9a589c6190d3619ea334c66914852c262678621057a1d7c76989750cf92c0e2078afa90cb21944f14afb906e3a3a550c1b1040d2a7e41b8c02953306a41074a8d8e4a4192539c693143d226613c826688eb29fc0fe8959113211d24acc1fd023924463438ef29213186478b4901961e075402f45d18ba2418247cc1af03b50ea61d48ab491ef1a7430c8cc491eb00bc69a48c18c421a9439943d988a2115c887828902a20f62454c2a523dd21e6521868d1429207e40d8a190f731a4c526463f93aa344c5174611869a2d7a2f4c75905421b421a3c3470b45179e1338a8483ff106c0ff82e90661178e16493288a9b0adc219453f94f629cc4e4452188364622257d29d1cf225f21a3c50f08ca365a004c18d0011080630c8790820329cc3e04009867e0022052c1b90f2100ae052871f040204041a392fd0a9a00aa0b7c4af0ca500ae015816f014a04045898a650e3e) (ReplayFast.packedGroup 6 0x1c7435e871f001605e40c091f323f23a242d191f09d131c7c36c8e89241e484696a89faa41f1bb4391871f0e42002c0bc86bd03021b6420185a3200236e44e64e898e3e1c7437686eb0e461c8400591f31d1148261b8804104793a2638687d523f23a228f9c7410e7e47cc9138d39236947ce1ee870d082647cc90484131da21c341ee881113f5482620983dd0db21c3420491f324a24a142098ed10e1a3a228f9ca6924c2481c4088a68a3e340045348a3d149220662e488189d0f1cc474351ed8da21b5c27484d2a3d71f1c2b351e1904620946f98181001547761af8b8aa39f13c42a15085882242128d7c0bd02b215028c4d10b107216f48545183892e508c8914f0d8b1609d26c6c5a51b1a3c328bbce8f147d45be54d8858a2c30e841cd8179084d457e20c8417001535562f6800a817702ec038409f813e45f2570cd5515c201c28acc0d706552ba61318ae88f13103c2068788a08715a48218564a2a748640054cc5a8463312735c62109d23de47355151942a172451051478806002a6efcf7d0d06184c03ac1811bbd01ce35182d3047501c6038807500e6002a735c6bd0cf500ee01d86ed228d00ee38e86a300761d8c3108c839c8e1b3a01dc6a30e3a18848a886ed0da21b3c7f2867b03ee119401d8c8300ba4c7c4ba4c838d46454437686210e3a1b443678fe50cf607dc5d9940f001639ac0ef913513ca299c41e8a0f068200a402f8c831bf627ea735c4650076016c02c81211ef225d42dd93af0b3a0bbc7355151908245148a3c6eb14aa3f4c5258a671e8628828a2c6a305a644f689d871d0c421d9c536867aa2771c7402d86ef0ece138c83b5139824a168222ad10f0806115289ac1fd0d463f923e9c36f0b121f4a54cc6ad0b1642e40208a990481449e3948727001544962ec8a3ca233188439388371b12336c2889319224a0af27f2c6211fc941de3108e68a0af29946da8a66a0ab20d418045cd8b4e1732828c79324c940fe3499264a0431a6493245818b021eea80ec57d0f753ffe009917c9fe706a41034fd789e205642e04ded941e00ac500403992b200e40fe8a7f15ea05f419684951bd93d0e3498c1e9c2717b42f5878891df4f0435589590c3250ec3a088ee9c1743947ff48ef8f1e23bc3558d2d88f61942671c02f00623244483429d901e0a744094b5b86d62d6a65ec6ab1fdd32ce4d6836713bd2ede20e800a966728044d2909714692abe6128955904a146441344f389e614f24a4c47f0a8524f603d8426902f14f42a084f31965205640b87791029243641a8ce719d6237e82a8034914b17245b648a18d2a4caa317c6e307823932005c00b1fae00d48ee9119127914065cc87170a021992006c3ff1149002e047800d001e002c01d862f176e1d1c4aa87898f1200d48ee9119026a4da23a3c69f0e8d1e263c48949006a40748ee462f8c5e1e244a4803523ba0d343ca88a0914b415c1984789806a47743c49119166600d48ee8789114344643dd4789806a2abc8ee47478c3219fa212c03523ba44648284035a6d2003c006800b121a2edc3a38ff3006a25a445040358016003400788df22a600ec4868bb711ee25542468425204200d44a488a522f61e249ae4747801a003c00588df0e8e454a486c00b001a003c46f9153197a3fcc3a3c8a522f610948109119001e003400580c90e8e243441c8905052e3d0a3a3c8a522f600d44a484250e8e408265ec8a522f600d44a484252042003c006800b0b16382c8a98cbd1072338c3a3c08b0e8d32f6005800d001e162c7059153084a40845bd8955091a40fc43e8fd6971b0b3c9a748a580563d0c005800d001e237c8a9852b084a408488c88a5176e1a9c6e8858b0e8e3fcc2e28aba914b00ac7a1943512aa002c006800f11be454c246852b084a20cc8108609114a22840288e131fe52296a1a89550016003400788df22a61234212935d2041226e275805d27a100d641f88a5006a34e48a94035a6d2226c4528425204250d44aa808f001e00340058035166a3f5c41f907f26923fca452c08f001e00340058035166a3f5c2129021113650d44aa81e70f5e1a143539369114a32f45c69152997b003c006800b11bd226e047800f001a002c01a8b35113618ba59ac6ad1669226e44d917a919f1a846ad489b8e8e20fc7ab8ff30016003400788df22a63f5c21290210076023c83b89550d421a043868c1b1b4e338a212c00f001a002c3178425107e3fa4452879d060238cc3508d2d011e0d8c197840b17164f7a212c00b001a003c46f9153224e3fcc3a38425005650d47a1895526d214ac65e44258e8e002c006800f11be454c696808f0c5e45ec2128367226a226c48688cf120a0cc47a183dd0fbe2d8a44dc79b0faa0c0c44d5135884a0d9c3a3917b1a5a023c3178303001e003400588390f8e338c70587d50f36454c44dc7a9027e226c82b8ba90661449e1b4842510663d7a212c00f001a002c9d582e70849435e3cd833521ad44669b4856f001e00340058e0b22a615c43a350d38bb22fc2828c79316be2ccc8288948966747d43428333001e00340058035011e434c4aa868f16662282869c333001e00340058035011e24f48bb88a0927b24f4317505196be40761a6862e9a8b1bf45604c8380b2096c8514c35907a3a0a60fc57d23e92cf650689e30f5627e49038e25167a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f143868dd925362a5467d4a3f934a275c51b8a3f14024ad668489bea54b16942ff454b9836152c95285851072223c40386a11ebe3b148c487cf25673bf418c8c3d0f22382486352af9452322c51552a5a312241440386ad111e4a6c2958a35134a26fc4f68f27a12e280243ec0c71931152e8c48905100e1ab4350888f18363c9c94e8bf10a5601bc51a8a13134a275c51b854b10f94a762c5888f10721f3c03785c31622159407f85410a8616f47e74f27900e1a8444786ad2312306c4828b711da62fc64ff89d5134628a45b989ea96e31e1c2958a13134a275c8098a369593275429589d68c9b306c037c8070d421ab4447864d086e47e456489c31352276c5028a4d00de2952564c8070d42193421b8ac913ba281c52e88070d42241451b908b14852b2640386ad0d42193421b91f9253a2b244cf89d103ce0cdc5b8918913cd2b263268437253a201c3568ac923124aba564c8070d5a360c350864d086e47e456491891e4d2b2616c83eb1592241440386ad17e2269294ec905139a26fc4da89b921162702684c2d9066e4f4a326c8070d421ab48d391890c9a462440386a10d5a223c94e9189100e1ab49529189100e1a84356888f19f6462440386ad1a124abe4e889b51336425c4e74d09900e1ab44829189091a18249ae89a5133a26642958d08a53b27c49798a4ca5374a945134d9d9b3a285a482c839120949764ea8a9513a548be4f5852b2535462641c9189187942a671180669ea71c3c54a4f31939a29544fd8a0f212e26ca6cec9bb13d2268484b89fc96c3188ca1c480790721f2c3e68333253a36745c8922f100e0f441d290a90dda1b6444789050b0a3cc45b08f5324b94a964de92bd13453d4e95289b9133e279c3ce8f52a54b0f944db92af13393d6e50083e513d93cc694e8839245e1f346ce8b91100e0f443e5858b06e60c0c2c2890506661c1437686d9111e3cc451a8f45144e295474e8a170a56308c16a8f5b214a1c948578a4c9e6324149528f3112f626944d389b31342268c2e2852b18460b547ad90a50e4a42bc4d54f31920a4acc4e689bf137a2704798897d1376308c29582d51eb6429439290af13894ace40383a521521e740e48d2b172e18d2952c6071bb2182c5318c230e4a2de4a1190a496c339ec4068edd254a4acc95a8b61257b27ac84b89fe96c339ec5b052b594822d8c51352b3937e2d544de52af8f3a07246958b9718dd4a964d38b6313452e5e4ce869713d102ae0558070917f22fc5cb529d907248bc85490b91b3a201c6e68703111e360294dc9b713d627c467089f29b0315146c090c71bb94a4e55d897ca45f36748acc7051b89446e41281811045437600585f10e5a2b6a7adce7f15dd03860c08824806f038401b4e7ba23627d43f38a389c9b0fc49174de59452176451b4d9d907222ce401880502b216f49a8805e911f20e435386fd111e1f34401880502b20a04222805f09e213b4400823327a1223e37e86a71072200c98a934e903b36446ce86528c9720d4668419780ee065a2fbc99906a625ec19d87971e5a3cac19980290bee2694325899d00ce20dc20588b31346308c40e888e9167102c4d38549012a26c46b588b32525192e4d38f2b1e5a0ffc199899906a625ec1738f7f134615cc2fb89a50052379489645f793320d4c4bd87971e5a3cac19980290056019c4ce82e707fe45644d3802b13663cac796802913321e5c033899d07fe0ccc1a9897b05ce3dfc4d185cf0ae63d6c2fb8e57073604ac098864b253626b494e930d1c9a0b4412b800b224e39ec260800121ba1d9a94ec02b136632ec4d5464b87fe0b9c3258c3f173a26a47268c8f1355393698683290406099a2fbcf5b005626cc7958f2d005226643cb8067133a0ffc199835312f60b9c7bf87b3074a443c1e489b11c9a1b642fb84c909ca13144d680710db626a4600861f022a19422fbc6d9005616642d081c50bee142c28c839109ee1b4c23e9173935a1b6c4d44f5b805626cc7958f2d005226643cb8067133a16948b989b10faa314c2d98f2d1e5600a44cc87970056019c4ce83ff05ce395c09585a5134e26cc199835312f63dfc4d185cf0ae6017c1688f5b089d45ce41e9172a53738e40ce8e7aa52f1c3473b5293a0ba1c943958de31e7137960608d6499ef33ac67b8de500154a464de8f310b9e00ac4e6416181ae05843c8528f830217c26cecd9d04fe0b52639c61918e54a16395800a993b170c64e528383be47ca938c0c1052d49a628c85f0a47b172465d4f358c361bac79a523b8ee61ae28b2d403154e06dc177c2ef00e1389e0fe86a31c4e21640be8cdf22ca4504312868101ca035c89f80410f6e48e60ed823ea10f0d948434d53802a18947c1454d8d5a03cc4bb893711e24f2c85c836714d220fc51080410fa2283c2c28c0b077a153452a8d5314ba46d4246909f8d12427a6a9d13518ee298a2a6d0b9149620fc507818d279629a41de86ad06ce03cc02092190a9a29a41de9239037a1e6c58b89fb05ce2ed46a9523994d20ef42d281bd162e0bdc4fd80ad1ac6191c2a2454d8a9a090a90cc35306720d2c53389e5141e20fc85c521783be324290ac61b08ba2ed47c482ef08f601c2907cd4b1f1147cea06867f1f06491c9fa51f18e421c8c005493d80f224f2238c84708e22ad2744c6eb0dda0f7438687230e42) (ReplayFast.packedGroup 6 0x17644ea83eb13fd34364f18d0d145d25764ae885500e1193632689e8996b32d431b8070825304a4038528ba7023b444fc51799e0a45e45854e1f976a0bbe17682ee999b202432c83a51999381670f8e04a20f1e3c19681b520bd035e06d80d7220d492666c877523e948c605e85b70a8148b606f8efca407162c3e851858a563382280c5a719fd086e34581e70436418c8c28501236534760f383370d163472811c33d05b2408a8cdc0df06d20b9c02181989d073a0c1e58ad31b8a200a0ccc32b0226044413580bd033146262c58b1ea283162c3e740d981b245028bed1831e5e12548214fc59a42435c2d28fc49efb005424a8f4895eb0da42c48d771502125c6ef818115ea1e3c9d64ddf996a3df257ac5891502125c6bb8181275a2bd417482eb1bbd4306a0b940d28460c9c8a64f8586aa3e127d6c1c9069e087a7becf7d0ac633e27cec181282d3d865218fad149531f6015807d238e01bc92186db0e1e1c3470d8c7d140d386e356836d000a20fc1698a9900f647ba63ece971e05235e015807d248a46d403791c72486376438787170e323c0c2468df11c363ff42b885cf1be22d8c63e855902ce4f72274c58527863b12149ca5714362a54515426fa4861e648e3423384de28ba097ccbb193e170c240912280fb38cc6ee812f00821614352806f005637c41498d5300fa445446b87c704664924020823d0592354c167826709d11d3e893868089d3010411e82cf21ca13a402f874f0cfa3e0c33f912708ca07123a7cf61218e48c2274c041047a0b3c872874f09d2430427d90108e9f3a44015874f0f1e188c7ce91890e1a1a0489f87628e9f19f47c1874f08ee5012119c23319374fe40ed805d269d235e352917c80fb1a941b3807c852704bc6ee81df03fa1614037802b1be245c488a82931372235c4e64293805601bc2c28df1120a45c471182931306326c4ff429380560b646488bc705252416482897f136a0d2c4e8517d848208fc6a982cf03b545c64f18f15218726d469fca9713a12a0e4dc83eb1399235e4de808b138119c64ec90c313a904be03792510ce2235c3948727025d235e33886a511ae0d9c1b68ddd00de00ac6f880e90e4e449c8cd8a830cfe48b47c14a8380562a0c0bd91710b4a34fa8b8d2510fe61d245ea9202950707dc541825984b2168c8b8917c950704c45415249941e2734864cee5152d3da62108182825f04bc00546718d4a466c864807b03f619c47b4519b91ae0d9c6ee86a5005602fa864c6a511ae0d9c1b6806f24a2377401580e923361e3c3118f61025e109c9248f4b08fe16cc864930ea493494429e85430b4a13ec139928a825f3d84312878f00de00ac46b836d06ce37740748df1025e09640c088bf273e4c14970519b8cfa19ec0fb919b00f21264916d2471ffd466e01592510016466ca11940f092601c491692c7249137762c5837111ad2a0e03c82591ec23774541488d8b1203744464d4d8d4a0d9c6a6804100fb01f4618827f03b54a6e33e822d0ed50966009807904b1462671188109dc301ec7705107898201c2882c5671ad20432855c2e11f4541b61b388d69ec3188c31280709e6312547634eeb82aa0a141e94df19be200ac03792009da728243ee8a0e9d0b271c3ee89cc9be301bc5554ca386e237c25c1c8271706328c6f2c41900152aae7758aab14c136761d08aa704cd335e8838dc50e1242aa657d08b137d31c60608c9098bb1a9c6e84bf7901e27325f8c34b05ed2cce599898319ae25f2599cb33069e0d2c4cf4b3393720d544cc40998f9602643e74aeb8bd62baa555c7e3147928fe39a87370015103620685ed0bd64dc4005440d906a209c207840d15d6002a482d343266226e2447c4bd220920e650787a913fd201e31080250e5e36240c085f1155e2fdc28a8cb680df306c037443792fa42bc4de406fa31220e403784371eba201c350888f0b0a1f3c9598ec48c9b26042bf89ee8a9726644ce89b30f3a41b221bd189120a201c35084370a9627b44f989eb1a8e27ba2a5c905100e1ab4447854b166626fa2a5c8070d421ab444792ff111e201c356854b086e4a6c41c806f1ebe193455590dd15de170c66c856f0af228fa555c48d083a2be42e18caf215e15c44c5464d911e201c3568437253620e40378f5f0c9a3cc251fc98d12f63d8484b897c8c9b3a142b88579131510de40386ad111e3672037c8070d5a223c32691891b3a193440386ad111e462421b92c50c9a201c356888f18e201bc2e186a1231210dc4828bf1206a1c345558f310bb228fa326c64d10723d5a21bc64d10723d5c40386a1231228646388c5d086e2972638d29d0c99317640386a1120a3794037464da312241440386a1111e317450c8ed30c9a379452e8c1b086d317695e86091b42152c48288070d42223c76991a718ba275c4e78c711369317640386a1111e3b4c8d392bd0c1236842a589050d5a31744d28999133a31c63ce8ec298bb201c350888f1da6469c6d081e718e228444dd8c5d130931c640386a1111e3b4c95e860918e24b3680989bc98e3201c350888f1da64af430486ad0d0a072419b8c711302425c60d8eac98e3079c63852bd900e1a84356888f1352285c52689db131a3b4c83f8a2699f7002c06d84091e7122ee45d905d28821cac6f14437886e201c35086ad0d0a223c03785c315b6)) (q (ReplayFast.packedGroup 6 0x120c037811f0aae186434e8981136e20fc7f48e331ea234e44e78e2123e60ccc93a92168aaf26dc4fc8981023e27c4350883f1c661f348148d39172e267419989cf1b42388493a830f03be3f942ab49e786d23a824c0c4830c9b20fc7ab4483936e120c4f3806f13f24c7c69045f382fa03aa241c9ef00de27e42d389ed0056120c571864d0b0a17ca326c483139e01bc4fc811f136e1a842d287cb0a8220fc05690d713cd17ce4f589cf13f626dc03789f9023e1a842c589811b0e279c719864d13ea17cc7f2464d823e19342f991f28c9b26744db89f10db6182c3264ae3936e01bc4fc811f0c0e186431089f100fa27d436d899d0c9b2e5c6ea448393de01bc4fc85a713da047c35085a50c9a16146f390ad15ea120c8d282051fca4c12326c11f0d4240a44f389ef00de27e42d389ed005627ec2d289eb0f52193403789f91cf6047a326c06f0d421e440938ae300b2193423084650a7a409c33d8f510e1a20fc6444ae396621184485c5450a7a231e2c588768c9b0714705859908be33122f9c1df1bd1123e0d481d68383460417b411f83822b8c7f489b713d227bc2f9899d13e601bc4fc92ed023e15bc2c58585130227ac6a3848f1ac1047e03789f925da26dc0e086a70be626744f3834913d227bc5718dd10fa227ec1b489810c9a00fc0c6848f13d63b1408f8efc891f279c0c68349118e252c48585cf0bfe16bc2d685b1085e0fbc2474c7181ca3bf2620cec518e23bf2571c9cf0be626740e089f30d4e2b8c4198dd11a7227a42c58c4113d52b8e57189b6988341fc4c04ae383821a9c4f985f3133a273c0f387af15c620fc69c89eb1e1a260483f89e895c7273c4f38323061517ce0e086ab0be62b8c4f585851ba24012571c5f315c60dc44c0836d13ce273c4f78bc113f600ac74789ec95c717cc0e086ab15c62d0c4f5806f106620fc98d4ae39c5e07022f9c1c10d5627cc87a858513de27ac43e89fb0b9e17cc3c7812708f619443758cbb13e917ce4f7858513d627ec2e789f3038232ec5da89f4891f0d2c74b8b9504e20fb455b41c18382123c2f9887d906642e22f9c48f038200ac4f689cf00de20cc356931f1a7248ba247c48f13dd155e99589f4891f070401589ed13e2123c4f3806f13f24c7c2d38c45136d136e77e8542891f27cc0e089f1133a01bc4fc89e9091e27ac48689f5188226da247c02b1a8e27b217bc579091a14ac3d68557091e031c26d41c193de27a40e089eb13f6173c17b89cf00de4c7c4f987a713e2231c4a58689091a15c45cc8559075e2b8a17bc1c113d627c4037931f13e627ec3d388c712960bdc41f8e331eae27bc4ce9311130219344f485cf007e12345cc8c7b013715442ac863d013621f217bc1c113d601bc98f89f913e627ec3d389f1118e252c48589e705ee15bc2c589ef130227a402085cf0d1212345cc85510ab20ebc31e809b018e32644ce89b70d5a0d9c84f42f79b8227cc03789f913ce27c43458211136e36149768349214e33f417b41c180de16140e089ed0be6495c66a4dc19d76267266ac9f913de169c4f88799263e4bd22f9c9f113f627cc10c899d0d1617ca10cc06f043117ce4e789f313f61e9c4f881e70be6170c6e091228be727cc4e781e70b0a27ec3d389f10be603046e085688be727cc4fd806f263e273c0f385850f4e17cc41f87cf1b420ccc18745f39dd227ea0e0c58513e201bc98f89fb13e633544e79005133a1a2c0f39177038217842f28ff5191627d474c930f0be643928bbc5850f4e1f2c41f863d09024c04891500580de27ec10cce2d1c66241410c4cd58b0a335475dc6ad224133564f8806f13f21e644f989fb0c122674345900513ea1b6c75d8cd521593aee36d87991d7540162c290050c4e134498785b721ca39a42f991f1234a039c588500590aa16148bb80e51622178424d4bc1a00a2f02716c3710b1638b273dc61913e218844fa86db0fca2a5c4db47e58fca39ea98fc9f9251600ac75b4d619ac227ea631c40b06be11422eac5d518c51f9601587e4a633188c31292b8a5ff017c3fa80b8824300dc09080aaa5f720b441250098f36402221bc437138940b63cd902ca5e73b4471248518f3621426eac79d1ba9432e40690caa54f15249534c458f3a3112973c79b05f14b8e2ba8602a0d7173c83548fd805623f2584c71d16114ab68ff93c89f1f00ac7c75177824e4ab2726c7dd1c9940f604591768c5f005481e42838f5a0a0a2f4c79b0c5d0036181800c801315d400445d18f621742153c2a70bd12fbe1748beea5c304b4a1450778e3a41da7a1c7951e8530ee3d48c3aa5b31ebc9a950858f2e4d7a6accd5905dd0bae1739084826f1cbc66e412785d204da038c12700e104860908070825b04b403840e581ca01c205bc0b700e102e605c8070826704cc03840a9815201c2051c0a300e1029e053807081430284038413785d601c2048c09100e1004e00981368023004409b40eb802203aa078c01101e1346603d80770be2346296bca3d1492171451752d594221eb450c52cfa84a29a2963ca8313694b1669089c0a5833c742b24ce7906a339c41188270e6a103c01a52bd949228340c68994957b20d459040ed957a03b2462c0bd11894ace4f189b1145e265483f8a1e98a3419462852a7a34e4a9c960855519b203244c2529d93b2262c55d8a248bb3) (ReplayFast.packedGroup 6 0x2a6e3f486a315361a8477c4d538b0610441028495024e158c122c32d066637a471787e9048a3be462cc11f0f43076467e45838c221fa459f8cdf0b061a0434286a124e6499477c458398b21b643088d531ae215a42b680750b061fa4102866d0c261e8428587630b0a210262cc6111aa635c42b680750fd22cfc66f91731c5e43043418c590d421e848538ef89ae332dc07283270c461a0a6a9cde90c222cfc2c1924b196e1b643f48d531df21a8467e8f310cf61a040ec812701ca3d9c73d82050ad24fec3e387649aa71fa43088b3f19be45cc717879320412cfe35181fd0d012a6e71787e91aa5160e3088cb71c5e1fa454d80df01ca33543118f3120e21a143508cdf24e63be42c187bc9537184471786d90fd215b454d8dd50816142c7728b3d230e45cc66f8fd11df21a8441f8762967b1e3c81d4a9b8c2215b471787e911ce2a6c00585ed1dca2cf43c78d710cf645cc66f86a115c52cf671787e916792a6e308856d0ad21fa467e856f1c5e17ac7728a9b167b461c195917319be0d8c571cfd11df12a6e3c78d7105ce19ec34286a11df2421457148e7840a4f5c62c46119bd21fa459e8ef924e6239c6b08e2f15362cfc925861119f9354e8b98cdf1fa12a6e0938495183e1a1434c8693153626a259fce2f0fd22cf477c857d24e6449c4738d6101ce1c9477291871ede45ca308ce2f0fd22cf477c857d0c212cf689388e71ac2039c67e8de903b2047c1738413066219e459f48e78fd21c94772870d24e915ce92587e91df215cc1a68cfc8f73104c9704761a24e184c34045739bd215cc5af43b190361ee21a2c57d23b10a8e2f285e1001507660ec86a10ec2492c41f83b10fd20a8c66a88a300fe46d492942a383b21a841d887e90db203cc151901b0056000477292531c3a161476242a381e61fa41d88cdf05b6076471791730d421d8492582a31ac2161476292571dfa3c540608e9f149a079c3d7830e83b31d84925883f0fd20ec466f917311ce33546a9802b03b2406c1a28b3c9aa70ec43b0924b107e1fa477292530f522cf669c8d6091cf20fc3f487d31ac2239c1b78fee8ec31fa41d9879b06fa1d84878901a8ec30ec43f4802b1dca494c3d387610d421f9652686db14ad1d863f48ee50762494c3d58f150f5235842c287d106d23eac66a43b18fd20df435687611dca0ec46b08585224208623b0c3b306fa1fa4015901b0ce71e6c87843b19d321ea41d887e90b4e406c03e837d0fca38cc16043b18d5a1e6c36c8db516a61c34925883f21750d166f48cfd1c5e0a8e74f8d471499076641987e919fa1b6435081d90e4a1d8c3b2867b0cfa0a8c28481df084a0d146b08e431e2a40a485243458e4a1e848b790a483b301bc35081d913960ec41a292030b160da46e88e2324a50d160ec806f13960ec436c867310661f0c5a488cd068a0dca339c06f11ce28ba1d8c06f149201bc66f837d0d4234e42c28833107e3b945068b3d074e2bd41d841d98c4a0764037925106fa22fc6b08da51066019c77287ab1e2a189431180e500de369441f83d510661e3c36c86a10b0a2c442b48673092e19dc19884231c0e17d415287610ece4394723930e917f1b6430c806f117e3c5446688e79dca1ea492948cd8d4220cc4738725064a2d243b1841d0a1650d245fc5490c3201bc18187b1117e20cc92948bf919a18646a98cd50c460df4350806f1ea22dec92981071f2a1c941928b49155e1a0445f8612919b20fc4664d5380de186478a8d610f62337c6a99019119b1b6430c86a100de494c39288cd2252437280cc06f1e2a37a469b924a9aa701bc41990191dc9341641f86a10db23414893909f0ec61d9403d85090876111485e86809a0b1fa478a8d610f62032466f86a119fa100c68292171aa534163f48f150d424b84311904509022f8a0e6c7b31a0a07341b8922e9d3b422c80d4d0586d248ba0e6d1730fd2293478a81e7149a03cc3f48ef91a0a3a743d781cc9a0b1fa49178ef8839b29346ec80f306de0dc41b48e9d140a4c440e68cfd0e1a471c18588331a0949d66d38de8a45f3a845268dd90b161fa48a09203106620fc34286ad1c5e3b948e3920b0f4e2a545139253234b466c08f5181a4a6047a8bbc5cf1e8a00ac772516f881e456a853cfd11dc9427e893842505961d92840c495200b125c073942701c933161b2900481b315a42b280dd01b23312813c4ed0a51308624a84971841401606f916f10b212540934ff585a61d9a6f4cde914813a662a485cf235637a636d8a449ac328ac36d8a2699bf37a466f8d6122e633f41a88ef9107e0ccc8a04e2f94361b6c50b4e21907e3d426f4cd6119be0ccc4d889cb06a23be441f91409bab101c204800a9b8303045178a4924ee35926c2c83f1ebd35866b089b1141a0d244e54d61a2e636146b08a049b0b45cc36d8a091ac30d2467e4cdf99be33548b9834f19fb4f3c4e14cdf936226541a789ca99ab264436d898c868b1b6420581cf1e2a0d14466c8370e4a1d8c2858a8c868b287c52986a30d4226c477c83450afa29221a2c3451199334641b872519a12e5e3dd8a6496632cc40bb801096634b740bb8012956717f42ff84df15651c5e5cc871721012b8e08f89f713eb1e5c8fa49ed99be0ca24f5c69f0229273e35182d3133b391c3b3498186ce00e22abc1bd25cd120e288928e823f))) (q (q (ReplayFast.packedGroup 6 0x1a842c28dd9032e2e3c30589ab135a26844d18f531365182e1d88577205238cc92b8585032e1a8411a860b14ae311c4e341978d4220fc1b181971175182e2bb90290d42495c2c286850c164cac4e6460b8d0a182c99589c48c17182c596932b13792cb638790348c171c3c94c4577846a276c4ef8577107e182c5a5899b13a626d44b5c6972655182e4ee860b0d12274a305c9dd107e182c4b5899b0d5a386c69c870d24b925ae4ee8c471369235e39587e59bca209a0e0c03f0381198e2368f108aef37c43f4917089d3169c5ea43b18632276c079823513a60ec41b7837113a2266c7518697200d0ec618c89d313b6277c3058df1046a3a844ee8689218620fc03f88a313ca3d4c4ea43198b1637c411a83691ebe495c75087d11066376434286ad21ee0c6427483b1140e2824507870f0f4e04fc54a811f233627fa274c58b06d21f443429263138a4bbc54a919b13790ec66f88345846a2a5a18cc9fd152e26ea11ac2351c5d09161f78e58846b37a43f4823501163be41d89273183d076627890c681170d1492587e91be2022c122901a839b2dcc08f408b8116358401581d906320732212c18d18190c6611a84e90aee1fa477287a70b0a0d1492991a51d8907962c281e4852716143e881e586d23b120ecc08b1ac2073411a85850db200043e88efd0aee1fa40158ee50f4e0d1475d8319063a494c08f8d6308c6431c0728e9103720e6a0e6c02b0116358405f83450fd200ac7728d0f1e2a15dc3d3808b1ac208d42c28dd922e6337c0f3935d165a0c4205fc6ad278602fa045c7e9039a3c540ec901b068a492c3f4802b1dca022c6f441d99bd2351c2bb41cd99fa37a42bb81cd0d12293c2a487e903b245dc65d8ee4839b07342bb848d0f5a152411a8dd90fd2079436d8de903b23b941498e9911ae1ee480d41d983b2047c2bb848d0f5a1fa40158833082a406c01387b883cb07343f290b8839b15dc11a87e922e64c44331803103ca073466a803f084a293c4b1896b23b63b9401582f7203525ae2bb82351bb21fa46a3901b00564ff23f2c577046a376441993fc884b0d149258bd10db607244b58fea839b45cc2bb82350fd2337c1a2924b077a1e6c21281cd03923d7c3f288df85f21e2c66c4663846a4c442bb848d0f5a376433147e58fd220cc74c8ee4884b15c46f443458aee08d43f483451df220fc2128cfd1c5e1f942b785850b1635846f487ad091a076408f88df1e2a0d8c85c83ff032e353c79c48df8aee38bc3f483451df21f942c28d610b16010466a8cfd20fe390c8b981df16691f9667e87e9068a3be441f8577046a0014590917319be3c540f387af0fca35844518c408fcb1fa41a28ef9107e2c8478a800522e638bc2bb82351bb2404a212c4251bd1086e3d382d90392086a212c7e9068a3be42128ee5107e08d436c85c90b9e406c6b088a31a7216140008ec4884b37a43f4802b20360d1477c883f0b8a10946b043458aee1fa46f48e2f10360d12308c5eb1aa916ae2d58e5e8aef08d43f24425a6e22bac46f42358fd208d478a85770e4a3b943d5870d084a3be43508df1101e2044687883f1a723a646b045778fd2109477c82351e2a15dc7728611107e492c6f48e9d0fd2109477c86a10c2237a441f924b0aee3b9411a8f1518b2022c6b085850fa201f41b94c598fd2109477c86111bd215dc7728235107e343c9258f150f561a846f88ddd24a6047c045908b1026358480d85c31e62448c8d487a182660d1a308c7e90aee109477c86a10db21d8c28e8611023e1e84571c58b16f51e863f48ee519aa37a43f484251df208d4717857f0e7a406c03e87a10f7b0dcc7a847a19bd21fa42128ef90d4208d4717857f1a723d446b08e991a0918466f487e9084a1e8477c45778fd2109477c86a10db220cc3b18de918b215ce4198b830a164782212cde9084a38bc6f482351e8647245af44258afa38ba20ec5770f7908d636c87e91c5e184411a841d1dca10942b9917319be2b8c2128a9b8d4240a22b9c6a320e20b4c59f86231c2110963f4841d1dca38bc2b9917319be109457148bf8a2a143c2cc45838f52394a212c7e90ae6107477282351ac21ea48c085830c2208d46b08573084a188c6b147b98ae23942212c6a1093232dc33d8681117e081408f87b90849160e67e86a10ae6492c20e87e91dca08d46b086110b0632dc33d8ec7117e047c54d901b1bd2354e2d38dc2953733f43f4841d1dca04cc80188cd8b4a370a2c1c573046a35843f4841d1dca1ea47178481092614542878de91d32494c2b88e51023e406c2d191a9026515ce11a8d610c2241c43c786230ae60d9c713441d8fd200ac80d8aab0c22417492582459bd2169c6908cfc846b184436c87e90b0612540938245083a3b94015901b1bd2169c46692731536456c899823495370c0c5458cc2883b160c24a8127048a2a6c073833103fa45cc33b8e2f083a33f46f481d91ac6047a20ec12701ce0cac199841c953709142c18495024e38bc3f48eff06620ca484083330d421a8c77c8fd122e510763f48ae2848b160c24b87e91aa6109420e8ee51536160c8b687e9092e354c212841d0826184412281fd1bd2429462c8840848b160c24b8d53084a104c0738495024e09126a9c58322da125409386110db21fa4102841b054a3b946a98a9b21021d9419691eb1081) (ReplayFast.packedGroup 6 0x55489c84d10155233e986926f06551dee05c85428cc700543148fee8bb30a140aa805e8ac3049c3c844ff83a2075402f8129190112ce09480bb22ce2f321fec1330b423c8c57242558e461b4412a919e857f203c40885d91fc50a4645e807b155904161778790804327344d982bf14c601bc534802114aa30549954021857e01bc6f886a700421b640828fe9096504166dc8a6880431a9c0378a690f3626cc0828997069e288401f8a4b004228c42b88977126e12cc7f48a0f031a0ef45ca8b650522158452e91b50d22019c27f83fc8ac30d3c0c68b95077a2d94148803f0ae2186473d856108da08542588b1707f912ce4d98105132e0d3c0108a3114422794711907f01920b6452e830f0c324a0a15fc2bf0cc629a437984b28ac31a746fb91f28967186c4d98a21020a265c01f8a4b004228c42b885611e6a4e54554846d09661a4472f8a5c8cc70afc30d89b3020a265c1a7802114421bac79a81bd15522c5c08f86d10e3a29746b18db2857f26cc0828997069e288401f897711e224dc52a8c150f3a07240378a690c1a088c10f85d703be067c6238a5d051f1a847f2419f851e1e7437286e710a6215c44482bf077a43140cf80028ac3120424688cf14b90ff61de8f851d26031c06483fc820b288408289e50b16273403785610c5a30222b0c10513ca27344d98337004201bc53482d914aa1a9c7868a0f077a198c6f885610ef62884303861914ba1a440f38bbe8ef729a42ab86528cc729543538f0d141e04144f289cd00de29a479a81bd00d5085e2a0853d017a2a8c10b4199a21223f2082c3690042010c2c58eed1b0a01bc3538ea114d20c648da930905ce3b3c0cc90f30c52358a010c043004216240828f5f15ea48b45868d771d7a20fc6b44105820a129e0378a68820b00844f2810521aa283a082c4a7008600844e689b3192e4c1c3bd810514aa30540e48b6b0cc6487a082c589191a1a7430c8e992306410c6108b6f0b4a379c0828de896df1fa45b74c97894e00844e68589192e1a746c6c61922f9325e21587e9200e2792253c9cd136627945108a5d23f21a4464b8a55039218242534c978fd2008498489cd0a92325c86a8a0f1a4216946c690ad1bce40d607f8efc992f37c480086eb0c36387c9a2938c98eb27340de83bd05b24b9a5b7c11f25162dba010c9b31442265c01f8a4b0afe16140108c750ad2030464b8f85141d325e2c2925698eb26cc5108997007e292c2bf848118ea11b464b8a5d0d2212ca64bc02118ea117c093846d090226cc5108997007e292c2bf8201182a12ca63ac5850a8602b44d98a21132e00fc525857f1a3a283c0c68c96804316140108c751d89008601085851f6f2ec46e3837298eb008423e847b0b0a47443e587d1173f20fc1b940218b0a31d401091230ad205fc826911c804326cc60a899713ca0d0c2c28a21007e292c2bf80210a8602b468e8b9f141d34762c28dc71d8900862408a4b1442265c2bf802098eb31d44a4c585224615a40bf894898eb12044d98c150b0a34741b98dc718e934762c28fb71f9e3b12253d21f1a3a129c63a50218172150280cc47b1c3d36ce4f28a311b6628c480a89e495d309ec3694ac395862ba2803ca0f14d226cc52a81c900d53fbe36886d50a26134a7d6c39b082610440054f7d96c6288a7b9c9fd2116274a7b7ce23101d3d4603d80770be250c2788ca270f3a26f277fca2513b24b944e04eed86d2480a772c65503523e220ecc5851bce07642a14ec796da047a756c58b110202e40864e9f8c82150a6d5c2e71d9e36aa74ed1d724c936ae6b1885515c204cc17585a12006002c9108daa9d331a747be4e7b8d3a3dca73cc6a50c42230438e8be5054616440054e5f8e3a1b426f6c62d0f663c2c343803b14b92b965728aa70b3a1684288800a95cb04c45724d3387da1c5440848ef9e8e2eea321c4fb04e50ade4dc861b11de282c6f8861f0c3a1864303853d0a863af495c80a10c860adc32c86ab231e3ab215bc78f0db2013427a8b4d00be283413e83a1056d190e4778a0b0c3a187c2a180b9120a028429e8ebd1372186c3c781bd0c861f441b981d51b8a28341ed8b171b3a047a477c619140e23bc34689fc91df23bc4dc8619140e187c30e89fd231e40dc699898291df27fc47789d114de10744fe48ef8f2e26e2424c5c50b9e37b20b4c80d10721eac4e888ef133e072457a8b3313061dfc48788cb129e01bc3508a0d140627f434b803f1f5a077c1118fe5051e28240b486f70b5e16b442441698afe4b9c1e081692366174c0a048ef95ea23bc6a64e59891a15e45f14e539f12195432881a90e82362a717c2ef040137de0ef8df70ca5381e23d86569bd31a7460088c51cf202e26f2c2010d3624741774d0f9046209420b8610995f32bc4dc897d139226d49de899922ba26ea657c373195e343c6a789bc9aab1eac0334d4f86e63412687c7c312fa26d44dc89cd17822702657c9b5133226e41b989c512fa26ec83f89bd0b0a3b143e887cf0ea220cc00089c1195e2732682c5851f6d33f669089cc92934134940894899bf05541cf4cd584fa0e7a62cc9b513764b344cc4c418a563bb2606c23501112f4630c869d0e4a407c5f98227248e30625c7d2f112fa0d0c4da454f8f5a079c2a78666965b1a945c448bb8c42358a305c577076240a492b8e330d0a)) (q (ReplayFast.packedGroup 6 0x13e02781a38d4225ba027c047009201840318065008a013c56e88dc809f1a744b7868512860d4458c895312de00ee2be895e8043002453380210c36188452a8a5d0076265c6588a4a80770024010861b0c420454314828b009e068c0ce80b90a8a15047a5924f08fe161c0e284eb24d23fd2010c28b009e068c0048a670f26008401d8a551bda49949358333212a375431b403b83a24e32010c9cd009e00245338793004200ec4cb8353049e499201dc1a3009e4254145819d0012299c3c9803b14620bd452a8ded24d6049c6ea90de85eb013c010938c80770084027800914ce1e4c01d824f9bda3e7452a403b8a9200241278a668043013c010933d0992068c84a89cd05160024533879305a600ec02c81d5050a095452a800b1bda48846508d0324c900ee14580090076297402781a3033a299c3c9805f017600245338541144215bc5f6428b9366013c0048a6705ea188438e86d1139a2aa414586850ca63c2a17ac9b30012299c52e868f139a0a2e3c9931c8347035c0c7ca55149600246048a66809f1b649088021809e008436c818f05de13440d185a5076d068e004894114cd063e010818f0c4e18a436086c302664fa42d0418f80421b64027800914ce1e4c0c78261080238f41cd418f8042063c37781a2831f100c8bd84cf031e2fac36b8389072e06668728ae4831f3a24010404f8fd240048db8ed1004230fc2db812b078e40ea010c04f0c4e18a4099818f00424044872910f1f1d063e313862902661e3c36684c9221e0e82027c04f177e063c26484cf221e2b7c005418f963a0662027c2ef05da13440cc4021963a23f2004c02100122dd4004804f031e05847e3404f809e063e0379069200200840048005141e33f4534404f804200240028a0f149605842a0804f13f64c3c26484d1031e265c0c689cd0042153462b89e4831f0014037923101720f5461f805f059e0a2a027c0090042013c5ba8996809f05846d580090a8227940108009000a283c19f80ad00de29a44e6879b1f75002652580210b16302c4cb80090d4a1c0450789cd00de153453489e5009e40f403e8e731fc900262c58997004227342a6800880d30db441f82d30d5a2cd412181a9193500264f28585181628840048a99141e01ac253400993ca265c19c8a4b0042084449b8977037a31d4507818d0012317c2d882f527de10cc1f383e900d222240c74c7598ea008281dc5a11c372b9426882ee9533279454c879b094d2a664cb833900420db416c82f9074a20fc1698e1b15321142027c58b1816292c355899713ca283c81e80d71a6e27ec1de83390f361fa47dd804f015a06f42a28fd308f6459c09581330c3e2c3a803c7e91a9639ec9ca86d924022a5a337c4650e82117c3374a9985662a627f7d267244e0d7c0fe80729fa71bac7cec61b27192a4649788e915212b1630d8ac49ed302ec2a24f23a8463e72727c47b0ac138a63d68a069bef0db47274b8f971e266c19c897a9bd328047f489d692bb186c4ae4db9901a1e9c8fc8a4d1fd2281a6c2c6211cbd31d600286ad06da0b4c2c593ec98b71a8c85d4c4985b237aa114c0530ef5058601580210d5a058406b90e50b6e08a403e871d0e0237743788c490c422fac3af8e2924fa066c3998791283a165401a80a71ed12bb687291bd049a25845884229805605848fc802b02c2008406b80bf1462292c872806f14d227947198a0f04520ccc1b88997139a34dc0648c5b13f60f7457686f108ba096c55882ef1b092bb65349201219108a601580211c66283c167806f14d21ab4901899700820cfc63a824282c300ac01086ad15d9035e0b0822901ae00ac0108aed9dda265c2a689cc81af16d40158a6714d2035c5258aed16bd08a634d82288aaf04cc1d041618056058411485570b6a29a26c2c133049908a60158115045200822abc1610056155c30f8d85004243942d9896903aa0b3c020823d041e01ec15885291651361601587e902c2297406b8a671fa649943468a208aaf00ac4e6802b02c229744f28cd3144200844d98a670d2222b20b0c02b13ca035c30c8161141e1a6c2da8a69139a0b641de85b70aae2c3a669d0e50b6e334a163c02b058d1c06719802082c31a6c30c90e50b6e2c3c0ea802b00423614533861902c247da163c6d90dd648043f74161a1ca16dc9f38701078a2c3c23d87f504f204cc17783a081af00ac4e68de901ae2794633833514ce38cc50740d782c2055c01589cd1bd20ccc6fb8db914fe145c06b8a0f25a20d2c5338969132d035e0fe8a7f00721a7c6ea863700323f7407e9247058e035a6fbc02b139a37a44ac8db9805627346f4822902c2055c872853b03aa2e7432c42298d5604520b0c1610b6e2e720b0c02b139a37a40b0938d03aa43920b0c02b139a37a4199816114ce393c2c59219132d058630f861d0c321e3c01589cd06661ecc9688c6706a604544cb816101560cac1968129045236e432c4229805627346f4833303aa0894114805f0216110c98a4de9804226cc1a88a669b7313c4549833300560d4c1a892d118ce265c4d990e508f614ec29a85b703aa0b34093823b0e022c3c0da934f21e60cac22191689b6746fc7aa85a09b0b1a6c08a4adf82622b7a64bc6a3022930565258c099e8628825dfc401256e13240d14b6f869a499237cc4c90df216e498b4a6382b2) (ReplayFast.packedGroup 6 0xb4497857d05ea2d7c4994357907a300434d8b2f269e202c1688dc485eb00cc60d890e8067240c016892f09c6247c016892f0a9a00b4497803311fe0d5c5eb891280670bd449380330d3e10cc47d8cc5122e240c48f802d160e24ba219c02d125e0d6448187970b0100ce016892f1246244c349879516de240a018c2f5124e00b44978789005f186435181fd20e237848439126805b244c0168917005e00cc48f8571006224dc015891b0a56129c2a94031805a245c48f8571005e00cc835402d85ea249c6d2806f086624cc17a8927106620fc49b890f12061f542ad891b005a23fc03e909d1cf100b62198923005a1a5c489402d907e243c2198923120600c401691928ab7354c48f4433923e10cc2ad8363121e0bd44938af511f6260447f8913005a00bc360c57f1f09156e48384330666240c2ad89370f56338a2adc2f5124e1a7425ac8331a7110ce17a8c8d124d0bd617a855b0e022f0c2ad82f50866245c38089130d821ebc48393c111fe247c7ae88fb0afe00b4017836309691c06491870111fe1a2c3e983331f82240a3e9c55b0866245c17a8b408e03156c36082f50f5e42e448346c18866245c2ad82f50d821a1469c46c18866245c2ad82f51b62182457b89228c0b209441192050c21156e49780290ab61dcc489868d1b61156e497802905ea10cc48b8605126e1c0447d855b0d821e9467189028f4b300c3c9cc230c211b0636088ff06a2240a360c433122e0bd43608789920e0cec48146c181be1b04601455b925e243c2ad834d12051cc6346857d2395156e497855b123d1c0649787010b03160448f46998e3e1a62380c35312051b0658d86108d3333ac3c488248c0b244c3468605175d1a561b28bee8c0b244c2be891e85eb240c17a892f0f2e247c302868d1225181617a892f0a9a47d22adc7bb0a9b15f448944e3869a00a467142f5906624dc3d382f5124600c4019863d0d12244a17ac90305ea24dc015882d106a246c499891f0b9a243a17ac2f500de24cc481879b0f4e203401880330d4e019c08f891912561bac17f8f351552186c36a84b788c2387a25acf85121d0bd64818433122e12d449b87a70d5616145a190f505e912d60378933005620d448d891f121e1f642d38d21120510ce219891b0a561eb401780330ab6129e2e2891e886700ac49b891f0b9e1eb401780330ab215c4489433f8c3e18743bd42f58666338a143ceb70fce28f2127d29113810876131825b025a048c263805e83bb01dc03c8fad22c1021e41e8f06810b01bc51d4083a3de14243b54069a24a28ba027c089023d011e30887a4807738cc501401b800a006c0168ab6800b013c49d804712de162c01d893f000a011c4b7803b127e250c2c5894f00d23aec4a34069810a25cc1de821c809f01a44ab8083010e013c4af4069808e25bc01d893f00d23b344b94069849e250c199806903b9093e023896f007624fc110c6ad168501a601d893f008e25bc356883f0fa639c40208068843b0cd49ac4085808e01bc4b7404f809e4b8a032c6250ef5011e4af80470f2e250a023c9530afa011a031c07100bd018628a8dd4808f011c3dd404f8b8a173c4ad40498fba204a023c047129e0d344a1404792be250c1a9893b0676251c0238973009e170c6b5804912ed011e4a1833b128e0d4c49d879712be011c4bb804912be013e7df8f4e8093170c2e78ea8808f00ec49f82d3101a20dc631895b074a169c6a4404585ce43f201dc04f12de250c3cb806100c6011c0328045009200ec62a868f050d013e02784328103162c7c88b0d02ea2202027c04f129e20fc0308063008e019402280490076315404089530d223f7c25a846d11463472040c06100c6011c0328045009200ec62a856f24ae251c0f38943066e021404089530d220882027c2f5128500ee01d833f12de011c024806100c6019402288dd0d2a1e54143403b807625bc027894306660d24867883f129d013e027821d128601bc4b98dc703bb253c1de9358809f01bc4b9869d0106021c4068dd112b6257c2b785a70c0900ee4a98699007606f41278f748077011c032804900c60114030804f27ba250c19f896f094e25cc4508963067e25bc34d8c1903ba11b419f896f12a60204043803b096d129e4a1833f12de0d4402380650092018c0228061053e23740e486951ee90cfe19f843380de25ca19fc94305ea253c19f83d58d420ede41f8d38867f1a84027894305ea253c4af8957067e3c3449d8575076e02040418c690c150ede4ab894305ea253c786893b067e084430c91f303be40a44a380c90f62324219fc333069e3a8449d42f5877a0d249ac42a1846a1fba143c95f1f7e47d210ec56f12be21ac4bb41dd8d32254a0d1c85d1661013e0d1894300ca018c0308049008a011c70c88dd009e07740ef8fe483bb07240428081043a1a5c4a941a38c42084455481a303ba0a1c72f41a3834625cc4a1808501060a844a783bd069210ca16ac6eb1b090a861088aa91286013c17f864f034625cc3108211054200ac0108ab112ba04144a3894b0f5642da150c6210da21b543988aac8347084402781a312c618843798fa91552397a145c5c90c01068e027821100de25bc3ca8695034620f44a7835724c9068e310871d0dda1b4436787650ec634bc15084e305aa2cbc61a404f8346013c127c3511285)))) (q (q (q (ReplayFast.packedGroup 6 0x28140958b6d13e11f163d992228e1304cc6d9425985ce096400547058dfe1962262c8f111c21c3c472427d9cfe002a0eec9e314a605ce4888a5a820f18743c840ff84fa077400a813101fe16d40e2859d1b661314384910b0e0a202207fc27d01fe077400a8173026201dc08383470f8a170c0c088eb273e1e3c49f444da40249442d2844c927f00ac711800924022bf495690cb18fa081c3508b388f8b01dc098827d020e0d1c015920101fe05cc92881dd0b3a168c2d284691ac6113615083819c46002453091bb259e01221a3c2a3068e448a083c27d01fe05cc0ee813100ee041c151859d0b460d1c2d284691ac601dc151802b2402494459d856501ba15bc567906684fb07749f184d10c4e0714872825b250e0a24827410783ba00540988077020e0b9c12cc413273d041e015817301fe041a0b8c5a50541041e08392510f89041e90e8a67116e299477390d081ff077400a8173026200ac2018381020e167464083470b4a16d42d983c524a22eac13e827701fe064c0b882590ada1134228883f0b19115652f89c70676277a226c56f0666113422a87c9269d1156900894281ff100c0b98131020e16742d98bab190209dc1c0802b0b6a480492880790b46374c1e285a503ba00540c18455089e0ccc07f82590ade1f1c4a140ff820603fc2a141078702100c0ee8015026205d449f81c51b6613142a2853d0e12443c5d5805904ee21dc083844e927f0e040ba8403026205cc2d285b521ca16cc1e28bab04ee24fc22a494385422e5a49fc175089e179441f833324a247ec87143818806077409884d1038a4044872826b84b62eaa106c13100ee09341ce939f14c60f6a0eec13104d616742da82ef19020934201802b07022104106825b03ba0a0402685a30f22188436381150ec90e06098826b0b3a16d40b98c8100560bbc1268403041a096c0ee9251074a104c0be85a5001211740558537017230dc074426b841a0bbc0c0817f237a0e040e2420d85de01e45a7818102620e8c05292e082e709ac0b9820d0e0d0e06098839d049a13247828a6300bd08361c086eb156208340ce438188f6187400a826b02e604c41c0870919010e069f389eb07011c2600a807721ca099c0e28545209e13148858155221e0f6a135c13100ee2bc413590e5190207140c086f90a8a1c1c26284d100be099c0aa904e8e0f2bc470f92e08df311ec70f916684d704c4135847b05de387c81c824c84d72bc4098826b049a1e3c9f386ab07030b0c32b828919a909ae0c086a7070105ce0988181190209ac3838381022a06040988c8104d61c1c1c089eb0a86104c201817d02e61be476d858c8e0f04c40c08c8102fa2a4c81c847b0dd60bbc3fa80aa8df32cec100849505dd09ae0988413080606042ce8c810a6e14ec1c086f913d6010c1ba826a8df304c42ce85370b6e21fc43b8e1f04b10e0603c93e7070218745a741d38c3a187c2ab41af86fa3c041e58707035e1ffc0eb89eb0e123c043fe87ff22161be43288db308f204ca0d7c9f713921c1c0e889af03a61c1c0d78d62927704cc2d047098056299c30d86190c3a06bc52f8a59244e04cc3ee870f16ee16720e9c9e113ee074c38387090dfa4e32384c02b14ce1e3c30d86190c3a187c52f8a5902661f743878e8b07391c1e78087ff0ffa4e3430d86190c3a187c08a81331b6619620e9c9f70422074c554802b24ce299c3838a591b0a305c6f28a5f1dce22dc02447078056499c4f08a6703ce305c5928a0a83a72aa478087070e121ff40eb82ed03a64c8c1d04937a41a488a499ced7015524be37186e1109d22de5238a2d235a17140158a3a90d33cac4d7905b13c117468698a02878728145e08a4085fb28cc81e8a0083432eec4ff401d8b1626144c588b705b21e6c2b88ddb0a560ebc2ee8d650ba2032c3cd82d916c60a74183885f10d2000c0d08fe705fa0f0c00e492b853a217a493c00310bd248e1dd8cac923f26f429589be922f245c4de491b9086213a48ccb71091a246483f8f8d0c1e264248cce031359245e4dd901512f9244e51790d7137900160028a90921f0014799402d805a001455941c1805a00140e0419f805a00140cf421b805a086a447c005005a223a04dc00501350fee016800507f50bde002802d05ed0ea600283a888e300140168470890f00b40028486920f001470b48f5800a23d20b5c005005a05aa071c02d000a038a481c02d000a41ba298c02d0a6105060168140803f00b4002801e89fb00b427e48ff805a00147f545f9805a00142fc40b5805a02d214dc02d000a0a6a423c02d108d000e0168002908700b442148fd805a0014547485f805a001442f485b800a00b442d484d805a0014426484b800a212a42bc00510ad012e002804a90a7001442948fb800a2ad2427c005109d23760028c9890a300140168850914347c4734486b978225f2424ca03109227fa42ecb93023d1f4e8ed89de8f131a4454a47019362278c2f9cdeb14b516067648f931351156e19685f30651154e5038a05133e4c9c504454d8dae14448f64287850e4c7a271c19301ba043a019c83715d600ca253cb310ad110ce81b810e85eb1f5485f4031852e0c1c5aa402d8062244c016891e80673014005402d924600b47a1892e806300c448982f5123d00c6019890f005a24bc481835106a623fc01888fa85eb) (ReplayFast.packedGroup 6 0x712088c1011d9611ec4598a0b0c32272491185bf1b8a14d45a68a470f22352c7ec86530fea27dc4f081d5014e0f7c1ba804302222d6232ac65127ce19545a68dc5035a3da2459cc1b2445190624b874e896719044b986fd1165116e52f85bf08b612fc2598a3a9167190434288b3020225dc4f8864113f6291c2da8a3b0ffe306c5638a0b12de299a4f8c68512e619044fd8dc5020225dc3ff85bf09724fcc52f89f1148e16d451d861914b22b1c91e8a6693f704044bb89c912e6190434289fb10120e9488583c908fa282c32886590c3a187c0de8545015a02e45f8899293f725cc3208685097227ec30d933d1f5127ee080897713ee25cc32084b90ede297c40489fb0c3229645318a3b00564aac53385450e1e4bda531c9730c8220243428a630a8a196441e8eea94c704044bb89730c82202423e8b2f14162b04533896f148d27ee320810112ee20244b986850ca211f415a8b2f0296459c51d8a47020225dc505864112de20bc53341c586fe091c12581c492df04044bb896f13ed27c632889eb8f2211ec177486b936a21ac4de49df931628944ec80c91e2d26ce2f8800b22d6209a4d6cdc50a6a4ee24bbc06f0c8125ce320810100de3b2a4b7c76f11491e2652385c30b9231b451d4641a4a21e24320922a92c712544bc495ba7a24d3c70785288e0b11f438246418f12190471989690f361a143ba876f137225f44e0818d11de15bc2c289bb137a4a4430184a90aa123be4b4879b12fa26e44e087710fa243d46e88333136a00245e089bd11de3652166c96912fa063494885fe80af18641b68b43137a32f40048969008237dc2b78c9503fa015c6f082cd1c9e382c00c9271137d19063c4879b0d0a19042b785850b16256c4afc775205227044de897d136a4a4455d495b8c821e244ad80090b0a1e6c3428833133226ec34889c50c3247cc3928ee5162611ec7ca495d931e28dc74789dc92b719043c4879b13721e6c2c2858b13321dbc4e089bb195e4a443488b6d138a047c4a7c6191ac5246e48d8a14928f28443488a288c831e243cd864092371a4452146418d0a374400487cb107e251c23d847d0fa226644e089bb13721a444e28619084a1e54589867d14da24fc02f831f8a8216dc0a689bf211626d4101831e884b1f2c41f89b9137627044cc847b0fa20ccc3208f3f123602b405c842512f9251e34287cb133226ec281869113891e260808a650f12296c4ad93990d0a296c4a3896921ea253a4adc10114ca1e2452d89470b0a162c50f8a2f2106265434889b112ae38544f149579c6628bc524877110fa29a48dd8b632466254e1738bb524bd251e5298689143d1e26928810114ca1a143c48969128e41b44a7cdf712973744074494792d216144a1c0410c3238cc47b9115192a2cb43a690b891ef18643e188330e4a2f44589850925351e264e586190d0a1dd43c4856f0b0a162c8f98ee508f614e44a18bf30e4a46ec47b82031a1923de47b86191e924a3409380371fd204841958b9d0f8e20724a1c58b132a1614517856f0eea1dbc240849900f6250c1038fe91f2a20cca0d494383be28bc1018e4313c51e264e586190d0a1dbc58f8bb11b8e37446008a0d14d2140c23d87890f2a2c4c33e81df14da24fc4a18203164a278a4a1ca69141a29243b8854103ae3bbc872814d20f20c7c5dd89e2863f049c18f80aa927f0164594827f161d1e5658f850308f6300430c87410e52449c79f87951f0615847f947959bce246c0eb8ed700b22c442f285c08f132c7c281847b143e371c4d889cb0c32190479f8789224e1e548f984230f82246e0d68af28f834ae405c80a306623eda3cac0ad149206a405c8995257a15fc60747899e7e186433e81a901461e42320cb1f0c322e743a080bd017619f41018fb68a07186472941018f660404911441b88362eda162ca1f0f1228ba0e2c47d08f6017c048813b123504063cb89c10f2e31fc0808797038a0b142e4882f13990efe30d92b70d9e1b5409b8bb50e6a238c0db88631b8a09e4281847b174214d40538568858b1e5c25c926d0f8204043b78771058a271c30d86cf0e1a20bc5fb42c58f2e1e543e08101137a0efc41e8797139a26ec93682c5197627143208bd7133119069368c011e7e07546e2893f10110b163cb89b90f660ccc1ac853f1e5a00e44be80df1a0e1aa42c38f91231e145416243bf905e040693686fd100a1e5c3ca926d137a0efc40187971e7a49b423e8b2f08f61ecc6e28535050a19045e786850ac20402320c61f0c3219048c7903701ca01047cb8377268d0efe3cb8b45165e26e44018dc5050a3f8432c86570d0a18744a1908912fa0efc4dd49438b4a14dc95c80b90ace32744be48f19dd6195a3e2cbe5224e36f4005479598361e5c93681c50b8a1f0447887750ede15442408943101237143e287971e7e1e540ea8f3692871e5c0e285c524da1dd449f8c010f8924fe3cb876f22164dca478c7970eea2b1c5608dc5050a3cfc3e248e590622c8c40285bd165d1f169cd89c48f831bf493647958f6647143e08a7f0a7d1aee30d86ce838b1e5c25c87c50f2a239493685b50b4216642e181c50d7611f427b8bcd26b6142c27d85870be11aee01589cd0b6a48343b791e922161aea472c797137d1e563e28797137e1bf425c85b50b4216642e1802b0f2a1dbc52a8c171722)) (q (ReplayFast.packedGroup 6 0x391c6e29131107622f2435c6191c6e194a41dc8091802442a1abc6fd06ad03560c683551f0a035407d48318d4e257a3cac36d19791dce3cc8d4714691dbe4e98985142a34dc4fe41e983d24a9c388c57113091b067788efc8d6f287c3cc8a168cf32e4c7a388968ab729243cc8a40886f01e403b849b002a083a174c9950f3625f2080c03f0d81015e080805724a109b64ed879913c5015e136810100ae027e04f89e2848f351c4ea409f8f3626d204ec2e90ab5015e68882470202027402b84b3013e3174162c0a90eea10dc3cd899514b6287c51791bb215d027e04e8247013e12e402b84b30d6e04041b389730ee602a433c8009086e1e6c52d9243058910de3ba84368cf30404054824700ae1dd40158711020215bc02b86788d6f186c37585610d9e25e428b849e813f015c04e82470966040404f80a90eea1adc388c79b086f26ec94884368d6f255c52d46798eea296c50f8a2f25ae336204fc09d013e187423d84bd8d4e3e2204fc24700ae0274259812720be030425e809e8bb70e8c154939e897f32ec50444bd8ade040402b8775015212f43cd89c525223eca25ec10100ae1dd43b78cc8813f1f4425d81270ac23a3482f809f1d3d12ee23d8ffe8967161407190f5084211ec7624421824e039482f43bf89e23f3c4a4426d84da040404e83bf1c6625ca1dfc2470202015c1df80a90232265452d8a2f2106385450f41198eea1e6c4be811913790efe08083bf24a10f8e4d8879913510efe04e858504da0c0c12381010d4e252c477897284db091c080809d00ae09b41f1879b13720efc3ba891713890efe41f83be87c71dcc5068a5b107e287c8098a2f077f347469c925108fa11ec8e8426d80ae0274080824706060844215826c870720cc56d90a50a16458a136c77524a20dcc65786a716861e6c9a0424b949a1e6452d4247820202742c5925118ba015c04e8101096649442c593e1048e0da41b7897301e612e400486a704961e6c52d89e31eb2298430d8f350dd6485499e424b80121dc475192c71a361c3493186eb0d75091e04e810124a2162c6df41e98aea4a9a0a4cae91f31046694889308223284c2e28a14820301bc04e40e381c611ec0f240e383ca344463840b1906202c204ec14902023b2c91181111476015c52c88e9096612e43b9811913ee02740f485bf1b8a2d3413680e3048d07a608081491d963514911411982023b2c0a49223105e335a04ec149020227247659223022228ec02b8a59096612e43b989f7023220c450581e90ff60274123ca5f0c361b3c50e870d077e2a5451641e98202052491181191062282c4fb89c91d96044451d805714b207a404e8a5e83d3040476592230de6218c0808ecb0972186c95b86d511c61e4208cc10113ee05244e48ecb2446044451d805714b23b5452f80b1013a282a058c8e5169a16fc609409d897a12fc08088e9096612e43bb87750ee61dbc3b883a70bb60e0c1ee83e307be0f8412582470d6e278444780050cbe1984058809d0902077c0608979024e0cc2071c4bb097e12cc3b9876f0236038c08c888f0e2207a20a4c10100ae29645338111147612e476584210cf20522210c1011d96488c0888a3b00ae296437984208cf31c3438786bb14bd108652f923d148d06be5c8880882931dbc3b88d7b148d045602e90908223488c0808ecb097216d42d0810100ae045452c81490a8a11f408889f70dfa16d40158a670ede24dc8f4814b14160ad46b7861b0e1e297a088c5b5201604420a4c5b50b424aac0a48111835e2d3490640578202015c088869b1d950b36021886c82231a8402bc11100ae02a6524879b1381015e08892510c3202a425c80570f820b342c2918310d64c3c8218c2f21ca4f9c29d84211b16334c3ca4421a4a2186433c893e859b044492886190f2202a416684210c323b9423d81ad0ac224d23e0ca3d0f3626fa210d25112d238cc0fe88f7128600243cd81c4859b04449288619015212e46c591f31f0625dc3c88d5725621d049e041ad80f601dca1e4057897202a408880570b1e494430c8043059a34e42c28b430402258c8c1886b106620fc821856106e610846108b110bea01dc0ba8935021a23143e081ad161d0b36928858f0c321dd43b791f31dca0b3450f8a2f25ae15c42a8848117e60ac47278bfa859b1dd43b787710f3626ec94889bd0ae215442408bf30e1a1c9441d40578222494405484b912d238cc16689430f36169c02b897c859b49442c2898111de252a02bc9bd0aea3a3c16689b500ae26e24bbd25112d2186471988f7128600243cd8d63038925ce4d8879b133121ae30c858512c63cba41dc80f00110f0e788886b0caa20b441d8009038a1e741e1898c92df34e47668b4310760dca459c07b0f2224d4a06486b94821e744e0465593b61e744da445b9382071643589b8822301bc054d22302023b2c30c80a927ce37143288b4d09721e442a28ebd0caa02f44b1858c815304047658619244611f423d8fd9015214ec15a81550dfa2022054c10102223b2c30c92230f2202a40d6829e815304044f088b314163b2c6a589f707be27241d386190f2211f491182b500b211ec47484b90eee1dc405485a11476116c7d481c488b704044f088b3141627dc1ef89c9074e3b2c23e861924460ad402c88e909721ddc3b8864f1fee071652f845b0976) (ReplayFast.packedGroup 6 0x42e4338811110920df41ef87cd06660dc45ef88df90ea1ad635a898682331fa408c80a891af290c43a8a2891ab269c43a89a280af015c91d48d3948a28ac43ac5cf0b8a00240158022847f35645da4111847e00243ea81110b9e3b7442485c30d421a9c97e85571ac22a5c948423f82221fa42e1802b00461f642e285a70d4e2f1411982a081ab08fc06a41118d0a170c08886a10d4e21d4454c8271046106439589b290eb290c5208609144a1eb42e18edd0aae3d84469455781fe42cc22e91f10de2096c93e8d590da6155c7239360903b2e0c76e41118b86044476e86a125f904463508a430222290c2e1860f178a2912088c685144a00ac2e188230e1a2a5408847c18cd20dc4410408385a61a8c041867a8c7b0c2431e440f881e324a360c5b51e3204ac70d900a8d5712447154663a4da3b2a09cc5bd1b8a16d488581391e1d18361078f6d0e461b420cfc19f148508fe437885e833f1a1c5f0406d957e268a035c23f04fe0902011c06d00de28f44df819f1402008c6f8901b152d008e01189a5137e067c500806d146a07240378a3d0bae20cc38f882512a2047c20a806b13ad175e0428a328b63052c17543e983921e6416c833705f10a3e02e82d104b6198c91b41a386c62e2c1ff81a31cad021601189a500da28d4147811f137e021479342fd9732026e63d809a851f0fa40cfc9bf010b284c01189a5107e3d5c4c4803f00da28d434b87b3010a28f43cc88d503920d3c17e860d043e088c2eb81df033e311c1478a3689071e6494f42fd804626940368a3514261a5c3d9808505fa28f21f4c7b3010a28f40368a35140226fc1de848307d231dc51c4483940201b451a87990046269481189d687d31ecc042800905ce3b3c01189a5140226fc1a4806d146a072451e8799142622ec6b18a370c520f9c5118585233631c476243e7877a173c2b888de85fb4cac51c4023804638b44c4402385fa42e44df86ab146e275c3d7833900da28d417e8a130d1228cc2bf80f3090601bc3568e33147a34e450085ad0b5e288c75c818d27760f9c1f480230b62006c07c46ab85fa28cc079806d0d4a2d2c6a689bf1a7228044eb8a231d722f043d8800922264eea17ec2fd137d191685686c11bcd0bf6079806d0c8a288c3558a371a9a275c037883f10660bf451e46ab8c8a288c3d6806d146a28cc037883f1066280400490011b0e275c5b1836707ba3d6c509939d0d1212340ef863c8c8b120c2d28ecd0b0a379c51e80ad107e280475d90d713ad120e2418051131201bc3568e33217228f469c87cb1402275c511856f05fa28cc0c68d3718ca22a2241c9bf00de20fc4198a3d14020aee6e18008816716148568ebd0b8101b6059806d107e2802036c0b300da20cc00442838b1243d4021808080db10ac406891720020a0c353848300da26fc15d8eed13ad0aee3d5830b1022077c386890880db1a9c14182bb134a28dc3228bc9137e0da403646458856203448b900105061a9c5198f7d09073bb47f1430b8f560c2a141c2bb122e28f4406900101661a9c24189bf0a060a0c23d84b38c321582241c917101a262415d89a5146e1e9c4df87c100ce047c0368bd914721c3c30784830c3e284c2598691152a288a28fc61d0c3e2e7432280bb00e21514026839c8907245c51e89bf206228dc5198917137e0aec4d2880d0f4e1f04033811f00da2f6451c860f0e1e1a9c3288a13007e15fc3488a9514463bf41d6c0c11f0901b63d3842b13ae3f8c03642bb8d56245c406900108560aec1b38b43144628cc76e8b6307ba3d6c1738bb514723a5465d8a36857725a448b8a3d101a40044df82839312275c6c38fc5144502ce3d980850576262414180b311ca28f457b82fd14450aee15d9189146d0aee9b289a511ca28040598009256a0a0e141806f14790a0e4eb93c1137e1a9c4d280b3001223945008a131a72288c74b86d9103a181c30c861b146e28e43488f5281671a9c47788e5140201bc51e828311520eb4519851f1312063435387cd066637442b784831472235469b89d7278226944df8a13181e2d9460888750b6202cc15d885b109e24bc2d68d5e9153047c87c88d71045147e353858b1ba10a0e14186190d3a3c8c5a44283946e170c28f86a7050618442f5872d11524db2141ca3311ca28040378a3d0d4e37442b789d70f5e120c51c860f1be223545118a13120e26949b289bf0f82262416c8e43077a06343c6828303d61fc479d852f108624ba483ca2320fe162c4c4451f8b86147c08f8735882a209428c936f12ce05fc0bd8d168a3f4f044d28a3311ca280446a806f0d4e374451e8f410ade26fc59983ad13120634608887516ca13743018a13120e147c47e44838c361bac39a8cf709062f1239ac9310dd6186c4eb87350e3e1812498c61b0d3a00960128d888e6b28cc4728a011daa28f451b89311046209c39a89b30832047c69b8b7313124d944d249318dd6186c241c71f104a120c367467f8d3a4154738904b0cfe081c49a8af2804b3c8c01249178f660212472c6a70f9a0dbc4c4842b1bd2239451b8e71134a284c83f88ef9a72288a472ce710d3a0c04867836f1312275c4df86191a72288c471ce7323e519fe30c869d23e619fc3088c26918b375c177488f80f601dc2f8486d89ce3e64412483b8de6186434d829f0e3a0b543678aa904f2))) (q (q (ReplayFast.packedGroup 6 0x29fc337812687071a9c1c1896d13610e0e1498a0d04220c0c3538a4904aa073c534838314b618648c491f30a0618bc84581ad147a3fcc2c59231161d0e0e4e582d90526283419e8211039e29a41f583030cb61c02149c29314b618643538f0d132a09545178fe91c66278c47189ca85271a9c78682551fd238cc959425584aa0f5412a82930d4e18645f285851296410c24a8560852709541ef8a49039e29a42c48af51b8e278c506829321160212149caf51d3216246e386a70c322f94021888d2086509c6108eac84ab0f7c4d886a71492287c0e78a6914b61a441498589179209d41b48a0d13c63d648458a61147a186c3758bff2462223412a800a85271a9c1db89950d4e28341c186a71492287c2bf83df13620a4c77e80c1277d0f7e35393c31c660e0c1b38b42870716144a5434585522a8219ac4151d35073e5248a1f066a28bc2b8802b004614ac96b92a3039e272c19a8a2f10662d241ee887d194647920e7c34510660e0c1ef832516921f0c0e7843b1cfd0f7e19a883314b61f34814836f25650e0e1a28a49143e0cd451785710056008c29592d725460dc63928325111e0e0a1a2ca49143e0cd451785710056008c29592d70d424a8a19ac833081a0c6c19a872b0e5a002c3088827070e106408f84b50d5a4a2219ac40d0636296c4198adb15d62094687861108360a948f786ad257d0c6e41986a10e4a2dec18b8adb15d617b42ae8760862f20cc5a442f180ee10649cf42c78c3a118432841ef849e08542e181ef1dba20d482c811f047e303412782150b8607bc76e883520b2047c16d807f047e234c3ca88d5064a3fa446b91a70ce22e3c30781e71bd60f74414870d0a9e251c33041ef842a38cc0158009049e08fc46988d5058e047c17882f7235625ac0f742f7a352186434e920e85e300ac004823f11a62354163811f042a0bc48dc870f05ee19c40f3860f03de1a4433040d58f1e035217bc2150b860d8c1ff8d6305ce01140da82f704120aa41d1839b02660f1487291e285ef388410a42f1a36a388c8d4836307fe358c5c582e7261a188c8798ede858f093c3cd821500ce46d454d8e22847f08542e18ce71dba002417886eb1fa6186c11f8939267a047c2b084c91c4613fc16342f1a3560bdc10a83170c4238cc3508d5b20520bc44598498862f047c3cc880d042a46d4719806685ef203476e82150b8620fc2ab421581a2009c4198edc8223052c59840d18056085435681111c4619c4068811f001221244b689df10ea4dd210ac0d1023e04440158e23058d0446068811f004e170c088821511a60bdc3508b090e3a18841278dbd00163f342c842f7805646d4163d195049d0856424802b0012034408f83e524aa044446a884900560024068811f07ca1a84127879b06923bb409f87a90d6a2892088c367004e00ac35688490012034408f83e50b8625b402093d9022244d48da82150c36189c92786ad12da010401580090faa38c437882cf1022090c38688bd0f6e0ae672386d2842b215408f802b00121e442b084d1211a3bea088c6ad12da0104015800911a6044492a83670d5a30c43a68b2c8223234c0158009022246e430c807c822300ac5e5800881a300ac00487d5004e21242e180ff01a2234c0888d6305721d1477682c7042a32ac9f881b50a26168c2cc81330b4a18745ea91aa842b212401580090faa034410a8110858f03fc4a28f290b46144c6cb42b98056212400487d501a2044415c82159ac6093c3cd88d3005600243ea83450c32085215ccd6305ce234c07f802b0012170c356836712da4fc402082b9128a32ac19581b507160e5c09981d3282237248d542b98b46320428387b68223212401580090faa0344338811123721a8412782b9200e01f215cc24f004e1a84004884911aa0ae46a5850285731e6c81191aa822300ac00488490ce20fac3ea80d11796234a068c5c308ba2b842d28d21049d009e2e1802711a62f1476e80d10aae047a068c02711a6212406885c3178a00241f2824f0f3642e446a806706921ea45ca8a250bf62daa068c8490b86009c4698bc500120f943ea81110ce2388c17082c711aa093c19a82b92372225c6fd906316d201440f6885f13be435c43788751a6e0342163c5c3004e234c5e28e230ce221240048111067a0ae45b991b885733f940ef808c804f170c15c8edd1152047c013867110920b1c46a832516e6235a15cc0270ce22124015800907d60b1c0888bcb23721f345718372804f0b1c3eb86b1022221243e6824f0f36009c0158009068a085430c91f3062e1e4210ac02b0b8646d48dc80671796047c1ee82e70f222bc406ac61d026648d2013c1110b863b7466092ed023e008c3e582c71ebe2ccc18188d510921e6c06a8d2b142a23547af898b007e28940118edd16661f3442481c91e8a009c1ee841b063610b439582b9042a242417b88d681ab15bc43a85cb0b8e237c7e58a1107c200fc06a42c7a1720dc40158e2310920024163811f07ca1ac408887cd1b5a2f2c3868c7d23723004589861914da4a6a163c3710056002435881111092170c07f80512172388c33883eb02320f7c03d82c71b5a2f2c63e91b91a96381457884c10f410b1e3eb86b10fd2144c2cc85a521ca16cc15082c717190f7e424867107d61f5c00582c91b2647ba1b8c5c31dba0dc4454811e86e3) (ReplayFast.packedGroup 6 0x27dc5058c250aae002c6b6818116f208e41bb8663269e1aa49be437794b2183c75889c913ee0b6c0158ec3147508e60158a3b0a5628b42b685670b0e14d41bb934f0082313421b865704721aba2abc52922fd154e88090fe8a9f106420b800b0e561bb457785110da60e24402451391d6433419844ff8e4a1a6c7c344dd96f21c945a48b3f0a2a106a25fc7370c2112d65268c451389114e16c8ff083a7187c3c78aa903ae074c08a43fb8a8a02b466643f3a3fa151a1e0c36b1d010df6227875908a50b061d8858b06d236fa15dc2bb01350abe3218541055e150a042c0090faa026c75d808503de42743224085a3f2050408f809b00121f545dd89d913a625fc0c6857f0bfe16942d385410a7a021427d86f907e50ade00585f50ace41344b085410a863f5c55342af89e217040a68ae6844716b43708cfe828300243ea879b06fa019c75d8e248137281c501879b0fd227f404d856f0b16161402081ef13fe088c246814100121f541578085056e047c03386ad0ab23ba44098c89058203041b383dd0e1a4f6431b832b024e134477d42b78282280c1578085001227f4503809b0b0a27fc0f7858b130639644e880c3097d0abe04d8585043727fc4fe8a071a8e280a0f6c29d07f5050604d858513fe27f45038a030056351c011409b8f3605044cf809b005631740118a050fb207242a988330f9e0ccc62e8a05140e1c7c41283dd03da33dc62489d083db281c304802b004627fc111852b19c21e344e882db043e047a04dc9fd140e280c10d8023096a05043cd8a0700121e9c09f811f13fa010c10d8023055e267c34881ed08ba2744173808101350abe5018a07247a282210dc1410f36281c00487a7027e047c4fe899f0d2207b44e88d630c0e030c504870f152a04bc4ff409d813a1b4a0f6c79b140e00243d3813f023e1f544cf821b055e28141f483c103d90abe353921484374edc00441ed866e086a0a0c9fd140e1ab44b68ebb130627440a085a50c8a07bc72c89fe82831ab46e88a0309ba021475d8a07028207b415b8cd30a7905064e882d9140627f4356896d130615fc00487d5120a232c3cd8a05017e182434481ef13fe2a5438c90db07f23ff40a087f283db274416c8a0313fa1ab44b689830afe281c00487a70faa2414465879b08f60abc0f789ff25e6390c70f90db03da28241fc87f30bd20502157c47b0d5a25b402080090432191477e82ef1c3e334c872896115da191c1678347055e08f226ec6ad1ba23aec4e88a0700121e9c3ea896d1306280c2e48e8f25e627fc95680bf20323b1225acd4713fd10b66a389fc881b0fbc5e543e187d60c2a186d40f180d024e049830c86531b446e7876883470d8c1ff81a306560ca41e38b311e0a0bac10440e190662abc07090dc87bf20cc1d6cdf315d618443f243839a8e26ea1c0cd2113750a4e545861084ab125c6b8856c844738a44ff421f90661cd466041f385ce203c5da8f02839f26d469089d081f317246da40e9907e2f0a063c14f033501a6096839c803f095450f80c700d216140e7801f01f219140748145877e3472063c01f13c6095452980f914b61824517925b003e01a4888401f9492073c53480c700d2265400f857f143d031e6f892071ff2030e1738dab01fe3b3c2db90e523e2215461f825b02661b4c175809d899e002a00fc01f145e161492b8ebb136228340348995143e00fc04e85c3075a2c4204ec01f145e073c07c8a5b24c229a465d881314c2161492b80f900d2073c534923305ce117404dcec51d9e31c200fc25514a603e452d81cf24c201a44ca8a6911da15242e78a1f21061a245cc801f141a38cc4d8803f0135007e07c8a5b04aa294c50f8689039e29a42e78b990a9201a40209261132a23b400f89b10d5a02740ef81f2813b0d9c2a4809d00d648e200fc18d0d12173c1aa803f09ba4efc07d8c7b0186031c0a288dd003e087a07cc25514a6088c4d880f90d2e287a111c06904aa38cc6a6822281f329243508069132a0954529821101f2278c8148a0d257a272c9288e75212e27e414985852726287c2bf863908da150c0568c0e852703e44f189cb04aa294c3509029141a425c4fc939300d226545178a4901f2278c3509029039e4af412a92510422294c73a89cb2376287c2ba863908da303c05692a50a8903e6181822301f2272a111c6a100d2073c4a58585222903e612a8a5303921e7403489950d4220fc6e38d390ade287c01f8995145e032416c8343060603e411182f9189648fa034ce2d05260da41c0838305ce01a46b1910701be296c776858b039e29a4a2291bb1976298476788550ef50e0e12a9251039e366a034c38105260da42c580691aee2a0406f8f7f0a2a0cb40c0861280d3073c2eb8a5b14d228bc034852b143e4094524438193ce0a4e326829313c6073c88f42938d42278c4d8858b039e3c3490192cf0666272c1498a2f1892296c16c81cf14d23e8c6f892070c4245f2149c9e32406272c16c8333039e3c3496789b10be6162c0e78a6913c61eac12a92511e1a019c4fc92cf16aa28f4918854923520e047f28c3f00aa081a12ac29304aa073c53491bb070644541ef8a5b12a609540e78293145e46ec5068a690f523b1a1efc2930706073c12a9115145e46ec5068a690f5218646b18ec687071a9c1c18eed13c50ede30c943b1712)) (q (ReplayFast.packedGroup 6 0xe840508544890f0b9c76781e308fd02ce1738ecf0cde1fa463880b2881b078c87b83bd8012008c3ef86d90d3107ce293851a83c72f64004866f00461a9c77681f31ec2291452181e30b0a085465d41e39486183c00487a71316285450188d90fd21f7c75d89c10152269c1de8d33123610347f681e3090d0aee690809a83e7002401185c90b4e1a9c776862d0cde07cc3d38db9131e33cc50c41f38012008c2e485a70cde1f7c15d81f2858b1fa4162466f929e2a6c01180090fbe19bc87b86999c821fc44e083bd140519be45d8234834720fc0d146618bde146a10fc415062e087a32fc6270d8601c41d046558f22118c4854639823e27da2fdc00914cd17ce47d88928bdb1bac30d86d10d9e391c8a54023804626fa2ebc6291839025e1738d6315ae189431192e101ca45341984093812e024a2e7c61d1c0d09d64478ad48047008c13a8a008b9720bc88145c79d061fec5d3825b1b89153e38f882f0a9e20922d6c1c3000505963cb901c80672674367402f906e00bc6218610805f20dc8298032804705940118a3b183600ba2c8c5a50a791626542913304c2184209cc5bf027100460a5801085e305ec1784487890e197a2bbd08f2321155e05c837a805f00bc51e430b85ce3eb4088c111074506961de830b05b206922a9c36105ce233a051c05b08fa151443b84fb01460e72289c2b3043b060428c800a80c7098412d821d0016130c7bb8062893310048a3446980e206da21bc6e511f500be0178b5e87fb29dc8fa43ab9c6a2f9a017c023147626fc1a6835106760d4c4d28989004628cc4eb8a011476284c1d58a371e8600ba1d5ca33004628ec3988a12864715f45f6402f805e28d217eca7716bd0bee088839a82cb28cc0118165147509d6519802314760d343cb81650f7509b657c8aef0835091e20a82e70e5649a46f1817b0a2506ee17681ba836f06dc1cf4229a81e135a0e7c4fb0bb20e820dbd41f04cd061e53b87ba828f03fc0ce82ef02660e8c80182610015029e74185b505f60bbc1fe409f8db22e7467f8e411aba02f40ca85a52162275a041c7250c32020a028c79110561b441c986d10d9e23240db897108f6029c2b640258c420092000c06f13c60bd40a3826d00a22794015809f13ba276c3048001106a15dc34c8cdb234e2b2493c400180a2279401589d713b201bc4f185a7028e00044bf89d1031a274c2bf857718ca2f12028c05104e905160a2864480a3274c4ec8147013e27744ed82f523fe01444cd800112fe230c2bf81cf13aa161432281450452170c9da8186845300044bf89d1031a027c9528644839f15fc01f868b091a21d417e4147813e2774028899b000225fc0a389e513a61a440e789d5091a15e45bf846d272a1f4a0e7c6a7000201442c287cb173e2d0a0a3c9d313b200ac4eb809f13ba1a9c4198d39048d027e0a3809f00a200046a74147907e369404fc9d90ce2051c028806f13c6027c11489e51c46019c08f80ff13ae073c1d58322839f01bc4f185a700a20bd42bb836f039d08a60a38051000220cc3e1872522520dca0a3c051000201bc350912713c60c8c2bb86211fca356c1a2836f06e62d0c186814704510dbe3508fe5068a356c3108dc70b0a0c3415e43238d4201440008fb70c322fcc48485851dca22cc923422980de26d44f182f51a7d0146000897f00a21a944ec82290ce227542ba806f1c66278c4da89d1031a17fc2d285a7004600ac19180ff224e0dbc03e8bf31a96350445f84c109310dbe35288c10c42356c082845f09810c8e78d89e485f716d436087fd033908a6028822906362792114c80d00a21a942c28219017f363405f405193b238cc037822913aa19c402885a513c6169c2d685af0046274c4ee89e30056279417a800112fe15d44e888c3136a241404f83bd16c60c8c1b789db15e24a9c3c582f905f606f40568f350a8a11ec384436f96c60fbc1f68689173223f447d81cb11fd08a602885a500021912028ce3300de278c17a81ce800301444da8001107e2742000c2290d5a08a43538d83133608a4028858b13b6195403781c913c60bd454b86d91e2a20cc35089e513b227748fc800113a508a62c582290fa101464e982750b161f2c3538ae313ba27644da805113363d5c4e889db07620dbc4f2802b12a22f144eb811f0b86332c1d689d507cf12343dc436f93b6162c3e589b51eae2744028899b05ea2a5c36c8ae3076207244ee879b0fd227643e78333101a47fc000c3e724a6275408f845d1aa6008c000843715621dea13ac06f13c508a603789e3013e09d411485a506de27444da83bd05ea1fca13ac9b506de274403789e305ea275c1de809f164e276211ccfb90a8214f405c80bd08fa187c15a42298b1648c42a0853d04523ee45ce847d25fd08a64ed806f13c6162c13a89d905ea08a44eb85a7039d08a603789e30b1637444f29203066609d44e889b5077a274c716899b0d2e072463786d90c5a15dc4ec809f047227748fc83e700ce275408f888d08ba47c421b8ab1045110de130825b054642ca11ccfe5068a36120a4c5531c1245646e2828102922d2452c8acb14be183c1bb8b4914b24894386872d143a4d3c3428a95145a384c57c41499b8a0a1413d828122b216fc2a98e09005610dc61282390e3e05248518469185110de20d8377a3822bba11cca5f22b2) (ReplayFast.packedGroup 6 0x2841d14115822a038c053878f05de1b5c230853d0b1621dc27d8cde822b038c05388db03b2045455185c0822b3a6c5d386d12216443c3c78627014209ca071c11501c6076627a84e70da5038e053811511b6038a08ac5452032014a071c05f283a029c02f878f0c36399c2e080530a89029e071806b014e0e5c1ca8ecf08ba04cc050807102f2030c61f86d3022a134c55684e70a89045649e851115b5038e053839508ba3b3c0998bb500e202841cb838b09321c847198c3f00a60a3c3698d350a89029e22e80a700d6038c08a8ecf0c4e0e4c10f842301861b5c23284cd224607642fa421f814e008c1ee806b043e0adc76e80091c462fe210fc1151d9e0e4c31380e3014e008c035801f0fb2087c36b870d018610640048e23057d087e08a80a700460f7426681d900d6388c004801f0fb208fc40941d98832105c01a411581c6029c177810503b21b341d0806f022a3a4426985111789076610f8833014e087c15b8419082e002c0ec81050c42387c17780e307ba01ac68788230a160b041d0825b0d860b1418c80ab03a603bc2c590c70ef50c662d2801f00461f6405c8eff057627141c189bc858b09bc07780ab0176017c27b853901310b0610f82b70832076417780e300d60e2436993b1009a02ec13780ef01550ade4168e82843f076408282ef01c601ac49e81150df6371410f800b02fa455405d8aa31e320e24369421f85562a9c56986d2822b038c035893d020a188417780a707ba007c08a821f0b0a108c15b421f804600243ef8eff0b4e0aec0e2411585de01ac05c826f015604540be821f1f4d076607183dd00d61c34061842308320024037801f1c4639da071c0a707ba01ac00091170932100c202801f00121eac0ec810501c6188421c910f086a45042618b4101de17bc94b80d083b312647678627099a0e4c39086d681c701ac20280a7222e100c24c82ef1c3e04141d0862104b61b0c36686c901c602ac0e982c103b203ba160c58b08fe3afa0e9c17101de162c8e7826e82e3161488e40e381764ae402f80d10a161454071853701a9038e27b853901ab49042f740d19622149c97440c3947e41ea053c0a7016712649d384cf0b6643942d1910f04b6144c1d0878f0ebd029e22e80ff005601ac49e842720f6029c2ce85a109a20414137862101fe01ac32285f0814f00ac004845d014e007c3ea85a521ca49f470f916521ee314a035c0b3018602cc173806f01a20d8c1b4806b0c86035412690e5229d0356059806f003e0b9c3c880d501a20d8c1b4806b0c86076487b8df10256251419881b5026605c432a406b81a202cc037801f01aa43dc1b4836300d637c4173879101fe104400580e3025613ec0b885410caa15143e387c908fe259444d40e380de007c87b8df10631035606880b305ce1e4430c80e303a6187430f8133273e223c06a41d3816600ac037801f05ce1e4430c806b01a20da407182c50c3a187c0998df101fe104418e800b0156400c29d80bb0b4a2e743f98801074a074a068c06b05ce02cc3c880d10b0a2d0ca2290ad0a863af416084670cd6313428a84211eca21fa160c0b301fe31ac89184111b51034605982e70f2201ac068861f0c3218748838dbf25720b0429a8708858302cc17387910c3e1874099806b00de15142d985b716562e744008ba303a50346059806f003e37c4173879101fe03443128623026643dc1608411006a0c660b8900285830b9c986939e81a301ac059806f003e0b9c3c880ff220e03441ee939d036a18ac18c8f2881a302cc037801f005646d40f790d1001101ae059806f003e00ac00480ff05ce0d9c9f882c107fe1ab47768b43008203440358859064e169487282cf0e92090c5ea81d527050c9e160836701661ab45a182e701fe4fc4776804100d61e4465581b5200604ac32a813280d70c9c4a2806b1ded0b06a058367016601bc00f82e70f2203fc181863706564e7c099846718d60b044a2424ba73e2cc402c814b0bcd08ce3f9855b0466092c3b986b6843f05641ed40b3843e02ca1d8c1b102223912137c58b204107ce6ee8d4c816702cc0d141bb8c5206ea0d1c06f003d02ce059836301d202cc33782e7060638cc0d1860a83c70b9c767845d01c902ce0f180090cde008c18180b3076207cc2c28ebb04de172400484870f4e29342068a56890f008c00487df0b4e203c8e3840d1d4a26442ff857f24891036274802284df29045228a43134e04be345812e83e708548da82350fd2002401187df101e3d8413785008167078c33787e905ce3b3c6b1862901663a440f98f4b09d631c42f7849d081a0e6c1ce826125ba4e1a206c4130822121a0f9c0b30fd2358c31482e71d9e19bc0f9877b0a7a0abc76284ed09ce104c20885ef093a121a0f9c7e901663a442068d630c520b9c76781e30cde16142c585ef093a0104357854509f6190c17583a10826002c36686c903e51abe2c5858500ba0b9c76784ed09ce14dc35780ab0d6a0d9c3e487c727a11ad6173905f065642e435690e7072e1d3436946af928a00dc1758487a3e2073e28d800a81671fa42068d630c520b9c004866f00461f7c05991b5042a121c75f86af0b1601040e785450b8205340ac8ba50739073e1738ecf01764ae402f905f04b60b3c35681cf04851abe75f82e71d9e0d9c3e487c7269e256c140811504b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc2c58157003e08fc076871f0e1a05c478687451ead05c600480010f62432a0adc21f156103b606389bd014e162c0ab801f002e008c83280ed0fb21cbc03f82ba82af3a0c10b81478ffe371412d839e81db00240638edd00d6388c00b870d1b6a007a071c0a7002e1174063806b01c605540ab8147101203b208acbc7061e4fdc4ff40ed8e3e007c11f80230fb21c3406840e3814e005c0a780e308c21b2c46d854481c7005c38f80c700d6029c00b814f0c4e038c2c580ed08ba1b5410f8ecf071a4adc38680091c4617bc76e81151012056c8f881912195007600e8296822b14d40a988c50306145c01a40e388ba029c00b814f0c4e1b5410f802300b2031c386806b0a82371400f823f0fb21c7c068cf6f0011031e00b80a700d6117406380d101c601c40a740e38b0a3af402d862708f6118422f8949256e15a42b292312582037428c85f481a3031c22e8017014e034402f817101c604540a7c2ef19de041208ac45d018e034402f817101c6005c386806b00023b3c3138477098e42b446286ab256e404443b8dc50016008c00f80dd0fb22c442e184bf001243a440740e381423b3c31384c725d50346063845d0b0a029c12d80d10a7a379c0ec80d58f1e0bbc230928681a3029c2c280c701a20f2c12d805d01aa09341778ab10b8103560538585018e03441e5825b00ba11741c781150b81034612d839b073e1e3c17792871562119425340c78b0a005c05386bf03e20e7c61f805911b6205a00bc0a700d63a6c071825b043e008c068878f05de0e3400b858500da1b6404c805f1d7a11ec22f8949017a218406a8dc5003e1f649288698813313d4279406d8d9e2a1c2638ebd00bd005e07180d107320bbc3c780a71d36087c130825b00d6005c3678a87098e133402f80351d7a162c07682bf0bde060c0a9814f0a89005e07180d107320e34177878f014e3a6c10f826100d601b401a819b08be005c97d85c7154617bc2a28099029e03b40c1401781a20bbc0cd845f01c609840368035002e0e643c780a71d36087c03582330a8a14f42c5849f01da031c0e9423381a20bbc0cd845f01c60984036803507321e3c0538e9b043e096c03584f501de017c2c58153093e03b40e9c183062e17ba0cdc0e30d8a1b6400b80d105de029c74d821f12f2066c037801f00461f6434c419b81c603441c682ef014e01ac9288e830b8e0f0c04cc58b042d01b607186c501a20bbc12d806d0132066c4bc90f70345066e22f85450dd63714928409981c6005c0538e9b043e068c15f83bc80db01bc07186c5002e034417780a71d36087c03580ad0f1e008c0008e6902ae02f404c806d122627fa04ccdd70a72026441987570cc101b6240845f0a2a14f4415856f0b06002200bc0e301a20e641c682ef0f1e029c74d821f0046098412d806b0002445c325801f047e17bc06a856f0b1603b400b80ad0a7221dc0a781830016133436788c509261bac9288e33051e26f40368a26802f01ac068878f014e3a6c071825b043e0bbc1c680d50b1603b432585ef0732098400b854503361b3c26384cd00be4ce401a419b814e3a6c00b854500d603443c780e304b6087c177838d01aa162c076856f0c9617bc88b801f047e0e6401182610db21b1427a88c500be054c0c1800b09261bac719828f137a28a49698a26802f029c74d80e304b6087c068878f05de0e3406a858b0ade192c2f79117003e08fc03583990046098423b853508c2117c543805f1c6620fc0ad820703221a0c005851b0eb61d4c147801714ea289206ad11701de11dc54380d500be20fc2a081530f961d5413440ef8a7a3afc27a84e70d9d035623b8a8700be20fc45c87550f9503460538e9b01c6087c130806b1d9e1e445da86210d9a0b041ce80d104de03bc29e8541218e13ac95c8645093a066c748864b01aa17bc0e9419b814e3a6c3c8862100d60344767826f01c603bc322849d0a824ae405d8bb50a7a431c27582c10d9a087c13092fb222e17bc0cd81d38a36060c01a40ef80de161400f823f014e3a6c071821f00461e44310806b234e3b3c068826f05820e741d28bb5000203bc05582730c960024119801d137a289c71981d2803b1f64064801d12f908ce2c2856f058903be2c2801f047e029c74d80e3043e008c3c8862100d615bc76780d104de0b041ce83a5176a0304077817f10560b14004801f0fb201ac8d380011afe0682068c0a705820e741d28e9b0f2218845da80e3043e008c12d85a502b2371402f801f0fb203440b88232858b007c11f806b234e008c0008e33058a26f448f8554858b35fc51381d387d2268a068c0e304c2034401a80a71d36087c12d8dc505820e740ac805f09e21e443108ecf257202e429b82730c9603540c18ec50bdd0356223844b0f9d03460538e9b01c6087c12d8dc505820e740ac805f0f221b343108ecf00d601e40e992b90a6e09cc32580d10a2a03520e9c1d301550b0607180a71d361e4431086cd1d9e087c130825b00e20284096805f001605c416284ed05810b160538e9b0f22188476780a101c6096c038805f02e20984096800b0d9a087c2a284eb0583127428d85ef057f20cc412428f8a564a9a10fc26104b603fc85990e500161444801893b07323b3a071c0a71d36038c08a878f27120bba08acecf02660e8a071c0a71d36038c08a81d99d9e) (ReplayFast.packedGroup 6 0x5c181883500fe24344c383430e3e20941ee8dee803b068c00e8585060601ac62e8833028a01f604d89b880d7005c0e6401d945628444a389bd0c1e079c10887af002e047c1708303066e32446f58dfb25864d7496c816700fe122c42d8987110a00fc7d240178f6601ac0008017003a01f48d380a7025e02bc5148a2b1346079c4a392af0bf6192c3868dfc815f04bc41f807d00de007c0f780a700d6000400e80af13563d5c4d08e5912f502be0ad812f107e01f4037801f03de051c00e806b234e000419b816111c23d5c50c898f0ae200fc06481710056002407b8be3075e02bc244833705b23244817845303c2249a0b8ce8f00450586097883f028e01bc00f879b014e01ac00082d9003a01f48d380171be23d5c0b08991130a183c348891900563d4c004416180d600040f38e43028d056e053806b000201f400e8017144a290c52289a70c1e404c50a40a78346051c053801d1c66026a0a3c01d00d601f400b812f1c66271c4e2860f18b104be03e806f003e07bc053801d002e37c40358a07025e00ac9e38008825f029c501801d140e01f44ff842d004503560d58898814f01bc00f8017014e18b411a8799085637c43d980d50bf600ac34c8022814f01f400e806b0f6603542fd802b014e29345148a4318ba162c4ae40a78f6603542fd802b004601f40538a271482351c50b40a780de007c03e842b0f6603542fd8833004e00ac011801d00d631742b7858b051e01bc00f807d085620cc013802b014d03560d1842b003a01ac03e80171be207bc956407d803a005c035807d07be00240ad920b00fa051c00e9311028e005c1ef8009003a04bc99b806b0002056c0b08a07067a295c3898715262601bc03e84c5003e1e642c2823523f237646f88fa305c62c0495682e50b862c4406083110c6a18cc10984311bfe057c06a4161828e005c1ef8009003a04bc99b815b00d647e46f880010e1e079c50491a1067a0c447a38afc825f056c00b83df0012051c0b08171141204bc4cf417180de007c00e806b07be47e400493a900010586037801f02b6007403583df23f200249898e7682b720fc03e801d00d605164518144829f00ac7208022828f051c00e80171d9a007c03580011c660f7c931800923f22a0c73b41479d9a007c2c2801d1c6638b41ef808481db40dc8c7407d80fa005430e847b01da25a425e40ed8b0a12ec03ecaf100fa0bbc2c2801701da4ae42a0814700b205646ce414781da4ae40a385850a8640dc177806b1d1a16144b790b4828f03b481b92b9008216142a0854300fa0bbc00e801700d60de46df8aed068e1e4469c92cb087a0a94323823d06e503b62c2801d1d6901f62c2801d15e2028496e84da803b007436c807d0c3227ac73d40bf8c3221ac8f981ad040d01f600e8017046a068a00ec01d00fa0bda01ac79b1c82262c05f8a14803b01ac07686a100fa005c00e802301fe46a401a8147029e2d0c2f8815b0266365a0adc06b01da007401180ff002e01f435091a9006a051c0a78b430be201bc00f920324a237c431791fd0641053e035807d006a0454076806f0d42005c3e3814f123a18bc226853c829f01ac03e803506e604543e380ff002e1a8407691a9028e002c03782ef026645943bd87911d22431a0a3c07b11661e3c31181332855045657187bc806b03fc89391a90d4201f4035883f006a1dac8f785091dc100d671080ff0d4201f403582cb05a210ec22290bd006a439445f874e81db3344076401d802e37c40379251003e1fbc2c7806f003e1a8403e806b00023b042d389c1134e0b640e48337003a3c348048a02803b163c037801f0b4e27040358001002e1a846f88a971406334441f8dc7001234e40a3856f0f56007483240bf83de3104512407d9c6601f407686a50b0a01ac05f407d802e045403e815a822b3774035800100de007c352814f0f9608542b78905002e37c407680090342116c03580ed1c4600246ee800105b204540ef811d0e8e449c24080ff0b06008a0a7c6a5002e053c07f807d1a9618645d9879109820bba0a7cddd00d60004037801f0232005c6f88023029e055a0adc06b00023774037801f002e37c408c802302af08d434c414f8046377403580010d4a005c30c8c01106608a4004814f03be388c0ab85d11449055e48281c505b204520a7c61912123e0c3a08d56828f170c40e40ed8d421c94192883321f247842b991630f861dac28a822d0d01038e310826100aa39aca1b40d588e223f2068c345129a0e7a063c78f0cbd029e8328cce802f005c22e80d1014e04b48f840a781a2029c76786270732038c36a8461018e236c7bd40c781a23b3c1cc862701c61b5423084c708ba056c4858023018e005c386806b0b820adc06a40e381a23b3c1cc80a70db2038c46d84f515461bd4928801f0b4a170467f816081c730fc00b86bd01a2031c386806b2016048c0118a3f01ab00247118edd1af9034622e8017014e01ac0a780d10d7e1af41cf8289009a035423b847b00be2eac0ed8155057a1c8c3a087430e7e150410787cd2412097a06ac5450a7a055446340d1814e005c0a78ecf08ba038c07680d50a86151406881471d05035623b80d500bd03460ad8023003e1f64063823f00d63b3c00b870d0a6a170426388c50a2e127c39780d081db11740538017029e056c07180c700d6)) (q (ReplayFast.packedGroup 6 0x2040128a43144a29147ab898b01161eb403e8025085600ec0e089a681170094215891b0076269a042c83f00490206011807d004a290c51291171eae14ac00f898b03de42ba03ec07d004a28442c28081157a20d40008b7b003a2862040c009004a20fc00b811f137601f45088585004a2c845a0800106da1eac85b81a280fb2854037807d01022a6c0124081804a1934040854925aa009403e8017023e0214814819724a502160128fe900f90206719802480fb21d40128027002e047c00087b1010201fc03e408180021ec400b811f10ea009c07b89850192359c011802b00fb35d4004406b803a28a2029c01710b9009e00b811f0f661f9c3f08023005617ea012c02700a620cc3508d39004a21f40a2402580de007c01386a100a620cc69c8ae3004a020401580230b4e005c976811f0fb6000408a876f023223dc04587f680a7009c350806f003e005c08f87db01020024029806b00ce494c3bb879b12e626e41f2807d000232bc08a833d0b16480c281847b084a3e8c30c91f3017e0c7c5ce407d80de007c00b811f00a601ac033879b1372494c0048027010a056a035c0090f56000402980270d4201bc00f8081002e047c7768b3300d626e4448897c80d7009c02980090f56000400b811f010201bc00f86a11dda01ac042807d02d2281203ecfab00fa25ea042c6a11a721864727850280fb425c4c6406b8f5220e495489a280a7002401386a100a61eac035800080a7009c350805300d707cc1db90b880a7002400b806f003e086404d4027802e01bc00f8081004e00240298e2d00d601f404d8585010a34f204dc017023e07bc627407d80d6002400b801f1d7616140f79373002e047c5b6809a80d700248fc8e1d06ce0882029c0270012005c029806b0f4e47e496d8eed22e901ae013806f003e005c08f80670f3601f403581ee80fb005c9b94053804e00240378017023e1a9c929806b1c39009e037801f0102005c08f883300a615bc2c2858b00fa42e400091a70ede040400e848d004d01f6040807d015e026c657405380de007c040802b0046169c419801725da047c3ed8c5d1ba243dc356806b00fa014c11a87f680fb020403e8f5f015d04be01580228203281c69b898e81ef15d43884081825e005c08f806f0202051c004808114861e9c07b4081802e047c501812f0202051c00483e5028202044d380f30d4227041b98161102a170c4909123200a2c420b0c6a1002e047c3868f31024e425c1008a40828f0c6c03541458d420dc2080ca2500de007c00b811f1406020409789a706aa03cc41089c1212e2c5c52081bd0d4e040430c8e4f1831040600f8081140604bc00b811f01e628940f78a4302021eb40a241419406005c08f81410012051c51287a900de007c0adc1ef16d9051e0978d0500d505060a08833168105063e18a2514860504037801f03de051c41987ce828f15bc9b54141828200ac01188330a562d0451241418efa1dd4097801700ce047a097c12f04420d9c09780170b0a1ab46e88219001104be0978140828b4ddc004412f825e289400b83670f810506037801f03de005c08f8a030d5a28940978a430f5a1f34419800907ca4342097c06f144a04bc01580230a561a9404080f3003e07bc43e8dd10ade4a72097ca25002e047c00487a900de007c0f79376810301bc04040a9a4b2201a040c98b1406005c08f801f0b1604bc4d38081148627040548349028200041b48bb1177105062c58017023e1a846e88d55001104be716898a8103262c00f858b0cb6005c08f812f0cd227040218081144a07bc3d68833028104be00b8f5f0cd104060578a251486269c50a898b0f5a246c08085c303de007c4168bc519724be2080c579091a1eb40158e510045009e01580230a5601bc419801f004e1542057c02b0046005c08f80af138a01bc04a801e815f02bc4de802b002e047c0378c51003d02be01580230b8a1eb41f385c5130a01bc2ba818d16fa007a03ec02b0436008a035c01700de007c05786a700d6281c2c28b4318ba002496d807d01c216946e189c480fb005c141917480d702bc0378017023e161462e80090f4e01f403580f78152019a03ec06f00fa007a035c0af0b0a317435380f71dda01aa07bc017023e02bc037801f0b0a317400486a716860ccc07b889112f503de037801f015e005c08f858518ba00243d380f7020101ae035800082030ba403340f7802e3ebc08f40af80de007c00b92ed24a202bc4e089c525de00ac8788022815f01bc00f8043002e047c04d80af168220cc004925307ca1e9c8ff808122e902be00b811f00de007c04d87db0a921ecc19980af0002038433c85a50bf6007425a40af802e047c037801f01364c441b481e508da3bf406080af025e03dc4d5898f02022862097c9a9131a040450b40f7860601bc00f8017023e0f5c84b854b196620cc67b40af934e425c520406b80de1ebc00b811f00d60ccc93d8b4280d7161400b811f00120fc43f090aa803b0074057806a81c316142a090ad206a1912057c585002e047c0158023060601bc4198c5d1ba2007c0a286ad133e269c1f180a78b4e2d4a035c01d002e047c51289a300de38cc716801f13fe26f49988d31130d0076181801d00d6014e00b8bc510661c7c0708ceb0bda20942c2861105560a940298c871d7a30fa035c01d0422) (ReplayFast.packedGroup 6 0x4386857714c90086000800f00461f645328287154a008401b8a5280df1b4403186ce80a70cac1988209162a08b43b34021801e014c30d86cf050e12dc010406b816e02aa010c001001e008c3ec8021141a2994800828700d644cc4f180530c361dc432886851de501ae0079001050e014c30d86d104c2184401187d90042272c00080230fb228bc532828711562a92010c00f050e014c30d86d104c240040358611004101ae0079001050e101457d40218002003c01187d914ca0a1c80080530c361b4401086cf00c6272c130806b13c60cec3b8818680d7101418182e72266426c5ae8cc320c1014e3758001001e008c3ec8a5314ca0a1c55280379e86287a010c00f00461f641439001066a278c74d8b0b002a098c31491ed0a9a175c3758001001e4004143840500461f645328a0d0ee2294c01087511cd605ca010c001001e008c3ec8a6520022bac6c48a7700d5003e015928b001e04c401082ef0266098c31480370dae33d42eb8acd099e12646928426806f00ac945806f001d0086015928b001e04c401091f124f90086268862700564a2c00781310256017c010859923e2082a010c02b2516003c095859300fd003e007802b25160bbc01083a104b60662010c02b2516021401b87d50bf6273401085d7017e1bac17a8a551bda22b2010c02b2516021401b87d500423a4402982ef01162b849d3809b05d6002c0c0817f0419026e9d38ae100561f544e68a0f05de1de417a809b00be055405580c102fe002c13083a307ba4eea04dc02b0faa27342fd825b05121b4430d809a811700dc3ea8053015d0086015802080a700ac01b87d50bf600849684037800229940298a0d006e0d344e54037806e014e042802b25160f1488784c91616022a01bc08500564a2c17780b305d602fc01b80ab02aa09cc9d883890826027201bc00100564a2c04280bf05d62994879803701ca26540058a2f274e15ec02940bf96163c142678d24816728344e583a5010a00ac94582ef0ee24b3c4f180b3017e2c2c267933f00564a2c78281bb01fe184a05fc02b25160bbc3bc907d015502ce00089cb14ca05541398be127620e2436886210c36206c52d408580564a2c1778085099e1b1c36586bd0746481407f800a815f00ac2fd80d7139a026e52a8ded17c102162d1802b25160bbc04291790117439449d4085849a0acc10e85a2801f00ac94584d1166e1684872927d0a32189c12d928705120e7c82782b3001d01be09891f080a7014c015928b00de04cc2ca8b0a80df16dc0374081908a2652037c02b251601bc1318629158501be000802b2516014c17787830ee22994014806f141a02042678b510b4628bc2e18a49108a265405c8fa101550206000806f141a00ac945877114ca002c175886480a700ac945862709a20204042802b251603fc59b801500a617c2042c4d10c4e00ac945808500de2cdc2f282a304c20bac95b86d7009a030c1cf408589a2189c015928b010304ac09888a080ff30fc0ce406f80564a2c03790e5016616cc13540538056014a037c00100564a2c3b88a650b42132426882ef15ca443c50683151395014e0009001251629a48ea8a6500f62ffc029806f0a6601f653b91d880df000453491d52002325c532928b00f6014c26785a314ee14545ff8a53000229946ad806b991e296a029c2a316a22a243138132809f098420885e2807700045328027132a28341ac8d3b145d00d6396800a804f0004911402583a243ca00fc68d1375005e53489970b0e005c4f282e71f22341c06f8d630a2a119c00e80b9015606fc09685f4803b0b9c0da8d250661005e53485fb149628842be8c1b141e0d045b389cc8013000460d858710c242242de85bf08f60bbc09c9037231e02ac0968881021e043476d8237120100060298027003a009400b904903e650540048001006a007a00bc053004e00740128017023e01bc350902924a200ec011802b215100ee029801d00de007c0f780250d4240a40008dc70ade20fc571858f009e00ec4de404f80de007c013801d004a1a84814836f046a005c0274053804a0f5400e4027804a20fc013403583de014a013c025003a1a7469c8301004e19fc7114027803a009434e8f0d1a722c7c2b790cf06660c0400080171ce218648f981df004e01ac0118ee508f602fc36c811f0f6602342fd80b1006a007a035c9bd049e00ee48f9292804f009400e869d060239c469c861923e6077c00090cf0666005c08f802b0012388c046401d804a005c08f801d005601bc004801f107e38cc7ab8027236a00ec35387cb0ade42dc41880668077009400e8e3300de00ac01391b5002e4602013c025107e3d5c2c28d1d168234e492b8379077e038200ec06f007600943d980270bf601fc00e802520aa21f40cb401d8f66009c2fd803b000201ac01d8023003a007c0f780250f66009c2fd807f0a5607a2013c03b003a008c0138017023e01f400083f100de007c04a8fb480fb01bc0128363007638744068017023e20fc85c80e924a500ee012858524ae005c0008023003a00ec00485c910b900ee2c2802500fe2af4762864518ba0efa00ec0250f6600ec2a48a430b0a01f42fd801d157a000203ec585004a020492b807c81031934012407d802e047c00083f114861e9c2c283b51382262c7628339125a3bf201dc023010a))) (q (q (ReplayFast.packedGroup 6 0x1fe38f854f105e1bb47a68ac700fe0f3c4368b2e80ff20bc7a686ed0a9e1c7c015815907a60a0413d83772146189c61490ea80a3022c0288cdb14050146000803724e6003c014871f0056008c03f905d005e02140458a4313b22894520805113dd022e03f8001010a00bc53b803724e600ac011850d01163d142e28c851451022e042802f14ee1c7c41b80370056008c2d391d90d0a43bc1698a74810b00bc41b871f151a446489485f080ff00dc031ca0514063d0c4fe405185c2368a01dc001145a27248c28a50806f00dc01d82610e3e1bac30d86cf00a2106400584cd0209014601b803b0e3e1bac2eb861b0d9e018c02882ff0cae1aa416140518e3e1bac30d86cf00562ab42889142806f186c38f86eb0d9e00ac01d809b117a195c556808b0d521a14042807f006e014453b8aef2399026e30d871f0dd61b3c015803b0116391c04280510d0a00dc53b8d191c0229c2045c6eb0c36194c14882fe810b186c38f86eb0d9e00ec723816f0c361c7c37586cf1c8e01fc028803b0d52010c0428afb106e41747008b031faa474c3b488bd04ca10fc32b80f1022614e4085408580021a1438f861b0dd61b3c0288e47006e00ec8a5882f24460ff203fc0510c361c7c37586cf007600ac288888f155a08aa028c61b0e3e1bac367802b0c0a20bc028807f00f62ab42c380ee80ff1c7c375803b0c361b3c03f802b0c2220ac0428aad21b1021638f882b0dd600ec30d86cf00fe00bc2878d07184901fe55c85d704c2002c308807e80a31c7c30d803b010a20ac56c871f010a20ac9b186eb0c3600ec45e8e1900a10216375871f0c36181441780370d9e184415380011d66391c3b386850d52473201bc0010e3e0214375861b0c0a20bc532802b1e3e0004375871f0c3600dc30240858c361c7c37586cf00022874523802b004628b445b852b010a409452c408596261a6c186407f899a143c81b856c80f3003c3f9403b8dd62b1201bc82f14ca003c017903280433b8c3f940139e3e1fca008c021082a0b9c015801100ee00dc19881ff055208141cd83a3194a052c00940378002004403d802124e61054015800f06160aa4156825d226600dc07280df1ac6157c231803b0b220a84000802124e60b9c4ca8a49108a283406291b080770004010802b24e6008c5328ef91c82291a01bc011005601ec20a830b055a0272008c2e7005610540088037014a00ea01bd39f00fe0bea008c01105ce1054010832b23ba0cc40fa8079045a2c5401b88eb0c22091c04285f080f3405c7329408806f00048ee82e7082a0cc40fe802124e600ac011800f2266055c529803714b500461738415066200ac03c808b036200441d1817b22661d04660408b804201e480b82e7082a0cc41048e6519a2502203cc2e7082a0cc43c881b5041219b4311867525c244cc876850b19a24fec3b3402180420b9c20a833100f2391454282a91cca099c02e805904ee0b9c20a833101162c54480861d0e0e002c3959133010b142c3b3407985ce1054010833100f206c41548391273d01e617384150746052c010833100562e74042809b015e022c308801519f2004403c9046815f00bc010808502960b9c20a832b066200ac03d8077040a004c24d80011a0e0dea04dc2e7082a0cc404d808b05620276447913281370b9c20a83a3066200ac30f81a9002205ec7578652811708243928b130d3644cc28a88eb21d90216000814b173a0b9c20a832b066200ac29081fd162a0d948ee82270cb202142c682ae810b1844899856d0e562e82010c41505ce00ac010811107350086010841505ce00ac03f82ad2266223c072861d1ac501fe9cf826700b22cc2010c41505ce00ac01d825d004100ee8ce80108043008401d913300fe039c942407f8002008401d91330e4a014c8f382e7005610541d888b1066603045af80010056008c51688b71afd014e00091fa80770004173802b082a0ec44588333001e05fc30880eb06c20bf478f90328043000420a82e70056008c5328029004200ec8998053002209740d886111b820cc2029c41505ce01fc19885db00fe00ec8998a6100a6000453282e70a4226c420a8331040a296c34781df0052223c042848119e1021600082e7082a0cac1998bdb14c9014e173841500fe00ec89980210016145428580850736052c5898b9d00a5021601d91330042002c28582e7082a01fc732820100a501fe20a82e70056092c01d913300421054173802b00f60c2c1548253116201fc6ce92dd1662016c0a684d701160214794408b8ac625e203fc02b082a01ec18582a904a600ec84d82e708920f6c00082e70076426c015841500f60c2c1548449141a22c40ac922300fe43cc042c1031f7101fe0008a65132a2114524403b80421054173803b00fe0214839939e810b00ac598805902963834542407f882a0b9c8a483308077008420a82e7005600ec008c39b00220e8a01dc021055a4a12010c415005601e403b802102fe05dc1859133070e096406a81b90e821d143294021882a0b9c1988021226623ac0bd90cc8043000417384150662077c532802914c21c3401092e103ea33e44d88a5b0d1e37f2010c72500f20b9c00a82f1070e1054195833100ee08243a088371d5e0d94113803b0cb2117c89b400f801e2aac0159200801f003c800871f004101a61778068806f) (ReplayFast.packedGroup 6 0x7368e4807c838b319c2fd41c1a4fe18e20dfcf13019106ee2fb80c88353449c08e40db81be06fa012c1971e5a00941a680db140e07f41a9898300520ccc89a86a3023a3314392912710924b447698ba5210d036e012834d13fa1a34501857d13e9023e2cf8022804b26ec04789bd0376093c53b89b906b225f44e08f2d032e036c3b8926d004e00944e68475046235e2012c9b906b225f47968197066630b438689591e062d8c35483dd05fe3ea4197847b0049023e4dc835912fa3cb401481970666037c4dd81bf1af21a340d481df011e1c3433284810381023e7968197035207e44dc835912fa023c86f8127038a273478e882a838b065c79689b906b225f44dd833301be1a540df8d790352023c86f82e703f2077c3468c8b0382271c4b88efa811f3cb40cb81f913720d644be81c11f22060428a808e8383341c0cb41a98666065c79689b906b225f406f81a9065e07046838197024e0b9c3c789bb06663cb44dc835912fa037c34a81bf1af21a34240849112e2106c9688c9f138e34a477d41c1832e26e41ac897d0a263e420dfc1fd10b20cbc3c78127092a462c289856c81b727044dc8f2d032e152412780db064627147a189c3224e25620ddc549049e29dc796819703fa35e44dd868d2491036e0cb834d06b225f406d833321320cbc1a68029032e104c9b941b98b46008a0dac3231375047635181fd167e04745c484670f1e389a0d8c9cb01520d3450641a981be0d94196419d8f1e189410286230339068e30e861f01c906863b38763059602ba0cec0e5066101ae81b806a800300047e1419b8002155a0a4c001029106660008454832f000429f4191800221a20bfc0010cc505de00088b682e700043c4417180023fba002c001000905be000824882d3000482b41678002470a0b0c0011df1056e000921282a700042cb414780020a620a2c001205505060008eb0826f000476d411f80023b9a08cc0011dc50456000921a822700049334111800229ea086c001244d042e000921c820b000487d410380024932080c00116ad03fe000922a81ef00048d140f18002479a077c0010f7d03ae0008f7081d3000443940e380023aca070c0011871035e000837a819300044d740c78002291a062c00111d1030e0008a0a817f000452f40b780020dd2059c00113c102be000884081530004532409d8002287204dc0010b19022e0008a2c810b00044e440818002264a03fc00114b101f60008a5080a308f41b58040806f2c6c033402b853a23d2010c9cb0b4e2702009c03700fe01440098021000249cc007802b14a6296c45389ca805700ac011807d0b4e3b0452189c10d0e2dba03ed2c500fa29344e1834d1036414203ecf4307010086000807f00a2299401b927300563c7c007800108560082009c0810e3e00ac04285d700aa004c55c861122ae022c899900d0529004e00080810e3e02142eb862100de015409b807f006e49cc007802b01363f243518295040e2e1c1d2807d0026299203ec71f010204dc310809b0d0a01fc01b807c81370c3433d40858002020409b871f0c421b4403f8051006e49cc015808512ea0aa40d8805d1ef2356c34286a3040e02748fd91d9000200ac04d409d8c22424c41540858002188403f8051006e49cc015901f1fca1a14042809b94ca27dc78f8b52810b10ac000927323bd0206028842b00561bc4042808101521d447358fe512ea0af2040c02b004600dc03f80510db20214040800124e6026c53b80ae81370004939809a810300040428c3f0db201fc028803724e600ac01180810166027453240b3816615bc05b80df0ad23e4405e85eb22d22e840a98546816f0004939802b00460274000927303b902ce00092730056008c057c09d0a1902962c380bd1e41020600080850db201fc028803724e600ac01180af014a020453240af800249cc04e8a48814b000404286d900fe014401b92730056008c04ecdcb1c8227ba042cc3f00a200dc38f802b013a029455c83ad010a1d44059808b015e02fc8af800b016e3a6c130878f0c4e01c41d140bf800215bc2f585650ace3acc4b88491161640da05bc56f0e3e2ae403f802b22be002c41582610a9a1b5c23080ee8117188404540b3800202941d687510e3e30fc0428ab9013a01fc028803724e600ac52989e3016624440458a5a8167000405283ad0eb21c7c61f8085013a01fc028842b006e1e3c31486270c421b0c06380710746055487092cb236202ac81b92c8814b000404e8c3f00fe0144215803724e629dc052878f0c52189c36180710746105429f87ba815f344c4ed8c8f13b9029600080a50db201fc028842b006e49cc0158023015e01fc04e8a77006e1432057c00f0d310296000809d14ee01fc028842b006e49cc38f802b00463d44052867b090202bc8af882b0b8602cc89a8e6c816729dc0148e510c7d02be000871f00563d44052867b0902027453b86d900fe0144215803724e6003c0118515226602bc3f790650b4e27645378ca8815f29246c78a2e814b1c7c35187512136208c8f08825030214445859152813b000436c807f006e49cc015809b8046291c7208a648117038c5f2800a810b44cc2c485b10c210146042800100fe014466d8a0a810b000401b807f00a22944505808514b218240158023005e28b4295871f20ba468c939800f0eb9)) (q (ReplayFast.packedGroup 6 0xebc4214295810a0b640598c1b04f3053400d807d018e004413485fb180209e2021c043051f02cc16c808484f3000414a41ed82ee32ea021c28f0152006c03e80c7017e021416d8639002217ec13c80e303da169c1518b2b049630042e1804283db09e4147808505b618e400885fb01520c0c040842b0efe006c03e80c703da0a8c595824b1802170c152c0011b690a8e27d854508f604cc30f8d6284f30a3c04282db0c72004400d807d0b4a021416d86390606020421582d7018e1b6412b80e303d9095e1ff8247047e443c595805f073609e412b85cf026507b62fd82db0efe1e142e485d514d607b4409429981521ddc3c285aa851f1b6414782978c720b6c04242958efe1e146bd4107820e04ca147c83d1c91096641e83c902c244ac4058727204d07ae11882290015069e41e818b900a200c1198b2e82e306f40e481710191058641e8c5a820b070c0f581a6803718b40b08c1b0c5a058405f828f0bf61b64061801b022218e41f28105022f2f2c03f41058bf6030c31c83e5046e02fc3ee862d018e041409e81170a7a062c12581730b0e13ea0c5c5fb0b8614440c591270be2002c2c3855f0aba04544738205167e2cf406b832c831717ec061863907ca031c118817396c6022a09ec2532542008a08bcf551ba64c0c12541058bf6030c31c83e5046e20241d280bf0a8a3d2c0118117020a05cc31c83e50091044611b8809074a17ec31680c7017e442c1e68111010204f40458163031615142a08f4b08ee094c0118d69245204c40999127196e466409b86a303ee1d3a0c5c0ad0312358c0b641898c4a188c05c416d810a02cc0cb82d92575058e05f934b00fd04f611b85fb0c5a161c430853d1e9611dc0b980b90086046e3128f2e8223030c2fd80f302220f7408f802d846e02fc08e811b00fe00b465d411d85ce031c05f808b269601fc6b186250c4604cc9cf888f0495046e6b180970c4a0674311822902660962088c0851d26031a016c5c302e6092c2728d148037030c14785fb018e172400d802d07da2052016c01b023618e4063828f0bf6172405f87dd005a13e440780d3821604340898d6302b6188c312819d25c2002a016c01b018e0a3c2fd85c9017e00b4021ccbb00fd00b608d8639018e0a3c2fd85c9018602fc36f86dd018a034c021818b02220f741f7811f109a225401680c70ade047407d80e2823b022c2b885230c0103ee17380fa8223031c5fe85fa8087172406180c50085034e2e480c3018a16a4021c8fb11fa0fbc40a401b8c5a058408d8639051e17ec05f86df0dba1c3438980010e2a006c08880c70b92030c06286d916aa422c04580b31ac6188c3128091013a010c42588fb10e223f40c4816d01a615fc01685a510120e9407a842e8087039409d85a9005a15bc07180db0172010c88241118bf61c5438980c70b92030c06283dd07de047c48182e7109e16a4016856f00a6038c07dca8101be29f46b1401b817e0a3c2fd871500021c4c386811b0c72031c06187dd0dbe1b74062801b07de240c04280f5110a213c0c583bb027a331c674401b818e17ec2e4801b102503d60428333022203ac08e80c88037045c06380c30216044c1738d630c46189407280ab015a02e4042808101c606341a580f501f6248c0b1801a8237031c14785fb0b92030c05f87dd0dba03141f288a5102a1dfc38987150d660dfc1c283a9023623f2148c2db07ca1f7440a86b306fd0a3e31681610db220bc60d8c3d02922b0212ac41b0e720a4c12a428989262c4a13ec2931ff620ac79288f30015020e4e080219376008404180270dfa05fa041c0850afa020c0fac0250f750086042857d0106009413e80210b862de41444021804202142be8083004a17f428e81f50513009c3dd41f584fa1c940418085004a2de441781f516921d8c0bf917f0d0a107430889bc804304bc2d28ac1004109b6417879304d909f64e28083010a00941438135826a26ea0f8ca8703e1020e41b827d13820a0c04289bb0afa3d0c19187bb138627140418190850f270463f808484fb0a0c042802f14ee47d43dd868504fa2a7a0bdc17b00150a0e01380b102fd09f60428025111e0ccc41b8283095e0644169840f04f90a0e41b888f08160a0c2f88de302ea0cbc195845703660b4c5a482088507102c41b895484f7189410189ec84ef1a8c0fe864080db189c036426f8b8a1ee2037c5d700dd09ae41784dc80cb188c03242079a82081a134c58f0b81099e2c785f484c7163c26b425f8b1e134a12ec58f0bdd008e2d0802284a71664011424b8b3a008a099c133004504a609480228493132c01142478b66008a11fc5b7004508f62dd8022824b0494011412b8256008a098c131004508de2da8022846716e401142318bca008a115c4cf004508a62f0802284431344011421f8992008a10ec79b0fd2003c73040798fd201e210dc7e9001e348207fc0ff25e9086608992f2842f005443542158f4e1c5a109c07b09dd05ae241816a841f1e3c28f420d86c233ea08ac1151c49082e35489008243049c090420792b238120ffc7af1c9907e62038c2a83eb20bc27f41f39baa154a0f8c6270d5507be311918a83d320dc3d2408d8f5602320f3c6211d0d079634f8de083c3188439940db86ca036a0eec725121104e6176813883b721e406341d99f3618e20e9c5250139) (ReplayFast.packedGroup 6 0x1fc09780c7005e077404540f181e2085e6ed808a83cb1aa41698d9083bb351c04e401b805a17ec00d812f00fa02fc3f180c7036e02a409780c30b4e348404241d19a0e4b7c7c841b7905e35140a48d72835b006c03e8619005a17ec36c869b1e7e07743928b130356142461741ab927e1d9c112848e834f095413e4173923a248411887c480a30b4c028807280331a7c30c810b022607940fe87c501ce006209dc1771025048e0b980c681ab1aa413c4043a7421aa413c8043025604cc30e82c70ca2082c278825280871aa412581b9047a08cc16384d51f62017c28382cf165100b6406801b00fa02fc36c802d034e02a437186e1008618e4025810d0002048c06a86a90205048e406810d00fe048c65d8bcb175a05dc1ee80b3034633b2091c80d02050356406810d018e194423e810300fe1f74062820b027623ec5e587f90bf1012e31c80c70c32300434d827500960b4c1058279017603540458e1117a629fc05940d58d3609e430c8be5176630bc005876702421c345d680b2809718e4406869b04ea12cc08981028087069c016801b00fa203402186d900961864600869b1e7e443c13a80c117ca126461781ad024606dc06a87c482473cfc34d87f50356509c02f8123073d06de82281b701ab01dc09680d5073d06de89381a122ad06b634d86190146082c13c846881831a6c13a82ef1802443c30c880d021606b4059807b01460b4c10582791c2201c405d81b701560f7420180c10e9e077c189407b98021a6c13a81ad221e3cfc03d84030802449c7f9874f227e3844220876280f71a6c13a82ef0c32194479f807b248e39547b5407b80f61c9c7f9867c835b443c79f869b0c320ffc0d6821701aa0e7c0968071224e50f402f8b130a1224fa025c02d003601f406380bf00fe0004025827100fe09fc06481d1013909fe03f880d021a1b64354827505de09e409987dd101e2f2c2e183dd04960e74123910e84f3187c6fa41d18d22183c645904103a1012e025807e84eb187469641d183be02cc1ff8d6305ce068c19841a7803601f401681d1005a1b640d380c7247a02fa138d34b011507461ab807e820f044c08583611a0e3e448b68dde8147186434f8e5c809748f4063402d817e031c061802d014600b404081d10152006c03e80bf0db21864025869b1a961942025c0850186031c31c83a7009608dc2e482908097030c31c83e50fba031c36c88091c120a7c2ec886102e500b604280c3018e03cc0e880a9003601f436c82710c72012c0168e92809707441388639017e006c06180c7031a0314083804a805b203406380bf07ba047c4a7807f247a08dc016910c84e3030c113cfab018d074600d807d0086031c36c82790b4a1fac3f685a703a2021407980c3101a1fa405780bf0696089c056854508f611f417c81bd1e7e01fc5e583dd07ca047c31c812705460a9c746824d12b5089e99780c283a3030c05f807d018e0744051c0a300fd0746040880d0fd202bc30c8c010d363cfc328934f08f609fc4ad805f044a02f44308f8281472f2c65d83eb01d1010e00d807d0146089c2fd80c704ea1dfc3bb80bf010a019c16c86390166010c2d281d100fe32ec2e185c90546092a0e8c08505b202cc3bf80a30eee089c03386390036253c03e4043817e031c02180c304ea02040c682270bf61dfc051877700ce18e4083808505b202cc064801b00fa074413c894f00fe038c138404b87720eec025427186aa06345e583ed0bfe09c427e88670dd109e6042821b8436030a0e8c0670c72035c04080c3018e0634063894f0c0205dc14a8d62820f1b6426c84df09c21b84054910b10120a2c11b40a3803601f414c82970086089c3f480af042217ec061827501020b5c05f86d9010a046416c834b01660a9c0e881d505520f6c02f8c0100fe2f2c1ee839d014609e408342a98dc21b8c0638081031a031409d8857111233a2153c6a9017e173c79f86530e0a01fc30f934f17960b3c16483dd00be01c49cf429984ea010c00d807d0db202a414b80c3018e021435482d901660a6414f86530e0a027403f910b101208dc4d68d470116068c8c74299810202141a586a903aa3714404910b08fa0fea147c1330155089e113828e852b068c8834227852a09d402182d7003601f436c808505b618e40088d63082a068c195833101ae089c1178659231e11f429a910c852b09d400d807d0102022c0bb878b05ae080403f90af013909d600d807d051e0a5414c82d7052e10543c886190c3a187c879832b06620d9410482b104e90a6616b85871a0e3e4406f8515010a184420d82db066218e41548011150a358c885847d067d0a56147801b00fa0b5c14a858701be463c3c842958116031c14785fb003601f405f934b00fe253c14b414785b218e400880b28097012c44e86e880571dfc3c58785011605dc01585548087010c3bf80bf018a1b640a382a7052e021416c82dd05be02cc653808b02ee0aac40480a905320a52155c01b00fa010c14b808505b202cc65381770efe0f2488780110bf630040008168854f0a5c09785fb028e010c04282d90166329c1ff811c852b24bc04e8053054d051e16b801b00fa1b640a38297010a095c16c80b2828f0a5c021877f05ae02fc062808505b20b7416f80b3194e0d841ff808b02ee0a5445a80a9053202740a3892f054f)))) (q (q (q (ReplayFast.packedGroup 6 0x60a09dc0550c42175c367822b0442087c24c800b022f443c03440fd84ea09e405c843280cb142c3cf401f803e073404f833b00ca270200fc1910d5201340c8801f01fa1c340cb82d30eca20f408b401f81fa1c340c8809f0676020c4e6804d0196065c199868518f2007c4e280a30c3219444e0847d00be0b4c3b38357032a30bc0078297052103f609d80fd001e053a0aec27504f208920a7c09f06762704342819101062734014804d01962eb440789b70b86093c2e48587029e09d413c82ef206e04cc05c80aa829f1ed4342809f0676032c0e68c8f030a271209dc0fd022f009c58291f481fb306c0cb4073901e10a42fe404d813e013419d89c1009a01cc0e680659e86074a026c1970322032c0cd807302fe1b6405480c7029e065c0c880cb0336044c0e2804d018e02a4199807305a6027c03286ef187e065405e827121a2170c2e4823f04a63d2c2a34065832e0644065819b02260714026806501520ccc03982d3013a021400781cd02fe1b6404f819902de00f476c863b0d0a1a240de807f047603640fb81fb092a455c066c0b909c500f6063809d05b20314199808b02ee014c0b186a30f1a18ec1d7852f007901360638065032e0644065819b01520ccc03982d3013a027c04282d9018a003c0e6817f0db2013441b8751038a044c2c3808b02ee03340b7878d0a5a14bc31d803d837a070c12190d1108e00f41fb83f9096223f2066c3330dde30fc0ca82710275013606381970322032c0cd80a9010a0b4c04f8333019a004c3778c3f038a044c0ca83c1078e052c138804d0c72434404a85c30495033603281970322032c0cd80a9066601cc16981cd033203345ad83d90212017487386850d460f5a066c0c7032e0644065819b01520f742c380f702ee03342d3812f21a20712066c1970322032c0cd80a9001e01cc0bf8d2680cb01cc0c880cb032e066c054800f02fe1b6406380651c7e04ba032c333032e06440658073013e021416980cd018e02740e6847308da066c05480c5001e03cc21581c50226045c3a8817d0b0e03f41038c3f0332019437b815d094237e472d86030b5e243a032c58708da1a24255807f0e7a01945d981eb0309081e02d819504e2204a07ec07306660644065817d0b0e045c3a887570e820714063846d013a07342e185c9030a01fc34480fd090225c40ae8c3f047e094a07ec5870ad63af404c908900be03f43db418581b230842b3417d82ee022c08981970322032c039809f010a0b6406680c7013a07342378473033602a4062800f02fe1b640be8185032a3cec3018c3f095606640b786f70f1a214c29785ad0c6905f60cb80cb0322066c19980a9038a044c0bb817d1b6e0df20bec1c5032e06440658073033602a40bf817c822f07140cb8191019601cc0cd80a902fe1b642cd8333032e064406582d308da066c007845908a20f040c983dd187e066409181170b0e1a8c0328be5282d066e1698b91107a09fa066c0cb08da01cc02980cd0152003c2b7817f0db2066c61f80bd07e5066e2b7846d019601cc04e8053095a128c066901702ba04bc04c82690a79057606581990322065c19981c502261f7464f807f0d46019406c8be517661254610800b0ace138c2e180b9101e07dc59c40cda2b23e02065c09f095e066c0424005819a032c00240738dd60a0c0c8809f02ba0cec04189cd095e081c0cb83331d0a01cc781417d8db2166a039cb9d032a1bfc1698083139a27040398587052101ce5ce80bd032a043c8d78ebd06fa193c0be861300e50a0e141815d013e0cec04189cd0666065c25783dd07e226dc14ccb9d032a0f1c1be4283813e057419d8083139a1bf443d415d840e027c0c881970666021419c815d038a1bf45ce80270152020436c8283032a0b4c36c82958b36113a092c12504950a0e24c80890c71057637e80a9032e0a0c09786d902b90a2e39d8d4084ff0f441e04207813e1bf45ce86ff0dd6081c13f8915018d09fe08981c50332009c00781910d52065c169809f04fe12bc19d8295052e0a2c0e94295832e06540e2809f06660a464de8b6317a60f744db910f089d0a2e19189c484ff003c1998085067202040ca827102760a5c08b427187ba0fc4227910f0c71081e01386d9025e020c19d80a902bb3904063409f832e064405989b5095e09fc16986a9013e27940978837081e00d436c86fd13b2278c05987971c8100d641b82d3217639f401a409f832209fc354819705a6230c4da880d04e2278c4ec809f05161c343b3829113ba081c0d0852902ba44ec4288198840f027c0c8827f0d52065c169828b0e1a1d9c28482068517074c05989d904e2064413f828b095d068600586a9224e068460085288523074c05989d9136a1e5c191428b8166003c35489b50f2e0a54338828b05220a5e30c8be4852b30b4059428b816626d43cb85c30ce20a2c148c32313b90a2e30c8bb30f46002a04fc9d9016609c413f84af032e02cc4f189b50f2e027a138c19104fe1aa40cb82d303a602cc4da8797095e10ac75586fd04e239f44ec80b3183e30bc346861913b909fe0e689d903a63d0c059427d8326449a138c83d05a6403c3818b91165e0f0211ec351037508ce0008d6e844b04cc12541dd8c321a6c3e241ad87ee216a0cdc3390101054e0a980c2805b049c0cd930a8037006c01685fb035a) (ReplayFast.packedGroup 6 0x1843ef881307ba02b46b18f91150203ec8c640ad80c21f7c048817f004a02849968f4302d10286520903f1429027e012817f0137038c3dd4097865609dc06b4091804a01840bf85c922a240fc52040659ac6025c3118411082603948ab856c80c300ac3f48061002f27342fd80171cde292a030c02b046e019411881eb00c208a42e1809b01a602fc3ee880f102600041ee8091023d018611b826100c21bb410f910c8137026c55287dd14363d0c527409b805608dc03285c3030615bc07185410a7a02f40d7910b08ee02e408d81d1255902460ce8d6280cb053c12582530b0e13ec94a40638196280a015c0650056042c0c4815c8057042c031802b00ca371411b87df0122030c04580c702ee2eec05982e71752399a048c2370fbe37141e580c1013e1c341ee85c6805700ac032c9cd0bf6283c5258b07146100ae03181390b7a16fc11b85a500a6042c0bf87df0312030c04e808b02de031c0bb852b02c62eec0598d630c46431c04880650a86026c079878d0bba4d5c015406582aa2ea427d887718c1018e05086ed10120e9488583cd0222062404e808b00fa031c03280ad0a8a3d2c83b806280cb022c063809d02da0b9c0324111843e008c00fc01f026247c2050c189018617ec04580bf018e05dc0b187dd022209745dd80b305ce358c3118625014215042a2809b1e96431c4b290f309d62024055838b025a449c0bd40a19ac6189431182e7017e1f7498c80a116c60f741988205273d04460c4807d02c22e44088418980a6060e0bf81f482f70b9c6b1862525c243cc19882050cee073a0b4cf731429058609580b10a8a14f405e809a82bb030c31c817716d905560c48d62829f3e2c12941098a7a08e423e8649221903860aa814b01621512065ca4b07ca27ba060cc3b101e172451240b180463d54125409f9b3e2d54512408f9496302452a40878b921f7c956407391e21512032cad700c7351c03f4061a3e243aa02dc1df01de1a24645404d80c6030a025c05f1b8a15040aa8808807b3e445de80611a0d00ee1158252802b00547538b0b00b6097a01acf630ac9007e095814f1d4e04ca001c06500a6000a002c3f117d1000e00f806502ee00c409781c501ee065c001870d000a021c007880e800b000c386801f00ca05dc018812f038a03dc67281988007007c04e800500ca05dc018812f038a03dc045804d013e06440cb803b0332000c03f8001091a00d42ac400380360b4c04282d902c2009c054800300fa0304025400381160b643ee80c7018a1e342978177013a0ebc01e80730ab2122425286350386000c72d892a80e70c1c5b1403b803e01340c88197007601fc4e78cdc807700c4097801f032e02740328177038a03dc045804d0196027c0c883330cb6123404786850d52073431e8558800b0194029819100e600ec3548004807700c4097801f0f0201940bb81c501ee2f72002c01f032e01340c882d30ece391c01d809d0f0e181c0328177006204bc0e280f70116027c36781990c2e18542aa85dd000a094c011828d0a1605ea039c607003e01340c88197039a05bc30480e100fe273c367403b8b4a0134018812f032e1e0400f806502ee031c0e280f703220b4c03940358612199a018c01f00ca065c0c880310152021c0cc87e305a6027c199803500fe00ec0588929031500d600f806502ee065c0c8804d006202a404381990fc603dc04f816104b21c3439286391b760712018c06501ee06440cb809f003e021416c804d01961e6c3ec8035038a022c0298030806b0b4c0098837081e00d4354816f042d01960cb802f00c903762d380c680cb007c19981970322032c0268065228a01fc04380a9001e044c0e28085018a027c06380dd011e1aa40e687f9090608740848e5b11fa3ff447d414f8442189c367410987ee2e02082c00f015203142d586090906041437381cb0c69041616c86090f1a025442b88531af6220c298871904a20412047c2d3011e1d9a07ec6a901f9037604380c70e1a47c43908bad0326037431c84990212060c09885c902d104262e18168811f0b4c723808f00b60174293814f0c722eb43868108829f0b4c24c810923e21d2c64941098da639a47b6861b11f208ea047ce47269e1d2c3698f6d04761aec45740658226071400f804d019606440cb833302ba031c047825901520424032870d224e1ca407c80dd080607ac0a740658666065c0c880cb009a0574047810904b2007c05480270d46006c0e282d30ece019424c829482f318946cc4065892e0192084c2590d460b4c0c9912718b61d9c798844b08860bbc084850b284e099c099839c82131a8c89387670f3e061424b8a6d0212068402e90e6811f065c0c880cb009a057400f801b0c7205e462d827d011d05e6042883d011202a2047c09f038a007c31c83f1032e0644065804d02ba031c35181990fba044c1698c5b0eda4d3c5ad870d224e391c276818102f22064047415d838a007c04f800102ba074a0c5c01f0c72007c0638197015220f40cc807f038a027c026818b0b9207fa0aec01f032e0644169833302ba24a4054415d838a007c000807f00360664089809d010a013404f8191048601f435480c7048601f43cd80f91976170c67f85a502b9090e3ee86891bfa0c144084207845612620e9cbad0c71066e33980c682fb087447d414f8262)) (q (ReplayFast.packedGroup 6 0x6c05f80010f4e03e43048bd50b4a32ec2e1825309721ae2072c0090bf6031c04280a901ce0134720800f001202a436c80c70b4e1ac42fd87a70cb61fcc1d2810501660ffc1738ca71cae38e41cd8e3504c22f9c10483311a0203948f881f100150136060801f093208a402640e78012003c3d38609010a02a406286390766085403283f511fa1fc410e80e081a7002400780a9010a18e41d980c501a61fc4070c6e7086d034e00783b30b5e347a066c01f0182081c01140c18122007c8878bab073a096c177805f044208fc011409f8122007c595408f811e207c0694091848e1bbc088404d845606e201fc03f0099023e04780130012003c047812f0122294c52085a701810246078808f0012003c0979251002608d40ab8e4119a21212047c08f0012038404880cd015e027a06ccc830ec5027e00486a324a2039c3dd856f01c603640c2849703d61ca404f40d787d60692050c6d9046a188438e86d10d9e391c56883288123002404880e1019a002401492510d46018407380a10f763d0c2b780e313a6061406c85c303d6125400281fb17662fd40e080510f1e04cc8708aa68143002492880a0816b1b6405a8234819b00240668091a4a20242066cc150012035c92880f124ca1a4c0668a150b9a27f2066c00924a2499434986850f7603c4070802914ee15bc50a80e301f20dac0c280d90e1a145424a8179019a099a07dc6d9227a08d2078c00924a229cc93240e7801249440c340e1801249442c0926481af270c06986931375034e0048e9c81834944150406186be018205bc3ab1cad0186030804103fa06a42049086816b1c7409d40ad80120b6c0a3407587fe18e2039c00f0f1901960078dae803f04ac61f801e80c30b4c3518c32801f002400740578d2e0272026c8871f79012e40f91f48087077c046403b828602d2004cc1b001100e601d824b0262002a018c35b037500ae09085f0803b08040ee81270462039c5a340178d460ca2004c009002e06dc00485fb018e030c00b802b003a18e4018883b00c900c600480c3003a18e400b802b0c361bcc11b804b10c63824039847b006200e42b08153019100e630d86f30d52082c7d4827902524cf41258e47226207aa018c5fb0c720f943f08122803b005c015861b001217ec06380c3003a358c060402b801217ec061802b0c7200c408682328063002401586390bf6021406180170086013402b833300620d2401c80c880af186404280bf00361bf4600829f0d3606f45f285291a16015c38681ab121101360258016808700242fd80c3005618e41f280bf0fba048a015c0090bf602fc04e80c7002e1bf4026807f247a005c004807f005602fc11b80431012032488583cd0d2211f47ac85451f0202cc7ee80d7220e358a015c1ed017d00260048061002e02b4015882f1a8a35cc5758dc50b7a0a1414085290b9e1da424d872d0c22002c03a8af8815b002404180250159018600b8619001200ac4178c010d362f3a015c6fd002d002600489fd001226e4501802502c9002600480610f2e00ac05b80cb949628841918a5c816f1e5c00b86fd004a00a43dd92650ade29dc0e080e30d0a04fc54e827504f206f481b918f0ca5002603087970056009400b80ad0dfa1eec932856f01c61a1408482750272074405c8008815b29dc5b340a383b64992030c2870056271401281348057005c14f81bd0056013454e802503822d9a026c0170d361bf413a8e2e8057005c37e8c73180227344e0802b136e0f946cf804b8d361bf413a829f1802186411b8809056a0a14070814b0096361438e824b245225d4340402b802e253c88588091b8a16fc29a853b014632bc05b82cc802f05fc00b812f010600ac030807d0c721f9c16d804d00fe1824056826d01e102b60308017005620bc61e81491c122b046e68d80812f12040298e50809b005c0418061018600ac31c83a7018e01f44178b49187a0f740a48e93158202046e68861009a09ac04b409f859247ba030c17f004a027c0308a4d1036499204fc061004a005c041819f02fe49947a1868714310186030818881231eec520857d142d0186015801700c236840128083105e2d243928c3d170a446c20f83a51c12184c0f7847f0a52392c8ac917e80c3069c1498255024e20ac24a8ef50ad901364178b4916f22abc947402b8b96005a00ec2370dda2024088910a802f063c00b802b003a0134030807c80cb04344524061818618e4063806100ca04340488084812f425c0644091818e030c31c90970192036c7d5808080cb229406340618b920182026c04d002e00740bf8025014200a403288a513d101960bf8025203a0282030c7df0229007600b802b003a018404080c3010a089c31c40618056005c04f801d846e21847c08f4b0279005e01587e9002e0184015801d0122019404b8d631176189c0e8409780c2024406580c680cb031c06180e30102032c45d81e3021a0b9c0c685c90dda1f7c409880f07ba1c34198832b01ae08bc1168e630ecd0076030802b0122031c03285870196358c7c88a8101be14542338267003a056c970406580c20244063807d013a00ac0658d6305ce031c2e480bf00361f7c91e807f0c46189403280e511d6099c04b82770159032e06180c1a11602ca056c08501921a5c7ed409790260f7404b40918056027c2c380910052) (ReplayFast.packedGroup 6 0x1724035c6eb0c3604e40358132802f01fc06385fb002e030c0438639014202bc06180a901c201c635486eb05fe09d423e8070810f0f9409d8092802f01fc06385fb010e005c050c08b00bf017c0604017810e01fc06380c5015200ac0598017017e01560b4813f026208741118054810f0b4c354807f018e02a4043808b01134d2c6d380bf0e1a186c01940878c7202a4037801b011101be354861b0dd60bfc13c827508fa01a410585c30b9208fc094824a805b0b9c6b18af10c3a068c016828e80af015c01380a3004e01ba006c00d041e358a006cca707fe0b9c6b18d1104ae18740d182250546003471d81ea80df49943dd857d037e1a3c50c406b82a60f74386941d00de075c2e78eef05de0f1c1ce4057804e015c0c3405f8d521bac5da827505dd015e01380cb004e005403580af0142015c05580b1014611f423d807100be021c5ce405f88fa11ec03886a9269e0b3c02f8087810e0242038c2ef0d52186c37580d9041609e48f88071017624ca058c6a90082038c56740ab804e07043dd40a1802a1aa401387bb0ade038c54081d108be0102047c9c51382009c0da406b80d6048c013811f06460452019c6eb006501ae0138187004e0054035847d08f6023c04d4091825608fc058408f86d6161c04680bd032a218407e85a50db205b2046c6a9173a082c13c80ec80d7005401386a9013601062c3833f1d7a4f1200bc2d30d52186c37582ff002e09e413a847d0c1a0bbc887820b00e201ac1ce8041087a090202bd2650f76076c2be8a21143202344e940558bd2213a01cc2e707fe0d7c354829904f209d487980b919da02ac328807108fa082a015c2e707fe0d7c3548ca7196a348c31b8bb504ea39945ce83c7225e2f9a00bc61b0dd6079200ac08f018e02a400a812f0b4e05fc009816e802b005404780a9018617ec042807d0142005c086803901c1005e047807d0bf6005405780a1005602a4061808500aa05dc00b4055818617ec06380af015202142a480548073196c3428fe500ae077c07783e1016500ae03f80a90186031c04280c501a605dc068402385ce024400f8157049a0e7402f81590072008c110822b0055034e06180c700fe02a408c80850286152404986390152031400d863101a2170c2e48091003e092c0dc823f044208ac973805f05de0b64126815b0165028600a808f0152030c2fd80c7010a01f406280a102ee042c068807f021605dc05780c30bf602a400bcb6d002d028600a80af011e02a406180c7010a034c0738113014244d407040a1818602a4050814281cf023c0638015015e034c2a480c30bf6021405480558126005e31c80e1018602a400b86d90285005e38e862100aa1b3c06c8e47002d024e0af80a905b635bc1f28b6d0a0a3e7c81680e901260a6a069c08f0152030c2fd808500fa05fc03f810d01ce034c070c01b0285034e04280c30bf602a406280d10b86172400f88cd049503460af816926aa012647e803f828e120c0be4015811e0054042803f021617ec0bb813902fe02a4063808b019a18e4042806d008602fc02483dd00fa03145ea8e4110a2169409e811d016500fe04585fb018e01f40bf807f0182034431c808b021605dc2fd80c701520314021813307ba087401f40d1821605dc2fd80c70152031405ac16902d604ca036c65b00fa02a4062817f0db2006c36d80b50c421c742d3852b283a01bc099815d0272087403c83dd01c20e9444f839d0e360bbc57f856f00d903362fd80050206018405940c1a69602fa021ccff1c821694066403f8182351c0214015811e01f401f801500ae032200ac08f00fa00fc068807f018e17ec06980fb0c72005405f808500c2044c08b80b28263240c42d83f70269045e05480c5028e120c10e884f027e214409c81350ba606b200ac6850c421c746ad804d17ca015c7988499002a032416981e12276045c8ab40fb811e0214072c0890151034e03e80a900ae03ec06440d18d120272046cbad0cba0232034cbe9000a0f7438580b280a30b9c8ee81f92799010e07085c90b4e1b9437387a702d205742f988fd0292180201fc08f018e01f40bf80e500fe00fc00d80bf0086023c03e8085015205fc5ea8e410b4a32fc0de81c901921a8c02881fb03ee07ac1258253044a04c45b04043811e059c054403f811e05fc03e80e500fe031c054803f009a390406380a90b4e1c74310817f0db203ec2eb805500de010c1d280788087188472b80d10d06079c0f79157093201a201fc08f02fe01f4072807f0bf602140548639076600fc637817102061a8c0308fe5008602ca01fc08f0152021431c809d02fe01f4072807f0856031c37380fb0192040c0e481070102034c01f40fb85a61a8c07d400f801e085a004c00904d105e600481b080230024008416f801e0a820b6c00f128105a600787f882bf003c122415d801e0a720abc00904e5055600483d881ff003c07f4153801e4e12081c0090205009e0048026829f00248cb414b801e41d20a4c00f02bd051e0078ffc8287003c54b413f801e396a09ec00f0bbd04ee0078b628273003c4074135801e2042099c00f102502be00480ae81530024054412d80122832091c00914b5047e0048a488237002453441158012287a088c009145d042600787f0820b003c3fb40f1801226c2072c0090bf6031c054865b01ca))) (q (q (ReplayFast.packedGroup 6 0x2a405a800a8003001c00481770116031c03f85fb010a0434002800f000203ac06180c916da017c31c4001801e001c0048177011601fc2fd810d000a000c013809d001a06ec0338691002a02fc0008a78802b01ac31c400d818e00340b1400f81e6001c00481770116031c03f85fb010a0314054810d000a000c03e8609013a1a242468163152a1c34007801501d6030c064826f16da18e40278005000604cc0a983dd00450056063800500060c0c013842b06ba084403386391a8e027a007c03f1115002e31c80c10c12027c2d3852b00f20bcc0394009804e00640038005004e0d4c0048987131e24944c240098016001411e8353000e0094001802708560c0c01c800d019604340048a7723ea076c01683f5001e28a450c91b914ae369c0ae871310be21bc06784a9038e00ec301400f8d1a28449a58a1a801b00e435482d30c361bac17f82750ca6035423e90f3017207541058b1b04ca04848f882b90079002e003802714ee012a004c1110246249408a4007800a000c0058085000e0024040834f06960324061802b001617ec063810d000e0024006800500060214040834f01920d2c06180c7004e007c0ec80a9076601bc00e4009800e002c0638085015200140018027005e002407580c3015e0324053803300e218e2004c0c70152329c04a8638800f002c063807f0bf602140028003021a0ccc013807d001202041a7834b0192030c00785c9002e027400682e700a20114003805b002a02fa00bc70b00d201d2007c085000a02041a580c3069e032406380c50152000c04e800f0c720ffc02880170e1608a4124910f048e094a007c68902d2019400740098bf60ccc06f8f910b0e341c28a802f04ce01dc0ba8181021e2ef47bf832f1ece3ce405e82e70366084404e89710012016c02e80991fee02fa017cf911a0e14542c380a9021a0ccc0f5802f01d6030c0648d23174214f46a88638805f037c65380370c71002e047800500160d4c017898e803f0ffc00f403d8dd647c43b3402f800a0d4c4c580270646261200cc9c1036a271200ac62723e2133473483c7002d003e1fa8048801700140128003021a0ccc06f8f91194e00f468385151baa3dfc09380a5001e07ac106800b00120b4c0a78ca0801f00940018027163600dc11e89b6800b009c002812f0026020c00780290036005407b801100a9005600c8015001e001434d80290c3202a4041812f018e169c10d8be5106e01ea00cc00f0052009c00280830152004c0a080110c720ecc00d8063025d003e0028013003202a400781190036052c0414019804e061c013809b0032003c002802f002a00143928b130d3630847988587008e01dc1458bf5110202e409b402f85263e4200cc027030e0064013809a8033003c0138041005e01040078005010604bc00c8056808300140418041023e059408a4057948617345034041802a1aa4002800f0026161c020847d08f6023402c80bd235e21842d2814d01fe0bbc5788d9c805f04b40918b9b01e1003e0028083002a009c0178057011604bc0bb800f0e4a025c589400f825e004c05f80ad00fe183c007407b84260514308915a805f00bc00240538152006c029406381ba041202bc027000a00bc0c340558152014e06380358c72169c6a140078826001a019c0e101510066013801923bd00b64f9868d13d1007600d810880331a3c34689a0800b001401480a9010a031c00e85a704360014086801500520064063801d0152009c01a401d800a044c085810d003a0052006c0a90b4e0402002c02d018e001405485a7010a0054006821b018e02a40138033006b013401a4033818e02a401382d3006600d600d8e40800b00b406385fb010a02a400a800d0d36186400280c3010e18e44a780b305b240240de8e19183202445874005802a00b42fd800d004e0014033804d00aa18e2002c01518021864169820b00c200cc11f80b300f605dc00281610c7100b601a811f1496285402b8015001a014c01680af004e018c051818680c700b401a8a031496047c4e0800d0cb60054316802700c6024c3dd813301ae15bc07185c311a1015e7e889a6806b014c0168035023627342e68a0e806b009c02b8015001a014c01680af0d3618640498be50426028401a90a481431724057869b0c320284051c69b180218645f2807104c6258c71740a1843236d43868b8880a7009c0c38015001a009c050806700a602aa050c00d004e01ec0c34093804e061a03dc01518021864105823f0d362f945d981eb024a002a02bd01d022900d638680f8805b009c0168067002a003401a87ba80ab014c03d8b9d047e0582029c69b0c3205cc717404d85aa2aa470c40358d3629dc07181c11a960102016c015001a1a6c30c80271802082c01687ba80671a6c30c871d006500b62b78a7701c600d41b58195017a3084087401fa3ba014400b870b0346443c124849108f211aa00bc3ff194e02da006c015004e015c04285fb018e01fc00b80c900ce18e400680c3015e3424059802d0116030404580c70bda027402987210e4612340ad90a1003e3c14011402d85ce02a40168bb50b920a92006c057004e0054042801700ce18e403f80c70bf60034045817700d60302006c63900fe031c02680bf000218e406380a901f202140628015004e2f2c02a83dd001a02ca026c015009a) (ReplayFast.packedGroup 3 0x80c879806d0c46124c021867b017e1a1465f4007800200140018061047a270401080050002000c030823d138200c40148333020626dc0f98045225a1c9c10190f309262c4c4dd8f431385000600280030002004c0088083025e001c01281790232066a003c005000600040098011010604bc0138007047a014a003c00500060ccc41b840b002600441698c6308ae053c0a88155000e3c244134009803600d2003c2d3106e07a454f840f238217c2000c007021a001400480850bf6031c0458177000202041a7834b0192030c00586a905a601fc04580c70bf60224054400b810a001403f8003004e01f41a580c3018a)) (q (ReplayFast.packedGroup 2 0x22005c007000a00040018061037602141a780810666002c34d800d0c720b9c0f9912d04f61c9c14490f2801b001c042800b001a006c072400d8002001400180610099002e00385fb000a00040018061037602141a78081018e02a41818333004e01f407481070392033431c8ca703e60114896808b0e4e) (q (ReplayFast.packedGroup 1 0x1c0128179018603d4042834906961c9489380c901de02042fd908701b60f74085817721a1001e0028003004e001c0548085018e002c09780130022) (ReplayFast.packedGroup 0 0x432d80050006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268670 : (runProg 6 (evenMask 217) (s2268670,get4 s2268670 0) p2268670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h64 h90 h100 h105 h106 h112 h120 h122 h123 h125 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2268670 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3204,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z4093,Z937,Z937⟩,Z1562,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),Z1746,(R Z2645 u123 123)⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,(R Z1295 u154 154),(R u7 Z1976 7),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u157 157),Z2242,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3257,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z976 u148 148),(R Z4112 u100 100),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1582,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z1800,(R u120 Z2678 120)⟩,⟨⟨Z607,(R Z3964 u112 112),Z607,Z607⟩,Z1359,Z2022,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z802 1),(R Z4036 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),(R (R Z2327 u105 105) u125 125),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3313 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1002,(R Z4140 u112 112),Z1002,Z1002⟩,Z1622,Z2570⟩,⟨⟨Z474,(R Z3908 u90 90),Z474,Z474⟩,Z1190,Z1880,Z2732⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u120 Z2887 120)⟩,⟨⟨Z849,(R (R Z4055 u90 90) u112 112),Z849,Z849⟩,Z1499,(R Z2379 u112 112),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4160,Z1045,Z1045⟩,(R u65 Z1673 65),(R Z2616 u179 179)⟩,⟨⟨Z512,Z3927,Z512,Z512⟩,(R u57 Z1229 57),(R u6 Z1925 6),Z2761⟩,⟨⟨(R u7 Z695 7),(R Z4000 u112 112),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,Z2205,(R u120 Z2904 120)⟩,⟨⟨Z900,Z4074,Z900,Z900⟩,Z1536,Z2419,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3209 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z4097,Z947,Z947⟩,Z1566,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1751,Z2650⟩,⟨⟨Z571,Z3950,Z571,Z571⟩,Z1330,(R u71 Z1991 71),Z2797⟩,⟨⟨Z749,Z4023,Z749,Z749⟩,Z1456,Z2259,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z4126,Z980,Z980⟩,Z1586,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z411 65),Z3868,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),Z1805,(R u120 Z2686 120)⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,(R Z1370 u123 123),(R (R Z2059 u100 100) u112 112),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z4041,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2333,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,(R Z4145 u112 112),Z1019,Z1019⟩,Z1626,Z2579⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R u120 Z1196 120),Z1886,Z2739⟩,⟨⟨(R u70 Z664 70),Z3986,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,Z2170,(R u120 Z2892 120)⟩,⟨⟨Z860,(R Z4060 u90 90),Z860,Z860⟩,Z1511,Z2385,Z3098⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4167,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),Z2621⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,(R u121 Z1257 121),(R u70 Z1941 70),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z704 7),Z4004,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,(R (R Z2220 u105 105) u123 123),(R u120 Z2909 120)⟩,⟨⟨Z911,(R Z4078 u100 100),Z911,Z911⟩,Z1540,Z2424,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3233 u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R Z4103 u100 100),Z951,Z951⟩,Z1571,(R u57 Z2502 57)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,(R u7 Z1118 7),Z1783,Z2657⟩,⟨⟨Z577,Z3954,Z577,Z577⟩,(R Z1347 u155 155),(R u71 Z1999 71),Z2819⟩,⟨⟨Z768,Z4027,Z768,Z768⟩,Z1462,Z2304,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3294,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,Z4131,Z987,Z987⟩,(R (R Z1612 u64 64) u160 160),Z2554⟩,⟨⟨Z427,Z3900,Z427,Z427⟩,(R u71 Z1155 71),(R Z1821 u164 164),Z2700⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,(R Z1374 u123 123),(R u57 Z2081 57),Z2844⟩,⟨⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R Z2351 u42 42),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z4150,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,(R Z2588 u122 122)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R u120 Z1204 120),Z1895,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3990,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R Z2191 u171 171),(R u120 Z2896 120)⟩,⟨⟨Z875,Z4064,Z875,Z875⟩,Z1523,Z2389,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3427,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),Z1699,Z2630⟩,⟨⟨Z526,Z3937,Z526,Z526⟩,(R Z1263 u90 90),(R u70 Z1949 70),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z717 71),Z4010,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2228,(R u57 Z2915 57)⟩,⟨⟨Z921,Z4083,Z921,Z921⟩,Z1547,(R Z2430 u112 112),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3237 u191 191),Z35,Z35⟩,⟨Z966,(R Z4107 u100 100),Z966,Z966⟩,Z1576,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z377 1),Z3756,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R Z1794 u100 100),Z2667⟩,⟨⟨Z590,Z3960,Z590,Z590⟩,Z1351,(R u71 Z2004 71),Z2824⟩,⟨⟨(R Z789 u112 112),(R Z4032 u90 90),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1471,(R (R Z2323 u105 105) u125 125),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z3301 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4135,Z998,Z998⟩,Z1617,(R Z2565 u178 178)⟩,⟨⟨(R u106 Z451 106),Z3904,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1168,Z1852,(R Z2721 u181 181)⟩,⟨⟨(R Z631 u69 69),Z3978,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1378,(R u106 Z2158 106),Z2849⟩,⟨⟨(R u65 Z837 65),(R Z4050 u90 90),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1492,Z2363,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4155,Z1037,Z1037⟩,Z1639,(R Z2593 u122 122)⟩,⟨⟨Z504,(R Z3923 u112 112),Z504,Z504⟩,(R u57 Z1220 57),Z1905,Z2753⟩,⟨⟨(R u70 Z679 70),Z3996,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R Z2195 u171 171),(R u120 Z2900 120)⟩,⟨⟨(R Z895 u90 90),(R Z4069 u112 112),(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1532 u90 90),Z2394,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1725,Z2639⟩,⟨⟨(R Z552 u140 140),Z3942,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1291 u154 154),Z1958,Z2787⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u90 90),Z2232,(R u57 Z2919 57)⟩,⟨⟨Z929,Z4088,Z929,Z929⟩,Z1553,Z2436,(R (R Z3184 u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3205 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,(R Z4094 u112 112),Z939,Z939⟩,Z1563,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),Z1747,(R Z2646 u123 123)⟩,⟨⟨Z563,(R Z3947 u90 90),Z563,Z563⟩,Z1322,(R u7 Z1977 7),(R u120 Z2793 120)⟩,⟨⟨Z735,Z4019,Z735,Z735⟩,(R Z1453 u157 157),Z2243,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z977 u148 148),Z4123,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1583,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z402 65),Z3824,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),Z1801,(R u120 Z2680 120)⟩,⟨⟨Z609,Z3965,Z609,Z609⟩,Z1360,(R Z2034 u56 56),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z804 1),Z4038,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),(R (R Z2328 u105 105) u125 125),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3317,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,(R Z4141 u112 112),Z1003,Z1003⟩,Z1623,Z2571⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,Z1191,Z1881,Z2733⟩,⟨⟨(R u6 Z648 6),(R Z3983 u90 90),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u120 Z2889 120)⟩,⟨⟨Z854,(R Z4056 u90 90),Z854,Z854⟩,Z1500,Z2382,Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4161,Z1048,Z1048⟩,(R u65 Z1676 65),(R Z2618 u179 179)⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,(R u57 Z1231 57),(R u70 Z1935 70),Z2762⟩,⟨⟨(R u7 Z697 7),Z4001,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1408,Z2214,(R u120 Z2906 120)⟩,⟨⟨Z902,Z4075,Z902,Z902⟩,Z1537,Z2420,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z4099,Z948,Z948⟩,Z1567,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3582,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,Z1752,Z2651⟩,⟨⟨Z574,Z3951,Z574,Z574⟩,(R Z1344 u155 155),(R u71 Z1993 71),Z2804⟩,⟨⟨Z755,(R Z4024 u112 112),Z755,Z755⟩,Z1457,(R u106 Z2265 106),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z88,(R (R Z3263 u123 123) u125 125),Z88,Z88⟩,⟨Z981,Z4127,Z981,Z981⟩,Z1587,Z2537⟩,⟨⟨(R Z417 u105 105),Z3896,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),Z1811,Z2688⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,(R Z1371 u123 123),(R u57 Z2076 57),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z4042,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,Z2339,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,(R Z4146 u112 112),Z1022,Z1022⟩,Z1629,Z2580⟩,⟨⟨Z490,Z3913,Z490,Z490⟩,(R u120 Z1198 120),Z1889,Z2742⟩,⟨⟨(R u70 Z667 70),Z3987,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,Z2181,(R u120 Z2893 120)⟩,⟨⟨Z863,(R Z4061 u90 90),Z863,Z863⟩,Z1516,Z2386,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1056 u69 69),(R Z1687 u105 105),Z2623⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,(R u121 Z1258 121),(R u70 Z1944 70),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R Z2221 u123 123),(R u120 Z2910 120)⟩,⟨⟨Z913,Z4080,Z913,Z913⟩,Z1541,Z2425,Z3175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3234 u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R Z4104 u100 100),Z952,Z952⟩,Z1572,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),Z1784,Z2661⟩,⟨⟨Z578,(R Z3955 u100 100),Z578,Z578⟩,(R Z1348 u155 155),(R u71 Z2000 71),Z2820⟩,⟨⟨Z771,Z4029,Z771,Z771⟩,Z1465,Z2306,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z3295 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,(R Z4132 u112 112),Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),(R Z2562 u178 178)⟩,⟨⟨Z433,Z3901,Z433,Z433⟩,(R u71 Z1156 71),(R Z1823 u164 164),Z2704⟩,⟨⟨Z625,Z3975,Z625,Z625⟩,Z1375,(R u57 Z2083 57),Z2845⟩,⟨⟨(R u65 Z832 65),Z4047,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R u106 Z2360 106),Z3052⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4151,Z1032,Z1032⟩,Z1636,(R Z2589 u122 122)⟩,⟨⟨Z498,Z3920,Z498,Z498⟩,(R u120 Z1207 120),(R Z1900 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),(R Z3991 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R Z2192 u171 171),(R u120 Z2897 120)⟩,⟨⟨Z878,(R Z4065 u100 100),Z878,Z878⟩,(R Z1528 u90 90),Z2390,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),Z1705,Z2632⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1270,(R u70 Z1950 70),Z2784⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1422 u90 90),Z2229,(R u57 Z2916 57)⟩,⟨⟨Z925,Z4084,Z925,Z925⟩,Z1549,(R Z2431 u112 112),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3245,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z973 u148 148),(R Z4108 u100 100),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1578,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z383 1),Z3811,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),(R Z1795 u100 100),(R u120 Z2674 120)⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,Z1353,Z2005,(R Z2829 u56 56)⟩,⟨⟨(R Z791 u112 112),Z4033,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1476 u125 125),(R Z2324 u105 105),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3303,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4137,Z999,Z999⟩,Z1618,(R Z2566 u178 178)⟩,⟨⟨(R u106 Z454 106),Z3905,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1174,Z1860,(R Z2722 u181 181)⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,Z1379,(R u106 Z2161 106),Z2850⟩,⟨⟨Z840,(R (R Z4051 u90 90) u100 100),Z840,Z840⟩,Z1493,Z2365,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4156,Z1039,Z1039⟩,Z1640,Z2594⟩,⟨⟨Z506,(R Z3924 u112 112),Z506,Z506⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2758⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,Z1395,(R Z2196 u171 171),(R u120 Z2901 120)⟩,⟨⟨(R Z896 u90 90),Z4070,(R Z896 u90 90),(R Z896 u90 90)⟩,(R Z1533 u90 90),Z2396,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R u106 Z1727 106),(R Z2641 u123 123)⟩,⟨⟨(R Z553 u140 140),Z3943,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1292 u154 154),(R u7 Z1965 7),Z2788⟩,⟨⟨(R u71 Z727 71),Z4015,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u90 90),Z2233,(R u57 Z2920 57)⟩,⟨⟨Z931,Z4089,Z931,Z931⟩,Z1555,Z2439,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3206 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z4095,Z942,Z942⟩,Z1564,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1748,Z2647⟩,⟨⟨Z565,(R Z3948 u90 90),Z565,Z565⟩,Z1327,(R u7 Z1978 7),(R u120 Z2794 120)⟩,⟨⟨Z739,(R Z4020 u100 100),Z739,Z739⟩,(R Z1454 u157 157),(R u106 Z2252 106),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,(R Z4124 u112 112),Z978,Z978⟩,Z1584,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3854,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1802,Z2682⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,Z1362,(R Z2035 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,Z2329,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,(R Z4142 u112 112),Z1004,Z1004⟩,Z1624,Z2573⟩,⟨⟨Z480,Z3910,Z480,Z480⟩,(R u120 Z1193 120),Z1883,Z2736⟩,⟨⟨(R u6 Z651 6),(R Z3984 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1384,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u120 Z2890 120)⟩,⟨⟨Z856,(R Z4057 u90 90),Z856,Z856⟩,Z1509,Z2383,Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R Z2619 u179 179)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,(R u57 Z1232 57),(R u70 Z1938 70),Z2770⟩,⟨⟨(R u7 Z700 7),Z4002,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,(R (R Z2217 u105 105) u123 123),(R u120 Z2907 120)⟩,⟨⟨Z905,Z4076,Z905,Z905⟩,Z1538,Z2421,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4100,Z949,Z949⟩,Z1569,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3610,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,Z1754,Z2655⟩,⟨⟨Z575,Z3952,Z575,Z575⟩,(R Z1345 u155 155),(R u71 Z1994 71),Z2806⟩,⟨⟨Z758,Z4025,Z758,Z758⟩,Z1459,(R (R Z2274 u100 100) u112 112),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3291,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z4129,Z982,Z982⟩,(R (R Z1609 u64 64) u160 160),Z2541⟩,⟨⟨Z421,Z3897,Z421,Z421⟩,(R u71 Z1152 71),Z1813,(R u120 Z2691 120)⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,(R Z1372 u123 123),(R u57 Z2078 57),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),Z4043,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,Z2343,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4147,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1632,Z2583⟩,⟨⟨Z493,Z3914,Z493,Z493⟩,Z1200,Z1890,Z2745⟩,⟨⟨(R u70 Z668 70),Z3988,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,Z2183,(R u120 Z2894 120)⟩,⟨⟨Z868,(R Z4062 u90 90),Z868,Z868⟩,Z1517,Z2387,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3424,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1057,Z1693,Z2624⟩,⟨⟨Z524,Z3935,Z524,Z524⟩,(R u121 Z1260 121),(R u70 Z1946 70),(R u120 Z2781 120)⟩,⟨⟨(R Z709 u143 143),Z4006,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1419,(R (R Z2222 u105 105) u123 123),(R u120 Z2911 120)⟩,⟨⟨Z916,Z4081,Z916,Z916⟩,Z1543,Z2427,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3235 u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R (R Z4105 u100 100) u112 112),Z964,Z964⟩,Z1573,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z373 1),Z3696,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),Z1786,Z2662⟩,⟨⟨Z579,(R Z3956 u100 100),Z579,Z579⟩,Z1349,(R u71 Z2002 71),Z2821⟩,⟨⟨Z777,Z4030,Z777,Z777⟩,Z1466,Z2311,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3297,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z993,Z4133,Z993,Z993⟩,Z1614,(R Z2563 u178 178)⟩,⟨⟨(R Z443 u42 42),Z3902,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1158,(R Z1824 u164 164),Z2707⟩,⟨⟨(R Z627 u69 69),Z3976,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1376,(R u106 Z2154 106),Z2846⟩,⟨⟨(R u65 Z834 65),(R Z4048 u90 90),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R u106 Z2361 106),Z3072⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4152,Z1034,Z1034⟩,Z1637,(R Z2591 u122 122)⟩,⟨⟨Z500,Z3921,Z500,Z500⟩,Z1210,(R Z1901 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z676 70),(R Z3992 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R Z2193 u171 171),(R u120 Z2898 120)⟩,⟨⟨Z884,Z4067,Z884,Z884⟩,(R Z1529 u90 90),Z2392,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),(R Z1718 u42 42),Z2633⟩,⟨⟨(R Z550 u140 140),Z3940,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1286,(R u70 Z1951 70),Z2785⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u90 90),Z2230,(R u57 Z2917 57)⟩,⟨⟨Z926,Z4085,Z926,Z926⟩,Z1550,(R Z2432 u112 112),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3246,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z974 u148 148),(R Z4110 u100 100),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1579,(R u121 Z2522 121)⟩,⟨⟨(R Z391 u137 137),Z3817,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1130 7),(R Z1796 u100 100),Z2675⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,Z1354,Z2011,(R u120 Z2833 120)⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,(R Z1477 u125 125),(R (R Z2325 u105 105) u125 125),(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z141,(R u120 Z3305 120),Z141,Z141⟩,⟨Z1000,Z4138,Z1000,Z1000⟩,Z1620,(R Z2567 u178 178)⟩,⟨⟨(R u106 Z460 106),Z3906,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1186 u56 56),Z1866,Z2729⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2858⟩,⟨⟨Z845,(R Z4053 u90 90),Z845,Z845⟩,Z1494,(R u106 Z2372 106),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4157,Z1041,Z1041⟩,(R u1 Z1649 1),Z2601⟩,⟨⟨Z507,Z3925,Z507,Z507⟩,(R u57 Z1225 57),(R u6 Z1920 6),Z2759⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,Z1400,Z2201,(R u120 Z2902 120)⟩,⟨⟨(R Z897 u90 90),Z4071,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1534,Z2399,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),(R u106 Z1736 106),(R Z2642 u123 123)⟩,⟨⟨Z555,Z3944,Z555,Z555⟩,(R Z1293 u154 154),(R u7 Z1967 7),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z729 71),(R Z4016 u90 90),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2240,(R u57 Z2921 57)⟩,⟨⟨Z933,(R Z4090 u100 100),Z933,Z933⟩,Z1560,(R (R Z2456 u64 64) u176 176),Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3207 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z4096,Z945,Z945⟩,Z1565,Z2488⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1749,Z2649⟩,⟨⟨Z569,Z3949,Z569,Z569⟩,Z1328,(R u71 Z1988 71),Z2796⟩,⟨⟨Z746,Z4022,Z746,Z746⟩,Z1455,(R u106 Z2253 106),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4125,Z979,Z979⟩,Z1585,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z408 65),Z3866,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),Z1803,(R u120 Z2684 120)⟩,⟨⟨Z612,Z3967,Z612,Z612⟩,Z1365,(R u120 Z2040 120),(R u120 Z2838 120)⟩,⟨⟨(R Z814 u145 145),(R Z4040 u112 112),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,Z2332,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,(R Z4144 u112 112),Z1013,Z1013⟩,Z1625,Z2577⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,Z1194,Z1884,Z2738⟩,⟨⟨(R u70 Z661 70),Z3985,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R (R u106 Z2169 106) u122 122),(R u120 Z2891 120)⟩,⟨⟨Z858,(R Z4058 u90 90),Z858,Z858⟩,Z1510,Z2384,Z3097⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R Z2620 u179 179)⟩,⟨⟨Z519,Z3930,Z519,Z519⟩,(R u121 Z1255 121),(R u70 Z1940 70),Z2771⟩,⟨⟨(R u7 Z703 7),Z4003,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R (R Z2219 u105 105) u123 123),(R u120 Z2908 120)⟩,⟨⟨Z907,Z4077,Z907,Z907⟩,Z1539,Z2422,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3232 u64 64) u191 191),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z4101,Z950,Z950⟩,Z1570,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),Z1763,Z2656⟩,⟨⟨Z576,Z3953,Z576,Z576⟩,(R Z1346 u155 155),(R u71 Z1997 71),Z2817⟩,⟨⟨Z760,Z4026,Z760,Z760⟩,Z1460,Z2276,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z3292 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4130,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),Z2553⟩,⟨⟨Z424,Z3898,Z424,Z424⟩,(R u71 Z1153 71),(R Z1820 u164 164),(R Z2697 u100 100)⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R Z1373 u123 123),(R u57 Z2080 57),Z2843⟩,⟨⟨(R u65 Z828 65),Z4045,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,Z2345,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2586⟩,⟨⟨Z495,(R Z3916 u100 100),Z495,Z495⟩,(R u120 Z1202 120),Z1892,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3989,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2188,(R u120 Z2895 120)⟩,⟨⟨Z872,Z4063,Z872,Z872⟩,Z1522,Z2388,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3425,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),Z1696,Z2626⟩,⟨⟨Z525,Z3936,Z525,Z525⟩,(R u121 Z1261 121),(R u70 Z1947 70),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z714 71),Z4009,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2223,(R u57 Z2914 57)⟩,⟨⟨Z919,(R Z4082 u112 112),Z919,Z919⟩,Z1544,(R Z2429 u112 112),(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3236 u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z965,(R Z4106 u100 100),Z965,Z965⟩,Z1575,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z376 1),Z3746,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),Z1789,Z2663⟩,⟨⟨Z580,Z3959,Z580,Z580⟩,Z1350,(R u71 Z2003 71),Z2823⟩,⟨⟨(R Z787 u112 112),Z4031,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1468,Z2317,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z3299 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,Z4134,Z997,Z997⟩,Z1615,(R Z2564 u178 178)⟩,⟨⟨Z448,Z3903,Z448,Z448⟩,Z1163,(R Z1825 u164 164),Z2716⟩,⟨⟨(R Z628 u69 69),Z3977,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,(R u106 Z2156 106),Z2847⟩,⟨⟨(R u65 Z835 65),(R Z4049 u90 90),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,(R u106 Z2362 106),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4153,Z1035,Z1035⟩,Z1638,(R Z2592 u122 122)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,Z1216,(R Z1902 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3995,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R Z2194 u171 171),(R u120 Z2899 120)⟩,⟨⟨(R Z892 u90 90),Z4068,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1530 u90 90),Z2393,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),(R u106 Z1724 106),Z2636⟩,⟨⟨(R Z551 u140 140),Z3941,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1290 u154 154),Z1952,Z2786⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u90 90),Z2231,(R u57 Z2918 57)⟩,⟨⟨Z928,Z4087,Z928,Z928⟩,Z1552,(R Z2433 u112 112),(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z975 u148 148),(R Z4111 u100 100),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1581,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z396 65),Z3820,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1132 u151 151),(R Z1797 u100 100),Z2677⟩,⟨⟨(R Z602 u5 5),(R Z3963 u112 112),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1356,Z2016,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z795 1),Z4035,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z161,(R u120 Z3308 120),Z161,Z161⟩,⟨Z1001,Z4139,Z1001,Z1001⟩,Z1621,Z2568⟩,⟨⟨(R Z468 u90 90),(R Z3907 u90 90),(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1187 u56 56),Z1869,Z2730⟩,⟨⟨(R u6 Z642 6),Z3981,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u106 (R Z2165 u105 105) 106),(R u120 Z2886 120)⟩,⟨⟨Z847,(R Z4054 u90 90),Z847,Z847⟩,Z1496,(R u106 Z2374 106),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4159,Z1043,Z1043⟩,(R u65 Z1670 65),(R Z2615 u179 179)⟩,⟨⟨Z510,Z3926,Z510,Z510⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2760⟩,⟨⟨(R u7 Z694 7),(R Z3999 u112 112),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,Z2203,(R u120 Z2903 120)⟩,⟨⟨Z898,Z4072,Z898,Z898⟩,Z1535,Z2401,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z315,Z3505,Z315,Z315⟩,(R u70 Z1095 70),(R Z1742 u100 100),(R Z2644 u123 123)⟩,⟨⟨Z556,Z3945,Z556,Z556⟩,(R Z1294 u154 154),(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z730 71),Z4017,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1450 u157 157),Z2241,(R u57 Z2922 57)⟩,⟨⟨Z935,Z4092,Z935,Z935⟩,Z1561,(R (R Z2458 u64 64) u176 176),Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268670 ok2268670)
