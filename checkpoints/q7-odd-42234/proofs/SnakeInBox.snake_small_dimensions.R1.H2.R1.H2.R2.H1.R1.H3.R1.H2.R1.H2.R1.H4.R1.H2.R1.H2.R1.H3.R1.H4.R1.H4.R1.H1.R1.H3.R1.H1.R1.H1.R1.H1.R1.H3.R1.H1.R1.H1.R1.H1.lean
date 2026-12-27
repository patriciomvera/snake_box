import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598770268) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 12482723845) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729795) (lf 17047715964) (lf 13624729795) (lf 13624729795)) (lf 123709890977997)) (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 16912449543) (lf 4228243499) (lf 4228243499)) (lf 1477224663142137864) (lf 141302345490593)) (node (node (lf 84023517438318590189256710) (lf 3506487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465954168998) (lf 14630469672) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (node (lf 139100905971869) (lf 117661166649416) (lf 139100905971869) (lf 139100905971869)) (lf 1540278906820018198) (lf 140203773485287))) (node (node (node (lf 1597603) (lf 17114718399) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 15435874309) (lf 22542605918217) (lf 22542605918217)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 663569) (lf 3277079) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 13422362641) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719541) (lf 123157382692916) (lf 106115288719541) (lf 106115288719541)) (lf 114912858317001) (lf 61030076604459)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 16107864148) (lf 140200686117047) (lf 140200686117047)) (lf 136904298930391) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 141304224555201) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 196615) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 10403111059) (lf 3391779) (lf 10403111059) (lf 10403111059)) (node (lf 33538661834789) (lf 1966097) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051498) (lf 126456051843126) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933395) (lf 13429720636300764741676)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 128657491050586) (lf 106115691389105) (lf 106115691389105)) (lf 52232909840411) (lf 811059))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 14362001415) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 117110136283283) (lf 3260715) (lf 117110136283283) (lf 117110136283283)) (node (lf 103366241058964) (lf 14630469656) (lf 103366241058964) (lf 103366241058964)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3539287) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810909) (lf 136351925076026) (lf 68723570810909) (lf 68723570810909)) (lf 1531274456545656852) (lf 9298240007368015970476)) (node (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9445602264933595480224) (lf 138553766936676) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 53332555816989) (lf 136904768684216)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 13422362629) (lf 56628540203047) (lf 56628540203047)) (lf 55530236715075) (lf 139103053766869)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 196625) (lf 7449600047) (lf 7449600047)) (lf 119311039013063) (lf 141302345474257)) (node (node (lf 118209782145171) (lf 3440955) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465886920854) (lf 15704342568) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 1117024664621465828)) (node (node (lf 86441664369572614550798358) (lf 3506533) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401632412) (lf 126457259802696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610110881943) (lf 140203773452463))) (node (node (node (lf 172037) (lf 141304359002361) (lf 172037) (lf 172037)) (node (lf 10920724715757726105608) (lf 1966085) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 1712273) (lf 3473689) (lf 1712273) (lf 1712273)) (node (lf 864788446912544912) (lf 14362001425) (lf 864788446912544912) (lf 864788446912544912)) (lf 12175328519692063703115) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565532897460) (lf 16107601972) (lf 105565532897460) (lf 105565532897460)) (lf 132506252353743) (lf 13355929156955920744490)) (node (node (lf 10625756950164884652048) (lf 3285391) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 119861129461846) (lf 140200551866551) (lf 140200551866551)) (lf 136903762026697) (lf 132507057856689))) (node (node (node (lf 40134926082057) (lf 141303419248833) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 12080021511) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363464596172608782372) (lf 16912449553) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 129757943210180)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (node (lf 11584834533905444192282) (lf 138550679928886) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586627) (lf 132507057873101)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 17047437402) (lf 141300197744817) (lf 141300197744817)) (lf 12765570287955624935450) (lf 3080313))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 15033171975) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 1585320401457348640)) (node (node (lf 954862087519248516) (lf 3260721) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339772698647) (lf 15704342552) (lf 31339772698647) (lf 31339772698647)) (lf 1695823) (lf 130857454854342)) (node (node (lf 14832378013) (lf 3490139) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187757) (lf 14228652116) (lf 106115557187757) (lf 106115557187757)) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 99517413499043) (lf 139269) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (lf 68725718605901) (lf 2072811)))) (node (node (node (node (lf 1204357) (lf 16980484317) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 14362001413) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 123709890928797)) (node (node (lf 1433759) (lf 3391763) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 12080021521) (lf 16040468655) (lf 16040468655)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136309) (lf 2080808) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 1925227)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148511) (lf 138551887888456) (lf 34638576148511) (lf 34638576148511)) (lf 122060287959190) (lf 9372026984762365821102))) (node (node (node (lf 1220741) (lf 141304358904033) (lf 1220741) (lf 1220741)) (node (lf 58826892337187) (lf 16912449541) (lf 58826892337187) (lf 58826892337187)) (lf 7822338331541218279556) (lf 53332690001951)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 3557187619) (lf 15033171985) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 1941613)) (node (node (lf 123708011454621) (lf 3359091) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751548590) (lf 128657222615126) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1117012018962530504) (lf 132506789224625))) (node (node (node (lf 237585) (lf 9482770506746634698944) (lf 237585) (lf 237585)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 140202699579551)) (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608667668) (lf 327704) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995625029) (lf 130307900350637)) (node (node (lf 24741763391523) (lf 3375485) (lf 24741763391523) (lf 24741763391523)) (node (lf 141300197728441) (lf 16107962464) (lf 141300197728441) (lf 141300197728441)) (lf 14832853195) (lf 25233924152))) (node (node (node (lf 253969) (lf 3547567) (lf 253969) (lf 253969)) (node (lf 15906349229) (lf 15435874311) (lf 15906349229) (lf 15906349229)) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437260579666835947558) (lf 2080792) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 15302393956) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 810742502000967812) (lf 196613) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033746499) (lf 136355146301546) (lf 5033746499) (lf 5033746499)) (lf 53332555767837) (lf 2089179)))) (node (node (node (node (lf 1335431) (lf 17249067247) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 15033171973) (lf 819750800901554310) (lf 819750800901554310)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 12482723857) (lf 12819226791) (lf 12819226791)) (lf 8560262138234951729288) (lf 6913040483)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 59930565173323)) (node (node (lf 12819095703) (lf 3359083) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 123159530176596) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509781) (lf 132507192107217))) (node (node (node (lf 73735) (lf 141304224751841) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 139271) (lf 58827831861283) (lf 58827831861283)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 3691405331) (lf 15435874321) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3260747) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064487979) (lf 117659958689846) (lf 33539064487979) (lf 33539064487979)) (lf 8855446076609772716176) (lf 68726792478797)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 17047404630) (lf 106115691421881) (lf 106115691421881)) (lf 52233044189267) (lf 9445818464107209818288))) (node (node (node (lf 368645) (lf 3195139) (lf 368645) (lf 368645)) (node (lf 7315267629) (lf 13422362631) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 9371954918371161129118)) (node (node (lf 83418980732527781374738436) (lf 3457321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 1572888) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 1612349146651181094)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771588) (lf 139104396091597)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695665) (lf 126459138850916) (lf 141300197695665) (lf 141300197695665)) (lf 1810525) (lf 136904835801273))) (node (node (node (lf 385031) (lf 3178765) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 1966087) (lf 3288719399) (lf 3288719399)) (lf 12101424440460528091144) (lf 123710025179345)) (node (node (lf 30238650327059) (lf 3359031) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015777091751) (lf 1572904) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3490145) (lf 4228128799) (lf 4228128799)) (node (lf 139101174472885) (lf 16644571256) (lf 139101174472885) (lf 139101174472885)) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 25841275035683) (lf 12080021509) (lf 25841275035683) (lf 25841275035683)) (node (lf 6644392003) (lf 16913399932) (lf 6644392003) (lf 6644392003)) (lf 68725718556701) (lf 1794235))))) (node (node (node (node (node (lf 286725) (lf 208915598770236) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 12483338298) (lf 56628540153895) (lf 56628540153895)) (lf 111063963566275) (lf 139103322218715)) (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468971) (lf 16912539772) (lf 7449468971) (lf 7449468971)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 84023517546408279781031942) (lf 3522871) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465954168982) (lf 15033172008) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (node (lf 7084401006900703232156) (lf 119860189937736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1540282755446259734) (lf 131407411994831))) (node (node (node (lf 873787397950718084) (lf 17114587327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 15436128358) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3375385) (lf 1187977) (lf 1187977)) (node (lf 1369121227842879504) (lf 13422960712) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979639883) (lf 6913024067)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297269) (lf 125356405981236) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595533) (lf 13355938164705535475786)) (node (node (lf 53328528793625) (lf 3342701) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117039) (lf 136353669906516) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043081) (lf 132507191877809))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 1105944) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3457315) (lf 84672462880915) (lf 84672462880915)) (node (lf 33538661834773) (lf 1966225) (lf 33538661834773) (lf 33538661834773)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455804051482) (lf 128655075131446) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107619411) (lf 13429788191944845393964)) (node (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389089) (lf 16107913306) (lf 106115691389089) (lf 106115691389089)) (lf 50033349713947) (lf 679987))) (node (node (node (lf 1286277) (lf 3285391) (lf 1286277) (lf 1286277)) (node (lf 12684992683) (lf 14362402902) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163456660) (lf 15033171992) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3359067) (lf 14832345243) (lf 14832345243)) (node (lf 11658617006051033448476) (lf 138550948364346) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510599237829) (lf 9298226494919463764140)) (node (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933327044768) (lf 17047519332) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 51133398294605) (lf 1153058409375531192)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 13422862408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1187864) (lf 11879702699) (lf 11879702699)) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 118209782210711) (lf 3277117) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 1966120) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 1080992019110461640)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (node (lf 9298010295745849426076) (lf 128656283091016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441649815) (lf 9372026984762366017742))) (node (node (node (lf 303109) (lf 141304358969585) (lf 303109) (lf 303109)) (node (lf 10920724719606218145800) (lf 1966213) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 1204243) (lf 3490073) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 14362484822) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 113813212455107) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (node (lf 136351858475188) (lf 136351522422836) (lf 136351858475188) (lf 136351858475188)) (lf 123709085556937) (lf 16040960235)) (node (node (lf 106113677910173) (lf 3309935) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200551833775) (lf 123159664394326) (lf 140200551833775) (lf 140200551833775)) (lf 136904298930377) (lf 141303419347153))) (node (node (node (lf 79790579942186610048679940) (lf 9482770506747171700960) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578930204834) (lf 12080701492) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172608782356) (lf 16912621692) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 12819341499) (lf 17047142454) (lf 12819341499) (lf 12819341499)) (lf 6107586579) (lf 132507057873069)) (node (node (lf 11476983971) (lf 3539321) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 125359358771296) (lf 141300197744801) (lf 141300197744801)) (lf 12765561280206010400794) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 15033491552) (lf 15906250925) (lf 15906250925)) (lf 8486466154191170060422) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1966104) (lf 34638307680279) (lf 34638307680279)) (lf 5436465227) (lf 130857454854310)) (node (node (lf 12684861589) (lf 3195229) (lf 12684861589) (lf 12684861589)) (node (lf 106115557187741) (lf 14362869846) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315076) (lf 1648378493627121710)) (node (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 138553901154406) (lf 5033730115) (lf 5033730115)) (lf 68725718605853) (lf 2072795)))) (node (node (node (node (lf 1335429) (lf 16980484285) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 14362386518) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 139103322218701)) (node (node (lf 1695903) (lf 3490067) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 12080783412) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 963870386419851398) (lf 3547567) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (node (lf 1432179320012783646) (lf 17047289928) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 118761685827734) (lf 9372022478413690945710))) (node (node (node (lf 1351813) (lf 141304358904001) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 16912523388) (lf 58827831877675) (lf 58827831877675)) (lf 8412634141899923931268) (lf 52232909938767)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 15033573472) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638710399027) (lf 12886392886) (lf 34638710399027) (lf 34638710399027)) (lf 8265082710607389065360) (lf 68726792478821)) (node (node (lf 864779649745649808) (lf 3391859) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588751548574) (lf 16107880534) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1117015867454570696) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 9482761497348356702400) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 12483354682) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 9371954918371161194702)) (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 12080021528) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1892455)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (lf 51132995624981) (lf 139104396091621)) (node (node (lf 29139809902627) (lf 3391869) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557105825) (lf 136354475212896) (lf 106115557105825) (lf 106115557105825)) (lf 14832853147) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 15436144742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 40136939708425) (lf 123710025212113)) (node (node (lf 30238650343447) (lf 3473717) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579666835947542) (lf 12080021544) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 130857387475110)) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 15436611686) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 1026915284114751620) (lf 1089560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5570617411) (lf 138554169589866) (lf 5570617411) (lf 5570617411)) (lf 68725987057741) (lf 2089147)))) (node (node (node (node (lf 1597575) (lf 17249067231) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 15033475168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926681115943859833552900) (lf 9298167940976811344076)) (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 12483436602) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769480) (lf 7181475939)) (node (node (lf 31338296188951) (lf 3195205) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 59930565173291)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117051) (lf 125358553464916) (lf 140200686117051) (lf 140200686117051)) (lf 119311441764553) (lf 132507192107185))) (node (node (node (lf 188423) (lf 141304224751809) (lf 188423) (lf 188423)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 140202833862875)) (node (node (lf 82814444134824463330082835) (lf 3211553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959840803) (lf 15436226662) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 1603336999258325028)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 33539064487963) (lf 119858981978166) (lf 33539064487963) (lf 33539064487963)) (lf 5839167571) (lf 68726792478765)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 123159932829786) (lf 106115691421873) (lf 106115691421873)) (lf 51133398278219) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 13422878792) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 9371954918370892693662)) (node (node (lf 83418980840616371454885892) (lf 3506473) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103366442524836) (lf 13422362648) (lf 103366442524836) (lf 103366442524836)) (lf 14027432133) (lf 1612345298024710182)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860077) (lf 126456320278586) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545771540) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 3506557) (lf 55528357437477) (lf 55528357437477)) (node (lf 7121298999747529801888) (lf 128658162139236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 53332555817045) (lf 140754200363224))) (node (node (node (lf 647175) (lf 3195149) (lf 647175) (lf 647175)) (node (lf 4228259887) (lf 1966215) (lf 4228259887) (lf 4228259887)) (lf 12101424440460528091144) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 3408183) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 13422362664) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (node (lf 139101174472877) (lf 16913006716) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446358086) (lf 132507192058031)) (node (node (lf 30239321546787) (lf 12080685108) (lf 30239321546787) (lf 30239321546787)) (node (lf 97322144410151951708749891) (lf 2081008) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 105180088500219139439820828) (lf 1144052859522465978))))) (node (node (node (node (node (lf 548869) (lf 208915598639164) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 1572869) (lf 30239724199971) (lf 30239724199971)) (lf 1613893) (lf 123709890977949)) (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 2080775) (lf 4228243495) (lf 4228243495)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 100615985488019) (lf 3359035) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167352037526) (lf 15301640232) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (node (lf 9298023808194401697964) (lf 123158724870216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617996332616565440534) (lf 140203773485231))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 15704342533) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3408153) (lf 1319057) (lf 1319057)) (node (lf 132504104607919) (lf 14227767313) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 6913024035)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 126455917625396) (lf 136902151184567) (lf 136902151184567)) (lf 123709085573321) (lf 13355938164705535475754)) (node (node (lf 53328528777241) (lf 3162479) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117023) (lf 138552693194836) (lf 140200686117023) (lf 140200686117023)) (lf 123709622493385) (lf 141303419347177))) (node (node (node (lf 1368199) (lf 141303956250817) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 327687) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 1220629) (lf 3522851) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 16643981329) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3244369) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584834534455803985946) (lf 16107618358) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839151171) (lf 132507057873125)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 141300197744825) (lf 136354072559706) (lf 141300197744825) (lf 141300197744825)) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 1417349) (lf 3326211) (lf 1417349) (lf 1417349)) (node (lf 15906218155) (lf 14630469639) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 1585320401457348688)) (node (node (lf 810733704834072708) (lf 3178801) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 15301640216) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (node (lf 11658900734477227884572) (lf 17047175226) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 121510599237781) (lf 1957999)) (node (node (lf 88255274414894044026257412) (lf 1089543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602263833815416992) (lf 128658296356966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68725718605909) (lf 1153058409375531192)))) (node (node (node (node (lf 548899) (lf 17249050861) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 14227767301) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 327697) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 819742003734659206) (lf 3277119) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 16643981352) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 1117020816129425608)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 16107765832) (lf 1564735) (lf 1564735)) (lf 122609976533143) (lf 9372026984762366017710))) (node (node (node (lf 565253) (lf 141304358969569) (lf 565253) (lf 565253)) (node (lf 10920724719606218129416) (lf 16643981317) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 1543675923) (lf 3522841) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 14630469649) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136352328261814) (lf 138550545711156) (lf 136352328261814) (lf 136352328261814)) (lf 132505178579145) (lf 15906726059)) (node (node (lf 123705863954589) (lf 3342703) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833759) (lf 125358687682646) (lf 140200551833759) (lf 140200551833759)) (lf 1008925627905638600) (lf 132507057660081))) (node (node (node (lf 79791760533807327459983364) (lf 9482770506747171700928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944579064422562) (lf 12214255623) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 46732801122323) (lf 3227943) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363446580124630417428) (lf 2080785) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 127558718357668)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 12819325099) (lf 12886425658) (lf 12819325099) (lf 12819325099)) (lf 102157552558725185994768402) (lf 139104127639781)) (node (node (lf 93469629776035) (lf 3187075) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557171377) (lf 126458870415456) (lf 106115557171377) (lf 106115557171377)) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 15301640199) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 1585320401457250336)) (node (node (lf 17044108140563) (lf 3375413) (lf 17044108140563) (lf 17044108140563)) (node (lf 30239992635415) (lf 16643981336) (lf 30239992635415) (lf 30239992635415)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472891) (lf 14631305306) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315028) (lf 1648378493358686254)) (node (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 17047535718) (lf 5570601027) (lf 5570601027)) (lf 53332555767885) (lf 2072763)))) (node (node (node (node (lf 1597573) (lf 16980353213) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 14630469637) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 139103322218653)) (node (node (lf 1695919) (lf 3178773) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 12214255633) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 18143619768341) (lf 3457347) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524279136297) (lf 102266661453876) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 61030211084363)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 117661971955796) (lf 106115691405495) (lf 106115691405495)) (lf 999917878962077846) (lf 132507192107241))) (node (node (node (lf 1613957) (lf 141304358772929) (lf 1613957) (lf 1613957)) (node (lf 58827026554915) (lf 2080773) (lf 58827026554915) (lf 58827026554915)) (lf 8412670170696942895236) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 15301640209) (lf 3959873587) (lf 3959873587)) (lf 129206509461699) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3539273) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638710399019) (lf 109963377180726) (lf 34638710399019) (lf 34638710399019)) (lf 8855378520966094717072) (lf 59930565189709)) (node (node (lf 1008894837821505680) (lf 3424627) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371810785588751483038) (lf 136353804124246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1117015867454554312) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 3288703013) (lf 1572871) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 8265145767599913156766)) (node (node (lf 46732801187861) (lf 3408169) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 12214255640) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504365) (lf 119859250413626) (lf 33539064504365) (lf 33539064504365)) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 55528088969251) (lf 3416479) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197728433) (lf 138553498501216) (lf 141300197728433) (lf 141300197728433)) (lf 14967070875) (lf 141303956185273))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 15704342535) (lf 1433647) (lf 1433647)) (lf 44535120453641) (lf 141302345490653)) (node (node (lf 47830836387863) (lf 3506485) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437233557518980268054) (lf 12214255656) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3408225) (lf 2214846491) (lf 2214846491)) (node (lf 106115557138605) (lf 15705047146) (lf 106115557138605) (lf 106115557138605)) (lf 1761367) (lf 132507192090799)) (node (node (lf 1026919682161262724) (lf 327685) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6644359235) (lf 17047568490) (lf 6644359235) (lf 6644359235)) (lf 68725987057693) (lf 1925339)))) (node (node (node (node (lf 1335443) (lf 17249067199) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 15301640197) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 1572881) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 10330428900450345598996) (lf 3227973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (lf 12396576851988690042896) (lf 59930564976683)) (node (node (lf 14966841503) (lf 3457387) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 126458065109076) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043093) (lf 141303419363561))) (node (node (node (lf 319495) (lf 141304224686305) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 1105937) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 15704342545) (lf 3959840787) (lf 3959840787)) (lf 1053962173263995074) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3359055) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064422427) (lf 123157516910646) (lf 33539064422427) (lf 33539064422427)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (node (lf 106115691421857) (lf 125358956118106) (lf 106115691421857) (lf 106115691421857)) (lf 51133398278171) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 9371950412022486253726)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366442524820) (lf 14227767320) (lf 103366442524820) (lf 103366442524820)) (lf 14832771277) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3473751) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 128655343566906) (lf 68723570860061) (lf 68723570860061)) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 3539325) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602264933595545776) (lf 16107995236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332555817037) (lf 140754200363192))) (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 16643981319) (lf 7449485359) (lf 7449485359)) (lf 1477220814650114056) (lf 141302345490641)) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 14227767336) (lf 101717107859607) (lf 101717107859607)) (lf 100949364644900102929465414) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3195235) (lf 2080595991) (lf 2080595991)) (node (lf 139101174472861) (lf 2080960) (lf 139101174472861) (lf 139101174472861)) (lf 12617996332616565440534) (lf 140203907735759)) (node (node (lf 56627600613411) (lf 12214255621) (lf 56627600613411) (lf 56627600613411)) (node (lf 13356277955) (lf 138555109113976) (lf 13356277955) (lf 13356277955)) (lf 105181121531399715726917660) (lf 2072701))))) (node (node (node (node (node (lf 286727) (lf 1711436585126035516) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 1572997) (lf 56628540137507) (lf 56628540137507)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 2080903) (lf 7449468967) (lf 7449468967)) (lf 128106595147973) (lf 123709890961569)) (node (node (lf 118208171532435) (lf 3391803) (lf 118208171532435) (lf 118208171532435)) (node (lf 855785096552431766) (lf 15435874344) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (node (lf 9298023808194401697948) (lf 125357748158536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 73733) (lf 1153061708313116862) (lf 73733) (lf 73733)) (node (lf 10920688686960707141640) (lf 15704563818) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182403) (lf 1826911)) (node (node (lf 1450129) (lf 3424537) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 14228267092) (lf 132504104607917) (lf 132504104607917)) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3260743) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184565) (lf 128654940913716) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595529) (lf 13355938164705535279146)) (node (node (lf 10625473221738958618640) (lf 3244399) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911309471) (lf 17047388244) (lf 105015911309471) (lf 105015911309471)) (lf 136904298930389) (lf 132507057856721))) (node (node (node (lf 1630343) (lf 141303956119745) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 1105960) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 15944596496403) (lf 3178789) (lf 15944596496403) (lf 15944596496403)) (node (lf 93089501971846011145191444) (lf 16644186232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11584825526706189451290) (lf 136351656640566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5839151123) (lf 139104396091627)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 138553095848026) (lf 106115691323553) (lf 106115691323553)) (lf 12765570287955625000986) (lf 2039929))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 11879686309) (lf 14630838362) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 12986944728738600452128)) (node (node (lf 954848892909928580) (lf 3211569) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930775) (lf 15435874328) (lf 34638441930775) (lf 34638441930775)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187765) (lf 13423345736) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 88255274414894044227608580) (lf 1106053) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 16108011622) (lf 1597507) (lf 1597507)) (lf 51133398294557) (lf 2089213)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 14228168788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734412161093) (lf 139103322218709)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1187880) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 963857191810515078) (lf 3309887) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813337) (lf 16912449576) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 1117024664621465800)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 136352864600136) (lf 34638576148527) (lf 34638576148527)) (lf 122060287959238) (lf 8855513644349823500462))) (node (node (node (lf 1122437) (lf 141304358969537) (lf 1122437) (lf 1122437)) (node (lf 32438613270563) (lf 16644087928) (lf 32438613270563) (lf 32438613270563)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 14630920282) (lf 3959857203) (lf 3959857203)) (lf 129206509478091) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136352328261812) (lf 17047126068) (lf 136352328261812) (lf 136352328261812)) (lf 132506252353741) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 3482023) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084410014100092207262) (lf 126458199326806) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1117015867454570708) (lf 141303419314385))) (node (node (node (lf 79174032212100) (lf 9482770506747171569856) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 12214919222) (lf 1417261) (lf 1417261)) (lf 98531217821732469624815622) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3260711) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 2080913) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 129757741613220)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 12819325083) (lf 109963645616186) (lf 12819325083) (lf 12819325083)) (lf 1744981) (lf 130307900350669)) (node (node (lf 1351717) (lf 3219847) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 128657893703776) (lf 106115557171361) (lf 106115557171361)) (lf 14967087323) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3514795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218149) (lf 15301927012) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 1585320401323032608)) (node (node (lf 30238247673875) (lf 3391797) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307581975) (lf 16912449560) (lf 34638307581975) (lf 34638307581975)) (lf 7449747535) (lf 127558852591782)) (node (node (lf 14832607389) (lf 3342685) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665325) (lf 15033958496) (lf 103916399665325) (lf 103916399665325)) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644342851) (lf 16108044394) (lf 6644342851) (lf 6644342851)) (lf 68725987057749) (lf 2089195)))) (node (node (node (node (lf 1204359) (lf 1153060608667254972) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 14630821978) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 12215001142) (lf 16040452267) (lf 16040452267)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 13745439023113) (lf 3490115) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 12886376500) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412365) (lf 61030211084331)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 119860995244116) (lf 106115691405487) (lf 106115691405487)) (lf 122060220711062) (lf 141303419363565))) (node (node (node (lf 1105927) (lf 141304224751857) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 2080901) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 3422740499) (lf 3440927) (lf 3422740499) (lf 3422740499)) (node (lf 3691405347) (lf 15302008932) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 1603340847750594628)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638710399003) (lf 116560447045686) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906966672) (lf 59930565189677)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (node (lf 9371806279240076607646) (lf 138552827412566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1794139) (lf 8892402629997261095088))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (node (lf 4094042157) (lf 1572999) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 9371954918371161194654)) (node (node (lf 83417800140907063963435012) (lf 3424553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 12482723864) (lf 101716973625493) (lf 101716973625493)) (lf 14832738507) (lf 1612349146651181126)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 123157785346106) (lf 33539064504349) (lf 33539064504349)) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 17047486560) (lf 106115288670369) (lf 106115288670369)) (lf 999920078253801626) (lf 141303956054201))) (node (node (node (lf 253959) (lf 3227913) (lf 253959) (lf 253959)) (node (lf 3288719403) (lf 15704580202) (lf 3288719403) (lf 3288719403)) (lf 1477224663142154308) (lf 123710025212065)) (node (node (lf 47832447000599) (lf 3522869) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579666835849238) (lf 12482723880) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3440993) (lf 2214846487) (lf 2214846487)) (node (lf 106115557138589) (lf 1966272) (lf 106115557138589) (lf 106115557138589)) (lf 47834326425623) (lf 140203907735783)) (node (node (lf 1368103) (lf 1089576) (lf 1368103) (lf 1368103)) (node (lf 5570650179) (lf 16644964472) (lf 5570650179) (lf 5570650179)) (lf 68725718556749) (lf 1925307)))) (node (node (node (node (lf 1597587) (lf 17114718431) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15301910628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 1573009) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 6778806307)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 119858847760436) (lf 66524279021593) (lf 66524279021593)) (lf 12396644407632502292496) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3506539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 128657088397396) (lf 106115691372703) (lf 106115691372703)) (lf 123709622509769) (lf 132507192074449))) (node (node (node (lf 581639) (lf 141304224686273) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 1187975) (lf 96218878664867) (lf 96218878664867)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3359011) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 15704662122) (lf 1482805) (lf 1482805)) (lf 1053962173398212802) (lf 1603340847750348836)) (node (node (lf 120407194820755) (lf 3457359) (lf 120407194820755) (lf 120407194820755)) (node (lf 32439015923739) (lf 125356540198966) (lf 32439015923739) (lf 32439015923739)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744829) (lf 126458467762266) (lf 141300197744829) (lf 141300197744829)) (lf 51133398212635) (lf 811091))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 1843297)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 101167217803412) (lf 14362001432) (lf 101167217803412) (lf 101167217803412)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3490135) (lf 10537361557) (lf 10537361557)) (node (lf 68723570810925) (lf 16107651130) (lf 68723570810925) (lf 68723570810925)) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 136354743648356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68725987057755) (lf 140754200232120))) (node (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 16644104312) (lf 3154468903) (lf 3154468903)) (lf 1477224663142154248) (lf 123710025113761)) (node (node (lf 84022336846697872777953286) (lf 3473719) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 14362001448) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3342691) (lf 4228112411) (lf 4228112411)) (node (lf 139100905971885) (lf 116561655005256) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446358038) (lf 140203907735727)) (node (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624713411) (lf 17047683192) (lf 13624713411) (lf 13624713411)) (lf 123709890978005) (lf 68726792364093))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc3f04cd58056009c65dc8f910e632ea669c02b004e08a2668c82f199f0c9c3ee4ccd805a00ac01480270452234c46a887310d223e44c6894d05e21f043e186db0aba10ec506859d0b25332e2d187da924b24945024cc9805600a415682cd05e2304c4764cc790d2263a660c5a1198132fe001811b197d3316190830299871664660c6410b2132fe4fa8cbd8056009c040c0810451233e46788d89977234c1144cb98c9a165a65bccb1129924f649e88f891ef21c447b4003800627d265ac5a118d532ce63c82cc996321a4657c9c10f9932b63f38a3099570dec0374ca98aba329e4378952994b1574651c987135e2542650c2cd193f254c64ec97b11e9326e4ea894c993330b44794c978ea61b2a649c6d7191331744df4c81987e1f3a63fc5df100931a622186d693d31a6435d49279262233e4d789c6919b26f44664863864a1f72163cc810fb908ee1a0805990e62412001c00301ee27f407581f7140a28d41d08308800708ec0fb811b02fa03ac02b802b004e00044f0805913fa040c44d889d1142215c42d88631162233c493812d000628b463789f911d223bc43488d5058e08b2474c2af11c300ac01482cc8b2b0c943ef42c783ee31bc4fc82af089e322443982c7071a0c1c1928a04889f0a840d0835306b22814518832510760f92163c2a1034224141a08353140a0c9449283e4841f117464140038056009c001820118d208b4040cc7f11b10016216849c800728440fb802d0056009c002800313c22884107844f010209e45048451045a11f444388da80b3284411d81f7023605f417682ef040607fc51088e90b2a28b44708a0900b227a44f08c6705420684015802918ca24ac496887310d224144778c9306820b1c50089f9140a24941b3832707c9324e15081a1005600a41a98a05124a0f94640c327059a27e2639c6f70fb524964228a288b2b03ac0be811b03ee07fc1018a211422113c504859510bf27a40168027000a2784041888910be24943e88451139211f4443c86f1265165608d8c80889f00b40158029110e11744e08c8310d228344a689830aba1efc35d8594847707dc13f844f1926080c11d433f8b521f6a11dc9fd02fa08ec19e833f023603ac6394c95889215ec27d86d69927113c0be827f04760cf419f81f7023603ac64989fd18e700ac0148027045a235446c886910da23bc4e38c72992707dc08d80f711d132461938c87908a1f7263ac45d0ddd23a65088a2113d200b40158027000a278411688d911b621b443789c71266221c5048c6508fa020c228888911bf26f4492488791c231c2227c17d04fe08ec19e833f03ee046c075805900ae27a4001800113c231d4097844f13fa321c508854311d2322443989571362322c041888710b6237c11e8c8f8d421f12646ca09088a11f2645c5430c6611242bd4c89805600a447689bf18e70b1c63989f898ef0c8463b48e993fa09fc0fb89e90006278410788e91199321e4fe827f03ee03ac4f4800113c215d4081889f11d3217c444808309d227ac4f18309146a0eb41d58096889f015c0be800104fe31d409781f7023603ac4f4802d0052009c00289e101ee080c5088a2111d228b422780831112217c49287d108a227044e3886910da2534498847d141211746418a0d190b14f42ae4c838b36164a227c0f71422080c510827f03ee046c2278a250fa2271c436893118ca282422e86f30f0228d2227c0f7040607dc08d80eb18d2215c490844e990331944988c7f90da31f64e387ce927b21cc378c9bf0f9d165650e86f90ddd113e2518a1114420a8400289e10fa226fc4e3887310da24f44988c651412113c22e8595146a1bc427e8a050a2a28a441986fd0eee1eea63dc8350b3e190434a45958c4e18ac2ca859f143131e63e78c3d987a23ba474ca11144208ec19e833f00b227a44f088e1141223a4633c08318ce2212474c02b00523194496886911de0b1c47489f898cf215c47282a298cb00b40138c6491d30a840d0805713d200b40138a0518ce23a443188bd035214643158481125e21ac4bb83270cca177c51a8a31105e31de1bc83e498eb09fc457885718d131ce6378c718fa228b2637c323060931b637d8c6b90861f6a634c8e518cd1bc651487650dfa1bc2633c05913d20a8a632c47d09da1202470c45d0dfe1bba11dc05900ae000c000812d047622d44d488e098c70abc1ac82c898c30ab41868203059a1b6c62fc8ed18bb277c4c64c5b88261aea62cc6990d71315e070856c98ab10bc2b382e106ee314e1ba806e98a314f43e24c4f8b3a1642626c937139a2462625c6cd0d96138c3ab806e98931b3436584e30861310e2878c42988f1e242878096988b25344c1855d0d7603140e782e09333277c4cc4c43853a025a620c9df11a530fe4c18c3d93aa270261dcae301a62c8261cc2f10db230de47f8993935e264a61ac20704123036606800e986703142ad4c31839e1b3a617c9c70d6e30b64368986985703dc1794c2988261562613c20305e130964ab88731295308e0f886ce982f003c0ef8c169843273c45d4c1f910e307602d887b90b621ea60dc855001d30660078c1780b621544e68878982b0bc44df8c1393be23e2608c45d0b1d303e2098b84981b020c42c89cf110d302e443808298132004603c86b13ad30164d889df137d300e599831515f1) (q (ReplayFast.packedGroup 6 0x351e05280a915562acc2d086949a8b017c03080a90ec61ef26a1c3191a8301240914d2f977216745d34d2d855a0abc5988d2b8fe62d2a691c5910912165a68ec18d03320f82686c37905b9342622d86e89a0f1ddc3744d018eee1eca67dc63f0d1933e637e86ea99c330fc3e44cdd93821f2266ac9af126132f63bc86e8996300ac01482ad196532b639886c898e328943998a1c98cb326c4e04c2183ee1baa504c42d0add25ae18587de92b707dc182495790e6263436d4933800627c2492c9c512b52416612857a91df277c4ab48d998ba2602163c8d91441000e0018a2d19aa0b1a46ccd3f14390b1e16380f7000628b407589fd140a28d43e683a1198a27e40158029004e27044e389c910d221b443788ef11b222ac168812306a6068418481f713ea088c150890507c1223e610896a90bf111436b42c781d6000c51682c710be27f4502831d196223bc4748a01072a0c244fa81f71979217e0018a2d063a00ac01482ad059a23bc43489c1000631c2163c2c713fa281407589f91a023312227c89b139a22e2163c0eb000628b40798925146a32b418b8a110052009c69581230342113c50c87cf19862834320802d0052009c4e089c710d221b44a6893112660b1a227c3170f9a27044e3886910da25344478a0d089e2844510820f141227d44988c65197a07fc42f49338b3e158450485d90b2e1a4c21d851508f124965028a35120b20cc514488f805a00a466e486786ce0b6a227c31713ea080c65e42e78106219c44742c79986348a001c00305ce03ac16380f71a5a27f2175c3590685046e4c689df1255000e013802901d60b1c07b89fd000628141928d35140234bc091811b13f20c9469a8a01055e00ac0148027059a23b4477887310d2241446a8d0703ee27d4183822d071a113c1a1411b858e03dc4fe80eb124a0bac50283250fba009c0158cc518de0e740fb89f50452236c43789330235336e2a186290b8d0bae4fe859514090b1e50880eb058e2494173830b0fba281451486fb13ea338418989fc858f2844075892519f6167450685a1143228d4502802d005234342b0894d12a621a443788f5058e336c4fe42c785d61f7416383271a110bae46a802b004e0bac67c4d09855a27e267dc925005600a45028d250b2a27e44fe82ad1a120bbc67d46638cc61202684c59513fa342468e4d0d8bde176c6868a3091bb0ff423448d78eaa01ba438c87111b9216e4e288d680af329462d40038006015c42d8a2c9a7f00b401589e89a7b10b43644d3b8eaa1ef268fc7591a3d34e61d08cc48207301c478405780ae03dc4fe800301d6040c51a8a05074233c41734d37980e253a698c6990dad323622288a98d321b6a173c2e713f1046e08d89e3005a009c01286d3043600740e382db05be0ddc07385a91919040e0138029024622a443688d91a6227e408188a510d223bc0158a05064a34d4500833b059934d61ca83029a6300ac0138c6f03ee33e268ccd2111a9015e001805710b7216c66ac31f13e922c628787ba913b1174374485b8052009c68c42e7863227d2081c02b0052009c09182d11a36229202bca2d00ae05f400089e105ce0b94081889d10b622c4096800301d634c41858a0519aa28d2699c299012d34c60148027024634be452886911de23a44fc8d2d99e234045024d278df61f6a682c3230fbd0b9e00189fd140a341417382ef1a4d34ae4558d2990de27243e64d27805600a40138123115221b446c8cf89a4b0c9c3ef4d1b93aa23ba682c0030052009c68d8d0505d20bb409188a5115621a443788ef139231c417582c7805600a41634d23941a321450a86370b2134160018d05062627d2690c9d51305341601480270246228c43988f905e20ad46824d1f8eb601ba68ec02b004e1f7c19389f913ea0ab411482f11826234a68dc0030052009c51a882f145a0c5c68cc7cd0246345e4e48d1592f622aa689c7070fb53446214856a9a1f21ac4e148af939a22ba686c7eb1429342e2d085909a131f6c175c9f50406046e51086fb1451000e075811b000603dc50289fd034234041754d078056009c67c4d03884e33d6255840285d728144fe8cf505d628b267ac9fd140a33d46818d0594021fcc51a4d0394621f344e0886911de00ac6318cc513f133d66818cff13f233d401580291965340e41f8a289a030e8451a4cfb99f60b3267fc37906420f7a67dc02b004e33ec4774cfd805a00a46794cf5855e33d267dc86911aa33e611489f499ef10bc0374cf58fda2802679c53b0ab933c6191830299a721b446c4cc98f8a23b44ef89b0997f1d7c037400399920e3450880eb197e281400189fd05d70c941814003940a000c08d82eb19a628d266ec5ef0ac1334e0158029004e1fc450a89f519a633744fc4cd3905e334c19387df11aa16744348a0d129a3212677c1c9048d32fe65f8a2c99db2014675c9c119d327544e94ce78b42338e42387da9993284465f8a2d0006046c0758cc919c627f2672c59d0fc1338e66d8a3499c30c944f1802518de331414c821b003a071c16d82df06ee0efc0738cdf8b3a1f7a66ec2cd11de21a446a822899b7281466cc32519ab0e841814c85805a00a46424ccd8b3a1f6a664ccc913f227d46668a2119aa0bc43e087c3140a0c9c016802b0052009c11488d510d225344c1855d0d76283450e859d19af) (ReplayFast.packedGroup 6 0x17646f88a8b1be7034c6b6cd6d0f9d37c618e8a8a9bdb19d46f688150fda2a7c6f7c0a7014a021c0428c77076e0f8263bc0a7014a31da6f6cde500c2017431286370c4537ae4af897b120137a64ac89d51365379e29d8445082615ec61285589bcb0224042806100ba173c31187e70cb935c605380a506160c5c6b84905920a373a6f1c1dd13d137863808ac29bbf0c7c3e74ddd91de26fa6edc0c501a60b745494dd981ee15fa694cd2912bd36ce6d982ca9baf0d4c1644dd58c761a4a6e9c53b0ab137363b286d69b6723bc4764ce199c2316a6b7c0c5044235bc6de8dcd1b662b1a6e7c53b0ab536ce55f869b044236cc5598acb0d7226044c2887310d626344eb88010bde2a9c2d4859d15462aac6e78dd1958620ac5674dcf9586018402f86ad0ec62afc34d80a9014e35143dc86fb0eca217c55d4dcd957e1a6c6e5cce10d71371e61f86b8980b1f1460287ce9b8b08543794dc1842a1bba6dac69b0d7136ce2d08db3155535be55f873315962b0c6b7883f153d35be6da8731157e1ccc5658ac30fce02a40538089010e018402e89ef1ade1ee440b87930fd6159437e86fb0dc2187407385b10ce202f42cb4db993021ae26dac3531b7a088455f869b15961ccc6e189d710d6261435c4db38b56169c5518aa70a76104c65286bc8443088454f4da79a6e20224c1c7f3159d08864c18ac704420c9c54781dd152508864c18ac7044236963ee8da3908a2b0a110c983158e2a3c0ee8a930d5a029c052806100be1f4c1f283e306f21d8c1108d9f8df62b0a6cec2b505e508864c18ac70fa62a3c1108869131e2afc34d80a9014e02240438abb15861ee43b287930db20e841018a96980f301c4c24c4586460b6a4c1c22110d23372455c4450db5215619083e484432afc34d898313a62a3c0ee8a9310aa367c110835305aa2a7c1bc8acb0e661adc6e3880890df17642b8422195162a3c0ee8a93039e0b846d18ac71b6a2a3c6cf830b0f9e272443788ab137e21cc47c81dd1526031411080f71b71302620886b6929b102421e847c90f3151460d48578fe22b3a110c30b023e088454f8321152e0bdc1c68c09159d215655f894d13a62a3c0ed81d503ba2a4c6da8983154e36c434d853b039e28ec4f5809900ba27bc6e08acb151636946d982e1188a039c20680ab001e215442b887900b6179c6ce4da59b6236942ad840d1b4d36ce55f81cf129a260c4e98a8f03b607540ee8a931b6a37046d98aca9b832a9c6d8853b0d3628ec4f5809900ba27bc39986b7081a2a2c6d3855b0bf2016c43c885710aa003c05580e705c20d4c6e14db59556367c6d18a8f03aa076c0ee89d31306073c55f869b1b6a2a9c6e08acb0e6635e4551859f156617bc4004dc1839e260c4e98a8f03ba076c0ea8da31556367c6da8aa715162a4c4a68abf0d3601744f78dc1018a0b5407380ab1b8a2acc2cf8aa31af2104c3988da5158617646e4c83d102d37166d88a3b13d602646e2840d001e215442b887900b617c42ad853d1b3937166d285db1b39370654781cf03ba2a4c6d982e09b6b2a2c5558a8f158e2a4c6e08db5065936ee3f38aca9b6b1664559859b1546012455f869b1b8a0b842b385651b6a2b2c6dd86b715861cc441f88169b7710442048dba9b6b1a6c39988010d6e13342048db49b8f176420285709b8b0d4c1bc8acb1b871ccc4014dc195260c8454f4dbf84061b6a6ddc30b147627ac04c8571018a1f444e4886f1156048c6dd81a5183136f63f38ace9b770c2c08f80ef1b732a7c1908a969b6b0c2c51d89eb01321f4440089c90bb217d4437857100b622ac0628879023e215c42a8a9f001e0c840778a969b3f2a3c0ee8a9313a6073c55f8db515961ccc6cf88029b6f14fc2a08c189b6b2a3c0ee8a93039e0b6c6d9c379153d36c634d8735082a1ada6d2c69b0d6e15842ac87351b61368e4c18abf0d3636946d14db18a7e369a6d7c6fb106e1f726d6c1211b5723e44ef88a29b471adc39887331596368c5614da9818a0b7a6b7c0a9014e35ba6d3ca3b13d6026406580d11831369635a8a8f03ba2a4c4e981cf158636941938a9e9b4b1ab4030805f1b4a1d8c40982da9b4b0b6c1a98da310062b2a6d1c0a9014e022404388370f7a1ee43f386fb0f25368615a87c49b3f0d4c16d4d9d8fd62aba6cdc58108e6047a42cc9cf10b1307e60f80829b3310ec2c04d9781ee16026cac0f705e9364e40085df0fe22aba6c8c0a7014a0c446b88a9e9b1f033c1654cf381a633ca6c6c7b91585362e43c805a9b130c2c3e74d878eee2b0a6c2c31d0f99360e6b588049813029c05283e110662b0a4e1cc09138536061cd83e09aff14ec6bec0d30ab535ee18f8a8e9af3104c35b4d77953e21245614d75994a1ada60dc857183535ce222857a9ae3359c54b4d6d9ada27226b7c7310f7a2b0a6b6cca70ab535ae4eb8d6990d6270c3e64d6787420f8a6b2c0d30595358e2098d618d6e328c2ac4d5f846608e42e385c5024e04ac25284a11831357664c86b8926f273449b438787fe135421b4385870e01a41c24d5b838e0bf416f4d3b8a5e34ea655c37d1955356626f84db0d91355e3bd82130dd535560d886150d2132f62328cbc9aa713842184d5188c6353c37485970ef61de408580969a9f008423186e90dde1dec10c4d4d979616845d64d4b89c210da6a4c77b0f75))) (q (ReplayFast.packedGroup 6 0x8660228218886300d421840e9806203a210ec0450439087e022821e8437011410d4437806a10da219c035086510e601a843883e700cc0f941f5806607d20f8c03303e1395e26a8e569da339dc73a4387806a0e1a767c4650de5323e2d8868c936727544d98c8e8a0b1ed428287bc9d9b0c3c615499d935e2672249c45d0b3e124a765c9d30f993b266b58dc291e32714478499b93aa266a763c15d07bd3b1628086e893a7274c4e04ec38a862e52760c52f0d253afe3a4874b00dd221644280829d1b11147464ebd8c8a209a702c4451c093aee31388269d7311fc24083e908353ade2fa8eb586c22012759c289050e0bc2758c0cf06c20b2a757c15905953ab63e182f49103016c4b888809d57150c2bd4ea98f7e1ada753c5df172d3a9615680f7061e0bd46f585829d4706c41f04ea18d322e6a42cc859001d21ee02d887b11cd24764de891c9d3f09ec13c82f09d3b0314165491b9286273c48d4e9b88761ba274cc5df10013a5e07b8adc93a727544e988029d2b081c35286d89d2711542c74e8d9d1a1b5a748c4b508053a3e2a18b969d1b1efc2c04e8b909214c43dd4e8988561b222bcc57905e9235e3ab88d6924327344904e87842a0c22742c45b0ddd0ece0cc819d189d0ec61d98091076138ce4eb89770bea38cc4024e83874e310a740c3510fee0a5c1234e7f8c32185c0374e7d8c261854037438380d601b41c14e7b8f96322436d4e7985be0b6c0b580e69cef1fc43fc8b649ceb2f243f98b5498933124739c0350d9939c626f85329ac71a646b14d618a7a3582737c9d50a7a34ce4d987c498731a8461c495381a6254c2ad4c51808a34ca4a9c95318a225ec4dc4e6d806200d42b74e6b96da2da45b38e698a7a30a2733c5a31a25399615782ad1661398e2ce856c9cc3104c62886b7185a26da72fc4dd0f7139660ee8e591bc939760cc85969bd31a6434d8be49b4336846f48dd89cb734641144885939a221272ccc990591395e1ff84b891b31b5c46c86b69cab1f146f4857a9ca700c401a8570934b27344d24e518dfa2b0a727c2af059139362ac8ca30d75392e075858087530ea41844e4990561f6a723c733100139161a98808800b16a4002494f938a253a721cdd10fb526164e28984914f27144534e41905e1f7a71fc8451a4d38f64228d24925f27144974e3b8b36304271ccd7b151538de7188ace9c6b02a405387310f721ef43b786f5157e1ccc55b4c8d871a3232719c1530cd1240e48989029c631fc44084e2f8af61b5c714c99312b920466de864b102201740308e289c5b080c02482289263271c02489af126211f2715c6f70dd538a605480a50c4235dc34a40058e0a0012712c703158538362a18d72800b02a405180049b1b1f2463285589a8f1c0c69e4c778e021ef2435c43b0b1d2046557864b00ba01842ec8e0d0cbe1a144358aab1a8e16642cf8ac7154e188c5518a8b0a7a31dc7128ab71022363264ec953193a0b2a713c4050ab1204605480a7010e02243f387e910221e443c986f50f79363605480a710223632712c413196e1562435cacf1c1a21ac563806100ba169c712486b80ba0184567886b1c4b1f9c3114c938e061ef2177c2ef0db92226444808290d72b3c70686850bb216943078acb154602a40538ac3192621aa711c9c30f91388607b8e1f888a1602649c7650eee383c55d844519261f2270ecceb0f91386637a86c898ef0c5c18e8a9f152e31dc5494d719ae22a7a70ac3a1104d383602e80611b7a1882704c5430c5237624bcc97b12f136764158ac2901733ac4054c8d81d60bca325c64b158526362a18dd891f31cc43654873905e029c05283a1064a0f8a403c353100919d61ac88048c97383440d86751c1a192c55585d9100e2a7a435c7b90f921cc44e1486990d2274c40048259ad62002403cacb0152029c0528e15152e21ac47c83e307ca20941a987bb0f721cc440389d113a621cc434898d13821f2456386fb0e021c1c55d8ab7151e2a8c1018c8c91f3029c052830b064e2b1c5458e1901ee20143e68353137e0f84439838d073623e46ce8a9a90d72b2c05480a7014a017c02e8a931c3a20941cd87bb0f722a6c1c5873106b20f9440489d71c3221ac56389850fb238245474e1d814e029402f805d1c2f385c1f04e1b957e1dc43dc4e19861635aa70ac0a7014a017c02e83a11c2a0f8a70bc7f3071538561f087f306420e2a709c2b51c231fcc54d4e0f8eee1dc455d86a1157d19d6325867501120214304860f0ca931063e28229188226c2706c64b0cea0224042865b0bfe1972705c6991b7d192e3258ace9c1302a405387db0df61ee43808abb0e62379455b4e0799d225d2702c6a10dad373621d8dcc9bfb03146fe4e03823e03ac2c94e0190b625da6ffc0e105c1192e02e80610c82192c3f386209bfb10142b74de583ba316233ac06100ba379433a86410c96187233ac06100ba19d42e7861c9bf71bec3dd4df98e621ada6f6c5a30fc1261e06982cc90db080c36c46759bca2a9c2ec86710cea18dc557853d1bda2b1c3ed8df91bf62a4c6f08a8f15762adc34c81dd15861c1c551841318b6261c43689510abe034c5454cc784061f1436c8cc7136523f64e288fc9bf7349454f4991938a26426fccd9f0fb537de0ee82c91932316a6fac6f5158537b65538de50c6e2abc29e8ded1526) (q (ReplayFast.packedGroup 6 0x6c00b801912c511c618d82af0a76176c3e689c1137e272464d894911de25e42bd84710cc93c3620c800f123d11c61fa84ed0ab61564066847109923c32781c2af1291113e78187e7174a2d8c5e38bd5165a2edc5878be10c52113a781cf0316c93c4e2bd857f1e2205f44a4812d05622174459414b82ee02d40a5812c9e073c0c5974f118d321a7c7874f03974e3c0c5f14f0d883224644908c1b0d4a1132781cbc916223be45dc844f17ad24e63f48bce889f14f415785db127225644ba857b0afe199433484ed126605dc781830d0632113c2e38967129e3c34461444f82ee049c09581a7089e03fa781c0a109da00fc0ee853d1e221a7434f8f0d1296255448988f70b8e171472781270256130c7814f0d8d3e1a7434c803f0ab2373c20980cd1e193c4605081dd0a7a0abc46188c50f8a259c65388f70b8e17146e78e4f024e130c0698355190b069c43288bc9273176c29e82af193624fc4a48c850ab2373c2e385c50d321a7434f869b0826105406a80d3019a04a4787857b11de25cc332866909d6069c253893911793c3e01f84f11e1b113400789288bdb17b4785c4150ab13c263f38bb69e0f2c7c3148b1c9e0b2e645cb862917293c0e1aa8c189e03150c2bf4eff95f20c6c58b4efd8f9a3bee77d831506362c4a77dcaf306222bd277ccbd7177218a45e44ef7856a0bc277acbd30bbe2f12779c64f0ca2006a778c5030a1a126a777cceb1b853bb6071837705b93bae07b85829dd33ba457a831f15a93ba618b831515a13b9e5a18733167d3b9618f804904593b8e5eb85df17913b860c881b49dbf235c037842f0d9d3b7610986f29db71bf43744e7380ce018c3108e529c17011c02185929adf14342364d33979e177c5e04a8395062a1e5fa873317c52a0e5fa8a7717c529fe6b78ab694f737a439986b694ef1a6c35b4a7397de1ccc5ee4a6f806639ca535cbe316222fb47058b4a8caf00cc01882de8ca7195c049865294cf066c0874a639bd60bd252fc4290929296e20f849494af2f2c2ef8bbc94a72cfc50b8b12949f2b8407b8b3a949715bc0b6856a948f04241814a4392c6177c4db49ef803a27ba51fc06b028128f602380450de528ce4a486db0aef15dc17a49d58392275250bc1dd18c527be07089e785be0b7413681f293c716a437f87e093bf16a438287e093ab09840f849cf83b63162011ca2b0045273650989ce938b283c4e649bd940e27124ddc9ff137926e651989ba936f286c4dc49b5945e26da4d8ca37136926be51389b09353282c4d7497f93f626a24bec9f312fd25ee511897c92e3287c4bd496993ee25c24b2ca0312d1258e50b8964812f27bc04b495f93de258a020c9ed12bd00be0178040806f279401b4911804a2442027c02f009d013604d804c8097026c025404d80720132025c0390095025e4f380968037006c04b40198032025a00bc017012d008e53d8022939f298c01149cd94be008a4e2ca57004526f6527802293772a0c01149b994d6008a4dbca7f004526d65438022936329dc01149af94b6008a4d4ca4b004525fe521802292fb29cc011497b94de008a4b8ca47004525a6529802292cb299c0114963947e008a4afca3d0045023604680228117022c0114047808e008a022c045004501060208022806f00dc011491193c6008a047c08f0045010e021802280b7244402d400f9222003a041c971010521fe4d4887e90cb26a443248619352218249cc9a9127121764de885c919726f4465489f937a227a44bc9bd112d21de4de88768d57273c35548c9939e23222a6c9cd0a99226e4e6889a91872714461494993aa34ca448c9d5112102ee4ea80ba927f27544b2490793aa241a460c9df1181222e4ef888a9227277c4b1488d92262232456c9131159224e4bd8892910725ec441491792f625a248ac97b12bd13f64d784fc87f726bc1fd41c5935e07123e2c9bb0f8923164dc87c4918726d43e248c193621f1245fc9b70f891aae4be86aa916f25fc355454d9292153227ec93f09f90fee48a83fa9127245c1fd41c591860712448c8c10389223646281c4911722fc0e24189916e062205dc8910175220e44980ba81072234041487f9116020a02dc88300b521f643e805a90cb21fc02d400f90ca003a430c861001d217642e800e9db31a6c7304c55806a315246cc69911b1354600d8d509a9f006c6a74c35807a30d276bc31d1be539ee34c8e7a9bdf0de46f74d45814e3512741c0471d053a1637c8e849aab21046aa4d9186163642658c3111961311e0238c46820300ec08042a3813e0a8a0d3c09d034d06a604e81a881b300a406c40db8052036a0f2c02b03c9078601581e083cf00ac0f341e38056078a07fc03b01fd083601e820c841700f4105444b807e112a228c03f08a1113601f844c883300b420c4417805a105a20dc02d08350136013804c8097009c025451f8142147a28ec0a10a39035e01480d69dab1c146f64ed3864e219a738c0a91ce1237602388dc9aa700d46a94d4b806a352a236c04708d9119e023846688d7011c2354469808e11a221ac035086914e605485388a6702a42994537815214da29ac0a90a69039601880e481cf00c407342ab814e0aaa154c0a7055106ce05281b2809f010402741b5814a06d2621c04718850436021810c821f010c08741138086044a088c0430221) (ReplayFast.packedGroup 6 0x6c00b80449edf0b2c0a683429edb01241154f538d9a1b240e38f529ed702bc0974f698e8a13f27b3c51b1ebf012424044fd8dea1b2a275c1dd18f2393a261c1dd0d7d045608a87eb1801045608a8b2e83f3178c78541a78ede1ba208acbd7055e07e408a8a35150a2b345888c01174e2f2429e85db09862ffc18d87cd1382272464d8d1b127e25244bc8d7d0ab615647b280d5019a0fbc275862d0fd22fd43548861183622f40d38d8a89d70fbc2e28665098a13ac6c5893718361aa425344c3974e176c29e8b11159a2a1451a82af1ebe2f8c578831901a632846be84c3039e255431388ad09fa168c5c98049023e03ac79e86cd18920ff42cb44c38bb614f41578ca11afa074c0ec894b1936244c46089750b8e1714332812702560fe42618c189ebf0abc0ee8f5f15e1069e26481a69ecb0c6c7a6c2af1e99155616687bf0aaa1aea7b1c1d303b236da7b0cc9f0ac13d7e18c8ca181a632846be4f5d8dee1b327a4c53f0a82306a614c53d0bb630a275cc0d315a107e60fc8bd69c5b152c42e4dfd8e520cf42e447438e86016c4d14a6f957229c460f4895836a0f82167c1dd0cb107e6167811518022f2459781f90c4e18ac3168f17055e2f8c58881dd0d3622545ff859d0fbe163c185843b0cb2263c3ef8a6f14d6349c5fd4a6f864a2df244acbe30d360abc58881dd159a2a1451a831b0f9627044e38d211a36196466986b90592166c39a873706ae2bc45c98d8b00923b944428279045107e65978c0116222f8c0fc8bff1e2e16743ed88951e3e2e4a44ac59d0fb622545f689198df62fea44ac1dd055e1f7c185869b0cb223545be8325169638b457846599a42346c35d8dfd059907e61578be3162207745668a85146a153c18d87cb1382271c4e48d211a3625e416682c91e2e0d4c1ab83550d361d7c35c89490d761cc439a854b102e21f46c5885d0bb2225c48e82390cca19a406c8417038a14640d181f911090b3e5eb82cf0c4e3d2408a8bff146a2a145668b1118022f2459787e9063618ac3168bf5112a38ec5f687cb138219644e3489596220c6c5668a85146a1f344e089c70cb229bc5f6475f8d4e19b62a48948834f069c337465993260abc35089490a96152423886d90ed2222442e823903a60712238c20103fa3032167cf49022a2ffc5eb8b1118022f2459787e906360abc5fa865917da1a843e589c11292152c2a482cf165e0c6c3e589c912f2270468d8bfb055e2b3c51b87530d96073c1648b7d06a6205c2ec8e7f0cca0a9c28a87bc859f2ffc588831b0f96270468d82af159e28dc167842d0b3615bc23880c51cfe0b343af8c30859f2ffc5888bed0e1e2e4c5be831b0f9627244bc8d15138e264c66a8cd31382346c3508acd150a28d4356854f12321b5c36c8443040207f442e8c1b11122bc444a8049034619b46a186690242146c06782ce92332b3c5668a85146a28dc3b287690ece2bc43a986ad0a9e012433685150f720a841538ee51cfe073c40b837d1dbd19b63368eb90346221448c46599e6a1964537cf3517f62b3c5378b7c9eb717747acc51b0cc93d5e0d083e08cb338ec107889d0a22066c32c4a6f94de1d4c65e86c91ea210bc3de8cab054e39fc40b4f558d9a1b247a9c26f03e13d466ac853288e311c42b64f4f8f922fda7a6c35503b20b2275cc6650bba3ae27a5c92112313d267a281149e8f152c2a4812918193d162ce84fd9e7a1f6a238c56b018a1b0416583f186a6205a08ac3f109fa30043568ef9022a2ffc5eb8a35150a2c445dc8ba7179211c45974f438f9a1454787c9c912f2199208acef917ae2ee45d38bc9165e176c29d82af1e7a1fa45fa8f0f0d422524460895912ea252c2bf86690ab604545784f0f855e2ee45d3853b17ae176c51a87db15e216b4069846f1b9e252c4778913118215ec2bf85c50d4e1aa40788f0e9e83086401081c718913cfe06985db0ab53cc62228b8c89fb0fc47988c011df22f5c5888bb917922cbc79e8b7d0a86218c78b8b4b09fa2fb43508da115e113f64318b4b061a0abc2a18acd150a28d43ed85a915e22e4c0248dd91b4203dc4ae89610d4e1aa445689030242047c17982f5034603241c781f709f93cf63808bfa89fb217437586ef11121d9421d84a30a3213f279dc50f08cd3ce637b86e89e6f1c043654f3187e230045978ef917fe2ee45e48543055e2c4418d87cd138225244df88ef0af610ec5be8f170d422fb479b8f3117f50b3e16781d91b153cc63a986cb0dd21bbc0e38f309e6f1a845f68f358dea2fea799c42708053cc63a987790d961b240f8842d085e0a9c29987bc9e5f15ec74dc6f51d3533764a48cdc889f140429943f197c60cc41f8844e9e5b0c6c3e64f2b8d3625221f8cef907e22ee2794c27911ce0a8a1f8c3f1179121ee43d82a29e4f1bec3ee4f1f8e0e2fea1f8cbd718022cbc2a182af1e3e230446288bf1caa26044b988ed122a245c01f8f190afe24cc51b8acf1622077478b8f270bb239fc2e286690b8e357c12784a307e212840bb81270256307443e885d181607e40e24f2783ba2bc418c8e4f06a6205c792c7310d713c8e07583029e4304ac60c42cf855e17842ee8d8b06aa0b3c72780ad0632036278fc69b1e2d3c762d48f1b8dfe1f6a78cc0a1013a19b278bc7e917e93c4e49f85c71e26171278acbcb175a18a45de4aaf955e)))) (q (q (ReplayFast.packedGroup 6 0x14ec57e5045890e0ff4219504386a6393a820cc9f0ab940fe45d81a89ef7211c2d58f7aa07b190c31f8f70a07730b445f5039807200f453681dd045140de0698d42a06b02940548e370d2532fe3ae8cbea0673e4c0ee8ab4a05f05dc0d4464ba05e0294054864b0d2d40c629e82af019a04ac441502f814a02a434a502d807e00ec2c0502b90ea0132814c22d204f08a413c82a2a04b17342e2812b024e178c60c48b786a60f7a007c00f116d408e4e08f2ca0430a841ed4c118b3e304280fc6d70f7e15ea80ec6fb0fc1406e2fa901986ba201280bc9771c663d646c54e079c0e200280ac07d165d404e13e8287045540461ad8802a01f0c7c569500d845608a412a82a2a017080c77b50098d4a07f436c4ffd87fe135421941758df234f203ec07d02ea3ff2803c84516f905d65888b7d02ea2ffc7efc84517f519ae0d089790cd535a62ec856c82eb0c6c6b48bd706363ec42ef8fdf02e940162228582a0071fac5e450018a7a15627ffc6a710b93ff6600807d17f620fc5be4ffb887a3faa7fcc42d1fe93fde06285709feb166c2b54ff399d223ea7f8c6cb0d9e1c142184fef820619d26b2c3191ac93fb608182ca9fd715142bd4fe98fea2dd27f3c8dd0add3f862ef86749fa714ec2bd4fcb863228e47a68c1c9f731d143644fb586363e5a7d9ce1d0ce93ec62f78d68992f1bd464b4f6b8bc23daa7b7cbf10d362f7a7b5c1270b8d3d9e024847c9ebb085c3794f4584220c02757c15f017e03926c7c2af1b1d3a9e37c889c9b1f0d5c7574a39855e0d5c6c7493b93261b72331c7eb17f901f603e8b2e8cc31cfc4e7425381d6164208aca93002e006c00c897e80fb045403e8b111f662c441298ba71dc619d44eb8d0f124a23c45e48a1717c61f345ff866115e2198c5a58bfb0e0233344c68bb88cc72df479e88628cc33d1477c42539f622f5a0bfcce90ce905f62f78ea6825f129c49d805b1472003a03ecb111f663ed45d38b11159a28d45eb85b7055e04541ac817f1ede05d45ff807d11e623b447a88f7185a335402c8d1513ba0d0c1a086751006094c2f98865116a04bc57886630b522e4c0248121023e068c7b5412f82fa02d4097407d974e05d45ff8f6f159a2a1451a82af06b2393c7a682cb142e074c5f1866113ae274447e892f00b20d0c1a080af15e23d744408fb91f862df4471807d02fa08f417986a71696230c19285451a5e1f7a330c359055e0b2c0628f6f159a2a1451a8675100617642f98e630ada15c45dc85a9080a2bc45c980c900923f0c2a2843d0cc23d3444088e31c9e074c157834306823ee403e81811f9639520bacc7902ea35a66b5867482eb0d6415782cb018a3d345d384eb17c63dbc5668a350bb217cc6b4857110fa2424216889706861f345c98fb9015e27240be817501b23454024812082ff3ed45d38b1117ae16dc157811506b23f7c5ff8fe113ae2744478892f00b2393c1658a1717c62bc47ae8fd3055e23c41658af101922c4472781d31e9a2b345428a3502fe22047e1834711c60a0411e86a7118615147a28bb89ebb03140e78ba71ece34bc2d48b930092146c7ae840509013d7623f84451eba2fb27b3c56f080a10b47b38b929fc32e9c5888fdf17fe16dc1ac86751d6e200c2f98fe111e623d46168cd319aa34547f3873b0fea2fd27f3cba7159a2a1451a8c1d15e2198c69785a9172601247f18fe7050a09ee13d822a9fcf302c7f2c519088211fa7f1c18302f20482317c1870c5e302a331c5d90ada15ac7f180c5080a2e4c02486629fc715ac2028fc51e362f8c6f18bec9fc317645668a85146a0abc7278f4d0596074c44080c511c6398c2b68571177216a42028af1172603240248fc30a8a10f47f0817f068e1986484892f124a11e4330857a82ff05fc7dc4fe1850208f47e5871d112623127efcd6b06b219d475b88030bb217cc63c8359174e13ac5f182af1ad224245668a85146a393c7a682cb03a621f444080c5112e238c2b88405085a1f345c989c1138e33547ef80d91f86012423e83f507e625227efc0af01660d1c4a482811f953f762fd886512d93f6e63c82ca9fb300644b44fd7803226d27b7c2af06b23dba658ccb113f93f563e68a7c9edf3adc4eb89d111e201647b74fd39d6e040c7584f598be63d627e8c0ad0a8e15fa7e7c70110c53f3615387bc9f971c6c11e40038052009c001811e9f9312045504fc791ea345408f4fc5885a15aa7e1ce4f1e9a3f060e98c189f7f151c05a857e9f7b109c2b54fbb9992285a7dcc2af1e9a0b2c43280af116a04ba7dbc7f517e13ed608a8bd716223ec67d88fb386322bc27d8c5ef0cea275c47882af06b20b2c0698af09f5f1504066855a9f5b264c45f47e38e0e1f8a7d5c4f90af53e964428fa518153ea634d8b269f4f1bf444e4fa59b16102c42c4fa38e0e2fe27d0c8f51a2a329c4798cd5185a034c02484131f22198e3318d429f3f3ce42318c489f3b072c1224f9b8a762ee27cccc9d1b9d36e64608db89f2f0c745684f95842a11947b84f938136027c1164f91882615643df8c5a9f1f09f414382249f1b0fbc4a44f8b81a62b62205c53f081615627c4c4130d7d3e1e2d18f1a9f0b1c045bb4f838e0228aa7c0c69b17613dfe1928ad49efb104c2b04f7b8e0a1f6a7bcc75314f13dde29d857e9eeb0abc1ab80d505953dce0c883e09ee3) (q (ReplayFast.packedGroup 6 0x27da892c82f0fb9448e2f78dd2a24320ec3ee511f85be27ea88ec53b0b0143fe0699104a1c706cc34a4f838532086a01ac0351f0628ba515c29b043500d65038a2b0026004400a911d12fe25a4871803500661b3c398875313723b2c1ac90fea23b018c018803306420b7a871c30b0636438a88dc1af0d1d446637a86cca22f0ae42a08948a22b13b428f5113880e306285dc413217635e2888c0f71eed443e15a910286e70dcc170510d8bb21a32885c7e9135d44262f28804a20f20dc69351058a7a17942ad406380c6281a881c7f312c93f060ec8fc0a20337746b950ff92ca43f63f98a36a1f726fc47789c719aa11146b984770c4e14543464d9b81a614ec84882cb11da23d44778d151b3532760698c9d1afd43e619487de9abb35741664fa181a63e826d5c11f1b560bd27c1c03500663e0c36650f78406111475247e3908a1f8a820c1dd208143ce7f68802a1e3086437950ef86a6176440250e98e7a130c2668800a1c302bc09650b58fee26ba851c7cd1bba1602739c015002600443f689b89217176476b436581a627b40128ed70aba056c266836510ca242a729c1dd13ed284e2ce8e6c93ff428c4dc49638d323952033c4132121018e51b80671046018a188c2df07720b82031c9ff002a004c008806300ce1f9c85a89b50622189c032803100661fcc3f787f11406092c4b182b51ca627ec16f82e1079a25f473986450c82191c04b8a13053e150c07b8dd903ee298a86fc90305e939ce0088013002a26e450d8e731486437c5074e538fe6280c4ff80150026004403387e7216a26d418889b91ca61fcc3f38a030022004c00a89b906b227fc15a8067216a26d418886270c82284c8708a0f1b6627ca870c035006215c43388e6ca16b004400980151372189c87087f312fe280c3f882ad06b243cc8748641142625f46d990b5138943a600880150026258c870897f21de26e2033c06313fe0054009801100ce43763f389b880cf004c008801521d225fc87990f11436437441383a3074a025c1cd8a03071a004c008801521d225fc03387ef0fe212f44b189f3055a43dc8758a0ea1ef00d401885711cda166450986830a8603dc28982f3087642c68588900a1d714f487550f587861a42878c01300220054874897f21e243ce18689f6a1e3197c3fe90dd104e0e6c501801300220054874897f055a1fc44b190ef9ce6283c29e907d01a627ca729cd6b1ca543b607e857e9ca7286c00a801300223ec433a89c50bb2394a874c03100660b7c17090e90772209a1b1c86512160d8a874c03100660b7c1e882e0a1bb0054009801121d1018e86e89ff002a004c00887e70fe61fc44dc8a0312c60ad40318a1b1ce6290c50790df145e27cc870897f061e43ae069907ca1c300c401990e0a1bf00c401983110f9a3ec44e089fb19d2051e40382e080c71fc403180110fe6051c40f90df074a024c4ff81af033e04443f98a03056a004400a80130fe2258c3f78a270fce26e440f881900c600d4033803321d6283c31186930d22167c50585350eee1e644bd86cf0d42287c3998e60a1bb005400980110fce1fc44b185430a7a43744e650eb8b3239b2874c8330045439e46089bea1bf437c00a801100261dfc01150dd938a437473650e586f20b82188c30b0622438e32b89faa1c30c9c16f50df812e004c00a80110efa008a86ec5991ce5436e14882aaa1b314f42ad50d782b6055c6e750d58a7a3b5a869c3591d95434667490cd1001155e2ab82cca19f1dbc7d350cd993625243578558a1971f344da4dc78636077434d8dc6a19307746e3cdc70f95431e2d090c5908e3492861c6e921831bbc3bd8218a17f00540098011004542f634e869f18353e860ee8fa1059941062098c5b059a1efc8204de3802a004c00886fb12f6378c4b450bb8f7e157285cc4450092034c29d88f311da23d466a88ef194e345423f8d730ab6350c28a86270bb2068485bc6930fa61a3a85ac5a71cd942ce46290b1922a365a6d9c53b01a636cc6ec50af8d423952856c415081a3062855c8c113a142a629d90a79bb230946be50a58e0e008a851c7eb12c536d62cc856c8ea3077c6da474f8ea21d3c03750a184061a8c17a80fb10b9427e03580690ec542762c08e299c521b6a84dc7070939426622384491819425e1bf838100dd425648187c49e7f14f479f50938e8a1eca848c53b01a6423e64e855ca11b14c424d508b87fa11b2844c7c10591421e0c881b2a10b131420b503ba0761ada4dbcab30032005c4db4c1783ae305a841c35f0e7e200a840c69f0562252283fc3230601061e01f8c1d030d41f61ac85e5193f0b2c64f855aa0f7064c086418789ee061c605428585e60a1417a443d8a8a10f42c0507981920acc1654fcf908a3f3a67bc56d0ade05bc67b4c539dda314a83bc6c30d8a139a83ac4291fe941ce00c801b008541c621886d089d70c6c275506f8ede1baa67dc52919f541b63fa8e570bad41ae2c9850d11b941a62d38594a0cf10142b55065880a3862831c42f1c313f26050809b1f913fde2028ff6a0c314bc34b505f854e0f8282ec53d0b8d416e05e80e4a0b303147ed5057854e1ee282ac2a30449414e0698d85187a0b2a828c1bd03c5413e29d8d290afd23e60e788f89f8f00a4013893311c23f1c4f8504d908e1652825c2690555412665388c4a08f) (ReplayFast.packedGroup 6 0x458620986b722bf30b44ec88009b03029c0528d80a2bb0c3472c50359556190481a515b8bca3b5a8acc94911f630aa8abc9591bb1455620286c8995b10146568800a2a71cc43db5151922a27243e4514f8d761f041664cef8936422c24e428b872a0c84034914d02be05941a883db0fee0a2c67782daa29b0c8416e45778f8615da8a5c3051f060c0a8a4c16d1aa6451e00f80e6a2870b7c16d816b22850dbe1b7837100dd451616f82db0d961b340b584e3228709c4037501f98ba23bc80f413b86d604ec0b851418b3a15aa89fc4e502de01ba716c5491c5905762eb87f9031605740a0513d8ef218fc289513b8a7a301289cc8170ae21b1c17051378a62169434651358b32163a604c73d181144ce422912d07be06ac037512d908a449e15383dca23f3d6433286690a32054c60f510b952e006400b801b1375440e29888490d2d1afe016802b0d7d43f637586e908ae085402350cba22e0adc42e50bf80b6268c3a050b58d6242224beca8b0032006c00b897c92c70ab44b1500b9fd60bc4179820301ee2b9a7f5cbaf20162d4a629c4911aa50fa61f48fea8023004462950978022425a81ec011207941ce0089072997f004465f474f80221d3a67bc01119ed3e560088f949ee300447b84edf80223b7a046c0110119022e008808a80870044021408f8022023a022c0110089382e0088e0a808f00440234a3d802228f273fc0111cfd235e00888d69cfb004473e4ebf80223afa73cc0111cf1347e0088d1e995700446554c4b8022312a611c011184501be008806e9bab02a40528dd4a14b05840a05069849a09ca820c261048939b61bc83c31cd9409e0b283e09fdf05a40da4e7383e60b6a736c16505b9394e0f982e0982f10542068c169127325422384a91125378e34c8c65139e32946f14a378a621bf424b44f78b0213dc2bf49cf98b2273c51b4de388e2302c1128259183932961008f8f0db1047607a857f02f60472632c1db146f075460c4a1f83ae0ac41664a0781ee04724fdc707145d27ce2d58f1a93db1dfc10d49e58f9e25fe632855c86cb14ec031c0d3146d00d62d587e28063042c1814025908e41a200acfef18c500464f9803100c600444fd8321140d004e0248f5f222a11f2008c02506ca275c5038035143e018c0189127002a004c0088325136a25a43e889c11a363d944b287ed210626e21b2c031224e018c00a80130022343c4de8325219500968938015002600440188063137a0c944da8035143e25a43e889c719a6270468d8d2103ba0d944f68025194a0b3406780c912fe1efc35c86bb099e0fb460e887d11ce247420b8049204e3b924bfd127002a004c008803100c626f419289b50fa227044bf89490022004c00a89b9006a287c34d910a92ff449c00a8013002200c40318325136a00d450f89690fa2270468d8ce91a4207744f689e5004a25fc35c869f0d3a43a460c4ca5a24e005400980110062018c4de8325136a00d450f89690fa2270468d8d2103ba1f0415786b912ca25fc7394365806a287c018912700c60054009801101a626f419289b512d207743e889c11a42326c68d82cd05a21f043e182af0d72156c12f87ff06c928de2098ca5144528be2d587da944f111450dc5430c5215ea509c4690b2d283e07a86351eed282e2228a0388263d9a4fbc049225925fe01a8a1f002a004c0088a170e6642d44b2465782160c2204bc2af220501f61b080cf05a100c65039127006a287c00a8013002200c403e8a3712d2025c4da87c91382346c3f986571406285c4bf4097802a004c00890a5224901f600a8013002226e43f38a3680cb0a341f14031802a004c0088031136a449c3e889c11a3643f40098011002a195c4bf9127006a287c5018a370fce26e450b89f6806300c45058a07224e018c00a80130022195c4bf8a0f012e27145098e6d0fa6286c0328d350606280c1d0807c80cb018c03280130022043c17f8091031a086c1f186fb0555286e031801106020c144ffc39f021d025e50d8035143e004c00880150cae25fc2098969012e289c4c48ca70ab2176c2f789fe944f00d450f8413002a004c0088de2941f00d450f80130022005432b897f1416018c423897d20d2283c20980d3144e26244c58ca711ee15743e18e530599289e00a80110026195c4bf8063108e41a45078035143e104c6f14a2383ba41043e08c5a8063281c0188a2f190e42fa04bc035143e004c00880150cae25fc3e18fa113e500ce0c683e2806327dc0188033223e282c85f9127006a287c3e889c719aa334c4e08d21140e0054009801103ba44cc04b8c590d72288c34d9135135d025e01a8a1f03ba0afc5058063002a004c0088731226e289c39989b9107e44e4511913b06060c040fb8217044a0a8428283e3031a025a89dd13b00c544e601a8a1f00c644e40fb830122770e8451b5137802200540098035143e282c031913512f644dc18081f7227339ec2398228a26f018c1ca839d073e0e845018097202a1dcc424912ea26b282c3b786eb03ee08a402489f2a26700d450f81dd002a004c00884c30d7627a4398869b144626bc3b781a70dd610ec0fb8477044a145415087b6a263102434e86ba92b703ac4ad512f8a521eca896c43f08f9378e6f18022a257169c41687dea253150c314857ea24f0c2c00a80130022195c4bf897d0632))) (q (q (ReplayFast.packedGroup 6 0x346c36781cf1b76318c7084e3780ba2aac55d864b1566028c55b91631c062b3c043808501121b3c0f6821b0fe22abc31486f111de458c22280a9014e407c2c1876501d61ee440e83089c072a3c0518ab7010e0c2c18d8a93153e1b3c0f6821b1c0501760518ab715861c045638a8f00ba0c7c545405d9586458c0518ab70e021bd455d8a8f010e017454986cf03da086c0518ab722c61b3c0e78ac7151601240408203152e2a7c1908e0386020e84567405d9586458c0518ab70e021bd415f805d158e1f3c4e48d15151e11bc0518ab700be022436781f1004211a4553864b08de2a2c2da80d30092380a02ece3701462adc02f805d0d9e15c40f8916d803a03928b1c0a3156e1cc43a98df0a1e71d9470786d89c2739e48ba801d229537c65658857953e215c0518ab71c262b1c56189838e02324242bc857153e260c0448087010a04546bd8a97061a2a3a4c1c089010e021408a8df1158d215e42b8983154e192c55985ef1d53253c4eb88009af7028c55b8fcf1585215e42b8a9b0112021c042811513062a9c54580d3220a45e242bcd7b158e02240438085022a260c553864b156617bc1ac880913ae253c4788ea90a7a215a754c2af06b20b2c0668c63039e3dd43258ab30bde028c55b8a3b013227ac2ac84050d9a1c145518a8f1baa101c7e14e518bde2092721c35921e5388e069830f0595386e1ac880290af215c557498393062b1c709c8570c962acc043808501122abc2ef8e229af71f2c4e08ce91002021c56780850112192c6bd8ab29b2715dc6ec4983951e364c70989831575384e56180a3156e0014551859d1556111454580a9014e021c04280890e022a7c4228fcf0fba1eec54b830b064e1d9410180f7022a1b741568d9da1be265a6c9c0a3156e37847214d87905e1f6a6c0c69922c5351618681dd0986326472740a381462a2a4e9c9d30f9129fe64d8d211d51028e53f8dbd159635143258ab3014630b44ec8d93159d35ee2ef8d718fe22aba6a2cacf1c362b0a53fc0a3185a271c56787c91b3a2b1a487c35320f108861b38d8081472b3c3f78e371b7a2b2c55f87330d5a08840518abb0d321adc2028a7e84432b3c3f38aa71586028c55d8699159e2b2c110882b1c36243c383916d0d6d243e56786ad0152029c3dd87711a890886553864b156617bc5678ac70f922704674890e814708845518e510145094600e81c71cf1028e4c1825104422a8c56786ad1b0e028a640c021086d028e32580a901460184374889d08ae16bc21b849c84a308845518e37010e02140448983158e35c455f8251231235ec10a8a8f1c26045464081dd0d362b3c05480a70d722b0c39887770dfa1eda709cacf0d5a021402e8e1312be27bc07082fd0fe61fc40a280c29c27107c53f425193062b1c1108aa304a22b3c54b91852306461c4df8c131c260bd28c3d1850f99367e15682f49ae31fbc567498393062b3a110c221158529fe2b58a7f0ae108861108acf10662a7a487ce471ae10886567890f158e2a3c18f8c81014e02a456787770f721cc46cf86b90d6e35e42028221154d367e567869b1ae31fbc55f42219c6e2b3c2b587ef0441260e561890f905635c2128c983152e46143258ab3230e2a8c0fb8d9f0de61bac21d8ac30df62a3c56381fb03fe01243e789c71392335468a847f08fa146428d8409121e0944090490f947602644f580f301de3032128c64b15661f3c4e48d15137e304c4e38cd31382241c0248a3b013227ac0d181a51816020c60e8859121e076c07782b91dca047c179825704a202bc1a38392a3171a7c0dc86b89b3f361c5674983959e361c4c18ac703ee367c37549839af632bc5478089010e021454f81f7159e0e841808321022a35ec68d918b13062a6a8c5cacf142e36ea8c3cacf03ee461a8c4cacf230f33e4561518586262a3a67cc77719f1460e07580f7041e2aaa6f7c7ed101a37ba65dccbb05e93b361568ecca2d73494072508b803e0392754cea90ab140d6087914a9c63426c845849a9c2f1a6436c4d778e661a6c6e186b906a6073c16d48738bbe391a408c1c703e5192e6bb881101520294349864b0c762b3a325c873154e192c2cc8aab010a021c0448aaf0a8636f405480a510221a4c32e85a7158e2a2c31387c9137e23bc70b8a9e902321cc55385ff1021385e05380a500be01746ec857f152e03ac1d08d391c2d21a643489589bf714ec6c64ddb8bf220126eac5f7081e15626b8c0a9014e1ddc6fd4873959e35dc5458e3110e62b1c6b887cc90e72b3c6bb864b206a14ec5458dbd159602a40528087010a022471b85ab0d263754551862722d62abc6ed89591bb221cc54b517f8dee1f72439c873153d376e29d8c9b19d2156c2ac91091002101420983530e622adc36487d91bb538c66bb8acf22fe189c05480a51c6146068688418a2ff26fc47789c1159e35dc81a853b151602a40528dd90afe2a5c075917f1c6338c4349517f99362b3c54590351b7a2b2c8b58d7f152634e454f4fab89f63eaa8bec1ed05c134de69b9104a06b35dc81a8acea2f7073c11451798ff22aba8bbc6f50fd21e4a8bac2df017a39e28b9c0ab12bd45c63e48c3f0d7545be39986b8a2db104c551516b810e021404485ef0bca2acc31d8aaea2d323bc50d51678c4e45964778d72a2c717bc8b04e1b8152029c39887331c35) (ReplayFast.packedGroup 6 0x3b7e0028ede8033001400c4017800a005a00dc005003539fe0028e7e91af001446b4e83800a3a0a73ec0051cf93afe0028ebe9aa300146a84d1f800a347a655c005195531560028c54988f00146234c4b800a312a621c005188501be002806ea2c7097c1b14c15840630543e541df83be316412f82c8a2c31bf43bc845b0dd944f6002805f002e006c00c80470dd944863bb8cf90dd2116c04250f38d321ada875c0050c16181c03750038fce400a873c69b22dd3f5e002801b1fad438628685111b892ace3998ab2a197001473f8760a13731746098dbf0f820bd284ccb3d04062f32842c6910d2a137429a436f800a0dba83ec27104de0b8a7ecc00500363f62567c005060a1bbc56786eaa0f71644839c0bd0219396e72d89e8a0c7110c28c847ea0a70a6c10c50418ada15c42d28432a04b0014306861100dd407e00e8c6f064602f44f34fc5800a006400b801b12c93e86002842d1f8a1b243668a4b09ca09bc03744b78a0e100425b4f9f82120c227cec091012a3e3e2338f71803e043a63ac19318e91eae34887ab0d1d3d8e232852922793d860b281b29e271bd43754f118bca2002779c6f90dd539be22c858e9c730eb41d581149c6f0ad473741e18406081c0f041818b9617140c090e09c6b1a6c6024e31854e0f92712c2b51809384615a90e69c1f00143da87b3054e14bc73e8cab102d380e083808a9beb1cc428a87b29be338c4027c005009d37be29a868c9bc306bc3484dd1a02a2c526dec0050cfe06c475f87b89b7716842c74db3842e1baa6d2c77f1651368e00287070a6216ac346804f2136126c1fe8d4a91b3104c22288d89b2314ec6b14d7b856a34226b8cb15056a2c4a684d0ab100131de5ac81dd15ed294e5298af498eb03040a04c65800a005c839417d82fa2e642f28bba98a320ac5fc4c1789fe134c29b49b9800a006400d801713712b3e0cc8c4295970a6c02f4ac78216164202fc00500bd2b0e00286511de6006400b910b008a010c1844a9f86323e82547c53d153d2a2e18e905294f70ab4547478d8dee2a2a3c5c71114f51d4639b87508c3f1e2c04a878c8c37186c035861e957f150c7894abb8a7a409255bc7c121952ace34c9160955700ac6324aa78056305a551c03f21312a7e157907c953700ac7b14471807a11c254bc2af21d52a4e18d90c8951f0c3c6d94a8b9d4e3e7a537ca2114dd28f63aa906287f30fe478849a787d642124bdc2931f39215e0e490408c97030483d40a78932140424e40a5800a006400b801b12f5028e0028019002e006c4de40899a12021e00280170036006451e4085800a314202fc0191ee101764568954800b0224043808500be045402e8aa301462adc54f80a7158e1c140028a8b061e2a5c6d18862800b0224043808500be04540518ab700ba2a8c0538ac7000a2a9c3828a9f0c962acc0528325152e2a2c15680d31b7a2b2c42b85ef0e621b2c36481cf080a3d844c340a581462adc02e8aa3014e2b1c3828a9f134e02948908aca814b0224043808500be045454b82ad01462adc02e8aa31daa2aac0028aa70e0a215c052873112aa1b2c47b81cf130e2a2a4d3ca9f014e35ec563495f8bde3282053ca8f014e36f4565864b1566215c398895f154e17bc0448087010a017c08a831b01462adc36586c9039e101400a8a9b134e270464d85590a7a45e24d3c089010e021402f8f2d0229257e02e8aa3014634f455b405f92be2b1c71c805e92bf028c55b805d1546017c18587051ba21f7202fc0a3156e01745518a9f00be1c141938da480bf028c55b805d1546389402f40a9856a0bd2030c32107420c0202fcacf158e017c55587e7159632dc052405f953e028c55b805d1546017c36480a901462adc54f805f0d9607b402e8aa30d9210844af8087010a02240308a9704321f3c4e089a715762b3c3f887ef0fe62abc55f8a9b0a7a28ee15a89b2934f017463a8aa280c32a7c0848d39159d017e02f806122c6269c3b087e71bdd27ae1a98221818a0b72052c8570e62017455180a3156e1b2405280a9885a2a9a053c0a3156e01747128aa2814b028c55b864b1566215c2f7873122aa374a04cc01d03da39e202eca9f1b7601746d1805d01462adc05480a718ee2b0a02ecac3014a2a4c0518ab700ba35c42138dbd1596215c398864b15662b1c5678a3b0152029c04c808700be27ac41987b90f7a088471a87651c1e1dc43628a9b04922aec55f8a8f0e721cec3e489c1138e33a44c9901b0dae43cc8048d8b087e07dc60d81cd22e535c63258ab3158e36f45658acf00ba1014043808501122a9c2f78d8d0a7a35c2052c0a515961f9c6dd8ac31596028c55b80a9014e021c044883f0f7245dc3de490f9936374a052cac70c962acc51d80a9014e029404c89eb10ae1cc45678ac3106636443dc8e350fa21d947078771157627044e38abf151e33a468d89930e761ce480486d721e63adc21f82031b16306c54b83a107c2243c545405d80ba028c55b86c91b77458c561405d81462adc02e8de1158d01760518ab71bea017456149a781462adc398874d1be1017602e8aab157611140518ab722c62a3c6dd8a97062a1b3c0e787d1040628ec4f589c7137e334c4c98c1311de1b6c36e87bf0f821a843528fab1f1e1dac85089a69b77458c0518ab7010e02140448e03159e38dc08a87cf1382)) (q (ReplayFast.packedGroup 6 0x49d478f8299052a073487087f1080a49c293ad0e10fe2008421984db0e1a0a3c14e870b200e1ee2870c5091cae1fc420290e11232073c93a527794e62fe293acbe317ea48b45ff527396222ffc597831b16222fb45ff8c15169549c60e78de9247a2ffa937c8490f7143868709265833a06542eb50e18032021414a81cc8e130eb41d580188a131fe428487f124ca1244243842d0852024c04a83b7076a024c00e856d0282438493392710ada499c384870724dd1c263848e77109244da933d25d01c607a403750e19b8a438428585d68283057c0a0526581261fe404a87f1076e0ed428492650d8a10bc92e926724e318e473b526b8e0249b2933c093012a0edc93383b5003a49ac387926f804a49b680a8b5ea4d7025404983b51cee14a4424869302ba0f1c934c50b0f71499e04a8093003a1fd410a81cd21c2092403481410bae141c2858dc4a4cb024c3fc80950fe20edc1da850900420074219806b09aa136c0a085d70c721444870870d17f6490442287b90fbe0eec2b3926385ba493a455cbb917da22ac5c9524fa02a2d92175c2af05d546165f78b5f17ba2fe45858b450e6635161ac8d448a131fe404a80930042101492786c5230a12b428384ff0a123fc421884910e061fc41db83b524ba163c3f583cba46a1a341e5868ea4c33d84170497f92fe1f2292fc6a10db149565d0853b176549465cf86a11739426684c8b02a30b493c3f88f3d0ff2493c04980950fe20edc1da86c5080a494492a86490c721fd48c2842b24ba1fac91ad235202a494a92ed19d24b70c8416d525396a614ec5a85185804210c48c29252a4ab49540498021003a1fd42eb861f028201ac2188487091e144a92cc021003a175c0a0806b0862495e24884870b1d4956362809500421fd437c82150862494e0e6806d049149463fc87f1249e1b1401087030862136c049801d00d6050404a83b50fd6175c31c85112482494416d8e77a02a39da928c0992441493e3fc80950126008400e8405086e0e1c21a806b092205043f883b7076a492c383924d8fe21fd43f585950bae211c3248bf9245748ac91b522fa45e2e6a925c4050fe21fd43f5923ea4932e4c5888bf518022f8c5dc8bed16962bc4222878b040603dc189909b1301491e6f492458d761e2c921cb2703ba2c22920c3c507821ee291fcbff18021f2461f8a829dff3bfc3e8523397fe30045d3923317ad48ee91d8b2ea47b45c45f1523b97fe2c445f181dd22e148e636e8b8b088a2ec2798cf3117cd37a66f48bdb0d422f6291bd237177148d691a8bf8a46f2f5c8918ba6a46b2e845fb8bd1246717bc6c652318bde2f42917c5ef179548b634d9170a45725446168a82a45320045b485ef16dd489e246922589b610c2911cbeb0bca2efa683c6fb1a0d11de222853b08ee221c462522180d601b41c5521f898e3f0a644ce1719121f2a90ec38f0722302a90dc7251336263a90cc1a30cd20614090521784021da436c505583fa41524d8c019136141864249060a42b0e741f14d9392b223ec6c95059a0b215c2269cdd30ab214f45d4441d883a125c2698402a4270d7440452118b4a4802907c2bd118147d620291f4a41b041c2cb47818f022272429c8270fce214a790c1271e41482e14c8218a40b194490252099c76083c328864f18c9481e64d8558a40b193c02f52038fce2d22900c6f91f4147b641391ed0612474c8e351ff8ca2193c411881f1dba021a8fec049082d3b7610b83091f3e163476e51fb85fe1bca8fcc017004504b6457812ca3ef166c73740e58ade292c07251f58bb215aa8f9d1eb1f3e0eac41091cd0de547c60698b4d151e2dea8f7c463008d47b608591a69f3f47ac1848f9f234e479c02151eb875a195a8f4c10b073e0c228eec465073e0e748ee51e788c61bca8f2c28f0f71478e79986c522e926c600b801b136147861cf808506420e748efcc650609477600c91cca3b70bfc37987790ef631928ecc7bb0f6609ac15451d78a2a1eea8eac8cb10f9474e328810b0dce165a8e8c8d70f6d473e3bb8833104d47362318465002e011a767c21500321e1c76751cb82ce06ca4e6c01b002e00644e651c98b2e11940434ebd842e017c3c38ebca38f085c7ca8596a38b1df456551c38956144c26d8402a38305b4073511588fa44542404e9398ca04241088e93008546fe037842f0ad546ee0358165237546f61c4806b02ce05bc8ddc5350d1d46e673c80e700d207ca8dbcce91d3146d618f80491a2f1f4468b811e93bb22b44ee51b3919e08928d8c31f009202028d7c6eb042e02228d6c267055546ae2808466a35307b416f51a78f0e1e2463251a585be0b744f390772339450e0f791430d9d468e29d8e54a3430a34155519f8bca172a8cec37706ea01ba8cdc53d0bb635b28ccc8451ccd465e2ce858ea10f1a5c843868ca32b16a43838e48a3270eac8c8c2170601463e193912a868b0d241a282bb057a0d741ad8c189e771bac79d86eea31b1e843655189809e1252121c2430031461e37986eb0df2119a8c2c2150e1d1ebe3d78690a3070dac1b4806ea2f31be404451778942307a8b9c395060145be2228e54a2670c2c16f8efa800b0014899513f800a44fa8a1c005228545160029144802300140085097800a425a81ec005207932fe0028cbe8e9f00143a74cf7800a33da7cac0051f29) (ReplayFast.packedGroup 6 0x476e3e489c119d220145bd4f4f8fd63d3a8c2c2a7252d3d3e17584e1087210143f885d924fa1c1c498c93117f137fe5d28bb71bf62ff2498d2770a1320044eb898525090f2e4008bf885d71fd4175438786de0b82175c7f90fd649e48c283870d8a14243f882eb084e10b421783cb0e021bdc6ff83b7012a023472b853508d224c47a791db0cb6169c4239292a3b7398c2ce80bd0b253d3e76485a724d537fe008802524d50f2e3f88bfb070e0bac21784270fe249e48c286c50a120e3437a83cb076e023429c8931a33a37fa2eac3110a710f2e3f8838705d610bc93c91850d8a0e741e5801116ca26c431c901480230c8400882da87971fc41c386f505d610b493c91850d8a0e34953929d079512465ff8b9316222cbc5f68bb915e211144988d8487972ffc3e489c1138e33a4483899316ca2fd46008b93165e2fb45dc82af06b2200c35084450dae1c5c1a042eb8fe20e1c79e87f107960e1c1c682eb17f61bd429c42eb8a120e1c93c87f107960bac8c283b7012a1b1479a85d50e1e1244247842b1e9e467432d929105b53d3e3628491090e10847058593017a0c422eac7f1230a0f2c1db8095053a49e41c386c5080a1c0c93d82db0616490451f863724c50bae8c283b7012a395c362838d0bae050418882eb0a732d945a582b524e50f2e93c839d0fe246141c386c50a120f2c38086f70e0a4aa429c8f4f0baa49aa7a7c3251c2514e637b821b0e02187c19287050bae4a542eb92a5254216848a58c750b1601ac29c8512879749e41ce87f1230a0e1c362840507963d3c955929923b648d294cc3870d8a49e43f883cb0a124aac1ce87030dea086c8c2839d1cee18e400d922525314aae8f0832105b6144428183bb077e1ee45fd4f4f873a19244d843cba4f20e743f89185070e1b141c6929d25564ab41e585d7024a3d3a1e5c4051cae13fc954849107954ab63818e771092323c26d8529003610c2175c6f50df24aa42eb812505d6300287ac3c521e94aae1c386c5230a49e494e87f1071a3cd495392571e9e04942eb92a989aa0ffc2184f4f97f20bae1758f4ea5431644950858e85d727044838b2905d62d7a953c3870d8a461493c8509253a0e743f88703254a39dc29488490d260f1c0d883c324de452c2858c750bad4a9663288dd0b2d4a7692e832109aa0b7c0a085d6a5371f245ff4feb96723fac57f5287a33a0b82932c0dd0185498e5ff87cb138e33545c98b1115e22ee45f684451ecd000e00189f0a3f3494c5a98dd915ad46160498e5724c923a64748a00a0db02541d743878ff21fac3f8838717f531de63b8b149d934a742eb4387a4f21fc483684051d9221241c383b7012a0a7414c828f230a1ee431b848f253649221c3cec924f21fc4836839d070e476e31c89b0870f0e1c93c8ec9004a0e74424906d226e3ff4386884923b61a4c0ae83c7002e1de493751db8f3e14a404351a58642279a764d2790fe20e1c83685091d920edc04a829d051e461451f87b9108a46942b391f8a34b41b41db80950cb60a6414e91a50ada1c34243841f190602f404651a58ada1bcc1fe804701c24692764d2790fe20e1c8368509080a476c94385671d92196c2888503248248fc42287b90776498a764c39d0c92167400d80171f8a26e48f0811512fa25c47eb89af06b20c747645287a47e49364228594a3b741b48ed87070df621147fe8f830b2a175c2b3924ca3b741b48ed92870ada12442d952878282175c72b83ff011e038494351db873a476c95184910e194a8e2c8858f18ca4a86084845f008d476e8e691db0b2d4a7e34d8b5ca53b05042b6529b8dfa4a6a836c09320d946163f880951cae175c8c28bfaa5371bcc93fc3fd08cd493673187d9252948ee3e48b78a30b0e1c04881410ada12441478299053a02543f8927923f2169c93784db230a10ca8fcca3f0f7249043e983bf05ba469680a8b5d16b22d8c5b08af7162a1ccc6e3518587fa1bcc38650e1a30a2ca251fc48f09b614ca1c3c7f9070d175631c85d483eb07d4139479d97c62fd434d923a8bab006c8fc43878fd649fc94090e1070e14243f8924d032a17549418491147e144c3ce87070dfe187a3cec5d50b1e1fc40ca83b5076e05043ce861f0dc6469494ad29506094696185929106422fe45fb901514e62d447288b56947f006c00b8a3f086d1e763f883b5076e1bf47c192990a261e7434692870642469294ccc650f264904182524d8fe249fc1c38509080a175c0ce83b7076a49f4192929909221c1c37f914b249a319294cd27f0fe20e1c2eb819d076a0edc284927d250210d421c801b00da18e42888bfb064a21143dc81f307760b6c927527d8fe249f294bc83f0f714a461e29290828302fc0a052958182043a93fd27f251d4a4e3ef929187861a5a947c7f117f54a365398802a5172144682926ca4ff49fc3f5829d0fe20a3c94085090e0e1ee421c884510861f54036927503e60b6c944d015169936065f18ba7172630045f68a871b022f5a943c7f11ced4a165418c00a50710d421c801f147d4a0624784db087149fe3f887eb24fb101491f527b851e0a748ce83bf09b61ee293cc7f116f949d6035806d0711438624383fd08691426284906d00320a5404290e10d8a073287bcb2917ce2c2c5c68b4515d643dc5d952718b0e119a836c19d032a41b2870c7f50fe2))))) (q (q (q (ReplayFast.packedGroup 6 0xc3407b8daaa267051c3f88f3ca17335c45fc87050dee1c045af8be7171a2c2c5d08bb316522bac85c83591ac912465d0923117f1051e3f587f10922138492586c5251e1c0c6a985690bfe051c5b09015250e2de20a3c5d90bfe051c943924e828f1f244e08ce916f6051c7644dfb96d237ec5b54ec9900a146e4288b4c89231fac3f8924b080a1fd4962928f0e061bd4248913325863b245668a35150a2d945ff8c0117da2c445c98b4b17ae0c5410182b50f922bc460a89c1138e01248d88391071e33a46698cd520c608ac2408c0b2036095428d8c1ca2671244925928f0dea1c0c96287f50fe21b148b28405255210c4035913324b32ffc963924ea26718dc2eb814118ea165c21d8bff17ea2fb45888b4b22661a8495787cea4672d94324cbf517da2c445a58f9b056a080c35092c1117d12463f8924b251e1bd438192c50fea1b1400884910c923b2492787f124964a3c38186f50922004436292c50c9210bc91946498862496431b864908d2493c0358e13064216d493a8593021207d2963cc01174e2f5c2f787c91382326c6748561258e201292cc43100d64aa492c85d718ea165c1848469012a086a248c7f124964a3c8b284050d8a1c0c37a842f092248ce92e8b7ca2cb1fc4202923324964a3c381843109b64aa43f886f5258a1fd4362840522ca4b365b28bff17ea2fb45888f9b165e0abc18d9293936632ba8b2d293018a05042eb862717da2e9c5c98bb91f3615748b2894aa59714342344f5f924e3d7a764c6370b323b2472b85070b1d4b2616f83cd05c14a4e2d89292a58f0d4c06282e08183030402152c58fea1fc492580931cae4aec94787030dea11a465c92c525872fb45888b4b04064b0a962c0931cae4aec008830903ee1bd438192c397fe2fd45f687c90d42271c960c99311554afe5b18b570bde2d42919cf9b24654af642492b6a577066c0c985d69f373e6c5d352b78c7a4adc2eb52b98cfe0f8295bc18b0d254ad65d78dd915cd0a065d98aeb168a3cc46cb423d868e0d0c140823ca5671dc441352b191c227e2763c1611d8d4abe4e389931b7d4ab659a8d7316814aae22286a1254f0ad472a502782d6409a952cf1915614a864bf81591b194a7615a8b46a3f347e4598529b817a010a679cbb7174a2cb46798aee827f04fc04552999c362c8294bc53b20754a560f481cd04c60b82949c2df05c249d41e883cf0d2d4a460d79102a5170d641a352858b2602f4705527b82820b82935cbb717d635cc5c84d719cca35c2108c3030602010c1088c64a4c7319418152358ef60a94937450997c62fd42848c00a3cb2cfc5a18ee714ed476e2eb868f03163b22834c1dd165940d615287b89a9717fc6a54ff1803a07ca7c1cb711c8e2dd2008c7f900213e0619382dc9ec318e42894f4f84062c2a73bc7010e0e10ca676cba7147e2ee2629cf81175900463fa80108bab158c62945d196c219d4595453999da1f22175c3151829004617585cf0021123e5888b2f1aca2bc21dac60500dd0046008928e876320145fc41f581ce0b82008c01105d6007c3f587f103ea109c1fe86c509c20e3420286f50e020ee430283b5076214e40738310876b0ee4302806f0042007c2ec848f0baa1a1c3418685076a1742545cba316c22fc45da8be9165614ec6e989b58d420abc82443b58faa165c0cc82fb076a0a9c1f28353109b21344028b63174a2ff45968aef055e2a2a426c9d71a1e4a6a2eac0210b1e17465ff8e1d0ba21754402835310a20a9c1ce9068891f2ffc073848e8bab2e946fd8bb6891f0b7c170830b0f962704674880718010ee6312924f01d305b47a7401183ea1b1417584e101d217fc2b485630c121fc42ea848f00220ec4188926a80231b1493680110771187e0499262891f17fc2b486c5091e0ec4188926c891f17fc2b486c509c249b400890eb05be174c17082f905f6030c13181cd091e26d22eac7f105d603a42b481f50bfe1b14380924f0baa0c441d845d58bfe493c27080110bfe15a45ff8e77091f18242ec82e106a6476a243cb5301ee2b5a074c1f50d8a0bac2708d5318a63fc4243848f0df21c0c3f887eb01d117465a892531b1903a6270838d01d20ec42e8816d0c4a0f1429c919d05b50f161e183c50d2917461d8838d0ba903a627085d102da189430f925d01d1187e4268695031e3d822e8c58f0c3e13842028f830c0a40d41ce839f0ba2144c4d85035909a1a540c781b29f07189491a8f4f82de0b8251fccb71ba507d63fa81f492630654061808a90a30d6458b41f585d6173c0fa47d5853a47920fac7f105d63d3c87586090ac615a42ff84e10bb2101449881f5083e1c1c51f83b9064e46744f782e303d2008a1dcc3b110a234120fac9310faa0bac2708f4f0ac61fc430490eb0bfe1764202843300422fec12686fb1f0640d415388450fbe34941dc81f4a06b0ed41d8819918de28fe80a8b5d16b22d8c284c7330a1124c63f882eb1e9e1014304923e8fab0bac27090451e9e158c3f8858f0c1243ac2ff85d9080a0254048829d05320a3c51f927b003e008420f86f3247e1f54498884520ad1f561d8870b0f721f5481a527b85d63d3c2ff84e10ac61fc48758609080a10cc91f870724f60ec49428d2524d94a161d8828f052a0efc1e2827324da07a44f7808ca4f70e7494552738dfa2fea931c095076d) (q (ReplayFast.packedGroup 6 0x2fec3818b9316221fd43f58c0117fe16dc76886c102024abc5978b7d0642450c82f90eb142615c476f80c503da2bc48a580eb2369417e36085b71da22ffc3f58c0116221fd43818bf517262fb43508a35159a2e9c3e489c1138e33a46698993242e417c5eb85ef20362004398873b0e721b3c44081cf11d60a8c7728af0a0bf2ffc3818b930f92272468a89bf11de1b042db8ed10fd6300458892af165e1fd40808b7d0642450c5f6926d076a4adc5dc8f9b20be323a95bc84906422c4431b8af101321a4c18f8049229606840758120a55f0c6c3e58c3113814a0e0758304a4db2124190852f0f6214a48ce91e107b9490e8f08302a28701b48a1523b96122d0c4368be4a2671a8c36b4e8d8f962d1418a8b0a9863346c6748e1b18c61cc461842ef888a0bbc7464a1381c6284a28fc2e7128e147a0bdc18502f542861ac82af0681403e4448c158d4a428244fc31b201d09ee100827a82f705ec090451f88fa11fc264851e82032fb45fa86a117262c445ff8a85146a2b349618b4b0aea0ad418a8203182a1f2c1c8838f1382271c4df89b319a6264c609925f1b7e0bd43b3843f01724874041888910b223ac44f82391116074408082a31ed91b063608010a173034c18c811ea0bf189c6b94fd78efe0a9414f4f35972211145db4e1f8d4236fa6ffc77d0f7137ee3be88269517148c3dc4a13a1d615c2426c0171fad1a1629d8e1e876b18041da46258036319450945cf872e44b2284c5ff0ad510e62d9856a85c7074c15881fd1115051e82b806e828305042708011028e1bdc37f86fb087210cc2b485ff00421fc43fc927924da093619389e683eb1a6c5ee41478fe21fac00884050fea3cd491f40118fd6101400887f5028217643f8850880231fac3f8824d028213840a392430ff244cc1fe8021003e1b142e7801105c61a143128b77109a42e48ce81f4909b211c192859506021a1c032821a8d0b1814074926c8773063484242e39b76163c31287d902da05bc171926c849b1fac3fc913308421c3c3f887f5028e1fe489986c50b9e050400884050bb21a146fd802109c20ee4302806f049a0d4c8ce8dff13ae343c3e48a8a849b0a9c42483e104e61a2c126829720ad1a16270801f07fa163c91d85d907721a141a9919d10990ee627083b88d0b1814343868520be01ba91dd23b25062dea91dc9d71a1e48ea941c5d91d92201c07481f4a503080c92f4dff900a37fa6fdcdfb16f149ee34583e0a4b32bf41018b369ec314a47b052498d32217a0a3c7f1028d182635086da828f050430485d9080a051c3fa8508828f109c0a344398dee1bfc21c52438e021c1c21c401596162fe45ee8b5f16522bac0ee8319002933b65ed92431c9932e68ce83e08f3b33b45ff45cf8b9e0502211d2af0f910506008814702821fd43ce928f07fe1fc401087f90bae0ff438087070df6108c94180912576086c65c83090e0e1bec9194ec7a4922cb2739c843256d108e1ff80210bae007c0ae842324f21c044228e731d5e15b43ec8ec707be0f8c134806e8f3b1fc43ce8bfaa4932e445d28b0f17c22f5454f8aeea2d72e845d98b4514f62baa1b2cb8b16122ec45938b9f06ca2ba23cec7eb0f3944b615283e09ce74674193912d1ce51e760a08011028e007c3fa879d0ff249e437d87070e0221148b587f11b0145ae202916b0b3a299c3f8924919e2493a8b5c7f10fbe4296193924e8f3b051c3fa801102821fe43f886fb0c6e210c31e87070e02007c3ce867b214a10e403581b30b2a48ca852c01f0ada05948b581b28f3b1fc437d863710861c1c380879d25021a5c3ec8a67060648ca3cec8430b4e15b434b87b124f2409c8b54141a51e051c92c87eb0fe21fd4008840502821e74381923e8f3b1fac3f887f5080a48fc1ff87f100421fd43fc85d707fa007c36286f5249e1e7404892bb043632e4966479da14a49ea0a0d259028e007c1ff815d02821fc43fa801125a249e420292bd259e136c8ce879c8f5f1ebc34752d18bae1fe40ae90a5259e49e20a0c011028e007c01083ff07fa49643fa87f90d8a108421386f50fe2175c0ae81410b2e4aec8528b7d259f21241f087b10d2505062eb814101224aec10d92cd86124b0a0a0d0a502824b3a92cc7eb24b24a3a93ec1cf24b949660a387f90fe21fd492c87f524f9496600884050d8a108421384250dea49643138637259a4b444df923aa5a323bc5c98bb917da3e6c6b952cd8c6e007c96881b101ce4a1c96652d18c7a18dc968919d2599365659b8d9515b94b46424863907c20a9400d52cf85c24b32963cb1b03ba2bf2962c0f71b3d4b0629d8d72a497140c28887b8a4632ca45d98ba109222d148548aeaa3b72d0c5d88a7b15d1438615487b8a06b1dfc4199034a0d30c3402480f71975352e8348b0e991f212464741478ff2051a603cb710e662dd248cc7d91cf110d63c58c071b85051e3f587f1028e24646a58147086a44cc3f88011251e493c3838e7700da101493c8845064e1f7c2b3859d05be204483f87f52491352e0a38435226610146a586fb0fea476c93c802521c1476e2d390c524f1352e0a384350b4e44cc6a587f1080a4a3c3838e7710863ff403584db23b61fd48438025249110d60a39133086a1c1c94751db8c6e476a72bc5d70d1a13fc72b516597722fb45888b93165e2d2c57882030092) (ReplayFast.packedGroup 6 0x2ee45eb8b651726493c208832313de27fc5be4411888a2b345428a3516222d2c535861f056a263c4c98411081222fc6908ce90a8e406c4e749ff864e49b44c788ab03ee31bc4ff907e9caf49b44c74d7596ca16746ba8a8716222df459785951fae2d2a6bace3d16f9356e0ae80110e021fc43838d809a8b384c0e790e695672e9c5c98be3082648aa0aec15d24f1187e6ad878a82bb004438087070c3e05745598b5b160e2f645f28b9d175e2e245f587330b42431c2098595164a35145a04ab382ba00443f88ab302ba0044380861f0fe21c1c5dc90c71b7610ec6008be319da356c5c98413248d356e4c08c5d14d533b65a88b9f166e2e6c57e8b1b0e663f5a559c5950b422ee248cc4690332093600f810c82bb0044380861f0fe237a43838575049a05749198b5b17b22f945ce8b8917d64a5c29484130e6614ec192878b207635d44c482af018a329c59282dd1ba60ef42ec90b68c3f17fc2d3856d218a15ac7578e5682bb1fc42ba80110e021c1c1268ced24663004008870702ba2e4c2ca83250e0237a42228ba70a76217c4c78995122a1604075914b060a00740e3891915662d647818b2282bb14a42ba80110e0e1d9430f8601095a42dc0ae8f61003e11aa126cde924fa2d6c5ec8be5173a2e245f5929708261ccc29d8325207635d415780c506060c045928d5b049949f66768b93064a11146f48ba70a763c8e79192cf213948ce5dc8de919da0e741cf91e11f8a26e400c8017003604544e289a912e226bc157853b08261ccc81d4ced8aea48ca559cde910be263c6908ba708262a0a30fc0110c3e009429487011bd21c1c5d3853b17c62e4c2098ab30bb21a4c0d883bd078e01bc93792e50e62491c81d8d75185a276459782c310052ace2098ab31c9a49f467652979bd22d6c5f2929717d54bfe133826d07c132de65b8dcea52f2f645ce8baf17122d043998413056a4a5a97ec30d16554bee07b831305e94be6351885c8f3b03543ce52f787460e9442652f583de1b3a979cbb118562ba2836c09320d94aee26692baa5e32c8c34c8b24a5df143c2858403011d1e3e04980910f1d099613282488c5f1a8c3528859154618bc2bd52eda4aa3ecc5a252eb87460e944dc43cb93ae0f2a008c7f1002148fe3bf923d8746209a8aecb5124b23bdc59b507d9fd62bfc18a8b389b2b2e7492c8d94a0bf04541ac8fc49faf0ad41ac915c9f670ad44a44e118efe3192519c9bf1826271c4c989c1062a080c15a8a329b6f0c6c50b4ab995724b6c5504aa78032006c4b842ed8db60bb446043af812602543be83af104d284e0d8869292df01a4509489387463f5a3cec0cd154d17f634c8c59154e1ada10fc2930396087a284c7c30ab500460088bfa882f016c4b785fc876b05940b382dc86731804295868c80231fac008410181660362008cc01076a04045f18bed0d322ffc3868b1108de1fe45b28b7d0022105c2a78338882f2f5c5b28bff0f3a2e9a008cbe317da1a6431b86390c7a14c44d884171b6e224c3e789c11a420044284489397722fb45428a35159a16dc5d38f9b11261f3a6dbc31f15e1224e34c89c1138e26fc4e48d2119d225244c988ef0cc24adc87982bd11261034404835d139d105e1528731150e1dd493743b58fd636dc1da854f0ff22d94600810117c62fb434c8bff0e1a2c44237833995e21f2418f89c11a4219843fa8bd7180233a480d899b17fe28d45668a8717ea48fc76588010be621f448e89a7082e1ca41f68339129136de1da8b7d0202212482f870c876b1fe45b28c0102022ffc5d383b517ae1e762f78db6876b0ed43fc8b6518022df408085b710922e9c5f18bed0d322ffc5428a35159a1c3458885310d1a2bc42cf831f17723e6c3e789c1138e26fc4e48d21193625244c988ef256e198415d88930f3a373c20680d11b12362a449c69912920aec15e8d21256e17e46c5893725d6306c3c58892876b1fe45b28c0117fe17641da8fb3165d0ed62ec87f916ca30040808bff076a36de3e489c119d220145eb8ba717fe1f244e08ce920362f8c5f686991a424adc51a8acd06b6362c4908801138e264c64d89bf150a1c34588846f1b6e48f42068d8903fa0aec80488a921a213e429d844a9b133d249078c1a876b2df41da82a70c02467442485d9174e1fe45b2810117c62fb434c8bff0e1a2c442988d89035e1a1c578804f063e1f3c4e089c71a42326c4c98011092a10ec53586d706424af43b28bb924de373c062907c9b131a5442a83e50b3e2d2c6c48f9b1c214bae206855112920af415d8c1a9ee706747b952e9855e2302973c94b1afd36f615287751b794b96190806d05ba497407380bd03d2452a8c4c67b23110dee3ad837b102d26de00d89b68aab348468d855512914b8e00e80e6a5c30b144bf52df96ae0abc59052dd8142027433752db8142026c554844508fd4b6660487bf1ba94b5e162855ca03317e480c52d5964e0d645ae50118e7e4042969c8011c364afa968c32106014b3e0fb83009fb3005c7ec52cd8a5a139a961c1d5045936de0ea86b50ac236340ab8db6a1df43bc34952bd8642116422a91e1148e084295dc4d10d6d37e601f803d0db5376e1b08dda8a1316942844011880a37e400852b7882a1cf435b52af8fd62faa936cd2119d235da875c5310b3e1a3282fc5ff226d1b060ee90e68203))) (q (q (ReplayFast.packedGroup 6 0x326c6748807129129ee0e3821a8cc74c0c2478a7b0cc53c8e42482a50e8a1dd43da4a7b8c762ffa331c48f17d23edc331848fa6064c2c2478a7b16b61a849874a7b8c7618e431e86271e461fac7e28beb06b22f9c0528baf173a211c31382a515ce29ec5a083251f9e0e746f4868107c53f163f587c10d321a845d38fc51fd22fe41ac8bb3171a4b044ac8d1b161635945754fe9a3b62f845d68b8715ca0d6496089591a3635945824fc58b5633248268bf906b245aa791cb730d423fa2247c48f255e2e745d7853b16b60abc46088ed06b22b9c6b28b06891f4c0c98586390c7a189c2478b4d16a23f149298b53057e4c6c5a78445234635c4192839d1e454c6e6648b5e891f1fac1579303261618ec31c8627174e123c5db853b118a24549608b9117f23326383931a891f18ec5d38359055e0afc7cd8cc9091d4c7672a844517254c6e2d58531009e33ba8edcfcf0fea476a98ccdeb1d99476e5f9835923b54c5e3dd8e719ce21ed2985d30b262b1fc45b253139afe2bc2988caf11bb22d2a4d4c017003600644d445fd9f5e17f226fc4df0a6d4c2e15f8850a60b15142238e54a607019c980c7f117fd3ede3508fb68cc72e8c3318b60a49303542f8855aa37703542ad466397a62ed429d92490cc518be3df862e9d27042c74943ff87fe46ea8f1c01d26053b761d58edca33f14f48cf428b86e20a2a88fcf19223d273e35f89cea3770ff48f151898cfe4622108c3210421319e04f8c669dbb1e2476e509b82da46ea6d1c8451b452b0e3278ac29b7b080c84d46818d0236f290bc6a1242d383e4248e0ea2431bf48904e43855e390a171c6a505c546163ad9184a5170abc94550cb89ca432a7cac2171f290dee41f837aa47f20cc91f52b586423432938c50d24e145262b49148a27f09c489f5249855e17bc923d0ab0ce944363b4820924bd4296057823c9fbf42ac7644f31a56a2d0274bd30117c537c63de85050a65019e3f580669b370b2c97488ec9ab73a5c5ca406780ce411c6ad85a10fb6210c9474c37986e1b726adcd5b24f21fc48524d5b8fe2411c3ee8fdf24f1201e4038c3290f3151c43c4d3f83da4512033d04724f2019c193912517f6411c93c8c9100cd192627086c880cf49e482380670c92218c4178c879f9e2fea324d279190e19243f88c008c931fc45fd87f10fea2ee43f888470c9133b66df8ad08c9335c45b28ba7165e2d2c3248af106b216ac298830f221a3272643c7f116ca21463f8901488ef07b46244067990e019c23b85a1208e31ac5fc447780ce2f845d28beb16c6321c8238bb708ee211c6768b9117f2214415a8863169133b64238da317f111de0338ba516c6321c8238bf9176e2f845f5884308ee2e4442882b5055e2d245298b2c90a314ec34c885088ef16ac6f84067990e411c0338ced1b76168421d8477108e431c3f28325248e2f9a676c06717ba019c5af806717ce321c23b8847208e218c34c80671e621a646438477108e019c82385ab0fca0c2c1938d7124aa2ca43e288f7142e2c2a529c3230fb911de5bb8067990e411c4219249061633b403383251b460c9c6738d7108ee2d6459f8bad16462b945c380f706b2366a23bcd711ab611dc9298b1515ee2b5c9838b4e88ef1a6423b8b81163a4c2c57f44778d3214ec4608949260a2604476892b12b2263c98892b71a7e294c55c902d192a11dc90e8afb1f962c626adcbaf164a2c1c57393091711019e6438843208e019c2d087da80cf321c9248ced1086411c6ad832300ce2d649298b1515ee2b5c9838a2f169d019e5b88c871086411c3ed92491ab6321c2d5832319da0c2c0338b169ab72d345b98b71190e4c4c34c90471c92356c6f8c8430a621a5434681690366024c6f853138d32321c2d587f11ab54c4629d8699129223ec4c78c2b08ee2cd2676cb9d16d20c9419387f519d94c2629d93078632018a6adcf9b17262ee45788b4b088a356a982c69915b62b7c29d88519f5a11da033c2af10a22dac56c806716cd4926643904724914b961878ad8a493210c3ee4c5f97ce2ca45a28b0b0d32285c62f886c990f1fc46438bfa9beb09b40374c8796fa411c4229311190e0c2c192930717ae35c46fa87db260a168c76385ef25c937d69828c010bde4c2223bc53b0d3222fc6168413249211dc35b87651be9321e8238c86a623411c648415f817e057c0734c338f8630cc16e4ff19fe2039a987c7f516b94c3634c841325d94c2e1ac8df6a5cb40549728b58a61335c4982901524a62c5463b8ca115ad4c1e80a8b5aa60b40545a850478fd6411a981c10922954c065978b9316222a7c57852eda0921562972c699202a37445a88af7169e31dc5ab8ad708262a7c3e18e4ca59f0c3418c8ad4a52f3eb442f527d99d22022923cbdd0d322e845858bdd168a2bac59481dd18c3034c6305233864e3902915c091073e42de10d907ea08f1fc48235091a536279a834c4131725411e0ae8bfa9ec3099c13482e09e632d7c5d992551e622bac5a28d9725da2562553c017154d36a60e78da882bb1fd40ae4d75863242426adc2b5216527fe48a88c493df2bf459b925916364b1c8348adc80af104c16e82db018a073c02b461f838e0112208d04715fd08468f0821082bb0574008884524f105763f88bed0fe230046ad815d0fe200443808de90e0e2f8c5fa8a871aea) (ReplayFast.packedGroup 6 0x21a46cb40458df601149328a530fb6342c9f285a90b5643029f2d1ab08ce352410c8fb6a1831bec9328a531a161f6c0228c910b5a12246a4821919f22df26a4d33f1a91342e860938c808b1bec0228cbd27ca342c89180171596117499f8cb5262e4996415920d8df647466488b7c86e30dc41a84d0b8df632f48d18c910122041c154920d1a1649947538f5123a14f9637d8c910dd64f8e3bb8b7ca4cb04c49324d0b8c86342a9f0c05d0245483608386e7043248340ce8cf0a7bf190434653dda0d623740499072a7b74f6c83953d98b3a4f62835c59d20d54f669eb93d920d741ac62753d98b3a4f649edc093033623748cb53d9a0e604342b6801f0c2e10ca9ebc56f01ca02f400f92cb989e4b2c2c953d5944e2f229e9c1f71b3d4f464778a26a79f07bc03753cd906e0a446f888170fba099c1e682a8a79700849e4c1c71e754f1e3a98d46a78b10fc2218c0c822f0ab44c0898b182621c447b8d9f0452045c1664d13908a344a826c5e120994f0e0be8bc717aa176c5d253c1a17a1a9c3a053bfa1020ac43a093bd8d5225226d4cda90ab9142e28584b8a777066c32a4c43873e310a9dcc4570842125a67accf50035372e34c8dcaa76f0ef416e465b89c6125a32ac6550fe2196a9dac53d0a762ea2290c45b0a42125a9d9d12917654ec63f88655104d107622b841ca75f0c7415980c905990b0669090e703ae1d44674869b1c8e370c95d82c106c2252443e8e2d1fb94eb637c86c8983302c40ab8c18a7572df44c18bfaa74f0c9c7764291a7521b2404a8291274e1eca9d4c6c90a0a1ef49d3c48d1ea14e9629e8bc8a747210c5fd53a191de1bbc21d8d96a73f2d847218b2aa73b10ec0fb86de82f305e40bb82f2a0d32e9c8348be2a7374e0c5d153998e721cec43e49af8036005c00c89aea72f2be418f8ad898433084178539596d23aa42ac539380364d3a9c8c9150b014e3e3ab87b6a71b1bd4374538b880a15823cecc9b1a361e742ac52b390664aca9c4c1cb04314c8e101822a8ec31b249918760a70b21f46c5885d270a03ec142426184c2091a9c3c5ed194636c288ec03f007644745305385910a306c07d84f6a7072e3c2098bde981f2e646078bcaa7032dd451d8b32a6ff0ad486846318c6243b29bec6f722450e2e1ee83e323064674138816707153d5e1a98f56a6f7368457653798d3636829bbc32323254dd65da92a7168d4dce97489bea6e349fc7aa536f91f6367a9b6c21719f140ce548903315194b165db8aef165a2d2418e92c4a6d71be4991536983da1b3a98fd31f17f14d9e5f9869b17c14d9622b8402a6c7013c24b53058d464c124d6c9ad0ed54d860f586caa6bf0a9498b535d97c22cb45498b0ea5334a645ab535b97e22f7c3998bfca6b320ac7935357856a4d429aacb7315b22dac5b38af926a22cca19fc705067d4d4e9a884450f7e365a9a8c44504060c4c07b8d9d1b7d44f637d913ca69f119c891443198923d540f8806d086146e68dc89e6a69b1cc43649276a27b1ddc89e534b8f0e11843745349908a218a9a3c2170dd94d166ab8018a6873e6c99853418a1a1444374533f85220a34375467d8cf219f43ed429785260a5c3754ecd96462eb459f8ecd15c949565948ba124aa2f745758b0b260e2e3299ec4651b754c4e5d3931317714cee34187daa66b439c99a533983ba2c2a99bd123010a310c3754045808a011c37753359f122e2a999cb23055a2cfa998cba717262cbc5888af1260e2f8a997c6ef0dd20a6c3c851238dde2b2c374450b8a16141c3744fb78dd6143c37740678fe2019a247c5010d29019e8ef848f0c6e1fe4033463b8d421c92247d1df0f8e2fec3fc848f1f6e448c4c1863b16c90d961b28bdaa6132edc5d28be117222cb4587930915dd4cb65b48b7316d62d9c46c8b70a65700847aa532985ba01bc993c16507c94c9699186c909b201ba711c2ad1c454c8e366826f0d91477e3f886629b032114192926300be477a331cb7d0cc63604990d19917f536063fa87eb1b022df45fd87f91306493a98fcb5f06b22ca2931c2a5073a498a72fc4e51cbd307e5128a75157a307a98eca1d14da2ad460f476189ca1d8298dc30f130d4c3e3de87b305220aa2763cba515de3b1c5968be1161e2e44985c7c3260d4c0e3998b26a603235c36445378936126426d8536a5832d945d38bd7165e0abc74b52af80860114182526387c60f740b381b49fdb3fb44025049a09235f2482c53b12093a263aa8e88a3b701ac0348760a34701a40f78c4aa2671b3c0a086ca8cc71f1c3fc86628753017c63283a9221521d62239132809b21d46c5804d03b208b28b5c7011f7141360d28668999300fc01d803d21391e763ce82c88c77019c31d8bfb00ce18ec5f680670c7a18e4826863b19922e9a826c327108e41348f083010cf601949314cc980ce18ec5dc80670c72332431d86270a762f8c5c98b4b1f8b1a647e2512380ce18ec5974fb780ce18ec5be46638cc64c02656c5ef193633a46569122956723ec17a4663a2d61fc45fd866324f22acc7db87f10d32260c5f1516f81ee298a559cab322d71fc45f64ab39f6e1fc45fd87f116ca21143f887eb22d63f3c43187070fea2acc600516b8fe22ee48b5853b0fe2019c3138c910e0e2d2c15a931ca2d71fc45d34fe9931e36fa7e2c2b522dd3ede4288b14900f)) (q (ReplayFast.packedGroup 6 0x25c4e287f1155e00bc42687c9138233a48848c9b220a055c2f2880104be2444020853d1b1a133c44089a11b1622bc43e893f0d5a00dc19883a903020fac55b89b30e81025e3f389b90fe6011e3f88aaf0036006400b8c65008e26ec1778cc3139a150c05187f1155e18942f585e90036005c00c8965005e213410889c11a363f640208911006e319402f913d1a72045482f80971e9a318c7ed897d129221f40e980c925f1189600d801700322594017884d042227046748c650cea26f469c811485df00bc4268211138233a43f88aaf18ca006c00c8017136e31fc4de8d3920bd011e00d801700322594017884d042227244bc89bf1826270467487f1155e1b4c7ec80470082244401b8c65062a080c77b8391071e0bbc4e68cc3190618944db8a431352189c63f835b223d0bbe18a89bf1826080c77b838f07220ad44778c8b201e28ca13dc9bf1826080c18a89c713261b643e082f505e2060c35186dd201223bc66982ef01ee03ec5518c1b205609ea876c5430c6a43b289ec30b062a44f44dd46f1a5d21bc2a0ec5cb098e2002a0dc5db0a7a3282957c1a3223d220e1578543025603c40649079110623d28aacd15122a04842bf81a10c4e4212017c019002e006c0178022a27b0e841834e0b8fde26ba017c02f01452a9e8aa92ec805f4abc88580190036005c42289b10fe244f455780a51c16324408a82ad005e273466687e7138a26e429e85e5233226a49868431154d00be4d88e0b192204543f88aaf255e442c00c801b002e011c017941b1352505c8ca89b7138a25f42ed86292151506e4d88e0b19220454957910b227a02947ec8deb12f9382e00d8019002e3f64957910b136244f405282030fe22abc3838701135225c434c8e0b139a11142a1909d01ee25f2705c9b1227a029400d8019002e1c044b886990e0e26a4957910b0fe22abc3f38e0b1372271429e85e508264bb47268097056a073c08a8ed312c94d4e37d81a69bd7080c18682ad01ee4d4c6f58d9ea83316a468952af8036006400b80a3064a4aba705c59d1c15505e2d587072119297e2958a5e92d314c424a42118f9a028c00d8019002e25a400d8019002e3cb418a8115042226eaa0ac5450d4e2522a09c56f09c2398aa08c7f316c5315e0cd8c57021d503e0b78622a81b136c2708692a7eb2e9c2f78c00a62f4c5c9fa91d89ce3352499f877b1ce1502e2c6819b22455026068855aa80f0c9c83f8cc5280b085405e540389122f1a829d0530ddd5006346869527ff05a40d953fd8a1e126a9fdc4a30ece1c8a9e0c7cf187e439a8c0caad0fe22b32058cce9193614f488488010ab2097c0ab84cf1b16219402d8899123e268c9fe80b101ae0b0c9fd93c1129102c600580b123014ff664d853d0ab2133c49f8413080e1d049fd80d7016202bc4a48719233d4fee64d8559099e3ebc9df8c1aa7f318a4735cb4b0fe22cea3c6cf3908c63a9c37b878d038e10c2244d3b50df632445b78e6b0c4e48348e88323276a1bec648882b1c921ddc4138d070fe641b499b809123b2122498b93f58a6601b41544e6b8df632445be86fb1922011416a93f51cd61fbc7c14e6b90561fc44eb894f16d6399c6668e6b16e14fd616a86fb19224fd457887f110561ddc570854327f2275c4ed892512f215ec332843b0a2a1bb48ec828d0f754fe6578804515ca0b5472393f78fde2ba29fad1d106460b5402286fb19222df459987f110561ddc07b93f516da44a433289590a2a33a43d987311d314fd64ba8ce912ee24943fe8eeb1c1210ec40081a727e74e543f89392a7e301a431053ef9c122b929f6c23706814fae3fb8b50921f243c4ac53e5842a2b3e5678300a4f3071c05e51d18df64d648e851b98bbe2dea771cee31801441e5d58bb70bbe2ea205ec9e7017a46e2861d091003e299a16ac5d927d60b5437d8c9116f64f942ef86fb19222db437d8c9124f1394e01083fd21850b5602286fb192236bc88388370b521d6c1bf82d51026425c98784db0ae11d6e41b88170eb6347c3ac80e30ae2394c0108432a7d74ed490687f10fce4f0a9f4c94722294f9e5cc8c0f0ab14f9637d8c91276a2dba9f1cbab0a762e629dac6fb1086294c9da802123a2210c37d87770dd6086414c8d490cfa209a7cdcf9b0fe221a29dac6fb10861f6c2d58cb519224f8c739c46723560254739486990d24ed45ca53e38df632449f186e8a7573b9c5a442f79dee121c17b5395950e30029c9cbbd178e1ccc5e05265949e2ea2747d1050aba342e5c8841317c10b4e073816d102d011602282d32719011602288431a15011637d804503da1b346ab802119221f6c2428c49199a46ac2338e738ef24762685c04503da13f43a987310df634fc62580e9192220ac3eb87971a161e340718e629a1703a468580e30ad9342e366840518022f5c5d38f9b0bde4e52022d265008921a69da8e8e8803115c68541ad8ae244fc16e4045808a1bec6488a530fb6342c22b8461035a169c7a88d4923b20b4e3bb93aa835b011437d8a531a161f741fe86cd0d92235c3a9873105a60b5c8b584610802115c21d87db1a9e16b49f286eb0eee1dec3cc9393035a39cc3fd813302e217646008b4b17723e6c4348af09ce7181473953e5808a1bec5298d0b08ae1f6c6a785ad1922086437382991a9219f44138b7ca1832dec2f28b6890d3) (ReplayFast.packedGroup 6 0x2c442ba8b930fba333c431830b165e2d2c6968af10092034c07b9165023e36ac45181f7274130963f58bc90cbe15d42a7883b0fd22fd46128b9316224cf45f686a1144e11144ae8bfb13263f3c6df8b4aa67b16b46394c258fd62f2431485db0aea153c41d8705199e218c6128b2ea1fb00746e090fd0a1e1e4299dc5a50b3e3e6a997c18f031a0c2272cc3591cb14ca615a90951ded293e2bd85810c52293a98dc5db17914be615a930c93d725dc4ba894f19d23a3c4f59108a52f1fbc5f7522b971a39a45ee45fd9a42326c2fe50a796422eac8538ae2a3c7194400b49538d420ab44a951cb9ac635328dfcf3f1651037e06f808aa27b0ab498d50b79a6e3c423e9c323229602440cc90b6896b1f642ce80990dee019c3e991e31c2648ac8a5808b03de1b142c58403223644f41d084b4a27b41fc8d083e2a2370ed40da44b5872a47841ce84b5095646b43fd90972651444e29e91050ab2375406880cb2225284e4248a128d471fd425b872e8cdb1a8c3364041874a0e8c020510f877a472a885c6432235438e23190dd8b1e18fc2c9940b0b1d423681291bea0bf1b2c36481ef085e01ba81ec0e30c2215b2778c021084e3bc2815c6f91fb5403e13781f29fb74d0489146bf8d7e28726d3d1050bca369a7ecc399002d3bc68f786e925de4cba72ec69b17dd22e62cb859108ba16d2046c19d1cb9022e045808c811f22e40d4408d811e023400b4e0b8bca134a6e6c7f716c934be3a4852f0f6532368c1839907c1320e06981dd061a0ab44c38c991445198e5a58bed0aea21145788663174e34bc66694191a4a1f7c3808b9316222cbc9eb830b17c60124101840503ba396a331cb4b056a2fb45eb88450a9e198c5e4853d0bb6320c5978e6713062e4c9868be29907176c29e82b5061e412454b86a11e2e3002612cf9b17724c4c612931098cb2e8c2f28bc4985f1dec3bc801698431a4c34885310b61306681e85969807116c76d4ab78d364fda559cadf15fe2e045ca93071759290e4178862939b1efc01f803b0b0927165a982b5167126f69ef8cc30c82184408590e2937315ac2b684291353038c037402f96ee14dc017897196f61c663f38b7c805f00bc5ba81878fde2df2017cc03030e35ac01741878ffa26a45b585d92182177c5b78db5030e2df2279cc2f0f95061e2cc8831198619043488107831a41ca017c02f18062ccc54e8a55140a200439d873916fa1fcc5a682b50f96270449f89490ebe1aa438c8f210b9500be0178b4d0fe62df2017c7c313522dac6018b3316fa1fc43f387ef16da2dec29e8b69030e2d9c01787cb138226fc6748c13020e2dbc6618c8d1375041e2ef8e991f061cc46a3402f93522dac5be818716ce26c45b987f116da13cc3f78b750fce2dec6018a9d14aa281440f877d0efe20642c78591005e25c422a810716de26f40db89b893631ddc7d3418796fa1fbc5ba87e716f61fc45b689a916d6300c5998a9d14aa28144d8838d07220e3c0c38b730eee26ec5b785df0f9a27044e48ce912f23a6480d8c7f0e761ce488f8c1d0c5648724ddc8310c82209a0c3c9b1071a2df43f88b6d0a7a2da43df89a916d6300c3e589c71326061c4dbc8310b3219042c78dcd104d061e60187cb139225e44e38993138233a459989b1071e0e445be87ef16ea1f9c5bd87f116da1efc54e8a55140a2dbc2ef8e99203631fc39d8739223e061c6df8af893632df43f38b7b136e1fc45b6853d16d21fbc5ba87c313522dac6018b33153a29545028ef705e626c40758b731986081c5b789b98f9638b42ef89c11b0633a41ae93991d3126de601893c93632df43bb87f116da14f45b487ef16ea1f9c5bd87c313522dac6018b331dee0bcc0fb80eb1e26330c5b88b6f0f9633ac43949a98a6e26a46018b33153a2954502854316fa1fcc3f78b4d16ea0ad44a4875f13661a6c3548b7316e21ddc37a938d08761f3485189bf01f6304c4778859184215ec319921c9353300c65740e588d2237400f80e492fb14c44be49a1876a06ca4bec64112e24f7c34a809127fd25c629887f30b3e19041d789658b221a540c680169223071c10c48398dfa20e2426c0eb156520e63bb8d4923b11d060758cc28c4b14f4684453796fa1fc45b644f38a8614f45b5859b16d10ea638c85c485df194432780408423190415f882d0b424cf46dd87db0fbe421437083290786209a08ac543252d029641687da81470eb400b408790721e7c99d402389c615aa00dc32305b900667788536802f006400b801b004626c402080a50eee021a04bc5f70e722002023c0490a3d010601789b0806f1694846402f805e2134632801b0032005c3f88aaf012e25c402087cf138233a401b85430a7a27344e28cc3136e1f9c4dc88731c1501067ec802f109a319400d801900be005c89e80a2806f006c00c8017012e25c43f389b91a4200dc8738e0a806f006c00c8017012e25c434c87f1155e1f9c4dc89491a423f643308ce919360104488803703aa04544e2910f0752011a08ac5e5220a4adc2ac840d0d6a306440440978032006c00b90dd005e21347ec80190036005c04b89c50f9226fc60989c1127e33a464d87f1155e14f40208911006e319402f85e5220a44244008d8d02ae097c2678c1d022a25944de8625227a442c1018ef7066e48748cf84f30b8d045600c801b002e)))) (q (q (ReplayFast.packedGroup 6 0x3e5437d87e717da1fac62088370e321654859859d0b4e1f9c77c8f950fda1fa404382d328621c1c5c986fb1bd22cbc5b292ef122a35cc5dc42d398821c6419288370b2a1fac7ca80870eb60de42188817188a510c73c8811203e0b4a977c2af118947062228e291ae531068e08f950df631049778b9d0eb62dca977c7e716963104859875b1f2a1c1c5b387e70fda3e5437d80870fd24bbc9ab475b906e3e5438380870eb54d5e6f48b1117722d949ab8af0a5df42cc3f3943516f942ce8e0943a98831fb47ca86fb18821f9c5f64c419ae24bbc8e094311f2a1c1c34c90b316fe2bf456e8b1b258e496418c8c40a1674bbc34c8d7128623e5438386fb010e4f648598b351672111445f89930fce29aa859cf950df61c1c04393d925de1a646b89431288a2bec57f8ad1088a42caa22cf950df61c1c04393d925de1a646b89431040651145c08b1915b603dc186909505e951167ca87070df6021c9ec92ef0d3235c4a228ad328974d4458e5445a5de1a646b8943103ba0c34a2294498fce2bc2a22c2031883012462051c1a8623e5438380870a9e1f9c8e09330a61b4c3458c51c19f2a1c642a787eb010e20dc19383790862205c16e82db1a4a510c73c81f3003a4702533c303060251145335447821e0a6ca22c01d0435510e3438e30a883184c655543f8a7a400aa1ec7e7179150ee3f38ba6a8631faca1887e7091950e65df853d173950de5de853d173539e603680690c3a0dea169d2b508620b4c73c54318fd61c643f39431106e16542ce93a4a8631c643f58f950e0e1bec0438837286250cca1a8b1d0eb70c9c692837905ba15943ad54359f2a1c1c37d80870b3a38f49ec54338f861efc2a18b8316022b8459d9351177d50c63f387eb1f2a1c1c37d8087057e4f649d253a99672150c59d53a59772150c5e453799bd22522977c08725831f9c5f15227922a35ca7d4d2ef16753e563f388370fba489c3f587e7106e1f6c7ca859d0b4e3be43ee80871f520c94960530f92b23822960c7e90fda1f9c8018be317722fd45b28af116964a262a193789f5320dc3ed8f950b4e1fb43f392889f2b20dc3ee87e7244e20dc3ed92c11f521fb47ca52ef977a2e0c5808b1f15c2320c5cb52c19f521fac3f3808710d24b049984ab395662c72031cb1516a22d6457b8063169d4b0641b87dd0fce489a7d4c8370fba1f9c7d49227864e2df27d4c83713f61f7418587ed0fce021c8018b2f17c62f5c0828af116222e9c0ee941a9f2b021c2d087e725813e2e57b82af15e53a5e4768e4e8187030c0454ca19f522c8a41ec3a507c104165b282af165d010e08280428d072f5c74b8ba6891b4e945d340878e0220dc3ed848d010e1c043a986cb04ce073c3648405106e1fac3f487e70fda20f43ee830b03e20a440108325079a35c440b85d90ac6354c2d182a91df221a43418f8b25da328459386a116493e2e5a88b95166e49446d0468395ba2ba457386a125d9123604387010ea61b2c13386c9106e169c73e8817107a1f741e681f1261e008491340878ea61c0441b87e90f7a1ed404380910ef60a7414d87eb0d921b2c6ac8405039e1fb441e87dd0fb60c2c9d48cb50b4e1a0c4349227102e007c1a98cab021e0c246b88b17059223b447a88c1194e49447c5855c810f1d4c41b87010a0a1ed43de87e90d921f9c41e87db0f2612349d485a70d06021a778c29b051a1ed2148d3a905221b2a6f7d08500d605a46f745b58216042417f8217042a3e5400b808b0b6a1ba49c683ff2286100c8d084ab233a01bc1da83da8b6b50c40458017185e469c371878325de14448a28ef1084a163c8d681ef233a01bc2da81b107b550c6045801722f2108497752638122498a744c7031d1150be272826f1d7e235c3b15215860633fc0c6911a98af0e841808c572742209c8e7877d1596086c0d781c707c6497470987a30c1a1a4a62bc3a11a720a9491f92151e8a0f74320867f0cf6059c33b903518ae235c8079174a85b0a941d183e287ab1edc1ea87b2a8572c243998b04a853109c3674f979f2e2bcaa13d1a10601485615292149c6320547188e7ca84b1f9c58854238d4a25240e086da9b93183c6e45053a0a61ba29e6c3792717210440b5327824e0d0a783c04f0031353e9c5849694c73c1c3f88b2e8f53168405240198032163a23bc02108ed0b4e16c82d288630de468f87a9264e0b721c1c0f71c120c4c1018a6285531c0427e93ad1a4e27cc246848527521ecc37782670c3e07c2043c2a9106e1c043ed87530d961fb440b8383010e4f32154c8370e021f743ed87530d92218c218933d2752353c1e68d53102d0a461488267055120f63a98983106e1c043ed91a3107a4ea414882a8a44b0aa43db483d907a39f498788170a5e425a6adcd5b0b01037606e808a9b5f120c91244318df61d4c365883710c632447078cb513e61dec4888c24810f1bec3a986cb0d9220dc4f98cb5276a36bc1948c25042a10c40f883fd04da099c9c68817010e1ef29d0c645274150860fb8c24a83f1c045294f378e8a3cda9ffc3df07ca0a3c15553a18c8e005a458c467235622c29c8c50d0336005a995d391118945962d38c6a9ef716a47d04f3d8242048c05680da984b3edc3778f3b24fe4caa30fc021003a187c37186ca8eeb1dcc3ba801691471fac5e4853d107630945eb8f7b1e7a) (q (ReplayFast.packedGroup 6 0x5286191830118de06647b8549b864608541808c6f28a70664087491b822e246c5a894530b4e31b45af545396ae2d7c0438b630bbe4c5698a8b549c8f071c0f8491b8a9e246c32f92ad257d246e08b8b5712364ed45af4e1f8aba017408f491b822e246c37d8b5e92372d5c48d8b5319ce2d3248dc91b169a211c031c863162a2b5c069853b0aea153c5988d7101ee2c541878b4f022e2bdc0318049284236aa48dc117295627ca08bcb5f022e391c70f891b23322d3248dcb3128a62d4456b806716aa021c5b185e5022e387ca4d870516a642a448d8b14a837485ca574e1f969a2d3ca298b5100ce2d5429e811716b62d7c04387011f9e2d8c59885e52836339c5a98487088a16044ac895d1936264c6e9840522d62d7470f8af6a8372d6c08b8b5f1f9e514c0338b5516a2021c5b185e5108a1c0429e8b5715ae260c3ee8b151ae2529c185941b0d42073c79b8b5ca93b073c89e5453822e514ca4e4c6b8e0231aaa4ecb5f29422c54a4e8116a943045c3808b5b15ee2cc45a68845199a2d4c56b8deb067e2d3aa29cb5f1c8f3f3c5a6411796ca514c5ac8b5b15ee391c5ab85a715ae1f9c5b18b4d004a43145988b1518ee080c08b87ef0d822d72723cb4d16b62d94a298b5f15ae20bc5ac8af7010e46545b18b4f1c8e2d4c2ce87ef290634945ae8b31162a31dc3998203022e3792723c7f116aa177c513895919d2391ca5054af888a150c49689590b02322c07a851ea95b10149eb54ab90862d7aa29d45316c952a663b913ca94f528c58a54a59296156aa51cd712091514ea518b5b16b21a649568b4d294a168ca2985ab16ad514e5a8865f16be1c1c5218c911ae2514aa52cd1316bd528e5af8b5900ce2d545a8808716c617945a7853d16b6358c39994a18fde2d72a4fc1d727c2420292bc989194e374a083c5a30f523304320882d1b76495c245856f020e1a52a4ec701123732445a6451d8832246c28e549b8e0e526c5ab85ab1c922d92a4dc62916ca2d4c4158e66a93316643484c3f8f9230fc53b54978bf203446b654918f9a270467485f7147e133c400545b9382104c53f40b1993602c488253fb81d644a29f6c2b3019a0b329f0c7bf0f861552956c08716bd469e3a7905ea1bb166c7d04e93856a217442c8889243a4fb260bc45d0b3e4372523c0430b6b04c4061458d8d32470225ad3e10ab5126629e804913ae276c4a788a710b625e4882855924320314065840705be11c48bd4401a18e12d208bc313022d0ec62ba92ac8287008420040e18d424fea045c0e1011504de09b808a826304c4045413d827a022a084c109011502fe05f808a815702ac045401f803e050a00ec01d0285043600e810c821f00740874111803a0442073c09903ee039c32086510c9e481488d808523260a347098303148e013c0e785890b1a022c40d8d0507c63a4c2108499092a100c3818c1681cf07dc2da91a7039e5244181810b002e2b2c146882701ce0ec4419882b1d272de47498ad89dab2c3c8d88b909d272be48d88b6687630c0c3f3810b0762516c5fb43b18fe21f244e08ce916ee20d488d93c307b60d4c1d840e78b6a52441818a470fde1f9c04c808b0fe23b5422a8e930842167c20193c3097601ac74480e705ba0d4c5fb87c9138233a41d85491875a02128d3d1751c260c0c1d691c68b6b0254049809929220424045845f0436469c79c938d0b6a2ddaa4acb010bca2bf2a49d0c116d952460498099238e452aa47c6a1227552364d98bee9eef18d407e8f76a9172f1c5ea8629176d52260629104a90f1fbc3a28bfaa90b1efc4365483905e16527bdc7051ef54ab679892ad0afe35cc07b8adaa9032b6457c8313166507360f681cc8d1f1a3c3eb8692a8ff17945d0547d864e2dda911d22317390a3e14783e4a8f74fd45eb54798d8e31542b654778bde35f209cc139011551d669f80dd05b951ce2c885970b3e11a23c1c0170f060222a38c31f1615509ea388375284d51c618083dd051a46b416d45518f7e20042a886b6a8cf18a46ded46717f50a3e1ef828f2359305618a89c7137e09ec4c98c1311de36f46df80fd0f7e1f0460a8fab1d662222a37c15302b619a2a36c5df0c52150c4e089bf1392343c67488ef12f238cc40286311eb619a41ad8c84924b2f9c5c688fd124a367c51380eb20d62ecaa35c0eb1b3d51a622285431fd31a844d98fe88c8b1a4434b86450a69519e3f88bc2859f0ab434c830d059d51960e3821ca8c7177c5e8438187020b72a30cbef0a861a6ca2e545f8fce2fe2a2ec2ad03ba36e2a2dc82f16ed47be52391eea8b347741cf86ef1fb60bfc8e351efa3de16347435457833a4cda6b0c5db08263582a2ac43b232d31066208b32a7f32cf49fc8b38a8a72b5c58a92bf24a64122a28c3e507ba063c7f7544f810e2feaa26c4630dd151163808e48a1672f5c5d38bc915e242cc5a5543596064c1c5e5543195de2e949158b90a7b3024c0d7864321094d5e5d0931b97862bac5948a9716bd37be6f7818f21094b9656c8b1706322be2915cb2d161e4c1c5f04defa10a37bc0d951f188d214040499400a2ef2da456c8b1723e22db2384c70908ca3712859c2ad2835407e2ed922a9f2b4c6c5d34e79994e236a4a9cb4b174e2f24578848d17ea2cbc2ed895298834b9458b4837810e2e823adc08716ed0b4e2519176810f) (ReplayFast.packedGroup 6 0x23461786ed042e0be417f80851bda471c60c81930a4e193c42783c90f6d226e3fe889a9fbf29cc3fe877d272937fe4198dfe9d4b1ed42828792819f29cc3fe8ea50df6033ca4e80671fbe4e4a067d4a9057e197c3fe80cf10a24e4a067c7fd000a0abc5398ea50e0e4c0c7e3942b00921bec6f48c07057e4814a53859d27ae4934202906b275603ac0678a1719324912067cbdb14da2ad45ec8739040632ec6cf8dab11f6033c064875f1f813f7e3fe8005152e52a2752ca73180e21143fe800528560afc32f94a929a61fc475293931fbe529c66694d0a9ab2f643998be4a9a70afc32f9014a9a32a5ca4e53d18ffa00146c14fdfa956177c9348359055e29cc19885431fbe4814981941929523274a4e5205855e48143998a1717ca4f4447652058a862f6c5ec8a27136625627efcde91fbd3a96539882b29561ff43f893930bbe49a41ac82af000a1cc437d87770f661ed437486eb051a10ec28081f7002e4814a538c9d0c523a94a4e93ab232a53169a49316a40b1ddc4d89205297a4c5aa60c32323a150de53994370df65312a1bc7fd1bd252a4a68949d00ce4e4ca1b94d324d2034ca6093331182252c88254c1a9a25302a69d4d100ce50dc3fe9393293a52a45ec8de914e62f6c39d8ab5143a29b48638327294e00d4981844529a653049d554d38bca03dc6cb932b12b20adc64d9112a9a31ff49ca8a730b4e50ac3fe8025275652a45ec918f232a029493493031bd62eb43208dbb27ae4f74822860d1cc553063fe9395293a52a4539884518ae1fcc93494c1022d315e1908c56896b012425a40b18bca02c2a67c7f92997405408b414b97b61cec55a8a1d0ffa052c4bb88af9a1e226e00287cc8297177c89485430cd205dc3e489c11a1e24fc80b85c7115e226c7df814b28da03fa680c7fd0f9a52ac4e4897914e61cc4a6593950a2a20cc68054cda97e3c529f9ca1b27e5532e3fe86650bbe4fcaa64c2a7204944be4248c2f225e52e2a63c7fd2985531667194a9293a29cc9da92690ffa530403194c38fe64e52a60c7fd000a2a5c9f954bf8fe24e5209fc13d027e1feaa5ec3a5239d52ee617944d021152e66178017054a1ed2a5bd1cf27294ef615b93bca95752ac5e554b5a95e2f6c39f8c1ea95f1cec399931c951746741dd8a8aa9571ccc5e754a797621ccc5d6549d973e1ccc5cd530397161ccc5c35127908a3c9a0aec39d073e005a002d127180e52ac9d59127295250ac18c9269063e4d6c18592770e622114431924d1e4e1c1c6f491e120fe33c40fb80eb000a529ca4e881102ba498c1b38e130e6616745f28bb1295e2e2a002c06d06ea0014a58415da24e50aca54831f26b649dc18c94ab275621144318707170e0c2c7938bd924d21cc48f08cf101d641fc0fb8de9249a529ca4e881124c60d9c709859d14ce05745d65269a6062c8a8f0c39d073e005c1ca83a1108a3c9c934924ca24f52ac9d5830b24ee1cc45878aef06320c7c5968b7b26b647444228d05224e0e848f0839f072a49a6a5894b3188a0c4492e8e130776148c2b2856724d2139aa59c1f3102231bc087859d00ce1feaa58c84523a201b41ba82a724ba21540f4911b2296009405e512795de2c3c5bd9277063e4d6c4228319165a0c2ca588375224d52c6a5593ab161e2bbc18f935b06322cb467880eb20fe07dc93b8b7b108a294c3838b911a0a0c2c8e88beb26ce529ca4e881124c60d9c8ba859d176e52be533815d888a057484e8543272552aea558b0f06262bbaa55d42b062652a2a53c02520fe2044709549da94e50aca548313063e3b9ca4e935aa9532ba43998ae4a94f2c3c577831f06264d6c9d5949da0fe204462252d3909246741ef83dd03620a9c0375253a742209a762c2b5062a38d26bec8330eee3b143d941938dfa149c3d940c18eee1bd427e8833003f3c4c7788910803b0d9c1458321072a34d4180801d06a20a4c0e5826110cd007600f81930039007e0608193003d359e41a8d66990719cc2b5848324fd246e2cc84650b1d20f60d7883c8fcb40d49d0455789c210ca243c7c919d6376a154c6b30aad045e5af8063969a018c08b86fb090e2d4448d8c91108a2c543f28c7315ee31dc1928b5915ae2cc489e8c8311ea2d3c6538f871afe2d4a031c2a9090e018c2d1925312362b5c5a881170df62d346488b151afa255447b934929522cc2154c48700c6168c929891b15ae16ac5a881170df62d346488b151afa253c4eb8845010e2d8c154873125a54c56422933c80c72d3498a85a116a6210c08b93b50df6121c0318b50a62b2b5c98a8b4e8f1b1e347155315969a52744eb848716a2045c37d8c91162a034c0438b6325a61cc4a53895112aa30b447b931516b22bdc18c8a22a62b045c37d8c91162a121c5a88fcf262a1b2aa53c48716a2246c2b08f7d080a1b245ac549d890e2d4408b86fb19222c54069891b129e23c42b08f7d080a2d647e786cd262b52745984487890e2d32956c5a718d9121e956848716bd338e2d38ce2890f045ca5586f715ae529c58a88451f9e50646938f27199a2cc461285a706162d4c24381f716ae367c48089151c124c52a55d4a7162a2d8c56b891b022e2d645af86fb108a50643ee9349199a2d3c57b8c7706162cc46b88049090e32ec0fb906f16ba1ccc8af86c08ae740942b954a7822e2d7c043848916c5))) (q (q (ReplayFast.packedGroup 6 0x10400b88270f46348ca54810b1a3a4eac1a983171b0519ae19c94ab0ffa1fc49c985df14e620cc49986270fca14542818041116e529c09682a5000a4f443e58353139219ac1f048b78c4e15d432a8665032225dc4ba8d0f19d21f34402830b116d1f96313833929561ff43f893930bbe29cc01b8de918e211d43989035025a529c3e480b7938226fc4e48ce911de25e4402825f016d04b632791e2816f24fc2a1857f28de19a496e89490b8e05dc05b8d8b067604b219cca730e620ce456185310fca2a1a561c33926061f244df88ef150e189c49987fd0fe219049c98e0d294d0ce65398849126600dc6f487310ffa2a1c3f8923f27260ce498187c91382271c674899315861c7400b8041035e20f441383530eca2014884885f0bb25274a4c94a6958724cc19c87fd29524c0c3e489c71326334c5398a87247e212401b8de9054250ac0028049045607dc10193ab0742209c7ef83090eca005c085885f294d0ce63fe8a870fe24e4ca548a73109224cc01b8de918e211d43988531285600143e589c1138e326c6748cd315860a841538a37293a44242f2853d06723b5c4a4926918ae4eac10182b50456026c8b14ac3a47e212438e8017035e43bc41e433994e628dca4e87fd029201bc06894970a764414a5393930b3e0ce251bd025226d27362f58eb4926700dca6a48afa0ae40923bdc0170e3b14a46ff44e98a8630121fbca730b4e50ac3fe8025275600dca1b873317ca080c00294a9232a463c9819269009237ac0ee94a7295a396a0dfc7f3022d04be3fc811681f30ca479340378ffa4e5453987fd01f24d6c01b94ab0fe6018c53987fd01f24d6c37d80cf24d23244603403794e61ff407c935b0df620ac3f89393006e4ab49da87a90fe652749348d71294e018c2f283591e4e52a41858c9c81f3301c3fe8d4f025e1ff453980f929564e540a5c647297903e609780f914e61cc43fe93950fe220cca5e93930f66189c2ef80051e8504be07c8a730e621ff49ca88331afa52e207cc7fd297e03e453987fd000a1bf4981877b0f9e27244bc89bf11de00dc9d59393025e005c0df93950eee20cc8e787f324a6194444d94ab294e3c640a541bf8ffa03e40df8a72825f1ff407c8a73025e06fe31394b6825f04bca5587fd14e6001437e93030f9e27244bc93930bbe4b7407c89bf11de00dc9d59395239e1fcc327889b294e052e4c6814b28da1ccc512412f94e61de43fe80f90ef62124929939481f31ff4a61838d28561ff4002877b0f9e26fc60989c1120e00dc9d5889b056a1c7407c8ef703fe4e545ed873f071a11d43fe87f1074a4e4c00b84e9183e0d7499340f997b61cfc512889b071a1ff49d5847502e60edc3f893930f9e04a403f82b5138226fc483893f18260d0c1a48ef705e61ffc1ae81bf01f206142e485c707ee04ba38ec7fd2756226c15a838d08ea4e543f883a52726005c27487cf138226fc4578907127e304c09482f306860d240c287ff0e3a1722457c733156a2874536873b056a27044df89070ebe304c77b81ff03f652bc790835d06851dee3fe877b07464e523bdc7fd272a29cc152877b0dfa4c0c3fe8005006e4eac39887f11066473c3f990352726189c28a88af137619fc29794a707c2150c1a9919d0f9e49a46b889c1138e26fc4a48d1b120e334c47789cd216a42240de92b1059640cc7fd857b0afe2f6c5ac80ad088203f474948afa956177c78787ca91372d743998b58806f1ff401b93948cfb055409144758e7a1ce45ed4037806e0e846034037a38e00dc2378a730e62226c23a86fb1056341c3d987b50a1a19f499f94c488eb00dc45794a70ffa4d6c44d86270fe24e4c2a191c7285600143e789c1137e27246878ce9127e23bc4bc8ffb0af640b42bf843b01d624cc3798f5d03ee4e84a5592a50bbe38cc7ac8f830b8e19946628fbf08ea49a47e0808091371ff43f89393238e29cc41391cf106220aca55935b0bbe28dc44d48afa38e29cc3fe8d01272a1fc44dd93932956177c902935b1586473c7c188af13ad2b0e1728edd1585481641591ff104d340668091dd180d37b631f8643002d340660391c71b8a00dc53987fd1a0203ac08494a9289a1bcc37d942b000a07dc17e82ff26b601243e789c71392334c68a822b02420a840d083e310664e52680d1c70b2e1ff47ae8d01002e19449ca4d018b2e1ff43279394946f27046748f82806f29cc981803707931de4601403794e64c0c37e9205006e30bc9a38016806f013ca5483c9294e1ff40028a730dfa37b493494c7248a4d6c6808a37006e1014a4e853b01a62792680c3c90ffa0014a158a730dfa36144e08c071a3634043998a1716b934063fe94cd1a014916539941700c6033ca554ded9bda0c846034ded8ffa37b418183ad2729481621d93030792529c3fe8005240a52ac922935b0f9a26fc47793f2a48b52ac53994c124d2033ca638116a40b29cc29886fd0e62471c3d98849180d471e3fe8d4f9a9e29ca6f6cc071bda116c1e487fd14e61bf4398815d238e44bc0cd94b6a38f29cc3fe93bb296d37b63fe8a730dfa1ba46a7c77727290f2653986fd08ba37041e4810b29750f263fe873114e60f2437e845d009e52a4002820f0b2e164ca4e86270b3e168ca55935b0bde1f344e089c9180e326c4bc8cc50cca49a428a80d31a9d0f2637e845d1b82) (ReplayFast.packedGroup 6 0x1a8436981171f361fc41858c71064e35c446088c5117e1f144a589151326240c1d88d950c4e209c3b2857916922c4c7bf90ff167515e610185790dbd31c635086d316660ad49aa4c078fde16842d38f9b0b5620b43f8865f17022ea45ca8adf18e22ebc66c85e5180e2ecc38087dd06161fcc08b8a97163a260c5b54cd98b4232ee5db8087176531c63f785a11e121fcc08b85a10b4e2e543f88ba90b562e0432f85e518e2033c6a6841309a6253c4eb880917660d649da8b1c98e31fcc08b85a115be169c5ca87f1175220b48bf830b152e2c749da8bb2980f033c8e54ac7905a36944134ac38e16029255ec977004a4d24926859d00662f8c5888977004a4d24926859d00662af45fa40338df621141929263074233641808a670436209c08787a100652af64bb93490df637a4926859d064a50645f68af117722e4c2228abd165e1b0418c89811316317447b86db142e07dc8b98116957b25dc9a486fb004a5064422832524c649342ce8bed17262ee42228de90ffa2a1c1ca839f296252cc16f8abd03ee31bca50810f01152af62228e5711512a1e5dc8bed064a41fc6788a6703ee086c0e380eb1da6427482393a492ef033c59f8b43166625dc5a58af5255a2d048c787f3157a44aa4bbc84512ee1bec7938ccf15ea0c2c58986c1131623dc50b8d2b022d25de57a8b41167a2a1c59a897712b22d2c42287f11676289c59c859d0fe619ac3ef8abd80c635c4589830b1cb12a1e8ca8b4a94e734843604977967a33a474c8e6a916f01244c7941a91374ff43c948078a8618d407a857e8fcb17d46c145838c7e47da24cc643158d11d6287879282831b6c14386d6819f301c01ac933006e37a43fe807f26b60ce401a849924d21f9498181410b3a169ca5394ab088a033c08b847527560c941ca8303060203ac0fb8e290b0511d649987e526061ff403f935b006a05042ce94a7295212649348deb285505063f29303093249a43fe807f26b600d45398845126600dc6f48c7108ea1cc42ca942b000a4eac10182ad100e529c66694a927ae01240a0906b272603ac6cf8cbb11f6077468d89490cda29b455a8eb10a963f02403c7fd00fe4d6c53988450b2a4eaca1587e52606126493489331bd652a23f2c7fd00fe4d6c01a941914e5126601a87fd00fe4d6c539832709324c0c2d487e2893312644ae899314e61ff403f935b006a24cc33594a7088a0c9c01b8de90e621b6ca1581f704064eac8f0907e893352a44998a730ffa01fc9ad80350cd6529c222833909323bac9d5466b8b3a38f224cc7fd00fe4d6c1938035067229cc42289330e6234148f083030b3a03ac80294a6806b0ce43fe807f26b624cc01b8475293a019c9c985e509320c9c01a94ab0fca4c0c3358bdb295250ac0028049100e229446a892d12ea263c90c9063209a52d4100910d04524eac0e78e12900f1ff403f935b09325274193803700ce4e4c29e85e51bd2201a3f2c7fd00fe4d6c24c8327293a00dc03393930a7a179419c8a73108a37a43838e6714a652a4a5393ab100e455a335c733157a1cfc01a94ab0ffa01fc9ad949d006e019c9c9853d0bca0ce44998c7108ea104c7348ae91296254464d894f122633544ba90170b8a199449b942b0a3227dc25340358ffa01fc9ad8499064e527401b80672726179419c893314e650dc8638035294e379c9814499a93a1ff403f935b006e019c9c9853d0bca37a45399269272a1fcc0318675055e42aa19cc7fd06724e521fbce3d27ad0ce653987fd00fe4d6c3f893930fe6018c19c83f7295618a406794a724d2167491943f78ffa01fc1fb935a867329cc3fe807f26b6189c3f987f1272600dc6f4949d0bca14f419c94ab286e368c3999303082615644a789d722120d4c96a832700ad0ce63fe87f12726527429e85e514e601fc9ad88450fe6018ca54893318e211d4315862d0c52033ca5392691cce0c9c98189eb2856001496e8049093231fc80d8353296a0b6c16e8201039e03141148e791d1d01fea5487fd272a0ce43359303126652ac3fe87c9138e264c4e4897900fe1ccc45b873f137e304c4e08ce9006e37a4638847514e61fc44199393016e529c3f286270c5a1fcc44d901b12ee307c3be8827071a0e849d5831704123bda3f2c47518e200dc6f4833929561ff43f8866b0f924e4c05b94a71a6629cc41989c912f2271c4c987c70e62199428a87e512ee1df438687b2916f52ac49980371bd21ff42218519272a1b5c3f884fb1a66199203fc0371bd224cc33587fd067252ac98187c9138e264c6fc89c912f227046748c7117b61cec9ca87f12726177c4028a87116e01fc315911e950f2f6c49987c9138e264c90b942a916f2f6c499866b0ffa0ce4a5593030f92270467493950fe24e4c2ef88050e7600dc6f489c7132637e44e4897918e222dc9578668916f1ff419c94ab272a11d43e487f127262704674862d0fe652d480d889a8cd72a1c19c94ab006e37a463884750ffa1fc49c9866b294e1f2405bc6290bbe02da335c7c90e6229cc01b8833116e19ac3f9889b067252ac3fe87f12726177c6f489c1138e33a44c9867524d225dc3be8dff23ee209ca4e83c10a7a201a4bbca73247e20cc49980371bd21ff40208017104e1d9436c81f723d24eac436942a916f29cc335923f067252ac3fe87f12726177c41989330a4e)) (q (ReplayFast.packedGroup 6 0xe341b28b23009620b43f38be124ee0d643ef83c521ea14042ec858f10123fcc766451f87460e9400b93a1009614a41e28e4089a70254929877d17b90d9602590c516e1012e3f3804b06ca4ed42d584d30fde16842d387f11742328c5fc44d380960d949da87ef0fe615e42d585a70b4220b48bf86f70fce0c8c1938c0720da4cdca2b84d324fe063c3b0868e86cb1fcc2bc85a70fe20d941d087e725ca45da1b2c51f00961fcc08b8579071a16842d38f9b0fb21ddc37d93590dd60c2c0fb836515aa2b9455b932886cb147c2d085a71f3616ac1b28b37166a2c4c57a9307167d0d962bc851f0fe635c43f78117071a16842d38f9b0b561fc41b28fa88fb3147c2d085a70b5649521b2c36506260c3c5794365956603dc1b28c2b22b223ec4808ca10d361a9c64d8d1b1f8e2e6c55a8a6d160a35fc51c913d2062178c7e0451f809615e42d085a70b5620b48bf83290dee0e8c6d144d39ab214d2238c699082632a4977404b8b42012c3f9847115be169c5ca87f1175216ac5c08579071a3e6c65d8b39022e2ebc5308a1115522bfc024831304063fac99488fb11fe1a9464d8cd319b208a412a822a88e31684025857907422daa025c7e7009506165ce8b7f172e494458d82af0229012e2bc804b07560eb400b93a1105a1fbc1d087f3022e16842d38f9b0b561fc432f84710a521df48ec87010fb237a428f818509a62e745cf8b7f154a29745cb8b9b15fa22dc6648d011a423512269c18516ce033c6f4893308261adc4c48ca7110e134c9118a0b292924ce5ec8bbd156a29b450e8bdb160a24cc45b451f974a2e445778be12456015c4d09275281e1a4a238c1171f361fc45d08bf908e2326c67e8be7171a2f0c5758a79158224cc5f74471925a2ae45f38bc315d629e45c68bef116e2c2a0c2cae115b62b745728aef1a9a2ba2025c7f30af20e342d085a71f3616ac025818511f624b44ac898f08e23e6c28f8afb15a23884583451f822e0ad48059481062638344c18aea88e30ec43f88b37166a2cec56a8a9513fa2d0422286350c6616040788af5009211f420384710db61a8443b41858b421fcc08b85a71f3616ac0c28b37166a2b545a0851f10ef1fbc5a1451f8fe22cec52689fd152a24cc90141858b421fcc08b8579071a169c7cd85ab056a06145c48b9d15ce25243f78be5282a1aa458380f70fe22efc5108a71056a197c02483131856240468a89150242047c50781510196216481f41858fe6045c2bc838d0b42169c7cd85ab0fde0ad44a486a11a562ba44b080f712060bcc1898b08809716843f981170b4e3e6c2d5804b170e2f6459f8ae5088a0ad46cb8141830a2562025c5a10fe6045c2bc838d0b4e3e6c2d587f10cbe38f40438e590d32012c64d81410a3e2cdc59d8b490826382a28fc65f0b42169c2d58579071a1fcc08b8e3d1cb2012c7cd82b5030b1fbc9bc41419f662cd2025c0871f361fc447d892d12b2263c3f78d2b00962b6c59a82b518560c4c57d404ba05a0ec434c84450b02050455c8c9524ca0614444851f10ee012c59b8d4d1691012e22282b51fd2365c0254e59810e045c7cd87f117122e745a0922308260ad49768e578fde37a271ec5a10fe6045c2d38f9b0b562f9c5a282810d320ad44ff45798fe615e2714cb25177e2e7454b8ae69c1b4b3c56983131625379e5798b0115fa2a5c5684da5984a368c04a809104264d3c9be83fd1ea9368e7a08c249b2b2e0c58c8b7f152e2b6a6c8cdb324a535f65e08b9f15d22c9c5848319152d353e1ad88089a9b17946384d33835e0f7c1f18375055534ae5c58ae91c422d0a66cc5e52225301e23b90528af3045c3f785a10b4e16ac41687f10af2301c5f3945f1742328c8bf830b28fa4c6a651cbc30bca2e345f78bdd18e3104c39984d3194629da603c7ef17de1a8460385ab171a2b045148a7915d61fc45e185a7174216847cd882d18e224cca2f4c71971a25644c78d730c4e209c3b2885e9267179464d8ce913660aec88986df86b61cec4044579822e301c3f785ab0b4e20b43f880870dbe15e45f98be517822e2c5cf8ae90bca24cc38087dd06162a5c593898316e924ce5ed80cf1b2115e636f81170b4e20b43f88579177e33645928933056a2d04529832318e124ce36f85a7022e1fc45df8cd9164a1fbc5b985a7173a1fc45df85ab1712021c5f589831bd22f644998e6099b32b9c5ce808717d62a5c18c8b068dbf20b43bb9253104e1bec33c8d488af3021c60385a10b4e16ac41687f10cbe15e436f8cd89a0329244fc8a91163e2cb458d8ad31632179428d88b7193633a44d9880905761cec8894cd98da6301c350865f105a16842d385ab0fde15e466c8087022e3e6c3f88d010e023324691907f19e249e47094d23a8622c7c58d8b191646033c2f28d9099931a8466486d3057e0abc97494311292260449586c115722ef457288b7170d340641687dc99b3021c08b8c070b42169c7cd882d0fe21b7c0438b0f15fa2b44a4a8cd925d24b9a66ccaf30fba31c6709907f19e21c0493c46df86160c8c19291768af31a847cd85790dbe231448a8af515a2388457d46df822e0ad457a45798d421b4c04381171f361fc42bc86df04060ad446288bf122a264c1d88627104e1d9492f46df810e2d2459a8ad5152a293459d8b370bca22dc64d84d308261f743808b3e8af3) (ReplayFast.packedGroup 6 0x1e123d4c5a721891e568dc8b6c8ee31dc45fd804b0eca2ddca418325074220bc41383030336162432a809514cd1dc65a28b770c322c2c5fd87f3022e0ad45f387f117862fbc35087670ed22e345758a7917f20124101831326a22ecc3b887390e761c5c3ca859d174214f499488c10722234c633822a8f2b2fec3f9811700962f443f88bc317ce2fbc3b38ac1145229e49198b2926362e849eb892512124284945921d024e30723c2c59d24662ca23b8cb8d17f61fcc08b82b517de2f9c3508aeb26a22ecc18982030092012c5e88bf90fe22f0c2ef87670ed22b0453c87710a7a2e842ce923316524c7c9eb8809124a275a3b8c2b52652230c460839113ae234c4428809045623941ad82a28c331bfc3828de917f249dc5ee8aeb17f62c2c5f387f100962f0c5e88619168a2ddc3f981171fae2ca491985a90b462ecc7cd86291b41186637f8bfb0eca2ddc2d5c04b29060c941d0882f0b46209c2caca67060602549dd457986b2388a253c41314ed124662684a685ab1ff42ce85a105aa124229bc15d2322005a16ac59d0b4205f48ef82d5299d14961a9801a8a3f0de414782da8a2f0b7c0f78cf705b9134e31485368013036400490a4891f18cc31a88888773073c4f4437f9cfe0dfc1dc4433a36a256c8d843b99cfe07bc1708e7f03de186465f85690d9d0e1631585dd0a2e1992108c06d0eba308a0d9ce71262d06165e191bf15d5041e845916d25090296839824d086615ba025c82d0096041c63580a50e0a06cc1b2818529064314639821086cb19042c7848f210906ce0c2804b020e520c86280a50e0a20b43ef8c7318d60f0c0d781b3104e08442c785910a1e1f62108cbb315d62c2c5c68be7168a37ac59441b38096041c0c29483218a20b4052870518e631ac313864121ed0616083804b18d62dda083c04b105a1fc41b281b3020e0ee40c290c51a0a1f7c10887ef0fe64ed43c381171cba0e145a2448b80de409434684db0ad50e1618582b516da2dac56c8af90a8603dc5b3804922aa2312108c185105a012c0528d05218a0ee408381b30eca0d9438580870ee21fcc5bd80cf265a25dc2bc8b72830b0ee408381b30eca0d94025882d0fe21fcc3f787e7103e029408b821109161dfc3be87950f3e1e8400b868d0d2a06bc87c838516d64cbc10d81cb038e09cc812930916e6061406788d916cd122e108804b014a1c2c1dcc107009620b41dc90c50fe61fbc4fd8f1b290635c43f384d317650ee6416851e820f012c32083b91cde0ee43d486ff105a012c0d985250fbe0c2c320876506ca165400b829d0f0a1f9c6f487f31b76045c21d848b2802431ca418107158e2d1462f8d4b17d62c3c5778c6117490ee6416804b03661ea429286410b561e243c38cc10772005a2d5c82d009606cc3d48525158516563f7878e8a4b19043bf877d0f3e25920d9c04b105a1fcc0d990c51a0a14942d58641104e36ec2ca83af0b224ed448c47d9849a11a22d5c525036620b40258d0506ca16ac3f38b490fb22cdc43bc7ef12ee2d123eccb350fe22cec2f28c7110ed16ae29281b3105a012c68290c50fe6045c1b287f10af22dcc3f793b50b2a189c5b68ad916d64a245ba4579822e0ad4369869926a91496416804b0366431428fc9fb16ed0bee2a19158836708440d98b730fe208440d9852505f62d04592804b014a0d943858b07010e147c5f587ef1376033c6f48baf286651720d9c525105a012c3ef830b014a0bec0d982110fe6045c1b287f10d3215e438580870a3e1fbc4dd85ab0ec22cd459d8b3916922d0c9d58abd1db227ba3b0c76115fe2edc01a8fd68ec31a64a1992ef117e230448a899311da1d8457d8a1717211d862228d9719d916ae5898b1915a6512c5794595904e41b46f74579905a012c3ef82fb065114963f387ef00960294383882d0fbe0c2c0d9821106ca37a493b8b0b16521fcc0ee86b9131623dc98f82c889a7012c052870706ca1fc45948bc324ee37a42a188c113024ce435c42fb83660844416804b0fe21fbc052859505f60eac41386270c82134c28dc70716ed134e2ca8b6b16da150c2ca8de916e61654462922716cd0bee9d09253075a005ca0085290a4a1c2a0d9c7f31ae21f9c3e1821106ca012c41687f10cbe1fbc3f98117055e2c945938a4915222c7c59687df0b2a1ccc28d8ad315e62ca44fd8b6703660eac4dd8b6b1a4622dc6908ce90f1647d440441b38fe24e8492983ad05f638e42c8852916d61a3434a8d230c2206ca108c82d009608442ca8c6d16ed0846025821118da2d12108c211009631b4585421185ca134c2bc804b18da2ecc41689f3009631b41084579809615e2269c04b09a615e66368b2889a71f9c3f7836500961fc4636927728c22f0a1b2c04b105a1fc45de8ab514da28741b28b2316e215e43f78bdb09a616ac3f988270fce045c313864117c20abc1ac8bad286e1f7ca41854306162b9459f8b0501ee220c3b08c6d13e62e1c0248da122aa1a9c35489db11ea21744048f4d147217a443e476197b24de4101936e8b572dc4416804b160a520c59f836526661d9426987ef0fe22ef459187f30fce207c08b8be1286e0d642d58c6d13e61e24842868f835e005a2d5cbdb17b237a4436898f19d2266c4d988090b761c8a269c579105a134a2bccb710a3e0e8c9d087ef074a005c1cd81170742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c5f18bed0d322c4400d802515e2018c5a5831304060ee42d487e317f50ee65dc80f717ae0c9c5f68ba71f36019c7ca909d1df2364c64d89491b4230cc1b3811680c70c9c00d806320fe33c403e813b84a202f203ed41917f5018e193839f00c63dc41dc4063864e0c148a58251038e16a462283bf1a49006e5888b9300c62bc403e8b2f16fa0c9c09d8be310f62fb434c882d003624ac62e88ab03ee31bc83f94a1073e0ee60879090803701f45978b11172600940318b7d02762bc443d8bed105a2f5c19383b9274e0b945f1869917721114024847f08fa2fec28a8405010e211434193491802498c5438abd02ba0e7c75f8773151652c400d806f0aca12bc27343b997c62fb434c8b9317722e9c7cd906907721dc44ac487b864e47445fd413b95e22e4c09d8bed190e20b213cc8d720bd04ee0228bfa80fb2bc40128063057e01f49a18b7d1f362e9c5dc8b9317ae228c6009477129623bc1dc931517f501f65888af106322e4c0248063177201f45fd8bf5010e300409d8be303ba1b044c089891316304c68a887111ee08b41508b7d108a2af407b82ad18560484164838d1ead04ee5fd8b1115e20c6415f8b93009200945eb806317721c0443d88d716fa21147e787db169609e46f580f712022fb468a8915184a048408f8e091ea606840628bc90ac604ec927487b97f61c045888af1057e2e4c012806310f62fb451e8c2509fa071c0f88267200e37c243dcbfb105a3f3c5be427996222bc418c82bf00c62ee45c98b4b1bd603dc1568bed28420bd203ec91900fa2c445c98af10092018c5dc8279110e2fec492916b080a11f213cc8f517f601f45888af106323cdc0e78c63126501f65888af106322e4c0248acd146a2f8c0ee944f18022fec4a9898911b623d4116822900fa07dc13c8de517da1bec837427984f21cf439f887a92a724545c98063177200945fd89250fea3be49d2857a924b10ec222935317d91a0e71f924d105a2fb21dccbed00ce4f52031d44f124a018c15f802507722d2c1568683174e2bc40698b11062651ec6008bd70cc61fe45fd8bc921663cfc0e7894f1e6e275c400873109fa254c5f6466393e6045a031c3b916fa24945d38025165e27bc2468bfb064e2e4c4c188451e4e2f8c5f686630d32018c1b38056877324945be83b9190e41a24f9c3591fd914969858a9e87732494012947b18022df45d38b1117262bc40248525114a27cc1dc8b2e93e70c9418c80d3023e1584075894f1a6a275c33a811687732df41928925004a51ec5d389ef091a2fec2ac8fcf108a3c9c4a88be317da384c61683b893df019c9068bfa8a4b326c6748561018a034c2928b2e924b24942ce8b7d249a2fea499c7f700c524962ce89251266292c5fd87012601268666b80451c7e0ca2499c925085e109c2ce8bfb1cee401c3ed49258b3a249449991970b26066c8399412926724944998bfb16fa0fde2ce8e3f07ed24ce2ce84e11cc64f745be8e3f17f5249649280a58b3a465c2c9819b014924965fd843b16222f8c5a5859d13422cbc49283291c7e2fb453582cf859e263a492c59d203a339482293d6804b2c444928b9317f6210c49992ad0b4e2fb40128d0515e220b44d0c66b16f900964928b93162224cc4d08af117f64ab45f68025105926865888b2f17f624cc8b2870117c607749568bed0b4e210c4928b930fbe0c2c57893d70092101472d8203169600960128b7c92cb35a4404493397f6210c4998d2712ca019c2468bfb12662494635933092cb25948638b7c92cb2fec42189331a0a24945c98b1117da20b45784933974e2fec0438c01108624945c98b110b422ee47cd8af112ca2fb4033882d179217944998b2f14a60c8c3808e1317c641a40e786991c9924ce5fd8087180211144998b7c92cb2c444928b9315e201242d08f9b17722e9c5fd86fb241a2cbc9a180d3063230947a984051c3e03dc5a5934916f9256e2028f528a4b1494402482d96962ee441687bf0f864d42499c5e5064a0c6454b8d7f022e252c69a88ef1c9520b65dc8b4b01ee11141018d97213a25843e08903105924969d18f1f145d2466a278c0083971bbc0e59052921f03d40788c0c921320ec1938379036b0f741f2818f1cda06d246cc90f1fa5220e2d49200905b2ee497d8b4a8797253c1e5471383ea2fec3898a4316ed1c4e0fa8bef17f620b438987e717f22ca45758b45061e2ddc3f88bc315d61fcc4178117199a2a5c5d047138fce2fe43f88bc300962f442ef8aeb17662ddc31485430fe6045c98f8a43168a38246d089590e2649f2416cbfb03ea33445bb47d98a7a26ca390c38d0e411dc66908c9b1b521aea390caeb17862f445d98b45263238220facbfb0fce07d230cd2150a3e0e7c88d41f5a51e2fbc5fc8b0b0ee21bdc0fa8619171a2ddc5fd87710dee49dc57586f70e411e160758d388e4301243b287f3022e012c3698bdd17862f446b08ba10f0a1c8411b82890fb22ca436090a100b226023ecc04b17a21fcc08b882f24660c9c2ce8bb30c52150c6d08b45074234e4a4d90c3104d1e162ef85190c56128c27c847f125a33a449f899b1bfa2022390c04b17a235845d085df158228a453c87f3022e1db44d580830e4226044e890e7181220240ed835d11011c863f981170252012c5e8862d0bbe016448985c70b92150c3908bb32516) (q (ReplayFast.packedGroup 6 0x4e843be8185002d036606c8bc48a9b29f45168c0c85ff0eac1d6870923920bfc8f944f7906210f49d090350ce619e433f856d12a650b221ec831104e010438e8529054e0f1c812869282ff003c68d817f0fde2fc45ed8db7161108f60a5912e82ff003c68d835902fe073c72787ef057e06f45f8417f801220c40bf83a50746005c9d0871d0a521df415383c70f661a4c34a90250e061b3c2ea92a907fa144a0bfc00910621ff40bf923f2566209c3be89af030b1b3c3658831035e50343f887a10f3e20f434986950ac6503a0bfc4fd001220c432093a1206a0a9429886730cf219fc1f1830b0d9e00243f8800f080a1fbc5f88bc117622f945c5854321f61f3a06ccbb509ee2fa2004c1850fe2003c4998d1b19d20d643fe82af1c36201439884d10bb24f0c52b8ef5001228545dd8eb702fe4e6439d8bc3112e232c6c58fb518c60b2c0e784fd177e26cc062854f20b202cc202842d0ada03645c18d850b66271c2ba8cd50a9a00344fb81e282ff1fc40bf80098fe2003c6748359100a3bd40c28a570ffa4f0c15f8009037b0c6c7cb400986b233a463f8a1914d220142f5854f1c36134449989071a360abc63182cb04ba220443e88e3112e06ec4a4843d037a30c4202842d170a1f2c4e38cd50b6a002411e80490fc23c822dac9070ebe1c6c2da41bb8b7a38b40dd928a8fc30fd423e479584721ca22dacf21068d061635681848b4f0d640fa44f78a8626ca007c01b001e061667481851c3510f612e91d512490aae46d8ce906b20aac5e49109174d0aae46d800f19d20d643fe804b278607d640481858fde033a007c8db19d219d40078a15030a2cec532835903ea0aac0258bbb1266346c3fe82af278617d42f9859d220e2b84187907916023f0ca0a817f8fde2f02007c35903ea0aac02581850ffa05fc9e185df0b3a16a45348a19167a2eac5718b85001e2f346f58b02801f150c15789491a360c3c63181bd039e0d6483c80f703ea16a42ce86ad1266241c36986f70d9a109c79d81f71b3e240448a84f7100e10f4749800e855733a464d87fd179216d42d385a1174e1794989418583ea33a41ac87fd030a2f242da91090b4e2e9a0c2c04b03ea24cc49f8d1b19d2326c1ac82af057e0aac7e78325105e2f445758a2914f22f0c8bf8b0b030a177c5f383191742202451c90790b3a2ecc2a194670b8a4c1490f42ab809633a4155870110561f741858b6f1a36318c0e78f37055e23840fa893319d20d643fe82bf0662295457c879516ea45dc56c88090e72167451c907916d650547e141f599d2006c3f8804b03ea1c04155cbd11fc22f0a0fac1f50036520c7248b7683eb346c67481f50fc20c2c70d88f918c507d67c282bf0662006c3f8882f1c821f6c185870126ae006c68d8359055e390418582cb018a33a44b287310036012c4178c730fb61c045f38d1b06b20abc720830b0596031463181cf0e0a1fc43fe86cf085e15b4310816902de01a415587ef20d607d45a280eb1e9e2f9c6cf88ff1326497c5f74721984e080c61b42ab803620bc02587f10e420f8415590db012a02449d849fb857e383457a830f15a127ce5b68fcf167527be56e89ef06322bf24f7c359055e0b2c63182bf142e3ae4963495f9c4e1b224a9c30b1d3924ce54e8953154a257c5628d1b19d20d641578ac11266318c54681dd156a3f3c54a81cf108a01d4039807100aa01440298acd2302012c8ca8ab11542177c546880903ba1cc455a87011e6e13f46668c1f14de51a4554495f9a360154028807300ea014c038895f263a36dc546495f92be254c5528c31080a10b43e589c719aa3f224afc31b1519254e68d895301a62a224a9c359055e0b2c499ca8906322a32492c6b120a101de18c835920f228e415f8fcb1f8622ec49287cf00ee00ec18c89c91a2a06a409049258cbe405463f87f114c90fb61f68f8c9233133c266880889e308e417143f980da01a431143ef87de17147e984c507f213c420c8f4b089924262ec8824920b36b46cf48db8fe2006a45ac7f100360042455c01b16220c6c5ff48a38ad2158c28b45098586142243dce3b041e066c08643b98b363fd42b78a4b009e022c0378455077120b637c80108fc7205c89c80e3197d1dce34f877185762302341c86510fa22d442e83eb030116d677188051801054e0a981570245147e136816b00dd137639e915f256d12be41d890906f2147c16d911b012246b224ac15d280d12360c28bd0877f1fdca65412f8a560476215849c80fb429c5cc40638e0a332a012ce030b69006e5fd801b00c600945978b7d0e0a3242012c0871802018c00d802516222df46898fcf233216a45a592cf15e22ee45d3947b055a034c8548f991df20d64097406396fa006c03e83bf004a2f8c5888063165e006c48c806703ba2df45fd811d06160c94859411d950a28d45668bed174e2f5c0338f9516fa12345e4869903ba1f8c57885a30632257c0698f3f1c9a2ee477c82b3120a252c4a88955129e10542068e33089231744778c2d19a622b408e8de2877f2df400d86ff004a0efc7c3845d0b46211478343bf97722c445f18063165e077400d802517ae2bc418c8bfb010e50646008ba71f36257ca3b8105055a252c3fc8b4b11de2f2419293fb1a69018e00d80630dfe2df46488bfa80c72df400d932100c50ee626e849480c7) (ReplayFast.packedGroup 6 0xd92039c37f0ae210bc84b82e080e30364657405d8bca374a02ac37924b5014656680510fce2b22029c1dd0101014602e8ac50f92017456288e1013a2a444e38cd3159a01c4039805300ea014402a80a114de027c04d822b03ee080c54a806115390276566805d158a1e7c3f98a9880bb238c5608a9d014202741138a9105aa2a842408fc9157210141fb8a89154a019c0698aad1a860174882448180e201cc029807500a2015454e8227152224b449a80d910e22a642408a95064a3f3c1ca8301263a07dc25b448180e201cc029807500a201540508a6f013e026c186932285ab01c4039805300ea014402a80a114de026c04e870723324d2454492cf15522a5407b82031209089e54e82d51306089a16ac70719a22b32113c07100e6014c03a805100aa0284537931d0d32120454a8203153a21145508227218e19ac6928ab1154a019c16a8aad0fde033c6b04481953a12041d08acc85ab0c9c3fe90c70cd60b545588aa500ce4b74556853d13d51206038807300a601d40288055014229bc7e7931d0d322114431870715420c9c83f8cf103ee089c335813a844f2aa496d844512ae24aa111c41f0ad5028605084d515890286467805300aa01c4039807500a2088c98e8481039e0284029807500aa01cc0288071183e3e4c33788d481431f84185805300aa01c4039807500a2088c98e8481039e233c60f87dd0142235469090e7159220a456640a18902073c04f809b044e07dc185805300aa01c4039807500a2088c98e8481039e233c60f809b01421bbc7db843b11f211fc55089e315120c641898a91152a125454e48f9925a19be69090e711c5088e56084d5158a12040e78acd010e2b2404f809b013a0284025877726b246045588e2b0616177c0fb82230cdd13564708481039e13523d3d2ff03e1088e70082228903014c03a805500e6014403888cf183e1e9c54888f9158a2494564890109022ad2480c31b03ba1b0468c8f9289032b0437a84fd0d9a23e456287a715220c6c63e84050e6223e456287a715220c6c4928ac919aa1204550842d154a1f2c4e08933153220942f289008903026c0508480924b1e9c54888f9158a2b0418d805300ea0154039805100e2325c98e81dd09a923e647c88e391c62b2247cc8cf0f4e2a44029807500aa01cc0288071183e026c04e88f9153a25944928ab112a62b0437d8845199a2a2455280d30bde048c4ee880092a71f844678a9100a601d402a807300a201c460f88f9153a24945588aa912a62a944b28a8912da2b04029805500e201cc03a8051263a307c04d809d157a03dc0908a73114925b65548a91124a2ac4467805300ea0154039805100e2307c47c8a9d12a62a94544896501360274366842d184a07dc5609349152a03dc482492592ca2494560496586322a224a9c5ef1c0e4b72492c09b013a4ab45448aa501a6048c4528c9b1266441454c89018ff22ab247cc07500e601c402a80510e6252bc37b86ca91c7021c56047a78f4e2b14560808709122b223d3c05300aa01c4039807500a21e9c98e88cf11f22b244718c1f12020d4c16d80c512a51e9e47180c5013602743d389252289254e04d809d124b0c2c49248f991f2238c062809b013a24963e489c91a2a048c54448f9861623e416d48e391c62b248728a9c91c72a2418f88cf05c20d4c765873111c6033a480ceef0f9123e61bc8a9c91c713f456048cf8fde2b3226ac8cf0f9512de0ee809f0136089a0d3c7451f721dbc3fa872f09aa12dc0d348cf919e3e4a470c31f15111f8637d8ac08f4f1bd4560479f81b2408a225d00903fa22a427c844a8e3706bc345877524dd16d603790251a21036668d80771156036427bca3915e10b2e7af8dde81b3003c15f807717fe405432f8d1b06b20abc45582cb03c62c440e98f651b6e2a14015893319d2386c40284d110ca42fc4b680d90bf6033427b45538c22312a29ac5a5220513de01485f70aa613dc43e41e39a360d6472782bf037a01dc0078bfe82ff2f0c8848ba080ef01dc007817f17ed06ee41a8789103e1e1c00b81af0d26503429a417f80ee4a5c03b817f06362c2a0bfcd1b18c601dc3f88bc3145229e406cc93319d20d6470d88050bd606ec9cc40778fe224cc68d8ce906b20abc70d88050e62134438d817f0e7603647da88e118c60b2c6c7939900b6268c03b81e30b6a29948848a5c8b6b0abc0dd8b970aa6033427bcfff1291078e39d84d1000e4efc0dd8553172d01de0048ce91c361cc438d817f01b23ed46748e1b0a9e1cec1ac8dc3100a134432f89331a360abc4708c631b1e3f749cc875f119606ec0038039148201dc0f141bb89a224cc4838359055e16d40dd894881b333a470d87310e3605fc38880cf06b220142ec80090fe2003c68d82af18ca1e9c18580d9168e0c3c57640d990620e84180879f0fe2346c5f480d909ee166424c91c48f4f318c16581cf018a13f46da80d88f3f1ddc37a8d908e371c6c6748359100a386c26887f112660abc5028a5516da25242da87ef16e916d6354873b0b691c6e6748359100a176400488310fe2241c3fe82af29262db42a185bd16d60d0c320859919860e349ef8691137614a40c68e108e1320c438485990f324f7a33cc67919051c26418864113761664661913727be163c2b581990a521e9c99b88dc8bab166424c41858efe))) (q (ReplayFast.packedGroup 6 0x73c0ee8cd514da15f47b3447983de228c36743d98746005a0bac17514f1078e31f891a82eb29640ba8a6d00f629f40298a810f9200e401f89c719aa11f420289c119d200f452281e30bb2200435a91b11481078e03b807b14fa00ec2b880c5236a29020baca59002229c401c803f0dea13f4364840503c629a40ba8c2f0f020f6428a8f5108f232f44958a61029f23bc0a743d980ee004453886f50d92109c27e8a3d14aa14943d987b70b420f64037947503e105d60f184c700ee004453886f50d92109c27e8a5501263d44292878102ea29242b1905e82eb073c0ba8a448ac706ac2b14525802229c437a8077147a29548ce918307aa29443bb901483c7004453886f5098e01dc364842709fa073c51e80531502295403d8a7d225e06bc292806f0f02158c8ce9183148229245288d8503c627023c0c1cf03da29140ba8a488ac7037c098817082eb01ec0ba8a7c8a4b29540d780931092004453886f500f60a9c13691a325fe0f940ae832a898f01dc0088a710dea1b242b48563098e13f40e78524898f01dc03d8a7d0616145c2638a488a4b149452245a180f629f40e7801114e21bd48d18a49148a05d618d852480a7295403b801114e2014c2d0878102ea29e441f8a3d0dea32ac3ebcdf1102e0a9c73f47819ef2014a331c07714c2004453886f921b916860298a5500ee210430785a11ef2205a2d0c05300ee00445388a55195628f453c405380f629f4029847b920a2912029ca6d08f6292403d8a7d007a00e40298a4488f701ec53e8039007629042d0847b018a345a23dca55007a00ec95a8a4d05ea0ad423d45a180f624f453e457d880a4462292c07b14fa00f401c808086e70a9c73e4077950a297403d8a7d007a00e401d87f114ca14f45228077149215f43318a4d062a149452c87cf010227044df81cf193633a460985590ab60bd42028413018a0ad45368a510d9e0dcc17087311c8a2a02292c52514c200442d08a708cc7291403d8a7d0fae1f2c01e807b14fa291401c852514c201dc52487d714ba004453887e114b202040e7857d0fe2299429e89c1193633a42ad80c50cc61bf453c4663802229c44148a6d0cc629a43f88a650f0229d44398a8121ca2952414c45d1d4e1be43c386ef23a6448a3f0ca450fae29742be87f114ca14f403d8a7d002229c401e80390f9e02044e081cf193629e42ac8e69080a446453647d780f6241453e4077948a01ec53e831b0fce1fcc5408a5100ee32ba331c641182116864d88a788afb1fc453285e5120114962ba8a5d223a24544e4829180f61f2453e414f807644a447c407b80f629840088a71007600fc53c808715022a143f8935914ca150c471857d12b2295419387f31492003c528407b94aa29040088a71029e3e1c52c807b14da291414885a10b3a29a452e852514920c9c8e88a7885230044538814f1f0e296403d8a6d148234945248319207223546908291149a0c9466f8a5d0b0b034c511429180f6290418c903911a6304c01e803b1b3d01ee148807b064a295203dca4d002229c437b807b14920ab42c2814f0fb51616148830b002229c437b803d007200ec2ce87d714ba29046d580d31492333c52a4291802229c4148801114e21bdc672858514ca1fe45288cd70b4229a45208a5d01a60abc52287eb06322a042f786628b0b00445388cd70b4229a437b8a4119ca297401c803b0b0a2554456807b1266292203dc01100f629c22c2c01114e23cfc148ca4900f7011453c40118022298403d8585007a00fc3f086a10d3229d4536948710521b743b28a790e0232d43ed82911306018c66686c90d964aa44ea872e8fc337e44cb887110521f8403d8a491bf220a4536898f1a42265c2c2801114c21b4c5228953149a0c8c682895719be168c0e78a5d18b629624a9c07b1482240c438803d007200ec18982f504520ad40e789649053265c48188710022298403d85850da600f401c803b1052292452289530452073c4ab8a4d05ea0ad44b2c1171da629524abc32319be384a4a9c5850022298403d8a41148a0c2c18987dd0fbe29545268701080120a64ca8d151052297401c803b148224ce85c8a44905301ec2c2801114c220a4666407b948229f4499807b148924d63278dfa80f701ec03c803d007200fc04087cf138e334c4c9822b0db61b7412a82a30d421dac4d288e492670c7c52249258a621c0c8494905863e2902467cd9d0db5210e2cd8a088cdf031408f8a408b0b2a1453c883314a9131e18d8a4488f71fb4528414f94aa211453c4011919e29942a18011007a00e401d89e1007e19bc53e89051502238c2c2895912ba33a449f8cd5132622a436d86dd14da1a843b28a75290e1b242028a79029e29a442187b30a2a14c423d8a58829f01442ef8e99100a17142e3825f098e053c85f48e38c52238a482c66f14fa021c53c49018fce2a02337c8cf0cdd004600888f994ca233e3f88a848023004453e8a790e0e296401f803d119e29b44548995122a289c471ca6911c3012c00d48cf802229f4414c70114f11f86522903906322902008c6d30f8e0044337ca650a86454481644d58f9e377481644b78dfa352224acbf909032ca44fd931a86cb298c59042d59786021c5e242278d9a0ff462440a18bee3c2a028c0511519027e3a98cab1b9102762948016813718348304075906a) (q (ReplayFast.packedGroup 6 0x21c5c64a79a7b641aa53ac05b123d29ce084914a8fa7022c3e98f70814b138482280a494e3193c8fb4a6f812a1df49124a6d80da4fc2534c17903112996812857094c7022c2b64a61812a02449a74a5da8ce2eca52ccbbd27de2cfa52bc35b0d05295616c857094a3347c40b8e7f054e5142526c4631e6526f617e80c2926301a49c78267189520b65ea85b7176e522c9358a1b0eee3a6a3a7d3cf24b9028e1d580a28e5b16644de411b82363d9a351d13f0ae1178607192868ba7038c97a806e8b9b32f46178db3002d09be137802103e5145e3f68b5488ab131420d43b384b60e1e0ad8864869f033c400434d97fe2f8c6448bec869720cc70a431180f2230214ac8012036099639d87390a49098e5e98bb517fe18a43f88bc4849310b4313859b21ba3fd42c78a4b0ade1644416862108aa139494d86cf03da416a0b0c5cd0b9224042f0857c828b059419593fe810b3bec58692fd168d01ce232846300e6022c071829503da021436686cf01221b943a781cd069a0992039c46508c601cc12493370dee0514084858b0a2e15bc196842f0d8a4a1a0a2c46300e60924061834f02c215c40b185d302890586039846508c610bc0b082628493380c498407388ca07b48d4808505c201cc188809107660d2c93a82630492073410a832c849301a412487ef0e5a13f45fd42958116159c0428199033a1642042c017010a0a540e6426380de07bc16f82e1070e01cc943826304e2417c89986f70dca1b8494a86a30ff647cc19641618186058409882e10d8a4cda524c9bf11de271c4c982ed85da1602522c81b0cdd290658e8543163d28be7508b9c943b2c7458c89e315a5283e114822b1417095449e4a098fc214924f5cb8d010e2e422a6c54d161d278e222820301ee0c4c6cb909d12c21f0486f454d976e2e445778deb16590326064881a80a301442a649e180a242fa341c0511909001e00380510d05123e0038051091d02c600380510161243e0038051121d22de0038051116d277600380511d250b4e028800705a5273e0038051182917f600380510bf926e602880071f8126be0038051278926a6003805119b109ee003805104f52696003805121590b0602880070581011e0038051008d268e003805127091e7602880070f3925b6028939890f3001c43c4965800e3c323a1c0510e850136028804c92a7001c6c4441780a2105a1b1c05106c518be02880070c5d24f60038c66868b0144003834492670144003921c9257001c0288f209237001c85e490580a2458a480c0071c5923e6003911e91c7001c0288aaa919301440038de2915b014400389ce9147014480b489d800e014455d488980a22a8a442c0071e9122060288fca90ff01440038fc290fb001c0288a9a90cb01447ee4861800e01447d2485d800e218242cc00710b120a600380511e8d206e003885c8fc3001c60d4781800e0144605466f800e0144444466380a2001c44242e7800e0144173465b800e014443f4083800e0144041464b80a221922d0c0511101016e028805a8afb014443e456380a23072292c0511b15135e0038abe89ab001c0288d5e89a7014461a44c796de134c5b544b9810e2d1201bc037104911f68738be1174a4d9c68586ba88f71cbc26b86a287a302543be852921c10a8e3bf89ba85231bf460b428d860a514c180402f805e2de20e5d025135241020bad0250b4a26e20a7cbc717c22e9429e8d0b1c99043e8128db4811b31bc83f83ad021d01fe5a28087169101ee59d8b3f167a358459a4079a53a2d82029cb7121ce2dd201ec05308ba1fc432086510fce40ac4d880790fde00f203cc053025a11743c486f3051a0e8c3288641041e166c839856d0ade3fbc214881b1971014e02987ef1362014c71d845d00f23a9c3c486f90dde414c488861f0d9a10ac94392e30fce476a03cc0530fe2304471d87e7007b4f0c93b8bf9100200f44eb405398221f1c71d8053117101de90586f280a7014c086845d24e6414a029c45d0b2e02345fd845d0c961bf4029845d0dfa1bbc44e90cf0c96024471d804f20a63544488825100ee46741e683d10a5a196c3de407781260b84971806b01d212e42eb87fb107e34743cd881680a70d9c0e58350807b343c746403b906650b201ccc8103e500462ec93cc800f001c03d847b14f9001e01d8039000e198c53080531502295403d8a7d002229c403f90cf14f100e60298a81007229a423e89c119d23a6447c403b807229a423e814f137d00e60038077002229c42d29201148a11f44e38cd3007a00e411582a10076001c0298a8114aa01ec53e801114e201fc53c86fd0ede3a2a01dca41148a29b423e89c719a600e401e822903b6073c03b90391492001c2d2865f14aa0044538804f0076298422e820f1c76297c321919d24ba41cc170403b80a211f44e48d151382348403d8a7d00a62a0403b854f007200ec4f084d50242047c3df854302a2209495d8fdc807f3dcc34a4007852201ec53e8a45120a01444e48d15137e304c4e38cd3138233a46908a5902ea00fc522873100a62a0403c803d0072001c01d89e1045208ac0e782550546239c46481e5098e293417a87c118123074400815b1005131e01f8a4914aa00e401d83210cde0b7a01fc03f148911f603d8fd4807f290403d8a7d14b229e40088a71007a00fc6ef91b1138e) (ReplayFast.packedGroup 6 0x255c32786510b12208c6c08cf112a9255e00d87f308021fc44ab923f07562ab44aa49578802168c00d87ef0fe61fc403e85ef15861df41a5895512ae073c1a789d7130a014a4aad2e512a92b0e05180170cae042c10d8597004211a21e5c3cb203d1006561801b0fe22bac5bb8a430fe6520c2008b2926360c645854ac380361fc44158a810e023f3c3ee830b0fe625562a787fd22ed15e606980b0890b33a43fb834e855712147a9407d97a215e403e919916dd01f6155854f00ce05f49f1800f0af21c1c5b788451922218c03e42ab96de153c15582d527c6003c5d585790e0e324461d9105129623bc4aa42ab8a9e4f8c0078bab0af21fc43fc920d022e2c84155895916de25563838ae31bb24d2459e457997a22dbc2bc8b21064e153c5718b851432260c8e88bcb181e019c5e68b0305aa05f434c80490a7a4f9c7268d63129625440e781d50e7a3354769911513ee045c4a989408af3006c5b78bd115c6034c3f882d50a7a441456189551f9e23dc59e8579037d2b0e571943517092b0654b81be957f016c9f4407d80fa2cf255ec6f719c636923edc99911821c8c39282bb094a12841198a0887ef167442283f7014a1f6a529d4a1212116ae48d86ba859f1a64167886c8b1b235c6a3414f803616345a48c51029d16362c685aa8f1f0a4c9c445ab94862dea0a7c7f10b1a053c02587db0b4616a4a458bb727862e9457790a9165a33445bd458d9f46053a2a6c5ab0fde0e84025878e829f012c3f882d517222fe40a7948b176e150c3f787f3022e2c3c2a687010df62f849b38beb24d6163448a81f704064bbc5a48b2d00c22dea2a6c7f3022e1fbc5f9804b029e2edc3f882d50a86522c5fc882b0a9a294c59682af15762fac79a90ae9577290c415804b0eee341c6d9931715731184739454d829e2edc5a48bf910561f74185804b17aa1fc416a8aef16f6382407b8cd10a9a258459687770dd6240c9e9454d99a2053c5fc8beb269215345a4414f829e2dea556c32319e2337c7a280bc955704341269090836720ac02586fb0eee32f40d94aa990561ddc69388270b0e341a0a7cbf91056053c5f586fb1a4e32f4683877725d6161c413414f97f220ac369814f0b3a33341fb9445290602944f9414f8fde2fcc3508bf915de1fcc02587f105aa4f0c5d2853d029e3f3c4c194a31659053e3f882d5174a14f402593c317222fe441587ef17e61a8436987f3022e2f840a78ec7039e255c97c8b48954b412c1ef476195d62f445d98b451652382400489588c93008423090f0898f1d54324449180de46740b682dc801f29742638845001e2ad4554862700363e6c3f888a90fe605f455281170d4212444c18fcf06ca35c49234491801e006c3f88f05098e2ad45548aab02fa0b547cd87fd1e2a0d3c4eb8985129e1b048738365039e0c9c64882df0e0e0314747400f956a2aa42638627001e0c9c52e8845224e260c5558aa5157a080c00d87f10fe63c5408b82b524da23ec4c7925f0eca209c1c68a8b09222b7a007c00f14ba2ab478a8365098e189c77c882f0fe6045c1578ab50ffa506455e88a905ca2a944fd8760801f0d942638627155a3be441787f3022e003c4c788fb055e2ad45548aab14ba22a47e78aa527f227ec3508203184e2ade1c688270eca1b6255ac7ef00352ace06680d514112ac63318264955b1fc4a674aa5979a2a945d74aab96062a9457f4aa9979e2ec4552c62900361fc416a48b18fe63be2454c8a9239d1e3e1928a4300660c04181878f288d22a61d183a5002e1bec6839121224e4d2c1e088b085d34cac4c782e911512a8e886888884f709ec3e74aa197fe2e4c5f68af116222d2c10191b0953f117c748431b863607746594a9b8eca34c254cc5a111d5116e22d85270935262616a87c917890b565e18989163e2c045708319010e2f1c00d82d5177a1fbc7688bc114f3285c64c86c093132b8400d8b6d19a21c1c5c18a79177e012c5808989175200cca1989e31675262600d8b6d19a21c1c5c182d5177a021c5e3804b0cd61fbc5cb93c317824e4c2098a77131230b465389d91efa202406283531f0129e604394028b0b0c642c249f3a28229e473147058fde1c4a16ac2d516da21145e142d585aa2db2227c7e104c90b564f9844f05aa2a6c58f444f8e0a2a6402586f722fe290c54e8bc3239e03043bb8d0707821d5422787ba953b1bdc6688c73103e3ce4715927107fa3d4a16aca990fde1c145c18b01177e080c16a8bc7061a2a640258bc10d423b4400488fb131e3bdc92f86db071a1d943898445104e1c045d4812d0c9e4d7a16ac7c705a91c1654c87c7067e018c3828ae1175233445218b1f167627ec16a82ad172e012c5e393c3193a0d640df4a998f8e2a6254dc983178527ce4f98bc29533006c5e249ad85ce26b2466c095012219521c0c16d0701082e33788cd04150bb63e18c5d11de0bb254ad25f24711f5e9e387d6952302543c49186951b4f2436541a78dea069a545c313184d28ae4bd872f0dc628aa108c06b085e084433ed16d0ae105660ac867c82a3047c047c1210cc605440474a8999564e2a107cfa71c76083c37e877928151f5e3a9883f147a1bd4655809f0fad2a1e38190dc950b08dc11982d2950320aca0f4a5d94ba2f42248cae10c522b8a22ac3eb098a124422a4619810e0c8c41d861894fb)))) (q (q (ReplayFast.packedGroup 6 0x1c243ee422181d206c41d183a5002e14a41e38dff1a3e2fac02583a116822fa4573831707860ef41cd8b5b285e0b6c0388b2481d30e6c5ad83a116820ad41d183a5002e14a43be87f1177e4e841c6883100962fa43498695044203a481286110b32415c46b8ebf15ce2ebc6f4831705f508861d183a5002e0eec89f8dfe81d32c1c3f883a3074a005c294883127421a4c3be85a707f22fac1d08b4107362d6c0258be9062a088403884e5164a188c074816d0fde0b743b183c10d861eea110c04b17d20e845a08315173a0e8c1d280170a5220c49d086950d261df41cd8b5b0fe22efc3dc92410776510c3e78beb138201c464d8b25044244123eec4e9175d1dee29885a5206a4e8451b8695054e06bc3bd478d8e0610b42d28531009e1272370c4a10bc61712357c3210a5e14a40ae92d28b4f461473e455f99361efc92885590ab60fb42078ab30d521a945f244c5882630fa0dfc01b00322da4262859d16d623845b38b7316de1fc416a8a2712b200240df44c596ee2be400d882b288a1f7c5b8830b03ba1fbc029898b11ee285c0df449580322da221fc9e317b1105605e924288032c9c0698ae880af1a6c02b43cb802e18fca00432982da1a5a17fc2cd11da23d44608ca70d5e157a03ece0d13f62bca03dc6f719ce2af4423886280c7077489e401991c2018c17f8b4500322f9c00d87f105aa14f4585820300ca045c15a87ef0e262fbc3508fad24bd01963f9801a80c7006c3f98063003620ac0328e67001e1c1c668801905fe1fc416a853d022e1fbc5b58b3315b22dd46d086a116e5019600d87ef00361fcc08b801905fe1fc416a853d00fa17bc0328de9019e35ec03d406580c600644c18b730e02018c4c1801b0fe6045c17f87f105aa14f403e85ef07960ad403281cf0d9a101497686a116e90196a40853d04622be40328b6684630ad446a89b316e90196101822900922b62031c01905fe006c3f882d50a7a01f42f780650652018c5898b25046220ac38087f31cce1f746b887ef16320c2c5698b270d4226cc97688d5080a2bcc101804922f61b32118cb2900c70ca400d841505fe01944fd882f00c601f42a787ef04621fc416a853d0bde10043f98fc7022e0d6454b8a8f1bce36546be8ad501aa033435092e91fd24bb44e888ed087e246443f441585fe006c3f8854f0ffa1fcc62091768463006417f801b0fe20b541188ae687970bfc59943298652006417f801b1cae0f2c200c7f31cc90f2e00d87f105aa14f403e85ef1186275c3f985a7022d0ca6032801905fe006c3f882d50a7a01f42f78b2516462ca441587f31cce35c4986423594ea1062032c2ff0032003c00d87f105aa14f403e85ef00ca08d45898b2513f22c7488880f712b2258464d893f1206156c2ac85c501960fac26283290d5a2bcc4f183130406259415b82f48653006c3f882d500fa17bc007853d00ca0bfc11a8b13163a44444ac893f0b8a326c2ac84c50ab603440658d2113f2006459292f1164625246d082b7000e1984579423580ca0bfc00d87f105aa08c64fd8ac0836729645d6406595be006457382ff001e006c03e85ef00ca1a849fb40658fe20b5429e8ad515ce27c45698ad113f6019410182ad260a25243e288c311823954976895912ce252c22286310b8a3ebc92487ef098a25944dc8ae9111a08d411882d280cb0ab4982869912c607744a488bf0f8a2304976844911aa25644c78c2d11ee252c20a863127da49244644019836601942a78019001e0bfc00d87f105aa14f43fe87ef24624d643f9830b022e35c46be8de706522b94569869b1f750ca629e8a9716262c74155cca11b4106ce00c801b0a9e06cc66892330dfe16b20d9c48916ed019600d86f700ca33440228b7680cb1bdc00c800f05fe006c2a787fd00ca20bc639933d24621ddc76d82ab1e2501962a78019001e0bfc00d87fd06524d64918401980321bdc1e5401980360bfc0d98481105e1fcc2a78401199e0c9c00c87870f121b840968017074a165c8ba818d235a0f8a00cc327246620bc027801907b21254096865107461bcc88d8064892b0c9c41788270b2e0e9455543d988ca118c9388827074a0f62240c77715520e941d188231a0e473408691c888030bfc00d87f109010f2e00d87f103661fcc2a782ff19a21ff43c68777092906ce00d804f003206cc5bb40198dfe3e1c2d1845d1056006217fc3cb003610048ff8aad12aa0bfc417882692ab153c00d83cb0802255c3f887f312a92ab63c38789002e474c8f54957a6ee04b44ab80a30f0e0bfa4abc32319e241fc07394048c9f119428dd1fb0b2d10061e5801b00fa17bc2a7851b08022ddc24489568803153c00d83cb0802146e19294830b5a1bfc892440180fa17bc2a7800f13b625e433285150796006c5bb882b0df6392441c85ac8797100428d801b10560f2c2a785ad0a9a2dda28dc64f0a35255e3f98ec88c9f0c8c200830b00360f2c2a785ad0a9a1fc43fe87f322ed146e00d83cb0a9e10042d6854d0a361f720facce903e9100632784010035193e926801b0fe6006c4158d050fe225521e5c01b0fe20f2ca41864f10561fcc68289548c9f006c1e58401a9062dda1e5c64f003620ac2d184010fe20b5403e85ef0ffa1fbc06783ca8c9f10042d1801b0fde033c32787f105aa01f42f787fd0795193e00d87f30fe2) (q (ReplayFast.packedGroup 6 0xd4c1ba919d204a13045708159018a03d42b584291706130407a828305aa2f146ef80491392345409181a101362f0a07ac65f0a9e0a0c16a8bc50b3216945d48b831bbe01244e48d150246047c07a8d8302aa17ec44781a882b32b8426090250cbe153c190828305aa2f1450a82df039e15b42d28b831bbe01244e089c7139233a46698d151dca200c6c1825902b22192141c2d5178a2c0418f8ae0848f1764273423386623b420d6d18b056e0bc20b3c15706c50596352881a82c72ef43f88be28287157495080d682270e4c32d890c822306ac1a84085985e45e2017c6f91f4216a490890dd085a1b3469e808511ae059408981ed0392071c088832b19f2458492787f9005e4d14329813306a2059c0cf411382ca021437c90dd24223e842d4842d1eaa34f446b80e30ae244fc16e832d0ec6058c4b787450ea64dac0d5814301861fec089839906e1059637c8d3d010a235c21681ad046605943bb936d1eaa4e34601801701c6115c52342338df234f4042874511ae1d4c216936b035a05947aa80e312de15c43fd816303560dc417c83a7185e3c4a0d5c297048d059637c8d3d010a235c7d085a9085a1b340f682151aae0cbc7899161002e05740d587970f36409c35183e0810b1be47d0804f0b5210b49b586cd1a7a0a24141875d0e9a32fc73f857101c6037c28f81650fce02140d690fd065e203499f8145873a0f82042c6f91f4216a469e8283197e10b49b58e7f0ae2038c042875d0d9a073c0a28b170fda35c4119414581c6147c406814485071be47d0804f051216a4908842d26d61b3469e828303da0a1c3f791a70e56212c0718571227e05a40b182dd01861bac17e920b23420f841964289a42210b437c8d3d27724d9427f84de850f1be421686cd03da4dac69e90cb23b615c4992936501150a0e37c842d26d61b3469e8e471eaa0a0c86591db0cf90a0e37c8d3d0e561baa119c0c517fe0b3461e8efe805f3a1437c9337031e3bcc14e89df085a1b3469e92110e5620843c88a3d11ae1e5c3cd82330ae2147c1f2802e846705bca28802e835b1be4567842d26d61be43668d3d042a391c02781ad01c6022c20e806e80b701145a387ef00b616942cd8ad5041626fc25c420b9686480c59e8b39008a2d1c3f88b3b12264fe49d48ad513fa177c2e284a1075212e202dc7f116761fbc5a18045168e27f459a83d90cbe166456a8b3927522d1402d87011332016447788070fce2d2410588c103820a1c13e8289050608cc9d587f30e522cc425284a1068a16fc19d880913ae216c1d28af4838323bc7d58c5d010626ac3b6844503821b6a119c765106209d43b493a124a62d043f98a3d0dea4e346b891a3204a01bc0718571084e49fc8d58a1320d9082e5a48045168e2ce43f893a91f561d9459a89fd0f821a6c35486a70d421c7c59f8b410dea3c4c3f986e903ee2cc421d858101e2243c3f08289118e0d04850835b03ca46c457a41c1918207041058ddf124e011a02dc05b11de1c0202dc3d9168a20c43f8859927522ce456a8b350fde2d0c59d89fd100e08cc2e0805b0e02317402c89131c0a2d043bb87f31662480c09385eb06ba172c2e384a50946189c413838d06860d1415e82bb046e29122e0c7f127522ce438087f1167612844fe899912261fcc59887e7169217a439c85c50b961c9c3918633025608e411b86a7148908ce3f893a916722cd459d870118ba266402c8e0516821ddc3f98b31240608cc39d835b0e4a1c9c3e0869b068e2cfc2e08f2e80b7016c380c9bf15aa01145a384b99bbe2bd202dc7e713fa016c5a287ef07b216643f893a916722b5432f8b3516922ccc3f98b31008a2d1c62e8b430fe22cec4fe8e050f922d044e089c719aa1c0425c873101823b9a380c947123e153c34d86a7083644540248af48973252415e87da87b32d1402285b3167a2cd43f88b3b0fde2d1c3f38b490bbe2ccc41984b916821ddc1ec938d1c3a0d3a25cc7ef167a1f9c5a487f11676177c0228b4716861f244e08ce91d3220140228b470f9227244bc8d15138e264c66a8ad513fa2bd47748049242e418c0a983bda4322ac21d4c9c1127e33a42ef8e99075202da03fc5e9077901165a584b91692011443b807e88ab0fdc4f94045969601fc0228f7b1669011625c8b4900962cf43f88b3b0bbe1ab403f854f008a2d0457a8ad500922d14380882b199a2ce49d493f9088a289c4ac895d127e33542e28fe51ece11542228a2712b233a43508e2f0e2a3a62022cb451696021c5a48019166e1ddc02287ef12ed0efe95687ef077d01160438b4900322cdc37d80451342220c79c8f131ea6394c93880871692006459b89a10b3a2ccc42288a9169501fe59b801900fd1d8e3bb8f132416086446691ce8e13080c5458313009223ec47f890719a6264c1a183410456485c094823312791b0e4d78dbe8b87170c3944593945a2cac1ac880913ae274446180590a92152c1a190a1025208e44ee42358fb22e8a00fc6f509fa1ddc00f400b96021fc458840018016000411a43f9899e27821dec96713ae5072116d02f236908862cf8220804f009c015822c874b0c7c7b6422188ba1bf46e090e30212164a074c04b17d21fc41cd83a3074a0e840748b5b002e2d040d883c70a520ad45738dff062e235c75f8de904420ef4a1c8c04877b012c5f487f1177e) (ReplayFast.packedGroup 6 0x1e02059cc1305ca007415b81fb24ca0bd2040c73b04b63b2a02fc5f30e72209201ec73b06b63b2a00ec0371776285400e805f178600f45c19003178e0a0c4c489c1138e26fc687899318262f247688833056a02045df86a1221a26cc580886d1b7e080c6138767050e0cbc17a83910c4e02e433189af114608bc0e881c481030b545e28037177626244e08ce920360ad44df8c131a420a0c5c187110eee4e343798bbd01022c040fb869b21ce30242048ec505ea02e4471403d803a0b545e28ae1062e1c4401b803d0f9627046908ce920062f1c040834f080a17647fa93c2807b03d416a8bc5003a2b8418b87d1139225e44df8c13138e264c5e18703160200dc5dd87fd007a2efc350886d04062f243b282871066209c86e862705de4f0c33282a523ad00f616a8bc505ca00f45e4405f9792400c14180bf0b0e02cc02f843b003a1c4416a8bc50f9a271c4c98bc302ee2efc12c860882ef2f1c16a8bc5050600dc3e689c119d234843c48f1301020d3c20285d90ad64f0a05fc0b3247e2f0a059c43b003a0b545e280b308b211745df8ae10d420c5c3e889c713261b5c5e18bc90eca0bbc4198041104d02ce16a8bc5003a10ec0598bbf0d42108c58040b39706119455780bf160206dc01b8bbb05aa2f1421d801d0e22285418a87d11382271c66a8ae100923d9c23f840509922f0ca1e8bc702a605dc5de93932782076c059852482ef07b488c40bf9706007438882d5178a2c0418a82d5178a10ec23187d1138e334c66a80bf1c062f0c0bb80c3032e065409e91cf0ff505de16a80371c06022c45c8651179102fe16a8bc51c060de405f8ae11ece2f0c41f817721ca325c0458bbd08262e5a0bbc1cf05ae3b9406182a1032a062c1f040bf86f2380c01b82d5178a343416d808b039e22e45708ee5033a0644810405f887600740bb846508c61b9c22e86e5017e017c5808b8303ee0b545e2801d062a05cc01b8bbb0fa227044e389bf1336334c66a8c1315c20e9402481b5054211fc13e8e9f04ee14545e187c122a61c9205fc03717760b545e28b8303ee09d4149821305322c0418a87d1138e26fc6698cd5182602fc5aa8ef707222b840dad1b1074a012412a847f0a3224f205fc2d5178a0d9c1a880bf05c2073c8d88ae082ef07dc21d8bbf0c1231744df8988803b1c4459d801d078206d40bb8bc2836b00243fd4177967605dc58081f7107e2b8402a81cf06f20c8401b82d5178a262418f89c719a6089415081b487832efc59d817703ee2f0c19080371312271c4c9925f17921d94419834b0573498c096417782ee2cea059cd2105aa2f1450a869b14ee10243f082b915c2252407780b3236902065de8bc1019e29da004ced1006e1f9c5e382d5178a0a0c3e689c100122c7c5b682d50fce2f1c14183c123fe2ea43138bc5074233140758081209e2e5a1e0cbc30eee0d2c5b643bb90ae13f21d9c5310b3e50021d3c0491e790e8e29888311071088e1118a62806f00dc5b6439b8a621c0c3dd429d8f321e6c42487591a3e32ac30a81b107c21a4c14e819d0a22005a1cbc8491d822a2201bc0f505060b545e287cf006e2c7c4e080d91ce90e4e29887030f650d1642483451956184c29787590d260f4c3dc434590920d0c1a28d1f0f5a3a8a1a2c52f1092383c54487b124f50d0e42485a7102e284c68f4341872e3f6219dca490f9d00de5e1884905060b545e28bc918ae2cec5808037177e080c3e589c7137e264c60988ef050e0cbc313864117522b849328ead1bb10cbe41392b30eca497c5e04287871a0e6c77b8b54806f2f0c4248bc918ae03d414182d5178a1fbc3bb814b060e0a1c15293a124a60f041dd83c705b61a4c48885d91e2600da143cbc31792052c18387ef17821ddc42480f50cbe1eec37e86f517062ef434d8286860f2124294852f002e467491f83a3054a4ae2143c2d5178a0a0c3e589c11a422ef46048ce9142a2f04067834f1b860a1c87342f9873e4b4a144c73d0ac50a1e6bc83b284b3080c580415982f206a207ad003178d020657082d5178a0a0c58080f5170601240ac81cf010207dc0bb41538f9a272468a81530fc9056616a8bc506420b7c06291b501d634e45e440f585aa2f1414180f50f9a2704674832102b20b6c16f925d06a610a440188050e6217647fa825901161b3c39880cf09664b345e1425997520b545e28bbb05061f344e08ce90642219c5aa901b24ba13044df828d036e1cc414182d5178a28540fb8215177e1b3c5de873f1cf61a64292857d088e21e4907881a82b30b545e282830f9a27046748159229a0d4c8ce8805085221ba0acc159038e05de0308bc882b30b6407a83211dda022c20f81590e9e07bc74483b902ee05740aa91ad234202447b8830682ef114c6814159883e073c07a82d5178a0a0c5de81f32782099c5e0815508a63a420aac32102ba0f6c88d818d248503d61908eed160205548a682db15c2013c06281cf01ea499c3a7806f0116403c133815902ee2e0c20f8bc30d5e49bc4b48c4325a505de16a8bc5064210ca0acc2d5178a0c8414185a50f962e0c4e48049236234540fb9283023d03d60e78ae10cbe0a0c16a8bc5142a13040ac85a501ea2e0c0248ddf138e27246698d151dca047c0a9812304ae05dc0d4864b1179056630681cf15c20c8416a8bc5086634445c141559602))) (q (q (ReplayFast.packedGroup 6 0x8dc32f821c846308dc0048be7033a019408b8bb3144e08c459440a5803616742ba819d08de02344179483199a4f5c02289f3014a014ca228be6846f06d40ce846f011a1f1c11b857511c22e645e6859d0286014ca418044846f2384004823716422f345d58bcf15c60674032811717a2021c581814f0507036445b423791c200240ce8065022e2c845e68bab0fd2150c0a7800f01b225646b941b58032053c3f48019029e021c470854f001214f4032811717ce06d459489b517dd067611b819d16fe00644f5419d80360674022808d064a4494a4186ff0b4615320cec23700360a0c383819c850702344178ccb1f360234668804b050e019408b8019001e2e5456e8b1b0462376211bc237003616a4046882f1e3a0cfc9199483008a50643f7871317ce2c2c5ee82cf165108de11b808d1702167400d9483105e01145c68d2700a62e2211bc237050623845c24283811a506400d804b17a109f60328117108e20bc80a4237846e09f404685a92906006a13ec575011a08dc32f8b8d269200cc00d42378f8e08dc14c85a9011a506403281170cbe15d40a7801b0fe200249198760846f01140328117056a2bec56d80f70626236c004912912b2258448182f504062e2453e814f011a019408b80d9171a2c6437d8c90846303644ac41bf80a62eba046c08d16ed03e64958160811b021c0a7801916d206fc118882b0df64654666827d037e08c4415808d01f108c60328117011a238480a41bf91c206fc046821d80ca532a0dfc283232a02340df419d8fce06720fac7eb029d071e3f88008811b0b545b988e105aa2ad415b875b029e2ddc10e808d00ca045c022801b0fe21254007805328660ec49c08958811b2ad43ad814f16ee006c54080cf05aa0adc11887f10012177c470821d092a0c8c11b808d038e31141a9880913ae261435f89d1122607d44ba806505be038c1c4824f036e003c08b8b6b16e219942a18b75086a13242e285c707d624aa15bc3c100320ada1e0cb7d16d246545bb432f8fea0022141c087050505860b085dd0b910c363928a850e450b565bb80870912053a13ec6fb157508de4f387d322950236637808d14a506fe58b81bf056d0876043814f00322da45b9821d19be20ac00d423191c22dba10ec21d0aea0c8c02280530035087658b8087037e053a029c053043a2c2c2ce82e5288a115457c421d95fe014e02580530c4e1fbc11b882f043a080c0328117056a1674627919712d603ac21d82f5046223fc389893a846f1fbc0298627009608742ce8c4f232e03ac21d8b770463080c0328117056a20aca22896b1bd2233a10ec00f1975014e3f782870096014c5d58ae300962e1402483130b3a2f3c1728b6f043a1c4ca22845480a708dc029859d05ca08c413e845515b109f63858d8716ed08c6a228aea80a7167410187f10012019408b8313031208c4024805316ea48cc59393d701b241ac47d946a846316740328117056a2d9c91993d7163241ac06c884c80a70b5417289f30b3a080c3f8800900ca045c10e87130ece5114331866f07ee23945028b71201a23541188d2112020754029421d80961ff43f882e513e629b42ce820300ca045c15a925f132e21c4481822b05ea309c15080eb071a313c13e906b025a00849eb821d049648cc14f877f16ed0b560328117056a09d43b4838f025a515439042378fe200241018065022e2ec45c086a105aa2c7456f831300922dac5d98983019e0c5c0c4830d046e1da490d921683130ad40d180f3072204a417a88fd03110c36331866f11ca0c3218bc0e120c6221c4cf430d96d628441018065022e0ad45d9900d130623545d68d2113660bbe87381d512010b56350820300ca045c15a80d9061a235447d898f1b3e309c6df910d0306110c3318adf11ca012480642b78eb6053a130c1c904c10a663f38142850f1f9c0a74283892a053a13ec59d259509de530821884bb03dc1094259810e053c5e78b2116061b045e5425195a2382457f422f931a2eaa011c4e50045084e2a189ff0afd06d62468ba0833b053c0cac0191741062e3f9814282ef045c5b0414380362ffa089c4a50942282207ac25d0e8502fe1828251229502ce3df86b312fd00de2be89a5112e050a00ec773081a254a004cb6d05aa2f140048b1f003a2f1c14187cd13820364768401d801200dc3f390150a2d00260048bc10fde2f22004c2d5178a00dc00e8ba90e220afc5dd8a1500122ef43e489c1137e34846748c1311de50f45e38283069e370c873808100be17d41a981cf06c6496c9328b3b056a505417a81b9017d00260598b3b179201840fb8009177e0e84190801d006e26244e3899324be1d945e18595069502ce05980f4817f406c01e8525056a21e40bb40b385aa2f1401b8bbb0506017c4c489bf11de304c4e08ce905ca00745d48a15160202cc5c1926502264ef405f8b55056a50540bb41138f8621a417a802f04062efa05fc01d15c200dc4c489bf11de2ea44588dd881672c044c489bf050602cc05f8113056a3b42089c2d5006e26244df88ef178a00745dd8ba90c620a0c02f8c13138233a41728a15282a05dc5708a4f24ca30ac2208285022505de318901b007a268a05fc01d175228543e185450a8e216401b8989139234544df8c13138e335414182e517522eec5709265185601241428fe51fc6) (ReplayFast.packedGroup 6 0x12362d28a5e89131ddc789448199620c9223ec61720e911561fe8dae831f063c88744419f2e0caa21fc5d700110ade3db87b3054a0ada007c00f0b2508d600782348493003c124434d801e0d32131c00f04c50c4600783108873003c5504079801e01e221ac00f1171014600780508847003c7b7441d801e30821fbc00f273d0fae007937487b7003c9cd43d9801e4e0a1e0c00f26b50efe00792f68713003c21c433f801e323a19dc00f0ba10ce60078852865b003c196432b801e2c32193c00f17a50c960078a2c8647003c5bc4317801e16ba174c00f17e10b56007832a859f003c5a342b7801e213a155c00f17f90a1e0078b8e84fb003c2d94259801e2ed2128c00f0b6108de0078ba28463003c59541f5801e2bb20dfc00f0e1d06f60078be8836b003c5ef41b3801e1c320cecb2d0bbe2c820cac9c1016e46da0bfc08b14c6155c2b7417d840e3a5473d84f90ed5053e42e88a08283104c6c6413b8d3a1a7c4d140a58d32150c27484450149045e222833a814b2524174408d801e2d1c5da937b16c101ee5ac8ae5167e2c1415a8a8a80cf003c3f88009176a150c1318bfd1dea171201ac7f1001214c401a86950bb2169499d806716ba2c9c5cf8ae9037a2a5a033c7f10012019c4fc8b25162a2b4c58e8b1b0d422bcc18f92930f9e32dc15e82bb138e26fc06889930fb621d4227406780ce2b5c76b8b5080cf06f415787f1252638a2032c7f10012189c0968f01176d014e295849680971fc402287cd138233a40bf4045801e2fda01ac8310d2500ce4dd89350efe005a00dc5590ab603444d24019801e28b45b08bf10256049c089400f8f8e003c00ac7ef0285003e00a8019008a0054032801b0066236c004800f022e2bac5d98bef25122f7200ac8db002a0194025808d014a1bdc66887fa8033236c00a801900ca012c00d8033011a0c9ca4d8035234a1fec045882f1a720e849bb8f71031a08c2025c04b00662f9a00dc08d002a006c00c400f8032023400a800f00371674919801a801f023400a80190f52003c143808d002a00643d4800f03ea3be2025c0530066023400a8019064e1f1c0a1882f0095014e019819d08de014c369807b0e1602940a78067011a005400c87a90f8e15d40078143116a00242a189e31ae601144ae80610fde264c0fb87051529029600c8015011a20ec043c37906fe1f8a03dc08d002a334400d406780662baa029c0331615012e66f8bb2806b023400a80190f521862019c8db003600240468015064e474400c819d1922260c33587a9006601140258543006a2b9421f8b048097023400c819d08de005433587a9192200cc022832723a206fa01ac087029e019408b808d0032005433587a9192200cc02282b5064e47440078983006a05047984035810e053c0468019033a11bc00a866b0f5232440198045001e0c9c8e88065022e3f14029401991c2023400a8327006a00640a78087095d00d600d808d002a0c9c5d091d100ce002456e819d15fa01244708087029e05f45ce8983173628bc5cc8065022e1fbc5cf8035062e012c0229259056a0c4c03d8769014a235447d822904564574081c255072224f2052c08d006a00240ce8065022e348467493790cda439c60488090a960d74471407b80ca045c15a886d1872265c1c7839110e2283a025c08d002a260c1938d390276018200ac01b050e012c00a81948097012c05286fb002a0674237808d1c7e4d242d684810035012e052819d08de023403d8015010e053c00c80a50df62b740ce8afd00922c6c18c8065022e036446a846f17364b1c4f7822911e607dc616906f08fa2e7a00ac0a500ca045c00a92ad00962144004404b836a029400a92ad010e053c007808d02061bec9a483bf008a019408b85b700962c7452082ab15a5012e2db8015010e053c08180a5011a1bec9a483bf019e0114893830b255a06d4032811701b2386c4ac89d7130a23c412c8c6303660774128401582061f1c0a187e70f8e01940a1804b17a21fc4004814f0bbe0052118caa507c50876a288816836b06d4081808d014a167471f8065022e006c3f78e4106162c2c5ee8b2914f22fba081c08d04fa067423780a5011a01ec37b8ccd22fe0c2c431804500ca35c461281f711b6040c10e819d08de0294046807b0dee33348bf830b10c601140328c2503ee236c00481170f8e0bdc0a1838d0fce2a740a791cf0ec10876032811711f603640dac14f0fce006a081cb1d06ca2904569916f1bb1029646d87c7001206d411b865f014a2c6c10e86270c56050c1188ba1173602343f78065022e021c0a793c306b20ce4404810313dd08c604687ef24a22e7c4178065022e0abc5ce819d15fa2b745d080871f9e053c022925901b20d64384898f156d08760da82370cbe029458d8b9d00ca045c1188b9b106e053c9e18359043a1fbc067880913ae26146f28afc846306d411b80a5173a08c40a78087036a02945d04231963600240ce808d00ca045c06c88d5125a263c00d87ef1afa2b7457e804906322e848318fcf008a49648868189045608a40ec893c814b1f1c0a187e70f8e050c05282370cbe00240328117029e08c415b8045059e2c945d78ae701b24c3a167c0a5046e197c3e38143029e08c415b8045001206742378065022e014c2a18a2712b2036450e8af2856f02340198a42843b)) (q (ReplayFast.packedGroup 6 0x50a1d5c15d11290ce6480857c85fb1fb40bb42df8d5a1f9c1e042b9888e103446c4269819613fa10bc34b064220cc25c82b8800b06743f787e70fe600148ff84df0b26206410b9277019e473c5bd421789be47fc3988ea704d226ec24486f503ce473c10b91a31ea24892134cea709be47fc13482df25a23e7c18491eb0de60ce40e681ed0b16005c11f91bd05c2426c84692e285bf47fc39881f7042e005c08585970dca1b2c0e78565008909a626f91ff012602542328ecf0de61ba42cb82fd0212039c1ff91c303c6450c0378eed067100163f987e70fde1cc40ce8269075a0eac04980950f0e00148bc81e707a2371437981f716162e3457591b1039e188c17e8f7125360b7a1e8c093012a1e1c8bc873103ce2ecc0e3854308761cc43e489bf11de1604075830903ee1b942bd41e78f0e079c9c640058f0e02540e39277019e2f849b380050792119c5f98a3116c62edc39b87350f9e2e445ea8543138226fc27486290a050eae0ce87ef0fce09a41d687f3038e0eac93b80cf17c24d9c002877717e62d8c5db8b0f0e6e1cd41e88b9109d21f3c15e82bb1382271c49f8cd50a2a005c10b8f5d1f1e0c2228ac1c70a8628c40488aef009225343f0852508ce2f543148f6a88cf20c492943d1976e1ddc0e386fd19f23b6c9b68089042a10ec22b87cf008626fc69c88ef0746286c5ea43ab8e6206742338789002e0f4437c93ad084210ac36581ed07550f460ce826908ce1cc41e887ef0fce0eb428a873103ee1b8c2bdc57b0d95119e0ce873104d20f443f787e7075a119c6e28f5d0de61ba437c857f0c4734e45bb457f802e07dc39882fd00860ffc367857b839e15965858b8d23622baa233c467002e36cc10b86f91f3a0c22233c73107a2119c93f934d0dca14569688b7688cf1be49d68ef308ae10ac3658215075707bc1d543d18eee12249c686f51b66085436491a3002e0ff493f8043090634e491243ad8e620f04022877709124e3437a8db3042a1b248d183fd03ce119c00b8e89075701bc06e8a4683cf143428091cf03cd09a63f387ef0742028c1d5881d10420eb413483c1008a45e41e842698146208c1d68821103a0eac1d087f30fce1fbc0ce826922f22ddc1e8d38d0dea2ae2134c731038e49dc0678be103262fcc5188b63176e1cdc39a8b91000a1f2c4e08c9b0a2a2f541e885290f723d841348267018a498430b86930d2a15945d245158c521a6c2a187c9138226fc66e8503927e23bc3b982bd1ed63fec08980f889bf028c3c391ff0c9d079e37a91a314dd06760108b1681e31a843b38c68815f1f242f289c2806b1aa43538c9b127e373c6e9858720ba02bc26f4021804200d477e8230804300d45898021164208c44fc81c71382271c4df8ce913262ca43f787f3164e1f9c58a8d71165a067474c887318fe0d3c80d87310e72097c4b685631196030459286a11366240411c8e95040e222c3b381e712660baa01ac231006a1f34118889f15e500d60e3802116521fbc593862310660e8459089c1138e2724674899312f21f9c596819d1d3231fc1a7873106a600d42c98b250d420d9431380f086cb0e8491f834b002e1d940858657273a165a078c833074219943348515034240d41f0812d002e0a9c1a586571c8e463201acb2113f22c741b283a880432ca428183a10c4603c40488647029600d4085865728e6008410d4035906a140c1d080f10122494c3b28af30462227c0a58b25035e191c3f38b2d0fe61fbc5938b1d0f9e00d44e38b1913263812078c8350a060e843118af30fe62c543f78b27046227e40e38033002e2c7413a923f0efe150c3138ad3113e1f3c4e089bf11de201c2bf857b01e210ec7ae8b2513660aec444450380fa2ca458986311382271c4df89931826140c3f98d708a07071c3f78b2715e620d431b838d0c722c742a189491366328459286f50eee052c8e78fdb24a6355c6a48f550a06115231cc7ef164e19044dd91cf0eca4a045924637838e1fbc17882f3184e07dc0758b25091232844a4853d0a862c6c6618b1c8c631f3c1184623874220cc3f78b27046227e40e380950efa188449a92530c4e2c743f38b21165a1f241d4c54313820ea439c91b68c431df41a5461d855e366a026c7bf0099186e19094268b7f167c2df42ed8f820bb20ddc77703750aa63e082a88c3311144e746178a7a3a3a2a6c7870a9916de2db865c8c1716dc31046078b6e1fea302c5b70c45180e2db861c897f16dc30d44bd8b6e12f225dc5b7097504e62db84be801304e400446018c0e00222ffc60b001104d609a8008896312c400445fb8c9a00222fac63d0011177631c80088baf18dc00445d18c0a00222e5c603001117063008008895b17fc004444b895a002209dc02108c6414a026c7c10275001e0148006804f009c026400d801a112a218c7a5086116fe418897c8b6b1e7464f45b380422a3213dc31504f506163f381848b630244699446b9ce611aa2d7c0951ce10f4641883d08a07140c33c45ad9daa0aaa2d4d2c50555168e9ae82aa8b3b41f412c4595825a47222c9d1ff23d914762d285b48993132428e45878a7a1b822abc31f1a81153604a86488a5700a45594519805626e228bc8411c6113fe01689a489bf00b44b2445b8dfa116a25cc83118ad12be41a883c89430c8492141938ef2064a24ac6f92771) (ReplayFast.packedGroup 6 0xc4c115433b8a521774349430f85aa0f7a08dc11b028504f609e819e85c714c464942df83ea08dc25a828682371fcc08d414d9afe08c208dc14d046e0b3c06d82e9064a1cc40bb80790646011414c83c10556050c0e3823d0a7a06f435088c5122e046c11b81c70a7a331c195411b8ece1da438a811b233d0a5609a843e829b0c8c022824901b60b7c0a6806b00da42320a6c2df05d21cc41248295029a036c04f82ab0e720b8c367826d0a3e15ca171c2cf03ea0b8c12c856f1496174c82d8cc302850b8e70c8287061e0b8a16fc73104920a5470c814d050e0b3c06d82e90b3209640fa82df1b920aac39c82e306760c3e6e482ab0f86150c2a28547095a15c4062830f0ba608c2187c0f7050e0c3c1d588f51a2a047c024832a87573ac4166851906550b7e2cc825905be150c291433b8f861efc0fa859904b228f40de935106550b7e0fa859904b20b7c51e82e3837a278c19542df83ea166412c809f230646741558177046203644ac8d970286111411e81bc852b09240a680db0e620a5414381f50b320964167832b0286071c11e854313c606f214ac249085e036c4248731052a050c171871d095e0b7c00b86c50efe1ed2171c849054e0a94812806f274206c434842df90921c7425783bf002e06141f088270cfe40d214ac2e901b609240a68523085e460c03c8287059e1cc40a1823d037a0a54320825928d20caa14ac42f013e0aac11e81bd233a08c48c1817701b2256414381f5052a163c12c85431c4108f637a823c852b06f446e877d0879092614c83c0829b036c39885a5029a0f04307856b08522a24191414d81b61e3402240db81b6011208ac53d0b8a41742528419029a29d206dc1430fce050c06d82e905be113c24181150e6206d40de86a10e060c9c0e382370bb6071c29e8aa683fb176c29e9048822b0ba415587390e76050c0e380db046e14f4191883305be113c24181bd0d4206d4398828703fa1c541958cc7022a0b3c12c87f302ee07d4124812683fb0aac3f98177064e0a1c0e385db037a0c940fe832a849304b440f9263042e0c2c11dca97046107f629e86a1118a22fc9768917080a101c8cf86cf1256073c0e2c23903fa07120d1c833126a049c0968651103e40d415282170a6601ac91083aa81b7050c0e3832706460b7c0da87e70556177c17487390e7620cc2278483037a1a8419280db0c4e098c316862b0fe609240bb832b024e0b3c10181a3242e1b6433187650e2e0a54132882713a20d741c6823a834705dc19382ab064a263c4cb8ce91206406c2b181f512662a2a093d23f0c422b0a06dc143038e0c9c19182df036a1f9c15585df05d2113c24181bd064a1cc417185430a92152c12c8d47050e036c4eb89db132225e4195921701e207d4826866904ca068c331411b824e04a455840db8e6206d46a382870fe605dc0e383270fce0aac2ef87390a9e06f43508325067619d480d829512da1f840fa832b112e24740db804903fa036c20d84d5059e0c4c0c48dab01d6046c21d84430b2e198c13a812c8237046c6df44d5842e27b403042e382861f9c15582e9089e120c0de86a105c6230c4b342e38646050c3f98177038e0c9c2ef82e90e76120c0de86a1089e0c942e285c709aa3dac38a8019025206dc16982750c4608c419d89d105c60caa311c1bd0656086c0308cc7059d140620292ec89070b7c0da81430e62188c02286f509fa12243bb86c9271a18c428084828c6324c4723462385be06d40a18731057e001402281e78dea13f424487770d9207b49058219271a079c99f87b70907120c7a846038dea394c36445f1a0a6448c08584a08b6714f411944038e9e10bc30093690ae2100c539457f8b6615fc2e641c989fa1bd49b081c9268a01bc09983508b67414c15b857f812204f41308350856f30bc15b91cc8af700bc51e86f50a2a15ec37a86c909fa00bc2bf927f2796414a2bfc0950ef22444375457ba30613f437a839514c216cc1308351027a04dc617934f00de4e3428089308acb080c97d4515884e1b2213bc2771e750ee63f9807886ff166c2168ff526d2292c1bf83b900da182a227c44f064512fe15787f302ed11e615782fc889f113c0c58078823b14b408e444f889e1594118444f889e145402282df036a1cc415f8321097e11e4776857b028512fe25f8523838e050a227c515055601140fa87c305be06d419382e9064a1594118852306a60d9c1ba919d06ee05dc74482bd05760a1c2bf82370bde20144eb894f0ab615640688407089d15fe2178a551dbd15ee1908833000a0184931821b14f63b7c04c4565855e062c0bb45238a2a0aac02282df036a0ba4190914d05b607b42b292630a4615ec94d857f05160ed430383a107bd15fe3a78e89084a451c7de83890216162c67a457b864234d469c86068a471cc41908325046605dc15e82bb0af61d3c201929b0116128405f85230ef21bd43d944039d1210948a384b11f7a0e2451e84030b16452a2b2c565008915ee0a480dd04ca0f9c3f045659066050a28ac2df036a1cc43f68177055e08c41bc84e1102e20fc02244e180aa07bc0f692b506420de4407837f0702124410e914709c24a6c36480bf060a1bd48d045038472081c44644df863207d21ffc88d132d0f462f89408875b20fc1bc914d00aa205c801816d0c0601b47f842df85be))))) (q (q (q (ReplayFast.packedGroup 6 0x18e615984ff25ae1aea31bc7311a3e1adc0a484fe8c63077429e869b0f9e38d44e082b10566348464d87510d76188427f46258f9e28fc4e085d91a36410c40b46238ea21492310c53d0bce46ea309c5dd0f2517362f1852a8b972e7c34d8b9a8b8f14f476245bd8bae163a0fcc53d03f1162680a81768ae72cbc5dc8b6517ea2fb43e685430d424dca299cad71c122d4a28fc43b0c11144650d8bb28a0b150c76244d58c522ee225acb4b1c122ee20d6c1ad120109be480866e8397347c3ac80e3039609bc17044838962022a146c215051903d630787fd01b6289439888410fda2a2440b8b5d09820d4c57480f51a3627046ef8b0881eb393c51c80f488f31f9c5fa44718c5a1e02227cae908020c744f240518e22036c02884710472113c4c74471a0120142227c99b0c75110e367914905c1107e20f936487b7036c1748287036a08dc1ed9257094d0f1e37c845d20a50f062f28ea90c2d0ca603782dd04a20ca21b6c5c10a1e4674153874b0e360f921b4c9070ebe17a42a585bd0afa206c11c83488613179431243059d2a1b6436b8209135d0bfe74a89af0db90b7e1b4836b2119036e06d8044839b022c81e81cd047e4232151c81b12890a0e2ec90d90b9500c68c8803083171dc44a9418594f61b3a06dc0db064505be37a85cc829b11a446e94290ade07bc845413581460a8a08dc831104d036e08d80db0e620a0c09a8237029a183c1e0816f030a1e34308860d0e9e16642c891350932416c20c8fe6829b0a6406d814d035e212409a8237050644dc39883c1083206142cc858f0d1a3ef42948468830b0ba439880db026a08dc141811b04b212d40b7c2830a65053609a82370506036c424811b05d21cc434986910a52166426a41358506036c424811b0e62153c0b7814d102e0aac0c286930d5e14bc294823102ba0f841ef82a7054a0c2c037801703ea062c20e817702162a5c09a819e830b05bc39880db1092053440b83c10a9e0a0c08d81af031605dc20c818507420e740ae83c71d4a14a4381868d0b1209420c2c54f0ae60ba40de86a103ea06844248817055603641ac88a5065640dc143818504b214ec238414d82de153c14180db1092046c17487310bb205342e58e7d0c26185429e82a704760db40d0868b03ea0d0c18283dd06160c84195823101a60b7c38181b503ba11e417f4305835e30bc0de86a103ea153c1ca839d078605dc1848231256a01543a792e314f602f418243098a7a034c184436d81b6053473e82a70b9614f408d85d902de212417483e110aa0e540ae823102ee14440fa81bd01a61a84184d2e9294908ee42487bd0a0a1a2c241414d81b61cc41e0814d047a050a0a6c3c102de0a0c06d811b0e6208ec143862105d206f435085d904b2113c184836d0eca1e8442f898f1936110c42483dd03ea0c840a6450f8b821744037444f909214a4345815d07c21e8c1b6c34b02850c260de8259088a14ec17486a10bb221243de87b3054a1d9442f898f132a326c48a8dd30b02101407586d114f6147c0ae830884770aac1e0816f0506036c424811b0e6214c438183930f7a07d402782a5030a0db4343851f02ba1e4c1ef81c70fe612e4185823b02ed0db624d850f19dd061638188490a621ef4152804f072606142cf889a82df0a0c06d811b0e62113c1b694410782188406d944107821cc40b7436d8236113c2a7828301b62124398836d0b8e188c11085cd073e06bc0858693198a3a1c6a8852f0f4e41c2018c031002d188e39880db0236113c1b682830c43050c0c2c8490742209c019923f030a29ec32b45c786da113c141811b0dea1c0c2c4c127028515ce424823106421abc70992d1083629ea238c0d3063218721b6c44f0506036c4248731078206d41b6837919560e5c0bb82310a5e06bc0c7868d03ea0d142cf80d3185e0a1c0de943f08e1113e141844f0a67046c28fc6210285144606d852910921cc43bc85a70f661bd41e0444f8a9e0a0c06d82e90e62113c21186a1037a14440b7c16f0dea13f42638df48a231bd4424912f035e1072227c2590a2214ec2274511846e1cc417480db02360a0c26ac259096b050c0ae88490cbe071c3f387f30972473c3bd82ab02ee07d411881bd050e036445b832a889f046c06d81430fe612e40bb844f046112964248693067e0f4c649444f86a60abc97488ed03ea3594195428381b6046c39882830782108c227448382ba0f82227c849090637b41ce82a5089e2a2440b852f0f7a48d420d81b30602167c1e7910289071f9c0fa87ed02ee400c0da884904b2150c241815d0b6e0cac0d7819b19fe0c0c118830b055e4ba40ee88ed0592261c1a98dc9046d120e0fa87ed02ee212429485110b4e0cac9e6881704620d4c97481dd06323a5a141c29905050eae3f388491bda0e74152844f1512205c29783ab0836162418083cf20c1113e33b881507c10dce42485310e063a243de837315110a0e06d88490236197c17482ab089e1bd438181bd06560a1c2418091073a07d40a181c70fe612e4019817704620a0c12c448381b64e840a1444f8e62036c4248483089e005c15287b50efe050a241c5290a221eca227c6470285110e1d08142875714bc424830306120f341e7841b07561a4a214ca992051106e152829b0f71106637a912e875714bc69d87b924961bd43c9422b8092) (q (ReplayFast.packedGroup 6 0x18a000c2af01a614f476b87cf0bce178c4e089c91936346c3af8d150aba3d9416688810a3222ec818800101da06a481b403980ae0c5438c8039010e20fc35240398fce400c0a1831500ae00e435287e70fda02f41858be3146a2f5c5a58b111e2e2d945788ec50f9e150c2a585491382271c4df89c9177234846698993182625e4311826f075a2fb4826820f172601247ad88e3085109be18a87e70a862ee402b8af10fda2d94588803916962f5c51a8be3017a0c2c313862b03fe01245c9820f0b3621ac53541ff8a92152c15a83e905e20bcc0ff81fb01e609ba1f4c391071e24cc49e92c310b10eb615a82031c2e309c90b81890ece24cc49e8859044b075411243158fce050c3f3831516210e068328b06862b1c64352883f00ae0de41c08753102e176401c87ed0fd2400c5eb8b4b174e2fd45b283150a7a0ad49498bed192e1bd43018e1903da10146a99053078e10ec26a88d917710e0601c87ed0fd2400c5888be316962e9c5fa85c716c9015e3f380570fda162210ecfaf09fd015e01c86a500ae1c643f6821d0fce1f5c9e38d71200601f46e88a3516962c4478b8b6517da2e4c19cc7cf2526271c4df854b0a92264c60984f110b203c44998c26843b1fb41f787e704390ae65ae929316b5087635280570fd21d4c3f680391ae2400c03e86e51c3210145a58b11174e2fd45b28caf0a7a326c68d93bd0ebe15742ac8f650b99015e01c87ed1ae2400c3f3807d17c6015c5dc840b1e2d015e01c80570fce1fb45f18dd100fa1c6435287ed1ae21f9c41f8b111e2e2d940ee87cb0d3627044e386591a42346c669859b0d72393c5c982d515e21cc41a98ee50542087202bc0572005077e20881dd27c1015e3f38056819b37a4602405780ae077c32987190d4a20fc01c807d09aa2f8c5dc8a3516962cbc5d382b90f960ab42ed8747138226fc51f85b5196e033464d88ef07d2104c86b8fd10662135a0efc1df00ae1a943f3803900fa2e9c15c87cb0bb614f486789c120d2481a0efc03900fa1f9c15c87110ffa1f3c4e08d211936346c1638be316962cbc5888ba717da0ab431081f91bca077c3a142b997c62fd45978b110c622e9a02bc03900fa2f2c5818b21173218c449c40398d4a0ce438c8379107e0e0435287190672400c19080bd0072194c3f687e7256a03143f4837905720eb45f18bf5174e015c5c944318e320c8402a8379107e4b441ee82a710210eb638c83210dfa0f249f284148573194c6f48bd709aa2f8c5dc8a3517ea2c445b28ba717da176c9c38dcf0572252c4a889130ee6254c6168f6b0c46149201cc6a506721c6419080bd06f220fc01c83818ea6138440b40bd8e320de441f8eed14a100e638c86a506721fa441f83210fce015495a837920060eb46f48435009e02fc08580bd22364b8c0f4885500d60e0401c88170e6210c43d68be3174e35845c992bd092d0eb638c832100aa0eb4218865086730a643f6833907df06746e843398d4a0ce41f787e90e321fb48018fb509ee1f9c3eb857289ef3ed4352833907de1c6441f87530fda13dc64b8e19039e1f9c2028bb916ca18945d344f78fd21fb480187e70dc90fbe3f687e71ba210d435287e70e320ce43f687e920063ed41f787d7278e28d45fa8b1116ca04145f68b9325261f3c4e089c7137e346c49f89931eca485c07884f109ee05862a4854b10b220a4089847102c10fbe3f387e90fda400c1f786e59f6a2fd40828ba7291e2fb221ac7e717ad0fbe38c883f02de325c1cf810b1d0e07c43d380691dc210d219cc7ed0fce374480187e906721f9c14c8fb517c628d45fa8b1116ca041434d863103ba2e9c3e589c1138e348468d865919a61ae4311859b0e6a2e4c57888811dca3ca48d843398fda400c3f482990fce2f8c5dc8bf5165e22ac082840a819b194c5f18bb9146a2f5c59788ab174e2c445b281050c5207742ed87cb0c4a32dc4e089bf08260354066893f0aaa433447785fd07dd075e38c835319560b2426081d706711b8e0d7839f07c51b8668e8f7308691b461a083e08d6b2cdc00d8ad48d672d0c9498b408d4b1f9c5fd46a3884e0022343c0eb050919fe0fd8a088cfb2d0c7048bb0845f2cf41178ae28cf32f6c5c58401217519d65d785431e610fc644f844082571a6c30e83f1207502ee15a853d025603bc06580ba8cd72b4c5798a031631105e0ad84168cbb326c690871906f2252461982db0bb2073c79293cc8caf195c35c453b963614ec58e46578e621ad46eb88168ca714f47614651a7ca403a327cec516150fc639883f089e72f745f7869b09e5021e04387188817150c71a41818a7a326c2ad85591f5e24fc0c0840b000d060629e8c9b127e3ebc2ad881b022622cc0c0464da91a2f9a0bcc62d02f219a20b2c66d02ca2522059c52b01660b32238c62b08e10f465e78b3d179a28ec5ab42ed8d420bb2134c3d104d113ee5f78b450d363eca0a7c76f1e2503fe0a780fe858b13ec4d6402b9a4200ac3a88c9b0d36527c4428949056613fc2ae82c5245919262a0853f138e264c4e08d210a4a238c490888518b60032176c9c11292271c4c989bf05da445c9de8aa28c471a6c39b81db0d7100ae6d88622805300b4014802b229e27e2240c48113f1191e67e8a108c7b348464d894925ae1af2207c40f080e062c292463b9b621d447ba88850a49) (ReplayFast.packedGroup 6 0x326c6748d150cf2025c1a7800300ab01542924109802228c45f98aef063a034c3e7826f13822d8c64d861704650416008801d044215d4369865f165a2c8c58d8ad31632104c3e489c1138e348464d8cd525b2027c3b78af30cd60b2c009843b09da25043798f5d1b8a248460c845107ce042204fc01116462cb40678ca11af1007600e814280af0dac368401d974e2f8c597801d00fa2bc4588805716950206069807d0f9a270464d9105065d01563e689c11a36326c0698a1f110a15741548080803b2df40a1801d26860fc4027876f10921bf429883c91db641bc6978db30f761ecc0ae845703ee08543c182a10e623afc21b8131008606bc24e819f060619c42fa83cd02e2031402a8105216e2e6c04f8afc820b00445f08b0f013f07748d987ca80ab004459690b7163500769a1801107e2007402a8b9b15fa2e7c2e58ba50e66432202ac01107e201545f98bdb1612100406790c90f820c6a02ac01100aa027c5f08ae501a6434c85b80ed84662d6204fc0110d36432458784110f9a3b2c4e0835f0c7a2b44040cc05292e0ac415984fe80ab004429886fd10921cc40678193246a1ef45f08b0f002e0a9c31885f5035e143c20e401d80222cb45918ca1164e2c6c58e853b019e00445968ad313f20fc43e5949729223b2c9e089c1137e0204690852506c6007453b4039898e1242008c6a50e3201541bc803900221d4c1b993cd1cfa07bc22140558e3200e4008805501da027c35240ed8072004402a860f0421015635287e700aa050a05ec6031aa6386202ac7190072210400887ed017a35c403e875306e6400c3f487e705aa051440b8a8900aa04140768b510a7a0ae2076c719007221040088753017a0b540a2881706a61fb46b8807d20061fa40958b0915e62bf4568853d01a603b20a2c0110ea61c6401c88410fda1f9ca208e7d0a2e0a9c0d7868b07ba1f541db412b8e3200e442080110fda02f46b8807d0ea60dcc80187e90fce1ab432f8817151201540828b2f17ea2e9c29e929315ce2884000410580721c640088753151214bc42088170dea48d43de8ded07a60e5a05ec01100721c643a98373200621043f683f1017a2c545a88af715ae2d3c29e80d30f9e3b5c4e085d90bce178c64d8d1b102e15741a9840705a241e428c40bd802200e438c875307e2400c42087ed0fd202f45848af315fa3e2c568853d01a603b41a9890b102d03b630e908f0d420e0205ec01100721c643a9837307e21fa405e85d9288239f412782a704761bd43e789c1193603b45cf8401050503b680187e702560fc43e789c91a2a000c4df89c10fd2021c15792e92526157c5c440bd802200e438c875306e60fc480187e90fce210440b8a8906a601541d58397079e06bc0c7816f06020d140fb829b14f61d9436787cf080a27044e38d1b132602f436c925f24a22c9ca1f844e817b2c945ce8ae7055e359202ac52f04a2129483081af07a6492c2db4011853200e405e86a50fce01540088be280ab1c641bc860f1b920dec0e54011807202f43f486a50fda400c07680551dd200445848afd15ee2bd434d80f58a7a389202ac719020a03d414e93cc802300e405e86a50e321fa43f6900300aa2d745a88a0115ae1a6c29e87cb1382348464d865d0c460c8459893bd222e006c31b801080ab00e405e86a50fd21f9c80180550bb239f4082824f02561f2c4e089bf1392326c3b98d15000605145cf8ae9168602ec00d41458f96272468a80031382326c71a8ec5057a1ad202ac039017a1c643f39003279a0154095c53d174d015601c80bd0d4a03b438c829d01ea347c0a487310fd2400c3e589c1137e348464d877300aa033471a894905222e7c5748b430d3a2e2c0fc80bb11c63e2207ac71906f210c4357839d1bda0d0a076d42501da0c7ca2440ed807202f435287e70fda400c3f480f5020a2d9432980ed056a2d2a082c6150e3210c495a83210d5e057497191472122169c3bc914a81eb00e405e87190d4a1f2c4df88ef1382400c32988410fd21fb49e68d1f0362107431380f516ba2d448fc869b0642197207ac6a5007202f438c93cd1a3e052439887cb138234844df90030ca61fa43f3877300aa03b671a8bf480ab1c643e082b5057a1ae435b81cf03b613fc02a8b36817b02f43f480ed046206d421180390c1e1fb40bb82af065607743f480db200607d418c80f50a8609646da80c51ab903d615787c525d223dc4c082cd1fee1af2076c7e717c602f438c80390d4a0fc480187e91082183c3f682fd01da36d42cc8145018a15ac6b8840501ea2c244fa8af715a204ac657869b1a42346c35b875114721cc40eb881681eb1c643f481dd059a23cc61684c30d761a6c07a40ed85fa02f41f890030fd21fb40768aff16123e2c20540ed8e3200e41f8860f1082077408287bf0f8603b4657410587e21f9c3f68f17020a38d20a2c7190c1e21042cc82f11a3e204c0d88d550d2e37b43d6814485fb1f9c59742f18c1e1c642cc856b1b6a0dec420881715120df423e809b0916041c1e7818f0c7e47bc46e40bd8fd202f40da8423200608dc118832b09be14f419582fd03ba0abc97488ed130e07d205ec0bd200509be34d87cf1382348468d949f0c763c0a076cd211a36195c35d40bda58250940438fb5287611e43188087833a2cba031c341002e06bc1ef405798f2))) (q (q (ReplayFast.packedGroup 6 0x1fbc0678e990fe64a62014c4b702964484233401d8cbe040406a819d003a153c3e589c11a42346c06c802905821fbc3f98b5c8203004406a819d161e0404a08835709d504063f9801114621fbc5f993670b461cd439b857d123a192c44c85a111d606746a58b0f0f96270469086bb138e334c4df81c7003a153c5b19029055e4ba418d875f23fa0402084c901129104163e689c101b22d3206acbe3165e00446008b110f96270469086c117ea1e7c6e640a190921bf404b85311f9a409202bc1b100ad027e19780ce812f1bf42d29291009e30bc22d8e8b010f0a9400b40278a621bf43d9401d803a009c02240818a7a059202ac5791381009e00e8ba1004e00747da8bdd00aa009a03ec01117f1015604b8011003a2fe2013cb29003b00740138104803b009c11b801d00220aac19385ef046206d40a187ef0fe6036c0bb83591012275c4788a170655009e008809f00aa020400e8055004e3ed4008819d165a27e45908b190bde104c3e4814113821efc64d8ce914fe067c2b088050e7e055c80a836280ab004400e807d17c248bc5e58055164501f600e8027010e01f404bc7cd1382326c68d8ce92106025c6908029031d025e3e0809680fb007401387cd138201f4043c011165a2c8458c85ef0f9a3944209814113821cf46c187bf0a8214fc64d8ce10ac2055c4718af281033ed4591402787e2009c58d80810fde2e9a013c011003a021c0138be1245e2f2c02acfb10f9a2d6424289c0804f0074043802700aa071c3f78de901aa033c18481c70fde1fcc05040d5802214f45ea8bf30f9e176c4e08d21193642043a88621043a156202ac7cd1382326c6748d1b0166420c02a92b1012e063a02ac7cd13821f043e18054816700446004027803a021c01381c70fde1fcc29e80a10166042465740b3802238d45f940a180220abc96f8b632336033c1618eca804f075c01340978f7e1a7c0504027803a1f344e08d1b2562021c23780270166433c067809703b902ce3e689c119d2420c68d8c9b293e04ac0ef80a18d3a0284059402780221f344e08d1b2562271c6698c9b17aa2c3c6a5949f06360b242aa898727c24fb406a869d0bda246c01382570a55075e0eb808683bb394458141d780221f344e087c30f820154600401d8022007411b82310556075c0e387ef01b61fcc0bb83591b4e034c0fa4105846204140fa41d7803a050a0cfc5f709b903b61b085f901aa327a02acd21193633a4a4f89492106376c31c401d803a2e6c008865f141a03b458d401d8022007402a81c7033a1fbc29e8de9033e2f842f280cf03ba230c4eb880906b2075a0eec19d055e075e3f98b58833f01543f7819f019e00740ce81c70bca075c7da87cf1382326c31085fc83af1fbc0ce81c717ca3ed43188b06833f004402a819f0fde00746f481c70a7a06743e781cb937e4ba4a08419f9f6a06720c9c35300c50156597805500222f8457287c9138203645ac8c9b01a64414119418f8f9e2704a4f812a80ab2cbc00e8054828b167c29890eb0d2e1a046f640558022300451a8af1063a1f244e08ce92106326c243949f02561efc3e086990142434402a8ae682571f244e08ce92106348424392b70a4a221466e82b309fe4b848b8402b80561f22084c0d9253e252204fcba516363ed404087cd138203649f5409783ba3cb44e08d2119d2346ca4f90831bb643a49f6852509fe16aa03ec0111a36326c6908be11722342ca4f8011161e352c51184c318b63e44898908909a2097c295402b8162270200ec011003a071c0ce87ef0fe600ac155823703ea036c0bb85e501a60d6469b8808805700743f7819d0102071c3f987ef033a14f401580cf00fa2b945748dc715a101f62f290d4805700449b38aef16c60c74378401d803a00ac11b81f500fa00448678287046206d415587f7065605dc18c9307055e0d643df8df680fb004401581f5046e036c04f82cf046200741558423055a0424069807d012d042637e845d0b3e14c42de84930a7a1794280409f805607d411b8231003a027c082c3190655027e110823101a600441558097878208cc1fb402b8022007404b807d013e00ac5068b9b15ba2e9459b82ad0102433c5bf87cd138234846748d1b21063ac457e92c721d24ebc8d891310cfd02060088ba5019e2e6c2e58a9315f900ae00e802b013e025c03e8105010227c43e789c101620cba082c011219e2bbc06987cf1382326c30b832e80572f8c04f8097003a01f408280cf09021f3476589c106c2348464d8ce91e22175c608802b0cf10416008865f14622d245f9936715de0ab40698c050a7a175c6088b910f9e27046908c9b1a3636c43a88f7d082e388a04fc011012e01f400e865f165a2c8c58d87cd1382271c6908c9b19d2335404f876f219e2c6496c8b1908262b4c4fc85750da62bcc33582cb002610ec276894112861bcc49081f708a246c429f81db2542158a04fc011165a033c04f8f111632175c60840978022007432f8105012e28345cd80ed95ba2e946c289c1058203649f58b9e812f088404b83f10f9e27043fb801101da2d6406c8be081db348407680d918ee2bdc56b8b4f27c24c1a076c01115de2e442c28b0e812f0044110809717c22b94067831d01a6434c1e080ec812f0424067809715d2131456d4097819e0c746c28ecb138227241af83611a42) (ReplayFast.packedGroup 6 0x4e637a8c2f235e36cc9c68251002e118428691ab0d1a1a543d9816911ad015602a8b7c81bf007408383c106f20d0a02ac107003a28f400083c1068a212402a81af01be0e041cc9183061d037e0d78093109200bc51e86f5184a0de41a18215191a15ec7aa879b24fe1ba2058c3bb068501561a28849003a041c51e80010dea0df402a91830af6235c30881b10b9e0e5400b87ad2682284a02ac01d020e0d141e086f506fa0d0a000c001064600741a281070782000402a8b170f9a27044e48d15000602c2069c911189102c6120897080c708c41e9817680ab1bd451e859921c6015404886430b2206640c68e0306f2018c13081eb204a043c037834302d60d32031c6f509fa154c3d540558dea16648718cbd185e005c99b934506f20d0c02a88d70eae037c08740558dea0a5c99f86eb1de213f43db81f104da1a241a64001803a041c37a8cbd07820d14424816f059a02440d78643000208dc0fa82890462179454b80d302ee44141a0894f1aa20de44eb805501b60b540c9880880030d141e08107003a0b341f4816f0d5a00044fc828316322c6c2f2853d0f9a35b46c189c1137e055c64d8ce9016215646ea8801120a097c20789a90d522782000c01d059a190c0d7809102de212437a8cbd00020d046a883790272015416a806306a60dac8c1852f281a04f446b8246827b360c1e7405582163a1c09e4001803a05bc32f86ad0776015415081f904de0a74138800104110b360b788490dea32f400b9123268a352422a8f5482df212437a8cbd147a0b7c617801702de4cdc37582a51de20b5416642df8b32212437a81af0c861a442c890250aa6066497f4107820e050a120c3e516d104be3988824820f2df41e08345003a2cbc0838bb90a862fb40978b930f9e271c4df8cd319aa264c4778c8b1ae618d45f68bb91726111432f8af11622080602380490402404c36e412f9772150c059878d174e17941204107965e02cc1c083c1068a041c04d82de820f00741a283c1070204bc59780b3020e0b7e5d385e50a7a090676b8af0820f2fb459788490b32041c16f8611204a090446b82a717ea1a8457883951b0a19dc34589c720ae264c3b283e10dad0f9664d85792209026e32181af1092166404d8691299232321f0c43b22690e561f283e1072a0b52083c599109233ec7de856d002e11a41528057020d04be1f4804f079a167c3c687030a62212424d812f08b20c6c00b82a500ad0e061c08142879717941e543e9835e212429886430b3e1a521e9c23705122a5c0fa42418c22235c812859910921dd482b85290ce6005c120847b0b1d0f3e137853d1dae09c202ac071140201545a843cd8b3e14c442491030d1a06c46f688d7054a0b8a1e0c3c102850f2e64e81f4878308cc1c0c38101650eee37a81a70e8a3c8c1dd43bd855a15921dbcb8b236a2ba21c0c381165d0eae14e86a10de10e5e42487030a621d141be82e3035e17d4153850f0d250e2e42485d721d60e2c2e888d6871721242eb90eb05c60a9c287438180e22d921bec74501410d160a18b7d068a2f5a1bdc2650a4a17a440040558bca14f43e680551ad90d161a280b286e700bc104823b0dea32f4789938d1ea210ec4988e470d9a10147b38270868b0d141b987cd1382326c5d38a3506f62cba1b9c233249d0d1600e83730dea28f401787cd138233a41bc924f230608cc74c87310af6145427e8cbd06823d440e4834486f3069c4ea8f6886e7050c1b9801d0d5a2fb45d380b317ae28d41688b2f1622493c3e684871382271c4128d831936334c4c9825f0a120de45fa805f1366485c1328563110a21f4473905486f73cfc05843798e22278426785b30ab10dce0a1801d06e61f345f680b317ae28d45dc924f06f22fd4350805f032a08ca05bc0b71d310de64df88ef0e8a351c5c98a2704650dce5979015003a2fb40598bd71622493c54387cb172627044e389c919d2264c68a89791d6e1fdc5fa80f1242e28d45eb80b315e2012476883618bbe0ef474c43579b7e2c221a8c03d00be158a0d1ce990bbe05e4558401d803a068c3f782e9036a08c414487f302ee29e4195409d813a0f2a1a6c3511d5e36d20a3c5a50a6214d494891370362013c2db850d1d7e296c0a341a3803a050a0a3c8490b4a44dc2988535252235bc0d88775009e12340a340118022068a15bc011056d04fe008813e868b00442bf43438022181a18ec0110c150c6e008860480cf004403340658022019218cc01110590c56008947a860300442d642fd80224302178c0110c2d0b4600893f4859b00441c542c980224d9a161c0110b510b06008934c8573004497542b380224afa158c01124ed0aae0088cf28553004484f42a1802228c214ec01117e50a660088b4885130044155428380222cb2138c01115dd09be0088ba484d700445f5425780222f5211dc011172108760088bb6842300445f0420980222c3a0fcc01116c5077e39f828883bb00445f08e991795075e75982090699072e39e85f31049067e2bb8e7a831f028c294872c81ab1cfc401825b0d71028642487750f661ed42948086812f14c44578144807f169437e8531012e0284812827104d61eec61781af007d007606a87ef002200745f080d5033a033c0088be10fe6434c5ac41658022072a095c5df02031fbc1a7401d8202035400e8d6b038e)) (q (ReplayFast.packedGroup 6 0x45af80710041037e41a86410b32078c2c793d9002e311c91e40d980022fea064ce99100217945cc40b1831a0432055c7ef0c99028e88680f1034500060008441113e137c118400f997a26c441980e88003003c0008322807711ac9a580a28003003c4b880010fe6003c082819c803b177c5cc40118e06166c421842d1ff205b424e852d0639003e000819d003a0044007803b0512096416784bf01561fcc244817703ee036447d82f501ee07d2055c1c70a861fbc17484bf037a26cc47d81f5077a0caa01dc00f002200040ce81c7003a00ec10e82990a8602ac135877709124e340fb843b04e242c416140ab8162071a01dc0ab001e0044000801d01921ddc37a823d0296235c0d882d500764e8400b91790a52368c3088a128193003c0088001033a1fbc0e380c90ca6037c5ce915b15cd037e32980ed01be2cdc8ad8ad481db2e7c8ad8ae8819302ac32f800f002200040ce87ef038e00743c680d301da28845d78b4117122b9c58382ad01ee377c02484e9137e272435486a7182623bc68a82850cea047c064848e81db1a843e789c1138e26fc6698cd5132623bc0768543192a26cc1d882ad0c6a2b5459a8af5020f111410040ed8f9e272468a8003137e304c4e3899313822e0459c8adf15fe03c4156910d04064a4c54580490ebe46c42a58fe303a62912069cbe5144a2ec45a18b8b161218643e740ab801e0044000819d0fde071c00e80d30ca602ac10e826f05320a7412b82ad0bb618a4949826b0eee1bd4244938d0876256c46c40df855a4a4a069c00f0002071c00e80ab043a150c069826b005e34a418c40d3800206740e3800f043a02c62a187ef024e0a72055c001038e1fbc0ce800f01621fcc000400f802200040ce87ef038e00743f98d2d0156037c14482e901b605dc11b83590bca003c08380d281bf02ac000819d0fde071c06f810701da09bc14e826b0a7a049e35081650f9d041e000801d02960b32076c001038e1fbc0ce87f3015603b40088d2d00e22d6c35081068227071c29883cd1d1231ec0d8831a820f44ec5a840ed96ba2e7c2008a8e81bf02ac0088001033a34b43f781c7003a034c06f826f053a523c13540d390661bd424489b1027616bc06940df800206743f980ab01da071a055c0110002067469688330fe61fbc0e3801d150e037c055832705120ba406d81770bbe0d6400786f5197a03a62d783bf00b304b48e7400f851220244e8805913b226740bb82cf064a06f435080e10622003c2a585491266216411c85c3068d039649a8827002e1d940b983048157037c055801d00022a1c11d87ef053a004414c87f303f20a840ce8d2d038e08243e789c719aa0ce4135877706e5037e00e8001150e20cc320816f0b32163c072877d126a33ec074861111ae10f2055c01d00022a1c41980ab0dea32f42d7812d297a005a055c01d00022a1c008819d0fe61fbc0e384810f9a27044e389c919d203644c98d1512f22bdc4e68b5716b62d3c5988b5d15ae4434078806380920d82008c001033a071c3f9801100c602ac1448259097e05dc11b8359079502ae031801100020e843f787f3106606740e3801d020e1ddc37a8489239e4e346c89341042a189c32a93bb1eaa06440cb8303080a11541fe80df0f4e26f43d980ab1896031439881491c86044a083c001038e004403186530fde1fcc0ce810704d60eac0fc4107838e194c3f787f3020e0abc0888a97173a4a4c5cf411195ce4a4c574410796a2456c56b4063802200041d087ef0fe620cc0ce81c70b26041c03180df01da0abc135826f053a09c412b86a103f9041e41983a10b26190401983e9024d03b603880df85662d4456b853d1be5004600087ef0fe606740e3801d002203b406f8289037a096425f82e901b605dc2a186a106b223044e8880281bf0074000819d002203b43f980df03f20abc0e3821d0a8609ac3f79293053903b600e800107421ddc37a8489239e00bc9c69341042a4dc206fc01d0002067400887ef0fe60b940e380df0cbe1e343e789c1138e26fc06c899311de2d6c5a78b5d15ae2d4c57b8e05100e1a842a192170381037e00e8001033a00443f787f3038e02c63e689c11a3603644748b5716ba2d4c02ac629075100461d087ef0fe620cc0e389350b26015c008873111ae052402a8289064a0c9c0de84bf05d205dc2ef86a101b20d644c7880906ca275c4ec89d1025a23c4461899d122609d463180e10656074c0ec816080ab20cc1d0859300ae004446b81490e6224d43f787f3038e0154150825704d607e4138829d1b0a1a844e089c7137e059468d893f1336264c0708365025a09d410484f11eca058202bc5d5006501563f981c700221cc43e690d3138246dc5ab4011950e20cc1d085930fe60042000c0b3165e0f0400080550ca6015c5a582ad174e050c07685e5146a037c198801d020e0de45fa87cf2276270435480b10e760602058c5e519d24ef40c0835f1011015e5be8055000200740838345022202c44248139073e06bc04986f5184a08543d384fd1896089c02b879b0dd1044600e8345020e000402a8849027206bc0588379073e024c37a8e89191a460c153806f0266044410a81c90f363bca058c345003a041c05883c08227194c150828303f20874137829d041209c415582af1aea252c460835512261a9c35481131139) (ReplayFast.packedGroup 6 0x25e404f89e10996133c3328d8d058a521204fc7cb138e264c1a88609020a497a035c16f17da2c445a58203056a28d45eb87cb05d626fc1c78391182623bc054806b177203ec3178a3280d72fb458887cb138e33546698bd71696080c04f8af1172610e41d2804904aa418c49e40538002004c5888b6517da1ab403580ed02ce014c357815717723e6c5c9874f0f9e17044df9167067d03b60008ba7064228d418a87cb1b0620944e089c7137e0d4c1ae835b1936453416d8c33018a073c2b08d6d099e0fb43df852513c207144a9406b823a03b40b54069800201ac03481b106ee0ca20c0c6471419057600086af06421c0c027818100d60ddca3a92d30842057422984968303000402787030d5e212446b874f07260b8c21582a5092e3ee423a40878002212419086af1dda235c3a7842f0c1a4da42b884e7011612ac367815d05b20f7c1ee81af010d05f600083211dda1632029c15700a505be0008849095a0cbc0b788d702e64da40f6842f1dbe31548ce82a704e608fc0be8529002e17d46f0417d9092415c309868c82e705bc0b688d702e6035e000842f084e1b1406b4173800212b436785710ba6022c29784b120ed05be00084ad03620ddc07181710ae245f4351416d84f200020abc00110920c8403581b10ba24b4c19d815c80a70004027832f0e061abc42488d70e9e0b8c1c985c108560a9402984e70a0e1e4a08ec0010d5e0c8477684ad11ae1d3c217936909ce120c2b840a78e060c5c027811d0002013c3818321233a1d3ca3a8421093a029c0ab86c882d700041908eed11ae1d3c21786011a8e0e220b4c70307d20df205fc00106421abc04c80bf1c2629cc08583430e8a0df43ba86c524de2a7c04341678002175c19086af017e384c04c8a7303de143c509874f18ea12c421f416580020c840348377076a4ffa0b1c3b71611055e3d68154828f00042cc903d211a01b43a7837503de212446b82a7285209cc10f9287039a174c6f68c4b0ad233ec34787ae828b00047fc84e506fd04be00083211dda1d3c46b806d085e4da45398515068612cc54f8a2b02ba4b42093c02103ca40a2076c00106423bb446b840281d352248a640d781164a1a04fc001085a3fe442180ed0ba61764097401396fa004c0594037856a03dc3e789c1138e26fc4a48993182623bc2a38545185602a41428391040e134c44486d71dd61d9c162401397c6008401b801317da28d45dc8b6516961a6415a87cb138226fc6908ce91292304c06a8543033e081c43c88c703c2027c62c40a180021694111403797c62fb40108b6500261a643e589c1138e26fc6908c9b19d2264c47782c701aa2ee40508f9b174e1dcc46092b720320af429284ff192a00dc49b818b0f16006c254844707f50286000801317721f2c4e08d21058e26fc47789c7132633546698699064249b45fa80970142035c5fd40d986a6496a06bc00106423bb45dc88490d5e3afc57888071916035c371812681af2bc4424865f17720a9c5889025028e041c5c940a180021f2c4e0832124da0cbc5fa409780021f2c4e0832124da2fd45eb81cb032a0cba009c0b316fa2f8c050865f01ae025c5f68ba7146a2d945a5869901b20ad43e5873d1382271c5fd91171292335429e80e9172641a45788ce100262c4209ec0212212059c882401383aa27dc151801281d300042eb80cf1092167c29883e9028a1a5409e83d706d9035e0598b7d17c6025c06b815716b62e743e589c119d2404458387cb138e33544e08c9b1a4226fc510865f15ce006c074809f17122094024841325b217e455f401b8a7a179488287730196006a0abc0d70cbe025c34c87cb138226fc6908c9b19d20b1c06a8ba716ca036404f853d0bca2bc43b98949057a006a06cc6990f96270469092b7104a179406c413d8e62033c093c7750f7103a6000859f09324af42de40d98f962704690869919d203544df8825100643cc1ae8387081a14942a8818a81af02cc050cbe300421f2c4e08d21058e33a464d89bf012e15d45f68ba717ae2d9458883150cc21a6495b901b0c96192444c8773129235b46c682bd04d2035a04bc0970165008e42480010b3240f424c802302ba0e7431f8cfb2546122c30681e924b9008e00086af0642166481e92d125a601b4011848b083637b204bc7cb1382271c4df8d2119a6264c60982c7012e2fb45a58b6517c62c4453582b50d32080c3308c2703ae0bd44368949072213e41f980b9127a19bc112881a812f1f2c4e080d917f62df40008be30b32126481e8321109249b45fa8ebf0eea028404b81b281b303a4059812701b22d92093c7cb1382348416389bf1826271c4c98ce916ca2fb45a58bd702c62c445358699056a072c80d866110da309c2b1810589f224ca06ccbe30f96270469082c7137e304c4e3899319d203641ad835d17da2d2c5eb8699056a072c43981d7129215f42d08901135605f2076c60120e903a605980010f96270469082c716fa0c840748b6501b20d4c1ae835b05b60b740e780c517c62bc458880ed08662e4a076c54f08de271c4c98cd3138224fc690857517da2f5c58886991b9632942ef81cb13d2077c2be892308e2247400689a712021712074c00106420cbc5f1800124da2fd206ccd8300e3177c5eb4021857e00060008b770002011406c80211f6a000403e80d90fe6)))) (q (q (ReplayFast.packedGroup 6 0x2b4456a8a3315bd001e000809f0026014c25c883300361fbc0e381470c8248fc3e789c1138e26fc4e48c9b19d2334c4c98c131a2a000c0038111025e0ad404086a1136614f42a58b7f22ba0e340724081856a326c5848b8b173e080c2f2853d0ab602ec6ea808123620e9406882550af904be59b8b43166a179429e85590ab61a8420380d1031604d4207411195ba14f40884007927e326c5988b5d15ae2d3c57b8b510d42080c2f2853d0ab2156c88b8dd523620e949de80d104aa001a04fc0010026014c25c801b0fde071c3c681130ca61f3c4e089c7137e326c6748993182623bc0c0809f022204bc35089b3138a0ad415d82bd192a201c59b8af50bca373c90b80d102af198c430813584ca353a088cad5056a0442097cb4316122ec415a8564819b00ac56e409f9382326c0c08653019a2d4a029c01b00261fbc0e3811d00a603743e789c1137e23bc03f809f1756150c1e8409f8f9e272468a8003137e23bc60989c119d2004c0e3901b025e19f402a859d15fe2ce4101809e825f2ba402a8ade80ff2cc42998b5680a71f3c4e48d15000625e44df8c13138e264c4e08ce90026006c08e87ef038e04b402981351d321f3c4e08ce90026071c63f901b139234540018d0f00361ab43f7812f04be1efc3e086a10d662c244f082eb066e01fa09ac7cf139234544df8c13138e264c6698bcf160642645c28b3d007a485c0248ef7074a03c47f1893c825f1f3c4e48d15000625e44df8c13138e264c66989c119d2004c3f781c70bbe406c63f825f026a055c031812f15e9018e078921700c5055e3e789c119d2406c4df8c1315f62cd4101809f1ded04d65a18b0924760d5c5c582b504063acc27c8179127a0e92029cae315b62b540298ae8825f0ad4051412d80421f3c4e48d15000627046748b5d16ae2b5c5a78af700be31fc74c804902a6241206ec01b009e004c0e380110f9e270467480dd0e62032206ec0010e06468c744806f0fde071c36486cb084207b4a3284bd01ba092c0128893002e04b43be84590a4e144a08ec00110661fbc19083a100c202fc93181f714ce086c3e7834b1a7e271c3b2870313262a52029c2b52036028a00dc01b16e6004c3f7801b019e014c009809d038d045e1d9859f093102be0578b50813b0bf441240538f9e271c4c980130fde006c029865f1bd2033c0e38117013a26fc47789c71326335466989c113362dd456c8af916d62d9c0708107900e041a08bc001106214c42d2903d1212421a085cb3116a62d3c2a18116813b20c432085991986163c4db91f10332117c12681350139014e00981c7019e00ce41285df16dd006e000805300261fbc6f480cf038e006c5ad8b9d01fe14f425c8e251681006e3e7800100261fbc0678053021612e46f481c7138226fc6908c9b023a0b1c01986531182271406682b515aa2cdc57a8661003503364df88ef16622d745a88f7705d900ce00080130fde37a44df89c71326270469082c7038e12e408e8c59182600cc0978157056a033429e854b173e2bf48ae8b7f221a07541c886c282af2cdc6bc8b34825f2d745a884a7169d00ce0008641097220cc298859f07d231ec83d803307864eda08ecb59167e38dc5cd4105820a2702085c053002632bc3f780cf038e041667480c880a7000400987ef00a62f945ec8b5b019e071c07f84b916820ad4076840b175d03b62cc80ec81ff2f342ef882481db000481e84b910661904661848b06ea0a9c2578307006641ec08683c513cd02fe00088330742018469c8217021624d456540ad800220cc19083a100c207dc931925f0eca0d2c10b8a6680b7016c83391e480f72cd45c0803715b5014e01080130fde37a406781c700a61f2c41289c1137e17642ef85e90bd634846748c13058e200c035835b0afa232c05f80ad00f643cc62c84050ad6166402d81e105ed02fe4cd8d2106660cd44a4866d0a9616ec3948bdb115a2c22056cd21058e2f2c1e881ad167901ae0108b5901aa0d8a029c0010fde033c0e3832109721f2c41289c10bbe34846748bcb1aee2f3a009cb7d01662fec0298b65146a2fb400986ad162201ac5d385e50a7a02b45a582b5020a212405f8bb90f9e09ec94986190eca2fd44928b92817f2c445a58203056a2e9c29e80bf17261f3c4e0929319362fd42ac8745080a1b3c0e791b115e102fe5a582b5174e14f40b4929317e902b6029806b174e14f42f28bed00262c445b28a350d5a0b94076865f017e05745dc8b93147e32dc3e78445080e27044e389bf19a633544c988ef2846322c75586850c6a02b410080fe80d7004c588805316ca28d45f6806b16960ad408e8bb9025e1e345c98af10c32377a097cbb90a8628d45eb87cb04f633744df86d522d104765f68b111696080c15a8147009e00443e582eb138e26fc1c7839119a633544c98c1302ae02a2035cbed0026014c043812f17ae2ee40be87cb09aa150c8808b9280a72fec5b28a3517da004c3568b1100a62d2c15a806b020a04745dc8f9b0f9e270430c89b317260e5c5fa411d9622080c15a8a3507162e4c3e789c7137e334c66a89931826309c054838f07222bc408e91b082af2e4c5f68b111696080c51a8af1087204761d280ef0092095449e82ff09f213bc23f4105974e080c15a8a3517ae0c543e582eb1b0620944e389c9071e0e441ae835b1326) (q (ReplayFast.packedGroup 6 0x1c5bb8075006e001c009805f0f9e27044df89c911de34540018001038e2f9c5af8ba115d62e3429e809517660a043c28684812b00045d081c70fde2fbc0408b450642039c030405f8026001c02f803700ea0294000883506420e840308d3902ca186c07391750e9e359c3718a7b08563dc404a829b08da462441340a5838e2d7c5d08b450a7a1f3c15a80ab138101d6003807516ed028e2ec834e80eb001c01b805f0026010400380370026071c5ee8be716be2e845a2869901e901060008835038e0c841d087ef0c360ac41ee83531742179440587ce806f001c5bb800100be001c0098835006e2e3457587cf137e27246098d1500ea0c841d08d390c3603ac6b381a1024201245854037800e28a40208be716be017c00985a50fde2c2c5758bef0d42028c5a28075040600dc47f8bb31326190428f858e8147000441a81650e9e01b428e407597ce2d7c5a28aeb16160ad4101856501521d045d940418026017c00380a300ea01043e74075800220d40e38bdd17ce2d7c5a28b8d056a02945d98599198601d49ec80b1049a05fa020c05f0b4a001c4e08d21058e271c4c98013106a2f745f38b5f168a2bac34c8037176619042c1858f008210ec54d88268147000441a83210742018469c87ef1dda186c1f181f701d60ac46f483dd03420dd45f38bdd15d614745c687cf1382271c4e48d211326345487986db08e6048204fc7cb19d64a3202fc00700fa001c5bb800717a2001c3e589c119d2004c0e380a30192272468a8003137e23bc64d809f0d5a017a051c00717a2001c04f80af0026071c3e589c119d23a643988c7f06a6034412f89c91a2a000c4bc89bf1826271c4c986ad17ce2d7c5c68b4515d6406c15a80a313c2132c26782cb16150346000925b229a06fc0f68515011502be04f80070026071c05787cd138226fc4e48ce911de3454064800317a233a464d86ad038e017e2ef8c7f04be2d7c80d805f19362f9c5d08b450a7a156415a89b307f1017e00081c70642018469c80e701d6017a057c00717a2001c04f87cd1382004c05780010026071c0038ce91d321cc41bf80cd8f9a26fc47780cb94ba2ecc5a2898d15d502be00081c7064234e477680eb0e9e05143e689bf11de4eca04fc013000e1f2c4e08bd119d204ac0e3407b8a7a257a00dca290035017e0008c7f22520d4c0748b94803700ac5d04007800e25c4000800704d6004c3f7829d0d4207e40e3801b09720a6415a8271041201ec04f823b26a2017c0a3821c813f1fbc14e81c70f1a017a03dc00109720a6415a82710fde0a7435082a1038e00dc10e80ed00bd006e003826b00261fbc14e81f904ae006c11d807b041209c404f80af053102ee8319217141502de3168188815f080c02487cf2362271c4df8cd319aa264c60983a520c6485c0818ef6813f0474135407b84ae1fbc14e86a103f20a840e382110f9e27044e389bf1396264c60988ef01e2289c10e80bf053209c415a89b30ebe152c03d893310b2140c0ea820880f70ad477b82f301e6134a00dc2570fde0a7413581c704e2006c104804f00ae0a6415a805f00220e0c10e405fa91e09ba02bc0bf008f05f4053401b84d609c412b88330fde0a7435082a1038e08443e789c1138e26fc6908cd31326304c1048623015a0a64762886d056a309c2a585490eca0e3475d83ac800f015c00d80130fde001c02f865f038e2dcc3e789bf11de271c4c98cd516ea2be45b58b6715b2485c2228c8b100e011a029c445191602ea00dc0130fde001c02b805f00361e3400981c700a62dcc3e789c1193606044df88ef138e264c674865316d217942ad8b7515f22dac56c89b3242e322c40380d101960aec0ab40538f9e270464d8181137e23bc4e3899319d2004c0e3865316b62d7456b8b53015e2bdc5a8873b1916201c90b949700a5017e00981c70f96272468a8b7300061f2c4e08ce916ea2dbc5b5805f0d4202da02bc001000e006c009807b1062190404f80cd0b32163c02b903d075e235c0a6908c819b004c003807b013e1fbc0e38b4d16e61f3c4e48d150006270464d89bf019a2dd45b482fd16ce1a8401e853d292e103c2ac40579062063c02b409f8c8220c408b85be80f7001c00d80130fde071c3e589c1138e272467489931a2a25e45b9807b00062d3456c8b6f20362dd457c806316cd01ee3e589c91a2a271c4c989c1127e33a464d86ad0fde071c237870321ba48a400180cd169a2da42f2853d0ab6525c8848b6f0ab2097c5ba8af9099e0d4490b84710229014e331837a800f000400d80130fde071c0038a2116b62f945838ae700a6197c25c8b41056a01ec5c48ddf009227044df89c9182623bc68a8081173a051c5d7900b0cea03dc403838f0c660542040cce91936179429e93bd0dbe26a203dc00109722d0457381c70e061e342988b9d0226194c2f28baf0f9e03dc51f89bf080a23bc6cc936280a7001c009801b15ce2c1c3f78be516b6288435681c701fe2f3439c873b0bbe1f2c6c189c7137e01541ae8cd318262ebc4b68563017e037446588e716822e240248127205206e477b838f2019001e00080130fde071c029865f0972027c00380d30f9e1a844e389bf1392042c6698cd51326304c4778d15000601ec078808101ca00dc886859d15fe0e441018049141d039657a8107167102ee40382008103) (ReplayFast.packedGroup 6 0x1f3c2f2945a80ff033c04a40418002002c0e380270026001c020807f106a037c3e789c116be2f745d9854309f6024e19083a100c216c475e407f8082002c0e38027019e518c412407196860ad40e38ae917624bcc4c6806b871a189c8e7405b8bd6484a020c013000e002c2a781c7004e033c3e58825138226fc4e485d90bd6177c2f48d2119d2304c68a86bf0082200c1ad83530a4a15f4325804b112e22f4035807100b60ad40ac807f0ebe023c049838d05e60da49de89490fc203ec629409390661ddc8e792530cf644b2047c56d0ad603142028a77170e2c142ab8ae480ff00845c58ae9074e2c22038c1dd16062f3c59e8505175501ae06786bf038e03b402d81dd16062f3c1778ec480172df4005802700261f2c4e08d2100d501b600083210d5e0cfc2fa85dd0a6d01ae8348a8280bb212409d850b0a5e136434981af225d013600085d710920c843578693035e30bc026803125a6112c7b1404da3ba146a005c027068635ac01380cf00260d3c40185d906a6056c3e589c11a4201040258be31726002c5fa8af116962a0c873869b056a10142668409129215c447180c5017246d2025c0010642496c8a681cf018a012c8738b87160a10cc572404b97162ba42198b088083033c35f834f1006056c5ae8b590d364aec0354027830e1fbc5fd832f0fde009c39880410002009c3a4919d1d7e038c8a6804c804f009c3f7832f0026012c3e789c119362e9c834805d1771012e025804d8026009c3f7832f0f9626fc4e48c1311de3454026865f16ca2e4c5888bb916962bc42a182b51bb203dc40380490c6646d4142808e809b1f2c4e48979137e23bc60989c119d2343c1978bd717c63a642ef84d51c66072c51a8b6517722d2c39f898d0cd20ad40bc86828097001c013804b004e004c3f7832f0f9627044df8d0f19d224fc4778bd71d32177c26a8a3517c62e4c5dc873f1e02228c04b8cdb016a246a025c00106423bb43b788490d5e0a3491a9057234a0914037808b09661cba020c07f1049009e19787ef004e004c5d3853d0bca2f8c0a08b92803b179400e402780021fbc19780270e623afc3a580e3021e01c441240279ad60cbc3f78013004e01043e58805100227044e389c904be334c68a8be300062d945c98b1116962bc439e82b506ba01242be85a111d640a435881d50211010600980070fde0cbc2ec85df17ae00043b7859903c636d42b58ffd0e5e1e3c83786f323ce411404584db2216090a013c00100260c840118071100a0d4c16e82db018a073c5c98b1108662bc2009c01316ee01040038013004e00bc37c804d0fde071c3e689c1137e326c67488ef00da02ac00081c70ca61cc41608bb3168a1b2c20281ed0096414c3ff843b0ab2356a036c6f9005e071c22e8ea7078e1bbc30f8731182e0252026c0210002001419083a1232645148d681c70f9a2704674880301920d4c41a83dc8083009c0e38013000e01040268b5f0fde2fbc5ee8ba1168a14f4327404d800200840038013004e01040e387cb138226fc4e48d2119d2304c4778d1500da033432f85a50fde05d4067809f069e093c35f85d90bd617a41b180a100b615b42be864b036e0ad40628901117a25245d990ed035201345038ae480db00042cd887b04461fbc05140418042071c002806d00820252036c00100c2085419091931a72071c90487ef2122107c7b88093097601b440880d9013d02aea3f880080530af471a402797f6004e0038013004e0e8c01440a7a3460002052c50f0bea0a52014cb7d004f004c29880071092009c3bb8028804f001c0098291109200fc29887cd1382326c6748027009e125405387311002176403f80010dfa468c744806f03620a44424803f014a0cec6178017054a0e6a053c0010dfa468c744806f233a51d40d88849007e44bc70c84fd080a07b416b813102e2176428786530ab22e9a013c0070026212401f87cd138233a40138291069e176402780a700fe0292053c6fd185e44bc74582a9054a0a9c037801709c61482052c849035e17d420e4027909200fc3b7832f004e1cc4400807f8bca2e9a03ac001109200fc190822102723a2417c40138002001c00981c70fde01d403f80950e62079c0674095820a1f3203fc0130fde001c01780cf00ea071c10787cd138226fc67488ef0416077474c880100fe0ad45e7822f0b723caa03ac021000e004c0e386fd000a00cc02fc0010eee0c8469c834b2326066c9c88fda807b101491b401396fa001c37e8013007a1f344e0805f16ca01d45dc8bd7195a2e9a03ac7cd13822f5c5f18b4b174e0b447cd937e80bf00040098007007a1bf422e90cf00be3a9c65e8e890dde448c829919d0c3e1e5c3cd86e080bf1f344e08ce9062a0d3a01ec03d014e000401e83170dfa0c849f2804f08b61052021c043094100f600086fd06424f9422e8037800232f42f84013800e1bf4017820f0f9a27044df89c919d2266c6098d1500062d945788bb9002603dc15a8c2b050a2f5c5f18391203600dc1a780cf17ea17cc401869b007a0cd42b187250e5213d43c040378f9a2704674901b137e304c05481f71a421dbc3768b11039610ec0fd90a310f21efc06a85248027001c5a58001005e1bf40098353233a3b2c2968731019e1dbc1ea401380021bf419093e5005e496c1e481f304ce0552003c00700fa))) (q (q (ReplayFast.packedGroup 6 0x1f3c4df88ef063220c401d8466803b002c0028013043a001c3e689bf11de01f40e3877707923b6c21d8eab1436189c12b83a30572046a009c00500fa001c002800b0036004c37a8cbd12e2010415c8d5700b1004e003800b000a004a00dc00500fa00140fc80070016006c14c82b50422071c3f7829d0592007427487cb043a27044e389bf1392348449f875f1292334c60989790412188c4b88209038e152c11d87ef053a07e4150807704ae09c402481ff0c560e14251904d01f2238c0fd8300803b1fbc1648c050eee071c2a18fa70439006e03e87cb137e23bc4b8800106420e8469c91cf232603ac0324013936201f2005c00501650026424803e800b006c003801d038e00240058005013a0004003800b003a00143bb938d0dea029c0048013147a01bc071801f106240940878571084e11aa00fc01d038e0024019400580420004398800503ce20c400f401d80122df200dcb77001300740048013000e1f344e08ce90052071c3f780ab0042071c0028b5f168a28a400d8b8d17de02045d0401d8012004c00380250cbe00743e789c1137e27246748c1311de3454013873100522d7c06f803900b62e345858aeb17662d14024898d01ee201c15a8633050a048432d88bd02b1009e0008031002600240058007004a1f3c4e08ce9104a200c2ec83530052037c01c803d22fa009c28a8276807b000406f883501c6417c01e8427085e06ec2b386c500de191416d83c307ae494c1398293152100f60008039106a4da4367856b01160b5c2a6828f035e19ec00b8789247900e60008835012500c6010800b004a001c00980090f9e272468a8003137e23bc60989c1003a1ab4369802901be00145af8bb3168a150c15a894915d6263407b8807185618cc2c080a9050a24cc04182e707ea070c337866311a224a4226881b0d56099410680c72369009e00085710ada1b1462a40258002004c00587cb138227246748d15003a009439888251d32200c2ec85eb0bd22c0c5ab8a19170a0d6c32588bd006251e42b8402580020074009800b0f96272468a89c119d2009401388251d32200c2ec85eb0bd22c0c5ab8a19170a0d4c1ad864b117a00c48be80d70ae100c60628ae3045a155a013c001004200a400e80130012002c00387cb139225e468a89bf1826271c66989c119d21ab400287ef168a2f442ef8c7f06a6097c0268031036e4da48be8567000604b41ae82b50afa158c0bc88cb03ca009c31384710c520a141298bb28063008400480070026002c01480050fde01343e589c119d200745e88c7f04be2d1401289c912f234544df8c13138e334c48380d70d9e073c01c856f000604b413e80310079013639c8bee807b177c15a817906ba097c2b180270c5611c449982851dee03ac13f80c3024a0d22013c25f0b4223ac33480270d060a1408c9029161500e60108001000e002c01280d70d9e073c00980090f962704674801d005200143f78bd118fe097c5a289c912f234544df88ef1826174c0458003025a130406580318bbe0ad40bc835d0ac60f9c5268463093e00c431384710d0e165a018c2b50bbe24fc2e480270b8a03e419e87bf040a2242014c00917f50096000801d0026002400580070f9627244bc8d15137e23bc60989c719aa270467486cb0d92145482f81ef03da10141bb80e3229a000c5fd87ef20a606ac096843b004a3a645818b851ece2b8a012c43b0016001c0098b4517a231fc12f85110002177c15a87ef01c605240398465004a005c6238275267e0a7c0fb80a91dee060c013862b03462fba013c8f9171900766de80098002001c009800b0dea00a423b8041004e00741a188490f9a26fc4778008803b0004003801300161bd4014847700821f344e08c9b0062007404a8ba70e6201ea018c001002600a4003800b0dea11dc02087cd138233a40188315100100c600080130052001c00586f508ee01043e689c11936009c39886c9006200f2014c001000e004c00580270dea029c51e8029233a01bc071917d00820d0a004c0010dea11dc02080a70a1e00e40048bb91f36013446b81b1083a189c988404d8dea1b2495480708083000437a88330912017c020404380020c84021839f07bd002637a85d702760174038843f0012235a01cc04d00d900c600080310dea1b249548477197a17c409d80bd1ea20adc09f85fb087d00c600086f5014e0c8401c80010dea1b2495484770062010c8a6815f087e4d0432a819b0941010e00086f50d9246746ac842507aa1de40218c2e806300041908cbd28b200c2038c6f50d92029c42484190bea06bc052940d00dd010610c80910b5e0c1c6a44029800228f48ce86f5014e01bc071917d02e617fc2b8856d084e002413e80c3197a162c2f840278dea029c0d3897b029d002e00980410016071c01380cf0f9620944e085eb0bd2348467486bf10062dd4038835b16ce2dc457c857d21ce29dc0ea8409120200a440d4071969a010601380cf002601040388b8d17ba2e8420984f280e30004020800b038e009c0678013000e01fc25c80970f9e27044df8d21193633a460988ef0d7e01dc329809f0bca0bc440480c506a60b840e7933500e22e1c5728081167d027e5cf8b9b15fa3b1459b40778002052c25c87770c8226ec91f8595002e04342328076812f002c0e38027019e004c5a78b5116b2) (ReplayFast.packedGroup 6 0xc8c001800b001201ec1dc8003037a00341958009001601ec167801104b2071c2a180130fde0ba411a801a8027000c3c681f513c60a1a008c0030016002403d82cf001a0cac0de87ef05d21a840e387f3028e044c0bb8079046e0a1c0fa82350a7a004c1898049114a23ec4618391025205ec0798a688013000c00686ad00161fbc06d82e9038e004400b80190fe6000c0038009059e08dc12c854304c60c9c2ef81bd0d4205dc03c83112556368495392ed1186084c98289d112e61124264896701fa016c40486670b0e295a00cc0030022002c0e382590a86098c00681bd0fde0ba4350805700c20a1c0fb91c0802f000c0058011002e003419587ef05d206f400c82cf0772071c00182590a8626cc00dc8fb0aca07d200cc033003d005e466923e8023000c003800b038e06f43f782e90d42036c3f980bf00f2004400181bd001a0cac00580bf059e080c3f98177038e0c9c3f782e901b62a1c0fa8287062602dc00b8ce9127e266c0018007001206f407082cf040605dc18980b70bbe1a84009805b10120c341ad876905a61e540b0401780920c4c10188d5125a263c11580bb0451004e0018009009206f41678313040601e40bb86a10622005c9948cc71fd2234c077838f0ece26bc115822903a224f2006c003037a002c3f782e90d42071c00682590a86004c03d82cf03ea0cac07b820306261fcc00bc003059e05dc03c90950151004e001800b001a06d40de87ef05d21a8419580130fe6001c00181c7064e177c12c854301b601e44618db912ce076c0ea8cdb0032019a009c003037a0034131825900161fbc17481c7007202b40758995122a3c02006c007000606f400587ef05d21a8406d81c70fe602fc03c800d00230c2411b400d801603b4001800b0fe607d405f8079059e05dc0de87ef05d21a8406d81c7064e0034143832b0006001c0048049062606d42ef88011a12275c4c2885b11fa24bc330906303fd0036001832700161fcc0fa80bf00f20b3c0bb81bd0fde0ba435080db038e0034195820310da0c4c6638c39131e02dc2a58549071e266c0708050801b001c0018009001629c41df846f038e0c9c2ef87f303ea153c05f8079059e05dc2ba81b5106606f43f782e90d42036c3b287670ed2209c313832b04060c4c05b866f123a237c008890103aa003411c83fe8023000c0da903b1186269c4b385c48017000c0a1400980060c92003c00305110016018816c800700143f980b30016001c001800900222ddc01780050dea28f400d80a7007a01bc018807d0052073c5788b11172646c40fb8f130dde30bc74181331d01000e0018007800e005c5d340038022002400380130f96272468a800317f62fd40028021003a01545dc401d800a007437a8a3d014e01bc0188029004215ec5eb86c714c9008600e86f5014e28f4037803100fa00ec01b813b035601cc09b806c8037001437a8a3d014e0cb401e806f0062009a008cbfb16fa00140088233002f1f2c4e48d15000627046748c9b000a0cc42f2853d221200ac4129001292e133c01f4011801200143e589bf11de271c4c98cd519a62e9c57880110466005c00d8bd70f1a014c5f6401b937e23bc25a4017800a00240098ba7002208cc5788087008e005c58840118012004c5788ba7009e051c0038b110022005e5c98bd700921f2c4e48d15000625e44e38993138233a40a98bed00c62fd2004c0050fe602cc00287f317f6004c0678009000a0cc49cb87cb104a27046908ce90d7e200c0ad80070bd22be45b8808316e90026002833100121f244e08d2119d2004c067834f13a61afc0ad8007003617a45cd8b9f01062bf2004c005003a00b4009808b0012005c3e489c11a4233a4025834f0bb2001c01080c50ae210145414021819e274c00283310f92270469086bf19d20d3c0ad85e90042096c04890e717c5005e01680091092033c002801d0b32008c04d81e31dd2005c3e588250b9e27044e485d90342348468a8db5011e03145748b090aae2e2a048cae917622d0c07b81628117004c067800506621f244e989c11a4233a435f834f02b608cc74c85e916222f8c5e780838c460082016c0050fe6001c0098de9019e001419887c913a627046908ce9058e0d3c2f485eb0059014e5888af11772014c5c9401b8f92270467485e500362002016c02101aa2f8a00dc53d0bca001419887c90a7236344e0825f005a133c00d4001842e0002040c6af000101fe183800080e701cc000407da2fa0002030c061000101ee25c800080e311dc000406d86e20002010c02106c50196848800080bb4b240004059a50e0002026d19d000100fe0108904807b0dbc000403b8516000201ccd39000100ce19080008063038c000402985c20002013c2dd000100761b380008037326c674813c80271fdc00240078466001600293970002004c0028ee90036001418580131dd2001c00e800100c220cc05f9263008e007c04c80410435007e00080611dda1d3c46b8a3d085e0612003c001002600147748007003712e400e4007800a004c00d8007038e177c3e489c119d2040200ed47115d5006e138831f0411004e002800b95e20c7c588400796060c7c5714005800a01f40028013003a002c003801b003e25c4012c0010dea0104060847703da235c3aa85e0803f1ddc9c686f5043a071c2a1805f1b66)) (q (ReplayFast.packedGroup 4 0x212400480010dea001403a8033010201c403488d7083206bc021400d800e004c0044007800e000c00480010dea1ab40028237064e17bc00581c70eee1fbc3f9805f0a7a003c9c682e900f2009412c8263087639542378eab006a2562000c0030646001c0018005046e00342f2800900220964000884902861ddc3f7814b00fe0f6c25b86fd011100060038003000200440028237001a179429e800904c6002c3bb87ef0fe6108c0bb807907d64bb421d8edb07b100460048011002701dc0054011800e000c008800d036a001411b832700260a1c614894f13ae0322009c003001226c40a1401180060054124400d8006148a002c0030646000c004800d147a1bd4002802f009a01f40208142801b000c191800303ea0004167800900160cac18987ef0846071c3f980790026001c001800b0fde036c0e38327001a275c74c400d8006001c004800b065607d40e387ef084600043f98079001a26c41438049036a0c9c167831301b60ba44c288a700221ae453b8c09018a102408f812301de0694471401380ee09642a182fb00d60232008c00300161fbc2118009036a20cc06d82e90eee1ae453b81cf080a016402e8e5f0ae1003600182cf03ea0964131825c8003000c005832300121ddc1a5800100720184019819b042a3dc403240098006) (ReplayFast.packedGroup 1 0x2000c022400180060c8c00480010dea001c4248005001600940a585311a920212002c00d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h63 h64 h76 h84 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z3911,Z905,Z905⟩,⟨(R u65 Z1679 65),(R Z4167 u63 63),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2357⟩,⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1124 7),Z3975,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1825 u44 44) u52 52),Z2471⟩,⟨⟨Z496,Z3578,Z496,Z496⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4039 u84 84),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1526,Z4103,Z1526,Z1526⟩,(R (R Z2194 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3252 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3927,Z954,Z954⟩,Z1722,Z2379⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3427,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z3991,Z1163,Z1163⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1402,Z4055,Z1402,Z1402⟩,Z2038,Z2716⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,⟨Z1567,(R Z4119 u56 56),Z1567,Z1567⟩,Z2255,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3306,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R Z3943 u76 76),Z1034,Z1034⟩,Z1751,Z2414⟩,⟨⟨(R u65 Z405 65),Z3479,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1274,(R Z4007 u56 56),Z1274,Z1274⟩,Z1905,Z2579⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1450 u61 61),Z4071,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2074 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1618,Z4135,Z1618,Z1618⟩,Z2291,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z3959,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2437⟩,⟨⟨Z457,Z3522,Z457,Z457⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4023 u76 76),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨(R u70 Z667 70),Z3724,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1500,Z4087,Z1500,Z1500⟩,(R (R Z2143 u44 44) u58 58),Z2803⟩,⟨⟨Z866,Z3895,Z866,Z866⟩,⟨Z1637,Z4151,Z1637,Z1637⟩,Z2333,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3915,Z916,Z916⟩,Z1696,Z2361⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),(R Z3979 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1830,Z2475⟩,⟨⟨Z516,Z3593,Z516,Z516⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4043 u84 84),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),(R Z2695 u84 84)⟩,⟨⟨Z709,Z3782,Z709,Z709⟩,⟨Z1531,Z4107,Z1531,Z1531⟩,Z2203,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3291,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u52 52),(R Z3931 u56 56),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1730,Z2383⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3436,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1210 u84 84),Z3995,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R Z1876 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨(R (R Z1422 u76 76) u84 84),(R Z4059 u56 56),(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,Z2045,(R Z2725 u61 61)⟩,⟨⟨(R Z763 u32 32),Z3823,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1573,Z4123,Z1573,Z1573⟩,Z2263,Z2898⟩⟩,⟨⟨⟨Z161,Z3310,Z161,Z161⟩,⟨(R Z1054 u69 69),Z3947,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,Z2419⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨(R Z1291 u58 58),Z4011,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3697,Z633,Z633⟩,⟨(R Z1454 u61 61),Z4075,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2081 57),Z2782⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1622,(R Z4139 u63 63),Z1622,Z1622⟩,(R Z2300 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3331,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z3963,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z473 u76 76),Z3548,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1330,(R Z4027 u76 76),Z1330,Z1330⟩,Z1958,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3739,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1509,(R Z4091 u32 32),Z1509,Z1509⟩,Z2161,Z2819⟩,⟨⟨Z876,Z3899,Z876,Z876⟩,⟨(R u1 Z1644 1),Z4155,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2337,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3192 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3919,Z935,Z935⟩,Z1705,Z2368⟩,⟨⟨(R u71 Z311 71),Z3403,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z3983,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1839,Z2484⟩,⟨⟨(R Z524 u76 76),Z3613,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1379,(R (R Z4047 u63 63) u84 84),Z1379,Z1379⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1546,Z4111,Z1546,Z1546⟩,(R (R Z2219 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3298,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1011,Z3935,Z1011,Z1011⟩,Z1741,Z2389⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u57 Z1225 57),Z3999,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2548⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,⟨Z1428,Z4063,Z1428,Z1428⟩,Z2054,Z2753⟩,⟨⟨Z781,Z3833,Z781,Z781⟩,⟨Z1582,Z4127,Z1582,Z1582⟩,(R Z2273 u76 76),Z2904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3314,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,Z2427⟩,⟨⟨Z434,Z3505,Z434,Z434⟩,⟨(R Z1295 u58 58),(R (R Z4015 u76 76) u84 84),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1475 u89 89),Z4079,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2122,Z2786⟩,⟨⟨Z846,Z3873,Z846,Z846⟩,⟨Z1626,(R Z4143 u56 56),Z1626,Z1626⟩,(R u125 Z2310 125),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3339,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1103 70),Z3967,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1800,Z2462⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨(R Z1344 u59 59),(R (R Z4031 u63 63) u76 76),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1513,(R Z4095 u32 32),Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨(R Z892 u84 84),(R Z3903 u76 76),(R Z892 u84 84),(R Z892 u84 84)⟩,⟨(R u1 Z1653 1),Z4159,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2342,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z3239 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z945 u84 84),Z3923,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1716,Z2374⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,⟨(R u71 Z1153 71),Z3987,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1849,(R u57 Z2490 57)⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,⟨Z1389,Z4051,Z1389,Z1389⟩,Z2016,Z2706⟩,⟨⟨(R u71 Z729 71),Z3801,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1563,Z4115,Z1563,Z1563⟩,Z2250,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3302,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1022,Z3939,Z1022,Z1022⟩,Z1745,Z2410⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1232 57),Z4003,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3666,Z613,Z613⟩,⟨Z1433,Z4067,Z1433,Z1433⟩,Z2063,Z2761⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1614,(R Z4131 u63 63),Z1614,Z1614⟩,Z2277,Z2909⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3319,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1073 6),Z3955,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,Z2432⟩,⟨⟨Z443,Z3512,Z443,Z443⟩,⟨Z1312,(R (R Z4019 u32 32) u76 76),Z1312,Z1312⟩,(R u70 Z1941 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1488,Z4083,Z1488,Z1488⟩,(R (R Z2138 u44 44) u58 58),Z2793⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,⟨Z1631,Z4147,Z1631,Z1631⟩,Z2329,Z3098⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3372,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u7 Z1116 7),(R Z3971 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1821 u44 44),Z2466⟩,⟨⟨Z486,Z3572,Z486,Z486⟩,⟨Z1353,(R (R Z4035 u32 32) u84 84),Z1353,Z1353⟩,(R u7 Z1977 7),Z2676⟩,⟨⟨(R u7 Z694 7),Z3762,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1520,(R Z4099 u32 32),Z1520,Z1520⟩,Z2188,Z2838⟩,⟨⟨Z899,Z3907,Z899,Z899⟩,⟨(R u1 Z1659 1),(R Z4163 u56 56),(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2348,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z3912,Z907,Z907⟩,(R (R Z1687 u105 105) u113 113),Z2358⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1126 7),Z3976,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1826,Z2472⟩,⟨⟨Z500,Z3579,Z500,Z500⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4040 u84 84),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1528,Z4104,Z1528,Z1528⟩,(R (R Z2195 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3253 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z3928,Z972,Z972⟩,Z1724,Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3432,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3992,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1866,(R u57 Z2502 57)⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1405,Z4056,Z1405,Z1405⟩,Z2040,(R Z2721 u61 61)⟩,⟨⟨Z746,Z3817,Z746,Z746⟩,⟨Z1569,Z4120,Z1569,Z1569⟩,Z2257,Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3307,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,(R Z3944 u76 76),Z1043,Z1043⟩,Z1752,Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3483,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1275,(R Z4008 u56 56),Z1275,Z1275⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1451 u61 61),Z4072,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2076 57),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1619,(R Z4136 u56 56),Z1619,Z1619⟩,Z2294,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3324,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1091 70),Z3960,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2450⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨(R Z1321 u122 122),(R Z4024 u76 76),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨(R u70 Z668 70),Z3733,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1502 u32 32),Z4088,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2154,Z2804⟩,⟨⟨Z868,Z3896,Z868,Z868⟩,⟨Z1638,(R Z4152 u63 63),Z1638,Z1638⟩,Z2334,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3916,Z919,Z919⟩,Z1698,Z2362⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),(R Z3980 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1831,Z2476⟩,⟨⟨Z519,Z3602,Z519,Z519⟩,⟨Z1375,(R (R Z4044 u56 56) u84 84),Z1375,Z1375⟩,(R u71 Z2000 71),(R Z2696 u84 84)⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1532,Z4108,Z1532,Z1532⟩,Z2205,Z2853⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3295,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u52 52),(R Z3932 u56 56),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1731,Z2384⟩,⟨⟨Z368,Z3437,Z368,Z368⟩,⟨(R Z1212 u84 84),Z3996,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1879,Z2511⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,⟨(R (R Z1425 u76 76) u84 84),Z4060,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,Z2048,(R u125 Z2728 125)⟩,⟨⟨Z768,Z3824,Z768,Z768⟩,⟨Z1578,Z4124,Z1578,Z1578⟩,Z2266,Z2899⟩⟩,⟨⟨⟨Z162,Z3311,Z162,Z162⟩,⟨(R Z1055 u69 69),Z3948,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1768,Z2420⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,⟨(R Z1292 u58 58),Z4012,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u125 Z1458 125),(R Z4076 u63 63),(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R u57 Z2083 57),Z2783⟩,⟨⟨(R u65 Z830 65),Z3864,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1623,Z4140,Z1623,Z1623⟩,(R Z2301 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3333,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z3964,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1796,(R Z2459 u64 64)⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,⟨Z1334,(R (R Z4028 u56 56) u76 76),Z1334,Z1334⟩,(R u7 Z1962 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3743,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1510,(R Z4092 u32 32),Z1510,Z1510⟩,(R (R Z2164 u105 105) u122 122),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z878,Z3900,Z878,Z878⟩,⟨(R u1 Z1647 1),Z4156,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2339,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3193 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3920,Z937,Z937⟩,Z1707,Z2369⟩,⟨⟨(R u71 Z312 71),Z3408,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z3984,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1846,Z2485⟩,⟨⟨(R Z525 u76 76),Z3620,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1383,Z4048,Z1383,Z1383⟩,Z2005,Z2701⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1558 u32 32) u63 63),(R Z4112 u63 63),(R (R Z1558 u32 32) u63 63),(R (R Z1558 u32 32) u63 63)⟩,(R (R Z2220 u105 105) u123 123),Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3299,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,Z3936,Z1013,Z1013⟩,Z1742,Z2393⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u57 Z1226 57),Z4000,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2551⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,⟨Z1429,(R Z4064 u32 32),Z1429,Z1429⟩,Z2059,Z2758⟩,⟨⟨(R Z786 u76 76),Z3835,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1583,(R Z4128 u56 56),Z1583,Z1583⟩,(R Z2274 u76 76),Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3316,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),Z3952,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,Z2429⟩,⟨⟨Z437,Z3508,Z437,Z437⟩,⟨Z1306,(R Z4016 u76 76),Z1306,Z1306⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1481,Z4080,Z1481,Z1481⟩,Z2124,Z2790⟩,⟨⟨Z847,Z3874,Z847,Z847⟩,⟨Z1627,Z4144,Z1627,Z1627⟩,(R u125 Z2312 125),Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3341,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1105,Z3968,Z1105,Z1105⟩,Z1803,Z2463⟩,⟨⟨Z480,Z3568,Z480,Z480⟩,⟨(R Z1345 u59 59),(R Z4032 u84 84),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z686,Z3758,Z686,Z686⟩,⟨Z1514,(R Z4096 u32 32),Z1514,Z1514⟩,(R Z2169 u122 122),Z2835⟩,⟨⟨(R Z894 u84 84),(R Z3904 u76 76),(R Z894 u84 84),(R Z894 u84 84)⟩,⟨(R u1 Z1655 1),Z4160,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2343,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3240 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z947 u84 84),Z3924,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1718,Z2376⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),Z3988,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1850,(R u57 Z2493 57)⟩,⟨⟨Z533,Z3633,Z533,Z533⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,Z2022,Z2707⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1564,Z4116,Z1564,Z1564⟩,Z2251,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3303,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2411⟩,⟨⟨Z391,Z3470,Z391,Z391⟩,⟨(R u57 Z1234 57),Z4004,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨Z1434,Z4068,Z1434,Z1434⟩,(R u57 Z2067 57),Z2762⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1615,Z4132,Z1615,Z1615⟩,Z2281,Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z3956,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2433⟩,⟨⟨Z446,Z3514,Z446,Z446⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4020 u76 76),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1944 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1490,Z4084,Z1490,Z1490⟩,(R (R Z2140 u44 44) u58 58),Z2794⟩,⟨⟨Z858,Z3878,Z858,Z858⟩,⟨Z1634,Z4148,Z1634,Z1634⟩,Z2330,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3373,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1118 7),(R Z3972 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1822 u52 52),Z2468⟩,⟨⟨Z490,Z3574,Z490,Z490⟩,⟨Z1354,(R Z4036 u84 84),Z1354,Z1354⟩,(R u7 Z1978 7),Z2678⟩,⟨⟨(R u7 Z695 7),Z3763,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1522,(R Z4100 u32 32),Z1522,Z1522⟩,(R (R Z2191 u44 44) u59 59),Z2839⟩,⟨⟨Z900,Z3908,Z900,Z900⟩,⟨Z1661,(R (R Z4164 u56 56) u63 63),Z1661,Z1661⟩,Z2351,(R u125 Z3155 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z3913 u32 32),Z909,Z909⟩,Z1693,Z2359⟩,⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),(R Z3977 u63 63),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1827,Z2473⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4041 u84 84),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1529,Z4105,Z1529,Z1529⟩,(R Z2196 u59 59),Z2847⟩⟩,⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨(R Z973 u52 52),Z3929,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1725,Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3433,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1198,Z3993,Z1198,Z1198⟩,Z1869,(R u57 Z2503 57)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,⟨Z1408,Z4057,Z1408,Z1408⟩,Z2042,(R Z2722 u61 61)⟩,⟨⟨Z752,Z3818,Z752,Z752⟩,⟨Z1570,Z4121,Z1570,Z1570⟩,Z2260,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3308,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),(R Z3945 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2416⟩,⟨⟨Z421,Z3486,Z421,Z421⟩,⟨Z1277,Z4009,Z1277,Z1277⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R Z630 u69 69),Z3691,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1452 u61 61),(R Z4073 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2078 57),Z2780⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,⟨Z1620,Z4137,Z1620,Z1620⟩,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3327,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1093 70),Z3961,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z468 u76 76),Z3545,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1322,(R Z4025 u76 76),Z1322,Z1322⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1505 u32 32),(R Z4089 u63 63),(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2156,Z2806⟩,⟨⟨Z870,Z3897,Z870,Z870⟩,⟨Z1639,Z4153,Z1639,Z1639⟩,Z2335,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 Z3186 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z3917,Z921,Z921⟩,Z1701,Z2366⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),(R Z3981 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,Z2482⟩,⟨⟨(R Z521 u76 76),Z3610,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1377,(R Z4045 u84 84),Z1377,Z1377⟩,(R u71 Z2002 71),(R Z2697 u84 84)⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1534,(R Z4109 u56 56),Z1534,Z1534⟩,Z2214,Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3296,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u52 52),Z3933,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1733,Z2386⟩,⟨⟨(R u1 Z370 1),Z3439,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1220 57),Z3997,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2541⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1426 u76 76) u84 84),Z4061,(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,Z2049,(R u125 Z2735 125)⟩,⟨⟨Z769,Z3825,Z769,Z769⟩,⟨Z1579,Z4125,Z1579,Z1579⟩,(R Z2271 u76 76),Z2901⟩⟩,⟨⟨⟨Z163,Z3312,Z163,Z163⟩,⟨(R Z1056 u69 69),Z3949,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1769,Z2421⟩,⟨⟨Z431,Z3501,Z431,Z431⟩,⟨(R Z1293 u58 58),(R Z4013 u63 63),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u125 Z1469 125),(R Z4077 u32 32),(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2086,Z2784⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3866,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1624,Z4141,Z1624,Z1624⟩,(R Z2302 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3335,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z3965,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z475,Z3563,Z475,Z475⟩,⟨Z1336,(R Z4029 u76 76),Z1336,Z1336⟩,(R u7 Z1965 7),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1511,(R Z4093 u32 32),Z1511,Z1511⟩,(R (R Z2166 u105 105) u122 122),(R (R Z2831 u56 56) u63 63)⟩,⟨⟨Z880,Z3901,Z880,Z880⟩,⟨(R u1 Z1649 1),(R Z4157 u63 63),(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2340,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 Z3194 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3921,Z939,Z939⟩,Z1710,Z2371⟩,⟨⟨(R u71 Z313 71),Z3412,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z3985,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,Z2486⟩,⟨⟨Z528,Z3627,Z528,Z528⟩,⟨Z1384,Z4049,Z1384,Z1384⟩,Z2011,Z2703⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1561,Z4113,Z1561,Z1561⟩,(R Z2221 u123 123),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3300,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1017,(R Z3937 u63 63),Z1017,Z1017⟩,Z1743,Z2395⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u57 Z1229 57),Z4001,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1890,Z2560⟩,⟨⟨Z610,Z3660,Z610,Z610⟩,⟨Z1430,Z4065,Z1430,Z1430⟩,Z2060,Z2759⟩,⟨⟨(R Z787 u76 76),Z3837,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1584,Z4129,Z1584,Z1584⟩,(R Z2275 u76 76),Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1069 6),(R Z3953 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,Z2430⟩,⟨⟨Z440,Z3509,Z440,Z440⟩,⟨Z1307,(R Z4017 u76 76),Z1307,Z1307⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1486,Z4081,Z1486,Z1486⟩,Z2126,Z2791⟩,⟨⟨Z849,Z3875,Z849,Z849⟩,⟨Z1628,Z4145,Z1628,Z1628⟩,(R u125 Z2318 125),Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1110,Z3969,Z1110,Z1110⟩,Z1806,Z2464⟩,⟨⟨Z481,Z3569,Z481,Z481⟩,⟨(R Z1346 u59 59),(R Z4033 u84 84),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),Z2674⟩,⟨⟨(R u7 Z688 7),Z3759,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1518,(R Z4097 u32 32),Z1518,Z1518⟩,Z2170,Z2836⟩,⟨⟨(R Z895 u84 84),(R Z3905 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,⟨(R u1 Z1656 1),(R Z4161 u63 63),(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2345,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3241 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u84 84),Z3925,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1720,Z2377⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),(R Z3989 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1851,(R u57 Z2496 57)⟩,⟨⟨(R Z550 u44 44),Z3635,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1391,Z4053,Z1391,Z1391⟩,(R Z2034 u56 56),Z2710⟩,⟨⟨(R u71 Z732 71),Z3806,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1565,Z4117,Z1565,Z1565⟩,Z2252,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3304,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z3941,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2412⟩,⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1235 57),Z4005,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1903 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z618,Z3680,Z618,Z618⟩,⟨Z1436,Z4069,Z1436,Z1436⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1616,Z4133,Z1616,Z1616⟩,Z2283,Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,Z2434⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4021 u76 76),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3721,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1491,Z4085,Z1491,Z1491⟩,(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨Z860,Z3879,Z860,Z860⟩,⟨Z1635,(R Z4149 u56 56),Z1635,Z1635⟩,Z2331,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1120 7),Z3973,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1823 u44 44) u52 52),Z2469⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,⟨Z1356,(R Z4037 u84 84),Z1356,Z1356⟩,Z1979,Z2679⟩,⟨⟨(R u7 Z697 7),Z3767,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1523,(R (R Z4101 u32 32) u63 63),Z1523,Z1523⟩,(R Z2192 u44 44),Z2840⟩,⟨⟨Z902,Z3909,Z902,Z902⟩,⟨(R u65 Z1670 65),Z4165,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2353,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3182 u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R Z3914 u32 32),Z913,Z913⟩,Z1695,Z2360⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),(R Z3978 u63 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1828,Z2474⟩,⟨⟨Z513,Z3591,Z513,Z513⟩,⟨(R Z1373 u123 123),(R Z4042 u84 84),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1530,Z4106,Z1530,Z1530⟩,Z2201,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z974 u52 52),Z3930,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1727,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3434,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1204,Z3994,Z1204,Z1204⟩,(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z590,Z3647,Z590,Z590⟩,⟨Z1414,Z4058,Z1414,Z1414⟩,Z2043,(R Z2724 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3821,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1572,(R Z4122 u63 63),Z1572,Z1572⟩,Z2261,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3309,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),(R Z3946 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2418⟩,⟨⟨Z422,Z3488,Z422,Z422⟩,⟨Z1290,Z4010,Z1290,Z1290⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1453 u61 61),Z4074,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2080 57),Z2781⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1621,Z4138,Z1621,Z1621⟩,(R Z2299 u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3328,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1095 70),Z3962,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,(R Z2457 u44 44)⟩,⟨⟨(R Z469 u76 76),Z3546,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1328,(R Z4026 u76 76),Z1328,Z1328⟩,Z1952,Z2639⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1508,(R Z4090 u32 32),Z1508,Z1508⟩,Z2158,Z2818⟩,⟨⟨Z871,Z3898,Z871,Z871⟩,⟨Z1640,(R Z4154 u56 56),Z1640,Z1640⟩,Z2336,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3187 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3918,Z924,Z924⟩,Z1704,Z2367⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),(R Z3982 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,Z2483⟩,⟨⟨(R Z522 u76 76),Z3611,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1378,(R Z4046 u84 84),Z1378,Z1378⟩,(R u71 Z2003 71),(R Z2698 u84 84)⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1545,Z4110,Z1545,Z1545⟩,(R (R Z2217 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3297,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1009,Z3934,Z1009,Z1009⟩,Z1736,Z2387⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u57 Z1223 57),Z3998,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1881,Z2547⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4062 u63 63),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,Z2051,(R Z2749 u113 113)⟩,⟨⟨Z775,Z3830,Z775,Z775⟩,⟨Z1581,Z4126,Z1581,Z1581⟩,(R Z2272 u76 76),Z2902⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3313,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1057,Z3950,Z1057,Z1057⟩,Z1770,Z2425⟩,⟨⟨Z433,Z3503,Z433,Z433⟩,⟨(R Z1294 u58 58),(R Z4014 u63 63),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u125 Z1470 125),Z4078,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2117,Z2785⟩,⟨⟨Z845,Z3868,Z845,Z845⟩,⟨Z1625,Z4142,Z1625,Z1625⟩,(R u125 Z2305 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3337,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1102 70),Z3966,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z477,Z3564,Z477,Z477⟩,⟨Z1339,(R Z4030 u76 76),Z1339,Z1339⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3749,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1512,(R Z4094 u32 32),Z1512,Z1512⟩,(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨Z889,Z3902,Z889,Z889⟩,⟨(R u1 Z1650 1),(R Z4158 u56 56),(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2341,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3922,Z942,Z942⟩,Z1715,Z2372⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),Z3986,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1848,Z2487⟩,⟨⟨Z529,Z3629,Z529,Z529⟩,⟨Z1385,(R Z4050 u32 32),Z1385,Z1385⟩,Z2013,Z2704⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1562,Z4114,Z1562,Z1562⟩,(R (R Z2222 u105 105) u123 123),Z2887⟩⟩,⟨⟨⟨Z88,Z3301,Z88,Z88⟩,⟨Z1019,(R Z3938 u63 63),Z1019,Z1019⟩,Z1744,Z2409⟩,⟨⟨(R u1 Z382 1),Z3463,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u57 Z1231 57),Z4002,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1431,Z4066,Z1431,Z1431⟩,Z2061,Z2760⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,⟨Z1586,Z4130,Z1586,Z1586⟩,Z2276,Z2908⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3318,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1071 6),(R Z3954 u32 32),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2431⟩,⟨⟨Z442,Z3510,Z442,Z442⟩,⟨Z1309,(R Z4018 u76 76),Z1309,Z1309⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1487,Z4082,Z1487,Z1487⟩,Z2135,Z2792⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,⟨Z1630,(R Z4146 u63 63),Z1630,Z1630⟩,(R Z2324 u105 105),Z3097⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3353,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1113 7),Z3970,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1820 u44 44) u52 52),Z2465⟩,⟨⟨Z484,Z3570,Z484,Z484⟩,⟨(R Z1347 u59 59),(R Z4034 u84 84),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),Z2675⟩,⟨⟨(R u7 Z691 7),Z3760,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1519,(R (R Z4098 u32 32) u56 56),Z1519,Z1519⟩,Z2185,Z2837⟩,⟨⟨Z898,(R Z3906 u84 84),Z898,Z898⟩,⟨(R u1 Z1658 1),(R Z4162 u56 56),(R u1 Z1658 1),(R u1 Z1658 1)⟩,Z2346,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 Z3251 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z3926,Z950,Z950⟩,Z1721,Z2378⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,(R Z3990 u32 32),Z1158,Z1158⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1395,Z4054,Z1395,Z1395⟩,(R Z2035 u56 56),Z2713⟩,⟨⟨Z735,Z3808,Z735,Z735⟩,⟨Z1566,Z4118,Z1566,Z1566⟩,Z2254,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3305,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,Z3942,Z1031,Z1031⟩,Z1749,Z2413⟩,⟨⟨(R u65 Z399 65),Z3477,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1269,Z4006,Z1269,Z1269⟩,(R Z1904 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z619,Z3684,Z619,Z619⟩,⟨Z1445,Z4070,Z1445,Z1445⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1617,Z4134,Z1617,Z1617⟩,Z2285,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2435⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4022 u76 76),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3722,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1499,(R Z4086 u56 56),Z1499,Z1499⟩,(R Z2142 u58 58),Z2797⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,⟨Z1636,Z4150,Z1636,Z1636⟩,Z2332,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1122 7),Z3974,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1824 u44 44) u52 52),Z2470⟩,⟨⟨Z495,Z3577,Z495,Z495⟩,⟨Z1365,(R Z4038 u84 84),Z1365,Z1365⟩,(R u71 Z1988 71),Z2681⟩,⟨⟨(R u7 Z700 7),Z3774,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1525,Z4102,Z1525,Z1525⟩,(R (R Z2193 u44 44) u59 59),Z2841⟩,⟨⟨Z903,Z3910,Z903,Z903⟩,⟨(R u65 Z1673 65),(R Z4166 u63 63),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2356,Z3178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
