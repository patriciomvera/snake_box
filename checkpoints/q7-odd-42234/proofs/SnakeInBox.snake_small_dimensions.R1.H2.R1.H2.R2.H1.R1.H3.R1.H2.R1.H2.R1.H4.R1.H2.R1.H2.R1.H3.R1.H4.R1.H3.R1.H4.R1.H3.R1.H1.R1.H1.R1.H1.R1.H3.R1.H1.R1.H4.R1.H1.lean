import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2173071 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754200363224) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 17046741118) (lf 55528357404707) (lf 55528357404707)) (lf 12685107373) (lf 136904298930391)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1450199766641705027) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3309885) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 196819964190758)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813337) (lf 139653010145376) (lf 31339772813337) (lf 31339772813337)) (lf 53331750412365) (lf 1957999))) (node (node (node (lf 303109) (lf 1941693) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 11732696719070832476190) (lf 9150593986187843240088)) (node (node (lf 1712273) (lf 3326223) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 119856968712216) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 9371954918371161129118)) (node (node (lf 13745439023113) (lf 3408201) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 14362869846) (lf 12148170899) (lf 12148170899)) (lf 12175328513094859710530) (lf 1080992018976014504)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 8855378520966094717072) (lf 132507192090799))) (node (node (node (lf 40134926082057) (lf 17249067257) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 16107044871) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 1843419)) (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 7822338331541218279556) (lf 15101272273)) (node (node (lf 88520954912905) (lf 3359063) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996995749) (lf 131954818023496) (lf 103915996995749) (lf 103915996995749)) (lf 5167996997) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 186922681532436) (lf 1657386792662171728))) (node (node (node (lf 1286289) (lf 141303956250817) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218129416) (lf 1572881) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171377) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3211569) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 12080431156) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 195719848296484)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396146674501730326) (lf 128657222615126) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6376005711) (lf 16175177963)) (node (node (lf 1335331) (lf 14362386518) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 122610110881991) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335429) (lf 1153058409375531192) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 12953559221) (lf 136903762043033)) (node (node (lf 1433759) (lf 3326217) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 140202833862863)) (node (node (lf 118209782161559) (lf 3547567) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 136905372803301)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 136354743648356) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192777) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 8523735103) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 14362001415) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117051) (lf 1794139)) (node (node (lf 10134659219) (lf 3162391) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 128653061865496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 53332689952801)) (node (node (lf 10330428900450345598996) (lf 3539273) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 1572966) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 7449976939)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 14698586323) (lf 140203773485231))) (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 17046683655) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 14698586269)) (node (node (lf 46731190542357) (lf 3391779) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 141302345441441)) (node (node (lf 119307280490633) (lf 3490135) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973625493) (lf 119860995244116) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 10625473221738958618640) (lf 12080685108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228358203) (lf 14564368581) (lf 132507192107241))) (node (node (node (lf 1417349) (lf 3162371) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 14227767313) (lf 128104447402149) (lf 128104447402149)) (lf 141300197695665) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 3391797) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 139650057355316) (lf 12819226795) (lf 12819226795)) (lf 963883583378350214) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (lf 14027448523) (lf 130307900350669)) (node (node (lf 11476967587) (lf 15033475168) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 118211661586583) (lf 1728691)))) (node (node (node (node (lf 1597575) (lf 1040443) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 12685058205) (lf 119311307448473)) (node (node (lf 1187857) (lf 3260685) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 122610245099679)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 125356808634426) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 1319069) (lf 3252619) (lf 1319069) (lf 1319069)) (node (lf 66524279021593) (lf 16643981414) (lf 66524279021593) (lf 66524279021593)) (lf 123709085573321) (lf 69826572574767))) (node (node (node (lf 188423) (lf 141304358887615) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 15033171975) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117039) (lf 14967070875)) (node (node (lf 10403111059) (lf 3326231) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 98967321215016) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 1585320401457250336)) (node (node (lf 88520954929301) (lf 3178833) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 17047224446) (lf 31339638464533) (lf 31339638464533)) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 14966595743) (lf 3473791) (lf 14966595743) (lf 14966595743)) (lf 136901614280857) (lf 14430134467) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 141304358904001) (lf 237585) (lf 237585)) (node (lf 819750800968704134) (lf 11274616849) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115691421873) (lf 1843413)) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 15369789603)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846776247694688404) (lf 128657088397396) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 62129722712141)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 1761367) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 14630469649) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 47832447000599) (lf 3359031) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 3408231) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 16175177957)) (node (node (lf 12013854883) (lf 1089638) (lf 12013854883) (lf 12013854883)) (lf 1423171021246398492) (lf 972895731106496662) (lf 25233924152)))) (node (node (node (node (lf 873787397950718084) (lf 1702429935492874298) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 12482723847) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 136904298930329)) (node (node (lf 663569) (lf 3211535) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 12886147096) (lf 129205167038635) (lf 129205167038635)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 7896026205551489900678) (lf 3211591) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827363070096) (lf 136351925076026) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 136901614297269) (lf 139653681234026) (lf 136901614297269) (lf 136901614297269)) (lf 132505178579145) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 140754603065534) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 835591) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 122610245066907)) (node (node (lf 14161240211) (lf 3522841) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 109962437656616) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 15101321425)) (node (node (lf 88520954929289) (lf 3424597) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674136010772) (lf 123158724870216) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1053955576194228418) (lf 131407411962059)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 136901614182553) (lf 8043744303020015894674) (lf 62129856946257))) (node (node (node (lf 368669) (lf 17249018049) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 12214255633) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744825) (lf 1745101)) (node (node (lf 117108525703317) (lf 3457321) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3408225) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638441930775) (lf 119861129461846) (lf 34638441930775) (lf 34638441930775)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 8264866511433774596240) (lf 13422862408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276715) (lf 188022327394326) (lf 9445818464107210014928))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 15301640209) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 125356540198966) (lf 62125695672361) (lf 62125695672361)) (lf 1477224663142137864) (lf 1062975421309026468)) (node (node (lf 981886983952629915) (lf 3539303) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552431766) (lf 15033221216) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 16175177901)) (node (node (lf 8338730055520019054755) (lf 16107217008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953559227) (lf 119311441764553) (lf 141303956185305))))) (node (node (node (node (node (lf 548899) (lf 140754200363192) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 12685107357) (lf 123709622509721)) (node (node (lf 1302663) (lf 3178761) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 15704662122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 118207768879251) (lf 3211583) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 1612349146650951718)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (node (lf 66524279136309) (lf 15301656676) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192783) (lf 62129856929895))) (node (node (node (lf 565253) (lf 17181802684) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 9150562459341049888920)) (node (node (lf 1204243) (lf 3358995) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 123155503644696) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 9371954918370892693662)) (node (node (lf 18143619768329) (lf 3424585) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856883) (lf 14631305306) (lf 12550856883) (lf 12550856883)) (lf 12175328519692063703115) (lf 1117020815994978472)) (node (node (lf 4228112411) (lf 3195259) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 8855446076609906966672) (lf 140203907735759))) (node (node (node (lf 79790579942186610048679940) (lf 17249067249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 16107233392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 15101288605)) (node (node (lf 46731190509587) (lf 3244321) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 15101272225)) (node (node (lf 101715631349909) (lf 3408215) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996995733) (lf 136352864600136) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 53328528793629) (lf 11274616837) (lf 53328528793629) (lf 53328528793629)) (lf 9150449853405433495704) (lf 186922681532436) (lf 1657386792662171696))) (node (node (node (lf 1417361) (lf 141303956119745) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 1573009) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3244337) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3375461) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835849238) (lf 131955757547606) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 132507057873101)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 122610110881943) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597573) (lf 1153058409375531192) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 12953559213) (lf 136904298930389)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 100615985488019) (lf 3490115) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 1286299) (lf 3457393) (lf 1286299) (lf 1286299)) (node (lf 31339638497305) (lf 139653278580836) (lf 31339638497305) (lf 31339638497305)) (lf 101553310987325458780586000) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 8523604031) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 1558297154224209946)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 193520556818512)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 15705047146) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 13355938164705535279146)) (node (node (lf 10805829787) (lf 3359103) (lf 10805829787) (lf 10805829787)) (lf 136902151184565) (lf 14295916739) (lf 1144046262788374734))) (node (node (node (lf 6198790635083801870468) (lf 141304358969569) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 1794253)) (node (node (lf 46732801155093) (lf 3522851) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 136350717116456) (lf 15906349229) (lf 15906349229)) (lf 47833655337027) (lf 9445746397715736690848)) (node (node (lf 119309428007061) (lf 3539287) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163571364) (lf 123159530176596) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 10625756950164884652048) (lf 12214255621) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4094124075) (lf 14564368533) (lf 132507192107185))) (node (node (node (lf 1679493) (lf 3187075) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 14228267092) (lf 128104984289447) (lf 128104984289447)) (lf 141300197695649) (lf 69825498701911)) (node (node (lf 47830433718291) (lf 3473717) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 963883583311200390) (lf 130307497681061)) (node (node (lf 120409073885339) (lf 3506533) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (lf 14027448519) (lf 130307900350637)) (node (node (lf 12013838499) (lf 15301640197) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 122609976533143) (lf 15168323762)))) (node (node (node (node (lf 1335443) (lf 876635) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 136903762026649)) (node (node (lf 139273) (lf 3293453) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 140202699612367)) (node (node (lf 6715326495144419672198) (lf 3293509) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 12483084346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719541) (lf 17046683750) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595529) (lf 69826438324327))) (node (node (node (lf 319495) (lf 141304358756543) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 15033491552) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 14698569931)) (node (node (lf 12013723795) (lf 3375385) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 100066832859176) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 1585320401457250336)) (node (node (lf 84122774184073) (lf 3342673) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387141674337476644) (lf 116561655005256) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 14430134419) (lf 1144046262788145326))) (node (node (node (lf 368657) (lf 141304358772929) (lf 368657) (lf 368657)) (node (lf 819750800901554310) (lf 11275477032) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691421857) (lf 15101239453)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 12886376500) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 15772442819)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712333) (lf 59930565189709)) (node (node (lf 123705863938201) (lf 1572869) (lf 123705863938201) (lf 123705863938201)) (lf 103916399648939) (lf 52232641372183) (lf 141303419347153))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 14630920282) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 52232909938767)) (node (node (lf 30238650327059) (lf 3408183) (lf 30238650327059) (lf 30238650327059)) (node (lf 8781505959783715651750) (lf 117659958689846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477224663142154308) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3424615) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 136354072559706) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966972619) (lf 132507057823949)) (node (node (lf 15235080355) (lf 15704342533) (lf 15235080355) (lf 15235080355)) (lf 106115557187765) (lf 999917878962077846) (lf 25233924152)))) (node (node (node (node (lf 1089541) (lf 2105581) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 12483354682) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 1187977) (lf 3244303) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 109961363914776) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 9371954918371161194702)) (node (node (lf 7896026205551422750854) (lf 3227975) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 139650460008506) (lf 12282405043) (lf 12282405043)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719529) (lf 136355548954736) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353741) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 140754602934462) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1106022) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 7748434236364146507923) (lf 3162395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 17248821471)) (node (node (lf 119307817394327) (lf 3473749) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447603) (lf 125357748158536) (lf 103916265447603) (lf 103916265447603)) (lf 1053962173398221003) (lf 131407411962027)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 7084382990303170461848) (lf 1744981) (lf 62129856946225))) (node (node (node (lf 630813) (lf 17248952545) (lf 630813) (lf 630813)) (node (lf 10920724719606218145828) (lf 12215001142) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 1745053)) (node (node (lf 117110136316053) (lf 3522857) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 1269787) (lf 3440993) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 123159664394326) (lf 34638307581975) (lf 34638307581975)) (lf 1941709) (lf 13429734148749316948012)) (node (node (lf 8265006124671624773776) (lf 14227767301) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276699) (lf 1540282755446259734) (lf 9445818464107210014896))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 15302008932) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 105785658228184424664121374)) (node (node (lf 84022336846697872777953286) (lf 3178813) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 12214648886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 3359083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855784546461073558) (lf 128657893703776) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040845519) (lf 15906676941)) (node (node (lf 1351717) (lf 16643981317) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 136903762043093) (lf 141303956185273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754200232120) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1105937) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 136903762043081)) (node (node (lf 1433735) (lf 3211529) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 16107044881) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849705) (lf 12886425658) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013061) (lf 196819494158374)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 128658162139236) (lf 31339772715033) (lf 31339772715033)) (lf 62127843418185) (lf 69826572574827))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 9150593986187843141784)) (node (node (lf 1543675923) (lf 3522835) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 125354526933016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 15033958496) (lf 12282388643) (lf 12282388643)) (lf 113813212455107) (lf 1117024664621220008)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 8855446076609772716176) (lf 140203907735727))) (node (node (node (lf 79791760533807327459983364) (lf 17249067233) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548590) (lf 14698586317)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 11275124776) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 15101206689)) (node (node (lf 119307817394325) (lf 3424599) (lf 119307817394325) (lf 119307817394325)) (node (lf 99517816152213) (lf 139651399532616) (lf 99517816152213) (lf 99517816152213)) (lf 7315529805) (lf 8781713157805590528170)) (node (node (lf 53328528793625) (lf 11275378728) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405299277976) (lf 14295916693) (lf 1657386792661942320))) (node (node (node (lf 1679505) (lf 141303419248833) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 13422362641) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 130307766132963)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973036613654) (lf 136353804124246) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7449731143) (lf 132507057873069)) (node (node (lf 1306066984232058915) (lf 14630821978) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 855787295844155546) (lf 119311441649815) (lf 1859795)))) (node (node (node (node (lf 1204359) (lf 1040491) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953559197) (lf 123709622493337)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 17046683665) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 122610245099727)) (node (node (lf 118208171532435) (lf 3178821) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 119859250413626) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 15704342630) (lf 66524279119913) (lf 66524279119913)) (lf 101553901283135817486237712) (lf 62129856897071))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 14630469639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372703) (lf 14967070931)) (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3195211) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6863008549520194945170) (lf 16107700336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314784459) (lf 131407546245347)) (node (node (lf 10805829783) (lf 3383707) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 14295916691) (lf 1144046262788374702))) (node (node (node (lf 7379382255801213173892) (lf 141304358969537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 10200743953) (lf 783718705347707014) (lf 783718705347707014)) (lf 9371806279240076607646) (lf 1794205)) (node (node (lf 46732801187861) (lf 3195173) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 139649252048936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 15772459235)) (node (node (lf 119307817394313) (lf 3359067) (lf 119307817394313) (lf 119307817394313)) (node (lf 846777897163571348) (lf 125358553464916) (lf 846777897163571348) (lf 846777897163571348)) (lf 1679563) (lf 1941613)) (node (node (lf 106113677910169) (lf 12214902838) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559987) (lf 14295802005) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 14362001425) (lf 128105521160359) (lf 128105521160359)) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 30238650343447) (lf 3506485) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 12886392886) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 3539301) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 14630568026) (lf 105015642841239) (lf 105015642841239)) (lf 14966989007) (lf 15906726093)) (node (node (lf 15235063971) (lf 15301910628) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 999917878962176198) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 876603) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 12214255623) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 136904298930377)) (node (node (lf 270353) (lf 3326221) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 100065759117336) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 128655343566906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 136905372803273)) (node (node (lf 1286293) (lf 3408249) (lf 1286293) (lf 1286293)) (node (lf 101717107974313) (lf 131957099724906) (lf 101717107974313) (lf 101717107974313)) (lf 132506252353743) (lf 61030076833871))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 14698569883)) (node (node (lf 14161207443) (lf 3473689) (lf 14161207443) (lf 14161207443)) (node (lf 7315234853) (lf 102265856147496) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 193520556703776)) (node (node (lf 101715094462613) (lf 3375445) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387141674337476628) (lf 117661166649416) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129207314768067) (lf 130307900334251)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (lf 136902151184553) (lf 14698569923) (lf 1144045712696787118))) (node (node (node (lf 630801) (lf 17249018097) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 12080021521) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 1843405)) (node (node (lf 117110136283283) (lf 3375401) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 123708011454617) (lf 1572997) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 188022797295686) (lf 141303419314385))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 15033171985) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 47830836371475) (lf 3473719) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 1477220814650114056) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3457383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 139652607492186) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040714443) (lf 132507057823917)) (node (node (lf 12013887651) (lf 15704563818) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 999917328870719638) (lf 25233924152)))) (node (node (node (node (lf 73733) (lf 17248919741) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 1572871) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 9150593986187843240136)) (node (node (lf 1319057) (lf 3260687) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 116558433779736) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 8265145767599913156766)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 13423345736) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 1117024664621449416)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (node (lf 106115288719513) (lf 139654083887216) (lf 106115288719513) (lf 106115288719513)) (lf 132506252353737) (lf 140203907735787))) (node (node (node (lf 1630343) (lf 1153061708313116862) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 15704342535) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 999919527894007962)) (node (node (lf 1220629) (lf 3326235) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 15101321377)) (node (node (lf 119307280507017) (lf 3490133) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973740197) (lf 13422608456) (lf 101716973740197) (lf 101716973740197)) (lf 1679437) (lf 131407411765419)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594024) (lf 22817710148) (lf 62129856716849))) (node (node (node (lf 630829) (lf 17248952513) (lf 630829) (lf 630829)) (node (lf 10920724715757726105608) (lf 12482723857) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744817) (lf 1008926177527169180)) (node (node (lf 117110136348821) (lf 3162411) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (lf 98531217821735768159698950) (lf 195720318328900)) (node (node (lf 32437539397651) (lf 3473761) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149973103861798) (lf 125358687682646) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1695823) (lf 13429720636300764741676)) (node (node (lf 8265006124671624741008) (lf 14228168788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911211163) (lf 122610110882003) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 835601) (lf 128105521160329) (lf 128105521160329)) (lf 4765294659) (lf 105785658223678075989245982)) (node (node (lf 84023517438318590189256710) (lf 3195197) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 128655075131446) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 1286173) (lf 3391851) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 15906676909)) (node (node (lf 29139809902627) (lf 16644087928) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 119311441764505) (lf 141303956054201))))) (node (node (node (node (node (lf 1204357) (lf 136904768684216) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 119311441666201)) (node (node (lf 1695879) (lf 3227913) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 16107315312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161584323) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035269) (lf 1612349146650951718)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 131956697071716) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192781) (lf 62129856929871))) (node (node (node (lf 1220741) (lf 8523735135) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 9150593986187708924056)) (node (node (lf 1234000593027235859) (lf 3178773) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1053944579064430763) (lf 10201382936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 1843297)) (node (node (lf 31338296188937) (lf 3490121) (lf 31338296188937) (lf 31338296188937)) (node (lf 12282388627) (lf 15302393956) (lf 12282388627) (lf 12282388627)) (lf 120410416455883) (lf 1925227)) (node (node (lf 6375596055) (lf 3309947) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 14430150867) (lf 140203773485263))) (node (node (node (lf 79791760605864921497911300) (lf 17249067201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 16644104312) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548574) (lf 1794261)) (node (node (lf 29139004497941) (lf 3359011) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 17248821409)) (node (node (lf 101715094446217) (lf 3473751) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 53328528777241) (lf 12080021509) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 117112149942421) (lf 1657386792527724592))) (node (node (node (lf 1286277) (lf 9482770504547611443392) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 13422960712) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728417) (lf 53332690034719)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 927851487757353094) (lf 128108474425541)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091763) (lf 139652339056726) (lf 105015777091763) (lf 105015777091763)) (lf 7449862223) (lf 15906726117)) (node (node (lf 11208532131) (lf 15033171973) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 122609976631447) (lf 1859763)))) (node (node (node (node (lf 1335431) (lf 1040475) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685058221) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 17046839422) (lf 96218878664867) (lf 96218878664867)) (lf 15235342531) (lf 140202699612375)) (node (node (lf 118209782145171) (lf 3195205) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906121) (lf 136904835899593)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 16107044966) (lf 66524279119897) (lf 66524279119897)) (lf 114912858317001) (lf 69826572574799))) (node (node (node (lf 73735) (lf 141304358887647) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 14967070923)) (node (node (lf 14161191059) (lf 3277079) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 139648178307096) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 193520556818464)) (node (node (lf 10330428900450345582600) (lf 3342667) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 16644571256) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 12819112095) (lf 3441023) (lf 12819112095) (lf 12819112095)) (lf 136901614280873) (lf 14698602707) (lf 1080995317913600174))) (node (node (node (lf 7379454313395251101828) (lf 141304358904033) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819747502366670982) (lf 10201735192) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115691421881) (lf 15101239501)) (node (node (lf 83417800140907063963435012) (lf 3227941) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (lf 47834058006599) (lf 15369789635)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 14227914836) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 62129722712165)) (node (node (lf 123705863954585) (lf 12482723845) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 972894631594852500) (lf 141303419347177))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 14362484822) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 47830836387863) (lf 3522869) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 3359079) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617327796375) (lf 128657491050586) (lf 100617327796375) (lf 100617327796375)) (lf 16040730831) (lf 15906726061)) (node (node (lf 11476983971) (lf 835589) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 999917878962176150) (lf 3080313)))) (node (node (node (node (lf 1597603) (lf 745531) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 123709622395033)) (node (node (lf 401425) (lf 3162383) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 140202699579599)) (node (node (lf 7896026202252887867526) (lf 3162439) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827497287824) (lf 131953878499386) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 136905372803241)) (node (node (lf 1548445) (lf 3424633) (lf 1548445) (lf 1548445)) (node (lf 101717107974297) (lf 136355146301546) (lf 101717107974297) (lf 101717107974297)) (lf 123709085556937) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 140754603065566) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 15301927012) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 14698504347)) (node (node (lf 12013756563) (lf 3490073) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 12886278184) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 15101321433)) (node (node (lf 119307280507029) (lf 3391829) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387139475112755220) (lf 119860189937736) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (lf 136902151184537) (lf 14698569875) (lf 1974385))) (node (node (node (lf 368645) (lf 17249018081) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 12080783412) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 1843357)) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 1053967672365564066)) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638441930791) (lf 139652204838996) (lf 34638441930791) (lf 34638441930791)) (lf 1679557) (lf 62129722662989)) (node (node (lf 7084274890716363292816) (lf 13422362629) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 188022797295638) (lf 141303419314353))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 15033573472) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 123157516910646) (lf 62125695688745) (lf 62125695688745)) (lf 1477224663142154248) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3506535) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 125359358771296) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966972615) (lf 16175177933)) (node (node (lf 15235113123) (lf 16107044869) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 123709622509781) (lf 25233924152)))) (node (node (node (node (lf 172037) (lf 2105533) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 1572999) (lf 125905692598437) (lf 125905692598437)) (lf 11732412989545260630046) (lf 8265118743802991411352)) (node (node (lf 1450129) (lf 3293455) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 9371954918371161194654)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 14228652116) (lf 12148170915) (lf 12148170915)) (lf 12175256455500821782594) (lf 1117024664621449384)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184567) (lf 139654620758136) (lf 136902151184567) (lf 136902151184567)) (lf 8265082710607389065360) (lf 132507192090831))) (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 15704580202) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 15101288661)) (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 119309428007063) (lf 3539285) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973740181) (lf 128656283091016) (lf 101716973740181) (lf 101716973740181)) (lf 5436448843) (lf 129207851638955)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433594008) (lf 22817710100) (lf 62129722499121))) (node (node (node (lf 9887797121271134814212) (lf 17248821441) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218145800) (lf 12483436602) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744801) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3178801) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 195720318328868)) (node (node (lf 50031738724379) (lf 3490145) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103861782) (lf 14362132566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436465223) (lf 132507057873125)) (node (node (lf 8265006124671490523280) (lf 14362001413) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 102816351084699) (lf 119311441748119) (lf 9445818464107209818288))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 1187942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3277117) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783085) (lf 131953610063926) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 196819964190790)) (node (node (lf 2214830101) (lf 3309933) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813353) (lf 136354475212896) (lf 31339772813353) (lf 31339772813353)) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 55528088969251) (lf 17046683653) (lf 55528088969251) (lf 55528088969251)) (lf 12685107381) (lf 123709622509769) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p2173071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315e4238c558812208a629c37f04760cdc38288e718a326b44b74c4f8aae01ca626c4a70dc1312e4258c498c322012623c5a70bf617ba622c11f06bd1dd637b86f50ab21dd40394c438dee1bd42ac84c0988315e4178808e97eb212441b458b8d9e162a14dc29b07d12eee4b789ad11a9162e36880188a7f162c5bd880d1702204c5b48a77146627a4325864d00e6100429f8bbd17ea2eec41d4bf5982e18c45e6c29107c92ef621e843b011d2eee2c58b7b101a2eec5c0453f8a7e0cac51989e9065200643f487e70b162dec4098b690c8e2d2c4068b810d2614bc31e83db107e20ec2bc8bbd092a25ee24b85bc8a7f162c5bd881316d2192c53b89e90c9a01cc2008647169620345c08a3314ea2fd41f083e305160afc14882950c6a05c40b986310032023c23d855d104621044218b7f16fa20fc3f587810d9e2ddc3f7874f132626544cb888110ee21e44bd896513121cac36e87c10a7e147c2538bcc987f16f4264849709292fd62c58b7b101a2fd261ec6d10fd530ee3d18c39908620da61bc965186b26a44ca4c3381f203dc5dc4c319546032c56e4c2f91ea30b64c689749833225c03d4c15817a16fa4a6c333114707ec37c458b8b1625345c0458b8b16228c14c8a7713d2203c5b4852d18312fde05e8336929b2534451858b0e7a2eec41c4bbd926e21dc4ca87ef10822dfa2c5c8a3054228cc4f48c15177a1fa45fb8b69101e2e042c5894d07c530ae25386dd12d221ec49d8c20985321ec4b44c2381e20d7a610c4a70b79307611d835c981303c4601c0cb1263175c2df8899981225022c5c9e91466228c1508bbd17ee1f942c5874114ee2f1c05c81651801162e4f48a3311460a845de8bf716d2203c5c08bad16b61fa460a829914ee29d451889e70f021cc45f9879d1046066421e8b7d16f221041f18b7f017205940d987ef003201cc4c98995132e11ec2d5853d110221dc43c8b4b12de24dc4c485bd0b7e1c0437f822f09a6135c1bd8af7047e090403d8897113221ac437888b121a24c443684ad0b1600143e080c30eb2017a5dec8a3053229dc4f48c1d177a2e044078b6902d6300a5dec8a3183a0f7c5de873b0fd52ef64518a7713d2062c5e3829f14661d045f2816d177a023a60ecc23183a18f45b4880f17023084613c81b106d308660a8c1d0c7a2da44078c211701308e4518c15183a18f45b4880f17021cc4610cbbb1045307660a88a3053230745b4880f1702308c6108c258e6220bc4114c238fce1cd4411883307c530863a0881b1072307e1ec87ea983b29dc4f48c1b8c9630663268072982f1a54349808e982b0fe45924c1390ee23a419a4c1190ee24dc2df4c0f818a16fa5e4c4d3094e2f24606c5bd1813220449a4c078df21bcc388822497ff22045e44be1800a082c5f04bf78b6e16d400c48a394ee27a44518bff0fce0f9c5fb8b81101e2da420184011807192c0394bf797ee228c5ff87e707ce0fa453b8a3313d210f45f98c0b0e8d2fde4518bff0fce0f9c1f48a77146627a45fb8b81087a10ec0478529180d2ffe4518a77146627a46018b8118122fcc3a58c0d07ce0f94194832b17fe0062606ca3314ee300c5c08c0917e61d0c4f48c0a9813300c5c088a314ee28cc4f4843d07ca0fa4194832b003230243a48c0b88062f1a604ca7713d214ac603c403080201ca601c8a314ee28cc4f4880f16d2300c29a8bf707ce3016194832b00312fde2018bf698071d245fec64d178d2fee3a1874b0596153c03948a39146062453b89e9178e2fea451c8a302e60cac5b483e1101e2fd65c0894d88522c92451ca77146627a45f288a302d6301400c832907c22ff45e38742914730045b4880f1702300c5bf89e914662f940ad8a7714ea28c44f3819902ca10f40db81b3178e0f845fa87430fd20c8c194831d0a3a1e0457b801915ba2de42a6847b090a122c1c1865d0bea1fc45ad89931102228c4a6896f0c561c0437f86730ba608fc12084d300f62ce444c886f10da001405380bf017a2a8c30885ce980727a45198c0306520f6c00c8c0516d2300440781b717f22e02602ca7713d205ac5e38be6980727a45198be514ee0f840da8bfd0e861d2c2a78bff003230040b5853300e6023c16482ed03f130060c5817697ff29dc51985350a622da4047880f08762e025fec1b514ee28cc4f482f1011e1e9c2ba8b8117ea203c5b4816b178d2fee5fa8a7713d20624200854d00e52fe6420883a97ef29dc4f4880f16d21004296807297eb29dc51989e90e921d1c36986d5003205cc0b68b69101e2e045f9c7a90f4e023a5f8c89917df017c5f6c86f11192fae3c1870097d321a40024be78da614d43a44be58da61b5400c4be3800a2f8602f88691342222a5efc7f517bb0d745edc99317b326b44784bd7908220da5e5cbcb112d2f56420883897a725045e8c881179f264c3f74bcd8b1624ac5e5c9a112612f264b786fe978f1dbc3b68072978b0c741f983e29787129c59c4bc189be2efe2978494977b02343a086d50e8e2eec41c8823057a0f3c1514bbb908e2c925dcc23f04822ede002807b10da269444c4bb5913201ea5d9c817161d2ec624484850e812ebe1d08156975b16c42d98018975704242f84ba984360c841a28019096e173a5d3cba515da2e9c1c38221156d2e9e1be834b174b2bb45d1c38315a52e860ba800700e5) (q (ReplayFast.packedGroup 6 0x33426b7c1911a3535b618784709ad712cc37b4d69986e1fba657c383195d359e17782869acb084c6b1c2450509358612383769abf170449b8d5d90ee26543f74d5b9a221fba6acc98d1249355e492887b1aab266c3f74d538cc21aba6a8cc9f1329353e16380729a6b2ff44114d2190fa25aa687c3b11009341e1d8880298df31bc37f4d05993e170a680c88119ef25042ea4cf3885e0dd2676c609100d339e3ce8bf499cb26b44b149459332251265bc8990ba9305e4d6894093bf31444b1445581ce006c08e845513f6277c07889cb196e0df41c789c713a60c6c69f89ff182e204440789cf13c60ffc0b58173069a191c0704cb793be03c44e5845513f6039c3f98ce513fe32dc4e94ce5901e278c3f9899510ee24dc66a864713b5333603d841f120b22744c18904996f10bc66689c70042007c65b48fd934a23f264cc4d30dfd323636687ea93bf11544fd80e713be32341be838f0712271c4e589d319f233344e78ce719313236073845513f61fcc4ef89d30046008400f899510ee23a449b83370b82271c4ed85a719da27fc6468ce513d533b64d9801b1022203c40689cf13c627cc18e87eb17ca0354663c173017532be010801f1971270e1d38cc691430c741f9834a90eb01ec43a88a088ab039c22a80f11396343c67689c719e60df41c58caf138533ce4e58ced138e343c010801f066e23a4476887710fa248449e89d3073e3402676cced0732274c67c842f1a0d32be0118021100633cc3888921195e27aa63ec5890d65279e4b789ad123d235e3f3874288ab039c4ef88d71a1e115246bcd0f11ae279c3008cf713fe203c4f188d98b5e348246bcd0f0046008400f88d90bf618144ed89d70b8224dc49e887710fa23b419b89c713a60eac63e88d719ce272c4ff8cf91a09236668788d913a5343e42c89d29a1b197c3574cff9a8627aa22accff0c0a275c30089e706fa008c00e880308aa271c1c58d0d138511561be880313a633fc30289d70bf6276c30089e7023a008c00f801d0b8624dc43b892109f216244fb8717138611541c289ca9a1b1c5c38889f713d616246a18d1f09f133fe1be8804996724dc4d4895898fb335449b893d10ee21f447688d7139633b463c4c7b884611ca46bcc7d1242235c0118021003a343412e84f91386162467f48d99a4a271c0118021003e23644ed8337196623b246cc8d910f623ac63d4cf7937226cc34285f3107620dc62081af19ad236640085a70be21324011801d11b2249427a89d71a6a33dc68789ca9a9b0e644034d4b8906139a46dc17307d121fe43f88da9a9332ac6264d478cde20b26a2c8f111ab220446a825c9a87008c01086e09a831ddc3f14d1b8eee346a69fc42f199931be63789769a7b1e2437f4d3b89a61c12679c023003a1c6c6794d398f121c0267cc42319f134de191843907c534d6402839f13a534ce5e889aa9a6332544ab4cc19072330441d4d2f85da023a696c87912b534ae1cc88049a5321f44ce87f29a4f006406a80ba91f723ec1f84cf78042007438d8cf69a4b0eac4024c7b8042007c63d4d23935223a2672c40919c931f6010801f18f93436011801d1a1a13e42c489f69a4319fc2f74c7b98f62012687c6051a1e200268fc9211a3b26a44b24d1b8ef201ca68cc7f3025e345e4ce8d1592c222da689c7151001344643c89969177268445d4d0d8e2e34344f74d0f93de1c6c686c23b1385342e38d8c9c9a1306f42254c17982e10bc2118d0793fe341640889ce982f26e44d98d03139e204440a881713fe27cc4f18847107220ec3d48c169a070c8c1fc83e29a03008c00e8cd5100a276c3078cf399e6275a67fc71713ed33f6187847699f70ffc1f14cf986460dd267bc25d138533d6616870499e713d426989ee99e3266c677cc2d0e0133b618d839906e933ae43d88d899d31a34299863c99cf26e44d98429086210cc4e7808f102a1a5c4f9884717e620da672c9b90036211c41186590cb6338e3be807299c3180466fc863100133762fd880688ab0e7c4d9801b0636316466682ed049a004c0f3834b069e101c22a80e119b717ec4024cd991d221dc46b825c99af180442586850d9617bc2f985b10ad6200427e84e699ab008c00f85c099a70eac4014cd18b4e17c2667c4291789333618d839306e9332e63a825c99931a442fa4cc7861e11e2662cc5d066523be43f88ee99870ed4187828699831a643d2808e997f24dc65ec877132a1fca65dc40b00e532e63fa8cb7932a26a44748336996b0c6c1ca837699671704658c87d127932be43b89650dc132b642c880499571704654c969131a24ea653c337194b24f4651c96111d932864908c9f935224da64ec3af100d326e61488ea993320444ff4c97874e08841404c95935a26aa649c7f719231bfc647cc511325323601180210dc2322e61b87f49913265c4cc8988990f1a3c2fa4c8589a21bfa641c925131a266a640c327064a0062469c99111a531fe1cf880298fb200c63dc3ab066e271a63cc9c70042007c19b4c77873e201263ac8d910f631ce4cd87f498e32674637c4f5124f21f44934c6d8ece208a635c60f100131a626b85d50ace1bfa633c3ab10c2200a632c89b1237264448d46738ce6135c2ea4c638726316a630c4c90dfd317e2d385f90be131763fa8c35986a23a262dc40908f1316618d839906ed) (ReplayFast.packedGroup 6 0x299c6268db914d536be4b188811b5e1c545338e3114fd36be4b4887b127636bc53b86150c16299c6108a6a9b5f2a1c4b2887712b21a9c6d78a6b0c1e191c5338a731c3f16246f4c6610d5536be4b4887b12761ffc3fc8e1d15061b64040807f00ca018c03089bd0b7616f432e84a714ce1c6c6e187af14ae20dc6fc834f0c5a089c0f687ea9a931c0c5418d490c1e29ac6d78715150e1d3c70f4daf9c4a21046a4860f14d61c0c5418daf1c3d37463c086fe9b93305c4734d4994ce1c0c6a48a6b1bd22a0a6dcc60b14ee1c0c6e48a8f0cd6374436f8db912c5374654180a1013e020403f874d1c5a1fe46e84dc98c1629dc38180a1013e212453f84d31c6222044b186df0e9a1f7c3c08dc90c8e25d4539887b0cc2251c2ea4e3189a621244a0896f0baa1bfc32f8781106d38be1d183769c5b21546d74e1d8e0602f470e8a4f0b9629ac716861b14ce35262538d489ad335a46264e2d9516172c05e8a6b1b6336c43f74e2b875e200a714cd690dbd389e3fb8c370dbd387608e8e1d150601fc0318061137a172c07280e100260c8405582a507ce374a70fc5bf1c3e24ea712cdc71505388e29c863c9c43210c4114e1f90f625a436f4e1d823a2a0c03089bd102a297c1ff85cb01c9386e26284eb0a2938663c986fe8e071c0c5314e1787fe0d42381cd5d15161c0c1da83ab14a6082452b4703950607ec381887712e235745458e1714a6082452b88a11ba5385e04f809b04fe0a241178717150e2fac53f4e158b121f026aecd5d0e05384e20a84191c1f11d41fc8a5e9bff1e4c3804dfb8f021c02381ca830e06294c6fd870314a6082452b81fb150637fc7074e01894a1b726ffc5cb0e06294c1048a57126e07ec5418a6b1bf237fc60a834e9bff2a0c49b870314a6081c0ff820914ae25945358df903f6380452787531bfe16f26fdc2091bf6295a700c14b1c01384636d85bc9c1f37e41a84e0d84761c12705c0bd0b812f6e3fa8bdb06bd382618f832100311d4e3a98e0789521b72702c4a70b81380e47889ad116536be050809f0e9a1d3c6d74dff894237fc2df4e019bf60d426ffca031372024406080c917c537f61b0823b14fd37ee1ff8dd29bf30c746e947038e0629fa6fbc6050bf6299c2538a6a9beb21743f14df38e9e1b72436c9a510d937c65f8807a9bdf03c42ec486f81e20d82381ca830e062a1c3a7878310dd22364f384f290df25940fd86dd111a2a2c3f78993132e220443c896f13121c043e181e3055a21ba6f5c0c10255223624b888d14ce129c53585fb0c1629bc53b84d30b1237763e08bff13092236050809f0136020403f8a070c0a1c6c14182890a2a0e8c6ee486f84aa24dc50189b901221fbc4c98997110221e44b789890e021bfc3e087c308fa150c2778deb10de21b4446890f000a017c25580c30b7d37ae168809111c20bea381ca830e0620344218a8e8e072a0c38186db1bd5378e1178de29bdb027c04e83831b6a298a6f5c9371bbe37a6323881314e5378606383349bbf16f45354dd981961702381c96503f6027c04d86dd092e377c53384a714d61c0c5458dd906fa09fc1178de11bc71c045e8cbd112dd37861be8a83013e02743c08793151e378452d838314c6316c52b4de19bc220e26ecca8303f6125c6ef8a67094e29ac3818a8b013e026c3fa8993110223c44b78dd904fe08bc38087810f262a3c41c841506ba296c6f0c42f14c5376654181fb092e377c53384a714d61c0c54587f5133a21f445b8993110225bc478849b1bc21e043c98a8f1bb220e420a835d1bd137663c98a8f0f2a1e040fd8deb14b6376420a8ded0766293c6f1835e9bb31e4c6ec8a8e9bdb01fc03e8415088637b452b83ff063a172c1a84ded94b6280c4dc8091065e0efc1af85fd186629ba6f5c8390872374a6f0c6ff0e02134c27884d114de17f45278de11bd3296c6f3c39b14c5379607385f49bc3378c6f08a57074e298a6f1ca031372024407480ed1771378650189b901220d7c096812b033e02fc5dc47038142027c04d85fb0c261c5c5378a4f0fc20a0c14484d30f0208bc1be83a30e06296c4ba80f110f623d41b04ddf8142027c04d808100fe281c38c87e1050614541448781045e13241be870312de22044c987f515160e8c3028ddd84a6005c2754ddb8e9a1b7a6ecc7810f0620e44218a869baf20345414dd58e9e36fa6e9c81514bd37463da87de9b9f222c02f4dcd86fa1fd26e5c2091899372637f8a7e9b8f20345474dc5885211d26e1c61b149e370606585be9b7f129c36e4dbd871e1fca6ddccab0db92fa64358be89b7322044a08a7f1b6f134c2ea4db59b56296a6d9c7ef019636c66d6899c9b5f1f8c5434dad996216fa6d5c42f08ed36a636e8da7995216f2674c5af19d136963f584910c66364a6d1cc9b0dbd24ae4d0892a9b4312142a584c49b3f21746ce865919753676411865b1a35366e19b833906fa0fac23c4d998166044a65dc40d1975365e1cd83729b2b195467188230cae32ea6c9c54d0a6d364641b883b086631026c7c55b1b1b195c0394d8b8aae13026c4c5570989361e01c803d0bea28aa6c2cd7f1b071df460d4d819afe1de460d4d7f9046102c60d4d7d96ce17ec5ab4d7b8b5e18f42fa80b10c9a05d26bcc7a30b261f826bbc42f107535d61d981d502ad35ce30b86ca9ae310241a64cd18bfa))) (q (q (ReplayFast.packedGroup 6 0x16fc05280f908fa0334002886910d622fc0e486ae90fb29ac5378a77013a026c03e8a0700c226f465e8daf00260c7c19280e314ae296c08d814f149e21f430f4daf9082200c3f38a6f140e26f471a8a7b14fe386c53384ff0c36142424a8a4f1b5e006271aca6f0e1e1c2453f8a67150e387626985890baa34a64a0888112ae1aaa65eccbd076e298a65eca6b14de293c30f8d29197a370a6d7c321064e295c52d887d9c82370a394c94912c223da08cc3470fd601f404086bb0d3a18c46da809f013a281c4de8a63108e1ca436786d10d9a006454181190c4221f40a5813f0175046603e8a0700c226f46d783b707560e7c08c80e5017536be423809f013a21f623b84291ba51ca653f884714d629bc35d8db50cbe027c04e8a7b1c36299c43e8729151636bc3ff8e1c8e53197c5358a6f0d7629fc53d8e1b14ce21f44238db5013e02743f686210e5237e438f83b31c3b11dc23c88350852208471a472994f629fc423809d01362a0c70e87031c76390c0a7837d07660e743f98a5314b6264c4ca823b110221dc4b789650e021ca436f4e43813e027403e8a07027e36ac08d4e3b8026005436b4e1b89a6129c2ea88990b7921f6050809b10fa300e24784890a2921f6050809b0102281c03289bd1c351aee35b8a630d7629ac537887d1516300c32f8e3b149e1fbc04f809d132626544408877128224dc72385bf14b6032c6318a569b6b1aec5358a6f10fa2a2c601865f010201f43518a631c76293c6da87f3132626544408877128224dc72385bf14b6032c69f8a569b6b027c04e837d071236d271dc09d013638ea35dc08100fa1aec3518e3d908e298a71dc15702a20df46d6c0bd194934b6696899690fb020403e887d0d762104351487d90fa201265bc6a30c821a9243ecc0314de29ac32f809d01360df443e86bb1c66295c71d8a4f02a20ee405e8a53100229ac5378cb714f6082419b8dad11d932de3878a6714fe134c65b85be9c7738cc52b80cb0b7e24d449d888110f625044b48e4714b60e8c52988010baa29fc6fec4c90142026c2698a670e1e144c53d84971b9b0824370487d98060d1c537865f010201f4351884110fa34a67198a5690fb2004535837d013a026c03089bd065e34a45278151077202f407180ad14a616fc3f5893d10fa23b419b833504120fac53d86e5104534a606585bf197b24d444089410bae03c46e68a5a980729ac32f808100fa281c60186a31a522a2c4208cbd100a37f408c8dcd873e298a694ca6f01ce027404d89310bae02f44a08d291102295c4c980cb1b9a293a601c0e714d629bc32f809d01361aec65e8a5718062a2c2eb8931128202f40658881149e264c6e64c0394d6197c35d8cbd14ae039c5378dfd1806293a6fec09d013601844de8dfd02020e9407181589bfb039c537809d013601f45038a5b023602a40ac837d0772294c6fe88f710fa25242eb4cbd813a026c03e8a07197a34a45458d2b02320ec40ac4d2981ce29bc04e809b00fa281c2eb8941110224d44c985bd1a5204646e6cdcd02b134a624b8d29064200540808a4f1b9a38ec53384a714f60d3c1108a5307221fd271dc0a10136020450384eb0a2534a604e809b00fa281c08a811b072e056265ec0e71c7629ba1a3ca6b14de197c04e809b010201f4503806500c218b4352865d108a1adc1a38cbd01ce02d408d8e3d1a520e5c0ac8e3b817a24c2694c09d0136390c69481589c6f305c4c94cbd94d638dc1be809d013638ec5278151017a390c2df8d0f126e32f45454e3b94d638dc411809f013a392c2df80cb14ae38ec726c47514c538ee1be88230cbe105471d89411292220443e899311ee39346118a5a9c9b0df469587f51515392e49a88811282197c71dc0a1013601944de85d5099229fc2698a670a2614643768487098938de04f809d08f2298a652ccbf0b7d0d1e316806500c2197435b807d01021a944228e3714e61fa45358a6f0cbe027c04e8e3b068e293c71e8ca51c9311dc5314ca5994a250444089351c92370452b4e4987fe391640b8a5e994b0fac03f8a07194a295c2eb80f114b60dec1ca824c994b032c2df8ca51c89391e07885d69c8b0df419a4e3d80fa281c05a8114868f29ac537809d013601f450383471c8605440ac80e7016a046c694c37d074a2a2c2eb8d2912910d1e537809d013601f4503834702a2056405a839702350d1e04e809b017a0d1a71dca6b14de197c04e809b1c76293c72280bd1c860d1e2df8347126a055c44080e71c79391604e809b00fa281c0a8815906d602d408d4e4380c226f405780e29c77018c0308e3b15162014716844f14ae104c06584390b7e296c720c93501e238fe4408e3d9282175a71dc3eb14c610bc2048a5b14ae0e246e4c0f10196175c6e483349c6f005c009862d00ca018432e86850b7138d6040807f00c638dc71a4e39810201fc0318839106e208c71a83cf1c6f0a8c0fa81f71b4a1d0271ac08100ca1d1c3a1862f092614da716c805089e01fc03e83ff1a56110a6fcc0a1013e1e743b087de9a932a0c3818daf1c5a1b7c4b1888112de38946a486d90142027c04d8065137a21243f08a7f0f021bfc26484d314ce183c30d851514d6293c26284870196122452b8df90fd538b63a78e2d150d38ce1d58a629b730fac1994daf9506371c3818a831b5e1b7c3a78a870e2a) (ReplayFast.packedGroup 6 0x1bae3c186fe8bc31a1453b8e61150e046443d8a8b0cbe028404d85f90a36146424b84bd099229ec53f87f1132626544cb888110ee21e44b7896512b61bfc36e87b90d550cfe1be868514ee3984543811910f62a2c32f87f1132e21e44ad8e4f14ce17e432f868514ee3984543811910f62a2c1be87f1132e21e44ad8e4f14ce265443b896511d2264c440896f14b6169c4758a4f14c61aac35788470b06161c0e381c510d613242f584fb0b9e02f44458713078210242f0833f0dd5222e53f8a031372027c04e809114f61c7c1d3870514ae09046cd807b04162fc2435ca5b140626e4050809b0122144c24b84bd14f61b743ac87b900be29fc445870110d6090460c48eb8cbe1a1453b8e61150e0464032868f10f62a2c1be87f1132e21e44ad8e4f14ce265443b8965132622044788a5b0b4e028404f809d0136020450389bd11d6317c28980e70206125c25e84b1003229ec29b8df315061b543f581f506be1d2420a881b10423932475ca8b06fa1fc44ca887711d2264c44088f114b6027c04e809b0bd6054453f80bd01b6295c19a83eb11d61c4c5298e710476211c23a8ba9882a0d72475c71f0766298a43dc5a70102281c03089bd108217ec402880110f6294c1dc871b0e220ebc1d188eb0be2352c27385cf002a037a475c07d140e01944de8113002a02a426185ce90f721042fd8801100a0df4543868514ee169c03089bd14fe21ec53d870f1752299c2c48a63073e0edc52d8a4f047601044758881123e39da475ce7514fd21ee53f8255108220044028a870db21c8443d88eb14ae082471c883919cb298c1be8841073e113c52d882304761d3473a8ce51cd538e652b837d1082027c04e883514c636e423a48eb90822ea2473c74d104521ee420887b1752295a43dc8eb10f625a4473888112de2104050809b041239ac370874d0e9e125c54185131c7213246e84e7789f213dc24b84c90b9e17c405480de9cdf02f47374e7591e225bc1ae8701082a349e3c088389753349453146eb940e26f43f58c3d0d9e1bac00c80d506a1178673081190b4e281c4de8ba90d9a1fac190831f0bc20064242848b0de61be462f82210e492ea634785a7010201f403280610a761784693817907fe39d441988228bc3169c50389bd0fce0c8418f8019096e1be424a85e11751349e50389bd0fd630f43678d269ceb01fc031831d07c230f41524e7382123342738c3bd01b60f0a737c4970b9d39b671d87ea9cd7082436f4e6992ea21ec47a835c9ccf123c2734e65847608241ae86df19ca23c2730c68f14e6210c6fc88131505319624b851282330194030811918ca1a14347865c98cb29ac32f8a8f18ca2a1c7128e610ec2028404f8e5b0fbe1e045318e0f135622044b189930fde2a2c38a87170e12208c5338a5314f610242538dcd14ad383e04f809d105a10544088e0e9cc718246874e618ec2028404f87e31cb721745314e4b8142027c3f0881b0fb9319603280611c961974318862f023216bc53b8a8f18ca296c72d8e5f1bad396e54781191c9629dc03280610cba16bc317863118ca296c32f8a6b1cb6299c7318a8b0fde264c440896f1356203454187b7151e197c050809b010201fc03289bd14fe1ecc3c487011cc220b437f822f098a204420a84c914be144c19185e306f5398e54787b70cbe028404d808100fe281c03289bd0c0a29fc3d98789101a2a0c72f8e61098a144c26485eb0dfe25cc43c89af105a204420a8a5f06461fac1ba837b0daa0e8c1264e6180fe018c00b86d30e961fac19182a29cb7393c4ac8877126e396c6eb4e5f80fe018c3b386cd0e921fac19183250545396e40885bd14be129c1918c8d14f5319654787b714d6197c040807f101a2a0c6328a8b1cb6299c727895910ee24dc2de84a714f61d9c36687b30e81396e547881114be20345418a6b14fe1e2472d4e538142026c03289bd0a26146424b8e530e1e25bc53d84c511022ec44b18e5d8e9a1b7272dca7f0c0a028404d8e5d0a26146424b8e531cb616f272eca07137a13242f584e1180a1fac5f280bb017a16fc37f8e5b98a224d2632c7ef1cb217445018091132626544cb888110ee21e44b789ab126e256c2de86ab0b0629fc3c4882d0e021bfc16c841d08fa1364632807a9cb3393c696cd2d0fdd395e30288069cab032c19b4e538e36294c728c23b0e01393e2c486aa9c972a3c08c867f101e29ca721c7011c6b26bc6dac99912e532f66958a5a996f08241998c9b1899318e3b087b4987f027404d887d82120e740ab4869813e02741be8c5b14c51aee0848156868f027c04e8c628233020403e8119196d0d0e0bf86ae823301f404086bb0d3a18bc5358a6f14ee36d41a3865f140e26f408c87e710fa2a2c3108cbd10d20c6c1908019023630fc3f9809f013a026c1be814f14c60d0c423847890d32a2c3f3865f140e26f452b886914b60c9c00c8c3f0fe6298c1be88471bd921a652b811d15161f9c32f8a07137a0e0c3f98c3f180a21a261fc993132a220443b8941126e30fc2ea48699516295c1c183550cbe01fc0318a5f05461fcc4c98869110225bc40a8a830e961e0453f8daf847e1c0265ec6bb1b6a188408e8a6b151629bc53b865f03c20c7c1928a5714b60e0c3f9886994b6295c50189b90122264c4ca8997110221dc43c8941126e256c2eb85d50b7a)) (q (ReplayFast.packedGroup 6 0xd1e7228a6f0b5e04641a385f50992331c5478349150e29fc6498ebd1d19324e1a48e5b150d0d1e5378cc706922a1c0848a4f1bca132472d8a7f151e3af41a38c929bcb29bc6638e251c8a16bc08c810f00fa26f45038be51dc5331e1a48a871c8a16bc08c884314fe298c41b8781107610bc52d8ded0fea266c4c9898d135a25d447886ff1d9213246f2458b937a281c00c8c8118790d9600a80b11c450d2672286471d06391475c87b70b5e046403f807d010201941b287ef132a26a44b28ed106922a0c4068a8f0b1639e422188470f5e20da2c5c9bd140e162a1a4ced11d72391474183650fde264c4d688f1133626344ba87e70b5e046403f807d137a281c5f28349089a112c0b983f90c7a1cfc1f343498daa281c03f825314fe1b4c4de8be50fce296c3f68e450b5e046404f809b00fa020477285f50992139c38286ff0c0e13fc11d878114a620dc1438283108e0efc1a48cc708853b964de8a0717ca1f9c52d8e45023201fc03e80e701623b2431e84430e721cfc41b881f07cd3b4672283650b5e04647688d5d151d3b463f389bd140e20444068a5f15062f940b9863d1cff1cfc1f44e498fce391403f8063137a281c20a8e49151e106452f8a6307f20f8c1f0817303ee2f941524e49882a3572435c41514b6027c04e841914be298c1fc846f027e3b421b2ce450b5e21ac3f581191c8a16bc2fa80e71d06296c75c809f013a01f45038d99027e1fbc4ca8993135226b44b288f106ca0c7452b838306be10545318e3d87f211ba6aec1191cfd0d9652d85af0bea039c0598a0700fa366409f8e49002e027c04d8a5f1af60cb429a8d5d14f638f41af8365070e08bc529822104fd39264de8a07180a006452f831f14ae0e0c1af8e3d8832392471e8a8e9dc301f40308925816e05d2435c4c91d0639143208a7714d63ae42d7811900fa018453f87ef1336263449289750fd63b8400a848b09c218f453381750b1213cc2538a7b10d61d9c71c4ee194fe13243f68a070102139c30384ff14b6027c04d87050dfe08bc11d87810f12294c5478287050620dc423833d077d3a0e7228eb90b5e04643f78995133626a44c6896512ea3a0c7728ee10b5e122c31e8edf0fd53b9608c8e450b5e3ae43f78995135225944cd898d12ea3a0c7728a830fd6374e1918dd29dcb16bc03e89bd140e3b8e76e87ea9dc332043f54e83937a281c74185f5021e2f942c5cd5d0b153a0e53f84c90dfe1e247418a8e990326f45038c809dbf01f40308323064e05d276ec5af0bea043c19183251af614d400c4edb8b5e1faa76cc31b0fd53b5e19187ea9dab1d343c087429d970ecc2374eb99d962a3c08c8e450b5e1fbc4cd898d12ea3ae42f64ed3982a0562768c07d140e3b3e0898d991d9b02c41f14ecb823239142d787ef132626b447885ef01ce3b2c0848a5b14c63b26423883b1bda3b22765c0e7149e3a0c52d838914c6211c41d8ec9882a0d7a763cbe50fd53b1661689469d87028404d8a070102146428d84b109d53b062738015002e123c75fc32d0fd53af6050809f0f021e4c3ef8761150538ce1ff844299cb20ec53f8801100a29ec75e871b14a638cc6728a569d7b1c841da8a6298c7028404f807f0102392c63187e29c27027c04e8e129d73132475c4ebb81ce05445274eb99a7a29fa75bc6e90fd53ad63e28eb3931a262a758c58909e538b618e87ea9b4b301415143cd80c6018404088411046201441d844f1c5a104c1e783cd1b4a1d2274cc07f01023a6274fc07f01023a7a757c7ef1d5b35442de4eab8cc23872754cc190ba93a9e19087ea9d4b1dc4050809f10aa1c243f14ea38b4e17b2750c40914c5328e49e8ca306693a7e36687ae997f32fc2de4e9d8e520d7a74bc3811d2d3a6e04f809d0756316a74cc7670f5d16e600980170b713a5e07880cb0b7e0d7c74acbd912693a4e1f588229abb35745414e9186be30cc1ae489b913601ea747c4d30bb13a3664887ee868f0e241c78a6314b60d1c52b4ded86fa37b4434c86914ad3a2e073814e9c8b39145394e8989a63a1e2ea8947131a25d437f4e858ee2388273ec35f14b53916722880f151d34c669886ae9c8b39f47224e8394c63a064238d769c93027c04e84151c9139f608c8e7d1cff38f441d4e7d8852298a73dc6b512bf25844af4e79802a05cc711458b8b1629ea73bc51314cd35766ae8e618e9e1b7a6f3c63502e6379c3f54e5f89621c72726c0e706bd38e63f4853517ce0f7c31e4de7810201fc50389bd17ca1eba6d5c0e70bb533d667a89469b37213404f809d085e0e7c23b4c45887220e260ccc1712ad2fc620a8e6891d71c64529433f84760d8208cc33f0232020403e86470ca21a72445c9ad1309220618e83e290f70fac237487781b6056219fc33f10ed21e61d2815690ef0464040807d0c8e1944350433f9cc22a1c3428a770232197c04f809d10f62a2c72c8a67067e222c52d88eb149e0e24531884708f211dc1f58409082a295c3f98993132a265c440887710f223c4474895b0d5e311419a48eb823217e4050809d0136055c0ac85eb0b9a144a445ca630bc3027c04e88471b550cfe08c865f0d0a29dc7308a870d1e21ec5458e5914ce17e42d380a101360df42f0833f0fe2264c440896f1bce222c28984bd0e3d222e543808100ca1324270853714fe1c7c72f886b9506) (ReplayFast.packedGroup 6 0xb8c3ef874d0ec239dc73ecb8510262daa73bce691bfa0dfc5764e69957e399e4098ac69cb7154c2cf4e538862102c2068451011e26dc68d80731c97154c3ef4e498ba20d1a712c08f177a3892718c4411c4b1a6441d4e13902a2d826fec209197a39aa6fcca47011d37b676085f49bcb20545844dd3902a2c4a6cdc81316f534864098b7299ef268444b4ce590262cfa65ecc9b06653206269893693bf121429c49378dfe277c36e48af804e064c68d4703902a2c421e6ca7f068e39143238a6b0ba201943208a77151629ec08c8a03012226e41e68621023a1c0c3f78eaf132a266c4c984a1135226344d6893712ea25042df86ff18d21c142ec85d505b630cc052866d10d301ec07d889d130622ba381c06515162f4c2648a631c8a191c03283470ba2190408c8a8b14ee0f3430e862114d6028404e809b0e062a3c33587ef1d5e175c4ca849701ce26a428a89370b7e02f40a7839d0766296c434871e8e0729ec54580a1013e027404d8847127a1fd44ca8993135226b44b2893711d223c42df87030b7a02f424b85150e3e0ecc23b814f0bc210540738e7c8e07211c6fc87030dbe1d3471083eb08120ccc52b493d908e37b249cc5e114b5162e2de8ca90dc10f3653d8a6b079a2a3c2e88a030142026c048807d00c2281c4dc80810fde3abc4cd8993092e129c250898d135a379c53389751282144c63487050bb213ac11780e7186600542da848b14b618f4640817508720dea1e6c66b0fde3abc4c98497135a379c67b40658b162a1c53f83cd14f624e41a38e450c8e29ac3208a77023201fc4de808100ca24f452b8ce5151e1ecc33587891c363a1c53384c91bce20342628a831762394c40d8cbc99cb2104672493d94f629ac04e809b00fa01844de8065127a2a3c420883b1bca34846f386ff12e225d44d4898d126e251c2df85d9017a032c75d4d21898a368400a84890b6a18f43f583db02e924f6050809b0cd61e2470d8a671d0e13246f38519092e1c6c2de8a53127a34846fe4c539d8a17521e6c9390b160d1c722864114ee29fc2e880a10136281c0408dd314ce134c1e68a8f18a619ac75443cd9272162c08c807f01022f5c3d78e9f1d320f3249cc58b150e0d1c722864714d6190453b8a7f023224e4420883b1bca10545318e9b1b36295c52d8e97149e186c1db8a67100616242698e0914f61c44529823b06fe383e73487069c13129c6e1c4f31a9332842de4c638eb21b7a49cc93910b2298a49cca7f0b162a1c54787891c8a190453b83470cd6191c5358a631d36383c52b89af135626644d6893912ae370c6298a66981b047c2df458b868e3a9442a8a7b181a37e46a4858a981b39143238a6b1d4a29ec42a83470c8229dc53f8a8f18c619ac38a8e1b14cd162e5418e450c8e29ac7528a7b068e29fc2c5871514ce129c6068e309bef08bc3824de78142026c26484d31ced37963c08789106e2a3a6e9c70f0a36146425984ea9b8f18cc3f54da586460dea6aec9bd140e3822663c9991271314e5438a8f0e5b19ac727458b900221046e344939332259a1a3ca07137a01f408c8e4514de0d1c54585af09261fac62985f50e5a18246cc8edd1ba62a0a249ca6f02320d1c5458e450b5e314c2fa872d0c12293c3238a6b00fa01844de8a07010201943f38d5d06ca162c08980e10d9e124c53d8cc71af5357608c8e4514de16bc1a38a8b18a617d43f380e70e5a18145338609149e191c53589bd140e2f94366810f015229ec52d8df71c92369c62681fb1aba295c065838106be3a542e14d5d9d420d422c5c5af0bea1f9c3048a4f14d601f403089bd140e020403283650a72044c0708d7b0b1629ec663cdf70e061b844b4898d1276170c0658a5707320ffc1a64c5394de0d1c545872d0c0a281c0408e671c8a29bc2d7811900fe26f450380810fd6314c31e8ee107b60f7c6028d5d1c4a1d2c5f387610f65314e537834715161cb43028a070102122c273472d868e2a2c7228a6f0b5e046403f807d137a281c04080650bde17b46298841107620dc402872d06d6110c6d287eb07b6331c6024da580fe0d1c5458c53108239145378119107616bc2f7880506d601f40328081140e20dc39684430bda20043f3848f09ce1c546f387af0e7218f2629c9bd140e29bc08c8e450b5e17bc629810f0bda32043f58be51c49320676f8c81198f122c31e4c538232391453785af068e2a2c3238a6b0bde17b42648a6314b601f4503808100ca216474d880514ae0edc1da8a4f0226366452980cb06ca1fac3668a7b14fe0824629472d86d60edc22781131b32208c1b2872d0fd5324e426880498b71cfc31e49239332248a475c4151c9921ae3c98e5090d32a3c722864114ee191c535886b0fe6265c4cc89af133626344ba8995135224dc53f8a03012226e442e8e131d7a21a441686710cde1bfc38085bf0b7a11f40528bb890d7027c04e88ea868f29bc1a3886a91d70df41c18a6314ae217462d486b86922a1c6638a8f1c8a296c2d7811911d617b42fa80e710d6396c434c7ef132626b4478835f070621a247cc90911f123ae7228cc706922a1c2d78a8f11d61e0453f84c91d1923ae53f84c91c8a392c3f7899b131a25d4475881b1d7a1bfa475ca7f099201fc03189bd140e02044068a8319261b4c38284e7047623aa649c7eb0e821d0c29a81f51b49)))) (q (q (ReplayFast.packedGroup 6 0xe6c6f18b4e9c7f38fc4c94ee98966145a6f1c3231bc60dca773c4bb0de52fee1f483e103122fea770c3f308dd39b603d8cf7110502e605c8e6c97fb1e0420a8a2714d627747708b57105a203c5a48bfd144e29ac4ee8c1b0c820a645a58be70cd630145a383e70b5e05cc7634ee587062c7c2118af09dc310f45f94edf85f601ec67b88de9da31364764c8df122f268448b4ebb84762d3a74fc789169d3a5e037806d0efd111e0dc81bd188d11162238089088939f626987ef1c6e176a72dc437188138ce32d865900e5363632a8d8c84eb09dc13a851a9c1f01bc03884129a3f21244004ce58fe2323c3824cc1869e0d2c0c980e098df10b408283749887310c5dec02b0ded25a62aa859e854f25a467282a7007200ec0418085142631645de8c6f1c421d847684c6f881238ca5dec2a712d2284c4248839177a1f247108409143d2ef642488390f020a9c51d8039007625a45098c59142e3aec4ab8a0f0f3a28fc11d870112e226a44b28e491dbe20ec3428e5b010a33944018801075617ec7078a270e9a1dc468f8a3692af1c5c71542a79dbe39244248cc11dbe212475d8e49054e1e9417188370d0a3a5c38b82a705c61e944248e49106e1a1476f8ebb1d2e396c3ef874d177a33944b48c6f12ae27c45708b3d1a3610446ce8c2b169d255e4248e491d763b7c67282a70f4a0b8c21f88370d0a396c3ef876112ae39a657e881315e9255e4248e491d763b7c6728bbd054e1e9417188370d0a3a5c6378e5b0fbe1d847348b1512ae2ad2734c8491c923aec76f8ce5177a0a9c3d282e3106e1a1474b8c6f1cb61f7c3b08e6912ae39d640b8b6e9cd31d847344957854e10c4424895706fa0e1440286091531255e11d82a705c61e944248e49106e1a1476f8ebb1d2e396c3ef874d0cbe10fc044841519ca25a41ae8e7511ea26b44c6896312ae25d43828d1f10423a7c4ee8e7c9d3f17ec7644e7d8e9a346c0cb84c91d7636740ca8ad716662d2c73b86e303f60d4c1a887ff07621fa46cc85f09cef13bc3554d1f90261b7466bc4a7166d31be3848b6b11ab205c58842a79c923b7c5de88491d76023c34c8433088206bc0dc8cd71cb631bc2d884e70be6182468f82a70e122c9a153c84912d239dc12887e90fca3b7c724808f0d32339c75d880306fa0eec70787710ef227b457c8b8316762a9456182a7175a08ec02081f91cea07ec46a4e778fca1c5c40183af13922b7c5d687711ca7085437a4d1f9dbe392404786991092339c5de89691a3e1c5c40183af1bdb2b8c40a8ad09a3f3b7c724808f0d3206e44248ebb18de16c427385f30c12311c0d78cd7088210cc5de8b1f1c92212475d8ce51dbe023c34c883719ce09443f487e51cb637b43e48e21032e19740358071175a0a9c68f81f89bdb212440183bb1bda383e71087e3081e0c426f6c8210eee19740ca83511a3f07ec2c584a7167e20545834c6f90921a6441b87810372311c67384410866392476f8bbd082a339475d8ded0bde17d430484c91a96139c24787eb1a3e38841a0833b1d42200c38b8b271c1e39a454c8b1d163e129c0208c6e9c1f2d3c59e8aa7158a129c02085bd194213d268fc7810e9a1dc43e4880306fa0ebc7078e691ca6361c5a78b3d1a3e2a9a729caf115de2a5468fc4a700821b7468f84f49c1f2be45c18ac31b0f08ec7074ce59dbe392442485d10d1e16bc41d883719ce361c3d2808f036a06e431e85f50c963a7a4b4cedf10923aec72485d1065e25a434785af107620dc6c38bbd0f4a023c22081b91bd925a619788491d7633944b48e53001e00444db8a370e121dc440188011c4217ec30081971b1639dc200865d1d42154c11282710fc5394e76f8e491092330467289691dbe212475d8e49177a39dc71087711cf934be01d8d2e99cb3b7c72488490ec21e7471088391ca60f3c5de87470022364a4b4cedf1092392467285fb1d9225a41fc8ee3143e3892672cedf10923aec7248ce50e9a38847708e7699cb3b7c4248e4919ca3b867708ee38f4a10ec41c4ee19da23892672c8491d76339276fc697187533966728edd961236a640b8b4899cb36a42538ce5166d3b465178813147d25a64248ebb1cee38843b887610e9a392440087170f9220dc41c868f0d2e1a647648969011e288c5078a371d72289a4b4c43112d22c9a764c5a71b3a3b06013802b0b9d25a673482090dbe25a44c6893b163e308458e4ebd961230845834ebb8c0a344a73bce530f4a1e8c3ce8e491092174473b868f0b5e192c41d8d87011e06d40dc863d0bea3a7e24585389cef065c4248e491ca61e8c3d28e7700e2102c50f808f0d3220ec0d781b919ae311c32e4e779042065c73b8e530f4a1e8c1978e4908263a7c34c808f001e26dc5118a0f044a32ec6cf8557144e3a8451b8eb984123aa6253858a9d431c2437d4e9f909239243d187a507d620ec740844f08662014401808f0bf61c245118a17141e289c51b837f196d39de4248e491ca61e8c1978717100620041da86050c02396c4108e769d33204c5c24e95994616f273bc7e3032e0b0c2094e539c92212441b88390d0a1a5c34c8e531cee200c40086090c0a3a541d1844305c63a5e3ed87e10eee167a74ac32f1d2a0eea73bc8491c9220e441b86970d32394c342868f0e121c5438b8e5b1cee3a5621f8e83943e023a73bc3eb0886) (q (ReplayFast.packedGroup 6 0x25d469d8af1108e2d5c3358d670f1234e41ad882c9e6f012454e4f3387f23cca79ac0f115393cce7998d3b15e204e423781c110b22d543f7899d12c222dc7948287108e2d5c781822f0fde266c4c689751a722d3a799cd3b15e204e438d8b550fde266c4c689750e322d4c5a78a6913b628944238b571a7a34e426b84d51866359a794c03f00922a74078838902593c8e4238f2316ad3b1e0548ec69e4f186c4034f2381ce04e442c8d669dd3359c72bc84716ad359e42f8bf796aa2d2c33587379c7e1fba09cc139169d119e117836082732d1c69d8af1144e29ac09c84670e263bb472b8ad716aa0e0c39b8bf716ae1fc44cd898d13160fe423882f5061e2d4c3c48f2897ef20e441d8f270d2e012471283031acd1cde53589dd0e6e0c244238f2316ad1cde3898eed15ae34ec5788e5716aa0e0c3f88995135223a45fb884716ae289c53589dd07f2217c774846f0fce1fa46028f090966138424a83e50de61cdc798c80d16a13cbe38089058f161e34210c07b120a10825fbc607009205540ab80bd08da0cdc0fd828888cf2d1c5138a6b08ce2fdc7928b551e4e2d5c7958f2d96a60c3c77b4f2b953a34ec57883890f121fc44cd898d13160fe423882f51e53239c3e14f27907220ec2bd86990d0a3894181847108ee0fdc0ec4f258e3618144044bf788ce04e45a3885916aa2fdc4238b571e4a3c0a5e5c58d179601ea792cd3b15e22a741c487f1133626344ba89951352259453589dd1a7208bc7928b4d14d6277414081fb0dbe1d3c5a883f910be3ba4237831d06523c241158f1f85320f925fbcb551a762bc454e83890fe2266c4c6897514d6277438c8b53108e2d5c3c48d391a7a08bc2648bf70bfe143c1fc8f1f1e4b0c24791cc1b1de52eb63f48bad1e430a841f04f1f84fe11bc7748f09063a0ca41f282bb04552fde38c8b5316aa2a7469d8af107121fc44cd898d13162d345138a6b13ba0fe442f8bf71dd20f8417a87c30e9e2d441508bad0be13c762bd808e9dd30f8c784846e97ef1fa460287d389c217c2233cb4d02722d1c303804902ae07343e986070092055c69d8af1144e11b4233874516aa2fdc38c8287051208bc0f3825303f60b9c774838315ae3c5618e83e09dd31fc46728995099226a428b8965092e1b825fbc9dd0c0e01240aa8157031a119c3a28b5508da073469d8af114d2276c5358b53108e2d5c47187f107062b5c18e8bc501a20f840bb88a10576306a471c78909da09544ca899b1e1a26a44c687570eb225944c589751a7234f41178241099209fc0fd86e1092e11f42558513122215fc4c887c511c60bea3a2c71b100d04e669d8af1168e289c53589dd01ce1d143898eed15ae395c5aa813907061fc44c989ad11e20d841178bf71e293b3e1f58ecd83f60cca5fbc713020e181c0248103050e0a141818215011e00642718ee882731c4c72b8b5502722d5c69d8af11dda2b5c0738bf7153a0e043f889951336264c4ce89a9131a26b44b088e9131623c445b8361045e3b3c7668b53061e0a1c237803f038204b2766ca2713ba1e24766896f08de044c17a81b30f860f8c3a687e71e352fde7768ad70e26181c024880716aa0e0c3f88995132626a44d688e911e20d841178287050a11b40fd8bf702b104e63898a2714d6211c41c883b0d321a1434b8e2506060bbc2388477050e0fdc09c81d89e37301425986f29d9f0fac2328ece9ddb088445047459a76289c3a28eed1e2b0fe4239896f035a044a776c745168e041c3e9c0490c0e289c53589dd07f211c4239830306120744047807309c6163c28984af1b111d1678a87450fa53b3e19981fb05013b360d684671d9d1f4e5ab83f91a761f4c4b7c32b1d991f4e513811303663c6c1f24745969a3c545ab8d3b168e289c4ee86070092040c7768b53061e1c64144828703f608bc0f3801904a6138417382ef0a2e146424b8da109121f4c370874512c62d444d6879312de1c0278dca6b13ba20344078b5116923c5e14c8c1a9ddb3c545ab8b471dda2d5408180490c0e041c5a68d3b1e2e2bc278cc4e10bd93c5e3c48a2714d62774406880f16a22d245f285af0fd60c746028ad709c20e0c2f687f10d1a3c34047874d053e2f9a78acb47144e29ac4238bf3907220ec34c868f17e62d24789c81316a13c364ca899b135226344b2898b12ea1b7c3e1870103f63c32788c68f107d3c3e3808f0d85ea3c2e117827e9ddb2d1c38d86051dd93c260d5818503b13c1e02481d50c2e055a782cbd10e093c0e42e8b529e03217c5a54eff91422b5a77ec57f0a253bee3e181fb05ea09fa77cc711100534ee1cd8d3b16aa2164401839b06460dcc1358ef787f211c277ac7c11117222c4b74ef3901e2d22778c26b08ed3bb642c88089d8f0fcc1fb80e29a7734ec5a387ef133626344ba839b06460dcc1178b4f19f204445138a6b0492023c7768b570e02289c4ee839b06460dcc1238cf9021e2eb45a787931d8e2d42777c53109293bb634b8eec9bc720e441d857b0376023a69dcd3b16ae0e6c1918373169e08bc67c80e70fde266c4c9898d135a25d44a08de31ddb37ec41f4de38cbe175a69dc39b06460dcc5a7822f0fde266c4c689751bc634ec5994de3873633e46f18781169e1e245a9830f01ce1c647778eed16953bbe432859d0fc13bb64c989ad12823bae33585d69bc7) (ReplayFast.packedGroup 6 0x23c6416880f0cbe19ac5a48b4709c6238e2d785ec8a07217c5a58b4f018e10a45ab878910b22d5422c8a2714d61094213808f082a2774281850f0fde203c786899716921d343a7899916a226bc60d8533105a0a643358749168e2f940b98ce88a072d3c063842916ae1e2442c8b5508b211742118af1082a29a44ed8ee915ae0e0c3f889971326238c4cc89ad0a0626bc478882d06be197c33580e70be62d1a774cb4f10b22d54063845908ba108c578842916ae29a44ed88a104f2238c3f74d6f876a200a69dc04902b125f64d4897c97e706142394bc5896612523b1c18b07c511a60db83e2818f11a453589dd018e2d4c18783f908ea119e6b7882283971d8c3b28072818f072c5aa80c7166634ec1d98a9d074e2b5c6de899b131a262c233846914d627745f983f9178a2d2c4068b510cae3a7e5e388229c4b0a641f04d3b9a762d2c53589dd1c4a0c246c64e2588d23bda69dc4691a763cb267bccf700f534ee0e58b55018e2ccc3f7899b131a262c234858917e61f1417a8ef697e73a7c23348b7857e0a92233cb5708d2072c5aa80c71666119c1d983a7153a2b5c6de899b1a4e26344ba8bf31696395c45b4bf383962d540638b3316ae119c1d98a9d074e2b5c6de899b131a25d44c584691a4e289c5358bc516a62fcc45bc8b7168d2fce41d8ee30d2e38925e2c58911d32fdc3e0446788d234ec57881cb16aa031c5e28ad707061fc44ca8993135226b447488f117e62d2c72b8b4708ce0c2453589dd1b193b362ab86f888cf289c53589dd08e211dc1f581d506662a7402681fb01e2119c13f4e578d0a20ea5f9c1cb16aa11a40638b3307f22fca602c57f0d652fce238847305ea0c3c0e08bf316a52f160e58b5508d2031c5998a2714d60fcc5e2847108e606ac17a830f060607045a9808f17e62d2c344883a97e716243f7899b132e26344cc898b12b61f1435987810cbe20f2234c4691e050b7616e82db06b911a672b81cb018e2ccc5f983b3153a0e9c56b846308d2217c5aa8dbd133626344c58a6b13ba2d2c2c48e9f101e1f045a4874d180a2d3460d821f059a0a647984d679d9a1bea5f9c1cb16aa031c599884716ae0fe442f8b4b0b121fbc4cd8997131a26644c5895b1d3e1f1417a846f03821ad2449c05f12a6224a5d6c6750ba922de64c8b4e912f262c4c6895c8bff06c423b41cb93ba29ac1da885903951086078838106c21ca42ed41cb87f2208c2388473058a156c0c8807282733a7c5a940c79a762bc412a8a6913b62894276813906fa0ed41d983a716aa2a7456b8ee908422d5c2ff80f10fea264c4ce89ad12c223c445b835f0836107471f866b0cf201ec44e8897130626844628883008e04ac09680c7039517fe5a782551a762bc409c837d076a2d541d983a715ae3ba42ff8b5309da2a74210896596ae203c5a48a6b13ba36022ffcb4717e6095469d8af109da04e41be83b516aa0ecc54e83a715ae3ba42108b570fe2266c4c6897507f225942ff8bac92cb2a742108b571696203c5a487f1132a26a44cd898d12ea262c4b28a6b13ba359c6c28b4c9acf29a45128c051acd2eb637f84c9144e2774406880f16a22d245d6867f0bd92fce12a8d3b15e213b409c837d076a2d541d98a9d074e2b5c774842116ae2d3c3c087930f122d445a9830f0e321d843ed4421878e29a44ed8a25104a349c5f980f10fea266c4c9899d131a26b44b0897511e222dc1b0835f05b22d3c6d786ff09ae1354783819f08413c1e0968129008e02fc442886d90da0012489c95312252fce5138a6b17e62d1a774cd3b15e204e41da83b3153a3ba47838b4d0e26211c5ab8b47169a289c4ee880f169216bc79886cd0ece3c6c6464cf199e21fc2783c139076a34ec57883b3153a3ba47834bed85f6017c5f688e09e0f3c1c78148d791ae0f82488c99112213c1e09c837d076a2d5469d8af1074e2b5c3f8899b131a25d44c589951352259423184ed04aa29a4512884716ae3a7c42f8b4b180a2d3c6b3cd390482359c69e4c05901e2d245138a6b13ba1d343a78b511e2e0f845f38c049da30b4c168835c9d8f0a7c1f04d678dbe1b743e187c1041611f417d85831da1243e4d2890e97ef1d344a0c3f9104504e66b3813917ee3b1c17a830f06062d4c7838b4f16aa34ec5788a2714d625047958b57107220ec3458f1c9e0f359c6f14ec79a762bc409c8bf7153a03c46b3847108ee0fac1f981c115ae0e046f18b550fea26544c9899d135226b44b088e911e222dc19983611e5207ec7854de38e36200a5fbcd671a762bc409c8f2705ea0c3c1818b531012378c7838b4f12832d545a587ef132626b44a0899b131a25d44c58a6913b628947638b571a7234f426b84d518662fda763ca6913b6289441c883b0f02197c3e287010dfe160c26a8c330bad378e6b38809009204e45138a6b13ba039c6f18b5717ee185c0ea81591d8e11ca404c71b0c362022793c0491ace34ec5788139078e29a4512847107d60fcc56b8f2716aa0e0c3f789951336264c4d4898d135a23a44ba88f1066607ec144827f0e3208bc5a78b5306c234e41ae80f91e5d3c9e38d8f269e7302ac0c380e29e6707a41154f238092053a0f8c1f103de0f826b3cd3b15e204e442c8d67153a3ba60788ee89acf04e47918f3310b20c3c5a98f0716962d543f78b4f132e26644d7899b131a))) (q (q (ReplayFast.packedGroup 6 0x38345814f078af61a84781c0890f653c0604486a29dff00a4013834e8d3f1b5418f87ea8d371a7c045869a9def021c04186a29ddb1f343e787409dbf16ac36987ea9b2b06ec08a47298bae1ca41b04d038376046a619c31f0fd607b41a54a4b869a0d4c18f8226809f026c0274a47800e00241964a43954203c457a4a3f832a173a51dc10f06e928ae0098321145528de014802706a528ce3a186f9141f07a45074a2f95260e945674a2b81aa289e1a7834d058e089a511caef064a0c9c4c84a1f8a6a125250dc60f142f1c3c4034a138e820afc3a54a0f85760892358c6b1112f225c3e34a0b90be36524cbc84b132d00664fc8018940b278450249b393ba26ca4d6c9d5135926a64e689a8934f27a44d349a593fa26924d1ca01134526864fa89a0932327644c849839392260a4b0c9c112c1254e4f88952929f27b44a74949938a2522496c9d11259242e4f2890a940f108c681408f937a023a484c9bd1211241e4dd8906806f009401b402d936a00b246ec01b11b926de0148ede931b0b7c4c6404f804a013a025c02500950136012804c808b024c02240438126010a023c093008d01160178044808700bc0214047805e011a047c9b7011d0046008808e801f003c047400d801a023a00cca430031281651580189367289c00c49ad943e00624d4ca170031269e5198018934b291c00c49a3949600624d0ca3f0031264651180189307284c00c4961941600624a9ca3b0031253e51b80189293283c00c492d94360062485ca2f003124265038018920f281400c4085810a0062041c083003100f601e8018807700ec00c4037806e0062016c02d003123764d98018810f021c00c40398072006202fc90700bd001648380049163241c4584889920e222245ec907117901ee4a9807a9123260c4484873930621ca438c99110e1233e4c888ce915b264445648879322221a40cc9a5103123364d2892c9197269446648c993422372454c9a1115107964d481e4918f26a44a74895935a225244ec9091139029e48480a69173242445c448192c21202452c961129120664d18818913f269c40c4481921612020f2c8c903c9227646581e4912b231c0f240a7914a029a03dc89f00f5224644e807a80bf225402f488f911e017a439c89100bd0016439800490e321c400249058f1224125dcc0311865119e0198bb88173027423340b7816e02e21b2c5b706c939e62db8e789b2300f46c84d8190ba3602774c783193120261dc88089cb700f472d4ee58e2235ba637c39d18dd33ee18e8cfa81fb00c407e41c9812a072217dc09705f50836010820c841f008410740fb806203ea121c0330485136601a84d889bb00d426e44db806a136a256c023095912ae01184aa808b00740224043803a010a2c6c0990b19011e00e8046819f007c0674edf85763cca74dc859128136861d588a0931b027c4c64d99874e3bb26c5c8591d3525a605089689a9700f46a54d898056362a69ac02b1b11310601c8d9889d700f427544e9807a13a2273c03d09cd013e01b804e8b4b02842d2459f8142167a2d1c0a10b45168605085a081bf009c06f40e1804e0382071c02701c50c4e04f83128623027c1884317813e0c5a18cc09f0631075e04e81d683bb02740ee404b806e012a0efc09d03bd013601b804c83b302740ec4bfd807a3102089c0390225045601c8114822f00e408b42518076094208dc0390235130601584c081cb009c0724315813e0c52116c0290459076e04e81da849f00ec12742538076094a126c03b0499131601584c4898700ac26144c78056131a115c0290455089e0148226845300a41144225805208925fbc09d1e112f960138f3893bf152c4ef49ab805636824ccc711100d265e3008804931b0ae418a444f90ba113a4c5c04902ad259629987488a07163c289444f87f2119c23c40c7889e140c063842912c926163b0882292e714cc3a0496783a211e2474c57b0ada1f82361c7db0ade1f8a227c0c708522d5c2818a6b13ba1b0c227880f1692203469a8b508d872d3c5a986c316aa031c2148b570f12140c1fc88e9169a2fdc41189731332259c4cb86df0fe207ec7728efe92e729ac4ee89890f86203417a8b5108f206445e348e9818e10a45ab8a2714d61094213898b011d1b0e28183b50d86378c59946c38a060ed40638a6b13ba23a45a583f9128220146c686c3058a11e2474cbf708522d5c3c4842315e2289c5358425084e023c2ae841514d2276c51289dd0b1223a44cc89731a7234f426984cd168e1f044c289ad135620b4406898d0ce22d445f280a3177126362148b57144e29ac2128427011e20344078b5116920fe42998ce917fa2632474c98911d126361ee874a8a07031c2148b57144e29ac2128427011e140c5a6898b94d62774406880f16a22d2436687670a663c5c3a4450390ba140a4bac0490a31140e5a7885916aa031c2118af108522d5c5138a6b084a109c047855d082a09545348a2516a6140c5998f010f1216243f7899b132e26344cc898b12ea26bc3e287c11a7220b4158824111e319c476f4503969e031c2148b5716a61e2422c885916aa11742118af1144e29ac2128427011e105442f8b4b0a063ba44cc89af101a20b44788b51101e197c3358b49168e16bc30384e319d217d405881129dd325cc4cb8d390fe208bc1c48f37050d) (ReplayFast.packedGroup 6 0x24ca7d8c4a90eae3ec281bc38d165d407e22f8378981b25146638c0d0bad3f1625e86f29f5b08c47fd4f9b8b5e3de63038f9c918b08d43804895a06e1d0a3dfc4850a96130a118c8111fda08c442c8b3084c3411c279423190222b345468a4913fe2e047f68b9f071a415c5ab8f79132a266c4c9899d1f5a407c68e8d2319d6257c7e28b8b04123ecc19b83cb1662032c0628c4d0dbe1b8442e854709422e744478873110e21c44628045112a098411887bf1f36408635581a10d693f164088fed20c23f12766c6cd1d9a417a7e2c81120ae417432f86d917022b345cf8f7913262f644cd8eb3132a327c5ab901f1f5a0e345478a8d149227fc5008fed173a206c40a8f631b6616f45cc8c1b155e125c3668fb903f6283c66287430e920f243c09063112625fc3ae8fc50cda069c5b3835f20422c0a831c5870a8e1f0282ec8111fda4174830c85d1661417e36686f90dea1f343858bb1098141765c08acd173e2d5c7bc8993132a327c4ce895f1b662f6480f8fad071a219c5ce905d155e2a344ff8e4f0ea21abc3558b450382161c3038873118a07240cf835f16060e740848c1502a541765ce8b81159a2e7c5ab8f79132626744af8db3182e407c7d68a8d13fe2d9c3a885d6a0b7191c7a35059902a2e6282bc811102e41563238b74a0a7186c50b50518b122ae2827c6f50df21c3c260504d8b4e16a47a3504b9f3e29b2824c0970f893cfe04c8f3ea08f305c48f4fa393de3e8a822c15502ae06340ed44dd8082137243cc1090c1221e2821c5890f8913767db84f709321372820c327064a26b281fc81b0e8140f62b585a2a0771be481cca0f0e9140de50786f4a06b03342df4f598b6e0c9c3f547518d5e1aac0ce81c90b0e3d622c2c5850ea21f02819c32520631b543f544f5808213d2448c1c911222312817c1870156037a816c5890f821f1415882faa0572bb442e8afea04316bc0849020a053122c2b884e69bc31d9c37c43ef87de3782813c22f133640966168706a04716bc7ce50218bde17d424585710c0e139a80fc38d0fe630d47e04fad871a3eb27cdcf3f1f352f7e11d8bdea03b15242cf501b94ae0034008800f130540667cc8700a02f169c2e7501583220562809c2d304bd40460d2819f0259317662e8334a01f003c4a44caf801e269263fccaf1395115605285d6803f1c2463f401d803e007422a812aa01b28745128f671411402e3f88a88a01312f437d500782120552802c4f914c9400e0fe8be29f5b31747d65001818a0ce27ffc5af0c123e727fec5650ba93fee4088ae89ff32b943c48ae09b07360c4114ff799ee2ed465285bd095212846e780c310d93fd625384f49fe7129c75748ed91da32c46104ff18d9a1bd27f7c1ef05453fb67b18811102a2e645478a0116623fae3268bc71afd3fa624b8eae9fcf186c7e64fe5994616fa7f1c6091ee13f86192832713453f7e049809704c13f7616a82db04b53f663f98995193e3f627edccf71b9e12a42e14fd999ee226c6e7849d10e23f5e0628ca4893b12742de4f75939a27044ec861b1ee93f563c489f09fa72cb43c48b289fa327b43b3877113ea1e144fc4fcf876e0e7c54a4fcb90463f2c20588ed183632c40038009001627844e6839f100a182430289c11322032c7024fcd8e1e20027e5c82307d6102c03283351836032c7e4c9e11f5e27027e3caa516ba3ebe1db8fae9f8b1f0c3e082f71e7d3f0e36a82970e853f061f780cd06693efe3238b569f7b06c423a4fbb8022003401d4fb98d9a1dac37c4fb7808213e27dac7570b0e1f027d9c20919893ec610486e29f5f18244024fad871a3e427d5c12b117225e2653c0cb194e37027d4c2d119ed26063ad805f13013e9e7a787f09f4b17ec4004fa394fa28e46f84fa1841239be68e8d230dc239bc19b4f9f8b4e17f47cec1090bdd3e6e0e486b49f3308e411a8bb69f2f33dc4864f958dee1bcc16482249f2704241ba4f9187da08141994917922e24327c6cf8d1c653e3e5ca8589167d3e363be86cd10460b1c15e86f90e861d2425b85751b2532ce65985bc9f171b343b388230de6155c7c4c1970cb93e1e38486f49f0b106460e4f838e1e2cf27c0c3b710153dfe7238afe9efb15ac2cf4f7b8fce0dd27bcc38d0fe13dde4fe8a8b1eda2e5a7bac805073e0e9454c4f738c263dc61d2880482c305845f14f678c263d9a7b7c099012a1aca7b6c65b0cb22f1c7b5ccbb10453da65bb8b5d0cc22daa539ca7300220034007890a800b12b400289149d770dfc75d835c9ecf0edc4024f65874a200a7b1c8111ec3205c5ba4f5f864a09327aec54d0aae12527adc1c91eb321cc4624f57895216f27aac99b047633ba7a9cadb0cc22b627a8c8cd0a413d3e55b838d15a53d363f88f4b9e960e1c1c68ace9e972ac41c18ab29e9320444078b0c9e8f3d1c7a48b690cea2d6a7a4c6650cd62d627a3cb8116ce19845ba4f4585261d1a7a1c6970d3200427a0c56d0aee14625fdc2a117f53cfe2c385831be13cf606e840706993cee79d8ab307222a5279dc389070e2a4279cc1b702ed3cde0d881d89e6712fc37c4f2f85d60bbc0fc41cb8542072c3a14f2d83961d02795c08d0ae63ca63a58a1305453c9e2bb857309293c7604180870d393c6e01e80390be13c5e2bb84ea9e1b10645764bbd80522ef2785c589008213da784cacd1726)) (q (ReplayFast.packedGroup 6 0xee4402433b800e002400583d50c0a1c3c38d880513da252410490cd12da39ac3a688230676435e85d89d4a19b0df41ea90b913ba1744477833701963f244ea50c3998e16fa803c027004a401a78bcdcb13b1361e2698e0c8d7320ec50046b79022280219dc33b00d2019c191839f08250f561ea800b0012001c320890b0d6e264430a8d870056009400586b91e2e144a397c3230e5d361e86d880f14011cbe40b89d08d6f27841ea865113ba215c003800b0012190448586b70e5e27b46c3865f21c5361e35b89e107aa19444ee8857000e002c004864112161cbc4f689f1094e16f449a8c5109a6386c37f867521ad1cbe1be87e70056002c004806b000e00a482786f70e1e1c44384876713b2254c4a4801913ea134c3c18e870cbe19d4500883b082a0d9c6c389cc8d6f27841ea865113ba001c00580090c82242c42b87e700d600a440286150d6e276439789ed209e1d9c40989f48e5f438c33a90cd14010f561ea872f100a42ae42c89d492bb05640aa81ad03b51cbe1ea89e1215628044f490f1218627c44f4800b0012001c00c89dd0e5e38744c8861b12c2257486350c393ba1cbc3f388551006430c38a89ed21c62762878d0ab1402001c004800b21d943be3b0874087ab27848558a01000e002400583d521db191c859c80f12150f564f4872f0fce00ac0058009000e00a44ee83d510aa206c3fe87fb00321be44f690b313b243ae25390e99966393a859c02b004a01ac81ec517207a146a1eac9e913ba01ac033865d06fa1cbc3f3800b0012001c859896107aa1ffc5de89ed12ba439c4c1832d194e0e8c1048948a1cf0eac4ea495d80160024003831d0646260c60489cc87ab27a44ee872f0fd21f9c033802b004a002c004806b000e200486189ed21c6264438a801912a61e2474384c90a2615fc2d185690d56022c2b6895d1d6618f43e0817507aa239a871ce1b13e1430e005806b00521b64827870f218a2762859c3b713a942ae4f089e9000e0024005872f0fce019c013802521b642ac18e83231306273468190b32186277460489c1076e42bc0a887ff0c36254c5de89d91c3627b2861d0b306fa27848558323139a001c004800b108227a439787e91d82183c30989d912c203c4723894b11f20d7c20a88390f02430a859c9e121560c8c4e680070012002c86d8d03063a260c42089e90e5e20144a990b30c1e184c4ec896109a636dc1c080f1129623e41af841510721e0474350b386462734004800700160c744c18067004e009403589dd0cba302434986950c622704047814f0876076c41c83f905d60f92855c0070012002c42090ab10721e044f090db13d21cbc3f4806700d6254c85986950cba3b0430790e2a1cb08ec4a450e39d122762859d0db108242ac41c857b13a2023c3d490ad902a27d2855c9e1000e002400590db108227a43978069082a06f4871808f0d3a10fc4e68a47216e42b4855896106fa42ca871c9d10016002400390e18d26437e40b890aa1b72104866c83b219a2752397c7e900160024003865f0cd61984500890b10822f5c41d82f10e5e10f41ed90db011d1cbe5eb884110760bc43f489bd00d2019c035872f0882023c5d090db8aea18f2397c841107643345eb82f121b61fa422190b7011606d441187af0e5e18f2866c429085e291c85b90cca1b7212486d50dd909a20ea86dc7e9001601ac5fa8ce710761e943d18539011e43660da863ca1af1e0441b8a00a1ab197c41d50d3981e082c10180cd21a312a42508be2a19f1be44f650cd875628da865c31d218d43265008323218f20444e850c5801600240038fd121873a244a950c1804e00940e68105029d42fe013802506f2053c17781cd011d42de523833b216d42f60da8442a1770024003840907f20cb285cc7e90bf63b0285bca47216b28dc20489d4a16703c41af88f7114a391a858c4e70be942be0d881daa15b0ec4855841108120ffc32580650c8201cc0038025004e3bfc4e8831b100a18244088a01215a340c34a81db029d42b65eb883b05e2110c0dc81af029d42ae51b806518351dae10586de8ed31dac3b48072a153036c1a64cf599ea17624f3c9e709ed429e246856b09d5429626a84d7176d428e207841100e5313e411840f0822313a6a7c8230dea065c6a750a190262e6284fc0cb1a093a560658e94a13b167428c509b890613aa84cc18b07cd304e60988f2a12f0f8c15e83e8a12b1f04849cc890fe122de44083e705d222da4c3cd1d130d424621c83e0976714fc5d9508f84421dac3b4834b069e064c039508d8a7e2c3a845ca77001e00344d34be184062f82844c5d10e0a08bc1b9837708820452843c39906e542161d488a0a10721347d7508190a6395a83fc1b3022541f60d48bb4a0f70d7c16c8360803f218400f50798e26012428b4f298fce3ca283bc00f002200e283ac1d502b1133e26785d49f670e347d950738be215dc6a550718af2352a837c60b18ed401604c8093200941b618687de986b032c6de8c35066941ae4318c76a0d313ec24184c293cb417432089e4a0cf08247304fcd90c618547e6505d8cae4172832c6870d063eea705c4971c1541260178033146a082412e4ce3813241223bdc77b19c541867ef820914f1417e3668767005200ac37c487d83aa180c43e505d9d3e102c6c65047806a00c42ec493380be) (ReplayFast.packedGroup 6 0xc6c88688471d02291c32f8ba1107227842bd85d701ce03ac4e0839d217d4436003800b00121ae4864d0c913512e86003800b00121ae44d4832313a21adc003800b00121ae44d4832313a21a3c86f436f800e002c00486b91352443409389a50636260c1c789c10fde0dbc4ca89e9193e183460789dc86df26f4033806900d6001c00580090d7226a4191837d135a049c4d2831b13060e3c4e090c117420e344e287e9004e009401487ef1326305c888814f01ce04241b7836d13c209fc2eb83030cbe1984335808f1216280431e8575107d44464ce895f132a327c88680090016001c35c89a9024e269418d8983071e27042298019038244444d98611222b27642c486b4a223001c00580090d7226a418d9110a21f09242158378a21b001c00580090d7226a409389a50636260c3f4802b004e173c4ee80c51b611ae60058009000e049c4d283550d7242b61be8383135a272485d8a368d731fa40058009000e1ae407b80e9140a270488689b30bfa3b0235cc6b913d242b488785fea22744044a4510f80160024003899317b20d7c20a8c17132a327c35c89e90ca227748878a01083224b418e9111981e260a887c83b1cae197c35f46b98016002400387e9221e17fc4c98bd9182e0d7c20a9111132244344d98ec10bf227842eb865f0cd61ae2886c00b0012001c2ff8995193e0d542df89ad21764432888c00b0012001c22980190b1210542ff899d12be1aac32f883b10562802872c00b0012001c38990e512a542b685688451401443e8568a01220f211c4ea50ad93aa42b442f89e8a15b20941aa8453001600240038127134a1a9c43390bb215a0df41c18a37139142b6093882508a61a9c433800b0012001c00c87e90bfe264c4ce8c1712be443c4d98ec1215a393c4c885f9220e1afa887c00b0012001c09389a506aa209422986a710ce42ec652910d818a0304885c9c9138244261d48a36a20f009c012800b0012001c07380f701d228144e0860702a211ac0aa5105805600a45de445388a621744ea50f7853e1d0a229c45313a943c60058009000e1bfc4a94bbd8ee21be2229c4530016002400390f714020d9c3d287a30f3a023c4fa8433177a20ea1b3c00b0012001c41b8839037a10541b38a47086227341d4808f12c21a5c87889e0a1ef002c0048007101a20444d0892d0ec22502865c3370db6170a7f6c1c70d6917fe0058009000e049c3f989a488a7002400580070bfe26cc22990ed1401114e2298fed148e27527f6c0070016002441c883b0f4a1e8c3ce808f13ea2ef634a8813121517fe22989d5177a28047f68a47107220ec3d287a30f9617fc0474a47885210bc5234fed93aa2ef450085bb00ce01ac71090bb21ee10bc740883921961e9432e8695011d3b560ea8476977b002c0048007024e26944ea845313061f9c0348025005243fc4ca899b1a3a30b45de838d070627144d4830f1d3a1c64191827f0e1a27644a9822f049227b42538dff0e020a8c36e8ed513412ef600480070016275487f899b185a265468e87e700d200940148bbd1fda1c34187871913da09fc4ec8953045e129c6ff87010dba26843c0874d0e860b9c151832304a53fb600480070016114c4c190ff132a348c3f3802b005225247f683eb066608244f686f90ebe440e40689f49fdb275400480070016114c4c190ff132a2ef44a48fed08e210544c98bd9104a440a7f6cd230fce00ac01487d10df227b41048e939d260cca5dec009000e002c229898313aa43fc4c98bd9133633ac4ca8d230fce2ef44f68e9d1292082419983eb220a0bd412d800b0012001c4a488251fda24b41919101139944160058009000e3a744a4882508e21054881cfed125a0c8c4e6835d220308ec4f84e9d804a00a474e50ff8016002400381270fde269287ec80d140143ee1048e26a1f306f40db83e4a1ef019c0358c3b21ce1a4c32e50e78d1230ea865c83910761e943d1868b011d42b60058009000e191c328890b0cca27a274ec30f0511114e22990cb14011afe2eb89e088a7114c35f86970d32023c3d288390862275235fc83b106e1e943d1808f08662752229c31d13a2114c856883688a72784873831b139a28dc0338027004a001c6818e9d21e227040aa814f0d7e42bc22988390f4a1e8c04750f1801600240038127134a03c41c48bda9d3b197c4f0800b0012001c09389a5004e00940d8814f12c2391c07883891d39439e18d89cd063a274420a8419140220e4856c79d215942de3008f1790c63492093c12713920c6c78b8a37063a42da85cd0c714013c5e09390e7139123b608381da87ab08244768336867701a40128029050a0a241708314824f42ac1ea81271002002c00380090c12258440190b913ba1f9c5de89ed0c0a032c4ec84a719563c5c4e283b513a9049e4ea83d50ba2002c0048007024e27b438889490e1200644a987e7005201ac85c904f0ece27d43c189dd1f920cec1918c11902a274219dc0cb139a08ec3808c1112e1049e19d89d9000e002400583d5217227742e884a713aa3f2406590f106fa0e2c40289c50c021c5c4f480190b12170c49d8c9f1ab2256427c81270d6943d632f90f39d022802878c33b13b20f5485c89dd0ba227547e480cb094e26f4033806b1956313410489c5076a201430086dd0e9a208c32e90bb06aa3f2a86dc609219b))))) (q (q (q (ReplayFast.packedGroup 6 0x118e07c85d686df273460888831392002c004800706de269423189e1024e009c0058009000e00a435f834f12a60e9c1d4894912c21fcc11d80f113262f641b04463939210cc34c883b024e009c014834f08c60d42441c00b0012001c60884331106281434c90ba9107273460890cf0012002c003836f134a0e0c21981990f0226ec4da8067003601ac3fa89951336264c64f8c2d17b2305c44189dd0cba36cc6078695138207344a98daf21e243240df50f19b5e07340cc89bb136a009c012800b0012006c00381b302e2053c4e883b3129208ec383835d082e429285dc8471075220e0058009000e0dbc4d283830fea264c60b89e903321e040138025217616a448586611c8e175c4e080e7039a220c0a850bb8f023b04441c9f10016002400389a507061fd44cd8c2d1b5e220c4e086112175220e4ce8d151326305c5ec80090016001c4d285d113d20e0c4dd89b5003604740788e470c4a41ec1b085d90cd213b411d90a519ee02fc44180470255433e6088fb38866214c7d950c981ce41ec85285d89f671a2c41d436f8866002c0048007109a20ec32f8699037606c44f08fb312c2391c4a3894b185a23e40788781004a002c004800700520dbc4c1838106c208bc88089c5076a0a144a9871b21771bfc856c4d313b13ece0138025076e053a1b7c127004e00a41b74c119f660bac3d48c109fab08ec1c38cf09f6701a4004808f0f4e0a94608c9f5024e3044523c42913cb0fe41f0472f824e009c014840906a11afe093837d0706114e77f89c886df0eac1a7436787e60f82093c9d506de27a487f899d12be002c0048007024e26941b389a90636260c22987e700d200ac01489e5108e3a0452386bf0cbe1abc0e0872f129228dc23a83eb10423ecc8674a3785ca0c4a397c36f13d243fc4ce895f000e002c004836713522794740865f0d5e0704856831b148e211c397899b1d660c8c22980190fce01a40158029073611cc23b882105ea0c0c37c87c3054627b43a7874913412796003800b00120d9c864472f8f02002c004800706ce26a418d84530032275435f8fd514011afe4238a4710711ae607381090d7d1ade42386b68bff0e3c61a436f800e002c004836713521904397890a86cf002c004800706de17fc4c98bd913ca0d7c4de8367135a039c3f486b9140a17d46a38a371401351e4238d908f1f1e3c6a34a3780160024003845300323f540058009000e0dbc2ff899317b227941af80e706ce1fa435c8a050bea13244cd8c2d21e11ae635c83550012002c00389ad21760dbc2ff899317b227941af80e706ba0d9c64a8453003203e407889c122124454500910b146e2704004800b000e26b44dd89b5004e00940e08891029e08dc1d989c4a2171e3c33c882c946f0d9c004800b000e26b41aa90bb024e26941b785ff13262f644f2835f01e2270488491151402039c4ce895f146e2774757910b1322444c4f4866b0d5d44564238a471075444e013802503aa185c0a8510b80160024003836f0bfe266c616845300321f9c0158029094e27b437c876713ea3ba44f84a3780160024003836f0bfe26744af845300321fa476086510c22442a35cc36f0bfe265464f86b90302060c88e8a36a21744544f44a378b7e277235cc3550012002c00389ad21760dbc2ff899317b227941ae89951a461ae488e89dd22160cd44e48a37074e444a885c0cd0192442a88ec00b0012001c1b785ff133a257c22980190fd23b04328864713d2242c35786b50cc2162450285f913211ae60058009000e0dbc2ff899d12be265464f845300321fa40bf85bf13663b04328864713d2242c0e389c10c2217f435c89d8a23736cc4c15111908a20da886c5430b79441e30385ee93cb0d9c20a89e51402441c41d50e58016002400390e51bfe254a4f2c00b0012001c20c892d063a260c20e841b101e20ac485800b0012001c09389a506de17fc4ce895f08a600644dd89b50c82191c4f489dd0d561abc6528db30b06033444843678016002400384530fce0d9c500880d1342279440d90ad0e821d242bd82eb0f65435e2c18ff693cb275486b8821001600240038127134a197c229801906de17fc4c98c9506ce280440689a10ece27b43a6899d12be2f644ca8c9f1a3a26f44dd89b5003644341af835d105a204440787910f1e1b7c496890b13ca078c18e864713d2260c4ee86af041606747fb510d86ce28044148009000e002c1b38a01083224b418e8983082a114c00c8127134a0dbc2ff880d1342435c3b389ed0e9a266c7598355137a019c3e1880f05ea43ec4f28471221a27141d98f36a1af0d5486b882286cf0dbc0058009000e114c00c87e700d200ac01483670e9a1be44f6874f1342444485687410e921ea488cc3d3054542b6005806b215944463f3800b00d6208c4178741215b15cc317853686df0d540058009000e049c85689a486cf0d54883836f106a275452390bb06ce28da1b7d1070016002400385ff133a257c4c98c1717b2266c6168eb30cbe0d54229801910721e043e182f51da20dbc88889e8a22f070435751118d5e07044d6910da17611d21b7c7810cbe002c004800706de26ec4da801b0d0a27842eb85d512a603e46d790a4a17f0bd42bf87c697431a0441d436f86de275235cce1f13c10dbe0058009000e049c4d2836f0fee264c60b86b91352) (q (ReplayFast.packedGroup 6 0x22d475987c10e9a26b474d842f1f5a2742882c857100a180430c81149e1f0bb41264e8b9d162752445c88b0f893a2e1b7825913fa049c0338009000e0e7c42c837306ea3be4402824d01120b8423b813b022a18040ec4bbd85de09324dac36f024e009c0148399069d114e426833a84b327c44ea800b0012001c745894908a60dbc015802904b21fc44fc899b133a30b468a8bbd1e1e1f9436686ff0e0227d43b886fb0e16276426984cd09a228144da90fd885e43f24dac22f0012001c005872f13060dbc09389bb136a00ac013801b06e60dec1ce80e712c20104095812d017e032c7cc89b3038a173c2fb89e89e1f096488289f8977b09644fc802b00522ef43c0836f0d9a27d43c98a011b7321448954259801600240038e8b1292114c39789830fe2266c616836f024e3c3c500842f225236e437f87010afe08bc1b9837b073a096436689f51026242c740868f1b2909660058007001225840738e8b129208e426484530fe2266c61688c5133a345475987b70fda049c4dd89b50056009400d80290df21bdc3f5874d0e4a1f0c28982590bbe04ac4f08115017e448a894c36f1e1e28042178781224b211c41c5123833242926dcc00b0012001c745894908a61cbc4c187f1133630b475989951a4642543e2874d108e1c0441182571b71114e093837d071a114a787c00b0012001c40691309d170dbc015800b0012001c0148953135a0e6c89780190fde266c7598c2d224a1c4c4ec8e8b1e1e27842698ee913421b3437c874d06de0e6c0128029225242b66fb827e9e1f3acc892871313b2002c003800912a6049c76085a70bee27a42c48f0f0fd53a2e1b780090016001c4d6839b225e00644a987ef13363acc89287131326305c3f6812713ba42b43118e8b021242fe1ba8cf9085e42e2745c00b000e002489189830fde27744ca8c9f1b822582311c9d9004e00944f086230c3a134c0ea8e8b0bb142b600480070016254c4d6912f00321fbc4c98c1713363acc1b7839b004e009489689c1200e05544f080e7217e42b42ec5131a0be2682787cc2d1d66009401486cd13ea1e0c78787c4a25f0dbc1cd870d1d3944b6004800b000e448c88d512b885e20e2894c36f024e0bd413587c31b2e1e24893c42f1401449600580070012254c015802500521bec37b82890e9a1b3417a89f50f061f0a85fc02b004a00a438986fb0512146c3a690bea2470dbc093802700520e541a74de18d9a3782890cc9f18411bf6416835d0dfa175288fc0c5014d4406323890aa02f17f480b50e5853e0fa2801c2e70e8519e614f843b07d108161029002899f19e426750e18fea42ce71b8db69fa319040bb4fc9835a046a1b7c36f13a939063308e469b4717ec7604da1993e3702651c0cb194637021eac80510021c441dd436f80160024003836f14020f544e6c6412165147e6e086751c810f5628f80070012002c87289fd10b23a6c0148da113060dbc50089cd0056009c4f483d521c225846d185cf0b4e44044f04da3870227a43a6812700ce002c004806b000e277432e80cb223e28142d7880510021fac1da86e5129227b41048da3066d0f564f488591d361d340048007001600a46d08983024e019c0359121140a3f242fd86050702277432e89d9019616bc3f5912310060ed44a483d513da3f443b88953003208ec38085891de90f5606583d4a2471d3437289ed094e36ea890c3f910b20024003800b005236844c191011382184c30d89dd218a2762880c00b0012001c88f91009c0704ac70183608843134c210511f8cd63022867c619219d447643087151015440e38b8e9ca1cb4394878c72f139143964e6836f1402147c8788383001600240038949223a1fb43f8899b185a27b41fc911f22062174872510393da1d9c88150e5805600a437d86f90d9a27d48728724a23f27b46369102a23b0f1c10483830fe2265468e8d2321f60cdc19981831376006c15b83f11202224c2a386e0a22b0ecc83a510b9c6e1762878c36f1402002c004800721e22584884c0070012002c6d99101a1da26ca87fc3f110e623fa878c9cd07061fc40058009000e0ecc880801906de280487889e90a3e0fe44e683830fda049c4dd8069004e009400d80291336264c6168bd9182e43fc0a78155039a442422d830308da0f84152808f18da1574885828512a61c743c48d390dfe181c4f0866b09aa444e5dc85d6a217002412951098012147c1fc89cd024e0094014827f045e0d7420a83e105ce094a880c51f07f200940048029061e35b413f842504a535b642e8d6ca1ff26744af899317b20ecc87889e90a3e0fe44e683830fda049c034802b004a002c00480070052039c1af8361082a08bc1f183e1050a09fc0d982df061e046c152808f003243fc0e0813b0d6a15fc2c4899109c6144a87fc00700ce0fe409383e3036605dc2d78027004a05643038c8d0e3943c628f83f9004e0094003885f03aa41d4239814f0c06109c08d50e381ce2f6a265c4cb176d3b062d38ec0a18b208c33590e3218943860138025000e0edc7d7815902aa073408d50cf876e41d2864c00b0012001c30c861512c227642538e94a0eb009c01290748a3f0dbc85c447f88fe147a608c8f906c10dbe608836f0012001c0058847107210a4218843313a243840474c1186de211c41b4883876e312a35fc4d70dfd) (ReplayFast.packedGroup 6 0x8c6003800900164454880408f9076214438e406b93b22754015836f024e002c0048007216a260c047806b1366368c43e84530d6e22d467c837513a210bc11848b58012001c45a46b786de049c003837306ee10b408a445380160024003910312a6422400c406b84b227b40048007001642d44c184a700d625246d38efc80d709644f684a70b7627a40048007001642d44c1836f06aa26f4033806b2206254c00c88590b12114c36e874d0cba3f2c2698e0888a709644f684a70012001c00590b5130625ac658892709e6134c50284531bb22582047c25913da0024003800b216a260c4ec836f219e218c4b0906f13ba129c0658cab0016001c00490b513060dbc431906f13ba09644f684a70dba1d34402882307d6432200dc01b1d1627f200dc9d913aa00ac1b78127004a002c004800700521fdc4cd8c2d0036271414282491d3a08bc4a980191a72339483a8a0109a61c041ba8a050f0204440478697107d006e4ea90f1003600ac12c89ed0fee266c67589951a3a275410486b70dbe09644f68209065e27643a688ff13ea27c41b78127137608bc87e837291ff001c005800913b209541b7812712a623fc1b9822f13773394278825c91ff0dbc211842b085a10bc4e8808f1f5a1e7c43290d490e717f480346b784b237344f6401b805609644f687f7132a348c4ea800b0012001c00c90b513060824899874d0eae1d6400d449b89361b8200dc007001600244c1801b066e060c199401b800e002400589831376006c43988ff06660fac1f886b7104544ce0058009000e09644f6802b0fee265468e90b51cd6260a898c57f0a29445633a85d6a1ab16543ec50ad9dd6278277ec2591b9627b26fbc60b10962012306c84310750cee33085d6805727540058009000e0cec4d990d5134a0df485a8983071e27041c689c5004a00a44a987ef215a266c6168df704fe08bc382802b0c2217f44ec84d313c100ae0058009000e0cec4d990d5134a254c3f7899b185a0df485a8983071a27140128029071e27048568df704fe08bc38284c9133a257c30689e906de00ac0138159200e07044f084d30d6a3bf44c84df7804e0094187846d1bee0562856c00b0012001c19d89b321aa26941be90b513060e3c4e0838d138a009401487ef13362674616895f222a18442fe8df713b2278418784d321594456003800b00120cec4d990d5134a0df485a8983071a27141c789c10c1a27a41b78027004a056480381c113c21abc32f866b1aee28026fbc259004a00a430885fd13b21c744f084d31bee0a12306c60d222943561be836f0016002400390b5130621f44b0838b138a26b488189530032216483790899b46278443e8009000e002c1b7812713d2435430789d909a6191c48586611d0e17543c48947140230b484450d586de265e42c8c7690fb0dbc0338027004a3dcc309815902aa06b4363885903b5114e86a836e86770df41b7812700160024003887d13fa42d44c1833b12e2114c500899712c20e2c4e289ad2206254c00c8d39045e0dcc879c811084624b24cbc45314020cec4a1887d13fa0dbc4cb8f7513a943563049006a18b28041b78f758846431a4cbc37d06de049c1ba80e70212278477589e9219e2752229c9d50676250c1be887d13fa0dbc093842f109a0dd40738453021243544f0445386de0df4093842f06e60dd44268009000e002c85a898300ce25841c589c508a609ac23b81ad022a265c0ec433b8012001c005837d10fa27f485a898306de049c19d8a01135a10bc4268375218a25841c589c51eea06ec41d50c586de0df409380090016001c4d6842f06e621348608f75107200245de4f7586de0df409380090016001c4d6842f06e62134124883b10723bfe2bd808e8677275419d887d13fa0dbc21189d1104a0024003800b06fa42d44c1885910063bfc4a4838b1382433c118433b8012001c005837d10fa27f485a898306de0d540938375067625241c589ad1382433c08489e913c22044496885907f243147ba433b90fa27f41be8eff21e60cec893c859100543ce1be90f2a1bb14cc3cf874088a7049c1be836f06ea039c86e89e121aa212422950dd86de0df4093837304920dd4004800700160444047869721ba26b286ad0d50bad43ce42a8802a0eb00940148285045e0dbc0058009000e006419d8d39224d3bfe12c89ed0016001c0048c9f1a3a0df4093871b13b2129c6268eff13060cc42e0487d8fde275443e89e920ea27044c98c1706fa0dbc85c836f2262042435c89e10cbe19ac879513186de049c1ba507580160024003838f21e226b243ec993182e27c443e89d493930d3c4e4487d8fda16ec1be800b0012001c3118961071e43c2311c36f004a21f483a86170c4544be30b9074a25b15ec3a051298f4e1a4c41f512385c60c52882c78912a542e62178423217142ae41f87cd1075417e1ce810919f126d621c883e916b0934044811484b300ac014825913fa22d44fc87711d4122d612c89fd116a26d4745d0ab100526d612c89fd136a0dba45ac25913fa0dbc45a89b5873e275245ac00904b227f474587111e1e1c3c4ec800b000e417c4fa895306de049c1bb90ab000e06e488280e70f0626d440288b50c12278426986eb1d8a176245ac9e90b1206e4073800b0012001c4a4898306de258408a838b0082368c4ee80cb0256))) (q (q (ReplayFast.packedGroup 6 0x161c4394f1d8fd20dcc1bb81b902293c6e28d90a70a2d3bfe3c18ae29dfb20ec6ca837a9def30745af4ef18a123622760c06300c210bc21c8412989f11f42ea4007800e313a74fc00721453a7600390649d27001c83b477b800e1dea3b4c0070ed13a2e0038e9e9cfb001c7b64e33800e423a6a7c0071a9d360e0038d829b4f001c7f54d7f800e35fa6d1c0071f75367e0038f8c8397001c0e54bfb800e2fea042c007010936760038ef69b1f001c7964083800e020a01cc0070071021e00380868077001c01d4d8d800e3c6a01ec007007902e600380b8889f001c2274d85800e38ca6c0c0071b1933060038cc09a37001c6ce4ce5800e363a65dc0071a3532ae0038d9e986b001c6c24a0b800e282a60dc0071975302e0038d80980f001c60d4775800e1dd2602c007180d01ce0038072978f001c5e34be1800e302a500c19703160f924fed0d30b7d27d65e88ee893a31e0c744488d89a6223437549c18a9e14e24dec007137a242440d88210c8e196c74f89d1121526f600387e9007200f44e080190ca2269c4fa89a50fde26744af89bd140a17d462f865f1c9e26424dec00713ea26944e080190ca2269c3f7899d12be264c60b80870cb2168c323890b007200f401b85d10cc23c7472786af132207044f089f912c2391c4d689a906463a044de49f98c2205424eac0070fd227524fac9090cb226b400388591ed527c62a5853693db0af488c49e985860c524eac5fb1e352706323890b1382001c323890b121238cc20088fe9383388440789a2937b2704496477f800e00ec01c877f108e268c4de89d521e60de24eac77f108e268c4d489d510f927860ca865d0b9a172c28949dd85760a8a4eac9bd0efe211c4d18859134a102418e88a1069a02f40038909101e242c60d8647043a26cc4ea8948937b1dfc42389a308120ea422c8811125a001c18e8cfb010624244de818b02ee0f8460d82bb06a126f60ca90ed01c11dfe00389dd081202144de877f074e0c4c16288228eff001c4de89dd08120214484882313760b142ad831300e61dfc0ca822106a527561c38ca4937b001c204890913aa3a7c4d089e1104626f44d18429102a24b24eac4090c9a275448549e1881211c423a83a90322001c4ee84090106021404389091d3e076443d89a30d7a1ebc41e49dd800e24246c0890b10ba10244eac9d5104527660c881d893ab26ec4e8c813134127261c18cc4938b158483e49bd90f626ee00389bd137626944848bc7082206541a6837d0fee001c4de8767129e24245e384110eda1dbc3b0803d006e021c4ca8c9f0cb636340ca89b3098a168c1a68351044e09dc2de8515094e26424dec31d1379270640889a2937b001c49689090ede306c86f49bb800e24245e384110ece1dbc60d8195121622d418e88ff902e24b245ac34d06a20ebc113487d902224b235bc0070d6d21ee40689a090e719ac355472f895212845f0462388a6188c35c8f99176a096c1588bee8d7308e47ee87008d6f217c82e46238dbe114e10381ff17c50dbe217825987360de2093c6151001023e78783748057032c015406b90c641ba034c8431071019e0d981148057129c6558dca804f134c00dc6610ba9002e6028512801303bc33b85d6800f275400d802b06de002c0048007073e0e4c1ce839b134a260c4b089490fde265468e8d23004e4424500402982220dea013c84704b227b41048e6b0e9a3a4a012c4530499006e4ea80271402431c0058009000e275400d9127134a00ac0138a010fe6264c60b8025133630b44ca836f024e108c50383f906e608bc0148bf708e6217400c8d3912a5006e4ea802714020024003800b00360dbc03389fd0e36216440286050c36204435b892d116a33e2033c9d5004e280400d802b06de1fdc4c98c17004a01ac4f4808f1eea019c0ec80270016001c00489610e5e260c1b7812706ea0dcc08a806913a2188c4d985f91d8101a6093806907f20f84239846f05ce217413583128c473eb461a826b10f5023e4ea802714020dbc093842d06ea039c08890ac804f0dbc093842f1d02009c0dd837480d700ac3fb8993182e00944ca8029993e275400580070012258439789830ca237044ee4025803627541b790c1004e44bc012402786de049c2178e81108e0dcc41c82ef1dfd00964f489d506de049c50090c506ea039c08490ac80372754015836f004e00940058009000e276403589a50fee264c60b801b13ba023c4f0862313d2187401489c102aa039c35c8eeb21e9188e00d800b0012001c03589a500561fdc4c98c1713aa21cc31189f090e7006c4ee825913da2764253800b0012001c03589a500561fdc4ca8c9f0b8227544b080cb21e108c62179080811f276400d89dd00160024003806b134a0dbc093808f06ea04244b08029824e009c01482311391114e1779002846309644f684a700561fdc84f8994811f275485c836e803700ac00d800b0012001c03589a50fee26744af89d506de08c485c8ec10bee27a400580070012114c85a89d906de049c033837506e604442f181d9011e2804323890b02ee19945038e4f13a227e47d6885d1de1114e439836e846327541b781270462039c85f423193aa002c004800700d626944f0802b00361fdc4c98c17046228040058009000e26944ec84530cbe39f44f8445386de10bc047c259011d) (ReplayFast.packedGroup 6 0xea44374063879a29ec0308a671a2201fc0318ee1054607d410d8cc10df214247614e4994c6242454583cd14f6018453387f7132632546a88a7f0e26294c6eb8e0b9faa296a6ebc3930bc135761c9842f06e535461e68a7b00c2299c385871314a6377c53f8a87151e1e2454590fd14ee027c04e8d5114de19ac2e0882d0c4210541d4840908dd354653f8a87151e1e247ea90f514b524265458a6300c2299c1e68a7b21fa39245379187151e17046eb84bd096629ac8c286211aba24241d487f3043635447054dd7879a29ec6888dd70de5461e5458e4914c6018453390fd0142027c04e809b1c8a146c2048ddf108e18841d48478a30b2a2c5378a6321fa29dc04e809b0b821fcc31089930752034460b917b029d454e20c835ca1c3043c0474ea59bbe29aa6ebc6ef1bad382e1e68a7b1a221bdc705834e9c8b125c7224cc18026086c6604061a1c2018424b83cd14f63a945458ddf1d5e29aa89cc3290fd543868a08a8721fa29dc53f858900c2125c3f7899b1ab213cc26983469deb21744114e459bbe1fcc7568a6a817f02fc19b4bcf8f82295e6ad898880c30d1c53f8061079a29ec87e8a771a221bcc3a6917f0dde2a1c54185890f063bd47744061a282392453783cd14f6344453f8a57150e01845e78c511dd22a0c37c86ef879a1d9c53d4061a1fa29dc53f8e4914de1fbc4c9806122a62a3c33590c480c343f453b8e4914de29fc2698a57150e16241e68a7b0fda13b439282210fde266c6ac84f70dde07ec0304125864610e41b94061810201fc03e901b0fde26744af89951a461fb419b90fd14ee391432386b500c204945274a579c9229bc53f84d3079a29ec3868a5714b6294c1c387f513363b066168e0c94af45fc1e68a7b0e1a39245378a7f14ae461454790e11086388408c8ec1107543867248a6f14fe43f453b83cd14f61c348bf8a571a2201fc03e80810df2086c89c8a730cc2438289ccd1122723b628c2d0fd14ee19ac8704a5794a60f3453d8d1100fe0df41c68a5714c60c6c89a86f914be086c1268373085e460e4088a8ea3030c6c084839706ed45fe1e6877114f52ea647c8ba9107133660208cd91ca943c618d8cc121e2004c0474d8b9b16298a8bec01502e901861e68a7b21fa344437986f90e2609dc30e80609b8b211c1fc8dc4a2f7039c775517981960e0419a517781b60eb41a7517584420e9c1a551738772201a437c86f149d30466088978a2e321347b3516f8c361c828b6c9fd0dbd45ae0f48226a2d3318428951679e7e1f1a770c4291dc1459605e8352a2c70a843a1516181b60d42643c5af190d457e64f85bc913f224c44f515d848e0dca8adc01301c545661d6861101b634ea8abc79d10a245562148838a2a724f45315151908e110a8a7c1e30dbd45362178d96a2971d3c71451498a8e43fa89ac3932269451e0fd8e289227244c4724d459a8a0d828a2c01501bd38d671a882ca287082461b514180ca2a2a89fc31b210d43d6688807f00fa020440890f4a27b0c8c76d513b8eb2373a89cc5b70b6a24221e6c6d90799393672685f4a26f094c13f513588463b82030c09d013601840ac81570152038a899c3a5100d3d7e1ba8f5f06f144be37986f904ee1c9288cc4d31a03340448f511598b2112a7fec5b50fd5159e2b38ffca213086c1a851038ac2159c3e051018f661d0a87ec6411c8943d652f8323101e3b6c5394d119a220f32878c34f01523302876c1c50d5d437e24784e6a1ab123c275426d86f609b41ba50d38e9e24da61bc7ef186e1b826efc6471c8934461a386cf0102174427586cd1a22434c5438065151629fc54180a101361fbc4ca899b193e30b47748a670a2a125c25e8ddea1a7028404f807f01021dc43ee87e310861ed2688c065151629fc3668a830142027c37287ef133630b46888a870e16299c1a384d30dfe38643c08a8f10861f7a688c065151629fc68887ef133630b44ca8c9f13121b44367890901461b3454186d9140626e43c186ff068e39143208ee909aa191c53b8a6714d616f43899063095a294c48690cf918a2fa2688cd1100ca1fbc54550c982e60f9a859c7e707360dd2499d0b30fdd16360bf89330b19431e24484c4930f162425387c1130e1b72860cbd906b9406624484c29b8b027c04e8dc49d87027404d807d1bcf05640ab80a90235170653f8a030142026c04889b921821fbc4ca899b1326327c6168c95182e0f348628a671d8629ac2eb85d50992135426b8de70a32125c389870b0b82294c54384550f1220b40d29018a18b305c6db4ec38ba23b0c38584bd150e379c3c48bfea18319ac53b807d00fe020433a864114e542fe4078a72a137146484d851aa17313ac247848b0e813b8604f809d1dc142d618787daa15b10345e350a78e2e428e1d18802a11f0ffc78a408f811e0dda844c01501c141f61508748a0eb0d3c1a5819320e941de18e834b07fb0fec1fe80728ab30c7c368834f06961bd437b81930ab241d61658072a0df0ebc1d8804a9f9f0eac7e78dc1159d419636886f8a0bb156c0cb8072a00f06140bb50038cae360465d8feb8802208a7eec6991f9710cc41d4fbb886220e27ccca5b001e003400889a89f1b1b3c36889a89eeb06ec0894f6d90ba0c3c3f146e3804600843714f6b8fe230dc6f94d95816a3652796ca4f001e0044006896090e7)) (q (ReplayFast.packedGroup 6 0xc747c8888107ce0d441be82e9054207ec11388b5072a0e9c1d68cd7164e389c87acb73101e2e7a66bc4150ece1d3421e90f514be335c36f8b26a1eb018400680111375335e614899b12c62f643fa8b0116ca308c556426580c2335c7ec8f49163642943b38b11178e196c0ca88210ab61d3413280170daa0c7c34f83510b7207ec0f4821314be2ad429b874b0dbe1e043d4896320fa2c4c62890f508821c0411d8aea84cb335c7ec8f49163609943d4883908622c12132c06119ae42945e38fd91e922c6c3b38b11032a1dbc410874d04ca20e441b81bd20fa15cc79488b506a2451c58c426580c2335c8528bc70cb62c2432b8b0f1fb23d2458d876716222c340c881950ede20843a687810f4e41f46158b0704ca2c2c34c883b08662c12848c4670e0109965898199139e29743308265088206e48484265962606644e78a5d107606ec132909195d643f454b90911e46292a132c31b06f60d441a68265049943f674384d509ae391c4a18947193e30b42df87010182119a87dc7490e820bac15150f590761a7c34c85b8a1230e5c1d883ad21222baa852ccd710460ffc2048b04a1232c6483fcfd5156941f6030800f001a00444964cd79fb2205c66b8409164540763a087470daa3fbe17482a299af018440b8fd91d16196c5a48823032a05f46368b6b0ede1d347f78af5203a2dcc83e83531496200c0fd871b19ae162a83ec81707562c8a80ec8171c521fbc75781fb132a264c25084a906a6327c5ec85bf203a2afc1d38b22a03b0df440b8a2d14e2114c05280c106c22a8411d83a916513fbe18d8351069a07ec1cc8e2916e53f66030864b0c9a3a7c7454f9180c20ffc745819506993cae03088591b4d3bfe4bb88a50cd636da762c4d31dd2176e76285da82bb15c424585368187005c29882a4814f2fbc43680c302ba029a770c01502292a2e0d98a8a9d9b20345744ec3901e2ba2279c4a709e53ac60b583e69d4b138c2f64e93901a2b8a49ec71912793a0e1c48ace9c93204c5714e45902a2b8a71ec441087e406a705c23b047e08326fac0490c41377e3d188369baf1c643f1430186021f7a6e4c4330862406a6e2c30d08f1368e1dc8d3a8ad315a480e4d979f5a2b426c5c2491b2d24de25389369aa315dc03f4d2f858e0f82688c81115a132062538c8099df153429c4c3f9622082455a4c138372110a547c63d031605d2545c0b102e92776030883b13ba20da543cb3d1507129c7584a7f80c200347494a7b95ca3bfc5704a778ad215242d14a6f84920dca0eec1db03ba0634024815494d70e8c1f481ef0499299e21f8a5294c7096c3dd870094bf1a5c52dc7a7106d294e3d4883884c3134c253858904c236da527c2f10f5d28ee6098c22946713ac501c5170a32154426249ed85c60a1a4eec1b917f927161048ca693730124144493d80920a1a49cc2ef00cb018403247558eaa1daa3d6c32714751eae3d5808d0f591d467b7875088a70084229472f80421cba484c035214923ae3af8ecc912b0e3487d489187023722437c09511211bbe2bd8f2a8bc302644e245c18daa41f21e6c39b221d0d1e191909082330b9c7f740a183ea27b204fc1e913b90276058907e8137145c2b5851a81230184007800d0022254a040c0611d05019e058806680ff01846974065801e368a031c3a520a501868a08ea5079a29ec0308a6700ca294c3898a63013e026c0508a8700c60df449e8287151e08bc53f807d80fa1fba031ca6300ca294c1e68a7b00c2299c38980a1150e027c04d806314b60e6c53f85e1050e1fdc547822f00fb266c3c48cee80c70f3453d806114ce1c4c040807f00fa018c80d8d11013e026c3f989951326327c5ec809103f60a2437b83b3092e376452740919a46020403f807d00c6406c0308a67013e027404883370666293c05e83eb07663c8c475846e8123348c040807f00fa018c72a901a80cb019453180a1150e024452f808100fe01f4031901b071a04643778815150504661e68a7b1a22391437940a18142027c8bf8df48123298c6e287b7151e019412a8063079a29ec688807f01021ecc4068a830dde2252032c08100fe09540308a67079a29ec3858065151e1ecc1a383cd14f6018453380631a2220342e08a830a121bbc519406580ca0184533808100fe01f4031901b071a29fc87e8a770fe2264c60b8bd9132a348c12a87ed14c6280c04f809d013602444dc811914b60f0411d836106ba039c20a81a5108e371423a8a5f07d63e4420b89c9066a07f405e80a502a227e43038a6b14de03347ec90a5069319a42ea411982323a02032ca6300ca24e45318065010201fc03e806320360e3453f87f113262f6404f809d04760d7420a884708ed01961e68a7b00c2299c3858a8700c629fc87e8255151e3eb43c48a5f00ca108c7054065813e027471e406394c6018c073806515162424529886f14de0d2439b406380ca2a2c031890914a60e1c52d913514be34fc8c1490980c60df40308a67079a29ec04f809b04421c4c144486f80ca2a2c031806114ce0e1c1c88a5b149e181c61f434980ca2a2c03190fd14ee19ac49e8a8e80c7362c1e68a7b00c2299c54589090e162a1c1a48ddf14de39243c08a6312122a2c1e68a7b00c2299c3858a870fee264c64a8d5114fe1e0c5418d110dde1d0c5ec871314a6375c52d823b00c6) (ReplayFast.packedGroup 6 0x2e32946c00d00314a2e006887aa51308ec5f55287974a2cba5edcb9f17b62c0a942c31b1ae14a0e2da85b7010d4a0642e87dea4ff416493ec811101a2c5282cd059163549ee5c58b991be62e72934c0ab24d149e62da85b7010949de2838551098d3b160788ec4a4eb10ec21e800ea4e7470c3f85271901a2e52937c2f105d21d0a936d24b173d49ae220843f001d49a60c38174a4cf1b4419287ea911b162444652659c262c2a931cb1924c320545cb525f82aa055c0c680e2a4bb1e0c7ea525ba2de49661c9834aa4af142427d85eca4ab36dc5b05253970a2d745c18b3b09a63862928cae3249f0824563524d875242a2925c80d172d450e8a18ae8a49330dc5c55143973e2b348a18b8aa36b0ebc8da5247875e0d2a922c23b1c69490e5bc866b16bd49065ce8b630cd62df291cd23916cd48fe5c9923d901a2e3291dcb8f09a62d0291ccb45173a2e644e88b92a46f20345c2523596ca19ac5bf523386120b32918c34b06a20eb4070522f9e622d5a916d067157548ae5738acf15ca2b8c56f8ba31ed548a628285510981489e1be838306ee3e62912c46706b93ac61fe8eb0a44706e40d983e8a44306cc058811aa43f47a43488e78a43b08841d383529417195c50551e9801e47a290dc303243310ac23b5217980e102c3268641140e108c0b8847108ea0e740ec5215881e1de44114e17863a385a2a4c4af0a2a152424a52138112022c3d752118aae45ba6b9c59d1ae5483e2d9810d0be9483610a8c42a417058406d85571b0a3a7c904c21d06a5058606d901682bf057c0b0520793561452901c6992405481642191b2a4071a5c0325201864a020a8ffc171012147f608491fb873a0de2034c7a500d13a962fc8ea4a3f309241bd51f7887e110400840df8b9e28fc06f51f584920de2888c689222147c68f3869923e147ce00884e50d91042e220810b06f547c68f38697001900a62208028a3df0e840278150a3db0444216837aa3d7108c1f151e9801a00444d151e7821e16cc2fa51e5885a01fc18d8393085629fc1bb51e38182114a467c8cf111d478629a90faa3bf0044006800f14090c56143828505820c5268bc39100821fdc68b812aa3bb0b0418951db887e0dca364cf430b6217d20c2c155029e06140ed86c9106d47661c187f4a3af2e1c5c18b5d17161e247434fd18ab621648eb847508e206441db8073057e0f941f08bf703560cac7e851d78ab60b14039818b14020f8c16f832906261d8415251d5876a11c42398309032201ca0fbc7470e8207dc15151d3873a33e28e8c4331071473e3c98e88a217442c3f751cd9dc620e43d18a7e8faf20841a680d719751f3e3eb87cf059945be203840500e5341e683916f1a1d472e1d283a3009547262fd8ea29c4b100471251c7908a395a8e2c71b0c1e0e8c40351c395320e2457651c1902a204c58651b39a3646cc8de51bf8c1e1c5468f51bd904646ee32c8e9e9967129c6598de8a373085437b51b790b239f28dac213069546ce3bb8e9ea3632bcc77bcef7157946be0258512853b0a7400751ad8fd2085c2078350948f169c2d48b59148e205c5854f33a35a103c2088f32a35b1fa42e28350a34f0f9c0da8176a33f1ebc41f43f787ee0fd40394a47a34e169c3f4919f148e2c828d5c403080201ca8d4c4030ef5469e2d385a9234e2d62799c7e500e61dec79951a7901e2d9a781c08b1e05469642191a39a3646862008d84a33f169c2d685ab140a16a45ac82a1233b204c5b04e71869639c41a8519b96c61e0c5af500390b6400a8ccc42306e542b60bb8073036a100414a83e09d9b3b34571406180c242b282ec06120b941be030906ea0eb018483a507780c241da801c0612005156603085589a8f01846a346b780c21ada003c061000d3a7e0308e9e9d3b018474e477b80c21dea3b4c0610ed13a2e0308e8a9cfb018473e4e3380c238ca6a7c0611a9d360e0308d829b4f01846d34d7f80c235fa6cfc0611b3d072e03081ca97f701845fd4d8f80c2363a007c061001d0036030800c802301840084f4380c23d0a227c061089d396e0308e5a9b0301846c048af80c222ba68dc0611a3533960308ce49977018465d4cab80c232aa61ac0611869282e0308a0a9b2301846c84c1b80c2306a605c06118151dd6030877480970184025404d80c201325fec06117f901ce0308072978f01845e34be180c22f82600c3e707c206d46005197908e25028cac20b0dbe0adc19946bb87421aea8c9c7610e8d191603086490c8a01ca8c8c7e90b5616b41a782130071463e163822aa31b0e847c9518b8d9e1b444d2518980c23a7c411918785920d42657c061002232ba6fcc0610d261a546fc5185907224e41bd4d8580c236128c1cc511c19168636585530b4145fe3758c2f06bd451e03086851cae20dc21e8bfd0bda17cc8a0c5b302250ff603083fca26b0b2c1648352a21f035c1d48a4aa1fb01845e38742a14b17b42fa86070225301e0308c06a01f0184008900e9f2315d4721c5af0c7a321c47dc18b15151ae605481128ca710ec1f082eb107d11a60de84688acb0dfc11d82090dc2258c4b68c5117b221fc47787010e0a0d741b086b904b60ccc19b8565034a0abc0c18cf711f5193e030864f0ca601ca71ace431059335e3c48e351a7109960308fd9214a1d343b38821178e1dbc0c5819504ca)))) (q (q (q (ReplayFast.packedGroup 6 0x5541d981daa63b1ea41498742a63705bc0415201864e480298cc21d0695277e2ba89dea62711d423883a913b14c3e4088b18a5e317c40548d8ca59f1b5414e8742a57b1b5414b87489f9317c43f5810f0daa00e272fcb07161636dc5894a2b88322bc222ec15914563f240aa43dd962230fc3704251801a05d20a8c15104a211742da848509120f7495e8e5f0de23b5c9678c0725e23a6c2254785a61e1e243c28b8ca61f2e3c3c98b94a5e3100496e52b79c9e2c7272fc64702a211741ee85b5257a122424282510aae131c38d85b5259e301c76b8e9b0802112c96e82290fd511762ab825108421b9c37893128843155c32384c484530c74114425182a2155c21085b5090a120c24483dd257a397c37884b3180e19042008d8325ba004495b85a525e2219c22e8250a5e34c3c418857ca56f10840a885b507ba4af472f86f1180e100496e84891816388495b844aa5bb0ba417182cca59f16d498792f09cbf054421083dd259e397c98c43dd891212142da874924de2ec41ee863d037a4b7298cd2cf092e4c5e9619317169a2d4c6f98b50a62f4b0c9628eaf172e37cc5cd530f88761a4c00852f18c7a0f6c3f552e995f20e0c56f52cf8c8e1084244848502a2301c96792e185321d22967c151180e49dc2108489090612142da8497257a302c20092cf0b6a4b8476b844aa5c30ba417182cd03f62cbc9248c37246d4b7e2be8010a59f10ec21e80110d261e8c2be44218c8e1082964cb610cd62dea95fc44b257b06f49674bdf971a2b1c5ef8afc84530ca41144fe18fce1b5496f48e38d1e238a43ec31d257910860a88d351b121b9c27d85070e161084320887c9de349bc14c8c1f8e861d2429987b290fb34d424b887d0fd216dc31a86330c5a307c93785c10e82021c3d94c1f8f5615f460384011b060f9c43382e9052a109c2d48cae90fb21f49379315183e14cc3a483dd0c79307e93787b3257e1d0a4b2c1b914fd21f69368eaf245d190e60384011b05108669a8d890e161c4c37886e7084205422d4ceaf1365108621d8429062e125c21085b7180e4b9420082cd052a2692210c43b08520c5c60382518802307c16641518aae4b2437386f125d249bc12892f11de2190c388870f209e013c2d4863f0b9a191443e844d037206bc223930702a23eb45878aeb156a2c6c5688b0716262c2c54b823b0cd6108243ec5a90e1249bc97087eb12ca3f84193887ca5e3005c75686ef037a0042321c25125d24b24373926f0de2155c24b92f10b5218cc6c487410e921c4c38587b325064b6414b80730c864c3a978d3170c7e4bc298bc251092e4bb475792aca62b18bc3a0857b0f653bc62e48ef0a5e3094497492c90dce49bc32386f10dce155c24b8d890e261c2c987844d260e4bc2987d2f124b6219c7ec4251a5d24b2437386f10aae4c3c75682512627191c8275311909a3492987c62f106a1d02986c9b31d5e2692968c34b06a60c840704251a5d23ab432382509d5b16d49684251a5d24b24373926f0de2155c24b8d890e264c3498787e90b6e18cc3a087a72626094475684331b92003c9885313888238f49358939262329fc6579227197e26ca987d30f25d63ab624b8b1f1d5a3d34597530f885e41043f5530d882a4c343f4863325f61d043a4807310620af4636530d9db21fac34f83212617254c4d2894913524c261c38bdea60f1fac34f832101054b4600a853525a14c0642c8c34a5d349fc96492e9002e0054980862d0dce20cc34987eb23ee001c19653058d1a003a981c31f06423632980d2e9002a16d424292d0a5ff204458352fd86a20d2c1cb80e0a5f706540cb8350a5b3022c96c52f9872a4a6a97bcb0b01e22a5a97ad16f24394bce1788836a5d3191c96486f10dce3624389870b25d249fa978d2ad1f5a4bbe7578b08a4b70c6c92d52ed961220445ab52e98aae413c974849724c61fbc757899b16a22d4c5a78abb15e230b494452eb908e30d2974c497085e4b9e59792e59d5e2c7a971c39725354b762bd8010a5934b2496e862f257206f432385571a6a431c00b86ef00214b86045808925c21ecc7e14965852e003c36a8964a5c306e40da8083064e02ea96ec64725b94b7e05d8082a5bb26ac69a80150b6a4b4296dd16f06994b66046844ca5af2a2c31e52c98c8e4b2296ac15107754b4e1928327010d4b46960863ca59f022c0da89df0c794b262ab89ab1a6a431c00a85b525824b2431e52cd90b23eba964d2c924fd4b2e1869280a59316d400b801510661a4c8fb8823258f3a7c75f52c5969a3abc5c452c392d630a4658899b0fde16f45aa52c1831606d40ba52bf87b2323295ec3fd06a14aee40891e8a5730bc47a2901ca56f0c8c7fe52b5934628144d08991239e254a959cb9f25321fc2958cb99168a2e745c989f516cd31c65cf8b45159a2ba45c98b67155e134c6de804118e113d659f8ac7171a2d8427a8aa8a55f17d42f6860901394ab658c92ab90222e7a2a5c54b090a130294bc5ef252e238a954cb130f122c5a4dfc811161513d626984f4803b00744df52a79616391c54b52a596422c745948ee916594a8e7d68b1aa5432034595529f811a110a94ec9df090a021a94dc31b069d30fe61f8ad0a5332c0c1c18ae8a52f043c272803ca52b2c444088b8aa5270eb41a652918a0e15442cf528f982e203492acb3f24aa) (ReplayFast.packedGroup 6 0x13ec5fc84fb0f9e1bc43738151180e4bac20085a90e26162c39e92e08b17054460390e90602162c31b8f82a1d31fa431a90969f0713ec2d484b30f9e0c040a8863d02e64e1c194883f010e3c0604287ae8b53301c20084fb25d619043e786f10dce191c180855702a2125c2a584c10b6a18f42d487ea9d6b2e6c7578b528b5320fc1ef8781059a0bd4596853f0b522d545a185bd0b123ad449d45a98fde3abc4cd8eb50b4b2d2c2c48b3289f71f3c37886e70c8e0c042ab84fb0e1e413c2a585b509063b5c31e818b00e64b84320923f255e3674598450787fa0c749ba44fb8f9e1bc437386470602155c0a88c070c9a19042008d8310ce4d5c2d284fb0a0e12cc1e987ab1e0212cc24b8e790b5116962a584c10b4a4b842da84830f5618f42be817100213c062be86330c6e162a2d4c5a902e24e9404145a9995e003c2d446c58d8a11d23e7c6f10c8e0c042ab870b0a9613042da84830c7a062c0b880730802360c3ea87cd17421f3a6eccabb04762bc25e6c87d063a0aec9cb43d3a5c20a6431b8533274a425c1e983e497430a4496f488d807a00e42f945db8cd62d822c5c63d274a425c195929c89eb1c2438a84c687bb0af43a44301860218c4317862d0aae054427a83dd0d1e1a3434886470bb6142427d870f0be2431c2c58a7e8bb7191c1ee86910d1a1a3c27a86310c5e155c0a884c709821b9c008858ba7062f34603448987ee0f921eec4f5060218b432f855702a2125c4468ba10d261a54603864d0c8e48fc42090af000e208c41c8401057a1e0449c937917ce005400b848901c64b1c2ed84c70e362c7c2de893b18520f7440a858b1709176e3878b211e023e0c2ed80e706f21ffc8f78b1d193225c44bb8c9f12be393c6ec4f839f062de48748b4e8bb744b459985db169d44b699d85bc8bb7326426985da9e032e3c91d8e86911b13d418086310aae054424b8c070c82191c4468f01091244b4263871b262a48e493f523f90b235fa91cc3c7212e33ec1918e9b228748fc9c59237163e20342c5d2510b1544b627a83010cbe1c3c3208c07111a1224780931524723676406938e911b18c40a89381274a425c1958d9c89eb0c042ab87090e2a191c2634301a25a0c0434781510c62301c8a1930c8603191c180912d092e4c5c18086410c8e44b4986865f092e12cc27a8b7f16ca2e445cd8e1d168513d67578b5316a22ccc5a58b47111a2d3a180d12d060205443188c07261a13d48a1d3a3179b49fc30ec401179913d618086410c9a301c323912d261a18c42ab815109e90c063208c07261a1a4c34a8843252200443d2830089eb125c27a84c70e32187493f4c7186364bf230ec3c70802425c44083232286302c9c69237148a2a245c88acb15ce159458044f5802a197c24b84b30e1a302c30e90af24fe013c200909711020c8c07183bd02b231c440684f516c144b69868489002e18bc5f3912d264e004434a93a721f60af49c193a99dda208a9d3c299180d4c36318862d02a2125c9c08421180e191c9c393a506564c329d2c329052a0fa29d1c68d0d2200423d8c57b0f614a969528b2aa7432d4c5b18aff11222aaa9cfc3e105be11c29abc3f726ae01ca9cec30708e94e6e56b820915754e664068b9e845308a43e7539787fa0f82114c22907c14e561fa935785224d5a9c4c29127120b329c9caed070e2ada9c8c56d0af61f7a929cb5d16762e2c9298eff16ed4e3e5c68b99167e2d845bd878522033bfc64c4e7f90923b8a31dc7e70c7639fa790c3291e410f4e19583d3010a440288cc32922314e367d389951a3a20345c28ae31b9a2b1a9c5ca8d14922e2c5668ae90aca2c0a5f1c4d517c54e2613482f2a6834d04579511985420fa227acb3f171a446427a53878dce1faa9c2c31d07e649320a5c35102960d2a9c1c741264e1eca9c0d37308414dfe50c8a5d16222ad4589856515d53c060468f00a6fb4cc404753738c8e4dcc3878d88a6f72ac47288acea6f34dcc42086471046155c69a8c07058e1b9c8274ec586360e6494d87eb03da289a4efcb0716263b1458b473d8c5e20fc4ef87a90e7a0c5c1664ec596162a5c5758ec516294dde104858aa6eb0d441a583b101c12e864258ba0a6e74dcc9568647092e3abc97653738842125c9758b2f25d6191c9725371902a2d429b7c4e70be54db61ce8f371aed31ce6ac8c72a6d72ad45898fd515d54da64088b0ea6cf019453f8378a6cb17bc9b1c57709cd4d861be8352a4bb2e745cf8b9917262b3492e8b02a6bf16dc99f535d816200e2664c5af19914d2e58a8b0716264d2c58b5235a46a2e7a9adc81116114d66149935785fe0b329aac03900760962896c53322594d4e587866b16154d4618d839506954d3e58b934d902a2e529a5cee916154d262668466a68f2d7c7238aa6a68b2d847238aa8a6872054585533f8fd20dec032933f00750ac63e282b10f8137665a58add1bb22a8a648c4d319212fce0c48bf2a6832bbc6db8afaa67f1fa4125837aa67b2d3c5a38db716654cee44c85d6867f2d3c578833f15754ce60658d5ea66f3dbc53a48cf919e083299ac99324e54cce5818e47155d4a9e9538aeaa66302a401c532f8786289a996c81515514cae4068afca6530e9c1a753278e820bac3a4532587060e3c54a532390222c42990c811162d4c7e4088b129e8b1ea47a249f993f2)) (q (ReplayFast.packedGroup 6 0xc44d531584721e6c3804827904e1bfa986c29900e54bf601a80330e094b262348c0b164d4b163b08c07053210045f390c9129e1b541948f2121ba43dc1f381b5001d000e48d80029cbb125c72e8150a2d70aec8b54ff7901a302c59542358ce23fda001c003046a13643824d7390ca07546b9475b871a1d6c4bf8893019a0cda5edcac31ca22be25d0c10f09c200f2234cbdb0dda4b1461a885f25fa1b343b384690df248ec5d092a2a58b2f6c59852b18c963a7a5edd2c5261e1bb497e87670d9a1be45d086ed25fa1d9c36686f917b648e496292b10d6e48ec50792c90e861d2429987b3180e191c15582190fde4c849768085132a264c4ce8fad064e327c60b895f139e2b445878edb161616fc6d9866b1dd603343a852c98d6e1d9c3668a0f0e861e043f7899b1f5a30b45898aeb1ca22ad2958d2b125914bf6962927ea5cf48ec1a552df972a2dec7c787c0a593360c3208866a58f0df49478f3aa58b11a4326877aa5871e147a6899b185a203495acac715fa39445c64bdb8dda1dc45ed92b50d9a48ec37c52b58ee211a493f4bdb8ee211a4376927f0ee21b3437c8bdb1b064ac61638c069c6708843668e330df14a760808038a5230c6c37c834f0d9e1b449be528f81ae0d4a90fd309171d307e012921f0496307a945c5f509fe17ba451c74d114549de56a838315dd497656b838315e149462d78ed8a43f07bc01251eb871a0e4454950138472404a8f3cab5070e2baa376c6ed02a1462e1c5812aa2871e247ea4cd9864647aa5efc6931bbd11a60a884690d9a1be491d864317b648e41e9cc070d9a3bc41e94bdb8d9a1c343e684f5941e1d0a234c46909ea2f7c3f386cf0da21ba44d18cd90e262d140b980a317322e4c5ce8783173e27fc546864b180e1904200909717024ac46c1841525ba1fbc90f88671cb2266c2ae8d99140e30b4581929917b62fac37f81a7269133665ef86d109ea1b3c4d1817308d2301c32084011b06219c503925c97bf054437c8ba109ea054437c923b08d2283c92e83230c82301c1638d8307c2108c43344f5a49613d436886cf08d21e145ef8641180e191c2008d8310ce031c3f7899b132630b464a8cd9082a108c406882d150227cc5c68b7b13422bf433786711d5e1bfc38080a308fa119a66cc7e707c605cc36886cf10f52f7e27a86e90da21b3c3f384690c82301c2008d8310ce2f7c3bf88a102e6116484b4bdf8f0a336420a84231e962f7a66cc7e719b2462a5e0c437086a003a27ac1510df213d45d0c21f180d1f562db87ea8f5720345b044f582a21be4234872524a21be491d8a0f0f5608941638d8321921904433887b141e089416390c90b6a2f048a18427084a0042234cc0b1662492c27a86e90fce11a41ff8e170c8e0d2c05e837d194a48ba234c4f50dd21b4436787e72006302c385870d17421f5460386310802425c23492dd25151f5634687d497431b4436787e70fca479c86f87e50c9639e44408ba0a3cf022c046808702e618f46039029212e112c7d391e70c5913d627a8c0b166113d692581510df213d4928c219180d1f567d3862d93264a3c40692c889eb1c340a886f92476302c7a78a0f044a0b1c86487d510f643e431686311e4e004427a8435082a2f7a864c32b219148ee1118c068fab054437c900318161c2c3868225058e360c3ea87cd10f63e9c4c9899b185a08941638f4f141e48ec8a1841524a218dc1f3832317bd494620a8f4f045210d45efc80d17bd450e11282c70582283c1f084f5064605c48a1523b8a5e15f426484e5251e490c70c92c8a47316d48fdc535092a1d042bc9382a3df138424a518ba3161b4436787e7098e254c01d894906f63f547c65143849e0bcc0084bc19782021a27aca0f09ea0892657c00d195d43de3d090f6a25b49bc7634d2f9a5e0892863d0290be942c60088a7f21613e0e21191fa9d6b10949ce4dcda3ce22026e1c52f002133660b983e297431b3c36892b5140a19ac4d34881898e17d22c5c88107ce0ba415244fb86fe08ec66c44f5858e0f92263c6cf0da200e2180c3ab144d08a62da801102e218f20a8c30102a208a45fc82290602191c2ab84fb098a16d427a89ab0c7a193400a90c7098e162a3e7d2371715131e323855709f6131c26285b5045248fc38d89ab180e431c24b83c725c23b5c3f5831d228508a632384fb0aae1314603849704521f3c98b8be7057a208c42392e68f9f131c24b88430e32001c3e742298c8e13ec4d58557098a16d4180863d0c9a00548638497045205d40458ba127064c5a5d0c64709f626ac2ab84c50452301c863927f17ce0af49d442298c8e13ec4d58557098a16d4180863d180e49dc863906902a21004970817104521c7c3d5857d00220bf49c442298c8e13ec4d58557098a16d4180863d02e2301c20084c724ee41a40a887190452208a3e7d2c30f9e4b14757939b0dc1176e40685da8f9f2b2c5c48dcd15cd08a63e68ba1045113ee180815109f62fe43e748eb811606b42d0458b82ea022c2c544fb89f64dcc2598483090a191c1808151092e19043e78e4325d642ac75a92e517222d545a18b6516fe134c2c48dc28f9f13ec9b980150c9a12142da83010c7a05d404586e70b16191c27d93730de2301c93f88eb17ce0af4411473d9e1a2cc22d4cabd16be3944579458ba70649fa27dc30102a2) (ReplayFast.packedGroup 6 0x19045bc8b8f023a002c30387ef16be26544c9899d193e305c4af88f0801719045bc83b300921e6c9218b5f0fde26544c9899d1a3a305c4af8e5d0bae039c2ea81570992070400548f193de191c6038b4f05562ffa3cdd3c70b5e01240a8875b0766191c3258c07169e306c18487ef042226544a98c9f020630540aa47998f361e643c4846900061c7c38e915f0c820ecc02488f10fde26544cd89931a3a3acc6168c95182e350c6718d391a7a08bc502874f16f62d843358eeb0d7e135441680e71772105412c8afc91e319040248607137e1e2412a864b180e0aac3f789951336267468e8eb3185a257c67192fd1a7245a42bf85a30f8a1aac2ae82d111e126fe4068b7a8f371e6423480030e3e1c748af864100924ed452086110c0e1e6c3f78993133630b469c822f132a34746a1899d12be305c4df4a058f123bec71449bf8766047460382ab0ede0c24108827f136e2f9c4df8a051797031c9ad4a05993e2ffc5e549bf940a43244df4bff8cd63bac2df86af02fe1d425e5c9a721924da2520c79908d2000c38f871d22be19041d98049276a192c603876f06121fbc4ca899b1a3a30b469c9169045e29dc2d1827f0ade26dc3a3479988d2000c38f871d22be4ed43cc92708f37192c60d479993ee2a1432087990f36181c3f7924116c6266c4c9873717fe135426b8811185a039c58b8701045e2ee47c18afe8f371e643208b7d076601243cd876d178e07440ac8157030e039c3f789951336264c68e8c2d182e397437f8eeb09922d8c2898ce90b451e6e0a8864b180e0c243f7899b185a1c0437f822f099209fc28989b714ee168c2b787468f3319045be89f7150a13b43cc86110c0e2d4c92091fe8f331e6c3cc87810c822df41d9804914822a142768647180e2d4c3b78fc30fde05444ca8993133a327c60b895f1796039c7758b630b5e1d6c0818018979705540ab80bd0382170c35786b5095219c45e5515fa786492c00193b5278649c43238e93143a29844e98b1f16561fbc8a5899522be327c4fe53c78c9a2f1a9e2c2c7058609fa8b4c7891cba45a29e1cc07278610049e053c380061904433864d1d154f064088b0485fb1dbc4c682fd21fa1d249dfc5750f654ed623480030e3a1c7c9da93bda77201249ddc3a70812192c603821d06123af492d834b063e094c17682e708e2206c16653b788d2000c38f871d276e4ee61d384090c8e301c32692d1843a4b429dbc0491fb210243258c07103608741848ebd26b2496c108825283a7185c1d680d703a634ea9dac6410006219c7ec92a0a607168c28952118c0e058490884b1260548460b0921124994ece4db827ea7630e0c1af53af854207e29d6c6d503f14eae0c6818f06993c6678c9302a753204454b40039816000c5984eb1844e07b40f48eb0a74f0ca41f34fbd837a3ef29d2c2e907c532a66548e6a86c723e41b1539d85220f82845c0112115341668289949d7b0e9c10e827e80073af4001924aa58b38ec19587ea800711a400187191d7a191c3f79237132a327c87b880d18422d4287bc80d167d3af675e90f7273a4c3a87bc00321ee3af60018469258a3af4991939d8ec24e5e603862f0c624d2275ec7190ec2301c323862f0c621fbc4ca8c9f1d7a4d26200829925c21f9c1f352c5800611a496286470e324d2287bcc07261e0c2c3b090f708022692962d2c526454e3e59a866b16714e3614990fca6931fbc4ca8c9f26923af64088ebca717026404a86b4a6931d8487b8c0708020c2c14c8211269243244d9515d864a45728f7c099012629b426984f6943f0c8c21183f7143d1d963b291ee934b0a64864821113490fee1fd821d063a0d2a9c4c0870a714df636a90dd26fa003a8b2c1fb22c9478600b86d323c14e062538b1ea6fb1e84967421184220a5c16653798766075423c4eb19d6214b43a450f78da614d486e90f704513ac618e8eb100e54dce3f2863325c14d2616690c903f608446b48990a3df0fec1858299225b08741664ff7980e0c3490b40039816000c5974bfb8d220a7c00647cd8daa0ca45fd46bf8f321afa3adc6d30a6a47ba001c6471fee1c9c23487b7000629f44f78ac517062d3c32587ef132a327c69188111eae2c4c3e68ae104120e3444a8cc5056e1d6a001c00308d21c8c27687b7225a27ac53c8b4d0c822ddc8ffc7ef133a257c4cd8c2d132a327c75786ab0a8647fc2c652c99f5a2c42807c00d201d44b632084ed25924d223e6ce9f063a099460387cd053244b48c952c9a11a1edc3f789951336267468e8c9f185a257c6a18f57266e163435591ff8f32157c37f458d980e16fc35786ab05561632896c63707cd287e1f183e102d64c32001c4691fee1c8c9648003263e1d84603829908022f9c86489530daa0ca486e912d23fe0f9a001c003143e4d5e4088ab4943f1d84603829908022f9c86489490daa0ca486e912d07ce05c480740038c82287c00187f0943f0e1c1c88c0b143d000e001934998162c7a99dc3231f35000e4ce895f0c82000c04c8095104f1ad453a4003933630b498a92fd132a347432084ed0006081c37084a1267619ac33786711136246c26c8826a677302c59240038c8213b4001908d902242327cdce25180d287e32f8b2515da2a643358f9b164108d63698a1e8007266c616931525fa265468e8d43193e19ac3378671046a))) (q (q (ReplayFast.packedGroup 6 0x264c17a8c9f1a462c147598bd918f2371c1af841706c22c7c5968b270066338c3e290d71649371e5788acf1b822a52005c00300161cce4238da68017002c13ec7e5180e18cc509400b8fde000c323863b0e3a371c97287331fb2000c603864b1036207c10e81511f864f5404585a3217208d4041832106a20d2c068827d00154f5610e883f27a74b7422147339fb2495c3ad928b1e221a7c6098039064202c476d863d0e66301c40f821d25b94b964c98bd90006191c31d871d250e4f4c4ca8d23250e31e45828993182e2f644cd8c2d0793327c5938b29143a29845768b1f15a62c849728c6907914f4e9458f1101ce10549e8c35f15d9371e00186470c761c7441b8dc7180e207c9e7c21d26a1371e41f8441087e20dc40d8dc71d5a020429980870c7a02c40558b1f15a636cc54c8049074206129e6c39702294f2e2bc8575092a021a9e4c8531aed4c6e31e92bd263525ce3d389729f2315e47c853c38162492c1b253b78d9e437c29c8e42a35f18848d753b585762f9a9bec21f1f71238e27188e2a6d74dac5898b170f062c529b9c7e70dd20d2a924c6cd24914c3e2998a1285533ee437c82a90599029e0538bb4a237446c41d52db89aa2ee288dc2f10b5e3efc9458bfd1f2229fa86cc1af0372055a053c0a70eb238a415687c29d270e9c10983529d230e9c96d43c9894227f41c18cc507923a42711d28b11c62a2c2708e2287df0fbc79f4681861211ba31dc0030c76495488d863b0e16000c86c86930d0237e43d2877110863884603864b05863a4a985c7a5086220f288dc63b0006446c92ac8430c85446e31d870b0006436434986950d1e1a043b888431c42301c32582c30b3e1fbc3ef899b185a446a86cc63b0e161bb400187710c82210c7138e211876301c325864d05860b1c2cf86f90fbe1f9436787a52156094429c90d8a497153431e42a98da20aa2924c743013e1be291ec43b00d147fe60387791fd547ee174862f2325389e4218e268c77302c31d51ef94fa47bc5325169801e00444a7463b800618ec810cc070ef2100471049658d1e25948105157a2ae2cea31dc63b22bf2c14708c815165525962d78e1125162f7c85587a512c944868909254a2af2e0c6db8b5ca243205472f511b8f021e94048800f001a00448ef8c991321094612880111c4541b65888b0722422c22810c5af0d1e38445ef90ab0f4a3efc858501f887e20e27dfc68f037206d431e928b218d18ee3b0863a9df70ecc23b4c5b88761f34042463b8c761c64001879d18b619045ef8c070c960c2c749c59f0fbd389e3ce883698b7210c00147238fca05cc62d90c88c77000c391863b1d261e74428846926fa3bec8f08db917be20e420a84311c4d3bee3ce885108d24df483685931b7220e420a84310022389a749d157000518ee31d8c069b8f1b543a1874103ea371a31dc0030f3a18ec4218bdf106e20e434a862f2572020231dc0030f3a3f0c14c8be70e861d1c299863b082a10ec21c843d1c4f0034985463b8c7642aa708c68f106d11a62198695107908d62da823483cb040c01c400b8c42144a001c003001611a45c9871f04aa07947df8b9d17321e0c5c5874f173e29244ff87ef132a266c8a58d1d193e3acc616823f24f61f0c5f584a1055a0bec0f188df11c22fa44658c0f041907969e381e4982b01241d9860724bd08fe6168eb30f1a1c0416887c283cb191c0058e93173e07945748aaf1b662d5a0f2ce931c4e1904234800b173e000c38e871f173a2e4c3258c0718360aac18482111df62c6c6d38b8116ae1fbc4ca8c9f15d2303c08e899d12be264c60b899b185a34740a88b8b149227fc54681e5253216f42df84a1017a033411f8b6718d2268c7ab8bcb17de373c33683cb17d22ed411ec23d0e01268e3a885d687971e343dc9021176908fe2d7875b182a268a0f2cae916ae1fbc4ca8c9f181e348c68e8b8b149227fc5468fc117961d5c8658dcf017a384457483b300922d5c3f789951a462e2c52489ff24920ccc25083cb17d20794117823f04fe2c0c4db8be71346040480f8f229df70a644d28be713453a4e9db8e2780162cc25ffc0c50e5d002e234800b246e002c23480030e3e2e243208bff0fde265464f8e27154a2b7c3238e5d9b822d32713cfd92772219a5ffc00b08d2000c38f871d171219045bb8b871c4e04744f586470c96301c5a68c1b05561dbc18482110fde05444ca8993133a327c60b895f17fe2d742d7875b129e26949914e2790ce20445888799a78e1e6a005c00b24964f1c3cc4bcb8dbe1cbc36e47998016054400184690e3e1e645e54c158b5e0c9c087928b0c6202ea5e5c6410006002c433879b261d28163f88995193e34747138c150db9002e9da800b1796281260acc0f0e5d2f2e3238c070ede2f2a502ca0500164ed43238bcb9d262f2c6d98f30979720345544a0580164ed423480030e3e191c3258c070fde265464f8c1518362f2c50288111b432b446e08a96940b0a645f38a04982b19043f789950c8e219c3cd93a91a22368458f4a4194ee168c2b78740940b0c2410880c7134a446c4b049a5853243223cdc64b2356208a005c00b0f36492a4a9cc0710360c2423848f185ce07bc129479b8016457c9e3846900061c7c0a8879990222c641fc8c0706124dcc4d286d323f5002e23480030e3e1c748af8799247a) (ReplayFast.packedGroup 6 0xc244a98479085a0762880d295001644d438d88d92202370a92bc8591b4e49fa929cb3917922d6a89ac24f0016190489a52459f5a2c4a89ad27f1e563dc67d68b0497ff186c7b848d98016236438b8fbe91b323645c78c0b16512366005913517fe002c7ff824f11b2365e9648fad1b2e2c2455a8b0700562a5a89ac00b08922ffe38a8fbe88931904127844925912f965748b451d722b32224d2a31f5a2c2c5848b0717ca2c3a127c00b0c822ffc127871b248a370c2249134849f093c6e1525190222e4a89ad10124a505261d7923f10b24ee49dd8c071a1e052489a444988923f6442b9249a52a44068808b67168a2d5c5c08e0989a6162470451018f1220445858b0722022c3a922c00b075e1c6c47d864b0c9a301c3048e9f25a148e63c48b1d164244045925087a2fe48fc42c83ab0c9a10246038d0720eb0b2489a90870695093e127927e9e1b2d847758b7a97ff002c224d17f1f7d093e005917f049e3f6479587fb10ae112440ecb05103a2c924ddc811160520765988b2115da2adc7e98f0d0cd64912224cf2b1fb245fc18d8bff0fca16dc2da844913761db45e3881d20ea0d340f380d71e3945fe42a916da42a301a8b4c71107321b9476c5087815a03827e1c38122fd0c062d7830100153efe9908b9c9e030bb41294ebf96ae328c5574eb7863e30cc3f581f327893a9e41d8837253e293a660c03d010e4c0a374c7850f062e62372c6e90dca4a4262cc00f2519279e4f386fe8eb70c7c660473f8d9a1be491c8223043643ec299873f24f23a9c042473f8f66492218cc03918b10c0647d87f9107618ec41b8fbf14be0bc485842f3894e2d12127c7210b5e002c30285ed09c2138c78c928b24ae2ffc34f87eb0c661d6c12793310e721cfc180844505e60c6416082c306a1307e220893914fe3162224c31b183e316484381b924de1122711c00d22d137364268d769b874c7c5c9445d81b60ec4309845c86c737bc078838506c6252a61ec6191ee1309e0f3803a91f716bc47d85ee97ff0e6434f831b1d8a1fac04786d326612f963358e1a97c731447844a2b802a044a4feca2b1611236630085af11b223ee2f690290c651e4e5a8879316ad18ee41b863b107511a6909846891cf0dfc573463b9f22293a319c8fb0c7917961c283608a73087c166450f985e4a220a8cc070c661dbc95e400b80162c640a89260877b16fc0c2c0cd17fd05460018733165e002e31d800b02a21bb40c287e5184e0f24603836d8efa086437c42a9902a2c120c2c63b0552000c005815125d60614708936a830b192c603863b00160614909815106da3b6418d8223081e1b3c1a8831724d218f21b6c0030c76002c3208151030a191c97582a90e4a192c3268c0705561df41b687811f4e26544cd8c9f1d6630b47088b0915a2303c4e78a1916262c5c52e8ab5161e2c2458a8ad116164bbc97286eb118a418c0668be286db484c3768f912516388c9eb810909fe373492886f91e9e3e9c0fd89951a462c7c5698e5515310aa6001863b0016054438986ed030a4bac603864b0efa087c37c82a906c90c5e2ba853885533e449db426b84424be20c2c63b0016000c0a8826b25d61bb4603877d06da0aa40c2840f04461be43f386cf0da24dcc41f835107864f4c0688082830b000c31d800b0c820544376826b06da0aa4323864d0c964bac1de87250dda000c41f929f0b460614960863d0a72005c3678ebe830b000c41f8015278614e4275863d235e2f940da818503b6143c0a942a9980e1df4326864b25d627f486b883704a20c5c40f817505524b4c75b436da5d61c4c1b2c7ef133630b4952426b80063f0c78892eb0c961934135872525162a2c31e836d253e0d921b6cf1121ae043c1b68dc3187a00e2135c837103e206c3258c071e224bac3768713043e1be496b92dd0fce1b449db8dcd05524a5c13d826b0bca0dda1e4c5b70b6a4a0c78041518c761c7438f800b000605444238647180e4c5c20593bd0fde265464f83c911ce1fbc4ca8c9f1a3a20545718023170a2a0451e916d16a14f5e7c88364a7ab103c9e752e58b7e2c2296bcc07106e3c447e1881b27a5309e0018c2725ad4a7e045929ea5af000c0a888471afd0d969458e230c0e0d9408950d7887e20fa7e1cfbf1e2127f6220883e8793008c5888a19162e29745848b1515a227f48a541758116005429781750c7905468af800b8c76002c38f87670d9a1bb437c923b141e1d24319863b00161c7c00192eb0d9a1d9c4b986ed0df248ec50787430f523e9c040899b185a1e045f387eb24022ca455b8e5115d9002e00586ed26fa301a005c64100061ccc00585b70b6a301c319876f257a26b2005c00b180e1dbc1e487ef133630b400187a70f5205443c080811f8608d426490b98dfe2ca27e1d3070e724c6a3add28b0eb6043453f43c98c8e000c00587a90f4e18ec38e8fc3223642e458292870fde265469183c8a17320ec820c44101011d6e3ad803925153f0e323800b1f861fbc4ca8d23160a410494383c998f21fbc4c98c1717b2266c61683c9132941063f7899b185a000c4188c070ede0544326878121721fac59490410dfe132411a50b98fce1ce496b826c9f87207c0058003180e1dbc0a882ab0c8e1ea43d387810c761c743ad928b01ce29fc0cc810d0222041c01c928724e6078410889951336)) (q (ReplayFast.packedGroup 6 0x43824a9c2cb12a53f46212939e8b170c742c5446b88d64db2410c8211fa146260389188a21f01b48874fcf873e3f3a45bc31d116d307e1788c1ea4534b1c7a54bcd80e22f327f0c7e51fc1486e2da935e9c871a3c7214f8b9b3e3e2a78cc7e91e3148462d3921098b71ea462d4ebd86123af2440c7e5110146d63bc92caa26b0c7c8da4ea58b4e3a9282ec39b2435072e36a81caa00f2144985436d8da20db22a0c3932509030e04680c288ff150423f4d958356401a2f3c5e71b2927c624289f085970b2c82e5131902a2e5c4088733173d446e5f78dcf176a08f45f449b9876626e2880d06309593fc63b38ff0a18f02dc5974523819a3f9211ec78d0479120645284810baa19a42914fff90222cc27bfcf57232a31a46e78cf70f2f1e5c75fc2410e0126068ca8981179505d636687670de63ffc37a40b7816e05d479593c09d4f1b343b3923b0de902de05b81751e562cc274acb83169e2de45c78b8d0a1a2cf271ec4c92261365e5b18aab24823dfa6c1d34715f52e8630285ef174217b251dcb5714762e725ddcb251656143458e4a3b97162d9c5c98b811c122d1240ec81d171514363a789868843215432084210a1a186c400450d90aa1d844118c0722fe190421082c3058e0fac6058b051f5a1f8c286837d1ff6204475f450d90161434144459f90aa360c3b890c70d9e301c16382c31d4248a43f144218c9619346038cbb10460b0c18bc7e30d86167a0bad27f016f002c4208803220202dc7ec83ab07323a9a05bc841016e3a046cb884110762f5c05b844117fa002c40191cb1eca3a044009101062e1904527861f0ade145424b81751b060fac582884110060df49b88ad31d2a4cb20bac64d02e902de00588411002440418b8bd710760bc420a80b71e56110c325864d180e19047568e8b178e0fac15e8e3d0e72353c210861b165a2c7c5948b2717762c92210cb21163e2bb45698a3b153102de00588411002440418b880310762f5c3208ea7149e30d491f83b5076e36442b785750ab6012c30f8515016e4b0421085b50c7944066058e2722bd431e32587711a9d3cd679a8b46862f20dc31d883b14be1ea418b50b1906e20ec5ef87a5062d41b62ac822105120a1418182528ab3086c2ac5065909a200a51dc0cb070228ea6d1c61b1b453ffe2a58f81a64e027c3a44f718772200a6cbcd97106d3c7694f883e9a0f07ac37a4ca390c618647c04bc990962002517cae1158a2a9c0158b3c879303c411d8cf4862f16bc30290b1036a06e4863863c86030b1c03942518156061c070424f937e2e020a6c55b0aa61f8a005c6470c82002c0a6870f0e12093c18088411b060fac224871125d61bb441d8bd70f02301c41082c71f72419437c8a4f1d4e0f243f3857506aa18cc047837d074a2cb45178b2904a20c5c5e48b0e862f0c5c5e4cca326590c5e5858ab5160e0c5c54b425196662aec5a385a5153a134c1284a2f95c22ac456c8ad515ba28bc18bc4d30b12094602089e6829b1904005824f17ae1e04128871b0e2e0c040a68b29062e2c9c58f925317772c747048b20862f2d8c5a08b5317922e1a0a6c00b04a21c5c127871b060221045eb8781247e0ed46d3874d100a187c603882106120b2423c814d04fe08bc18b88d9962620545c643178e0225c48368815170a2d446158b3e84a3236400582510e42341c18b8bbb15a6186c5938aed163e2adc54c820906fe329a5ddc00b049e2104402837d11b20944683831717ae1c8488d883b253e3a9c3c0864b1d5a168c27584210a2600fc5698bbb165138f698d87e50e912eee5938aed156e08ec104825d1776394218bcd07049e002c5eb884104a21c8441d844117fe2ff40258d97149e15d42b7864b016e4b0431e85b508420c5c3ff8512862f341c582800b049e2f5c3c0884111b20944683872117fe365c41d8a4f0aea192c05b911b1c7a2ca205bc0b7062d38f658f92c10c7a3c74117870112e2327c56985bf01964cb26cbc83b08820bc43d380809a0f0944390824f0016210441d8bd7247e36443268da70866293c2b78c0710420b1465b87ff076e012c28981759a6a16d40ba4cb7900a11e430d81d884a32364005824f17ae210441d82f10e2a0a9c7138c0b0f9230ec0278e210c9619341f582510886304c0d781b5062e038c4e087ff25a92706402814f0c3d0c5e00a85b7062e18f2128ce3d088247dc935825114fe00344d987e9011e253c4c8894906fa32da46cc24f001621048bf8fd90c961cfc74f88d902924d4475348d98016093c420917f1fb21cfc68390871d4e0e64878473f8c96301c74f82c91045093e320800b049e4c043888f710e121bb493f87670e7d11269588d82849f190446c824f001611244e0871b0e2e23ec60387ff0ff218240268d9725062cb26cbcc070c9648fc60d83090592254c13f847925b206bc03f49c1889216bc005824f1b2e4a2c30286330bda122c2b88f71247e21646d389c09b2f002c224824f11f618246cb481d95d22d14566802b155d112600584490e361c5c6e192491f7d112646c824f0016112438a924524fe3cac40e44498892370a46cc641001644d41d1871b11b2093c8808fff11f61fe4603926125072c9c5988b2926b64da40268b1d0f12129c4c3874d10464f141178d3912e2327c2e18d1101964ea2930cc070c9a192c1d1923f1836) (ReplayFast.packedGroup 6 0xa84009831d07fe423c89a83e702d62f1c9ba8ef11d6139fe3f6842102560c6618e831907fe39fc70b834b076209443f58ffd19f616dc93c8083089539fe18e8e2f044e0b247788e249c5f087460343199eb23ff401d831883471fb421081a3025516662cc87e28ee71dcc7734bdfa68a11269448a9087fb0c741fe9077069a088c06b807283470c7422483ff03460f4c5ef881b0c961934603923b26ea41dc2db817321921fec67d8291257e1bea5efc3ff063a0e6497343d38d9a3a9a095c7ed084204ac0d183d28b3f39fc4248bdf05ae477a1e9c3d316ce04ac3f684210b3e1eac36687670c86207c603829925c23bc4602c63707c90f4e1e98b28913b313c26d43d38fda1084095889d0f02167c0d18c05173a1e14366876707a530160d1859f0f021b643c187890dd23cdc36683d387a61d043a1854b05320a84602489d82561fb42108b250b3e068c598880d0cd62cac1e98e8916390f4e3b386cd03461c3c37984b307a521ce84b82a48f370c8c1b9433989a63c2a17cc4d50dfd0b5e34a82d3887a20ea0d1c8410c8504ae5698b27163e47fc09587ed08420f1c5948b2116622c944e98a1d14c22cb47e9866b0f362adc1048e2f12b626244d78873105a0b4c3ac81a3019a40d4357893f03020ce20d1c2090cd63a1c26a84d717de224c6e7890107e2068c5da931504720b5c4b88979113a348c8008be8834706940d18eeb128e252c616911f219d0b4e73587c10f86258c4b582d305f2305c6588eeb206a069479f4e2f8cd63a1c26a84d70926331c4a28db50ed63ec492290351dd64c54462888f176a03d4438479b96422ca48ff8b2d163e2c940958b311fa619ac74384d509ae48e453089d30fda10841e382550f36256c4c489af10e620344168b2b082a45cc54c80cb1dfa38bc3e18759112624041f8889126762bb2717c2d31c5e2fb277ec1c70d5d38be105876b055e25b419cc8ef06711e6e53089d3128a36d47758d3901ce2ee4117879b15d936ee2698a829903347464f92448f370c8c717412b964e2b4c3f6842110821e6c9e3874d23fe2c7c5948b21165a2cac3c18c81163a04ac55b906712c631443808fff045e0c8c21c8bff1dfa38ec7ac412b96522cb4595878319022c74420871b214620244018aed15320df407880cb181236ec32f849717ae20ec9098bfd082a293c1af856f11ee145468a803f0255316e01a8031006633d233ccc5b065605cc33c52ab887610f404051738c361c6c8b942298a6a08a262dc7a9053e316c36985350e95495e64c86ff1f6a135425551ff8fda108442a91fe94d70c8c1ba8a6b06f53ff63698ffca4a306141994e458c32379a50bc615142d10862108b19255639142109251163145b6204873f0695421e110855905c13a9e3b3923b1d4e3fee37686f885c30a2414282e104a539162108b2e9c2318bc603881b1e893726421916c884310847088dc902934c040a490869b932b447fd80b715a21a4c34a884d1b92406c41c87a91c8938467088b04a3eb43f493f4fff956e4a245764e1188423ffc4208e109bc70ebc6f14e1195a63f64708513197722faa08ac32702293b0621f8ec08843108458c913123e9494642388151b4e2e5a8fac421165d431e1d091f4a0fb0ed438d880a9e6f2e2c3b38b98884319042104e138e3620024b4c7671fe2027c3a147e18fc225a43ed4421a18e108458992510d261a540488b29109a10c441c87a911b11086863842124ae1a543498c0b0cbe4b2c7098b0b162e2c3c83e8f37076e4c046498b110c3609845834f37a5ae19340ec4e1398161a4c34a92cb109a197c79b92c123be10c441c87a91c254b061db93011926186c96092c725a2422a963c3b71926186c795884d086220e43c08e8709a64b1a968c00d0022003c9648261129d294e2188a529e6f213434a86930cbe3cac3268f3725ae1ebc41c842f25a2477a96bd23f109a10c441c82e525ab0b2c23a52d19e5a30247cc52cb909a2c247f3843110721ea49b8511d876e186c88e52b19b822aba94bc4311d813f9e0068011252d3b0642487a5107110862108b0494c7251c2698ec0903320645da44219ffe431c2108b1f0cbe1a4c34a92b114c62c82286c7830a19298e5928b2d010221045318fe71c3a2c72531cb2704c22c7430d8bff101220145768ab7102a0df4104823b16561ea441c841506ba23cc47a8d1d19d630b45318e6aa5930034008800f13214b069608b86a58f205459f52c19c362d02958d0c70d2a1a4c58f865f1642210454c808118122bb45338e10a54b0ee477c5297801e26ca6eec74f1bb947ee3c18b50a1471c6c8514421960a47ec1978fad0e2e108493f51fba18e1a5434980810f4a01a48fd8e108b3f2154384859f10013dc642a87171ee1347e38a861b1a3d4a466078bca8aab15542d1528b8612087c4dc5285897601ca4bac6170b3a25d2863c0b7163244c48634d418b323502922cf570ed6489e81a8bee8ed71d643b549f9809227e2887c641248942b600990aca1c329fc91346e780264382372c6e70dc920864108e9a880f101c88752838ede4d227f0c6d31fc1482e1d6920a8dd31edc374410b864e042a6cfc6471b3d498642d92151b01492632a8c1aa44b0d7c07c80f7244936764128d9c93f318444fc524590b24982660c037198142b6856817aa44f019491350e1864e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86437a522f81b60d4a828c30b05120b243ee4c83990613e27d3d22f20a23e9c5975051932a266c68e8eb320a12f3e3a78bcea4730ca44de4ecb839a3b2a917cb9b170e2b9444a8ac8a0a34b7c3e08ad3164e419c8288ac0a42f019c1bd4d078d261a54008432d801a004401b41db8322076a0b3c6cd02ce05bc3b48d07065947fe00a8017065a3b7a4f6d29f088601fc4f651cf81a6173a685c60f1a1546a61e48f2ca2ff184c86643fb875e0fea709c60f1c2531ae3878c6a97e3003c42680110dae3b9480780111e5a02443d78f9900322684944883904760e145f85139885e0e7c7af43c989a60f22621cc431f2a089403884c0a26b215c40051158b6a14d4547510fa756076a87bc5530b45433e2258872a1630ae41525087a2d60f9a7ffcfff16a121ce43983e8a0ef4ac45ab4e7982e639e2837c74f1591414e14a83e69cf3492c73c503183be06fa7ffcb7b172a3ffc5c250018022003c49b41498c9646ac603864d178e0a640a44fff95062cfa37bc6f723521bca625c3b118950f6e31e817307b639143f54fcf8aea3b1431e81731c8a4f2a43dc011001e21ea7d8c2df07c13c2e36786d10109391636786d1010d236e19588da8def1bdc7ca8a0f1c8927a618a8253042a07c44f482889cc33cb48ef92c90122406c7cc900f01e2032c1c080410476380a6c3cb5d16762e0c57c8d871585391619483e099d32d5c5f28b8a97fb0b24115489196ae2d9c5818ae911222aba517ca2f23d121ee006887a945f0044006800f23be4b2404891cf134102de32080b6935b0edc0ea8e4492cb1b3414c87690e91212630c90cd0e4220023ccce89045328bc5c1412b8112022c11440b78256141c34780b710922594858880085af10a441d40b78256141c34780b70d1e21045eb879910760b5c21c8a4f17fa15d473049918b5e323489483db19d1141e283927f1e560f4a2cfc3070856167a4c1c9f3147a2a046f8496193d628d453c8df0926f00f401c85f48fa726cc4a48991129e258401589828a0f141c78583d3025616bc42c8f2b260220847d792c5084e109449b86050fa64c144d649379e1604ac1e988591f5e141c41084270b5e4c0479592c50226109449b84c90bea1a349d1800f10f721ec8f4493787a63cac91783d3181648fc3a693011e5628ec3c292371d2a24dc87b450787a6141c0954f59870239524a9c6050e89141e1da8859247e0fe47d78c0712a60c242834f0b87a6108c410812b07a60e7c21183231f26443a182c3051de309241434ec58da244e2758d3a507cd131e2f785ed0206138426391391b1939fe3f187d905ca0c423e9cd8d02261f4a730c5af255e18f271dc329206138e642a90a6926316bc2f685ef205224c26cec5190a2e15442d14ced876233b26cbc3b919d935be38883af210d358638881749a632ddc5be8b391baa2dea40ec81d16ad0f4e1e98cefa7822cc265bc19501c930361d18ef8980b33bc31e4a3b94762d5a286c50d15e12fee5538dc115c126b62d785ef135a0274089863d011633ba537c323086a29ba286cafd15f22bec57b8aff0a1a2bba5ddcb2d17762c9a5efcaf915fa1d3c57f4a3b97262e2c5c08b9d168a14345cc4a27843e1bea1e9c3d3138b4a8459849ad8b5e17b42f7848b1263027431e4723821235821e9c12b07a61e643f3893102e6207c67483e717f61c8a498c6d50da626b21e9c7990b5e1fac1e9832b065226b23d5c6051c2500ee01c803b06ed0f4e40d93971c71052660292e082571fb4210812b07a605222cfc47708e2063e0c781d8829305245b3812b1e561eaa283c479084e27620a4c12b18160522127c8610e2e35ba0a4c24f029204aa127c12b0fda108412783d3885221341fc864b06334754410424f87a6093c1e9922f02561fb42108859247e301c162921707a60c642838ae9171628ec2cf837d076a0edc3eacacd138a2aba2cfc859247e301c16283f90c9a11c42138cb68a0f19ac2cf83b5076e208420a8e610a0e26bc4a28d828a0f0edc1da866b1cc2141c4d78cc7128a36d46068fcf17be365a2cfc85907f211c423c84150382141e3358d311cc10f4e795812a86334c0409541a3876e414a095c7ed084204ac28383190b3e068c78587d48633141c5b387ab02561fb4210917f07a624c418c86d31de124c61e9917f0daa3ac2283c12b22fe068c73f87ed084204ac28387d5863a0ffc42088231d2e301c39f82bf21924dd2283c5070fda1084095831d07fe004c3268c07042e4dd2283ce7f03461fb4210812b063a0ffc3ea8e3b0dae123c7ac850702e205ac9ba916b044e423c03882c9082a208c917893108962c9404685a31b3a289c05e85bf126a32546288e6117262e745cc8b0325122b32730c66b1ff9367683787fd0ff614646ce8a3a9263068c73f8f590fda1084095831d0faa38ec1ff850702d64dd491781fb0fca0e640478ec501ce02f449892410b7e24d449d8c291f622e2c7308b989f63305c4068f0c9eb31fb42108f5902551f563f6842102560c743ea87ed084204ac1ff8e7f03463ec428386351c593ff63c2882c8a0f0c742c583e700e201b48b585069f631fb42108f5987fe0c7471792469cff04ac8bf812b1cfe3c2e4208fd89cff1fb4210812b1cfe1b4c36a8ef1863a0ffc60389a51c4a00ec04280830072445273fc1a30fda10840958e7f1d63) (q (ReplayFast.packedGroup 6 0x411c07a8c690a7e08345408b8516562b8c4348e81206a175c2ea820115f908363f78993182e411c4ca8c9f19aa2f644cd8c2d1d661e0c4fa8beb05f2338c0f18b27113e175c74092e915f20d6c91241e38fde266c7598ce3132a327c68e914b0e9e1d4c0f187c304ae0ab417d8bed11c240d4465820c81eb1fbc4c98c17208e265464f8cd51a3a29f45c68b8315c219a407a49818d9a1d9c98e8c06925701244f6448189421202489c31b06e64f341bd48c9863a0ffc31c489f8cda21d448a91011d5d21a65408b7b172a2e14571866d248a2ed2334ca7d171a2e0c3a986688f0f092c41f4669971a2de45c18ae10cda19a43aa90351be11a5632382cf16aa2d2c5a78b1f0e66302c9758b5106ca2d4a349c7a518711a3e53b92068c734b5c603424b8c8e02dc12540058fde39644ca899b132626747578c9f185a305c4af8c4f259616fc2eb85d51c8e115435780f909ae05fc4378201047a0012125c24b0d261a540078d07001a18e400c8c0b010118e612586930d2a37e40488639001e341c006803d006e29fc032868f23be191c32f87b70fde264c60b8db725920204975842f06de4d9c38f839d0c42367231cc6470d261a547f3868f23be003c683800d120e2374016865f1f3218e400c8dc920360e0c3f989951336264c68e8c9f1a4630b460b90350bae03dc07c808125d6388c7ab8f7f130118e632386930d2a3f9c34791df001e341c006890711ba00b432f87ef132a264c64f8c170bae175404092eb0efe388c80d9035040303dc26b84d501f2119c3f7899b185a265464f8f5704021e343804343806221a2125c24b0e660d0a235c7671ff63fc21a1c24b0ac611ac323865f049619e434784210fde26744af8993182e26541678639006a2c945908aed1652175c72380f909ae0d0c64f8ad3206a21bc35746398c8e197c347824b0cf210843f78993182e175459045638c8e2c7a235ce1114cd0d0e7088fd88497092c3478647068618e421043438d1e0d0c5b0824b0c724d0a1a1c24b1816092c31c934f0496197c167856325d61fbc4c98c170bae039c235899d12be4cdc2ea9047132a327c66a899b185a1e1c5bd8b8d170a2bf46348f5704020d0c2df47878496039c23586390e0511ae42384310d2a1a4c80f893905ca0de46bf864d08d64b52381cc17102a2c4c26a87868c7310c430e45638c8e2d2c5a88b53169e4bac1b2c783169a1fbc3a7914b132a266c68e8eb3185a37cc3e18beb24ae0ab412b891305f5092e595824b05510a6e40a8b0e849748f432380b70496191c347870284971a3c5908b2b165a092c32f829b0fde264c60b85d701ce266c616831b087e0dec1178beb16510a6e2b1865f0fde26744af933706ca092c2c6881515d610ec18e829b0fd63e340b98cfa8b1b1fbc4c98c170baa175c4ca8c9f19aa266c6168b2918d24b6c5f545638496191c32f8b4f0f063a3426b84d50fde29a44ed899b132630b460b8beb045e175c0738bb90ac62bc21b2c68f16420d94595420189aa03e407b911b12121d641008e2886cb191c34787ef1326305c32f8b1f132a327c66a836509da26744af9337133630b468e863916fa2e3c5c38c690ea6163231cc6470fde264c60b865f04962c7c2eb80e70baa265464f8cd5133a257c99b899b185a18e45c18c6909aa2fac5dc822f15f2158e18d85628c73191c34787ef1326305c32f824b163e175c07385d50992265464f8cd506ca26744af9337133630b468e8df3092e128431c889f063610fc1ba91f9072e1c7c310804b0a2d227e40a878796262bac63491308497191c347824b0e0718e4210424b84962cb2146d10d0d55092e347863924ca18e4323868f0e0618a432f8e3f051a1fbc4ca899b1326267464f8c2d182e257c66a85d5266e2cac32f8c170bae039c26486950d26374c5f584d709aa20541178bb915d610fc1bd824b24361f9c193892d096618bc24a4703a6e22c22371c0e716522fac26b84d5045e2ee46d28aec851b0a349a78ded16561fbc4ce895f266e2c7c38187ef132a327c68e8993229637cc5908c17208e0ef2146c2cf08762cb456983c70fde26744af9337132a327c68e8825051a2d444f98b85206a1dac7ab889e851b1fbc4ce895f266e264c60b899b185a2c7c14689eb16ba2e0c2ea85d717d6135c26a80e7177208bc6d28af8851b2c8407ad14b04061fbc4ca8d1d0e9e1b8c3a987551be60f1c4c98c1712fa327c82385d50bae061481a872f1b9e03d4464892b1fb60a343c3847e9c7f191c347865f0c7210843f78993182e4482395c0e71c7d11fe395847f0db918e621d861d980e18c430e429b8fd218e414d9278a5f32de459c8db716b534c66988b4aa5df04b4526414388ea050c23852e793b211d2602cc050c794b9621e883e849710fc125832506f50c161d080490609418652a906114a14b7e024909aa30f0b2c8c352dd811614cc54751b98e2646e28fcc43f23f13a0e9928e8315254b6610f8280980b15c42458c04a57f484c95f498b8766262a96bc43b27394b460e28f3e8ac710fc1bd447f8ac611fa965c5430d554b1e38f804b0a29382e3c18beb0f860ab470552c188621ea441e52bf836a20fa7dcc2231f7105be0b7863ca5631624158904319e23ed437f82d11b9e134467b52af99322d6a925c8471cf9491e1cb8374a47f087414142198da2) (ReplayFast.packedGroup 6 0x327c66a8993182e266c6168eb3133e2c942e98b0514c22cb45948b27069236bc17c870104822ee47ab80a6829304ac07a80f304961e1c7568469001613ac0a487558d9a25a20a4c0f50e662bb432380f50496389c3f7899b1ab204ac005873301e642f40a48415164a2cb45948b271b762c749848755156d206611d825e88d303d413ec7330ac5052613e863c825703d4079824b08d20d94657812b087a0524972446981ea03cc125881906ca11a48ef843d10d10d963d38365106d21a6894883f23be04ac0a4c17122320524041873b11b5206621c933a88d303d423487a70f0203cc1e38727104a18a43f785a51336264c6168c1710d210f440c809090d3092c07983c70e4e2094314883b113e21a440cd08b1f320034008800f0692174c48387010482206244fc09110d304ac0b891190106301c40f89a488d3092c97280f501e61d4c41b808106cb14cc603881b05321d1a14dc9b903ce094a106caf307062b620f1caff07062b9207ac24b01ea1d4c0f18c0b269d078e12580f50ea6499432380f3049603d474092eb108e1edc234875308421fbc4cd8c2d041a15744c98c1717b2356400588d903c62d445bd8afd170a36ec2e98b3f107610549848ac71d022bf43a98a8113e64bac42386471a8e20dc3aa878105f21c04233922501460df41c18a8f15c61fa48b641e38fde266c61692fd132a327c3db878317d60a6c1b28cd506b62f7c57c823f03c50d963f7899b185a2bc43cb83648ea7211c16b420da3be3e640488fe72116003c006801125fa0d6c4d040f5965e03d4079824b041a1c0e596860d18764102371c60d0f5d08368af8b210c8e03cc07a84390f6e092c4da92130e061ebc2ae8b290fde265464f853f163e2cac37187ef133608343a98b268b1b1fac2c6863c8ea71d3c11f470387fe423c67d816b02e6244c63881ef0d2b0aec15240f581ea2cba2c6c1731c8903d659580f50b1a2d8c81093428b1b0aa407a858d20422bfa2c6c0f50b1a2e946e48b2c8b1b03d4381858d0a7e1fcc4c98c170bb21fcc4c98c170692174c4ca8c9f19aa266c6168d1d0f2e2cb45308dc924aa2ed45698695164d1c0e8108b8e8b1b191c5a990211bc903d607a8b2a8693135c1a440f58c8e03d49a18b1f0b4a0a6c6e9835b102a2baa1adc7ef13363acc3c18ce31326305c6168c6905f22fac4fa8995193e33542e9824117722ed42eb88cb113e1d3c8a58c811c1503d659080f507fe0c74323835b0db22e9c3fb899b13263acc6168c17163e169429f8b2914c22bb43c18c9905f22fac6348241113e16321adc647163e1fbc4ca899b193e30b466a8b2915da2c9c3c18beb0482078a07acba50fe626544cd8993193e3acc6168c1701ea1b642b18cd50bb214fc5948a6115da27d43c182f917d631a41208bb906b51b8e41f8c070b7a43a424b8fce81eb191c5d287f3133630b43db824b0c522c7c59480f515da1e0c75f4693888249ac8fb928c8cf33cfc3e246398636041492345d9806a00c42ec8a288b4b00d4018910b1451140656a922b094e2b7a240c4a71abd0efe2518df0859f2d545a885a5179e2d32100cb4b17862dda079c647016e092c3718b2f04961a4c31c8733165a092c04682010d2618e439987a921ae1204788841505da0b8c2b182e9106e03cc381875310364ae429682cf0b5e092c00587ef13262f645948aed26122adc2808ba506be039c64383bf0bdd140674f912d180d0b3e32390df11f6189c0818c8681e7092c3d48f1105d210542d7898121ae1ccc044808d0daa4b3c87e874d02fa1a7c5d28b290a022e943f889951a4631e44c98bd913363acc68e82cf143a29845768b2715a60d7c98486dd0ed62f2c2548bed01e6459a280ca750cf10efe3038501050e0a0c71783be8903092c349863909021dd63998b208eab26ac53b868f1bea14423a9c7a9107e20dc40d926e8e07022488a80848def2c745418b268cf328c45bb8a0515b918e61008639049618ec4238b2b040218e4125863b108e0aa231cc20109024992100c43b04960804191883b103e18e2100c7550e06092c4648693040210ec33c8089011a2e943f9899b185a1dd42d78f111cf20bac17288691e163b140428753180e10043be82cd043e1c947f486f690d310ec7888781011a092c33c85af1cf2022437f84c9214a2eea3bac24b04021204590475584960804594475389c24292381c6470496080458f46958ea61d5491346698eea087c03945d38cda118a240c66909024bac4c0915e890319a4125869309022cb458b87332699120632385d10d2a19a4210824b0fde264c60b9047132a327c66a8bd9133630b46ac899d00160b3c04486290e061c9c3d4873321ae2ca45928a61164e2bb46dd8f5718d22c7441f841526122adc434866d10ea24bc240835f06fa24ac8e144818cda174c07b87050902119a434c993182e411c4ca8c9f19aa0012381c24b0e061b8c59547038ba2191c21087ef1326305c8238995193e33544cd8c2d1d660b3c125829b1ba631a43c189f50dd62fac67182f903c6227c59385d71d021c0a371c431217519a612586930d2a0b3c3148679087623241008b29164a298450e89d3165e2cb459580f50fde1e0c4fa86d91336264c7598c2d182e31a437582f90dc60d6e44f85d6840310ec85d40f58fde26544cd89931a3a327c6168c1719aa))) (q (q (ReplayFast.packedGroup 6 0x26544cd85831a3a3acc11f927b0f86128415682fb1d9213621edc7ef1d1a266c4c984d709aa30b460b91130e010dce053926c86cb49c45ce433fa542029c598432da4fa2e62179cb5705e62e2a167c2230de90a2e0088c5884fb1ea486b424b952e45e45684235887220ea0f5c011001a003c4d0416f956e0e4454c4167a5e6395a053c641014d04fe1c191d9132a264c68e8c9f1a46305c8ca90351eae0d242e98df0827b073477d412b8f4a407a053c647016e029a079d2fb26e9029e07980a70e662cba079c0a724c6029c1258753165d029e09580a70496059c09e813f1f2220dc07985330d9a40fa079c24b014e04ac0b3813d027e16bc933808b01e605bc6bd91f10a4e14bc9c4416f8496059c09e92eb01e613243f7899b165230b459586eb0e0504fe2d789b5064615d42c6413d82ce4bac09580a7049604fc4c8813c827f3e4494f8f10827b059c975812b014e092c04585af01e63b140f58c870bda039c09e8607238602746208873082a49cc4c98bd927a104f6053824b0b5e04ac0b381eb0bda321c07380f31d8a4bac61d864702de04f409f81031c8a021c716852f177e2e941ed84970dda1fcc4f4899317b23abc19f41eb8b5e15e42b883db1e21059e09580a7049630ec32381670a660d943998e430992138c3f7899b1ab208d458f41678496059c740915f0496059c740812b014e30ec323855d0b5e17440798629087226d441d87810af2321c2f691f1180e193440f81090c4e03841a3913d179a1fbc276828b052a26544cd86d71a3a327c4be8eb308f62cac5968b1f17f63a3426c8919121e233429f85bd22021d3c23f41678256029c1258c3b011603cc0b38f910c76454478841678256022c05385af0496059c0b784e3258a42920b7c6470c4e24c20b3c12b014e059c30388e282cf092c3a9812b014e30ec32385af0a1a1fbc4ca899b1326347464f8d59185a2f640b3816f082a07ac64385ed01ce04fc09b93b10a020ffc18e834c83d7191c1258c3b1a6213247ff84690dd62d046108b8682df04ac053824b1876191c3f7899b185a1c743a985af01e63c443c085791d2a1c0464385ed1ca208bc603813d027e04dc5e683151f4e2b1c8378ac282cf2d445a78b530f060b3a0a4c4970b8504ae12580f3014e16bc0a88167088204ac603816f0866052475681b9190e139c1b991c3036a18a441285d10332389c26482ab03d64c1c6d68fe083d7470c939899d1a2a00744af899b185a26546918b2d16520cb4592878b0f1a4e2c58292fd10ea255433e86ab1e7e3f04569416f814e092c2d780f302a2059c219856282cf092c07980a70256052400585af02a2191c41d8733103605bc3668ff11d4e05d43798edb06e612cc0f59201126e059c326810d206105be0538f110f02092c09580f30b5e054432383ef0222321c26487ef132a266c64f8c2d04fa10842708373240205bc1bd822f0e0e2fea210c24b01e6029c0958f110f02389c2d7815107de044464384c90c8e1fbc4cd8c2d04fa35642108e8d08d32e3c5438b8288433a345bc43ef8256092c7138647014e16bc788883b10361e0439980f3029205440cc8421241e390c66485ed0a6a29dc4d580e7020e00e40b78627238649cc96389951336264c603881f1a463acc5ec82ab042231e45928b2d160a0bd43e28b29065a2bb401a836104822a641f78ad2884304ac0538f110f021ccc264832c82df16bc983869f0e7205bc49b4373820e441a196ce8d165109f637f8b4e846b2c9437b8b2c8257029c12580f30b5e054409585af037206d46028c8682a3003480041498b5e301c3b78299080243245f381491e4224da0a4c43d24ea004449b412b814e03cc12586e31e21029e323812b014e1082085cc9f1a4649442de40f58f1a3afa053c0f5014e042c366876712e5042e07a812b014e1ccc3238b1f16421fbc4ce895f1326305c4cd8c2d132a327c68e85a5049603cc0a487a70e6620fc94f855d19aa2c94530870316522c9c5698f570ed640d408587e525ba028c2de8db313461284336911a82931e9c3998533107e4a7c41b8ead25a6022c08587e5103618f43a3881f24d2027c1a8410b8f4e4c3c60340a7814e1dd407a40a781ea092c09580a70216191c74086cd00162c7c3b38fe90de5042e053824b01e63a0482080f50496389c05387ef04fa266c6168d59025605243c0800b08d20dcc11a84eb065a48043c08e811c4e191c64c8701045e042c1bd8083020a18840a88a771356144458e415182a218ca196c35501e6092c3238a7f001a01940078e2324360dec19680191b762a3c3478a22846b1fbc4cd8c2d18c208d21b9c64701ea092c07980a70fde266c616812b02921e044ca8c9f04fa169466a846905f2267468a8993182e002c412862916ee422c929870103321bfc634822f0992042c11a89a7240207841bd837301ce04141be85d70c422a8c33d8a0312a200fc6f5886c88d3092c7408b2884fb191c12580a71d022c7a0a4c24b01e6002c7138647107e3ab4349926b088213ac00680910fde266c6ac81490eaa422c0068fe7065a253c3478dbb2591052654787e50e96284c7f740a781ea092c09586470016029c97586cd0ece3a9c3798ba5092e1fcc4ca8c9f0b7a2c7a053c0f50e6603d41258e27029204ac13e85a50f02029c57642359fd208d2053c7ef132a) (ReplayFast.packedGroup 6 0xc840e683410efd098e275800b0766012414382630a8235c479181430fce0c740e6829b05de0b9c8fa426389d626e410e807304260ecc0248287081200e40688145184e1c0c13183408a0f13ac01c86110c2e1c646058cbb1eda154c32e4341895e004426f8340853700e43038617001634fc0a1808d05de0bb409b883e84c7098c14d825289d7002c1d980d703a23c8a14dc42d1d95050e1d9804905360a1a09bc69d014e1a8a01cc0490766002c0aa80d101b613ac2ac877f131607346ba803909be00441e68137014e141c6038003043a0b8209bc00b00920ecc0aa80d101b613ac2ac877f1316073426f8011081204dc218845f084a3a2c93f4137801601241d9815501a2036c27585590efe123c2468137068a1faa09bc0490766002c0aa80d101b613ac2ac877f1316073426f8011060610240a188471b2a33ec247848b04fe0bbc173874b24fd00e602483b30016055406880db09d615643bf84091aea17a4039821d1d7a48c43f3830924b626e412982e70e320b34024825305de0b9c04690fd0aaa31944dc87130e364c5a005c137001648440818109020e13ac2ac803909c216c485281370aa21c6c07f800b242213ac0818559007213842d8868f0812041c08480490dc629fc350830310be4de2371c08d0ada094c2898ebd095e01ca347c409108e17b441186850a07156c32e44eb8766035c080c1d11a75002e2a88137076601240058101063613ac34780d7026210242ac8c7126620874139807308de12bc8f284df0a051a3e2a0800a89d704dc1d980db2322173c2ab8e90801704dc1d9800b22b2036c8c881cd0b9e046c2ab83211d21002e09b83b30092002c6f3811b02621d5207fc0a70005002e2a8871b244204dc07383b30092022c07f81b9039a06ec69d80bd01ae1314038868f21aa13ac245855b1b02005c0058cfb081216fc2398c9f108e265487d927d0d271fbc5cf400b968e2d540638b4b0fde002c4c98b49182e0cea347c1b9098a156499885e9895e163e2a985128ab3084c18f84092461154609b83b3009215440458107020a073483691590ab2005c5194559826e0ecc2a881cd1a76035c08381050092022c84d82e1043a154c0394551826e0ecc02485590aa2163c53f84e309be1d5437b458f826e15441d98049060626e4143821304921b8c08184e10bd217ac49b4559826e0ecc02480db01a2035c09885592662163c28b84df09c229fc08d83031de1156600b82130ab2358c00786f709c6280a2c7d331095e45bc03983090e7113168b7868100e50d062c78514826f0d041d981370c0e04ec20488470989001633080048a93198434944c588e610cc217811b06420d321a0c3b3026e0d04204835286830ecc09b86070d1e15248b78d710a820c8408d81b91d9609cc1a084c48d1f1f9c6b8454984261a3c01c8607026e0ecc02484091ae215043f4811b03723b2c13983410a911a3e09b83b30ea91316303922104260874110861b026e04ec3088617076601248b787030e720c3c34787530a2a125c26280150236022c0dc87b308e64c5c67d881b03ed1d4e30386170766168c045875302361d561908d708ea70c6c74847398e060a1c237837104a51c0e046808906060a1c03f846e8aa30ecc0248d3b0a32145c0e885510c6745bc904807286830ecc02483410206138c27081070072359453f4341876601241a082871372079c31986e318de04041248a7f09be1bda371c253011a0224371463386420c6c129808902350d0626483b3061e0c0c1a0846508da0d4c90e8e931b4634ec0fd87030c2e1fa4190831b063a340c01e848b09be18cc3d98f471e520cb48eb93990e67452c9a7434187660124381832106360c7c170811b068206e40e684728e070ecc6b846f78072046c109824705091bb6053869d10791b8e2758015023502fe1c780be8d2726544c9899d193e305c4af85bd00361aac24b8e3c8cfb03741d88613202919ee3538b671e8e387233cc40910b2208a31dc8570c3b208c2c6c6551d3d158e1da8b308a5f1b343b3852f0af21ecc81493268a5f1b3481487408a4f17f45d5450d814e2c32280c82f106206fa23fc7a709cd0fbe36687690df2088c10d90fb07b7153403943738c8e19445868665161d0d969da91e086b70d6c5668b930dd23f521adc785102241fc589433f826617ca0c0c3730302029c1b2418187de0cfc505864707de0cfc053818126562c0a0c0c18106b649f44068d99158e1e147ea8b8c86b706040538a4917322e045ab87ef133630b41ed800317263f54380835b159a08bc5b38c970d221a3418191e887b7029c23441818302197c3f78993133a32544af927d101a4cdc4f987851ffa2e3420a83db16c21a44346861d03d5060632f80a714922e645c08b5725322ba4959899b132626746168bd912be2e4c3cb86ab0d5e160c6d9842110de03340c08c5c88d31ba45c94421833e06741af43ef814e49b419f80a70c820d9405387cf0c8e029c001865f07de1e144068b5113e628f45408b7b15fa0cb45c687ef07f23f541ed89951336264c5638b611a3a327c7598c2d192a1a4434680f50e023ff40f5822f082a1074181842115c60e9c18e8cfb08de0a1c6b8814117ed10867da876b206a2fb433c43ef814e2e4c5248b0317322e0451d8b570dd23f543a787ef09da3a341ad914b179e)) (q (ReplayFast.packedGroup 6 0xdc28f92c9126246fc88e908b13663cb43308c088a3f25544b48f9901220194008800f001a00dc28f900f10c20f2479683b7100525560328011001e003401b851f201e25a47cc84ff012208ec0538a730e2a4b244aa91df09a61c1467a897701e222947968027135a422a4aac2a709ff0194008800f001a00dc28f84ff111b1dfc80d451f8e2e330a27fc32f23d2003c00884ff016e29cc28f888d23be19d44aa8e230e1228bc3668c4292ab477c964800f002200344d98e1b0121223628f92c9001e004400684ff136602dc807832f006e29fc446894f00563cb41db860924bd22360078011001a00f43848c4319c2255228fd1e909fe02dc539800f002200344d989691f3200f401b8931223a1a84796851f23be181444644ffa01e25a47cc88610022003c00689511ece477c79684ff25920f2404844ff8c1e13fa4b4ca7f0022003c032800d01020e7c67c8379125a10bc95d49518bf625424aac6a1110124c630a893092a3169c6c64937922629ca498c715213924ae1108e229227203c8f448fb80da0a6487e48ed90ba2612471c4d31dfe34f2470c5570b9d236e4db898d04fd236633c88cf9d2e140a466c0c90b7d232e2fd83b10cfa036c0aa815910b223b2464c3b1063621e47c981af221d22e620487711de9227e2ab835125f6173432e48738d9606440eb4869817a036c2df8b568f9f0e8c4cc477590c6185483e43dd8596065c36986f90aae12141ee80728e7b029c57a8b2316e22dbc3ce8db88e7329c40538a8c8e6719ac33086f79606029c57a46d7901e2c0a351cc1b10451a762ac83388a4b203c5b544b9917204b2223cef316ad08065a582010b790d8e18e885507fe208c65d92fb0316421a17eca4316b103860ca80e084332a5c58583631569043639e835c820709248a640df8b4e17c42f681bb0d4502b62fd8103100e0e8c6cb873310b2210405680df097a12dc381809d0b4e361440f881b043e086437a8ff11b1a1f9c086927f1d62433a06fc1030e66361440d8a26815b17ec0818c9d1b2e1ccc42c88410b4e0bf42e7864701be19646c2902f0026005405692f10fd6057436b928319dd0bf60818d970bf6327440383a30e660bf41378c5f09c6210462388570c8e1a840db8447097212c442c85252356142c1f14525a7821492293c811091f2c5c69e8b1285fb191c0818d970bf6327440383a30e66196c13784b905fa47240ae8ea5013a12c442c884100e6149c08680b3001a123c40f8eb10889149e04e88410bf6169c6c6881f10364af43c3927e891f210442c80b3212e3d2459842fd9082215c42c81bb02261a84046881f089625bc677426f8bf602a437b870282071ccc42b885910821a742fd85a70e221c6c3fd82fd2416040c0848f9f0a4e1c0c2bb8a3f0c8e42bc3508879088e09bc1bc41039b0a210442b88590bf6169c24785f10bda040c083865f0e724a845ce8b8117162d143ba8b928e73191c0368bc71e721a842b992830e711dd62c48b990dd21d3c3e08989131e124c6da895f0dba39dc37f448f80e2210442b85fb0b4e132481490690d26191c40d8775091e1ef45ce8b8117162d145c98b990b121ba46ee448fa57a4b842478d8c8f7b20344078b6e8f0f0ca482947758c8e21043b4cf4907f51ce62d391ff257a36321fdcf6116350bf639987fb0e36215c420869d0bf6169c39c80a90c8e361440f881b07f64c643f382fd188e17c478390290e8249fa17ec7391b0a17ec38d80a90e661fec40f93190fce08749a885a7009a3adc1fd8a3f10b2210434e8c410112094c13f82fd24fd1d5698c80728e731c4439c91c90ea7196483447398b4e1c4438d86470e061bdc399885710821a7478386591036130c80c8bb11dae49fa381c5fb0b4e1c0a399c5fb0b4e384c7d2880522fe1c441d783a301521bdc381d073188d1bde35186e3811606ec6a591c88d47044c00a865909851a7638b88551f4902a62d385cf01be02a400a8c4726c617c2349c6130b5a473a347c757227517a63b78d808afb042492f4559923e305c0134551844601ca292d0571635142e19592388a1303b4074850909ee134626684d1176d14263de87008a0f258c4b68bd910fe23bc1b0825d02420cda27fc8611a2513ae36f87c3229e0ab412b88ce898b2ecc5b44345901e2dc2196c82308023602176c2cb23790a6e4078b9c84c706ec09b422ba5164a120a5c287050a0c24115403980e61dec773400b89d600e430386110c2e186c00583b30092102428382630e26142428584ff029618cc03980d1028a087475e8559098a4d44780414b88120ecc0a58d711d260c843bf854d0899052e20483b301a205142ac877f02960c0c23782ed05e20ba4212843104fe07ec19686d321f9052e06885590efe051407f840907660a6c0a5834506961f9c3f48f5c868b154404587b300e207ec139846f084e0cb45e3852b03ed0cb619693990e664a520a5c0d10ab21dfc0a2840907660044292844d029609cc1a2846e889b1f9c3f48494868b1054068877f002202f420483b304e611e4423869b1e8e11342be80c70f0216fc49a8c9f192a26544168692853731c41348cb484c713ac01c8611076601241318309060601cc14d80d10ab21dfc2a984af1806145424683450fd51546423843308e50d1618d834505c10a6e204800b076601246b88f231d26) (ReplayFast.packedGroup 6 0x3c0068019129e00ec6578003201e00f480d838d041239ac199874d07d6208c4238080807b0044007800d0079052e422861c80330044007800d003200f63bf80808033003c008800d003226cc0538a73000600ec6578eaf092e204c0f587670d9a00dc37c853700e2089201bc7670d9a40ea00cc0810022003400789bd0006403c01d8caf14fe211c655924b003207ac3c18fd5135210bc8c2402d86fa0e1c49b89a8800b17a4196400381020034008800f0efe00ec6578011001e003480d8003070600dc4d4400380220034007802d121600ec65780050fe626546918011001e00340018c070612191c27f89b2806f00148f48011001e00348799354805b244c002c03b195e1fbc04889951a4629fc032836f1f3207f401d8caf001e0044006803d006e0544964814b005a063400583b303a2001480d80bd028a038c1c18337066a171c0fd83eb0a2e144c13f87190aaa11b4411418d8fd2264c60b8995193e29fc032836f1f32029c53981fd21160044007800d1e5a0764720806f031a291c74889b31b82406a0a5c1512592264c60b8995193e29fc032836f1f32029c53981fd2116003c008800d007a052c7968e4123be317c4d98dc11119052e53f806506de3e6401d8caf0022003c00680370016262c1d9814f2036184405e8383194a26ca016c1512592264c60b899b185a26546918a7f00ca0dbc7cc80a714e607f4845803b195e0044007800d120e00dc46e81c105163cb400583b320360e0c00280bd028a0cdc6c681fb23be04dc13f801b067619cc22d846d09aa2ee46fd883c800b0044007800d02a24b24005901b03a2266c6168a7f00ca0dbc7cc81fd211600ec657890711ba00b40a5894f13f2001460a89b30e32477c09f80f500310a2e4ce895f1326305c7cc80a714e6422c0078011001a00f472091df1a1a42920a5c993182e265464f8a7f00ca0dbc7cc80a714e607f4845800f0022003401e8713000a3cb40ec8e4100de477c97a901b18be052a002ca7f00ca0dbc7cc80a714e607f4845803b195e0044007800d120e2374016800b028607444fc8c15061e26cc8ef8005003105464c98c17132a348c64f80a714e607f4845803b195e003c008800d007a00dc53f802723be147c7968cd1076626cc2df85bd017a125c253814f1c46074430a81510cbe3964145830f0e1a13fa30ac03b195e1f943f48615203643843ba833303f61dec37c477587d6211c3bd88228c2b1fa411093288a3f264c60b80a714e607f4845802723be13b44ca8c9f00760044007800d023a147c4d986271b8236342df85bd20361fa405e84a712564ca228fc993182e029c53981fd2116009c8ef899d12be0044007800d0b4e054432f8cab1c9e00620fec1fd0a3d163e2ce87190a31147e8f480a714e6204c2c744ff8022003c006803700ca0a1c141837d074e0ecc0fd901b1caa3cb20fec00f001a00444e6414b9b8226ca01dc03b010103c66298706807707f4845814b01e2337c01d91df012213fc387871120d6220c964900f23523e6227fc03b01224c4480d800f001a004427f8019006e29fc4a7851f0eea403c89c82091f3226b41bf823b1e5a141c833858e8a3f0044007800d129e02449888cdf0076477c80d84ff006e29fc03292c90e42134c6ba83b506de3cb46fb8f991bde26cc4a184a7213d03c601d91df23d2052c007800d002213fc00c9105195a0df41da839f076e403c7cc8f2d01e2024411d8c110e01052e28f814b0ffe00ec8ef800f002200340fe908b0c2a4b2430c8f2d09fe006453f8065126e3e6404884d31bde251c6168ee90b1f1adc0f5414b801e004400681fd2116182c4d986150c32218c53f80650a3e25540a5451fa3d207f4845860b0a3d052e01d8011001e003401b806519a6398477283b5029507f601d91df0fa6029c539866103fa4b2435384ff001e0044006803d006e29fc032858f1b3a186c3078f2d136602044268cd3203630244d4836f2271163e01d87d3014e29cc35381370022003c006858f0ff2020416b88fe8b1f0044007800d03fa4b2438787d300761a9c09b84ff10822f5c3d7858f1a6a39f4040458f807a00dc2c78cc08fa747a4008800f001a203c48585098c8e02da0fec03b23be003c006801109fe006404881fd11c647a20fec00f001a004427f80190122162401d91df014e29cc3308d29004d00ee49887d30ff200ec7cc800f001a004430292c90c123cb44a889b303fa2524388894f094e30ac2de874d127e23bc411808107d610248bc901a83fb24c40078011001a25444d9803b1f3202443048f2d0c0a4b2427f8019120e23740168041070a08ec040877f2036032c6e08ca71c0624d449d81fd18a22f646758d5906ba097c80985088fa71f4c89380808fa7020449887ff007618043048605001a003c008895109fe00f41da83ab0fa6310c05b86cd11022fc43504955873e24de2178378807729fc03289310c02003c008800d12a224dc01d83790fd20544040842f016e1a8249bc39f010124c60408011001a003c4a889b3007a29fc2f989310d0a422c32f84ff003221347d78d2519262004796901b06fa0ed46e08ca7201e327c10489591c461c3c72792c892630044006800f1b1a16bc49b451f816e42fa27fc08109fe147c15391de8a3f13fc4aa8c672036029c53989691f32003c008800d007a)))) (q (q (ReplayFast.packedGroup 6 0x43ec24280828ebf1b343af8f86951f11cc23c82e30625292e0ca83ab1bc6292a543c6cd0ece31b40cb8073058e0f7482744f594fe1b3405b85370aea116c27a4a7f8d9a1d247c0845b141d29ce2a68557006d1a2e345801886570cac0414a5b8d9a1bcc37a8f81141e290e4f885750e8528f63668e3b191a3e5419584b701051e863cf87a1003128ee5c58b9316062b34519c37f1cc928c618e83e6945f1f94513c7430aea1d22511c7e50b6216bc2a7c7430e96153c29b4a1f80562d2a509c5b30b62020a502c43521c9280e30983b101b605524fcc3b7195919ee05b867a8ac7158c38d91271661049e42b812689d71dac3ac84ea93eb42345c049ed875e27b23bac58d0ee927b630586190ff2360432b840f20ea02024d9c21d1b01269e7618ada9013202459b444b87ce0f840da844a9013203c5a2445b816e116c4048b22930f393c5a2480988b62024420887a901326cc05b80f308b6261c40489a71c7227b44f9cb2115a62bb46048a9893db3dc440449bd8dae2bd24d3c2a7031921ee4078b30831b0634598480988b6202443d83a315d921ee4d3887b21b626cc3d5898708b603cc77c8b27137a2d0456a89ed153527ae5938b1d137b43ac59649a7816e131243dc8091366261c43d8af716b6428c6068b3916ee386c5bc487b9012116c43d90a315d921ee40489b3130e02dc43d8b6d171e2d7c59e8afb0b1232cc60689bc90f720244d9898708b62c7443d8e1b1c3a26f46068afe90f72bcc4f5895b181a331c6108b5c901326cc4c3845b016e21ec40490db134e0ee458e8ef9137a129c2de8935193e305c4ac89eb1b6e2db470f8b8e93d7393c5b149bd96ba2e1c70e8b82934f2da45bc8b5b1672386c4098b7713d62dea43dc9b3130e116c05b80f3137a1eac26289a715a60d546e0893f11de21ec1f588230e9a27b45a089ad185631b45c349ed9b82327c4ac92b6934f2a8c5558a9b1c9e256c66389a718422a944f5c7111f1526f64d9898708b603cc4de8a9893d3347464f929093b7309487c49bd937a2c824e6ce97104526f66048ad2937310f421d8018936f1a6400c49b388b62c7a4c3c65f08b602dc4c3883710760bc421e80190f4e26c659189af90262caa4d6cb711357204c5ca49a79542204c554498788b62cc405b845b031925f64068b6e88b702dc07980c7076a0fe474d88590e9a156c8ea865d082a108c214819108f20bd4187845b12fa2dd456d8b6916e22bd43c489a71e8e254c59b8ef9130e26424d3cb710f1213fc4d88eb320862cdc4a9880916b23024550497d976602dc06388591d36156c1fc91d508520ed44d386651e8e254c4be8ef91321269e06389a7023a02dc07988591d36156c1fc91d5082a10a421183b50cba064423c830f08b626ac4d784ff15d222644a9897d1df22e2a4d5ccc71b823b0a4d3c8591d36156c1fc91d50852269c4078aae934f031c42c8e9b0ab60fe48ea84291012269a4d4cad51b6e2b624d3ce9b101e204c4be8f3687ef203c5c9431987ee216418c476d87f23a6c42c88210eda47524d2c31b0732023c04481b9049a44fa2efc6090ffe17ec3ad831b21e2023c37885df22d107669d581d893430a849d34003886610c4001499f8b5a16ac04187e5097a46e24ccc2c9044d26465c58b770cca2daa213c42707c126362138018930b09cc23c475580e6197418493788b6f2abc1c48b028b6b16dc2da8082810b2dac5b7914b16e1020e0418084810f0e9c79e916f0ea90216043808500312606104837f1caa326c6e5480b876e1824405497d968a30ac4b9c74d1d3522665b3907711324cca4b7c811102e2d9c0538b5892d32a7c55e8b35168e00ac5ae4951a03a20fa2c7c6170092163a4a7c86b185e00b24a4c811102e1aee59880a7164507760248f9d02121aec0d881dc801b1a6434b800c926f00c4019893186c22852496c3b319f924ae388906492271c4c7e2490b9f66212c529890780321a2452d48ff8852208246ec81115d522de19688b58cae1dea446c6cd0ece1bcc2ab8d4e910729345288a8910122992440c601226921ee8bc8aec90532c1c3e9c817166d1dfe22080188eeb195c745461da3f62d4a30ad29f107215ec41d45c59b0a17148d645e9875632b22e3c4a71535162e1ff858b0a3f01c4036865c89ff20b4407878916e111b63de90a116e9116e5c981eb901e2db2079c1eb08b61424079445b87fe208c2ad8183063a004c22d8e8b00e622dc055918888b701b40ca88b481e70ffc411855b03060c7460082bf1b0a01cc079819503d222d21b7c55b10450a2e18e83ff05150cd62c48cb283d721644208b3103d60632145d1a7211d07ae42c88411662191c0f541fd9e8236720f5c0b7031b203c5914183863a0ffc4118c6d0ef61df40c592fb0436162a0b3caa1102e2a5a0a8c84d14a6297c7ee803a81231a140b34081881e208a01ecb3b0e9e2cfa00cc00d0121004619b833303060adc87f400f998a1b7c61b833703060adc8a4400d8102000e00c91e90006403c01d8caf0022003c006877f20360e343fa899b132630b45ec803d1f3239444148c1c807b00340078011003247a4407890b02a200f4496864b143d054600c887a807b006495d402d870e3e1200cc03b195e00b43fa8019132900b6001900f007632bc53f8011001e0194006802d010100666918d1d0022) (q (ReplayFast.packedGroup 6 0xd7c7a48b4516ce386c5c9435f93fa2d5a119c2331d762aea119c233193e16f47a482f2846724844a191ef25f2252c2ec837f183a46c41ae835f13de2cf45c985d3099e175411b823301ee132a47bc7610d8123ce284814d0e2a1c5c1388e9b0ec21f4422783b712ad11863e981eb029a1c5438b88f311ee347445284611d361d34735894a88c3053447b88a510d607ac28487150e2e09c436088ed07d6397c408846092972ae455e8db7158921ae28481eb029a1c5c47f929710d610cc00c87a3187615b42b991b511eb1b043b0901c90d714240a6871711fe21544c088388fa707ac0a687150e2e09c442a8adf15862be459d8b8304760dfc3e98b8b054e2d742698db701e2252c3c08ba88fa709c40a68b830e2e2b0c1bf823b0fa60d7420a841910422c423e9c271029a2e0c38b8ac304760dfc3e98b770a122dac38a8b3b10aa23cc47a88f7193e30b4452886b004e2e147e38e7d1cb91f4e80186b716222e1420c835d185e37fa0f5c50904e21f4c15381eb16d6203c5c541eb8fa60a9c4d48b930a1207aa4d4c14d0e2e1c543e982a7163a26a46578a1d14c22adc576823b06fe0434582856512d24e02657c509134d26a63e982a70a12269c0a687170e2a2c74278c8f5185a33ac4798d1d156e2bb411d8e0d04120dfc12e84f10dc11f4e284814d0e2a1f4c4b4882916421f4c4b48509135232bc58949a98fa625a428489a918c32bac40b8af49353053438b85090fa625a44d484d31c1a298e6308abe935325dc4528db68fa7053438a87170fa62d1c5998abb169e2bc4531933c8fa7053438a8b1d029a1c5438b82710fa6455c4a38c2d1b0d1f4e3e9814d0e2a0f1c38b84a70b7a24d449d8c171ab217649a091ef196636dc4d48565157932ce0a684a70e2e2b849bb8ac48fa714240a6871504e22c9c3e98b0916162c1c70d8b128fa736a43e98b27195e386c5904caf902e2db2474c80f11d22bd2654c615193b2fd464dc7e113031e74360496990aa468a474cb6b166e2afc56d8aa113022d22448c96915b11ef604580890f69115e22b927e80d3439c034812b0efd02ee05d808288af029c360406980d21a2c306424b95d6092c584414d829a1de442a8ce51b0a1ef43e58891054e20e441b87e11006115c17181370622116c8538614912305343b08779180e11b23dec14d0ef23614603876119ca1ef422d86c08fc320e40de88368f7b224442a8803029a1de467287bd054e23a43f08d1f19362fd600c81370f4a2fd264dc7790ec232ec0c8818b180e0b2c64d83bb1a6e1b0264dc43308e91f8642a87bd11d205343bc876119ca0b2c65d87e10f4a00646038855193620ec21e86c0993706f464d48e991d230ea64dc6c11547062c50083e303ea0a923dec14d0ec209c444887791b0a301c55187bd19d12b065b68a33157d2a8e3b0827110aa20043bc8d85180e1d3430d87bd15d22b345c58ca920ed287e56e8ac11672287c5514be5966e30ac5a449578f7a20723eac7d515d122460a68779180e1d8407986c1a38239d458a45059e9211865c58b57112244745f243d396be19d45b6414d90aa208c0cb8801029a01cc60d82c30fc61b0418b860f17e2029c1e9414d90aa200c0cb8071029a195432c855308c239fc22d8957082509c642a87090ee214144018823032e0b0c23080730aae154c75082711cfd14163b8870910aa1f8c40088230d8205340cb831700e614141638ea0992f21348aa4187863a0ffc70b83e70156061c1454c7183221682637c83b08660062632c1d510ca11e22cfc0890b3d1dce385877298bb22e42038cba98b3317455f8c5918c3205c55a4c599e9e3d2c191842313ca317455f8c6118b20a847334c599e9631741be8c5898c30a7c7334c59957e09340928c5898bb31740538f4b1e9e3eb455a8c6110ba3fda630cc5d15620e3c5488f4f1e960df46308c65014e3eb455a83231f36029c566880d158d31966308c65021247f48e98ab51f5a3d7c177912498cb31bc1918ab51f5a31844238e81107215ec09b81cd18c931be5608abd18c2356c4ad8c6f1f5a2ad41fc8c7098df211c7408c6f190f2e9441c4c71957e198488b8c6698bb2ac41c78f4f1e960df442f8c5c98cf0c8c2378c6705720f82633c3231f620c4a62eca9103aa31746308c6588ee11cc63082c3146e319441c8acc98cb20441fc8ab498c310bc21193571599317654881d518a7314c6c04c59901e2b32629c40b1b89310e1839218984b35dc7d98c248d1310bc7408fb310721a2417280188b8f171c54e446b8d9a3784235889e98731bd437d86cf1b112b5603687671bc24bec18f8ad4984f0eb494749cd8d5e4b4435545038a06208a208c4111399292e42c84090cf23a2c3b78a4a984b1a2400c4c1594be299c718801898232b647a9866b014e2ba2543ca73150d2f263008bc8980b07f46ce85ed0be6022c8a04c03961a20445ba4443800e03cc2218bd698031c44715444390760bc422183990c2a1eba221c2f10eb6200c509921308861b9476c4bfb8ec219e25f8cf89104508963688224916b0c7c19080828b1b163442288b4979f035c1cb834c800f060c3b38c6d000e065c1f748b5916a208a167c77d059d1a2e344868a979716e47624bc384a20d325dfc841177720ec5dbc83924262e962bd813696b7216477245518aa20d2a56ac31d0642) (ReplayFast.packedGroup 6 0x284c3f487e504e2177434c8697192600641be83b514a610c441c8f2f03f60a9c4098b511552329c57142a795422db45a48b3715b62bd427d8abe84e3213441d84330862006452f82d70b5e1b02137c84d18ee17746e641f58b5e11b4059c14d01c21b343b3826f016602dc0fa8a8710821fe442b82a704e216c4188854b1bc2283c5178d92862316c46c48036854f1d9c3669029006e41c43a042718bda17c40dd8f070d4215cc3a041f5816609bc36680e1000e21043fd87f90a5e1d6c5098c8d1db217b42f883211ee902ce3b380e10bf6169c6cf8c8d108202cc0548a3f01e60fba059c6cd096e1c0c05989d5064a07d408987490e8602249df426f8ece05344408ff104de09c42fd85a7100e323419e850b0c8e296a138c6cd0ece1bcc7f881750a9603cc81c426f8d9a1d9c3798ff1096e12140ba80f314fd08ce368920c83d7204c5c6414d8e2207ac05680b7029a05d4360414d815a053405b8f4883d702b4388888108b5059e4068b74829b1eac4208562826b3684584412ba4061ec2086c5fb021a210441d8bd70c0a03840958a4f25563584543412b814e297c4d8410d81c218244208c010885038642a850901c204340958e7d0d8104ae0b3810d81c204340a6871708462082070c10d01c2142442a812b0ba20a9c09a8d2b0bf63bcc6be4135826a2154086812b1fc60384284814d0e2a09c476e85fb0b4e2014054870306d2118209ac12b054e03842848969088d04ae08680e10a12053438a871704e22154095900306c625a45a58ad7169a2ccc5a48abb169e2d1c33080270412134c74389430f0234746ed8bf100e215342a987df06220b7c76087470f2504ae5828509102e2c8a086c12b046604d4590812b0a122c8c0958233029a1c5c1388715009e043409a845d03d619843288b24846704ac0708b1e825708cc08680e10a12053438a8717259a32ac5998b4915762bc45a384d31c1a25dc452802702562d2a119c0e1169e32ac070814d169e25a438a8271021a1c5c027813508ba08cc3e98b92826b04342d38134846703840a68b4f021a142438a8717009e09c422e83d303d50436086885523660434079816781c2142476e410d81c214240a687150e2e09c4086816712d22ccc5a48abb169e2bc454e8ad7273637641c580411a8a3cd415384f082cf0384284814d0e2a09c40b38ae115f62d3c137823307a62e4c65587d282cf038428481671db90c1e40b8b0882cf14240b38c6083ef205c5754167829a142438b8a63029a1c542848829029a1c54138826f0a12059c1e4896f16150436070814d0e2a1c5c1388ac316762e0c5a68af9154a09bc1e48b5c81c3142408680e10257400c1af40e183ee04ac0a680e1021a16ec284871704e2215422892cd076e3d1c1838e9b10460fac282445184e2053438b871503ee04ac2dd881d01c2142447441f7821a14240798bfb0d810386086839f029a21541838823249209c40a6871510aa07dc7f1812b0e2e16ec086839f0dce038440e8509060e3a6c7a443078eee1f4460d80b908f107de28485bb021a147c1cf885518ee053438a861f0aca0c1c09d81f708a21ddc3e88c1b08f107de42a810d073e310c0a685090e2e2084239847718361f442a681f70d810c1e2b2810d073e16ec284814d0e2e21542ec8bf108a2154c7af830725011766086885518ee053438a85bb0c3e32ec0e8814d0fa204341cf85bb0e2a1c5c0278855138222bc23c4451821a16ec284885510462fc42288e4a8acb043442a8c77029a1c542dd861f0a120e7c38b87c91d361594114879f0d81159617882ef188604ec1bc4229803204142168f5e8257053438b810d11fe142442a9297025600643d188390b76439c28f8c3b0ae623d2095c14d0e2e043447f850910aa326a086c50910aa04341538753025618543e99261193904ae086814d10aa04ac11490ab18761dfa114c10d10aa04ac2ec8565054e16ec0a687150e2e09c432f868b0c3e34ac11488908ea717642b2810d054e16ec0a687150e2e09c442a900306c6187c4488805077608d421c865f10721e043cc45d9821a0a9c0a6871704e221543a9900306c617640f5865f215630ec21e8bf48ea704342dd850910aa1d4c3e98c3d11ee142442a88099046383c5f847d38a1207ac32f8ce70d811d4e08682a70b76142442a8c4b1952215490a83b118960a9c284814d0e2e0c6c09587d706222fc42a987df0f462fd460f86388bb308d41d2832308720dd40dd91cc8acb053438a8b1c821b053438a850910122cc4086852581e60fde2848f48821b16ec284814d0e2a1c5c1388855021a0fdc7f1881d0a4a215408683f71fc614240a687170aca2afc56d802b15411596138814d0e2a1c5c2dd8855021a0fdc7f184f1901e20721fbc10d0b7614240a687150e2e09c442a83f7101e2ba45c58acd05e64dda1fbcb6b16b22afc5b68adb094e00ac1048aa10dc230f44b18f47218908a61148e1b164d04362848b2307ee053438b8271164e28745308ab715da2b4c253823b06fe13c4086856489971d843a140e181c21502230cd1b0fd6383c80c41358c26053413888551cc620140f5865f188e3a8c09a87530b9d037e2f685f101be06ec35c85ce846707ac655886b03d61424479823306bf1adc360423384e2053438a85090fa621ac0f588f306be118438b823286bf))) (q (q (ReplayFast.packedGroup 6 0x2f24676844326fe2b420d1c0e116262c5c1dc80b7161a3d2458d908303462c2c7558b06877345c419acb1b101e0c9c58643118fc62c3c2848b0d07722c5c403884122e6436c1888ef9160e2c2c58483351621202658380271615201e1fb8b1a90033d2458d47f983aa0e7423b47e388ae1adc58247d381aa1faa3e8c6471e911f262c48e150f8e440c16a8cf68f63203c58d47ad9426460439982491d391e7e217839b08e11e66187859d0e321f8c3c9c77919c91e36799821b01c51dde33890ec83bb0e8430381dc8ea721142208a670d1620ea39fcc4f09591cce3018f9c8e474bf488d44eb80ba13aa1adc7b706b5048e05381228a0f0e1428346e981c22efa373c0d51f911b1e0db92be8a3f16c428f41f5802e07d2192c3250e451a4e18d8bce8cef284c5d045ad86462812193cf2b03c1038e2d5832681ab0c94071408381aa020a0b4c169010505b60b68082821f043c04140d381a6020a068c0d1010505ce0b98082815f02bc04143278b5a020a055c0ab0105038e1938082816b02d404140a38146020a00ac01501c505ee00a817a82ef00540bb4117802a045a009c01302f5192600981768bbb138c30385f28bb3205c58c44a389463aba2d9ca571c2916862a18eae8b2b0234044813704f915f64298a67184915960248bae88c719dc2314563916224ba297c8111619147e7a185ec8a172134529883710761e9c219803a8a0b02f4073815489f7213463b444194ce110448344f192922c12273c84b09ba10f421d890689bb212c41d88390f521a2a1a2c345173904860908360899b1e24728436b88f20dac23944618f5a4574041445d991a0cae194832a851706546c2864701aa0aec14544518812208c0ca873f0592156c6728d850cb9111e2ad847308e20644162807285ef1744353866105ee490216ec41b05ba20b20f9c7e706ee07cc047436b85c64772190cb41021a2e6c5c786a70ba21fbc4c98c17004e2dc405392411b6d04361908b5306d62d04086861916fa18245b180b716e22e3c3308e1b170e203c5ce8841254a2d4c5be8b6316e2198470d8b8705370784089c265150d043619080b716e20a6c19080b706d621048668d0f021a044a221c109074a013c37388c924bd0d3e420880086432cb4180c8591cfa078217bc0a716e1046e06d83b10c26013c33e8877140606b422182f70236117419084bf21520c041a742f785ee398a221ca030762184c43b81ad0d26058408d43ef90823dca1dfc817162d0dae596836b16e2029c05b8649077d0f4e1bf8fa0877f2e7440881e1162e2f1c74d436b965a0edc30d8c9305350da68d083638cb63a2a188c61310090bde1d8860911961b1c43b428f81b62572137caf70e662bca0d7c47908e206bc4ec41e18a120782122c43d003108ce3598c191c8d078623686c103ae2cac360846d03ae204c59141d79d3610a42ad831882bf36143be8fea82470c8c21c8235107215ec90987af01634614175834707d2100c0588176822703844d640918056284c3f483a501221c8c027410d90022a1c39040918c12169c2d983a50af900ae08681130122169c0158b57142616c42d780e1134e2dd45578dc1193e25645a28b9d0b12075c35586b50cc6199c1198b93038e2d5c6e0893b1ab23acc49f8b45173a16245468a4913fe078482187c10562091456681f517160bcc4b98fb515061a3c27c8b1b099a2fa4091815f223d091617b83bf1f6d08ce048802b155e16bc2d38b5701c2269c5ba8dc1193e25645a28b9d0b121ad40e386ab0cce198c5468a4913fe2e4c374878d19ee08cc0598b8a84671a3c615402b8b5e169c77985af012203844d3810d101e2a842d78b3716e216245388a2d13c6169c2d88a130fca17446e089351276327c6288eb312b21aac35a86710cde071c0158abf03ea26445b68be50f1234e43478fa90f8900ae2c48dc1193e256435a81c70d5619bc338893b1ab23acc5388a2d13c60e2c0158fb716d6125c2518233123a13743c487c11146329a119c05f10ea1e4415841f58e2208ca0ebc0e10122169c2d781d7166207d47798b230cca27aa0fcc66521d507d605980910b5e11b20ebc10d022702444fa410d81c204343008863100a0ed46708a0b0e410436440810d0d061a1c00c860114261fa43f28113048a215c402827703f20a3c6c0411381c202440fa410d8c02075c08683bb10ae2012086c88103ae18042d985b10e2e215c08685f311d6044a0ebc8570c0216c440283a3021a17cc088826f01c2168463881d684df180440080910cae075c365859503eb07d4390410d89ce15ac0458872812316c4509826f0622210408686010d0a024441b836324d615e41b443638d0a451c609929f26dd043650985af0b4e09bc188884101c20d8c9358439182a1a5c40488370af2233c08683698be60dac40243638b4e0d8c22d80e1142616cc137831110820d8c93a843d02261a5c41b85790be60eec401810d0e410d8e2d3826f0b5e0c44420929f10121d341b48edd12920d8a1b4c0e104de0c4442080b307aa293c2ee883686c72c446158b0686bf1a5c6ef433d963e370454c431186221a5c5fc431197f20c441378a130fd21f942ee86990032210441c8801100a3cbc13b83ba853b284c14e8a22862316cc2d88bf90d321a5c2f3933e84e31e9c3d4801884df09bc42685a70b5e) (ReplayFast.packedGroup 6 0x1fbc457cc890f8d228e26d891709550f76636888d1bc20f743898d8891231f9c4a6487381a6173a435c0170daa218a0c9c2c7032601ca42ac4110a0514963878525016e07843b6c6cd1fe21d9c50786f314861d22292c52509e919ee3668ff10ece3e0437989f1097612cc046809f10c513d633d876d0e1e078436688550dea13d4079923b10e513d633d876d0e1e078436688550dea1bcc25984bb10d61f5427a80b714b5215642a876c8fab1b3438787671f891db6598830110d62d5c5c58acd11222ba433d88a325461f5430d8b3103c2224457489970eda25cc20a8a3a91470e2c5988821155d227e19587ea91232cc433d8a4b03c11ae60f091b7166119ee59881e1236e1ae45a2886b170203845ce867b1725220624b8de08d731ae49668b308d732d144358b81159a2abc35c8b571662038442c8b9d03c2044c2c48b8b05e630846508fb68d731ae42fd899716611ae635c80b303c11ae632c88810b4e17ec8e485f103761ae2440cacd155e2d14020886b170213240708b9d0b1213dc5f1891e90ef0f4c4b84875857a1d1a439cf6301d921ae0f0856b0a120fea093c70f024d218e3a187490aea14da42ac76703c1212e1f08437086a0062352c08d01121a92424d2891725051e38784bd19ba051c80b41af90b20eac20481ae9053020c1a648079b0a0b2c16281ae8cfb390457743b18c163c5a147c3b10c2619f4147446988d22e72293c99b185a149c78446bb8ae61d2a2b5c85700090c861908b7c855b1f043e382ad05aa2fb228bc6610cd61aea112c4bd0e1e183c28d85170ad60892400c4d316390db66c2840f0cb636143bd822306da0d443f388b50fb712dc37c436d9b0a088c32d877b0b9a0db20afc15f063a3614323881b0446227c1a8836d8df20db4400411f8cc20cec08f86ae8b03198c2c086aa8f6b20dc41c843b0c05091634582448d731ae451584c30b9d1eb619287ac8f6305dc195478da2221f8480f80188d83142c0f044e789ce03b405386c1102e242c59144e789ce078237dcaa101962d2234fc60120d50916122883a85b71c1416d86fe8ceb0e5c85446038d2e26da2aac865061e16746eb450d909e3b8c345883689f71a44346801889bb1f6c36187b488873da48ab4441885610b400c43ef8d1620f21eac3d5036619221ead35d036605da0cdc19b02c50ee62ab84c2866b180c5d5424b873a319210cc1d510ca24b20fac003001a20ea0d1c69f010503b6582824b03ea3f340d18a9704321edc12581f50e1e0ee45898a5d14320cd41be839f07560ed45758135156a012c49a823b18a22f641b08829183a03b43028c05120a132438343358772092c0fa870f016e2c3483287b08347092c0fa870f160a328c0d18b0e85c3182422141f5960a07d410cc0e1162d07d61dc824b07de086458781a3066a187c27d81f48433218c1ea81f5076e31220facaeb16262c1c1f78b0b09a60ee4584824b152e01346f7821912861c440fa83b51ade348c1708ad103f63d621eacb13160e0fbc58584d3077202dc58683d5175a36dc58d865f27910f5643183ef0f6e0ee405b8b0d128e30b49a583d50f6108665838a97156a010458584d314ba286411d8385230637bc10c88b3128e4044482902487df0ee405b8f491636054422b43b98fc60ee21eac44109b90ee61ea83b90636092c3c68c8d03c10f561ea83b9049603841f785a70bf60c444208f7324ce02a425b850c87df2c5c1ea8b07161e0ee44248ab516262c2c18880a7161a1a741f78a968a1b043c38143d58772212412580630c1e12f4387804b1a9a146c28b856b01c2089625e85550b463f1437d807104490ee658283d51626212455a80e1162e2bac11d824b0756286c58383b91bee42dc58d863f16161e2458684d30cea03c21dcc24b07aa0eac50d8b0707722a5c0708b1710922ad45898b0f100e17ec58583350d3a1432403c3d526220cd21eac80710820f548b88b0487ab092c6358b0710922ad45758ad106fe038458b8b1304762a5c1e48b0b0bf602a41ea870302a2039c58a850f06c1212642483b5160921264248841100d212677c824a90031b3c04145079832009a125cb130496200428388491082471458383a31bee2c3c0538b0d100a17ec58586611d121e0441c842f1609212658285071002029c586824b109a45c412783b51c26324c6fb85fb161e2c2c330924b13bd20a611d92f706c118ee4ee91c88a0f18ec2838b0485db0bb41b1450796262c4455a8801049621348b88a9701c22c5c4148b070c1e34945688c3f24962c5427d906715d608ec28348299626092c40080e1162e45c454b884d156a029c58684ed0d3a1c847d28b0a903b125c054480184960c463d886471619092e05b8801049602dc3f18311160a2c540708b17162223645688821026a24ec6149067156a0ed438d90648623092c3f18b0f10820c445688b0502a2142c5298b0b0cbe207454b88218c3627e240ecb09016e2c344208dc1181224d45758c17073e10bc851833b01ce3d7a188c24b14962c12125cb1116262c1c0708b170622092a31dc7e3161d092e4208b09094e30ac2de874d0e9e24fc4118b1511de0fac1258b0f1c122c2c0a88b0484971d4c31d824a8623038458b8b0716122c44589881d161e3824585860906212076425884886232c240708b11160e129c84183110e42)) (q (ReplayFast.packedGroup 6 0x2a2412f8391149a0e1c52c838d14aa23a41be825523020ab40f388ca8fab0c8c8cc425f84be01a403a807700a601e402880551f46046c5448a850c871e248498ce284bf046c5448c750c862954464807500ee014c03c805100aa3e8c04b809302362a2412f823b14b20c6c7ef81fb012a0d2c1a88397017a346452646ad8636102492c464384aa025404c832f0d5a266c4ce8ceb12be4184321885b104d190e03487d514ea204452e864314e2199499b47d580d2400c47b46ad8236402a034c06914c1156647f899c80d32a342ac8a851086046c544806906fa23a41c6839114aa293420487d7104501a6546806914ea046c544807500ee014c03c805100aa3e8c04b8093012a02643fa899b133a33ac4af825f0d5a08ec32f8e8114b101a62ac8a85151a210c03a807700a601e402880551f46046c5448255012649840348a0b14aa29647a589610476082466546b181ce4bba31fc31b1ab91566530805300aa01d403b807900a2156439c86b71026260a2acca8d02362a2404b809914ea2984423855914aa0e343f8899b1d6633ac3e288190f0244ac52c4559908e025c04c840910464e2c3a688968237298408d85591519046e08d80b714e2075c309c81714b9156608d80b711e9046e08d84b98c7e29d2147c4e711e5046e08d864714e1046e35386b114ca01d403b805300f2014402a8fa301c22a1412a84b90236293434e8a6d0bf617a4530411b809e184c147811b10b234aa25cca550ab229341c584b883b73e7c43c81b103b515663588a6500ea01dc029807900a201547d187d514da15648f747d5a59a298225cc6b114ca01d403b805300f2014402a8fa301c22a140498095149a1a7453685fb01522074381892901ce12e2358c7d5151a2104053863f14ea03845428097012a0264483878103c22f545eb865f12161ac43a6882317e201c42a68747079e4072485c7d5151a07849258a60920f18fc53a80e1150a338c4c788ff92be4e2a3eac255104a23fc53c85250faa078247fc07500ee014c03c805100aa3e8c0708a850f12338c4c4849311fe29544088e6b14ba1d3474d8a6091ff03cc47bc81114b918fe2738a8d101e29c431f80b691eb203c538481da00a20748f7481980ea01dc029807900a201547d1809701260dfc40c48f3901e2a32474c38d070e295418d8a5891b329c43328a8c91970df4464834a915f22bc3f8467b97e60f52167cff124760b3c3b386f31f0219ec6c2854a9193102453048a38962173a44ac093013231cc27b488f8752319235ccdb3155d0fee42b880286031ae405b830103c215ac1fd44f5843e3612180cb3106022cc427a832708b60fea343c687003121c614980188e8b0c3c43287f88ddb1a1442992c110a6297c7d980188cc720e441b84310d15150e38690b4895720e489c87a704c50c4e23a8313146e023404486ec803f2c8c00f8af4893f266c6ac900488a70e341c1838f14a22964526830f085e1fe21dec85f1cf90ab618d91811e1e3e4a12bc4c92215016e3f78995193e303c02d8eae847f183c3a2420b896245142e7420782e60f9a0ffc32b07cd070e74f834b06a20df405e8d050fe503ae2c186630d5503a677e80eb0e45016e81a90d0808f2e7c5ce87ef133a257c4ca8c9f1a3a1b645988b810dbe1b740fd849701d2081c2bf85890b062d140238ae9081207fc55781c70d5e197c0e1905b0bf2016a0e1cb9f0fde2cc44ca8c9f081207fc55788cd16ad016e78c834b074e012c38f851a808f07ec5cf87ef132a327c5468a4904120ef45668b45092e1fbc4ce895f1a2a266c6168b81151a29245ab90550c52016c2d385f90b9e361432c80bd0612070c55781c71dfa0e3c333812f1726011c11f8e6c8387232c02484c913c1016e314805b0fde26744af8993182e266c5c08a8d14922d9c7a3801b189e1abc45184ab038608fc7cb4207973e2e743f7899b1d661f0445882d500b2265468e86df03f626744af8c9f151a292435a86ab038e070c8818aaf00f6239417d889515d210240ffc3a910d20d4a074cb9d173e1fbc4ca8d1d0dbe07ec36e899d12be264c5ec899b1d662cc45c08a8d13fe2924103805d0a7a127c2a18fb525961ad4458910303420b54437889b00f6239417d889503fe0e4412b8ae910e2496c58180e906c1081e5cf8b9d0fde265468e86dd0dbe07ec4cd8eb3193e2cc45c08a8d13fe2924103820904162b34156888f0b12221c0238453077a2d5a229c589168a27fc546888f1222125c3f78993182e266c61685bb095611f446480bd08a62abc46583091b09232e1d9804904fe08bc3828b9288a71fbc4ce8d1513360e3c22948c98c8e2dd400d8b67148e17e42e7445393fe292409781c51191081e5ce8b9f0fde265468e86df03f61b744cd8c2d16622e045748409119623a4103847b08fa22d41a583a71e11081e0fd840911d22c0c2dd87ef13262f644cd8eb3151a27fc52488d906fa0e9c1d48acd155e081c229888f01d224441b084ab04ae23ae2c488b091b307ec20488e9160616ec54689ff14920d4c05e80db11b22abc447891109561624156845301d2345a474c31b24b123661558d8491972cc44658b9e919f065484448cb8fde265468e86dd16ae128457486df08122d5c6d881fb151a292405e8353074e0ea456691e3155d232679f823f172522ce64f90349163) (ReplayFast.packedGroup 6 0x2560498a8901c22a1404b8a6d00ea01dc029807900a201547d18069016e29c45308859012a220c75584b8812b024c5448a6110b202dc538809701c22a14536807500ee014c03c805100aa3e8c0348a51012a02640968a750c9e3aac119811b14c904b6049828f1511046e8518a58812f298403a807700a601e4028805501262a240348a51076a025c546892b109a25847928a6519b629a42538d492009025e0348a5101262a241da807900ee01d402a805100a603840a680ad064e32b44a98a8512c229a4538860114ca07e453a4093812608bc08d805300aa01d403b807900a21fc44cd8c2d025a260c04b8dff14f9025e04b8a85025a115c5308a8d00a6015403a807700f20144049822f023621442148fa31a4e33c2096c11b0fe2264c5ec8093045e04b452c828314ba454c309428394c2025c542812f87f223b204bc11b00a6015403a807700f2014409789610fe2266c6168eb3012e02643e3874d0e9e2a0453e83910f02024c117812d1a722a3447887430daa3c0441c884714c104be049812d023604bc542828308a62a0436687f113363acc671878111e21d0a229c12f150a01d403b805300f2014402a8fa3012608bc04b80990f06222c5f542838e9a04bc542811b012e026445742578f0642520a1c2ef028504be530885d025d074e2fc84bd133e28fa097c06914a21c343b88f6d0aa61a8a049c07500ee014c03c805100aa3e8c12b849f14ea114c542812f151a298404990e7000504be2298a85093e29d440890030fc5024e286811b0fee266c6ac8a650132024c27b84c9133a34540e98a6d093e29d40968a5900d2294404a8219061e2194526804d025e0a0c14381fb074e29544e480cb07d629a423a85f70d7a3a8a12bc07500ee014c03c805100aa3e8c2298a8502361fdc4cd8d59133a34540e98a6d093e29d43f6806914a203fc538870d12c2095c279445382361fdc4cd8eb303a629b424f8a7519c6114c3c18a8d15021bb453041d38a1a074a279ca6d0a1a299408d8093012a026427984f714d213247518a470bfa1ac42fa450d94fa15645304245909e143477187a30489156608d80970132156452e8599150a1fc44cd8eb30f8a1e043c48a8d085244922ccc11b00d2294404a809910ba1e6453a87f31cf62672257c30f095d15663428559183610342cc468590ba211c5428453151916660348a510d0a2a1438c830f19761662342c11b0fe2266c7598ce30f12205c39c455980d2294404b809910222a3442388230e9a15644cd8eb30d0a1f1c5424685908e1c6418780b91af2000c23a46438e2608841a587e71ad622d2309c6130e7112be1d9893c88a7046c32143ef82d201ca12fca750cc24cda096c12d14c1095e34288f283a7299453e811b09a62252096c12d14ea046c3f9899d12be0fbc0e98a84825b282c03c807700ea0154028805304be0c8c52e812d14ea1adc40a8982825b046c3fa899d12be04b453684530e7219847b7412d84be03543f4805300aa01d403b807900a225842578257149a035408d806914a2024c04a87f5133a3454096845301ce2a341e686c884af042473985f114d2181c12b44af82361324270889514c9097e08d87f5104e2a3440c8a7504be108c47b425f933a34542578a550236097c0348a51012602543a28a4d025e032c6558a68904f206453a806914a2040c40ec68b1d01206608d87f50236024c04a80991326267460b8d1512be2064073812d149a0424536833b0e7219ac359481980d229441cd845319e62a32229c99d1336114c1f78a848f5b04248c68c5f1f3e15dc22041d3812a02640e986b3151a197c74043ef92be025404c885d0f5a29341f786b28f5b257c68a84af14aa046c0498095013204bc35980cb0cbe29a4740864711b112be0348a5100f201dc03a805500a2014c1ca831b095e29840058a650f5a25842798a690faf102485447ad812601a45288395095e29840058a650ab2266c6ac809909f2125c18d8d991c66115a327c6610cd61ce22acc11b0fe513ce08d80930132129c64187f4895f293418d806914a20e5408d8093012a1fd44ce8d15025e02f4464834c893f15643f7411b8fde046c2ac8a7488a73acc40c43ef80f201dc03a805500a20264029865f1d022a34335866507de29b45388a69021216bc8118c350bea181c4b084c914ca355c27943ef8cbe19ac825411b80d2294408d8a5907060e2452a8a4d14c20fbc1878409111d0fbe54283ef141629e21f7c097013222c43a786b71501097e54281d383a60e4208dc11b149a0e3c52a825f14c10e4604b809914ae1f1212fc06914a226cc356411b80d2294453081d502362a143f7899b1d66338c3c081d3151a214c217905d07dd074e3c48a7c82370df408d8a5514c201a452888650432114c21188f71519046e0348a510636046c0e980bd1b6229a20e9c06914a21eb4536807900ee01d402a805100a609ac4b0825f03a64b8a12fca6904af29943f784a7093d074e10e82130c2e01240e9815500e6039c94e8597095e095c289411ba2ee087432740698fae29b408d8a8900d2025404c825f14ea19ac69686b284bf046c544825f14c20e4452681d5070e29641c68a5506fa1fbc4cd8eb3103a2a14432882707e631ea413c8f700d12076034881980ea01dc029807900a201547d1809701321e243e247d78236))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc605809301ae050409880ff029a3c642f9834b0992114491d845f22d63c540f6414d8c0e07f42708c3301a1035e60585af08120d4c6b8923b186622d478c916b13322f9c0c04093825a181c1d487ed012635c478c864d0299024e096809300661fb406b814d08120ea43038f190696301c160821708de034420a84e121c617ca0a6cc0b08120ea40c084fb178e0804603862f05fe4ae42374133881204b4908800b04da002c096921102ca024c0a68133081204b4303800b07521fb46b8834b028204c412f84e30bba3d042b685130de21c7a12fc133075235c40988409069607340e8800b025a48440b2860700661a842f985030992138422f80d103d2423c0f6c5270fe104ce099800b0752206c0404133801604b490881650812024c1d487ed029a35c41a580d70cba01c42a985570a9a04cc12f81ed01a21b3c113425fa70611b2099c60709c6144428981330bba1c7c10d937314263c9c068414d8c0e1f9c3f4831d063e22d478c84e10be2041c35086ef06b63efa040c409151e0534040416588120ea412f412d80160ea40b280a7025a10240ad825f908e09b4281882303a2053211bc23704822b120b2c25f05061844322840502c90a0e019809302b6097c141811d0812302c3f88993133a305c4af828f1b4e206c60382ab05be204484689cf16162c243358ca50d5e05fc4d18b1685bf0c748428299042e2f9c103428f8066097c049828307520a3c5a88811162a0c746d68d70851f00cc12f8093101a0a0e00587f1132a266c64f8c2d051e0a0c5cc428f88120ea44348d7106a60c7418f88b5247626641b2428398162e74005827590922b32136c85d1172101c281425f806604b41d487f1132a327c3b4831d1ae202f4434825d994a3bca119c817163504b61d4861101b604b46b8415b90be056a100c4251e2a0b7c23741f9933630b44244165825a49320adc40900160ea40ea815a8127102401983a9012635c492680bd194a2bc2049c093063a3182049c00b014e2c0c049831d11b9024e204809280671024019409398162bfc1d48d710696035c0fd923b15f245ac8a58afd178e2f9c603821701a100ce049924d00660e1c578809307521fbc4ca8c9f0b7e02f46b8409380660e1c04c8af100160ea4204809315ee075442f815ba4c2056a04cc8b50fd2184404c40938d4e00cc1c3800b063a479c2dd8165137500ce0058033063a2ad40498acd014e205c55f4165814e0ea420488470a06208c91481d118ba0daa049c00b0125056e411814d88f20b14547412d916a1fa404cc0db1145024e18e935680eb1a0c3434033801610240198abb07520d3401ac0bd1b6100ce1d487d68063401c00c402f9472024c04c8c5b14524bf44b889791a3a21fc0968031005e283403a9049071628744058a08805f4bf40968a3512f223e44bb89270126026462d8a2900663c940178a2080670df41d18936805f316c5148093013200bc01a803280634bf40968a3512ee249c62d8a29012602640178035142200c43d583af144200ce66d8ff5144900c60498a1125fa04b451a89711a3a25e404c8c5b145228340188a15073234ac0ad8cdb0c0a07ec5128c4d144100c604c8c5b1452024c7318a0911f200cc01885e4825b25e447c887f18b628a40498099006600bc018812d14223004506814d04ba07ec498815b9cc60e6466d90f0829b026462d8a290126398c5048c01141a0df41c28803100a177c50a412d92f223e44bb8d15012602640968a25029a285449b837d06fe3be4506414d8126026462d8a29005e00c47f18c0d14122834065918a825b23e4049809918b628a466d837d126e0e7c50e411b87420c9204cc099012503ee73987ad09c2035204cc8591439025e27a90088127291401980351e0901d603a8a0d0e4241241c58a1d1042282203aca350e2a1c5c5108a0d20920e2c1048a1d189a21848064045887a0f8414c83e302ca01cc29e8f2102da1b4c23d80790366056c05381990e4e2f1c3a088230f021e744208845108e024c6c285530aae1fac509848d0fde26544c9899d118e305c4af804516f22e3c5b68b5f1c3e03ac330801b09b618ac7a88918808b2c7c79087eb14261fbc4c98c17133630b44ca8c9f07c20a641f1815b0b4a16f42df80bd012e385c1a680450c4202641e18075044209d4100409986f60e5401240758c420f0c11082750886129c2e38b370cfa2cd2022c0bd069a0df40fd80230fd6284c08e80752526089c36c912f09da12b44868915111201145928099118a332c5f4823b014a2bcc19d8af481332acc55e8099157d025e3f78995193e16f401185bf1326305c4cd8c2d118e1c9c04b811d0a7e2c8c59083490132198419d862b08aa03ec2b18520812f1fbc4ca8c9f0b7a008c2df8993182e266c61686211862025c8d7851104da371c08d80990df62b6a08dcad91b662a7a04cc0510cc20d2422a9090812f30c45698db30df62aac54f8eab153502566088adc812710f41f18165178e208c4238841165d01e6150829902da0594295807280ef0224045884b089501d61bd837507420092034c76110ba208c07083f916321edc605881700a5015638c90b480a72dc40708b7280a3014453886470129014604a809714da01d403b805300f2014402a8fa301262a240348a51101e2a34273884114ea384c532850704bd) (q (ReplayFast.packedGroup 6 0x7c5b5806301c202a456d820909ce21045b88b6f20ce258c4b68c5111de06bc3178aa107160ccc1f58823100e0e7c57a824fa5122db20d7c06310820384273801f035e0fac100c8231d2e140a0d7c01f16d603845b8805300c602a456d8abf16de419c4b688ef04122104199837f0ab62bd2054c4e70cf206bc05441f3873e33e4211867b19b1018e0318b6901df0c040f0856b1e9102a607088590756102404081910a05018e18086a70fda2c8c42c85e280a7014c5a480a900c62da43058805076a2c8a031cb6d00a62d240548e13166e03845b8917f1542018c56d86a716460ed466d8b5909a6238c1808e7d0dd22dbc2ad841515ea0bf47e1406380a62d2405680e101de215c5ac8b7116da014c5a48d0b166e2da407788e300c503be0298b4901930bb40f04053815203245509173166e1fb402980ef16d2007c5b590db16da38245ac40ef81922a8430c8857219903260f98adb075e03245b4885707f627b440240c983e62b6c07980ed054e032432f86c1164503265b681f315b603cc07687ed00a6007c5b580c916b2382459b8de310820a9a064cb6d0192256c3f6805303e62b6c1d789531c9e2cda064c7ed00a6007c5b581f315b60ebc24980c916b2254c59b84a70dba1d3433c8b22819336d44a28cc70926278c2de85bf1c8e175c7ab8c69094202f406080c915ea03bc94d840503f6318a0f9cb23003e2dac06581f3166e381449d8c29049e2dc46ea8b6f076a04742dd87ed10b232b435b861f0632054410042a790220c020f9c71b16460ed489341db891619d200fc01f01532164591406390820c02027c0630c121f3c02781db05c101ae36881f28057283c697401f96463b9455f801f09ce00ac59b8b6d00d60784366876702a22d64269808f15ea08ec05491d10e8215cc09b40a98cbe1e04078408f82a2294c273842f095501ae360801e80573b94635829a803f1fb40298b6d1dca2afc3f6806b166e007c7b38aa100560eac1d88cdb16d22d647a384d31a020ce2015c08f0fda3b94035801f1ece0c040158f4880d731ac292402b95b63b9455f8aa107162db40358af504761fb459b801f0792182c5ac80a900561c0c25b80e708ba0d842878b6e80d71fb41cf806b142e007a047c7ed0bc60c0200fcb6d166e2dcc1808ee5054e007c669808f216e178a047c3ab0eb62a8455f8b5907922bd418d89a50dca023c77080b50fa50a9e18083b71f5e20144018b590c321c245b488e316e1007e56d8b3716e63b9455f830115421bec1c58041054e2d6426983c915ea007c1cf8b710f1217c43ea8cf9045e039c7d58706854f2dcc15385f18a5e0c02153cb7300562cdc5508ee5157e010456d838b0df60c0418c869f0c022bd4153823b03f6380c07385f1205220345b786cd0ece1d7c22e867589ca4e0a2f1c3190a5d156e27380e1085e3a0463b8bd51776180c2f182ef12a90c665b981e11d36156c18c842315ea10543a680f315b6044c8db8b6b08b62b02089cd9f022519ae226832a86cf0c741b3464f811a022409b45d98bb22e5c0538d208c8b029c24483e10d8e1ec22ecc84710463a2c2ec842914021cc441c45d9814e17645b94265908e0992121c32711a6090a321cbbd0e8d18ee60d92328c5f21647b34623837a3542309c0d5021e023a2fdc875203917de17f897f0eb917063a78b26835f21647b381ae828f43e43504127824e17ec2d380a90b824e1c38186e31881049e05680e1024e08940a3804a8b33139c374884101c2166452787e08bcb18ec62345e185a20fda04bc7130cb6025a0e9c71303a6025e3bd80968b8b171407145df8d2e3a920f9c6cf253a07ca162c8e1203106be0d782c51b09177618d8674875b0eb490445c78872485c69b45c19f4a02b466e8859077516961668d8485ef0bdc5b14599826e0064979883a828f051c112456d96fe19943238b728ac710fc3bf45598d9a3e0437c454f9046196460d453f83763102295ced91ef60dec1ca824c850323c41404527972e2b8c1c18afc858f0a849d6420785762f9c06a82c71096081c29992bc8a432144217883c8a2f2dfc5b292350cc2029c5b945119e962b2c4738b008a1b086c84241139f161c44089405b8cb2361460d877d104501464078300805f00bc028805a81d30144074450780a23d6a27ac02f00a21f22279c02f00a23332275c05109d5136e028868e89a300bc02889e8897300bc4e6420580a200bc102449f805e0144268400f80a2003a233c02f00a24342008c05100211156028802f2561114e0288c8082170144017810a827f00bc028813e88970144912434380a20d0a221c05124891016028872287ef01445f6418580a200bc0c243cb805e01441e543f3805e014439743a380a200bc3114399805e17821c8c05112110e16017886e86cb00bc436435b805e01445da4327805e014444d432580a200bc67b407b805e014403d42ff80a2224a02fc05100bd0b7e0288bee851f00bc0288904850701445dc426d80a2119a12fcb250a2e2c82100c3f7060107b61f98426830317042a6886a82b70ffc84c8502829b1d2c2b9854e808f011c5c5414197362e445658b9f16021e2411d84191c6904ce0538409108e2152096c3a70c8500ce0ad803281af07340838152806321441af803081270f542f84033825a181c019800b07521fb42048133014e) (ReplayFast.packedGroup 6 0x19441648b491542129c99c431183b22b6c00f8b73071a0e3c55f82c91541030e42f86b70cc611b203cc29f053201e400c852901860fba164c85f0ca2195c6c0865508161d52127c4251319076600f8b730d6e102442f8b6f14162dac0ec86ad05921edc3288c55082236045a4824f166e3754253896b185232c44cd85c30fea02f49b0424f803e2dcc57a8033154241d41c483a70fea2afc4cd8c2d049d0b269308b7083b3217c62a82c919c906b61c9831b088211bc0ec81ad01120b141bc400b803e2dcc1c48b2300162a8215ac7711c42155c8d540f781ee0e4214dc01f1aaa2dca112c2250f8a1bfc2af835a84c30f841f4840307a9057619182eb05de16b41f0815d06f508fe4228753024508963e287c3056a151416f41f78c1a30ec2b141d7803e1fbc5b941519726029c5b6412796d6029c5c540c986524eba006c00d015b029c734404190262bf2006d24b15d9000e0938b03015a0544130884103ae183c402800301920eea001c12716062bec0fb884102a21794006869903ae177c307880506fa0384273804115f202b45598261249617a40018bdf159e20e46fe82e507d64b9a0fbc127160621040a881d70c1e2014056826103ee492c0f041f790820eec07982ed0c2a16620ebc0e115fe049c581884109ce2bdc0538af50082054457d80ad1566098454a8aef0e421a747d28af2824f20944de864702a101060a88afb04c202b40258ab3152a03840778aff15ee075c5778041014e2bd434e8af306da049a0ebc0ef01c20db4112404181de2bdc0708aff15de16241308a95015a2acc0208afb16061e240f089e70166134c579415195da02dc57a880f1606075c0fb40ad815a03bc57b40ad82a202b4353826f15da05440568af301c22bfc1da88591cfa08fc188415195da2bc413080ef15ee03841da8b5b195a449c57c871b05362bbc30f8c2b02a22f7a14dc71b15de1c5c57f8afb16060d7c47180ad15e5098614d884104c21b5c323801e853709847b38aec84c32bc407780e115ee2bfc1b9829b15f20e2c402861b0c122bbc1378af304c22bea14dc29b071721041af429ba54a0a6a1b9c3b715d90d7e05b89bc868b321c6bb433fa72230ea17dc43d087600643d18761187615cc3a383cf10450b4e1af8ee30032180c169415b87fe0c74281815b25f6062c0f4858a85ab1ea4301405d80ba16047da87570b0e22c435582d50cce0bec03d88e486730ecc4b341dd83ba0c8608d8a12863f0c7c18041cf839e04140ab41e5802a079218fc80f003d0c661048f5883e714241fc81f286232bf457789d115f503be273850901dd0b1e0b683e2848f091c16342fd90ee394217bc61b22650b160f3824c854f1b3c2d88e2c85270c7c884418985ee2df20aec18907a9054e219813c828f02fc06c924b0c8e1da20a0c3a9245d04c60a08b1881b339f418e86471b0a0a64712818708b20a2c6b840bfa49646dc32390f5017e0ef48468cab236e0ef49258e7d01b202fc0a383f90c8e1fbc4ce895f1b0a0d1414c881b13363acc0a98c2d101e2cdc5b68aa113c604c42c48789071e1ddc3e2845505ea2dac2d282a7043e1c920a9c80f0c8e2b6a0a3c7d1017d04c63238b69166e2a842c48fec817f036492583bd236e32ac5748aaf0c8e2dd406b80bf0e9a1d9c02340bfa36e492c5cf8b93168a36f44ce895f133630b46ac8eb3071e32ac5ce83bd170216244ff8d850cb2396407586b505560a6433381c7017e1c9456682a71f6e2e2c02384a508aa0b7c1e540bf85562e7c5c98dbd133630b44ca8d231a3a2e744ff863b03f6087c05f8b8b008e126c3ab840481b3492c1de91b71956034c09880d9173e2e045a28b9316ce1fbc4c98c17004e4152098c32116c5036665580d3236e0ef406c8b7917222cf49218e5881b30ef48db878901b22d0c9c78b3513ae1fbc39b899b132620446168c95182e31a469c82f9105a0a0c080c2d9034a13ca06cc789077a46dc06c92af17a22dfa06cc8e3101e191c5ac40d7a4961da2069c5a71cfa492c1de91b70bfa206c06981011b0a1964323881f01b2035c95193211f5a4ab45838b0f06e6396206cc29925c2218c0ae8531028e3a8a069ce7d0bfa206c92583bd01b20fe46c286590c8e06cc14c81310656034c0f283e108be11640a941318bfa169c25884e10da60a0480b8a41028e0cfc28940d98bfa0364925831081af0ecc2d381010c8e492c1de8e7d236e361432c81b3103e0c2406b85cd01a60a0414980190d4249bc993868102ba04c42f94293820e3b2c0de81db0be50a062728eee81af0c241d985a7202e035c14984b7090612145d587491f021c74140429383ca218c14980190dde17ba080c6cd0da61b5406982c510e5036632383bd02020ecc02480d9178e06cc17e86d301a607940aa42fd8cb206cc52082fd202e055425881e485fb034c27089e08203492c1de8fac81b3036408042a78d9a1d9c7f886f3097e12dc323886305763612142c6591b0a191c8d590ad0f0d06ce32c8d850c8e0a5c4354137871a04da0d7c0a7098906ae7b58b7c82030ecc0804137841232e2054c1ab0366055a047c28505820a1a031cf4104c604dc0d88156803f007c591405397fe1c847b2401f80c621040298abf003e2dac0548adb035e492c0a8850b16922d6432f808f1d722bd459b8c0910422a820d7c053157e))) (q (q (ReplayFast.packedGroup 6 0xf541ba40fb89c60062061c6cf0fb502fe46b82991b0902063ce884305f620e2005c00b16d901f681a89a2803f0824007400b803e2dcc0058adb01862da405f807d169203ec2e88081082a10a4211824f16ea2bd42ae83830fe626544c98c9f192a2f6440693b106ba2dbc12081290ce20c9c4568c0f1b6603f2094c41507f223b427f408181f6030c03e80bf010211b41fc884710720b5c30182eb1402140a040c07d1692030c5b4801f16e6059c5b887ef132632544cd8c2d1d66265464f8d1d01f602fc1fc83c700162b6c4f181331e422dd45098789010213fc380903505b204a45b5876b1f6a0bfc48083f10bfe2a8482f8af5083a39444e483f7044904a60618b69003e2dcc3f7899d12be265464f89e308ba1b3423d8ed70d5e1aac6078af5033e160c136408196ea2d240618b69003e2dcc5b887ef13262f644ca8c9f13c6197c338866f02522dac22e86cd0ece11ec0ed8ed7181e17d457a80e707060202094c65f0f122d240618b69003e2dcc3f7899d1a2a266c6168eb3132a348c64f8ff31a7a2cdc26485ed0bea181c0738aa10df60e3c09486a921961f020b3c0fb017e00c40b340fb818602fc07d814102cf2dd41fc88ed12f9050642e83f90852183441c8ba51f7a1f2c4a040fb817e030c07d8b6f101a2dd44238429176e0b5a07dc0c3003e2dcc5b887ef1326325405f80fb025a2dd47a384fe825b0fe4423842905ae20e44ed8ba481f7007c5b9807d16922d640618b690fde264c60b8349133630b44ca80bf07f20f1c0058adb13c6069414780fb16ea211c6368b6b0e02114c16c835a81f72d640618b69003e2dcc3f7899b185a264c60b81a5017e0f1c14782f90692278c775870105b20a0c279407d803e2dcc5e880bf19562dc406b8b750f12007c5b983c70186278c38086ff099201f45ac8f4709aa1afc3f7873713260a0c64a810109fd01f6096807d028e02fc06b8b751956002c06985f901f6264c64a814109fe10540ad832b0bda317c0dd83231455056e7128d848283197c751412d817e11b406bccab07f2492c42384291046361432c865b057e191205fc00b01ae13b40968b49017e115a096c12d16d6035c253801f1d5e2dca06bc12d16d6007c5b9800b15b6030c5b489e301ae2d240a08b591e922dd4423815b0fde26544cd899308a630b460b8c6902ca2bd42178e81068a20e40cc81bb0f020d6c3808239045e096455f41658fde266c61680f5027d056e00f8b7300162b6c586812d16d6030c5b480d7169205047a48b75108e2d648e08b6f166e278c5b8873d0ec21e741c1813f23b2015420b823717b905068e08b6f0ed204ce4238a5f14a607d206bd1c101ae2dba07dc01f16e6002c56d8dbd0fe22a841c1838d01f62bd2096c769108e47045b7876718da306c2a685570ab10216423876718da306c2a684bb0ab1016e423805a810309b41b0407d8282038a005c08116de007c5b9837316e202145ba800b06be08bc03e8b6c80172bd40428b7501022dbc1b98b71003e2dcc5b6878900163f5455f400b810a2dd40058b6b1b323d22005c12d017a0e9c0408b6f010a2dd457a801f16e63d2406c88a1169207ec6b48b3700160972096c3a7010a2dd4204834d063a3d22042c08104ca2dba040c409003e2dcc04080c30e4e04b4042880d03f62dd442381331046361415f818708ad04b6061872702b502060408af5101a2dd43568541108e1142040c12d02ce2c344088409003e2dcc0618b5916ea211c1b788b910460db432e87ef0efa06540c88993243a02045ec831302ca0df420a81a882cf060c42381668063214401886030f4a3eea018c8511f9600c2096c0c30e4e04b40adc45710ba32ac0ad412d901a030c5b48b710536102400f8b7303ae1c9c5ba8603108e208c41d88370e9a10cc3f787810032266c7598c2d16da38549448b37157e177c09681328537203404480c316ea10c4423829b05ca20e214dc409108e4c4a0ebcb6d15ea0e2c117829b16e20e4c061839f03ae266c6168dff0e022dd43c088510a42167c301439f821234fc0b3429b97d630b414d438b86be2bd21b9c40911d90d7e1c987d50c7e300a07dc0fb157d0a1650982a1145d084e32d82848283084c3b482a116ea0d7c20a8b6d0daa030c00f836903ae264c64a8bd9182e0e2c57a814106e6291c82686fc8717108c21b88670f42132a1b9c0170ed21b5444f435f84262dd41b9881106be2c321b9c76103650d7e3e68f2122323c0c20186488427492c5914141803e2dcc1c4838707062c8c5508abf15b6102410981408187030c59141a998462a820d2c1a50352175a190c78919210b2619087328497010c1b2888483b30e5c67d82511c2d030e06182c90496217c0ec835f01860b242bd83730d4a1eca1b9c37306be0b24061807505ca11d41fc876886e71af4164435f8592030c42988350d160b943d48b6f06be1af423a435f87f24702164c2c916ea030c0ec8853062209c4196c2d708ad0c4635b92128593217c164832d0a5d0b2632b8bc712f907663c981d884970bc40de857b0031076600f8b7303b22b6c1648b370aaa2afc1c686511b022d24205830d16da1fd40ec8adb003e2dcc0618781133630b46d98e511542092c57a42c983b22b6c00f8b7314162dac18882c9157e08243288b4919163132164ca0b16d6076456d801f16e6) (ReplayFast.packedGroup 6 0x2f4c12f85d71641023e024808f050e077412f8b21062a448c3f7872b218d06f60de857700c906367a7836b0492042408d8a130bea480c27d818c820b18f400540a98152029c0058081135d02a61b5838f15320414044837d1662203c0058811160a203421b8b2b1ef60eaa031c719060a01241d78b2503ba2c84031825f0fde264c4ce8c1712be07842bf85930d6600640e0810521b202a40df41e180921c640f08519011613246d59044875f1c641828049039e16744ba885b003215e43ec905119c90eae191876121ba006421b837485d3042408d8a130e660cd403a8249218e0e9417482f10fce0354245874a874b04241d08376873f203415043918d9e1b44087438b90224aa4416437f9022076a1b8c109218d000e001852686d7000c943435f800614421aec0030a2d0d3e001856c8683000c2ec433f80064cba098c0030261011e0018046863f000c96340ff800603fa189c00325650c060018e7085f7000c95642f9800640da17bc0031eed0bae00183c285c3000c1e242d780062b2a166c00316fd0b1e00189fa8587000c59742b58006219a153c0030c410a860018b968537000c1e0429380062c02141c003173509de0018b4284db000c312426980062d92130c0030c4d09760018b5484b3000c573423780062ab211ac0030e4908b60018b90844b000c38e420180062e220fac0030e3d07ce07180830772173a0f4c60310663b1a040c79d0102210c3b08e2103e6102c0f48c1a83e7210c0f9876101021e74053819708260b0c15e833f21fa1b4c6c9919283e71d8442180810f3a48544118e9f03d320e42a6901c83c31c6496f41818006470c59740b18112023421c8323014e02c4622416d8d9e121c37c415f9a6e0944149415d84d209dc092414d8e021bfc6d782410721044e19582c680f31d0c03c8740821b1e9400c40f387fe057a076c8130015039650f8b7681c320dc80f8602807b00f45a040c9814e002a05bc8b51e32138429f8c5e812314041384003800603b43f688110122075a059c0a7102e002a048c0a70016000c40b80ec80a307a434a404f930a0daa01dcb211c822a62001c1e10ad6024405b800b0006014442087b500760b5441d40038122116c0598e9b1652032404880b701663a6c079804f15a60c7c420882307d6000a064c091016e197c7a38bd7108200ec41d4003863e210458f80e102260324593800313a627cc08e8b21164a2adc11d837f1bfa3f9439485230eb2042c4ac87508193062408693a08167013c001809101e603245f08bc701ca1d9c22d818b016e02cc1f38731044a325c59484150e9a2c9c5698a33156d039604880e5178e062c5f0873107ca089401dc7a7007503965e380c9012205345f080e5016e0c7c41c8bd707b21aec01d40c981220322072c7e701c905360a68be1178e062c4d0414d812202dc0a640ef86d2207c78f8d8481270a641f083e50fce0cac9708be70916024a01dc43d087600ea048c09110820da2048c647063d013e0278647063e013c420836903e9014e2d383231dbe38ec087404f83c2013c0c080b717aa0c7a027c0b7009e07cc02980ef01c20964191815d049a02440c0837b0f3609841d2873b0c3e1fac1a780b51e063b82048c259016e013c0f9815d049a014c048832305ee012c100816d0fd610dc72d80190ade14542438d3482bb10d40ae42018da6096402982f70096013c05b81f3012209340b684371cb600642b78d350a2905b6191816d06f507ce2dc903282db02dc0ae825900a60bdc025804f01c20c8c033826122320f8c39d816d23561fac05a85e7090e0d0478d8f030ffa08d2059c7630a05014e05b800b0166014c0c0c0b70402002a029c0ef016e09640c087e50daa1b4c079809101c2014c65b81f300160c8c130873b107201420f9c3230176062c5e38e8b0cba0f441eb854d06f61d1c0ae824c8303096405b804f00160c8c3f585b9030207cc100c43900a107ce191837b004a09345e3829f1401060605b804f0b72038404882590e4203bc05a848d090e06040b683a50ffe472c7708513011643da0c0c0b7009e16e405a809101c2096421b80c900a63b820b6c259016e0c8c130879b02d30a7c12640c9816e002c059c84100a1024602780ef01e6096405b83231796044c3b68c8d0d9a1d9c3fd802506ee02d42488487006d013e07781f301e6096405b8091009e07843b6870f016502460f080910c0a03bc07980e104b202dc06481691dae38ec3698677021e1b9c2718181011210dc0b68a6a830303bc01d86a11082299a0b4ca13029b0a840c040c98ede2f8411681690fca284c2d882a101923c845e0834706e2138c2f98f07029905a65f08bc706463b5c71d80e58da61cd40b483e68123078410080f301223b5c12c80ef03e60b8405b8323046e38ec369825d0ffa043c4118bf10806153407280bb07a20f5c321837a840303cc0488ed701de038405b832310360b2c10085030e6a426212ece3b0da6184a12cc0ef08b508e6407800a846f03cc0488ed71c761b4c08793650dcd089605b831e83e721640f941f581c2210409141db81da2c620ebc301173d06a62008299035106ee0fd8de0805f080c01741a986160b320cfce85056a1c341f58d6683231b548b1400b80162c8a0c3c39706363a7c349855082cf0a9c9ae4129863a0e5c21c86931a6e)) (q (ReplayFast.packedGroup 6 0x4e3a98c150c063a0418d80c9013e1e9c1388831005218e40888375072a0b1412681d9002e1b540f7874907a201bc0ef80130121027e3a98603063620fc4da8563017e1f945178a130e82027c14b852925f601ca05fc83f0ac626d418d90330fd61b4c08785f50bde138c2b882610bf6254410280d1075902ce2ef8659137246ac6c2876f017d02c63ca8c848117284c14289b91e41019637986f90e26283a02ccad304b21fbc032805915c901d6741821906bd019606480811c91018e5058847182a04b40424059908e02cc5688429107220ec2bd8059140e02c40db801880b302cc5688429108e20ec41c80c900b2204c57182d50259016602c84290d6e115a02cc99b185a1edc8e3806315b20164570937b0d6e29ea031c0c910a620f418882711c910166567868b0862214c32f82590606016403283b300c50196345843110a6197c23b81d500c72a4c72388a5133a1fcc12c405986fa3b54741400195a6010c1b58f4f071e2a640008b2105d20b24595881307750006021836b1e9e2b4c1c78a9900b20df40008b1d0c2e018a000c04306d63d3c5948ad3071e2a6402c806505f22e8c3f7899b132630b460b8075166236dc74784cf034e1c1416d824300020d0a03ac081048a457a032c4c900ca163c4008b2080b3016458e8b2915a60e3c54c8f4f06d6010c03a808d01162c841b882e90ac62712045cad300860dac7a7838f1652016458e8075165a02a43f789330cbe09f41908b3080eb2cb454c807516421fbc4cd8c2d19321e043c481bc80b32b4c1c78a991e9e0dac021837d00b2022c0e78b2100eb01d416441cf8c2e01240e78019048e125c10a84bd163e442c2828d5e842b08fc10a8b30847f2ca45968b27047e1e043d390d31655091e2c885130af208fe10a81bd837a2cc210acb29165a2f4469e405980b21944021405986d6010c569838f1532185c1be8f4f00922ca426487ef133630b44ca8d1d163e01644a48b05047e2cc44e28fd30e0208bc17784971abe02f419881550dc24a745938215048d0bbe30b80490a2641e42cb859111b646ac177405980860dac2648651163e005c4a48b05047e2cc44e2880f0da60eac1d88fe90929015e02c805681bf169c06f40f9884603e205bc5f9016d0646036833480f3064403c44018d9a2b521fdc8470a9d0506018814085c7211c17143ef80da25921f4c6290cb905ee314817a802718a400943d98c5219220bbc62902ed0f5e31485b887ab18a429d43d18c5214da0bcc62902f105ce314869a801705cc00543cf8c9a002a1e5c63700150f26318800a82d705ac005417182e2002a1e2c63500150f0e323800a8783192c00543bd8d22002a1ddc67f00150ee6320800a876f14cc00543b58d1a002a1d8c53500150ebe296800a875716d400543a58b5e002a02bc05709d5042e0858fe48717181c26340f9873a319a05bc099016d03de07c80f6868b10bc1a2436f8646171a105c5ab041508a61ce8228866b065c55143298ac64612094c70d0cd1029e0538128862b01c431d42ad81c621ca102c397055901de213807680430084102430b90be314a115c7130455008e0118466860b10ac6c54141a0060502123c329048d08fe801823e85031b4c14042cf8d9a0b3a0f6c31d03d90bbe191884a85c710241b742398596111a095c2ef0255084e42f8798841b211434442078e264a2a0fbc3a70c65078663f82c683bb0ca410941bd908a1e320d4c20d04d1068693b8276831b4ba41004125a4ba097207fd29903ad03b662c82d681170dac1c5836b1e9e2b4c1c78a990086022c1748b21049201241be91db166203b41bc80e7221503b6171828701fe08e2054cb2b138a023e05380ec81170dac7a78b2b04920df44068b31024a0aa2032c11b14260cd2021cb2906d6010c0328b2107162b4c1c78a991e9e0dac0c683a480cb022c03289331639010e5698065071e2a647a7836b06fa010c2bb84e909e20c8c537918d037a0e92021c0431e9e0dac0fb8b3109e220345958761101e002c60382070351022e032865f15a6097c1b5838f153204247a7811b142617d42648043164a1fbc4cd8c2d03ee2cc470c86651656002c3b080ff180e192c1858f7d1ba21f72021cad3164a019458e87ef133a257c4cd8d59132a0e3c54c8f4f04aa0dac596858900fa042408d8a130116197c7cf85f5163e132427b8043110e230c35a81a111660722045c065163a2cb472c8b2480fb2c943f7899d12be097c727406595a60e3c54c8b251e9e0dac0ee8b2104be019438c8713165a2c9c3f789951326267468e8c9f182e257c3b585d701ce01f430891170ac901f659289d300fa2c7a032cf4f06d62b4c1c78a9903ba0784047822f15a63d3c1b5838f153207745908049164a0df4032808b208a184458f80a90fde266c61683151662029c2a4800a815301945698f4f06d6164c1c78a9903ba2c84024837d011641143088b1f04be0eac3f74065811e3d3c1b5824900ca2b4c1c78a9903ba097c1be80a90fde264c64a830506ea0e2e19184f0862b3f4c380430586d610542b1843707162cc2054c0a915a5023e5698f4f06d60e3c54c837d011e0c1418a80a900310c561be836b1e9e2b4c1c78a99062a023c02481dd04be2c840458593208a18443f78b1f075726544c98c9f182e1754264897b0a290c560ee81e181ce) (ReplayFast.packedGroup 6 0x136423e8eae820f000c1c18357020d02564c98c17192a000c1c1805915d2043c56c880f07722b7404a8eeb05aa0d64416410f86be000c1c1836b06fa0c3c02c8ae9089e3442030c0610219013e1878cbb10ba013a086c0031d06043c12c4075845a204c09982a080c3050c0648075021a0df41b581430192211c5e3806102f30744239842902b3205c0ed414381fe0434406880f05420f3c5e3410d80060e0c02c8ecd00060e0c5e383cf00b23b0a083c70115c104063c4822c8137041c303898a80bf051407f404f881a0ce2001c36b06be0a4c741804f00062bfc187870d00be2c0c42881530ee2214418790b50d86043202fc04f00062bfc1b5902b0ee2005640781a6800700540d0829301362bdc72c804f06d62b3c149838f002a068402f809b15ee1edc08080ff0fde264c64a880d0006203c4ce895f13363acc4ca8c9f0b121b6474189cb06be09bc0698125079e0f0435a814300e605fc0a4937c828719c43c7880d0b121ad40e48385117e1e4427a82b10bee151c757410181920a4c00a81a1159e026c57b87ef133a257c4cd8eb3132a327c2c4804f071e272c1b5805b108e049472786b50946197c3339035106e141c3c082b081370dac505804e80bf013c1b58a0b002a0684149836b15ee396420a865f105642ec581404f85263a0c1b5805f009e0d7c03fc85f00fe4de202fc293002a068402f81e315ee1fbc4ca8c9f020203fc0c68e8306d62034001814304de034c04d41439cb20a4a080c293009e00540d0818d06d6032442387ef132a327c6108af106c601d202fc04f05263a0c1af836b06fa0c3c02f8b0310a2054c19c8471086200643d180c918ca32ec65592810aa60fa202fc18d05263a0c1be804f06d60d7c1878c6515ee1fbc4ce895f132a327c02f81c10d5e199400a81a10786026e610812480bf0df4027836b06be0c3c42e8478809f0dac1fc803995d6205c40886f6802b013c01c82931d0604041b580ff002a034c995401586d60a4c741814303a2005457b803901fe040457d804f03c607343c4809b031a174402f812481373a0c303835f00920dac1be8713045641e404d84c900320c0c14390270fdd0406149801504de06a40a181c1009e078c57b803901fe1fbc4cd8993133a30b464a895f0d66160c57d82930f1234e440881010e6d050e149804f03c6005401c80ff15f61e240a181a904de1fbc39b899b132620446168c951a721afc080c1011059050e0a182931d060d7c024836b06fa181c4c5815902f2456c0f241798526013c01c80ff1d060dac0698145901a000a0a1c039027703fc40783ce809f0a4c741835f009e0dac3b880bb10ba150a027c36b06be0a4c741837d0e3212bc024830f0512079c8c7804e817712bc38c830f0285013e2578049061e1c64174828880730a4c741835f00920dac1be8039061e1c64257885102a635e4144893903ce42d43b88bfc80730dac1498e83009e07040f1801515ee0d7c01c818d01762bc4925808f000502ee06482930fde26744af8d5300be2bea01cc84703a2032402482070e2608ac3bd80730072091c2a9851b0a2a465c3f287e70d9e051409d8d9102f202ea027c293009e02f40c98db10249064e064836b249601d64098002809f005457b835f06fa34ec3088607035209bc16d401585263a0c03a801506be0dac1be81d5009e01fe1848d80809f217c23b40158c2e0df41af804906d607540ac8d7503720bbc00a835f06d60df42cb859100320c0c03f828704fe064c42f804e802b185c02485190a2606542e68713002a34d2177c35f0092185c1be836b03aa35d40dc8de709c617ac00c807f06060a1c27e885f0d9501d6741835f06d601d46b9858f0c4612ba02fce830352181c1af804909da272c567837d0fde26544cd899d1a3a327c616895f0ed60be417786b50ac2161c2df80cd0662134402f8c370f72247425084d90dfd0bbe3f78995193e3a0c1be82ee85f31abc177c1c11da50b6e1498e83024a0d7c1be82db0fde26544c9899d193e305c4af85bf0bae175435780bd01ce39dc0e08f2303410ba60f38f011ad90b6e1498eaf02490b560f181250fde26744af872d1326305c3c485670f220b542e98afa85ab1754193891b113a3aba074c66101d10b2640783c2846f0cbc1c680ec82ef0fe422b40ab82ee02aa087c381046d035606a810f23f2180c2fa412b908e3a0421780e1025647f214ec81305410a5e1a6835104420baa142c08f03ad086614287e704320f8a142c7eb0dea1be41ef87130a96041213ec823078246aa133c6cf1789091e3688e52848b0f3c0e740f381e60ffc1a6834b048709440de40e383ba038a11fc4b30469086600583c50d9e1faa05fc2a1017e044210ac42307c21f547e8847103e242c2102c18b07b2085c0e7c3c100e506f65188eb100a101de044805100ed06de1ff908f19f609441a68351072a45aa0dac3bd076a00620d3c8230782306a0bcc1b702f1053e1cf81d6822320340eb40bf811e0a8204fc397063626544c98c9f182e16fc2eb80bd01ce4b8c1bb814f04ce0b12046c74d00b2315c00b40238182008a014c43f0112023418d80c90f524b3c14e87eb0da6043c1bd82e70e8e15341e84017965a170459540138c060c6c0648c150026169c76f90330346043c05d852b0bea06d42b18439106215c40bc806d12a1)))) (q (q (q (ReplayFast.packedGroup 6 0x3432880430fe2265468e8cff133a257c4cd8c2d007601640648b1d164a2cb459480170b1204343b5808d015a2a640298aed01ea3fb416f835b0cce071463e408d8bfa0da471d881b1b0a196c32c881f0532024c04689b905020ab2029c4391dae0c8c71d80531dbe3dec1bd82e104920354301847f136900ee1618b21164e05cc006865100861fcc4ca8d2318f2045c02c80db035e03244c98c170676039c2ea899d12be266c6168eb31a3a050c01d832308720dec2ca903306ea093412a83a1165219cc3b584d51532002402e80e88077050c0b9800d0ca2010c3f989951a4631e408b8993182e032406d85d500b200ec0d7833b133a257c4cd8c2d1a3a0f1c087800f15da080c07a80f6821f0da42ea84c90676039c6c1861110363e847378d85103e043c562414382e626bc064411782e64694596410f83f6354c3558299009207042bf85a502ae09ec28c40df91f6361201dc173234a0324328803b04ee0b34134816f050500ee06d8b2100762c7206dc65104bd02b63ab8e0080bf017c0b887a0813318b43f94091902e1f8a046c7bf20321d22041c06d1b0901368018456801b46ec006403b92662ca2014caed164a1fcc71b803a801b0b0c014800d01b6184404c836d06a207ec2e285cf092e30dc593400d809a0bb401486511b0a19642e2836d1036003418d93cf009605cc90280130fd607d40a282bb011a020c18f85c90a31020e86a8571010502362d18a7701071e9c3a3400d809a0bb440d81b30ca20db432c8d85078600a4161810f010606540c088b5016e050c00687f71326305c5928817152e39045854083809a0bb440d81b31b0a0f0c04186d302e601f4044c817160901f618e804504e223ea026c029058606a4064836d009a036c308809922c207ec2e285cf092e30dc74c404d83520db4902807d009a0c6c1a881fb065e02340dc82c280fb01340d4865106da481406480290586043c6c286590346060445a84b10112113426480b70fee266c4c98c2d182e2c94596807d1651022604480c880fb006c3758b60809b06a41b692050052361432c85cd0b96013403e80b70276115a026c651240a4f3c025804c81130f542b985751e3901f60d48651058602b499a8c17019200ec5d9404d83ea40f2014cd85009a05cc01482c306da4814328876f0cb20584596807d163901360b980291b0a1dbc0d9836d0ca2013418d80131dbe09b40f9404d81be043c32882c306da05cc90287f7133a257c4cd8c2d1d66196c0ef804d005236143b781b305da17141e181a303021f9c45a817b01222c9411281170112066412981ab247e0bac596835305762ca43a18781163a2bb407580f5064a394446f902c83570bd415c87430f022c744cd8eb320862cb208bc7e7188209c49c691f2812309b408b85cf01222ec206fc2c3021e0db40b987f7133630b40148d850ede06cc2e285cb01061b4c76c81ab01be132424587410f0242e20dfc80f046505ce43d83c2828719441e181731b0a196c17682b50396077c1b68143022e11140bd81be83971b4c3d08d8f21fa14c443841b99c522c9a00bcb1d16562cb400b81b880530b0c087836d0352481432887f7133630b4197808d00522cac58e8b2d03732ca43c185b283570b0c08792050ca21fdc4ce895f165a2c9412f92b683530f0c40790a083030d4410b818083470db432c8d8503ba06520c0c18106a1065618e887d0303087419f40ff8cc219945b3402981fe2dec59c8b7d16f21bac2778256802700a40094179901e075a0b7ceab045905860b085fd0f7e130c2418f450a3d051676f81a306a1050e3b081b305da207c6c2831d0eca0c04145833e8277177c96b89b90c06467a087c6590586043c18d837d1d3e17741a6834b01ba01cc10e816e821f0604087812581b6361420783ac821f4e4c161410d8f16321207fcb7b03562dda04dc7e70daa1b4c414407b875e1d2202fc16b00fe072c0054003821e03241b5800300f601a402f407f87621b4c3a04061839a026a001c36b00c2000c1fd82c901fd000e092836b06be043403d837d00fe000c07f407f983601fc064884702f20fa2001c80f06d60d7c09283cf00e60c24412813b183604340308003009201ec1be814504220bec0a18193831a289c083418d8fce1b4c00583e682770dac0928c1b00f60d7c0868003040e0d0409d8072828723c49d941258782043e03d815906d601848cb880f01fd01fe924807e820f0a64970824f07961222001c14301fe01ec13b828306d608b40c9885f059a20440ed81a9024a01ec12c82c700c2043408e800306be09541b5880d0542043c4ad8e4f0cca0f3c1e080730532041c18a818d03f63aa2087c7890b12043c1589043198e248c6da90c3181e36bc066819520c6127412584f8821f1e244c4898f198e36d44af8c0f1c9e19c408741a986d6051c0a241a1a0c6170a0cac0f507ed064e03d814301fe0dac0c983f906fd064e0308822828701841b59197019201ec0ac4133853e1ea43a1410f9b5e1c0437f8241093d041e18483f5053214e2080c101050502ee40783c080f701ec001838300b20b2457440958176015203dc7ef021e049404a85d103c6000c1c1805915d2203c1dc8add1ff2000c1c18ae1132632544cd8c2d1d660d7c02c8ae904aa041c3c7882d0ce21c0437f8241064e01ec48d88e5205a) (ReplayFast.packedGroup 6 0x274082407980020fe41e783c1178e01cc14c83090422064a02fc0010cb202dc0434043828e000201dd1eb01d900860108b4c805700042049174804b2bfc5ca8b8f129e2b22010cb5115ae031c916400d80021adc01d40078d6e0002002caf1169e04e44088fd51612031c55d400185860014021805f1d0a065c1f587710102001c02c80010192003401586a707d21fcc29e8e0f132a264c0128c9f1a46305c78990351fae07ac4098333033e2d84563801b09aa0082015c00500be032402180811086204c03c8b7a800b001c02f80590002010c064800d0fe6265464f8d23163e16f424b800515da204c59587670d9a378437981fb06660fac0158088800b0034003805f00b2000400287f3132a327c0648b1f0b7a125c4ce895f165a03ac19e8fd71652264c5ec8d230086204c59587671bc207ec199805100fa0222045c365008901f63f989950192204c59586cd02660f1c1f58c9f206a37044e98993182e2f644cd8c2d00fa2c84022808b0c0623f41c583f1163a0adc15788ea80fb006c26a844b051e0532015c32308720574790802a800b017c0648005176501e645b809080a3199c21086ae808b22ac1ad80fd20f5010e1618007000a010c02f80590fe6265464f8d230276335481a8b271eae303c2de84d107e62524008400580be03240548091108a0012014c84524c21044071402590860b4a003c0070585004e5a78abb0c3a3f52003c05f01920034014858d008a0c6c02880810ece1b340038c8d00260f5c2ca8079004a01f4167823501461bc425d8e9f08d5028e18d8c8d0d9a15647dc8491054602d43a1883106f501f61ff80a706dd01e6135822102da02ba028c029008a115c18d805f0b1a00341ff8439014e0d1c69b815f01e60764028865305ce193c0b3837a808b017c01480c901521d9c3668045022e0222022c05f019204ec01480a90ece163404086d9008a0b3c3f78995132626744638c1712be2ecc6d88eaf092e15646f0851d044208d459084ed00360cec6f486611aa611f40ce80a50b4218ac0bf84ad102e058c45e8914808b017c064813b005202a43b3858d0d9a0cbc1e383ff063a04cc03e8045174e11ac13880190fe6086c1108ca50e8201e42988529132a264c4ce80a3017a147467d8073118e2f644af8297082a05f408e80cf114e22ec5d9811f0d5e066c315411f8cc23bdc137411787fe022c716409fa33616a2014c02900be02a404f8c151036004a04fc143028a017c06480a90052045c3f781290b2a205c4ca8c9f0b7e26744af8993182e2c2c3308d53023e070404f8a96828b003402f80c9005204a4183402989e22c9c054805f07fe0c74022827102763fcc5768b1d0fde36c44c980bd17b2385c1a681fb06fa00a43da81e90ca620fc00c84151c52138c3a6808b1c9900a618e83ff0276045c592805f015202040648b2d1b6202f41a6837d0fde26744af80eb1326305c4cd8c2d15da00a412f8b21023a1abc2e98b2902fe03d41c24143822e06bc02f413b801a2c7a094c31b00be00341ff8439014e06da06ac3ff063a035465d92fb031606f208bc05f108a1dd402f9261108a104422b80e3829603241ff831d1b020afc8c3908f146210f41ec80aa815b15245b3405f9662203c4e280e3015a0034094805f028a04ec08b8fad0285045e0a286cd0e1a05d43b981168287038c4e2805f028a2c1202fc05f19dd04ee3668007059e1c2c77683af0a963ee409d4129938a038c09481d7028605141bf41438252075c1bf805f87822714071876100be46ac4d083ab02c2050c684829f031a49ba0a1d1ab02860f920b0c76100be46ac122810505320ec40ff4129938a038c0948cef028b1d8402f83c1064646ac1f38143853204ee1e7807282532cc4278800d015a04a402187f3132a348c68e80df078e2c7c5938ad3005f46540174129938a038c9e0876100be0ffc51883cf07824c3208bc3cf0251044e111824480470f3c1e085bd0b7e01cc1558022821b485412240e39662203c08682fb138a02b415a80e2821b02b415a8b31021a203c05993c0821f1d9c63681970d9a1d0c3a082bd07b504364e280ad056a2cc400689d3163e2cb4593880f01b6010c56980f78fde265468e876b1a462044017c02f001d038e1e783c123563a2a06fc1e1138d036e1e783c11d3e3a2a06ac3ff104502ce13e83cf0ef502c699c8aae815b00f4598408d86b60c9416f84db1c0d019601e81d6807700ec5cc803d901e0ee201dc8130771005e36f8d690079003616180170ca200340218173007612f43f881430ece367c3668de11226019455b87430f0209c43d48831058a02b4576808d09e102b67aa8b288077003400b8651008605cc0648b25163a1fcc4c98c171652009c52380ad165600ec27840ad85522ca400681730ca2010c5928b1d0fe6266c61680b10192264c60b80271642291c4ce895f1d66274c8d28b2d0b121e0c5f586eb2086161415884c905a2396435a865f0cce17b41ad85fd05be071c54c4093902e2024589408d8646488c1bd40538d9a037a01dd1a5007608d451e403b8d9a1d9c0648d850cb20a641f7937d144e12dc1e8401789e2038c16181730076005c32c85f90bbe46ac4dc805306d202cc71d882f04e217b4270811280a719648d585df234a03246c283d502760cac25884e10cd5005e5938173234a)) (q (ReplayFast.packedGroup 6 0x6601580050002006435682230105006601580050076203c0368457001700045038323014a05c412283cb078a0a4414a80190016137c133406d901e0b24036803b0056001422b80898002281c19180a502d6283c3bd8235187101b6407802b00760034036403b801a0b240158005101e00ec0438fad25da2b446d98a96810f00ec0448713010e3fc2044c7670d9a09141e783c126fa087c2a584c102da01f63a093831e0615ec8be810480f7000460d840b08ca01ec1d781191f0209fa016c0011bc212f40a3402b805649c4164802b15fe2aac1c487f313262f644ca8d23193e2d4c002803915ca0224564880f00ae2c5c0168b8e8073032c03e8f588057001416480390056203c22b80010812060c051831d08b20f8c1288bcd048900ae000803908120034164802b000a203c02b8099848a0b3c7dc822308d608fc45a4039859200ac04c8013015200e456740a99e761fcc4cd8c2d132a327c6e38db315521124553401380262bc204cc02b001a3eb400080050ece203c79d87f3048a0f040468ab515d6266c61684cd263d02363668107076e0fba03ec1fb02923782015c005000201f4204802b243a22d41b688ce811300ac45a80010812487411080a70802422203ec00d00fa022404c908d0bb6023204cc089001a01f40018005012e0262044c00d00fa000c3f98993182e203c03c8088814f1b343b380011226051a03ec80f000a01f4043c21f048901f6006807d004a0b24046865f101e001422b83a500020fe405980870e26206c122824706124e5418a82530432116496c408784c2021a046c0030fe626744af899317b232544ca8d23000249f405780c680fb001403e821f010501f6002808d0d9a1d9c0068de11fe21c4c130854b27061d042bd8579101e17cc1d2807c811b00040e98146805f3eb400f4005805e49c40178005102201cc58b401d800200740a34071a2d6034411386d300e21d241f483b0805f20440028001005e1ab42a080bd063602348b580a5101e0f0c6d88b08814b000421189e4811b000420493cf0107203c122402f8106115c041802f000a0034000905f0fde266c4c98c2d182e20345c68f0d1a72039c1178f828107020c99180730009020e408808280c304240468061079a03ea041c083001a00140178073139e2b443f789951a3a348c0528237187e003a052cb090fde264c60b8c95133630b44ca8c9f1a3a273c1aa848f162613243c48ff31a722c1c2218903011a4d4c585882d034a0b6420f408d8236181c5098baa810700143e88073901e00ea017c2c9005e2a9456f8db3169900ee0008423140e0c8c7128082805f00343f789951a3a348c017808d00763eb4039408d801a00bc002880f00db115c000839b07f2108c5038bf702d61a040e7402f801a0b243f789951a460014000802f1f5a01b42118a0706463894407808382d6073a036c03b187e4bb454b8e5515a100be16487ef132a327c05280a6803b00042d3801d0bf211046c284e300da082c373401d80020e6c2fc84610106082a00bc3230002108c0ad4005802e00149914017802e001493e40178002007400b83a900661024002804310222c245838d6922ca120200bc00500061fc44ca8d1d1a46350c00b881115a200bc58440178fa200160029271000a2e1c00e8001002e00cc06c908516822d4c0fd8d68802f00145c389f7078e000c572880f00f23d34564899504123474691800e800b001491b8005003a000400b808d006642149c281fb22962cfc6b48b50811b0f1c0018f4d132a347469180739a862034766924f001d005e002801d000201cc0199085270a1fbc0fd80c7132a347400b4073800a000c3f889951a3a00046a1880f078602d40634005803a02940398005014a3d344cd8c2d016d001600e80a5000a01cc0014005814a0f1c00e87f1132a347469180731a860014559801f159d01ce00083f9080e42145e3916b06ce07b4518824f040a203c0c68a26800b02943f889951a3a00046a1880f0786001407b803981522ac2012c00d2119008e0128b16803b0074011803915fe2b2458b8419243d00e600e80390046007479d87f1133630b44088ab5099a370a00ec01d00463cec3f8899b185a20343c292b4803b008c16487ef132a348c4078057003a2e1c57f8ac916a62b9418c8aaa80af00041fc831d01b60f3c1e08073053238945188459178500761648023003a2be45788acf152a2acc0658136803b008c16487ef132a348c79d899d1a2a00744cd8c2d193e34741e38057016e0234549801f152102de5c1878917b50236046831901533fe47ea8ae0811b370455840578fde267468a801d132a348c68e8b4d15ae4e6c007402381524c8400680a900460b243f7899b185a3acc4ca8c9f1a3a4da4337867126b6204467f8b1115d62a5c589878901ea1c0402b88cd0119008e05493210152003416487ef26d226744af899b185a265464f880f26b620445888aeb152e3bf46e187891b5e008a054c00101520e9c16480a5014502a6054927d015249c416480030152000406380df016b203476680f7170902be06f8003101a2bf45548ae305ba17fc72a8efd056612e2054c0a50592000c3f98995193e029e4088134814b203c03c40a38002102418e88a1048635c204ec80d170a36fc59f408990224d4c9534087874a17b42f7902900fb) (ReplayFast.packedGroup 6 0x2e002800d0012005c00c8ae907861fbc4ca8c9f13363acc616801f0016021c22b401f96ae2e4c12a8b81173a27fc5a2803f0b122e6423487c517d60b440124019800a00040068b8115d2002400b8019168a1c4c04b8b570fde36cc557804900c202b200cc005000200345c08ae90012005c5c987ef132a266c4c9899d193e3acc6168c1712be009c5b38019155e007682f823280332e742c48b9304aa27fc6e08fed16ae029c5cc846917d60ac43e285850bc1005e0028b9d1606000c00b8b990046006400f8005002e2e640018b0300122ba40068b81173a27fc0008255003a2d5c3f989951336327c7598c2d172611a43cb802500da2d12012c58920861614158903507ed008e56681f90fe1007e002801717322c0c5748b9d155e36f44cd8c2d04ea00340028b8115d22abc6de899b185a3acc4ca8d23193e005c58180090db22e744ff8255003a2d5c8bc80cb1eb20acc5c984691b5e068410788d1206a0bfa00ec3c300330014850801780060024002800d00021d9c366801725461fc403d8995193e00645ab85bd092e378401b8a0f0a9a289c1f4824f14010066002800d002e2b3400492a31606014c3c08fd51725005e00b811d00121b343b3800515d22c0c001800d170200040538b570fe626744af801900da1d9c03d800d000a029c5c08b9d168a09141e78e4f26fa197c2a58d891762121c0828f0322f900663f9899d12be264c5ec899b185a265464f8b9d13fe40d465285bd018a03ac02884970de62e4c3898b450b12126475586b5011608f41c2401780121b343b3800516062ba40068001155e36f44ca8c9f1a4600e45ab83c3014e4a8c14d83f91b0a196414c83ef144e093c1e880ef01862fdc160846e801300145c5800d0fde26546918d1d15d227fc0048acd1f5a08dc00f4009800a2e745c5800d1702005c5ab80010032002408e8ae913fe3fcc5a2806116ce2e4c00dc7ef1326305c1a489951a3a1dac64f8f57206a26744af899b185a303c75789a3094219b42024017800a2e745c5800d004a0f0c002800d0002002406987ef133a257c4c98c1716ce00645c0833b01ce005c95183f908460c8c0528f831e4205a200bc00d000a2e0400081470c2215940e08d52801300340028ae9155e36f44ca8c9f00122d5c691838f00462e2a004c00d000a2e745c58025000a00345c0801917162e7400b92a307862ba45578dbd133a257c4c98c17133630b475989951a4634741c789ff04aa007402e8b670012006c19d8b93232a31a426a80e8803300145ce8b8b001a0064012cb990e9e011a00cc00517162ba40068313132a348c68e800313fe00640178acc803300340028b8b003200ec5ab8025173a2ba4189899d12be264c5ec899b185a26546918c9f1a3a2c0c0018b8113fe000403c8c21168a01bc5b38165172501be0248b1b1f820ecc5ce8b8b170227fc3038b93008e465407a875705be01bc05e8d3b02aa070407393b10d5e0e6435a406f866e1b6c6af403b87860096006800515d2009456680030626265469182091f5a34744ff800e804b00145748313132a348c64f8d1d000627fc0128b57206a36c40628eaf07e6205c007402580020ecc002800d062626744af8993182e2e045ce80d316ce03fc19d80e7004a1844024911702ad009607f8986803300340028aaf17162ba418989951a46327c001801916ae008e02380cb219500661e18005155e2e2c574800d062626744af8993182e266c75989951a46327c0018b03170239046e08b6716ae169c00c8acd008617e41e94019800a00345c08b9d171627fc12a805d008e08cc3a68001078e00440fd8d8505320c52002c0050032009401180bb030d008e0028019004a00340008033007601f43f7899b1d6601bc03b802300de01dc1b689bf046a1e1497f8e150e9a044c61c407780020ea41e083fc80df00041d4840924fa143418e908507fa06f46b8807700de02aa03ec03b000200940028d9908ad00ee00c8001004a00cc002800d0076203c03d8235059d00ee1b6800108121b343b39175044236643f488b5184e37842a584b517624e0c1f48f030af624940824025800a203c012927100f64c82012cd33004a00ec4078019000a0034000807d0016028c7d68ad1046e1fc44cd8993185a305c04480a9263d022632f808926a502a63c4839d105a1054380822f23fa0de48bd8b0a81470014407807d003201b40004089874a3de203ec03b0592203c002807d0056022422b407d859200ec4078005007e115c00083f90846281c191816b014a1dec12283c9078a087c14a8218807f00043b386cd00f6069c12283cf103e4df418482110a9636241d5807c807700fc01d9270807f00fc01d92c2807f203c00c8001000a01b401d927d00060b2406f8025000200641d9803b101e001405980c7048a206c10f8309062a23c413f803f101a2b8c7eb87850fe6264c5ec899b185a35647598afd167e3e3c5c68e590f8a13dc6d786711da2127a01dc80f000a01ec9908005101e01ec00182c90032003401d8fad156a2bac8a1931e811b00041f58c1b066612ec0dd408980f608d40ba407b8ece000412283c1011900ee00083b3007601b61038244807701e40008767034e1b340ba87f31336356497f93690b1200ec03d8245043e0c241089359226d00ee01f8279110213e2015c00b0111))) (q (q (ReplayFast.packedGroup 6 0x6c0168f3080370e94000885d0736006c2cf81b50bde17b48148105079e2a2a016c0030fea265468e8001001221740d3874d01390056000800910ba1d8400a4021800200240168cab004100b600081d507660c2a010c0090002084c015803d004a0082015c0310001008601081d6805300041fc8214804f0004187885d0f2613747b682f10b36306c362402595d22d5c17980b08033069c3bc8244801300140048001003210241a0814e80130014000801908120d040044023901e01e417d40198032001403280218192001c14e4019800a000400c80750191007e002839e803700041cd83f90846281c1918a6f22ba27945fb86810549006600281d7073e003e007800503ae0bec407807a801f003c009c00503ae01cc17d400f800a096400782d7040208240eb82cd05060b1c001829300260974116823b1a7225c44bb89791a3a348c4af88f90ed60c6419b8c1d06c20334415875080270014149820105ae096414185a7008617e4116878905f9003e002800983ae203c03c837e800b000400280c9108e002c0048a0b0eea00a404840098002001400582e3019200241f4818b199e115c005800104ca0012005c001000a211c064800b001e006c00c801315922e3c57f88131faa2e543c0810e803300045058847085e0d1441c9213111a018c11a4013800a0164000800b1416003c11b801b0fe626744af8993182e2f644cd8c2d132a348c64f805b0db203245d9801f002640d46078dc100820064330809f16c1007e0028059001e08dc0058001108e31b4446808d0469006e0028001108e032400689ab00020014423800d00b2003c11b800b1416006c2178e810256038430186970d32276417287f308ea26541f58c1b0596348c2ab889106520e442f387ea803700040028847001a016400782370016282c02d86d901922ecc0098ca5019a032c06287f3132a264c4ce8c9f17b2305c4af801b0cbe0064020401b801a0cb200cc0eb0b7a39641468020801f0014000800b1416016c02c80c9001e006400d8aff16c62d4c0c48c09155626ac000805b108e2234087827107ba09cc0a9401b800a002c0008a0b001e016c00c80030db2016406487f3132a264c4ce8c9f1a462f6460b895f1766006c00f86612339007e35585871cb203ac00f8dc1206a16f4607804100431abc0288385039241ec45f88c11152243c39f80fc803f031c22b401b8006000402d8059108e31b476783dc803300040028847001a002c505800f00061fcc1968001000a211c0058a0b0c0610c4181865f001a03244ce895f0002366c35781c102ee11d2005c0050002211c00580190246115a00cc019000200140058e81108e10bc41c857b0f02016411b80c90afa30549258a67025a08a43fa899b132630b460b801b054e012c0fa86ff099207f404980e480372d3c6d98aa6803300040028847001610bc007881d041a08c47d98103079a1fe408a400f80023a04423842f107215ec00792130f5e2e941b8830320ba063c3cf400f8002211c1cd842f1d0220e42bd8c1514ce09c413181b104720dd4859847301421d242a68c1a80170014064800b13560014000884701920034003812d077d002e00480050016001c001800100b203243fa89951336264c68e8c9f185a305c0078019206a204c5c28afd16c22e347ab867308c61dac07a8982803334740108306801f001c00090810852115a005c0050016000c3f88995133630b44c98bd9133a257c68e8cff0032348c02c80c91e2636c475788171d32061400740198006000402c884701920034096830711aa327c6e08d1d1eae042c00c8af300362bea00cc0eb1fae370481a80510032354c221804480330e1428380f507da2c4a006ca5f14a6180c637400b835e0012004c0050002492c06b8456800b00040028009001a2d5c00580350a81005e03d80988017001400b8acd16060e1c0068b9d0fde264c5ec899b185a2d5c00586d9001200046d88eaf092e2e4c11d928917323cdc3668de10de607ec11a8ccb006604845574017800a00345ab800b00020024204803524390036005836d0011002e0008009001a00145ce8b8b0016150405e80171b622d5a00bc0010d5a07ec1c985410812177406e914b1732026c5e38d8527aa0aec1608a270359002e0028b9d171600240068b0300162b341c387f1133633ac616801716ae00645c98047251208ec3a68fd517321e043dd83c100fe096c45a81fb0db6070a00cc00d000a005c5ab8b8b1606002c56683870fe226744af899b185a33ac4ca8c9f1a3a2e740048b8113fe00046108db11eae2d1475780eb0066128455788cd01822e4c02380f507461d6433384b8802f0f0c0028b0300162b341c387f1133630b45ce800900022e4c9448b9901b208ca005c0050012002c1e187ef132a327c5ab8001074e102412283cf078208740fb834b017a22d42e1908900660bca005c00900020e9c002800b16ae36c405e8d71063a08ca005c00516062e2c004800d17022e74000800b155e16dc3f9804713261d3c60b8b991c82051c02f8b6680170494004c005001a002400b800b254600641e1802a8033002c00b8005001a4a8c19180a5141e2ba411b87f1132a327c00083f9001200645ab8dc11d5e2abc24b839d00d603e437c81d10ef500660058017000a00349518323014a283c004802d2141) (ReplayFast.packedGroup 5 0x80412e825900120b5c0098293058e00040eb801100d2003c141826906ba0404116823b19ae34e4078841b083a25c426b845306b500460a7800b8016007400580011956002c00c800b000200bc00980030012203c5c589ff15d22b345ab87f50412265465f81bf1a3a348c25483c700221b7a00ec00110ba1dc400e8457000221740048c6d14e6306a00ec9410001004e000801310ba009400e802307f2108c5038323014a417c00c8bf71d6a11d418682a503e247b40c883d8804b0004009885d003a008c1fc8423140e0c8c0528029073a019c5fb837b1d6a11d40f7830d0549008e22b801d8002004c040801d025e06fa00ec01900270014000801d00250056002807b05f5004e00281d700260e7a004c0010012282c0118001002a00243b8870d1eda2174446830f004e35040198c1b1d0a0092004c01500020024016802b000e00d4850402b802a002401680c9000e400c82c4009805a000400a800900562d9c017c1410102115a015c015005a008c015802f000200c401ac14108ad00ce000885d009e0252018c023002a00b401590a1005f000442e800919560dcc040876116ae2ba45c58b81172603fc44c8e1b012a2d12015c023005a000400a885d0192043409381d713fe2e045818cab00062ba45ab802b17322e4c09f91d9191e1e5a015c0c9000200546558b5710ba04345748b8113fe075c03c815116361fd409f89930482105c8604023805a0054011845700020c3c42e806919560dcc040802b16ae2ba43d0842d027a1ae2016c80f002a0066000885d003100ae003876100460004187885d0fbe01542b490ef23261f9c36a88ed060a102c151402380020e6c1fc84231ad90076064834107f2056200ac005002a0a8400e828480430014000840906810076002839f002b00140048001002a075c0648007003704b40ac4015904a001401140098002002442e830f0056006c00a87710e1a22347b68021004e00740124027800221743b88553062d0086000885d0e1a22343b880270a85006e000885d081202e44e140158012000465580090056000442e8015009e006c00e802d16ae0bcc01081d7000632fa010d05f08ad0076030809480370054004802b000201a400d8021005a2e2c5a28b571842327c4ca87f5003a000a016c009002a203c010c001009e21740d34015804200240158015003600943a68cbb02fa00b40eb8ae917162d5c557838f0fea13444ca402d801200ac0108015003600943bc8082804b0004187871910ba350460d805509ba1ef417892e680370004187871910ba350460d88ec802b00240158015004a075a00ac02104c2002400a880f017e)) (q (ReplayFast.packedGroup 3 0x441bf40158002102474280208023002c15080110221003e0058001000610241a081d706fe0034001800900020c7400780db00ae206c12283cf0752421410b80711ae1003e001800b000210241a08178801b002c150808f029e002e0008003000a0dcc22b800106e6217406a400380260024000800300160b5c12c800d001e211c02d8cab05ee080414183410412419c1f58cbc801f002c0eb82c9001b002c0048001001a003c4238011002a0a84034888d010a08d200ac08f001d004600083f90681003e006800b0002075c0088069101e0052006c00b0002003c06488470032003400d40198192002c14e400f8016) (ReplayFast.packedGroup 2 0x1000e000c00282a1003e0a12001c003000e0002001c04d00030004001800b001e32ac00281d7069e000c005800f00020034655800501b2004c0048130801f000465580208017000400184090012002c007801100d2005c001800f002a002c0bc40118016000c007801503ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173071 : (runProg 6 (evenMask 217) (s2173071,get4 s2173071 0) p2173071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173071 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3099 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z852,Z3938,Z852,Z852⟩,(R u126 Z1516 126),Z2255⟩,⟨⟨(R u71 Z303 71),Z3341,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4005,Z999,Z999⟩,(R (R Z1661 u41 41) u49 49),Z2411⟩,⟨⟨Z503,Z3603,Z503,Z503⟩,⟨Z1193,Z4074,Z1193,Z1193⟩,Z1834,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1378,Z4146,Z1378,Z1378⟩,Z2013,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u126 (R u110 Z3204 110) 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3955,Z886,Z886⟩,(R Z1558 u32 32),Z2272⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3390,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4023,Z1048,Z1048⟩,Z1701,Z2432⟩,⟨⟨Z529,Z3653,Z529,Z529⟩,⟨(R u121 Z1252 121),(R Z4092 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1875 u5 5),(R Z2696 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,Z2060,Z2836⟩⟩,⟨⟨⟨Z161,(R u126 Z3291 126),Z161,Z161⟩,⟨Z916,Z3971,Z916,Z916⟩,Z1579,(R u126 (R u110 Z2358 110) 126)⟩,⟨⟨Z425,Z3470,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1741,(R u110 Z2472 110)⟩,⟨⟨Z564,Z3716,Z564,Z564⟩,⟨Z1300,Z4109,Z1300,Z1300⟩,(R u6 Z1912 6),(R Z2747 u125 125)⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1425,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3308,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z977 u52 52),(R Z3989 u32 32),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1624,Z2383⟩,⟨⟨Z469,Z3546,Z469,Z469⟩,⟨(R u71 Z1142 71),(R Z4057 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨(R (R Z1346 u25 25) u59 59),Z4127,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1967 7),(R u126 Z2781 126)⟩,⟨⟨Z792,Z3920,Z792,Z792⟩,(R Z1476 u125 125),Z2201,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3103 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3943,Z860,Z860⟩,(R u126 Z1520 126),Z2259⟩,⟨⟨(R u71 Z311 71),Z3359,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,(R u65 Z1676 65),Z2416⟩,⟨⟨Z510,Z3620,Z510,Z510⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1839,Z2684⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,Z4150,Z1385,Z1385⟩,Z2028,Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 Z3226 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3959,Z895,Z895⟩,Z1564,Z2276⟩,⟨⟨(R u65 Z396 65),Z3422,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4027,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,Z2444⟩,⟨⟨(R Z550 u44 44),Z3660,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),(R (R Z4096 u32 32) u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R u61 Z2702 61)⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R u121 Z2096 121),Z2847⟩⟩,⟨⟨⟨Z187,Z3295,Z187,Z187⟩,⟨Z929,Z3977,Z929,Z929⟩,Z1584,(R u110 Z2362 110)⟩,⟨⟨Z434,Z3479,Z434,Z434⟩,⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2480⟩,⟨⟨Z568,Z3722,Z568,Z568⟩,⟨Z1309,Z4114,Z1309,Z1309⟩,(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨(R Z760 u32 32),Z3908,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u61 Z1432 61),(R u110 Z2154 110),Z2886⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3317,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z3993,Z981,Z981⟩,Z1631,Z2387⟩,⟨⟨Z477,Z3564,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4062,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1797 u115 115),Z2571⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,⟨Z1351,Z4132,Z1351,Z1351⟩,(R u71 Z1988 71),Z2785⟩,⟨⟨(R u65 Z824 65),Z3924,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2211,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u61 (R u57 Z3118 57) 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3947,Z872,Z872⟩,(R u126 Z1526 126),Z2264⟩,⟨⟨Z315,Z3376,Z315,Z315⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,(R u65 Z1684 65),Z2421⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨Z1210,Z4083,Z1210,Z1210⟩,Z1846,Z2688⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3854,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1395,(R Z4155 u115 115),Z1395,Z1395⟩,Z2042,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z3963,Z899,Z899⟩,Z1569,(R u110 Z2306 110)⟩,⟨⟨(R u65 Z405 65),Z3430,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4032,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z554,Z3689,Z554,Z554⟩,⟨Z1283,(R Z4101 u32 32),Z1283,Z1283⟩,Z1890,Z2730⟩,⟨⟨(R u71 Z721 71),Z3884,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1417,(R u121 Z2104 121),Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3299,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u115 115),Z3981,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1615,(R u126 (R u110 Z2367 110) 126)⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,⟨(R Z1320 u122 122),Z4118,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),Z2756⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1457,Z2170,Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3997,Z988,Z988⟩,Z1635,Z2392⟩,⟨⟨Z484,Z3572,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4066,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,Z2583⟩,⟨⟨Z622,Z3786,Z622,Z622⟩,⟨Z1365,Z4136,Z1365,Z1365⟩,(R u71 Z1997 71),(R u126 Z2790 126)⟩,⟨⟨(R u65 Z832 65),(R Z3928 u115 115),(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1505 u32 32) u62 62),(R Z2220 u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u61 Z3129 61) u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3951,Z878,Z878⟩,Z1547,Z2268⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3384,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4019 u32 32),Z1039,Z1039⟩,Z1695,Z2427⟩,⟨⟨Z525,Z3644,Z525,Z525⟩,⟨Z1215,Z4087,Z1215,Z1215⟩,Z1850,Z2692⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,⟨Z1405,Z4161,Z1405,Z1405⟩,Z2049,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,(R Z3967 u115 115),Z905,Z905⟩,Z1573,Z2315⟩,⟨⟨(R u65 Z412 65),Z3439,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),Z4036,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R u110 Z2463 110)⟩,⟨⟨Z558,Z3710,Z558,Z558⟩,⟨(R (R Z1294 u25 25) u58 58),Z4105,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2738⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1421,Z2112,Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u126 Z3303 126),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3985,Z957,Z957⟩,Z1620,(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨Z460,Z3512,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4053,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1768,Z2541⟩,⟨⟨Z579,Z3759,Z579,Z579⟩,⟨Z1328,Z4123,Z1328,Z1328⟩,(R u70 Z1950 70),Z2766⟩,⟨⟨Z787,Z3916,Z787,Z787⟩,Z1465,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2906⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z4001,Z993,Z993⟩,Z1639,Z2399⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨Z1176,Z4070,Z1176,Z1176⟩,(R (R Z1825 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3792,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1373 u123 123),(R Z4141 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2003 71),(R u126 Z2794 126)⟩,⟨⟨Z840,Z3932,Z840,Z840⟩,(R u126 Z1511 126),Z2251,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3100 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3940,Z854,Z854⟩,(R u126 Z1517 126),Z2256⟩,⟨⟨(R u71 Z308 71),Z3351,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4006,Z1000,Z1000⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z504,Z3608,Z504,Z504⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,Z1835,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1379,(R Z4147 u115 115),Z1379,Z1379⟩,Z2019,Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3956,Z889,Z889⟩,Z1561,Z2273⟩,⟨⟨Z368,Z3401,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4024,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2433⟩,⟨⟨Z532,Z3654,Z532,Z532⟩,⟨(R u121 Z1255 121),(R Z4093 u32 32),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1876 u5 5),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z700 7),Z3867,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2061,Z2840⟩⟩,⟨⟨⟨Z162,(R u126 Z3292 126),Z162,Z162⟩,⟨Z919,Z3972,Z919,Z919⟩,Z1581,(R u110 Z2359 110)⟩,⟨⟨Z428,Z3471,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,(R u110 Z2474 110)⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨Z1301,Z4110,Z1301,Z1301⟩,(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨Z743,Z3905,Z743,Z743⟩,Z1426,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3309,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,(R Z3990 u32 32),Z978,Z978⟩,Z1626,Z2384⟩,⟨⟨Z472,Z3547,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3775,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1347 u59 59),Z4128,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),Z2782⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2203,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3104 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3944,Z863,Z863⟩,(R u126 Z1522 126),Z2261⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨Z512,Z3629,Z512,Z512⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,Z1842,Z2685⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3829,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1389,Z4152,Z1389,Z1389⟩,Z2033,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 Z3227 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3960,Z896,Z896⟩,Z1565,(R (R Z2298 u41 41) u46 46)⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1715,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),(R Z4097 u32 32),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,(R Z2723 u49 49)⟩,⟨⟨(R u71 Z714 71),Z3880,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1414,(R u121 Z2098 121),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z188,Z3296,Z188,Z188⟩,⟨Z935,Z3978,Z935,Z935⟩,Z1585,(R u126 (R u110 Z2363 110) 126)⟩,⟨⟨Z437,Z3486,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4045,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1748,Z2486⟩,⟨⟨Z569,Z3724,Z569,Z569⟩,⟨(R Z1317 u122 122),Z4115,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R Z763 u32 32),Z3909,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u61 Z1437 61),(R u110 Z2156 110),Z2889⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3318,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3994,Z984,Z984⟩,Z1632,Z2388⟩,⟨⟨Z478,Z3568,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1798 u115 115),Z2574⟩,⟨⟨Z616,Z3782,Z616,Z616⟩,⟨Z1354,Z4133,Z1354,Z1354⟩,(R u71 Z1991 71),Z2786⟩,⟨⟨(R u65 Z826 65),Z3925,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,Z2214,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u61 (R u57 Z3122 57) 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3948,Z873,Z873⟩,Z1528,Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3378,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4016,Z1034,Z1034⟩,(R u65 Z1685 65),Z2422⟩,⟨⟨Z521,Z3639,Z521,Z521⟩,⟨Z1212,(R Z4084 u115 115),Z1212,Z1212⟩,Z1847,Z2689⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1402,(R Z4157 u115 115),Z1402,Z1402⟩,Z2043,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3247,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3964,Z900,Z900⟩,Z1570,(R u110 Z2307 110)⟩,⟨⟨(R u65 Z408 65),Z3432,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4033,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z555,Z3696,Z555,Z555⟩,⟨(R (R Z1291 u25 25) u58 58),Z4102,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1892,Z2732⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1418,(R u121 Z2106 121),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3300,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u115 115),Z3982,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1616,(R u110 Z2368 110)⟩,⟨⟨Z451,Z3501,Z451,Z451⟩,⟨(R u7 Z1118 7),(R Z4050 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,(R u121 Z2531 121)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u110 (R u70 Z1946 70) 110),Z2759⟩,⟨⟨Z778,(R Z3913 u32 32),Z778,Z778⟩,Z1459,Z2188,Z2899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3998,Z990,Z990⟩,Z1636,Z2393⟩,⟨⟨Z486,Z3574,Z486,Z486⟩,⟨Z1158,Z4067,Z1158,Z1158⟩,(R (R Z1820 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z625,Z3787,Z625,Z625⟩,⟨(R Z1370 u123 123),Z4137,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1999 71),Z2791⟩,⟨⟨(R u65 Z834 65),Z3929,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1508,(R Z2221 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 (R u110 Z3198 110) 126),Z35,Z35⟩,⟨Z880,Z3952,Z880,Z880⟩,Z1552,Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3385,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4020,Z1041,Z1041⟩,Z1696,Z2429⟩,⟨⟨Z526,Z3645,Z526,Z526⟩,⟨(R u121 Z1246 121),Z4089,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1851,Z2693⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1406,Z4162,Z1406,Z1406⟩,Z2051,Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R Z3968 u115 115),Z907,Z907⟩,Z1575,Z2317⟩,⟨⟨Z417,Z3441,Z417,Z417⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,(R u110 Z2464 110)⟩,⟨⟨Z560,Z3712,Z560,Z560⟩,⟨Z1296,Z4106,Z1296,Z1296⟩,(R Z1902 u69 69),Z2739⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1422,Z2117,Z2863⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u126 Z3304 126),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u52 52),Z3986,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨Z463,Z3515,Z463,Z463⟩,⟨(R u7 Z1129 7),Z4054,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1769,Z2560⟩,⟨⟨Z580,Z3760,Z580,Z580⟩,⟨Z1339,Z4124,Z1339,Z1339⟩,(R u110 (R u70 Z1951 70) 110),(R Z2777 u62 62)⟩,⟨⟨Z789,Z3917,Z789,Z789⟩,Z1466,(R (R Z2195 u44 44) u59 59),Z2907⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3335,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4002,Z995,Z995⟩,Z1640,Z2406⟩,⟨⟨Z495,Z3598,Z495,Z495⟩,⟨(R Z1184 u32 32),(R Z4071 u115 115),(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3801,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1374 u123 123),Z4142,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2004 71),(R u126 Z2796 126)⟩,⟨⟨Z845,Z3933,Z845,Z845⟩,Z1512,Z2252,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3101 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3941,Z856,Z856⟩,Z1518,Z2257⟩,⟨⟨(R u71 Z309 71),Z3352,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4007,Z1001,Z1001⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨Z1196,(R Z4077 u32 32),Z1196,Z1196⟩,Z1836,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,Z4148,Z1383,Z1383⟩,Z2023,Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3957,Z892,Z892⟩,Z1562,Z2274⟩,⟨⟨(R u1 Z370 1),Z3410,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4025,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1705,Z2434⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨(R u121 Z1257 121),(R Z4094 u32 32),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1879,(R Z2698 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,Z2063,Z2841⟩⟩,⟨⟨⟨Z163,(R u126 Z3293 126),Z163,Z163⟩,⟨Z925,Z3973,Z925,Z925⟩,Z1582,(R u110 Z2360 110)⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨(R u70 Z1099 70),(R Z4042 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,(R u110 Z2476 110)⟩,⟨⟨Z566,Z3719,Z566,Z566⟩,⟨Z1303,Z4112,Z1303,Z1303⟩,(R u6 Z1921 6),Z2749⟩,⟨⟨Z746,Z3906,Z746,Z746⟩,Z1427,(R u110 Z2150 110),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3310,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3991,Z979,Z979⟩,Z1628,Z2385⟩,⟨⟨Z473,Z3550,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2568⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,⟨(R (R Z1348 u25 25) u59 59),Z4129,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1977 7),Z2783⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3922,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1478 u125 125),Z2205,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 (R u57 Z3116 57) 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3945,Z866,Z866⟩,(R u126 Z1523 126),Z2262⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4013,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),Z2419⟩,⟨⟨Z513,Z3632,Z513,Z513⟩,⟨Z1204,Z4081,Z1204,Z1204⟩,Z1843,Z2686⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,(R Z4153 u115 115),Z1390,Z1390⟩,Z2034,Z2813⟩⟩,⟨⟨⟨Z88,(R (R Z3236 u59 59) u64 64),Z88,Z88⟩,⟨Z897,Z3961,Z897,Z897⟩,Z1566,(R u110 Z2303 110)⟩,⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R Z552 u44 44),Z3663,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1263,(R Z4098 u32 32),Z1263,Z1263⟩,Z1886,Z2727⟩,⟨⟨(R u71 Z717 71),Z3881,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,(R u121 Z2100 121),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z189,Z3297,Z189,Z189⟩,⟨(R Z947 u115 115),Z3979,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1586,(R u126 (R u110 Z2365 110) 126)⟩,⟨⟨Z440,Z3489,Z440,Z440⟩,⟨Z1105,Z4047,Z1105,Z1105⟩,Z1749,(R u121 Z2519 121)⟩,⟨⟨Z571,Z3733,Z571,Z571⟩,⟨(R Z1318 u122 122),Z4116,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u110 (R u70 Z1940 70) 110),Z2753⟩,⟨⟨Z771,Z3910,Z771,Z771⟩,Z1455,(R u110 Z2161 110),Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3995,Z986,Z986⟩,Z1633,Z2389⟩,⟨⟨Z480,Z3569,Z480,Z480⟩,⟨(R u71 Z1153 71),(R Z4064 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2579⟩,⟨⟨Z618,Z3783,Z618,Z618⟩,⟨Z1360,(R Z4134 u115 115),Z1360,Z1360⟩,(R u71 Z1993 71),(R u126 Z2787 126)⟩,⟨⟨(R u65 Z828 65),Z3926,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,(R Z2217 u123 123),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u61 (R u57 Z3123 57) 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3949,Z875,Z875⟩,Z1534,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3380,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4017,Z1035,Z1035⟩,Z1687,Z2424⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,⟨Z1213,Z4085,Z1213,Z1213⟩,Z1848,Z2690⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3859,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1403,Z4158,Z1403,Z1403⟩,Z2045,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3965,Z902,Z902⟩,Z1571,(R u110 Z2309 110)⟩,⟨⟨(R u65 Z409 65),Z3436,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1076 6),Z4034,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z556,Z3707,Z556,Z556⟩,⟨(R (R Z1292 u25 25) u58 58),Z4103,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1895,Z2733⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1419,(R u121 Z2107 121),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u126 Z3301 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3983,Z951,Z951⟩,Z1617,(R u126 (R u110 Z2369 110) 126)⟩,⟨⟨Z457,Z3508,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4051,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,(R u121 Z2532 121)⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,⟨Z1322,Z4120,Z1322,Z1322⟩,(R u70 Z1947 70),Z2760⟩,⟨⟨Z784,(R Z3914 u32 32),Z784,Z784⟩,Z1460,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2902⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3999,Z991,Z991⟩,Z1637,Z2394⟩,⟨⟨Z487,Z3577,Z487,Z487⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,(R (R Z1823 u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3789,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),Z4139,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2000 71),Z2792⟩,⟨⟨(R u65 Z835 65),Z3930,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,(R Z2222 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z3199 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,(R Z3953 u32 32),Z882,Z882⟩,Z1553,Z2270⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3386,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4021,Z1043,Z1043⟩,Z1698,Z2430⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨(R u121 Z1249 121),(R Z4090 u32 32),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1852,(R Z2694 u115 115)⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1407,Z4164,Z1407,Z1407⟩,Z2054,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3969,Z911,Z911⟩,Z1576,(R Z2328 u125 125)⟩,⟨⟨Z421,Z3449,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,(R u110 Z2465 110)⟩,⟨⟨Z562,Z3713,Z562,Z562⟩,⟨Z1297,(R Z4107 u115 115),Z1297,Z1297⟩,Z1905,Z2742⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1423,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2869⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u126 Z3305 126),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z975 u52 52),Z3987,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1622,(R u110 Z2377 110)⟩,⟨⟨Z466,Z3517,Z466,Z466⟩,⟨(R u7 Z1130 7),Z4055,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1772,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z586,Z3761,Z586,Z586⟩,⟨(R (R Z1344 u25 25) u59 59),Z4125,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1958,(R Z2778 u62 62)⟩,⟨⟨Z790,Z3918,Z790,Z790⟩,Z1468,Z2197,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3337,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,(R Z4003 u115 115),Z997,Z997⟩,(R u1 Z1644 1),Z2408⟩,⟨⟨Z496,Z3599,Z496,Z496⟩,⟨Z1190,Z4072,Z1190,Z1190⟩,Z1831,Z2613⟩,⟨⟨Z633,Z3803,Z633,Z633⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,Z2005,(R u126 Z2797 126)⟩,⟨⟨Z847,Z3934,Z847,Z847⟩,Z1513,Z2253,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3102 u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3942,Z858,Z858⟩,Z1519,Z2258⟩,⟨⟨(R u71 Z310 71),Z3353,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z4008,Z1002,Z1002⟩,(R u65 Z1675 65),Z2415⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,Z1837,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,Z4149,Z1384,Z1384⟩,Z2025,Z2809⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 Z3225 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3958,Z894,Z894⟩,Z1563,Z2275⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3412,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1054 u69 69),(R Z4026 u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2435⟩,⟨⟨Z544,Z3658,Z544,Z544⟩,⟨(R u121 Z1258 121),(R Z4095 u32 32),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1880,Z2700⟩,⟨⟨(R u7 Z704 7),Z3871,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R u121 Z2093 121),Z2846⟩⟩,⟨⟨⟨Z164,(R u126 Z3294 126),Z164,Z164⟩,⟨Z926,Z3974,Z926,Z926⟩,Z1583,(R u126 (R u110 Z2361 110) 126)⟩,⟨⟨Z433,Z3477,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,(R u110 Z2477 110)⟩,⟨⟨Z567,Z3721,Z567,Z567⟩,⟨Z1307,Z4113,Z1307,Z1307⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z752,Z3907,Z752,Z752⟩,Z1428,Z2152,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3315,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z3992,Z980,Z980⟩,Z1629,Z2386⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u115 115),Z2570⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,⟨Z1349,Z4131,Z1349,Z1349⟩,(R u7 Z1978 7),(R u126 Z2784 126)⟩,⟨⟨(R u65 Z821 65),Z3923,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),Z2209,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 (R u57 Z3117 57) 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3946,Z868,Z868⟩,(R u126 Z1525 126),Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z4014,Z1031,Z1031⟩,(R u65 Z1682 65),Z2420⟩,⟨⟨Z516,Z3633,Z516,Z516⟩,⟨Z1207,Z4082,Z1207,Z1207⟩,Z1845,Z2687⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,(R Z4154 u115 115),Z1391,Z1391⟩,Z2038,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3962,Z898,Z898⟩,Z1567,(R u110 Z2304 110)⟩,⟨⟨(R u65 Z403 65),Z3427,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4031,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3670,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,(R Z4099 u32 32),Z1269,Z1269⟩,Z1889,Z2729⟩,⟨⟨(R u71 Z720 71),Z3883,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1416,(R u121 Z2102 121),(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z190,Z3298,Z190,Z190⟩,⟨(R Z948 u115 115),Z3980,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1614,(R u110 Z2366 110)⟩,⟨⟨Z442,Z3491,Z442,Z442⟩,⟨Z1110,Z4048,Z1110,Z1110⟩,Z1751,(R u121 Z2522 121)⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,⟨(R Z1319 u122 122),(R Z4117 u115 115),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),Z2754⟩,⟨⟨Z772,Z3911,Z772,Z772⟩,Z1456,(R Z2167 u122 122),Z2896⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3996,Z987,Z987⟩,Z1634,Z2390⟩,⟨⟨Z481,Z3570,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4065,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,Z2580⟩,⟨⟨Z619,Z3784,Z619,Z619⟩,⟨Z1362,Z4135,Z1362,Z1362⟩,(R u71 Z1994 71),(R u126 Z2788 126)⟩,⟨⟨(R u65 Z830 65),(R Z3927 u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R Z2219 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u61 (R u57 Z3124 57) 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3950,Z876,Z876⟩,Z1545,Z2267⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3382,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1693,Z2425⟩,⟨⟨Z524,Z3642,Z524,Z524⟩,⟨Z1214,Z4086,Z1214,Z1214⟩,Z1849,Z2691⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3860,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1404,Z4159,Z1404,Z1404⟩,Z2048,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3966,Z903,Z903⟩,Z1572,(R u110 Z2311 110)⟩,⟨⟨(R u65 Z411 65),Z3437,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),(R Z4035 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R u110 Z2462 110)⟩,⟨⟨Z557,Z3708,Z557,Z557⟩,⟨(R (R Z1293 u25 25) u58 58),Z4104,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1900 u69 69),Z2736⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1420,(R u121 Z2109 121),Z2859⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u126 Z3302 126),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3984,Z952,Z952⟩,Z1618,(R u126 (R u110 Z2371 110) 126)⟩,⟨⟨Z459,Z3509,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4052,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R Z2537 u115 115)⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,⟨Z1327,Z4122,Z1327,Z1327⟩,(R u110 (R u70 Z1949 70) 110),Z2765⟩,⟨⟨Z786,Z3915,Z786,Z786⟩,Z1462,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2903⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4000,Z992,Z992⟩,Z1638,Z2395⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨Z1170,Z4069,Z1170,Z1170⟩,(R (R Z1824 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3791,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),Z4140,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2002 71),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z837 65),Z3931,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,Z2250,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u126 (R u110 Z3200 110) 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,(R Z3954 u32 32),Z884,Z884⟩,(R Z1555 u32 32),Z2271⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3388,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4022,Z1045,Z1045⟩,Z1699,Z2431⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨(R u121 Z1251 121),(R Z4091 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1874 u5 5),(R Z2695 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1408,Z4166,Z1408,Z1408⟩,Z2059,Z2835⟩⟩,⟨⟨⟨Z141,(R (R Z3263 u123 123) u125 125),Z141,Z141⟩,⟨Z913,Z3970,Z913,Z913⟩,Z1578,(R u110 Z2356 110)⟩,⟨⟨Z424,Z3469,Z424,Z424⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2468⟩,⟨⟨Z563,Z3715,Z563,Z563⟩,⟨Z1298,Z4108,Z1298,Z1298⟩,(R u6 Z1909 6),Z2745⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,Z1424,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2875⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u126 Z3306 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z976 u52 52),Z3988,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1623,Z2382⟩,⟨⟨Z468,Z3545,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z590,Z3762,Z590,Z590⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4126 u115 115),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2780⟩,⟨⟨Z791,Z3919,Z791,Z791⟩,Z1471,Z2200,Z2909⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3339,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,(R Z4004 u115 115),Z998,Z998⟩,(R u1 Z1647 1),Z2409⟩,⟨⟨Z501,Z3602,Z501,Z501⟩,⟨Z1191,Z4073,Z1191,Z1191⟩,Z1833,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3816,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1377,Z4144,Z1377,Z1377⟩,Z2011,Z2802⟩,⟨⟨Z849,Z3937,Z849,Z849⟩,(R u126 Z1514 126),Z2254,Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173071 ok2173071)
