import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1957999) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3539301) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 999917878962176150)) (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 12080685108) (lf 26940786663433) (lf 26940786663433)) (lf 55531042086981) (lf 16980353243)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 1153043564894748832)) (node (node (lf 120407194820755) (lf 3440955) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228177943) (lf 116561655005256) (lf 4228177943) (lf 4228177943)) (lf 14027448525) (lf 1044962122311188646))) (node (node (node (lf 873787397950718084) (lf 16040911023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3244399) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 14564368537)) (node (node (lf 1695919) (lf 141304358887647) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172895966150788) (lf 52232909938767)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 15772475619)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487963) (lf 139652204838996) (lf 33539064487963) (lf 33539064487963)) (lf 6107586627) (lf 128108608659657))) (node (node (node (lf 1237127) (lf 17248886961) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 3473785) (lf 125905692565667) (lf 125905692565667)) (lf 4094042145) (lf 12765570287955625001034)) (node (node (lf 1812127763) (lf 2105597) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 127007083520195) (lf 17114587343)) (node (node (lf 1261025489527685128) (lf 3211559) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417827) (lf 102265856147496) (lf 417827) (lf 417827)) (lf 630853) (lf 13134550210374361710628)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (lf 51132995510293) (lf 15638012073))) (node (node (node (lf 368645) (lf 15168323762) (lf 368645) (lf 368645)) (node (lf 6912548903) (lf 3473791) (lf 6912548903) (lf 6912548903)) (lf 14161584323) (lf 999920078253801626)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 16643981319) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 14967054497)) (node (node (lf 7969822190145161560200) (lf 3260721) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3490139) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 990910679573102740) (lf 129207851638955)))) (node (node (node (node (lf 286739) (lf 69826438324303) (lf 286739) (lf 286739)) (node (lf 3422904355) (lf 3457383) (lf 3422904355) (lf 3422904355)) (lf 1135011022429847708) (lf 14564384981)) (node (node (lf 385055) (lf 17181941948) (lf 385055) (lf 385055)) (node (lf 10920688686960707141640) (lf 13422862408) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443753096) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 3375425) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 170428463366166) (lf 126457259802696) (lf 170428463366166) (lf 170428463366166)) (lf 14027432137) (lf 66527500755045))) (node (node (node (lf 303109) (lf 131407411994831) (lf 303109) (lf 303109)) (node (lf 29140078338083) (lf 3482023) (lf 29140078338083) (lf 29140078338083)) (lf 8523341871) (lf 16711885001)) (node (node (lf 270353) (lf 140754603065534) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 118208171532435) (lf 3522847) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288703017) (lf 102264782405656) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 14832345243) (lf 3227975) (lf 14832345243) (lf 14832345243)) (node (lf 11584834534455804051482) (lf 128657222615126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916739) (lf 15638257833))) (node (node (node (lf 40134926082057) (lf 140753462165680) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229469349) (lf 3219847) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969645944864) (lf 122610379350227)) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 14227767303) (lf 129204361715875) (lf 129204361715875)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3408169) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550840499) (lf 119858042454056) (lf 12550840499) (lf 12550840499)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221082) (lf 136354877866086) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200348022960848916) (lf 7449960547))) (node (node (node (lf 630829) (lf 3080313) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 1105925) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15235342531) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 499757) (lf 17046683655) (lf 499757) (lf 499757)) (lf 12101532530700077006856) (lf 14832836817)) (node (node (lf 50031738740763) (lf 3424565) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (lf 14027448519) (lf 13208364209916567371846)) (node (node (lf 2214846493) (lf 3162463) (lf 2214846493) (lf 2214846493)) (lf 8389107765) (lf 47834326425623) (lf 130857655943338)))) (node (node (node (node (lf 1335429) (lf 13503516619794991923246) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3457387) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 14564384969)) (node (node (lf 1302673) (lf 140754468700348) (lf 1302673) (lf 1302673)) (node (lf 10920940892388331913224) (lf 14362386518) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125908377182403) (lf 16980353237)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 15435874321) (lf 11879702695) (lf 11879702695)) (lf 50033081278531) (lf 6913024067)) (node (node (lf 4093878299) (lf 3547567) (lf 4093878299) (lf 4093878299)) (node (lf 136901614280857) (lf 139651399532616) (lf 136901614280857) (lf 136901614280857)) (lf 1728595) (lf 66527500754985))) (node (node (node (lf 1351813) (lf 140203773452495) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 3473779) (lf 55528894308389) (lf 55528894308389)) (lf 105015844126878) (lf 9150562459341049888920)) (node (node (lf 1319057) (lf 141304359002361) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 12913288357382577569822)) (node (node (lf 963857191810515078) (lf 3277089) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 119856968712216) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 57731139264549)) (node (node (lf 12684861589) (lf 3490121) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559987) (lf 125358956118106) (lf 105016045559987) (lf 105016045559987)) (lf 14430134419) (lf 16712016101))) (node (node (node (lf 110512261243017) (lf 140753059315888) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526037914533249156) (lf 3441021) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4765294659) (lf 121510733439131)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981860438178) (lf 14630469639) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7896134315035445444742) (lf 140202699579551)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 136350717116456) (lf 12550824083) (lf 12550824083)) (lf 990906280989769924) (lf 1044961022799544484)) (node (node (lf 10805829787) (lf 3408215) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 138554169589866) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 7181459499))) (node (node (node (lf 1679505) (lf 141303956185273) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 14832771233)) (node (node (lf 10404369013426366930962) (lf 3359031) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 846777897163571364) (lf 117660227125306) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 10805829789) (lf 3318163) (lf 10805829789) (lf 10805829789)) (lf 68723570810909) (lf 1540278906820018198) (lf 7181475917)))) (node (node (node (node (lf 1597575) (lf 16040943823) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3309933) (lf 12013854883) (lf 12013854883)) (lf 1040447) (lf 119311441666201)) (node (node (lf 1433735) (lf 210015244632126) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 15301910628) (lf 97318121824393) (lf 97318121824393)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 16643981329) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 15504023779)) (node (node (lf 6241394717) (lf 3457347) (lf 6241394717) (lf 6241394717)) (node (lf 136351858458776) (lf 126458065109076) (lf 136351858458776) (lf 136351858458776)) (lf 5704933395) (lf 57731139051561))) (node (node (node (lf 188423) (lf 16040927441) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 3375481) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196232862) (lf 52233044189211)) (node (node (lf 1543675923) (lf 17249067257) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 14967070879)) (node (node (lf 18143619751945) (lf 3195173) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 136349643374616) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 7047258181)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (lf 1744981) (lf 136904835899561))) (node (node (node (lf 237585) (lf 203416228479026) (lf 237585) (lf 237585)) (node (lf 2751782947) (lf 3359103) (lf 2751782947) (lf 2751782947)) (lf 5033746499) (lf 122610245001371)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 15435874311) (lf 3288703019) (lf 3288703019)) (lf 8486466157489704943750) (lf 17248805085)) (node (node (lf 7969714099905612644488) (lf 3309867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 109963242962996) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3539287) (lf 10671579287) (lf 10671579287)) (node (lf 8389107771) (lf 139654889193596) (lf 8389107771) (lf 8389107771)) (lf 8117540287063797563540) (lf 13355938164155175485482))) (node (node (node (lf 1417373) (lf 140754200363192) (lf 1417373) (lf 1417373)) (node (lf 1035923583015338118) (lf 10201636888) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 12839492372788972978204)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 1153043565163249872)) (node (node (lf 102814874558611) (lf 3506487) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 128655343566906) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 131407143526567)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 122610110881991) (lf 8389435469))))) (node (node (node (node (node (lf 286725) (lf 69826438324327) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 972895731106496662)) (node (node (lf 385041) (lf 8389369917) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 12482723845) (lf 57727649128487) (lf 57727649128487)) (lf 97926090784102505085681668) (lf 14832853149)) (node (node (lf 117108525703317) (lf 3391763) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 1153042465383121056)) (node (node (lf 120409073901723) (lf 3522875) (lf 120409073901723) (lf 120409073901723)) (node (lf 170428463464486) (lf 117661166649416) (lf 170428463464486) (lf 170428463464486)) (lf 14027448521) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 17114718415) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 141304358756543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 16643981317) (lf 101716705222793) (lf 101716705222793)) (lf 8412670172896167501956) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 17046839422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 15504007363)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 33539064422427) (lf 119861129461846) (lf 33539064422427) (lf 33539064422427)) (lf 6107586579) (lf 128108608659625))) (node (node (node (lf 1368199) (lf 15638077617) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 3506553) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969645944864) (lf 12765570287955625000986)) (node (node (lf 3422740499) (lf 2105593) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 118211393167559) (lf 17114587295)) (node (node (lf 1261025489527668744) (lf 3227943) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 417811) (lf 109962437656616) (lf 417811) (lf 417811)) (lf 761933) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3375445) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 138553766936676) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456545771588) (lf 136904835670185))) (node (node (node (lf 630789) (lf 2039929) (lf 630789) (lf 630789)) (node (lf 3154436131) (lf 3506559) (lf 3154436131) (lf 3154436131)) (lf 15235326147) (lf 990912328639266970)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 401453) (lf 16644104312) (lf 401453) (lf 401453)) (lf 99135754491495030974873608) (lf 17248805073)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (node (lf 1387141674136010772) (lf 126455917625396) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449731143) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3195229) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 1761367) (lf 130857656139978)))) (node (node (node (node (lf 548883) (lf 69826438324271) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3506535) (lf 6644129827) (lf 6644129827)) (lf 1135011022027194524) (lf 119311441764553)) (node (node (lf 647199) (lf 140754468700348) (lf 647199) (lf 647199)) (node (lf 10920940892388331929636) (lf 14227767301) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 6778806339)) (node (node (lf 1286173) (lf 3408193) (lf 1286173) (lf 1286173)) (node (lf 1396149972701069334) (lf 128656283091016) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027432137) (lf 57731273498697))) (node (node (node (lf 565253) (lf 131407411994799) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 14564270233)) (node (node (lf 401425) (lf 140754602934462) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 711652314142883974) (lf 3178785) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11215841098488869093392) (lf 109961363914776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 8634112179769926238370)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (node (lf 11584834534455803985946) (lf 136353804124246) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14295916691) (lf 136904835915977))) (node (node (node (lf 79790579942186610048679940) (lf 130857454665904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 3375485) (lf 125906229502117) (lf 125906229502117)) (lf 175926021586976) (lf 122610379350219)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 14228185172) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3424553) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 125355600674856) (lf 12148170915) (lf 12148170915)) (lf 14027432133) (lf 127558718603460)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545656852) (lf 7449960523))) (node (node (node (lf 9887797121271134814212) (lf 25233924200) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 1089543) (lf 96218610196643) (lf 96218610196643)) (lf 14161633475) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 17046757502) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 17248788697)) (node (node (lf 50031738707987) (lf 3473717) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (lf 14966989007) (lf 13208364209916567371814)) (node (node (lf 2214846489) (lf 3211615) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 52232641372183) (lf 129207784521898)))) (node (node (node (node (lf 1597573) (lf 13503584176538449985582) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3178861) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 16711885015)) (node (node (lf 1433745) (lf 2089087) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 14630469637) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 14832803997)) (node (node (lf 1677910035) (lf 3277079) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 15436226662) (lf 12819243183) (lf 12819243183)) (lf 58829174300739) (lf 6913024035)) (node (node (lf 6241361947) (lf 3359043) (lf 6241361947) (lf 6241361947)) (node (lf 136901614182553) (lf 117661971955796) (lf 136901614182553) (lf 136901614182553)) (lf 5839167571) (lf 57731273269289))) (node (node (node (lf 1613957) (lf 140203773452463) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 3506547) (lf 55528894341157) (lf 55528894341157)) (lf 139650796044462) (lf 1794139)) (node (node (lf 1450129) (lf 17249067261) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 1187975) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 14967070935)) (node (node (lf 1253401) (lf 3326241) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 125354526933016) (lf 797232803100295312) (lf 797232803100295312)) (lf 1679437) (lf 6778806341)) (node (node (lf 14832345237) (lf 3539273) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (lf 14698569923) (lf 15638241481))) (node (node (node (lf 6198790635083801870468) (lf 811091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 121510733373595)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 14630838362) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8486430125394151096454) (lf 9371950412022486253726)) (node (node (lf 119309428007061) (lf 3195179) (lf 119309428007061) (lf 119309428007061)) (node (lf 837768498751226002) (lf 138549740404776) (lf 837768498751226002) (lf 837768498751226002)) (lf 1695823) (lf 125909249589412)) (node (node (lf 10805829783) (lf 3424599) (lf 10805829783) (lf 10805829783)) (node (lf 4094124085) (lf 139653681234026) (lf 4094124085) (lf 4094124085)) (lf 119311307415701) (lf 61030076801099))) (node (node (node (lf 1286277) (lf 141303956054201) (lf 1286277) (lf 1286277)) (node (lf 783718705347707014) (lf 1089553) (lf 783718705347707014) (lf 783718705347707014)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 83418980840616371454885892) (lf 3293453) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 128107668906183) (lf 17248788641)) (node (node (lf 87421711769747) (lf 3408183) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 128108608643271)) (node (node (lf 10805829785) (lf 3342687) (lf 10805829785) (lf 10805829785)) (lf 95509714816837451367415836) (lf 1540282755446259734) (lf 7181475885)))) (node (node (node (node (lf 1335443) (lf 16040943791) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3342701) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 136903762043033)) (node (node (lf 1695879) (lf 210015244501054) (lf 1695879) (lf 1695879)) (node (lf 128105521160359) (lf 15435874309) (lf 128105521160359) (lf 128105521160359)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 5838675991) (lf 3490073) (lf 5838675991) (lf 5838675991)) (node (lf 16040452267) (lf 16644186232) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 15772459235)) (node (node (lf 4093878293) (lf 3490115) (lf 4093878293) (lf 4093878293)) (node (lf 136351858360472) (lf 128657088397396) (lf 136351858360472) (lf 136351858360472)) (lf 6107619411) (lf 66527500509225))) (node (node (node (lf 319495) (lf 16040927409) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (lf 4228358193) (lf 51133398278171)) (node (node (lf 1812111379) (lf 2105599) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 14967038159)) (node (node (lf 10330320810210796666888) (lf 3227941) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187619) (lf 138548666662936) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 7047258149)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (lf 51132995625029) (lf 128108474212521))) (node (node (node (lf 368657) (lf 1859795) (lf 368657) (lf 368657)) (node (lf 56627600613411) (lf 3383707) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 120410684874907)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 14967087265)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674136125476) (lf 116560312827956) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 5302214727) (lf 57731273482279)) (node (node (lf 12819095707) (lf 3359067) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 990910679573217428) (lf 131407411962059))) (node (node (node (lf 1679517) (lf 140754200232120) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 12839492372788570325020)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 12483436602) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 999920078052524192)) (node (node (lf 120407060603027) (lf 3522871) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228276263) (lf 136351925076026) (lf 4228276263) (lf 4228276263)) (lf 8781650092566125297862) (lf 1071984270166999238)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 118211661586583) (lf 8389435437))))) (node (node (node (node (node (lf 548869) (lf 61030076833871) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913260) (lf 999917878962077846)) (node (node (lf 647185) (lf 208915598639164) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 12483338298) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 14362001425) (lf 4228243499) (lf 4228243499)) (lf 8560262138234951729288) (lf 1859683)) (node (node (lf 120409073868947) (lf 3277117) (lf 120409073868947) (lf 120409073868947)) (node (lf 170428463464470) (lf 119860189937736) (lf 170428463464470) (lf 170428463464470)) (lf 14027448521) (lf 1071983720075411622))) (node (node (node (lf 73733) (lf 17114718383) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 1187857) (lf 140203773386943) (lf 1187857) (lf 1187857)) (node (lf 128105521225897) (lf 16644087928) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3277083) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 15504007331)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115739) (lf 125358687682646) (lf 34638576115739) (lf 34638576115739)) (lf 14430150867) (lf 16712016103))) (node (node (node (lf 1630343) (lf 17248690353) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 3539321) (lf 99517413531813) (lf 99517413531813)) (lf 175926021685296) (lf 12765561280206010400794)) (node (node (lf 5570224147) (lf 3162371) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 13422362631) (lf 129205167038635) (lf 129205167038635)) (lf 127007486189767) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3309863) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 116559507521576) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 128108474425509)) (node (node (lf 4228112411) (lf 3391829) (lf 4228112411) (lf 4228112411)) (node (lf 7010609527555859234970) (lf 139653278580836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1531274456545771540) (lf 9150634525732254580904))) (node (node (node (lf 368669) (lf 25233924200) (lf 368669) (lf 368669)) (node (lf 6912532515) (lf 3539327) (lf 6912532515) (lf 6912532515)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 3178761) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 16912449543) (lf 4094009381) (lf 4094009381)) (lf 12101532526851584983048) (lf 14966988961)) (node (node (lf 32437673631771) (lf 3375413) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447603) (lf 128654940913716) (lf 103916265447603) (lf 103916265447603)) (lf 7449862223) (lf 56631493189671)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 52232641470535) (lf 130857656139946)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438291535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3539303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 136903762043093)) (node (node (lf 647215) (lf 140754468700348) (lf 647215) (lf 647215)) (node (lf 10920940888539839889416) (lf 14228168788) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 15301640209) (lf 7449600047) (lf 7449600047)) (lf 50032947060803) (lf 6778806307)) (node (node (lf 2214830107) (lf 3440961) (lf 2214830107) (lf 2214830107)) (node (lf 101716973658265) (lf 136352864600136) (lf 101716973658265) (lf 101716973658265)) (lf 1712333) (lf 57731273498665))) (node (node (node (lf 1122437) (lf 140203773485263) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 16711884953)) (node (node (lf 663569) (lf 1153061708313116862) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 963853893275631750) (lf 3211553) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879702701) (lf 116558433779736) (lf 11879702701) (lf 11879702701)) (lf 129207314768067) (lf 1876069)) (node (node (lf 12684894365) (lf 3408201) (lf 12684894365) (lf 12684894365)) (node (lf 11584825526706189451290) (lf 138552827412566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698602707) (lf 136904835915945))) (node (node (node (lf 79791760533807327459983364) (lf 140753461969072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 3391869) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175925887369248) (lf 122610379350171)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 14362001415) (lf 129205167022243) (lf 129205167022243)) (lf 127008023044291) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3457321) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 126455112319016) (lf 12148170899) (lf 12148170899)) (lf 14832771277) (lf 127558718603428)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 139653412798566) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307530437) (lf 7449960491))) (node (node (node (lf 1286289) (lf 25233924200) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 1106053) (lf 127004935774371) (lf 127004935774371)) (lf 15235375299) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 10200743953) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 14832836769)) (node (node (lf 10404224882845128286226) (lf 3506485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 109963645616186) (lf 101716973625493) (lf 101716973625493)) (lf 16040730831) (lf 13208337187768711561254)) (node (node (lf 2214830105) (lf 3244383) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 1540282755446358086) (lf 1071985919098699946)))) (node (node (node (node (lf 1204359) (lf 16040943847) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3195245) (lf 15235063971) (lf 15235063971)) (lf 516143) (lf 14564384921)) (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 14630821978) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 16980353229)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 15704342545) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 2214830101) (lf 3391811) (lf 2214830101) (lf 2214830101)) (node (lf 101716906541208) (lf 119860995244116) (lf 101716906541208) (lf 101716906541208)) (lf 6107603027) (lf 66527500738633))) (node (node (node (lf 1105927) (lf 9372022478413690945710) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 3539315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139650796044446) (lf 52233044189267)) (node (node (lf 1712273) (lf 17249067261) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 14967070927)) (node (node (lf 18143619768341) (lf 3359011) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 126454038577176) (lf 1466419) (lf 1466419)) (lf 5167996997) (lf 6778806309)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 128657491050586) (lf 105016045559963) (lf 105016045559963)) (lf 14698569875) (lf 15638241449))) (node (node (node (lf 7379382255801213173892) (lf 811059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113757855876) (lf 3506557) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5570601027) (lf 122610245066955)) (node (node (lf 12013723795) (lf 3326211) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 15301640199) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466154191170060422) (lf 14967087321)) (node (node (lf 101715631349897) (lf 3244331) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3473751) (lf 12819112095) (lf 12819112095)) (node (lf 4094124077) (lf 138555109113976) (lf 4094124077) (lf 4094124077)) (lf 121510330671253) (lf 61030076801067))) (node (node (node (lf 1417349) (lf 136904835801273) (lf 1417349) (lf 1417349)) (node (lf 1035920284480454790) (lf 1187973) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55530236715075) (lf 68725718556701)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 14564335777)) (node (node (lf 102815008792731) (lf 3424567) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 125356808634426) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 128108608413863)) (node (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 12617996332616565440534) (lf 8389484621)))) (node (node (node (node (lf 1597587) (lf 17114718439) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3162479) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 14564368585)) (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 15436128358) (lf 101716705222821) (lf 101716705222821)) (lf 8412634141899923931268) (lf 9298154428528259072156)) (node (node (lf 5838659603) (lf 3522841) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 16912449553) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 15369789635)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (lf 5839151171) (lf 15638257893))) (node (node (node (lf 581639) (lf 17248936145) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 3424633) (lf 125905424130211) (lf 125905424130211)) (lf 4228358177) (lf 51133398212635)) (node (node (lf 3422724115) (lf 17249050873) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 17114587351)) (node (node (lf 1261025489527685140) (lf 3309861) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187603) (lf 139648178307096) (lf 3557187603) (lf 3557187603)) (lf 663629) (lf 57731139018789)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (lf 51132995624981) (lf 16712016073))) (node (node (node (lf 630801) (lf 1859763) (lf 630801) (lf 630801)) (node (lf 3154452519) (lf 3408255) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 999920078253867210)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 14967054545)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136125460) (lf 117659824472116) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 6375989323) (lf 61029942616103)) (node (node (lf 14966579355) (lf 3391835) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 972894631594852500) (lf 131407411962027))) (node (node (node (lf 1679533) (lf 136904768684216) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 11275378728) (lf 26940786663461) (lf 26940786663461)) (lf 55530505183301) (lf 14832853205)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 13422362641) (lf 3288719399) (lf 3288719399)) (lf 128107668971721) (lf 1153043565163249824)) (node (node (lf 120409073885339) (lf 3359035) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228276247) (lf 138550948364346) (lf 4228276247) (lf 4228276247)) (lf 1712209) (lf 1071984270166999206)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122609976533143) (lf 1639368545190641708))))) (node (node (node (node (node (lf 286727) (lf 61030076833839) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3424615) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913244) (lf 999917328870719638)) (node (node (lf 385031) (lf 17181941980) (lf 385031) (lf 385031)) (node (lf 57727649128485) (lf 13422362629) (lf 57727649128485) (lf 57727649128485)) (lf 97926681115943859833552900) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 14362484822) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443769480) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 170427658059798) (lf 125357748158536) (lf 170427658059798) (lf 170427658059798)) (lf 1712335) (lf 1908841))) (node (node (node (lf 172037) (lf 140203773485287) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3342703) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 136903762026649)) (node (node (lf 139273) (lf 140754603065566) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 3522845) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719401) (lf 98966247473176) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455804051498) (lf 126458199326806) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698586323) (lf 15638257865))) (node (node (node (lf 1122313) (lf 140753462165712) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 3187075) (lf 125905692598437) (lf 125905692598437)) (lf 175926021685280) (lf 12765570287405265141786)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 13422878792) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 140202699612375)) (node (node (lf 101715094462613) (lf 3375401) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 117659019165736) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 125909316706469)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 128658296356966) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531270608053633044) (lf 1925227))) (node (node (node (lf 630813) (lf 25233924200) (lf 630813) (lf 630813)) (node (lf 6912598055) (lf 57349) (lf 6912598055) (lf 6912598055)) (lf 14161600707) (lf 1810525)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 368677) (lf 16912539772) (lf 368677) (lf 368677)) (lf 12101532530700077023240) (lf 17248805025)) (node (node (lf 50031738724379) (lf 3391797) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (lf 14027448523) (lf 61029808136231)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 52232641470487) (lf 1071985919098699946)))) (node (node (node (node (lf 1204357) (lf 69826438291503) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3391851) (lf 11208532131) (lf 11208532131)) (lf 516155) (lf 119311441764505)) (node (node (lf 9961593105864873607174) (lf 16980345020) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920940892388331929608) (lf 14362001413) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125907840311491) (lf 14832804045)) (node (node (lf 7822230220957885309060) (lf 3211543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 15302008932) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 1946378261) (lf 3522881) (lf 1946378261) (lf 1946378261)) (node (lf 136901614280873) (lf 138551887888456) (lf 136901614280873) (lf 136901614280873)) (lf 1712329) (lf 66527500755017))) (node (node (node (lf 1220741) (lf 140203773485231) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 3424627) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 1187977) (lf 140203706269886) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 1187847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687899719) (lf 12913148743045081579550)) (node (node (lf 963857191877664902) (lf 3244321) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11879702697) (lf 117657945423896) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 7047258211)) (node (node (lf 14832378013) (lf 3457353) (lf 14832378013) (lf 14832378013)) (node (lf 11584834533905444192282) (lf 139652339056726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14430134467) (lf 128108608430249))) (node (node (node (lf 79791760605864921497911300) (lf 1153052362061512880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 3416479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 121510733439179)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 14362402902) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023109831) (lf 140202699579599)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 128654135607336) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 1044961022799544484)) (node (node (lf 86441664369572614550798358) (lf 3359063) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855786745484361882) (lf 136355146301546) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 7181459531))) (node (node (node (lf 1417361) (lf 141303956185305) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 139269) (lf 127005338443943) (lf 127005338443943)) (lf 8338874188302428700867) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 10201735192) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 17248788689)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 13208364209916567142438)) (node (node (lf 10625473221738958618640) (lf 3277151) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570810925) (lf 1540282755446358038) (lf 8389484645)))) (node (node (node (node (lf 1335431) (lf 17114718443) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3244397) (lf 11476983971) (lf 11476983971)) (lf 516127) (lf 136903762043081)) (node (node (lf 1302663) (lf 210015244632158) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 15301640197) (lf 101716705222823) (lf 101716705222823)) (lf 125908377215173) (lf 16980353181)) (node (node (lf 2080579607) (lf 3408153) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 15704662122) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 4093911069) (lf 3424579) (lf 4093911069) (lf 4093911069)) (node (lf 136351858458792) (lf 125358553464916) (lf 136351858458792) (lf 136351858458792)) (lf 5704933443) (lf 66527500738601))) (node (node (node (lf 73735) (lf 17248936169) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139650795946142) (lf 52233044189259)) (node (node (lf 1204243) (lf 17249067257) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 17114587355)) (node (node (lf 18143619768329) (lf 3178789) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 128653061865496) (lf 434227) (lf 434227)) (lf 630859) (lf 55531981545509)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 136354072559706) (lf 103916399648939) (lf 103916399648939)) (lf 8043744303020015894674) (lf 136904835899593))) (node (node (node (lf 7379454313395251101828) (lf 679987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 122610245066907)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 8486466157489772093574) (lf 14967087313)) (node (node (lf 6789122479188201341064) (lf 3260715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 102266661453876) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 1892455)) (node (node (lf 14966595743) (lf 3490135) (lf 14966595743) (lf 14966595743)) (node (lf 4094124061) (lf 139654620758136) (lf 4094124061) (lf 4094124061)) (lf 990910679573217476) (lf 58830516477995))) (node (node (node (lf 1679493) (lf 140754200363224) (lf 1679493) (lf 1679493)) (node (lf 1035923583082487942) (lf 10200743941) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412128323) (lf 12839352759550854397980)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 846773498580123812) (lf 12080783412) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107132035269) (lf 17248755873)) (node (node (lf 120407194837147) (lf 3473719) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 126456320278586) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 131407143526599)) (node (node (lf 725166411895472272) (lf 3375461) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 119311441748167) (lf 8389484589)))) (node (node (node (node (lf 1597603) (lf 16040911055) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3211631) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 16711885013)) (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 15704342533) (lf 97318121808009) (lf 97318121808009)) (lf 8412670170696942895236) (lf 1826911)) (node (node (lf 5838725143) (lf 3162395) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 16912621692) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 15369789603)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 34638710399003) (lf 138552693194836) (lf 34638710399003) (lf 34638710399003)) (lf 5839151123) (lf 136904835916005))) (node (node (node (lf 1122439) (lf 17248886993) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 3449251) (lf 99517413499043) (lf 99517413499043)) (lf 4228259873) (lf 52232909905947)) (node (node (lf 5570207763) (lf 17249050873) (lf 5570207763) (lf 5570207763)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 14967038111)) (node (node (lf 1261021641035644936) (lf 3162407) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 483379) (lf 98967321215016) (lf 483379) (lf 483379)) (lf 6241755205) (lf 6778560549)) (node (node (lf 4228128799) (lf 3211601) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 128658162139236) (lf 105015911276699) (lf 105015911276699)) (lf 46734814781461) (lf 16712016041))) (node (node (node (lf 237573) (lf 1728691) (lf 237573) (lf 237573)) (node (lf 56628003282983) (lf 3441023) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 999920078253867162)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 368683) (lf 15704580202) (lf 368683) (lf 368683)) (lf 12101532530700077023300) (lf 17248805081)) (node (node (lf 7969822190145161576584) (lf 3244337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387137825643986964) (lf 119858847760436) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7449731147) (lf 57731273252903)) (node (node (lf 12819095703) (lf 3440987) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 990909030104334484) (lf 131407411765419))) (node (node (node (lf 918828892453732484) (lf 1153058409375531192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 22542605918217) (lf 12080021509) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 14832853197)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 13422960712) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 1153043565163184288)) (node (node (lf 102815008776339) (lf 3391803) (lf 102815008776339) (lf 102815008776339)) (node (lf 3422871575) (lf 139650460008506) (lf 3422871575) (lf 3422871575)) (lf 1513254010252525584) (lf 8781695141208057757862)) (node (node (lf 3422855203) (lf 3506533) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 999917878962176198) (lf 1639378441197944876))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x180268bc6110b1e1c0268ac5a50c12344e35e86009a231e44687c029004a3226644828c9987330c4a64d0b9a16215c67788689a1b0fe44444cef8056009c51c8a3b11c6236452c89c50b8e2a2c2d286090c021a7c35e8cee9a170e0c684cca512e1341e38c8d0584921d32681c6cf0da2028a680c5a50c121802001c11b000533ee2d38cfa99ff33dc1ad4cfd87a60e9a67dc67d0cbd31be47c880f011d25be470896e80c31ed43a6400380c22a3c63781c302220e040018aa319e31e1c4d449418da2023641280a280c733d44e2400399e22a6c0f3800310b61c6454b8795150e131c308860280072a6c3c3825702c629c4534806300be29bc01580250006000453387810efa129426384cf10022a1c410881d01462aac35f81e5113210cc52c839d11c605b44d5891f1242138446388cb137a25042bf808d04d133c63ae878f19e22a1a67cc35f19ef259c67ac8d919e728ec4344cf183ce18442c78cf30e021af46784cf3917633c64348cdf155533be44d8aaa80c32a3c6378a7b038604441bf838100c22a8c676c7bf135133ae46f89ca99d300ac01480250e8227dc4fc88e311b228ac4d6885909ca1644252860299cf171c4fec9fd14522722672c9cb19c727d44b64c8f949e2712638c38f10f931b6617896a9353184c639497d98aa22621d1c4970ea9018653d8a8f19c6095c5378a6719ae2a6c1338061150e21ac52088dd135e0e8c6388bf08747017c000892102da00ac012886b1472290447188dd145629644d784e5094a1d9c3b28bf910b22aac2c886bd0c0d01865478cd71536058c02f8a6f0052009c0008a6710d628e451d88e311b225f452c896706be29fc03089a9011e23e44658921074605b24d4c1e70aa60e8c5418349119e2aac4068898919f29c453486bd188e0f3c0f288af0636028a1d1c3a707a20f6455388c1111101865478cd7153621ac51c88e31456280c30884db00c229bc002800314ce0e8c04788f911f6232c467895313520aec25b870f10b21da42c8880319ca18021d1cc6d0746335c54d886b147a236c4c68a3911c601845378c8f118e256c195844499cb1af45554ce38f522a6c66c87b5152d33864368cdf9132337651c8cdb94b6296266cc70719a1335e015802518f22a1c4358a4111ba26bc27284a50f021c1438c8cd1152d3356436876919a7318c51c4cd1805600a4667c741199b31044354ccb8d8e181a664c4ad0ed1331e3838740991f018402f80030002247c4a8816f191e0aea662c9af198728a45204c8f900a1c3c5018a2b0ed212942568a87191e316c5454c6f823631ba660c899197f2964652c8e318ff28e44344943946e250a637cc7f151e095c6508aa30f0e079c0888a7114d200ac012838104c22a6c6378a870f322a5c38c87810efa12942678801103a208455580a3194a2262650c79119422a6a63fc11b18fd32f6471897c99770ce465cc029004e0d7a65bca87196b131c6474c8999122532646c4970a1131fe1308c8d18fe2a8a659c35f14fd32c63cf8876991b04440e1825704ba098454d8a8f18f22a1c6468a6f005600940028a67011e23ec46789a910da12ec5218c8589ca26c646f89b098f300ac014802718f2131c51d8c8f11b22a2c4e289f90b8e214c3a08c84995f188c43b4cad8d22221a655c4b50bda15943b44ca993a628fc52f4ca594b2238c4d58ca509c1329e04788f7118e26f42bf4ca58afa184c4618ca38d7e1c02650c7870f2e1e6c54b8a870e32327e2638780993b28dc4d44c7998de31e264dc70f10b1326625784e4992f166c35084b50bd9325638c8bdc992716442e34c918b2a171a647c5a50c16180a646cc71191726bc644c8dd148221aa643c8e3147221aa642ca970e321e843c04c83903a213a640c86b187f30fc4b34c7f951e31f663b8a9a98e300ac0128c7098f716545454c7990da2a8a63bc61318eb1e94639c8c310ed31c6272855509d131be26387ab0c2e1e0442d860298db018402f8003000205b415c8c6b924a255e511895698d30ce41ef835a98cf0cdc130835f18cb1db44b28c6394b6280a630c54f00fd317e23f874098bb22e4316887a98b7165442c4c598a92221a62bc5a50c1a180262ac33714b2297c47188db12ca26244ba835d088e04d41c24c4f8aee313a629c2cd0fd9314613687ad0f01313e19080a2989b22dc4534c4b94b6251a624c85f0772197a623c42f085a028a622c4710b85310e41188b3114d31064fc8c3f949e28ea61ec11f023a2fd261dc3830ed630e64bb8c379452282261ac0dd0b8930ce21786d1115d30c60c2865e985f23744fe4c2d82360e12615c47f0b8530a61308382984f17bc2e28c259836273a611c8d912ce0d72610c72110c1307e46c89c50b89307607285c49837238c4e14c198ea61d2c3dc824c982f238c4e785ec980300341198c00982b1a2c03f4c138c32180a608c25704460882607c8f9181b01ac605c8cb11d93026462800c980f1c9c29687ea980b03b4601c00d180301ac4628a4711d52ffe1c18bfd94722fee52d897097f3108c44c4bf7898e17fa5fac26504ce2fce006808f1192292447c4bf191962fbe47c808e97db236c5284beb9456296c51c4be988c6117c3f14be784da1e025f2c2230ea52f8e248875297c301441554bdf90be16a42d58105004208ec1ba4bdd892e1d2a5edc1050bb9) (ReplayFast.packedGroup 6 0x370652d89ce80bf017c0018a770722230c642c87910f6189c5458d4d138a23646424d599ab20a3202fca8f000629dc1c8861b00be21f26dfcc6313ed36f63c387a50f62368e6de8a9a80bf1efc53d87870052009402f87a50f620a3454d8da3152d000e08d80029b7b331c54b4061849201826ddc3ff111136e625787689b6b1c6c4304d7f8d02223267cc029004e0cdc67c4d7984921ed468dc71b0e9932de3c8879b196d33be2c8860694df155c6bf40038222000c55181171b6a29ba4f4ca4713d129be547802b004e00944348a3b1482290c46c88dd11be27144d7891b0286079c5378aab0d7a34546bc8a8b0c22171c2e58a870b22199c30386ff094a15f42704a6f90d228ec46c89c51472238c52c8971151e10646778d1b10ae2a2c6488a6e996f32dc54d4d1184c234426dbc029004a34441468a9b0f36131c5434db58006045c0888aa3151e00ac0138869147228ec47188d912e229644e28db50c122a2c2e38c9110ae29bc45d8aaa94df29bc53384191132226c1c185650d5e0c2c480c9f311af023c46b89009b6b2a8c4348a3b11b2271451c88e314b22a3c6bc8aab083236d26bccd151af22a2a6dacd791a362a2a001c11b000536ce1ef83a89b63280c52d89aa9b5f0d8c1e883e911122a9a6d6c85d0fc936ae0c286649aef16b46bb4003951e184c0014d9b90ae171a642c949005200943c3805f051a1efc53d40038222000c54788c3190a2a2c6b48a8710ee1e1c6bc802b004e00944e189c511c623644ed8917135a050c27284e903ce12942be86050c061c0c34f86b30b22199c6cd4c858b4a315c301869f1a2a2aac20c84a5190936a622e84d2990b21dc3c3802b004a35a46424da7901a225a6bcc02b004e35e26d2c3f9111d368e6c48cc69b4306141e74d9f8f0e21424a7c8e1129d252e51f894a9b3b2fb44424d9b8c862a4a6ccca5911c627dc3a04d9799ce317a001c11b0005365603f84990ea5331e0158029198d2fb65f689689b272fb44e34d918e0e1da26c7c7070ed936366a68a8a9b171fbc54b4d899ae225226c3c831114d3616263877a928322a44a088aa9b070c740514c1b983629626c0cd7d131535fe2ac88969afb293c4b34d7b8f1e21aa6bcc5c7192216445498d778d6618026bac58f1ae71f044284d71949e27e26b7cbfb128d35b65218d6b93ea246a642c89b150e3214531400380062a3a046c08d10cd35a63de88769acf125c3a84d65898e18126b1c8030ee1358624985d6996725c452d89889243236c51e491f91321d7443348cb948e247a046ca3d147e263202fc7a50f7e2a6c1308a7a8007000c088802b004e00940a18915122e246c47188d911be25c452c89c514860234206805f10d22a8c4658aab11360e0c34f88571ac9232e206838314e229a4015802710ae0cfc465491983c610da465c5c715062a2c62386cf18ad017e48c88db131a24544718a5903860dfc6598aa7081a29c4534805f14de0004533844708960f6417e8a8302da248446588f9011e154c6238aab1aaf226c2b28898996723046594d0387a2222a659c91b11be290c4348cb2811b246c46f8a43122e23644e2891511c629644b88163022200ac0138d57011a2a9c6b18d671232236c4c6891711b2259c5388a690052009c6b0836314fe111c2078a83069222a445583cf0636340a6b1c1110056009c6b18d679556106444d838310d21a7c42b8aa31acb171c62b8a8a9ac721a445b8aa2811b058c460808d155610641c18335066e0cfc53f8d4f1505355e1bf83811aae2a9c48c88db131a058c2238d6187a20fa41ec8a7f1506357e1a483c89aaf246c46f8a431232236c4c6891511c62964460808d1556355c659caa30c2632ca6aec08f02de23e46adca49124132ce48b88d912ce00a4013887b10ee356453d838f1965356613087a51535355e225889910da0c944008787109102365388a69115222ac36886cf0119000e08d80029aa335444b24d5590d2337444d4d538bda158c44b4d5191c6296444d4d4f87f20f226a6c02b004e350a6a5c8230b0e21326a4c2490f761d326a3c8c1110d351624c807e9a87164c2e34d4187b2221269fc96b051a34f646e894c9a771a4469cc8b5110d34de42c896514b628aa692c6c50a561992467c48d0bad000e0018d25119d34d64b288e314b2225a692ca8f03ce044453484191556349427848cf8006233c5474d33903a22a2698cd2b10d1233e55181110386233a697c699110d34b64358d2b910a34a651d8d0b949e29325f8c8d9149a2212467c1e70052009c21e8869147623644b3836314fe058c02f8a6f0002299c20c840f082a2aac541816d0692233c490855317e131f666d896480072a3c6858aa30006044463e4d278c1a21ea278c61311721af438086010c0a16bc2b4887709e2134a648c02b004e3242692c613117233a63d2887698fb33a453d8c7d1a4a1e1c3c98a870c2e31ca692c02b0052009c012828d128e252447188d912e2280c4e2838310aa215c3b685c7094a2a2c691c60d1a4316943014d1d8c2e21da674cd2114fe33a454d87ad1a3934860148027066e0d7c1c18d1f97f6259268ec61318e133a63098ce9066e29fc678c7bf18e133a60148027070625c4471896506be29fc6388cf10f861ee45438a970e0e33a2685ca8f000604446854d1b8b4a226c3048d198d3e)) (q (ReplayFast.packedGroup 6 0x302270fc4af0bd9387643280eb148633ac2e24e1b87d2221270cc0eb06b9385e2818afe9c2b1fbc5874d258b5a3492709c08f102223fc4f88a249c230acc15b86430c82059c0b585150a1e300a4daca471369101e22f85470941101620380790809383e2d3865e9c1b2214705ca4b1c13238c52c8bf89c0f16344284e0581aa04aa701c82104e21df262ccc590a5d33462678cd09c03153c24d4df7803e13343bd8781104209ca6f8c6131749378631486131705377e3c9878d0b1e2e1a6ecc54f0941374e410884e9b6f02c405a8b070c261c026d7c041008a181c5674d21816a2142687c787006200cc54487930f3232de54e8a9919431c643a84c998092050a63ccc1517121e645a64c158f161e345a149f98d1a30524a6c62b0e011b9602f8ca10dca29ec4fc8a8718f22a3c014879b004a21ac52088dd129a0a4401589af09d215f464c8a9b064a28e44718a591bb2213263cc05f0dca29ec4fc8a870f36000c53b81110056009c012886d147228ec52088e311b2237452c89c5135e13942528c791516171c64885911526377c3034c798c1e34824fcc05f194227e463c8a7e991720744234c798052009c6d7886897bf1e9c3be49f980be1b9453d800314ee00a40128bdf151e37dc5458625020a31e44358a391476290447188d911ba29644fc894d051a098454d87a71b6d31e653480230f0e374a5efc05f0dca29ec0888029004a322c4358bdf14822a6c46e8c79129a095c1464c8b800629dc30c86e514f6017c0888787196e1e5c3c88a8b152e2a6c38c84c710d21dec51d882111b227146f04bdf80be1b9453d8029004a098464446e580be343c0018a77071a2f7c54786e5150e328402f8df7151604146fb8a8b005600944348c8b1472290454d88e311ba29644d787a91be22a5c3ca84e90afa37644234df194d2008c38c824906ea1d441a6834b092200825efc00314ee185402f8bdf1a1d376e34f8dc897bf04446bb8a9317be2a2c64889c511b228ec3728a8700be37c44354bdf800629dc1c6811114d2008c0828bdf1bb536be51d88d912ce36ba372c6e514fe33e402f4dff90a237f618a88469bf708f46fcc71f0e991b960018a771bf2189454586e5151e37dc02f4df98dca2a3c02f800314ee0444028838d02ba04145458df780c6353266cc85b0e991b9602f800314ee0444028838d0c32057407b815f03e61b943c387bb0f5e2a5c66c8a9a9beb28ec43346e59bea141c37286049beb29c45348023098612fc0518021047637ce13582aa9be31e1c3ca878f152e341c54d4def94be37ae49088649a2328a44d74c8b99321e3c6454ca180be3284687ccf914fd334640f877a994332843c3805f000629dc01580251a2221b451d8a4111b223744e289af1bd635345458625150e32642728a9b094a1e7441b87a9152e29ec6688d0f0e0a095c3c24deb9bd63446650878700be37bc5458d111bbb37946a64d119942017c3c3886d147623644e28d111472238c52c8ddc9bdf32843c3805f000629dc0888a7114d2008c0828def151e219c52088dd135e34440ae815b1be213ec543805719321ea454d4df18de61782688c78700be219c52088dd135e000c53b802b004a0e3453d8d111a1e2a6c12b88370f3a1e9c54b8a8719a2139438284a50f0937be0018a77020a04442d286010db2176a6f6c2430e993286650805f000629dc6f58869147623644e28d4d0c422a2a6c5cd8b153d326601580250f1e32626f5c00314ee18545474de98602112a6f3cc8f147537964e58de390ce237c5214de194e229a401580270b8e32442c88a930c061804364857501453286650805f000629dc0888a7114d2008c4348a391476238c46c8a59138a29346ee8d4d151604140ae815b1bc2015c5ef85dd0bb6199c2a781af00fe09141bc83d107fe22145534de19942000c53b811100be21a451d88d9138a28e44718a591bba3534545810502ba27e40288a7b1a222a6c6dbcdd91b6d3776088802b004e2a3c6ee8a8b0b8e32442c88a930c02377e363869f1b922aaa6eec00314ee044408285a51bb7056c2ed86db0c01335e17a807e9943017c0018a77005600941c68a7b194234444348a9b147228ec52088e311b2237452c89c5135e376466b8a8f1a9a2a2c3128dda99af017c0018a770c32335c3cd8a869943017c0018a77071a29ec01580251a2221a454d8a391476290447188d911ba29644e289f9129a26bc6508a8f1a9a2a2c0828dd91b6e376e543879b09ca343c25282570f053766400881d1556375e20c88989b6f00ac0148db7152e1e5c3a08d0f1bab1c1412b877c9b6f29a40118719092e1dec3a885dd0982090c2d580209943017c088802b004e335c65b8ca11516095c2e38db70b22180a66bc05f0222343c12b8cd69ba71e5c3c88a9715361c6424b87510bba090c2d585a90041373e1c8887a9b970e4443c4d8d8e421dea6acccdb1495017e5518dcb00bd32161e8888880bf000c53b805f14fe373c5478c850052009c1c98a7b066e0d7c4b3896d11b2237c4a489cb1ab221dc3138d8c9ba3205c6264dcf800629dc30d887b000629dc30d805f14fe00a4013839314f60cdc1af896711b2252443b8d59805200943c38d589b9b23644b38c689b97230c5514dc98832226a6e3c029004a09843c9828c9b8b32a42f649d3947e274a6e1cc250bd9) (ReplayFast.packedGroup 6 0x21aa756c0dd01d60dcc57b4eab8e962c3a754c5931d1d3a9e048806d01b206226f1cde313ad3a960758e811d47270c750c11b11c6273c2f74e959d2a0d7274fc09301223a761fc84309d37205c4264e91816a02cc717ce59112d17462e88e2e9a431adc37f45d18ba22c5c3848d210f7a2bfc62f8e909a4327dc47187bd1a422bfa74cc5930b853a5e40087689d2b37044b24e8b9d162c5a749c5b5030d3a4630f8b029d1f046c2f74e2f962e02d4059809501263a2c43787a51c5d348645b8a031a413a3640088a69d171fbc58f88bd1c5533363ca8ccd18bd3a261e8888e9d0f0e3c43c4e818b261712690cb170e1202d40598d21109a1e944008db916252fae42c8beb10d539fe05a80af0f0e1e6470b4e738a621992733c8b31111399605a80b30826226440088c110993936532898f888e2386470898e9c8b12bc67ac8030ed1174658b82230ba2236448b897319ea2c6c7328e4d15e608c457b8e6706920dc41fc8e449ccf1c241118e4d15e608c457b8afb1ce603743098b071cce2bbc313862f16062bfc2c9847f0b8e270c73cc8e314563972733caf315f639cc06e8613160e046c7334e73844602c40578375066a103c1c2811102ae2bbc73f8e6f8c262c1a732ccf51cca2c6a733c13f009218a457f4e5b867e0e12726c0b3015e1efc1574cf599ea17424d7c78910c9259e257876c92371e1c43248c790061daa462c79710c9174658b8a2d12ce2bcc2e88b1b1cde23141cd879710d628f446d898d1472238c4b8823115ee1c24722836507a2088c72f83f910ae2bec207838304fa1112462c5d1163639cc4b38af30f2e21ac52088dd135e28e447189711cce08c457b8a2d04462c5c38488c515de0414312837715fe0cd442f83491cb62bec2cd840f0fde2c2c1c28383163e17a413f86871cf21392462c5d1163639cc4b38af30f2e21ac52188df123628e447189711cce16e41188af7044e28b41118b170e122abc5388e8706ee0cd472d859d0b3e046c1c3800d1d0209fc4628141118e06547264e878ba22c6c739896715e61e5c4358a4311be246c73380dd02363a02742c475094e1392741c59d18113a0609f80490c3a2bfa737ce670ba22c6c73985e312ce2bcc3cb823115ee088c7378aef10d628e452188e311be25c448d8e8106e20de419a80dd02360e1c13f813e9d03399c73985d11636259c5798b171c8a1e5c111823115ee178c7378aef10d6290c46f891b1472238c4b883f915f6187457f80491cfe0dd406e811b027d39fe19a8e7d823639c620783849cdf02c40578091156604141ba8157069a04c2733c5d1163639cc4b38af30f2e08c457b8a2d138a088c58b870900da29d458185930fe2396c7378e6706ea0dc423f80dd07a22bfc2e2862b15de042c05b886b147a290c46d88df131a246c7384e6f962e2714516896715e608bc113823115ee39cc58187090b26396c11187ef163e397c5778e7d0fe239bc2e284791cc539f658b87ef163e199c6a34e71844e08bc5578a71014a11e42e0800d118a231c475806b03da39c273dc73f0b85397e0a98e5f06ed39ce58386150ba2259c583839b1ce539e623885de9cef09843b64e73962e3914739861515dd39d62cb8599180539ce4b38af3138a2c5c304823115ee089c117822316061fc47398ab314ea03747318375089e0d2c1a680209ce702d405888c10c222bfc23f85cb0b8e199c2ca86ff0d662c2a738c44d050a050a737c5cb0b861fc473745d192ce2bcc1188af7044e08bc51689c504462c5c39f8e650ba22c1c30d860d15de2c0c3f787f1163e398433385cb0b8639be2cb8e628ba32c5c73385d1160539b63d28e6b917a21e2734c97114b624522e8cb170e121fbc58f8e610d0e174458583750b36396a733c7090b26396c2e380dd06e9399643988751c55398e5578a71014a03840748c029cc322f44434e5f87f22bec72ec33f10b1396e19a88589c4b1a1c4434967844602cc05789671626389458d87ad055e21cc7154e2592ce2c4c3d48e25164602d405988691472238c52c841911323966400884a9caf10641c44e558be2137409f4e5383da039c09e48c994922322607cc0f011d394625285f09c9f046c2f84e4d920a03ca723c11b070d38fe19b838492cf27141118e3f1c8e259a724c7d90a6e145a723cb171c9221cc58d88651472238c52c8e471c97200c6eb4e498e1202cc05782a7055e095c4378b1b10ca28e44718a030ed6200c723cb23116639163f78b1e92cf2c5c05a80b30fde1fcc3f8873f109a214458f88010f7e1f044448967110d39066438a0292cf0f4458d8aff138a38fc13d8a2d12ce1c244358a3911c6280c3b5876903f612bc2548b071c821a1c3078b0b15de391442c833715ee0fe419f8afa9c8b2abc53880a510ae168c00688c5118e23ac49b806b046a390e073835c9c83199c58185c30b2a1a045854e3f844602cc05787870f121e2c39e82af16362bfc1c786230c2e18bc57b8b03160e2bbc6a1c0eb1a8538f61e984469c772abc53880a507060e240ff8343022e2fca71cc2a91002095c3b54e3786720f4c1ad4c83816a02cc4598c829c6b2c4c40e884c9c6723ac0354e31816a02cc6cf4e2f906a2132716c69f0dfd38ae05a80b310a138a61f48d309c4f34a44344e25816a02cc40e884a9c47385458b4e218b2603ac2e24c09918e))) (q (q (ReplayFast.packedGroup 6 0x187c34e88d9115610343168aef1606199c6cf8afb1c62343457b4e5f8036007c2db4e31823603ac19b8e81070a2fec4e14d9f91b222ac0498091073a10c247dc6eb11b201b403886671b3e3d14581869d16161a8c59186a50d42166c4348a3b148228e45278a2914b627145168a0912e2273c74085c31c622c4c45388ab104e103447d8385066e0cfc57b8d0d15f523ee5858b1708e203742cd8aaf016202bc0528a710222046c05c8aef0c56055c57f847f08e62c3c38c8e5f10b20e0c38b800d119a28dc47d808f04ba2bcc3d1874a9cbf024c037833510aa0cdc19f886115ee2bec7538e5f07f20f3412182d09c6338c47a8840d115a200478f85eb1ea70e043b74f1f955e029453885f1095e12cc57f862b15de03845fa8f1e9ea32abc0528a711ea217c41c4838509660d0c5fa4f51955e029453885eb02362bbc3158aff08e630f43b68f4f90aa0e0a7a6c385187a0e0a7a5c8fb011d3d165858d9f0d462c8c375861d15fe02d40598f4510993d2625785f09e8f12bc7274f45900220747948b130f1e12bc66a4f239a5221926cfc6eb1b3e3c8c5914f438e323d063ce874a9b3f2c2c2cd86eb11b221a47a0862b1b3e2bfa7a0ca3914b6273c75d4d9f9b3e229a2e8c79f0ba22c3a6cfc801016a02cc40e8f29162612bc2f689d5145228246cf87689e7f1ed45794f3d9dc20e12643cc8712e1320e3c3878f19062c4a79dc9cf0f1e321a79cc3371e6f34241c24f3581222acc08280ff02553cce2d28bf69e4b3c945894f31803a06147394f2f8a022bfa796c817115d3cae29787e29e4b1c645874f0f8b363a3a77ccd9d06b538563cf87190e99238e1ef888491b31b6446c48db9236212a46cc8d911b62c1c7928f0f016a02cc70a8b1b109a2c7c400881d102e3ca45898b171c561e1c48d8a3911c6280c3b484af1e55385658f8ef9102e2c5c70a861f10ed38563d88e149d373a6c58b4f2b8fde2bfc3d98b0e9e53207440b8b130e1e2c5a793c7a70f662c4c3838b0e989721641468c4b14553c9646d88d9012a024433e86d291b71b6435e8f0f163e2c8c46c869f0cce236c58d8f23816a02cc715878710ce28e44718a591e17225c71dc8011099236e2d2860d10ee3c2c30184a51c7637243c38a5f11b6281c3df87a515e62c4c790c7071ced3c2e30688770b4a1ec43de8f0b1b9e2bdc6e483e91e2d3c7e1c388550ed53c76442823114ae25bc1ad4f1b9646024c04884371b9229644718a4b110a0f441f483d915ee357c57d4f19820a058278bcd5911093c564348b1a9e2737bc44b4f1198422c4a787c69111b13c36387876898a71ca46294f0b81222acc0388a7502560074065849d0bb93c2619b835a9d3f3a7c4444f07881a22a274bc4a51d2d3bee06e8efa9e0b08c4781c3371e0332141ad4eff87360dd277ec397020a0e6a77dc4710bb93be605a80b310993bde760886091bb218423484d291b3237435e88d88fbb1f741e74ef58c36373a779ccbf08322272778c0b50166212a777c7b110a13bb61e48afa9dcf170c63189c29d9f03ac1af4c1b84c21daa46ccb2311ba2c0c34f86670daa1b643598b0b0b2a3b3c58d887b10ee33a458988d915ee3b9c5878eed15e60e4c3e18aef15fe03ac23f85cb18363722776cb13161e1c1c3c382310f7a2bfc62f8eeb93ee3ba64718a2b066e2162773c7b915e60cdc1308ee588323724771c3831dc3297c76fca3f12e923666e7838f15de2bcc46c8e3b8f622c3a46cc26108321e1c2ca87070f7a2bfc23f80490b86270c4e28a5b11b225c44ed8a03129219043b5876d051a157c40784a91c753b7652f8edb947e281a76cc23106b631b462f4ed781d63b5603185c48fa7276c5158a590c82216444b850b0e0a1f4c4008ed38fc62c5a768c7210fc53b3e5918ecd8d3e3b22765cd4f15f53b264348ec79472238c52c8dc89d8b0f4c1d44ec393ae27d44bc4ec1803600743954ebf93a2293c51645d18f0e174275ec26115e530962c984af08fe17b461285c2984f02d40578095156601c453a84d90942140a46ecb03160e164c34f8667016202bc36a8c2711ba2c6c4348a391476238c46c89cf138a3a0406e81591d773a3c5774ea190d23a8451c4eb590d2379c74048dd8db2237443d48df87a2221246ecc27160e2c0c34f8667016202bc36c88dd15ee3ad4577815907260374579833710ee2c0c5838ebb161e08c41af896d11be272c7404ebb8b261edc3cf8aff162612bc6e1cdc31d013ad646e8eb515ed3ae6118836291bb164c1c8838f15de2bcc08d85ef139e275447188dd1386282443b8eb915fe1ec46158b0e9d731e1c05a80af0f6e1eac5878b130e0e09842e1876d08e212942804eb79396237c4b68c8506b93ad62c98ea49d67164c7594c2782222c0c58385930d3e309c58d8eb38bde329665289ce984f2c0c333869f0db23acc57b8111160e164c75a8aef01d6309a75acaf702222c0c5838593016202bc0488ab302620cdc00d80cb01a603540b0839315e63ad44bc88df13ae17ba75ac09300de0e1c1c28261081a10642078b1316462bec45483cf104e0b42759c0b1015e02445598eb31d6a2c6c097839102c13ad60888b070b2602d405880af01222acc2f789cf11c6270c51c85c308e204bc0b0838d10d62bcc3c3879b0a122bfa759c111160e03742c98c269d63370451c4eaf8f36) (ReplayFast.packedGroup 6 0x380260acc151a453f7605186d1115613c60ea81df09e1348e0208045158e348c55d4fdb9a7206d41aa84029fb31ec43aa4fd7916e1efc7eac61310ed3f4e17984029fa30c4c4244fcf916e3f3635e88a69a473b646918aca9f970c4c4264fc98b4a18342ed4fc78bc6237469c4fc58146311c36888aa9f872b8c0514fc183be181a788cf110c0d3efe32f866108d614c275fc7070e122f1a72ece5d1d7e3a3a6c4cd89051923de52388f69f7b117c2984fbb90b23afc2f64fb9805e00cc2ef4fb796263e6458f85d116362c3c46e83a50cce19f458185931f6e3a9423f8aff0f4e23aa50eca4714393ede3c388ea9f6b0ce41ad49fd8b8627f43a04fb398720e0a7d8c8b1114d17461d2867d0ba13cbe45b88769ddf199c6a04a03816a02bc25284af1e5d2716130876e8ba323742e888d9016a02c43338b0311861c04316862915de2bfc5898593095e271458780b501663bba4e2c0b501661c1c23f878b0b86270c4e28a5b149e280c4d6876909ca20040248af30f7e213a7d7c38111313eb616687ea9f5720543bd4fa994b6273c2f845d18ba21e947d3c0b501663e9640a884a94b3296c52c8dd6938f28fc4e34fa38a5a1f8a7d0c8b91f1b209c45345d18f4a31cc46e85d10dd638aa4fdca3f13f53d962e18857070939be7c68a6091bb3d9446e8e6f16353e7e20c8f329f3b111c65983849f371f843324f6591b223747b28b1a9e670cdc7cd8e1a91bb2c1c7cc88dc9ce7182c7994e05906e1f8a46ece731646237443480b5016628f451f8a5f109a25ee4008dd692eb02d4059884d10a220543ce8e2291bb39cc59183a50b5a236405a80b30cce237448f8b030dd618042ff8111098e106457f8869147628f451c8a4f147e296c4e28a5f12e222641c2880110ae212c2e1879d1c09247e33e83a491bb39cc591841911b923ee38788031835237646e8111074a16b446c86eb0c0123765898e7316462c7c1d285ad11b2024c0488667086e1bac30085ff123e3e7457d80b50166221470d83d115ee23ec1a488dd071225c44bd8a5b132228e4532886711321e1c72c48dd962602cc0578ab3012a095c1308af3071a0ab43e088dc923f29445258a3f14b625d451e8a59123e0e227cecd41067e3e6e5288edf07093e6634083a49f2f26444bd4f9590023e4e20c8cc09f2328fc52f88989f1f1c6c3a54f8d986e1da2739c3a50b5a236405a80b101222acc04a807111761c0445386110c2a200440e8f29102e2bfc589878f10ca29045148a090ed21294303812b003a034c7394f1b8f121e3c5878aff0c163c6a7c5c7e1079d3e26048806d1f0f035c0c34f85803a133409586069f0716b44304f8187d20d727bfc47f0b953df64328f7b947a28fc7bcca5f1bad3dde3f78b169c0b11fc58748fb81222acc0958e0501a60f221d2c8d9016a02c4036807111f60e94732869c9eeb22cc7b9c81d114d3dc625785ed0ed23dbe61b89d49edb02d40578ab3012a141c284848909b13cd66f7889a9e23134c00e801f08d23af61a98860874b1a441d24a4d8f0e1efc75e43c59dba225a1d2c8d9016a23ec058870111862c6c1d28787163e0f145878789162623ae05a80b30fde212c40a8b16874b236405a88fb01621c045858b1f0cce23ac58388c31636219c51d8a4f11762934591888507a20e92475c5a511b202d447d80b10e0223ac776c8c316353b2e136877c91d7236447d83c5161e2c7c33380b501621c045858aaf014a29c44338a3b147a293c51f88bb149a297c5918e1b110a350457b87fb0ff21fbc1f68afb00d62c5c1a488eb148e106447b889911361594354808f101e3c421e2c8fb11b202d405887011eba23ec765806d00e21a7458f8eed11b2199c7b28b1b078a2c4c78d8f3515ee3dae4338f6994763d9e5278a4d1c353cd633388d91e693c6e3c3878f1e353cd61e285a50bfe18042d28f6708ba3cd27b3cab3012a134c24b8f359e6a1772695c3d11a550f1658d85a5163e17fc30084c7099a2bfc7148af70f3a1c6458f8b1b0b4a02d4059809300de29d45598d0515e61e6c4338a3b147a293c51f8a4d14be35044428afb07a20d246da884b0e9a2004121889900420b4420680d307893d9605a80b111861c027b1c80111313d861a48db49ebf095c1c44eed91b202d447d80b10e023bb47aec8bb16453d6e7918d409e37323457f4eed960e2c2c35188930b363b2c58f86671b92297452789dd0c86058c78d47d39d8e21b21d2c6a30b3628ec51e8a39149e28fc52d89dd14be1f4c321889b066a058c20683a51dd9323605a80af19193d6625285ec9eaf142c3f14f55917e1c0275ecebd0ed53d461a488609e8b0d344304f1f8a5e1faa765c8fb11b202d40588e649d3f1ecc5ee4e6591821c026dbca3f147a21a2641c5a50bfd23ee58588d900da01c437588fb160e36dc3048b1b0d3a1bac33386091606185457788d90b2a3994455861115fe320c30a8aef0c122c0c74f8e1d15ed338e4e58ce306b939962ca8b23016a02cc42888890f0e21ac70e8a3d15ee28fc1fc8a5f1cca2bea753c79508fe3a966f285c29c63046c74784191b3f3b0c1c248fb91f62c6c038806d0c3e1a743168aef16062c2c2cd80930122199c6cf8b230d463a9457b843702363a3c20c89d113ae293c4fa89dd12f2190c1c28163066a0cfc7654d9f8dd601c403688fb1636)) (q (ReplayFast.packedGroup 6 0x285656b802093eb2aec01049f1958600824f1cad300412786559802093bb2ac401040998132008204bc0970041011602280208087010c010403f807e008201ac0350041261e53480208137026c010404180820082035c98700d500364c3800c9267261c499408f93e2023a469c9f111a523c651188f091ab288c46a48d1944623424b0ca2312c1233651b88cc927728dc49d4911946e2442484ca37121123a651b88e893b7292450a49d79492278a4dbca49136d254e52489529273292449c49079492241a4a8ca4712a124fe523893e921b291c4864935947e24d247fca3f11fd266e5278fb29207293c48140c9949e03224ccca4f13b925fe527897e9253296c49448f594b623d2106ca5b0419264652d89da839f26440e741a1932206824c1c991130524764c8891c91fb27d447e499793ea27824cac9f513ad116e514845a90b328d442c49939466216249aca2f10b124a65158858924f28c442c445b9332116a481c99508b523fe4cb845a91fb266c22d48f59326116a106c9350419073e49481ce8343249c0d040c992060322047c8ff011d23c647e808e80d723d403548ef91de01aa46ac8f100d5003646a800c91a7234c00648d191a20032466c8cd00193b663cc8ed89bef00646fb4c3d807230f25fac03b17e93fa60228fe881b3035c06c4f8580323e12798c5b51e613a763838e9c9ac71c3c6b14d4f8692353a701c7251c05048601c8120865702ac19541ef815207ba078c02701e103ce01380f2846b00a411a4237805208da134c03b04d112de01e84b6897700f425d44b9807a12e2242c02b0909120e015848298a31c94628404d804a0132025c025009515fe056857e809f009402740ef804e03ba7d3c79d1f4d36a60228da89c0300cc7004dd98066376226cc04509b1134602284d089ab011426a44d7808a135a269c04509a5127e019849e80af00fc02b4109805e0422085c02f02150436017810c866702cc19941f7816207da029c03f00a5015601f8054989f0114627412b808204aa097c041025d04b6020812c84ef010c13b4273808609ca098c0410261126e019849a821f00bc08742558062095213ac04304e909e60218278894300cc250449d80661272251c0330945094e0188252849f00c4127425180620942126c0310499407e017901e9f7b151c7de44078066101a832c7b910f9273e309887a92e3046c4348a3914b625c44e78389070a095c42b8e519ca21e0a831c23b048a0b42830c07d0815417e295865ca0bb14ac3f54c9b899e1e12516ca4f145a326a82dc8490ada214282cc8011091415e295872110521f8a82ac0510a0d414e2d685fe942328a4508505188522262827c05102c141361ad8969947e25a2825c6a31729283e123874c91f3293c50748ed811e23e452488ed0fee1fd40355049857a0c8a823c5470e9541160ee83c8a087166c5c95041833a221247bc8f7011d40fe28f87e29fef12bc7fb503d8a9e1d4a81dc6bd115540e62578f0c890f139c2748451090d40de1f88884a06b0c341858382a06706741ae50318ade1f8a479c06b13e223ca817c6a3205b166c2f6502b90be0f22814c4650fc5409e3838b96919323240064c0b80d6302c4ae4dad9b5a0f1a4d0ca371341409617f82fd0705408e16583c6a04303741ae499f9492267a80fc0cd034a043280ec219042e0f1a80dc2d1078d406608d8b2ca02f014428450158c5e21f2809c2ed078d404640088aea01f1e0412b8386a01b1fbc5cd500b84ca1c4c3b55009892a1d523a7c23d0e9d401e4018896a00b0b341e3500389161d2a800c4bf0bfd3ffe36388ae9fef3fdc3b44ffd8f7221e27fdc52908dd3fe62cd8b949fef214c2f84ff58b1e213a51eca3d147e3fce52f88969fe312543a54ef7862e1f9206cc0d91ded269652389a49fdf0cfc21183a89fdb046c6cf8e4e886b077c0f18c56886710d404e84329fd71e3c25788651d6217ca7c8c42b0d5a226a503cf91140d3fa626885690aee212a7f3c31b05a13f9661f835a8d371a6c34c807e9fc31a5434b807e9f9f01ec03e84029d3b1e244338cd30ed9360e1ba83710362042a60ac3d916f12826019875089e33054278809701322afc5048e9d1ccd28266c184f115b6305455f88b712822aec1308fd7158e1e4c4548801102e2b7c387876b141228a44bb8e6707f22b0c7e3c33f1f8b103c1c149418f7e3a1a278cfe11f8e22dc4a084f1104a3f3a7d9ca2d10b113c67e38fe11b0613c40514c3b8e1e30ea788c23d0e9936be1308c3a98b7199c69c4c4784c23ecc3b44c159b063f8445b8fd71f8e178c1aa8c150d8e16b445588a71b5e311c41280a303be3c4260acd83116e316c60a8fc515ae3f763d88fd49f8b3f847e388b712823f847e38c471fb9360e7f08fc7116e20747ba8ce90f4a22a436885f90f06348e0218d8298b7205c7e74c159fc222dc7eb8fc71d7e3054306887711123f743c387bf07a23f8c19b8d231f89305675f8fe1116e3f5c7e388871cce199c60a8fe3066e3f145638ad3159611fc4e5c5950b86272c62d89f514653f8e412842d11513f863678c429fbf0cbc412884e9fbb22dc7eb8c151ccd3f6e01780330bb930ae2ca8c2a9faf185c6b44c159a723f5c45b8fc71f9e208c4128337102e20741e88fdb00ea0bd47ee801915b62b7c3878c1515ae1ec47ec88770b9e) (q (ReplayFast.packedGroup 6 0x1faa8ebc1bd070947561119124a3a72f3c3848bc0a3a31ca443051cf809213928e6c1dd01b5472e0ee8662a39323c449851c7834a033408451c5834a177a8e1c97f131547062118bfd8f2209844338bfd212946ee19c91ba9b0b1e846c24d5d86720d741d483a701ca071c6ae51bfa3722fba8dec801236146ee1ee9032a373150c60651b7894a139a721c33907ba390a8dad1b1074d46ce02584e6a3630ac43f251af87c20b7c1d351ad8222434619f90d0a3570e9c1d5834702dd2ffe3c8826117fe219a8d4c47b09d1469e57b80150032005c51551a59a1635028d1c497194146862d285dca33f1e1c3a6519d9ab2226a8cdc8d5124a0e148ccc1c3018205ba8cbc7070f1a1d028cacd5b02dd464e4b48980a32319dc46a89e499ef33dc1ae518f802e27d28c6c0171469462e4b9918992fe0ea28c3c86915c146164018bc8a3071f4415d4003804e0094001813ea303125c2eb517f9f6a0f6c8bec225180545ee24885d6a2f324940b7517781ca0d828bac7d5057530762cc8c1ca2e730dc49351718e0e3b626a9c6ab1aa545be2b185eca2db1aac6e28da6a2cb23dc8b28beea2d71c245b24f3d82223cf28b4c0e90285459e3d38d84a2cb38cc23b88c8a2c71c3438588c8a2c3199c446515f8b2e1664464515d88e21d428adc217059d45664b98a5d070a226c68cc1111a31455e07680e51c6623bc60488e904b60134146513f8c5e44fa8aac593175d454e30c84c70c05454605380ab0521453e0b1865ea29b11fc3cc85c310a6317a8a5c30106160a2a8a4c4571335451e2cc80e51da911de2cb84770b8524461c29035122204828a2c5c30e0a11c43a9514381ca171a635c16f18d60aea8a0c709175144fe3db8876a16f18bc85b513d8b2e1c5449a513b9b020d7289cc72905861f9289bc5930bdd44d608d8b24a26702ec0b7892512c20caa898c593126944be19c83dd225b03b41ae512b8032005402151298a6e1f62893c04909d1449638c879d0e9944161188707101e4412640c2310f2e32047da4d5d860e3572891c5711f794486388871317e5447e212911d9016226288dc669213944663cf874aa22f11c42e3511588e22f921edc33907b5444e1af85bf90a616fc3a051119a3e2ac2887c5970b323022886c79918bd442e34f91098222315a883c5a3119944163a08bef0a823032881c7ff00d6286a880c60d10ed43fe5888ad9181d43f61188efaa1f71e6c5c34efb9ae235f43a08efb06bd382640188671c1228e287cc80317f143de38a90f58b42266a879c25f04b62fca878c2231c6d43be4018f12a14b429443350ed88e21d2a875c86717910f6e1ed90e9845a0d6a873c7b110ed439661b8a6117f1438e871869b110d438e38d888905ea0bbc3a987e50fd612442b98c58982f305c51c4e119302277c70883a6a1c3108c84a50df84e64376107874ca1b7238453250d9a0d6108c1308ee12129435e1309094a1ab1ec43a650d39212248a868c4230709433e38788031336297444b50cd8aee1342865c57d1002211a864c7190f3e1dea852d0a51471431e67b8ab0a18b1c244cd50c38f4a21e2860ca5f217f0cfc49a50bd82d6300a85dc90911dd42e62a18e32a16f1eac43b50b59afa3c02859c33713352c2e5858019002a005c4f150b1925231fa006c485001a268a857c965156142b619f899aa1570ce44cd50a990d22eda84bd09702d912e623c84b8a14f157c5f750a599b641aa488c9111e95428e4cd8a5ca143199c443509f867221644b78ab0a13b12042e1509b8a3223344dc50998f2e37d26a8c4131aa22ac284bcd5b17dd2ac61e98ab0a12b0cfc1c15093857e1fa2848c56b0aea141a847c40f07b21112846cb792117103c1d45089942a1fbc5185087823617ca842c1dd0311420e0248290a1032f143cb8b54a0ff0c6c18f8220a0fb09c43c2507b8fde2f3a83cc2cd0fc941de2b887e2a0eb1e9c3bd5073808a0104301507183c204ba463c70f118d41be0ee8186a0db2f4c3f78bc4941300c4504506b8846226a834cb77067e108c1d34f21978a2d547908bcca0cf1ca41a588609f6716a439388609f0b12242804f2b83c204c26fbc7230ef508561a58861042a0dc202bc0af00ad2bae08d8b3095cf17740d985d695c70d342d5886095bf0bac3f24abb80360d3455d4adb80f6061a56bc031005e0de2569c04500861e12567c70715970984563c99b0eda17a62f4838695871f943a98a5b8422296a55fc23118d12aee07f8ab786ea0dcc17a824e9567188c3d5887c95630ce4554c23106b52a56207844494db14b42374a698f6e21f252dc2ed0499293e5f4871b09323caa524c7231bed291e2d78f8480432a440104a3f951a28fa51bcaa9146d28d65528a3494672ab45194a31954228c2517ca89145d28ae5408a2a945329e45144a23953a288a50aca99142927d653e89f493e32a144f849e3952a278a051ca750145278653a89e093bb29cc4ee403f805a00fa01aca6b0069261e011898680af00b402b4053805a014a02ac02d00a90136053804c8097029c025404f814e013a026c0370099012e01b804a809f00dc02740a394da028a00cc0190145005e00b80a2802b00540514021959e008251fcacb004128de5738020946b2b8c0104a3395d60082518cadf004128be563802094572afc0104a29956e0082511cadb0041) (ReplayFast.packedGroup 6 0x2a6297cc231260d4a461b2929125f229e2948d301151a230c948530190be187c7ed5291866a2a4408d8349150a4c04207838512f226547cb80130022003c1c789f50b2621642f884a5261621dc9488a990f6e1e7c54492dd14454a460098011001e4a443838a2f0f562a72985c0130022003c4fa8a9110ba21d43148a0915122a6496e8709153a28c43bd8781105609ca980c01315220cd442e8077006221e443d861f0c522a3454493072523164c98087071f6312bc7d0c9931d2b26547274365917e0d944434d698b2603ac74a8e8e86cb22fc0098011001e0d9451788b18c5235a21b2c691151a2a4445f800f0026004434089e325e62a642c98667066a11fc2e189c317f637041b288770c5a1b545148e8f0d462ab4455840d18590d965488691151a003c45892f31532199c017802d10ea0d9434f86db26164a4453c436591621e1c3338a910d222a342c988bf001e004c008868113c64bcc54c847f0b86270c66d8fb1153a1eb44fa83650e1228c47d08aad261b1a8c6e4436593fa08c4444836515013ec62c9847f0b86270c6318707095e30943b486a31002229c55648b195221a44546800f0026004434089e30cce22fc42e8077006221ec31686290daa28a4544930726161a8c55688b11f614c2e2c9847f1d46170a984c9d11d1d4c1e8fa8a98a60b028421848b1916222ac1d88888a6070c34607523590ba48d2980c7a515394bfe1ad92fd99ca170a97dc0130022003c3d287bf0f7a288c4fa917115114be603a807306920e442048ad6a5ef120497ac47918054bce42e801300ee00c48fa52f1802600440078d4113e20d2470d8a2aa5df1d4c54c52ed9252292a975c5710cc54ba60ed8430a5cf217c3068fda9f6322c4542833500260044007840f1f621a7c97384f100414b9e0098011001e046c1c28979132a3a3c89b859b147e38944f14fb1950a103c458887910f60cd47d886130c3e18a45488a8d1512164c08d838512e625e44ca8e4f095e2a743cf8827153243168628aa0a5cb07dc37092e383aa22aa91dc6092475481e1308711240e0e1a970c10506e54b7e1e883769edf17c47b7876c9b6336c427352dd84c2046c25787930092393c4ea89d91a7a24747cb828f028210fc1c452db8f7a142296cc4af0092393c8f684e6a5af12cc25a8bf288030ffc200807e98c3222444383ff0802318266bc889110e1d340da8cd6a5ab270c4e68bfb123a0e1421e813ca5a7103c9638384a5a317c44cd89d0a59f164c07592cd99c6171a965c58f0a0d4b2622e84d8a58f266c4b95059864a4162962c11b16794b0e1c28c23984625ca960c40f16fd4afe19b8f80a57b0f2417783cea5770c0c10182b8a5730fb40f6844ca56f0e1494e841711ed4ad642a835aa567075c0fb52b18e1a0cec49a4c01845630027d5c7211f554abe386833b13354ab601e8c0d253d4aae5fd8929070a0e0c38881132553045c5fa52a787be19ac952c35d19ca1712951c1d902554a86391872514614a7e2b081cd17dd4a761c28309070d4a6e2ce84a70be14a6606f833d06b94a5e1f4896913f60d8c1ad80e701be215419d87410ff21fec23a8c029a8b176c2ee81b51a894a563a48550a40b124c9025293802e006402052919e560562947c7b307454a363538da6a51720543be5289805e00cc2f052878c0615d46d4528588e2175a941c2f10e993d0624c8f40a50302b405384e915f949fe3538896a4fb1a8c5d2527b8b2a190a93cc8c1246d49de2ce899aa4eb49c41d3527381d633da61fcc3f06b949c60fe82db057549be1008236a2ef45dc5f7526d83264642935c1c7060e2fba934c0e522fd49964c08a5f24c9499e48e89d8a4cb0e9c3e68898a4c7199c4715261949626443204c178b26305a92fc98314ad49762e3925b99d6264a92ccfc90bba1a3c92bc4ed08ba1272929d25317dd49562d3867d0bb5240648086aea4a7458c494525188ca15bc26852239db6274c911524f8d1e1272926cce50b8d492e35f86bb2255492606e85c6a48f30bc493524584620a32921c0b1016a237437f5241a2a208c4586523d88f6137a919d23d246548fe0178033151a1a442f0523d816202d446c8702a47716942ed52398e1224a291bc681110d48d601880330ea548ce05880b50e0148c601e80390be148be472804ca45b191c320816b02ce19a46014d858e3236124f7c8f117de27bc3578595181a11ec33485c2a4572ac45d852298d02223a913c0eb0b8d489630e867d0b4e46025fbc61117ed488e25792218ed2214c2f6521f8f4a21f290ec3e31109486e180830b051d4866389825b0ed5485e2eb921588be484e2a3849ca423471c2ef4c958f423252907c7150ff9483647488eea41747b426f503d8e3640f438d87530e9a20dc3d98be9093548262ca85c2a3e3129c8f85207823a2332902c5a50c16175a901c0b90241480617f828ea3ff169c34385daa3fb10845f75183a39207ba105c20b230547ee4b4835ca3f31d341118c68a2ef08c48bb9162a3ef18bc53451f58e9a1d4c3db849a97db2fb44714e6f901a12b47378da6a3e7125c2ee51f18b3a17b28f7cd0b22b147b66e089aaa3d71fec71951e98b36266a8f3c61b10f947962c985eca3bf01248ef51e384ae42528f0c2231c29477e89384e708e612ea8eec7071269476e2b78530a397472c32e51d994b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c42f802f005a0564514811b0042376c3005323866a4c8a504c0130022003c1b28a35066a21743c38a0915321e2454e877d2647095c7bdc41907052a8698c8aa1155a20047bd53218f124bba8f4c4a517f6336c0098011001e0cd442f8419070a2274088869f0bd6181c0104aa19002004c008800f06ca28d419a885f10ba29cc5358033004600c440e88251046205c51180a315421c3c0dc875315321e244338a3b148228e461b8bfb0ed61da425291e9115610340ef86072016099c1c28a91023a4b5a8f4c0130022003c36886cd152247a44f1531f8b820d7a98ec81522cd4c6e647899b0e66170a98cc0130022003c1b28c4790d228d2554c0130022003c5548a2b188e28fc98bc0130022003c1b28a35006600bc42f85df0cce21a451d8d0b1c364bc451b531384624bba987c58f0a11311e0098011001e2aa45158c4707a24bce1f48f9d911228da621c6c118853976017802d03e6077c0ab4c478022003c0098aa914560d9451a8335188e49cc5144c478022003c0098aa91456311c5568e5d1f3a18540104f9d9cba004c008800f06ca28d419a802f005a21a451c8a4517f637044708f9d02ae044489b869f115610341c24f9d83ce111c20686e111553976007802f005a05840ae81d302620cd481d840d15ad311e0098011001e0d9451a833524e629e40098011001e0d9451a8335005e00b420c8869147229145fd88e1070a111c08881e702ad2b5e017802d1f392aa603a807306922b5c54283d11552311c55684091cba4bc49798a8c9f3b05840ae81e702223e72979c0130022003c1b28a35066a29cc535802310d228ec51c8a45191e25fc66d8bfb11c23fbc1d388991aae42541c28447088a071c18382030182063416c8bef181a45946ad866923314bc642f8033005e1a442ef4e5d802600440078365146a2a1401680311b92297c5328edf1242238484a844504ae0c9415389f5050621b2623ce5d0d7a311a973c4471b6f36dc4c64c479cba2aa40098011001e0d9451a833510be217401680311156229c400881d104a208c40b8a2304f2028c55081df0e1e180430384a509a613cc50482ab153227d43c48c469cbb2aa40098011001e2b5c1e88349150a0cd442f8a7314d600bc016802300ee2a4472e88ab114e20744128823102e288c0518aa10a6206e40ea81df03b619940ab89e31452166c08d838512e625e44bf8995074e0ea42f882b7056a05ac96b4e5d95222aa4017802d001e3cac72e8a7902ba1b840ab4f37904a208c0514e5d802600440078365146a0cd408d8f3695530d2454280130022003c017802d081a108c55688a9115620744128823102e1a7c51180a315421b4436681d703c21c3c54889e302ae166c72e8a2886cb0d945548a8106922a149798ad725e24b9c2068423155a22a4455882510461b4405152f180ea01cc45e8408a5cf4bcc5548a8106922a141b292e7151a004c008800f10f221ec7eb89410f0e1ec43d2861b151227d454c8a2325e228a2980d10f126e08d2979c3650c264bca97fc77b25f71e044108272a5e72aa45408349150a103c0098011001e0e3c4fa839114520d949738a8d18e61e1c4388fd70f621e945448a9914464bc6024847f1e031c1c130909512ee34f46888c37051e13a43b583250afa38ea554c0130022003c5548a37117a3c02933c70b0e1a3022780cf011faa0d92780c01306ca4b9c42e807700623c04983524d88fe317c1af885324993c063de8a8906ca4b9c546847f001e00440098aa9146e0cd47809267145203ac44388890cce0f44948cce30b95499e30d8f81872621ea780c7bd15120d949738a8d0f0e003c0088013155228dc19a89f504623e04500896f1e013e06118847f066a317c42988871112199c1e892fe98cb09841454aa987d20d949738a8d18ca2a64554833525f531961b292e725e52aa642e8a0915320d949738a8d066a00cc01680130022003c55486170a0a21f425284c714461c1c7c080eb14f20e4c4fa82310f1a0fa41308c6506b53e0638380130022003c7c089f504621e346334f8186ca4b9c546833510be004c008800f07260fa41ae896914a24bc4333866b13c61acc32f92a31aed2aa642e8a0915320d949738a8d151211fc554896b12da30bc6758f8124ce29f4948861310f94a461b292e7151a217c0098011001e0e4c2e586670cd6278c359865f0c264a8c300526790ba282454c836525ce2a34544847f0462343c3a088530b8d3e065448aa912d2294442e8a0915320d949738a8d066a29cc53580130022008c00780eb01ca03b453c861b10fa0e4c4fa83e925e23b6433987fb0e161c346014aa990ba282454c836525ce2a3419a80130022003c7c080eb14f2186c43e839313ea0fa45544f81866a3e021b2c335002600440078a9106ca28dc9808a8d252228ac9878a2924ce2a64461931310ee18a4544847f262b0fa4967531381d6004c008800f0f4a1ef43df8a23151227d4118931306bd499e008800f00264a445159301151a4c3c51480eb1522164c42e803300621d443db879f0f722a2451189f5009212bc08d8e4f24ce04fa989c4af00921e1c075859312d625944b68d111b8233ac6b584e71c3e171464c857d0d3e199c0f393118dfe21bc37d530f8022003c009929114564c045468365146e0cd431683e911864c2e43b87b125f6) (ReplayFast.packedGroup 6 0x4c3a446c40314f2004c008800f0b7218849a68a37251219f44f1859b1fb6100c53c85e326f24a2433383e9066e00cc0098011001e00c442d888d154a36741ad8393262627d29bcc02f005a003c0ae816126e7074c0984fb98f5a21f2446c85b07d200cc0188e1b14a225a4490893506b6219c3c387312669100e2018667001e004c0088337111a28d49b98a371b3e28fc9bc8a9102360fa45398a6b004621a451d8a391afa2fec6e0929906b60e1494e838703f63ee42c892890be23a3c30e929f15124a6c4644fb98cce3ee29bcc033005e18242d285d8a6ef11e44665373801e004c008888d146a100c3338e8926e54dd644d8d5712014dce19b8a7314d600bc00980110046003c9398a3f25123ee491d861d0b222a444348a89023628ec51c8d7d17f6370494c835b070a4a741c385f125363a3c0fd934391924a7a201c0130022003c4468a3508062a34075934313c64dc62ca8ed4a687003c0088013066e223451a8403151a367c51b86811d1249ca6cfc3e924e5100e0098011001e00cc017840313c6169c33e85de8807367c20c8aad001e004c008840f13e210344468a3502660d549a184031c5228da9a1c633001e0d541b2807500e61b04361908501460f241e7840b063648fe45a88a89b3f0cdc9a19371155a48fc35e8a910236166c6cf537180260044007888d1d9228d29a1c0130022003c34f923f155a1a8c0108609268d48fe0098011001e04cc1aa8403146e3ccc088811b1a2a0082201c5b900ea01cc348923f116a222c453840325ca22ac37f842d085e4cbe2b680a2a5ab22cc4554eb790f64dcc43b4d69a10a028c18d83ce911b0cdc0098011001e3adc548811b26e222fc9a180eb111a35a4671835d1caa1a7c333896d145e35ac314813d03ce1bf2446ceb715224dc49a180eb02360cdc44692d5265d4dc675b8a9102360cdc0098011001e28dc1f493710c3e18a45468a891cab03ac2c992cf06ba25944b68dc11ad639529b8c00f0022004c51b83e900ea01cc1aa840b1d6e2a4408d833706ca00bc9b8866719c628fc92a8f33081a103c20c89f1155a0f2445c908511554dce3df839499c703ac6718e20a6e30fa475b8a9102360cdc019802f0bc22a340758d6906ba1a7c4b2896d17f635ac1c2813d0832079c55688b90df94dbe20c9158a61721ec43b87b9072922360098011001e0f441f48a37117e223275bc613268e2a3475b8667002600440078e61146e230c9854eb7801e00440098eb7146e4db61f4833701d64dae1ae896914a2386a985c3e9066e4c2a75bc61302660cdc1aa88bf268621ec43b80eb072a1ee43e18a99151211fc75b85ca9d47165471086a31d454da609f8e69070d4936118879924994d9e1168c0ca6cb202447b53638e321d4a99cc03300621e1c3c89338a6c310ac1c2935f8396226a9aec0bb02d94d6e215811707094d664348eb19d6217c29abc03300624d563da87548e7b264c42c899b19d625bc51d85c706be1cf443553538b4e177a4c2c8d513094d46019802d0f0e4c3c687534fa46e278a9a6c00f0026004451f8621247d4d2e3518979132a3a3a9a4c60d268f16947ed53458e0e3eea9a1c0130022003c51f861f247d4d062298516a67f3e5c1c34d9f9b3e3a3a74ace9512f14a9e2ca92a6a67b047c2f7533b8c0e182c269533999422a7299bc7690ede1c4461e5321806600c499053358ea22a62953c0eb254d4cce46f8376a66324a451c532f8026004400786670d02278c2ca85c4a65b112c0cb8444a65714e429d8e98a6534c9c2238199032a3a02993c19f03363a02550c85f15414c9630c8600a647004c008800f0e121c1c518882715394c66400889ca62f0edc16752f388562fba978c6b711554bbe019803125dd49ae072835c954318543004365802600440078365154247a64608a36a18b08cc1f2835a95430d9442f8033005e004c008800f154228fc7ed86eb0bbd2a868629319148a238451c8bfb19b628ec4bf8d7d1a162a8455680130022003c19a8a7314d6008c8f489f1069228ac1f48e1b08320e141c1835b088e066433988991aae06f4185923585ce303a8f4ca7314d6008c20983d917f235048d78d5707520e9c22381990ce6303493550c5a63228e466d8aa11b922ab2554c429206a2262550c8bb06c9282616587e486cb4c6491a8a9915420d9455688a9114e078c19a885d0026004403b800f1476282454886b70d82278c051852f0b360c643f690c494132a847e6436590ba00cc01892ef15522a840098011001e4c6451c8bfb1412336c5208d111476342c19a885f14e629ac019802f25e610641c2838306ca0d245428dc917f2355c0e5903517de235c51391e9147e177c97886671a8228da8f4cbfb206a0e0c53580130022008c00791e913ea098412c881122be48e28f4ca7314d6004c0088023001e1ea41c68a23145209948af92aa86cb2a8455480130022003c1b28a2b072e4c5c15287c10f522a345448a2308fe21342be84df0ece47a2979c013001e0044550885d15524c6451c8bfb26461df45118a4511c2336c51d8c8f066a00b40188419070a0e0c130826714fa0aa4192844b088a0f44992838d25e628aa992c1e7264a06f40cb841900260044007836514e629ac0118a290732046c1a48021150a18243088dc907aa2a345448d5713dd4c9608880130022)) (q (ReplayFast.packedGroup 6 0x8a43169379072627d429d8aad117235a461088a71b5e1c1499193069843100c53c8229001e178c316853b155a308445c802f005a3cac0ac86db110d35a61b2807300260044007840d081e22ac45489f10d821b0c35b8d68a2c30b2c21683ce9b5f18b445c88770f0e229c4008daf19d22a72610c2290a762ab445c835500ea01cc0098011001e28dc2058c2106ca01cc0098011001e103420789f111560f2435b908498430fa4114853b155a22e40098011001e100c53c85e30c5a4de41c989f5111a2a342c98337005e00b4610844703ce05640888f2b1e663e7633386fc98430fa40098077006226344b4893506b61c1497c453b8a76004c008800f080629e411485e30c5a4de41c989f5111a2a342c9833706aa01d40398419184228dc2058ee51132355c7c891611f3a0e0a8b0ca7314d62fbc4ed83e9004625cc6858d7d133622141ad87c922ee0b9c33987fc9f3b004c008800f080629e42f19379072627d4130825914e629ac20c8ee51aae3e440478a2517de22641f48337005e00b40118385261e04740ac88c903ce111c4c6913d10213b961f48419066e297c5328d7f92d23b7c470835b070609f44454cb78cd61a8c8ce8e1a984310640098011001e100c53c82290bc618b49bc839313ea22345468593066e01dc01888bf19d2288c130838312e6266c3828707260d24be45f92368a77004c008800f080629e411485e30c5a4de41c989f5066e1054193825d07063b7c4c6853b155a222c51b88bf269e003c0088013080629e42f19379072627d419b825d0d463b92445c3e9088914ee20a833700260044007840314f208a42f1862d26f20e4c4fa825d07063b7c4c6832705f200bc01688b90a7605640988f2b03be22aa29dc8b906ca01d403980130022003c0f381f30886028c1e883e907a61b0451b89f1114e35fc416818905a20f32114c88d151a100c53c8337002600440078a35184218ac5448f9d155a32dc4358a3b147229146be8bfb11c23f6c37b8229082a409422581ef125a24bc474853a8def0cdc20b811f070908a619b888d151a004c008800f146a100c53c8c210c5632dc4358a3b1afa3f6c51c8dc114823444544859306aa29cc535802f005a08a44738bef095617b42f885570222047426f84e708f611cc025827b072e055c37b86ed22c20d6c1e883e9111628da8b0ca7314d6008c896c22d22f908a619b888d151a004c008800f146a100c53c8c210c563e745568cb710d628ec6be8fdb147237045208d111512164c5398a6b004614ec47288e911ee12ac2f685f10aae047426f847b08e623bc46483e504520d6a7edc3e7225914ee4358a3b191e29cc00980110046003c29d83d107d20f9451b8c0d116a458265bca89006600c43c387950f1e32da29dc86b147629046be8d1106ba0d6c0728a7314d6008c29d88c9044a08a40258fda8a7729cc0118473094e3a6426f84e50a764d9c0254283864a095c01680310f0e0a0c1548a7c9f3b100c53c8c210c562a244468a8d002600440078a350b260cdc5398a6b083221a451d8a39148a323c5fd8dc111c20e14994811f23d246a47ce8447088a07bc81291c8a2c311ec8b08e98a3531aac25585ec9f3b0f440078011002621a451d8d0b1afa28e466d8bfb191e106452288e126520cdc1c2811f23523e728f4c00f0022004c4468a8d146a21a451d8d0b1afa28e466d8bfb191e106452288e126520cdc1c2811f23d246a620c833714e629ac01183e91132386c1ad8d57206a19cc91a4fdb981a4cac8d44c21911a004c008800f146a178c2018a79066e00bc0168c210b6e3f6c556841910d228e45228bfb11c20e14088815903ce111c1e883e9245228da7edc35506ca01d403980130022003c35b8fdb081a103c45588af13e222d420583c9078e060c9be4fdb880629e41aa807500e600bc01680130022003c7ed88b510d228dc2058a39148a0fa45fd88e1088e4c3c0f381589fb7100c53c8337005e00b40098011001e21a451c8a4517f623841c2811102b2079c22383d107d235fc51b4c2186aa100c53c85e326f20e5c0098011001e28d413d888d151a164c2f1840314f20cdc5398a6b005e00b4011800f10d228ec51c8a45191e35f45fd8dc111c23f6c6108159022204c4987929d070e17bc2f881b907a215841ae835b1e9603940fd894325ae09a2610c0130022003c0f38e3d184227c271ec40f1c7930862018a7903e6079c1b2807500e600440078c2107a2111c2068419155a22d49898189079e4dec456937d8636028c41682d0a6f71b04051831b11514c4e45a92369843100c53c81f303ce2234546833706ca01cc0079313088e0e141c1932908960f9408e811f204a30849be937b07914df61b28073001e10dc18c83cd26f748a40c44c2186ca29cc535807500e6004c0088023001e22d44458d7f0cce06241e483cd085a028c1688553184245941328a22a6270d94039800f081a10641e48aad031222d46bf4fdb90d229144708a3917f6100c53c835500ea01cc017802d002600440078a3708160fa49878fdb02b14c3e2f1833706ca004c008800f022204c40ec838503be103c1e489f09fb7100c53c836500ea01cc0098011001e079c0f98447081a103c20c89f1155a0f241e381890d6e22bc455831b0de60b4482f80a29b3b004c008800f0f2a28bc019802d0f82) (q (ReplayFast.packedGroup 6 0x265474c9127028244dc333857d03ce38b253ac40d1a650a0e309807380ea2a041b2802f00620ddc1e88375188e2ab420c800f0022004c141833f13e23cf451b8341068621545398a6b004601cc4428a511496295c76d892119b623844348d571132226c2238445154a0c0434f81c103ce0e3c4618ce921ce29d45f7870113ea288c4648ddf0b1e1db42548a8880e701d45408365005e00c41bb83d106ea311c5568419001e00440098283067e27c479e8a370cce4a24546866b13c642ec552838f0722230c67489f51452288c9a8826100e61a7c3598dc91522297c08d8edf071101ce009800f002228a419f89f110ae01cc37e86f903ee15f42c781831512197c96c85ad004142ee0078011002601d45408283067e27c479e8a370cce4a2454686730cea311c556841914e629ac01188691472291466d88e11132355c44d8447088a0c040e082e3181d311e0078011002601d45408283067e27c479e8a3700e6311c3339289151a19ac4f186b721d20f448bb8a3510d2291447090bb1ad322ec6b451779172373c45586fd085e07da85dc6b7217543a603a8a8106ca00bc0188376a177111c0f388bb0df93cf61b2802f0062340e1fc8376988f01d45408365005e004c008800f0062340c51f934706ea0ddc54883d1110a294476f892110d22a94623839114ea3cde5148f2b82360e22681c07515020d940178031266601d45408365005e004c008800f0062294452b89c71dbe24844708869154a22e462383771b9e29d41e88a290712111c088811b026a340a77bc4790b850a0e1418419155a22ec14184191ad22ab272ec6670df1311e20c8aad117235a2141c07515020d9401780130022003c018828312e625dc76f8f971ae2323c61b898d148a21a4552837506ee0e3c1c883d113ea28a42238445064e0ca40f581ed14ea230c9a88ce91446439c54c87070eda39746238a3e9cbb29cc53580230eda1dac2b18bef181a12048cb82270a86457c2e14c478026003c0088ce914464d2454884af10ee1ef45174283802600440078283131a248462382831316342c1c18385022201d45408365005e004c008800f00620dd41bb838f07220f444fa8a2904c2046c54e8021268e2a346bb89e31cba28dc73bc66b1109397645e8ce885070e0c1418a75154936be85d80ee85070e141c1811100ea2a041b28a7314d600bc01680130022008c007803106ee0f44223844503ce0a0c0ac886d145228ec08d8135191e25fc4cc8021268e2a346818a3707f22a146d785910b5a17142e389e313360ea41d3820708ae18e431e82d9245936be9a38a8d14760d940098011001e35dc4f1859513361c144304d03801e004c008802115ae35dc4f14ad78b2a19ac2e24a7580ea2a041b2802f00260044007803106ea0e3c4fa826118ea2a724a1c8010f051b9e1f290e88db70f941ad85fb85c2111229dc26f0f05100e30791a084531ea43be40a3927608da03bc5610ed101d603a807306aa028c2058229155a003c009801100ee008435e840314f217ec29d836500ea004c008800f081a103c4f883c726fa22ba2fdc615005e00b40f9812702b114ee19b800f0022004c0518a3707d2100c53c80770042185456b8229155a1af429d811102920e147998f970cce291437e88b9188d14ee1f48615005e00b40098011001e056468a8d7703ce2a344f184470cd63d9c4c54229801e004400980a3146e0fa42018a7900ee008430a833714e629ac017802d083208a41c2811102b2079c223898d131225a466d835d1132355c9b080b9122108a61f48a7314d6008c4b98edf1a1635f44c68a5f1c360d6c4458447113622646ab82e70a86066418081c1181d028e2018a79001e004c00880770042185419b802f005a08a4556841901461a7c29d86e71b923cf40ac453b84522ab40078013002201dc01080a30d3e10642018a790c2a0cdc017802d1b92297c5328edf11c20e14088815903ce1b6c6818446814723041148aad0832100c53c800f0026004403b80210c2a0cdc0518111070a25dc7cb8c37148a14ec2ff84a50bf6288c623836500260044007887b072621dc43089f50f0e1c1473b45fb86ca21a455288770ee6218229dc33704522ab420c80a302220e144b9853b001e004c00880770042216c2c885fb13364bbc3838709153a28c43bd87850f523bdc13940a38a76100c53c934d001e004c008807700421854017802d02b20574300860503e6216c2c889430146133c2b484c314461be43338a89080629e403a8a751b3b0ccc4264a75802600440078393146a4c84752847f15321ed4423494384522ab40078013002210642018a7900ee008430a833706aa00cc01882f914ea28d41cb827b1286219c3c38d9d2669250e5398a6b147628e44cd8cdb17f622646ab838326c21d8c7a58207128609a253ac0a100263f5c67484d28a7708a45568419080629e40078013002201dc010861506ca01cc017802d100229d40ac8d770c0a14ec0f381f3031215dc051831b11320f3c5328a851843238471e4a7584520cdc556841902220e1476f8a5f1ec5223619084368453100c53c800f0026004403b80210c2a1af445a88a711560c84114853b0292049c99787008a77185453a802f005a056430281f3189d08a62018a791cba3cda03bc40314f20cdc009801100ee003c01885e3111a) (ReplayFast.packedGroup 6 0x4ad29c3c0ff020e0622975c5a725d6383a9c2caef002e006400a8a28a68b0cdc9a25383866e0e0a9c0d37f07060e14130811b16694dfe5d390d716e14df627c8e0081a30dd40688d8298c302cc05782a910ea0a9a007c00f18c110060078400a497003c9255293801e4a4a66bc00f19ad35160078d44a257003c8954d95801e3652871c00f21c502660078098812f003c04b4041801e010204dc00f0135010e0078042a0e7003c8394045801e0112569c00f15a51a6e007869a9fc3003c7f04d83801e360a4fcc00f13f130660078c1880ff003c03f4d21816a02c4690537b836a06a41e553798d46225a9b3c62502b14d8e2a3852ea62f0bbc98b5357834e061a9a8c70f12694d3e3488d46a69b0bb41675349835206229a3c3371fcb3f9443353438e42209c3c2533986e60ddc1c7824e9c63164c71853358d5a107444e4c01890211e4600533390aa02f444b88990ed21dac228820506124d0a997ca3b148228e46478d0b186e336c442889903360ba42e1854111e628643fe931b10aa0dec3b55321801e010c02287870f124c82991c1f70dfd4c86511877f8e4220543bf530f995612cc28d88fca5f31c1c92692ef25f14c1e2f885610bdd4be68798bef05160b8c60652ef84be452c3b552d9838204f2944c1e70dfd49361178227180548d62c985c7046248a423c835f06c60cf499388cd05d223ba914c22b06760d7a8f4c11b0279379e6f385c6a393164c8dfc0eb19cd46863df8c7297db2fb4634519d8e4220ac5044f3d84ae3cf22dfc0490b7e449a8bec58f1095339e3cc847f19ce2a428bbc62910ed43a61f2823306c5439e2698606a173046485c50bb82d210440e750b98d4a44da79ec329045e0a2a79bc78d095e3bfe23f91ce94d7012453541a183da03a40d04e2d87da19c44424ddf8d52226a073c3f101ce0d8a6b4c6ab1b4d343e2c7884c953319ac7524a798b3629e2548c231249a215462f4a8d90062262544c32510952a0623a870b0e8129f6192844494f31a8c2f74a738b0e211a537ca6f0afd29ae25484e488fb0b8c1484365883a303a17ec6a311350a0e2c985f080eb19742bc87e2806706fc0e0889a806322bc41b88aa805f342c4c5402d867a266a011c7cd074d00461848010802708140fd835a80230bf4222400f805a2a64007935714f9003e009800f002200cc511807515020d940178031005a2a641bb83d115120a0c51a8a7314d6008c99c886d148228e45228c3717f62384222844706520c9c130838310aa0e243b6876b037a377c2b18199237d00ce0168a99006600c49b140739d8617c2016c0130022003c1418a35151201d4540802d006221a451c8a4517f623846878445064a11f451790bb152201cc3e08d69055e095c1c68f3680e72a240098011001e0a0c51a807310d229144708d0f088e11f451790bb152228e45fd8f3d088a0b8c6e08a3b191e27d47168327151a3bfc85c862b14f142e62c98a8914e629ac011811b03d63a3c1c485f10ac2096447b90b922c942ee30880729e7b2a240098011001e01cc1a183850226047453c861900413bfe0098011001e0a0c51a807310d229144708a3b191e2a24994861100413a161a18599133538b6141807300ea2a041b2802f0062189477f4d69805a00c43e082a888fb004c008800f050628d43ca8a8910d229144708d0f088e111451c8bfb1482344451d8d7100ea29cc535802305c611f40cc854311de38cc49d8d6907120e0c0de885506860d0446684750e8208d4142832709d213942aa88f69ad329cc23e854300462a240098011001e0a0c51a8869148a2384687844505c6111c0cc8c0d137e25743ca8a411a220bf46b4832b151a0a0423f8a8589d216fe27285550afd11f654480130022003c1418a3510d229144708d0f088a0b8c3ca844714722fec5208d1100ea2a041b2802f0062377c2df847d0a7a1fe42748a3705023cf453e8375150a0e3419f8a29026e0e122dfc0130022003c1418a351a1e377c5448869148a238422384450b7e35a451f4ddf802600440078283146a21a451c8bfb1476342c5448075150242544f888851e7a28da6b4ca73004635a4606895d06ca00bc018807515020dd4141807305fa0cac13d8621073535a603981ed0c4229e22dfc0130022003c1418a350f2a2a244348a4511c2343c2238a3917f628ec6478d7114e629ac011847f0b96170c0ca88570b32165c2df88ef070607ec4664d0f80ea2a041b2802f00624b7a556c0b918052a762398c02951310646b48aac85070a0c5568013001e00440398ddf1c5a1064009800f002201d45408365005e00c41ba839114520e3c4fa807310ea21cc5398a6b0066008c08d86ab0d5a187c3148a8d1512343c2c9804925ba2a746508a9908fe2a941c4838504b209741a18f4b119a3a148f6929a9c5b004c007801100ea2a041b2802f00620dd41c88a2900e6372452f89d30c26187c5488ea915190a0e009800f002201cc1418ddf8c260082141c013001e00441418a2300ea2a041b2802f00620dd41c88a29071e27d4039861f0c522a345448a758b264b72141c013001e004403a8a8106ca00bc0188375072228a41c789f500e621d443980331942207454c82831522046c53a861f0c522a345448d0f08fe2a941c482570f061344623c6c1114d2a96024897312ee25e46478d111ad6)))) (q (q (ReplayFast.packedGroup 6 0x2abc0528a7124523a042e386750ce64bd299dc0950126024482091a700de388c39482531c721de458d8b0f0e422c4c4d78a3b0e4e2784526885b0bbe03340658e0f16164cec9e98b06a6771c9c390885b26754f4e382859b216538e658787791636388c3908b13135e290461b8a3b1ae21ddc38280b5016602bc03884711eda1d0427c823115e638e44255041961e1de458d8e230e422c4c4d78a3b191e1c9c39489e10eee216c038904127a6177c30e8f6ca7a71c9c39489e1161e1de458d8721162626bc51d8c8f2082342c526888110ba024c048806f00da02540388b0327924f5412793d2a7ab1de458d89af1476323c8208d0b149a220442e8093012201bc0368095279a088c9e9c37707a210249e78e7716154f3e42d8c30a79b1de458d89af148230dc51d8d710e0a02d405980af18be2bfc3e085031d2e212a820ca4d10b6024c048809501ba033407f865f16062b5c5854f259afa342c1f8904106c51dde5878779163602d405980af00e21e1c3ca878915fe2c4c42587770a0618749e44a4d8ef22c6c5268aff279a1e3c3ca8f249eef02d405980711eda1d0c4254a4da79e293405a80b3012602547bb8b0f0e321ecc9e34f77a79e3dda9e8ca3b1472266466d86410f96225a9e7c77916361c8438d8b13161e1e249e6ca4d16461de458d8e8b8d3e1f4a526ca4d1d153a6e6a08afa949b29343c3869f0e0a02d405980930122025435e86b711762c1c585884d0b36200440e8f7116253a2e5268aff0f662c3c45d8e9a9cff024c04880950cd61adc5854c27830a2bea526c0b50166212c45088508ef31de4587871b0e321ec405a80b3012602544258851116e20d23bcca4d0c3e3a2c3968a4d016a02bc0388b0327921de457f86170f7a309a3bcce7f149a21bc05a80b3109a39fc526886f1d162c4c3bc87051002174405a80b10c261bfc583869f1de3164c7b84e7f816a02cc630c8c310a11de63968a4d00e231843118aff1eda1e2c3bc8b1298c31e1c3968a4d016a02bc03893c90ef22c4c3c58aff0c2e309a3bcc7870e5a293405980af0e4a3bc43bc87771cfe2bcc63088730559309e61384690a054f2e1e88362805f00bc2234a4d91862932745c7210f4a3a2a9e4c46309414f1e41a884aa48706143314a4da4862c8c43b8705016a02cc6748b13109a200420c8a071499490e43b85d10f622c3c74d8887163d3a6e05a80b30fde3a6a7b6c46309393186037894104a6318279fc61324653a4619f91729c5f2c1c35e9242991b266c4b98c2c947b166c85182fc940712ac59188bb246517a62c993588957280c58984ab0f3a17a24a1c34104b23dea2f4c4ab0f0e280c7db8f6d0fa512ae5018b13016a02cc4348a3919b612ac38c8fb71eda38ba255ca0310d228e466d84ab1f6e3db46e444ab90d228e466d84ab1eda3a42255c8691472336c05a80b31c5e12ac4348a39074a37042f5867d160643b479f44ab8bd22c0c2558a0310d2164c5898a3b1472323c6e085ef1eda199c7db85c30e3243b22f4c91f0956280c5898f6d191a17bc2f984a510d228e451e8bfb1286095c2f44c8d816a02cc4e98a5f1c5d12ae5018b130f3a1e1c6468aff14062c4c7db8f6d10ca28f451c8cdb1b824a6c2f985ef226e1644429859f1606226c18684ab0f522bca255ca0310ca28e466d8fb7147635c42eb8aff09562c3c55780a514e211c43a08227119240a67c88bee991b280c6468fb71d923db605a80b10d3e1bea652c15f02c2032c0984c8d94062c4c05a80af0f4232342838509160612942388ca51e7f164c05a80b10bda1a7c37d866700c6170a501c5e3016a02bc9e38a032792290451c8c371b8240a479f8aff1eda2c0c2c985ed094a1ecc2834f3f9b82336c55780b50166029453884af1c3e17cc91088530b3e1674400880d11361db40e490f31e7e212a7b6c7570bc61ecc7b653c98bc64f1c4324a038bc64f1c4328a0314714f1e3ab80b5015e02543c3878f27822bfa501cc6319b6024404980950d462c2c058869f016a1bec33e8b030b261a0458f86670d561ab455780a514e221947528a3b08e2323c6858a030b8a22140cd854105d230345f7880f0ede4f161848898a0532c3c8149232a78704142ed532f8e8221541af50298f12219405a80b11472336c4608b1f2052376c37d50299476323c3c487570bc602d405780a514e2025433383a50cfa1fbc5818b170b2617142e1932f08e211fc4008aff205214029e0c50725921422814c4d908d240a22f4c8570bd1484e5f49212a77f2dfc47d8b78a77b06cc70091c3803a042a54ac40f067e2a548e183a6a7770d241b893b987ea0fdc03f53b7885a20bc45753b58f5a31c2910cc631b8248829d9c38f0722014a9d8c2e706b201ac719899b14361cd410087fd0e2a30229d7c4730b820d8c1ae82e703fe0cf46014a63932e298a9d5c5a527554eb638f8752a75718342eb51078b42441a9d4c4c7196a459c3c18df7024a1c9402153a7834606229d2c9990c8249ec44d855f038a02ec0c7830d11e23d2c5f78925119a458c0b6834513354e8e4438fe127430fec44450978c8e19040e28193212d4e7e2ca8beaa73b27ec4b4939ba56a1d029ccc58f0c3a1be29cbc7a9272b09bc3be53938cfa48ea9c8c8991aae00cc1808beea71f3f145be538d9d0a0d04466538b80d6286c3fe53898e6a) (ReplayFast.packedGroup 6 0x28e46e0811b0be211442e280e92466178c2dc80a514e218c426d88850a820ba40358e6313460d04785d31b09093aee51c8dc1184e164c75d497582e202d405980b11e4e1bfc34f8f0b184e02d405881711e4e1bfc34f8779163e48cc2c98a5f13a6248478a862915fe387c4ba8b129e4f174458d8cbf0b7205c49198c270bc6174431885931e2a199c55780b5016602945388a3b1482323c61b85c50b863edc5898851109a1e1c79388012666266a7dbc75700de199c7db85c30f4243b27c4cf3f234d05c60b88eec9e7f03ac1f48337184641020b8c779163e05c4339866b0cea309c2c98aef110621a451c8dc102364c1c7478869148a238451c8cdb014a29c479f82e300d630344f98f890d6207ac20b92e69f132abc05284192722111a79fcaaf014a111420a8419082e235c4f986b09d5703ac1b14e9b82321ab42f74d538aca45ba618cdc119b6354a475c5b518610e9655780a508364bca0e7c24306ed05c61d28c270b262bbc2f18779163e16e403780a514e2230c45d8b1b164612ac43486311daa28ec51c8a4501c203a46478d0b19b6170c4428d4108e2150417488d5181a24940b881cf1d362c4c3d388eb1d553a6e55780a51ad22fbc437c41b101e22620e7c1190d5a00cc20e81ce874b3d7461386a30b260e945878eed155e02945388e9a874b309c0588633074a02d42f180950122224c36986fb0d46164c2dc806f10de2c6c31888690f6628ec6478f8890df309c2c9806f10de4c0a613cb07184e2c6c4618f3ea607372497aca5f138e3e2687685c29b27364c56b4c2795de3e245878b070ef22c7c55780a5012602445388095184e1a7c35e86b316462c2c33585951d3721a476a8a3b1472323c66d85c3112e11e49d24c27a67623745838779163e02d405880930122025437d861115fe1e5423f886d1476290451c8c8f1a22336c45d8b230ff21fec9d792f5199a309c585866b2411309e3bc8b1f160e02c446e80b50df6184457f847f191e1fe43fd92f50fde2c5c4bf8aaf014a29c42d6865f0cba058c2968e9b1efe171c33a888310ae165c2cc88ef119a07e40fe89e1075a309a74dcd0b0ef22c7c0528a7101d201ac47989c1127a29bc893823503f207fc4f0899b030a16f474d52f590a61c2c3868e630b8d3e2657788dd160e1de458f8aaf016a02c40528093012229c404a8f890c221bec34f86bd0d662c8c585866b0b2a21a476a8a3b147203a46478d0b1332336c2e18e7724f6190444b889b0a6a4bd27c4cf8915fd36be2968dae9f132bbc0488093012a2c1c98193b1161616b446e8779163e01bc32f93af15ee21841a48f88a75f21a451d8d7d1a16323c55780a514e20fa45268e1b08f619d49d753b18ef22c7c2ca866b00de21a476a8a3b148228e40758c8f1a1634f457b85c31cee11c423d847305d21d2c3a98e630f0e088c1248af300920a34103820512514c0e3bc8b1f155e0294049809114e2025434f86bd0d664c0c591533b91ba2c1c3bc8b1f155e02d405880a501260244538809524661bfc71786110d3e1acc5918aff26072c2c335859510d23b5451d8a3901d2323c685899919b6170c73b927b0c82225c44d847b25eb0ba40e2855f2605455e1f58444a08310646164f998a5a197271cc2cf0fd9388e49581ee9c2f02d405886fb0d6612ac5834daf859a27826cdc33f1ce1293693980eb1b3511a623484d291b30b8c222406f80de2c7c3bccf991a8d1d16520886884a707ac223406f8ef22c6c05a80af012a094c33388dd0bc636bc5898a4d160601bc38e84d90e8a29444e389211d32219423887870f1e385a3a2c06f0e3e1c744f0825311b20e9403880950e363cc47778afa80df1de458d825311ba36bc5268b030cce164c5898b0f0f1201c4752847f15fe4f2405a80af0bc602544d78a3b1a161fbc58b872709b214043158aef1c3a2bdc64785c501ba1d1442e806f110a0f4439f8377279a093a6d7c7570e323eda526c91f04a51dde0c283cc84a7293405880b504a61bea3a2c71f0e52388a129ca4d0ef22c6c42d80930122025403882530e361c7438f853113c219745858777160e1d145778daf160603e42ef8e3919a621a26d7c59b0e3a1c7c4f080b70e362c5c3bc8b1b0e322c4c0528a710cd621a476a8a3b191e342c5168e991cee150499383570fee36ba3a2c0910126025442d8a4d00e2094c38d871d0a6219745858777160e166c3bc8b1b0e322c4c38f89e1162e21a43a28a3b14822c0c5168c371c72177c07f8f77866e469a71cc77916361c645898705092e2bfc3c784af0ed220047bb47778122024c04a885b149a01c4129871b0e3a14c432e8b0b0e321c7c4f092f515de1d143048b028e8b1654335877916361c64589885d0e0a02d405988691daa28ec52080dd01d6323c6858c3715ee170c73b854107a20ba41bb87450492212c57988010f2248643b484511cc5094e52687791636024c048806f012a2c3c3bb8e230e421ca43938b1313c226bc05b8a3b191e35f482091a704a638e499d8b030ff2455c58392f515de03ac56b8b0b279e2bec19c83df06b94bd642d8619024a439a8abc779163626bc51d87fb1afa323c97a80eb0ef22c6c4d78a3b191e35f43fd92f501da164c5208d3d155e029453893b108fe11e460093cd22ae2bca9d8c0ed1ae21c1455780a514e24ec43a052f58b26)) (q (ReplayFast.packedGroup 6 0x1b47ae529f8fde205c5d44acf8f1a2b3a926c06d034a01fa916c595245948ce42a938c95231e64548521f80524932600c029180146ce01e92d6a1e700ec8794f718f1e3dc28b7c339254d43fe54d90fea0ef15e483b4cf58e1e33d28adc821272d41f601e929e9f5b1c9483e42df8e523eb2105c2df041544ae18b915a80df15bc037421d843a4c5a835c2112699413e06992a29f6f1c849504fa780da005c00a801914453e1603680150032005c5694d2380da348a7aec01722553c9e48e89cc9e3711c43aa4eed867e0e1a769c40d11313aee19f8a2c9d430fa47844e8984e61e02731c34f10c138ae2d288609c2f323c74c4de986b60d8c19e80f09b6f037c1af4daf9f7a19726b7c20f0f0134fe42a8f7a9a57006c0844ccb809234fc7674c5387a24d1a605c6190a112c6e3dc8b1a97bf31546e44b23820a2c7e1c683749637189c58bc39310f92c4e20c9382843308641394b0fa67e28324c2c211049d0fce4c283f2960f03741bc4b038b5a332a57fc01b02192bee1c68625020a413a17fc447089a0bfc1954aef866e0e1a557c81d17bd29c647b8a4f901e22641848092940734ac43249e18ff2303a48fc3871ade0a3246dc33718591de600e81088957164c49443a59e2e226205ac627243d02ce96d92c90a0d02c62408ea4815f0b8c174844c812b0b9c71940938e0e1daa048c4190e0e1e341308a070ed501c6744934680df1194269406d9bd23bb40368b0301262bfc30e891f016202d437d80b3012a02445918e170da61a7c03784c716263c6c3e9406f9bd201b4581809315fe187448f80b1016a1bec059809501222c8c70b86d30b4a46045878779163e01bc05780711f0a141c29788370fde3b4a059c8bb1bd102960cc844681270e9458d8779163e02cc57d80931b6e423a049c0b315f60cfc20783a516361de458f83d9014a29c40498b0710d20b8c51d8a391a1625fc5fd8d41075230b42a1819311aa24c497381bb03dd024e0598afb067e103c1d28b1b0ef22c7c48f806d160602d405880a50126024453880950bc618242d28e2b0df62c8c34f86b320d645645858a5f1a1625fc76f89211a8246bc8128eaf0cde19c4605832a816737a47ae80b316360e964618de8816702cc48f806d160602d405883a5160e182437d869f1de50e966f48779163e02cc48f806d16062abc05280930122025425586210dbe2bbc4348a3b1472290c5228d0b19b62fec6b588e1112e226499a8c530d561a8c206841b074a23dc58589d712b6169c32e8ebb11b622142a1867700ca4ae40ce819919320caa46dc0a514e20f441f683eb078e30343fa8daf162d02ce6f48eed1002247c05a80b30162278437d869f140638ac5918ec711b527866f48f5d00da2c0c3108aef0c122c1c4348a391b822fec66d89e1162e202c4048aaf014a10647c88ea093c32004527806d1606278426d806f0fc6484c79386091cc62c1a794ca1d1c653c9e48f806d0bae2c0a527cde911862c6c45d8b2300da2c0c40089e1123e02547318b070c12385c52785d69cc737a445d8b2311862c6c0368b03155e0294255862115de21a451c8cdb17f6370420c8f910236355c731838906162fba78ac59b0d46387a75dc1851c1d314e19a904093c3025403885a70b5616a42978c5313c13a865f78e63955e29c408d929b070a0d041a188c89bd302d4058891f0dfe37a435b8b2300da2c0c919861f1d9a2c6a6f4c06d160648cc3048b070c3e2c6c3108aef016a02c448f86ff0d3e024c04880951616166c750491f80da247c58148dd913617460e485ee82e3164c752406d8ef22c7c0b888dd0c2a18ac5838aff0b2601b451d8d0b1aaa323c57985d09aab0fb44bac675110917460368a4511c205c446e8615160e164c4ba8b230ef22c7c51c8c3119b617440998aaf014a29c46aa8e6311aa303447b8931074a07bc6f4889880db01b478a4e63955e029451c8cdb186223dc3fd87f708362c3c58b88991f4e203c5894d5582e201b458d85d10ef22c7c09980a514e224ac7198af783de0fac4348a4505c623842264af38ce611ec2e148dd92ea2c8c0368b1b016a02c425588dd0df61a7c6e4806d197e2c6a036c9751646106403645d192ea2c8c20e806d1636398c6aa406d816205c431680af0ef22c7c2dc89751646174405a86fb0d3e01b41c8815f0222226c52f8a5d13a62bcc89b8b0695e726646858af680db024c0488095234e01b41c98af31cff3b946e4406d816202bc036816102be032c0864af78162174405a81710c5a1bec34f89750ef22c7c0498091012a1acc21b8b0b0cd639dc70d8d4124f60f4457b8afb02c6357a731c975164605c40498091012a1ab43548b0711ba2c2c30a8e1692eb22ec4ba4e3583de112a717c0631d3138ae05a80b1160e237435e86fa9a4323948d94c279eae19024bac0b5016638d405a80b3109a05c4919862b15fe38bc2578e2b0f0e18b458d88011e5233520b8cebb1e2a25d459181712466309c2c98aef0ef22c7c05a80b10126024404a85d10c521bfc6908aff0d3e39fc5858e6326113ab63cf88789cc7164c0378c8f1a1617142e18e7708e211fc23d847307a20ba45878e630e961e7c43a8b131d5a12bc38983351f753aee0b880b501623aec34f86ff0ba21de458f81711476342c75d869f016a02c437f8667184e164c6478aef0b86) (q (ReplayFast.packedGroup 6 0x516c1e885a71a1616ac2d4802110be51cc1e79469031242145d681d1110a199c2e6822304863c245ae45cd90b61d343a98c530b9a51e641f86fca8e7216ca3c545b8b4a2ebc2d585a90042169c42f885b28b651cc1e3947984220b046ca5473881a22644009479079a076c0c4545b8b4a2ebc2d585a90042217c42d807928b6103444c889b10021a7ca349433175a51e41e681db034651cc11182431d422d72a39c85f10b6088418e9473002d51e6166821717522a34a3e545b8b4a16ac2d4802110be216c1e383c9203a0b1c1668211035205d40d18ba9002e51cc2bc945aa8e7161c629545b8d3e15d444b878510062e9a629c85b0df617343a94c118b4a29c45d285ab0b5200842d3885f18a63044a3d807f28b60f1c1e482c702ea005c41186c1115d516e2d28a71174a314c42f85a70b5616a40108c1128f601fc4348a3b1afa28e4206842f085a005c41194730446090ca2d8b5d1a723c241f48baca8e72fec2d285ab0b52008442f859110b651cc1668217175251e45ae833712521c3ca3ed411174d51e642f810706ed51ce1e68221034a095ca3e4c118b4a29c45d28c5310d228e45fd8a3b1afa16ac2d4802110be216c1e893b916ba51cc20683b31e1230449c154738b4a29c45d28c5310d2290461b85ab0b5200842d3885f10b651cc0da81a7035a0f3c10887530e9a173445d88a910721c0aa39c02100fe51cc12082ef17521d348928221079e1e1c5d38257210a1c3c808876a98a716942d585a90042169c42f885b00f601f47a08d95174e088c10882431c2651e46298b5ca8fb0ddc9c18b5ca8f701e41609479878e0f342178188a8e70b343f282df105a14baa38c93103dd51b61fe83fb00fd29c62d29473175e169c5d1946d10d228e466d8a41186e28ec685885f10b651a45d68a7107a20f1c2068899100251c2a3bc85b0fc929c65828acd151e1fbc4428ba90ff61fe433887e51c66200440a8899112e2e9c0e686a70f1229c2a39c5a528e62eb4a3ac8b31a7222241fd869aa8e751b42d2929f28e3216c3f787e5175151be1b88efd06ed51b62d2946d28d22eb2a36c5a50b5616a401082cd28d71fbc5d4546991824e8aa33c7870b4a384c5d3885b1ace1e042d4877d0aee32542684d678b4a384c5d387870b5616a4010885b041e09b45a387970f362e946b38b829c271e1c2d285ab0b52008442d878f0f221e245c18b47174a08f46b348d99132355c70945fb85d22362172c2e50bf5519616083c6a8c7206440d8014a8c35184393872913e951863f187eb063620648c7545f90b62fdaa2ed45d16961e445de545d8f121e5c5a653b397861e5c5a9406d80da4eca9ddc06d27754e8e03693a2801f01b4007440180da1002925c06d2495335e0368cd69a8b01b46a24d9580da3652871c06d21c5005e0368016802b01b400a401980da006234dc06d0d353f860368fe093f301b44fc405380da014a02ac06d00a9313e0368c4e80ff01b403f545b803608441e6934983b64d22a2cc5932161515e3d3881f098a1e0aa2ac06d1eba005400c8017008a1e0a3f3c7e715b9514e03686890d0a01faa28c105035a06bc970885f0bb5059647781651e95513e45d903aa89b1c7438f8a34a31b01b400c918c9f8701b436586cd1f8541c62fe9070a897318c5fd9421289321541c3544788320e12a22c06d0d7a40ec453842f189e17fc30285b102553f5e4618fd6a88732fc17e53b980da4ee2483c907125951062ff86070c3204aa8c7c06d0032463aa1fc5ad0cca2c0c32e943d83524cd2a1dd4390c0216942d8810aa873032c095504583c641126c4cd89232d253e130878d0e0e08c43a089f714022fec4a7896f07060a2c21d835aa86f21743c08df7063e09ca905d20b0be1344e3098d12a86b176c2ef861d093950ce036868f0d2601faa18d23311dd227644e942f9dba024aa16c6850cc550ae3f587e306360b3aa14c06d002e005400c89f0a84f1f8c3f48729284b0c64167468b80da1a2c2008888a84701b47f88cd6a84309843c9876ca39b217442d81e12399507e2b784650a5d507600f852905a1506e036852500fe1a0c0bb865e993f1ebc64f541986a20d3c5155417906622ba99ac1d9266950560a29413835607daa08c79d0ef9503e0be83cca81b0b143f2540b8f122d8aa04c4c30bfd501e4018b64a80b0c94996540387b239daa00c93f126d4ffe130826504694ff6919899aa6bb191432081c726b94fee36093f99046229a9fbc32d10994fd63848beaa7e71aec35f91a6a7e304a404b53ef94a24fb64e38e98a7d7077c06d40b381660a8e03682a300a54fa6211833f0715048e0918096a7cf21249f2c2eb06654f8e063816ca7c309b415553df8c2617fa9eec99b14ba227a9edc2f5078d4f6610482baa7af1ab444d81c90be94f566ac8dc8a7a7200c04853cf99b6264444d88970c820c342af8e12a79b1fbc5b053b18f7a18a427f53af8fde2d929cbc33f16ad4e362a48530a69b2dd41188b40a67f077c218533b8cca19740d48186a66b034c0c352a780da22ac95388a6a52701b400a9292980b165c1158c04a6670b1c1e3531788f23d32984c1b108154bce18c87e4a5af10bc1e98b7ca5931b3c41688a69847308c61652b980da005c00c8015146d141628285070a961282953c1df189d4a8e18f8f5ca5432e9494f8bac9ebb) (ReplayFast.packedGroup 6 0xc64331885f044154ee5be953996ea1fbc5bc5537834a061a4b3cbaf179a259c5c8553589f2176a6d9c3391b651dd63ba9533814254c604f8430aa5f379c432550b8e1e1daaa7fcb9b0e1e2e62a44cb710b262dba975c6cb0cc1391634f95268eeb02841a7877525d60f04722871f0e921ed43ce950a9c8b1dd497583b5111e169c00f840d08e21e1ca4487bd0f4a127403e85470a960b7ca7f865d0d3e1b1472282232a3654bca8789fb1db61d04a944e458b4e197436285790d3e0b7c97583b5111e0d3c722552f94be226aa96c9fb1db654aca944e458f4a543c3df87bd014210343c38333109a21c41b8951b1136297c4fd8edb2a5254ac5c78bad17a239145e5552baa1e5472a94cbbf174a2ef45c384af19e954763a087ef16ca08c45a754898eea4bac1da888f081a1e1ca8e94890d3e15c416f9527aa363cd4a9254898eea4bac1da888f2a3a05f41e085a7003e103423887870cba14742958567093a13e43d386f92912088ca90d51b2a4254965e78bc12a471fbc5ea5521aa1e219c51d8a391ae2336c3a0951f113146168c28bceaa3f2efc4018bbcaa3b007c36594ff0a3a159c24e84f92a1322ec37c47758142027ca8e84370f661b2c41195090ee9547600f840729fe5432a8bd51716d5546e8368bd8a9ff1b2c41194feaa33333c5e2551797ae2d545e295158462333aa89c2611c2554465e18bcb16a62da44a7c337129d543e75f8bbf0e1e2ef2a86c0a1013e10daa85c2770441542638f834f1f05541e3928860aa0b1c2466755038cc20ed44475501866e2ffa3bac7490e3e0d3c00f849b0a8e152c330857b078213543ba8220a9ff19742d384a1093e152c276857a89eb13d4a7ec54b0935504e0be81b107994aae33e861d0b1e4954a0986faa2434aac4948429224153ee5fa8382a9f301fc29287e2a81f4ee4a0754f783be07641e754f5863a10daa79c1d901a604c2a78cbcb0cd62ecaa77c4af0b26137c4d889929c831e2472080929f3316cc7cc51fd883e47f2a76c85b0e3253ae30186010aea11a2a74c25f29cf201c3b554b5802e52d2602cc5f183a172c60285c29a070d2468154e58b4e4bac7de866299ef177c06e8cf6a9c72134423830f05d61ed419954e19d32170c2ca8ba2a9bf08ec9f0494d8b1e2532a6ec3471251536e41388aea9b321741ba54d78e321e8c78854d584921e8c3a654d38b9a534630793c286f309141bc54cf820a100aa66c7190f461df285ec167217952562639494a7531e9c9d454cb8d7a3dd28f1d1e3175148fe412923ea993124438e874aa813182ca0454c792c60bfaa62c5dd15ce0422a61cb9f201b40345cb4229903a08a2a60c4cd008952fe239922ca97b0fa422354b7a96652daa5dc4cd0f0952e636f86dd10991b5636a8886a96f078c2bc8321296b005400c8a32a96715e40f18321002d11f6172847ca2d307b48b454b18b6216bc51954af903e208494954ad864a2132a55c58d08022242a54c93b11dd529e3f78bbca94b14b4a1554a3899a133c00a8044a943006400a801700411dcea2a8f850ee6216c303514f9a820ea4333914ea93f014c283549d80fe12642eb549b8e4a1c8c02054998fde2e2a6b6c04910da35b409f549780923222a4ac7af0f05524e2b484d0a9231884a1985daa91f130c302541b8d72506aa46c81b28030cbc425430383f60c0c16d9400a6cb0d341a58a329f77164c7dd532b90164d9291ed32b24793dc6401870f1ee13ac62c98eb110c9522e3358644a91301fca43c84105ed520ea41865ea90b169c70794838cba05f4292807ea9030fa4008844506b61b6c13e940184d2500411b4aad88321d8c3888aaca3730fa44c68a5114be222c2238e1b05c64e440cc91b89f3b0fa44c68a51088e386c0f38f9ca8ff16cc2da8a22a8fb11146c0cd8106b551ee3068c82a8e722d481d52b38e064acc37c54678c461ef479750cd9112221c34c8400955b0fa419b889914be297453289691dbe342c4708383070a386c36d835d002606742a18aac87c30ebc1d58345068e0f8c1f08c029c27200c1e288c6995b22fc6564d678efa43343c04c5384861d4a2e6c5a518a62ebc2e68b71084616942e68b711ace28e4709825717f64252a2dc3d90826350422384450cde19c42fd8c0d2721384e6b38a3917f6336c51d85a518a62ebc2e68b71160a2b342c8885b1c26200419f842326c20e0c81a899b0ec62e9c46c877d0e121e745d24e1397f22eba6b3c5a5269e2eb443387871c262e9c42d8d670efa20545d4946723c71fbc5d24c539176314a842c40f074d314e2d285cd16e216ac2d4802118a62ea42c89085114e20745d388691d7628ea842c6c10d86005c41288a906262134424858f0f0e0cfc26888671f5a28ec5168ba698a7205c42d88a70fca1b0436182c98592005a608c40f23c529c641988a88b9b16942d38ba3160a2b34547885b10d228ec51c8d0b1afa336c5388ba518222ebca2d83d10b9a10341d988991aae226ca3488010d522eb444285430ce21f945d487f71016303a2e6c869147635f451c8cdb0b4a29c45d28c11175e516c1e88a41186e342c2d585a900422c14547885f10b617340c583fd034e2eb41e78885059a08442a18ba90e9a44943fb87870f6a2e9c6068b471006231c67a8a8d112e097c83e45cd90d228ec6be8a3919b616945388ba51822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46349cc9573185e1d12670ca330132026c206878710021ef4670918cab0b08541fe843911d63e6404c809b2aae383c1da8045290a0b1402185a70cba11c43c393431f4e1c1caa087db114e55cc6178a4110ce374451a55738f0e1d041119486aa83205c3f2553588720ff410a840d080e54fc9218adb20be41dc452857900321a7c3c3849f0f7a569283bc7e30fd2216c1e08662a0bf0c845f4809895b71974330885b07821faa21ccadb20ee555c1fe87432a8e417c21c5425802a37ba82fd0772aae0ff456d8743042a1adcaa38e0f20be061c03c94250fca205c21c507787fa2b6c3a19547042a1e1ca9a81e320ee006490987b703c6005400c869f081a1adcad2553587fa2b6c3a182151f321ecc909505f8b6a417c00a550383b6025c2da865ea427565ca81849a95b7484c10a83fd15b6555ca9a8438aa7b3cd48c65535842a0ff456d95570d6e509e2d3865d0cbe4854ab39534a42708541fe8adb2aae169c1909305242613e427b85db2ace383caa0843295b7101ca9f930515b655cc32e90770af24f2403e942695b7101c56d80190cc6128442d950380fa50aa982c3212126509a1fec2152a7a1d24ac293052b265684443888f07f60ff403f85472a06228c21b55a1aa7a4c143a195a10b4e55e4a724def94661a7c6f755a1aa7a1ec4ad055a79dba2a32ad0c2152a7a1d2498295932b41569651a8f35146537be44d8def1469568e47595810cb956863c3872d0e925684ac28436ab27028418c83132ac63ef4921866301320ed40be848f2b2515c600a8571248716d49214f71946628fc0108a31145e3dc451155a18d6e10b4ac2840d08e223acac095750cba198400c92b9231a164442f83b5147e28c44328a3b14722914a978d7d17f6238406e8377234e0cdc1f49383145a567e0099480ab3b219c5eb559197162d3c5e38ba92b222cdaacdca8d16ee0ce41ef9264ab332f445e588fb16a53dc62c98f70a77f2ddc9df8b40ab2f151c22f849aa6ff4dfc5a35305a60a10caacacb7b16ce0ce41d4559385ee01faac8c4af239d563e5eb8bcf171a2eac5e4958d951a12bc76e8cf4ab17000c53b5589a9122dc45b68b7716824b7459453058d6e4c12ac2c09f1f7a54fa8c4d18914755596ab2956d10ce28ec51c892112fe336c44c94071d8a2a0c5608af923722df2762c3391d8955b65ce8b7b179e2eac5e48b670672164c851c70f21462a32ab2cba116fe2f4c5d78bcd16d62f5c19c870f28b131f663e8e18997732ec54147e7807a1f9c67a8ad89b3f2e845bf8b6b167a2f5c19c8d9ea60b085498285b30b6a558c04b8430a60b197c32e81db260a3ef2aacc8610cbe197406b9580aa7b55942d3953d042a53940c295810cba1a7c1da888f02fa0f04aab840d08e255b421b888d29ea0c4c04c845d091a118c03f82f72ab21e1411187870f7e5614a8d55879006227aac2d50f11363664aa4556d885a55d400c956cab07183483955819f7a117c04d534da69a2d5aa03d40716c555feab394e4aafb529c5e3557b88ba1342a9ed53d086555de5e88803179554f635b953caad30e341b9553daaca53940ed95670b4e19742a3845f2a795596ab284072aee540c44388a32ad254fc21b5577842a5594ab49577080e1ef424f85b308c6198cabcc3bf10c155deabb840d0f0e391420388eb0cba16cc8448a36aaef101ca9f95752add55a6ab28407042a558c3318185077e55a404c55719dbe38faab4c46310c15596203953f042a5594ab88439080e54fcaba8adb2ad21982ab8c4072a7e10e4203957515b655c2abac6cb0cba55ce2d985b5013555c6975956f80320054ab6d089257155ae3f78a1495b7006400a8adb09414d5e9ab888eaad3228c4435565880e0854ab195650cb9559e0669536aacb0c4c1909555109a228c21955638b6616d404c555d893e128c00e8adaaaab13dc2a584a2aaa7333caa4552180f601f4204477589da117424f42158eea5484aab80172aa65574aaa8214aabb1c7c3a4954e842b554c3ba95212aae005c21694e5076a223c2d38fbd0cba1a7c1a7831306421034238955d2a0e08543c387bf10e155861f48b6090e35444836889b2a92297c4fd952a842b007c10a8870aabf08fc17b48718f7a21342a5849c842b21c410a555daaa65484a7283b5111e169c3ba8fbd0cba555c00b842d2ab71034aacc7871c89554e3ba95212aae005c18c83210b4e554c38f87e51f7a197435b84328bf317e4268555783c6076c7075523aa462f3aaa9d5532aab1ca4aa35553813a54842d3801f003653940c3953700f654f6a9a849caa431dd400f953d2a421c7c3a4954f002e060c0f186611f7a1494aa8c7b30935553e1a7831d2a9b0b1c110554b885a10bc00b5521aa7a1dd400f84710942101c24f807d09da54843de81e3002e10b41638d23069e552c6d2954d04421f0412a554d90b6223c1da8662aa971e1c20682df1c89548616f834f081a540c330865d03060f0442d80171a460c8421682211f5a088c3de9520aa932d2c5de8bbf151a3b7447d5543918a2d52a9ec7752a7a1eccaa1554786424bcaaa2cb55179a2ffc5eb55438eea54f427b801f0942101ca9f807b2a8610caa90c7872a41550e00d81870cc2005caa0c3130642228c426553d803e127c24d871f0e9201ec2a3953d2a7f078c0ed8660aa7b006c00b8d23030e) (ReplayFast.packedGroup 6 0x21ac51d8a41147235c44cd8c3717f61d042cb8f2101260e0c11388c90ac647f28ffd4e523fe46260ee956681b35784ae795050d3e57543c39215093a198c03d888f02c641bc1e891890f5203628c4d1891b92297c52e892112fe21b47f78b7aa3132f145bf8bd72a860cfc2079188a6e74dcca8d55e1abaa57a4af055ebaa5e164ca35cba528d62eb29b9d52510ca28e466d95df26e6226aaf4c7872a361a7ca9395e7abb24dce21195389577058455d937302b957962f3899aabc713e427b86f8abc355cca82c65d2a0a101aaefcb7d179643e45e855dd92fe0f647f752ab88262dd2948d3c30cba4a4495555dba42a12742a7865cabb3104c5be55d788262de2aeac2152ba71adc01855d184622da2ae7c6871bb1573627c84f72af1422636586cd2111561600a8186aaf31adc45d86f92ae719f46ec551996fa103cab955058cba509c948c09f1f790ff611895048763555c44287ef18290856a8c87b107fa546494885b308c60854ae694532b0a10e422e845f2af210dc3df831310c252dc1d85579885a570cabc8c4d0ada0062ae6d519042a153cae5c7bd0945572635a857aa96f0d24a5b55c78f621ef424e55b986320c4c17b5519aa321d241fe92910b66561421c845d08be08542a7868300fe56e42d9866507820ed417b88432b8d5616231845f0b661facaa38be9078219940f19584aaf310b43658018aa33085433e9518aab7386c5b05519a522118c22f83fd042a556c4fc95192aa70b143f55519aab60ff410a89f90a9e128c3e087a72aaa4a4422e845f0b6611c421c83fb2b861e1c21b840d06320c4c17b82232a322f045eb8bcf16a24f4c5e45519aa1e554ca8c555b87fa4a4422f84630b66556cabc8664ab8f521c17b8fcb107657162bd8018aab70ff4948845f08ba5554ae1846303c6556caa38be910320062ae1c42d085e006436588230af557063da87c1093910e60f18438ab7f21841a8834f20e545068a08ba4ab7b2f1ca808b4eaa8b2dac19b9544ab4b28ec6b8952aab07413c30254b7869e09429d0c85d0e52560a829c6c720a6313c453537d975a2da446d8b3aa523085433e9290a0a71b1c829505f8692417a948c21519c356946ec48a583be4a4a2e7d3a113f10ec61de83b105ed0ff621994b707fa1d0c10a88a50f62173a452c64b114a1f8a2e7d4b707fa1d0c10a854f0cce11c43c385cf19c21a0c33e868100fe38049be84fb0f421eec94885910b6a193c3f582c3147e3a9451a5291aa8e1034ade95bf03be07541cb815f2ae6435c52892911a825682adfd547086156f682e843099c316cc67055bb85de222282ec86120ce0d3404b45cfa96e0ff43a19547042a16b44308ce12b76173ca29860103be035482e804099c300742968ce0ab7738049be84ed20a556e635a86d90dae3f2c00c54b7a96e10caadbc68300fd52de35b94b6ab6b2e7c2c98bacab530d2c1a69072a96f0854ad4801d0b6652daad8cb9b2b622e82948cb7b16ce0f7c94855b3973a2dec5e78bab17922d9c2c98e990e1e0ce492d5291973a2dec59c8b6701d60ce494855b1951a2e62ad7ccdd1d5d56b65b8811b165156ae19088a6ab5308541fe87432b521d24a2986870d12169c21c843101420c641898fbd05ee19942028ae3030d56a61fe82152b4b1ecc70055a196de5224752559387b22e7aac2c57900310ff61fe8432a0bb0b0c00b872920b9497e1ef88e324be0e9aac1c0db012d0ff610a83fd0a9e205c5f4867d094155ce5be8bcb17aa2ff45a955579a822dd286bcedf1242219c5bd8b5121ae2f227e5c3211f9554f630293350cc90ff610a867d07f9422695c8019002e005484455358e0a1e14a8754b788be338221cc09f03b63ef433243fd842a153c2038dd9279200742d983fd0872199421985b3003e007445188891c8b100475e4def972e05c45e04439842a153c2518dd92aaa101c2068787087237bc3de8e44a0ef0cfca2c4def842a37642d98407003a33861fe86648cab2e7c5d6817117a910e600e83fd0b6619940f188a3114a1b2c7e5801887fb06a40ed8186842b10343c3821507fa10e467087432a8e1954248955720ee37bc2b8809b2a6941de2d38def114a1f941de88609bdf169c70783bf1b6919561fe8ce10e86551c21c8215081a1e1c32a94b703c615c483b87b7091637ba83bd4b703c610e41fe8ce10e86551c32a8215081a1e1cacb90770af20064a9ac7b1284952de1fe8ce108722b6c8fac7b32b2d1956670874308720ff48fa88a520ee1f9432a83bd1b6947d621c842f07fa33843a195470e92085420684710f0e3e644758adb147e026c0218041008a1494acb9343160647d43dd8fa7004246344fa859317fe54bc19a833701ba469c82fd3b906ed3386ab995352aae10e4670905f0ae20ff410a840d0f0e52dc24487bd1466026c34f953ca96f555c2b8869f0b4e103490a90770cc620042bc94b7078200643f58a2f284a1c143908fa7113e297c76d8db92b065282ab9c6b719c1417e670869f2a6a169c21c83fd042a10342388321085a0c64aa3919d20be41dc382885d030a149490a83cd09f24ee42ed80fd00fe0fec3de87870f825444ab98bd716ce39fc5a8557390ce28e466d889b2a2d3386a9a95570b4e10e41fe821508e23e6447594851c1e197404c8a1501360b141da92152b0a33843f287050f7a)) (q (ReplayFast.packedGroup 6 0x29045cc8b452cb730dc47d565786920ddc1e8962b2cae596620c958eacaf1064973561fa4861e1ca7c8e052bc60b7c40088190df2587c8c69651146559563d9849b0a96542635b9508aca7205ca7c56518d3e3c4ab27cbcf2a5e2e6aac0c3490a8e101c9dc8749078e357c82f8185249a0b141609580ac9b2dd45a0894f16ed58f652f8edb277d46262d391890bb5035e06b963d0c3e4954b1c95730b4e1ef4b25d2152311592676f8e70ac8f306c59f5645828e21eab21c74310c159065de8b4d15622d8ab1fcbfb2b2158f606b96392c771ef424f56398f62035a978c37706e20e4408542cf91724bc206bc2cf01ae1ecc33e8e00ac6f231c5e756359a822944affcedf2b214f569ea8d40abbf129467a55d596f6382e7058d40ab43134c302559b9eb65682ac8c2611f8d4fbe442939387b20fa45ab4e8b967639f619f8e7c9c134fbc6a04bf190ca3a9451d8bf1173d0b3e6a382ce85a743cc3b642cfabaa035c2388787059e0b4c3d9879d0f6a3a2c2d393931c11484eacc8edd2bbd3826b1592132c565644b18886d148228e44908c3719b64efcacc8e09178e2d8c211959a9c133824afb5591ac5621945208a391a2230dc5fd9591277e38245d38b352acb046c8685397895e4e5a745c0d70f66559474550e596f62f3c5a88bc91006439447d55f796f247045a75565ab2e50929cbd5ff10d53a2e3c382cf01ae1e743da95d50f66259cafb9597272e259cafb886d148230dc9df8e8b084619840b19564abef2dec5e78b5117922e745d5833f11f61c3c2c99172a72f1e1caea82cf01ae1ecc3ce87b512ce0b4c24d95970e921d0c3c395211d164e5c33085b52bed259e5bf8bd3179a2d548aa833f04c21c3c4b38926ac67484c5eb4cd39006334c6dc56318c424f0ab17c199089958b65c68b9d1756200c3878ef0aaff226caeb88032b5d55662ba84d2998b21946629126a72755fc9c954258b5a1acc32e539790ce28e466d8dc90d3e19849cb834b2ab1034e069804085a70b3c06b87490e86027c7de87b30f3a1ed4a1282d2ac572f345aa82612bdb2f5c5e98bcd10ca1c3c5208967986e259a169c09f1f7a027424d807d05a609dcaf68097030258a635c8660ac4f1f4c90955ed8442217c8e555af88262ddaa12c5a72395484e5bd84232b1d45568aa8ba0859f509406b8743242657543da87b30e921e1c167542581ae484c24c9624859f169c03a95af0fca3b04b1482cf1c1e589c2ed95ed2852104ca1256278dbe1b74b1342cf859e365415f9584ac53169c03a8ec10fca52d451995ed061e0afc2ed94b91b2a05ec70755af9002206ca318017285252d48c7918d145e56bc5fc5627a9c61f92b12c6b91c1e057c0e89623906e588641c86fea427035c3d987432b2e126c90987e30fd638142a588190592587e35c866103a21bfab0ed57114bd586e8278606ac3301fcb0bc103292101d62958074ac2b3724a5a5613a9220e6ab08c52b0d6a1972b07c65f0cc61b2c7de560d875a0e9c0e2816eac172544182560980aa0e641535607974e3a3c59a4305875a0ea418282baac0b1f7c161866102ee01fab01ccb914fd58065178865095e488451c55ff948257f661b942082af0e5c0ab508b92fe0cfc84555fb895e5082afccb71081e4dfaafbc18700f6068c24d84f909ee1beaafacb991726387c5c042cf80f205ec04c82ceabe752a411a4fadaa5e06747524ad39f0a3eb45694c3f987e219aaf8c0cb008157be1cd8ab6abdb578c2928ec10fca0afcaf755e38fc60c6c3f555e197f22dd2aeeca5d1b91573e1358220ab9b0d745b05505975a2e7c5b48d431675509e11c8220a6e7060404b50a5915e042432e506f8d66320a82ec34b2a0d04262b98fbc81af035cae78d4681af035c084885b0b4e3764250849f080e01f43f187eb1c0a50ac40c82c90d72578a7c3c3df07593bf630180cb20e53b0639482c90fc90426ab980d7021257043e0807b00fa151c24f95db0cc646248e5906f0036518c3f482cf0bb60cbca5c44fba39614940af82278d72383a0afc1770302573403f410981ae3b4427d84f9044e3b048e584070fb6176c77e86b90cbe0694066933503a2057c82e81089d83089c06b8ed109f23b0424995e10bb53b0620391ca844f035c76887a7044e200440d94631032005c8c78fa7231a2854276c2611c81089e06b8ed10f4e3b04a8c84ed09f208543c382270926176ca1391890d3e14ac85295f10e521f849b995ed04ea01fc1968322844f546423884a1080e01ec32e86630fc641bc34f81631f0e4cd43828729016e180ca82822701b2372452f8a5d126a5774a4455e18d725782620cc41232d57c63f290a5059257bc15f95ed257157be03f82cf01fa0262852c10701fe01fc89c8a3313e2429451a51898cba46243314ed1a42a1f1440a8ed0abdb00548c79429231a469c50a83d91901578632f9427249a0334ae6d139012d3b06ae68ec0aa0b1284203807d2a42198c1279397aace0dda9b9c07b0942176c08380fd01b2288c4fa89f1146a47fe2078bfe9d831adcaed40d9866e4e5a06bc7872baa035c2d385b51bb2128424f9555080e13e43d38d4700f6036434f937281b319840c381d10df5035eaf095cf2a0a036427c91ff0942101c331807b20de1e9c76080d710c1089e5908aab15d22f145bf8bd7179a2d545d0833f04c2) (ReplayFast.packedGroup 6 0x35c12a8c491b69086e06b946904353b465a68803169d086e12a80d72112448c8e58ed1069e085410d83c7058e1ad400b421b8436570403e82a701ae09548449123266e198a10dc21b21de0a9c84483810f0e546c34f84712cbe4294a9150898702086c06b8ed1069e43bc12a82a7042a11c43c395db1ee21f0416083c707a20fec844951aa14b21b451d8d712a1e597ca8e95d10e814226aa495110fde377210dc0d704aa3b4487782a7042a429469c960f02fa0d3c8448825058e0f1c205832d0646086c43050a584aa0854852533782fa102a877c0d704aa1d0c7318ed09ee3197432f854702fa01fa768c38104aa035c3c395a30d3e448c9218a35144628c435b90ef14650e061c0879d0f4e1ea47684e7f8d3e15c48d394b5257239fc8c74657a4861f8c7b88a348703095406b82a70f0e1e743d387a9242a490c32b83809bbb2f3c5df8b651bba2d3a48fc0490236247a1c0c4710701195e3928e6284e309c400b42558cae169cb1d82548eeb2f145aa894f16d5195e3d8825487fb2f345aa8b91175e4b7459e425581ae51a412a4381946a28ac50a89f507fa28c212ac5a70702127c27c84072aaa16d442d80d70f0e55e412a82df0fc6381451a8a331002594437c4255842a035c1c093370b4e128403e82a7093e1f0412a84f900f61dd420395552a1e195caf555d1aba22d4aaf5c5a7093e1f042da84710f0e28d45158a152a2a27d2abcc5a7093e13e4aaa9578a66f169c1c087a7093d404e50a8ddd84624d1a1c0c79d070128a644a91b88aaf377454543818b4e0e0427c95970b5a16d42c8885b054e11c43c38a29146a28ac517898713ba51fc01084af10d628ec5208a39066e344461b8dc1145a137c70f8f491462155c3f18801266d28a606b82a70e920e0427c85a709ea565c2d6946909aa126c03e807b042a0b7c3da87870b5a574cb14885f10b6102c80e954d2b922004b158f7d2cb10e063ce87490b6a16b42d3859110b60a9c23887870f66126cacb807b021a404caf58a35007e28fc5158a2f008228dca3f8021095e21ac19b8a3b148228e46478a2d186e37046a18a311e9228a43f181591002079c3b783e907024b9aaf5c0d70b4e565c24d854b00fa01ec2d684d5054e085432bc40b2c52217c42d83c9203a195caa686f9106e5722809d46901ad1f9e16683ce854f035c10a83490fce0a9c2a785d528a64ee4809905eaa931064aa442a78fce0a9c30f9255020e169cb1880d72b021ef424e854b11864acaac0c3492c853dc64008bf19e2628ca153c7e70b4e0a9c27c80d70ba63dc4aed8da50f0e560435b87a91da2546c35b869f17e1560610a87e70b4e035c15384f90ba63dc41a486092c62485492195db0d6a1a7c8e58da50f0e1f14ae9886119c20b7c00b821b043e546c19796590646549e4008f1299c31a7c6704f718e92360e24c905e99a7546c5f8c4192a4d0a9e3f385a70bb603fc06e93c301ae08543c38cd3054e1e9c3d492152bb6472ca128bf1146a28bc51489f5004213de08d8d6c854f169c2ed8cd301fe4f0c27b92150f8a0154aed91cb284a1a7c35a82a719c328d45178a291446008408d8fea854f0d2411d8017058e09ac19783c706d60a9a27bc5a70bb603fc08383490f0e13dc2499509277201fc1e382c5058228d451895a3144628cc34f90ee99a703fc08385a706921e1c24c93b900fe0f1c16282c1146a28c4ad1869f0d6e28cc78988030f3a288a3f3cce11ee213e424f879d0fcd2fc635a96568fcf3dc427c849f0e92035c10a958124860d243f388750c5a360a3f3c21501ae5604a1292431ee213e424f849b00f61d24299807d0e8613d423887870f6a57acae987e7146a28bc51180211462334c51947e78692509431881531b4a40a4b148bf10fcd054e1bb815306e140a65ea8bd917962eb45e88b8f19a721943878cd297e31ad436f964e8fcf0f44a129629069219743308591077608843f380a104ed1f9e11082572bda005c95182f92cb221945f88a411472344461b8cdb17f6370494087e72c3e597446387f7004e06745c48ba7181a46a4814561f97162f1c5a78ba91ef612bc42a9420abd758a4a12924306920b7cb2987eb146a28fc04d80212c3e164c34f952f0cc203741dd83769ee33dc424f87bd1ee2127c3d395eaacaf0d243929656acc32f548778bcaacbf2f04a8f8f12ac9f005caa6907f06222132af5cf71094214cc06b8da52aaa127c10a9581248611c43c394252c521f04a84964f2bd6546cb2a93d30b26543ca92965527a621945208a39199e3eb461b8cdb1b8230c4acc80290fde48c458a8bc70ff63e445278c0ea7a72e9c5a393d3175159565cc8b4527a62e6aaf5d50f152e2c345e08bbd172e2d2c5e28a15174a2efcaf5951f03f221945208f1328b230dc35680bd29d246cc67a564f8c661f1c16f9461146a28fc5118a15006a261c4ee8a3700421c1c0b888650b26333c33a8a3b148228e4521822f11de01ac4cd8c371b8226ec9879232ac53060cb1455eb978257ac5cb4f718f621d248928f70aa9b553400b561f8fc6578c400918d1e2652d27b8c0d706920854ac092430e921ecc24d807b2caa152c03e87b50e8611c4a12961f2c9e1a7c35a86b91ee2595e00b82c7079e195c4304f719ee228d2b27d4250f0e197437d859103ce595c06e964f2c565964b2ec8652a5e))) (q (q (ReplayFast.packedGroup 6 0x1d0c03f95530306117400f87b50e92199c10a84710f0e18ccabf85e304ea4124400883b096e2f64acc8edd2a2912de2a9888507a20bdc25b8e1b16c5154e5288a4b1242336c6eb959c896f145c16b844f05620af425b85530031145e5028c371a1629044368e1b16cd12de25b8bd716a223ec5e744b790da28ec5208c8f1a1623e468888852aba1c3ca8591290ed21f6428b89b9136a3274abc84b7137a4a0454285cb004a066c719557984c22d12aaece1b16c941262d9866503065574abc9049003155fe32587430f66565c06b854f0436126c2d98665035201fcaa987490cce11c43c386552afe2004ae295c1179205c45cc55c1ab82281461b8c8f148221b474c8b9cab8b2eac7b58b5cab83568c81c8b8d02e22e02ad1cbcf02e22e6aabfc0d70a9e086c2d98665035201fc0c1845d0cce08543c3955d2af2006415e832305ee095c1e8888514a23b6c490886d179258dc5eb55798b0e5722aaec843065a57127b8d05f06920bb47b85551969a2f3420c9380aa4f1c1c6dc5523881e2df22bdc823115a20fc2bd551d8e1e1db2a8acbcb1c962f42a89c2bd2b8952de3d895caa72f0bbc3f5421b8436035c2a787b10f7a19f425144ab96da2d0cac88b8888c758fc51c421b81ae1a0406b854f0d0601fc36b86d9272e518432584630cce11c43c3832d109a200410d84ab0d6e1acc34f86552a36225c52e8d0b076112ae32580d70a9e086c25187c1272e518436c86d70d0601fc196884d10420c6c23186b70d66193410a84710f0e4af41e583f50955086e06b854f0d0601fc9cb9461065a1b6436b884d0f6a122c410880108c61adc359869f0f0e086cb15464b8cfa035a231d39708c6035c32595e328c14e5e06b854f0cfa5544250421fa72e008206bc0d70b66117c10f865ca8f3187c999546582162adaa30c6b50d7200629d7d499170d46265c58b4f17522d945cd91c9166d21c61dc94b705ed087e10f88c3110e035c10f887108be16cc35c87bd0f624624aae8662a313187c8c45357968e23ec5d3487181ae1ae435a8019043e117c10a84632bc621c299bc7ef171d12ae255906d2a2112aea8783352a225524a8e965527a612ac4fb48718b660b3c3d287bf0f621a7c23184710f0e21841a4951b083221c210fc0d708be16cc10f865ca2c3181c8b085fea66751e437d508985ee521c84451618c2a04aa844c8430dfd087e06b845f0b66007410f90890cc6472c9ab50ef979e58b45e450898d6e4222846d0a511061fbc84650a5881e2dd2844c0d7043e117c23180752bd21244245845f0f0e1e743da94250d3e589c4b34f8baafe225a10fc21f01ae118c22f85b30cc63e2c447507f96b608c45a24cd399a62e2a10fc6b7043d41161f48ed8a027046c5774f8b877221827b8d3b9078d39fe00c827506453386a03880307d22f2a669cb9b178e2ea432bc5931c3d13ee5b082a7a75e2da212ac56b0af2213210fc0d708be16cc33191cb043e1a7c06b845f08c601d43c38cd2843f05f42d98749091e01fc35a8019057a0cb417b83b92c85086e7898897179e2e345e48bab14be1c3c76d8db880eb16cc8e580752bc6006206bc21b04aa13ec10d8e6101ad087645b8fe281af087406b82a704aa086c10f91230cc605f483095c6843f087410d825501ae0854447821f2b463dc41a79464843f448c92191cb043e1b2c32b834f2666005a32bca31146e1ec4ab5421fa2461a7c32b834f078e087c4304c41a75e2d8232bc7a50f7e490c3c38a311466288ca8989f4843b086c12a821d09f719742a395c6843b085406b84fb0cae086c12a80d70f621ef490a849f0cc60eec3f48817106e389410e4bf187861faa32bc21501ae401410d888f043a0ede45b8381902e22a210ec21b0f62035c3de921524861efc153809b01320954aed91cb1cfd086e10a80d7043641fc27d869f04aa1e1c32b821d2b82151c9218663146a0eec3f48801102e2fc210ec657042a035c10d907f09f608741c08255054e1e1c1db44fb85be19643f343b787a20edc27d9243146a28ac80989f489f7217432c8f8a876f11c4852840719c2429432c869f076e0f3c16587df188213ec2b84657a0fe1a7c10d80d7042a1e1c80286572b82151c9218a3510ce28e466d8dc90d6e28ca802c34f2009195e10e907f0436035c153821508e21e1c32b870510ba0f1c1e490450fc20614a308a351456545450a46578702087483f821b01ae0a9c10a878708e2195c670d0891881195e34f84710cae19641e48351188108763da87490e8641fc10d838104aa035c10a8787043a1ecc670834f059a40741104ce180ea43bc34f86570a8e1964acb83c907960d44162807f0d66585c67050ef8d3e205c36686c721123b040108a35144627d451784af10ca290451c8c371b8250844298e1e843b1d0c83f821b04aa035c10a8787043a429432c87e70d3e36d41dbc351076e28d451995270fc9429633183bb0fd5087612a874300ea035c40b86cd21121f947608099043a36d23f3c34f0fcd42263668351030a45842b8507f84aa19742a395c121120a9c10d80d704aa520c162865f030619742958381042a11c43c3907f078e36b4a5b90a4a0ff23ac62482f518821ca483c907f002d310651a8a2b142a288c4fa886d04623102844c0d704360954a4182c50e861f943a49089214b20ec17b50898436) (ReplayFast.packedGroup 6 0x10344008cdea1df200489c50eba07a520a873ca41186e2712824c85f079d282640d8a08a047551c811503d8cfe56da169c7870f6a035c1694ce1a7b60932169c8651472336c1694cd380de181a27bc0192526439a1e2c52b10321f8a169c71b0ea6296c4bd87e481c70b4c3d987b501c61e1c359962a85a7038c34f87b30f6a035c3c38ce119a60f1434f903d05a62d345c48ba70b4e19f4b1884f70bbd40f61aa869f0d6a1ae41698b1115b22f2c5c48bc717322e9c8758fa70b2628ec51c82f91862323c6858cdb1b822bcc44b889b226e07249958905207a04cc8248e81110a066c05c80eea07b2e9c2c9960699a73384071869f0f661ed43c38cd3078b2f245c68bcf1756200c1e2903899a7035c3c3869f19a60b4c5a68b89174e169c33e85d70bbe188427bc0dd09ee2cd2814c67d0bad0b4e4328a41147230dc66d8dc1112e226c6d38803162a2a7c5c58ba9169e47c42578feb05a6387a669d0ef10ca28ec51c8c8f1a16336c6e09029112e226c6698bcb17122e645b18ba7061a20242c9913715e6072481e90498cea381281ece81110a03b41f790fea053336c6e088971006334a670c6b301c50b4e0e488530b3e0b4a653c3490b4e006c0c288eb01fe3384342825b8496417a071c0e30b4e1ecc3da80d70f0e19f467d88eb0cba175c2ef86210c1203748e3902904b62c845748bcd17a62d545c88baf167a1c3c257804910d629045218d11186e35ac27384e50ed253a409f85590a7204646535029a89a1d4c1258243249a148451a425b86921ed43c3886110da1c7438f8a41144628c4b2d89f4841b089419d825b04193c36293809a9d6b149c00c4e099fce538a670c6650a924ee4476cd5f079a0c6416843fb97922e745a88b8d16ce2ce419b82611995038e07188eb0f661ed43c38ce107f60d24b1580d711da513443087530b66090c51a48ed8f0e1ed43d988ec9c0b1fdc87f48ed88323c8c4768bcb17122f1c5cc8ba721d6164c6aa8a3b147229143e98c8f19b630c447086ad15e6226440585fb21fd23b68948b8b17522d3c2578eaf17fe290442a95fc87f71e1c7048e0515462b8458c8bc9173a2e345ea8bcf2b1e2eac2c9841d08360fec2578a5122da35544764e098f0e58aa702c78710da28e466d892108322264a038dab151a2c4456c8a9b23722f2a6d5cb1515ba2a7c8dc8bd099c3038c2d6865f03061ecca12806f11d64582375ca450af723842fd451797962d4c5ea950116d113e617a840a81c719fc341807f05ae199c3d987b50f0e13e45538ae5163a2e7c5e58bd116a62f545ec8b8f0e1e200cb3088671476290451c9029191e30dc66d85e319ea53a490c8a8d095212b483e841d1192457c4f780e31da913e63c380d70f6a1ecc33f868300fe199c28b84f927720d2412583770ea6037438e871f0af61034ac78867147628e46478cdb2b623a045d78ba7151a2ea22bdcd5f030a58acb2c80211d6a28fa27cc6672b8a0fec528955d110a297c27c962a87f724841fd886d179212bc5c645178f6619fc341807f0b5a145c9dc8349049621841bb871d0e3e57c4303806f1b56011228bc78701ae1ed43d9867f0d0601fc33386eb094a01bc1fd8a5114be2214aae8517081a15ea28bc743094a0fec528888507a2557452f85ad0cca06141e3885d069e1d4c02282750a2e0bc4264821b0646200427c8f0d179913e620c84f88e8716b4332818505820af402284c904350fee76d892110da0fec5eb46eb8b5a19fc341807f0f6a035c2ff86070dd61ba430a874303be3f2c21b47438e8621743a9904f14b61d2617a83ca8e87413c95e464b8e3a1c7c020457b89f2386c5b544f999c222621fdcbc919ea2f3a10dc5b30032060c33240d7801e035c10d854f0cfa1e9c251421b8f3a003a10acb9902e22e9a0a2c3fb1ccd003e06b86810c96035c2a794b70c96003c06b854f094216cc00e84a309f25554203821b0cca1a0c0a28215030e074445d8700842b085406b854f0c96003c25085b30436495c0a284070cca060c2bd88bb00321a3641288ac828b035c2a7864b001e12842d9821b0d06101c332801d094613e4aaa93c924ae199c2388145030e54f40e887011c0a1e1c99a9524828b192c06b854f001e128c3e081452792101c341807f2aa6199c23887872a365494aa4965502e24f4a25bc3e916cd051606b854f0c96003c9e484070942086c341807f2aa6128c27c9257042a11c430285b30cca413c00f87870f82546c13a95252a92412441b894d028a3dc4a8895a510d9003e06b854f0c9652dc32580d71c1212dcb1c8749003e117c4fc801d0d1a16cc10d8665030e0274007903d2b76301a007c7490e860b542a78ebd1c8a521c007543f88464b020abc05702ad44a6432880319bd382625b963908ba117c325821b01ae199c894943f08e21e1c32a959b173a2dec7048baaaaff2d1c5d38ba92a2b0984a855335ab361952894c4b72c72117c2d9821b0cca035c325848b08ba199c2388787266a2fa440091290caa566ca89d5d517ad4cd6332866708e244a432a959b2c6544a60d493350c0d20eead18ba887fb45541fe4553a7720d2497844b7843608543d880310e92192c10d80d70a9e1eccacb849b0b66117433281a9030601fcac084b707f6222441f88372a26521a25bc64b01ae153c3d995970436126c2d986650352)) (q (ReplayFast.packedGroup 6 0x3c4c3b48899220b15840e6890088572d3c5b28867148230dc51d8d71177e543c3fd8bc7153e2b7458a8ddd2b7a0fc460d842b101a4412975d4a710da290461b950f10061fbc280cc1b169505362d38cfb0b1e187433e933303a2068c06b81f70a0205342ec52958c12175a921c7f51819484e5bb880316f147fe07f9352a3832fe45b750d7867e3b1473881c301822fd27fbc09f0d723efa508ca1114c13f96aff8a5e81c749e40714f538e221da25edc5a717b513ce30384f30c012f966be8be4958724841ef91bc8c9b12bc7a98ff681c7038c007864d0e362b0c7f287530496090ca15852d26ca4f5c5194fe597b22dfc38d800f16d60ce41ef875317ae2dac3c382231fc92b0e326871b01c6003c56187530496090ca15852d2382435c51a51c1801e2b0c326871b0ea6092c07182430f6a50ac29691ff2426470486b89f4a42751fc7a28a22a2c3169c0839160a40305ec32f51ff93e2435e2da8f449587038c32687b50f0e2b0c86b8bd4907f235c4e0883ea1af2d9c5bd833907be1c6c21190d723792f965f28c68a37b260452f83a7237a2262561c0e30c9a1ed40078787158538260e58e08a1f30f7c19c83a6a1cb3d2c799c713240d39fe12f9200958721b451c8cdb158639fc5bb4ac38e362b0c5fc4e7f81b221b451d8d7d2c0628e45fd8a41186e1c6c5608af916822d5c1308bff070e10a473f8ac390022b0a786c133024139fe789876b24321dbc83e8711119202e45f2835e9c1307040a0483f89ca139c29c857e8c9b038c3da864d107e2dfa450c1ed181d20fe5e68b5517ae1d2619f91fe8c9b038c3da87870c9a484a328c5a70cfa58c2326c0e30f6a1e1c8728865148228e44908c3719b64efc3288749178e0cfc21192651472336c19f8bfb147625fc21191af07c619323a4c8fb2bed19465a690f9169d19365888ad915362f1c3fa833f26c22fe49958e328ae310645eb44fda8a6383a1dac71f0e3a216c38287b30f6a1e1c1da840d0a3a1b2c27e451d885e10b400a93da89fb026c0c288eb0cca199c28b806f09fa14745e48b5116ce513470d451d90d63dac5208b63167e2d7461b856717fd13f6581811109fa3ccc5b344fd90d63dac51c8b63167e2fec1308388876b1ecc3da878700621b2c366871d10ba0ed40c292bd0792102c03d81b50a62490a1dac71f0e3a026410f42558c9a1ecc3da80e301ae1e1c3a9825504860ed4216842f09fa15c447544fd9e1a087a1dac0d70ea60954121824b0692193407183b527721d2441f855109fa19441e744fda7721474121818503060eec27e474981c61d241e782d11c12558c2a286628e9306140c183bb1e1a13f63d987b50f0e09d410f882501320c8c29088432529087e00c8fa7231a463c9498a31145e01143878b03043d0ed61a48651078d095606b87530c9a1ed40718a5b04aa093427e88bb0769159e19b8b592bf62cfa1dac24d0036296c3a4842d076a4f6c19992eb1046159c4264749869e0b4c1e744fd869e035ca4383cd107e05f4430807f0cb6154212ac7b514b6088c3d980e30f0e0bc417a82410eee09d478693db0e9200c412a81dd11420c8c73f91a725723f0c1f484fca7b71034216842f27b53c367869574a7b73e9c8c693db231d095652d87770f0e1d2401881dd0d3e09543638fe311523e9c8c6801929422004b00544d84c2294476f9382a8271b2c9fc464d81c622ec3264d4b971e12bc5d6465185a2558c430464d81ae1d4c3da80e32826352c12582430ca24ee42a68e090c9a10b4217833321ce208c426464d8c9a038a6a5d03d0f6a296c07182f105ea09046a5944d0eee10b4217918ca827035c3a987b501c61e1ca09824b048619449dc854d0a9238244328a41186e1934216842f066621344008c4f1046570c7d38015146254544fa464d869219341e74651869223b43288860a827504c0715487869e0f341e3817d085a552c03f833310461604426544d8e9219363268030a8271ed452d86b7207a0bc417a877700621034216842f1a96463c7d393dbaa02469a2e7c5cf110d4f5e2da886081c751a407153c984c223ec19b8c391ef51dde1a887769cff09341788a5b0e92060c73f5347aa8e078c87353359242246a8b0d4530bbd19262d9865f0cba05f4290807e89fb4d1c51543fb830a23ac95e903c85a705f427c41578dfe13f437e40e381ae1ed407181570e360f1450494b507f61c6c1e28a09296a060c16987e722c10b4e206954482af038c38d8a09078a1ed406b815705a6439c0c181e30fce4cd41a48d5f257a192299ac1e322c31d4c3a4ca5b0e920932324c3f7277253e429288390aa21924430415781c61c6c50483c50f661ed406b878705a6439c0ab83fb86921d4c121933482af1c6c1e28a0921ce1d4c0c1871b0446296c60387eb22c21494126807f27920d3c3f39413290a53dc0ea815707f54f2652d9161049a01fc1a781b50799458617a8241079a0d4451a50e7802a4632169c0e30e361ecc3da80d70f0e0b4c3a9824b04860d248b090e7266b36d42d985b5012d439e38d8a0906920f147d38019002a52844ee89f5145e00d425788651476290451c8c8f1a22336c6e08d691b6a16442d393d721ce28fc400880f247a1f8ca7c88d7207a196c1fb89c114de139c024938503ea04040db51618b5a3d82894c5931e910b4e16980e299bf) (q (ReplayFast.packedGroup 6 0x277451b8a6d147d54de1a4838b2772194c03f903d02fa3e641e682cd0632540c21b4653858a091417b402da4f200b40718bc117aa194c83d548581d204f286cc33712693e8e9ec8a350e4e3e8a329c65321b134960c2835107f634941e786c9059600529ecc72920f14366071802d21b14f5e1a883faa1b32d445e08b6704622f5425b90d8a77f29448dc934788360d9286ccb1915c22a8c2b88f091fcb25a48dc465381c6035c3e290290ca52b6e40684b50ed1194e01680e317822f243e28b5115b6194c86c8b7a8ca7163c24093b90716194c35c86b521ce4d1c16587290e4e1ddc51a4adb95b6162c2404adb97aa2e7434f865316f62b6c33a86731fca0f6420987c716322b845518d571132203c8c689732b2146364bf87fb11e630344ac8bef038e0eac9ec83a895b758d45bd4653a7720e2c1a4865311d63e6456d8a350a561ca41668a09079a060c8c64653a07a0b146038777079a28d432982dea65b514ca42442b8586557a016c02d252105368b0807e805b038c3e2842b005a1a7c0a6518f815202ac22545d99c1e3e648ff935302be54da0a6c5a70c3a19f467d9399266658447cc88370346074406b814d03ee3b042ec80f9008927ae00a918e934f03341bb44b9861e1fa2016c02d25210e2e9dc834907920f1c0be93d6805b49e401642159132203c5f788f7181a256c195932c805b0e2c071842b0f8a1e1c0168b4d17960854432448181ae37ba10aca3919b628ec6858b9915362c443e384db0f0e18cc6aa87fb042a178c20c88991aae12e404486af090227aa25cc811143e12063fc8c0c842b28ec68587fb1732355452288e11472336c5208d3d191e2a6c56c8b11174e1aac3568593042a3034a80892d134e0c9c20d844b113207bc185828f027204dca9784b91d6108565cc84810ce60852016c38b005a2d4c5a28af1157229ec3c3863314db219c51c8cdb148230dc5278a4511c228ec3fc8d0b1aaa1fec9e588f3181a355c4b18bef065607042254a298e4e29b2016c78710ca038c3e2858f071610ac3c38a411a7a30dc007802d1bde55d4514958f2b024efaac7c25f101e024aac0c40d2bb20d249dc83c7200a0f24162824f249a0dda9dfc707148230dcaa28a3b1ae2331c52288e1191e1a7c37593bf175a1aac5cf8bad289a1ab49948c0ea89b2e7c24085430ca928a63c3944d145155d605580a70f0e5456130828ea89b28e466d8787148230dc52787fb0c664f2c6ab87870e0e290461b954514722fec319944ca7af0b1403f4def8a4a19fc2a84a2994761fe451c8cdb148230dc5278d710ff6331c3838a291472336c6ab8b01148230dcaa28def17261ab45f78c0d014b29144708a3b1a160fb405288849bdf1a7c9df4a298e0e290461b9514805b1e1c3838a41186e551451d8d71198e34f43e38def14522da40168b9e94531e1c3838a41186e55149eb8a28aa8b00f401d876ca7af28e466d86330ff64f2c6ab8707148230dc5278bfb28994f2e3838a3b1ae21fe451c8cdb148230dc5278cc71a16323c44a81cd01261da401d856115ed37be9208af495ef54044804a299472336c3c38a41186e293c51d8d71198e248438384db16b62b2483f8b010ff21d0451493d68717038c3e28bbd169649e41c549c5ab222dd2343c729069e40141e28a09079a076c00b438b8f0e219451c8cdb17861e1c51d8a41147230dc5fd868710de1c4c38888530c660e2c57b856513890e2e42a81cd039622643b1838a95ef2e5c56a8b0d152e136c4808f4b11e237bc4d088cd1262019403484852a5e038457b46878c661e1c26d8a97161a2b545cb86871132203c6ab8a4511c228ec9e58def22af0ca48ab53cb8d3e2e949dfc6112a8937be6858c8f172e2b545868a972a0219cc2a08dee8d0f290461b8a3b191e22540e692190ed61da412f856120fa24044cf915f236612cc4cd80bd1d021a1ca97497587e225d24e2c561138910ae3c3842b0fa54a46763891aa053169c30e9028930b0bb44c243659aaa0d92215d3cb178e038c5df842b2a1e1f1493c878710ca28ec51c8cdb17a22d3c3c393bf0d3e169c30e867d2521551651c8bfb148230dc130876d071254f625281110c09545644a8c1aaa031ab45f78c0d264f19d49938884a77f2e6c5208c37149e28e45fd87fb1a162b7458a86331aaa4efc6ab944d84c21db41c485eb039624029dfcb9b153e2b7458a88950ed24efc95684810ce6568a9e5c0e3289a2ef43f7927917954a4694885d68d0f19cc242442b81c6543c3c3842b11024f2c58a8add153e2efc5e38b65169e08c443380d7147635f43438b9b005b08c44338a3b1ae21d0423c8541148230dc69e92ef148a238451c8cdb1afa00b44069515083a5402a8ac8f714261ffc03290c5067a4be2a80c5fb0ffe284c50c88f711e600cc1f38446805b08c44338a3b1ae21d0423c8a41186e34f49778867148230dc90c87690ed628e466d8a3b1e2622642b081cd20fa43cc8af802ca797038c2158787289a219c51d8d7d2c8251a45bb46878d0e4d4c44780dd279553de0e89487834607daa3fc58f0c221be2a26c78710da28e466d8e4aa5d71fcc95d44eda5761f62215c0e308562f2c5e18b532aee13b2215c0e30f0e4bac21553db8cfa4e629ebc8671472336c5208c371e261da444c907d08a2267c24153bf90ce28e466d8a41186e) (ReplayFast.packedGroup 6 0x26fc0258a84830318cc3f78b1515ba2a7c5e38a6d1735008632d869f01c6060415f80211446169ca2990ef09f9288e32d80e300422dd45e1818101ae1a7c3c38b9710ca28ec51c8d0b14462d8419c83df11c649cc3338b33054a01fc0fa93330c2a2e942c989290e0a2b0a511c0210cb6060434f8a22a1df1974292807f02ee05ec5838a14944700b407182bf01ae0a9481e807f142e082450a4a178f8208ec1a58b0703e205dc999865f0b5a288a010c18101ae196c3e3869f005a1f0413d8787163e00845538ae517962e3c5cf8b7d0e0e33344328a3905ce43bc1aa83390456285c494910f0a86284c3ff517990ae166498081fb03fa024c44a880f075e0e9c478819122f143be5cf8b8f17961c1c66682e7163a2a9c3e38633054a567403f85430316440a58fc5a728a613f432e8525249a4d4a010c78710ca196c0c0802d04f6008415f80d70d3e0a9481e807f0412062c51c8cdb148230dc51d869f0f0e18cc58f90ef0e522c1c0bb865f0b5a480419c8ac388462b0a900cd0b191e2d8c5ad8af514fe2af45ae87f9149e1aac3fd9500a1df1e1ca134b1f9472336c5208c370c662dbc5418ac115f22ddc4f887fb0ff2293c5838e33279606e46ab88f68043060432d802100592c1e39483c5134f269c00b4af784462c1a15fc01f0e4e5292010c35501ae1a7c3e0827b0f0e0a9481e807f1f320afc01082098b6a4802010c69f207a3e6406b82a500fe1f043c3820900422bdc41b88390df21bfc0fa863095ef1ca41e2834b04761f0476081f12666288e3188101163d008651c8cdb148230dc51d8d0b191e28fc5118035145e27744c3802108fe1c1c3fc8a4f0d56333c17395008413062c81e8f991472336c51d897f0f8e16b4a1296110cbe506c0b1841307b21fec5fc87f907560ea4400830704120aec760895913ba261c47949a790363b0215fc18b1472336c5208c371476342c647869f0c662db45b78a8315822be45bb847f0e0e1fe45278ccf05ce4f2c4798d57127a540411a8b7103f216b490089f08303196c34f80e3005a06045e18b75161a2a5c16b87c70f0e0a545cb8865147628e46858cdb057e2d8447189750ce64e2a15fcb75057e3e6414d8bf921de285215fc6672aad060632d869f01c6060414ac5a700fa19f467d8f992c4a559ca1a41818cb61a7c01689a703020b5c3e387c104f61e1c5538ae517962e3c5cf8b7d0e0e33344328a3919b60a5450b8b690a860ce411587ff1252443c509429596fa3e6414d8bf921de28da0c0c9a70cb600b457b833100f21a7caaf85b50cbe58440c0958528c60afc20282f7052a54daaafc69f1f320cc43c3863304f610141619427aabe288a161c23905860bda57bc78710ca28e466d8a41186e1a7c7cc87870c660a6c57b872905860d2c89c94271002095c44c80932b5d0a6e12283310b6a197cb0880cd03020054a3182bf0fca536414d953788660c8a57bc27b144628fc01a89dd130e29b24d3c2d70cb61f1c01687c104f61e1c33389a7142e3c8c57b4a17954e2b945e58b8f173e2da4383847f199a2194752822b147629042cc8597119a443c6478d11142e23942e587ff01d654da57bc66727dd269e3c38f230c661e1c016827b0f82196c16b83552b3a091419888df134e0bdc39382bf078a2bdc00c559d954e2b9458e8bcb171e2e7c5be870708fe333443281711d4a28ec520885712fe30dc98081fb03fa024c44a8565101e0ebc0e38900934f091419882d70d3e18cc46f82f705860afc50185b5134e1994295801515ef06e4acd8af710c9566e6a08b7695ef2bdc7b5cd4116dd2bde7b58a41186e1c1caa28a3919b6293c51d8d71198e344464787f908fe4a0457b93cb1aad3dae6a08b6c934f0d344d34a039a8227c232dc0e3140600b434f80d70f0e2194150865b16c1337e29282de8cb728e466d8a3b1a162f0ca0782a50cb640f403f88eb290605f466f8a148cb7503c162865b1c36199c475865f2c2228540c18f6a85431a7c1504a2b836601fa501c02d1406169c2dc869f281e1f043c386330cfa33ecb0888eb2906060c16b86531ed6288c01a8987145628bc4ee8a371e4656063838e1b0ff2219c8c88a41014a30dc44a81cd08361da46dc85611201196e42f885b0fca1fac400865b11324fae20683ce87f70d441fd93eb0029503e393852d078a282410d4def8692503c03f4a0381ae1a7c01687c10f0e0a946f78865140640f403f8f9911d6520c0be8a2319bf216c66f4a0397322e244328a3919b62f2c23f82c50662301c50188eb144625ec89c4a03858a301c4328a3b191e199c2e18853140537be06b82a50d3e00b43e087870e0e0a846f7903d00fe3e64475948302fa216c2c885ad10ca28ec5208a391ae2323c6858c3719b6331caa28cdf13ba28dc51f80210ff61fe45278c312a01337e16687e719be1f926f7c7070d3e09ec31982c50662301c6f788eb2abe1ca411c834f22720884400957584ae39027b5c7291412005a6f7c2c5180e199c7b58dee8c9f216c32795529bdf0b5c13d8aa715ca2c745c78b9f16d2333423f8def10ca08ac75283d11476290442b910f1afa34447ed927311ca38cca9bc04b0a7a13a27b5ca031ed62d6a501ca031bdf0bdc3bb82230472333451742a181ae0a84152c58d1bdd0a86a9b82a1054a4eea329c3f50662194aaafc035130e))))) (q (q (q (ReplayFast.packedGroup 6 0x40a45d78b7f179a2ba45558b210c662e848aa85ba8b83038c3e28021052a2f340078bd7178a550c51d8bd920521ad435c94b50d662ebc5e287070f0e2e84836814d0b824ee432c45c1978a1fe46be8c8f16aa2ba45558b2116d6545c7b385c1246919661a4814d05960f346f7865914451a1e31293c28b771c1c4cd8345068e1fe433a8e33136a16ec60487ef261d176688794dd18110a5693c82948b7711e42dd899b068e0d1460442c3ab222d5214ac02101c62f145eb8bcd17b23bbc528829507a21fbc5e986872a420b0c20288850b4e199c7cc865d01ae4d942ec935323fe20043ef87db06de28ccaba82208d0f1a1c5ec87ef17a63e644758a33059a1ca46248b070fca060c41b8839079e075437f468797b20f44231c66711090a560108bd901c61a1c83682c301ae0a5458f42c381c600845e28bd91dde29445bf87fb0ff20f644c08bcd0e0e2f5c5748aab16421e1c3198ba11aaa38cc47788cb1276118c3e28b9104f611fc6668865147628e46478e75058608d273ac009068a07f4b0644638f822d5423195428d0f038c0108eef14a239d45ec906d11d63e6451982cd0d0d39d65ec86672a36350473a8b7e9ddf008499a8bd69ceb40f473a82c5281e206440d8777296a28cc0c18e93869e0f3273ac2c5281e44e43bb8a329c931d046368f089b330c641e44d25a972175a602c33912512b0e32e8e930cc129b67cb8388949b0af41e34a3592e60e0a511c81b212517ce6b88d7d2226266a27ec01b021512064a892ba88071634426436586b254ba010d279004108261e9844483032dc419c8b5c8043038c01081812a4900b60cc82fe804300b43e08181171a2f24071820906ca2eac257878700422f043838e6f16322a8c2018a5f13a63b6c6c791f1187a17ca201c57111350d9633e9425242a19f42d39294853702b40538b05095e139a104c7c70042038c01687c10f0e18cc0c08aa315c22c645e48bc1171a2f545ce87071cde08245b395dd08fe1c1c6b88d0b18be1fe43fd8975045638cc47789b5221e146c4cd833d119a12a4481420997aa2e741b295dd173a1c1c3e08b8d1a16372452f89d30cae2eac359829b04110d965ea87c1171a0d944e88a5d112e226c400840d1f46195c6928baa86cb194c3c387c1171a1c1c7378d711a16317c3fc82e706ca297c4e9865717561acc511436596322b8455188971136203c1b243e1811e0664a6342c392ea08ac719910f12520a861ac85c6842b19d490e418180424a420a6c58d09010086071802117822f5483d802101c62f045e487070d3e00b40c085a7029a0854150945309fa3e6432e852500fe05dc0bd8b0714690a86071869f052908565b38bd516322b84551869f0f824cb419880d7281e08541e882f5066e15c48dc957112d23b7c49a85e706ba4e0c5d580dd04ae100cb04414d8302169c34f802d0f82038c15094531f321974aed852502990a86016869f03020a8407182948543194c996418180422f540718bc1179200b43e08b8d0f0e2e7415082c316ce1fec5518ae116322dec19c8707030229444fd89c7126a1fe462f85990b2e08ac46688ef0cea03b47bf418196f60ce41ef847f0e0e221433981810e8227dc500892912de16f41b04181963225d45518e3312a2232c19c83df08fe1f1c3838ae10c66060411589c3221e24d44c08305038e450c0b742c3804200b4150869f0586082615f80d7207a0822161c02105422f5416b835516f600b43e08b8d01c62f045ce847f17921c1c58c8ae115461a7c13d87870c660a6c5288a4b13f6271c76d8cbd0ff2317c16185c3126a19d41a295f285874c042cb81fb03fa024c44a856507c2071c8bc429b85ae0d545bd87c1171a2e7423f8b19154609ec3c38eef1f320a6c6aa8a350ff223cc0fc9139127a200411a8d9917f10a860108b9d17aa1a7c15082c31447503c06b82a5207a01fca4188eb02fa216c51a87e7059a2c1c0ea96230fc90b0ea078b67005a1f045c680e3178211fc5e4870716322b84551878705ae0cc410a82c31c3629444fd89c70ff2301250bc5cb0b8603b473a42c3a81e199c4758c49146a44e458388371072060c37f81d525790a86150802c842b0b143bb82c314690826152807f142e082451a418188fe1c1c4ba822b1c66443c4da8929067a302425488f50aba146a010c0e3005a1f043c386330042543c0c08b0d177a547c5c38bbf1786219451d8a41147223e461b8cdb118e33d454683090ac241f42548953136e392421187f72575060601080e32a1e00b43e087870c66060458e8bcb17a22e3cabb88651476290451c88f9186e336c4638cf5151a0c242b0907d0952254c4db8e4908464baa0c0c181004200b448d800f0c6608543f787c10ff6288a10ac7ef0ff60852511cbc717162d943c38a22842b09ec328867d26a6037410a4a23953e2b7458a8a3b1a1616e4ac04215948a23845218d6b1472336c58a8add153e2f1c20c8b370ff2355c10a81cb25b1060601080e3005a1f043c3863303022c3456a8bbd2a3e2e1c5df8865148228e461b8cdb118e33d481c8a8d061244120c0c02101c6543c01687c104f61e1c48d8a411472060461b8cdb154e2b9458e8bcb17a22e3c5cf88c719ea2a34666847f0fe21fcc18481fb255a41f48af8fac8cb71fbc3fc8883162a2a7c5c58b9b08fe19d45268c0d11ce) (ReplayFast.packedGroup 6 0x205c3f282c526590f1638d83c48063008435b92790042305401841a383a2068cac24e8d83a2559a60ac1510f6a003c0108787228613cc4fc8c1517962df45e88b5310ca3a345d64c15804205448a18c149d1b1c3c0ab4c15801e27e4279840d0f661ed43c388651476290451c8d0b186e2fec255937f1f46199c442959b182a3a3481c4fa3914e20e441286ff03aa10c2707c5490cc92b3e5b79579212927e640b86c69077383c9a981db2acd1b1e38d95470fca41ac3a94151804205440a2883a82a30544010883b116613cc5d58b7b17922f0438389f90d8e48fc7e146c7916638945ce85931d221b1a4fcc151004220ec5e086b7004222cc20684f31c4a1e1c5638d390cce27e46dd8bc90e0e2eac5ce859316f60cfc4cd8a0513a225cc58c8ae1154656cc6559316958f22cc8bc483b804222ec35b815117aa2f043e2d17920f51b1e3c388ad100236e43b58b8d04c21f045a8465587b214764bf91b482af28e45fd8a41186e28ec130833f158d05467d1950f00421e1c0a8914309e614747ff90891076195454b8b0d15aa2ef45cb8ba517862194a2c8a3b148228e46858c371aaa4a443e08157169640f413082d70eda1fd425994308cab20ec01081510d6e450c28e90891ffe13cc7d1950f0f0e1b1c3e281570cce40f416b88651476290451c8a45191e30dc5fd88e10fde2a9c5728b1d17962e7c5d68b53289a195460d8479100222b4567840d24664ca447746c7907600840a891430a3a42247ff84f30f0e18cc3e08865249a29046888f290fde2a9c5cf86c7171d3ca6588829b15f920ee0108151228614748448fff09e63e8ca8788930f0e2efc5e38b1515ba2a7c5cd8ba910ca2f442c98a3b148228e46858c371b821fe46558f291716055c33387fb107611e46aa943128b13ca62c984af2a4e11fc3b6830b10263eb43fd8f28a11336ec4fc8da49fff14748a181510042169c35b867d19f64f6cb18865d030605f43e281f70dfe20e42a288ad277201fc1e082452111377608f91b29237485432e465b802e006450a451d8042450c27981511f461e1c28e87c110da28ec32d81570cce47fc910465b828a008228ec51d0042450c2798fa32a1e1e1c31987c504f6196c98988651236290451c8c372521246e99b924d0fde2a9c58e8b9f0d8f2eb4a26847f0b261fcc7d686588cb7543c5df8bc716ca2c5454f8b9b17162ea44328ccd08fe164c2578a3b148208cc41d8fad191e344491e865b0cb1051669c814513f1147601086b70f0e246c3e0886d148230dc01091430d8e38940a88fa32a1e14744008ddd1ffe14045de491b8042450c3638e250b4e3e8ca8787870d6e19f432e9215211a487448d508d97a22d941f4908ca43b4a5490e8bc2a52b28ec68585a70fde2d8470d83e90cce035c846c33719ed2b2e8468b868a3b37744368a3917f6290461b8a3b2a1e14747ff8bbd16962e945b0833715953ffe4368a3917f6290461b8fff147547fe4368a3917f6290461b8a3b1a1647fc7ffc7ef17962da45d68b53066e2b3a6eecbd116ca0fa46ee451d8b4e3ffca04851ca52337045de8b87172e2e942578593225249de3b6837f1251487690e8866a49b1fbc5cf8b8f08fe195291ac265070548865e88f6716c9487651c8bfb148230dc51d87ef154e2c745e58b8f16d22eb4a9384af066e1bdc402876d133616742cf8bf4a3ff556c5e1415180424c4c0a8508d977a2e5c32b8ba4a1172e045c18b590b263012791cb7716e22db4a448e1e8c63027c0508823086222b20a8d1431f4600843c381510f82055c33395191e460ec20abc58f0d6e055ca84862b28264b9403d81a31f7d0546010914309e6487435b8fa32a1e1e1c4328a3b148228e461b8bfb1b8205445e58bc316fa2e7c5c78bad0b2632aca93880123fd05463c3921d0042450c27988651476342c3e286b71f46543c1d88667211a422c32f866110be16cc45394130a6220e4a9095090dfe18c40a89568a1173e8c3c388651476058ca9c83d9211543be19f83a8a11b28ec68583b10cce28e4846865f0b220364494508d9a160ec44bf816301b2266ca4483d9211a0ea2279c6b70b5a40ec87784f320a6504c412861109ed487601086b72286169c33e8cfb27b6197490a85df2ace076c0e89621115947fe58e8ae5154e22b420691fe938b27145a546c78b4e1b1c87794130062209427990530c1613da279c6c703be076c2798664a40356445a551ff867e49dc7a64cd39c12012419544f389e6334a8bcc817114d01d6393852d00e93e6e42d81851f361dda8b0c7e510ba0f3a8a1c8bb004144e645d88a6a22701e48b0510594722fec1c450ef8d8e229a514c5b3145141f6217954b0032005451f5029824a0102800c3d1110a4ae27d1c0211ddf22ec40b8e758d6e229a726c1bd03dd34967268a8c9893105c7a64b1fa38e5392519c2c50eed1f7e5fc8b708fb7104c1e9833923791a2e34588868cb301ac4f386788b830b3411045bb883246e214ad0012b51008693c802081c702fc07840218042038c3e08b91052a1a7c5eb8bcd0f0e1acc5d785bb174221ac33e85a70d6a1ae4a5a832f0f822e445e686b3175e12bc34f87871472488400788011a4916ee6f1865681c700842e08b7f17b2038c3e28295178a2f5c3c38eef2a860f645288a3b148228e45218885186e37043fd800f0d66)) (q (ReplayFast.packedGroup 6 0x50f65b788c309e621dc309862d0c6650f2a41cde125762d1aa3cc33f28c53e868aa8b91175e2cf42578fa0a8c71c1c5958b2f0b2645ce8b9932ca88313cca20545396ba51362c9939ca883230c43c543d95162c045cb8b2d081e2e4c1ec833f185a25cc685897f0ff23504936d1af24da0ea2a18c33f258e5642a13d00d0b26478aa12d0d116ad4f2e49a91b8a76f59248dc53ad81d647ee8fd91b8a73b0cfc4cd897320814d962c993379b9242ac52e533585ea01fa860d0c11b914cb6383847f0f16549c86594eea62f03340d2810aa61f186c58b4c35866a215c61a8372a6031c1c23f925aa2872dbc5cb8b930e0e450a975c79316954b9668884e8a5b300742da8fff0cc9496e92d85c2a13f1c1c84f44f389e624bc018468b917a1a2a950d1731b71435e20790d6a4d3005450a4145828a2cea924c277063e1f92857d5e1178942362d3867d0c3e175a845c243275936c66d887689fdb11fc5c84e8d85e20bcc1bb4ac3895e3fb4599491f80f601f4292867f08122b0a32dc0150cb513ce0188e8d123e2f2c01884f31ba2422c01887b1179a1efc7f2cb6316222b6454d8b772b5e3f94b20508b80621ec448f8bbd0f7a2e245cc847f09e637445e687bf169a2ddc3c388c3211a108c8c68b77067e2e9c59a811b154a4e0248fc0310f6213cc6e8891f16fe1ef45c887bf211a2ebc2578bc50e0e09545aa491f923e00c43d88bc30e0e1ef43df908d1df70ed45d6491f80623a3448f4abb820a0e443138aba9cbb3b841c44a6d9df6281248fc0310f7a42343d887bf123e2a5c56a8b87161a2e5c5ba8b4b174a164c5368b6106720f7c95591b9138e25a449a8af306ba44bc388926894db1ec45cb8ba50b261ef45c384af0f7e2d2c461842304c229b48c68b3294db393c08d8a6d13b1247e01887bd09e642343d887bf0f0e1c1c924891f15062be45b88b6f29122b045b68b57269a12bc23f87fb07d227f48b6939d0ce64efa48fc7070f7e1ef448f8b43211642bc5ac491f8f7e4a841ec870711861f1c3c3847f2586164c06c891f126a53bc3168a510afa39749f752c3968e2d7419c8ed8a5432a2c5808ac9168a2d6c55884131fc9492601887070f7a42343df80570f0e4a845b88b4116de52245b6826125ba12bc23f8f6f0eda2ca40888a05072218b40ae8c8f24914a8601887bf0f7a4234383878725422e045c184ab0b2642b44b952a18e0e4a845a38b05159a2e4c12a9591095225cc3fc8d711a163a1462f8d55243d4a8638388c3095e4a848c692c3164a3e8619f8fa0a58712bc3838254a31b18b46e74f37940a508248fc7070f7e1e1c257891f08fe164c8b692c312523cdc4e18d43167d247e5a2957920fe247c5964f378b2611fc38387871e6e26b44d58d71191e42ac6318dc11b7a1fe474c8abd15ea549cac78e1f0cea220c44a918ca5872c9c5928339046224a44fb8c5ea57711fc7804af788fe365c19a892913ee270c62f8af70b8d365e23f837306e203741118d96a543164c8a14f018092108c78052958b4e19f430f80d70bad4a461e98ed89d2311fca954967803a04aa279c4f300621efc3d887bd0f0e4234746946b12ce481a746c5a70cfa33ec30f94791d1a176a4b3ce912bce259a898c42316dd423630985ad1aee17fc037908c9d23178ca87896722624a445a18b8b17022db42c98e9111f54a465038db8a26320ec8ff92131006164c2579131169d49365d7880317514886a878db9186e298444c906ca43b501c5b551ff9716200c5c851b5aa3e2f1241dcb9b10062e82279c0310f7e1ec43de8787116e22ac27988a71002035c8ff883b0cce481c8da8b71175a4874abf51b5aa1e0ed48da8a51076146d676f8edb23690ed65be8b8f076a2d4a90eca0d1f2e3f0c3f79200a3ff00c445b88a709e61efc3d887bd0f0e200495092072a1e47fc19f953aa40f2f1ca538bcaa3ff47fc2c99143291147fe4938859186e3e5c8dacdb90955450e5c083b5168937966f28e80958f2b1c4565131867e45cca10508d8cba50f43325089823a0394961507b93020ea2835d13117553ffe2b985309f872f1cac88b4e9d7b007c38e8ebc98d7111422382fb037631aa653c4a5145130565b0870716c52b1e33e883a8cab24b40f74409a07a506c32e421f897e51020afc7e505de10220a8c52502bd05165cf8bad1c422da2018c021006219540a28fc3085a574a0a2c02102a219540a28031194e087c38d8817276e503c3f290e7059a305232ac0210d6e00c45bd81510f662e343da8b511792008432a88b3158e13cc5e78bab1f471c3c1da465580622dec0a887b3171a1ed45a88bc900422f548a184f3175612bc19f8bc904aa3ac420787050e1e25cc5e788170ca93ac6ac88bc889ef22cc71243b5895e0956ac88c39284100c60108031028a095435b802084ab054401883b500421ecc3da878709ee329c10fc0210f661ed43c382550e3a1c7cae98c15085a005410f4ca78042450ca0944f78e36205c9db940f0fca0f1416684f7182a528400a8fa710ca277401a8a2f13ea261c51f84af04c2290451c85931d6230dc5fd8dc11c3e072ca10876f10aa1c4c90390350aca3d2a60ac42f27ae025a27bc5ad186613da1dac021028a008460a87b30f6a1e1c12a871f076a574c7d18ca7085a10bc10f4fa38042305438e871f076a329c04d4c158e36) (q (ReplayFast.packedGroup 6 0x2a8c5708f0116720f1419c835505ae1b9c15f8b5109b236ac315858f20a949ae719926b18111b1e45d8817115a211c3f186c70b1e565a8ccc92523311f1605987c517a946f62088ec48f8b02cc5bd83d3173a2eac2c983391252292c6a085431aaa24d452f8bc906aa1f145e0952b17ae104cab6871b237954ae1e98593067224a45258d410a86199c6aa89651c322ce44cd89d113122c645519527171a12bc32b85f1039654ac1738f08aa57303449681ef1c79549e2c7862b2a111f165708b1915461fec60687c517ae2fe46e4880f0d5a12d45f747c591761f12a90c0ed0b893e862118fa0a72316549c853ad87d24eb2326c78f0c9910e619b8438a92f1e6ca4b54238f66508aa8bc78b2a4d4e8639393a0a9171654a4550e39c4a438aa81c8c11b7736ec7f08886a9f7209c45c8f85914e1c8436088a903c6551c7c253a5870a047c08e94faa5f31e3497c5391804e4e926aec5651ab93916a368e4482af1e440ab43fb830a0fea556c03b1559497e05593908acf21542b3516d8672497a6c4c78d1b1112d625a916c91db0d244764d6d8f3635b23b9d2930ee5512e130944aaa031e245274a6b8f2629aaa74c78d2b1d3dc603e8f70a9cb078ca8153a190b64e82a6ec34f2a99534e38794e8a86f007ca1b4e71866e39c214ac85f05290836389820c9f0f0ce47c3506f8c1241baa04c5a5281150fe2f194d2a85b169ca1653b18b1e4ec2a0ec39d287d411635990448bf315d42fc53bd814250729a0c535268117562ea93bc9e831c647a05419869250629d3c1d1274d4d8e22f9362a94f02a4055844c900f201c133950aa90f389c9f7548381b224d2a3cd50f133551068048400a87b2e4c73e8b2ca7d32ebc5bf8b3d22aa4ede19f92c71cf902ce49780b2a6a30d746028964a5b32efc5c58ed9169d4766465816ea03340645c940b389e626a40595177ab222d4a8b9cb7916fe2ddc13c8b4108321e4cb1e8a8c9d07167c7414de1848637e2611d5050a7e196221cc0eb18450ed67de874a816702cc2798439173e2eb42c983b5175a2f2c46191771b962e3c02a8b3b04f24b745a943b5918610e45b48bad173e2f2c05984f31bc245dc1da8daba2e647621dacb7d07a6164c5e88dab0e1e2cec1da8fe58c5a4b626f0c8c31bc110e605984391fc93d3e1308f4f183510e621c84f3118645dc8fb8dcb00aa09e4ac48fa380aa09e41fe90591dbe57e47d1833f2aa109e6124838f1bf20abc155832f04f13e8e7d190591dbe39f282cc41307b2263452f844520b222627d1cb3716563e8c5924439859e22e44538321087210c26f6c0eb138e25a46a18ded06c54b6e1118f08a40f1bfca4386609fcb3f9405951d98e361d2c3a6959723b136ae19c8e1912ca25a4494870f17a6575c6d54fe589e6481c8bb88c301b24b6c7f28b7715362b645888b9916c62f341ec840f275a2cd4996c62d10ed4b6e06c8b9316e22a3c5828acd16ba2ebc1ec840f275a46e45978edf0c5a4dfc96cc39310fd3c062098f009fcb230c43c88770c5a0e548b980d91fca4a7e5b78b7f16ae3cfc5944fe587b23f942078593253e39f44b98d7d145a38645b2529f964e2cf453b8ab515da2cdc9a891b89fcb2a2c5808ac917422d6c2078b2d02363f928bbc8c322ed481e46184f31bc30b3c6e88c4d1e5e21e4a0988250c5a10c41ca81db1bc147de38d874b0e9a565c1258243285547265168a5ca2e71c6c3a5874d2b2e091c11e942aa2bb565c3a550eda1da4b3a788c71b1a093af61c891f69bdb088c8ae4439916e22ac2798879189a208c6e8843910b616d42d98ded012d10e60ed84390cbe19942a485310e3a21841b387509bc3378442d85b50b663c4404b4de18cbe19942a4853125b23af2059c0b30c2613cc63940b39bc22e7c5be84f3175a2f0c5e588c301662e3c19f81558b261c1c8b940b3918618a443f8155016541162d686130c024f7c45c92a69fcb0cfc9db4fd5867e0f7c9674fa19dbe0cfc7f78935074e4664105826727d13e7676f8f9c9e030f6419c93ac9d7f2e9c5b18b4d166a47245c44de1918613cc7ea9441287a13cc6f08b7716ea52243838ebf0c5a0e441c9815516ae03645a0904516d93afe5b88b7709e62ca475f8b6d0c5202ca75fc47f095e4b747278b4113a20e3c6478d4316ad3786a20943d1bc22ef45d3840f067e164c75f8c2d166a0e441c98fe5179a37449034ebf87b225cc76f899b0e0a3afc6e891bd17993786a20943d09e6378454b8ad5161a2e94207833f0b262b0c7808391072605545b08b4b170e56442578edf04aa46e4a878dd117893c065d2859315862ccc08d8c2d12f226542f884af01662e1a561c6290c5a2b0c5c34de1a88250f427987071bc23e841ec8f0107220e4c0aa92c317053c0619f840f07b22b345828a8f118613cc59780b3170611fc3c5929f175e4eb47808b5d071e2d1a7d0c707287a230c27985931f420e441c980d9133625cc5028155265a12aa0aac8c30b1e253437c815525b6141c22e95729f431c1c46184f31e5e02cca5394788167230c2c787010df206bc0fb809f016621426f0c707288250f446184f30c5218b4a3c94dd151e2c145668de107b21e2c19f840f253e3e84a4193ad071e2d7294fd29f1899537646186290c5a51e438394dd294f3e8421194a6a9bb0b3c20694a7867e52962c987071919) (ReplayFast.packedGroup 6 0x554c81e56338066111ab12c1832c4a58a2b16c33726d558ae99b818327ae1f9c04b5337813a027c99b5627830658a432f959710b61d2ab12c6fb0a8a3fda832c39320c9588e41d8b98ac432a7c56e8b15181d587e54b8ad5161a303ab0ac0450082181ab08cb69066e2da47678b3aa2ef45dc5be560f8f7e4c3a838c34925e205f46cc4f9b8b5a0d2443091d1008a06147cd86c920e2005406d960d86d63662731c71f1cc536666cc83cc8c9718042ff8125097e192c7319072ac132144423831506655806b008b86ab4f1064ad35601971247fc0488b429dbb226476e88c6abff2e7c5e18b8f08fe5442afec32f055947461a791d09b7f2f0c5c78bd10f16317c6df88c6abf7386c9e6955cabef2cdc3f78b32abab16b42ff860100de5752af6c337275957ae44c8a8d2aba55daaf4c7b904f14e36332938d0cbd579ead38cf4abc3091c3aa55dd81d64da2aedc45d0e9557568278664aba716b42ff806f0cb9572e30b87c310ed3b8e7718898ab9326141e34d978e0e1e2c6cb5377938e24d42e1834306824ddaae3c8b71281570e1a188cc99bf0d2439482cd14121f9440c801703060f3466f93b89f37061442d8f9b2b861992ae2c11f226d370e2c98dc2ab8714949dc55c18e360d2412185c0ab7b092c3a655bb87220d249dc93bb06e6092c080807eab6f4af416855b3872a21e27a9c4b31ea556a65c58793169d56963d88f8eab4710548d95365866e4d948a146cd8d9a567621788aaab1f0cdc70c5589aaf22c4a920d24115e14fa619b841927494f2e01e803900763dba934c42d2a9610bc00c9268962f18bc3e18b16a66f14b410d507d885a41f2910c4b30905173e45e85cea3ef1c1c8a15173912e20049ec5143866e10649e54fa39c3643645284fa197262e645cb883b170210643c592209b5714b416680968587047c08e8bf280db0b0c5ab80b30d6e36ac35a88c30f6201b46e58b6d23ee01548b94dab81661adc5b786b50d3e24bc5bb8b750e0e2dfc57c8a8316e22b045be806d16da195c612878b13a2274c3398e6f1a16297c3fd868ba68e226a036c7bd00d90b0e6d582c30d163e8405986b717961ae435a8fa711861ec48a18dff1b961f1c7d14fa19f421c3c8a1c0b30d6e1ad446187b11b9601b48fb8fa317a13e8605986b70d6a230c3d88dcb00da47dc7d1805504f23bea036c8c30c52163c43f806d278129a63148a68960f1ee468242c385862c1c4978bca960f2e645de80b30d6e2f345d385930d721ad47d38b1115362b6434f93d50cce19cc33a87ef0ff638cc5e38b0700ea026405b9267266d0b0e6d5892f01661adc35a86b90d3e0b0c5d78bad174a52846e487ef14be230c5d48edf10361f14ac88b46858702cc35b91430d3e18cc2c982c310aa1c1c5e18bc5161a2a5c1ec93d508263724339867514be29744bf91af1c66232c4a88fa08587450c05986b70d3e164cac488c327d20cfc6e5899b0f7e25cc1615143925e02cc35c86b52a9a530c461881b0f8a37fc8a14dab81661adc35a86b90d3e2d8c5ad91a72b1e1c1c3878daaab1f02cc35b8b6b16ba1a7c5ad95898b26430299bd0c116ed49b659990599d1e30d67618e7c91bf323c685899b11be30d280ac90501dd240e1c887bd20290afe1b082bf0d6e2dec5ce8bab0b262f2434f89030e221c4c93c8bd708260f4c19c8ae116322a8c5ea93d51b92150c33a8a5f14ba25a44bf91af24d5240e99b8bd686c30afc34f86b90d6a1adc1b0890316ee50a4383870f16de0d546d5cdff1b55240e49788550d6e1ad435c869f0c6649b44818a9b16223e9c5e68bcb05f256bc9ea889b0ce619d452e897f235e43e447989590415240e319869f0d6e49b41aa87070e1e240c6d5d0592b121ec46d595d7175256145c55589a5562e945c39585913656066548656a0b32f145e987b11b55240e35b86b50d721c141aa88c30f7a240c82c862911861ef443f858f1bfe21443a6801705e20a7412650598e0e21545e18b0d152e416476f9365955a3dea481cdff29690d8615f86b70d3e0d845cc8ba716ee4d945e64361857e1adc35a86b90d3e0d845b89489120650a27ddd0d914bd240e5bf8b6f0c6624bc17c8af915062b045be8dff16da12bc32b8fbb096a27444e9833b067a323c52f8af31136401c20e88d717de26ec464851b08e6240a1b0c92f06c155d61ca887e86c30afc35b86b50d721a7c1b0557382362caa1b0c3390c6649b4ab98b05175e2a3c5668bad27aa104c1e986730cea372452f8a5d12d224d44bf85990b2e16f48d783a706c223bc0fe88ccaae7164c19c89931336265452e86572c2a55cc6ffc8c30f7a163c6ff55739b922e423e2c32f0f8949b619c8b0115162e845cf83d327aa104c6e4854314ba25fc936556da1662742ab3c4af145d557e7108b3caab73a3c59e554d802a0064aa64a2f802a006400b8a2eaaa30e4c7fe554d802e28faaa1d0a1184954de38d9546a5872e0c1e992c2aa570cc442450559dba37223edc7bd0c5e3cba1a9c01d003e0d4a3e2c7bf10911b1e57787650be10afe93c80b30f8a2f540598bc90e1e2f3c38987110e0e1c140598bc116f62eac5ce859317922b8458c8aa309e61b1c5eb84b50fb6271c4b482bf20aa03b433a85c4a0ab0f4c19c926b0ce6382c60e93d5101e1ab48b242bf81662dec27986c717ae1f6c4b48b9d1632)))) (q (q (ReplayFast.packedGroup 6 0x210c2c69555081257fc81596011f42552424f8e9114a227dc9e982bd0cce57ea15ecc632a1e028415e832304ea007c298865d0b2224a43f78567178d127e4fd8edb1d2254a2169c09d118606b49fb903c821b035c156805711863f44169858d013a230c9eb8131093e1a0c37886e9021a0564aba449f9bfa05f403f832d109110269ec8a2901310b4e04e88c3109e0c4c196903d03590a96188884881af0ab416394691186127c15284090692193c41c80d7086e4f5c0d6867f0d064ee4ae4855281af035c41c809f05a6135c41a81d519be053451493112772025c519903c8c9f0b1c156840928d2127c15287870c9e16342c3868b086e005400c8017294228bc7d394b507161064ac68a308d174ee41a481830d160f34341903d130a0b1479892f08c9f0d24461864f158610dc37a4ac38692230c04f8ac303aa4c44380867f0d0640f431688751e62154c11f946495870d2437ac7c51099193e66f814d27720e2c426940f086e0ccc5198096881351a416382ad093e0a9446184090dea20e421b809f03aa20d49888701266e1a0c81e862d021e193c8e883fb012d1bd62049469058e0ab424f82a50f0e230caff84372056060c0ea8ebf26221c0437a903d0c5a0bcc17583cd10ba1f9456195489d7f0ab41639469093e0a94aff902b081210dc0ea81df0306027c206878700ae163434586670d0640f437490711e6258047d09549021a11fc0ac952d1d7e294452f95eaa0e357fc16287e50e0a21749d083cd01ba0f44824962d16b541267fb8f8908fe2214b168a5127da2d727c4cba5152e2b545868f8916c13fde5c18ac515fa2a1c5ac8f898b26450a345c18311d658a47fb865f1b5651da204d469058e0ab424f82a50f0e230c345880110720b4c0d686672bfe40ac20488192c023e84aa4847f1d2227dc4ff8c6319d63a64abf468ba8d20b1c156849f054a1e1c46195ff20561a2c7c4833310860bcc1758dad2c023e840d686672a9211fc3f7952d14a25572345c2ad03061a2c19982f305d60f2a815cbcd17422e445e28b6b16aa0fa419b91709f131bd42be85870cb65284517954d1f4e469c383847f066e53ba37ac8c3109906b60d6862d0df11a2e15682c728d2127caff93d7054a230c0c1962b20da58047d0868b072a04b40f2887b0dea2132345d4692c56060caff87870c5a07cc99981e50cce40f408892bd066a10647c495610d160e127c4c419074a0e14a8f868b92e635c4748449f8d3e1ad435c9461002a4ae44f580170cb65284517954d1f4e52d43fd878d130e00d44ee8707184a195c737867313a2274c6858a5f0d150a9615682c711863e248158437013e060c8248835266e337c24f94e5012e0a9481e93b9146541261a488470b1a4ee49f383cca057230c7c48dcb06920ab43e2884905a6416c53a4f89855a230c99695b295871fbc8c447c586660bac17983c6881327ac32d80911f4d0b4e04f962b10690ab6156869f0d6a1ae4169832f0f7e230c43b86dd10a10b4ea508a2f2a9a3e9ca5a84192b090ab646187bf1fca0154204809d065e0b4c1c782ad055e53d4135824527ae0264324d03d0c910b4e204809d11864c2c20488c30f7e0b1ca348877065e027405088c30f7e3f9402a87c510364a8c16982a9066a088ca8d950f28d6530c2c9892912ca584420c8ac29bfb0af4824865e85a70274050831b25460f3c1e382d305511026461894111861efc7f29469081210dc7c48587205510263df88c3013e060c6fe81d5081220d48388847241716343748ff6a0e31efc46196252a5640f2204cdfd266e230c3df8fe5058e51a443b887920e20cc414e8297207a1024475962929ca216c42f8dab044141c699b849f054a10340c188c3109221442be86e90cbe5394b02859110be0f341e8907117422ebcb1d8b6aa0e3381c8388b9915162c045648b9723ee2d6a838d071151e2c145668b5d2bda2cba838cac3066e2c9c5ac8b6316c2046c257847f0f16482a561cac315362b645888b63275a2cd2561c8c315865294a314e07975a2e7c5b48439167537f60c1809f11861efc7f293d72c5604b441a81e510ee1bd442342c791861ec416386b50d7241c4b278a752ca24c8cb13817d262e3dc403f858d1bfa381ab13c3491abe0f3c9dc830f1c0d54fe189884ea64722347e8530b911a1f12838d469058e230c3d88fe500aa57a435c86b51f120cbc46187b11fca214436e930a86c31c6c50442c78f62230c1b082c70142161c21b93d720e2593c0d6867f0d0640f4b1b95b2a0e3161c3d888c31fca40ae0d6903d0662416a0d6c6ff29ee07dc32f81ad20550b1e1b0953f28d2589cb27965314ea0b1c33f8683207a3cc4b1b42c7918623ac99190710486092cb2a42bd91d60b1c15e96558c920262991d3b907ee16349914a75a94228bcaa68fa7270a29d44f55653ac9e59463d888c32b65593e3d8932d91864cb2b13d53f0f62230c7f280552bd23e241978e072c4e1a0c0be8fbeac4f0cbc3d8807f0f8a091c95182a89f134ae4a50954d296a3e249c2553f91865694acb940f1c02126c2c686f90c5a481a1b0c7b11186027c04e887706c2589c41a86e9108d0d86ad293372c56565c700953e80db0d84036563d93a658f2b24c3152c870c3c3f2563f8e36554ab1ecb9b178e195c5c5563b88722cf2b1cc9651e1158de1258552ac6b) (ReplayFast.packedGroup 6 0x9046fc5071917622aa832cec516f9418640e86b72271411e38c84911cc6411c43050498662212a823c35110e141165e195612b9940ae3ca879716853fde13794cc9f7f130427f4fa18692417c1fa82ed07993e7638c91189f1320746264daf916e36ba798c3e92c5929b63838337284208c45364f178e0e383a77dc40f28513bc607c85dc9d8348543f44daf9b5e1adc6e84e91866e3a426d7d4131b5d3afe3138f809d230e1465994bc9c1f2c3c42b92dc9c0f3bec5e54dfdac822dda6d7c5a70cfa423435b8dae8d971b2c6c34caf8f6e32ba6f7cb0f095e214c7274b0f895e098408d8b0f284126c63d289b0905720ac9ca4dbf89a215b2126c74d0e96093403e849a9b2f22fc43b4a7181ae29c445b86cc94e3035c03687a5116e0874a0989b1903a51522e7c42d14e1154e216941681af01b405985530e461c9439080d70306078c6cb42c78666212a06bc06d01661e9432488c30d6a0b1c2e7801501ae0c3c6e945cf80da154c38c85cf0e4a1c8c4d84a1194221f626d0c4371085365e04e809706a2210a630ce03002d308e78b88968deb455437a4553816601b43d28a330aa6380c35c80168aa701b405986b90f4a28cc4ff855310e2005415e80d68aa71e94519801910420c542a94a338aea15e43bd4843ab6e0f3a36ec62d20c90c5618a83110ef9192636e86e310ed0af618b831b0ef902ce03680b30b9e1c8438c87250e46216c15e8a33136102ce03680b3057b1e94461881f14e5086e5d288db166508665d78b6b11b62cf20decba12abe2eba059c06d0f4a230c63081bd0036007c1a78e03002e060c9c685ad10f221dc314862d241602cc2688781042e0f341e781d5072a1bfc33f93b8837b01b43d28c61145228cc43886491086086410d84650379086646187a5065a337c6e941bd80da1e945148c611466210c61185cf1ea2230c319877b0ada1e0440088210306095c4308335043221dc24f86ed037a04b40f2840d1dc60af266fc6e910ed318646187a5102a3eaca0690eb0c9216b443b862909a1308ea6093de837b2f6420c81bc9467061451988ea958701ec8304a7585820f32519ce0f1e6128a62d985b510e127fe2b68d23189e1df24d8cfb72ad628da438c043008a1e02421c65d0cbe060c2b6846500891dde00c80172c291d0e19b8b608deb2e845c88b6b16aa2cf48df8bc48de31304a1b456d8f024a8c3bd40b38f5a134462880b2859f15cc2b7877a855b1df42bb8780835b19848238fbe81671344021878080db01b445c88b100da1adc05985cf11720b3c217842d035a504c6e8954b2add06b603686b70166173c16788b9208a06b4a0987b1055a18b479741ad80da1adc05982cf085e10b445c88a7208a1a2c02a95e914ea15cc2b69207035a19fc341903d0b6a58da345c39118b906b63328185077e06b443042ad885e10b420691a720fa4ae4a5082ad2709193e257934489af47fc5c4449f91861efc7f2406d80da1acc05986b30b5a184c30093df11863f5c43b887b2ba601bc3d887bf207a19943a195d502921c042c3884308d221c4430440983aa1c02036c06d07fb18a4169c7bd18e50b1e446953f086d0af65d08baf16d62cf4156c3e9087106f65d68aa717b22c745b48b3b037a236c1f383e512e6323c6118144837b106470341ad8e3a1c7c04d40d786a23682036c86301ae01b20a6cc79037a2e1a086c2b10645035ea3488c3058e0ab406b809d021a0d240a6881b06360c8418a950f078e4ee42c6867f035a1a7c63087870c9d053646182c7055a04341a480d705f251a415e840d06260c644248787029a0ff42c693b91bde0b5cadc822308120b4ca8795492c023e8462f89f713fe30bc66d8dc119d626c4529889b27a6355c2c986ad1aaa48c46a68f2915e6303a204d50f173e2f2c5ec8b5304c236fa1fed46901ae043416382ad11863f2c15e42d3979a2e848aa8b91178a0ff41c88d96829b282466f814d0e4e4ee43bb8098857b028426b849f27721634169869f08121e1c15e950f0c9f193c836954927a637243f7963d14bd193e5d68b9f17962f645c795771de1102624f93b90b1a102224fc3491abe0f1c0be8185130a4bc2204c8c3108d06f69758bbc821b035c1569469058e0434400881b2a1e57fc81596011f4206f463c8f88837b127c7bc410d81ae0ab4a3482c71186043434f8409081a0c4c18c95ff2056154c3c3889b14be27ec76f8dbd2972193c0de849f2c0106f617c809d01423b043f28c070e0a026443d8777072a0f4409981bc8c9f2e64ac48b5a837b226c52e8d0b110a150c53288e114be3b7c4fd8ff71f12317c33a87fb231e11142238c0d125a25740f7832b037a09f41c4455391862122204c10d0d3e035c05084d7055a51a416388c30aa61b7420488768aa7043434f80d70142135c1569469058e230c42384098f0e0af4aff902b2c023e846e4849f14bd0af6165814d296e45840c28408821b035c1569469058e230c0868787057a103418c95ff20563f2caaa85532c023e84aa4849f131a297c3fd87ef0ff2463c6ab8a9f15ba4efc5b245538afa028426b809d1d8228a43f2956301321c1442e818511d61ddc33386e907a2154c5cc8b5b1f3a56222a9cff71f12412423f80dd01b604444428f9f14a22d8c5ae8edb0ace53ba15ec10d0f0e035c05084d7055a51a416393d705a6)) (q (ReplayFast.packedGroup 6 0x1272a47c7bf117a4402065c5a50bba5314065801d18ae55643014ef18c4e16ac77854618f2a219aa2ac61f1b2d5146125807ea82712a42568bf2a6271aeca4752e9866e1e549cf5237917e4e8a907d267241d47ee957833b0ffa475e38b899aa34b0fa48fd519b859e14c2450c445088e0c9c4505009a01201fa281c4c10916140a8c1c7270fc911be42e885f08dd37ce2ca85931745141600f823b1bc237cc00b8131098614128bcc01d026136de19e8db6a29f23bc8839190980702f40cd8c0282c3041c1c8862728a20582837c8531c1d4186199830f06260f1a81dc9d91f2e564280bc595177536ee45f8dba9fdb1a5420047778c02049c3bb4f899ce23ee40364e719f12035c960838f16d62e841c98b3d16fe0f4c21c8e71175d3e267c48bba9ce32dac19b8b3d1742035c5bf83d31c3225945fd8e71022235da7c4cc71072621dc5b5833717422cf407588bf17b20fa4335936a9ab337246ac93ee9aff0fa420c8e1b237235fc52b4e7586aa4fba66cc3e90cd6338a627c4192082312676f91b895bf23049cc4a35837e475a35bcba11fda2f120d6d4611739068e0d686b703463e2403646cd95be21220d6c6b7035a22ec8bc45838b06405a346c66723490afe5168a34835b22eca0981ac831b06ec0c69182835b06b434686b721ce22ec15f906f20750afe0d6868d21ce22ec3668b7b067e48dc0d18b9d1756164c5e7906117921c3c49a8a5113022f545168973057e2d9c35b84f3081e564473e8b51167207cc4a68b8d02aa2f041248cd9229d1b2e08d83870ebe17c20d6c6cb0d6e22ec31888bb0d1a1adc0d685ad207641bc3bb41ad989e1b2c45d81ad17522de419f81a317362c5456e8a9f0d6e103c43480a5147628e4685897f17f637046a091af114e19cc624881d178d2c0e594958f16ad06b662786cb11761a3483081ad16e22e9c19f840f19e628b42c886b728a906b635b88ab03462204319919b1cea200420692e90b2621a451d8a41147229146478d0b186e2fec6e088e11a9a48c48c7956b1606216c0d6870f262628b20d6cd0b0d6e13cc5bb959b067e199c0d694789607342c35b938d0cbe113c3339233145a566a365c8bb0d1a1adc36686cb0b5a40ec58188a68d97549c45d868d0d9a28c4365954caa4f1a3462788bb2aba1b34a93954d8062557aa93c1a31f4e5284aa68019002a005c387859313ba261c01a886928b228ec52083370686323c6858c371aaa55ac484923309664d6408d837f270a03bc3b68e810f1e199ca938a2eaad73554ab1c7f50fee23ba989c59324665354259837f26b128c600c8015002e28c2829c7d1074d313e34686b711764c4c2d6903b114e41bc581c777189e15cc8298b030cca53d630a904ea62722ec98981a32aba558ca7a8bcaaac71a3445d93132aba00c436692b92abf161c4118846aabb1adc7b94dd5933637541c14fd1ab5640ea346c6b711761a3441984f3104a3f4445654f5a9ea2eb2419c833114d1a3645d86b70d1931262c994590e221c4ca5b808b189155564b48f08a67711942684187802a4e3499d8015030e14c2039cb9316de4064039943ca1a7434c077554b8e321e743bd553f866e4312992c127264941be2d681df03b641bc5814777802a1ddaa96c21704e554ae382899aa96f23bc71988cd296e047494e55098e4a2ada8cdcb6f081e466aa7acb9f16fa53945e854ef85da0b42a72c70f20ed53563b88383096648caa5cc70f28c50a0e01e803905062b32a5bc8f71812047498354a58e325352a35c40f16f1519623f952ea8c70cdca2c5461971a11fc5e0421f803a087aa2acd0b12fe453e1ec914ea3372a2c5808b9f16de2e6c1ec8869067e28ec51c80a512fe2fec3fa87f723360ea2a08c719282150de19f931aa82f1d34123807e87ab0f54606540f8f3e1c642b653f78e421eb44154a21919a28829f6d11917124f9e3ca8bbca7af1c24a2c52c3a5862d729e9d0591649482e2cf885724164e92086c32502194e5606c899a982f305c434453b8f5e14ea9a2c4a50f054cdeabd874a8347068c35b88bb27b54cb6a2e8866a6470cc417b506fa0de1992988c26f2617014415452eb8f4e00c2920c81d0f4e1e0a822c743208947fe9208af4a31301449e05113978636445e55013975a2cec8098b688e9f1eec3a7506f8ade11949c6418780f6148404b81869ddf1c644304eb597a21c245e1421ba14a086a0d1ceef034505467cc81509b5f11a46d4874a82a319740a8865e958f215c1d446ff84ae363a27bc3250899068e35b90610b4e19f432e806f20de169c35b867d0cba33ec0b184f71b5e444c5ea8bab11761bfc75a858716f63ef41ec833f081e2b1c1d488251302068c76f86fd1cfa188459c51138b4e1adc33e865d09ee418497584f3261622ec37f858d0b0e3ef42989113158e11b403f88012b7a543c4348a41186e462498887ef23fe2f1a988cbbd170e2e943c78db8a6174bac2d386b70cfa197467d88bb0dfe161c7de8ac7104a068c37e862124214bae35b8eb4a417105c5fa4eb599f6060c2d3867d0cba22ec37f858d0b0e14c475a868d885a1a3237fc8bb19f619f4a8486ff0c4253da903c06f2c35319621d8c64855f0cc412282aea3ff2ea45c59517177d46265e58bad171e2f4488c9038a2c32d8c7628b76a27341945b451198f1241f63c78b869bf3) (q (ReplayFast.packedGroup 6 0x9e450a89eb0f3228fc23f80b31b963e9c9c282610126432c8934279802e006400a84db008a00fcad587b11f4e39848d3827913d6152cad28a310e1e230c6e593851c1e3e8e4d494a08a97005c00c8015008a56ac73091a70f6200fc13c849b0a9601f446196089e0701f4b044e61802e006400a80452b5601b45858a3f1e06199c3358e61146d3c0e00b8019002a28fc02295ab00da2c2c2ca87b11f4628dc45e92fd066e216492d896f08e21d541118f02a5fb0064382874b1c02221a7d1c0170032005451f80452b5601b458585951f4e1ec41f48fa30e0a1c3c3a68a3104465694784847125f937be1308337023637bc7618aeeac37183483952cb8c524b2ab00c419066e4692839c5a520e54b2e3de92caab9b0f4c8b855b78fde28c2ac9c61d0d224602990c019002e0054990553ba8d227c2a57c59d0e2a266a68ccdc91a32366aa4cc7bf10f9509e2ee854f1f9135963088d648a0b1864028838d024e04942828044a71f4e3c19f8b7c8083049c0928c61008117f62fe81e10ad94e4623c9391112d4e5e1e88e76a5f71c6497d90c8a71b014c2845153a2a6459c09394aea5e3215c1ae52b7a782027c84881f78df21c040d781f6a55315dc28351fb9c664adc20a833706820e2412e95f2a3db17342ed5155866e2fec4948e3f0706168c2d092a89fff06d43938ffea1df06d439387531fff153c22f939700fd3c2e58481a316410d5e6858c8f0b2a39dc2e182e90336150471988d500d6242c4d18a1b21de3c2c07783571ffe483c4cd4f0b801602f478550ef991e16542e18541133211fc23987fd1ffe03bc05e80bb13361f3ca454fff991e170c2a08c1d23f630227bcc00b0176522c93d8f458aba146270bc61f24a935be3908f509a1b0ad41d343d587ae0f52017c02f11092a967d58815283e1f8a438ce1713a116de42d85b30b6a21c41368d6686cf1c8c22e92fe86230c9c225410b917a3432059d5030f4a230c74380b3003e1c8c08588150b6d042e3d288c31d0e02cc00f872306223a24085951a8623230c3d2881d0efa09cc18e95b70c9222b2096d15503463fe2085ce890f4a230c43b861f1352042ca1395b482171e9446188770c3e3a1c059801f0e464bfc252831114e2372c4d480731d1218a46b7889308660d9c2658465003a04b42db880110420064b00816302ee042c1e883d925e22dd45948b6d16e256b45a08335208211fc3cc8aa486233a2446187a51b9626a474388770c52187c059801f0e464bfc2528311100216de3be8273062a2122188cff91ade224c18885b71be23de420c95cc8b6f52647a285b69ef3393c8f286a316613d1623f8c8f29c219acafd4d6f971e2cec5a98b9f175a2f0caea80491c9e1e648f684e486cf02cc3d288c31d0e007c39192ff08ce21e41b3886086231064b0240b38f4a230c43b86291352368405983110e4a35ba188c7a51d12230c74389a910ee18a46d080b31e8a2074400887906da0d9c1b4898504463eac30f8dcb049e4bfc03e8e8d0e0a216c7ff88512a061924374865d1ff243bc95183112c0a3de45ba8b6d16822df43cc847f13fa19ac5b952a3879a0f1c0ed888ca1df10341e392c09e8b1dec3c187252719368626894931e8902ce3d288c310ee187c3148e871352372c7448fab01664bfc42d885d2a0643bc5388ff9254654ec40088212b26210c6d0840d03be025c06d80dd2c0a57ecaf589c319b62264a8d560597262e8480c8b9514f257366548898ab274c5cae6553b8f064e361528272a5471e9440e821d04e61e0a877c7a51186540c877881d189a22a43c186c3063a10c2877c7a511863a1c05992ff0e0a3eac43b861f1352372c74483112a76564c7bcc3d917b22eb42c990ee86233a243d28fab2a763a243d289a911863a1c43b861f1f56546c6e58f7902c64bfc42d870521de4a8c3c1827301420c446e98649271a3fe67fc8df317254a8e40f88212986164c6f994a10d724e32877d2c1067e216449a8f9714be541c12b897b0f053de696090ef04ae1e0c400951b0217042c2dbca5d1bad042e4bf8fef2a7502ce3d28fab118621e443b861f1d0e26a46e58e8900360d2c392877b0f02200440e881f2546095c08585b70d7202cc7bc92c188324b02877d50712e625fc877953a9ef3546c7bc9506ac031ae433086ed03c9541e84a95ad071116de3d288c310ee187c00d834b135216dca8355fb97622ee43f78bb4abdb2bac5d155eb95ae171caeacb8f08fe2f0aae9d019071157361bb905f07ea5722085c10b06ee0ffc20095c98b1a5822085c36b021606cc4484e899d1256ce12191249e8b207c4234e898e321e947a28e892bb64322744ce891e893fe66f98ff8a83b507484a4f458e321e945838f45118621dcad9862929261344adb8273055956de18a8dd2ab671c6497d954aab57552c40f940e9e8b1e9438c8f4510e1563635f86130c013d1638c85b11e893a2638c87a50e962084682845d1d11561635e86f8aadf4a1c6d4809f287144ee19b913aa6134af498483c8aad7372420c961caabf2dac95f8bd8aabb262466d898d1dbe37248859446aa4f549ca1c513b87a644ec71e555983c250e2aa6c0d9288d531630694c501953de676f8f7894eb0d3c53a54c5a98a4a1e30685a5250e315aa62c60d0b4a5314a93c09f03c236a4a3d54c5a87204ac2ed801d0d32) (ReplayFast.packedGroup 6 0x6400b801513ba261c01a88691476323c685899915ae170c6aa8d41110a0ba42a08e3311de232c4da935d08a6157491985190f9e266a2f6c021296a068c585809321ce006400b801513ba261c01a840d0d8e4ae44348a3b191e342c4cc85ed147e16543358e771aaa38a450185c307a20fac8d385411abe38cc20a841702c623dc93d855d291517b601094b50bda353ea5092931a291b1e01094b50bda528420694728bdb103401094b50346006400b80150bda28dc3638efb234e00546a7818903523692363c415082e0084a5a83370126439c0d18b0b0b361b1c6f3cfa7163642c2363c021296a006400b8015066e024c87381a31616166c4ee8987006a21a451d8a3913362fec6e087110e26325c5f788c9023a1b1a2f6cefb0126439c4348a3b004252d40d18b0b0b36103420a84170bda28c453e8337145a22ec6998fa694fb006400b8015234e5064421818900f20fdc80d45ed8126439c01094b510d228e46e08a3b133235f468581a31616166c00b8019002a01144ee8987006a3d749a18fa7192e23dc04a91a70bda0f441f583ed1abe38cc0b1866f13df14dc32245ed802a005c00c809321ce0084a5a81a3161621a451d8d0b1afa02548d389dd130e2214338866f1c661fec6bc865a812b27744c38e1b066e0fa4338866f012a0d6a010c41900410e2e2cd86a3212e17b422c85188043224c21b80212572379c7128fa7101e09e451c8cdb1aae226c52288e117f628ec4bf8d0b0032005c00a89dd130e00d41c589f1067e0f64a2d9361088e0ea44808e6d03190e2e13c89210032005c00a89dd130e00d401092b92372469c0528de71c4a3e9c4078a3919b6226c34f880114fa28c432989ef05fa278c875838b10b601eca7c4e6d9b822fec616811b10ae0d0c1a091b30be127be01092b904f228e466d889b0d3e355c51d8d0b191e005c00c8015008a27744c380352526528461c86052c2a28bc30485ad147e2c2c73b86a905d227ba53ec2791472336c20c8a8d1c4a3e9a010c279148a238451c8bfb19b6290461b80931126006400b801513ba261c01a84191cda3e9ca8191a7066e4e0c71f8ebf100220343ae87630ece0084585915505fa4d8493b85a31221008646086810042224442483d114f93afe00c8017002a2fe4a9d4e6d8832389613c8a3919b6005c00c8015008a3d743d48f630f05379e0498cc121cd31f66bd80eb1bcd30e600b8019002a011401f861117b7163c3e0850696371c1400b8019002a01147ae93430f0228c43d18709142927d638c8780929f3f84448477f9e763d22161c7a90efd09e6049886921cd05561c3838906860d04ad14093802e006400a8045007e024c9658a2e8127006400b8015012609e432d894f270a055458d89f482ab024c4a793850c4e005400b80192c36528402282790cb656ac7d384af0f620554a5a841904c20b0c12a942113e2282c50689951f2e3c549c189e3234e2f6c24c95ba858709843c984af0032005c00a89dd130e00d4382885310aa1c4c3888f7b12ee25e469e8c37132a1d343b785f12352088c8a582c2929f005c00c8015008a09e432d95ab1f4e024cb0d94a1129e27ac4d8ce0f10a64b7213cc015002e0064049961b294209e49c2894f13d63c5c7d387a5008a3eac51887ef146e22f473690cd0729253e0aa94b50126006400b8015129e28dc45e8e251616166c35190592a75253e3df8155296a024c00c8017002a27744c380351186187c43f838f234e152e19b8c4e84f3230c049862719d23e9c3838015002e0064049862720e652846748fa7095e0554a5a84191d7e373c4f591a704c2508461c938282ab024c0aa865b0f62187c797415583462c2c4d88fa7002a005c00c80932c365284257859b116e1cb4383815513ea3afcae39385234e061eab68e4e82ab26c47d38015002e0064049961b294212bc0d18b0b0b3600fc13d8e0f28424e145028abb1eee266a049c019002e00544c38035147e09e450a847f01261e1c3d287bf1f4e01b44f58707161616540aa81870cd627f42e193010fde1fe40ff89c3068628c463189911ba2508434f84ad0952426c320418782aa006400b801504f2285404987a51f4e1c1c3df89eb147e11fc51b84f1294212bc12a89f1129e042c8d34155802e006400a8a3f01261e940368b0b04f228547d387bf13d6055451b88bd2142165400c8017002a4c0419f953a82ab52d42ca870708fe006400b801513ba261c01a866b0122170c980880d0ff2270c4e489c70686336c6318d3d14a23724a108d550d5212a497c40939186024c0aa8941234d055604981871616006400b801504f2285451f847f0a963e9c19b81551f45152e2ca8017003200540228f5d0f02250438291a710f20cdc1c98929270a270c9134187802e006400a8a3f008a3d740d1806d01ae52d43c18fab0f0227c477d89411002216c19f91a710f2061c1e983930d3e4e1463e889e8127006400b801504f2285451f804513d6024c4f181a300da035c05992ff13e2469c06c87052521024e00b8019002a28fc2ca89eb012628dca3489f10a963986a8191a68a970cfc00c8017002a09e450a8a3f237e0f4c9c291710c5a33a47d34093802e006400a8a3f0b2a09e450a89eb0f3211fc33585c313922734617896f0126469c11883e92735024e4e48d111386318c00c8017002a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fa01fc09321ce1d1400c8017002a024c873803f142a1c1c0ab92b9133635c4449802113d6261c01a8d3d186e0e7c3f791970e0e1e441308c1b06860d049778d8f0ac611445108812873f006400b80150126439c01f8a150e0e068c58581572572266c19b91a7066a00844f58c8f0f22088c1cf8a3f067e306c4f88801117651bc1fa93b90666100a1cfc66b1cf5055e6be8019002e005401f8a150126439c01089eb0f22055c8d3833710d608c41ad8a41147234f45fd8261270610ec14541578032005c00a803f142a00844f5809321ce231451c8bfb02ae0e7a1fcc8b51a723fb4444439f8126439c01089eb002a006400b959113e20fe41a48d031b4a51bc06e86671daa28fa0abc017007e008412783ff1ccd00fe0ab80170032005401f8a3704c722d49d141578032005400b89f10126439c010874913d500fe04990e7004227ac3c880170032005401f8a3f10ca28e45fd8a3b1332342c64781a3161616544ee8987006a19ac56b8e771d4a066c1748541181a055c4f88261212a0e7c8fe948b0aba190a0abc0170032005401f8a3f03462c2c04990e7004227ac3c888651476342c73b8c8f15ae066c33582e9130e27742ca8ea50a8223cc50c8e33119623bc4cc872d006a0e749ae8453246628b43fe403f82ae22ec01f41578032005400b89f10126439c43481a3161600844f589dd130e00d4949853514722fec1309095083e108419f8dc1192e43940ab403f84c600fa22bca3917f609845208c370f221dac42a838707060724388876f2432370469e864d023604748d98c09245e39fa131c71b0346006440b87e50fc614bc2a294e2807f00844f582610126439c13192b910d2290461b81a30f2228c438788072a161db42b1845707a2008404990e70032005c00a803f25260fa48d38a7d283251bc12588ed274e4e1c9a48373073650fc9b395672941115e04990e710d228e46e081a31616006400b801513ba261c01a92931a5a19bc33887f71a2a3034a508bef0b361a9499e4263804227ac04990e70f22006400b801510da28e45fd959128ea27c204acc8f228a266a010c017003200540228f5d08ae196c23b8fa70126439c4348095002e006400a8263147e00846a794b48a6b3454a50409594722fec29a85ed2706099c71f8dc1147635f46858021296a006400b8015066e115c32d8263147e068c58589dd130e00d437b8c9711ee30f404a90f7146e28c445a90e28a6b3d7400b8019002a011422b865b08ee3e9c04990e710d21ed452288e114722fec22b865b234e092400b8019002a098c51f85ed004252d44ee803f130e4a4c7ae82ab05520e341929385089607ac68a94a1023639b4133838888ef1e8c4fa44578bda024c8738457257221a401094b503462c2c0528015002e006423b8a4511c228e45fd8a41186e28ec13d804513ba261c01a8f5d0ff217ec3f788ef1c663034518895d26864c847d387070a6a220c363834124691b1e3838a1d1276266411a9107199e266c1a18c0908a2114c3b687690c82099c2b288128a6b1114195801106021daa23bca4511c228ec6be89dd130e00d419b86db1c520fa4052866f06b64e24477822b220e266a22bc017003200541318a3f0d22008469c94b484c70084a5a8017003200540d18b0b04c619ac62d8a3684c7006400a801708ee27c419f8021296a068c585809321ce098c2ca85ed13ba261c01a8869147628e4647899913362fec2e186430c821c1458d8457212a142c29a8fa7040e1c3c85e8a3105ae50aa23bc09321ce098c01094b503462c2c2ca827b0032005c00a8987006a0e7423b833706860d0476a886901ba28ec5218c8f1a1626646b585c30d8e190c3208a15031e114c23f923311a23024491890b11ca05b4077804f03d6070c0a04477803211dc04990e7004252d40d18b0b0b2a005c00a8ed510d2037451d8d0b0d8e28542ca931a8d8f0064a0c91a70492340c800837688ef024c87384771c524ae223bc09321ce0084a5a81a3161616546f38021296a024c873826303462c2c2f68019002e00544c3803508ee28c44598817034622a462c8e6707661fa223bc5950e1e24d442c899324b6266c4ef8f9719d628ec3209383183a21ac4d7850f08a609943c7800c84c7005c00c80150d8e28dc01094b503462c2c2ca809321ce17b44ee89871daa21a451d8a39191e2fec2e1826313e210c46cd833f212a072c05c899b1636115c7d38bf50d4251cca5042638126439c4348a4511c228e45fd8a3b1afa0084a5a81a31616165476a8017003200543638a370bda0e7423b8447088a06540e0826305ca3c247304263804252d40d18b0b0b2a323c2e189990bda006400b801513ba261c01a87cf04c638cc47788cb11ee4d74812845324651f3e01094b503462c2c2ca8019002e00544ee89870d421574a50935d124a30e446a847b145d11de1ce8017003200543638a3708ee0084a5a81a31616165404990e71daa066c4348a3b191e170c51c8bfb0d8e17b400c8017002a27744c380350f9e11ec1318a2f0d4230e4a50447787a20084a5a82d7116a253a131c595191e170c4cc84770a6a19149ae80bb038e248c6ad88cd17de48cc13183828f9f3b540cd88691476323c2e18a3917f627744c3803507e638cc19b9383228e266c103845718111b1e01094b503462c2c2ca809321ce) (ReplayFast.packedGroup 6 0xd241e64c9b867e4b1c84a48738fca15cc3f544779052326a022c349008a11dc39088610b4a16c41e282cd262e3c5c1b94045869202841658d99078e0c84827804506ee0dcca3b91d110c221cc12787270c1a01f48498a710a5d21ce050834923a22184301824f0e4e3e6c03e852f212501161a48d9905960f1c827842d013a03340d29317008a1acc62b4477869211dc1b88373130a0f1c1e681db1e0a005223bc3491e2e261416683770b62218439380972be203341e48873002a078c23b829890e7027c21b86cf259221cc3004f17878e0f346d581db209e0054367882d259221cc300860510b615bc3f64f05819a069498b81890c1a1b14a1d4efb9f7637222d8c5b10b5e025a75fc8a711523f8c0f180149d570fa47554e93a7720dac2ed854f0bb934bea3688bd1a5d39fe3138391020a05721acc9fb138e24d462f83590b9136ae1e683c703b610da579c42f085a005254ec6d1002903f607e809691d70cdc76745b5979a2d54ac88b7e87f7165456b85c315e603a40708a9c878b0b3474943618e360f141b0940d0fc61f9400a94f91b5616d447581b307f539ee4078425113139b638890f49cc322ec9fd474f8b5616a404b885b092e1d3a722c4c11c73122427f4e25aa262f526e2c723099a32ce2ff86bb18db180c2fe85fe98b750cca4e4aeb8e9a1d2c125849900fd2a960838a738d26176a514ca330ad9034642f80d0930f1c8405088291c7121163358ba28b6716d42d980968533078c7e040998b36261a04bc0970131026e6e08cdb05fa2bac2f840998136026400a4129867e34247e240438f5220545eb8a73008604a42c6884a82532f5c53980430f521c848ad8b1b04da2054390884b0dde1b8c2c38015154a28a40a84043918221141978331102a1c8462d807f008640fc00a4043902a1c843d4877d066220543908c5b29f22eec03f832f064a2f643d4825704da0a6465987e316fe151c291804302fe0d443bd8043013e21a451d8c8f1b8a52c492581290c02036c30480dd18d937162528baf09a2166c284862b258a4d62636cad71741316e1988bd90f522054390807b1b8a31b43f287e3059a316a6f3c66b174131b61928b7f1966095c6364dc5865e005482b807b0f522a963908aa49a072e8466fc66b1c5129ce3d4881519be0cbc6818a730029340e40a87a90e42340c3be4d4f8b1a211a681ccdf06621ea413688150e421f8c423854518b7316c7d54cb3a11e32cca0e4cdf8f52335e40a884898db1ea458d4c5b8e42507c514941b283d31660758231066e3b3c6368a90988718b463a4c3d9042207c00a4c398d462ee2615cb3f04c23a725edc4c520e92c6e390928a96171c243838b3729f62cd2569cb771cfa2cd253ecb2f168e2e0c5c991bf174928fe36786d1098e14ec00a4a37867e2dc2518c10700fd28be30e91809443182445d8d150d7a1bf40e99414942b28b451d4a0391761af445649f58c5601445ed49f19f9e22424f5c20f04e5278e3d38c8a93bb0bf44e2cca914f1261e3518dc505f9141625f8504929f23248af84510b8d0ffe36886cf07fd1f3e01c803b15dd1dce44b830d11351d162a78cd68d8f184c6cb464da4562d2201ac8bf110e1a547f0868111120bcc177865b1036206400a8745006a1b1ca81864d16d622fc9d18b57110e1a045af869116b61a5434b88891fc20bcc177865b102a2d8c40c881b0cce214443a87b10f7a1efc5b08b590ee64b0c3518c248ee700549f98f5503e653dc0e9810f2742107c78f47458d021a442c88ff90c261afcac686c703a63d5201ac8bf2a064e8c06c88bf110e1a5434088891fc20bcc177865b10321b1c4288875006a1fac297801d003e11ac7224035917e221c34a868111123f8417982ef0cb6206440d86c7002a0f4401a80dd1a6e0d7201ac7270e5200d48e68f5503e653dc0e993a08d8f22fc41c8cde8cb71fa43f2884d08da161c297464d917e17ae4438fe111120bbc3408817188617aa2f6cedf126a1c1c4e245eb9a721f943f486950e4e14ba2bccba524da2dd229ad533115215e445544778c02185c234443b88fe2caa20fc5af0c0109e6050852e808b0d240c48d99086e357a01ac09b0132025c04940219ace119c3c0401996da2e0c82c8b2a802f1af47e84015806a52d40d18b0b002e006400a804507fe3e9c7ae802113d6024c8739241103a28bcaa5879b142a21ac51d8c8f1afa09e451b88b3083e469c44390cd0cce30ac51f441f91663c1213ccf5d006a52d400b8019002a01141ff8fa7103a552c50a93432b6d00d61ff8fa70126439c00b8019002a01144348a3919b6375c40080351f6e2b4a01ac09321ce09e495c88691472336c00a8f5d002e00641ff8fa70832226c34f8dd710021dcca5086ad008a1e0c01089eb014a2914470915713ba261c01a932b1c661e743fc8a1484f3005400b801907fe3e9c20c82791472336c6eb880111361a7c3b994a105fa49e44f14403809220fa1ffc09321ce00844f58791007e52d44368a3917f6336c5208c37002e006400a804513ba261c01a929304c210644a183891ef621541a18dc9073e22643b6869f0bd6072c40794a117de181446484a90c2228ba1cfcda7101a15843b7415790ae214c3c88c1b112a2ffa01fd29303462c2c04990e7004227ac3c88019002e00544358a3b007e166ca5085951a2a)) (q (ReplayFast.packedGroup 6 0x1e943de829d298a1dd438380d90bca09847868b831656046c96383869e1b1ba43de87a5053a53143ba870701b23c345938b0f16b93c3637487750e0e03642f2878704623c3484f8b289e1b0984761c04918951dd601a86e90f7a1e943df829d16c22d2c5c38bbd172e2ccca628def174900d601a877528d2540c626c4f10bca1ba43d287bf0f0e0a7400c80d90d3e31346e888012a1e24a48d38965254237f23bac5e50dd21ef43d2877491fb103c64d40358dd21ef401a87a50bca1dd63df829d28d2540c8b84035aa06179449786e90f4a1efc3c3829d00323c3401a946920761a8c8d34035853a1ba43c387bf0f4a24bc78680190bca22f401a8a9b16c62ef456c8b4d179a106419b847f28d208c4354964d0bda37f41e9898112ca39241d48bfb0e1605ac7614035853a1ba43c387bf0f4a24bc78680190d3e179445e803516c21d0c5a58bc504c251a43098419279217b45ba887b177e26041e98c9b072a0e9c38282b10fca20e47b181f31cc900d638386e90bca1efc01a8b6b167e10641308c9b159500d637487bf0e0e11fc3d285e50f7a1e1c14e88bd066e1dd453d8af116aa1a9c20c885913263e5c4c194690c260e0cb26887b07a6435c01a92d90952145447e4775866e098453e8f7b0ee93c365d88b4917662eec5af833704c242da2f2c92f0dd21ef43d287bf0f0e0a7445e88570bca3fe427890171b3a384c78690b504c23fb477a9147216f29f47bd4fed9fda165437487bd125e17947fc84f10f4a1efc14e88bd22aa042c8b54fed8dd21e9449785e5216a1ef4786829d1c263fe427887bf0f0e367480b88571fda29f4a819146a16b2ecc2ca8b989e1b2e142ca8b809c272ec42ca8b969b3b2d242ca8b449aa32cb42ca8b3094db01f46ce4695974e384c5d445e59a5e164449786e90f7a1efc02b87a50f0e0a7445e8d510c4e1a6434a8abb0b3600645d88b8516922d7c5d985e514d91a6631386e9053a22f477a887b00321a7c62b8c83028e176c2ee869924ad354645e86e90f7a1e9414e87870f7e34bc497865b0d2a4334a624695974a2e0c5a38ba716e2564453e90cd16b9196e42b88530b362e145a48b31161e2eca327d1311741006649786e90f4a1efc3c3829d117a0064278864f16c22d2c5de8bc504c24f2420c9383177e3b7c4438a5f1112227c4008fe10d2a0bbc179865a8c9f1ba43df87a5003213c43278b63169a2f34a348d5116ed3b0e20c85e3128638fc309887b11a20e544898f0c8c9f193c76187070dd21efc3d2801909e21ef414e90b50b6a34bc35b8774a16b0cdc37487bf0f0e22f420c8e3f18520444309946910f62d0401a8b4f100642dc9ee8a5f0b223b6caef86029d871ba43df8b3f2b222b2ea348b568c9f1c1c37487a5003213c43df8787117a25dc61b864f16d6591c56594068c9f22f414e86e90f7e1e943de801909e2193c76f8a5f0e0e13c437487bf0f0e22f453e8b550832227c4018b4f1597184c01a887a94fb25dc61b8d3d12e635c43838261284208c492284dd232d193e5c38b5916862e245c88337046209847bd90b512e500666569469125e3fe437487a50f7a1efc14e88bd0032193c53e8b6f16e22db4aa18b7694fb3fe453e91711ff2193c56587072a864b0a565c0d916c62d346fe840f07a6259476c8cbd0e0a543c1d388172361193e5ba8ba5170e2ef49008ec31c3d006637487a50f7a1efc14e8acb053a1ba43df87a5125e3fe481d92c10bda297c44f8981234e1ef48b88a7d01b2006445e847f0c5a21ec8b0864f2c99458637487a5053a501c60a80348c9f193c54d8b1115b22ecc5a68dfd22c20f4c4b2816902d60e9c76c8dc122c60c1c8d48beea0772dac5e28b7f16aa427c5e64acb96962dd4565903b1779469e5d28b7116ba2d1c84f8ba6a2e32e1c5ac8b6d1686427c5c44a7d972e2dbc5a28b99213e2d6a00cc6e90f7e0e5445e887b0dd21ef43d287bf053a187c7fc9469003215e406c8a7d22e22c9c5968b29164a573459a517181b215e474789d11afa37f43838b0f27a62d02697c8bd1a5e22228b5c14d17762ec45c28b4916622dcc5ca92bb176545565d88b8516922d7c5988c591729451e5af859516b529f653e8b5ca28b027c04e8834a24f104c5b950f585fa2d72875cb410f322db206dc0db012d439e91f84cb25a943965818b6ea1c745ac5b050d59152078c45350cb96fe0ce45b55017a02e2e8285bc4232b0d42865d386a317653f6693e8bb08bdb03644b485ed1bf91ba645e8887111206d443b869500fe0bcc3748850853b22f43d890a110f2221c44481b505e601fc2a7854d1fb20a74b0447458e8a221a850c7b1117a214443b86e9110d0a9618f82a49fe31ecc7f8509b969e1fbc5a550938e26266c102876c887710ec596507385261d3282bc6131e5d40fe5318640a04b123c03f501b8f723a1a800c34b069a025a7ddc8c11fc252acb0446c19fc234e207dc0fb012d13ae27594fc89971b047dd424d8e321d2c43c8395216e4bec12684cb2af53fb6abc8f7a9fa316c47a84fc58e3643527e0c7ad261d3eee361801486a30d4404b4fb7872602d27d3c01f0e4a359a7d1c61f18e53e6e3de887c9eef05040a180b901e50ab615693370f01075e41c88370e06075c37c4f639032206c00a4f5da836472a7aac5b11ddd3c7e30e861102593c5e08d89dc9e0b) (ReplayFast.packedGroup 6 0x19ac2ca8a51138e274c2e1847108fe2db493c8fd727623d645b852798f7a3f5c3148b711e5e1a8c5bf46d18d9e1b44a14526d8d7e049c6b252658cea492e0748ed4a48b037406d52418ce61504717523f9aaa1fd471993472656226291acb730d3e4f6a1f0c3e124671fe4a808c0e86af323c1ab8ad6a45f0ba49c4522b867a03941af522790a6215c2f9520f899622aa66cd05716e200645be81a316e63cbc458861f0c5a2db45b78b2919b2571c0598b4113622dda66ccb5701b23362905cf750f522074699853521aa1af426589ff1a463f7c39187830b1e524a8fec94504d1343619f88cd11923d2c8fe8d0ca3ef18842ed818901f145ee252869f1905422607f88609abb44bc6ae4fbf8b3a482a45ec0e911790016002920e9f13178c7df4c03804e300a53ec79914f90d9e00f83669dfb0cdc8444dc583463e222dbc5ad0b6d087e2d7821e95bf16c477e422186960882348c5af1b8916ae3488ade831316a48bd40ff8b52062204bc0ff012d05e60bc809682e705cc04b417f82fe025a07ac0f5012d03e607c809681ef03dc04b4185830a025a067c0cf012d035606a8096831316ac04b40cd819a025a05bc0b7012d007600e81888037006c0c4412b803604aa8e6cb53292e2e3a8dfcb2d166239dc59d5161945a1e446fa515583ce1bea23dc5950cd211ec752513f8d4a5712898c3511b69435eb088b9ea19b037456b50b79ff22ee49be8b3b26962eb2751c66b1d4542d620c8bd887ff0ffcace8092a13f05d43f34fbfac0e17bc70f95728443090c1104ae395c63ecc04b4f5da9e22e624c3c52b130d3cde81e8f5c82f705ec04b4f339bc203ec1b94f198b2630c21a8c34f06a13bc62458fbe9cff18449894d538f2e4fd255dca411472115c61b8bfb1b82512ca10811f10a621547998d53206a3d2a379c6a32b020bf21a6c6bd0bfd05863878a2d1e6d04c608283910c4e015c0b08f191cfe074c77886f302622aec1a6849925c24cd41ba46f38b4a1bcc77a4ef19cfe0e443138f1903a63bc4a678130a0770cdc383878d21f93fb6130878d2489312662493829fab02746d54ddd8e0e0bf451e8a5f06820d0c76f8edb071237746c74f1d866e3c72770cee118513ee6044808b10213ec620c8cb69e3b08c46fb4f0d866e08c44949638849b32c4aa8879f0e3244fc3138dcb049a43741564ec38c4e21ea730c3e9066e3c72092c12529351bce1c8861b27861bcc78c4df7a3720fa482649ff83c627fa6c9c6231f352c7e3df80d70c3e230c43f80d707260e3c58f40cb8c1a583c065860d19e1313e06b861f189d361e61e87829a5f10645b54ca38f5a31ca628c5850a0d313e06b93b51f6e2c7e70b908d0cfa2c7a577c3931f71035e24f806d01ae1eb44d440d795de068c06b8019194603646288a8b16022b245cf8ba117262cb46278b5a98a331445b58b57164e438ca294c51a58231445bf8b3d17b21adc7ea8bae98a303646288d2f15162c045648b93189e2cb2697c0d92bee0fa470c8f3f12d22ea49328b70994701b464fc62918e931466288b3a852f1df414b884e98a33ad45be95b5273a2eb2577c0b300d9179642e834b0bc929b62668df6906722ac6c388330ad310bc00a4149961e583c00c8c510eae2c3c30d85911352230c3d8887b193e05245aa8a7b15722cfc5788b5323ee2d2a0a4c2610eae327c2d8859102922dac5b08c150832024464d8801280e4f645ab41498eae327c2d28591066e15a40a48f63107207cc65141498b2216943ab8c9f066e15a42d7814909a60b2409386bf0c0905262c885a50eae327c19b85690b621aec0a493d922e115a613087572a1e266c4b98f7b20da57fa0a4c757193e16942d685af029218142698569014215dc38086f903ea29b434e414984c21e1c088814915de4ccc53e8667178a2f0c54b8ad5161a313264fc5af1cc21af400b84d3002a049c3024c51961e583c00c8b0f18a2310c5b14c51961e31446218b4c98a32c3c2d285ad1352230c62187870f622e645c48bcb177a2a6c5888ad929e20fa423f8231189a39245e6950f102e3f32626c3371afd309e4cc8c268bef16c462885f71f71312e70d80eb1b25307e4618eb6961f184c6768395125f230c43d48bda2d219b460f8916905b1b3c9fc42c98b620b24a3b4775905a20bc00a46e984da327a34ccb271c6e2ca22f2c34d29824bfa278c7a51186184c0599574853b1a7c6e8410b8672264a01acb490d462d5200cccad0032042c01a86e90f7a1efc3c3829d117a2e5c5c08b450e0e17945c984f11dea2e845ad8a7d2b111796257825528d22dba00cc0350dd21e945cc8d2f0f7a2e2414e810b0f7e015c2f28abb003231322f2c10b0b4a1a6200cc0350dd21e945cc810b125e1ef43df8057053a2aec8508018821700d437487a5117a1dd408590cd1731042e3ba810b117a4332085c775021600d42f286e90f7a1efc14e8b9717022d145968b6f2af21c1c19f8b0f19362e4c278864e8eeb00d42f286e90f7a1e943df87870eea3b0c6978b81168a2e645968b5b20fe55e43838049066e312a761c035125e1ba43de87a5053a3b0c5c48b99298a00648508c4d989a2f32761c0d90eea00d42f286e90f7a1efc3c387071e1a2e045a28b2d20fe55e47614f0d8dd21e943de829d298a1dd438380d90bca1efc7868b43168e3ec45924f0d8dd2))) (q (q (ReplayFast.packedGroup 6 0x15d62ba856f0cb9479e4418446a3c30c4c00a4cdd90d233749bc4f07987a348c3c14ec39bb21be243ed11927cd1f6e4e3893506820fea05ac863093e426c4409525177a21f41308391016a310428087db2a3514065868a9715aa106462440b5910254943168bbd177e14046be80b507260e44ab0814d18821d0c1ae9549145a0374a8d8591034622dcafd8e130b362e9443b85dd0bb6153c92b8c5d8d7a320a05ac501110254943168bbd177e02d40368e13145a21f467887428a032204a9285011102549424f887c8a0328144b98bbd2a1e0e4c1c8814d0a02310440091b5270622dc78343578cd60d5a43ec8812a4a21f462e951a90fb547c5de909b11020984a9280b5201a01b4afd866b2a1e2c3454b8ad5177e1064aa48a8d074a1e1c52f8a5d07da479c76f8edb2ac653548f140b5816a2204761887d116e1e1c3df95492a35475e1a091d694532f9c301412597ce180c2ff8127024a28a25f3c85b17ce16c2020c4cd099e0102885cc3d109543ae8728bbf0ff65882872c7f70fde587a82ac7ef0ff62c549198bc691bb1ab446e5033899622b2152d411054a27aa0ecd03303b2006a819c0d303b20072793c609099e17fa6b9c3311ae5369e2a7849c80ef369c406807687c328e466d8a41186e540452288e107c13be62a185ca9ceb11fc3ca8853199e08c4119822b221e239471985430a7a172c27480eb009534a64328d2912e9398619b93609c8320346644def866e0fc48198d2c9ab31aa420e889a9567203c9e28e40939b0fa473b46c78e6e4c7a21ec6c718ea10f2363c62d00322df45598b6f0d8e10f459480b30c262d5c5b88e21139a25bc9c990e4956700646f78b5716fa10f4559879f1cc22ca43638a8315f22b046ac4ab39cc22ca46f78b570d8e10f45418af915822acc3d68e7516fa356630f8f2f16fe152c6ac8f9f22162dc273ac43d15661eb4a2a4ab396ea39846f7843d269a0e5455980191cc22ca46f78b5716fa39d45288a8315f22b045b690eb252d39d66f78b570d8e39d45be4e61887a3edc5a08def16ae0364363801916fa39849c98ef923c22dd26f7c0b30879359e8338096938b271498646c7887a1b1c5b78caf8c3e31d2642c3d108911b1e21e80b30d8d2f868008860917f045407086d18b8e3c9c09f46c7887a1e945ab8a8315f22b043688b710c26415c3638b7f16fa19ac5b98d7702224b04ab891b88da32f843168b290da22db45ab8caf16fa22fc06c811b190a3952657c5b90cd62dcc0d1929e97c31b442c985e316ae10f45418af91582365c5be866b0cea19cc5b981a316fe4b0406c9055228646e46fb825703f61c144b48edf13a61df46b386f71002113ca5b889921b61b6a368c6291b2e1b445be4b03898e16b435985fe8da319ac5b981a316fe2d5c21e8a8315f22b0496080d92c0231248dc8df7275a16f412b893504462ca4382877d100222647728b4107262f8221ec3fd087a18b467686d0887b1b4421e88db8c2633b221ecb2916da32bc5b7805516ee01b45b985950da22dc4ad684af136217c45a089d113b257a46be891d1f2e2d5c58188db01d610f48f44ced8f6231ca657cced16821b445bb87b1246a22dca338f2f220232bc5b6862716e22d5c6f78b28a46b48d45ab88c3195f1b443d88b7719da2d048808caf16e22db409889b1165148d600c8b7d16ee33b45a0826120ab2dfc5418af915824b046244ced8da21ee47d14cd98e3a025a368c6d119da22dc3df8cd88da341545948ced16821b445bb923516e2519c4d88b6ca46b22e435e8d15254e51ea82ac6d119da187c5bb8b7516821e34383868b16ae4d3493e93931cc23c3472486670b224a12676cced16e200645be8b7f0da22a0c57c8ac10c3e230c82a87bf093e21fc594838f0a962d5a82ac8c30da2187c676801916fa2ddc5bf8b4104c248d43de905510fe4b0452f8ee51dbe2d5c1c89506a46b2ddc5ba86d10c3e33b45b88b7f0e0e2db425794211416265478a8b730b4e4954846867d2c95415646186d119da2dc45bf92c11b920bf491a4ced96ea2ddc6768b410f1a1b445bb8b7504c2415434f947b18ae12940888d8f141a3e5c9608388a0ab2ddc13086d10c1a16945bf8b7524f2044430184a520aa363a93ccb7704c22dfc9608c6f9cba3722368cb7700da2dcc3688b7f16ea2dbc2ca870715062be4560801916fa19ac93c8d550ff61fe44778c0d26ee297c9468dc91bae1aa463746d18da23c8e45c88b08da32dd40368b7316de00645be866b116e2db423f85950b861fbc4e18b791b8226446e888170d3e22a43208f230a164c14368527d80322df243ec62710f9489e31394988ecb21543b28386a1cf08ac91392ae9ccb163c94546c396f200643618e6516e2068c5b9859b16f622d4a81858f01b2439c265882524fa2dd49458d5316814a2e3e08fdea4fb1ecc42350e7aa062d5c2d58f7516de52e45bb4e658d8622d435e9473002e18442c7843103aa3992361c01916f61b0c1fc8b6d16f222d400b94730d7a068c5b98f7501b24cfc5bb8d150e1e1e3c9cf8b6e8d8734ec00c8b7b07f22dc40d18b730b3622d45bc8b5724fa14d406c90e71eea482c40e86c31682348c6a9941116e949f65b78b6d03462dcc5bc8b770e1e1e3c19b939e8163150c0584f798aca0c0447b408b8b2a190c3208f7902da022c28c527996de) (ReplayFast.packedGroup 6 0x1af44368a41186e513c4538017105a10344008015014a1da43b581b9095a099c87543e191020f843ed8a9d2a36068cafd85950c124032559c76d06161da2510c41d2c650f8626d80871102032ca92887d1896543c6c591e310ca12bc2cd859d0b3e28ec5208a392bf6342c6888c3719b6068c14d95451b721db4a8d91b51c823e443fd90f324660fb41f088848fb7220406595250bc61f6c3338a9d2a36068cafd8595201a28848f64a9d9102032ca9284db010e21f44338a4511c228e45fd8cdb148230dc42b8c4b2a1e47a420c8e411c964d8455480a50bf6588248dcc4b09b6021c44080cb2a4a21f4a87886d148230dc7209545148a23845218d6b1472336c6c591e9162a2efc60692331566257420e81eb1136334c22547db90ae136c04388810196549443e8c4b2a1e362c4338a41147234b461b8cdb17f60fb4aa287db2bf6068ca8d8e4b00ee4d8482a8bbe8fb72204065952509b6021c43e8d2d07d231044338a3b1a160ec41a488570b2a40343ed83e918820f4444080cb2a4a136c043887d10ce290469e8c4b25c204141c683772136088c6328bfe8fb7021ca878c4b1102032ca9284db10fa219c5208c371476342c1d88a3917f6336c6c595f70fb6546c45d94448fb7168c2d088571c963dec03b935b162a2fd2065c91b23c6032c587891b23c6184c44080cb153a57ec48d91e309b6312c678909b0fb6169482b8c6710ae31741f68c6f2a360ffc21e9591081e059c8c54c6f883247bc4424c6789b6246c8f1888101961f6c82b8c4b21360984afb80872a1e31bc63383ed03da373c1ff951b083200ba82bc5a5010e199c7e493ab2ade4a1caac93de98bb1f6c06595f72136012404384db029a220454e95fb1236478c625950f10ae16842d190572a360ffc21e8255094a317282bcc4b2136098404391e92a923dec3f7897715ba2c5469e9037a43e0a32637c8811896426c13080cb2bee2a74afd891b23c6021ca8791e918ce2efc3fd8dcf07fe546c0488419101e2034b1086a9022e31ba6e7c43d28d6326a633c7db010e136c0a6909b11022a74afd891b23c6312ca878d8b0fde2b5458695492a360ffc21e90a52b220f6419f82551dbe45ec70843ff916e087441683fe8fb7032cafb909b009222046258a9d2bf6021ca878d8b23d240342ca866b117a319c5df8ad5161a1fdcab18e33163e11cc3ed93fd14091f6e4408a9d2bf640343358c4b1b16165406595f723d2426c02488bd18ce2c34043950f15aa2efc3fb87db13be136c0a694211836534c25687cb21d619040e38644963f2c7c92d4c678fde1fec23f930115ba2c547198b1f8b860d041a189c91812344453540cb9236478c30d80cb188225ae4618dce8197312c04380b50f16246c8f1861b09b6543c58f847108fe1cfc8068ea10b4a032c2ee896b2136037469e8c6709ba3fb258fc3e91896021c05a878b1236478ca878e490462583c84d454f80f616342a792b2953b246c8f1808700da4a544d4491b89b6312c043950f110212bc54e95fb0346546c20c891b14be3b6ca108b1f2135246e44081a32a36021c03685a711361a7c846867d12352a7662584af010e543c2cd88c3153a426ca1089b1140a57dc4cd8337231a310254ec59b1102312c25780872a1e127cafb8e4f13a2274c52f930d2a36571c8598c408d9f1b3c54e4ee58fee401c54692ad19e934de043950f189655146c591e921d64154a698bbe99c750cc9cc4c558ce240da625c0872af929be2cd8bea931f0cdc69b958e810f315444080872a4a312c627909b131e2074a8d8a6f1dca310262ac881131e20744bd951a98972204afd8881131e2074a8d8801010e549420c889914ba342c5378c4107d23b9473b8c55213640347db95f694df220404380b32a49263e44080872a4a263c21e8caf016640345388c412bf619ac5378c4b2bed29be4408087188654924c7c881010e54944c7951b084629bc62195f694df22040439525016631041ef8caf201a1e9421c89a923c5263e44080872a4a1e940d195fb195e02cc82b9257201a310406c91e3087a19ac1ef8c4319c657da043c881010e546c40e92572a72103c44080872a36207492b953907b20cfc0d195fb131e26344c58edf1242342c4bf886707620ea43c3863b1ba9263e45d8881034657ec4c792572a72362c8f4918f0bf630344968a6f0f0e219c51d8a391a162fec1d888830cd6366c223900d0222393408d8d1523c5495e45d92559fc63afe26588a694df22ec4248847064a161c8478ebf2a71263e05283ed0ce2219c442878714ae21244709404810f106404380a510d124fe1f68899074a29940cc898e810f32fc04346eb8656112a043c41923d2355c0438081010643aa043c41910d21bac0434451a8be459a043d1e91b1630344df8a6f125a38cc4f488cb1b921a7c20c8d57113221a451d8a41147229144cc8d1117f623842288089010e2aa4405830b0602215c19f834306822efc1c48445089630240b68111110607bc09b811b23c61abc6b28645275e114c3ca84e888a322044348a4511c228e45fd8a411a22372434f84191aae1d5c6c591e921d63e44354803303964d848f195fb08960e241a183410b5a11445fb93ae88a300ec7198c0d127e30244df826914de1e6c14084e708a213a291ac81d18652a662ca847f153147a63fc87f5177d)) (q (ReplayFast.packedGroup 6 0x3d1c59b43fb8cd60fea2e7c85925a23e5c252900e8a9f4cdca0740cb887a032c1db86290c5a187c0d180190a9e173c5e88bc7176a2e2c5cd8b3722de2d94ae389b1169d173e21e85cf067e153c309861f0c5a032c21e80191796224c09683d915a6103c4b9897f20a6266a2e7c0cb0c26187c314862d1172173a328cb3101d62e522e7c70f0eae224c09681a30b9e1b54494899310b219444e18965122a26547cb898310ea3e24ac5869f115a2094411801503721a645928f4716851a669188019087a3a1ca1e88fd081e39f46cd826704ca4df45938aed16621a6408e90f9225e19ac64b82db22c91b5619f843c8ca31d5c4c989951f121a7c456880110f21e1c3df92a11685173e21e8893025a15a6387943081970edc44986130c3e04b4314862d1172068c5c18ba317262cbc5d4854f174e1c3c2b480cb043a10f48b78b5d203650c45a3421d9172087490745698c2622e45d686d51155153e45c8d3285470a8c21e862d0c262cbc30f8b9303462e8c8b780b316b913b66dd8bac854722e414dc8330b9e132a061c3d11b5502d62b488aa810f187c7979467195e230c1ff8d150d7a18c4a3d84d312ce10d40e98a0310721c02023c881008e549414d951b010e0a8cafb80b50fde2c5456e80c3275e362c20c84ed18823c7458b909a89db22040239525054657dc0618903275d0a8e09980c3275e220402395250f7a021c14d84ed0c2e230c2c78dff10fe214442382a3255220d2276c881008e54944618881008e5494043813301864ebc3de858f0c52214443f83b185464ada14dc881008e549445b80c311624eba023c0c31896021ca878d8b23d22204084951b034657ec14d8047213651749968a3b1482342c4cc8d3d186e55142a783b1201a19ac2ca8e771a823a9476a899b05d238cc03588cb143a268c9ae8453180612140ff92190fde4bbc2af8812876313b44408087008e4cb451c8dc105360424a8d81a32bf6030c9d78c4b23d2163c45d861d0762199c37c95850996478c17c8c970bde43aa1d8c0c3275e13b430e88810212546c45d8133010e011c9968a391b82290461b8d3d1476342ca2e909b0536068cafd88631896543c8f48d2d1c360ec41e88c41069251148f18c970bde43ac977822328dd17be2cd86a5023217ba276c29b0a9e021ca878c4b008e5174440932d148230dcaa28a3b0212546c0d195fb01864ebc6c595f706ae403431284ec8a9f47a40408083010a43aa276c881010e011c9968a4511c228ec68581092a36030c9d7858f117613b462083e91c36199c37c87030996079c41294ad089913b644081092a3622ec06193af0b1e13b433386f9099620947e588a889db041444081092a3622ec06193af0b1e021c023932d148230dc69e8a3b1a16517484d8c4b2a1e34b41d883d106920ddc1118c1b04c22004a56828a83e31b3ca0493250029011e06193af0f822204084951b034657ec043950f0b1e22ec7ef8d73108e132c4118ce3002a403433585951c523104023861123c621a476a94591476037419a8d0b110a0ec41e8842f078e418c1bb404791020424a8d80c3275e1f0445d858f1fbe132c4238823002a35cc671900d034657ec2ca88011896021ca87870103ce07c40f9807f2bee153c434850909fe28ec5208a43008e12944cd8c371ad605041bf877085372204084951b034657ec1f686711a61042643180c3275e312c043950f110221a451d8a411472342c61b8cdb02121e1c01887c100ee57ec84d8d591c5a34da084c0c3275e163c4348a4511c228e466d8a41186e312c043950f0536426ca2e810900ee34dc20e80331132112c4008a888213021c14d945d1102030c9d7858f10d229144708a41186e28ec6858c4b2a1e0fb46aa8885201a199c33881990c3a57ec2d3844d064a212c4008f130ed21a7c252865d021213fa14dcc4b10d228e466d886f148230dc51d88f9010e543c6c591e90ca21e245df8b0d2a3e1fdc546900717f2107414d8e3321d64ab44a8855d09da358a14dc0c3275e312c3288789177e21a451c8cdb1476342c803858f0d3e22041f68d55110a403433386710c3a1becafd85a719f60a6ca7b465184f6312c4348a3919b6290461b80872a1e01dc20c8c4b10d228e466d886f148a23846c591e9231e02942fd8c0d21d62574280c0330dd50f8625f8e388537030c9d785b900a20a6cab08c41177e1fdc043951f161a2b54625950f1b1647a420c850122860e9449f8265229d0a6e082838d055e5242061c7db1102546c1f084db010e032ca92887d1896543c6c588651476290451c8a451242323c61b8cdb11c255140618081083a00cc44c91b9113646d462086a92bf60a6cafb8651201a111c23f88830b850a6e3ed80871102546c51c8cdb0186107444c91b50ff6312c54680a51235030e6258881019654943ed951b1472336c43784db010e21f4a878a41186e3904aa28a3b1a16030c2f191e921d601641f688850ce224046e440c38fb62204a8d83e109b6021c065952510fa312ca878d8b23d2478c43284af279628ec5208a3917d612d46888c3719b6370414d9093156654a467a8f911e9240bc5f780c3136e232428d847511e91f6e1f084db010e2204065952510fa312ca8787db23c62a7643284af148228e461b8dc124ee3d223edc8bb1102136c04380cb2a4a21f4625950f23d2) (q (ReplayFast.packedGroup 6 0x156429c8b5717de0f5445045cf96ba2d9c5af81a316d62cfc57a8abd16ca202c404861116b201243cd886d1472290c66d8d6b0b9d13c65af8b5d08122d9c59f81a316d60fe46978b2709e22c0c5ac44f196be2d740d18b6b15ea2af4024879b10da28e45218cdb1ad613c45b2880b1012173e44d8e09120113c65fd8cdb03462dac3ab8af5157a1f1c3908f83066a40d49ad88d889db29c421e4409881213b42788b5c89db2c9c2768caf16b513b608d85b90b2601cc5b58d2f13ba2d7c538843d1b364e744bc8edf0e0a265452f85f11132129440087a50ef510261ca840909da29a45ac44ed88122d8c5938b3f1362236c5ae4409967e2d8c1ca8b2708122d644d88b5d0873184c4974409872a10245ae86171f3510265b18b3f16c21e3460a840900da451c1308053164e046c7b784a5259510261ca8d93167e0e545b18b2716b226c45ae860d125d0fe644983b79a5e33021a6c7791a562b7a190c5a50c264962170c5a50c264f7c30186bf2872259c24e85dc857f4ee402242bb84262182151c1b10795021e33888ee80e7021c0398cec810f021c03988b91e5e0a8c4558321104620e420480148547021c14ec82509950a4e19088a4810f22e47e6808682c3259c2694087810e22e492a807302c21a2c797887b071e3c8c0d18293016610f419f81a317662e9c59a859b1cfa25cc82c829d28f10a4e21e833f0f0e1d5c3838019081e381c14983d9081e1c1c3ab833f04c24e04a18897312ee196c4bf8d3d17462e0c5828acd165e1fe41d485a10b4601240b3903685272d245928b47043b166c646416182c222e410e82931f9a2e9a149c0731e5e1efc0d18161043a2ecc2cd88b924aa10f45b183d3081e021c5a685ed00323c344c08bcb0e0a543c8d890f8843b021c3838f23117201cc7979255087a08745ac87bf167e0954a1884a5095e16441a68b5c843b01cc79787bf010e3c8c45c807310f63cbc10e816124aa068c1ca801905460a4c35e8dd128f225cc02391768547068c45c9255087a0aec039887b0b2216542cd82a30d7a280c68985ff0c6210340a38da90bba2b3c6ce8a7d17010aee5c28b4914fa5642151cb832bf229f45a342938e0e00647038787087a469c49a8927133624a48b88981185e34f461b897312ca12bc9508dbd0ff247fcaa2864d18d22acc1158233081e1bdc7628167217a303423a90a708b5087645c925501b105860398c748197011c5e14087810e087492b882324d1021e852843d010e00645e1956116c21d0c0d18bb1152e2b54586807311723cbc75b8c750f7e04cc5de8b4b240225cc76f8d7d12fe39b44c68ea10dce43e476281fd217a059c0b4816b1192233449689550fea07bc15d83270885021e065840d117201cc43d838f16961a2c59981a318ea22c45de8b8704c226c45d283ff010e1af421e8e131ba20cfc15f8bbe819736ec5e183b7008d01ce0b080b305261c0c06c816129f6032c20688930c26187c0968629034601cc38282a301b210f46468b8317462e4c1fc8ba88547224c309861f025a18a431681a316622cb4599843b24b619ac00c8b3a80e70a4c0b08703087a032c20688930c26187c096862d103a1e943be825700e62ccc5858c9a80e7032c0b087a5103a1df418e877b094a0064149870301b253ec21e840d1126184c30f812d0c5a01cc21882e109da0f4c21c82a289db103496b843917590b865ae90e30236173a149c1610e06032c30986290c5a22e47569533072a1c643cf881d04524324149957b19410586381843d0c26187c31681a302c22e8c5c98b2f05c22d748b7801917590b8630981610e0618b4597861f1726068c5d186291706032c2068893025a22e42768a37087a2e9c5668a8f160a19ac9808df120362d1c024879304c24dfc64d897312ee1c4c6478d3d07f60a34170828e87f32b345478b0516ba060407583d31c3225944b68cbd132233ac76283a70b8a171c31c863d05660adca5f41618e0610f4065840d1126184c30f812d0c5218b445c81a302c20fe448b897313a23e2400c833f0d32406c9be8ad3287a39f4ac586d515da2cc4350866b274a1c44239925a8d33224c096869916862c947a38b4c8d3310f419f938087f325fc0b086130e0610f4065840d1126187c09686290c5a22e419f869917122e6459a899b0fb62f1ca57871707f22d3480d8b6307a610e21fcc11b03462ecc5888a9b15b20cfc0248c2d12f235ac4ca813f21724c1c07580e11a1a2d8c1fc83d917951f6e30f86130e0610f419f8893025a266c38287db01951a660b08703087a032c44986130c3e04b4314862d10660cfc4cd870f0d3230d459b48338e361f6eaa384cb1ba105863098703087a224c30f812d0c5218b40b08b87177a2ccc2578c351c9d0586309861f0c5a18a4381843d117220cc0b08707112604b419f87db116e51e20b0c893025a25cc4d689d1140a3e2434f8dd10d32058473e8b2a82c348c47c48707095e1e2c2f88ab31e5232ac0e58f4b107e23a4257833f02c2393c0254833803210f4449812d03462e245cc8f5d08fe0cfc92d88332a1e274445bcdd10d3e3e22419cb99191e538433388871eb91f6e4e88703087a224c309861f025a42b2381c0cb085e10b400a88b909964fe2065c21d0195153e15680a1013a153a156d0df05591b565c28b59170245bc59546999716) (ReplayFast.packedGroup 6 0x1f403c869c97c74d742e4436b83460c8433387bf0cfa01b40598dc50c5a068c5b5801917b229c48658ba1167a03ac1b54bbf8f222d52200c40106ee037403185ca83c339cc65a81e102552c7e33385e0962f323c6228754962b1c341a28928962323544778925119a114c9ae42278cfa060c1134197832e066c0a14b0f81f21772586c01f0e5215ca585c7f51dc92c0e7ec8b331d522e92276ce7d09d9281ea74880f0836281a56fc1ed07da00ba2c4c589092a1422565d04b17251ede3db8d1c94d3216c83c80fe947f0d4443046f18de24002452c5a51d260112120c24100fd1bd69d58fc909bb051c943436b887a0f7c9b5432196aa0ff45c8801911862f6437a8caf0c3e2f343c984dd02622cf445291010b4a33b443d8aa5178a1c1c51f82e1094a0c8412a836b087a01140234a3f8b1a28fa26ec3fd17222d5437a8caf179a1e4c00c8bd916d63e8c3d88bc5046213745d784af1e4228146be8ea089bb2dac37a85a5195e2f347d187b1178a1c1c5aa823107fa2e443c9861f00322f641f4903b1c9225245028fed09ba3c8237ac8c30dea33a45348b6b00da405c5e686f507fa2d546768bc50d6e08c43838eeb232d29a65d0801917b201b45dd866b202e2f3437a88c307fa2e445aa8b2115562ba45348ef519da2cf45e286b700921c1c45e8b1f0ff247aa534c8c3174200645ec806d177619ac80b83fd17222d545e68793175e22942578b3d1b961ec435b8ee71e411bd61fe8b9116aa184c3168b3d0dea2f343c988a48deb2d541fe8b910c5a2cf40248613025a2ebc5d087a501662dac37a80eb0e321d2c238811b0da1291e07c85da93b3124489848a5975e41bc5d7811b095e09847278f6f13b221547cb88a4947f1a3c959495583b6006a493c34920f22b8a2b9c7e50fd615cc297491b8cd6245e3518c229207028404e86d291eb18a467648e991262d8c5ae8b5f1a5e2cfc77082fc9173267c242487190e2479245bc0f701b522be04b8372914b391c5d7483390ba1c9439180972a1109c642d85b10ef61df42678270906328fc73947db8b2a28b2381c16301b5008e4bf80228dab10f41e9833921d91a666858e768d173e446548e9a8c7b04d4a5e45ed8e461c9404b45af883a07aca5e4119823242ea2a9cad916222a6c20c8f1c8a73184c2d793df0c061afc4b3450d902a1f92278c0fb01b511f6396886321021e240218bcc88ef0fbc17392b487f7217c2eb43f99ab223dc995927e86eb098c1258d450bba0dcc248900084c7098c1ba439f8d421a947a543618446465a188c71d17c509ce38f8cd884c721745f1900082ab2cfc2048b6704e62d8c0aa8b6904c634bc30b8bfe84c705545b4840904e62cfc5b38b630f2221ac51c8bfb2b22098c5ab4155967e10245b3827316c61e441308b2715ea29fc55e8867148228e45228c3719b62fec470959116ae05545af81a316d634bc1fc839f10de501c0529157071220046e481170d3e27841b08b6082ab28e46e08bfb16ce098457a8a7f06222d7408d859b26b217bc0aa43119472336c188869f0d7a37245b5431196ce290461b8a3917f60fec08b8113022229144708a3b191e1e441308af514fe2af423b80a5070621541a0876d183612942b1831116b616943034311a2ae19ac56b9165026a0c4223bc40d1a5e22bc400950b1e5a2d921fdc79104c20e241c3840d1a5e215435e9011183509ce2048b67164e2cfc57a8a7f157a11f4278853916d221a451d8a39148a323c685899919b623842f68b5d04e62dac697894328b637246ac8d57014a455c34f83fb02220e141c48857068609744788bef124a3034464816d0cde143432243fb95ea29fc55e8d6516b20fec6808b5a84e72cfc593840916ce11f4278853916d221a42f68b5d1476342c1398b572726366c73b81111a2a2d6a139cb2708122d9c23e853916d22cfc27888690bda2d7435e8a4511c228ec6478273022218f2139c553164e2cfc57a8a7f157a1a645b288270e42536c619840d002a291c8ab847706a209cc715868a8d33154c59f8af514fe2af440e88af1866103400a9157099e1a64303827310b61694345c1f922ce2d6c1fd8b588c7b2d9c5b485ed16ba1af42a9868b16ca18f41c482570d3248d400a46999062133c3c2871927991a2e2a988270e42536c619840d002a0e2412b84768c7b103440e8a028bdb28e46e0811b0b364d6478785ef260e29e4252869f16d617b420690708bdb046c52288e115ea29fc55e8389014a455c12b825d26862fbc9218b648a7313c423e8b270a722d7408d8e7d16ae0a6c5b58d2f13b90a6e45a829a8b9f132c05a453989e211f42048b67167e532c5b583f91002173c5b08b6b128634bc3ab8af514fe2af429c8a3919b6355c6ac85ed06163d2c46c91071aa6185ea3480d88bdb507456545cf918250449d18257283a2d5a29cceaf118a2d646c28b6089e310246848b6688fb10245b38b3f16be11f46848b2702362d9c0d18b6b07f220046978af514fe2af482089430712215c1a18257061621a451c8cdb1b8230c47c885f117de1294464878325364bac5ac447d96ba10245b38b3f16be068c5b583f9100234bc59384f10b9e1c847c1847d22ce2d6223ec33510022bd453f8abd00921e6c4368a411472291469e8d1117f623847bd903526b611f412b8785094a133427384e506a2))))) (q (q (q (ReplayFast.packedGroup 6 0x46dc57e44d18f3e1e8457e878716321c8405380ad10d6290469e8d1122a24454274446790c216c4233903109a11bfe568937915991ade35586a7174517e65ec9577222515d638d95bc86d7001c6fa43218e424c7203ac7270a5a58d403a4305860a19c433788f2860b22141f687f911e50aae03f94331ac106f67748a38830f061c2ba86290555061e461818706423ff40c383210f723f9459e8575037a184c5d7811b00322f645d08b91071e2dac19b83e91ca9061e2ba8ba106421adc0c387ad060a0e3c1c98e7116d62cf43098337175e4b3c1f483d317b248dc5bf43058642061c3d685750d6e2e847358bd91186127c4a082ab167a2dac3098337262a2eba0c3c575030e2ebc30982aa837b06f419042ab8642230c1b541878aea01b480b8bbb178a2f343838b910f161adc5d08321095e0064461849f0f7e25045ec8b3d00aa2dac33581871a8627f44e1822318c61bfc155418786420e4c0c38b3c8417187c6764087a08e3e72002c02911e628647198225221e03944cd80052259001e6278087000e35f41ef833906ba37345aa822507b62afc57480290416342c4428543033a23549c589e514660c1433b871524d5001e62785f9010e2f5c13d80071afa342c1ef91bb1109021e39a8d0b07be22146be8be5010d1cd668585f907be22142a18dcd05ce00a4105897f06722b8420990f91b6607f40c988f311aa38cc50c89e50e6a266c88788e28e6b0b9c39a87d10ff90c166e680291a160f7c442854305ce082c71983391466266c8879190810f46ec003c339041637340148d0b07be22142a1862f1336164417388f312b225fc6be835d0b7a4644043863b000e2b24617830497cb373468582e707be22142a18029041625fc6be8339157e108c6d9835d23764e2c63285bd18cd021e6e68d0b05ce0f7c44285430052082c5f2808698cf18ec8c84c6592fe0ce44cd84230fa243e262ecf630fc92f9668583df110a19c42a1820b12fe0ce45f2862f133528ce1058d0b07be22143388a332ac530be68585b90fee0f7c3f788850cce150c1058d7d067232e4634835d237633dc8c880dd2ac611c487b85db127618845198007006e2ad461782369467150c105897f07be0ce45198be51335313e6278d0b07be22142a1820b12fe35f419c899b197246ec23b938927161f448424a338e2e1fdc5194c4f9a160f7c4428543041625fc6be8339189e38dc65c835d23760b9c2de919111de2b245f24c4f9a160f7c4428667117616e462786bd0c12345437e81d3282a48ea627cd0b07be22142a1820b12fe35f419c8e37197246ec173919111de166c5668be4988b2e5c3358bb098831c1c5d24bf395c22a8c5f94c338e365502519c97f21ee1f445194be58c76441c0fe8f86946742f41d645f980e617e2317c2e7295230ca2fcc1510c9a15d6625832082a305443268d0b07be01cc5dd8e7717410dae3df81bd9ce221fa0a8c1bd0c9a35f41ef81a306422f943d68c4f146637145d08b1b02a209b42d9415183460c8462793f70f5a0dac40a8fab0aea563ca5a8b3d23960544317852d0bf128ce326836b1afa0f7c19c8a3297cb19341b58d7d07be0ce40368a338b4e31020decced037a28cc30f806c946706f40d1864d06421ee46be871923f127fe51989fe837b19346768073191e2eec30f86130c5a2e8433581bc93cf088c7e2464d92fe342c19c84131c3643e46d982b113ce1cb40238c450a1a19345cc806d0e0e2f945ca464d9a16193419c85a71c36199c6be83df1883187c81085da8c9b342c70d897f082643e415889e70e5a011c2868db318961cb46be833906aa0e743268c411bf9312e3df8fa2988b35f468583df067216e470c8e77188a01b4286c7210a1931166be8d0b07be2204326849f237d279e6858e1b12fe104c6d981930a860ce48d7820b1afa0f7c4408cb918d20d74479822314321ff43e38047224a279c2dc85bd00da428c7ae49e79a160ce44bf8413235e386c2a1820b1b66064c6be8cb911e628643fe90f90fa201ac4f388e39a16386c4bf84131b66064c2a18339133618ec33b420b91c62c64105844980e62c82105c20b1602238c58c80ab0152342c1ef84131c361124333898919b6311406e913a988b3f2458282fd1c2e2c22471cd7d07be0ce481088e298831c1c5f2c63b1335238e6858be5161235f402e80590106021402d808111c6587c1058b01067231a439a899b0b3631045824be580ba0164041808500b60204471961f04162c046be8d0b07be169c44286670bb64d4c2388c6910d21cec5208d110c3a4a02471c20b16022f94584922515fa342c1ef8f0b110a199c05380850106020402e8059015a016c6be833906ba238c06e87050e321c6c91d90ff2c422c143c784af100636c25f2cbe50b362c141058b011afa342c1ef833906ba0374620d26324752f9619c899b0e0a238e1058b011afa31a45f2822308e2125c3a6878710ce290468892808417342c10588e2986b445c3aa4c338e6a49ba105c66b1e16020c040805912fe35f41ef833908460d7487c8db301ca16f40b7899b124a255c1054c2f87be0ce41ae80dd18d2088c70c9299157e390c8bf8ac915aa30bc4358eaf0f0e1e4456291a315b130be01e8a411a2230bc56284970c3a2c7e58f8e1a985f1e6c272445588aa4522106c2b70419308e3388d2c9807) (ReplayFast.packedGroup 6 0x2b842718ae506fa1e2456a879115721e3c562803115a2003c2b58ac917ba0e8c3828249157a17a42cd92308bd300c4568859b2ad915ae2f182830cd627446478d0b1d3211c43aa82491c362af2271c37d0f122b543c88ab90f1e2b141d88ae9001e178c01d803d1166221ca11870509c62b2414189d5186e1dc440088a7108e22a442490d50ad64782271c3a3048e1a6a1d8c03115a2166c01c803d0d4617d44ca8a43230e00f40188ad10b3600e435185f513a6297c2f186ff007a00ec0188ad10b3600e435185f513aa30dc6b18add06fa003c2f187571002230c2708ad50f161e345628ab90c52163c24f887f0762213a270c8c30e365694423858726c61f8a1bec03115a2166c007803b006e00e401e837d15c224742fa89d51a2230dc6c7876d0ede2b5438288010e9611c446188470afa163c2718ac486fb00c4568859b06f900c60188ae1007200f44cf8ac509c217a4564499f807600e401e878f10ca290451c8c371b821db44298f4889c300c4570803b007a489474e8ad480631d5c0368e1701ba19f42d3801915ca00c4b188abd0f9e347c95f403180da385c06e803b006e00e401e8ab526d204fc42b8fa91229003e3ab803b007a1e1c0188ae109c22b546c78a0b132a118c564899f15a2003c846499f80622b8401e803b0f0e138456a8d8f1416265401c859b0bea247635187c380e6061a270c0310f622b82231c5e3050511260828afb015601441c681f3200245e40ae40318eae218c0188ad10b361e1c1becde32461094642d871f0e3a2c3a09dc3412b8502b6229899f136e14643f7848481531e9c6e983131a65029e02c8dc1226e047466d8f1911361dcc1be9252811b0b34162817f02ea148c03f408580322eda041cc3917590206339909c80bb046c1c3838910ae0734747402580b20094906804e80b701640128037181d01660468af114662c6422489cf161201b430f805915fa1f0c50c4059939e2c245198b19089201b484684711c2e03742318251160a0204041805b010a016402e90ff014e02a405684af09c226cc48e811b027528665198c731631273e2318251160a28cc58c80731642271608d89c488c728cc58c808d15e2127c57643938726489a128ca331632023457880a9139e0e3c1c98af515da094458e948f160203ac89d923715f109460468af114662c644e7838f15ea0cdc1c98aed07d209444c6898b12d2342c1ae8e1901ba2c042318fc8939f273c51988c31631273e51989cf163111265198b19089202cc57a444988922c8c5828a19163a28cc58c808d15e202a420c94bd1d22262c4c4811b0c9a336c5768af905fa3edc55f4b238892286458e808d15e228cc58c87ad0c2631c457a833716462c04aae8250964711245198b19011a2bc430987ad18e22bd450c8b1d112602a42dc8b230cd62c246bb8a7102224b047484b2394662c640468af10f5a184c6388af514322c747e0936d15d928665198a18889328cc2248b18955f216c86e85b0946721a452288e1231e10642078b210b9e2be2010c85b0041252e61e94010029173e45d92571fc6208c2e7474f8e9e4602471c2730bbd13460038cf286f73b7c66d8fc70eba2fe2147c17900fd02ae10980aa8513199c71d83a484272c8c11d80fe815704145918245292102361098b190102020c02d808500b2017404690ff0f2221945208d3d0102020c02d808500b2017404690ff04262c643c880aa84a30fa4a5342138426463c20c844884270204041805b010a016402e808d21fe2634109894b0102020c02d808500b2017404690ff015702ac053951484271e4c1fe8afc811b0214041808100ba016402d84d12c420a2419a808d15ea084c58c8019163a0fa4a538a33131a088c8264213842644940468af505120cd41118251163a0fa46c094a684a30a24109879d10ba1d2c46087448427023457a828904f631941098250811b0dec144834915f20a3c05580a9081e023422547818912175a147c28904f61e1c3cd86f115f90a26144878116320a3c111805b00ba0204041808500b2313cb0f478189a2016c02e80810106021402c82892c3e016c042805d0106016404096210fde30ba144c28916321e7c38c80191d122c7457a8c43195e26a45768b01160a0fa46f6898d294d0a261448afd0f360a3c11188e285130a2413d828f0e321e843c09075104227aa144c289193e2c62144cc951602131c5828593094a1c6414782230156029c4348a41147234f466d8dc1051217c412b9411155e20047d78b20851f0a3c57a8be51632319602d808500ba020c02c8081224a587c1188c4f8f2e238a5f2cbe5185f006458e4be580b6021402e808300b202042688a332c412afe5388b0894670214041808100ba016470a90e49433006458c428f851e0dee0598b18851f286406e805b010a0174041805901021344b1080ab014e02a4519961f0f2e1c244628a411486291469e8d6b11c20a3c0a18aed020a2c048c7837b08324e7c7854a338e3221a45208d110ea61d3423887870f424a0250cc869148a238496f94a693fb095c58d44d18a1a1344390827b16360af4a9648e390ce330c8a8473585de3f82268c4d10f4a2c62268c4d1148234f439a44d180b601740408083010a016426888c52c3d1cd63c380ab014e0a3c12b886b148234443c38721014e02b440a87a70f0a)) (q (ReplayFast.packedGroup 6 0x21fa3afc3371ff21c1c49489f7198e2c022a9c5531779196e5e58bad216a2ee45c786f3173d020e38382610cb612bca108a05141635c44ca8cc71c9e2cc420c8a07189d017e00c856700be020c3518a9318022d7a2b3ca8f175a30045ae405f8832006402f8567113655ac52f8a5d16be2d8c53f8c1516c227ec76f89d31a16166c3fd85f500b224f41c4875f27fe1d022b3cbcb17862ee45b487070b360cdc9638e3e80bf046c431805f0832006444d8a5f1db632a46008b5f16c630545938a3d093e0ff42b34ca997962f0c5dc8b690e0e166c86c4305a04636aa09dc7071479003e007813a814f003c053405980b20c12002c00f00b200125f9c05917e518be02c862e994301649c54b11801e01645884c75801e016473a45bb801e01642dd439f801e01641cf4357801e01641ab4b0b80b22c2a638c00f00b24dd21fcc00f00b20fe2637c059001e3de2634c059001e48ca633c059001e3c72624c00f00b23122632c059001e37da626c00f00b2313255dc00f00b22aea627c0591bb930e60078059247d253e007894e87ab01641ea4c2f80b2003c8964c0f801e0164a0949e1801e01644f04457801e016422b438b80b2003c1c54c0d801e01648fd4c09801e016497b4c01801e0164b004bf5801e01648d248a1801e01644504403801e0164201454b80b2003c2a5418d801e01640c64bef80b257ca5f3c0591f7d2f960078059296d2c8e02c95629643003c7414b1d801e0164935400d801e003258cc05922052c5e02c93e89613003c02c93ac960b003c9bb4b0180b2003c8a14afd801e01649b24afb801e016478045d9801e176232cc0590cb12be600780591e992bd60078059277d240602c800f12012bc60078059268d20fe02c800f107d285e02c800f142d2ab602c8aac91b3016400788d895db003c02c90bc95d3016400791b895cb003c9334ae1801e01649954add801e0164890416580b2003c0b24ad9801e01649e743f380b20fca56ac00f00b2425a568c00f220d2b36007925e9593003c02c921e958b003c02c8c009583003c02c9296957f003c02c922c957b01648d94ab980b24ab255ac00f22bd299e007910e94ab003c8b14a3380b2003c6ae4a3180b24642488c00f00b22442469c00f11a5234600788d09193003c4644a1980b2003c70848cd801e23324e7c00f181126ce007805917dd267e00780591e9523de02c800f11ed235e007805911ad23c6007805911e1023e0078059011d235602c88d491e70164479406b80b201aa477c05911dd256602c8c0c923b0164719491580b22fd2438c059001e12d4351866b1136401c3b98d5911ae26ec48a8dc323ca21c49c889d0922b016400786a30cd612cc3fc85190c821fec4cb8a55268d22a602c800f151e2d745a38c4d1759223e02c800f16b22e3c5438c4d168521fe02c800f16c21d0c54b8b4b1afe2f0a2a9cb63169a154c5e547cfa05643ec5a547c38fde2f0c5cf8eb52baa1d023d5c7ab17811ede16f854916191eae5e487070ae715cc5e446ffa86628c4a1a46d180b2003c2578abb10d517a6a19923a8ae72deca188b5089ff0cfc5bd44e39b922f3224ac7c109fd118e5eb8b7b17922f0438390c08803336c5fd8dc90b690ffe391872527e10ec603d85728747101c3f141d983b2180a16ec61922a6131c52486030e4a40a2062c059001e25fc19f8bf91b92108c8688aa926c21594488808f018a03044ac899b1fde0ebc16e917485072eb46f28b9e807b142c3f4403b8d761afc00a4039a0023cca007c00f15c2342401d80390712366c20c8ac10b9e2ba201bc4c70f5e2f9c5fb40318f5e131c30c8124801f003c56c8caf074600c46e08283159100c60078ad900622b143d583a300e618a46cb8ae915ca0ec402c8419159a2624525803b0072299c589956b1c363a444bc86a3033217ec2a1899505064642018c031001e32bc56c403187462b3401b803d159200c455a83ff15aa11fc23189d51a2213943cc849f15710ffe0188ab50746003c56c88c3049900c61d18acd1592003c56c83ff15aa00c42c98037007203ac09f89151b8248c21ffc3a3159a2b242c9800f15b200dc01c847f0da203ac1d8c0b315790e8e0078c7715b100c67448abc801f0e8c018800f159a0ec41ff8ad50f161e3456295cb15710ffe0078acd074600c41d8878722022b2401d803700721edc43b8ac50c361e4c55a8ab920362af419b95dc8763003c56683a307621c1c46d8ad4876355145068f97001e2b341d1803b00720e1c1c4833f087a10641ff8ae88747003c5668ae107462ba4a27840d00722b8401d8d0907110e8e01d80391a12395a018c4e3157a230c570803b007a0ec45728e9d15aa00c43c3878f0f222b1455c8061049221741d1875528822b242388495111e199c20043b191862b8401d803d1d3a2b541d88ac911862b842718abd007600e401e80310f0e1e442f48ab915d210641c48977186e358c7888adc8063230c570803b0072219c5208a39186e00c22f4c1a315a219ac2ca88c315c2138c55e87870f222ae41248869162e28ea1d8c8c315c2138c55e800f159a00ec01c803d0b9a3a7456a83b1148228e461b8bfb1b360e1c56088550eda3d443c78273158a15ae30591f289c70ec451c8bfb0f9d0ec6461918686fb1f94166815e80632feca249544801f003c1d887c2801f) (q (ReplayFast.packedGroup 6 0x1cc5ec8f7b12e625dc4cd8d3d1d6a069414547bd8cb62f0c1188131173e214c2ca874117722804538896f156210f236ac7bd05a50e4e1c981ee85a7020c169849f16a50b4e0988b9f0cb6020caea827b12d65442041c65b02622e7caea8b8f178601cc59d90b50daa2f2c03687070f16020c2ca82d30686229402482611b1223d445e8ac90cd2170c4e4853d25c923d653584a91356318ca1048a58cb604c45cf95d516761b544528b6919e22d4a169c65b02622e7caea8b8f114a01cc03680830b2a2f0c5e5878b0e0e2f6455382d313364c0449480e912e619a44fb8f7b1852099466348a582622e7c075833705a522760398083167627145ec46d58daa1ef60598b688dab2cec5c78131173e196c5e18c5919462d4a169c07302622e7c32d8bc3179601b438380830b2a4972098c1310c460b4a098cb8f0daa183463987bf0cb62e3c36a81310c1a01cc6578de50d1e0b8425288c310f642d46398bcb17861e2c3838bd916a609843de8a7d067e2df445294212aee283444e8f970d3e44241c447bd995e2f2c1308131171e1b546f2865b17861c1c0398bd91ef61a3c4bb82e1186e1294a1046d58cb62f0c6578bcb0e0e04c459d8bad1896383c5a9439391e224c2098c39311ea1b5453e87bd026129f65a98bcb04c201cc5ec865b17862da458987bd14fa2e3a47ac7a50dab189c639465b841601cc85a865b18862cec0598b69173e1c643cf88db175a23d453886d491eb196c62180b311b601cc85b8bd88cb701cc5ec88db11ea082c036865a949b29341564b1f986e2c7a18bc3172a592c7e2528d9086971c7422f874a839f0d2c0e7495392a626ca55bc0e501da33a20d2c3250349234e46991fc93e7201c55e49ed947628e47368bfb15f113262648ffa9267125c1288e9e925f216c2ed443991e6258a1bec4c518a10a261f48363256a03743a08471163d05061448bbb010a2edc4348a4511c228e466d841d0066479c0428bb710d22914470841d22ae2a4c51d8d0b1aaa24845748a3919b6226c0e5803306fa2354485891d10d22914470844b148635ac51c8bfb12860e241c28a6705020d0c76a814101dd0df60428bb710d228e45fd8a3b191e19cc2a08f64851302145db88691476342c6aa8bbb148a238451c8cdb148234445d18a9305121a7c357890113e627b4193886f083624cc64e8bb322ae2264225806b100207bc2288b850a7a1e6c8ef4289810a2edc4348ec717750936637844a81a31ca41be408580e6020e068843d030e38445a4824d1762218c54980851772449c0418b5f04620ce463240839c220ff45c288c301a210f45a4824d176246340598bb30e0e0a245ca808304aa3794252868f05c10a2605988c3231a38441fe80d1049a16e48b540d1830e48dc5dc80d11c2506963d28cd681a338541268e1101a20e440d28045010506960c380d1049a384470a8419072248dc5dc8bb116920f441fa83f72772230c05980830b1a2ecc30992b301220a242a4880106660b2c3f440839746061c7088b49049a2ec405983fd193e2ecc0418b8481a3034430f892e81a309347088e150692034455b90670872397a068c24d1c2238540d283f716920dbc70b8b312386034451f87211766230c1fe887b170a184c4d88ba29c2f230c8c641a586920dcc1b889851e0a3f5498b81a50036007407b4e15a46e0934afd4c9f9c222d241268bb10f321e345c28c9f1765384e5af824d176238445a48a930832319a708c863010a312c039818717722e5454987bf1186127c7438b3116be381e0758c009bcb4eac6f28fc89bff50bc44c4dfd84ae2004a084ce188323122126c8c3049932c652d8ce08ca310641308c48849b218c0428cb1176609345988073030e2ee43d888790ca22d7c1c78b491fba2e8c4d883fd1709372e6da8bb48ca32cc4549854b18022e8c8808650996309345988073030e32c46e58ba30c3e2e546fe8bb90166330a6e5c613196109366e5824d1765372eaa88b4900e6061c20c8a9304c237f45dc8c4916be1ec46e54dfd90c6021230dc8f71a890936658861b049937de4e78d4488df11bc1a84d1d90ae318c6e08d1c9be307cc09181589bdb31bc48e45fda2ce39cc65a87a7103e17f26f2d527250d377603589a29ba749345d34dd186920b348444dcf87b22a526e6c0ff0bbd371638d8aea86f30e341bc4dc3812e176a526c0a1013a36fa42fd5b91499084e42f82129b7704141c6824904c536c66c780fe9b3b12643aa4d978e361f8a6c9cb830f262e9a6c7c26d1f4d362e941884a9b0b40a40ac4d8184924d520c6c18d088d314e42d8c5301fd35fe31285e09aef18245d64d738e3a1c7c07b4d6195562a6c4018a9e82974ee46cc41478296051c2ee4d5d89fe24a26a2c7f70fea247269bc0151a460c641104d1fa052180268ed2770be1344e466899e9a1b2ecc70f8b8495a72b4c5d34c4196ba166c5af4adda04e2e6235bcc41174d00d6130827b1ff21adc01a8a8f17462e0c5ae8b2f0cd61aa419b80eb00924da42e2811315ba270a01ac6a3006a2e1496e8b309a03318c5fd8f4e99f72ba476f8afc99d3273c48e4cd98ff22472669d01913b9331e62f82e717dd330e20c811b1e7e27745af4cb995162cb42a58b5a99530d5c52e4a61940a30dc6858a611aaa3564622c8f712391d7e3af8b5d16be1bcc5ad4a0b988a) (ReplayFast.packedGroup 6 0x4ae01a88c3003e1ec443c85b91bc233b48c68941016601cc382885b10ba1c6c38e812b025e05840c882752c1a036a13ad31702f20b24a28905e8323005421b87c520b5058604e9145108e163427a93b91b5605fc3aa82ed11d904be03980350166007c67686130b7201b4042866b0b2a061c21e8d4127aa29443518a37126904ae00f871b10ba01cc01a80b319da184c46187b10b72378403680850cd646340c3811129e604bc04e81df108610f496089dd1ba6382a00fc0351186463405983fd003e216c0b0861303a60644095809f0d7e11a49ef41d390b653aa0c8c035016601cc46181610c26007c42e885b0b7201b4042918d12820ff44408187209e074c0c880a1013a11a4a1c89670bfe0ddc395869f07a239dc5258cdb0802226c16593ea8323184c46181510b0e06420e9c8c30c26463482780b3128209d443d89a910ba01b40398369130a093c1e6807905e2300c21992b31072161c191819188d2005429c93f082c300d4461918d0b7202cc03689411102074c43b819106b215f40b0884d066601e460192b283a700d405988c3128216e4036801f008e1c9c14b83530142206c16488490a5e12e200fc01f03a60a5e03980350166184c2dc806d010a19ac461894107fa061c440804706a60b2414b843d1a824f5452886a31dbe57e2164c07d2b910a5e1a485951282061c9dc8dab130a0b1482f833301ba2124af5880114b2270a0e9c01f118621dc0e9857d0b1a161c00a81b9032200d405985b900da02143358595118646344a08047057e10f414b8a5d1a1650dcaab429780e64b040c38d571bae10f414b8301060e373a14bc0470f8e0a5c01a88c3128202cc46b8a2710223b7c2dc806d010a165421e92010e0e42fa14bc035016616e40368085118646344a08a511cee011c1e8804507b210f20c8c035016601cc2dc806d118646340c38191052e297c3b98dd7101e42820e9c01f02c200d446189410292011a0b0c035016601cc46188770b7201b48c683fd030e200441c81511bae064452f415182a2027c35f870103a6107cad04151802a1aec0fb401f813a007c7b18046803f027405080350166230c8c683fd02a2184c00f85b105921a7c9ef81610c010b2603981871b9216e403680850cd6165401a8a5d1332190c7a882d30879007e04e80a1003e04ac26986030592011a0a8c15106b300d4461918d0b7202cc036807312060be404e829706a615f40fb429780e600d405983fd118625040a685b900da0214335918d030e06445288a5f1cee375c17483590ff20a5c23f94e11392344426f84e91aaa35642b1805a86a701cc01a80b307fa230c4a0814d0b7201b4042918d030e21d40c88a5114be39dc1e8835306b33f646e443538b2a0a5c57b930d0d6d0a5e2ca8a87171221c45c14191810a19ac2ca83fd0b7201cc0c389fb138e274c6de85c50b862c0c21d87330ff603840748935068230220a8c8c3008e590c42441498fca4f94426403587fa16e4039818702a2230c01a8eb70c261ef4042806d0e421e9486188151f560e543668297207a19247cc9492806b230c0a4803507fa22042dc8073030e18b46218f8100da05342a98a0b010a1c1c2ca866b07d222144478a5108fe0d620a4c073030e34bc1fe8b59006a2d8453f81510b72230c0c8880106a618b46218f8100da2d8c60a814d167e02148a387fb140e20343af943102921fe421e8a612842474425293df0c064fcc81482cb23050d4e0c88801118605441fe85b900e6061c2048eb70f7e184c3de808500da29c42db8fab0e42363c36684671e6e261c1a98dbe8323230c03981871a5e00d41fe85b91132297c76f8edb03222c9c75b86130f7a2d7427680848323230c3168c431f022d8c60a814d2c8d0546023803591b60544042866b0b2a0ff403981870dba153c676862d006a1a8c7c489d113a6342c4cc8a5f032239da01acced0c5a16e41fe8151010a1b742a78073030e2d745c18b47174e2cbc19b82611b2600d466589e70d291b7603981870dba1ef20a8c3fd0b7201b40a8879f1352153e38c879f0a9d05462dc8a71087a01b43cf8073030e230c62189a9218620b44008150905b1c643cf9073299905466eb8a5f14ba3b7c0a88b5d1cfa2c9a3dec6330f7a2d746618b268f7b1ef47d88b2e8f7b19ac9b646d5846223aa32dc33726dd0c7e13a8277063e4f622afc0ef11a2242a251c71b1fa20b3492495c0890b00ac01385c8816b3f8c41686cf01690e866ee8484855b1c6415641c58176063c0b6419185d2190c0c886410a6e142c44d88970ee6071440087cb0abe365cb10416f82de356c4d942d394ba342c4428a5f073a0e84acd91dd2aad0a2e0758356834b0e14734813e82630064041c3fd0105035e6ac87731365020e041862d0cb62f0c5c780d716a6020c0988b9f167631645b48613175a56d496e80b31795035e14587ad034a020c32d813100e62f6430982d31772035c53885b70e4210f4430833f16762eb408d95b5173e57546cd8e3112e625e434f8c8f132a247ca828e4f0946329c80042d396762eb408d807317b242d44ee428b834a020c098806d0c2622745d641a58c5a020e04182d3034a2bbc5a941a585a6196c0988b9f2baa2e3c5e187990daa0cdc11887bd0516230c3d28b1b04ae0692145cbc317a23ad492387c2834b196c5e18231066e)))) (q (q (ReplayFast.packedGroup 6 0x1e544358a411472344461b8bfb1b823f1c73e91f1109209645a487a917663434a8b84af15f2099459085591a4109660428bb716e628e45fd8d9b023a047c73e8fc7147635f454982591562273c5af892b2a062ee41ec80a503de4b9a12ac42d16e60c7418994112a6e2ecc5da870f10722e14257825516921ed442448398b1e1ecc42741e3905e0c7405081e3053a1a7c3698839108a2ec44218432908b02145db87970f121e545a48bb3292a2e12421c085176e2eec34f883928d22ee4206889b14be299447089690f0e210c5c2879b0f1e206e5a4881b1765210e34f882f10721e1c189829d22f920e65dd840d010a3cd45db482f83c6132c21b429d905a0a745dd482d810a3b345db481b8eae2a4c39687190fb634145af47db87d2312419b959e8f8b167c4cd451fa1a24d6c089891485970cdc554428f839a0c24480408d85960b1404680150a3e4ef414747bf810a2edc3cd87910f2e2e145d98c9517611ef647d8bb28f631fe44ac439596e62fec66d8395067e2aa23afc8d512611d3e07f88cf0c5d179e383807718d10bee12480e71a910a1e5dd88bb016909f620b89b282df0f4c19c898d131625a44bf835d074e3b1418381c70176063c0b741bb87a60ce452f8a5d14ca25a4490897f11c238dc1ae8867074e3b1422386db088a0a1c0ca82fb037644ca05cc3d306720e743af840f0dea28ec51c8a450bce0d7c6be8bfb11c238dc1ae8fc71b361b6c222801104fa02e409a874e8ebf02145db8869184229122f3c75f0bce1ec23dcc95b06551ec65b9833907a628ec6be835d148a238451c8cdb12fe2eec89386ad088a111c7628195159a02ec8ca45e796e628ec0038bb911821a7c51c8bfb1eea17ac5d98bb51b361c3c2f38c048ebf2dcc51d800717720ce41e98d7d06ba38dc52288e114722fec66d8a931b922eec46085eb176a52bc7e38d9b1c7a39f40fd811d032a393446889308e9f0484195896112251cae38988cc8deb021485446cf810a2edc7138085176e19cc3678e2916bd1b3e0428bb70ce635045b9834910d228ec64786cf17761fe43fa8bb10a822ed42e1871b00c2164442b8b491dde2ecc20c8bfe8d9f02145db88691476323c44986f5069216443fc87f51b961b3a37ac6730a82170a36ec31f2b822b8a367cbb103462f122e0c11f070a073475940ef8b8e3eb4077413f90d228e461892411889028e19b886914722fec66d8aa9147635f4685899b08ee25d41c3838501462cbc920935915723aca051c869148635ac51d8d7d066e03ac4758ed5027e09fc051434f869e1702366cb9f1c522e7234ac89b0431196e61e94108cab08f43d193e08c93163c3d388150e421874722940d0fca0b3431ec0ff0bae176c24980fd00fd18be07f8dc28b6f0144154931104da005407c8df08a9f1e3c81c44f5a0022b8a24bc66f092d13b63128932807b21644c98983132e0e9c32082b1007913a649a8a1889c3444475844b9a24a1e741258fba87431f6c5ce42a58f3a449440e82a48003002c00083a0892f277c4f7446998f62b42233c267082a0e0a1f7c3ef0cde19ac545895887df2a4c5ca867312b10d7e52288e114722fec20b8a35088d06fe22281bf089908065ca86750ce62a4c317899a814719d43398d7d191e171c1af835d0d8e08041f780a311dd115652288e11472336c51d8d0b15e224744ac889918de24b471a443b908a2e4a20fc79104c24414433440987da58ba200c9590ca90e565988b732aca108c19f8359a6b631c2073cd7329b101c60388353179101c613d945d177a08c433380e700e22f2a073c543118a28ec6be8d7104622a6c1f487fb06b64ad41b1833b067a1d040ce8c0911de2e6448488cd01e211d40738b8886a7017c09842d3905e1b3a0d8c3372539039e0d88bbd0462136c2dc8a9b10ce28ec6b88d7d0ff61fe40738db700d6247457289a30e82120c19b845483630d640d8886917960b4c51d41b186b22f2c24b813306aa187451785e107f6216c07f91c717ba1d4c69582110f0e06c41b5835286b31ecc5ee885b2b250d4e1e68b7686471ecc24b861d0b1e0c8c284824700a50c8e3d984970c3a163ca19874f27190b3e28786690c810a5e51c8bfb19b628ec8708259018904ee166900515862c3202fc12f0c3e01cc0c3835511020a5c02f91a10aa5017e1fe812f0c3e230c43d8073030e0d5460f805f0b4a04ec33386f48277386c685865a80bf04bc1aa8323010a0b3c14b8073030e220419b841900be199c43f813b1151017e03981870c3e0d540c8802b004e017a191c61f11864a5443b42d38cce3d9a167cc4b025d0b265288a5f1c3605843388d44852f082c09741918832300467d80dd0b22176a097c073030e007c5458b99025e064413ad57919c106463dc8073030e0d5400f849f135232e45c9412f825e01cc0c3801f173201b45ca83e915162e5c3838191093e2cb458084190c6a2f7a0c8c01f00e62e5c0368b95025e19bc338818717320fa45458355168a41fc1fe8c79140e1fec5c088d5123a242c0b08a5f12d22b046f441619ab24a3447b412f803e2e640368073030e386c52b88e114a23b7c00f8a8b2b122bf47cf8f310832127c31e8d5082570b3c99d403581720e1200fc0350b7201cc0c380b300da02142ca866b003e33b43d8861302564bd46eb880109c23724351924d2141) (ReplayFast.packedGroup 6 0xb7c2a2861f0df50c661a48fb323a23d447b08d6701b6077c18c86f50fd20b141d993388deb1dd444643198fc23c149dc85490a8e177a113c1a3044e10dc37a83191e0a4ee4292942c8deb169c8e8867d0cc614b4367861f183d1b8e00c80470105102e0da840a8d9f03fc3138a46869f1ca41a746af9a22100a324c05f16b518f611288c88be30ce40b4893520f516ae013802906c515f621e8b7a8a2b061c5eb450f8a2a143c674408da7b21f9422587e3011a357a299cabd067a1f12280c5411631139eacb87e2806b02f401a4441921a23dc901830b071103162098acd0882356c4ac82d9235500266ab833f018a0024488445584e61d1c6c14449917226ca1f7c8530e6e54ba14ec7650be10a1e19e88cc843f28e45fd8a3b066e38fc4cd811119dd080610f902883ef1c9c3f141dd811a1f8a0a0c7fb18d104f680287e703ba069c00d40c19552236205cc8b31a6502a60f58117027902163af8e4c807f163c30881f6800b00145af803f2a062ee201fc00516be02a420c8085176e00fc4348a4511c228e45fd8cdb1476342c2dc8a931aaa22646e48d5701720fac06085e31f22490414e845506163caa060c085176e00fc2dc800516be21a451d8d0b1472336c52288e1015210646aa80b907d6355c6e4889315260504367891d12b227a44ae86af0112140205cc447088a22142fd83ef159902a60428bb7007e21a451c8bfb147625fc6858a931776540c5dc8d5504022e1405c857d01522e8c14386cf16e60f64207833f1b3646bc1d4835f123a03048ec40a9917602145db803f10d202a454984491ee62eca224c593147237045208c371a2228ec25791290f1e2aec8498e4f09be139c08e84730096232447340b99776540c5dc88bb010a2edc4348a4511c228ec68580a9017108065dd9503177222ec0428bb710d229144708a3b1a1602a42c780b98dc60f646a0840f088e199c944400581722dcc0029469177100161f48337010a2edc01f85b910d238a451d86750ce635f495f8f090b7a0b9c0028200807f00fc5dd844916be02e43714449810a2edc434803f17761b8c51d8d0b2a062ee45498d41081e1122225d3b909321d4c121836f1b9909e63048c5a82131e3c24340c3927208da04dcc0f0ed900fe01f8bb928d22dcc05c950316bd00fe20c8085176e00fc5c28b9515261bd44908ae916be112c5ca803f170a026ca1980c30dea28ec20c80a51ae2290451c8bfb19b62a4c4908ae916be2264400834904f20fac1e88d57186e14cc5d881090ff2247447785ab24760ddc5d182231f222a0447b800f206916aea19810700fe4f642c680970a462fa42a84533810a2a4c396857b020e09cc03f80610a663d045a487bd194115ee1bb8373039e092407f961284f3106401f8b85172a2a4c13c8449948a15ec22440c3810a2edc20c803f170a2e545498b73018602e419f8b5f0b56219c51d844912fe46ba2d5c085176e112e3c387950f7e1e3c5d88b491a0e2eca04dc09b05ae02145db8419152621a4224c0a5072b150c518409b810a2edc449803f170a2e54061827907a20fa45af8349072a042404d82c525450e561a4807d049651bc82f827300c109e60428bb7083222146968a5114ae1e1c3ca87bf0f1e25a4470881b1761030e0428bb7007e2e145ca8b7301720f646a08b5f1a5a292c3ca87bf072a2ec46dd8b48813701f4162940d0fd22174390871b0e4e14bc43e80a1018634b201fcb9501522a4c04d8bb30b562ee401f8bbb08321bd451d8a39148a24846858cdb11c22ba4725889916be2ed440084490cce1a3ca1988851a820f445b98349058a50346d587e90e4e09e2224c0a90b562ee42c7861d03c61bec0f3844707b24f645b9403f815216ac5dc858f0c3a22ec9cc8ce30e021124412882325c600fa224c0a911761c040f38667115a10340ea802f03ee0f641f48b7316be0d240828e8d109904de07f87810c7904260428109176d026e3d38137172a02a42c785ab1772112404d8bbb1176322a224c08501522e542d58bb9081a2edc64a8bb11692210c4628bbb086628e466d8899008e20043248721281a50ca09bc085176e2e5464a8bb1015239cc5d18757152611245a487bf105a2ee44628a41147229142c78d3d19b62fec4708843177610647c888990ff602946ab88010ff21fbc42588d511b20c94498914b2436112c0f781371819210e2c788bb13c520b605485aa8893163c05484490b562ee2224c09b177622ec40e8fdf2065026e0548e731746187454984190dea28e44908cdb17f616ec44c8b5f1002112459895ed20820e2442b8257268a026a2acc73b18c90a760428bb717462a4c6f98d55027d078e07f87810c5d02a6054882d177502a60428bb710d228e46e080a9053a2ee2054c559174602a445d81e30d3e34cc12a8d0c815322ec265858f251602a45a48bb304c2210c51c8bfb1f8e1b8a421c085176e132c45d858f01522ecc9458b4910731e44433482f821a21a214ec085176e132c0f1829d10d20434371c5cf16e5043652288e114722fec51d897f081e04322acc085176e1af47668bba863b0cbc12cc8490dc6212a086c33f07b23f1c84783a704ae043212acd3b1ff1078e4178313053a078c45182551a1e2e1212ac085176e0a7441781e311461af45d18255176210b45b9833f0626103434f8a9309b6)) (q (ReplayFast.packedGroup 6 0x12036c5ed10c1017e3fc87fb14be297451889d312fe064c5638e1e803f05a41d540198262007c0398187003210f402f8413010e03345ad80b30262007c039818700da2e6400291a10c2618a45c9812f170103360988019087a01cc0c3864d131625cc043801f00be2a2c24f8b2d21a2300409a8e3c810f04c400f805f010e2d6c1a980cd18862cb2066c131003e017c00c843d168a021c5ad8073030e19344c583fd1702104c1ec8445064e111c52e89d106720d4c54585af18ee2e4c6ab8c6517ea267c11280df026a4a6c466408780be04c400f8b45010e385c5968613003210f41ec8073030e104c54580b319da01b45cc8b97000a2b3c04887fb1dbe20344c68a5f0ff2356445040878262007c02f8b4500be04c400f8073003210f40c38e17067e2e4c1ec8413151650f459689731dbe342c4bf898d14be35048d78d571f22033202fc019087a04c403981870c3e32bc10588c3189621dc43d805f07224b04043813b1dbe263452f8dc91aae1a7c27980051fb21a8c35487fb168e2a3c59787f907b2228209dc019087a0cfc9c090d1226a57e202fc019087a01cc0c38131195e017c2098b63118622c45ac861f10ee4a54043800516ba04be2578098819b150c45040879186349c7eb8caf0b4a006421e813100e6061c309833f084645640438d0b0cce00646a0843c810f18342d285db275613746f24083800e25ca00dc21129dd006600c872d01050066431801900e6145200cc1310036011c20c80cd14be3b7c4e9820b0036011c00f84191126021c00c8a7115162e647fc8acb15fa2d6cafa801b0032588c53880871d7a5812066c01f1126006400d88992b62082c8da40938902358a043c01b11b61b8a022d02929d9006600c80830e3201143cf8c951f3a124404383511c55021e38c8a4c8107006c3714075992a011a00cc045010e169400c8083003601d402340878032020c00d8047008a1eb464a8db100eb1eb404380458262006c538800500ea33b4023401b80360114066809280eb01cc0c384190262007c3098074819b1c6c40a88c32b4a22c42734093808a01cc0c38131003e006c5388b99012655e406684a3159610646e48a5f1dbe593cae940cd803604c400f86488127011438d8131003e006c5838648808b04c400f801b008a024c09788c312822d6a049c073030e04c400f801b008a106454587ad01262d6c4fe8c48812704c400f801b00e6061c20c8a71000a35bc1c793b50bee01d63168cd317250116098801f003629c40228b990e42205446187a51a9e1dec03a877c808b04c400f801b168a2e5c5458073030e29c400287572af21e34461812f07fa2d6c20c8091140e463462788011726011430982bf07ee1634959884d02a20c3c18c4075862e507c3f6401b812601d407f87e70b4e40140d3801b03a20d3409e861f195a1bec09d93b90a8a0b7a03ac1db23a2033403a817f1ec501d606680931f661c9c1e187eb08be01d49bd91c480eb03347d983c30e4e1fac22f83490c3e01d42ee40cd8126076c1518fb3028e03340a6861f0bb9053624681d900fd033604981db0546051c7d9834900eb03743bc8fb3069203340ed880100e632b403a81870ace001403981870d4634d403981870262189c1a48335257e32bc8d088e8828f024c0ed82a31f660d240a381030762174c60f41478c3e29ca066c1db012616948e880cd028e05e415141478b4a1834573807900f61224248845d2c2e0b82066c5a523a2076c049814700fe0ecc066814d05470d443ee8a3e829b16948e8814700fe0ecc0ed88011f661c9c246852306924eac23784c91832578c3bc86670d36129425f84cd002a049c62b869f05a6061c44b960f14be053476d887f1b22154a066c0cd1f661c9c2918bf0828f16948e8860d01260b140a385d71f920a8c0ecc85d06a2117caa941478126169430681d907724af442e83512aa63ffc23286030bfe14e40a386d910f50ee604985a50c1a07641fa91d107723ecc6da86ce83b30b141e383cb10ba0d44aa98c0708ca0762113c7e317d2148c573807e83b7076c113835110ba4f6416280ff0fc62fa4291807f0763187c573422781264f640ed82c501fe3ecc8448db5044e0f241d8861f0c5e175c09b8f6d195a2b0a1d8c1db058a50ca113c1db058a50cc9ec90891f66033430f892e83b7024c9ec81db044e0a8e7d980cd079d089e11381db01264f6407f885d06920d443f6845f0bae189c3bc91c70545089e0ed809306324f646d687e5277251b442e8727019a4c220edc22703b60c662a487e883b7024c113937b03b5089e9ec80ff0bb6177c31189d91d81076e3f2809300fe3dc49ec87270e361b3a049c09300e65432049c09307820efc7d9822701fe061406681db0dea1fa429793630a92177a113c093077e3ecc1e091d10e52169c1d889548127089c18c8093059a0f14586801915850d3616687b681270c6407f87371f661c9c1de80930c1a10d437a87ed08be11949d58ae70bba51ec301834d0db25912049c0190e6e3ecc1de87270fd6020c39b8fb301fe0c64113840d08be14a404981870c3e0fec2ee866701ba142c0028f3116ba3104351903f05f9024e217842d01251cde07f913106321b3e07f861f183e0ff4367924f161d0ece30694268633089c18c885b01fe37441e293b9124e52cc37a81d50f6e) (q (ReplayFast.packedGroup 6 0x148400246c98d92001235cc6b900091ad635a80048d671acc00246838d060012340c681000919fe33f80048cfb19f4002452b8a560012362c6c5000914b629680048a4b149400245b38b6600122d6c5ad0009169e2d38004810b215404245a9804e2c42045c66b011507763c581dc844f16a411346e9883233ea371c72d0f85192e63192768c33186432546d99176482a26acda109a90d4e1a9857c82331a9408c42dd80620b72141c28307791b3e2cc88be8d9b47341de46b798560e4234dcaad19c119962b88f2081eb16c407a431986320f0a155c61d055509563da94168347068c12a42cf8b2a0b3a330c027156d02b62a080ac8c9b1e6c662454d8a9a3c0a324c029185d18b60158c088c5300a45f745838c56160a313c07d1f410036015800c89931c9c26446238b4a36c21bec7a706f9187e38f8d368c271c8ca5d41f18b4a07c21f0c60b07c118362d28f268c071c6441945f78f423bc22f5c81f17b5140e3d085028ba71c84415456b8b4a15aa17dc38d05f515ee40e941088fb11f428a42218e3e08822bcc7250dd1010e01e80428aaf155c1e14573a7660ef22b8d0810a29154e67c83c289d7117427545458cc2001229cc665000914a61018c6a8a2f40a460940f5a05203d227fc26514cd006600c918489c3006427044f3803215ea1d0c0190741139e00c86cc89bb00646ae44b7803257ba251c01909fd127e00c8bf288c70064231448d8032474a240c0191c49010e00c8042835b00640d6446f80323ac2221c01920d510f600c8516887700642b84435803212da217c0192b2910b600c951887fb00646cf43fb803251ba1cdc01907350f2600c8b508787006455143bf80322f3a1ccc01907310e5e00c8396877b00645ea43b980322e321d9c01917550ec600c8b9c872300645b3438f80322ce21c0c01917910dfe00c8bc086a72ddc74e8b74869b08ecae7431980562a5c54d8a8b151e1e240b842e186ae33ca169c6410c8a071c9f142bf89662af448a841507110a8e28c8644821b12cc0868f52841703fc04b862f1b4e17720edc5fb0dd5074600c8bd516fa2f0c8638b52834f00643d5412b82561dea0c3c789029b0cdc5f5410d9566204a01ec817029a22ec7e68187007a173c69981db2066068c002810d16fa2eb45e1840f0b361c1c0d394310b1e4a2c5a9410d821a006440b814d11763f340c3803d0b9e34cc0ed9033034600145d58b7b1782166c2078707034e39942b9410d902e053445d8fcd030e00f42e78d3303b61f1c45d903305f2068c0028893041628ec520810d1a1630dc5418b7116ea166c383878903a2163c9458b4104c2306c3fd8e9d0ac6204c02c8a2484174cb4433832f0f0e3fd488c41db803222ec8198bc9179620bc5bb4187917617aa01ec5cf0032068c0028187102e22ec7e6953303b62e9c2cd8b77067e2f240a68bbd17962a6c206803d002a06e44348a3b147202943fd87f917f637044cd80858e161c345f2403d902e22ec01e869f114d00f60c388171176076c5bb8bcb07b2068c0028fcd174e166c19f8a9b081a551c382952b10b200f40668c8d1316260c338866f0109076e3908f8d25e6132a0c3c019081a205c45d8fcd029a068c0028757030e2bcc2f581a70b1e076c27f8bab16f62f042cd8707133615cc4b98e7d03b22ce20edc817029a22ec206818715e617ac0d3858f03b61e1c42341db902e053445d840d030e2bcc2f581a70b1e3f340d1800503b62a0c5be8b7116ea166c3838867014a28ec5208a39133630dc1a083430ff61fe448e8847139e1f042598b4124ee107a0edc817029a22ec206818715e617ac0d3858f1f9a068c0ed8bad146e082c5ff866708762d1c9cc928b0995076e40b814d117610340c38af30bd6069c7e681a3000a166c0ed8667057e0a8c30e886b14722feca1e866b1d150a8e2c788bb05450afe2c788bb0c560a8e37c8fcb099508963e0918883b70cfc2c787571eb62f0c3839431191a2d4c59d81d98f82014431593c0834f3f340d180050f8e069c33381db223208940ec8b70844b446410581d98b3607640e8420b9eb62eb20eec70714dd076e00c8aa309fe2eac5c68b7b17aa2f042cd878b095e0f64383899b126a00f450289810d421a9455987f9075223dc3fd81671239069e00c81a3000a069c099889303b62a8c27f8bab171a2dec5ea8bc10b361e2c1ec8707193603344cd8929126a099c132811f023a262c4fb89810ff20e9c1d4816703ba24ac48e81ef05b2110a0eec951139e49c4540408587b2111c8d7808483b7069c88c81d903a216442cd812d175a2dc4b18836b1881076688c875710aa1adc3838a9710ca28e44f68dc1192d07460e88a9d16da42b46fa41d1946e2faa0d3c1d90032069c0e8907d1781076600c88570b362eac5d68b71223221ac1ec8a3b1a5a25fc31d83a883a300640d38bc1152e15e45ba8ba510d61a8419f89ec834f006438381a7147226bc27f8bab191a2ce20d3cbfb1b8224a4a838a37067e0dfc7a48b6c830f205c45d8c4682a328ec3ab833713da1adc4cd414d91761c6c40b87e31866068ca71858726c60534a9b8015085e27e20a6c8bb0701051e00c9524827b07743f240f581ea036a09dc813026b235c51341318b8617140748c08825f2d5c5be8e290af9033619f92d2816700647478baa810f485c3f440738346) (ReplayFast.packedGroup 6 0xe441e9840f0946008c1d883bf078616540d281fb07021c3c1d084dd0be208e449a80cd193628144b280dd01da2604088826704ca3c2421783a704460b9c0b187cd05261fc439d8661123a1da425888f685270dfc3da8dfb0e9a216c42e871d01b507ee0d2827b00460ec42ca857d016e0e441e9840f09460efc1e187570db214540fd90ab180a24d464d8a5d12ca260478483a705ce0c0c3f880f283f715f405b839107a6103c25183bf091a1f4489283a7044655544c041a580460ec42ca857d016e0e441e9840f09460efc1e481a50ad20e0489282231e12259465e9053180906961e483b10b2a15f41e9837f091a3c3205bc0b72a06051a079c3a9074e05a40b387cd056a247444f86a711ed02de2be840f0946008c1d883bf078603cc8928381016e1c3c1e487b500c2540c6fd875510b6217438e83bd08e20f640d28073117614d4335859509d2137449a869f1386260445588a70b920ea414984d4834b0ef41ec83bf07021c3c207851500322a3470685b714be2974333844312fe1acc1d4816582c6197a079c2490792090c12584a30afa008c1d883bf016e1c643ce84b91e860ef41b3900107b23bbc2d992ff0cd613acb0488bb0b6e1f2424040b7881e0e04237870f28623b7c2ca8a5f00e62a3428a4023877e0f0c2dc87a307721d2c9a783bd03f60d5401187191e821e7489294a529922bacade82430792400404b818b01fe02dc2f484f329222c8c1d993b9071e242408d857d09460124079840f0349008e0fd874b0f460ee41c08023066a128c22a83c902ca092c121943301fe58c41c789b1076618240c4862e82cb11541fd93b907ea0fdc34784991b2a314c4714023877e0e0438781fb0e964d3c1de87f50fee1e8c1dc83c30f7a15f41ec840f00461ed40308dbb049253246ce8dfb04e60e3c02a87b7016e059412b82a9066201fc2f4818b076635145908c8c82cb103c3878fc712e625dc4bf8c3707520e9c3e682b50ee212b425481648047103c1c083c908de1e4c1308973004630ea3dec381077211541e4879304c2173c1c083bf0a2a10ec00c8c3a8f6f103c13282b7074e260476f8fc683f70efc3a5934f077a1fd43fb872d07860e4421a833703f6145403988bb0b9e15f4202840f000e25cc3db8ea1044644941c0846f1f8e0f2413287b505aa08dc6ce807f127a062c47947b78afa0f0c4b28cbd07520e9c0b387d1056e2c8c56884dc8f5b11c47a141fb866e1fdc39683c3083233846008c6515d2088c0fd8edf224a0e046928c29032a1eae11b893b16451e967de85448f470c8c3a5d34f028d1b161b9837704920e6a1b3c7190f3a0d9c3a545498a72197c2a4919a857b0d4400a8c61057a1b123d0ccdb12521f2444b432f8f461c64410826f065e1e0c42584eb0e951e063da8dfa8e07098472346cd8e321e8c50744558f6a092403084550ea91b261b98371262e006a100c5b10c024c9410046c5830a0f3a360c5ad1ddd1a5e19b83908c2f0c4404b401b9e0a366400d42dd8f4e0b7226ac0dd0e050eae36486c500290596466816485b31c94adf42a7874e0ebc1ea81691365007e3e6801f15c108a63358f5a83d322ec81941a38d9a2cea094cbad077a305c5cf405b80b607a439183910b9e2d5c0d1822904ae04a20d1c05b103a07a43918391167e210c5ac879b03461e74aed954a83d3016c42188bb00b620741c88b5903d22cfc3cd81a30f3a552c7e684d48347016c2e7803d0722438c4368a3b008e2da4a6581a283d3016c2e7803d0db22da402388bb103a3fdc75f41a383464e520e0c827116a3e1202dc03d00b62d84153807300b622cc5b2839116c62d843c48a7f10ce28ec5208a39148a25fc61b8bfb11c2070442b859516b651d44448b5707a2004420795911f8e09941d3844515a20acc4af832a83830e445b1805b16c21e244338a3b16ca185c5164089882205a41d583a9088a111c16c82b710ae0d1c0f481c10a1e191a02dcb63072229fc039872d007a2d942e78b570d2e2da49c986c116b60c8c5ac878f10ce34b45208a39148a19bc3388d11186e2fec47087f7164625644d0895d137e0224593879f0afe121c00880490f02016a008c70f0022539a3cfc70f100a3322044c95d125a04ccac882ff03de02243c0c32b037d0b563da83311bf2212416a824726450b5618d82d4864713b4191928e8d832da49c9803d16ca1c3c03980d90b6d1a5e45d8b57007a2d9438780731cce34e4360934f1f9e1a5c17982f516b61654a188b3f0f6a35d412a87550e3a126a3bdc99923ae28b41a1850f05a51dd63c78a9c8ecb19ac2ca8c2684a309443a5465b823a2322167c7170e2a323c4cc8e811d320b3c93d80bb001916de2ca92ed1ced1316691865a84730ce49a840f993ea1314028858f1c8a0cc42db8239109603e46f88c3c8ebf09bc6c34747807a011a39bc79528c91be60fa86830df51bd63408886810b214c04242278e4e089a046c71b01191b8e3e386e285a7215c16946d390aa3472363c8550d8d1aee2578aba8d3b1654af5411983d6046209ed3d90279183635d860c8c6718cc36946638c661a7200ec633003914be319852e800b198c002465d8cba001232fc65f00091bae9b98004830b0614002417b82f60012293c52700091a1634280048d131a24002417782ee00120bec17d0009060e0c180048a43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x511c386870b0239213e7ed8ce526511ebe2d68bf68a77131c29d803b006d0c6e23c8d1281a7131c30880370af21ebc35f803b0d2228a429d835101a60c6c44683ce83f3247432c86a303f10a866b88c8f13360a8462f40a78b26029a426c6b9002921162ca911a906720bc51b9360905f1ab408f8eb2905b215419b83410a86331a09ac135102120ae336924a90531acc34088278b5a1972412c473050d208e007899e844316cc110421b92e628ec10d89af15a514764b988010a39207e20983d306720d6ca3e8965064a336c98c884a903753b43a6428786760a1a40bcd2f113105a60b491bc88b308ac667400b8016116456a42d98bfe180426682d920511fb629280050e4b1c940c18f628fc321a451c8cdb1f161a8c5b88ba7249a2fe20c0c6a316e245041e98413180a18fc0c047dd8bbe485400247db8b4a182435e87a28fa348547b687ea8f971acc3e4c5a7242e19723e2cd2f21e91f0e6ed865c8f7f07fc31447bd967a2dfc73e8bae8f771e245e247b7800a448c32f45ed8bda17f2293c8570c890d9e29383668ba304142e847ab8e9e01fa3d2cfb31ace0dda3d1c601254e17fa3bdc5a529a117462498d7e882b07342e8427d882a09f23bcc23f07f506060c083a916e11dde46a89e48a5714ac32e477190ba1ca439388ae8ed714943f5474b92fe43dc33785a30c7623bc46683af856e0eba392c1f727b2061237ac03d002507de29681f6885310a440782671bfd14862d685208caf1c94765462fa016187c38888cc8c3f402c3b5876904ce303a27fc61527b246742d884fe8b03185427f44fd8e3213f42478577a2ba19722a8c23d04da0d3a188c615007616c41888d1e8a6b578c16f80150b661ae432e43c18a5658fc16f83c088cb1c8441484648a434f6428987271a3d144e3f1940d0a4a01fa27fc03b0eed13f62d394c91bf60882274ccdb1e323e444d9416582ca3fba269c1250082180208ec11f023a127a0bbc1770cbd12b602887bb1815123e6fd85b288cb14ac3f144618e32334222fc07f02fa197a095c12b0fc50f0605b85b3077714ac1b3c6b50cb90d2e62d81030bd10c4630a86908607149432e42c182fa001215cc67d0b4e28ba154c4b3139d08860c2865e842f13ac7a142118d46195a03cc07d00f2198a0fcc77307f1054e3cc91ce829f1bbc424414789a636a418885dd04961de205bc67f0d0601fa030c5070aee4f02011c7b50791004e03082a900e610ec1df8515016e008c1d8830307220cdc1e187f70fea10d45748ce1180225a489e801301da2c72030c2a900e610ec1df8515016e008c1d883c306920d9c0a383bd00c2199c33f8683277201fc125912506ee0e0400c80dd074a12b41f688571a8a13fc7714061816e0aa41b3814700e60ef41a4843b077e145401183b1078601842c8859307661acc777865f0cba0e0400c8a8d14be297476d8d0b1aaa351453381f9201606143c3834a80c302dc1548367028e0d240a7806101ba0ddc0e7824b08ca006a0a7c3bf016e0aa41b383bd0fee051c0398349087614541ce802307620f0c1e893b90b1a054c1088f43211615440a78381003216cc29090a3074a06141a08675079e197c6a2891912a20be415c421180e610ec28a83bf0a8e123c1088185048608846f0912504ae1e1c1c080191db908461a48073079e00142a2885b0b662464121954e82a74ee42c680730a2a0ac41dd814f0a8e00142a2885b0b661ae435a8243042e53720a7c3bf1e8615441c080190a161c3c5088a8c80c302dc1548367077a051c039843b077e145401183b10786084433a8b2309d20ac40308f4321160e0400c85b30e1e428c546800f14ba113c47c814f0fb2142c0024061877e01cc2748349087601840a78d991abe543448c87a4829f0d241e0817d030a060c38f8243039e13f480e82c129ba0dc40a9814f00fe160435a86fa80c301cc28a83c3089e1c74230845f08ba003c030800521460c5c0c183810f3a361a274c34900e610ec28a83c3078e3f541e6950d0c3e0614227800f21460e043ce8f4308ba3c1a108c0b705520d9c0a3834900e612b410883c71faa0f34a86861f08cb05f40c2807f0a4216342478550842312b405b82a906ce051c1a482b108ca44947a18211003613560be84b9a04a0612232c2a900e60ef421d83bf0a2a008c1d883c308c912b605b82a906ce0ef40398147069210ec1df851500460ec41e182eb04960bdc89282b108cb0e0400c870f21462a341d283410686297c52e83ed138e23e46a285c90fb226d44e7851326810d9e3408da4855302dc1548303a8d20ef2175c2eb065a36aa154c2a90a2a008c1d8866b077e011c2ca80b7073a0f0c21d830300321f2c7a1847106ce35141d0cd5507da294401789c7032a17221b3c80b15c20fe4354903e860710ec28a866b0fee16541e18303074a22641c083ed14be29747a18d45138e3b7c4cc91d708e2232c2e480350a1e4d72181c5150fee0f0c21d83a511320fb452e8d4511961dea154c5cf016d0a4e05d85c883f711948ed41a58d3e197a079c98114be03ca05bc0b7072215f4207802307620efc0d28147077a1cb4003898b14ba07ec0398595000e25cc3fb872d07a6103c1e1938304ae15ec1c0846f0e1e0994602823912ca03b43d58ea083f70ef41e1851515d22a344b487da834b230437a857d016e) (ReplayFast.packedGroup 6 0x2e47338d39036a199c459950300b64d3c19b93a31fc23f4c17a8095147621ac3c3874d10a21d5438e858f1c01038e05c80c31cce34e40da83d1007a22cc10f950300b61cb49a78b9917364e8c7f086c31fa60b5c20780e312e628ec567818110d50a6e3c78b8081c70cdc0398a8b112635f44bf8e6d145a0d7478483a71d8a164409685a3056e059c35e8aed139e1e8c48289370a7a150478f80e3046e19345c0421f8e8a02e20d8c90f136604840d8421b8e4e129428b41e9933e39b4395899a83831cc41f740b9818600f400980c3007a02e4a8180c300b622d4039934f2a1e070435e94731f9a005c206880103d2036421881d5043616544cd8a3b10d6345c9f6421baa1e2e5c5cc8789135e290458f821e83d3030c37281c18172543ca8180c300b622d4449934f025a51a406c899b1476086c435878728ba4fb4028862b0b1e3f7c03082252a6207a205cc0c32996030c03987050b2a070414d950301b202e4a9988b5103a3dd436c90d50d3e210c69187cf10d628ec51c899b1b8245047ac95348e0b030c14d950301b2224c9a78705299604b2382d34f172e030c0e08b9b0536354c36c8b448dcb22cc05a46c986920e6c36444e1a09e57c431388ec85471c3c27041c58e66165464785c308f2171464888451332266c19f85c1124626e40e282a28d03244c09045f1902a504209dc5650275170642b8ef7001d13262ca8c8f0991163665f8e4a8aa7095ca0843f387e623cca6344e19476266c5208c3714721b4c74291d713e513264cc85c5038a49ea014c02b004e00a49978a7e88d3154c53f442f9a9a2a3a1eac4c900290bbe19c83d324ea38da133c7f10fe644bc533891c83f708c42ca870910d6354c51d833b067a35c464787f30e82052431641818f1e35d45c041498b2a19b4a90410b8f12579a066c59510d628e466d8d591476323c422886b14722c5466d8d5711322914470870910162b845f5899f13660d1c46683d508f211147d682e31239030e46080c30a2a10ec0fd80cd110e052434040cdaa060e4419b87c7269e0ec4460837f03020e0438394690afa0f4c27083c910ee1654085893510b223f4066898f0be226544c08a5f12de099c21783a705de3ed40b5812124e2255c48944518d723172177c6a30422227c1dc88010b1e1f0442341fb8186004a0a8c8091221030e9a780c32a0607ec43b814908a22e845e68b6b178a165419b8707133628ec1774149aa062304a34871b1112221c0a48fcf02a23f82228c8770186540c3e3934f28d24b0406c8c7f0567336c5fd80c11bae355c6ac886f288e0e0c4cf82650ece1d8c3ae84690c9507ee0618181902a1c843f281499182221c39a88888183336c5fd8d590181030e0a485e3269e51a4960818110ee07ec5d08bd316fe2f342ca833f0ad21c3c516892910b2326c0668a3b12ca260c13282ef0e5a540c5b583d31c6e05a470c8239074e480c15980c3121d0bbe4d78bc483f711440a4818110ee51a42f1934f2a0621a49608a3b14720bbc0fd8d7d19b61c143da8dd70e9a484c878921c83f74b0451d8a3903f6336c5fd88551ab2375c6ab944707062aa49098d610012081c4cf8fc302261c544664451830221dca34934f2a1e0ebe43481fba58228ec51c8cdb2b62375c2ca90ad24250606a3492c102924d3c0c081fb17422f4c5bf8595067e0ebc5e291251e86540c111847116d638dc1e98716875f0cfc384899b019a326c51d811104ae51845c887a7098e359435f8d8683f707eca8180d9054f21a451c8cdb17f6375c6fe838283f706049a788691472336c6eb8dc910021a7c2288757147628e4522897f19b62fec4708dd71b92355c6ac880103f6214c42a8dd5288e2aa43c386e511b21c243ea8b9716ea2e1c23d82a683f707ec2ca899b067e2de45b68b751506202c23f879508f633344d98fad05ca25620fdc97f17362dbc405833f133e266c234863f075d060646095030d0216b435988290cbe27c40fd81810bfd11f6a058b6085df28ec51c8cdb2b6222642ca90b324390606a7a8606829323040c09503029251a438d8889110e3f3c7f0868105de054617a88730fd643bc29741498302540c9a7814910d228ec51c8a45191e35f45fd8dc111c251a496080d902a22e845e2812d175e2dac36d847d0b8202c442e4151aa0628ec6be934f01b2580c9608a3919b6355c43b87c505fa2e4c5d3859502a105260c095030f8e4d3c3ab88150e421f941588149258221a451d8d7d0b1a010c5e28b7f16d62ac45aa458d947628e44bf8cdb17f6375c6ab80d90b1a20cc55481348b1b2dbc67e8b5a82931c8440a88c1233a50347f0889128da16346a787a9029106060c09469269e1f845d08baf17a62f3438788808fc30604a3492c1269e21a451d8a391afa25fc66d95b11136375c90995030fc221e490e418183021d16460879d0e321d147a14717a59a25944b68cbd125233ac1d387170e2a170c15986690cc106069a7818117422f145d78bd30e1251a4440d07716fd0606a81946910ee0604434487f97361c245cb487da9ee197a0c0ca3b147225fc66d81811b9121ee0c186b90cbd21e61e98a3290ef1a046a3418199b606043e2487580a23612438c6a31d91156e353855b0c8121b62d686b30bfd218e0f780ae90bb2dfc28a8aab25824ca419f808528b1047676f84a3126a)) (q (ReplayFast.packedGroup 6 0xc423e8c1516d2219c5208c3716c628e466d8077148635ac5b08a3b0ff2342c26d8a7f164e055413d8dc90ff635540128e0918d105060fd8864824b333c17387be8147008c5b48a7f16ba030c43284b51476290451c8c8f1a1630dc66d8dc1264e23740a0403180621bd401883b10722028c1388181035a0cdc0118615077a05c41e487a9024a0974020848d04ce19ac4e54171804606041dc861507220dfc1de81710b22214c2ca8ed90d660f7c16c857c82e31fec1188ce707461c3438581708747491c8864271804600c41d883b30b2614541c8837f077a0f0c19b843b17ea2ba45808c65138e4ac43858233010219820e0c7fb02e31fe433040a7804614541de83c30876319a018c03100e6016c01e85cf103a22ec42180a717022e5c43f8b6f0f2a0ce45378fcd1725029e018884300b6173c01e80730b2a1d1c0118bc31d6a2df45c78c0514725182018c02300622e7c5d08b5b15160702042ca8b0b7500c60428031014604cc0538615030209743e7886b147605c400383a316ea0b7413843a3810a028c0538181006209743e7886b147605c451c8bfb1afa323c6b883a317222d541188c5f229a220c95a43a38c2a04cc16e86b30b5a099c16c81112a9905c60118d7d191e35c45e18b8f21ce05c212ec8150f52174c32b831082e3008c5a995d11522317c8a68a81256a150c1748660814f02140538171178a2e949209463105e21a451d8a39191e342c6be8cdb17f63c6499384770596587a0b8c0a7010a11a44348a3b1472323c6858bfb1b821fec4ba81c1175e04b40408170843f21a451c8dc119b6237409f41718dee1c12053c023010a2eb45e195b5066e029c5c795d50f2a51840b88a3b191e35f4957899b0b8e1c2c2a1922f0cc1029e0118031010a2f6440a8721014604cc26d87a70c56163c053805107461422053c023066e2f0c553857316a657444358a3b147235f44cd922b15ca2954472804d19120974274408580462da45b58b6114fe00c4051813310d228ec51c835717f6021430a86b30b5a099c16c8111284902160118dc117f6336c53f813316d22dac1ab8d0b191e2d74061932711ba0204053869f043e2d643ca847f0ff6323c477808512123a14077421f96d6205439087c70eae18ac2c786f91a5e144c44c88d901b240d2018c4fb0146087c023803085bb21a423481fb86ae28ea018c0230c2a2f445e18eb503f61ea40188125171e010497482678d6616b430041fb80462f0c55386150ae62d4c13381fb16fa09c635985ad05b1087e023802309f62eb475a9462830349b43d382dd187a09c2051c0a3007a004c051803d043e0602117c7951701087e03985cf007a016c2ca804700462f0c75a8b3b16fa03ac19c873c8147008c05183c3077a0e441d8838f1c0e1452051c023043e028c5458ba1173e070619a88688303008ca6140a38046087c05181810e4220540e08bc316661d0c075927310d20f7c51d8b75191e503456b93d9016e1acc2d6865d0a5a08820e0c0a303020c8410f822f03822cf453b8b2b28c20cd649085ba83831c84075846910d228ec6478d0b1afa2b5c3fd8975245216b443083351d9e0704295859914ce2b1448e86730b9508be0118321102a2cecaea8b8f01d63164a308b5314761ea42e98657191e3eac536803b0b621a742e594a30dd60ada0c0c0230196087c051804700462a9c5e88eb516760cdc075852b0b2216543598bf7171e518451d8c8f1afa1fc43f98f7f0302563a10fc02301462da45b08b6b16b621a45208a391a222fec27d8721102a0c843fc821f0f52195c5368b1b0b62095c51f90e116ad087e5ac847f0f2a2c9c53f85e30eae2cfc10f864d0b7e12942aa89bd137e1e144d282570976525c2cb822f1f5a256228bc6b30f5d0b0e361891c8147008c05183bd07220ec41c785151e7e0eca051c0230586028c5458ba1165a2e7c2a58b928147008c1618517152e2f0c0518bc48a2f0b0c3638567167a010c28b8b548acf008c16186e508d221a451d8a391a1635f45fd8dc112ea1fec38a80eb066e23ac2b381c128b11c565979241105e1c1604294628dcb008c5d68b3b023642d479c42c38d8e2c9c5ae80c302364d6443484a514722fec0aa8d2f1ebe0b0a363c02309f6530c02386e481472ccc5d285930236028a361c869147635f464780eb2452299c2e386c70d851b960118bc31d6a2cecada83370a551b664778a8111991b5601180ca8d8714ac932833b067a18b227dc02309f519a65bf865996522dc42b4c11b14f1099e384886b147635f48738267215514ae075873c8a2f1b546be909887df2fecab243db96f22d048b08b76801b0f6c58c40018002003217ac49124210b6e4cf8ad1120101b62d2806c856f199c32f42b58a56197c0c1801484fb16b432e865f00de560a064c33f0b2a05ac08980e1019108de4cf89b3119a25643348c1c843f2c9c59f8eff16b106060cf865881872d6c2c98b5c8173165482140958b36046c3bf40238186540c02d8095066e01cc01e83bf017234e43338e6707a222cc9a783b10b2a4e8c7f0857d05ea44941c08569004606020dac95911e609f44d9893d0706097411b40e3881e0cdc2ca8d7d12fe266487b91d713363c241d388cd05b61f5c15a839f157d025604a80e283031654387925b10b211c44b792db0ea9025606180730b2a) (ReplayFast.packedGroup 6 0x20400085b9154e15cc5a995d110ce074451d8a45073a35c46be899911c2019c05e8023216a17ea033c0670a82150c29b8741265e214c386870b26ba191449180bb119902f601188671472336c6ac8a4511c228ec4cc8d7d1ae22a9c13482c307ce4e2475c835b0e8202f40c7819510ae0cec29384470c86114c20d86a71a250b0e0118d59154e2c6448e82b595c241441fc426980462a9c134819f833a067c1b142698eee19ea040c08116d62d841348d2f056a1e541618b5881f318742c785a70f52014407c850909265862161c02316d200040bbc0470e4220543f1852508ca169c3d4867d0b1e3e94a468331002a01fc35c8176856b008c5b08a7f16d2219c51c80a519b61fec6e488991aae0ad2134c08104f62d84000826900462d843ca8b5916d62da40238321197e1f12134c0231a5e2dac53f8b690eae219c51d8a391a16336c5fd87fb0f8a372444c80590b4a182434f89450c0204441c483850616081413442b7996a4fc461e408180462d8459f88c51472336c5b58a7f16d2020469787fb1b9222646ab80a5056b1a7c40080010b4e2fec66d8757008e1fbc3fc8721123a287440882f9155203642898689056902060118b61167e231451c8cdb16d629fc5b480010f8a34bc0aa87fb1ab216943068d57014a160417c89e08063336c0188ae126f100c66e08cdb0b360bf49bc88dd23520c3409a400180021bd4011800106fe0ef43fd82c3000200c41bf83b1056e008c1c085150e0e0ec41c883bd0786020416c8c01004616542f18515077a16f470d8a51149610ec76f8cdb26c2119c63842d980460e441de892912ca10d439d835a8103008c1de851507021c1c1e183b30886164c25a89291386020457a42c380021a5a15bc51507020dfc34b8023077a1fec01183bd0e0e1fe41c880ed078610d415b85990b2e23bc46690e70456281452e835b00ee25a457a42b78e0e266c4948935140a29745258ae900ee1fe457840ed87e219d4076936a85430fc433a80ed25490a5e67a88c7151a0c2455e41fb8f1221945208d1114762fac957833d03f5097662a83f10d6616b46968725056d07ee035891d1382273c2bf84750952137a0e4c78910ca290461b8a3919b601dc3fd818710ae07240cb8c6883931ab479a81c91fd500060118001172e00c45cc8add173e2d6c0fd8747174107ee0118b9f0f122a2c4328a41147230dc66d8bfb0ff601dc0c38857032e07ea025c59d0b3e012a0cbc3f11a5a067461f404b80d624744d189cf09061162000c023000200f40658001007a011c025414d8cd60c640a0404b804600c45e58789000200f4018950f00e61654012c14d00b500060118031004a012c54b8bc3178a00049f68196844b1c9432f41c188ee3282000c02300021844018802500962f140d8945d0f0e163c5e18a97038204cc02889f510d2142425f8a3b1bb21284003835716ea16b43f686d48383008c5e18b3310d203ac51d8c8f15ae04943338e288003008c018802500962f140d8945d0f0e163c26d8bc3177a2a5c00081330c5601444fa822510d214242b79091097a28ec6ec800706ae1b542a2872516e900060118ba50b262f0c599886924ca28ec9208c8f1afa350c0e087110e2600020e0d463174906c60118bc3152e065e19a8864824b16b435986110b1e028e43e86fa800311dc000404b8062009409293ed032e012c432870727da28ec6b88da30145012e54d8b8908fe012c429870d0e16070439b419780464fb45538b8f2baa2f2c383804b90ca333451d8a41046208ac1198c8f0542344442b8c7514ce019c47289bd142e2a140cf9273009504960128031024a065c0d8825d0f122f3454d85bb12d209c639d8ea084bb00c40128125032e06c412e803110ce28ec4908d711b4616ea0fdce6118d106c60118bd91796008c3838789154e178c09988671476290451c90e7186e336c5fd8077066e266c2cc8ab51cc206c20cbc025024a18ac2c78031032e07ec3c3945d00a227d4112850900c2424425e8dd910d21bec522884b07d2079c47084f683f707ec12ecaab179a1c1c4d78a3b0147439c05141fb90ce28ec51c89211ae2439c6d187fb03f61c1c05141fb974e490478c8af4832f008c0188bcb0e0e56d40c38024824b136c0128031032e04943c48b35179a2a6c703412589b604940cbc023154e2cec5e580eb0f121c1c4d783371476290c29585f3191e35f48738e851ad6165c9788a67046208cc46688e5009e065c4778ac51df104964338a3b1ae2368c4328a3b0ff6323c69490e70146214c42a870701024c6c1618b3481471fec69487f9123a299c5f5833d0c5a0d946674025804600c45b48a7f16c22dac60a847d16c6028c2f1802516b211fc43284fb1476290451c87f91a1630dc66d8bfb2a0207ec099861506ae1acc12e827b1a5e3554638812526c109760998a41186e178c59f86b72c8e0a5c252880116ae18149ec81f7205107ee0118b6316b211f460a8b6910ca290461b8e4114722fec66d8a3b191e2d8466682e714fe2c9c0aa827b03f6215c9ad8c690cea03a47bf41fb90ca28ec6b88ea713364994416402580462d845b5803108fa2d8c0518b6914fe219c2148a3b1472342c3fc8cdb17f6009427d81711cee0ba46aa8161123905c6308858f0bc62dac35986f91a5e2264638880126c2148406c40258046))) (q (q (ReplayFast.packedGroup 6 0x1dc52785e7011e0fb44b1802d1a59066e52787f90ff60b2a06bc04b00522f34679802916c62a6c00085b91a161fec70d87f901ae28c40ce8c0081af00a45b18d7d0002066c5d3860904e2342c3fd8a9b0ff2315446a892500b2289447789591afa0fa49c487ef000e26646b88867051228e452289210456336c4708ae915a2288420d899b21fe0cf414386a701ad066e3f78869031e28e206bc8671e2628e47dc8cdb02da035c288864682e326bc51c87070b363ba2040c78910ce28e466d8a41186e02041f18c2281031fec3c4870700ee31a4038c4231bbd012e011802917961c1c3c48bd916d2003413d800110ce290451c8c3719b6293c02580230f8e1e244338a3919b6290461b8a3b1afa35c45b48aa7010201c45d685cd02e219f4359822500d105c601187070f1201dc5278b69154e35644cf80cb95a242ca038c7070f12219c51c8cdb148230dc03b8a4f1f2201c2040c0230e0e1e24553833b045648a4862835b0e82066c28040718f12219c51c8bfb14761c1c2998e9d066e2f9c4cd404b80462f2c5ec88671472336c5208c3700ee28ec55395770bf23c4c44c81cd133e012c480833720160202025d00b0a6500360b8800d0052517400085b9265a28ec51c8d711a1635f46e08da30ff6012c5e68b550e0e08c43fc83e91c360a241ad819f0c12187442b8a31175e2e4464b81fa809700340b880cb00524cb451d8d0b0ff651746b88da3148a238451c8cdb148230dc003800100e2012c0e48b4104ba0fa451085e683931824148404b8ff21c1c03b8a4f0ff616e417782310522188479285e7009616bc597404b8e0e0724025818685df342c3fd8b471f22386c63488f70f721022148cd7d1a1635c4118828880e32d340388e1a82e3032c006802928ba000453f8b6b182a2d8c4338a4114721fe461b8cdb0ff654041488b5d0c1205c4165867d0f950b2e4338a3919b6058448e82b787da308a0b8cb6b10ce290461b8a3919b601dca8087fb17f629fc69781551b9202940b886a913c10a465b58867148230dc51c8cdb00ee1fec53f8f9118d234bc05241d186860d0455e419790ae0d1c46e8abd11ae26cc81789bb1192146c22d40cb808e0036011802917b22d4ca2e8001265a28ec5208a39148a35c46be8d3d186e336c47080cb00461f1c5e58b532ba2465c2a0870700ee293c5b485b9001a2df40cb8f911ab22eb42e6867d0d6608920cbc8d714361ffc1f28329015e43a40788139052100360118aa7032e0032065c02317961c1c5ec9577183500a6014803d0046074406542b5867233f20e8c1d10e8e00a20e8c02900b60004011803d1d6a01cc2e78b7d03a2166c6028a3910ce1e544218b8e83a3008c45d87db1759065e1ee8c8082ef008c5be95d905dd02f65fd8cdb1a310206568899a8053008c05e8bd9056e008c01480bd178a2f640cb8080817b00a405e802317860204000867d10d228ec0238007056a2dd205ec1d1005205dc05e42c3a58209a6434846912422ba20bbc0010cfa05dc15a804682ef1ea40008081272605dc023881501b209a435c86b5063a0052134c67d0b4e197490a8cf681f3182413440a38cfa169c05140bd8046020401481d1000202f45c7879510ce28ec51c8cdb17f60c340118757175a0b0c7c890b50e120b2c46c40bd81f202f44348a3917f60d9601190b526f901a60118aa716fa576419c83d303762fe46e48d5702de08245108447060231bc4ad832b00ca01a436d919301890b0e01182c3175907460148081000207440118bc3008e19f417c82b50f9e0dac5ba41d1805200040e88517061b1acc304867d0f91074604081d1032f000433e85b9008e1fec3fc82b52726036417c87cf1a5a30fc0cb802714610be639088150fca1e9c2c7884b2c924f920e8c02303a22eb216cc1b70dc2197a0e8c0230ae6219c51c8cdb17f602040e88a3b000219f415a8eb5058742d419b8dc92bca38fa15ac81508ca07dc8ce93d9109a088205ec7a90bfa39cc2638cb507fe1d7c1d54029805202f45e280231786000415a8871174902f60118029017a2f6415bc043008d02f643480bd010208b651d892104590ad62d28609008e09a63d48691102a3eac2e98657294600ec9f88600845b35f42dd8027257d063e6e08cdb0b361a8c9bc8c3111ba1dcc09a40bd805202040008023017a1e543978b8f03622eb42cd86a31df502f601187a90eae219c51d8a411472290c6be8d1119b635ac6ac953f017a063c5d685cd1aee06c45c787d30d3e17fc2698601094a2cec0888e530586150429e84de817b150c05e41b18f5218742c78e450af20adc29d418f9472166c35193d115b102f60118a4511c228e466d82c307ce066485a84468053020401480bd178903c6032822d06521b9c1b1844d067a07bc48380f08063370466d859b0062105417e40bd80462f0c54b8757008e1f1c0d887870f9e0c845d2859b0d46163cab0818f017a150c29b92611c35063e7d28b4b05ae08b4199881f233a2dd205ec6a30b3632843fe8c550ce2284c5258917143a3ee456c402981020004014857100462f645aa88c51476342c3fd8aab1ae21fe462a88ef1afa08c41f4828927120d6c3a0828708ea18745c840679ab20ad2014c08100ce011c01487970f9e1cbc53d8321168e166c580402990ce28ec4908d711afa00a42dd40678046) (ReplayFast.packedGroup 6 0x2384720886f144224021c5c6b30b1e184420c84510749013e0b880010e361c941e08a09002a013c54d822b10d238a4490866715d221ec20687e70b65013e000817107821c6c504801503721444062852705de08c40fd841510d212d451d8a411472290c6478d1119b62fec6b5886f11e2235c47b89e513822394027820d08fa1e3c91e857f09be11cc58b404f80020f041ee84db046209ec0ec804f04ba05141c591690a7e19e2293c7c70e5a14845458b9300ca21a2290c86914762484647842f0b7507662c781d880cb019451d45118e4a1c6c35985ad0cbe14e4333867f0d0602dc2968513058a0d444008305079e0f4420683a504aa0f720b8c1710a03089428a839396d60b8e2688b7e82e303140b8839107020ec42be80ed8512001c52e898b07be0ce41e180ed15f6104c5fc8a21088e355c407839282e305c406281bf04e208c40c3832910d20f4c0dd8a3b1b922fe46be897f146506fe0df8a7f16b62d8c5ab8b5d0186104c43480a51472291466d88e11cf617ec10f41bf89a24e4ca448b7715062dc45b7924110d204bc25a8a3b14722914490867515ea0b9c1718d7d19b623840578eab037e21bc1c942f599b623842fd8a8d194105c60b8827100d209ec1ee4171a72605c417a8b6288a3349421ac66722a90bd65ab85e301b221a416cc41314720d7c66d8e7b18e109f65bb8839168105c64348a3b124235f465d85ba818b0004062851502e209f40094171851210d4000832307720e041c883c30cfa169c2be81cd0672104c0038c6517ea262c4d68a5d044603744458a2117f2176c1808c7100321884257871b05b2467c22840c580020c8c2dc80c5179a08945558b6b17220fa43c78d2d10ce28ec6be800716fe150c13e8bd30fee05c2062c001018a21a451c8cdb0cfa169c6e48e630d3e47dc32f82f5044113de3c8878f168509f633e85a710f61c6c7b181f7147d09a633e86090d6609f2062c001064616e4396826910d228ec51c8a451a1625fc66d88e109ee29fc1388b5716ba4e4c9f78f9108264b9c2a180a5018a111227bca4511c228e466d8a411a2228ec6be851109ee1f1c2804511845608340fd8187065201a423e8e7b1f2208243c78d691c6e0a1441f4501947635f465d800716ee01945b844fb8f0247da16cc7b50cfa169c38d8f8f0f02532424c825501fa05ec16c85da84d3000419180d9258213ec3c0826916c62ffc59f426984d20e8a27dc67d0c121acc2d391f704f9114638d83c906460ee433e85a7071e473c23885df0ea6471c52d84510cbd13e65c88b7f06d71e3c1b544f7947629040038c3716ee2db45b892130a9e2de2274d1d70cb5139e2868a5b22490f7622c83dc897b19ac2ca8e1d06ad12ee647866b1c420d5a250c22b1c960a42128c5bb16c901163da82551bf60112053c6890d0a01fa006c60f04a1000600686f5001a000428a839106fe0a241e1833708761562000c00d0a2a0e441bf8001014e0f243d4801307860a244fe8ce086570ecc2a5838e8003003428a839106fe0a241e183810e0e00041d9843b066e1ba4574859d1dbe3b6c56d8af8846720f437d40bf8e4e14ba000c00d07020dfc1c880010a2a0a241e1843b014e0cdc2148ce118021ba46328265017e08cc25085a115a2273c4af832b1116262c6858c5519b11286304867d032101e63f783be8047008c03c41a38046068a24ec0230cc504a60118128891b008ca91412f804604ba205c0230815120e01184e681a3008c0684481804635da23ec0231a950a0e011828288cf008c37144658046435a22cc023216911360118480887b008c34e44398046557a216c0232ba9105601195b4880b008c75a43ff8046404a1fcc02320c90fc6011913887cf008c8bb4145804605120afc02302bd0f8e01184f887bb008c21e43bd804655da1d6c0232b310e8e011842c8717008ca8243298046576218ec0230ae50c36011938e85df008c553429180462f42144c023077909c60118b6884bb008c59d423180462e7a115c023179508960118bd8841b008c5c741fb80462eb20e6c023080907260118bc2833f008c5a9418780462df20bbc7fb0f61035e2d3867d0cb901966858e1b0a86001c4cc8d7d147229144908cdb1b8223845748d691f2221bc4d988f7136e275c4ed892b0ffa019405782e70cee07bc6db838a801b008c0068bc3008e33cc01187c7001a2d845e18a971a1635f470d8543208a3a840ce82e71941032e48a862f112a0e0a025c0232bb22a340bb4029933632ac0868286804b1a143f6400d801a00f40238023001a22ec000802900b6012c01280cb0d7a182468a80b5190604445be833907a6035c4b98d9a81af18242d28d7d06ba037491d85dd0bd21a3c22e83311aea1272065c0230e0e01cc5d6859b030d0096011803d17a22a9c45d87070f12016c0398b53004a164442b859b0b422eb46bb86bd016a320c5be84a521fa2ac41e98a0512ca1fc43f98d91197a083457687cd0759009638387890049012e011874717950036025800d005200042dc80d70f12219c51d8d711a1635f46d187fb033e2dac70d87f9019605c66f78a3081971e244338a3b1a161fe43838d710ff635f462a88ef02e22ebc30482890456032a0cfc27b00671e244338a3919b6290461b8a4f0ff21fec52288e1005a00cc20e80a50872076a016c7890e0e)) (q (ReplayFast.packedGroup 6 0x30c0df81e996d62d8c5ac81e916b906fe0df8241048f08ac0fd81e9041909062688b7716e22db40f4cf3b1e29030e034804100021cb40618a7f16d609c45b18b5716b21e3c209816990ce3d6c51c8a45014a19bc17a40c380d206fc034804101860bbc11581870652083419c878f10ce28ec51c897f19b60fc40b4928d1cf6372431f816b03d1030e034804101864e4c020923b01ba0364960835d26d625944b78cdb197a372431c86351b6621645bb8a830d3506fe5e684f90449030e2688b7715062dbc5b68d7b0f1e12f451d406980021cb41918069037e2dac0618b56837f01a400083230082060c0df820983f60ca4a21418385c608920b8cb7f167a45bc5d0414596e2484c66e406980020c8c2c780410c2201a45b5827116ae2d6c9c9866b08264f540a2802e825f0ff41124103830e2dbc335812e80d30004191804100d22f341128b7f21962e849c980070cd616dc7ad89730eb65072034c0010c220104034810306720c8c3d9858f04560ca411883d30b2a05bc1048447064a079c37d869f219e0a447b1825882df26344c48921126a336c433875917f1040e02080692726001c52e8ddb0c22163c37d81e7000e262c960844680d30004191818716ee2a0c5b7804f8b2a1ba2020c001009e01a414483c307221454020816f02e20caa020c06905120e442be800712e61454020838f020655941d9410385120e442be800712e60f0c081860915f60ec2081d1ad04cd01060348001009e0e440c181b9051215f40038a5d13160ce428a879d0e3204cc020810307660ec42c982a10826222c6e4824117f1060e03481830af90906a5e8c6f1c45060e0278c3d00d20a241c8800712e61454000855321c1051634f915480d30004027879d0e3201a40b7817104821ae40c1814504de21ec29c867d22b905160c186b9013e00040b7858f192a21a451d8c8f1a1609b4333867f016e051444283d114ea16cc29c824700a60be42818530848f1e7419882471f4a3ef43aa426d83061ae43ce871910f615142d9846b1fe2466c2a882f8848305c40b7879d187a0904137826d0cfa02dc161833b065a0052137c79d0b66380c1c9426d8482015461e879d0e3209b400a839904de139c19e83b50cb909be13795fc84db1e7438c85870d6a0bfc32f8f4102fa362c03f4241987a1e7438c858f04da0cbc120426d8bd60e2a120c58f187a1e7438c824100a6140c7f884e71b1601fc0be82c1057a197a120cc950482515c35a836704da08820b8c16f0f3a1c640818171013a1ae40c183590726457429c4393891e0ab21acc1f303061ae404f879d0b1e18ac2fb86fb06a219fc05b82eb1f4a14c429c8df90b6505c6081879d187a05c4161833b002a0e2c1ac80b7065b0cb442486ef10950e2e63085b286b330f43ce801505fe0cf63ce8719062a096219dc16f0f3a0284156432f9b1602da175c2f305d50bfe38c8576858730f4120879d0b0e1ad41619049016d0b0e3ce84fc82e3163c31585f702e10af635a853082e31c642f5817084830cbc00a416f8f3a1c6435985ad19a205bc5248171030621ec2a486830377205428941718f3a1c6426282bc82df1e740b7871919a216b4359851722b600540c1887b0a7202dcacb95e082df16b433e8609208e175a034c069018b0e4c1124069809e0004396806914fe09c45ab80c50826030c2dc8869147629140528d0b11c24fbc2fd83948187104c5ae827114fe2d6c9208869147628e452280a5191e342c47080c30bf63282049c09310d1030e6e08cdb04e21fdc5ae8a7f16b6030c99388dd223e04fa062c0010f3a1c642f18041164e21a451c8cdb17f62d5c06c842315520d62034c04f0eae000406282c305de07ec0c3832900d20f4c0dd8dc917f23e4419c8d5702de0824223832718de2b3446c892b02e209744348a3b1afa52bc7da92990c7905c60fd8133020607bc427823082073d042d3867d0c42176c89291f702060902062c04f00021e7438c85170b5a0104161825d030e01a410683d306721e6c9398c3f0462037433e86090bb501062d686150081024e1f78a38808332cc0208266809f0314027828907860e4428a83810762024c1d985930dd1024e027851502e200042888012809f05c40628001009e2f345d0822515562dac0498baf248221a47148a450cce19d447082ff29722f4a17fc72d0f8e1c6c1e0853514123284292852d002a0b5c2fd86b900fe103484f8220812733cc2d686b3044a2dac6858e1b0cce197c3928bd31afa2dac21c83370b7a28b2027c0c5009e29fc5ad827116c6024c5ae80c310d228ec51c8a45191e342c66d8dc111c24c9c46e886f027e34bc2fd4093809e05c40008511280e0eda027c0c5009e024c17f8a9b04562f1c5cc8ba7248221a451d8a3912421fdc6858f1915e22ba217fc2ff046207eca5c829085ff14845458b93173621a41f48a3b148228e45228d0b1afa30dc66d88e11c361fdc6b4886f1f22150c0478a3112c606740cc835d05fe0cec19e8791052d024e049825190d208ac54d83348127013c049858d0521024e43480c502e2013c1c585e3073a28ec6858975148a238451c8cdb148230dc47c8d7d124237241f4886f144216ac638890104a222542ae85610e1e1fdc6a280930fb10e2e2f1962329fe2e6c1f4838b17021e3c4338f13148228e45228c3719b6) (q (ReplayFast.packedGroup 6 0x1afc0dc809f008200040068113041a116412e878f1af628ec5208a391e6a30dc66d8bfb0d4e21bc065899e822700043da85e31c52199c0c491ed0f0236bcaf8860481e30104000832301e207f45b140f180020c8c3d9858f01ca0104078827107ba08c42ca82ef037208b412e88691dae0cdc51d8a390cda49cc4cd8e6d191e336c1f28713251a21bc11b40f180020c8c3d9858f01ca012c02080f1047a044c0aa423d96b616543358a7f0e5a08b4593886924ca28ec51c8c8f1a16336c2e188851c9605be2a083eb194103c6000832301ca012c02083e901e2044c11e866b0b2a34b476b825e8227184419187b30b1e1afc04e81f3024e2a8437d86050046102c0898fd509de296c7c787510e3e0b42078c61106461ecc2c7822d01e205bc1f48b2d1516338420c875d12f903c61f488671a5a19ac078422d8c221afc0f9812700a21bec01181138b1228ac0ac40e58bc601040728bcd044a2dac1f4811302d72e443c788671a5a28ec333866b1afa2e8430491ed01ba10e2089c22516d6010400083231a050396025804101ca044c53f827116c62d643c78867147628e46858cdb10de05ac5ad8e7708f60fac165416b90ce28e466d800102d6487440b411381ca044c1168a9b04562e245a683351d5d08b608980e5044f0f7427b822d10cd05ae30485a51ec605ac9ec80fd8bd2316c11380fc84a321bc165416b8e363d8ca06411384a20394020800102d608343c788671476290451c8a451afa30dc66d8bfb11c24a344378d5902c2267c495895b04d60974065cd59251a0bbc22c8e3f11360cdc0898e6d019509ae13d8133001a116411881db066e3f6c0f7416b80021cb40a8816b10d228ec5208a39148629146be8d1119b635ac470928d2b16030c5968b81090616bc1f4886f0f1e19bc47b82cb133a26f405782e70afe0d8c09c848682d70544000860907d205a4543841907d216ec490819119c2219c333875d074905a62d287b50bc61e3c6968667031247b42eb8dfb287203f424c94ed04a905460008133001a0b74022cb81010a1e3c6f5400d8c2a1ed42d284fb001a1a3c349849100890396025839d0082000419180e514fe09c45b18b5b0cd616540a88b3f0f2220e46968a3b14720fac1f68c8f1332336c437928d1ab20b2c4d985410a6e356c5f141518082000419180e516b616545b1827114fe05a490e8b6502a22c9c93288691472336c43781611a890546387804100020c8c5ad859504e219ac53f858f13ea12b469784a508e2392c85183a5127e297c1a1834107d62c8c466850f11fd03960008323008203940fe816b07ba0004191823d0cd616540a88ed710ce097e3c88b24847b2a2c13a41fd845606fe66f8b9882d705a4191816b04620a444348595032b1c3c0de416b82d605be33585951dae29dc374416b8b1e1ecc191861101e221a20b4c6110f66163c38d81bf1ec652343f1884b002a15bc14f850681e32a2c51d8a39148a342c66d88e118aa386c43781610cce19bc6a2891d173602bca4681e700761bea072c0010646010407280f1153608ac5cc8b4d0cd63132078c001008203941ee800100820394099832301e216540a888670f2229ec37441518cd63da2078ca8b168a0fa43c888391a5a28ec51c8a450cde35f466d88e110de356407882ca81cb04cc19187b30b1e178c4fa84c3002a52340b48bc7153608ac5cc84190cd60fa45748337180200bc1d28edf01ca28d40a8416982d208c422c82910b2a2a3419b91c882d321a451d89211a16273404240ed8806012412f921b0edd031654d8b9909762e9a018c0311a89030e647828b15ad012e02080ed018a012c0dc8041018605a4177827104560ca419c816f041a1e3c4338a3b147235f44bf8e6d19b638dc15a83f91cf64a340fe816b1a2505be0b4827101860f4c19c832904560bbc025804100020c8c118859524e606540b7825d0d7e1844222844703e6049c1368791033e01442198159203e07920b4c0c3008200043969393047a29fc5b1841304d62d643c7816884d7104c000858f0f660c8c5ad866b1cee382c52b880111c22a24222423d89a2030e020818716ae2a0c061820910ce24849608ae8832b21c40fd41838d7e1844380404b8082012c076c28907860e4428a83810afa0ce400383df131629740e680ed082637246ac8bf907620bf45fa8c65297a111417283b301ba088c0ca832518de24742f482f70cde0ac48b6406987620a248b7838e809701040c18069044a09c4115820d0f1e061c4338a3b147235f44bf8cdb1cf64a340258d5912a501a60348667290d08265bb878f16d9060e020823d03060824112418380820004191823d0172136c03486670e5a060c5b58b6316ae2d745ad86a32482510c7178c17084a109c120c4b5096611220c1c241030508f6000832300d2199c020823d179a08945b58b7f21962e841ef8bed0b6e088c38781bf17a508f6308800106461ecc034804104820bbc138822b030e08c419c859506520f4c0b78447088a49cc0f3832504ba09b43c8819f13ea014426184bf0b12005424e81b310ea09ac11e930a84db165419c8867187e28ec51c80e5215639b466d871311922b32120c001064601a4333804104822d8c5ab8b5b0b2a4e4c9f78d2d1c1629443ac94828483134406141bf8f66346a061c0010646040a034c04100d2) (ReplayFast.packedGroup 6 0x2562688102810b000c45d87da808b0c54022405780e607ec148822b0b360652025cbc7153e2ea45c595a90da22d3a020c0d90082166c5c1836b16e10106516897313a228ec435878f17061b2c5954029978e2ea45c58095166d00363358ed705b9002e3e38ca0800701040258003044a14546818b6a8007012c014804100060a241c883b1076610ec65b4003801a0e74025802900061d5c020806900ae002a034c1fb08b2510a02bc1330eae000439682dd01722d6c5c98a8b010a0cdc3518ce1160210644b48dc9040e436ca40400b80160a241c8838f07623a8c1d9400b8172032c43484690d4628ec51c899919b63704618818f11ba0bf43b98a79205e002c27489b2801b012c01480030eae010402b813325821404006828907220ec465b83b2801b0034061405780d2015c06c80b910d2032c51c86a30f42063a006c2dd001a2d6a065c0b9076607ec5ae8b2f172619ac76b40c586520bf40fd40c3a88607ea02bc22502e22daa025c0290002000c3ce871900823d0464a804b018a139c1cb804f0186062c3a6807f07c6015ca6482ed013a0d446d540c382aa030c1128515175e2e445aa8b3d17a621a471483e902360cdc6b68a3b0cde43dc67f80df0c91015e61e8c951e821e7438c874d00fe53246fc82f11b160d447f485871e0e32c2027cc9500ae013a062c001000632547a080290f3a1c64020872d0c4609540c5869309f611a406182250a2a2dac5d78b3d008621a471483e90b36046c19b8bd3147628e433791d706be33fc5fd8dc10fee4c1c0da40c388d2030c144832b0721030e23488691472248466d8bfb0f8a16ec1b2406580ce3512025c0010006325401480410186015c1cb804b009f01947a0879d0e3230f4062404ba582012c0aa804f0d460ecc0fd84d116e103163108ca503ea1d3403f8df905e2362c07f814f23ed030e9608001000632547a080290f3a1c64020862304aa1a4c27d804b009e1a8c1d981fb16e213445ae408fa6f21f7a032c09d192a1e74156404f809e28e44348515071e015678b83b2809f336c5fd8694809708945b5821901062dfa014c001000600a4025804f00aa0554047846908760194144408f8002000c02080290096013c02a879d02aa027438c8869147628e4521892119b635acac580c3018a2004047877c818708940618ba0818b226422c80c30109023e4f5912480ab000400180290096013c02a846908760a241c880658a2a0e3c1d88337161101560008003008200a4025804f0f3a1afc01b806510d228ec51c89211a1635f466d8055073219542d8808f1002205406284cd0532181c82786cd224a3f9c11183cb08ca0f4473b8b5b010a2e82062c5b106a24fc40bf80db01ba043c0d584391da60792047c79d0e3229b43be865706a205fc55793f101b6043c03d849b1e8501960008003008200a4025804f0f3a0194034c39100d215f2032c12f0e3221a451c8cdb17f625ec3be8257258203641c140378b1e18442638037293d013e35f809d0f3a1c640c0861503e6049c18894d70e9a015c107815928222bfc0d982330df9012e000879d08c21c6461e80150ada0c5400080458f3a085c42540298f3a1c642d286090d2200a435f860127e20aec89240298f3a11846308f550f3a11846308c3d0c121a442d28719019e03542f4923b0c021b5c6c5400d89a221a4541804516dd000e020800100060e4428a8381002600341e18289072214541d9859b0dd1003638d838107860a24006804f076100361e182890c1219440c883c90d1e1a4c12a400380820004396800d009600c40f4802910d238a451d866b018a000c5d04031848e0892014c72d00622f345558baf17220fa42cd878f095e35ec6968a3b148228e4522866f0ce235f461b8dc111c2325c70f86a500ca267c4d9808f11ee25645128d4508ee00a2032c3e900220704559403180ca2a6c5d38b8910d238a451c86710062063a032c5b90e5a000e1f488691c5228ec5208a391486291449080cb0cde19c46be8d1119b635ac4708003251a21bc0b082c9133a26f448e80650afe0b9c0578b8306c604e408440e58f0203fa065c3e9147628e45228d0b1afa336c4708c551c3616ac6ac886f02c219bc49588631239012e006804100021cb426d83230172012c5b5827116c62d6c5ae866b0d464904a218e2f182e106c20e824080970c8c0258d030449012e19180b900960bbc11581fb04621a8ca2184b502523bcc20d841d09661d844cf828728b1012e19181bf19be0c8c3968b93151621a466e880300c901160618a3a801b010400085e301ca00345e6822516d60fa40b582250b1e1ecc1918ba10cd616546968ed70f222cf41168b54801b0104078800d008a29fc1388b6316b22d6c3c7866b10d211ec6968a3907d6336c1284045801a01040fe800d01e203940dc804100020114177820d04621e3c2ca847b10d228ec51c8a45191e35f466d88e102924a344378161133e24ac4ad891d07ca012c12e826b07b9012e63e88251c31011602584f710ce28ec68589cd0089012e0a888691476290c6b5958b01860112006c0f1009600042d28609001a2d8c5ac8d2f0f1e219c51c8cdb151a22645b288010e364f64a0680fc801b182400080f1001a2a6c115841915d20cdc76f892118ca0e14433822302221e1c40d400d81e2089c072860901e2))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec6858c8f0126000c39680e501c6200c4638a8d23820c249938b0a81cb000c3968867148228e461b8cdb1f16038c38788c7151a01dc14740e3abae2de454f80ca8127000400185a7057219f4b18826910d228e45fd87bd0002169c33e963100060ae4134886914722fec66d85b901c635e49608ad31bae2a34926921301262cda071c869148635acac58a4511c228ec68580030e5a001c0718b772b5e2d34acd80d522ae0e52071c869148635acac58a3919b6290468880e30826032a071cb4116522db45b88f9110de01242578d69107d037e2178a8a81b303dc0ae40b180022f74139856a800f13dc5c4879b1699000e001800705de08ac0c38225039207ec383878910ce290451c8cdb1b8237245fc80c50d3e0ef406b8231082a02c4a2c40d78002169c33e80d70a5a14946b39434800f000c0038bcd15562ebc5bf8bc50e0e1e244338f5b148228e461b8dc10a861fbc3fd80d9025a2e8458a8675195605dc48e8a1f021a176206cc007178a2f343c4886714761c1c68587fb16fe1fbc7ad8543147237045208c3700062ebc55580d900b2166c64b8671144a266c58a810d123a036e1a389ce81b3000451c8bfb0cce169cb1887bc81170004b1880090b1e1874155872908564acc9e0883702bd001e0038bbd10d24aac54b8b75147628e452280d51a16336c470808b2aad032e4338f5b1472291406a8cdb11c2022e54680818bf6150c6504007800e2a6c5bb95af07b221a49738a39148a03540bb8cdb11c22b34222400780061e244338a3b148228e45228d711a1630dc66d88e11b461feca808081000e2dc4a448b6f1aaa3e4409f40818f12219c51c8cdb148230dca808a3b1ae21fec6d18a4511c2022c003c0810196001c2f380d588260292065c3d908262884638408b800216e43c488671472336c3838a41186e01dca808a3b1ae21fec6d18a4511c2290c6b587f900062dc40458f910596267c2f385a713420fb46968667033a10240cc96311652050c64c828505021d0491083528187321cab240b1962a1e243838c3715b60d1c46e80b11cf60a5c18d819680170cfc08d886b1476290451c899b186e2fec6e0859f0b3a30b4776929d0842099448a8abd0ed2421c402813a8013000430e81e28007000c2f180c300122ef45e28b75172e0f6419f886914761a6416c400981864b040018009179a2e845bf87070f120f6419f85b710ce28ec51c8a45014a25fc7428bfb11c21fec3f783a7075214a484a400981864b0400180d500122a6c5cc800b27da18442c780cb07b2178c35980cf14962624acd8435088d002606180d50bc61e244338a3b147235c466d8bfb1b46002406740d5a5822ddc54187890116219c3fd841f148228e40528c3719b64d7c2f340cf88460cfc66d8bfb019e3722068cb7708460cfc66d8bfb09c6033e5548d5726c22402005c3d910ce3d6c51c8a45014a19cc66d88e10ff637245fc8a211bda1112001c00b000608ac0c38225033e0ca45fe4003801651744338a3917f616d4005945d10ce28ec6b88da314722fec66d897f1a16178c6e48003019e0024acd83d90c723fba001c0011bae20046e4869f0b4a1824552867d0bae011c06b8003242a14b437f81e3052a03443bc40cfa8ba28ec6b88da31472336c5208c3716ee066c5ba400b8016030e115822503921c1c3c4818705de178c4338a3b148228e461b8cdb17f639ec03b833f1b9243849b0899b04ca0b6a05ac001048a08eca1987aa801700042d28609018602d455280cf27da0aac16b92c100161eec5e6400b81962ef40058a5106f6292a005ca971a8219c4337800b008d032e3c4833f10d2032c51c40cf818602d44338a3b147235c4685897f17f6368c0678bcd178a0cfc73687fb283a09941ec8d410fde020a067c867147635c46d18a3917f6336c06180b50bc600245de833f0846032e3f780c0801301c4040928d215e0cfc21190e1001239b428f40c384f6022a05ac0010b4a182433e85d72c621acc06b812524290256342920481172ddc5418b7f00662dd2042c3550001020e3378671123a2bb4b05405b8cfe1c6c29283c10a69015e2d686b3016e000c22f404fa4463fca020cf450115008e16280b6801b21ec1dd8014800f1ab4213889a800716b4181400180021bd40014001800601cc0008023000e20742bd954b04ae129402081fb0b36003412e8e9507fd0036001805b0046001c02085cf030e0f4c01e829103f60bbc000857b04ae01cc0068231091a0c3477e80e312e5010600180010b9e016c9c980d923aa33fa014cd3313fe229a006c0030b9e073445d803d000200341cb804e801b0c8c3ce86230109001e011800300b600f4003805710d1001e011800300b600f403980070172003443494ff0379001e001807300b6008c0008323000e00f401485cf00822ddc0418ad2800f000c2e780010046000c45d805b007a01cc0e68323000e0394042400790d228ec5208a391a1635f40038c371b82315465d8b7716f22db45b88b41041235142578c97205a534c35288f6810b13ec16a94328047000c45d86bd1ee6000c02d8095117602d40c383d3066e00f414886bd00e60004115870f010a08c42ca81bd180a08e46bd896501d608341ad825d0f6651fc4a68223004607d48044095800622ec05a805b00e6021404a403f8b1e00fc0c181d5289d) (ReplayFast.packedGroup 6 0x3e9201fc39b0c05002e4358a3b1472002c4cd401182ce19b41eb81a080172fec6e0829c80070044058822b0112067c0018187001608340498eae80170974115819f0f2200f4148870f05de224c01f800a816300441158089033e1e44001803d05221c3c0c3807307ce50c44bb85950b3630dc11881fb01620392044c0110456000c01e82910e1e061c03980c901961ed4246833f01a208343c7808901aa29bc0fd40d591761af431880ea811308c4044886a81a30974039803f043a07ea065c25d007a0a44177807303921e24065803f041a0cfc207886b1476290451c8a2d21ee30dc5fd85a30f3e005a065c1c90f12097401e82910e1e0bbc449800b801607ea064c001071a032412487b501cd0326008822b000600f4148870f030e01cc0e4833f019208340ee81fb01ca08c42ca93311af50326000838d1176163c3e0862b13ea0144945850908ba0abc2658ce31d85024e51c8bfb07cd02262ca8a14802f0cfc84a8385022e2452008c003007a01cc00880890126082400b80c91a122b4a064c78f16562e2c5c1870f0b364eda00bc001000603c40088093000e22ec3c386bd002d024e0018073011200fc07883230172136c396803d01262a6c5bb8bc7166a2e645d388690cd60322049c07310d228ec51c8d0b17f6024ca01943c812721a451d89991a16323c05c8b7916e22dbc38791d70cd6355471785c51cee3a142a0810c81130004008878701e20224003824902250226000800301e200440998787007a01cc17d83230212022454d82e1173102263c88b4516822d3ca728b468023000c01e80731126034408780cb10d628ec5208a39148629144bf8999186e2fec6b588e12b162b4c06a812f0e1e024c3cf8f5b07b200443fb866f0ce20224622412f975239f459b40d596f21c3c06a40ed895e325c07640cb800600f4068810f01e201cc191886b14722fec56980cb045250f2087c00101a203c400188bb0d7a00fc08785a50c12320c5528631028e316a087c10f0006034401f803d00e621ac51d8d0b025e04e45cc866b2b3504e64358a431ad6562c52288e1148230dc0818f5b07b219c433580e317362e040088d450f3e23da097c86b147626646858c8f000601cc5948b6d16822dbc6aa866b0b2a171423d8e7707b6170c07082e90b5208140ff9496821f000400180d1007e1af445d80f10f6a005e3188de1000216c435e8d051b5e1c744558607002e4fc4218410d85d216a2075c6091b5e320a068c0f1000600f4099810d01d604a402580d1000601cc54d8b77081e219c3fb8f5b07b20cfc05292e70cde0d7c20040d1800601cc387886b14722fecafc80d1095503ae086813301e2000c01e807301ca04a4075812f1536043a097c00300e621ac51c8bfb1f8604bc38785951cf104be3a48b448253000412487b502270e34073c0e70e99043e0a08b98821b00040788003007a01cc3d982fb064604240868b7704522e62086c00300e602e443580cb147628e45fd8ebb1f850426315858f117601cc35e9585129a15340d7849c8193046c19f8a3b1472475c4cd80c921ee2fec16788cd253a0e7a076c5ef01d9040e0a08b2c819728ec64780df0172032c5b840eb950603aa078c747000500fe35e88bb007d03ae0a08b6e81cb000431088bb0d7a533c64186311b5102c62c788bb0b4a07c47e580b081ab2dc45b680d18b361dd2065ca391b822de45b7913f054502c635e860914063a5c2ff40939706002c5954081894a100a001c0010102089400183a31af20ef47c940818002024c0018081179a2dfc1ec92c1067e2ffc5aa8d7917a61c3c2db8ba11b762cf410e8baf0b9a0c8c3048aa5172205a462d809f0d7e051c2ff40818126000c960808116ee0f6419f80b1173219ac73b85b71c16292c65e80c10faa41a2058c33f07b22a6c1918b8901622f1c4348d310fee248433780f2816300043e38d7901822d3451c8eae81034b0404980030162032c1ec808101aa219c0758a4b131239dc6a08a8b173656c42fd8671067e29743a590a2810300041ec872d0f8e35e40408839168a0cfc73b82b31495032e0008003012602c40688d7916f21c3c1d740b1a582024c00180b101e20004396871b1af23a7c0038867019629045438a7b1a7a371a058c0930006040c90980e51efa1ed410480b10289040e0008a832582024c001871b1af23a7c13e8b41000e2db451c8bff083e340466d885510ae0d041a1864b101e356460740f190d203562098a3b1472291406a8d0b19b623846a0928d151a01c473d85fb0a865882072c09315062de413e8b4114821e4461b87f70fea534c165408188260f6451d8a4501aa342c4708e771a822a2c04040d181262a0c5b7827d168219ac2ca8a3b147224843c88d2d191e336c1f583ed251a356443782cb11e2125c2a08925052605b2049c0010006024c0688bcd15562dfc5d092c1067e2ffc5aa8d7917a621a4387833f07b228ec51c80a512fe28b45fd83a70b2e42546a282030bb1038e208825281a3024c0718b771732040c5e380d1174e3e4c4349241105e202440580d51c09034607185e301a231fa071c10301e2040c04980e30aae0392081c09300063e5407ec0010e3607dc3f1900110c216cc121908b23ea1d32078cc7f01d7336c5fd8dd70eba3f1c90940af91e251c405740e390ce28e466d8a41186e)) (q (ReplayFast.packedGroup 6 0xb60008003069202ac099802d0226165433588691daa28ec0138356805b00040018349015609ec09988651472336c01680bd025719ac06240bd80021ea40018349015610646e482fd11321a7c5c988010c2a02f2031c00100060d24055810f0266018c0958aab025f05045d0406380021f042c7862b00a2142423880d500060d2405580cd0cd6018c904412b8002000c1a480ab01aa09ec016c13310ca28ec5208a39148a35c461b8cdb11c2368c1ab8b97173235643fd802c818b1654062410f8002000c1a4812305de072411280ab001a08c4148810b041a10b43ca88651472336c3f887f308b22a34115810f082a07ec7538fad03f1042e11280d513ea116411584a50215048e001800d008d044e1178b96821f1ea435985ad0c2a134a006c0010692194c3928109016e00162d98005001a14940a5410d8d66209a084c0010e4a0b341e287290ed64ee2068c47f1ae2098438391971d3a3a142548ac8819f185c00040cd97321e245cb40c59d4a00ac0a040c38b4a09e205ec4d30cae16c2058c4f10001023e35a884c807f3cd40a686a31725007e3d99002802b161440c884a8007000400a808f041a007c001803f0e3215ec3ce8257061a3e5c5228eaf1a0a067a047c01f1086000a01fc015030e000c00f833f039201cc01e8405007e08343ca8a6f10ce07ec51d8a3913362fec2ca82311b36044468a403f807a10148588001103a01cc2ca859b046207ec9d48831007e459a00fc015030e000c112801f067e0ca4153401f802a08940c382ef00061d5c0e48329011e08343ca88671472336c5fd801f046202f406680b0817b000c00a8187044a0724047820d0f2a007c118886714722fec66d8757067e02c49eb80ce81730124704921b18e1007e00a8187044a0724047820d0f2a219c51c8cdb003e03142d286090179007e0008015030e0724106879510ce28e42d3867d2c62007a047c015044a0ca40c380030f4e023c05c82310b2a510c0fd83210302101401b869f218102e60478015044a0ca40c38003067e02840fd8a3d080a022417c40a1800218743d3858f1c8a40042f681b10302078425b408f802a08940e4818700061d5c0478517082a21a451c8cdb17f60cfc91c80b0811f000c06480a2803f097406180ce802b000c00f801500eb0004a5288bb0549007e0008003002a007c3ce807100ea21a449094a51e8611c406880a10b2202e42f28eee80eb000400a8075003e000c3ce8de100e2039c7a19597016e21a451d8a3912fe336c5fd92c1011e2aac5bf8bd317421fdc1ec87f5067e396c1d481091a160852084c8d52331023e2d987c2803f000400180151e821e74073807f020e062c08491252992090c80080ff1eaa4b044348a3b1472290c4bf8cdb17f637046b5949109e61ef4086958b0cd20f44047801f1a89042600085a7000600543ce80e700e23d0403f81070d12177c24895b301c903e62c9821e81e72e043cd8b4481d72d543cd8b9081a3150c335888317362e845458b6f0c9e1fdc19f80f280e31e74073850d225617c200ac047002a00f406887c700ea03ac3e788671476290451c897f1b8201c45558b7f178a2e445d78f5b07b2166c3fd8b1501b61c2c23a84a723e218dc22d40db8ce219bc48e80db010501c601e807501a2005407587cf10ce28e43e392c100e103ae01e87c70006010c9608c7f00e3000c3ab8cdb17f60bf40588b70802b00f4068807501d600543e780f900e208a45d0407181a201d400a87cf10ce28ec68580eb01f229144708a3919b61f1c00187571a8201c433588832382104c6e484450aca0c0409a40f996da2dbc54c8b74802b03ac001803d01a21c843e387a90086456c9608cd1002a06e44348a3b1472342c66d8bfb0212355c2ca866b01420714aab40eb800603ac2d280f8821b37045fd8cdb00061d5c05886588213000c3ab8ba101622dba075c81500021694390905d0fca13d418b861281a3034400180eb00ea205439087e30fca494418b878481d7000c0398075086603ac078c8150f521c8409540eb8f52205439085ad1b1a29b48ad865729460eac9f886eb0c020794376865e81a3000400185ad102a1c840fb8be081630cfc2118aa926c2236204ed4a5000101d600188430002000c3d380d10de201d417c88691472336c04e80471e8637842388f55017202c4050409d8002000c04e886914722fec66d80d100a60be42c787a70a2e011c3de87191fe2039c2818de11b9201fc05b85b302f6069204ec00301a20be43d3809d008e039e00087192b790276000862b0006060406882f900ea163c3d380470e323fc47a191250bee01fc238824301ce02e404e8667014321a451d8c8f1a16170c7b5409d800207d407b86fb013a0ccc4258c3d024605cc0ad8369036d0276050809d0c65039e05b85b301cb05ec3db40d18002000ca5280d1008d0356000858f0f4e18ac1c6805113ea537c1be84c1129603dc6f840d18b1e000c3d380cb9f4a0cc440a87210fca44ac58d40758006032c17c8074814700042c787a70c3a391480085a70cfa2a940049631055608fc05183fb0d720bcc88540cb800632540448046819300042c787a70c3a391480080ab0b4e028c55286b9055630f41988258811300042c787a70c3a391480088150cae0222058c66b1742024e9868b928113002404b94331d1a) (q (ReplayFast.packedGroup 6 0xc00e802d0e321e74ade91251e86090c01f80b70b66565c00287b7058212e2016c023000600740948133005a00fc4328a3b1472323c6858cdb01be00d4025804d151a56c45d3882f018900d601a800081b32e9c062859311b901364328a3b191e037c6858a39083a0134062ccdb174e2e645e3859318620362026c41d0836219451d8c8f01be29144708a41186e342c51c80c51aaa01345c1924d17523c4c3cf8900818b2e045c9883b29fe36e201ac1090b663d82016c0850006008c00e81290266178c4338a3b147229146478d0b19b62fec470803f0832355c44c8801005a588c7688d6109ae35548ab8035178e250c3fa8c3911de24749b0890914ce0d0c007847301dd00d644d88991aae203c48081cb083d00b638d940d00ad008e000801d0266000c17d84ed0c56163c01180fd005a2d545d08bcd0cd61e44062402d8002000c00e862b0b1e03f401184ed05f61cb4016803481fb00043d982fb0e32039c2fb8ff1277201fc08081cf02f203f440a88ec81fb000438c8ff127721ecc07380d111d900b609980bb083200b443440f580021ecc17d83490e3615d418f80d11fe2007cae08f6300fe05d407a40d98fee30e2068c0010e3628242ba82c6805b0214335859500060e7451d8a391242323c685899919b6121473b8d551ab20ba401640bb968a1e445cc40af86ae024a016cd571872328424b85410a6e17249ae80bb21a5008e0008003003a13b417d802d015e008c5d7812d179a2aac5aa8ba10f2220e422b880101fa2f4c1518417023e107a011c001000600742c782fb0f6613b41a488691472336c20c8899100203f4011871d0e3e212c0c282eb06660c4c18783ce815f1ecc38c80e70046018e05b8004806b0004001801d0b1e0bec3d9834910ce28e45228cdb11c200d2026cf19015e03e201ac41911322004425832505d611141e89060805b1acc2d68618804700043d98ff12b7a4ee403f817d0202073c476401d810a04cc016801d033e072418e8225118a28ec51c8c8f19b62fec011823101a210b422c8d57113201346ac8595087a510c7d6803508824052026c231041a067c4628a3919b6018c0cf88c51472336c44d869f113220041068bfb148230dc6888a3b1ae2000c2d68615009a17fc30084a5099a044481484e50712042413f84670521018e20a81fb1d4e3eb403140d1803a008c11881c9005a067c4628a3919b628ec112831d026611646ab889b01a2356403486a3030208ac4378707083e23c4742868081a302140cf88c51472336c44c880117f6250c1188a4511c2290461b8a3b191e0bbc099804d030207ec994806305063a6401a84790abd018e17780030cce001414887f10fe607e2026c001033e000c1a4822b075a107c084872503ee04442d988b68047000400e81c9005a067c4628a3919b628ec6b88225063a000c08280230c4200fc22c82fd113207ec8f68801299e17a4347847120be3db4111940d080a1d02011c01d039200b40cf88c51472336c5208c37044a0c74001862500c6116417e8899113607ec400869f01420eb49ec8200803b00b40998003003a1f3c4338a3b1a1601340118aab178a2d545c88ba120da35540a087f9000a03443418bcd0e4206ea011c001009a00b400e87cf10ce29144708a3919b6290461b8a3b0266000c01180d91a5a011c1e882e901fe1c8440a813d1abe1034a8682fd09fe03145c940ff826604bc6b88da301fd04be0628b9681ff04cc06280bd9732356405e40d9826619ac338866f15162e5c3fd8d5911aa247420c8dc9126222640f7824c804700043e7800301b2008c696404d8002007400181050c42013400083492866011c1fa8e8d058a10ac6d58305041611b4511404d8002188408280032c62178407f921505be011a01fc0010cfa169cb18401d805a04cc09d801d007e2aac2b8812e807f136c087813328ba4cb409f803f1476290451c85e31ae234f461b8cdb17f6011c6d187c7009a2d2c5de82611ab221bc94684191ef60e2447883430d01013669682e9026635641f681770bce239c20c8b4d11b2013490d8898803b0004016813b0c56000c082814328ba4cb400e8a3b14822aac5e28b55179a35c46858d3d186e1c1c3fd8c1b0cca01642b18a25028a1a3c3f7905f1026088c9774145800204142e885e120be11c41b04143805a043a00ec00100060d249968a3919b6050ca1986930d1e011c1fa82c5078e36ac7ea83cd2a1a288c00e852e82874c348f6403fa8ba04cc09f831902822194696803f172e2e645208a3907d610741f68c3719b6179a09fd45d0cd619bc5458b45172e2e643fd8a07059504ee0008003008e1c94002867f016e04e69dc82c51e09008e02383d10e4a008c00240d981b2000a002c00106920012087c2f9008d042e5a28797172d036600083490cce011c002c72502120012011c0231e0902f61f685e680c7000408285a70c4a1a1c2ee86890d0a122403f905f047e0614313402d800204cc001834904f6043c01682ef0392089405582310b2a018c106842d0f2a3a9c7d6952f10ca28ec51c8d7119b62fec6ac8459288622646ab8035105a2442031c00100060d24055802d044a0724087838d00a21f04315858f13ea042c284845d052201a420382df0a0a0362016c001021e04cc00183490156018c0168aab178a2e445d087950281) (ReplayFast.packedGroup 6 0x107c34f953d1d3900c601e8025044a000c0a6943300b207ec01886a322e6002202cc003029a50cc01e82250b4a182422c85d702d6226440093d90065002e3a3800a805703fc6cc808f0cbd00062d38003003a01840c481c5196a0254391813b0001002e0058046801b019c48e400b80161d5c00e87c700b221945208a39148634f46888cdb1ad60034ac580630056040c5d08b97168a063c3fd8b9306422e0415b87f9009205dc47789bf121216fc0b4873f210610fc56640638016000c3908815281a018a006c01d001601644328a431ad628e466d8a3b1ae21f1c3ab827b0086562c006802b172e106404987fb014a0304190834106862e043fc81590db10166001800b0e422054a068059003a0e6c00180ff0fc64f640c1824f012e148c09c406d8e422054a06943327b2002202cc025000603fc00580570f8e1d5c00e827b0086219c51d8a39148635c46858cdb1ad60554044818f2b162e0c3fd841900b20294060893d06820d0c3fc811f0db10096001800d004901862d280ff038a01b40c48723030a029a02bc7210b4a06240d0400b8e8e002c0234041824a1f2a005c7c70082002c030805680f705dc4d94061803a21940158a39165a2e845c98dc10ad1015e00180058e4a001403080b6801701043e3800b265a28ec5208a391ae230dc66d8da300ae01ec69682e900562e8405e8b9680f704fc6f3405780061c9402b806181fa0b140af404180061f1c00e800b00a64cb451d8a41147235c469e8d11186e336c6e08da3016a0094057807b0cce19bc020806110de0b2c3fd8ba51e2a2e1a030c01d16aa2cf45d780ed1721010630e858f032a4f647b181d700c1009607f85a7004a1c9409d804102bd02d6001800b01fe1694304816b063e01ec333923b0bae00cc394834f059a282406f8daa80f7002c00e839b000603fc69683d1036a408c6d58041930a0502019c197032a01fc16287d08017002c023402b8b2a19ac001839d10ca34b47528a3b07da0fac0158c8f13322b5c2a0806b11aa26ec492935d08a60102005c03d008e1f1c005827b001a219c51d8d71191e342c6d180330cd6165473b82e906ae2b5c9048d5501c21504650813106824c6a019cba1172e00cc5cc400b808e00f409180470f8e09ec00e8867147628e46b88cdb17f637046d1807b015e02d45d78b3d1e1e046c2cd86a10d4a002c9ac834106860afa05ac03302a902be5d3818f179901ee00180470b4a053407f80b500f6048469683d1015d048603d85a5008e199c30482ab032e175c90a82de816b01fc08385e8815f18242f480b50242000c07f80af036d00360068002832303fc0c89433033105569868ba4814f055405385a70fb9071607f85a710c1070616f80f6803b000c2e7801c810b02141f9400189c20002036c06d000106fe36480008037006c00041bd88aa00020ddcd81000106de3d28000836b1dc400041b38d8a00020d7c77b000106ae1a68000834b082c00041a195c600020cecd6f000102360468000833735e40004199889600020cbc74f000106560f18000832313cc0004189a0ba00020c3c3790001060e25b80008303073c000403980720002055c0ab000105fe2ba800082fb084c000417b84e600020bcc263000105d61ba800082e7371400040fb81f6000204bc097000103de07b800082e34004000416b954a00020b4c0851eed059e575800082bf3c14000415b8a0a00020acc0850c510556313800082a3237c000414fab8200020a6c6530001052e476800082933dc40004147aad200020a2d6310001050e82f800082830fec000413ba772000209cd3bb000104be6f080008257419c00041299abe0002083c10700010416082800082430dc4000411f810a08d2084c377000104061b9800081ff0d2400040fd87ea0002077c3f70001037e1b78000815f0db4000405b84960002025c243000101161248000805b08ec0004023871a000200ec001000600740118225005a012c3ce809b00d23784022404b805a008c112804b048e008c115802d044a0074094819f0266178c41c8a3919b63564437928d11e2244c22c841f17fe0d0c090404b800600740948023033e08ac3c8802d044a163c0348839148230dc07a83ac805b000400e80030096008c001801d0252067c11587911072290461b8225025200d41d64023800600740948133004600b455580eb16aa2e44433805b02822e840268baf0d76026c5e6405b800200b400e800300b62f34025c79d01ce3784025405b800600740948023005a03ac4338a3917f6290461b8b9116aa2aac13086bb175e1854359805b17a6534c3cf951d094a12a4302811107120e1c20b882280b7000402d87250272015a016c0010046000c00e8129026600b43c3800701ce026c6f0804510d228ec51c8c8f19b6037c057804b816e16cc7a1800509aa1eda016c00100060074099802d00961e744338a3919b6026c6f080450256024a022c79d0e32334430a83110b6231b441080448137000438c879d2b7a0d240828f41277213ca025c02d0046000c00e812910ce290451c8c3719b6026c02680c5009637243519356818b00041a4871b0db9026e4338a3917f6336c5208c37018a2a2c5a28b81173210646ac886f04c2250c61488550686026a062c133025501360008615020a533c2d2834b0932096a016c0010046)))) (q (q (ReplayFast.packedGroup 6 0x9744358a39044a336c22c889910021e7400180ff0d8225c40fd400f803a003412e8063046221ac52288e1148635ac51c8bfb19b6290461b8a3b191e08ac11282ef0002000c07f845910de392c6e480851132355c4cf89b30522200438d819b027a4f640cf826112862ffc20f81571e5621541a1800f0222192c0fd894f089e16c4922406380020204006822b044a000400e8003037a0e6c031822b000606f40cf8261003a1c6c18f8e9f029e068c11180cf02f1018e14895a70759003605380a500c600744338a431ad60004006958b1472336c51d8d0b191e1cb415b803d174219ac3d69208807b019401e8b9a814b02944338a3b1a16029c5d08d55001a000400180ff0d8204b45d7806317a6007459e8a431ad6562c52288e114723704042955b02364c1c35889e91a89029e000808100190296006800100c60204000800301fe1b0400e8867148635acac58757148a238451c8dc117f6336c51d8d0b0f3a023c02c80951f2202946aa8f190c35029600e8b2d083240648208f7d0712215c051c80104ae394204ac01d165e021420c8c70811f007459b8ba90832046c042889907120c2c46c4081803a000c07f879d037a01f67a080e7073604ec03f81070201018e000800d0006018c286879d0336205418b8f8f01a213ac3c140638002003400e8003013a0e6c031871900061e740b98107032101de0bd8166807b19ac73b816f241100364338a4511c2290c6b58a3b191e000400e803d0b720034217807700fa2f3459e8bd3175e04b404282a280fb219c51d8c8f085e16e451c8dc119b6342c04080d910ce28ec647842f14722fec66d807d17521064820811b11321b4c3b3838880fb219c51c8cdb00b228ec6858d55014501de01e801d10ce28ec6858c8f00ee0002006c03d10ce29144708a431ad6290461b8a3b1a16000400e807d001a2aac5e68b3d17a61c3c6aa88071d0a021430d880519aa402c2588df6810b007400180ff03d6105c0548085088d00362f18867148a23845218d6b1472336c000801d000603fc0068081012a016420c808e8147290461b8b0a812b0074040800301fe2f1c20c886f011f31c451080a9010b0f4406e81b28103007459a8e4b166d00364338a3919b628ec6858c8f00021cb433585951cee12141748d55241215040068ca080fb28ec6858c8f003a01de00180ff000a017673b83d1219a06ca01ec8671472336c01e806100ee00f44338a391b822fec5208c370002007400181bd0736018c040807d15562f3459e8b5517a6534c13087032a3a01740e8407d90ce28e466d80010006372434f86a3286601f2040cba7249a55fa03ec5a7038a398c38e822080ef00f44338a3919b6000400e800300c206f41cd806300cf1694304816b0185018e03e805b027101865d084192b6100f64338a391b82336c51d89990002000c0cd803d018a1c6c00e800317322e845968b9310de35a40028003073a3374a218a790b361a8c40081151eae2b5201ec0010336219c5218d6b14722fec66d8a41186e0074ac5803d17322e845968b4510de55e420c89431b923dec20f869f02ae21541a18111022e192c2528c0f0c0a18445c0403d8002066c00e800300630e6c18f814f0b4a18240b58175019e016c061400b8b2a20aa000c0030b9e002c0e480010462007412e803105221fc417787f300c6247407480610b2a00f2031c067001608944348a3919b600c41488ae108b22262030c01d00c6002c0cf8061000208c412e8869148a23845218d6b1476323c8b48049041a145c0fd84592651019e0058063033e018400e825d10d2290c6b58a3919b6290469e82251ab210747c88899113607ec05c85170419018e0058225000208c400e825d10d228e466d8031052201640e487f1148a23845218d6b05de000c1ce827b08b2355c44d87f300c623dc4ad891d03da076a031c2ef03d6072ca42808480c3002c11288691472336c01884a080b3106c88e403d8cda3b52018c7c700160004118801d04ba21a45208d111a7a28ec6478a39044a07241778003000a16544228031031e08ac0fd8721102a0c84106842d1f5a00f40cf81530b7e12944df87851e7a256201ec00b000208c400180050b2a00c411587c710d228e4112818f03f60c842168fad039208347538cdb1ab22fec51d8d7105de09ec22c88d9105a2aa2018c00b000208c443481c9000600142ca82251472336c6ac8a41186e1c1c5278077133e2fac00180050f8e21a451d8c8f108a291447082ef08b217042fd866d1631000600185cf001600041128069001600c41488001044a007412e8867007a28e466d8059033e35645208d110b4a182422c80a11efa37246ab820d10161a7c04085fe80b308943d4845905fa22640fd8481100229b40d886570349000601e800b00620a4400e825d05de01cc000822503f6219451c8cdb17f637047c88059033e11640518f7d0236250c8208d57041a202c1a1929b1a25016600e800b04ba00f4018800103f6219451c8dc117f601cc112875705220bbc13d84591efa046c82083890192202c1a08343041a4a6c469403d8062000c2e7800b044a0ef47be4031803a002c12e800301fe00f411280250062015c0fd8de30ad100c6012800b007a089400e825d0456219c51c8cdb1b8200c40cf80590ad207ea02cc2250392182422c8dc904c2) (ReplayFast.packedGroup 6 0x1f1c00e844d27aa350440686ad14a2294c52588d708862c544dd8347157a127c28d847908b500760008003000e0e0428a87f90766281c3fd867512b2009c35686ab1365005e001800107020f24503841307b211bc04889731dbe20344bf898d031a3fba008c0010afa0e041bf87070a2a005c1d8801d071e0044a2683b280230004001801d0afa0e041bf8017071e004428a841307b2178c35985ad004a00d41dc878b085200dc333844d005e20340f58900806f16b4359810d240e197a01ac0010b1e04943e08667016e11341988e58804f000c000800707660e0438385151b924f5452f87fb0ff219d44e98443123a47941a3834505510046001800700020ec428a857d07b219ac73b844d27aa295c406880f0d52004403d401d8002000c0038017076214542be841307b20e041bf8707003a0ecc2c984a309ba118c2218a4b0d5a1aac4c08a5f1aaa0e9c6eb8177060e26ca00ec0010006005c1d8857d07b20e041bf87070a2a178c30a84a30b6e16b4359801d07721e2c2148025004e199c2268d41101a292c4808cbd038e3fba013c615021a01bc43640258002000c2be83d91b924f5452e866712fe059200ec58f0f8227d4028850908ba101c6ec865c802f000428a8025002e0ecc2cd86a308c5005e0008007000600942be800b003a0e3c3e3851508260f641c0837f0c1216940b5802707721e2c21480170d521a9c4d981770ce207b401740178002001c1c0837f0f1614542be84130e0e37242318e6f14be168c2d08edf002d009e00080070006128c28a857d08260f642c787c105560b5c198884b100211346eb8ee314ba09944bf8e6d01b50096000857d0016007428a83810b4e19f400f812b0011007e000801f076616e41bf83b9004a1a7c06b40258006001c20983d91b92017c9ea401f8cfa1824020401d820a05f40558621028a52440b885dd1ffe061a00dc00100f2000a006c0050025002e0008012800f00041e140038512000600185cf003a002c00380010f0e089400d8719001a21a451c8cdb08b201a46e488990d3e200401b400d803a001c00d800b044a09740008787000603fc36081fb08b20204006401b80160894003800100060c740e484590f2a083400d944301a607ea00dc00b000e000418e81c90f2a083422c8225003a09743c380c90a2e07ec006c41510d2046c51c8cdb17f6370444c80a30711002e00d800700ea007c012801d0036000c07f88691476323c685805d003e000400680eb003a0094003801b001621a45218d6b2b1629144708a3917f6336c51d8d0b0eae000c07f86c1011e355402c87f701f20252012c025001a03cc000401f803e006c00387191fe2000c09d8025001a00740df401f8036003400f40258036003400380010f0e007400180ff00f9006e023800d0002006c005810a8037003400087cf000e01b4001400d800e02740238123000e0034000804300360c840058112803721a451c8cdb0016024a006c00d0036011c003800301fe015c012401b8036011a012c0070eae00043e3804310d228e466d818f02aa1e545c1401b8112001a006c025008d001e00185cf001a0004003822b044a1e440cf819b077a1164660400780c60034396800100c2001c05d801b0b2a19ac00f803510d23b546988a3b1472009c1f68c8f1a16336c01e403580ee000200fc0010f0e0074001871b02fe3fc400f802b827601fc1cd803880370184031800d005600d400180010176001c00680ff10d228ec6478d0b110a0f44032805b00021e1c00e800301fe037498b85cb00363c6a01ac035000500ae00180010176001c00680ff0cce00144348a3b191e00ac02581090302006c03281848097163c00e805300021e1c001813b01fa02142c4804b00ca582436f822080570074001800500021e1c07f80dd262e0294015801b0b2230d2052c0df01090186031800d003a000c07f8061014a029c2ca866b10d23b5451d80dd1a164e5c0d940a780020a6c5cc40a580c20034022800301fe021408480dd014e4dc400680610336018c00087870149029e00680610336018c00087870cd602965d0962319ba2e4c6fd800d008a00043c380850eaa122c2c7800301fe04240cd80fb2be2402473f833110be4f1a030c00d008a00043c3801d00060184247812f014a19fc0a185d50ea90296001819b008a00043c3874d03761c740c287b680c300340318003033601140008787003a03fc2c7808502121d5406e93171b3204a4030950d016e20d4824406188e2018c4348a3b1472323c66d806119261eda042c0010f0e000c07e80ef201101de5df8bcc80b70604084818500b6052a032c71d003d018e0068001000606f41918006801f041c03b400d8002003c00680cd008e002e00e8869148635acac58a3b1a16323c00080030f8e00143358357241239dc00585410e720ba4650400f800207243c4822a801b1d1c023800127da517400180ff029a00347d994330b1e18740048729059a06ac6d5813b0fca124c40c84d909290036001814d0b4a474430585a500021e1c00180ff026e003409d807f03522b9c6cc8129091210dc0ef80b0801b182c2d284930b1617741f080968003000c2e7801d001a21ac51c8cdb0002003c38c82250f3a11646e488990d3e20040318069006f00dca08874d04ae088c02281a280c70004006800f003a)) (q (ReplayFast.packedGroup 6 0x15f200ac00d00121e7407394331e8201fc00785a7002a177c248812f01c90056004800d00230014038400d80021bd4000800d071e145400a843b0022015200ac003000200541bf800500f1004600080150012169400840158002000c0038515001a0e3c1bf85b90afa0f6420984a3002a0ecc73e89731dbe342c4bf8a5f0ff635047f782fd0ff2064c51840158006104c1ec80090b4a182405091591a1625fc0238d41074e205433382b1010d003600086f50002004c006803f0012205400f4011833a004a006c0010006001c310803f0a2a0dfc2be83d90826128c00683b30d4628f498693d50e121c2c3868a5d0ff625fc041400d8006104c2d281af0d1a4562004c0010dea00041c085150012003400880150762005c1d980130002000c003859503360f2400c83b90f26084425786f3096a27444ea841d08361abc1ab40198006001c0cd871b0f8e1a8c33585950e5a1ecc2c78ff102fe034403f88010316246c9bc83eb14ba32844cc85370c81005e000801300060004003800d002a0ec433585950022002428a83810e36066c50483c904ee10ec0a78261002e0ee43c980190fc620047b18ee3113206e442a834314be3b6c30f40198002000c1c083c907721e4c130871b076201bcacb8753044600641c7839b00920a344a4894702a22fec69f40198b6200ec30a8605024e0f548144017801200440cd871b0f66163c7f8806502fe03d401540158002004c0008011001206f41e4800d0a2a0e0438d8e9f07721e4c00a83b30d4612bc00b8801009d005e00083b30e365034a19808d081a026200ac011001206f40268030801b000400680118002004c00180010a2a15f420983d900120e0438d819b0792128c23782610a3a3b8a004c0010006001c28a838106fe1c1c00c83b3002e166c3518009076219ac00d87c700220f243c687fb140e1fe4019801514be29744e98d0b1332355493d864102ee01ac4d989bb0386146425985f4802b000498683b28023000c003800100120dfc00c83b30a2a005c35183b10cd6006c1c08c250772163c008839d0e0e1f0400a891b26f20f441f583ed14be29743fc88d508862664a46892524f6058c063812902da06e421b40158002000c1bf80190766145400b86a300120ec4335859b00220e741c08801101a203c00a838f0d1623c449284c90ff2297417e87fb00490056001800100320ecc28a80170d460e041bf8009076219ac61283b90f82006c00880ff004607644fa80510c5610ec04f858308ba4f646e48ca5002a03dc53281e7064a051c4708c848013000400c801700220e0400980010a2a0dfc00483c9012200041bf83b30a2a1a8c2cd8801003e0074333943301fa0b140af8dad02c610343218a6305f9007e082802728661a3ca0682c5003e0522013ca690289002600083b301fe14540a680ab28660e3c00e937914be3b7c76d951707720024016834f0876095c795401d8002000c01383b30b362034407802f110a0fb400e402f8002000c1d9859b0ce20072013c00107661a8c5288a4b13a6336c8b980091e2a0ee200ec0010006001c1c783b302ee1a2c4d940198002000c003838106fe1c1c28a801d071e005c01383c90f1a1fec50380190762165433587f900661064130802f12b224744d98161022e3972019d28d101a297c52e8edb1332156c3b44025800e000c20e866b0b2a2bc44d98a51149605dc4e3899101d217243208f7f01590066000837f0a2a0e0401383c9003a004407f8091100200649ec80250306025c393940c804f000400b801d00220e040138013029a0092013c0010006001c1c7837f0e0e14541d885950cd610ec01386a90d4e00bc019880f11321fec3fc8a5f160a23ba019c003000e19ac03d802f95be000a013c0030cd616546e48a5f14ba1fec4e389351a163a141a08d550c5a4822012c6090b4a50cc0b585d700fe151c16f8032803b0004003800300220e041bf85150c2a00741e4878d0ff6281c01283b10ff2005c2ca866b0876098404888010032203401381ad005e1aa44d983a112b100be00080030a2a372452f8a5d1dbe1d941c4811103a5009e00180070cd6165438387f9004e1aa44cf89b312b235545828a50804f000c6e48a5f14ba3b6c3b293d90eda216c10d4017802e0042012c001079203fc1bf8515070200fc08285a5035e524434780fd028602444c28801003236b4182801f8fd2543405f401d8006001c0008133002203fc1c0851504f602ac1d8843b002e007435486a7004a007c1ab83bf14ba2a32012c00107620dfc38383b90f1610a44cf89b31276001c00187fb02ee35541f68a510b6e27ec1a0811f18bd007e01180ff015618542c787c113ea0144284815b097e101c0e0815c803b001c0018001076204cc6548dc8802f000400640118002000c003838106fe1c1c28a857d082600441e4878d0ff6281c00b838f004a0ecc00e86a305fa4f5452f8a650ff219c476d811912b22b6c4d9401d80020094008801700a60f242be800b06fe14541c0801d0762169c33e801f0776163c30e93c102d64acc420808a804b000400180110792005c1c7837f0a2a0e04503857d08260f642f1846f034e25cc76f8d0b12fe263452f8d411fde038c31d8c70802f0004008857d06fe14540998016803b000c00380010766164c1c087070a2a1fe4503857d0016) (q (ReplayFast.packedGroup 4 0x14004879d0e3200341d88515000e0ecc2c9800b0cd61a8c981400b8002004c00480110009001e00080030a2a0024002879d0e3200341d8843b001e165433592f511322004a08874d008a0c5c2868012800b000437a80010006001c002800d0762145421d800b07664c344ee8a5d02360d5a005c0030002001c004843b0a2a00341d880050cd60dfc3ab80130fde1fec3fc8721102a0c8400581ad0d4e1aa490489c3138e336c5fd899114a222646a08d55026a247446587e30a160b4c81a400b8002000c1d88dc90eca2972002c00106fe0034005838f001e005c0d6801300020ee41d980730a2a001400d80150791005e00080030b1e00243d38013021e0014065400b800201cc28a837f001a0ec400480170766164c00c843b00161c8440a800500360f248d88003000215f41ec84a3152a0e9c193898112fe047452e8d56803703c400440198006002406a810e802f0004004861510da099c26784cd024e40a44d38012802b00040038003001a0ec402486cf0f32164c2be84a308465594646897715ca34444de87f90b7d003e0008013001216b439088150fc614b40b88860801b002400687190f3a003c40e88bb0051003e000800d00121e740738067076600542cd8c95001e1454351930d14be3b7c4e980b3071e524404d80211822) (ReplayFast.packedGroup 0 0x12001403a80010006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h54 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3783,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,(R Z2219 u123 123)⟩,⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z3908,Z957,Z957⟩,Z1710,(R u112 Z2358 112)⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,(R u112 Z2486 112)⟩,⟨⟨Z619,Z3593,Z619,Z619⟩,⟨(R u27 Z1339 27),Z4102,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2040 120),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2839 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3821,Z840,Z840⟩,(R u27 Z1546 27),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z313 71),Z3245,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3930,Z990,Z990⟩,Z1744,Z2393⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u121 Z2525 121)⟩,⟨⟨Z656,Z3635,Z656,Z656⟩,⟨Z1434,Z4122,Z1434,Z1434⟩,(R u57 Z2081 57),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2903 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,Z3862,Z878,Z878⟩,(R u32 Z1601 32),(R Z2297 u61 61)⟩,⟨⟨(R u1 Z379 1),(R u120 (R u112 Z3304 112) 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1775,(R u112 Z2416 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3500,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4034,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1468,Z4150,Z1468,Z1468⟩,Z2135,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z907 27),Z3884,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1675 65),(R Z2326 u125 125)⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u6 Z1069 6),Z3973,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1821 u44 44),(R u112 Z2468 112)⟩,⟨⟨Z579,Z3548,Z579,Z579⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1976 7),Z2606⟩,⟨⟨(R u71 Z730 71),Z3739,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R Z2169 u122 122),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z809 1),Z3789,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1531 u96 96),(R u112 Z2250 112)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z972 u28 28),Z3916,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1721,Z2362⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1851,(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3614,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4107,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u112 Z2048 112),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2844,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z850,Z3830,Z850,Z850⟩,(R u27 Z1552 27),(R u112 Z2266 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1749,Z2398⟩,⟨⟨Z513,Z3467,Z513,Z513⟩,⟨(R u32 Z1174 32),Z4018,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z668 70),Z3645,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1451 u61 61),Z4127,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2098 121),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z161,(R u120 (R Z2907 u118 118) 120),Z161,Z161⟩,⟨Z886,Z3868,Z886,Z886⟩,(R (R u32 Z1611 32) u64 64),Z2303⟩,⟨⟨Z391,Z3319,Z391,Z391⟩,⟨Z1043,Z3957,Z1043,Z1043⟩,Z1783,Z2421⟩,⟨⟨Z559,Z3509,Z559,Z559⟩,⟨(R u121 Z1249 121),Z4039,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1477 u125 125),Z4155,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2142 u58 58),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3896,Z921,Z921⟩,(R u65 Z1682 65),Z2334⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3977,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1825 u44 44),(R u112 Z2472 112)⟩,⟨⟨Z596,Z3566,Z596,Z596⟩,⟨Z1306,Z4061,Z1306,Z1306⟩,(R u71 Z1991 71),(R Z2615 u59 59)⟩,⟨⟨(R u32 Z742 32),Z3750,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1494 32),Z2185,(R (R Z2750 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2829 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3806,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1537 32),(R u112 Z2254 112)⟩,⟨⟨(R u71 Z301 71),(R (R Z3210 u118 118) u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z977 u28 28),Z3920,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1727,(R u112 Z2367 112)⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4003,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1863,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z641 6),Z3620,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1417,Z4112,Z1417,Z1417⟩,Z2064,Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2849,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z3839,Z860,Z860⟩,(R (R Z1581 u91 91) u96 96),Z2273⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3291,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,Z1758,(R Z2406 u48 48)⟩,⟨⟨(R Z526 u91 91),Z3472,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1202 120),Z4023,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1901 u69 69),Z2545⟩,⟨⟨(R u70 Z676 70),Z3658,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1455,Z4133,Z1455,Z1455⟩,(R u121 Z2106 121),(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z187,(R u120 (R Z2911 u118 118) 120),Z187,Z187⟩,⟨Z895,Z3876,Z895,Z895⟩,(R u1 Z1644 1),Z2309⟩,⟨⟨(R u65 Z403 65),Z3323,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1053 u69 69),Z3961,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1794,Z2427⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,⟨(R u121 Z1261 121),Z4045,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1952 u118 118),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3718,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1481,Z4160,Z1481,Z1481⟩,Z2156,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3096,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3900,Z937,Z937⟩,Z1693,Z2339⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,(R u112 Z2476 112)⟩,⟨⟨(R Z605 u5 5),Z3572,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R Z1317 u122 122),Z4080,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u112 Z769 112),Z3756,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1500,(R (R Z2194 u44 44) u59 59),(R u54 Z2759 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2835 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3816,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1541 27) 32),Z2258⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z3926,Z983,Z983⟩,Z1736,Z2372⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4009,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z648 6),Z3627,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4117,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u57 Z2074 57),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2891 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,Z3858,Z872,Z872⟩,(R Z1586 u91 91),Z2280⟩,⟨⟨(R u1 Z370 1),(R u112 Z3296 112),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,(R u112 Z2412 112)⟩,⟨⟨Z538,Z3489,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4029,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R u54 Z2553 54)⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1460,Z4138,Z1460,Z1460⟩,Z2117,Z2688⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z900 27),Z3880,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1653 1),Z2317⟩,⟨⟨(R u65 Z412 65),Z3331,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1060 6),Z3967,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1798,(R u112 Z2464 112)⟩,⟨⟨Z575,Z3524,Z575,Z575⟩,⟨Z1277,Z4051,Z1277,Z1277⟩,(R u7 Z1968 7),Z2595⟩,⟨⟨(R u71 Z723 71),Z3724,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1485 32),Z4167,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2165,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3100 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z950 u91 91),Z3904,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1701,(R Z2353 u48 48)⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,Z1839,(R u112 Z2482 112)⟩,⟨⟨Z612,Z3578,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4085,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),Z2633⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,Z1514,Z2201,(R u54 Z2770 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),(R Z2220 u123 123)⟩,⟨⟨(R u7 Z286 7),(R u54 Z3178 54),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z958,Z3911,Z958,Z958⟩,Z1715,(R u112 Z2359 112)⟩,⟨⟨Z460,Z3403,Z460,Z460⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,(R u112 Z2487 112)⟩,⟨⟨Z622,Z3596,Z622,Z622⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4103,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u112 Z2042 112),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z35,(R u120 Z2840 120),Z35,Z35⟩,⟨Z845,Z3823,Z845,Z845⟩,(R u27 Z1547 27),Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3247,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z3933,Z994,Z994⟩,Z1745,Z2394⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨Z1158,Z4014,Z1158,Z1158⟩,Z1884,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1436,Z4123,Z1436,Z1436⟩,(R u57 Z2083 57),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2904 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z880,Z3863,Z880,Z880⟩,(R u32 (R Z1608 u28 28) 32),(R Z2299 u61 61)⟩,⟨⟨(R u1 Z382 1),(R u120 (R u112 Z3307 112) 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1777,(R u112 Z2418 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3501,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4036,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u54 (R u6 Z1925 6) 54),Z2570⟩,⟨⟨(R u7 Z697 7),Z3707,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1471,Z4151,Z1471,Z1471⟩,(R (R Z2138 u44 44) u58 58),Z2693⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3052,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u27 Z909 27),Z3885,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1676 65),(R Z2327 u125 125)⟩,⟨⟨Z428,Z3341,Z428,Z428⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3974,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1822,(R u112 Z2469 112)⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,⟨(R (R Z1295 u28 28) u58 58),Z4057,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u7 Z1977 7),Z2607⟩,⟨⟨(R u71 Z732 71),Z3743,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,Z2170,(R (R Z2747 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3791,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1533 u96 96),Z2251⟩,⟨⟨(R u7 Z296 7),(R (R Z3207 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z973 u28 28),Z3917,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1722,Z2363⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3615,Z633,Z633⟩,⟨(R (R u27 Z1348 27) u59 59),Z4108,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u120 Z2049 120),Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2845,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,Z3833,Z854,Z854⟩,(R u27 Z1553 27),(R u112 Z2267 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1751,Z2399⟩,⟨⟨(R Z521 u91 91),Z3469,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1186 u56 56),Z4020,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1892,Z2537⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1452 u61 61),Z4129,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2100 121),Z2681⟩⟩,⟨⟨⟨Z162,(R u120 (R Z2908 u118 118) 120),Z162,Z162⟩,⟨Z889,Z3873,Z889,Z889⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2304⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3958,Z1045,Z1045⟩,Z1784,Z2422⟩,⟨⟨Z563,Z3510,Z563,Z563⟩,⟨(R u121 Z1251 121),Z4041,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1944 70),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1478 u125 125),Z4156,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3897,Z925,Z925⟩,(R u65 Z1684 65),Z2335⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u70 Z1086 70),Z3978,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,(R u112 Z2473 112)⟩,⟨⟨Z599,Z3568,Z599,Z599⟩,⟨Z1307,Z4062,Z1307,Z1307⟩,(R u71 Z1993 71),(R Z2616 u59 59)⟩,⟨⟨(R u32 Z745 32),Z3752,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),Z2188,(R (R Z2751 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2830 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3810,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1538 32),(R u112 Z2255 112)⟩,⟨⟨(R u71 Z302 71),Z3211,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z3921,Z979,Z979⟩,Z1730,(R u112 Z2368 112)⟩,⟨⟨(R u27 Z477 27),Z3427,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z4004,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1864,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z642 6),Z3621,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1421,Z4113,Z1421,Z1421⟩,(R u57 Z2067 57),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2850,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z3840,Z863,Z863⟩,(R (R Z1582 u91 91) u96 96),Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z3292 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3942,Z1013,Z1013⟩,Z1760,(R u112 Z2409 112)⟩,⟨⟨Z527,Z3475,Z527,Z527⟩,⟨(R Z1210 u96 96),Z4025,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1905,(R u54 Z2547 54)⟩,⟨⟨(R u70 Z677 70),Z3660,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1456,Z4134,Z1456,Z1456⟩,(R u121 Z2107 121),(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z188,(R u57 Z2926 57),Z188,Z188⟩,⟨Z896,Z3877,Z896,Z896⟩,(R u1 Z1647 1),Z2311⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3962,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1795,Z2434⟩,⟨⟨Z569,Z3519,Z569,Z569⟩,⟨(R Z1263 u91 91),Z4046,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1958,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3719,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1482 32),Z4161,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2158,Z2712⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3097,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z945 u91 91),Z3901,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1695,Z2346⟩,⟨⟨Z446,Z3378,Z446,Z446⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1833,(R u112 Z2477 112)⟩,⟨⟨Z607,Z3574,Z607,Z607⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),Z2623⟩,⟨⟨(R u112 Z772 112),Z3757,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1506,(R (R Z2195 u44 44) u59 59),(R u54 Z2760 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2836 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3817,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1543 32),Z2259⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z986,Z3927,Z986,Z986⟩,Z1741,Z2374⟩,⟨⟨(R u27 Z484 27),Z3437,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1152 71),Z4010,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z650 6),Z3629,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4118,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u57 Z2076 57),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2892 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3859,Z873,Z873⟩,(R u32 Z1589 32),Z2283⟩,⟨⟨(R u1 Z373 1),(R u120 (R u112 Z3298 112) 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,(R u112 Z2413 112)⟩,⟨⟨(R Z549 u44 44),Z3491,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1225 57),Z4030,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R u54 Z2554 54)⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1462,Z4139,Z1462,Z1462⟩,Z2122,Z2689⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2942 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z902,Z3881,Z902,Z902⟩,Z1661,Z2320⟩,⟨⟨Z417,Z3333,Z417,Z417⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R u112 Z2465 112)⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨(R (R Z1291 u28 28) u58 58),Z4052,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1971 7),Z2598⟩,⟨⟨(R u71 Z726 71),Z3733,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R Z2166 u122 122),Z2738⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3101 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3905,Z951,Z951⟩,Z1704,(R Z2355 u48 48)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1113 7),Z3988,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R u112 Z2483 112)⟩,⟨⟨Z613,Z3579,Z613,Z613⟩,⟨(R u27 Z1333 27),Z4087,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2005,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2211,(R u54 Z2771 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u96 96),(R Z2221 u123 123)⟩,⟨⟨(R u7 Z287 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z963,Z3912,Z963,Z963⟩,Z1716,Z2360⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R u7 Z1124 7),Z3995,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1849,Z2488⟩,⟨⟨Z625,Z3602,Z625,Z625⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4104,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u120 Z2043 120),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2841 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3824,Z847,Z847⟩,Z1549,Z2264⟩,⟨⟨Z315,Z3257,Z315,Z315⟩,⟨Z995,Z3934,Z995,Z995⟩,Z1746,Z2395⟩,⟨⟨Z504,Z3446,Z504,Z504⟩,⟨Z1163,Z4015,Z1163,Z1163⟩,Z1886,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1440,Z4125,Z1440,Z1440⟩,(R u121 Z2093 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2905 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z3864,Z882,Z882⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2301 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3317,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z3955,Z1039,Z1039⟩,Z1778,Z2419⟩,⟨⟨Z554,Z3505,Z554,Z554⟩,⟨(R u57 Z1234 57),Z4037,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),Z2571⟩,⟨⟨(R u7 Z700 7),Z3708,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1475,Z4152,Z1475,Z1475⟩,(R (R Z2140 u44 44) u58 58),Z2697⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z913 27),Z3886,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z431,Z3351,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3975,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1823 u44 44),(R u112 Z2470 112)⟩,⟨⟨Z583,Z3563,Z583,Z583⟩,⟨Z1296,Z4058,Z1296,Z1296⟩,(R u7 Z1978 7),Z2610⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,(R u32 Z1492 32),Z2181,(R (R Z2748 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3792,Z814,Z814⟩,Z1534,Z2252⟩,⟨⟨(R u7 Z297 7),(R (R Z3208 u118 118) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z975 u28 28),Z3918,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1724,Z2365⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4001,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1857,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z635 6),Z3616,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1415,Z4110,Z1415,Z1415⟩,(R u120 (R u112 Z2051 112) 120),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2846,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3835,Z856,Z856⟩,Z1575,(R u112 Z2268 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,Z1752,Z2401⟩,⟨⟨(R Z524 u91 91),Z3470,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1193 120),Z4021,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1895,Z2541⟩,⟨⟨(R u70 Z673 70),Z3653,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1453 u61 61),Z4130,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2102 121),Z2682⟩⟩,⟨⟨⟨Z163,(R u120 (R Z2909 u118 118) 120),Z163,Z163⟩,⟨Z892,Z3874,Z892,Z892⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2306⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3959,Z1048,Z1048⟩,Z1786,Z2424⟩,⟨⟨Z564,Z3512,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4042,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1946 70),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1479 u125 125),Z4157,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2145,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3898,Z928,Z928⟩,(R u65 Z1685 65),Z2336⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3979,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R u112 Z2474 112)⟩,⟨⟨(R Z601 u5 5),Z3569,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1309,Z4078,Z1309,Z1309⟩,(R u71 Z1994 71),(R Z2618 u59 59)⟩,⟨⟨(R u32 Z751 32),Z3753,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),(R (R Z2191 u44 44) u59 59),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2833 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3811,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1539 27) 32),(R u112 Z2256 112)⟩,⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z3922,Z981,Z981⟩,Z1731,(R u112 Z2369 112)⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4005,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z644 6),Z3623,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4114,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u57 Z2070 57),Z2661⟩⟩,⟨⟨⟨Z88,Z2858,Z88,Z88⟩,⟨Z866,Z3841,Z866,Z866⟩,(R (R Z1583 u91 91) u96 96),Z2277⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3293 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,Z1763,(R u112 Z2410 112)⟩,⟨⟨Z528,Z3477,Z528,Z528⟩,⟨Z1216,Z4026,Z1216,Z1216⟩,(R u6 Z1912 6),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1457,Z4135,Z1457,Z1457⟩,(R u121 Z2109 121),(R u120 Z2686 120)⟩⟩,⟨⟨⟨Z189,(R u57 Z2927 57),Z189,Z189⟩,⟨Z897,Z3878,Z897,Z897⟩,(R u1 Z1649 1),Z2313⟩,⟨⟨(R u65 Z408 65),Z3327,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3965,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1796,(R u112 Z2462 112)⟩,⟨⟨Z570,Z3521,Z570,Z570⟩,⟨Z1269,Z4047,Z1269,Z1269⟩,(R u7 Z1965 7),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3721,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1483 32),Z4165,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2161,Z2713⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3098,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z948 u91 91),Z3902,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1696,Z2348⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,(R u112 Z2479 112)⟩,⟨⟨Z609,Z3575,Z609,Z609⟩,⟨(R Z1319 u122 122),Z4083,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),Z2630⟩,⟨⟨(R u112 Z778 112),Z3763,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1512,(R Z2196 u59 59),(R u54 Z2761 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2837 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3818,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1544 32),(R u112 Z2260 112)⟩,⟨⟨(R u71 Z311 71),(R (R Z3236 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3928,Z988,Z988⟩,Z1742,Z2380⟩,⟨⟨(R u27 Z490 27),Z3439,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z4011,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1428,Z4120,Z1428,Z1428⟩,(R u57 Z2078 57),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2893 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z3860,Z875,Z875⟩,(R u32 Z1590 32),Z2285⟩,⟨⟨(R u1 Z376 1),(R u120 Z3301 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1773,(R u112 Z2414 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3495,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4031,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u54 (R u6 Z1921 6) 54),Z2557⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1465,Z4147,Z1465,Z1465⟩,Z2124,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2943 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z903 27),Z3882,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),(R Z2323 u125 125)⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,(R u112 Z2466 112)⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨(R (R Z1292 u28 28) u58 58),Z4053,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1973 7),Z2601⟩,⟨⟨(R u71 Z727 71),Z3735,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R Z2167 u122 122),Z2739⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3102 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3906,Z952,Z952⟩,Z1705,(R u112 Z2356 112)⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u7 Z1116 7),Z3991,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1842,(R u112 Z2484 112)⟩,⟨⟨Z616,Z3589,Z616,Z616⟩,⟨(R u27 Z1334 27),Z4088,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2011,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2214,(R (R u54 Z2776 54) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2819,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3787,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1530 u96 96),(R Z2222 u123 123)⟩,⟨⟨(R u7 Z293 7),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z964,Z3915,Z964,Z964⟩,Z1718,Z2361⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨(R u7 Z1126 7),Z3996,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1850,(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4106,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u120 (R u112 Z2045 112) 120),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2843,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3825,Z849,Z849⟩,Z1550,Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z3935,Z998,Z998⟩,Z1748,Z2396⟩,⟨⟨Z507,Z3458,Z507,Z507⟩,⟨(R u32 Z1168 32),Z4016,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1450 u61 61),Z4126,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2096 121),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z141,(R u120 (R Z2906 u118 118) 120),Z141,Z141⟩,⟨Z884,Z3866,Z884,Z884⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3318,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z3956,Z1041,Z1041⟩,Z1780,Z2420⟩,⟨⟨Z556,Z3508,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4038,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),Z2577⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1476 u125 125),Z4153,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2141 u44 44) u58 58),Z2700⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u27 Z916 27),Z3895,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1681 65),Z2329⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3976,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1824 u44 44),(R u112 Z2471 112)⟩,⟨⟨Z590,Z3564,Z590,Z590⟩,⟨Z1297,Z4060,Z1297,Z1297⟩,(R u71 Z1988 71),Z2613⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,(R u32 Z1493 32),Z2183,(R Z2749 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3803,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1535 27) 32),Z2253⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z976 u28 28),Z3919,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1725,(R u112 Z2366 112)⟩,⟨⟨Z473,Z3424,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4002,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z638 6),Z3619,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1416,Z4111,Z1416,Z1416⟩,(R u120 (R u112 Z2054 112) 120),Z2655⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2847,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z858,Z3837,Z858,Z858⟩,Z1576,Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z3940,Z1003,Z1003⟩,Z1754,(R Z2404 u48 48)⟩,⟨⟨(R Z525 u91 91),Z3471,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 Z1196 120),Z4022,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1900 u69 69),(R u54 Z2542 54)⟩,⟨⟨(R u70 Z674 70),Z3656,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1454 u61 61),Z4131,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2104 121),Z2683⟩⟩,⟨⟨⟨Z164,(R u120 Z2910 120),Z164,Z164⟩,⟨Z894,Z3875,Z894,Z894⟩,Z1640,Z2307⟩,⟨⟨(R u65 Z402 65),Z3322,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3960,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1789,Z2425⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨(R u121 Z1260 121),Z4043,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),(R Z2590 u118 118)⟩,⟨⟨Z709,Z3716,Z709,Z709⟩,⟨(R Z1480 u125 125),Z4159,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3095,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3899,Z931,Z931⟩,Z1687,Z2337⟩,⟨⟨Z442,Z3375,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3980,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,(R u112 Z2475 112)⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u71 Z1997 71),(R Z2619 u59 59)⟩,⟨⟨(R Z761 u48 48),Z3754,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1499,(R (R Z2193 u44 44) u59 59),(R u54 Z2758 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2834 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3813,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2257⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z3925,Z982,Z982⟩,Z1733,(R u112 Z2371 112)⟩,⟨⟨(R u27 Z480 27),Z3433,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4006,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z647 6),Z3625,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4116,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u57 Z2072 57),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2890 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3854,Z868,Z868⟩,(R (R Z1585 u91 91) u96 96),Z2278⟩,⟨⟨Z368,(R u120 Z3295 120),Z368,Z368⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,Z1768,(R u112 Z2411 112)⟩,⟨⟨Z532,Z3488,Z532,Z532⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4027,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2551⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨Z1459,Z4137,Z1459,Z1459⟩,Z2112,Z2687⟩⟩,⟨⟨⟨Z190,(R u57 Z2928 57),Z190,Z190⟩,⟨Z898,Z3879,Z898,Z898⟩,(R u1 Z1650 1),Z2315⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,Z1797,(R u112 Z2463 112)⟩,⟨⟨Z574,Z3522,Z574,Z574⟩,⟨Z1275,Z4049,Z1275,Z1275⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨(R u71 Z721 71),Z3722,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1484 32),Z4166,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R Z2164 u122 122),Z2719⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3099 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z949 u91 91),Z3903,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1698,(R Z2351 u48 48)⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R Z1105 u118 118),Z3984,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1837,(R u112 Z2480 112)⟩,⟨⟨Z610,Z3577,Z610,Z610⟩,⟨(R Z1320 u122 122),Z4084,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2632⟩,⟨⟨(R Z786 u96 96),Z3775,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1513,Z2198,(R u54 Z2762 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2838 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3820,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1545 27),(R u112 Z2261 112)⟩,⟨⟨(R u71 Z312 71),(R (R Z3237 u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z3929,Z989,Z989⟩,Z1743,Z2382⟩,⟨⟨(R u27 Z493 27),Z3441,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),Z4012,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1431,Z4121,Z1431,Z1431⟩,(R u57 Z2080 57),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2902 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,Z3861,Z876,Z876⟩,(R u32 Z1595 32),Z2289⟩,⟨⟨(R u1 Z377 1),(R u112 Z3302 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1774,(R u112 Z2415 112)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3498,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4032,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1923 6),(R u54 Z2560 54)⟩,⟨⟨(R u7 Z694 7),Z3690,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1466,Z4148,Z1466,Z1466⟩,Z2126,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2944 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z905,Z3883,Z905,Z905⟩,(R u65 Z1673 65),(R Z2325 u125 125)⟩,⟨⟨Z424,Z3337,Z424,Z424⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3970,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1820 u44 44),(R u112 Z2467 112)⟩,⟨⟨Z578,Z3547,Z578,Z578⟩,⟨(R (R Z1293 u28 28) u58 58),Z4054,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1974 7),Z2604⟩,⟨⟨(R u71 Z729 71),Z3737,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R Z2168 u122 122),Z2742⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3104 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z954,Z3907,Z954,Z954⟩,Z1707,(R u112 Z2357 112)⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u7 Z1118 7),Z3992,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,(R u112 Z2485 112)⟩,⟨⟨Z618,Z3591,Z618,Z618⟩,⟨(R u27 Z1336 27),Z4089,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R (R Z2035 u48 48) u56 56),Z2643⟩,⟨⟨(R u1 Z800 1),Z3782,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,(R Z2217 u123 123),(R (R u54 Z2777 54) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
