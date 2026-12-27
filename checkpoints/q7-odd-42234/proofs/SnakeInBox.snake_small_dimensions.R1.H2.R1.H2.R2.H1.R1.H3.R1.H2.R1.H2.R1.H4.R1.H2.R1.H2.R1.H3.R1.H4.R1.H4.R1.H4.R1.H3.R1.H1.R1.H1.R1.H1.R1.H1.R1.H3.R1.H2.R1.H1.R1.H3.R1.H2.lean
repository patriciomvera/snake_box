import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 15302008932) (lf 3422871587) (lf 3422871587)) (lf 106115691421857) (lf 105181121531399715726917660)) (node (node (lf 1302673) (lf 3309887) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 53331750412361) (lf 2040041)) (node (node (lf 4093878299) (lf 14630469637) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 135804653068439) (lf 17114800375))) (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 125358956118106) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 963857191810515078) (lf 3506547) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716973625493) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 14832345237) (lf 1187975) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 136904298930329) (lf 136904768684216))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 138550545711156) (lf 11745419427) (lf 11745419427)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 139653681234026) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 15369789635)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 1396146674166186006) (lf 46734814781461) (lf 8523735119)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3408183) (lf 1679505) (lf 1679505)) (node (lf 1044936279761125512) (lf 14631305306) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1026937276495052932) (lf 140202833862863)) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 6375989323) (lf 127558718603428)) (node (node (lf 10404368998033204142098) (lf 1089553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 990910679573217428) (lf 15973810352)) (node (node (lf 123708011454623) (lf 12080783412) (lf 123708011454623) (lf 123708011454623)) (lf 8523341855) (lf 53332555817037) (lf 3293443)))) (node (node (node (node (lf 286739) (lf 3260687) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 1433735) (lf 3391811) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 47830836387863) (lf 3244397) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 14027448525) (lf 7181459531)) (node (node (lf 6241394717) (lf 15301640197) (lf 6241394717) (lf 6241394717)) (lf 855787295844221098) (lf 9076770979996205891734) (lf 2039929))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 138548666662936) (lf 15369281699) (lf 15369281699)) (lf 5570650179) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123812) (lf 139652607492186) (lf 846773498580123812) (lf 846773498580123812)) (lf 129207314784459) (lf 1013430876934635680)) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (lf 828761849185206420) (lf 14698586323) (lf 8389484621)) (node (node (lf 2214846491) (lf 12080701492) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 1117012018962530456) (lf 2072796))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 116560715481146) (lf 15637880999) (lf 15637880999)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 761933) (lf 1053967672365564066)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639541) (lf 1531270608053633044) (lf 16040943823)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 121510733439179) (lf 140203773386943))) (node (node (node (lf 1417373) (lf 3211577) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 16644571256) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 7449862223) (lf 7449894983)) (node (node (lf 120407060603027) (lf 12080021509) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 1761367) (lf 15570960560)) (node (node (lf 123708011454617) (lf 1573009) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 68725718605909) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 17046839422) (lf 15235080355) (lf 15235080355)) (lf 869299194305118384) (lf 139103053766861)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 119861129461846) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 123710025212065)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 1728595) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 136903762043093) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3178785) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 12080185396) (lf 12148121765) (lf 12148121765)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 3422740499) (lf 3277139) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4228325399) (lf 14430134467) (lf 1639368545190641708)) (node (node (lf 2080595991) (lf 1572999) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 52233044189267) (lf 16980345020))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 15637815461) (lf 125356808634426) (lf 15637815461) (lf 15637815461)) (lf 97926681079912863791333380) (lf 105784551419033653416149022)) (node (node (lf 46730922074131) (lf 3440987) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 14027432133) (lf 55531981545509)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526453) (lf 121510330785989) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 16644104312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 120410684874907) (lf 140203706269886))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 14362001480) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5839069255) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 13893198023) (lf 196819964149830)) (node (node (lf 120409073901723) (lf 1572869) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 203416228479026)) (node (node (lf 8265006124671624741008) (lf 14228267092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866527) (lf 53332555767885) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3162391) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 10201137176) (lf 29140078338083) (lf 29140078338083)) (lf 869298094524989600) (lf 123709890928797)) (node (node (lf 270353) (lf 3375433) (lf 270353) (lf 270353)) (node (lf 368677) (lf 136353804124246) (lf 368677) (lf 368677)) (lf 58829979607107) (lf 123709890961617)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995733) (lf 5704933395) (lf 130857656139978)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 136903762043033) (lf 136905708339416))) (node (node (node (lf 73735) (lf 3391779) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161633475) (lf 53332690001999)) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 811043)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 3422871575) (lf 8043744303020015894674) (lf 7449960527)) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 12765570287955625001034) (lf 210015244632158))) (node (node (node (lf 630813) (lf 3473717) (lf 630813) (lf 630813)) (node (lf 15637880969) (lf 139650460008506) (lf 15637880969) (lf 15637880969)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 1695823) (lf 128108474425509)) (node (node (lf 50031738724379) (lf 1089543) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 119311307415701) (lf 16040927409)) (node (node (lf 10625473221738958618640) (lf 17046757502) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8523341883) (lf 990912328639266970) (lf 3195139))) (node (node (node (lf 385055) (lf 3195197) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 15704342600) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 9371954918371161129118)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 16040714439) (lf 1612349146315407398)) (node (node (lf 981886983952629915) (lf 14227767301) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 12617996332616565440534) (lf 1859795)) (node (node (lf 2885984291) (lf 14630920282) (lf 2885984291) (lf 2885984291)) (lf 1144019871287591070) (lf 68725987057693) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 15704342545) (lf 3422904355) (lf 3422904355)) (lf 106115691389105) (lf 123709890978005)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 119860995244116) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 1585320401457348688)) (node (node (lf 1677910035) (lf 3539307) (lf 1677910035) (lf 1677910035)) (lf 33538661834789) (lf 53331750395977) (lf 1925227)) (node (node (lf 6241361947) (lf 14630821978) (lf 6241361947) (lf 6241361947)) (lf 105015911276699) (lf 9076798002144061571270) (lf 16712130775))) (node (node (node (lf 873787397950718084) (lf 3408153) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927599370608644) (lf 125354526933016) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 6644342851) (lf 9298167940976811344076)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 128657491050586) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 1013431976714764448)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 6107586579) (lf 8389484645)) (node (node (lf 14832607389) (lf 10200743943) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 1117015867454570708) (lf 2072701))) (node (node (node (lf 1237127) (lf 3195173) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 139650057355316) (lf 95668720124038) (lf 95668720124038)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 663629) (lf 15369789603)) (node (node (lf 119307817394325) (lf 3506557) (lf 119307817394325) (lf 119307817394325)) (lf 1396149972701069334) (lf 51132995510293) (lf 8523735087)) (node (node (lf 14966595743) (lf 15033171975) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 122610379350227) (lf 140204310388959))) (node (node (node (lf 1286277) (lf 3424567) (lf 1286277) (lf 1286277)) (node (lf 1044936280432230536) (lf 15033958496) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8412670172895966150788) (lf 140202833862815)) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 434227) (lf 7449731147) (lf 1044961022799544484)) (node (node (lf 102815008792731) (lf 1187973) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 972894631594852500) (lf 130857454665904)) (node (node (lf 106113677893785) (lf 12482723857) (lf 106113677893785) (lf 106113677893785)) (lf 11732696719070832476190) (lf 68725987057755) (lf 3326211)))) (node (node (node (node (lf 548883) (lf 3293455) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 1695879) (lf 3490115) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 136353669906516) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477220814650114056) (lf 1585320401323032608)) (node (node (lf 5838675991) (lf 3309933) (lf 5838675991) (lf 5838675991)) (lf 11363464596172608782372) (lf 15101206735) (lf 7181459499)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 855787295844221082) (lf 9076798002144061472918) (lf 3080313))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 139648178307096) (lf 99517413499043) (lf 99517413499043)) (lf 6644392003) (lf 9298154428528259072156)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 1859683)) (node (node (lf 31338296188951) (lf 3424633) (lf 31338296188951) (lf 31338296188951)) (lf 846776247694688404) (lf 14295916739) (lf 8389484589)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 1117015867454570648) (lf 2072764))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 117660227125306) (lf 15637733513) (lf 15637733513)) (lf 55531042054213) (lf 69825364451359)) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 14027432139) (lf 1876069)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 1531274456545656852) (lf 16040943791)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 121510733373595) (lf 140204243271902))) (node (node (node (lf 1679517) (lf 3309881) (lf 1679517) (lf 1679517)) (node (lf 58827026554915) (lf 16913006716) (lf 58827026554915) (lf 58827026554915)) (lf 4899528771) (lf 140202699612367)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 14027448523) (lf 7449894951)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 52232641470535) (lf 811091)) (node (node (lf 7084274890716363292816) (lf 589841) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 51133398294557) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 98966247473176) (lf 15235113123) (lf 15235113123)) (lf 869299194305118368) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 123159664394326) (lf 4094009387) (lf 4094009387)) (lf 58829979623499) (lf 123710025179345)) (node (node (lf 87421443301523) (lf 3309935) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 5839167571) (lf 131407411962027)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 119311441764505) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3211553) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (lf 15235326147) (lf 53332690034767)) (node (node (lf 5570224147) (lf 3342675) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825524759) (lf 14430134419) (lf 1639378441197944876)) (node (node (lf 4228112411) (lf 589831) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 52233044189211) (lf 16980345020))) (node (node (node (lf 630801) (lf 3375413) (lf 630801) (lf 630801)) (node (lf 15637880997) (lf 128655343566906) (lf 15637880997) (lf 15637880997)) (lf 97926681115943859833552900) (lf 123710025195735)) (node (node (lf 29139004465171) (lf 3490139) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 14832771277) (lf 6778560549)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 121510330785941) (lf 140203773485231)) (node (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 999920078253867210) (lf 1148553160883421374))) (node (node (node (lf 385041) (lf 3506491) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 14630469704) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5839052867) (lf 9371954918371161194702)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 14966972619) (lf 196819964149798)) (node (node (lf 120409073868947) (lf 1572997) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 1540282755446358038) (lf 2023651)) (node (node (lf 8265006124671490523280) (lf 14362001425) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 864796144299262110) (lf 68725987057749) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3211543) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 116558433779736) (lf 55528894275619) (lf 55528894275619)) (lf 1597507) (lf 139103322218701)) (node (node (lf 663569) (lf 3408201) (lf 663569) (lf 663569)) (node (lf 499757) (lf 138552827412566) (lf 499757) (lf 499757)) (lf 12175256455500821782594) (lf 123709890896033)) (node (node (lf 711652314142883974) (lf 3391859) (lf 711652314142883974) (lf 711652314142883974)) (lf 99517816152213) (lf 6107619411) (lf 130857656139946)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 136904298930389) (lf 136905708339384))) (node (node (node (lf 188423) (lf 3424547) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 69825498701911)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 7181459523)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 4228177943) (lf 1744981) (lf 7449960495)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 12765570287955625000986) (lf 210015244632126))) (node (node (node (lf 9887797121271134814212) (lf 3506485) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099600830600) (lf 1572936) (lf 828759099600830600) (lf 828759099600830600)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 1450157) (lf 5436465223) (lf 125909316706469)) (node (node (lf 50031738740763) (lf 1106053) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 121510330671253) (lf 16040730801)) (node (node (lf 10625756950164884652048) (lf 10200743953) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216705583) (lf 999919527894007962) (lf 3219847))) (node (node (node (lf 647199) (lf 3277117) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 16643981384) (lf 102815948431523) (lf 102815948431523)) (lf 113263053914246) (lf 9371954918370892693662)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 16040845519) (lf 16712016101)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 135804653084887) (lf 1859763)) (node (node (lf 3422855203) (lf 15033171985) (lf 3422855203) (lf 3422855203)) (lf 1144019321196232862) (lf 68725718556749) (lf 3244301))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 15704662122) (lf 6644129827) (lf 6644129827)) (lf 106115691389089) (lf 123709890977997)) (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453641) (lf 1585320401457348640)) (node (node (lf 47830433718291) (lf 3178861) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 12396576851988690042896) (lf 7449960523)) (node (node (lf 2214830101) (lf 15033171973) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 8191327264458147414166) (lf 17114783959))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 128653061865496) (lf 11611185315) (lf 11611185315)) (lf 5570617411) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 1013431976714698912)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 102157552558725185994768402) (lf 7181475917)) (node (node (lf 8117414157133615939732) (lf 10201653272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 1008925627905638552) (lf 8389369917))) (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 12886425658) (lf 15637733541) (lf 15637733541)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 15772442819)) (node (node (lf 119307280490633) (lf 3539325) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 1531274456545771588) (lf 13503584176538449985582)) (node (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 122610379350219) (lf 140204310388927))) (node (node (node (lf 1417349) (lf 3506487) (lf 1417349) (lf 1417349)) (node (lf 1044936280432214152) (lf 15302393956) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1026937276964839556) (lf 122610245099727)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 6375989319) (lf 125909249589412)) (node (node (lf 120407194837147) (lf 10200743941) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120764056) (lf 990909030104334484) (lf 15973613744)) (node (node (lf 123705863938201) (lf 12483436602) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 53332555816989) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 16912621692) (lf 15235063971) (lf 15235063971)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 138552693194836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477224663142154248) (lf 123710025212121)) (node (node (lf 5838659603) (lf 3342701) (lf 5838659603) (lf 5838659603)) (lf 11363464596172608782356) (lf 15101206733) (lf 7181262891)) (node (node (lf 6241361941) (lf 15704342533) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 9076798001593970114710) (lf 25233924152))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (lf 97322144410151951708749891) (lf 9298167940976408625308)) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 827491)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 14295916691) (lf 8389435469)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 1117015867454554264) (lf 16980345020))) (node (node (node (lf 684626317392527492) (lf 3244331) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416589989) (lf 119859250413626) (lf 12416589989) (lf 12416589989)) (lf 55531042086981) (lf 69825364418639)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 13758980293) (lf 6778806341)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 121510599237843) (lf 17114718415)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 122610245066955) (lf 140204243271870))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 17047224446) (lf 58827831894059) (lf 58827831894059)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 14966989007) (lf 6644359207)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 52232641470487) (lf 811059)) (node (node (lf 8264866511433774596240) (lf 1187912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 68725718605901) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194305052832) (lf 123709890928845)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 368683) (lf 125358687682646) (lf 368683) (lf 368683)) (lf 50033081278531) (lf 123710025179297)) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 6107603027) (lf 131407411765419)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 136904298930391) (lf 136905775456473))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (lf 13624729795) (lf 69825498701915)) (node (node (lf 3422773267) (lf 3375445) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 876643)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228276263) (lf 14698569923) (lf 1957999)) (node (node (lf 6375596059) (lf 1105992) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 51133398278171) (lf 2089087))) (node (node (node (lf 237573) (lf 3391797) (lf 237573) (lf 237573)) (node (lf 15637717129) (lf 136351925076026) (lf 15637717129) (lf 15637717129)) (lf 117111747289283) (lf 123710025195727)) (node (node (lf 46731190509587) (lf 3178845) (lf 46731190509587) (lf 46731190509587)) (lf 1450159) (lf 14832738501) (lf 1603336999258325028)) (node (node (lf 1269787) (lf 57349) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 121510599237829) (lf 1144045712696787118)) (node (node (lf 53328528793625) (lf 16912539772) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 999920078253867162) (lf 3162371))) (node (node (node (lf 647185) (lf 3522875) (lf 647185) (lf 647185)) (node (lf 10994736881380318609451) (lf 15033172040) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5839118407) (lf 8265145767599913156766)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 16040714443) (lf 196819158614054)) (node (node (lf 837756402579759250) (lf 589829) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 2023635)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 1144019871287689390) (lf 53332555767837) (lf 3211529)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 1187977) (lf 3457353) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 139652339056726) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 123709622460577)) (node (node (lf 963853893275631750) (lf 3424627) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916265447589) (lf 5839151171) (lf 130857655943338)) (node (node (lf 14832378013) (lf 1187847) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 123709622493337) (lf 136905708208312))) (node (node (node (lf 319495) (lf 3457315) (lf 319495) (lf 319495)) (node (lf 319523) (lf 128654940913716) (lf 319523) (lf 319523)) (lf 8338874188302428700867) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 136355146301546) (lf 12819243183) (lf 12819243183)) (lf 630859) (lf 7181459491)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973103820838) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 12765570287955624935450) (lf 210015244501054))) (node (node (node (lf 1286289) (lf 3522869) (lf 1286289) (lf 1286289)) (node (lf 1044936280432230564) (lf 14228652116) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 954875284410613892) (lf 140202833862871)) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (lf 12953460909) (lf 6376005711) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 139269) (lf 50031738707987) (lf 50031738707987)) (lf 12953526425) (lf 990910679573217476) (lf 15638077617)) (node (node (lf 123705863954589) (lf 10201735192) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 1810525) (lf 3227907))) (node (node (node (lf 647215) (lf 3309885) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 16912449608) (lf 129204227498147) (lf 129204227498147)) (lf 117661100425350) (lf 9371950412022486253726)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824083) (lf 8781650092566125297862) (lf 1908965)) (node (node (lf 2214830107) (lf 14362001413) (lf 2214830107) (lf 2214830107)) (lf 103916399648923) (lf 122610110881943) (lf 1728691)) (node (node (lf 6644080675) (lf 15033573472) (lf 6644080675) (lf 6644080675)) (lf 106115691421881) (lf 68725718556701) (lf 3260685))))) (node (node (node (node (node (lf 286727) (lf 3244303) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 16643981329) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 1302663) (lf 3359043) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154308) (lf 12986944728738600452128)) (node (node (lf 2080579607) (lf 3195245) (lf 2080579607) (lf 2080579607)) (lf 29140480991253) (lf 12396644407632502292496) (lf 7449960491)) (node (node (lf 4093911069) (lf 15033475168) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 9076798002144061571222) (lf 139654621749462))) (node (node (node (lf 73733) (lf 3490073) (lf 73733) (lf 73733)) (node (lf 12148056227) (lf 136349643374616) (lf 12148056227) (lf 12148056227)) (lf 6644359235) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 138553095848026) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 1013431976446263456)) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571348) (lf 14430150867) (lf 7181475885)) (node (node (lf 1302559) (lf 12080021511) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 9150593986187843240088) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3309861) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 12482838586) (lf 12416589991) (lf 12416589991)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 12013756563) (lf 3473751) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 630853) (lf 15772442787)) (node (node (lf 119309428007061) (lf 3359103) (lf 119309428007061) (lf 119309428007061)) (lf 3825639449) (lf 1531274456545771540) (lf 17114718443)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 122610379350171) (lf 140204310257855))) (node (node (node (lf 1679493) (lf 3522871) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 15705047146) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 140202699612375)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 7449731143) (lf 127558718357668)) (node (node (lf 102814874558611) (lf 10201636888) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 990910679573102740) (lf 130857454665904)) (node (node (lf 123708011454621) (lf 1572881) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 51133398294605) (lf 3416479)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 17046683665) (lf 11476983971) (lf 11476983971)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (lf 1477224663142137864) (lf 123710025212113)) (node (node (lf 5838725143) (lf 3162479) (lf 5838725143) (lf 5838725143)) (lf 11363446580124630417428) (lf 1008921229322190992) (lf 61030076801067)) (node (node (lf 6241624093) (lf 15704563818) (lf 6241624093) (lf 6241624093)) (lf 846779546229620890) (lf 123709622509781) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 12886376500) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 1826911)) (node (node (lf 1812127763) (lf 3162451) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 10330428900450345598996) (lf 3473785) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4228325415) (lf 14698602707) (lf 8389435437)) (node (node (lf 6375612447) (lf 1572871) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 1794139) (lf 16980345020))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 11879620745) (lf 123157785346106) (lf 11879620745) (lf 11879620745)) (lf 97926090784102505085681668) (lf 69825364418591)) (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783085) (lf 14832738507) (lf 6778806309)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1405189058262892568) (lf 119311307530437) (lf 17114718383)) (node (node (lf 14966841503) (lf 16643981319) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 122610245001371) (lf 140204243140798))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 14227767368) (lf 58827831861283) (lf 58827831861283)) (lf 5302198343) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3457381) (lf 117110136283283) (lf 117110136283283)) (lf 417811) (lf 16040730831) (lf 7449665575)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 47834326425623) (lf 679987)) (node (node (lf 8265006124671624773776) (lf 14227767313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 68725718605853) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 12886147096) (lf 1351717) (lf 1351717)) (lf 869299194036617376) (lf 139103322218709)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 128657222615126) (lf 4094009381) (lf 4094009381)) (lf 58829979639883) (lf 123710025113761)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740181) (lf 5704933443) (lf 129207851638955)) (node (node (lf 14832345243) (lf 16912523388) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 123709622509721) (lf 136904835801273))) (node (node (node (lf 1105927) (lf 3359011) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 15235342531) (lf 53332690034719)) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 1053962173398212802) (lf 811075)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 4228276247) (lf 14698569875) (lf 8523735147)) (node (node (lf 4228112407) (lf 14227767303) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 50033349713947) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3424565) (lf 368669) (lf 368669)) (node (lf 15637881009) (lf 138550948364346) (lf 15637881009) (lf 15637881009)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 990906280989769924) (lf 128108474425541)) (node (node (lf 32437673631771) (lf 1105925) (lf 32437673631771) (lf 32437673631771)) (lf 12416622745) (lf 121510599237781) (lf 16040927441)) (node (node (lf 53328528777241) (lf 17046683655) (lf 53328528777241) (lf 53328528777241)) (lf 4228341791) (lf 999920078253801626) (lf 3187075))) (node (node (node (lf 253959) (lf 3178813) (lf 253959) (lf 253959)) (node (lf 102816082665643) (lf 15301640264) (lf 102816082665643) (lf 102816082665643)) (lf 98530627489893313900199942) (lf 9371954918371161194654)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 14966972615) (lf 196819963920422)) (node (node (lf 981871590655615122) (lf 1089608) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 1540282755446259734) (lf 2023603)) (node (node (lf 2617548835) (lf 14630469649) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689374) (lf 68725987057741) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 119856968712216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 1319057) (lf 3490121) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 123159932829786) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 1013431976714764496)) (node (node (lf 963857191877664902) (lf 3473779) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916265447573) (lf 5839151123) (lf 129207784521898)) (node (node (lf 12684861589) (lf 1105937) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 136903762026649) (lf 1121531562716496056))) (node (node (node (lf 581639) (lf 3522851) (lf 581639) (lf 581639)) (node (lf 385063) (lf 136351522422836) (lf 385063) (lf 385063)) (lf 1613893) (lf 69825498701903)) (node (node (lf 14161191059) (lf 3539285) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 138554169589866) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 15772459235)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 1396149973103820822) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 10805829783) (lf 14630469639) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 12765561280206010400794) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3359031) (lf 1417361) (lf 1417361)) (node (lf 1044931881714614408) (lf 14362869846) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1026932878448541828) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (lf 1581233) (lf 7449747535) (lf 127558718603460)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688377) (lf 8117540287063797563540) (lf 15973810384)) (node (node (lf 106113677910169) (lf 12080021521) (lf 106113677910169) (lf 106113677910169)) (lf 8523341871) (lf 53332555817045) (lf 3260675))) (node (node (node (lf 9961593105864873607174) (lf 3162431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 17046683720) (lf 129205167038635) (lf 129205167038635)) (lf 117661570228358) (lf 1843297)) (node (node (lf 7822230220957885309060) (lf 3391851) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 837768498751226002) (lf 1712209) (lf 16712016101)) (node (node (lf 1946378261) (lf 14362386518) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 135804250415255) (lf 135255098540210)) (node (node (lf 2886000675) (lf 15301640209) (lf 2886000675) (lf 2886000675)) (lf 106115691421873) (lf 105180088500219139439820828) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302e11a86fd17a71afc370486d89ba302a000c95d132225a4000886c96e30d445e7486d804e00a41a58971181e04d43c789270fe221b45e981d316e22ea41c983a706e225b25d4c351175130ee30b87b2987300b40148bdc986f0bd41d3832496e30d2c170876d05d62dc246ec35105be103a406c8dd0fcb01fc3f2880c92bb042c4ae4c3587320dc2617c77b0e352eee0b985da92bb25f44ae8345177525764be8c2f0b2a16444c2897912e22574619c02d0052152c2ee85f30f522652618c76f0a91257645e87ed10b61e0c380879b12ba0d541718968985f25f44b88c2d8f0630ae1af879c985310bc23d4c278e821ee2612c2e3061d308e1d987b098432b5c3d34b9197222d02000c10b0001307e037845b0dc92da6016802b16d12b5e56b8856983b2b5c45c4c1b8d5a1bc260cc6ad0de9305e5f58978982b1c8c4c44c138c761ef2608c7b917eb2de446f4b61858e024a584c7e911c51bb65848946800325f43768029004e25c40008331066e2d845fa4c0f904e20963f68824981b18fc3448c0b89be1ee25b0c9710052009c3c1813510461f9c42a8b6097f70d543ce4bf598162642412c9310f1d015649e885480031bb40d881010052009c02a8333067204d44108823104a209c3f887e70fd61fb44a38855113a24c4000899917ea1e145b0c70112bb00ac0148b6080032fd44ba8783005a009c00087bd130a18bc2ca858b08ce122a02ac6ed02aa040402a834506962eec4c849558e021e6a475c93d11d501560148027026a20843f8885f067a0b8c175896912da2fec5dc8998800301544ae800112aa1ef43dd863f0c6a0ad45fb4c0b8f1e04d44988c0991ce209a5fdc02d0052009c09a88211046209c3f887e70fda217c4a388b712622fea59dc7831675301e39b86f8980b1fa44954829926a20a2601c1cf07f130063de84e90f752ffe1c987ac97fb19bc0494bfb8f7a0cf43c7862f0ede26442a48783167625e25fcc2f507152fde03f8161100a20ae49b882a97eb1e3c4c846ed82161bb25f9c78f16f61ef25f8c57109ce1ee25f7c3b307152fb619186e497d700b40148be297d31d345f3c50b0ec92f9622d806e97c7144c2a44be18ee2214c4a4891897bf199425785da97b70eb43d54bb588aa15725cec78517691bb63768bdb17392f762f9854a97b725c41e981d306be2f3a5cecb9d0dd92f6631787b897ab0b7c20a4b9d82560cdc4c8802b00522f545ce4bd78c3e1ea25eac97117a70f4c1a88bd183a62f3e16f8416979b1e445e5c7a7179324a45e3c93d12752f163c18ba297132de442946ed92fa1bb45c44bc38b221e725a9c02d00522d4a5e0c5270b112efe5758852977b0d7c5ddc70117052ee61f48ae297671c045c046ed8dda04ac5d94bb78c6a1ef25dac5270b1e19742c34bb3975e0b843b682e305d625a45b8c96d12e20d441d38b71131208d41924bb187661eaa5d7c33d175b2d3c42f4bab846a1b825d4c2df08311bb608586ec90bb14a430185d48fdf1fbc42e4ba78dfa1b825d2c35f170d2e8e2ca879897430d7c3cd4b9b973622da5cfc7f1128e1eea5cecb9512d12e6e3f38b9992521e3a5cbc3bf00dd2e563c88929127a215418746ed92fa04ac19c86ed171326443808b8897271fb445e4b918a9223bc48b88ba971f0c3c5c6c8bd1717239c42d4b8992e20d7c5c14b8785be098a5c2c93d116d2e0e3c1879a97030d643cf4b1f963e21625bfc7730dc11bb609186ec96fb0d4411a825c96f7249c5bcc949128d1bb64b8823b12be255c0158029004a1bb43c889290fce2154187896906a22ddc4c48235009a09825bbc6ad16e11bb601680270f2224bc3f5889d12ea122c3768b710dfa26225bac6f116e72d0c4934b71805a00ac36a8b2d0f212dbe333858c96db178c3d34b6b88de1bc25b4c6ad0da92d9e5a7894696c32d843cd4b658fe221b25b1c02b00520c3a5b0c355061e25a244fc7ed113d2d7e30b87a896bb11d42b884e90de12d6e462892d12992d661aa879a912b249444a4b578d6a1dc25aac4710915190e28d864308ea15c25a9c5150a912d4644e87eb125e1e425a7c7f1169b249c3c84b4b8f222cae595885496930ef420c4b47877a1eaa427c82f1222213a5a2c2e507320c2a5a1c94911e52d0622586d4967f14543b84b3d899e1ea259dc5270b22161a59bc4f9166d2ce61438720966f0b2c0494b358f021f2a599c3f107de024a598c54508ce10fc21e4b2f8e9a1f2a596c8eb165724f44944b29821e043456e4b27922e23e2592c0cd0a8d2c8e0b985d496430f9c1c54b1f8fd623ba58ec10b067d2c6e2258544963315cc2a38b179612230258ac47114e92c4e1c587770f992c463f3885506192c3e3b98718961b035c2a34b0b8a8a2c263f888b4960f1bfc36f4b058fe223042b84aef801e08745774b038c2201ba580c2fb05fa008a57fc7470e352bf640287db80b61f6c3fc4afb8faa003a57cc6c509621c7a57bc72115eb1b14363802295e7037c578c00f15df016c3ea89350fed2bb64938aeb9292217a574c803126a22a2573c3b50f612b96257866b0ba52b8e17a83a707152b861ec87ba95bf112c53a4add847a08fc56dc00f00fe1f6449b880495b3201403f4ad78fd224fa56ac9191292249a569c43308621c62568c2170dc92b3e22c86e4959b089c1944acb81ea158a564c349145d) (q (ReplayFast.packedGroup 6 0x105c20c83e9077a27944f08cc106922b52698c147027e032a07fc081134201744b18d2f06c20d5408f80ff019534be37f879a9a5b27c44fa862f0bba34ae5008d299a4627b2693c01d003e1b22692c8c3127a246a691c51308e2112c2b88b170a891a3634685c29a3f33d44ee4d0f9a1e344e1a5878e9a1f144c68945c393e227d46878a090b86144c31785dd1a3e2774690c34b0f1e344e68989269a3f027c04e815102960d14066878f18ae33b2584cb091255343e4f8809d0b86027c687815113ba1e744fa85130c5e177404280810eee1e0433d867d19ea181c4608a0d0fe222d449c8ced192234761c987a69a370e9c1fd4d0f93ea27c431785dd1a36343c4ee4c5398a633b268dcd1b1632278268dc35513d1343646087f111be1a12685c7ed06192c662898d168b8704044f889f50a2618bc2ee809f013a342c4f08b19141215cc2e188c1019a03743f889dd124e343258cc9f10bba18bc68589e1020227d42898d1b13ba037458c4d1b813e027404089a1024202ec0a98d0f86c227a2685c09f013a02044d08d0b1a1e282408f835b02a5343e08089f50a26027c04e8081134215cc46087f1124e047c686cca702a5342e08089f5019a170e2898b18863b018402e85c30c560c743d54cc798a2249a648c0cd01ba0c9c4f0431d8b86018402e86250d1a18ac04080850cfa34344fc877d0ef21dd44f889f50c5e1774050809f1a16343c4ee831d167f105c4f4431d810a324468c88c10fe222d418e8ca113c10c76289808300be0ecc18e89e505121c7c50288c30fce246c46087f1116a151421f86e514021abc59f82f10e4e331a68cc51319e93446171830c9a1f27c404f809d010226846888d0f1a31209641288c89a2327d404f809d0102268468c8513013e02740668d109a171dd44f889f50a2618bc04f809d1a16277468d80cd1a1e3446676831f116a05443f881011a21346e04f809d0102268468cc14b018a0482687c05d12c602fc07e4d0b9a1e282468589e11a2f03746768d15916a344e08587f11a2323042b94d0f872627a41de89e10696042c17180dd0ae633f667e830c9a1b008400e85c300c20174312865d0a71342e3ce83fd010602041d983f29a13028c0508d078e8e1d92682c6570d49340e28985449a0318c43414cff8e6a1bc267ecc5110a533ee29b817499f3028c0508cf78e021da267ac10b0ae533ae4798cea98e331c45a04cf38f7233c639a876499df0d643cd4ced8a26151a675ca050d5e028c0508ce98eca1cd461f4ce78ee22b5656a87908aaf018402e85570c49339625a85da96df1e145b74ce396960c4a670c7370de1337e31d87b899bb1fc448c8cc099b70bac19f4cd988e21bd266bc3d307b210541d689e499ab1cdc3794cd38a3a2bea668ccc913c1333e3e48764998f1c946638547088e330a666ccc90655332e28b851915e12bb63c88aed067d33261de89e8998f152c2a287250a2e330a662c85f12922082661c99d12be025406880db15e133061758770997f18343d44cbd8b2227b422589f099771cd43b144838aea120c09847d9926e1f6257ecafd00fd32e60858574996f042c1a04cb585c60cfa659c711097a126a658c8f3195f1fc4656c9270f1532ae06c830c97c703745f14ca9933a257c04a8103020e2b723fbc7f700b5329e1a28790994b028c050876899472f243c74c9399262812650c513193f03742a34c9d869a1e3a57dc7d715f5326e238857099330e4c20c89e8992f1e2c06e8c9592622e4c2a34c938e4628025efc52f17bd32463bf8439190a17243d4449384d209bc2dd85b902b2057424c849315e1228649a88a0879710c4266846287930f2c03483c8991f14a42ea4bd78f562f5c1e04c8d8f4e24e43f8894715c12e5e28687688187030c08d43c187822e5a645c4d10dbd321e643861b0f5132260f3861d0d45321e3d487ab0c3a2e5a642cb3d0965320e26a845c990313542314c7f813e028c4fa89fd0b2a1a9a63ec7a90f560efc5814c7b837e072c20a4b038c262c0a63cc4f509d61d9a63bc35d03d205425e0c593178131d632d869e98e70b7c2084c71965a1e2a637c22918db1b0c3704c6b92521e2a634c94d18cf30143c54c65922e227262fc22f0dc131761ec8c12982b30544c64b55805a009c5aa4c57970a24a2625c2a700dd305e1ad879a8fd7264460b87ea98672e142a54c179866312c3c1897d06661bfc60b8988989700044b28c331896313e1a2879c9897167c2cc897918ae25f2619c3450002259462587830f021e84619897c98970d143cd4c4996f224e260bc9750d5a11c45b48c4b0de91fae3f589908fdb0e4c3d547eb989e25a40008965005600a462f897d18ba0b8c187885910b61fac3f688ef117a305c62487a0982f167c60b4c638e8e2cd262fc00112ca16643c18c5f0f3931863f889471825317e000896518bb0d844b84c5b8c76304c62ccb5b0ae1315649688c4989f31546274c5797d622ec3f588ef18913156000896506b61c043cd87a10f0230ce2cf85a1133225e44ba898508e2144c619863b18a72c5c2b84c5192922302627c97d0f0600044b2835b189b16643ce4c4b968623a2624c6fb188f2da44c44c458ee6310e11a8ba690f324dc43c4c4187861eaa61fc4710de130f635f877e92bb181c3d74001800225744c8834d181f00ac01482e31729) (ReplayFast.packedGroup 6 0x17742c789f10b2e33444ee48bd917a2e2c1864cd18a2a0d2c3d585c319a134de3c287ca9a2f2b5419f4b499a6e2824030805d027e166c31585a113ba27c44fc851b0bba35c450886451a2e27845a489e89ae304fc69b8a090b422774030805d0b3618ac4f880ff0bba1e043e783d313d22d244f083471ae12d26050809f06aa2d226b8c10b01ba0b8c676833f1adf2bac45a4d69867e2ca419e4807900e01fa69bc9f91a6e191450889ed014602846b487649adb11c42ba4d6b88e232e26b4c7350cf211c46b3cb750f1535965e4878a9a6f04fc02e80611a6e0c74315859d0696277218ec349063a278269bc9f90a361e3c49389491182155e2b8817d88e227b209fc9f9013e027402e806113fa18943148557027e05f40a485930b3e0d144fa89ed1412146c3188791124e25244608c9a82fb27f409f80ff02fa28242c889ed13ea146c3188d370146028423885711192239c4a887651a6228426b1c8e3125a231467a4d378b2227d44f687810f961cd433c8ca788e232662b888c70aff245c47c86f083530fa469b417d82fa28444ee854d13fa03fc0d4892f122e23e42bf89f50f0a16343e584670e6a19e4378457f924e252446083198a3618c467a41a98f1216ac6a9879282fb27744fe863502fa24b44958c9d13c2028404f89e9077a329c20c417d814602844a68cf2827f02044d08101027e28440be83190afe047a0bec635133a02542ee81230b2627d428d857311862304464893d1292239c46788df12a216ec342868318261ee40be81a910da0adc5fac07f1012244441a81d8863304fc50886350102268408f854d0b22282404089a10632030e061877e967f2fd434243199422040404089a10236354c0608b3f063227945f7c3d905d61ef43f4833e86331dec18c4b3f810602041fc8bdb07f504fe07f85dd17de279409f85910afe28246a981010f9e0bac1e98aec827f27d4318851b02022674050809f012a02044d0895f023e0bac09f8573118624f443788cf1a1228142498b3f19320dba59fc0a1013e0f4c59f4bef820203fc050809f010226846b187cf0eee1e043c28a0913ea047c090851b0c6204fc0608573082e2fbc4608ac9169d239647388e49ac70fa44f44d61803e05cc6724d5f82020cfa6aec77b0e31356e28d8cf49ab30e643d34ccf8f861c6233ec7190ef60e2a07fc5dd0cfa03fc66789e89a6f336c4f24ccf814602846678a0d0142027c20b841507261e9c69b835f1411355e6838a049a6f0d146514bc3919a24642dd877102aa0b8c17589e11772279233cc7470d6a281207fc67901fe0214040860d0c2e19d233ec67901fe0214040867b0c0619f24a3c783178519e64a38d370cf22834508862f0bba35444f449479a6e284431783451aaa282405180a10f1a1fc649387f1128e33ca09cc081134204e405d811a9aab0d7c4f44d53813e02741a28349069627844ee859301ea054a6a8c0a1013e105c20c83d307261ef46a7cc490f4d353663487b89a972f1c470467981fe0214040860d0c2e19e26a4c6b50de1351e20a89e896731b1c59c4d4585c60c2a6a1c1550b7535061e987cc9a7f119c67f4d3b819a34ea69ec0ef065534de69b89e89a7710fc2b14d399a4e1dfa69bc0a301421d9433389f900ba018432e86291a12281405180a1013e1cd43e48417082a0eb41de86b50ed227944f0870114120b941a2899d12be02541ae89ed13ba1e4449387f110be23cc48c86f30de21dc4235846f0a4632a456e83d7067d03fe030805d01fe329432e86670c4932963178a11194a028c05087650e6a1ee44a387f1124e1e2c3808a089a6b1cdc3dc4d338df61da2698c7350f7134b610b8d2b81ba0c3a598c7f112320b8c3b848b7867a1fa64a687e7925a218a3ebc94d0fab24b447b468d86921e3a2e1c0dd0b4f32543c8431d8142027c1a28b4913d103fe042808101fe1a3433d40ff80c2017407f862d0cae18aa07fc31d13e227d4289862f0bba021404089a112c61a344fe86750b8617142e380ff0ee61ddc3c087c71412169c69587d7124e24a459887f10fce230445b857319da040406687d5019607d401147d78142027c6538b3e8fab0c040918513133a257c493892912561fc43f387e9118222dc47185730ae2151467680a7083a003c3ea87d7102203840c286849a57048c50485130c5e17744d0896313c20d243c7892712522cc43f887e7118222dc2b98ced02020334065802303ea34b218cc38b075a27a207fc081010a1a3433a85c513e227d44fe85c3063a18bc2ee89a112c603fc3bd8d2b1412169c6988d3305f2008c0908b310f1e028404f809d068a05244f48319083134ce4f0812314121dec31785dd1342258c1a4878f16622c046994b318a26249c49487f10fce230445b8b310ae134ce50489e10692144c31785dd0106017c4f282890f1e249c69687f1123234cc38f8a049a671af46604d318d1a170c2d3812313e228244fa89fd0c5e17740fa82f713c20d243c78d2d93c2144c4ce895f012a249c494892b0fe21f9c3f488c1116e238c2b985710a8a33b4053810f083a037c00787d50fae20c40ec86849a5727c4696879b13ea177437d8d2a9a5b0d8c2d24ad59192239c43240ff863a1dfc3558081010a1a3433a85c713e227d42e185130142027c4d0896313d234b436086c3004603fc50485a71a62))) (q (q (ReplayFast.packedGroup 6 0xe226f5c7730dbd37a61c98de7819a0c326e6c4111b9a09926f2c8ab126e223a6f1c0bd032603f26f0c77b0d7e1b0c14583889bbf042c50d4ddd853e0e226edc7350fa5376611d83409baf0e3417d828a9bab1c8c5444dd3847a1ae43794dd197b62a32599c7850f9a1f3c27d86710cba2ccc1698411082e0eac0f64ae98a0a2ba403f4dcf850e0e222c2c7750b0937361c982170615372e3c1879e9b9308d461b4dc78616085c12e4dc58f9a1f3c337874f1665370e33387d29b8306f40c881ec9b7336e43784dbf85be1d826dec4ad087936ee28d8a829b731dac2ba4d39874e103a064c0c91a7136de17583d906e10fde0858d1719710fd61fb808d07e936d6238878b198e15da6c1c93f11c617e46c187a69b670f8432787bc9b632cac18546218c42187c0374daf8c3618740374dad80d601b41e34dab8f1a2dcc37a4da986520c940cf80fa9b4f1c046774da592361dc26d1c4810d0536862258a729b3f1bec5324d9b84521b825b0c04516c1364e3a783ef0f99363e01880350ac535be28a8b1a9aab1bec3734d53857a1d826a8c2bd0ec9351e29385910ac134ce26987a89667024c5998d298ce21f3a692c9d1012534260e5858c99d71e043c28a98887317542eb8439096933066608d2519e9333649a8802999310c425a4cbd8ee234942b84caf806200d42b2490f926a243a627ca0111e6282409f80c30c1a27c428985dd185735cc60ec44b13d92c2e65788c096030b9418548f391e6342458048f3827e23cc30689f11a662804061860713fa1774508863b1a512c0609f88f30c1a27c46998a010186144c2ee89ed08962c2c6754af58f021e62479c5dd01fe04fc06188f30c0627f46998a0d14021ab44f6847115ea1bc447b892d129a337c5088b350e8e2d3a57ac735166a27a4508863b1aaa3542479c0c30bba27c44f6851308e223cc6998a0091e7028c05086ad0896151445a894911e61bc439a87010ecd23be143871e91db2524460857491770e4c6a348b9983a1512431c92d117106a62588718827324b447640c3827e03fc04089a113ea14bc0d48a090f06218c2cc8b010b1a030c4fa80ff0352282409f8b0110c630ac07f813f13ea14bc09c81a914121e0c580858d0ef61aac080886313da16644ee860d13e2258c4d085dd15ea1afc05d8a01197a364c45d8b41042e23bc4f082e301ba0d1c19f8d6f0a9523be6668138917723a44778949122e217c45d854b0a8a03743b789e1067e0d146648326985714bc3c1858d0b3202044d0808500c2366a580c9a1010a36840d48a09027e27d43c1852f01fe1dfc58085db1b1e0e0c1be80a1013e351a580c9a1010a10d423d486393ea06a45048783185627a22bfc57f129d04e609c81a9141227d402e80610b2216543164139941a27d40d48a090f0604fc29780ff00be01742ee85870202354c6cf89e11b4604e44f283cf1ab224fc49688631602284462783d30f9d313e1718c4f067d2c064f28d59127e24b443182e30142027c04180810f6a0f641fd833f13d20d142074139827e06a450480ff13ea1e0c29785870b06028404f896313422c0421a842f0bb6158c1be83830272103c4f44da3827e06a450480ff13ea1e0c2978583134202143bf8da1886e11ea6cfc1a9141227d43c18bfb13d1367638b85da9aa703fc051809f00ba0184353862c99af1dbc2a341a993ea335c0d44cff88ce33fa0d4c1a9142228342ee8d530f1e028c050809f125224ac49e892d127625343d383930eca1cd43dd83d31a8d354e07f80a3013e01740308d53069618b44ee85970d4d357e1e98d5e9b07061c3424cd793ea06a44f48a1119ae28446c1878b1b3324ac496894d0f75219e442886696eb1afc36f431d8d5a2dd20d4c13f0a5e03fc6cc8d370cf227a469b87350f0a0c743c8892f124e245c4a488f910be1bc40d48467020216326cccd990f0a04fc29780ff0146027c04089a1010a01843538d370b2e1cd433c87470f1624bc48b88f90de2119c6cd858c9b331e1409f852f01fe020402e89a1010a0184316878b125e245c47c8d990e6a19e43a386f108ce2d242c685931b37046c00f80c119c9366607f8d369b2f1afc11a86e49b2b1c5c1c84d938ef604fc041805f12c626841e98d9314220f644f289e9075a0e2c1c4817304262bd41454d9387a603fc3e74d91846a096a6c7c08100ba363606381749b1303742a54cff99fe1c626c3c7350e353616225854a969f1c8c50241a98f9e0c741e981a8827f03fc051809f00ba018409f8b4f0d4e18926bfcb27118d2d3e67c8a0918fe28043568d7f0c2e27f44fc85dd1b122d3c4fa87851422354c6c24b4f9b0e284418e8b4f13d1361e3188d869b172dec3dc4d8999f228246bf861713fa27e407f8d8914221f2c39a8d8a97870bfc3bf4b4f8a3618c45a78bc29b1733e45048c7f14021ab409f80ff0f1624bc48b88f90de2119c5a4817d13e9362631a8d879b0635326c2c6350f1a24ac496894d0f7a335c4f44d83814602846784cd78142027c66b4d818fae1ee26bfc0ff027e01740308d7b0c5135f639a87189af7028c04f86a69af31cd43dd4d778a36326a6bac4910e3135ce3c58c570a8935c63c285829a67028c0508d3299a318d46a64c7f814602845c5c6fd0ed12d262938582827f27e407f805d00c204fc33f8b4913ea31fc2c78a090c56) (ReplayFast.packedGroup 6 0xec59440c9807a2b72063c0c70191358629b8d609b571ab46d548558d7e2152603c6b5180d2e8637f8ba0981f0d246074111807604420ecc09903b1076e04c81da81c700a4071421f8056087a111c02b04450886015822088ef00fc23b4451805a1142227c02d089d012601380488a0f026c283450581361412025c0270095038601480e09c3b0d5461b4dc986a23722614c0471851320e01a8c82990300d4640447d808e11f223fc04708fd11ee023847a88c300d4230450f8146143a07cc03101f103ee01880fa81fb00c407e41eb813e07aa0f8c09f03e107ce04f81f2809b010402641ed813e07b259bc047166d046e021811a823f010c08f411d80860472090c0430241117601a845c83df027c0f74243808a090a231c03508c5117e01a845e88cb00d42324239806608e26e0c09f1b81378e0188de29993133466443cb806a0f2a70cc6ff0f3d382e113823105152bde0d1862d125701b41e84127824e0fa45478e0b151626e44f883e507ce024c70e8a8515ee2534496892b1c312bde1e987bb0e6a1cdc57b8a889c3f12bc2e94e0b824e26e44f883e507ce024c16f8e0a96af1a9434f81e90b51246e49e891b16ad387670e89b913e2049c1f283e70126142c16f83e9151e0f4c6788d990f1938761a4834b1466286c1d381e91751386e25787189c331e2c5454af787a626e44bd8c130f7a2a0431a8af69c171c046ec4def89f613b43b34dd98ec213bc3b44dd185be373639a876095ef2a0c2578bdf070a05cc57b4dc5868e2c72480c917120136e61ef87ba9a932d9c66f4857925a215a666c645150524ee11986e091ff24f447f48c58322104a42fc63b1bf520163c087cc8ff3385c39e807f100a24dc3fc872b0e52016a42ac719099a1b7a413c1c9071504a628d8a80824f374409382df118a2a2c537885506ba286c1a88a33193a24ac496894d125224f449d834510be27c44bd87b90c5e04a4542882707260eac20583a90f4e01bc2ee88f98a1a1a92413ca6f118a2a2c42f8855068a0d7450d835114660b7c0938129150a3274495892d129a1eec1f0893111ce209c497891711f224a449e891b137227c44bd841503a6079c0f08ccd05c626e44f78979136e27c46a48a890d6a2d5c37986f1084a0cec2378add019e04ba6a4c74b0e92024a666c7650ec21434285825300de024c13b82a8824f374439a82df118a2a2c537885506ba286c1a88a33068a217c4f8897b024e0eac1d4806f02521d942868a84824f1cd416f885506a228cc42f88c5151629bc4f8897b082a074c0938a8503ce1cdc5448765185e143413f806e90ab231454589b913e225ec6668a8505be104420b8393074e0eac1d481e9146601bc02682e306921e342868929125e24f448b885511f20c2c6e682170dfa1d9412d8a870e6a08ec36786f2999b2314545885f14de27bc4bc89b713e225ec3c58929125624f4496893b10aa238c4a682df0822105c1c983a7075a0eac1d481d314662a3403782e30692049c18584b90532384470b87bb181a382a460cccd00fd2276251871890bf23145458a6f151e217c1ae8a1b06a228cc64e892712922304497891711f20d141718def137227c46e28a810216223e2388db890bf2314545888f14660d243c68929124e24f44a4885510be22745428b3315020b7c17189b913e225ec2088417072607a41858a1b009a085c0858dd904b52cce3c2865d0f9d22764628a8b111e28cc1a4878d125624b4471892f122e23e453789b913e20b7c20b81d3113a2a0459987350e8e2a245fec4711a912cce3e887650c5e13fc344489d85be105c599878503be1f3c6c98bfc911f0e9c63948038e6a18bc3e841298f1624a449e893b1c2e0b8c495892d129a3844493894910be238c4978917113a21544f78979136e223c3dd87b907be18fc03f8805126e1fe44218e1910061e9c1cf805b0986131c345848f025204b41a0830f03ee0882447c2e30f1624ac496894d1c22249c4a4885f11c624bc48b889d125224f442a893b024e223c31f84df09ce1a0c24687a5025a0c32447c2e31c261cd470b89ef12f226dc03f8805126e1fe470c8803150e1e9c37e839f0ec6016c27f84c70d06121c3db86ef0679200e2fb87a500b6114e14c830a824f1e2c494893d1276385c493894910be0b8c1a48e130e6a24ac496894d1c22238c4978917113a21544f78979136e303403f8805100624dc49a87f9111e1fcc70c8a870dfa1d8c27f86890d161edc2fb87a508a60cfc18681270091114e246848f083a114a70cc72d0e5e016a70bc5f91c2b0e843d34e13856e0ad419e4e1187c2383e32087bc9c1b03641d0830c9c170f7c57e4e09831a0c32703ccf50ede0d023ffc05b11b61ffa702c51b0ae1371e3be838a91ef178c54148c586be2ef43808e01151e0b7c208841707260e9c51982df0ec21cd41718a8106be29bc3d08e0511ee2534238892d0dee231442b823b0666371a702c7610e6a381247bc8f7125a2534702ccdf150a380e34e8768918b231447b8db89c031c041af8dff8f021e6a6fec1c3082d37ee171810b068e0d0456a85769bf32f1c4614df78e0236fa6fac4250de137ce0f384149be31ab454347d98fb2003a6e2c7851b8937be39a87cd0fa21e143178a8102161e44493894910be23041a086ef0aed30be6178388912324944484ded850a)) (q (ReplayFast.packedGroup 6 0x3c763578a3c81ab230456c8ecf1e16169c2a2844d088e1fdc06a87d89e37112c2454f198d5a2d0278bc8c115b23b3c78b8f0b0b4d3c5e06d80d11e2b1fdc22287d89e271acc35887d89e2318ec7734f0f8d7e3c3639b8aac9e17145c28c87d89e13144c54e4f079422266c63e8a6c9e0b3c14534442388462322782c993141231f2781c78f12522e142d3854b1d9611343fb47af8f5e17541c9815506e13c0628c80d70b4d111628b84450a893bfe60288709caf0cfc7098e5702213bf621f86e49df721b43414ef981ae152277bc6af152d3bd606e8d849de725fc4b38ef186c231363c18c4c9ddf1aac3724eed9ce239443424eeb8a2e1aec4444ee98d8e09f438d4ee78a2615ca772c51311113b8e172839701be0c32770c01b002e011276fc4bd0e213b761df87aa97ef0ac45fb4edb92f627c463e8a5c9db313cc6644ed78c6a27325ecc73517b13b5635b86b915b53b4e2f38e4a9d3f151c2ee8e9e9da310fc2a44ecf8bea17c43ed4ecd861e15063b585410da92c7e58f830e971f03745c78c9e9d97145c28c8afa9d9317c47554ec78a2a3a2a58dc5150bbe2c6a762cea70ebd3b0e29187dc9d831ccc02d890c9d7f16443c187989a7723ac02a86d51a760c3a75ec78f124e2de475dc73715c13ae635d8eb78a42232275ac4ff0d053ace27f87649d63164c2ae4eaf8e6e362e6c5878c9d5b1784755c5030d053aa621f86de9d4f322c2874ea59cb21e2a751c6fb0f313a86291852102b62b6a74fcbff061939a6289894d12a2218c62a8e6911112c165828926892721c4468849306dd3a764598e9b8e1216e274cc3d91c793a5e5ad87b89d2b03742ef85469d27085c3704e918df61b82747c3610f413a361ec833e9d171ad439b88c912961ee2744c8af12a22732743c4ff0e6a1d7a742c50f0ed13a0e37485709d031e3c72cce59124d39fe4bf8e7e9cf70f741ed8afc93f3260c4fc8e7a98c331844934e7f93ea2f5c52f4e7d930627e45538e7b97ae298273cc94d05d6222273bc15d15e139862cf8e609ceb20543fd4e7389921fda738c09b01321a22737c2e3119139b65558a950c622a82735c9f90036005c00c88da9cd323942b884270d051a3644389270d19396e228800f1125109e21385470a8a035c24084bf1cb5399e35688869ccb0bac4644e6385ca2322730c3610f39397e35688889cbb1e043e74e5b88a2223435c8afa9cb32de44e64e57903a201a72ac8c91295394e59e843d09aa1ea2728c1d90fc620d2727c94b139939362f88e4b889a1512722ce450f1d392654a8e478f16391672089289c8728dc3188a349c831ab44644e3f9c7e390454f86451525390631a863b152138fe5598a9d0c622aa271ec2eb067938ee13c871c9c732abc2f18aa49c6f241c391891c9c6b03dc1dd83269c67042c2bb4e31839205da717cab30bc62aa2716c1c303d938ae55b8e298e462af2713c2870e35389627987189c47019c0318629195d388602380430b1136960e6811e99ab1ad466a4b29955a178c55149d9939a29124eac1c902e927465608723157527361ec87bc9393023433d49c5806600c419446778d8e0bdc3bf46738cee023c33949c18116021c33d49bd8a561b143bf49b9839a04824dac01100260bfa4d8caab0bc62a824d6c10b143d26a62f18a92934b158c0d0855c93430be4296877e933f0a7438d499791b6178c491496380d605d24adc03300620cb24abc56f068125262e28718927b12c421e493791e61ea2011c97f004524d64bd8934925b25cc4964925932e2492491c987124524864c98920923f266c48f491d931e247248cc9771231245e4b589169223259c48849079316241a473c96f11cd236e4c188da8127258c04948d392c6234a467c961119d01060178040806f256401b4883804a220a026c02f0099012604b80488097025c025404980720122025c0390095024e4ad80928037006c04940198032024a00bc0170125008e4de8022926b26e4011492d9362008a492c9d50045248e4e2802292432744011491f93b2008a48ec9cd004524664da8022922f26a40114911934a008a483c9c90045239e4d6802291b7270401148d39342008a467c99f004502260448022810f021c0114047808e008a022c045004501060208022806f00dc011488392ae008a045c08b0045010e021802280b7220c02d400f9106003a03fc8db00fd1f8646d87e08ffb24443fe47e392221f8a3efc9110fbd1f7649287dc908b2494422481d924a207240ac9251029233649b8906914724dc451484b926e212a421c9371085204e49b8812907b24d441e487f926a21fa424c9351091206649a8818911324b4444480b925a202a464c93d1b4910b649e842c901f24f440748b3927a233a437c93d10dd221e4a48886906f252441b480192922002442c94911992026442880890eb221443a483991ce20e205cc8e7017122c647388d2915f239c4644207922e081a3b8c9230ee1222e4908770911324743b8488792321dc241fc91f0ee114964588524907b22bc292483b91661492216c889085920e6445842c906f221c2164207907a081a407c839040d202e41d8206901320fc1034801906e081a05cc80f017101fe405807e8ffb202403f405b9002016a3fdc7fb00b51f8e3fe805a801f1f8c00747e18fc2003a3efc7df001d1f763ee800e95bb) (ReplayFast.packedGroup 6 0x41460098011002a25cc828892f164e1dec017803320a61bf416f898b04b608ec3568cd50de6247439a871b0582090a829c973207f00bc019903ea0a300540098011207a1e2c490504d8cc22cba4adc95b12e5412e3be80350062005400980110aca183430b88db0c6a261a4add04b209a266c82880150026004481e892112b60e4c17a896f077a24946358015002600443be8bc710de1e9c6db85dd02aa32bc2ea897b0bd2236a828c2f512de0054009801112b60e4c170877d12c200943178973077a24944e6894d129631545e3886f1ec21e9c6db85dd0306132465787f712f620a42f985e9130e236c7a786531dce25fa826c777209a4144337867101261d3c3e683eb12e541463bb9050a09b1ddc82690518f9e1f2c3a7874d01260fb44b9504d92fe412c4ad877700c600c40178011137241345768967029e052434a902308021f34827c74f0e9a024a576c0150026004481e892105c2042c1a58aeca09b18bc4bf80150026004481e892105c200c4017866d0386236c0a4851b122233d4085834b1a2d412e17a896f002a004c0088777006200bc1e983d913361f343e7874f0e9a1d1c3178093131e19c433681c3039a1ad44bf88db0292146c6608910a09316545fd48419d96210410f504789fe33c2822c6b10d662bea7dfc44b16820c3c3b58fbe917b22f42a550438f9a19c433783eb0125410639786b10d662bc281fc2df04c940f63bb801500260044380879b06be24b281dc88b115e32e267ec51301ba33f467a5027a04e1eaa81cc8c319e940de04883f2a06b0fa43e74c898ef63222819c44d2063111c578502f910e24e2816c1d30d0940ae27985d8a04f004c0089026a05318943d45027877a0eb417f5025802a004c008810b067e21944578cf51dce146c49a8cbf11b5408e0e181ee9f67163c7d9502186b6407e07a8326a03b15d480dcd7f0de94066239847515b5405e1e183c500dd312e3d587a90dc2068c6254e958a2a3a5280ac51301ba22f42a450138c7238ca808c33f16232c44430500f8eee0e2c1c882a107a140361af8a6ca0170e2c1508390a0130ab40ff8270a00f1db418550058976113a801c9fd0032005c4914aef84362bba800c6b305ce23227ffc03f0fb63fc27fecaeb110e0cfc19e86b702063fee08380c89ff30e642f48ff7861a2e342a34ff586a630da7f9c1c502353fc627281bb15b13fbe19f82b3068111a628e84690ae93fb606782e906192f962b0856303462f927f5c0190036010a7f4c1e902a53f9e3248c269fcb00c401a856698eb142c63a4fe38b1213dc6144fe18d7e1d52797c09b012e3cba7efc64515293f7628686a89fb714542dd4fd9817603e27ebc2dd0ec92cae06e8c9d16560c327eac1f9052209ca7e9c1fd04413a4e7498b449e5b21c44a68fd28fd700a401387eb16c63cb44b24fd386de1c1c3dd4fd18bba35624a2c87512893f3e2a48fcd9726222a7e5c1e90d453f263228a609f8f10bc22f4f139e262b62406c5290c061582328c80d0ca13c4e78988869f8b39543dd4fc38faa31547d54fc18d7a1f727dfcb8d0a9124de49b8fb69f7b027c05180c30d493eee22484869f6f321c35f8c889af73edc6bd4fb9806200d44bd86170acd3ede04f80a301fe1aa27dac6171f67149c2b04faf8c0e1ea2644c033006a1b924c1cc890022260c303852f1f5e17540f081749f6300fc01d85749f5f181c32986a29f5b016c4564fab88e23ea6378876b0ae13e9e2fc8fa5873a1e9a7b2c8e31b063aac3fb40a785d60cfc72b8519014e02bc7b285a69f4715747d0c4311f3f133422f4f9d9ed615927cdc6bb0e613d067a08d589f0b3e142434f998a2a15127cbc15506e93e5635d87dc9f2711a47c44f918b2615827c7c5290c1a158279bc3d715b108161028f3695af2b5c6ac4f8d95ae0c327c5c5270a5238fa2bfc74108de15fc6134f898a3a15c27c3c503090d352e6ac8d4b0d053e1662888989f071cbc3fb4f818b32372a7bfc5130ae13df631a89d89ef718d45304f7989e212d27b7cf6f0ba53d362f98f4c9eef2f246ac4f7583560cfa7b8c5e51ee13dce55e86af156d3dc60ac85ba9edf07242ec4f6d8d1213043424f6b832602f407c4f699ed21e3a704c2e51c112fde172830d06e20dbc06b81b517ed3da649888e51ce13d9e39a8f629c130e5c7044f6586ee0dc414982b11d9e2b62655c2e5072e32aa7b1c2670e353d861cd829506dd3d7e1ee83db15b13a361758e8c9ebb1ef41ed83dd0f4e1a0c77d839b09862bf27adc4cb0a1d3d664f080170036006448b4f57978e356247bc5f311ed3d561ec8f508b6724a4493886f16f20dc42d987bc9ea7149c2b14f518bc618d46ac8c490f7910ae271842b15b53d3e0d880af02c13d366518d589e9711c42464f49836e06b40994f47837618e456c48d78bfe1f8c46b4b4b96960c327a2c01912413d0e73a80e29e83250c47286849d5717dc7554f3f814e147c2b94f398fb63ce456c4f3d85ba1da279dc5910b3e287279cc63f1df621b42fb8e510d113cde38582729e6b00a4013800102613cce254850e9e631cf41394f2f891e27aa796c85b181204c2795c4590ab93ca641781609e4f002400685249e4b06b4342470f8e1e09ca586c51916193c8e593883e97e319345f84f218c9a31646134f1f8e5a2bc277dc63f1df53c564608f1515b1)))) (q (q (q (ReplayFast.packedGroup 6 0xc40178e610f5a15340a7840502953986018802f08020ff40a44b4d8026004400a9069122e0b8c644897f0c5e018c03387810f9a0f4c1f583ed012619ac330902512ce3984839862508021eb24dac013002200546949081191225fc3178b4d136a2442644c785208526d6412810b006a00c400a8013002233d477389b4969b004c008801520d2245c840862f1a5200d40188c8907a61f343c2897f0f2224a44938c51211e419404982ab169a42424dac51b1369263e4c788daa1233144171896112b200942b98571021e043480c86b9119141960098011002a18bc832908aa11f18bc00a8013002219ac846c8db0a36422e64d89189913004c008801520d2245c171895b21161dfc3e686ab07d60fb4049866f0cd63222845c62f12c22564017802500661e144bf8791124e2bac628833d067e08ec11f823d021e043480c857106ba096c832851d05a6024c26c80c8a10334a4018802f002a004c00880332102245c17187d107a60fac1f68b351a6e24844bf8121138a090c3c8892715d60cfc085896706ba096c2038148a0e3145483850898eea1f2a843c67f1946420a792c63d1e4942160878572a107261c00a801300223d346ac89350bba265c2948caea103256c018803306520cac1fe87d09a5334a483fc96b20f7256c018803320db0d44194504f8fc621ec1d14d29802a004c008904f07da41b401187851a5141d623d858ca0db413c836907b20e941f633685d2a0eb41d439a80150026004449083490f22249c628892f164e261c4b0802512ee3eac23886390aea1bc437b86b715b941ee827906d002a004c008907512420d241f687350cc61f3c3ba8791124e314483d89351b1e16744888d6b12ed41ee1a48791125e2c9c6e9892718a22bac49881e10ad20b8c0d3896112b200540098025002241ec488811d021603740e88fef0aea055405c9018a0f700c4017897708e215d483cc10106ba052283bc6630f9d41d61f68015002600443c087cf0c5e19c40e681c312fe41cc4888cf5118e2c9c3c087351742262c35686f108e225da839c031005e0d840a4507181ba3fe2833c95b006200cc833506d8e6a413c0d3906d20ca41be1f687cea0db1dac4b080150026009400887810f0a24844bf89c50a3e14743c7892f164e1bc437984750191419600a8013002219b43389064a0d7221c493506992b600c401983bd065527164ad8345069227144b5506786aa0ca2832c8db0a3625fa831c3a70711383e1ee8e0ea0c3005400980110bba181c46d85150a8d130625f84c11a05417e0c7818b19d9417628a8c96a0b7086c785505987c22b6282bc6570f9d415656c905187be384c3dd504b92c2009439a87bb0f720f7c7ff8c1aa07b0a1438d4f03802a004c00885dd0be632bc49a4b4d8a36144c4dac8db126a263e306856492b725cc4ad8345002a004c008903d12421ddc1708b4d133626d43a7874d0e8e024c4c786b507da1f3c338866d191325fc46d8aed8a36339a4dac777002a004c00887cb0f9a073c1e989b507d60d4c04989110cde2bb44bf4b4d92b60d1400a8013002240f449082e10efa1dec4b08959006a00940198b4d195e25ec64489250f1e24a44938b8500aa1b944c5835106ba245c488872f01ba38341879027043617ec7815027868a25844ac801500260094008835106ba245c488872f01ba1fdc187821b1d96221c36885489b0f150c1874c898f522d362ee8015002600444ad834505c2361c494892711d62e145e38b4d12f632244c59027124a1e9c366904b0da6152c184835112d5412e008801500261dac5a089188d9b2e1446486cd0a89361e00a8013002240f43c78920969b00540098011169a409c4924b4d96862de43be8d8f0bba00540098011207a24844ad83450ef600d401987a30f1e24a44988c05178e302447287a705361b944c587230e5a247482590510f72361c317877b006a00cc372898b0efa363c00a80130022256c1a2877712c200944c38b4d0c761d2401185930d5a1bcc23d89110de20acc2c68fff0202061c0c5812ea0a322145bc877d1b1e17743bd896112b2009439a87b7056e1c642489051130e1a1477d8d83035a2bf2828c5dd002a004c008858f0c0625fc46d851b0b71412e3be8d8f002a004c00887bd0f761cd45a68d878b1e180c4bf8bd18c8a236a5a6c77b0e321df44ad80671c4612bc287876504ae1d7a4adc0150026004481e89210efa1dec01a80310066256c48b9051126a15942ee8b4d133624b45e889250f1624a44938bc716f21e9c6ac839311ce1b944c58723123a31cc1e983811b0e1eea5e8c013002a00448288935169a266c496903d124200d4018877d0aca17748258617130e1e2c493893116f223943de868507a62f425a6c95b169a26d44b94b4d8062004400a8013207a24844ad89170eee0b8401787cd0f9e1d3c3a687470126263c35a81c30ce219b40e6897f11b6052428d8911110e0d345a649b587d226d2828c973204e41443bd803500661b944c589730026004400a895b122e40f44908925069200540098011207a2484170896112b200bc01280330f2224a44978055164e0c2c186821b043a035c06f82df04b625dc11d86ad0dea11ac78f5051a0a2266c4b98013002200544ad89170eee0e4c3d589250732239c1f48d930f9a1f3c209874d0386024a829c1e9082d) (ReplayFast.packedGroup 6 0x11c46da87b70de11f8600a801300221f844b78910930725844ac80250bf603747df844b0fee086c765854892df0b8c1a485dd1fca25ec49bc7a5165520161f08107067d1f861ae88048f5b1e3c249ccc70ae90ab6053806306ce01944cd80150026004416f891909260ab44c5449386920b8c4b080250f1a24a4497892711d62f1c02a8c65164e2de457587a70e5e0e8439687230fee1f6c825876509fe1ab44648493061e086c369848712c22564012846f08d62bec059833f1fde4162249c6ad10922bac1718959004a02b418486d508862bec11e8801067a0abc13a42ad806a00cc21540a780c60054009801117b62492049c5290ac9019e31a87bd0b760f4c0aa838a80c701944b7809300c6019c4b3899b002a004c0088921124a41a448b8349055a029c4c38bad03d2004c008801520d2245c1a483d905d600c40179079067d029e1ec896112b200943c78929124e21bc5bc8aeb1826383c3dd8c01014d0ab60098011002a41a448b834913360f641758031005e24d4156898706ba2eb419f8101029e164c3c78c6112fd0ab60088015002624d42ce8fb880cf00540098011124224944cd83d905d60d2c156893500ce261c7dc86170b1e32bc4bf85110a52042c46d833f0c8a21944578cf4855b266c0088013002a2494490834b20d2245c1ec82eb006a00cc06e8bad067a0ab44c5842b8dfa1b9a156cb9512c2256401281f7043a1e444bb892908962e1402a85490a963b8c7658e7280cf266c33f803500620054009801120d2245c64e892716f2273431a8f8b131d018e0088013002a024c492896f00ca266c83489170926261c1568063068e1f840118067126a16442938d8e80cf0d1c31a83d905d625844ac80250bbe145464f8b8f116a2de45758885110e1f0419f85b903fa384c08381030855018e032899b0022004c00a8093124a124c15685af00c6019c4b387ad0b3e40a2156c06513360044009801501262494249898720d2245c4b782eb11b632fc4bd82ad068e259c77987ad0c76144c4bb8471130632f45d08d28855b0044009801501262494032899b0926261c46d8cbf12f641a448b896f07b20bac49b82ad01ba259c77983610c76144c4bb89830f36304c37f894d1cbe262a4c1c03500661dcc3ca86e3131611c44aec6ad197924de0098011002a024c49280651336124c4c387ad12221f8461680228fc325bc1ec82eb0c7640923d6c031005e00441b08ef102a6053c0ef8120855b261c0098011002a41a448b82eb13360ab44b38ef30a261eb44308b8500aa3a7a3d6c99b06c20f64175802f00660cfc19e8101047641cc3d5840d04b50ab60098011002a41a448b82eb1a16004c008801511b60f64175895b10a62de45758b65067e0cf4083810b0206008c3c1852f0efe1aac44387ed0a2e25844ac802506e20dbc0ff82ad1e161f7c3f08ad9105e214431f8f4f0f82015c79844938026004400a9069122e25bc1ec82eb09262fdc4c187ad0b2a168468b897f1222236c08580dd12ba0cfc1c98b108f5b004c008801520d2245c5fb84931912244406e89371116221c5c98853061a0e4c83087ac926f004c00880150d6a247449b8d298d5a262a68bc96f07b20bac00a8013002216542d0897f122219148124c8986c220124c1cbf7002a004c00885130a2a008c46d85950ca6260a5fbc0150026004449a859b1f71024e4b7809300ca41fc33f899b002a004c0088493191224841cc83d905d625844ac80250f1e24a44938bc700aa21bc5bc8d591ec21eec4e68c010b6638242648bf711ad3226249839913360f641758015002600444e285950b3616844bf897b1222042c06e9010938b0d7c38087a0900b00c40178fe8892700c40178345068e0d244b389930b423fa2049c065133625bc1ec82eb12c2256400a80130022261c04989171ea20e6446d84051ab2323449f893910ae1f9c5bc8b651c22304c600837106de0ac456c882b0926264c40283471de52016186833f02fe3d3a249c9c5210d101600a8013002217cc78185291269024e032899b12de0f64175895b12c22564018801500260094008803320ce0ca41958921068a0e4c3c78929124e2f1c4378b7915d61e9c7d38f6106de3844600833d0bee1fdc15688c080cb256c0328031002a004c00880331a5242042028925100a0f4c1f483eb07da0a24049849312d60ca41fe832a8927004400a80130cd6236c337897f0a3619844cb84f312de18bc1cc84930e3a2472249c2eb12c225640128493169b1ad444449b986923d324dac41f093520160088013002a10144928d292102201449089c50c5e256c01a80310f9a1dd43c2897f0f2224a44938931178e314447289b5130e3c0c83d8683122e0b8c84188e7137219b4335809305562d3428987a7126a0e4c2b285c707152d360098011002a1e144bf89c50f22249c83d8917125218bc84849b98022004c00a8925130e3c0c5c28959004a236c711851b12f6232436684270ae126d631780150026004432b908c8a9b219c1a0453983a63d02202cd29080a27144c98805210200446948c89137210144e28993002600548348917068e259c8398345005e00cc1f58243080e096a202cd29210232244bf8011137218bc00a801320d2245c1718b4d124226d428887750f9a0f4c1f583ed012619ac29c84051222042c68b8cf4880b)) (q (ReplayFast.packedGroup 6 0x17a467c8a090ef61e3c2d38929019a03745e389e112de0e4c830c23506552bbe45d8cf91412020c04080851402324c36386c511a61e2c0528929170a01548588345213e3d6485989f10e5a2bbc4fa903113ba03744b38e6b216e27941728399061940c63bc8773022a41d2577ccf914121e2c4948b8500aa1cbc81880df0a26267404a895f20c22bbc85a506181be23ac355899d012a257c83086d4a063144c4ce809512be363c67685490bfa17ec81850b3810a020c040909f1eb2324c36390b319f228243c589290d8a234c45d87790aca02f405d8c8f1cd642f485d89f4a17b1b143bc877320e942ee355851b1cdd42ce0309096a13f33e45048c930f1624a45c286c50d8e234c3bc80612166427c85cc6c50d8e234c50090b113e233e4504878b12522e148598bc711761e8c3bd80830102017c02e808506a242d410b832b07260f3485b896f1cd542de3bc8b22a16b33e4504878b125223ac35590b4a163280467c8a090f1624a45c288eb0d8a1b1c469877b0ef21aac85890b30652085c36a843f0aca27c485acb4113d942ce45d87790106020404280cd017a03bc2ea89f112ce39aa858c6c700be08e4050809d01063296121825a917722ec65250af8146028403090970dae1d8a856ccf90f162822852c0e90b5522ee8528cf91412028c050809f0eca1f243c58929178e22ec3d350a593da18bc8528cf9141227d43c5892718a224bc59380a3014233c47d550ab830a3eb67d68504a15322ac28250a78106020404285f30bd227f432b8e6aa14b020c04080850cce197473585e313f9428e593894f19bd42862898ca6a13f425c2b2509d8866118a84dc1730bb1355e05180a10e46355a84cc0cd0269425e219845ea12b16546bd5093989e1ea2848c2eb1e453ef64fa865d1f79423e46488611639054628d8e55172903162b48151068a027c04e80830102021428985f30b4e03340a58101024215cc4cd80c5018218bc2ea8e6a82a3027c04e808102a2054c05d8120a11b141434450878ba639aa841c63b133a02544af878b124e24c46028b7911ca360c66f8caf18261cbc39687431e4a2bf2840c0f50ac141fe36a876d061d34e6050809f1a71255e3b789569f3f2b4c7cf507b85ea0c9483cc3af076201ba839c5e30c6a16f2834c7d320cf1dcc38d50658eee0e2c1c881a3054201ba7d4cb4318a23ea2830c299060e016c3fb88c9121a1b3c0fe87310d762bea821c5272085412e36186e4a09314dc334816f0ba9410e2c8855c9d871484761503f85ea407a574c6350f1624a4493893119a235cc4598b7911ca11342258fdb0f7a3bec34181b3056e2ba2815c7a91b5e40a61da87aaa04f145467350259d561a0c3428501030e2bf280bc67120dd40563c19048a0230b7c3b4490390ea240a7f5c05b121a1cc27f4c6cf200d3f96294902b191d3efe4ee80190036005c488495d85c625727dcc5f50d093e260cf80f8817f0ca405f8da8883b10747c440118022405a7a9c0111fd5312e0088c4a97cb00445f24ee180223b8260fc011183d02260088088938300444e040878022021a021c0110085022e008808a808b00440224e2180223882023c011008d188600886209b5f00446d74da9802236a25ebc01117ad0f0600883c098fb004463e4b0380222c0a037c01100dd3416051809f1a093d460d1819707193d0632287b89e6313342594f03832a05d2779c29f05113bbe2258d729d3f066420a4db186920b8c6d8878c9b230d446c84e7588962462643c011190d39ce31d868295df11342238aee9cc307ac352483996ba11cc24f88389c4715d427285729b1f086c173830e9a53042c0974d1798ae152268ac7010f312b5e56b8b449a1711c428d86310ae1191e08486471dcd331632587bc81b30e8406c8312995f19346134c8983c2105a5fbc51b17ed318639b87ba985b110c35886d497ef19142b94bd18fe601225cac6450f79266e28d86310ae5265e2f98d029327144c2ba498f8ba6262e27d8718930f1d4433587d2835f06b40d787bc93070bbc28c88c892ff136c28344dd8d161374282497b88822bc24bbc3b3065525ce223854492df17a43d3496b9cea03824b3c5150bd2151a008c01112e525862c98f5292b7300472b4959908a088249bc4e50de11f86142872089070b2c1fc446d850a0fbc1c844058c9a11b42b842ad924e31444978c6508e2326c243862f09fe1a7a053c4470fb901963de8c010ca1018e06e8513202a0c34429885b18a2302424140338a2a32843228d14806304c46628340802300444c9835f0e0240fa008c06312b600c4019801112d60e9c19540359e162b62017c5dd0f4d009639e88c0802b0f8419f81b90f79004e054815e802300540098011014e0ab40128987080a265a012c2ad0bba01944cd80a70692005400980110fc21e3c4938c51004a163c2ce897f122232bc288852917a233d2012c0651336029c15687e1004a262c1a4878f12520b8c00a8013002225ec0178937122100be01a80330b2e25fc2898eef119100961a4878f124e2bac5bc892f18ca24a402a8b8511d625dc171896112b200c401780250e5e25bc4bd85fb0bfa112c81387db13061fd44b3804903d2165c247814912fe21b40808db31fde2b624b7c97706921e3c4938aeb125e2c9c1718015002600442c7859d12fe2444085833f0d5a) (ReplayFast.packedGroup 6 0x27c43c5892716f2020404180851aae283403085e31cd614a42ee88b3018a1c6438d805f1a0a1ef44e683d315c62792030c9e91aae283467490ac80bb33e45048c690146355c506806100ba14ec31689e9013e35ec1d389f511b9017e0aa80a313fa020c0408085092241cc02f8e6a93eb028c4fe8083010202141e987bb18261ef439a89f50c5e18d4735852f0baa0e1406287230e3628126bdcd57141a028c4fe8cf91412279470785f313d21ed4050809f0106020457089cd07f618fc6bd8345081e37161c98d919aca1e9a6bdc3d905d6028c4fe8cf91412267404a895f0f1e24a44938bc710de2bac7d38f611c261cb457e4d5793d20ef4627c6cb189e1ec2690c2e31b89347e00f80f89a27353c3dd4d05814627f40418081010a18bc31a8e6b00be175256ac4c909861a2a02fc4b100bd284635686f293db085c19248d38f2a157202fc08100ba017c00e828702e9017e041805f11a605cc14447f1886a11ea2abc63b163a2b54719413f8a36191464d40c3803a05d2051c13f018627c405180a1013e35ec352859b0c5e28242ab8657142219e63f8878a8aaf030c4f88d7b0b1e27d42cd8a090b3a2774051809f027e1a94317808301020214735851b1a4104fe06189f10c0604fa061c6790aae028c04f808301020214289851513ea030c73585970ca61a8233cc6790bba27b2577c7bd036e15ca4f6c9e90aae35ec2d08a0913da1e2c4938c510b2e27d429d80a316ae18bc64d46798cf228442ab8d7b0b4228244f48aef141a1e2c674c0a30142027c4948927178e2de43d383930eca105439a8cc387a61eea64cc5131ae5324e2fe87a6992317ec224854497b3032437a48f39aea16e233cc0a301421d942ab8d7b13da3ef423885a11412144c051809f013a1cd433c8c990de218bc47a88fb164e1a945c288af125e17742ba87910a8e04041a280cd0291155e4ee8c930aae344c50445578aae28446bd8bd90a2627745778a0d0146027c0418081010a23cc3528d0513da18bc8538e6b2072144c0628b85178e151c2a2896f087e112c224844107260a6c5008cc30dbe1e5c64884710d720b8465e4c938146027c674862f19261a92679c6cd08a133a64938c5117b2144c68f45578146028404f8c930d4a18bc6798bd90146027c64986a50c5e144c4a68c550aad324e29d8d7b17b215a447985a898af14d43bf4c3181ba0c4a5f8cc5116f22fc2591c53716452f664fa8bd9212a2822615c94d10c63aa42a24bd99f7a284406180a30142027c3c5892716f21a945ec8764983b03ec1954b2d8962174a577c7a90c0e04fa4f0c34d16560374618496b83aa1a1245dc43708f51b663c58b2d0da903fe238851b1971031667c8a090d56028c050878b125e2c9c4f680c519d2030a062c0c50f522832062ccf91412359445d86c30d82234c06280ff027e1de403080850d7e12d42ed80bd1ac227942ee877b014602843d38d590726278419586d90ed122ee06280c3117627c42898cf9141217746158a009177031409f860313fa33e450480c30ad203fc2ee877b0ef2021403088bb14021afc36086c3096a234c2ed8d61017a27943c58929125e2f1c59387a71ab242bc1c989e113d2158c19383530b5522ee67c8a09018a030c2ee90830f5b355c508417d82e60e3a062c96b117603144f887790aba10cc67c8a090ee6021423d8b490f1627d44978b27215d031606280cd117633e4504877901060204042806102fa1afc36084b50ba639ac4b38c570f1505f645d809f014625ac35089fd0be603140668cf9141228040be8547170a24a43c9834521622d3a0bec0c5117614ec50087790106020404285151cd61c8c2ea8a052172378a062c96b19f228243bd87790ac203144ee817d068a0d344f08329046a280485c8b4e82fb03144ee88bb013e028c4b586a113fa1de42b089f10be633e4504808301020214030817d13ea144c3c78929170a151457787ad0d7e427c25a90868f5b1eb44f84aef8d821eb660e8a0082fb33e45048b990ee622ec4b587790b0610dc2c380c513ba027c05186a113fa15844f885f3010602040428b850f5a234c06085d51cd6145484f8c9f14021c8c4f090b91409031645d809f12d61de42b089f10ee602740a9814b068a0404062817d13ea160c21b88d30f5b1b0c3638c9282fb33e4504851302fa1eb2062c8bb013e028c4b586a113fa33e4504811513ea2094062496b917633e4504877901060204042806115de1afc36086c3096a234c2e98e6b206227d485989dd12d627c407485651b2242bc85bcb730f1d25ae28d86c10d86234c05286bf140a33e4504809512be17a46c8878f0b4e24a45c28bc71236340c4b784c720be0c14395896aa16b20540704d91814202740418243069227a46c889e0a16740c457786c10d86234c67c8a090ef6048c8598345069a278411a832901de16a2859c081010602143bc88bb00c22bbc35f86c1096a174c735903113ea146c67c8a090d86234c502878f213e24a449789f112362c9c857856501de0b8c7ac50af8d5627b423886f10e6a42ba818c081010602143bc88bb00c22bbc35f86c1096a174c7358cf914121b0c469805f05161dec3b9903113ba42cc3c7909f125227c45e3858f13fa11ec2f1858d0f4e02ec06083930aca0e3c36d89e5065635647ac50b399f20d2c504509f8a2a))) (q (q (ReplayFast.packedGroup 6 0x376e2938dda8d53149c3548ddb87d2297a354c3930a4e017c54a89f1223a24bc5938929178e14b429580230a522a443be87750ef2376c1db81a3032a066c54d83910f4e082c2f186e50dc22a4c2a787cd0eae1aa26edc02300de44b411682a1152e08541c8823b1c621ad46ed86f293e3149c296852b004614a43be877900d601b460f8217041608bc89789f1146944c6034827b225f0e241c783f102ed44b6143871b11de1d44259512b87560ea4037512785c6246a2a8c7790dca116c2a887b1224b0edc1da806ea2431de460f405f8a4e449c54e85291522448488e892716f224bc5938929178e1df43bc8e7f1536017c1c9838907a61eec39a912480bf27cc4dd897d0e461e9c54b872f0e5a17bc38d87f70e6a1eec3dc81bb0c92017a73fc5271cfd449e2939127153644a63d487ab076a1882893d1210a4e4014892c7790e461c6c54b51218a4e14b42958023050e2a5c89091238e462a6a890c5270a5a14ac011827b0c421ea288fc723152d44763c7903f8a4e0d2451a83450696297c50e83a7207d446e2388cbca2331d243a58016a0cb2abc2ef8aa480bb0174832507b80ba41ea815c05d2055004602e80109f6f01747db4c4b80ba312a5f2c05d17c9307e02e8c1e8033017400c401780ba005a00dc05d0035188602e86209b5f01746d74bd780ba2f5a643c05d190d0f0602e83c096070174581404d80ba013259bc05d166d01be02e806ea22f0a6c82751158a26339a889c5170a320322888c21d05360c2a887c05d0c1e182c037510d854e08e2885c6c10d8624827a2c05d00363d12692c05d0cd619b4692507980ba41e2884c2a703460f32883c78b126223944938b7912522f1c31d85130be6337c70b8685192e3bec3de81af056e2fd2882c4a50ba5440e05d811a904f073c4134f859f0a15d2880c45f0ac943fe02e86150c3201ba87ec7d7142143ee30585d8a1f31c7c38c82c5051143de02e8019002e006c47350f18e3243c438e50f58ee61f1438c50f38e8e1c6438e87cd21e31b1c877c2c3051143b602e861100221eaa875c1a1064d31f602e8c7ca1d32534471863b19be17cc7088caf0e861a0c6c187a715b2130414d87da8f3b1e043ce4d7f9afe15da873c021095a0a2a872c05d095201bc30481650ba9438e17e82fb122d2ba62ef851515d1424e0e29092a1c306640f550df8896121a86ec16b071d436e13f871aa1b31cdc51e50d7847a087a86ac1e90d4d004e2df85b9036a004a869c0ed0195434613382a8a19f0b443b250cd84762842865c6af19cd43261f683eb1eb13eb628982eb20d5046608c80869ce7072c065444d8be618ec6918513129a252c4a8886318aa2f1c4728d0319da15c43d38e73089a062c23a872f1f59431e3af90c589d63d6a861c94b15c143061ec82eb068542fe0898086a17b07847ac50bb8d2e1d9205ac0b502bd42e62898515146a199c51b50b39192252c3e04203840609ca858c723147942be1758a2ca15b133c25a50a783960fca84fc5db0ba6065c0ba509580d218b2849c0c102e93d4e02e80171ea5421e47b8a850bd22a7a579c51704362bca841c4d50c5935a62238d68a0e7067c1e850718a2632f43b8847508e6219c6b4505585861c6a81cc66f0ea21f2a818c7530f992c465888b1ca033017400c801b002e2492809c2c91aaf01746ab50058e461d1c54b44278ed6109a7f9c5151fe52cae1a68b2a99fb0b8c67e462780ba064c03746238c4601ac3134ff9807e40627f9c2e51ff13fc6172907099fb0d1c67e4bf581322fd27dec4fb1c49338635a8ce09f6b00fc7f848ef8d8e23ba788c58f1f693bce20f90049dc31e048064205852a08123f8c4f10fe137a61058ef29bc703047f94d7b80ba006400b801b1259357e07480ca96c301745b04d5780323b8269cc5f3179934165468ac71e222a6a67cc2eb068133a6175891a995317cc7548d0298ff03342a54c4f85f61dfa60bc7850a4e1dfa5b7c7a70d0a0a6c5a7c1af2049283631a85e30d0528065c28d0280bb017463f8a0094130d241864a05842e36c24feccc90ba527d660b85a493e30e4c6d849e98df62d624f2c0dd068e0c324eec0f5133b0d5c194495f86a20c922a6c2e30a9a23f23d6c44b042e03162a58083819a0cb202ec08300b9028e2978b6e80bb283402e87ac812b11d480940858e8e0fa43e640838d96424a040c2e3068101861d687b080bf0284460405d99f2282403090ad12520214041808100ba3d6417286ad1192028c4fe892716f2031402f89dd00aa0d346558e0f15d621bc4ce809507b22734570833f1c7a18d4709873719522b64210882b10961b647a78fd506ed031605189fd0c7e2732030c0a313fa42b44938b7913ca018404ec63f184d018667c8a09010a020c040805d1eb2028c4fe805f13ba42b44948bc700c228343978e17124e2bac5bc809512be1cb43ed809c81431d0c04fc7bb0566284204ec34d133a0254171880520a901864f483ad189d017e4f4835d19f228240428083010201747ac834913d20b8c856892715d624a402a80a1013e027402f821704b608ec19e834107a604042078de90291017e17180a1013e02746d8830f072603342078d5f0291017667c8a0918d6355c5068b4f13d233e4504878b124e2de402e87350f762b841e989e506a234e202ec0a313fa33e450489e900ba) (ReplayFast.packedGroup 6 0xdec3d883d3236246bc31784f311de46fe8d29191236d100e2018764a37b0d4c80f51afa35614a401091af0ba546ee8d991b98e46299a8dbcabd156e1c8c56151a7a336469c8d986d9236b1cdc55e51b38e6e2ad28d8c021230a46be250845ea35b2b145638a8f232e2aca8d5c6fd2353008423051a78f76253409c8c050daa1e2c55b51a593a22b1a8c2c66b2309468e56291a18db22aea8cfc359064946765638a9b0c762ac28c7d18f1529466e35686b51569466654e8ab3132e2a3a8cbc5f31ae54656250845ca3272a6431d8aaea32331a43de518f8c762aaa8c6c5f31555462e192832b06ae03ea8c3c86112521e2c5138d21153146162e9917f8a5211827fec4d108b93b560b5819f071d16063da801700361dcc39a8737123a1c6c8bf827f00de443c2c04b939ffa221c1ef8ed4888b06840d185dd002e006c3bb8445230e239c3c78929178e3564496891710f30d4419344458036005c0d081a3230e1e3c0cb806b00ba111489f83e91af5111603487770346065c1c7828b00d601741e9892716f2005c00d87730f761ef439a862f0e3212cc222860912451116034817b00d6006c00b8037119e220c3ba836702d617542ee8b030c1e01740d081a3203224d41e991850c7e19048c3878f124e24c46028b7915d61eec5c9893f0f4e0a6c3a18ad910f21f6c1d1844505c62c348c4c0c90679461e3bb834506920c9c48b51858f7a25344a58951180a2f1c47291848b0305ac3c1877706ce14bc2ea862f0ca619a42c0857b002e400c7a2918907161ec48c39018a313005c020839320f2066c0cf8f590ac2052c171893516563efa8c3d13f002e233c441817b07a61ef44a6894b12a230145e388e5230a24d42b080f301ee3efc64e8f58a30b17cc3c787a70d060d242619116a30744fc00b901920063d144838883119e00dc3c58929125e249c5e38b2716f21e9c6008e1101424606396829b15f945fe3b9917aa2fb01bc8bdc4a90e31437683c90dca2f30b1c1fc41c5838a0304090517788e2144c243889f111545d6035806d079d45ce85b8a10965b14d45964f3787aa3cda8b8c23522df0d44196516d8ef216242c384f7117545ae32f865b227f006489f5169889623ac5c2872515e72d04586854b15e615124bbc2f512ed459e2948fe5199217628b2c565019a2d2a8b1c6fd0ebd458668185450a2a2a428afc171191d457613e871ea2b70bcc44351598ef60ca28abc05f22ab164c84051538b26258407a856109aa1884008915184620cb24b0c0f512c139de0ac8e76974f2e9c54b514f9052057a8a6c74f0f99452e22c91498d821b7a8a3c563134a03e28a2ca8d228337545434ff381ba29147f98a6aa27b44f48a051438d261d928a0c1cf09f60b2c89fc0170036247a89ec4fb039e0b2c00c513b908a1fea89cc4b121f144de00d80170032008a025c7f3009525fe245897f091d44d6037845b0ab944ce3918a78a263167487f8560a25f08dc37250e58cb24392608cc110d0d44b617c82f7123d44862898cbc9f771c7438c82130511009639f8024994f13047dd458b8e6e1ad465344938a26124c3c545858b0a162a88ec5e90b7d41de1dd83b900dd401680285d4a07f14a464790058ba605ac73fc4a900dd38c63c18591169135161a58a1693e31eac3d4861f00210dce1bb837305e20bcc1ce839b15e126a639b8d8119a9154e113832480bf26a44f8892715d62de449485270aa62a7402f8a4b0a22351417583d9067a1bac4644ddb92522f1c1cc82e50b6635626a2cae115392e9e3918a94959b17bc57e45538aa624fc60289f193521e322a9c55313530d14293852d0a56008c3be8349069628d450e80f51599154e2a985271cfe2a6c2948a9100be292c296852b00461dd428887790aa22a4c2f18b6d1ab20e4c51a89a907d60fb400c82eb0f1a1d3449490891166232431784f30b721c643848a9693531f3c3e684fb0e9e401400c8a95038608bc20a87590dc115463ba85510e9e1d3400c86a987da41da2a9c52714bd0a0e14180188aa31dd484487cd039e19841f580188a9f0d2451a43c58a9e0f0c1e291208a9f1df419585530f61017e2938529152227cc4dd897d0ef244744948927178e22cc5bc805f152a1aa454e85510726153c1e983790f7630043de8e7f0e6a192c54d87a7099217bc38d8a970e561cfc57e454fa23a24a4459892716f2149c02f8a950d521544296852b00461df43bc854f032a0e441058ba68a9f447449480551166249c5bc852700be2a543548551072614a45488bc7207e14b429580230efa26a41c88e7f02ee38c454d81bd0f4e17742f18a930a9e085c1178d451469153e3bc86e50a9e1a8a4d4c77913e115462938a9d0a5a14ac01185290efa1de42a889a9071227c6105827b183d26a61e989a9071e071c0bb45518a4e2a74296852b00461df4034855107a61ef43178f8b21fe26a41c781c7032227c400c83e514bd27c628586a493530a1c6308a968aa3149c2948a910a5a14ac011877d07120e2c14082870416065c0b18191152e00642a88a9b13522a4c6ed850b13e1376e3178d3493e31de4350854f0dc926a63be85110bc6019a354c52700be2a5488e8929116614b429580230a522a443be87750a2227c4354913100de376c1c4838b050205540cb81630f52006454d874d0fa618bc33089a90b75)) (q (ReplayFast.packedGroup 6 0x3ef61cc8a2e8b9b0e048ca8603248e17340e7924b1f79493683b8326a497173433281cf070213547e391950a52155492587830b123d4c16586032422491c8878fd707e9492e2e6862f248e0e048ca860d07a646fa6a8c2cb1aa117368ca92470a5217348d083fa8b9b0e048ca8529012233242e69240a493161484985daa48f0e048ca860d0c06490c33592110cd61f240e78d51248b406400d8019002e38da921d1950a520e04920801f08620f2a920c381247f135422f521ba36e482e3c5892923db2f1c8eec7a714d5468604781c71992176a8cac38109aa11927ded1dd0cf5258e3c58a8b1a062a622e6c01f07970f2c2ed4463951a2a6c64c8ac28797065c0e3817487030f4c8ca91a108c60f2c36b86dd20aa173422c91ed0702258c919808b1f79258e81f8c8f04fe0dec38d875905510e0629489630f921f1c38d83810efd258e294903f191e09fc1c1871b0f8a30f22e6c963039e118c8d083cb0dae41542e6919507a648b491a84fb00363ef637d90ee92c74684231922d12c517361e586d708c646847de87c90f8e48d438d85cd070230f289ed07906550f2e91f83cb08c6482c92091a1232a47b4919862f0a520f4c7d092350bb21cd427d913d070a006c38f891921de1aac3b987c1129a1f5461f921b226d48fe231920b23421f2491f524188c64684165923f9f4248d2905d20b07953ef68ca91a108c62c8c59683e912590f2e23191a1232a0f2c8f1909b12c63ef491a84fb0036118291ac7190e3a1de41c285d89f7b0b2c569808892c7174c2eb8779070a1c7a231c46312c647b48d086d720aa3ef41fd50ef802e48d27dec96323da468423186d720aa46548778fbd0f92195c38d9211051248e614e8764a1df41546478e1f02ea01a4877871b0e8e0fea4b1d1a108c61b5c82a91952472073c7de801b12c548e68d084630dae465459689629c3f14dc70f80169f3f071c04385370ba9258e916923908b9118e91f91952342118c8f683fb232a468423191ed247e14a4572801b24161f247cf896308bd48fe8d082cb1f3e38ea91ec34b144548ee84e8ab7147e1b544759186a13b1b6453244638796478c71d8463240a174c7de84fb213a258e03690f088c70f2c4b1801b0bb2118c3bc923980da43e271dc2cb1c7643c291ac91f0c5e48d291bc7d718c148d63de8c691241486659192190ba548ce00b84f3213714dc84d5231a0ee34f617c8d3ca45f16342c185991bc5468637e91a08b17144c2c5522d899a10c422e522ba0ee0caa913ca55147e0b941b84f359e6a2592911d1cb149633d450a51978a2214d429b8925126a248c8cb8920a41f483c3c64e558d6a3954630520f924e2de48e1cc6114cd46868ca91c30a5247b4907916702e60dec0b587b12432174c8d083e507d2487c911867b138213ec2768455244b3f5c037521f8cca487a8d0d1c30a52483c8ca916702e648642e9837b0f6205ac1c291ed07a610fc91283f90906024415e808908aa01bc15492270e024682914c7370f81468610b862f234246da913c653242948961f79207243d488e32a921f8036480290dc5911c41486666484310115483e3d4920f238647b490f83fb05960af490c9143243548861a48a42986b0b945b28c34a43f483c8e191ed07f6487604882cb057a485290dc5290ac247dc8b35219a38614a404889fca42f1cdc55f5215a4221d92907d1c3232a459c0e3920f0cd61f2432b92111aa2480a909c357064d4846268850ea41f470c905c52923d73e842e951c38f5246548e191eb0e02482c1e991c107962c8c2e98535241b38dc492520b8796478c9039202a3d70b2c15e91eaa4132b2453451eba3d61d928f8d1a50f7a2534602878d236d470e8ca91f10f520f2c8f183fb0796481c4b191c2a40f19ac2e992058a6a14dc04551c3a386480e00d8017240338dc80c49638036005c4b18462a3ff073c1fd51fd88e244828fdcf030f6147c61e5919523e647c42ec51f9842e096a8fbc0bd235547d661a88750ee147c604691f0a3e714d429b8088a3e31184232801f12c547ae2688464a3c313443b251a980d601b41e65195a32a46a48f6801923c247c436186dd23d547c68ca91a923da006415e82cb004247c2115c22b055147c63b284d108bd47868ca91a923da006437e91e0a3df143c3b251ed839e071c64751b183ce01ba8d0d19b23421ef48d8894ca3c347843639054a3c302348d48021003a459c0ba806b08bd46a68ca802123c246a436186dd23d600640b881cf0bae3324254845ca3d70bec1638281042947a61f783f10031479e6a2878ca3c346548f05055859641528f2c86f18694786010846108ba1b0c36e806b099a47848f1c1cf038e175a8f0c01d00322d840ba82c30bb21df410a51df811e477604883faa3b729443918a52a357064c0ba5195811e46ac048919507f5475e54e8cd914fd46568ca85290cd6174c25091d6a3b30b9461a51d78042471637e845ea32b00848ca91c49a2f345c3c551d58d6a1bca8e9c51315262a644dc8a34a3a31ad454451cf8a5e35c28e2d1ab0122023c8e283faa39b0f043d851cb9496144c52451c9958e26a455f51c78f162af28e2d1ab011e008400e91c302ea01ac22e518da31a2a1a8e1c66b0bad470631791bea3571bf438091aaa36304e43ea86d5235f2ad454a8a7708e233828d5d1ab1fca) (ReplayFast.packedGroup 6 0xbd436e845b20f641e40378345071209fc13d8921123a486431786571d5f3abc48f52ff8a5e4bfc2e953218656051c1924b7395862b1c54d8abf14fa1e2c35a8b72a633195c3e787750ba54c5e37e8460a62717cc544521fa43e2ae2923c0a115f93fd60b886590bad307617a83a71fea3072640c6570d3d1d763a3917c818f491c64093170a524c4c98c875d1f4201ac03684d5263e16443ca85d30bb23dbc4ea867b003a031c04887492641272604889c8a64b46cc9525323a4fa4a52990c2890e394c7e29492910ac1491e64093170b36203498992470a523e84948531d8a524a448b38cc92637023c8fb53198242320498b93130a521e043ae87cf1f4201ac87d87cd0cda19ac3a7926ea62f4c4c23053158be629aa989c6fb19014ade95b8a9aa0af1e0482b522ba46248ac17b89209e4b3c948125311a61629aa950c73525414c3e54d8a7d17fa2afa986cfd70fa213b4908530ba60e1e9a984c785239e370c27c847aa60f3ef4522530594ba326452f5303810e35ea980c51314b94bfe2bd877ea5fb1cd457052fb8c5e273297cc10b1d192dce39b8b73187d4bde2ce90808b174bdc3c58abd14f62a2c2c58a98a5ef24a44938b8516f21ee439b92f5957e2a5c556899715114bce48d8b9889ef13dc23d52f18a5e194c2e952ef95c22912976d07712bd4bae1c980cd06554b6e79a92da8183030402152e98eea3dba973ca57149e17cc52451ad9e1246b28c9d19315893c267848a8ea5cb1a5c20a52e38cb2323c94781bd25c31d5c35252df832236324c7c4af131d0b3e13c82cf0551262e257898aa5bb293c31d8a4aa5b7382446b52d9895e19542e952b994ba4ae453552d78baa17643358cc8a5ab0dd41b792d383660582968c04d06ca096a1b6c2eb06d94b3e1ba8371055e09ca966c16500dd4b2e52592b71ab14b2600b8169253e01ba959c65725664b1e3a387d0a58b2d8c4b452c38e8e458a462c19511890f561b8837507aa0f5c1378971135e2b6a960ca81193629ba74fc19f1d3d4afe034816901120a2295ec0dd1a2d4aee73889faa573298c4cb8a5ea56f2a4c2f98a80999f333c2e952b5882210541ae8dc0a567332491f866b0fa1320637e8c80a56344ec10f52af9a2e06346b9506ba0d61e2a956c10d1ff14aae54e8a8f1a3228aa954c0bb00854a9e38c82c50e3d4a965708a5097c72a6c5468a4117c628a2951c22504294a8652b8ae1158d4a7e3a982790e354a763e9923f0ba54a6e1188324a533194c5a45297864e094c195523f89ea33228bfc2a1065532068bf8c80a42b0e641ba51b19fae46c2141c6c705061c6a640d23f19014576363915c990332048e2806b00da1334230907d0bb24a447b789d5003a446438e82890ac2024416a914324294a3e0b2816f251e01ba94aca6d2527297c66f8a62a523174c7c785d8a51f3ba4043528d81de24b2944ca9b193629f293ac3751f7a29aa8f5c23d15f63d92857c2e3215d32068bf8c809f1f07248fb4c81a51249d48f58c811f42117c23085d900d6275405e8f8f018e15ec3c3528b96f234c2944cc81237e41f2943ca95223e2a6a942d1b725071e2c493928196f249fe3dc927d8e6e299a93cd1b723361e2c4978927180a31945bc8f2f0f7a1ee48d986d900560a6490b87231396294c54b8aad195e360c73d51bfa34a18bc93c91bea3e347c493cd27924f70f6452b527987b2476a93bc2eb07b236dc5708e8d002a3d84600839d1c2600ec57e507d9f42117c26a85d29903048483e87750a521f3c64087a9229a491293ac60d190149c616b8764a48b19ac3369244a4df005c0ba52478c06320291dd1a314d5471e6028723238d3bfe77f878aa43f2adc5438a95231a326283ecfa108be118403584d109aa43ec8c2907d02ea005c3a7921d85aa1d928d3cab914fa2b0c54d84711a8a36aa8d1d1b914c904863808120a32b0d54193475d8df6117a2e6c2c3057a0aa2090c6fd02410e0621984310a6a1c7c82a8ad3070a176c0e7924682970fbc335801a824349bc21984310b9a0e048ca910f24e649bc8ca8381221e18342aa855b0c1e180c219842f086214d4010801f0b9a0f4c21f91a102420b6c0a5875d23821e1c2ed83830efd1d7688783a907ca0f4c306919b243e176c1c282a9042e469c8d1437b869228ea0a5c381232a443c937843f0b9a10c421786030c1e156c2aa85352342048490e83f8824314d400f83d307de0fa48e79271003607bc090875d09da176c8cd838506f60aa410b82550462052c91d527384fe1c7a938c3ef07e2006c335874d09f949be1c0926d89aa47128d0c1cf23413bde77b8a94a4d7241c36c8920a4d3378c2c252678cce473c59b8d36a4cb2a6c5208d211451473e33391cea27b0bd489e5263870a176a930c1cb1ea5497e2229018a05340a4581525d8aaa320a8c3ca551ab228fa853c3d307e6429c8c381c1029609640a643cb8a6a0f2a92dc2a10f5549663bf867705f2021a1e5c01f09620f2a92bc60900dd495654685131535258e4318c0512c5494e86c8ae0a4a32a2c52a8abd153228fc2898d030d6a0b947e6524f927e24e46028b790f161eec562524b8342068c19552439496042c50a5241a0ee45c22e6c6fd0b992e6e5cd8d028b9b0e042e69243039e171471d924115a6491e27d801aa30f29ac5228fbd0f4e482c5e39187147d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46fa781c1c3018e18344c5926d08b2180c781866b248a4844938923a9e071164781498b8242031c2e3910f20160bd426a860d0aaa49b422c81c3085e18bc4c591cf265a09dc1c6912b2389262e09080c70b8e443c306926d08b2180c2ad860f0aaa070c2ee898b0cd64914908874f24e20b4413b9023059a0e3411d83930492092c8db81531e4b1e2c5e591a6931749b406386030c1a11640e1862f0bba10fc8e08963a34a2dcc8db8f251b21070e93684330042031c2e284d5087e2b4c57c898b254e1cd4989932d0036070c4b190f900d20a843d5862c92c719b431785dd04fe2c0c8d687b912c625320e1d26d018e171421992a71316006c336860d15f2443c14f829d054209fc996855b03862b4c39a862f0bba048420a933f065a0d147e1ca6d13b2362c4a68a7b1f862a6299fca6b261624fc49c8c0516f21e2c3dc8ac4a4db49b4063533d94ae29f454d8ab1151a11c431d82eb22414cee8c793398e462ab299bc59f21014cb6332866900354c4e32a865900354a2617a877ea50b11c493cd13314ed487e9898aaca3f70bd41d3835513ab0e2415c841086fb280c46b40c78e02031c21885350ba6031c2188535003e0df44ea85d91ede47ea8f8ca8b0a262a62781c43f234a18bc8e091b724f22dcc3c58f2512522f1c26487a6996f32dc50d49d593aa195c3359211018e14d42188f6f003610cc85892710dfa48ea4eac121018e0df429a84311ede10cc85885d9003e3c0c4ea81910dfa47c43179285234947c63178413068a47c48d250cf85ae10521bec7a906f919e633c8a7886fb031c29a84310bb205ac21990b106fa199c32b8f6f0cd6006c90893370c5e10fc867921f15862a6c546878b0a26249c6289288a43f487c71487232659433e3a78455219e01ba99bc45700de1d3c867533594be297468c8a16a66746cc6c58ab513520cbc8c8532d94f22c2c33cca89152e162e2898c9a8b031e942a5438784ee1604154437d818e10c429a85d91ede10cc85886fd02d60df417a862f0242162c00d82d5070e0e2483c91b7234a134433c437d86fa031c21885350bb23dbc21990b10dfa05ac31791a5236e162c00d921105aa19e28f0c7232319162e21f858b09da115416d806e89db13b427d876486fb031c21885351ede1bf431786550036031c2188433216214d42ec816b02420b541be8387071246dc8d291c50cf2134489551c5a34a46dc564927d1b150e1e13b82c523c201ba1bec2d506fa0e1c8d291c5055201bc2688679236d47161228253059a104439a91b71592362a858c5351ede263c953801aa0d31e046c94ddd952e33f45124461a16228ea108c71f070e1dfa063c7010242031c2309069266618bc6ee8211265a4714266909b0bb2248448b837f06921c7439a87471b16247a999c8ef0b9e084a6cac77b0b9e3652996d0690c5e11846ee80c7042204846e791c500d601b426684d121363dbc49089170112022c1a4878d124e2de4996877b07121c4c998c92d265f0b7c3b2532d8eba45f4698913e9b9f0bec6e7532b833e032a96bc5d906fe1c7a109c2fb0425461633682fd02e611b491950699bba174c26691c49c571d1c8344461a30a1bf496b862f1c5611845eb8a6d250629a2994cdb51d5f3e4c56e4e2b9bba031c96b8ed91ede18bc8c28eaf05f607d437e8121087e4cac1c482810032199432a91a516e64ca47154f25a3361e2c4978927126231945938b7911ca3cbc8d787b90db21c8c15b872f0f4a00ac4e58a9714f23c94556532ba38a134403686fd230a08440638ddd25ae3b642ec816b0c5e0f4416f91b70cf24692994c78b125e249c6028c65164e314479791af0e461cbc4e5898d152e29e45568db51f26326c7b280b315f54b5e37e8ddd20f9461675786fd1bba031c09092d702e23e848c280190e9e0a0412082d5059949c63a792709d5f37740638211243218bc76c909b1242245c48e83491d5e031c6ee86fd24323b6484d80890f5249122c5c62f0cca19542c591aca64f0b8c59553198ba61754266816b00dd4c5e17e877ea37709ec10a4ddd8a524c5a2c0c2450599084e14383908423031c09082f5262e084426a855b221e41e46ee913c84231c040638c23262e14a421f85810ab246ec7d0845f20fa426c2688211042549ae113899ca41b0bd41d391bc84270bd4109919b241a085c113926aa41b18bc194899d068a095c2d586670eca469439a8d8b236d084e17a88ef1242241c35686d9042e41b4496421182424c5c29480c70b0215648dd82f50b1e4bdc7d0909b20fa19543178f6f18464c643c3877f241a089c47780190422084c194906d234a0b541a28a69059a1cd46c5520d8c5e4cb28ddc6dd1383116c89e4581a64e4c5c294856101de03dc84080c71846048437e920d099a3dbc2e9862f23762484044808b12221e2c4938b792612270489f8e210b021ee2984c08b01122464984932b226d46ee06393170a52048461190810ac203dc07786fd241a13342e9862f009a3dbc26882f5044e4ca447791850cca13ec8d291bb064a095c3b251bb96e60e9c5348d452376362a906c2f520f201bc1c4827b04fe4832993d317018e04842948561264e03bc8408fa1009a41f47b792f10c5e1954994932d9242246448880232657042c6da532985ea089c00c828104820b541c4831f04b54c9e07780f70a52) (ReplayFast.packedGroup 6 0x14dc73a9196a7fb12bc38a91eea7f718bc86e84a911de1c7c9fc87790bb54fe60b9892ca1bb0bd486e806ea7e3425416d8b2d164609fc03686ad27e224b436382fb27ef3ba49518735219936663bc8d989b8b031c9d3862f0d5a4f9c6e2925700de2cb4591900502d61de4288852f0f1624a4497892711d62e145e38b2716f22da49d28d99119e249449a80230e5e1cb40508bf12729366614382131b321c6a6e2c6ad274e18bc13f82db15f24fc46e28b23125a1b1c11282fb1dd208549fac73504762b248b953f38d8e4d4c00c4dc584fe2be42ee8dc4a7e344ac9f581269b8b371453553ef8ef2172493953ed8092130c2474dc594ba37149f5c2a902fa085c1128c7112314f9e06393a727ca41e403793e727d3079c5d453a78a1a4e9a9f3d3e704a2095c83d53e5875e0b6c9f253e785ea4ecc83c93e500de495c0b58b2d071e0a1c1618f9f07f14f9613f823105511a1e0d68686a7c70b8c44453e19e8a05c48059368a7bf389c49081a98d8a06a29eed2630e394f6e297817305fa4d5c5ef83910cd20a1400b4e278d8e389a9ecc2fd26ad4f5e3a084750de14f569a4801aa7a723bc0b9892099874ecc6618a07139e264439a874315b21f6c0bd806f0c5a3ba45918920a07f443c81f53d1939a29429e7d35d00dd4f364e68a4ea797385c57e53c98bba443c3d3827f072630ba8d5cc8f165a4e0c049928f23554f1e83c82f507a64ec2855c5dd1606151c3428683051e42aa9e2c6850d0606bc46088a9098614129e1c0110f614f066138e7b0f794efe7d38e7aa77b22a428253bb949e0e7473d53b9a2560a1461753b7817a0caa82cc7db20b14ebe83b82f5275e2b8a9dac74b05ae0f9485d8414a76741e417a93b187164ebe1c4816b27514eb64668732a757031c9d3493d8d8a24f29d4c27f00dd4e9e254860509ad4e9601f803d0de94e8e356892911d61cb44938b79125e2c9c0508b69178e2e143db81bb14221bc401e84e527434e54328539f98fa29929cec6c705f6373c9a49353071e071c00c539b960640129ccc7431b71324e1d08c92a72f016c3ed88ad15b214140d78688a68f17cc6c18f5d268d4e563278ad90fb64e4e2fe905f0f4d15ae272856b084a11da9c8c72314154e3e0de938d832207aa9c5c72720114e268048710a11b22b484653878b1e15729c2c73714a54e0e0778092a7034e0415386bf045e004425490f8a70308dc58187b0a6ff0d2c509537d811e196421c537b93e626ec32853798d6e1bc2565c52915954dde11486e495a301545684f67980a0e647b35375869228c29b9c34914654d7629480f726b94dc60b485d4a6db1f94456936c95a32b445a24f6790e225341b78f670f754dbe1cc82e506dd4db6245848d097e141a76fc5290c064bda1b4c39b073a0da476f8e7aa6d714a42e3857b0ab94da68878c8ea6cf29f453785f314e948ce9198b22a6cb19ac597536394fa11c454d53618e9a1d92814d0290f514d7e58187a882fb0bf40be535da21e1592936c2f502e649b4591535b8a6a4d662ea85d302d61294037535782e62c8c805838b0bb6443c92b81a3099e18b27a2c0171e894d562898d6c9b330f4c39a8d98a6a71d2c81e4deda0aa37b29a8c3df1181495e3029256a69f165c86a534d8fe216329a5c01b1ea641d29a4c4af0e921c624c5c5dd221e1e9c342828f1315433e1f290cea68f445c3d35345873e1e9a5a7c7bd0f720adc2ee910f0f4e1a141478b4e96df1ef43dc82b72576272c4c68abf14f22a2455685f316dd4d0e2ae856501ea16aa9a0c74311814cfe805910ea6270a9c887530d8956006a84ac06d2129378636086c30112378294ac0230c76248a936c5db099e41e4924cbf9071e0b0c145521b9bc61632908c5971f95471636091c18d8624b284ec2a707a13f1e0b98ae29f871b04361804288cb14d400d81710bb504863a787d0818f031c26a812108c93c963c1858c88670f6453641c383862a5a125c69b0829070e55e8c99151104863808120829f1ab461f41218866031c2aa84d50dfa3f1c8e7860d0c06443c2ad860f0a52070c2ee81210f9e1ddc936801f004210c42ed814f02ea02340de81c5051a092c118906d06560e4c90d424ba3360b6c21f824b079246dc15482172139092e16d930d082a1cd41c9824a870f4ce4555424ba33646dc3c58929125e2f1c59387a7153630fc53e41c58e8e2b4a0a7c121038610cc06384d50dfa3f1c9368431237e443c16d8555239e1f3c29485db038a180c3b9860d0ab6177493981711f86006c3a78277070e0b341c9823b0492092c8db814f1e4946fe3a687d08867031c301860d221e183c2aa85290386135409084330dfa3f1c2c1877324da10c42ed924924e648ec7e1c2db22564ad24b1c04700861612219c0c70c1a1bf4301910f0ab617744b1926d0866468c5b94433886610c45698af924e61cd4150829f23820cb41a283571f86464c8df91e6a3834cfc8c9878b237f249c5bc929492c7031c30686fd0c06443c29481c30bba048421f926d0862176c8df91a516e646dc3c5892f124e2c9c5bc91af0e462ab454b863b12c6304a8dfc2dd15f20a8495a51ad85ba44ac154502385421c7a781d12b071935fe5fe84711afd070e38081c2931706b481241c38386031c26a84658dfa11920e1c98b018e18342aa926d08b2070c2178f03239e)) (q (ReplayFast.packedGroup 6 0x24a4493886f16f22bac0b7899513a6282c53e8a8d1562467452b86ad18e218ec31f86410a5e17542e9815521261fc42c285ad24f6048c1758ae113060ddc72b888703f20d24420416f8f16249c5758b79125221bc5e39095165a01a496d937b27e614dc2ea85d302aa424c0b787f12232387c13c871b0d561dcc85788870b1a472c8e989ef12f24dcc3969276a6f70b6c774827d0e6a0e4c3d38ae125cd4b6e84a8b2d05b601b496d85370baa174c0b784af223247ba96dcd9925ce4a5497e8ee89b3308c468e827d04930224022424581aa18bc6cc82491aca0912124c28f0e0626544e98a7d151a295c3568c710f16249c124890914821324172821b0e66221c8cbcecb120909269f68a6a848b366406a878b04920b6c034862f0b5e24a4493893111d601544378c09232e4fc429b85d50ba64b640aa909302de49bc3f8911904f21c6c35587730b1a0914857888723964b6c1c98db6a5b719fc14782cf25a2085c36a84c70a7a27bc519937325b509161e482a9048a4dea9f8c62f165a0b6c03493f127e61b1c77493490eae1d2c35281e100314fce48b808711ce0b940ba86ad110e14442ea53f1879209f44965197965a0b6c034930b0f4e0e4c13e91970a6e17542e992d9212605bc3f88017223209e4167871b215e085c3558773110e16348e58d59146231c4519427d844a09f415442498c5e4fb4124878aa7db08c416d806900da0d4483b8f5125a20b3c1968e1f01f509264978b270c5e2cb4124892d276f1b1c13e82f727ed092611882db0a6e175496c80bd02de005c88c82790e364564124937b87ea0b326ccc28f01aa1c0c2ee8d99121235949bd4909932a274c53e8a8d14821ab42258c710f1635cc10d8929125e146428b87dd1d962e1463289090fe6152c39980dd27d94e86024848ea6f7177416d862f0b5e4c2c3d383930f1624a44978927164e2de49bd86c509620f2c9a492a7082a078400d537b8bba4c2c16d937b03c21a6c9ab8765232e1d243a58018a6f70b6c2ee930b0f4e0e4c33f862f082a10641e982530f76300416790af07f6477c39a81a718f611ec3b286990b0a1ab405088c923964dec6ac851314654d5e0f0869b22321d92968c35d254707a420c519791ce356448b4d999aca16bc06a828f0cfe0c048fc823105b634748cb82a90d8a09e49a48d99003547e64ca89d3141629f45468a570d5a112c638878b193235cc494892f0ede21bc593884103ee07e450887b709d21d0c1bb81b50ca1465e118867f05b60a3c31785af1a3a0aa413e8279008a14dc2e885db095e005c6ccc1a71ea236643c54f5183c22ea26ccca5d14b624bc59386ad274a249c5bc80a1125223ac5b48c65170a1cb42258f2f27424e8c60045d185f24eda022c08701160104022825b04af0d446bd40d58c5e1bf473a80d51572095c294903f0f1624a45e38d990bba2c8c64785d32546241a12bc6fd01aa2ae44e3862f1cea031c3c58929124e2f1c5bc82570ba246348c787a70a5e0e4c6cc90051ea20a1c142890723f205cc31684a90bb53d467a8817d0c5a241c883c4a911dd3666036827f220d17464938b7912522f1c55c8e75274e174492b806f164640140b58d99120d174673a827f0ba2441c2ee8b230baa4b64483817127e5441e3d38a65072646b40be8225120d095e55c862f1cea4f949f3918d231e1e9c2978393200a465c1438285120e05cc2ed8bdf1ce612a40d0806e81ab1bf406a8257220d4a8e0b884af27e5441e317903f27ca09fc03691070d8e089417d8ee9254646b49fa51078c5e40fc9f282db04fe01b414785291cea441c0b982fd26ae05f42ed83a9054e12bc2878d511ce603a412192d0a20f248c48b80371106233c492863f0c821e2c494892f124e2f1c3968b2716f2371670b924684af14a43178e750c06217496c8b23200a05ac0b893f3125a180c29493e505b609fc06393a7075246b4129841903d203e488040d58dfa18bc6e2878b125e2c9c9f8892716f239d435693a504ae035480285d1050e441a94ac9350be6248a2e8c77d0ef21c6c38f87350ba21eec8c1c3d3072103563c5892f164e1ab49d2892911d62da44938b79170a18bc73a9183050e0a1488391f90c5a12a42ed8173122e24d44918919119e24941a4863f0c8231c4050872f04360352883c52f0a6e46740118917126a441c49151f9834205ac2ed84af0fe239cc48b8935124624940438043220e11142c691369ce70bf49ab8e73002d460e3c5892f164e1ab49d2862f1cea3d4431684a911de1c7438f87490e961dcc3bc85db02e605c448b8935124624949a59107226d3d462ee817b02d6068c7a8838f02fa0f4c3bd82fb26924d4c043918284af18bc6e2878b125e2c9c9f88e7504ae2c8c80287790a5e47e41439294a3f34374254871e9ceb1b14258934926a6119212bc2f51b8a1e2c4978b270c5e4fc473a875904a20b7c12b93fb23f201ac254917d0ef20c941bf85daa3f301bc83c81a1065939d6356862f1b8a1e2c4978b2727e2249c5bc8e7506a2049c1d39197050e4fe425491f90a6e2eea8fcc919008201148fc8c70a7f30e9c17a90eba1d601ba8cbc2f521ba0e2425483d31af21c7273acdc50f1624bc593862f27e24fec14391970a6e39d449a5197850e37143c5892f164e18bc9f8919709524fe42ed519780de4ff40b585da9ceb) (ReplayFast.packedGroup 6 0x39342f985f902df25e40b74f87964601a417a83af0462462a488c5af1222274c5058abf0f162dcc49789270ad22c9c5bc8cd519c2318415984e503761942488c28f233616bc4888f298f1624a44978b851c9a31947948f678e461cb43d28a03131a29e4544844b0bfa27843ed87f5115601244bf4f29924e2de451e8a3313be3b069d18c609c9b23ac5c28bc70e461e9c53c8a89147a2d0422583090a9524461b380690c5e0bd41d78231122224a40f285dd1646462a488c06d0f1a0d1483d41e586022e145e387230f4e280c4c68a7915121cb496d416f8c7e19042f985f7136e27bc92340d581aa18bc37e816f227224440f28529221e3ca49b441e581aa1bf44888a51157205bc063862f150e1e2c4948927178e393451d82e50732356459585dd231a288c9d3806f03ca1a8c2cb8a950a26221c3558f869c9b244406a816f227218bc37e8e4d231e14bc76085d51e53174c254806f02ca05a416789069d831bf43c58929178e2ae489c8e4d231a29941a887a707263b0417c924a9d8344e44838227065a06849b84e4d818e4e9c92b806f1af24a844834d79844e0bdc16781dd02ca1a8c2ea852f24ed24460b780c701aa1c0c3178917122226544e98a7d151a295c3568c710f16249c14c8d7906020b9410d8909110e3b2c26489050e6535e65468a7d0d5a31c43c58929053224bc593886f170a112c52b8a0b13a6265438185af1af22ac431f86411cfe39349578ec09cff1dbc28c884103ee07e450887b70e860ddc1b787fd03023ca26bcca8d14fa1ab463882991416265438185af0cfe4e9c8fc806f099205ec76049178a52443c9b485d30952189c04949118f1603540b791390c5e24a44978927178e2c9c5bc8d791222245c2ee92e71cfe249c5bc892f164e24a45e392950d8e0b3c0d38f670c7e3e9c2f985f7136e27bc4bc911981423e0e4608f829ecf24a42d78a8513f64dec172872f27463d9a48bc7a705364462488d139018e18bc9d3925700de4a840bd867f124e2de44978b27125218bc94b89110d8e0b3c0b285d50a5e245c1728f8787b23d9a48bcbc7170a28cc4ef8969134e28d439680a10c9a1cbc9ca491192522e143178935122e24647c3892d08960e6490889e112214a5e4938b79125e2c9c2d78a4912da26ac4f188e70e5e1cb405082cf0fee4e8c0d38c01118135e60b780d50c5e35e494b93571cff14dc2ea85d302d239fa9abc30125c624a489c862f26f618ec31f864126ae17cc95b92950a5e0b3c2ea85d314ba071c0de84a920ee23729abc929178e44e4180937b1f4e1e9c1c9829b0e5a4d5c11382f726e20b3c0b285d50a5e0c941a890cc859f1b1c9a482cf00314dee4758a75130a2a144fd89c312461ab4396844b03ea2d04397821f1082211c982d2af0ffd4b8e4948bc725ce4b8c3d3529781aa05bc4948bc7227218bc2ee93050f4e0be41c9924ba52e12a403782538342094c925529785f214dc2ed80bd252d094e12983268107085c041513980421b1489c530581aa24a45e385dd0f4e0c040b78d7925c60e74396829b07264c1431f864126ae089c17b924b26e30bdc113918aa6af249c5bc892f164e00dc4678883248d4c1653a8985150a27ec4e1892308961fdc0fa8ecb1ae54b8e3968929170a291c524896d13c64b6e225854b25b3062c88b4d79818e18bc9d3925700de35e4950c53726e135e63179257165a031c9d3806f1af23e1c95087570d3e1a940f285a8a5431b1c9a482f7044e0a0c0ee86a324ef16a4078899ca19b4c1452d844b14b93e1e4938b79125e2c9c4948bc7170a24d401b8919119e220c011844b0d5a1cb4050864d0db20a649ca4d79a4ae2cb429792f125b21754872819503222ea4652c92d1af60b3e3a5828282df031c06a87030c5e1bf414782db02de26244ff8ab914a23e1c555918f0c7e1e2c4948927178e2de47d390cd059e28ec6ac85f71fd50b3e52889c713fe2624036828f12c2013416785dd0bee46ac9df8d78859f08c468e8a6504fa0b3c1a88ca4a19b1bf45288ab9231a4b6c6ac8a3a9f0f29444ff8989051e1c0c1228a870f1624a45e38f871476356464985fb1fd53e1e12282db00d208c47c393ed14c93e1e2ee8d1d14ca0c761a88ba925a20cb49ab80fa82df0a3c06380d50c5e1bf40b78529048a0c7453e8ab10d5a18ec31f86410f1624a4497892700aa31945938b7915d633fc8668a4124ee24940528a5705ca282c4e9899524f62b841a4833d1cae1d0c65586ef01922b642218f870fb549de774873524f61eea866c06d04624334492923114d533fe36284b119fe10f2866d2a11dd10c7637e862f01aa05bc12280c7063a323c866878b124e3e248e9c0bd01253e266478b2d05b601a4063817527e6071c0de827d0792105c1ae8f890125433629485d305b601b48d5823126861cd438a809312c21e2c154831f009a24bc12d8b2721990c7637e862f01aa05bc122828f0bba0c743c58929125e249c5e38b2716f244663d3872d1c3e18fc3208dc51ab20e744ef8969134e491a6e2c96d1b89387e5278d591471371651689ab13c6371218ec5dd04621e2c4948bc71a3a34f42ee86fd048a14a416d80c71a3a366436284b1079610f49a485db0e32119c23f92b50e6a258418e91e6848b14a4036860310ba2cb497191f7220105be034828f01aa18bc12290950f16))) (q (q (ReplayFast.packedGroup 6 0x26446ea87f7129a23043ea8743047e2842478d3e5207d16060628ac30dfa2adc53d8a8b0b023e1c51f872f1322273c5038a5505ca1ab4478893f0272218c444872d1682146428b821b0fba1fec2fe80df1b0923c652a82e50732112c35687a70bf6244436a88e911e2221c3f7853f062124465038c9313221fdc424882905ca0e6422587030d5a273c2d78911043622d4765888910e24b3c0da8ef902c13e1e06285af0dfa26444e78a07156e29ec5618a8b0b0229541808af3155e18bc7c38cc3a272330a579c44b0d5a1cb42f9872f20a6375449f89390272218c3ea8b6515e5414e22586ad129a252c09c88630faa21bc579cb4115e61512661c0c724ae330a7c3c0c50b0229545458ac30c5e01a41188f87155e464c84a85f30a5e17542e990930fe216142c685ad0ee61ddc990839305421c6c39a8c8c9f0f0a3c1808a5514f61bf455b8a8b08961ab450389cf132218bc2d780d5127e24e409c88630faa2d943968b4115e6151444485fd05e24ac2579c8410a2e07dc0fc8a110f6e13a41b981b51cfd035611882db00d203549f68a688b0303145458ac314f61bf455b8a07139e26443178581147e027c5578ec11e51027e22586ad0c7e190439685f3013e1cbc49f813910c62bca04fc6ad0e5e324c3fb88c10e863d9c47a894b013d3d9e22588eb170a2bca794ce75018e4e9c92b806f200a2c8c0b587791242084c14382cf03824b8438d4ec19cea0b6c6bc83a914d1332e2a5854501be332a2c0c2f5018a29ec37e8ab71516112c56186ad0c5e4f9c557872d0be61cbc2c0894d129604e44318bc71682152c3d3821725d5375631f86411f4e4efc3fb93410f7535e613f817d04fa2482661d3a700de35e495089209223112c3568c9304361fdc76588a1110e0ba457d846b106e138424f45818c5e39d49f38aaf232618fc320852f198612a418ed3d30bb503562ee8d1d063a29a2062c6fd0b5e03548cd80c513fe46cc53b8ab515721e2c494892f124e23fc5938b7919aa338463082b309ca3ed4235884b114632cc1ec855f8e564022062c0d50dfa466c2d780c514162afc53e92170f1603e6494892f124e23fc5938b7919aa338463082b309ca3ed4235884b114632cc1ec938a818b031406a86fd01f21e2a24dc5290ab90da61d7823105ea0c9207cd19b01f105be51e839914a503e606385af01f2126c0b787230e5e157c1b4416fa21e4d7403787230e5e05bc2afc2df14cd05be9c185290c5e05bc11391051239126e06380f90b5e0a3c16d849b0e460da64938b79125e2c9c4948bc71406272c4c68a53147a1cb4050836912522f1c6ac82e507321cb44c68a0310de015429d867f11ae299c7048183068a0d341b88a2507a6414a24dc28f04621c8c0b7c92716f224bc5938929178e280c4e5898d14a61cb4050816f267218fc3208fa715f905be53c892f164e14a476f8603009a15742c78a9708e2306411d816e81f3249c5bc892f164e24a45e385290c5e1c8c50189cb131a29e439680a101f2443c9b48b230ba64d640b58171123a01bc26584a100320b54120849b147a1cbc1b4892f164e18bc3b2869f0e6a163c61f8a968937089c04980f5009a05be12d835114cd03e6391816f051e249c5758b79125e2c9c4948bc71406272c4c68a79147a1cb405080f906d34ce431f8641279503e651e82db00d214a431786031646299c1d492d101f228942af858f152e053c0f2c7b71a4105be036823105ea4bb48dc40c581aa1bf48cd85af018a26244ff89c7236629dc55a8ab9150e1e2c494892f124e2f1c47f8b2716f233546708bfd18c20acc272846b03763ed4328884b114617cc3d3872b0e520da424d9388818b1bf406a919b0b5e03140f2878b125e249c2c08b2716f226544e98a0b157e29f45468a5719aa33846308c7108961c94393816e8b03466c494892f1baa2e14632858112523754396892716f224bc5938bc7170a0c0448892e3267218fc3208fa70e4630e450189cb22312446391867f1baa466c53c8c71042e0a647c341e581aa1bf48cd878b125e249c0f28b2716f226544e98a0b157e29f45468cd519c23184638844b0e4a1c9c92541e5925224bc5c28c651baa07942c0ce4d0e4617cc51e872f1ecd07964948dd50e5a2f1c5c283670602079499c87230be630e45018a790f4e112c96c858083cb0c04494836703ca17f439189290e5a18bc92b8b230cfe249c5bc892f164e2f1c5c285af1406272c4c68a79014231c414c87fb27462114600821f272a07d454b891d0a5e4d62062d19b051e2444062899513a6282c55f8a7d151a295c638844b0f1624bc4938b2716f21c9466a8ce118c205be15981f709ca3ffc8fc8f5e818b0a3c8cd85af1e521e2c494892f124e2c9c5bc80c523162ab454289fb1d8103163c5892716f224bc5938929178e0a3c180823125c63e1c0628fa70be605ba794c28f233616bc33f8f290cfe0a3c2d782310f163e1e180919b125203146ea85fd125223ac396892716f224bc593886f0e461e94501898d14f2294c3fb87fb274602845a08849108a3f5410f82f106dd03165e38b850e4634748d18a7915120d4422580c492230a3c8cd862f122219fc84a878b125224bc49388eb164e2de47c3918b132a274c5058abf14fa2a3466a8ce118c21c945a0844b24970acc0fb8fff1f6a47e678592aea317) (ReplayFast.packedGroup 6 0x176428784b12661257e53188f192be3d920d4c0d50a520bd49f288f10352443c03584a921f6031c9a188ef21363dbc9b584d70ad2455c0f689bd0eae1c7491a837f11ba24b2484c42d01aa031463489089613180c29493869213180c0638dd50f721ef439a83d30936163c2ce878b124e314424f89089217026c04b8f4b13e5242650b8a5f0b0311c471941a9a7ca06a2216c0c514fa10b42c08c691462291c4f589b312ea1c0c6138fb88b03291c4f589b312ea319c471893f129a1cbc61387bd07a6296c7d28a751f4e4efc2fb8f5c885b29f406a80c5085a28c42c08a750f1624a44938bc70e5a2de43978e1712ea27ac53a89b3184e1ee43a1878b16124e5a2c0cdd526ea1e344938b79018e180c3dc87bd0e6a0f4c24d8a5b093f0b7c89584150d3a46c2216c52905ea4f9488781a90952375406388ef21364d0c2ae89190d8a4bfa0d4c06f018e4d7206ac703018a1bf42d781a91322273c5038ab714f62b0c54586ad0afe035451f82451186252c3dc87bd0e6a10b44e68a54885b0f4c545858114f5091622586ad11d62f1c5a0872d0e5e324c10d87f70ff62284765849f11920ba43ee846b085903565618a8b048a29547278a8b0d5a295453d857f089623ac5c28bc716821cb439782171212253462a858b1532035455785f30f4e152c5348393019a45ba06ac65301aa330a484ca07139e26443de83d3277e29a47d28aae848b2b0c53d82451186252c3dc87bd0e6a0f4c2c0d3df0b164f6c54c4245a7ca0d9c1808a7b140e26445e3872d048a25344a88c5511ca162c54c8581155e17cc3d38685030e445a2c0c6531e5109163dc87bd0e6a0f4c9ef8fc714d106a606286fd0b0206a41228ea514a1091638186ad048a26544e98a7d151a295c5208c7105320b943c5821b121224a426488c9232e1cca122c6ad0e0609142bf890b136e27bc4bc8a4914663ee63c58f8785ca0e644948927178e0154437872d16f2356439787bd1ebe39ec425818d03060c44646c21b259d242e356857f089631c43c5802b125224bc4938b85178e1cb46328b2716f23cbc9d287bd0e5e41647c38a2c848b25d44d989eb148e29bc518878b1252249c5e3872d16f21cbc64993c08353091453b8a870f16249c5bc8c510f721ef439a83d31c4e162c54a93db0352241a122c7030d5a09144ca89d3141629f45468a41089631c410e821b12121324399890512163b2c98242458d5a3ee43c58929125e249c4988c0511d62c9c5bc88e516d202849d28c27257609146468b790e5a2f1c5c286ad089631c414c9059268e28e27dcc6ad1baa1e2c494892f124e31945938b790142309c3dc87bd1f724e9439a8c8d07a623ac5b4872d178e2e14356844b18e23cbc14c9059145e0b7c8958765185e1054285828521794166649821b0fee3b2c4439053860e15227dcca6f146227ac4d98975178e1cb43978c9320b1257e1f088c08b031c0c06286fd0b02257c4e98a0b157229f45468a570d5a15fc638878b0532249c4988b7911ca1ef41e98a6b1ebe3e944668ab11d921cca4afc0c50dfa257c180898913fe271c53b8a870f1624a44938931180a2f1c5bc88e50f7a0f4c5328fa515563b249a34fa59baa3b024afc58106020314356895f0afe3e943c58929125e249c4988c0511d62f1c3968b2716f223945b493a50f7a4aec7dc8a851492411e39793be9f731ef43968bc70e5e4d1c7c38a4e9f4b257c2c080c51baa3e94037817b18d21ab42bf87bd07a63b0452e86ad089631c43c5802b125e1cb46328b271e5e4e943978e7b14893e96634828f0d5a15fc3de83d31222291452e89af13ce25c43c58929178e1cb47c3ce7b1df317f47d2491185b624424afc301018a257c6ea8c690f7a296c1e98ec185be0d4483b84109bab14349d5495f94de27ac4d989750f1629d44948927126230143968bc716f223949a3491186a20ee420845818dfa160453e8a8d0f1624c4472892716f22ae43568c710532282c4e989950e0603142bf87b912be1d0c5588ec90e66241448588c10ffe06bc7dc4581818a1bf42c08301131227fc4e38a870f1624a44938931180a2f1c5bc88e50f7a0f4c9d984b9018e4e9c9a38aaa8b0303142c0895f0f1624c447292bb122232360938a5c92bf1e2c4938b79018e1ef49d393c692231ab417a830118e21e2c10b802b125224bc4938931180a2f1c3968b2716f2239406393a50f7a0f4c9d99347274e298c1d3895e8b0303143c589eb136624bc4938931164e2de447280c70142309c3de83d327664e9c122d367278a29d2062c6fd018a2adc5618e29018a2b0c31785810a5224447608245221e4da459685d3095201bc0b28169059e2482122ca55147e1bf455b8a07139e2644317828f048a2abc31f86411baa1cb464685f91df1323649c8b65127e215c55786410c7e0a3c3818a07139e264477c82e507320f646468db726de1d0c0bf807f062221447ea4dd58c7e28fc52a82e5140e273c4c8862f230e17742fb8c8f277e37540aa91e512953b063178ec1207d24462c085290c5e1bf4488910f165a174c83e84a9279d2446062862f0b0223c452a8ac30dfa2adc50389cf13220a3c16d8245018e2abc8c9863f0c8225845138911128623943968ef903ae3e1c2fc90470d153e1e1ec924e9df31fdc73d88c10e86493a488c72d1f4e190431f8a07139e)) (q (ReplayFast.packedGroup 6 0x2de463285dd048a1eec3788a1103760acc272827d089631c47978d7303ee00d213ecae11491091658182db0bba1ab43c5892f164e4e9449888e50e0616bc3db84e90e860914320827d085b026c04c868a84fb2c0c14785dd0d5a1e2c4978b27274a1e8c3fe87e515b2205c4868edb025b1ab43c5892f164e4e9449488eb16d224c44728c65170a112c6388d730a961ccc28c8f0b00b2140c56a821b091e04b407042458f1624a44378a4f13f62a14328844b18e206d46b982170ede0dc41bb839321a106c631786ad01aa24bc59393a5125221bc493870313d629d45378a470c7e19040d885d309524f0c51882e5110e09143db83db0de21f9444b856a848b0b943d741b1948e249c5bc8b0315c20a3c320863f13d61ab44978b27274a24a44758b69124e1e8c3a187e515b2225c4868c4114620b94443856b1e1630640fb81a98daa131c39940d59cea4e6c1da82db04fe09f49f5817d1269031637e80d5236e1bf406280d503522dcc0d891b31b0246ba0d8d19b226615fc88f84711b6a1e2c494892f124e23ac6328b2718a22da44858eaf183106a606a80c50dfa06a499986fd1212091463487b90f7a309c39b87431406272c4c68a79155a1e2c602872f11e106a69998245035206c2122d2171a9906c663485af0f721ef461387350e6e0f4c50189cb131a29e4544878b238e24a4471893f048a2dbc51e92f114ce0b7c76084cb0ec906a62ee81a9233626544e98a0b157e29f454692172392112c63887b90e4e1c940fb8d7312963d9c42041a998d217748cd87b90f7a1cdc1e9878b238e24a4471893f1c9a2dbc533891124ad035606286fd01aa14a40d48991139e281c55b8a7b15861ab42bf842d155e126c52a898b153211c45a789cd129a252c62a87d5178e21bc58480c70e5a3eac2bb872f1f4e4d0c3a187db147e2b640d891d8969f11c42ee910f051e27344a6894b12a231543ea8bc711ca3eac2bb87a70d0a1d0c0d59024931706a424d8a55085a2abc53d80c515861bf455b86ad0afe281c4e7899101aa14a429d87030b5e15a44c589cd129a252c3ea8bc710de2c24063872d0e5e3e9c3ff87e310a22d3c51f8093270603dc9488cff095201bc9db8920969f20bc17291d926de222405b81610a4a01e4006827296132f1c39690469317295429485dd221e182c16d8a69018e27344a6894b0faa2f1c67f9187046248c46cc449b835210b45578a7b018a2b0c37e8ab70d5a15fc50389cf13220354294849b129a252c62a87d5178e031c3968c6713162c2454c93431f56326c7c98a3f0e86147c70b872f0ff61fdc3ee88c103ea069c490923313922c8a584c0d503521bf455b86ad093625343ea80c718ce2c249ed8f4b12412c2637e80d503522b0c24d894b178e2adc356894d0faa031c633898b16121d243a58f45039e457a584c3d30dfa03540d48ac30936252c5e38ab70d5a25343ea80c718ce262c2168e27124205cc591904921362f7c87784a90a1e48724c5c5dd221e1e9c16d83931af1126e21681a901aa14a406287b90f7a1cd41e993df02e60bf49ec93db201627248879233018e07346af85ab093510b60d48a7b018a1bf455b86ad0afe281c4c880d512122a64238842d14aa262c4e6442d835229ec37e80d512122a642388dd5018a2adc356857f140e2644063842d131725343f0cc550faa30647c9849f95ba15da216c6030f721ef439a83d30936127c53441a9818a1bf40d4878b124e2de49e886fd03522ae40628a7701aa10b4555878b124e2de43de83d30f721cd44948bc7138e27fc4c4893111ca2d3c06387e1198629923f0ce2727b61f84483442d94ee27fc4c48909152a11c46da878b125e249c5938b7918a2309c64d8f930ed62b7437a41a998d206a421680d50e0603145848e2d0f1624a44978931164e23944c5893111ca4aec3de8529018e4d0c93d8c270d5a24bc59393a5125223ac5b48bc70f7a1cb4752904714961cbc6da81b71b8938b658481a9018a10b406a878b125224bc4988b2711ca262c4ec87bd07a61ee439a8703018e38b493d8c270d5a24bc59393a5125223ac5b4893111ca4aec5e387bd0e5a3a94823872f07c23712752ca4f1f0e28e2716c5690a52455c04980f7252212a48d590771c5a23724c5c7b911d61ef415b86ad16d24e94613927b221e0a3c2ee92bb178e1cb44c593bb0f4d2c260d480c50f7a10b406a86fd0f16242493d892f164e319449488eb1baa1ef43dc87350e061ab45b493a51216309c063895f16123e1c52584711b6a0cec60c4b09939a28b24afc6030a52157404980f700de46ac16d91429213180c9788fa1161106a6634890903520354062895f0d5a1e2c4978b27018e319c7524f4b842605c41674f298a1e3542752c5290f721ef439a83d31c4e24940b982fd27b24f6c805838b1392443c9198cc3039a434c1e84c678a5233fa4afc909035210b406a80c50f721ef439a83d30f1624a44978931180a2f1c59388e52792031c4af8cc30f721ef495d88eb056e1ab45b493a5184e1cbc6334cc38a520b7c661849b0b560d74895840f0286024a633ca631eca23040db8db514bd1f8636284b1165a1f84996495f8f7a0f4c9ed87b90e6a2f1c9e492bb11d60adc29486ad16d24e94613872f0936164c4af82df18ce330e25490fb0e3a0dfc95a4c679c4e14a40498f6b1fca) (ReplayFast.packedGroup 6 0xd463e8d4c806b08ac31786fd006a2aec3568ac513ae266450785af158e29fc48b8ab30f1624a44978927180a2e145e3805510de2c9c62880c71a9a33ec5478c6714b2360c2e48a4305ca1cbc39188c91eca20a442487ad153a475c6da8f930a3e3d3c57d81ff24291eb652185af0cca19a489f82ab24420b941cc8b45061a086c7ea80ad259e4b4c9b745c995761ab43d685c913a1319e5628abb0d5a2b1c53f8ab30f1624a45c28bc719f62a3c4938c51125e2c9c602862f13ae26645078c67153a475c64d8f930a3e1cbc8f54cff847a2bea633cabb158e1ab4562878b125e2c9c3328669227e0f944e88c670e964f6c713891e99f717cc2258c710f4e152c10b8393019a0c248b78a42986702b407145c98a524d0c9c186690b91262e3b28f5b0e39245e01a8a7f045618bc5628653153a245c547898b0f224884301852925ee2f7e1a58a2a9317180c29486550cb244fc16a8a7f0ca62a74238862f124e3ea4063873513152da639c8adc922f2c2c2c545c999fe0b3c48f422b9a9a31f437e803515762b145638b6914b21724294878b1252249c5e380c70456290c6ac89d10bba245c7c491d30ba908ae37e803515762b143c580c7125e2c9c2e48b69158e35343d68723158208ac1dc89168f5b0d4429486ad221e1c8c1dc929b158233fc89645c9806a2da452c8ac71a9a1bf455d86ad158a2a3c2e48ab30be61e2c4948b85178e35643d387ad148517265ef8035151e2da452c8ac71a9a1bf455d86ad158a29fc2258c3314860b9467d9211153a17245ab4cfb94b2290c1728399151e2cac5154c33806a1bf46a68bdf234a37549f6907727d201ba41ccbbb0fed14f635688c905e20bcc39685fd0fee228429e8afb0e4620e25efc03516d229645638ac50bba2f7c5218f770f152f7e2ee8035151e2b1c6a686fd15761ab4562878b12522e145e387a70f5b0e4c1a887ac97773b2c8ad8afa96d300d45638d4d0dfa2da44e88b2317be2cb48959107123d2da601a8ac71a9a1bf45b48a8f221e182c4e883a904fe39d40be91ad044a247a5b4c5dd006a2da456386fd15762b143c589290d5a1cb452189d71332283c3978f6714fd2da601a8ac71a9a1bf455d8ac505ea0e9c5b48c330d5a443c3c5892f164e031c3918ac118ce09fc67d838e96d335341d38035158e1bf46198035151e35341d38ac70dfa2aec3568ac50bba2da455990950f1624a45c28bbb068a1eb653f87ad18e12eee01a86fd15762b143918ac10e5a0c043978d3906ce2664507904f1cea17740bd818b00de169c26791070a222eea5b4cac716d2274229ec4470a7a232417982f115f5353601a8a6c9a4f0bec8dd4cfb8b9605cc8ae891e97772eec48f422b8a52174c2548c8f165a031c8d587590e2a024c9c186270456247a619c9d117bf2c8c596891f050e4e725b9c2cf227e247c142817c96d3495c5b4827f1cea1d243a5817d227e247c0b88b6f85f60e3a5b4c27f1cea3ba40be891e969f0b0c1c5498ba28615724bbc2e5110d2446150906692130b5c3a590ba91e3174c67d85d6912f0b7c6ea8fa517523d445b081e701f201ba2e4c4ff22ed140e00d9002893744ac1f2841484fb23ac02a8ecd119104b664e80dd186624a207cc3510462096a062cd27262d00d606280351e09035669a8a78806b031437e80350f52466c2d785dd0c222c0c303860d051e1e2c4938b7909364c9449888e5124e2de44978b270f4616bc9d280d5257634d43de8c2714f22ab45448a53025a3d7a06ac92716f224bc593892911d62da49d280d50a0624bc5938c651252112c6388f2f1ae603e43b793a511d62da44378aad14a609f431f8641060239fa24dc78b124e2de44978b27125223fc8cd8367093627fc8d98a77156a2aac3dd91d50de234d431f82b308d63ed42b5c84b11464024659449b926223944938b79125e2c9c4948b8511d62da49d2849b257634d453c8aad15123b242258c711ece152c10b8a3d019a44f224dc92911d624bc593892716f22da49d280d50936140e54489ef01f1126e4978b27274a24a44758b6918ca2e142258c711e5e152c6b98217019a1dbc4bb827d01f31cdc07c427d970a112c2a58aad147a3d9c06e827d0a061fd49d040d593d629e453a8a6f18c2338466a863b0c7e190439282b30fca23043fb889708ee15ac22392ae806b126c01a80c50dfa03542e4939e848b2c0c2e285c7048917263d48b030c1a17142e3878b125e249c4988b2716f2239412287b90e6a1c6435593a50b9109161da827f24e61dec1c740d5806a031437e939f197e3ebc3c5892718a22de449486ad048a1ee439a80d50ef21444297871918fa1ec496088c90952296c008858b089631c451a87af860e345a06ac78b124e31445bc87b90e6a035459685d50ba612a4257928f0a1e1e2c4938b790f721cd44e6921d21ed03563568b2d01aa2c8c71385110a5e422c01142458f1624c4472892716f224bc59386ad274a09142e4c60725762c0c14785dd0e061e8c3de8c2718fa296c5228f5f14c62974096c813119a04b201ac03509373c14062427d91d6232482d86d4806b1bf4062939f197e00d43d441b1949e0b9451c40359f5e2c0c01a87790b92496c38f40358bba1e2c01a81b10c762a142258c98848b2c0c9f780d4806b1e2c0d8862f0d5a03544978b27274a24a44758b69124e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d92022c035008a19b432b866b196a1d1c287876505aa35ea022c035196a1d1c0a58045197e1f2c3e8877320aa43d438d8ac909620e143c685dd117509e688785c704fe17420a5c045006a1d1c0a5827905be1d9465a895f1f5e3bfc3e3495f92be19ac2874cb580d601b41e6495f8e8e1f2c3e8877321ea4d2479947c78e8e150c32b8be90f961f44857877307a60fac864871b21ee40641cc826706dd09e601a874704f23ebc18b93650ebb1ea42d1cb030c220b6c8f74317862e4d7a13cc0350e8e054c0a580450f1624a44938bc718a21f1c52f8a5b0b4618bc335866d0eba0b3c98585dd04b224b400b82d50eca262c287827900d60f322d1c74702a6168c3e587d10ee643d438d9055095212c41c285dd1a9a068485347c7806a1d1c0a986571baa1f2c3e8877321ea1c6c82a84b1070a17748668a648ebb162c54642598d8a12c48584245968a28ba0a5c0350e8e052c16f83e9010a1d943e887730cd6195c7998718829700d43a3825902961f4412287a882971d1c1f783f1059e1e2c4938c5102961dd418b87c72735096601a87470f16249c628875d1c4e1f343e887730cd619b49a982588ebb1d1c1f783f1059e257c0a587730eea1f1c9a4875d24be40125e5c77902e636740be495f8e8e09fc38d871d095e095449ec3ef07e235ea45dc929178e4c422e8c71b0ef60e4218bc7470ee6496c38d42598036096212ac7731b2a1f3a022c035008a1d1c063878b08da0c5c2a185d1221e09541e645d186a211b403693e504620ee44af8ba9065a03d40f6446d80d24d7218bc0c70a5200d418b806d0952182c12a8cb4862f14a43a3806f27ca257c18b93430cce46aa18bc2db04624f943a38ee9124e2bac29487ad0bba0c5c1c982a115f21c6c38e892d0ef617142e580ef019638ac4ce810107a635145e58cdb14ad0c5e1188ee9055209e4121846d062e0cac17c8d991ab90c5e07a80ef009a24b412d8317137911b63b987770e320cac258928c84b3005c49642498eee0c9a0a5c3f102a61f2c9b2862f0296005c89b89350b1624620a9c6671a6d011612c80350e8e054c1248543059e0b7c3b2804500d6143c9028ae4808b1d1c2a1846d079a0ee402281ed1751150e1f6866d0fa114f629a893c88db0fa404293af0ee61dd42548cce8493054c12c80350f5a1d1c236824900d601a489c853d26921c6c23d878b124e314445d85ad239e174417b8227059e19b494785d50a2229743c5892914be2e1465b80cd06560e4c9058543257132de676854926ce112c8c68ab88ba324b407585d0917701a489c80f10ba20bdc93545d180d20a2495f892d23e60be42ea80cb0c5e199c0808a5f1dce297229ec46d049201a489c815304b200d43a387790d8e2b9449681690baa17643368717002e0b544c5424988da00d412483cd8eba357c0374249806a1eb412c82490f1624c4604892718a22bac4978b2712522f1c23681530e8e16bc1478ee90ba21aac3b987790d8a2b94496823105b622ec2d691cf079a1f3c317866d002e09e416682a9047635149118393234e3cd43d392b70a7a0bac65b43cd925a0a3c2d783cd002e0aac2e6839314ba1e2c4988c091a8a3cd44938c51125e2c9c6328929170a482c9b392b712164e942389355187e162c29e86f5037213a45148ab1047a3c5a2e8c7471dd236021e6c66d1f3d09262368153006a1eb4022875d00de0f343bc877b09524a4490940458e8e3ba411882db04924d2438d8719253e0a8425885d1008909261ab86c522b2039c1244d81a6921c6c38c929f05420a7c258892d0ba314dc2e880170cda17521c2c7750f8e0e142ea453d8a263ec48c685f325ce27ec29e446d82a600d43a382f51b0201ac034816b2766437423683f1246a0a1c9198d99896224b26c0c153006a4f9412ac7470eba01bc3b984a9246a1f320a9c259006a1eb43a3815304aa35340d18d79833a2ea26a6d0950eba357c316425587d21f442e38ae282a7054c52e425387e247a400d80171269054e12c9095006a1d1c3c58929170a054c2d68255227235340d18d790e36360417b82529b03068c144808905f2094a6bcc1a30ef6094a6a6d09522721e2c4948b850bba1d1c3ae862d0ee61de43bd86c7095243c438e87cf1b860a242e380891b4a032c0668ced219a2a5212ac2f504aa068c1294255a12a1d1c3ae862d0ee612a438e828504aa0fc49b28d7a84ab1d7436286c70ee6261c3e7862f0cda3efc00b930882a742541ab8d79227235340d081a3033a0cb4113825502a605242d18115822a010a6a6d09522720d5c3a3875d0c5a0f343bd86c709520c94909871d1a9a37a26bcc2f51af206840d192129af30bd41ab90950bba1d1c3ae862d0ee61b1c36284a909a61c746bc899d064a0334073837919da370c0114d7984a21d926afc773095243ca6a6c0e70111225e3368d7a84b300d43a386571baa1f443e587730eee4d2482a871b1a9a0fa483b8de9064a096444b4d4d8e8e195c3e587770ee6422469b87d121ea415438d84b1070a17546a68a5c870b4a3c1c283f29a9b177492b82a1053e0c941958345019a169c69cc51314bd33ee11e880e996b4a440494335866a2322160cf6b22cd083e160820f0485319e0b9808a922f18443d448d995ba17223d6d0ed0f51180602d88d90c0117261a48cb4845706640cd8326806b) (ReplayFast.packedGroup 6 0xfb480c4d9d89524a3a652ca57151a329454d4d998e9e0fac3e84d6987e2021c66cc53727b132de1f4893c996b1c6c13f903e991f1afc9a4495f8e8e32d44af9162929349c414443cf882e104c16e83ce808b1bf402248398baa1a940c8c1bd032249ba401c80316ae174c286850b196d200e92b86090c0a0b745f48cc28b471ad45334463894201ba18ec4cf0bb50c5e7ac839921ed09563a3814082a7323c04981c723ed050635f90550e3637a43724045828240a402280350282054c69291b703c70a143a783ef26a6095438e4153808a00d45618ab70b4600d4022814107de0fc47a28ac3156e38a49a48779095e39d418e414183c631f4022803503c6054c54c8cbf1516144c52a8ab70d5a281c4c88463028218bc32b8d25155e453417583171071050665f8a8b0a2642440a04463808a00d40f18153153232fc545851314aa2adc3568a0713220bac231862f0cae34943e48aaf100620e655e8889110e32f447188b508e211d439290ab0f51200e161871d0b8a1ea2231c03507a6054c65f83cd0f5217745818c4124121ab454c8a8b0a26295417588c911ea230c4308a07139e26449288b5d1ad10f363a383170f95078e0228a55156e1ab401a8ac308c6054c54c81e3079a168c3178d2505560bac32b8a8b0a262324461888911c6273c55785f3197a360c23a86851dce33d40d58bf4879b200c56141e3808a00d45618ab71072168c32b8045006a118c55b8ac31072168c6928e29006a1d3c3e6877305ae25240f1929f079920e60228ac3156e118c01a880387da0fac7a293650ee64d2471446818a3e18f406445a38fa21d1c7144463808a29a20e1c6ad0be61e9c49f81390e5a24e45b2886308962d042a2854b0e5e1dbc28b837106de05fc0fc883882831f4439a8c3f14f5011601a80452336054c0a081c30f1624bc4938b271b31070e0a080350b46054c022919b0386195c63e868107d2118c3e88735152e1e2c4978b27187e29e2340c0350b46070c0a08153008a466c34084638cae118c2ee8b570eae143428590890a861f442e983eb196d1a065448a970f163eb452941c38b4631f42d180350d0205043c5892718a224bc5938153008a070c89183e9024e118c9b3858b10062ff20e1c78b124e31444978c6503851a062d18c7d028200d43c58929124e054c022919b0d02448c3918a57194a2a32485c74f1ea51a065e38b851406272c4c68a89152e2afc556875d25ea294c3968513088e3e9c366872f05e220e20a0c0350b46054c022919b0a521a040a08a951216195c30185d314ee3e8466c83e907da1f1a485ca951556242c52883e914ee33663c5892718a224bc59389ff13123362485c78b125e2c9c494890b14ed33fe1e987d0921727fc4c48bfd08e2236639c86f505d6232428e851f15ba032431e8db482831a0401a85a3197e14a40a086570c0621742e98fa111b20fa40b887d10e9e1d34391901891b300d465f81530f1624bc3918b2714fa2a6c4858bfc82831a0401a85a3197e054c022919b0f1624bc4938c65164e31440638679028223641f48723132a29f454d8cd997fa11c439a87390dea1f4431793288283050411d872314fa336454d48d9808a00d465f81530f1624bc6328679124e2bac59389290d02466c67f899514ae29f45208a9b17fa11c417287350e721bd4464851d11b218bc56e8db491b326543e883d311b133fe391868092171cd42a187c68d0300d42d1852902a6011455a8a970d02195c30185d314f23e843c5892f164e053c39a85430fa20fa43e34681806a168c65f804523362ad40a98a97155a1e2c49480c7125e2c9c55f8a7908e2053c39686f50e6a08ec0a08a3d0d020fa43e8862f1b391a065e38abf131a272c5018a531c2e1a020a0c2df0a520d449a1910f077208c407c8ba9065a0504026468185ca1cbc46487f70a3a147c67f4679921627aa2e8c0190036241a2d1c5a3205217420e1cab5155a2a2453c8a970cf211c422590df0d02070a6e1cd8114ed171e2e3933e9b3b24c447292bb124e31444978b27180a466c55a8abf139626345568a79152e11c43978f9319361bd428f91ea9b33314453b8a87152a11c428993551b2b1bd419c88868ebb487c55f44638e462a3453e844b08c5168e2e88faf006a17443c5892f164e054c2d1866b0cda33743ae4d81950e162c54a4d5f94de29c4518851312ed35365258a472396326a66ec7350e9e006400b801b226e24640a789068b4700d40a985d1197e1e2c4978b27008a466c3d485dd16060a3c6208ac9215e336c2d1873519ba339653b8c3f152933763c5892900aa4b144978b2719ba44544f989bb152e28d48b48a7099bb2a040a78a6e99b7023c048874d07e61f42667c01f004210ec5e14cc3a4de006c6724cb7a61a12d20a9c52f0cce1e140a993650f9e1d3c222d34b0cce072c0e384450bb532962898cdc8ba3011491d44458f0a4d321c2c1e70d49078e294803502a63a7c2b085ab03c609e61ae8416829700642224045806a1d1c063814b008a054c1c285d107d2195c13c8cc2870b00d43a380450a86052c0638cb5070a1f1c32b80350e8e257c99747c78a5217548fb8564870b00d465a87470c06183c4af9224808b052c29480350e8e01141c2825915ca174433691851949174681f87cb04fe419a1c2c7470c06443c305895f05b6)) (q (ReplayFast.packedGroup 6 0x31743f48d20a20b3f940d88fbd062943d66af85d2a1df21846904fbd97420b7c1af87730eea06742e98c7919921b7a18aca6b03620c547de8fe520e341c4876c04d21cb08d41ac8c6d21bf099413082d504853c8e56086b51e4541c62d0835b0f4140ee352938d0bad3ef618a8fe514be42bc7928a4514ba285c52d8a2f1f7a042c1a380629e4b16841b187a096b71dd43b98d5f0bb50c5618a8a6a8b47085c19643159e4a0c540d88fe50dc6168c5278a4b14b218ec9918b5b1a99168e7f281b11e4a0c543718a5d0b462a4c28982eb20751b8e35f86df0dc248b411b822f21f1168e45c85f30ef61afc36086c30b461b8c3d3892d06b60e4c07383269e4b06c47f28f24a0772acc9918aad1236252a792c1f11489357e91686de9a731afc69c49f58f0227d457a4d398dc21b7c9168bc3a54e37a438f4b4d86c61e6a45cc5f314be29b42898c2b18b91b8e50b8a5f0a26299c53686b50c7633022d1c2eb127e24e45bc93231e122d3456041f194ba298c2f985a31a721afc3b586df087e07c22d1c5f30b4634e20f8c8b9261506960d281c103e10c5672e878103623f9459a874d0e9e318c1f981c7178639743c08fe50f362cd43a68c63062a1de429b853518be021a18ac1c7234217542ed84cf096a1b043bf83150dc52f0e5e187790a6e14d46cd8086978717542ed84cf096a43445e141b19fca06c45e28d5f15722a3452b8fe5153629f41758e1f8a261ab470f4e878b423a3a6afcd5f06be06c47f28bc5148a3a1c53243f78b4229dc511847107ed3a1e6af90df14be1ab481d8fe50a263c941ad90af119223d47438a5a9e4b1ab41a28fe515ea41c479250df8362357c81d8fe514be168479286ad068a437c838cf2307b241c286fc34520ae0f4c838c2eb2093144c356908ea0770d7c52e4d5f83623f943d085a1009a357c7d68a44964b08ec4758b2504c1357e81d8d5e9c070b7c1318265041244347018418a0773f940d887a10b4201347d6c2df04c60994104824305920b1c3b3869d082d3c961758ef49e473c2453f8a9d145611c481d4ef58d5a286450e85131c3f3c8c7434d5f94ca06c47f28a5d0f4216842ca86ad1abe1e6c3ba87771c3e17542ee82eb14be296c28990ee9abf1e842d08595215e28bc6af8ec9868e285a6afcfbd0d5a285c06e830d10b2214c5938d5f1d0e297a592c217168106c60d887811fca1e6c1af8a6b0362318c8d142458f0214bc9a581c703963c942ed41b1848a06c45314245848a42ac5924e1f83260c9c19491a91d912c960d890e48a7317cc52e41b186be09145928fe5161214e45588aab150a293c51c8a9303621ab42898e63111223d449f8e1f26ce3a1e356844b029e3a1c8bb4539961214e25c1c73519bd2c267f28b828a733f941228b251f5a1dd42ea85d3161214e25cfc34720e12c265848b9e8a73055429c8b9f95722b1c356933c8a7342bc29c8b9f15763c2461ad0f314fd2e7e5cf904907b230d46ac4b9f946a3bd451d453994922a3c5408a33173e18ec29c4fad9fca1e6a584c5f316120b7c25484af1d092e7e5468a49151e0e6416f87a70ec2105c49c873507a62e7a592cfe516b20d543ba87830f4217542e985a5164a41dc25484cb09421d7c3b482bf0ea9064e05e819301f52c96124814323ee071c2094af385c21dbc592832693db1ab418085af12e2279c4d78a5b0e462bcc53389cd0cee44e44a6892d02720be44f68b409a7328bc1728d3914d53bd67d68a309dc7296c77a8a169a734c2c49f8d391111213e6918a7c848b3f9486f85dd21da16bc5228a63068a0d6453286ad14ba29b453583d9215e4c2c7de893f1272215c4448b7916ca14646308e0f0f760dbc1b88a2f048a1d0c7ea8ee3109d43b63cd878321d943ce35690ef88964332876ca6321cb291452e8a6b14da0f6452f8c1314ca25c44f3844ca093412452850df86be3f9416f819da1be068c0ce8418a1bf18b4869c4d30ed1434600f85371db6176a866cfcd0a8942f635a8f23187d42c60858062a1571e0c29785d50ba61fc491750a7858e090a792c7f11e49330e043808b0112330a3cec3550f3942469528abaa11714a4301859b0ab9412e117904aa0b7047c0655059889629fa478c06b00da12a43028e7f11e1174600b85d0a0770bac81d408388962e44170888711d222d45a080830a912e462258327064a033410b8b9098b711c462d5049949629245238a4f25ce3eb631d8d229613466c5428a81149225e44f789b714de2a1c5478f870c76337c2bf894b16123eb281bc5290c06166c063855ca007007c08d4fe58e0201127e3c3d914913ee61758a509f5b466c61f8b27129e1eec4e84faba1b2290a7d2ca790e6e29fa7c4d1b315753e1e5448737151d3dde00b801b1c6d3d9e15182a708293d6e3a88e2d1ea31dcc3e54f4ba6722ac2401cd992112150c401415382a61f42799c50d0c0a2d5a78bc3eb07da3d12772cee515313c1611686e49dff29745178d2b142d3b6e27a84b497db2fb43d84bc380421b045e14ecda22a297a255c08f003e12ac0ba85da9d930a9c0ca806e909f213c0b04eaf8d5a28ea61acc3512713a96047903682a7180c0a94e9fa4ae175273fd25721ca174a733c28325920222726d0f70036006489b8017126a241c17585131ccd38b63a88e1a9c570d44113832c9c530d449264dc587d6) (ReplayFast.packedGroup 6 0x1ab453240d5805e18bc81781f11f5e035270fd1b10f310356172802f03e2195c31783011c3e3c8c06a916aa38f144c4458cbd115e11c47738b898216286206ac6570c5e0e641808e1f1e460b948e491c71712144c44588af0b16035437d8a7697130b9454e8a1d139a2e244f240d58a26222c4648cbd115e252c2388dc314fe34e406a51c78e021b2c180804d1c053c8e5468a81238e2a1c37d8d391d0e3c8a8e3d1c723931c0474351c78d9601348ddc7011c070d7c70189c49c3f297470f8a5ea3633b843d04e1f8a260b9444588af0b16296a3f4c2d51c3d07c601787e90d5a1ad40f8918594a2294c6fcc6fb1a7107c6356918503e231f43178df90df637f26fccab9231a370c1cc8df90f4d377655f83991bb937f61af82df1bde19ec0e78dfc83e307c452251ad97a637a438d41f18d5a4624380830114ca07c453551858d6a1ab485891778cda19ac8d49176a16319b433587810d6a1aac6bd90b114cd45de00b801b003224744af8906a16341548a647e9805e1fa48c2503187d640c23f4c62f0fd240be8e58d4d1cde230a58ac66b0cda46a487b47e998fa18bc17287e922ee46b481782e5162a42c28d6d1770c5e19ac33691a9226e144c65e8471234145de1b089d305be1c046f7867b039e45da4e9c66b0cda46a48cb47e9860231f431791ad13a61fa2817ca9d15262a6c95b92cb1a9624e427f82df0e022de46988766973f328451549d393a62a7454d92cb189227324e9c9d314422ac41cc8cfc93a70b9481789951416274c5638a2924f62e7a817c513205d1fa63f48a80a35b18bc335866d235244dc7df919719fa0e648d5cc7d203146a63c091a787d645328cbc0170036465a8d0c0170036006448c5197803224d28c2d1851489462e35f9054a3131c045815185805e297c31782e514ba144c88d8a5aa2d72a6c858d1fd14f93e1e16d8760922f1bec48b4b4d8e022d3258ac2e50a2640bc58a8cbc9c3f1c043b0488d8a3a11cc65e402f83623f94446802e90070134132402fa1623ebc0d88ac30362387c55b8fe51a7206c45458a5505ca2a642898889129a221c49c89cf140e264455e802f158a324c6308caf0e561ca473d402fa1623e1c0d88a8b14aa0b9454c8513110e214c49c839913ca289c01781e90d4a200c277875b1e2e09e270fc1b114aa3f941728a8b1532387c53d41418e8e1f4438c922d028142c60d88fe52312223635686b522d62af2418caaf139e281c4c88ac30be60e6435c86b70d5a144c3d3893f1272250c4318c5516ca23944cb9185161a2bec3ee87d91062223441690b1097e109c22885750a023d3c79b91d8a31306c45458a5522da3e1a8c2c0df0bea151a8bbc1df082d45be06f8546a2db2abc54c8513205e31f4561516b9a722ada3fcc73f0ff144e61ab9138a23b145488e50398f0a40e28b4cc411b5e1ea27aec33f021e04348c44e719ce23d72812ce71204943a661c90e887ab0bac1ea4e7382e639ca213c03f084d3c8623a8f20908300ac42049d587ca27528afc2f5249145761f291faa2b701b48d651578ab64c727cfc1cf1f3d454e3c1922ea273149c8a94d018bbe340207cc2d901f144ce1729214a25b163c94c43cb87962cb288cc77322d944362b49156a1f714a487d4f058d863c12882c301241143d632e916aa1cf024487349b5897626d2876c1bd25bd438e17a90e29e6310c4798502f85ca17cc8178d58a163144c64f86830d1618f40ec4f87836229a2766c73b047e475274fc63b1a69377e05492ce99a740bc9854be3a61624fc857888897473b345344b598d7e4e043704b038f52181c5ac41b183623ebc5d149178f56245c3d486c116060a9c1528d551ffa1da25d1c1b11fca1ea45acc61116061eac1528b098ed237642874917922e312a18acddf150106c67f283150f062e8c584835f1fca06c45ac8b0906b643b25accfe5036234e418a85af048a2d6453542458f0634dc72e93650e9e09125accb5914b92c26584831485a7208c11a826504c20b4c1214b5994c629b42f9930b127e250449c894310c624045bc88e518723bec93f8a670c821ad439b8a2f148a2de43dd897707b6279c4d7851715b2228c785860184de32ca18ac1b11fca0c543008355220a3a1c5ac87730eea1ddc5f190770c0a43d25f1c325064e08dc0c98e9e9623147c6694823845e31b2300c31503623f942d790af220a19fc743882314ae26545058a8d15362904514834702164434563927b1d1a2c444308395072e2e146508be3098a1802791cf87151d208e7f28e87215e42c469c88231502292c51a8a9d143a0f641cc80dd068e0c344298b652231208e7f290b11d0e42bc791912d13c629244d591cb145a294c50a891b01ba0d1c085882310c2230c09888051fde15d471188c108e2012a896cfe51d0e42c47918f870a2642bc8968a3d1426246c08588c30aea11c4518512d8732144c7f28e8707b22c4451286b50ee221d488cd1d902aa2d6c5d04b1181ba0d1c5884f87a15e25e44f789b714663f1c5448f8714360e64690834710c21f9c02a886f123625347f68b4526de14743e081f904da19343278ada9e473c8c52c50b19d0e42bc3c0905720de36643cd93650032005c18b801b068a432489b8fbf126a42c448c510d8f0239749b28dc48fd31fa4547510583623f9469c91048fd32a145198fc71436))) (q (q (ReplayFast.packedGroup 6 0x32c08085131dce230c579884e98a7348c53f484f909e2ae2089c78903e21ba417a84650ee635a40b983590e021e7c3bc81130b49209e2898c5288cb1e240f886e926a60bd43d6835927ca119429b8173104e023c08985cd1b4a467c83d80cd072612a496b85dd14ba37e66768863127e4772413d349002d17360b9853705ea023c0898da5064605f441385cc9b4b05cc29b80cb1b4a39ca089c0e70226032a232c78903e21ba49a982f51ad224b43ba930109621ba43d6878903e20bd49ea808f1ede11942ee862f104e0e4c83c84d50a7a119c2b891ed118535a658a8e7901124c0a62fc4a920f117360b9853705ea401466c85db06f212a4875431f8f1207c48e7831e875f19b46b4431f8f1207c437487ad05ea45ac37d8df923a6317c3bc86c10d8647140b9831f201608dc84a83af1f3e17349194f0f8d8224b218fc2f524da05cc6d2915f063e032a62fcc5f23de3c3c8f251ef846e1b828f2d07900de05ac8af51d39bf21ba48b586fb0f1207c441191d31e1e1dcc2d2879ea3a70bd483c907b064e08dc0c9915e9bf329743c481f10dd237e437d882323a647948f5c2350dcd4796266845709aa426c48f51d38f1207c43748df90df6208c8b58f0f0d56298c31d8a6714b61cdc8504f0f8dbe1334787516b8f1207c437487ad05ea1afc37d8c8f23624d4c370822f046e45ac9d9907900de0e041fc8827010e14dc0758e72a2d712a4787c45709aa426c4964df986b603c617a907920f60c9c11b80f100dd367e37280c70dc1225e834936522ee44da374ca5f112e1e240f8916b0e6a245c3748d9f15661e048348b3526ca19b42814d9f8e6a1bec39b8f0f155a323c37093530e321c6c281829f02e237548be853705fa37e441381cd26551ba63c481f1112e45ac48b8a5d14d628bc8e789e712e21cd428986cb14da18ec3a187371b3e299c35f8c8f23624d4c38c871b195235ec21f88c3034e37544cb8571014a22d43748ff905ce221a8b5c78903e245ac4a68a6319be29b48e7c78120d24d9449e91c79af619b43e751bba0160a2a8b5ca5d0a26225c4318a2f122e4ae421f91b122d6299a8dcc47326f146163c09184a3631bec5ba5185a0d24d947ac91778cda45b61f887cea2d71ad49f142538f0241a49b28253232e19b472e511b8bea42e60eb8684a1630fc40b88213011a19b46b49071896211927bbc987095e1d4459c920527b9094e1f78252912f1e240f89029112d39e62578749162a2ce40454897945e29ac52f8a5d112e29b45328e7914c53a263dc8e838e6a389a73cc5f312e226bc4f38c57889a304c31d8d230a263c8435682e311120f7c47193c4962b1b1462b48978f1207c43c0906926ca225c8348e5d07e22c5480c4df9811a05c42ea85db099e2bdc84a862d071e06847398dd5096a00841454dd589620a1c0434b15a0d2397463191e907e23dda371c1b10caa0d5432b86fb0f421b8c34a8693162a0b5c20b82cb0ecd2c563aa8b1492bf043c956449f8362195c24f81b10caa31f41aa865912be2a6c54a9137223e30ae16b874b1212106483b8dd50ec1257e0d886570c5e144c615895f0d5a29dc744858a98572aec53f86ad1cf1127e5438a6f151e2a0431784710d5a25e44f789cd131615fc4a6851d18aa1f5424f8c1893eb27d445c8a33146a06c431791c91bf242bc51e86b5238d27d60d888b90c5e3abc5198a350a2647246608a129173291451788b90df641c24e9c6ff175522e652f902f14ba06c432b862f13e907c601781f115162a6451f8aaf0a2622e45628035232642c435586ad0d6a2adc55e89d3158617cc6548c2b11863a0c3dc50b183e222e45628a5523262a64545895f8a26262a45cc8b903e22a6452a90b121721ad44af8abc99532e1465450b995162abc52a90b118fa2b0c2f9851305d6433421f8ddd0ee63f9436f50b198fa0bac55b86ad1516144c5578ac30be643342258a7a9bbb37749b28d251e2e45326eec7cf26ca3c5a5acc2351046437a4e9d38116b2031c37248b994d207c601781f113a622e485886ad18fa1dac85c8a4b149e4b9c52c8ddd14a142e601781f113a622e485c90b10d6a1ab463e876b0d5606c4317911b0df645ac54e92b7185627328b5c6fb0dc629e45608aad07b2316a88dca9515762aac1ec8c5b14ed42e635691d1150e1bec37150b18d6a1ab48bb81b09bbb292437d89e90ee630ac74f86e314a52c5637d875e93a7274c6ee81b093a706c4336866b0c5e274c58a91a9226e46842898e7985d6446a45cc1b1117237763808dfc917319ac33691a91eb107c652281f1005e377451787ad14ba1ab453286fb0d56298c45c8a6a9bbb42c40d841f1948a00bc0f88a5c97c7230c579cb85178e232468e8af283e306c40f8862f14be27d62898a6d131739e44e641f183e21eb451741f1836219b433581f11316367c4fa498b8f0229ac8dc87470f9a0fcc418c2bd0586262a0f8ca39217229042f98be2805f00bc06a8a8b14aa20c432c86550cae3d1401a81f11bba1ad455e8f2385ae1d2c3b04ddd953218bc2898e631186162c53d483181aa295454c8a8b0b5e37740f88c7d1061377606a8a55151645b40f8ca6901ab00bc0f880d51bba1ab435a91849bbb195c317916b18fa0c0435a8f23239246c437d8d391bb946c60268301237545ae35686b514ca1bec69c8a66a05f) (ReplayFast.packedGroup 6 0x77417183f7942628c451d810b08e2112c7c241dd87ee412477a411d82e2023c3808f25205633645a7811d0eaa07440ee900f0f321a743af46a1813e1a8432c86551af62ef4241c4830fd12ef604f86a10df63c9402686590caa35ec16a8b97177a05ac16a86fb0ed21fa434982c51d461ddc1c84b5b8d7e4d4a350c09f0d422d6c04883f90a161bec792819b8336495c16d8dd883371a949c781eb0baa066c6e34b5b8d422d6a627cb23050209dc9ad8088876341e41d8850d1cc12d6e04f8b5b0df63c940268d7b05aa2e5c5de860902d610e25dec2d50df601bc3f482332026097a5add1b1245a39d4641845d0a1a1a7c2d0903a8d431bec04f902b011e02340b88b5b0f322ef435087550d321d7a5ded1b1162a2d3c9168c8323c527d64fa8a2c97071bfc7434b818d7e49ca4f2c2e313c909160b882451fe92d3e58a817119b2084c0434b15811a023c8384b03846e0caa350c1711fea175491687790dbd091635084cb26f9044e1b18e18813f044c04f8667048927b616b876093a31c8c4e4c98d1396280c57e457d9312271c4ff8afc8087011c021858c813f044c5de809e8a7329041718a41145211961a38d2a82370d7c4aa409f82361eb4089809f036218bc3c1852f0e0210dc1ac804d16b229b491d8a5d009a2d644ec8a5b129a04e433b90df0462085c2328a6313b2252c5e385f3148a29943d3839313d9119678c8ab88237027c0d8862f2312046a21bc70113a1046e5368a6b14c627644a58bc70a724c2a07dc6c3189d03165a7838e813f29b43808b030236044c3c1852f013e0bd45c0835913a21dfc23280c51b5208c411391e50d9201ac21d843701f60c9c1c98a6b0afa18bc3ae928112711d763d391e10eb915f629791530bb51196026852f05ea19dc58a90df08ca1994334857d05ea24b46bd817301960a144e4446585ea2c5429786770efe119473c8089010e4d2a04fc11b14ba044c38089d11606298c53585f3013e25344318a651dc628ba04fc971135e279c52d8a65145e3844771809f0e5e218c3de8c2726a23d9248bc23921bd120651287231445046e08d8a6c844b037409a42118476085c12f411b82261c044e88917009a43941088481023625344a8886310ae23945c1862f0faa218c1128a6297070d1485585dd14ba285c51782e301ba34ac2a58217087e355208dc113023608463c1852f0d7e46c491693530422176c2ec932d190512065c18112844b120493e822489034c5452e4225a5761a143418a5d12e2296c50b8a67145e140464f81d50d6a0374889854b09021be208dd27f0c5e245c08987830a5e42ac84a8af723860f4c66c8de102361dfc2c682fb044a011a5c1c7831a5d2dce7468a4493a30d8c7c0491f8dfe439245bc2e30dd9046e6f18fc302361dfc04681cb1bad1efe145838c8703176c85685d485df48dc6704225885e1b7a0cec52f0b061fc42e941138f1207c411282ef044a044c63e8a9b07022a5488f822502261e240f88c7d05be1c041af8dfd033a2c8c59680230d8e2dcc3ba879a8ddb22dc3dd46e99f1a1e9a129cfcd193d08961298c5f04490c7e8168412844b044c3c481f1024e044c63e831f0dd22aac55893390f1207c411281128dd3144c129811306aa1e240f882f5074e0c9c066915d1c3a0c7c63e87bf1c160e241e9891f0be633b445a8b7913a21ba43768a7e93a33e2466f8aba8f7f144c1aa82f5074e31f43df891e92470f4c609491f957229f4374c6ad1721094e0898c7d063e1e240f886e90f020fa412991a926ca1f3c8bb90190c5e174428185f3112f348c8d046e9923e044c63e831f0f1207c40938bcb0dd2248c4e885f30c76225a491c92314752dce63e82df0e020d7c6fe819d269240140368e84924717cc4c489c715760b8c31d82df0e0239a45c18760923f044c3c481f1024e044c3c481f1123e089663e82df0e020d7c6fe819d0f362c8c596877512464014143822522b5247e18f811318fa1e240f887bf0dd1225e69185f3136628c453f89eb12ea315a3dfcc7d05be1c041af8dfd0f3606745918b2d0ee61dd43bb9349200a175403683a902e24ec4167876126a62dcc2e883d3119e220c39a863b089a1efa374cab9233a1ab453e90a10b9b0b7c3808dcc863f044c3c481f118fa1ba470e83a706aa08bc11b86fb13d237fc3b9915d063e457c8f2817319161b7c3af845701161d5218fc6fb046e08bc64791b1087e0c7c7fe875f0e6a225c48f8d6919be25344318997126a17348cb4d6992461734281491f923e17345b94897924a173480c46ed8be618ec3de86ed19d91ba60898c7d0f1207c437d83810f020fa412991a9230a37fc9b287cf22ee0d8431790190a063efc2f98b188703044c1c081130df631f46fe8fbc87031afc64786fb05be3a9c3b442ef8f02225a089c11314bd029e43188890a8a0bbc17680a6863f115c1c093b282270c7c37487ad022648ea62fc7811b4d2f2e7a58aaa95e70bbc3ee49c986460e3a089c78903e21ba442791cf0225213e17a86c7050e4d4c38d8749003205c41c7910720f111960b987791796317c2ed411388ca1de43b986e90f1207c417a93e51ad205cc08989c9050a176c25490dc82271e240f886e905ea0c7c3d684650ee635a40b9835902260fe49198cd907161774317839314ba213c8ac80cd1bf1213e3bc86ab0646)) (q (ReplayFast.packedGroup 6 0x6443e380930aba05947b58147079d12ae16882bd008a14a40a285d309563e8466488b712561dcc5d548b7857a0b442558529028a174c7d08cc9197e01142ea8155116e24ae752929c916f1dcc56490af0f1e24a4497886f164e29ac45b8a31145a28d451e92750e0e2ff245bcac900aa3a4c52244ab857a32fc022893d24750b4615e8045197e0a0429481450baa174c5918171261a12ac16883e90fa21f3c241cdeb090512ae2948fa1243208b498c42d18a5205142e982810baa05c49868b23057a011416891c10dbd0b4665f8529028a174c14085d502e24c3459182d109071d3425542d1857a32fc29481450ba617540b8930d02d62c8c02284ab094213ac45c806e850305146cc8529028a174c3f885d5050206763c2819d0b1a164c6f14281857a011465f8529028a174c0488cc9011a17549a187c70e9e02441f7816b189e1f4c3bb838907a2120c45b4145857a011432b866b028a182c287910f1e7a0af402286570cd60514305850f221e0a043a782d08d9303d419642818cda19ac6bd4145997e195c336866b0cce0af402281451e8a46dc495845b13d9051615e8045028a199c32b866d0cd618bc36482810fd227f2364c2bd008a051433386570d9224f422c845b0cae19b433586670c5e27d44fed137002e468400c90f70a0611c448e8883119e1e2c35a8929125e249c59388d91f5127d632b866b13db143c3a7875e927b14a4049855d0b5603a48e286de8d9332fc333862f2346282c3c5892f124e2c9c628893c828b32fc15e8145236e19b415e866b028a3d1402286570cce14a436480fb12563b6422c909b011124ae29480930aba16ac074910b0dbd0a063a789ec828b0af4022814505021b263e187730cae19ac7624281857a01140a287c30ec232fc16a9244828b199c336866b0c5e05141f48d930f9a44dc8d0873508e224aa0a2c529028a3b648b3909b0502116407d892c85030af4022852905020bd43bf86c9212e1d3c26882d50ec50a060b582bd008a32fc33386570cda19ac3178ac90f1e24bc4938931164e31444728cdd257624f4140850f00de117c16887e88503115424182811c6d051615e80450cae199c294814501f6024c2ae85ab01d23c3c36f42d185a21d8a49ed19b132a2a6c53e8abf157211c46da8c3f1f262da460c41458cae199c15e85292686011465f866d0cd6024c2ae85ab01e6051c0a2893d00de24f42878ac90f1e24bc5938cdd117124f60368483122e0a0617d8019050247a41c4492b9f5232b2116c22d18d91b26336866b0fd2006436448bb91761e2a48cd0a50ab922e616d8762916f0b44418c50f0ec51fa6335866d0035044e2cf81128f9314a43358751095e386c2ed86c518cd1efe00b801b00810d6e2cf835b1596031c3cf44399f421c7215ece01239e0af463186570f021d1c3e693651c0220c421c42bd8f024d9415e44ab8032480215ece01239e0af470087810a5210e462f91c707e61f240e385db199e0e0221cc781166a1f3433683f2857b10e43c08d930e9e453415e84ab0ec214a43b280c70a1e159426592908957182c79444398a52180c845865713f90ebe2ed85d3032e12aa115c17107e219b4046808f075e1a8429a82f50baa10e484a87be83df08ac0f746e39a9e1ee2350d1bb072113be2d08112893f2a3c5cf8a9c863b05cc18e8b2288732bdc21c848380d624aa1c1c27b071d0c7618e8d60842b02440478535261a174a0d8c2e31475027e04f82150cae06c4814878120ae0fc41f7838326ca318c8f492028707027c10a86570362415c1f88781206a1f2c1fb85a1127a13d4277903b24ae0e0c29a920519063c121c1c5db02e60e0c06a877e87ef1e0475143b188e2257215dc7011e49085604f80230f06165468a40d58d821b0c0454023813e1e2401180d5036222e44fa862f0caa19641aa86e3093e292c5248a59148e43dc52886ad18564e148504023813e008c8e4804d0e020852123c50b0caa1d9c16e840724ae1a92120c7011c063c94026421586be3eb44e241dd8ee640f208ec2bb0ec1008e04f87011e4a013401186550cb235ec16a811d06b21e84131869305921d9a08ec09f0e023c9401186550cb235ec026848305aa1c0481581dd0f321a4c3b44023813e1c04792804d2056008c04682d5023a0d64131826522f209041188cd90112495c9ad411d804602342418023013e1c04792804d0d4240ac0ee879b068a0b540468091013e1c04792804d0fd21d2c809811d04be0b8410b919b250e08548a24245a2462a5210ac513110e214c77f41dd85aa1c043bb811d0fd101763ba805d0ba904760468091058a404c1c8838904be05ac84e4023813e1c04792902b0d42047417a8da706b21dd43d081dd07f233646d48231044e495c9ad8907004624d448c83b10d5a144c5c841dd82e2175492b869903370b6c3b4411d813e1c04792811d07f235ec285819a823b1c0404f808f02e204740e081dd0eaa08543af850d0d324df210ac701048a3e1c92b41dd813e04741e981710e023c9402686a103ba1dd43bb85d51cfe0b6c13f87690ec20e3c27f86990e6a0a9c3d0825f068a08ec7708a5d14be144c45b83f683bb2c5404f87011e4a1a843cc879b068a077416d824d048e495c73f8b231fea3e7c3bc877d1baa08520eec09f07a605c43b484ff0d3217542888a5d14be) (ReplayFast.packedGroup 6 0x17cc17590cd19a610fc8f540d594be05143d6804510ba48ec1b381210cce298c5358a670d6a17cc4958345159235144118b5905ea2eac11587bf01e21dcc3bc84a101a924ae4f389710f1e2e8c49482e3170a2f1c3d3905f1255118e0b584628f5b31f43d64adf924e314431e8adf0b16141206ac77f01aa176a3d6c7ad14d103560b980d4917308d41ab83248f5b299c52f902910ba2bdc35a85130f1e249c3d688b895ef1eb456449f588ea27d24f6c6b513d92b9e171911495bf24c4472892718a218f477381ab0d11264e01f803b132626ea4fec0cd1dfa152a4fac6391efd27b65498a4f0a263992249c03f0076124c4dd495f94f6112c55b492d950a2b7c5554121828a027c09048b7916e1e2a495c729222d225e37087e9846601ba19cc3390de919b631e90848243199c3a780451aa60482335c20d0471199e45d866d0cd60b5400c87e9002e140c3339137028a18bc692892b20324a540a291970032005c02288970f16220c01b8929124e24c45c288e5132e33b434184ff12be314420e8f3f123a162c496495f8e8e1d7a496c513125224c45c2891b11ca265c17682bd1cb524ae16a866d0cd631f46bd48bb828a027a26dc5f30a2624a44938931180a2e1462888e51b0633b47bf8ee71f621a0c34284db117524662898929124e232462886b91efe257c77342d5828a027c16a48bb835604945fa48b9948a25dc51742d5808a1d3c16a8760916f249c8d1819d194922366608a2690bb051452e47c9950a29d42c58a928f8f097c132823b068a42dc37947538266276a29ec2db05510b3e16785da84c3097c13082d906c9137e9669368898b306c55c44ab86924dfa21dc23304b90b3e2788435070105d603584a5010e05d215ec4c5097e1a0a0cecabf0d5e2ae20a9c92900aa34445174145895605143a382cf033a054c15e85290c0621744788ae5165a10ec3e58f450ee6399a255c1450e8e0b3c7f2888d028a054c3a38fe50a52137c04787c70875120e1f587530fa10b3e0ce8153028a0af481f81e309060b3c1d7d0b11e8906760a98145057a14a40ce860310ba2b9459685d309521d1c022843b0f961dcc65a853d1cce46b20e2ca4714a2053c525419d82a6051415e8747008a12ac0ce87c9075e1afc6478b7523de2154370871b038a4da47338de88f9314a4047843b221e182c774850f0ec60a7415282a315f234f404343af833a12ac0a2874702a614f488787c91dd214a404884af075e022c38e8d5d01de37a48bf419d828a1d1c15e8045095622340a9852909be023c45b87d30ee610ec887860b0a1e067438d443b965a10ea45bc1450e8e0af402284ab111a137c0a983cd0a520fb40e385d50bba22ea446c6bf191e3a9c370871b0ec60b546f444df828a137c3e448398da6121a3e4c4ab057a01140a281530e8e14f43e3c60b0a1e1d7a29ec529165a41f43e344dfa6921dcc9b244ab857a01140a281530e8e40fc241806d0a1e22e2241c751095e2ce43e4447f9526053c555443b8ba636742ea431da16235ea167c60d15cd0ae635b888c82a705140a982bd0e8e01146df428184ce4b520c8d2d306e9054e15e815314d105f67d0845f0e3a13440c8415382fa10fc333862f02a6296a0bec1450cd6195c3a382bd008a0a04333866d02f90a06887860b0b8a143c38e819d853a1d8a0bec47f0a7a0b3c6bd817d0111064615c876282fb14a448c809282a7297c3c5892f18ca19e45aa810f8f16249c628892f164e31942388db51f26326c2438fa90166043c3b584df17b105160a2852902fa180c2e987f102a61e14896415382fa067429481450c06174c65f885d057a01146cc828102a61d3491f819110721f1c286875b02ca0fb40378415077222da0a9c5290c06174c0a987d1048e3322168c59d1f950a066cc83e902e605c495987d10f9e4c34241419d857a29a4294814502fa180c2e98cbf05a23f9418e8edf033a14342858cc9096a11b40a9843b00de1cd48f7919b23ce24bc593930f19ca1c8c140431d85a214a40a2817d0c06174c42e819d0a1633240a9874f03221a8c2ce8f9c85a305140be885d02e214a430185d3033a143428584b5261a0fbc090419d90ba180c64086a50b3a4e3a0bec2bd02fa0b443c28ddd03390b4615e819d008a0c74887860b05a10c7615e817d028a067418e8d99008a14a449585d2863b0af46ee87771b320fa43e8874d27c1067615e8a6902fb051429484ab0f0a27b40a2817d033a3f9418e860d125a29aa4f6cd990f9e4d941f6934a8957067430584ab1fca0b4488744ab863a05140be8fe5033a12ac496cd65125924f616d823104c924b6305910f0c1e177429491a30f4e47bc11b86c30d820e4c69e8cc289570674306817d14fa12ac55f48d989fe32ea255c6b5153611c452b8ab1141626543c58929125e2c9c46c8c3e863b0674306817d1fca182c88785dd11760b4616e8b0882fb0af40ce860b221e05140be83e9008a0b743e8874d1d0905f60ce82d1057a1834305910f028a14a4022923b08b208b44968173063a43442ed84eb0ec60a74152817c85a30674306910f057a011491d82330dcd0a0654b8a79029e2ad20cec1450a52174c2ea87f1033a0af402282810a5205142e982d1095624ae4958cc905be31e2495c529028a175415e9343116e071c3e348b7997e14a42ea87d10e9a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0e68c291c6113de3808ebe8177149c3c18563228e02ec00f8b3b09ee162233ac46b08de2b6a333c5e52171195e8438aa71562177c546454386920b8c81344b5a08a3e6a250d00105ce1cc4241c6bd1191118e52c8a4b149e28b442f8a1488bb073418e4445a4421e3a1d7c6c50e350c7633a802f0cf50b5607c806e848f14542898a9083c741dc8a8806e835b090c164876082eb085c5e186ab0da9052e1aa8e34828b1454554414193b231249854121835a3dd206ac02f14d9018e5479059157501764af8a8a805f22ec06a865700ba3d6c0f1806301aa195c02e814b028a04842508141005e28fc3ba88f11e2e120c0ba8f4483c7018c534412180c604820a0c06300ba078c1d7406380ba035432b8f5b00ba035432b814b028a018c2418747258e1f2c2a183e90ee60504490406380ba035432b80631fca1d1c3e590890fa21dcc1238e7f20aa0fca123c99f0ec1018e250806282eb035432b8e7f03c241dc16c84148297035432b852f0f0a2ccc25a844481470584967406383c60c7202ec0d50cae01743a687d100c63f941238ea480c7018c02e93650e9a0354285877508c622ac25091b680bb018c16a80d50cae3d1402e814b1665017603182d51e8a01740a280d5005e28fc5348f1703c22dc2031c0d50cae018c7f280a30e9a091c3e840a38146035432b8cdb00c70b5406a865700c614bc3c28b3302964d2a031c7ad01460b5406a8175152e247453383ed03c21efc533891d01aa07841f68a5305d6051454482df16e209e40b78a3d144a042c0318a7882eb0b540ba8a5f226e03540f083ed028a2a0416f8b7104f2105451a8a1d07264c9a19cc929193905d605182d50f5a051406a8fe508ba1dd40ba86670d520fb40f083390f7f0d145e7433986721e3a0bac0d50cae006c00c81748d533f940a28a49028a474406a8657116d199e5228a5d05d6144c333445d88ba27b435490f71aae006417587bf0d6a44541a28b8693db144c52282eb0ccf246c635445da32e1aa452e40a385aa035432b805d08ba14bc3c28b33014634da22ec05d05aa035432b845d123a299c1f491be88c7035432b846288bb199c06a865705aa01746bd83e90f9e1dcc3d681450036011439185d10dbe3ccc22e466781aa011433349878e521cac3fd491d8036005c00c891c8f5b0b5406a86570f5a14bc3c28b331a6e052c051d34b166e13d493380a30bb6165c6f148ab879a0a8c3b247ad8942051457b82d509420354022805d2032199e285874d0ebd118e92b85d308c6175202ec0d50cae0fc40b8917700ba1dd430285d4896b2ccc1658d368673144c35a8929125e249c48d8b2718a20bac523847106724d52250cfaf01a90f363b98d9e87031abc532427983be09e206ac8bb01a905d600b8381213e005c0ba84b4879722bc2ba41219bba29a206ac0d50cce1e145978120848b10fc2a5412181aa1e14333852f02424d2c12283cd0f5a072c85883cb08f6028a1e6c667079a091633380d5024214bc3c2934b0f9e052e29781cb038e0b3c05140d5828a052c0f8814b01aa12844558751048a261c4f687791c5927b62578751028a2b9484a90f0925705840fc837491570514333812101aa052c25089ed12562b7c7f28ae711560fb487b80190a061efc4dc90c906a22d62573c6671b8a4b1a56fd19707da4b1a4f6c0d51256128452f81451fca297435f8a6b14c632a4494878f17562b22495c1450296048442e88ab07da24867268cac9157035433392c690bb297c52e851314ca29143e2c2eb1c8d052e06a81210cce05140a59029075e1d442578b39240a481c2ed909502d605cc03789210d8a45ea0a5c0d50cce052c45587730eea1f1442e84af24c61c82455c0d50cce3ddc42eccb70297035442e87731c5a2174250866701aa05140908747169e40643ba87730e3609fc802814b22f618b242ec66701aa1eb63a387d28943035433383cc848b1dcc70d40d5828a09140f8824501aa048433383e91bba1dd43e8874d09423d12122c0d5028a1eb4090885d1fca22ac5408a9315362a5c52589b9146a24ac12248ab90ba3f943d680d5028a04842d78ae70a262bdc57c88ab155a294c4dc892b147922ae455878a936b082412148ab8a2624a44938931170a2f1c47f89ed18a223945f589970be610b44c98ced0f4e1ca4395818b0fb6016c45588a70d6a246c4fa8adf05c626d456c911704da1cec3884af9a3361e2c49488c915f20bac5294af991921c8c7dc4af7957e1ad46528cac95cf199c7f28121028a2a3454491d1149222de3918a87116e24ae16f8b7d1046090a45bc14505d628cc9b983990f1e24a45e38055119236fc3d38b450a22177410b85d3247e1b9a42ec0d50242199c1f4885d0f9e1f443ba874d094244da42ec1450cce1eb406a812707d23364090885d116e01143e787d10ee61dd43a68ae70dbe0fa43e78777028a24ac1d38ae3071205ac7058c1c95cf051466485db0ba605ac841492b8be6144c8cd878b12522e146768bc7119224ac3d38305147924ae4648723036122de1f481210cce1f3c3e887750e9a1284281485d87d2048433387cf0fa21dd43a69019094305c402e8381094a176a1cac7fb0d763f02134c34915cd08ae57d87dd0fee20b4134839502c20dd206aca69028a1eb402280d514ce297c52e8513116e29ac35a8a63148a) (ReplayFast.packedGroup 6 0x544948bc71c2e24c447288cf110600dc94a87a7073e1c6479c87351b71010e00b801900363d6433388db0af6140c6368f450b5a44fc3c7892715d62de44948bc7119e220c01b877b0efa0b843bb82ff2356385c021801507be258c9a591370c76337c26d87350ff224d465a891c80871ddc3be801b0032005c60987bd226e18bc02149639f7e24c4472892716f2140c00c801b002e011c01b8f530c5e0c743dc87bd17820adc94a88b68ccf15ec2818c6d1e8a16b489f878f124e2bac5bc801b0032005c01b8635176e1ee41e982b705c600544e688e70cce3efc1ae8963124a0eb463949638c6a24c4472892716f224a45e385e31c2e22de77d888f97ea1a12333c2e318da3d143c7892716f22bac00a8bb70c6a1ee415b893111ca24a45c280190036005c4678883006e3a54333893523423f9c75688c10fee2f5c80c85e3073e2f3234ac5df0a2a2e3a2d6cc6d1e8a1e2c8d0892718a224a402a8b85005e39ac2bd85030032006c00b80471ea6342c89b87850b5a3efc5e089350bbe14542a2844b0ba20b7c37e8c828b5b249c628802f1cd615ec2818d0b226e1e144948b8518da006c00c801702461a5449a85ad0bbe3a5428a8e210a8e15147ac877d019a112c45b906c8d2b249c628802f1cd615ec2818d0b226e1e14293934b0c5e24c4472892f164e24a45e3801b0032005c441803705be1a5448e8ecd17ae40642f187a70d0a0a6c0eac1d520491a5649888e5005e39ac281874717ae40642f18eb30d0515ee6368f451ea6006c00c8017111e44dc2bd913f21ea00bc3c28b9d206a258c7358043126a239c2cb851521120bac7df874706964bcc48e457b8032006c00b888f226e15ec4b1858f126a46846368f4505be233c441878b125223ac5c280551906011437e8e6b120e1454356844b11922d042a182990a8a4abc17685e7256115ee447913718da3d1416f801b0032005c0208f530c5e1a542bd878b18ee249c7df8b7906961ee43de89cd0e6a0f4c47390bb190e105480c839322562e465e685dd1fb91a56447913718da3d1416f801b0032005c0208d570d2a174437e8263068a1e444948055190624d42c78c668d2b223c89b86531cd61ed48d08c6d1e8a006c00c80171722165c2c786951f7e24d42258515257a3d645d48d1b16e12e46356888f226e46846368f450036006400b80411ea631dc7108c671f7e14443be893508964af47ac8b4706a22e4480c8393069617a45e64ca99b5e1eca447c88f227e00bc735851b1ea6355c6368f450036006400b804105be46842388ca91eb20d4412d8cad1f7e0d2c4128cb8995b0d440f492d106460522654cca90036006400b86fd120e1ab46368f45111e44fc0178e6b0a361a36171868c99530b7c447913f005e39ac28d8d5718da3d1400c801b002e0104131835106ba3d647df810b234232966b68cc71939223e8d08c6d1e8a223c7358c9f961604fa447d1a108e231b47a287b50036006400b80411aae00d43c5892f124e2c9c5758c5105be098c1a8835d1eb23efc719810b1a421edc4474c838036006400b80411aae098c12f834506a20d7410b8f591f7e0b8c69540b985ca146c0ae8105019e3fb405c885a99032fdc3228e9698f33a5445f87ef0fdb1fb44f24c6d9af6006400d80170082355c5d24c6b9952230a5d2c7011749319e2938e20916f08d42e843698f1624bc59380190036005c0508741119e220c01b8e1106d217dc45b43699c22006400d801704ae1e2c49888e5125e2c9c4948bc7119e220c01b87230f4e3bec48e829b0e5a028456c90251af61f6c31786351c2e3e9c46d8f5911ce0da481f42578f1624a45e38b8511d619fc00b8019003624d494a844b0f4e35cc2a58393019a150410b83091eb2095c1964c578cfe005c00c801b119e220c01b929518d21ef470883df0f1624a44988c05178e23946c187a71df64602627c11b14d526d64da82649893068c3154c2b89a213543524c1d980a479a5ecca8f0be62b1a5dfc99f1f322a9a5dec0db0a8d2eae3b7834d06192e8e02f8560973f0b8c57588870b920cf429185211ff52dce0d186c516e52df60d186c50dca2dce26a8431204601ba1b4c35106d12da64fb802f141d12d65e38b850a2a25bc2a2829b0316131c3fb87e300b6205c449890d16e62df4070830516d212d44644b7d801602ac6794b73970a14542a284c71166112c220873116d2038405580a911921c2488e4b69970a15142638b0d09422bea270c00b015244747ed84e109392d6631a87b896ab428c61f462989aa18a259cc59b10192cde18c8a22940328044614b2d91a224fc4a685b90b7639c442f4b239c5e2b1a58aca931536178c5484af994d6178c5304af79526144c542495f9e1200bc12343818702299a123c95f048e2a02573c43314892b965508aa70e462a8a56fc9ad152127b64b38549133f29f42258ab892bf091c6dd492194d617a452e48f18cba1a7a45dd00b20e60e2a455c93f11a227344b889e70bc6146c2dd85b910bf1e9c25e8181222d1efe455862f167604043df930b0bba351c0668b73177e217a3dfc7bf127d22ae2c88527115603342b085dd028122de2fc8f82915727644a6885714d6217e8578a2f061a0e6452241cd839a440a3dfc7e716e51eb67bd8a6287070bec1c146a9a53601ba33dc5910a4e1e0c7f18b3a839b)) (q (ReplayFast.packedGroup 6 0x1dcc4e94d1b8a624a22688c2f505f243e421880869a1f1afc7484d098cc6005a679c8b110e50bf617e808699bb046c53643cb8796222a66cc59b1c3d334e3a4874b002d333e17a838e998f1de4299c71b09ea1c7a298c5330a62021a65fc1cf002d2d3607981a30ac122fe54787ed8b3e3a3a3d6c38f0712071c1fc46238fda027c3118bb1197e1eb445f8b4d0bba027c3118bb118f3297c5178b19142d2d363f6809f0bba188c5d88cbf0f5a22fc1238701169a1e0452f8a5b145e2984536813f05c6348c461891b14ca098453348bf94ba10dc5318a2f14c231e450b47ed997e29723d6ccbf14ba18bc3d687810f961f3c16583f1165e005a3d6c09f0c462ec471f87ad15522acc521843714563a5445f87ef0fda28aa3d6c09f197e1eb2661c63514c532fe04f8bdb0c4532ee1718252995b065c0374c838b362f3c2b08f2b01db03b40434c77a2560e2a232c2e308c925ee28a89670a8a324406d80d112f52b36494892f124e2f1c3968b2716f21e9c050872f15992dbe1438b6e98cf1d0c1ed87ba98b31adc75b4c5787da0fac00b4c318eea41325e7d0ff22692f0637086df046e116c0374b8f81ee18642b04b878946005a05fc77d017d2c3e3bb8324936b0f9c1c4462587ce005a29bc06f0c4a0b6496845358a6e14d404346a9839e34222ffca2b153a343c54740898a3617fa043c0870111022e1a88e3520ee1aa2044c08b0112005a4b1c5670aca149c2d5495b80c64662265c4cb0e3124d689583e7082924961b08f80922f1c042cf804d136a098a483cac30dc62b12473c2eb1495236e31a8e1106d2409246ac65d0fa1233e5bc8aeb139a15b4746488396ce2762333cdad08bd17fe3228c59172917464578bf68b5b086c0048d8f0616062c7a1457b94da00bc53045038bc61dac74e44e58ce219bc00b440d807600f404043698f720adc3de431786ba2f3a169c6ff1bfd0af642587d902ba4b3a130c6bf04af1ea436f84d5189507b6817888882f3023c0bc905a80cf2de44428066808f22cc5bc806680871e0c818903918da0fb43388e5c80830af42a24037984e1d0427286f6806b086c76188c8803712f42df401991aa13243fb85ff053230c200bcd7b18da3d1400d8019002e15ec28185ad227e00dc5a390190f1624a4493805516f200d447383a71b92241c02186350082236c3dd8723062e2472021c01b0032005c01b803511ce3724483830121c60e9c021857b0a0631b47a285ad227e2d1c80c878b124e2de41a887bd18ae0f4c71a81ed11b9010600d8019002e00dc01a88e71b92241c2bd85030b5a44fc6368f45168e40643c5892716f20da48d0403598da3d142bd85030b5a44fc00b801b003200dc3c5892716f20d440208d5707b22edc46d8035170d010e2bd850318da3d142d6913f002e006c00c8037168e40643c5892716f20d4402091a10086239c57083d91d760da45db891d0ba2236c6cb80c705a5010e01b91a1002e006c00c8b47203215ec2818c6d1e8a37249068257120d00de6368f451eb20d247ac857b0a0631b47a285ad227e006c00c8017119e220c01b878f1252249c5e3805516f22bac33388db05c6010c402804711ce09841d483ad22560e4c80c84b90616279470b893505321fdc206891d0ff21eec3dc83df0c7e2302206d10f0a5212a481f85d90c5e0dfc3dc82ff8e6a1c72130c01b002e00642d6913f1eb2199c021804711ce236c17f8261123a31b47a285ad227e1e3c4938b79125201543dd83178b5a44fc3dc83d30b5a31b401a913f0af6140c00d8019002e18bc31d91370a5e4d2c3bb838904fe0b7c81f8c83126909867ac804305fe006c00b80190af6140c2d6913f0cce31b47a2878f124e2de402388e711b6048c0208d570e061eec3dc83d30c5e18ec89b852f26961ddc1c4803505160a7c13042ff8b5a44fc17f873712390bfe2bd850318da3d142d6913f0f1e249c57582e31c26006c00b80190cce011c473892911b6201402a8c05119e010444180371aae0bfc3db82df18fa00d480c874104be230410b830b073e3d948d042ff8e6a31b47a2878f124e2bac58e91370a5e0cfc081833d100a2de400d8019002e233c44180370f7a3004317934b0ee62e4c8898cb51269011e6368f450f1e249c57582e3100a2de4494886f00aa006c00c8017119e00dc5708e8d07b232ac71e8e1318022b64415884b1e9e318411e83771b6e0a4c13940439eb231b47a2878f05c6005c00c801b125201540208f531aae3efc021835d07260c2c1868217019a096c20681488087006400d8017008624947ac80170032006c3338c7d11b5010e7df857b0a0631b47a285ad227e1e3c4938aeb16f224a47ac80190036005c02388cf006e3d4c02183d30f76304c3de8c01226e18bc320858505c60cf472b85930dd6260c49a40438b5a44fc2bd850318da3d143c7892715d62de4494886f00aa3d6400d8019002e233c01b82e3002a010c4738317122e2b841ec8c5d061a02a44ad404380863efc1ae801b0032005c0208d5707120bfc14582d9053e096a48bc01b0032005c47383171b6d0bfe00c801b002e010c7df835d1eb2199c46d85ad227e15ec636804107124ec413f84b909520bfc35f8035122d0bfe13f850318da3d143c7892716f2006c00c801705fe14a481f877f0c5e34c458742ff85c61e3c4938b7915d6) (ReplayFast.packedGroup 6 0x1fcc3fb84c90986152c24780dd00912f263c58bc91925353610d86d49a1b0d24171801498d71d045b5469583d20c5a338c275040d118e3688d8684a719dc04341f1948a291c2318a49013e293428a867102921bec52b85e903e22f147438a4b2486285402684710aea230c5c28ca1123e28b20f8c67108c6027c5268a490292295c2f486fb0a2a293c0f88a15138a16943c189e90f3628b48578253068a1a5435a82171a1e294a231c46306be2912626c5911b95118e3388a470dfe34bc3d08ebf0f0234942cd859f149601342388463148a2ece11d8ba4965b1b0404349ab8bc61f82338ca451c0219c23f0c6311a1a342a3dfc59b138919c633887bf149e166c3f047bf8f7e291a3f0c9c514891efe3df8a4b14b218ec52886ad12da278c238857f0fc229640a48a5714a21efc52586ad16aa1d0c31d857f12da278c4d588e3129a360c7558e111f051efe0a48a5714b219c421bc5910f06052421b8bb3023636943df4671813e29343388a59189a29445248a15165a31ac6a68a4498d714543568c6b04a5353680a8a4b1d0a291a129c25314592cb652785df0c6a291428a86ad12da278c4d58d4d1c223f9c1b488070292029c52b88e3127e360c73c8b2d04a742bc1294d4d8c6a177c28a894d1296254405388b3130623944168fdb223639840af4c4d813e19c45248c4d148919c6528809f149a29240a48a570bd2291c22587810a2a151439188b514a631444428c630e8e18bc3e685b91a9a124471d8670989b2934528836114b2291c7428c4d14953a163228d2318d717a40a48a5683e30d8433f878902921bec52b8e8f1bfe3e043cd8a470b3e292c0f88e3f0ee62924635858a9cff167c3cf4de5948e342c525427d843609f4800450596f23842228c4511bca1412270c5150b7616e4270815f00f6127273cc5e90a2a0c044b689e30f4e1c8c3968a53222e062c0c08547116a22147ed862f18c6296432286351496405452746718cde19c487b4e758b1e1a8a1e2c3c5045e03ba739c5fd01b6169a5cdc5fb098e2e6a733c72d248d07660d781d89ccb19040d786849cc319044b544b5970a12d44b34e5f9bb2005a13ec76b0ede09f2729c1b50376489a4a2c94526dd39360f086a49c8f16742b080fd01d1320e077877e98971ab46254af180522bc25cfc349173d22ae31d88aa8f8f1ab43e3417d8e9605f2296c0ef190514ae29a9218804700bc01140fd8a563caa077c52b01f9021e077808682cf059c043416d82da021a072c0e5010d03a6074808681cf039c043417382e6021a07ec52d010d02f605e8086814b0294043401f803e03f20bbc01f02ed007600e81769c87286c50f896f145138de4908a608bcf14542f384491ae538be5538ab10c622a6a716c2fd187914e629c8a8c9c43298428a8a5c859b0a141664e1d8f0213948b68c6c971315cc64d8b889907186464149a1934226f40434e1b97b22aca70cd27b24c905a60b48086960b144c582878e9c17144c5f84b038ab62c0c88742fd85f60bf226dc92709b62de41b44e03830e063c3424453873e114a6fec2e321e537e60ad8afc95e316ec2dc817f083e2bc2447c63b116a2e144318b7917e223846c18db306d2223a6f5c3e908253086610830a9bc31c8c7c442c18e02027c2cd87a1013e0d8c1ac82c09bbb3c34559435b86b214a41ad859f01ea42043bb921326260ca26ebc347144108e611c806d16110b0659c908b0c060b026b1cd630d1137561c780c50515331e1438cc69b9b197469b48f3916623ca6e3c66f0e9a34da6cbcd97155937166d28dbb94ba285c5178ff314c1365e6cb8a889b531bfc6374da59d9228ba6cec6351a69365e5128aa31d2a28f2625c4712036326a61ad0f314612cd630d83c091cf191452f47999542145454346239436145450f44099f8e2a3a0a4c70102910ec628d83b0857f023c04687548197032c04342579e3a28ea127c7cd039e1f2a0f7c017063a1d3c59a41ed87da10520a2c145151d05e61ec9228829310243c187810eee1e643d487ab0346177412b81ed00da2cf4869861b0c22187c26982470ebe0afc3118b4717620d643d08179029207bc0f9808f02861d545e1832882f3296455d8a8f05d630d20a4c7810f061ddc3ba8bb10f52184430d8e3f168e2b9c39a87c1129a187c12382570292239c72f8a9482933154431835917622d1c3d4861f0c22091c30d8e3f167a1eac0d185dd0ae615c408084671ca605240668ced14b9052615f83291786089c1278755010e05240bc462385be068c31183c683db10243c187810f521eac0d1825700de00441e09125054a2b9c85787690ec21cd458486170c0e1a6412387a11dc207b44a687c118961ab446488f514b6053c52f4c4b9fbe2a820f6d0af03d910263d487ab034610223ccc7a90f56068c3b984098f32102403782a50ed21a6458444098f36068c03690d30c36187c20486231b4e0f1a12bc6fb1896095c3b9879b0f521eac0d182a500de13541268d5484af1bec12b4c4b8df61da462586fb0ed21dcc3cc87a90d32434c5844c4b9916312a08ec2c9023935ee34b92709ad30b5c1f584169ac3011436f4d578d72232410086f49a230bdc6884cf386ee33cc2df4d53946a390c31d802f1485353e1ec86ec9a7b115c0374d318dfe33ba17cc2f705f2021a075c0eb010d34263308d089a4b))) (q (q (ReplayFast.packedGroup 6 0x1d8a242c6f1090a0d2c09a437d81f249e41c387a30f1624bc593893111ca075439185010e5e249c5758929178e466c60a8e9d005e2b940588ba70f0a06ac3178637206a476c7d3837d13921d343e883d3069608fc71e41ab9d3a30548cd80f9070e1e8c017878b15ca02c45d3878512522f1c59487a7072624c447286850d06074c27f81ab206a2ea40b74501870e466c3d18c6b08de14048d286f1005e13a4594868283ab466c3d180f9070e49e43c5892f164e4e9449888e512522f1c60a8ab50e5615ac8d2802f15ca178c3d38b7b03aa01ec319902496f72ad43c5892f164e3b320eacab50f4603e41c392790f1624a45e3856b234a00bc57285e30f4e1cac8cd892f164e4e9449888e5182a2dec0ea868496f71e8c07c838724f215ac8d28e9d182a466c3c5802f15ca02c45d3878512522f1c3178637206a3a947d391da8ad72ad439589ff0f16249c5bc892f164e24a447f8bc72336305474e8c6b236633546708d3518c23344159846b1ffe3ed47d3856a959b0b7c6df87550596105a058c6310bc602c21bec78518ae1f3a0d5c62f01f20e1c3d1802f15ca178c8cd8c151d3a49c42728ba70f1602c6494892712622f1c62888e50f4e0a6c459851b0ae6380c342842d119216ec0d580b10fee0dac8a740f985be03e431792790f461e2c4938c51159a2de48d287bd07a61ee439a87650a1a1a5c7608415082e11841a2837c959b18bc3d1802f0cba2b946bb8ba681f3466c3d180f9005e366457292790f1624a44978bc7164e0b7c5f4801718ae07840f687d107261cd43d3896f187e17748a08e75174d124e3958d3518c23ffc67040f9973e07840f38acd07a60b7c3d191a509261e248cd8c15009a1e2c4978927164e2de49d287bb0f7a318439a91b3140636fc3b280450a1a142c572806f002e2d8432583e501f205bc6e54acd85be1e8c8d2849309021e248cd8e9d159a0d141a6841108c20e4c83b83a70a1a476c3b287690e6a011457292790f1624a44978927178e2c9c5bc87a718d6319c3dd85ef07ba3a92566cb9f03ce07843d191a5092619fc8cd8c151d3a2dec286850b00de3b0493c804d002e0a3c2308793055624a44978927178e2c9c5bc8aeb274a24dc70a8a03156a2b341d08d0d1d2d2b364978b2723361e8c8d2892716f224dc9d28789182a3b8c0228ae5159a3b7c6624ee385be0474502825e9dbf1e8c8d28c1507c22b3270ac7231a6a1cdc6308ce113fe30fc0dd8fff0ca2370e2f78e1496f70b7c3d191a50f123a743b287690f1a1cd40228929124e362c5729279178e2de43248b7b0c961eec5d38dc30d3e17743d3839308220d4423083df07423a925cfc2df173e105420b8b7107260d14230837d0d4a376e2ee8bcc86fb124c240839305c62cac3d191a50cfe305474e850d2256476c3c983d91bb62f346d88b4b180a3cb414c818d06f92e7e76f878f07a61e8c8d2849309021e248cd8c15124e2de43de87bb18021cd48d98dbf0e4601144e58a0315ca192c6e58b9f07262ea42304edf89260d2c2404493892645047718ec505a201b416e85dd25a20e4c83b8edf17993b8e0f48ee31a120fac18b4ee38f4646940f4862f05be0c5c27692d107a6073c3de8017129a3544602850d0f1a41dc76fc34908c1124e24981231d9218bc3c487a3005e011432c8655234a005c16b878b0ec24a2c493449383d2048c3c487a30f16249c5bc8ec9005e4694022849300da0b743aa876109361cd457091da8927048c764802f0f4646943c5892718a22de44978b27182a495c35286a30a1a165c0378ba7092646bc0bd85131c162bbc74b4ec9a4f21e8c3c58929178e2e148cd8c1515ca25bc2f4851512ce41ac6b9818b01560c1422580e1156a27fc40a89869d8b43fc1684c6d8f0246a46e3901718d92f861718be113c93ace6c98d090f951d6e0f0875b0a1a24d2749ce9d1c223a4a74ec72d0e522ad2749c3691d492dee3c78b7b1e8139b6391872d1396280c4c6904714a5370e3c589290f462b9466883870b1e165c8a084810bd214546b9844b1d65352e3348665002d1d563b08dd90ea925ee1b08dfe8dc7468c3d1897b234a1b8c5d3870105be1da475f84ff2282027c2f98ae50c6a352a4bdc7810236468a371c7010cfe3a7437185f322820f644e6894d0fce348424087ed23451b8e38083990dc61cd46df91a28f3318c46fd42018f46466c10084810f7e450404f8ae50f3225ec23080dd0362221c45a896692f71efc04f87990f462b948a082010902466c55a872b13fe26244e39015174e49e423885e9021632e41e588c305da2e144bd42018402271453249978bd212d2100d19b156a1ca439589ff138e1e8c2d085990b3e0e1c8c68ba72282027c93c8e6d0a2611c45728dc31d26209c46188c701562e144598b27132e16e4578870504021be2736c63b1cda00bc8d24eb785ba43fa759d141170a2ad439589ff1312271c3d18ae50f3217a44bd848385da120a753c4d30a1d09ae1358cb29d4b3a9455a872f13913a9639587230af93a762b4863b26753a5e391872f1406399a577c64f15dd3a4e12390cd1116112c4578dc39cda370a742d077082610440f382dd00dd39e668487d0848b091436f4e3b8c6a3a020f6c1e103d9380686a92711a1124de6138741126d372e4938b791fce2b326c3c44b0ed61b6410e821b1d96) (ReplayFast.packedGroup 6 0x1e3c2ed8929124e24c4317805515d623943428465024239421cac5350a563b642ec4277805e02ec5218ac717b22b041b389990b5e2da45c28bc70f4e46943949117013e00bc547818b0a9610fc02286e70dbe08bc11b86c102e6457a05dc02f158e027c5628a8f04ee24a467780ba84ef0c0422240bb805e2b1c04f8ac517b22a3c1808b85178e1e9c10a9221017508561828cd6817700bc04f8ac5151e2b1c3c7892715d62b045ec872b133216bc5b487290fee29b405d8b85161a19fc4eb839512be3b2c0fa8215018a0f940b5817307121b0413b806f08ae358210ac1f51642352c00b821507a608f419e421587160e240b9828b212a0852590c17116410e565c285451192131c1ca4d81872e4b3a6bbc115019533be5e38c9297f71afc5fd8d9e99cb3dbc18e85d2999b1acc657c2f1110d004e3f187fb105e1f7420f801296472c8c3d38ac698db03a42b14b299652296260ac0210d8e13d2249c72909253046153819f00dd2fee114823300de05a49b44bed94be3f2499a4be5999a2a025f1cde901223cc25cfc2fd0efd2dee3f68a6c965b2acc0a48ac7151e2a74507899913ae027c5548d0b132e230a594cd5914852b960f0893489eb1c6c38f84f509650426084810515b528065008f7e959f146c52f4acd810e0c9a564c8b518a22fda4a2c39913c91b5e2c88595013e421a075c0eb01950f461cf8299200d0f0e1e18a691aaa0f0c53486c10d861de42b180e91b4a02f42ae85dd134a28bc35f877b042e08cc3108a6b07a22b5c6ea81f087871e241e186c30d821de456486d70ac64aa488c46d78f120f0c36186c10db61b5c88c811506ca013486f43c38ef61de41e18955159a158c2b083450db625141954ac994be1afc53386ab145e2b241718a5b08e21e444978b2719c229b40178aed14c12b363ce823717ca158c193845905f11e763ce83288af718c431d857a9597146c8354ab581c600246ef484f8a524ecc42784a90c16176412c8172928b29a4535855b8726376a1e2c6c1159d0f0e1e286210786156a1e2c3c5128a2fb44aac6c316590f161e28565128b116c9e1455b8c4208dc2ad832b0f3b1dec56782f88ab7188411b855b0dca3c1459647978bc64d12371c7851a6e1f341f784e48ad734248b680168a0b01bc87f869f09a21572280c2cb24c10e1e1c3870115e9118607c8ab8870f0e1c23044858236296a1c3c38707e20fbc00b87811a122cba1c3c38708c3166c2d084608903287c06e8a8288c31e040178461068a1e5c0a4811b19de36ea230c78112a90e1e8348d091cb90df64a28d58856b166c3d04201a712301a0d5c6f5056a1bc20b7d0691b8e387207cd1a3017749e43d180f9236e02ec0d58591174e11c42cf804d090205bc230808303af2ecc6fd41ab8f4603e44e291b682df49e43d180f9236e02ec0b78ba706aa020c74e81ab18aa25340eb8dff0f4246942cd8db3195e0da41c38d831d49075e3d180f90e0246da0eac7010fd906ae3d180f9236e02ec0b78ba70106326c0d5851b09022b943f6859f018e2b2a0d5c7a301f246dc05d816f174e11c40418e3282df1e0c2c88bfa81771e8c07c91b7017605bc93c81ab22821e8c07c91b701760d5404f8ae50a2a17a4041919b17c636020d5c7a301f246dc05d9141013e2b942f480831a462e9c0b7c7831b4d02ee3d180f9236e02ec8d284612282027c57285150106466c6368ba705c64a1465e40bba2821e8c07c91b7013e2b942f4808301760e1c3da870106be0b7c5668dbf0ed2074c39a84ff182102ee3d180f9048246da041c7a301f246dc04191a50176027c57286350c8a0e1c5d39015048102ee3d180f9236e02ec3df838681771e8c07c91b70106469431a863b15ca2e9c77887831d7e16440638bfb0175020e31787a301f246dc017878115ca40d40f8808302de0e1c31886e3174e11842c8879c82df1e8c07c87bf236d020e3d180f9236e18bc3c09035005e2b948cd91410bd214540d5838704021c8c93c844b0a8a218c49f896f072605bc1aa808283571e8c0178ae501f246dc3188c6d174d03e68cd8c151d3a1e8c07c83870f1606ac31781d70e6a07540178ae50fa202c462b8dc7174d07560d581d709d2075424087a301f20e1c93c878b124e2de44978b2712522f1c5c28e9d234a3e2405086411d4a17e470b8fa70f4e11848ed818b241a36148a041d7835618bc0ea848123361e8c07c838724f21e2c4978b27124e2de44948bc71d3a30fc37986f1174e119c23781d7234a15ac05086410f761c8c3978ea51cda280c70b8fb508c2210c86b920d18e245020ebc481005e1e1476491410b262d220d5c1d509021e8c07c83870f1624bc593919b182a3a740eb802f03560df45728ec90e461cd43a780b12282339437884e500be164c2338d7083af1e8c93c878b125e2c9c8cd91a518d61e8c07c838724f21e2c6028d83234a15ac8cd892f164e4e944938b79182a075c74b437d8f4603e41c3878b126223940178ae50bc61a0c27f932e83af03e41c3878b0a0a249a0eac7a301f20e1c93c878b125e2c9c49888e5124e2de460281d50e4614041be91a503ae360c74941d78f4603e41c392790f1624bc593892716f207541be91a512622394391850123364e946048929178e1e2460a86350c822b9474b80450bf2075c3d3868b031613fc242873505be)) (q (ReplayFast.packedGroup 6 0x10c0f740bb81760a245e380f910de10741cc87a70bba030a18ec29922760bea0f7c31d0f95030e3c0838718c61d1c3e683d3039e4dbc133871d087213cc82181ee8177107405d80c3178e0e643d18b230e02336220ec0bb01862f1c1cc841d155225bc547441d81762f1c3d1838708890c763e683d3039e4dbc18e826709e61c7205dc289018600bc05d8367013e14a420e855d1f424c7a20ec0c300aa108a144c0c300aa0a2420e802f013e108e2cf8a2b068e2d1410b842314d9115e22d8b08883b115c1cc80c3051210743c08ba114c1115e1cc80c3051210741c380550f460b947ab86570bc616442cf8a931442146c1a388c9168a1aac10b8e90884f257c464441d978e2e143d18aa91646166c2ca85a1151e17a424f428981861bfc70f40c3883a030c2cd8055084e115c53286fb0f420d145a282170511115e061841d084e01541cc82e50d5a23242cd83010e020aec75f8da514be0c3428d80cd101a2982213c0c30f7e1072144c59b0df62dfc75140c3883a01541cc80c314c6109c58087010fda375a061c41d061221bc5e383990f460b9470b87a70992177406186cb0512085c01582991aaa343c3ff88470846088457c81f91f2e459a144c0c30df62f1c1cc87a70bba2db420e87b500aa0b945808311068a0334626828914c22a4471f87ed135a171450f4289860214a4049856108b6167c6d286fb05be2c22061cbc707321e9c2648e17061221bc17280f90e06030c4c48feb02fb0f647b040c3978e03e438183990f4e132470b8b6d083a0c2439780c3130229843ff87e310a2205c213853b10de01541cc82e51602115c18840c3978e03e41cc87a70bba107402a82e506ce14a412c854d062203342b28d47018e117c7d0817d20fa01ac0368ce521f63dbc27d80c3051210e22a6cbc707321e9c2ee841d0a521cbc38184c91c2e2db4184886f05ca00ac10d86cf0ffe1f8c428882f259e05542ea862f07b2262c9b780b70a9917161a38bee8a9b3f54260c07902c1115e1a38ab4883b027c20e4431868e038a20ec055178e10742188a831542298422b8b83128a287a22bc7a3088b195c6ac4431883a0154172843114ba2a1c37d8f55150a3a1c5e28a1b048e0d1c48d8b451512085c6874431978e0e644b7441d978e0b9435688c9048e38844e286d71ab10e563cf8561068a379a184c9e7061227bc1ca8a0700aa10745a28427842e108e4e2870106be0b7c2cf8802883b27142cf834713b50e5602a839905ca0e540668a08872b0d241cc8bc7072a27dc5b689fb00aa014c027807300ea0144038841d0afa0c244f782e5168a1b3c464851b084627ca1cac30913de2f1c1cc87a70bba0e54049441d8f120c244f78055178e0e641728367083a27dc29487a70bba01142138565072b10fc1a48394884f033418882171b3e1b9c35f9156883b2f1c1cc8b6d13f6107428d89f3061227bc02a8bc707320b9450480cd08473f447d9441d85ca2324355834915a210fc1cac78d06b724bc6328f2e86132f1c6ac853b0bd227dc184809f140d0c2602a839905ca0c2429f8a0886130b941cc85e90f1227dc02a8b8511920c2406b8311042e1b3c4ff80451da21b9a184c2e5119201cc038804f10de0c24416884d02c20814899430985ca232402880550732211417d834916010bee3678fd284ef108421142458bde2f32111c2d703d2354420b40bb8176027a10cc9c514d9044e88785c72016378c59d40bb805e02ec55d86ad221e0b6c38084f702263b841038a4316f62a74515804d068e042c131823b0a9a475a103c70106b6013449e4113805e337206ac9bd010d02ee0178457017610c456340bb81aa1dcc36180bb013e443c3058603022608cc16d804d04be090c04882c9106102ee0178445158a1e3c493892f12522f1c01785dd088a035435f8ac10f461dec35586cb1332275c2d78b690f4e1cac39483930432495c8878ab3151e02ec13b8a5905d60e7446489870fee145c4228bbb04de08f4111820684332f1c2ee87a3005e035435f87a707262b1436186c10ef601b403482190c5a09145948173071e031414e8754848b08dc58186e684332e142ee802f0c062a3c10c82370dce0cac21f8c7e843300bc66b8a6c81ab00bc06a8c4314850356017821901aa2b1210cc8bf013d035601780d5117e2a3a06ac02f0602035466b8ab305c61e8c22286cb0bba26644eb85af16d214ec4dc878f212a3c0452c8929125e249c4988b8519de3144472824516b6323c00b81a707ce2d3c31785c51a961a0c34285ff0e3e2a744af91990982048c13389f519362c1420e8e5b1ca203242138219040d09163d1802f15661e3c4948bc71372296429d8789060202ec3d382fb048a1b7c184839499af11142ee802f24ae181416e87610ed2376434d878f12522f1c594875b1643126c00b4245958a1e3c4948b85048924ee17e838e917f24ec88740bb805e2b1c5628a8f156626e43c78a59125202ec5e38d1c888b00bc2228a4324420d1c5628a2b14da1bfc45f852b8a76027a22bc6ff008911161a2802f088a2b1437f8d250f35111611a8345088a0c943bd8d9e888b1e2401780450dce135483b8a6c886300bc7834395872a05ac69e8172872b14d40178ab314862b0456387290e5626642d78b69072a177488784d5151e18b40d1817b01760b8417e92210862) (ReplayFast.packedGroup 6 0x85c6df804d04be404c0d384a10e5a1ca455b8bd31579128601587e30ff60c7441787dd119214840b0428380aa2f1c1cc87a7069238241728309040a00ac5e383990f4e132418e88c905321ffc428867f10de0154186853f11ae13042da8007136e0a0c967445f8cfe117c05d84a1134613040228a1e898308145e3829907321e9c264802b06121302250c39905ca2cac250445f840a00ac05d830910de0e6417289cf008a2a9437e8ab7043a086c62c86ad11921cb47618e77109a1c8c96744318a1610c433f845f0176273c26c808f040a00ac1848bc707321e9c2648299008a2a942f78e7b09f62af4669932e88bf1364102802b01760c245e383990f4e132414c804508be14ec25089a3143e13062f782890ff512861028bc705320e643d384c900560c2402a82e5069a38343c688d707b216ca22fc205178e0a641cc87a7099200ac18480550f460b94721834d165638343c689b7150639ec2d9444581821632218c50b2021081602a82e507320c440148b01061221bc5e387a70992063410286cb0862117c3f18feb105e205c250834d11921c2c1b78375036602a4222816089430c245e383990f4e132402a82e5062200a410286cb031a117c7f58431037e02ec4378ac511920f64385936e88bf01541cc8b01069202ec172886f1ec206fc1ec8ac488630154172839906222f1c3d3818d16020c24437853f015a117c14a8f6106ea06cc2da8161105a2054218445f815a14fc0c684c900521f8c40b8430840b0154172839906222f1c3d3818d00522c04102853f015a10c45e383990f4e13240df830910de0b94408881710521f8c39782951ec22aec1ba83dd0b6a0582102c05505ca0e641888bc70f4e06342648029160202ec18488c9040a0d3406789cf20822ada102c2e501f21c0c02a839906222c0405d8301040a0dec55b444592de038a102cbc707321e9c0c684c900520c2443782e50e5e40043f187ff105e205c4288ab5259e17a410242ad8d7e367a102cbc719260e643d3886f05ca14fc06b88c902c206cc9b791d909820812144cbc707321e9c2f784c9061221bc172844483df3f549b741bf806a00bc1848055178e0e6417287a7099206fc15687030e5603e41448b63168a0c34704898700b6243422f84a103de26fc4b789b683df0b940f78a830a7e035c7ca88c889431cac2648007094207bc29f8a8288bf00d40df82ad0e0603e41418289868a0b7c37e8be90ec21d3c00b83ed19110a0e5e3853b0e560e6439187a7099219fc184805505ca2d8c5a28e0911ae261c42281ef000e08820f7c4c9061221bc1cc82e5051207bc46441bf837e2f1c1cc87a7099200bc184886f05ca25c44d78a6111921aac3cf828914ce1c6c133828319fe0dba141c2e5073221bc01a8bc7037e02ec534879f06121e9c2648971135e00bc53088c90512299c21187a31c6e1774330866305063cc4077845e85131af439582888f3f1d1c36bc91b14cd06fe5e383990f4e177401a802f10de1e8c1728e3714c2146c2da8a5f06e219742c78b9d07a623c435188d50a1606fc48546cf97121a9e3568a948aa3154407745ff8e9e342420b874d002e1b842ff86e48c5b273c4c88ada880f1f4462b8be90a160b7420390ff0d49171e3e687cb07d63422156c2ad01f200d401787b5116621bc02a839905ca1d1c21184910c5a1f3459992c71cf2171c3ba862f0cc249c41a28f310d1e1a4c186855d06ba257c24088c90b721ab42f48a868c5b0f4c1f5936f1a12099c83387ca8b8f1d1c9638e79121235a2156c0bb00aa0e6415682171602171c31646978d7e2bfa316c34915790ab601a82ad07da0fac00b8d0917d2142c3a682dd080e1a9435390ff0c5a3d44372462da4ba48b4213c42f09f90ab601a87a3055a366496387d10e9a247421385ff082e1b822ffc1e1185600bc3ac875703da1a9435385551891109e37284178ee61f3a156c0350f6a01541cc82e50cba1984684874f24e20b5c34786930d2e105c1a2830d019a0ab437285670d56109a156c035005e02ec437839905ca10fc7988423157a2a8c54b8a790a360ab43c845c78e8e153637e8dbe89f702ec4c889cf061221bc9b791d904da05646fc42818dfa0b7c22b86e6806b00d401780bb061201545e383990f460b943d384c90bba195c71c84fb13022a7c70b8281130e1cac40a88450fee0d245a2830d1236033429d8511015a158407181230b5615a441e800d04410a065e3802f09f62a7c70b80bb07321e9c71c803513621e8c32b8aa30a9a0d2435f8981178e0e643d384c9061221bc02a82e5168a0c345688299015a116c22c87f709ea20a4140454d806a00bc5e383990f4e13ec54f8e17130202ec71c84c90612015417288c906920f447f544fb805e02ec5e383990f4e38e41a48399178e2db44c289c30f4e17bc264830910de01541728b4505321fec222c1ef063a2322144c86f1d721c2c14441ef8b6a3b0c0fc9132806b00bc3658bc7017600d45528a9f01f21d1c1cc87a711ee177443782e5084611141e9936f04ce1c6c3b9877903de40e462b8f3108bf44148b24445805e1f343e8877509e63cc41a4916488471c7438c82670ee635041b742899cee0dd201ac02f01760c245e3839905ca1e9c3978b6d099238e42f789850ff626144e18055069236c47f4803481871e041c38a650e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec2d989e307b20b7c1a285c514160ef420884190f66477c0ef84d30c53354400b45c58132026c3c5892f124e24c46328b7911ca3cbc609868b087e27cc2f9896113dd16ce4f5807500e601c4029804f00a23724906857d06b627ba29fc34506920d2c4ef89db13ce07a416f869505060f4c1c99077077a0e9c2868a0b0a5a283c29f86a5039e35441fd453f8bba33c4689452d8a1a35a41f69361002d020e16f892716f21eec3dc83d316e23a140f08cd3010613ee37e8b9689bb277411380ee86b71e2c225835a898303d44ee82312261128649888e50859117e080875288631e2c2ef85151929102e04b809b09190f3e372843f1e5d0c761508dae862f025c04d8b5109190c265639217098905d62b2843f02e90afe17c808a85531374342429183c21a6c144ccd30ec90a0e1a992a2840b12bc1029353002d0a0613f838e84730d4461b42058d8a1b1c0b9877b0e2e12a4895838e828b2cc449340778472052456382050dfe05145478a7f00ee387c792859514562a748068d2f1a4a027c52184711552037465c8b1712cd08e611c80771b4e09045364145813e051211cc701157608143c1895f153a3b84547807705761ab453f8471145601340858cb9203a2c9446142198dbe1b8422d8229046614b4037420580ee166c10c407780ee08620f7c563169a18a203bc0770b3e0134536835f05be2e946fb82c9122d06461af82df0e022e946d38265041208e20b0c47102160d1c5758c51010232e42348581012a1a0203bc0770b4a048c5968a7e80ef1e0c66e4007837e0014003807714d9001e0f781bf000a0814015830910de2f1c1cc82e515662db43d3829909921f8c18e882f11920584003800903f2064203bc1bf000a02ec5628301244206fc00282df040a085c03b8abb0dfa0a04026825f0dfa0b7c3708dbf023a37647f04281837e001403b8abb0dfa0e64102821700aa0b941868a7f019a0b7c0f7802b061221bc5c281e906ba1a546ec825d07a62d849b781cb03f20a440a682210b3a165c4238a8f12be32443ff4077837e00141cc8205042e02ec562805505ca0c3414080a905be07bc184821d04360a2403b8a2b06ba1a5412e83d304762eba03bc2e5061202ec0df8205000a07bc10d805507320c3414080a9043a0a2410b8ac505be275c091804d0f22097c493823b15d602040838076850301541cc82e5061a07bc0df800501762b14102830910de0dc489983d304ce07e415782910d2a28ac7f680dd151e0a0c14481e707a61a5416f802b042e29fc026826504be102c1eb8281153a017c2c782bf15760aa45e742bf8476275c3c8892f164e19d460c428993ae00ac02286fd057e2aa2141c055061a1a5451580dd151e3fb44eb802b05062aa414486fd057f2aec62c8f1e8513085c16f8dd9009a097c6df873520260a2455d86e10d7e0afa144c7c715890a0e16f8ac5008a376414142819456042c10b804d04be08ec14042838c0628ac16f82171b7e013412f823b20261964351858f153a042c140cbad010107be0df800501762b1402a8bc707320c043d392211c1100165e38399017600143d3805503de441470441ef978e00141cc87a70992081414c802b061221bc17287e3063a20bc464816107ba26bc2608007001224aa0b0cbc707321e9c102886f26de47640fc85b5000d028e2ce859723e101de39684a0800b0014140820510de2f1c1cc87a700ee0f649b781f9178e0e643d384c9040a0a6401583090ff602ec4e782e5063a0a2400388c880ef02ec437805507321e8c172830106ce05ec2fc81831c122abc1b8834503d20f4c1e7400580aa2f1c1cc87a7000a0d247044005978e0e643d384c9040a0a64015830910de0b943f187fb0ffe20bc422885105060c7446480050982001c00481f906de0dd41ee8160800f08145e3829907321e9c264830900561ffc42887fb108a1f8c417886f05ca088439192cf016e058403c81b303dd00160028077000e270c1108b6d0e46028a141c20500562f1c1cc87a709920a6418487e3105e1fdc140886f05ca19fc0f4831d11920c5c1e9936f23b207e405b85b511ae058403b8eca85032f1c1cc828308620a0422f8b6d1386130222fcbc707321e8c3d386570a761324102829900560c24437805505ca287c54f834d1c1a3fb464e87e30ff6117c493882f108a1c8c2e24281850602ec2188bc707321e9c1028217170a16bc02284fb0d961b9c21f85b305022f1c1cc87a70992081414c802b061221bc02a82e5150a286c29f8e17069a3fb464e89870fc6249c422882f0b8b2de41108e0f125513ee2d78431178e0e6414187a7040a2e1407c870309f64634369853f0b6717cc4f08a208a7f01541cc8a1b069a3fb422f44fb978e03e438185af08620e643d384c9040a0a64015830910de0154172853b06920c3470487e30ffe0c7440b885111922ad4056845f978e0e643d384c9040a0a64015830910de0154172834d1c1a1f8c3ff88d71fd620bc4288c9d04364b3c493816116f2383a218cbc701760a0c1cc87a709920814015830905ca289c71c8aaf0b5e385c18e88c9040a00ac5e383990f4e132414c83090fc620bc05d886f06020d9c6db80b702c23d3c72985c4850702ec1418a27068e0a0c05d8a2700aa0e641728fed1c1a117c2188205061221bc6db83d926de07e414882df139e) (ReplayFast.packedGroup 6 0x1144e789b3007e00f40c889c7183223ec457803b0a36342c2bc89c30c8a0e1c03b4191808a1bec4e741638ad2264a022c789008a26fc28d8b0b1f6104763bc86c30d8231b2060c2ed15e502ee0278c511dce04345bc8e0b0f7a0da419b8f128137354c51c4099850e09fc0b68163094e01ba03ac07502922adc37e826080eb052453d87ab00ea0b7c04c407582920eb452a83c118fa01d45eb8a8b0a2a2d1c51f82e508961ab42869065219902660278149075a29541e08c7d00ea2f5c5458515168e28fc17284b90726112c35687031322273c04c8765158a1cd473188870ee223d4474887518d61bc437986d508d607dc10e8e77057a3d7c1b84099877e0f041d6874724e22cf47dd4097961a0434564407582922a92039c1f115c225344a587e701763862038d0c70e31014e32b8a9b1c5e2a344cf8a0080a317ec7254027809e009c01c8afc809f013c503805113ee027c038859b00a501c60278a0700a22da403989f313f616cc95d88df16f2337c39a8df713cd0146028807313e6026404d851b00ea01440918071141601cc4f9804f140e0e1c507864500a6166c4f789eb009a17a42388d23104e27fc06e891f13bd01460278a0713b6014415d89fa80a301cc4f9804f140e276c028809f13ee27bc0388a0b0bd202643f089ea80a3013c503859f00a101d64fd85b31ac501ce4f3804f140e01cc2ca89c480e7013c50387830e0224945d0804d032101c60278149140d014e0278a0700a327144f3404f89421e3408e89e71252249c57580c10cf20144029807100e601d402780970afa04744e840c180a2014c038807300ea013c04b857d13921abc060823b0942278c1758e991192279c5b4851513de2f5c9c8411d89420144029807100e601d402780970afa1e344938aeb018208ec8b98735023a278c74c8e3d141e0f4c20587cc823b0144029807100e601d402780970afa1284060823b22e61cd408e8e27214d04764f38bdb14160144029807100e601d402780970afa1284060823b22e61cd47138243011a02444f3820f0f1a24a45e3811d07260e9c38d8bcd13be1de42ee871d040a0b8c79889f722ca25bc4f7411d80a2014c038807300ea013c04b857d0942030411d91730e6a083c617409793ce025c4f782630dfa030416f8b97044a0d6c5078be91b7e047480983ed048608242ff435b84c61bf416f80c1047612846df8dd90ed21cd4809875b13c60bac6a74225878230ea04bc4a10f1e098c37e80c10476128404b8099124e24c45758c0913ce0b7c5cb835b1d32278c6e4912b13be4b4411289da86b7098c37e89e705be2e5c4948bc7170a2da46438a0b12ce25bc066839324824b444ef80dd13b5098e4f382df04c60c5e37e8b0884c71bf4060811d0ed213443738229048504d621d8ec4826718547ee40c1826603041e9813513cd03061e680c113f6098c507856b13c60bac18b89f30cba27ac04d809709421e4c4978c65091a119c4938aeb067e279c08081350b1a30c462b426389421e4c4938b7913ce04d41e98dd10f7504d62508793125e3194797843f13d6026c04b848d08ce24c4604831713e603044fd83cd01321a5416f89db009a04d412f8263019a085c1a889df1b6203741c989ef082a163c5a486910acd04ce038807300a201d4027805313d6026c04b84a10f2624bc632848d08ce3cbc4988c09124e2de418b89f3018227ec1e680990b8a1bf42be835b08be27bc317865d0b1e283c2c481010f7a04cc4f383d30a7d171621f87790a4e14c44f7844b26ee27fa18bc31713d5030631489eb0942025c04d878f125e31940608467091903062e2862f09421e3c4978c651262302422f89ff01360264472868b0bba27cc1e687891e5e10fc34089ef0bbe27dc022852f0baa1634637914901811a064f984a1012e02645a4805f0b26159484c89da88bf27cc4f583cd0942025c04c809b06b612344f784671692017c2c9845f0b1915ae7598d930e9a15aa1e6c3cd13c6102e20589ea885b001c5cc440b862e27cc3c28a0f07b212843c6892f124e31945bc8aeb15c238f4377840a879b0f341e989e707d2283c1f283e7002e279c3b984a10f26249c49882df16f223946308a0319a6436c5f3877513f64aec2168bb70c5e282c9cd89f68cf32f6c505442d8ee612842e2878f0c5e16cc493893113e62de44728785085a283c2f185f318c21eec4fb89ef14061cd465a453f8d2a276a1e6c3cd181214fa1e6c3cd0a7f24c429f43cf82ce01ba1e6c89f079a283c3c28678879b23943c480990136279c1e789fb0d1210b431786350bba27dc02287750ba617540b887730d0227fc1e686df04664c62340c07500e601c4029804f00a231f410289d114150f3e4f3889f094201d4039807100a6013c028878f125201543408393074e277c171830b042e0f3c2be86d31e5d0f3e3b983ce8ea71dd42ce913101e62f3a340c7770716279c34084a1012e026416f86950822276c1a88133026a277c7b5810b01ba27cc7d989ee8d03279c6438a0b05be1054148869b171603e2314c5b30b8b12847b44317894211c418b45b38c6218ec5b4453f89421e3a260c4dd098112864f384a10692277a250c53f13f616cc3da8b69168e282c2f184a10f1516ce2d9834b13b516ce29f85b3068a171483b82df18e610648ef81df0a1e18a22e2ca0f0a7e)) (q (ReplayFast.packedGroup 6 0x298450b8a5d145e19140198cfd0bba2ffc71b42198676081a0b0c1610df61dcc10c416182c21c041ac82b48f5b1e0c52f41618576166c4e2859b0f7e40bc6d287ad21fe17743c080770eee05845178a170c8a146c171908f11120f4c57388d11a86402a3dfc7830f7d1eb62cd87830f5a1efe4e28a5e8f5b0aec2cd87750ac203340b0851b1ed61efc5178a651b4a285c17186ad02161dc4171878100ee1ddc3f78867061a0cfc746839307a60e2c0f841618b36008c4e28a60818337b43d640318062030205dc0310175013e02781608c5b013c31648b7809e3faa44fc04f1ca1004e018804f0025223e018804f1b0d21d6018804f132d0426018804f0211124e027849280cb00c4027806490bf013c0188e66909f00c40278af0908f00c444744b58062013c25a45ad809e16b2420c03111b519d6018804f0ce920c6018804f206500660278018904f013c42f422b809e00c41154823809e2462408c04f256120360278986821f013c0874807809e3d72401c0311621029e01880a68fff00c45dd47fd809e00c482347fb809e413a0e1c04f0062070a3fcc0311081194602780310ca11fde027803126d91f96027803119950f5602783d486e7013c01883728fc7013c0188f368fc300c40278e76804b00c402780248fbf00c40278b92889b013c22647dd809e445a3edc04f22251f66018804f21d11f5e027803115d11f1e0188ec28f4300c4812479f809e3fe23cdc04f1ffd1e4e0188f0a8e2b00c4765470f809e3b3a369c04f11ad1a46018804f1e711a260188bf48d0300c40278f148cf300c4738466f8062013c72b46298062013c7a3400f8062003a2e7c0310fbd171601887d88af700c40278ea089bf00c43ee44a180622bea236c031009e2b6222ec031009e201a19dc04f00622302177c031009e1f92160c031009e1ff203fc031009e01fa156c04f0fc50a8e02787fe80b7013c02d429d809e1fea12cc04f0fb5081e02787f6833700c47344169809e00c43fc40c9809e2b72039c04f0191008e03982c100e61e0c011877302d240dc10c41698f06008c84584a10ee63e8497480c799a61c62049ca630af6297a039c0730ee62c1c04980730ee6367c151806d018e2c22049c09300e61e0c0118773221e367c0cd916708b61164037822902d1066e3ba877311a61b7a049c783004601cc3ba87730126443c4c78ce50952096422e82ac812701cc11982ac80e71dcc177833b0e9201cc036850f01261c7c14e8cf681270bbc19d8cd30e6a05243c080770f061ddc3ba8715012605c41c8838f07a6073c1c985d50bba344c54d919d157229f43dc87d7029d024e177833b1f421d24039806d0a1e1cd40a4878300461e0403b877503e22b844a58bc7012615742ee819b0b124c420cdc78300460d6410340938f2a066a039c2ef0676334c39a81490f06008c3c080770eee443c97484a91f421c54049806f09be11b40798ed50c5e07c403989cd146a28c42d9894c86770bbc3b987190ee60bbc19d917d0f06008c3ba90c51f4226943ca875e86771dcc38c871b218a48e2177c14906760bbc5e5433b8f06052494342ef82921e0403b87830c7603e453e9217157e4d8c6bf89a906760bba2d9c7d518aa16040a78a228b1337dc4e2835f05be1d2c48b40939f42024a22ec7770eea2fec119822908ba173c03780ed019515e637d8bc08a7f11c441344a18c06008a0cec72315722a340ce899f0da9123647784cf1829122687f8fb288bf0bac52a440d958a295455b86ad1315102e0ef8117029900ee6e3803a879b04540a640af809e00c443782eb15c227341ec8e8d20a200542748e5700fe02cc0578851119236dc1bb82930e1d0d6e1d389d482ef00bc1a983a705ea2ee41f4835b118a077c0bb801d01ce0c9a1adc3a71bd50af601883691b0622da131c02121f109361b7837703023d3a01fc65b0cbe005a01ecbf706622e5201dcd99002d00e66348bb6806300c44dd803b0f0600f401f80390d6a1ab44e589c7057a1bdc39a86fb1a1e1d84126879a80730f349d282bd138e23f443388fb113e098c4d98031137600ec01c803f06b50f369d282bd138e23ec44f8031137600ec01c803f134e0d644d9835b928e3c6c4db42bd806226ec01d8783057a34c44d342bd91fa219c01889bb00761e0c20683451a5d098e1a2840c807700ec4e741918cde46fa0b1cd370f9a4154272403b807a00fc01d8349134e26bc02289c71962306201dc03f007a36ac4e3803b175a02044d389af008b0d4437e823505be099441186e10d824564073804c806300c44df851b008a00f401c803b007e058c4e781910af2231c6328b2718321bd437b89c70d561cd436f843f0ebe13fc24489b2840b013c2f187a70b7216ec14d84bd03023faa0c8c6450c6201dc1c389c2806300c44e78163936600f401d803f0f1624bc4938b2718a21bd43b58d6c806301140b180311d0e26ba018c09f056a0d1459c80cd007a00e401d803f134600c4098876f11da20820b1c09f005e275c022803d007e270c31d8163118e232c62a8b2710ce253460389cb0322268c60983d3005e275c01e803b007e37ec86089a7109e07c20c8c59f1d1e26ba0b1c02f13ae270c31d803b007e15da022c03d007600fc02289cf0322271c60c88fb115e058c4db8205137e00bc06389d72116270c31d8576840b) (ReplayFast.packedGroup 6 0x19ea3ccc08f011a11ec01082428b83170424e479581de15923c1c5271f211e061ab91508c4f021c2b045e5966e2a822e6c7791b3603ba26ec77d09b91706451846c8b4b03d41ab82350f39168635f87188b1308d4215457981ee2554897806e8aeb1afc5e186e48a732a6c2c78ab089c31b0436180e6883b089c11c435ba0f20312167c5291a960b3c7184355957a0d2451e42bd958a45cc55d42b583361ef214fc45f110d046608c80ca84131cac394820683df2abc54c91930c6200bc55241d78b8216f43e385e50539058608a858682970b8c1758a411772295a04bc92718a224bc59380539b2a15d2011c14900a629ac029816114c607bc09181d702c21e040a4805300461e0c71f807712e2298457c851b0296297404b820918aa342c52d414b8046014c530897103de048c0eb81610f021e0c71f80770a76052c517829f14b5052e0f7859f0292058401187770eea052a0f7c1610f02014c3c1814914d6075c0118e3f00ee1e2415a8a6103de298c0a8c5e302a228ba15ac053142d07be18081d702c21e04029802300ee042c5308a63133631544a688aa83af014c3d6414ba04203d40f7933680a7075c0a581230f0605240298a9b02c2008c58a8a91056a25f425a8a80856b052c09180531e7627120ebc14b06c21e0c0a4805315361e0403b816100462c545488e3f0eea1dcc4a589cd0f7a34d43dc81f107a62a5c39a81d5072644ac3d387191272124486284cd099e22143af85b90f2a157412341d58eee1dcc38d827f03ba0e2c20988c503be1c645c3806e829727143c1805303aa28d40a48a9b02c21ddc3b985a5029615e42c48ba683ab27143c080770f06008c0298a9102c22a4c0a48a9b1c7e25f458a8a1d14e202f469a8a970b12169205ec34705c625344a589510fce2f1c47288050f2e1e9c3d083df1c2608fc37640538f02008c0a4878302c238fc05e82e303aa075c55889c500a628a49b1804d17661e62029c59f0cae2a349b18a012242014c21f86b523622afa0ebc1d5017a1e04011878302c238fc03b81d7056a271429d859f143228844b2829e856b02f40ea82e30f02008c3c181611c7e01dc08583470a3615cc64088c31196232443386eb06810546171851b1d160d1c091831902a21fac46186ad178e22cc102429f8bc60a7c4618c55178e238c4a687a70f2e210214fc2e30bc6054428d8f93080a266c336829f129625445e388e51c2e1e5c7568eec853f04341718c1306d20a2c198845d10ae205426f81fd200e0c3c1d080e283af02f40ea8781004605243c181610cae075a145c8e30579075e71f807703ae146c790828b150a4b045378c551356316c4a68d83035e0f7c344428b812e26143e484b51185025e04b851b1e420b8c15c8151108e30e435c86ad0336137c6d9836908b9075e09185a51389054628d8151119222241f088c311c2252c18c82bc83ab02f41718781004605243c181611c7e01dc54f8aa703aa091c32b8a831d162c6455188471a0610fc5398d2323622a820eac02302c202f43c087831c7e29cc23881d515421bec3f68a1f009a075a0eac02314e6058454f878100ee1ab414540bd8f02008c0b080770eee1dcc05e8a3703aa052c2bc8aa10d5a2a7c539828b8b9a2d520eac149004602f45538161153e1e043c18e3f00ee091c5418265118631545c28bc70fb102f615a878100461e0c0b08e3f00ee0a2c53a80bd0f72253462a85810f92075451040bd8f02008c3c181611c7e01dc3bb87730e6a377414f8c55129a4f343de83a721b63a241e9919517f2189c05e831f894e1c6214fc5890f910a2e28d8781004605243c181611c7e01dc14587b9129a252c62a8c9b063229f44ba8a1903aa21d4537428b86aa146c3c0802302921e0c0b08e3f00ee1cd41458a7d1f4a178c14f88e11296317460981f107a60e9c18f429f8bc61e04011878302c238fc3b988f285170d5428d878100461e0c0b08e3f00ee1ddc3b98c9b18b6230c1e983d9116607c4571835b186e0e9c0aa83890b82082c14f8d7505150ad628d8781004605243c181611c7e01dc3b98a411472178c5188c9b11863154459894d0b72367466f84911afa28f2132cc9b14e506b62e7882e82c30ad40b081ad1dba36ba0d6c7a902c306b415a8783004605843c0807704ca2f945468a33024e07c420e8e4e84cb06b415a8783004605841238265152228dc1af8a7308e209046d486ff1d0e013450f90df1972085c461805508c909960d68781056a1e0c03b877304ca28d45208a310c8a17a423889c51a4628043ca8ea9147509960d682b50f06099454d835f048236a437f8e87009a287486f80dd042e259c5c6846484cb1e0403b826514fa17a401982bb143109963c080770c8a0b8c0d68023056a1e0c0b082470ee611c42c5895d22420ae446186b50d7201541328ab90dfe1b8474382170a7109965c28beb116619142f4800712ce324404b80df001e173c453882f09c10826468893f129a16ec2dc89cd104d06b615a89c5056a1e542d0804d06aa0b7c5d28265041206b23f7c4a1040d1efe3968206856b0aec3c1802302c21e0403b87ad056a1efa1acc35916811efe1238bed12e2298452d8a5d14ca230c463864508e2112c3568c4b11d62e146328d2312ba1b5411e8ca70bd60d6614c8810856b1eb415d802302c21e0403b877313a6))) (q (q (ReplayFast.packedGroup 6 0x2e6c10c41fd8f1e24a417180dd03fa169a1b0c0ef0c4d0b566028141051502c649488b30bc63a6c058401b8bda006a169c8e3127e25346c186830f4e19e426187dc859f1dac35588f2858f13b466d42bb87e20fbc00b874d058e2cbc27982bb0e390b1e3b9871b05770de43d542418f0a371c6c9801709ca45b2114c4c7116d006e468801a841b08342f685e912f20962106c981150617ec12c41fd8bfa17ec02a8b850a920c3c186846303fa0e7c0f9c95905390736285850d1d8241dc5d481c103ce2d8416a41b3944e29545458aa5147e0d1c7f8416f89c245620b1c3eb07da005c1ff936082a32fa400b4141926223944938b791cc904c63d487ab0e6a0f04269932e82270b7c96840c39d1249fa013c51f00e5008e3778e328027009c061807714b6004c52e80230b22297c23888c50b3e285c2c08a1712e20c044658c5510ce253461387b91b4a0b8c00a8dfb05721bac039851f1979009e0098a5d0046164452f80c3118a296c531802f0dfe146c68580271186299401a81f105c608a436b4027805e1bfc1d88a5e8047296c0098a5d12e2030c531830100461c0457a836300ee285c6d282e302a21bfc29481130bba17dc2fc81cd0ac2231452f80cd08e2013c2c0810b1bf6155c429882118aa08fc1f08395026225341cf8c27004d044e0098a5d0e022bd406181510dfe14a4180814102260f0c45f855c82830b8c5318a5b002629743808363142e01dc1808da512e2299427b86ad118a297c5aa8471009e1d0c2ab893911be0f8439787a10f4d044e0098a5d0a520b8c0618a6314b61c041b18a1700ee0c046d289710046116408988c514be0504238804f1bf638b42ab893911be08fc53383e10f4e1cac3d0411388b214a43808363009a01dc0118437039a19ec17e8e2d117e443c6f181130db60b6c16782c704bd05460098a5d01861c0457a807706c6285c53183010f1218d40a884f714bd030e0b1859b0185058e0098a5c814f0a148c140138026027e0118da68067005c285865b269d004e01980a70482004a019c53b00260e1c03b802302c634542ca8033013d058e15d80128187008c68a40a78026008c05385951d45029e29586ff00260e1c03b8023174213bc019ca2f142e17a40198a5e808703842e788168027029c62f8043014e0b4c0218013014e00bc29d87a307ee05bc2cc8dc48087029c00981b301860b8c02140c380461aac8cd874702c5010e053802f0dfe145447885f31112221c43888b502de07c407c80431ade030a021c0f90086296a0d9c013014e00bc37f851511e217cc51d816f215e30d2009c013014e00bc37f851511e217cc0d98a95146a1a9c1718887116a35bc53841b380262314053802f0dfe23c42f98023036607cc6858d231186299401a81f1010a03e20f9c023090906ce51d8d231461004e00980a703661bec4bd8a5e836723c40098123118a029c01786ff0be607cc29f8029036507ce05386fb12f6296a0d9cd0b10ea230a009c8c5014e23c42f98c7905a6029c01786ff11e217cc4628515036607cc51a8d19118622cc2dc8b850a8a12ec2a380db01a225a47578a3b11923304176872f002507ce053802f0dfe06cc4788e95116a3144462853b266a0b4c0f985e5152907ce053802f0dfe06cc47885f30a2a1ab465d41b3814e00bc37f853b14260b8c0f988c5014e23c42f982d318f1057e46488c31711029e29d809f03662544472894d10c6252c28a80a711e217cc2a286fb0be601dc5e386350a2a22cc2dc84bd0f4e0a6c2dd81810d9600b421f8207040a355436f88290a0608343608889014a0dac0af896b10e906ce47880770c6a14542d780a70a7617cc01181b30a8a10fc8d8927f13d223dc1b08d351b2d138e054817f02bd06ce03b86350a2a17cc45a8863110a24fc3d3829b0b7606042dc84bd09221ef43dc836903661cd438284e30b422722053c52b0dfe23c403b86350a2a17cc053894d1296218c5e388b301f21e9c2dc85bb097a1c0c0c0829b121635bc4ba82a30d5a21f4444898b05c60e8a053c8f100ee18d428a85f30f7a1ee44e683d30e6a07c405388b510c6221449f85b90b7619f407c40a780ee23c431a89cd03e21ee439a87bd07a614542f98917014e234449f85b90b7619f63d3849102aa0e4c33e40a791e217cc03b86350f72245c3818e1106d214540538a77192202742a2846d0882228c466849d0b7222c4398894305361e9a053ce110c6a0da428a8d6f12ea1ab404e80a6922f3e946b791b29217262445b40a7814e117247dc0dd10e923de0118d2e91e3046c531409f813e1bfa476c3df08d9188e31a8b3f139907ce50c8a1b1446188c51085df21e506660cc81f291b7137c42648d782da0e2a469ca8d0cae35ba436c86d06764ef22b3d0ff0acd231e0118c4e8297052c46446a1811a0fc435048c58236024a460c84b08d91fbe06b80df0fdd22ae1e588f5108f0ccc60c48419d9a1e7a413c3ed04f11b261a986c888ff11fc53a447988f236f23f6c0ef0ac1090e121820f0e961c6a0eec1dd1cf11fae3b2850b0a1a2b9400b41cda08607346a347d99006081a1b1c02306c639fa3e4d0fd0f75046e011811a8dff008c08d8a6084531afc01186ff0dc21b7c114845905fa320a3d6c33b04111e76663853086bf0bd483140538ede2d0c628805285a70d7c16941cd839a) (ReplayFast.packedGroup 6 0x2a9c37f8aa507fe1e3c4938aeb05ee2a8c4c080850e8e00ec52687cd0f962a4417583d318ae18bc15c84d9100d123604c871887eb1cac10342f7968e2a9c02282f680771e1401d91a709c900ee3c2906f00750fbe5eb8a8285ef1c0c07c420b808a2a820dfc9f90dfe2a9455383ff0f1e2a9c4938aeb12520ffc1f7820b07a61b1c1fa8a4d037e28dc17b8c1705d60cfc56f822713b90fd61f7820b0d8e0a1c8f487510e350fbe10583d315520fbc4fc8aa70786249c5bc8e830f750fbe10583d3155229342a08aa107de2a9c5eb83f487df1bfc5528083153e26041ff83ef0f1a190431f8929125e249c5e38b2716f23e9c296420b81062a7c37f8aa51302123455089f9154e0ffc3c68929125e249c5e38b2716f2082c554809d0aae28dc2c88a4d0e5e383c7d3885e8b230a1c1af8a608417082c96345578dfe2a941ff878d124e2de40418a9f013a24bc5938929178e260439780071c2e293442f86411d11123636380210dfe2a942a08a4d050e373c1098393032a0f3c246806d045e307c5028a368a8339f437f8aa507fe2e643638007188628da296c72f10bd00160028e4e8417082c6e782130392065400e420b841614b452687350c5e1b1c010808319a61d1c55486730f72149c4a589f9154e001c92c8a368a5b293404187c30ce627e42a0420b8d8e00847138a4d041627e42a0871909e612cc267852c8a831bfc55383ff154a18bc3c28e81155114b637f8083154e0ffc5528775149a1e3c4948719000e13cc51b8f312685082e3638e251c4e2934363871b05d6082c38c8f3113f2293436386ff154a2a9c1ff878f1252001c51b86770dca14447208aa08a570724350408381062982191c7270e4a081a117d07908b61b9411783230f2913d6238848186762f443fb43fd88e21ad44978927164e31447c98bfd0dea1ce406443ef8dfe2fcc55243ed8a3e23221e7d3a909e90e5600390c2810729cc1ca83ef154e0f3c55086ad0dfe2a941f68735010628dc29587b307260eb452683fd05ca1a5450f8c9d125224bc02a8b27061a30fc06684811e222a421fec39507de2a9c550852b0f660eb48e682df07da0b2c2a083f707fa14b48ff452b810628dc37f8aa50bba185c2958a83143e112c096454187da0e541f78aa7079e2a840418a3703c2100466987b315461bfc55289810bba185c6d78a83051e112c3c88929170a09f439287e487ef23e48e643ef8dfe2a9455083ed0e6a19fc1ff83ef15521e346c5892f124e2c9c5bc87bb03761ab40a780a1126e19421f7c3ed0e8e0fda1cac3ef072913ee16f84fa8a7f3a34402810300e50fbe1f783f787ee2a8a251c2e320a10fde1ff86ff154a1e3435a83ff07da1cd437f8aa5010628dc33f8929125e249c0038b2716f229345fe91d50de22a4423783f71b161eec0dd82b30ca10fbe36583ed0e6a1bfc5528083146e26043818fb70e8e334c5538aa903c20ffc3c68d8b125218bc5e38007149a0f9c3ad86a50bba1e9c1c983a1073e22dc20a84b90eb20fba1f6c54d190e2a9c07c8083146e321c55383ed078624a40038a4d094630bc14282df0fd5128e6438aa7010628dc997850d2256118e526800712520f0a1e7c08308c50266142827f0132005c25190e7079d14de37f8d0d15490f0e1ff83c287db1bfc5528083146e0d241f6452b8c2e18746d7861b077e14da1f6c083146e1bfc55283ed154e4cbc28583eb085a29321f6c3ed02a22aa437f8aa50f560f4c1e084010c361a943178bf287db1eac28683c087d70f94312415185be0fb41f58150812f025c3c844f79522287c56f8e068823142c286801720ee36641f582d725c9020e0418aa905be0e5402280f90e8e104427b850b18ae0a0a208c08315520b7c683428385be0d44208408385061bfc552839507fe1e341a8808285070b7c27b82830eca01340e644f7a0ee14343b244ef8e5a09620edc12103b513b637f8aa507fe1e3c60287a313022a7c32b82d286c303bc5da836089a7089c19187ec897707a42ce813320ee2ea21ffc3ff08c60d1437f8aa50696298450f81e90d2a0b7c5d490770a1a14b455482df07fe118c1a286ff154a1e2c3b280838e6a020a211c5f31b210ffe37f8463068a2a943d184231506195c25d8aa1046a0d2c5308a1f02de0ffc4948b85178e1e9c1c989fd22e112ee37f842315062a943c58929178e2e1447587a30cae118c1a287a7072636842a2854b019a168c2a044238dfe118c1a28aa50696298450f85a5241a03d43c58929124e2f1c4378b7905be03e421187a70726484c3c08e2b0ef61df417c8d1121f215942538d7903c5108e9068a4d05d61bfc54f8aa50bba1e948868a9118ba2aa43a38423218a1d92242c6ad126e217a231c6ff154a0d2451b443785be4a8a1ffc6ff0f162a921fbc24115510fbe53082df219e24d472f420d83161fea0fec6b909bd00de494805505c6114c37f8aa51552249c5bc8aeb05c641446868929178e324c5c2853b130200dc11e81fd08da0834780868083fb29844c086ff154a2aa44938b79125e2c9c49b809d18021dac54f83d303fa1a5450f403793021bfc5528aa9124e2de457582e320a234344948bc7192624bc5938b85010200dc29d833b08da0b04103820d103e2e6c78084c71b1204421e1c6ff0f1e2a921cacc87154d0e1e550802f15750d8e3c7892717e2)) (q (ReplayFast.packedGroup 6 0x18bc01787b524e2450c208868f215e15741ae895f03661e4449489271192314436741b3802606cc56142558afe1afc3a38719005e458c2858f310b2a462c00b83f104a916562bf87470d2e1afc38c802f03ba1bf435f86e117c62dd22c8c5e314c515fe35f87470e3243149614575802600bc0118a990a3607bc5618e390b7115b6009803b14d1152608a858c8a83004c8db453785fa235a27bc0130f162b0a246c48d0e35039607280ca89db1d14177891483bb07742b544eb80262b0c54d919d161615c2265c8d50322123e3a7801683ab258426a81d513ba44e483c910882370f5c03940138236004a0a4c4710a3632f204fc7e103ad004e0a488c7013e004a18dc02f0045035618d80d483af075c2f085bc88c718fc2bf4453918209c2201c11522310ffe52f8319142d0ff652e85df14c50fbe26787188027004c51743ed89fa005a1e7c89d00dd0c4e014802b062507c60f88a5480ef01dc56243c384b242a21d1d0b505390bde35f8719218a458a15dc79f05d20fb2154c6fd10a909ce60082eb015e0024337426592aa1b6c4e042478ed61b4468b420b84e609320eac0f52425003e007883a837f1ec41c9916482ef1ec40b6cc2f04fe1882041c0830f9902563a387ab05761f3489280838ee62cf438c403785d2137a011ca61006e2a9c5ed8022809703243794023806e2a9c1f786ff154a1e2c0258aa114e6112c0418a9f0dfe2a943568a4d004628dc4c0892911d62d0410e821b012a1fcc3fa87150e1e35ca04ac929125e319402a8b8508960254024834d257a32ac44740958d5a24a44758b41043608744978c65170a112c247848b098611ac3f287ef0bea223c2a4404b809600dc55380950f5205b455187ab07822cf426a857482db1bfc5528023146e293417286b520d600ec1234095949a012c04a8aa3028f1bf469c40958dfe2a943c5892716f23aec554404b806e2f5c5534037804628dc2318083004628dc54f898100962aa41e18929125e249c5e38b2716f2385c04e803715421cbc708885e806f020c54f804b15520254320803715060f0c4938b79013a008c51b8929178e385c4c0939908da051c3dd83d30dfa05b455187290e5609620b6c1bf0d7e2dd422c845b05fa0f3c0b38c76828f020c39a873715461afc16f86fd021f1c648628762812b020c02583c3124e2de45398aa9153e02740118a3712522f1c70b893111ca2bac02a83ff13020da4755853705c611b4229825880971bfc04183ff154a008c51b8a9f130200ec548878f1252249c4988bc715d6302447282e302da385c087804b012a048c2ee87a70d0a1a0c1cf81210986227a087c51f0a3a18e431e856d00e6020204ac16d0dfe2a941ff803b0f1e24c460489271522008c51b89810096043c5518a7307fa36d2025ca910a3e14746288aeb01062a7c4c08a1f09ee348404a804f047a01cc401804b1e91043e3a38085006e2a0c0b68511004628dc171803b15220fa437f83ff154a2604539810f087e45942ae85650726051c0ea416d804628dc17186ff154a0ffc01d878f124e31444948a9107d2246c0b68aa281331c646178099162505b6963862f04c900de10586ff154a020c54f8023146e0ffc3c78929170a17cc5e3816d0a7626043d3839f02ee00dc123420b8dfe2a941ff8083153e1e3c4948b850be6131c8b0803780761bfc55283ff0f1e008c01b8a3682ef2e1446485470d721adc3f7416d842a1e9a011c20b168e2a9c37f8aa507fe1e3c4938c5105ee2a8c0b6874700760fa40118a91258e091c0bb862f19ea287a0b6c20b074e0d9c5a38aa70dfe2a941ff878f124e2de417b8aa30602020c54f8aa91c2202749cc833b05524834011874907d62b8c6e088dc80470bdc55181bf0416008c0b683a70ee61c6438d84eb095a02640438ae308060922154caa70dfe2a941ff878f126223944948bc7170a020c54f8a830cae1e9c114c29b10ee22a448283a300b2062c0c382a90e61082e5a38aa70dfe2a941ff878f124e2de40418a9f149a08a45548e11013a082a114ca4d05d61bfc5528b47154e020c54f83ff0f1e24a45e38fa7170a0bdc4c0803b09962a0c32b824708464584366839b0451132e01d8a91149a0bac01187770ee62d1c55386ff154a0ffc3c7892715d60bdc55181bf099646f450f8b1d07a60a0a265c74720ee0ee438d84cb1291008e5a38aa70dfe2a941ff878f124e2de417b8aa301062a7c2a08aa91c220274011820b149a0bd41d384ed0e92334c1f589b51b9e1c4c68d44ed8a822aa45a38aa70dfe2a941ff878f124e2de40418a9f1c2202741058a4d00460bdc551816d0f3a15045548b47154e1bfc55283ff0f1e249c5bc8083153e384404e820b149a24a45e382f71546164436286c709e2021c541865709da1e9a278c3a705ea21e2222c6c70d8a1c5c27984f1088a333a2c8d289149905b61d382f715460fac6e7835f15c60a1404c8e6b02da155e362871884172d1c55386ff154a0ffc3c7892716f224bc5938929178e020c54f89811f4e14b410544ed8dfe2a940418a9f07fe0a6c17a878f126223944938b79125e2c9c4948b85130230f4550872d0142217c19d818b030e22a4154c54b08960aa2011caa9168e2a9c37f8aa507fe1e3c4938c5115d62de41808083153e2a4471f8d4918ba13b4526920d143e008c27b4541968e) (ReplayFast.packedGroup 6 0x1e444938c51033e1a546b58a12833f0c6c00882df04a20fa486490af0e9a142c57687670dfa095a058c51b0e5202c20a6c35d0832067c0a64627802203e20cec7030339000e173800281331dbc04c40538eda014a26dc63b09b5189628a89ec891b389c24645af8b5e18aa00ec5af003912ce2d784b2896f16bc25b45d98b5e19ca011c5d90045174e2e980228bab1754011417382e6008a305c60b0045183e30780228c27184c01145cb8b96008a0b2c165004505ae0b5802282e305c4011460d8c1a008a252c4a50045184630880228c3b19a4011461b8cb2008a30bc6550045182632980228c0f182401146058c0e008a301c605004516b63018022895f12bc01145358cca008a258c4b1004512a625480228a5f14d401145298a5e008a189c529004508ae172822a80330c4c00c419d8d960672001c0030b590b3e16783c689470d2425145ff990e17fa2f6c7a30eb9179639687fc8a6316bc46940e58a62039205ac0b5082112fe37e889688a312fc228410980521fba000c0010211140e31a85028bc300b4418402b8056204223cc6c508f1078e1a881e285f70a6417d454f8a9e0b1a2edd375077d0dee1bd811e8baf4dcc12a45cfa44201da2e3cc0f082116fe5bb84108b57175c01145a98bb6008a072c11501c9004e00991b486ab004c1aa45a38026482215ec013057907be00981ee853f004c14f45a18026258a22fc01308bd167e009862c8147004c051440d802610322cdc0131ee51666009890680bb004c02e459580263b922bfc0131e2d139e0098b56896b004c91544ad8026489a24ec013230d11160098aae8823004c4c843ef80262af21b2c01306c90f1e0098ac2877f004c53d436b802616aa163c013153109560098a8a84a3004c51f41dd8026289a0a5c0130f0d047e0098ab6816b00b44bc8c9912f902662dc85bf036a02d204aca410bc628e2042c49d0b7d020e23983ef237100d611e8dd31b56139c3a2402f978e00bc011930716da293c01a8a388023004c12a801101322adc53486ad005e008c01d8a990a36047c0f7808308be23244618c9b14f5020e00982550022026455b8a690d5a00bc011803b1532146c08f81ef0e8e2b0c71c808504a21dcc51f871905c6124444588b10b7100463a380950f521eac00883bf01060f02008c7a9002202543a3802f03460f1c15282a1058e1c6c3628c850e39004604a874718821eac3d480110107020c26790f081330954017870306d602645328a6b15f2052c00986ad12e200bc01187b5220a0b8c5e6878d07420e7c3968929125e249c103829d11922c9c575890f0f8e08f46e98c1909ce384c3a2414b86d6026408f825514ca052c3a381dc83ab075488641dd805e008c1b38a6b15f207743c28a2f05ea25c4396872f1c4e14c46c8878b07261fec494892f1262062c0c3841111d62e1459388e50c5e18cc31b89670d161f4c52e84ff196e26f44d080a504a6111452d832b09fa085c2338c2d00e63062208c78b180a360a0eec9710126077204cc36b02960d9c12a811f0e8e00bc011803b07d2021412892c70ee618bc04c8a4112d228ec2f181dd8f1624a46028bc71b0607743d340999c4e00bc01184110a362a6c58a854f179a0e4c04c4411981e104455c8a9513620dec3c78929124e24c46028bc7116631444728d830f2e16e425e8c9b0c86109e1e1868288231ab4346436b8296095408f802f00462aac531803b1526146c35682510d1a28e2128c747010a1dcc713848d1771052e12a811f005e008c128803b02962a4c5558a4f0d5a0bac565414b84a200ec12a802f0046052c4b68a571496294428d86310d5a1e2c4948c0520d62f1c6c182e316da077639687dc829700ec12a802f00461ed4381814b0ede146c291852112fa2a6c54a878b125224bc4938bc7164e2bac7d38b6d0e5a0a6c0ee414b807609540178023059e052c31882eb1c910b3e3e28ab882971d1c12a802f0046178c01780230f1624a445985bb02aa0b3c55c86ad02950b3e45985bb178e0b3c5b6836b1191094612a811f04a10fbe0d5874484a329943568a45005e008c3da82eb20d629943568a4505d605442b48a6315f229ac4b887030a42148c1758d910f160e741cd892f124e2c9c575872d03bb081c12c8819121e128411e8dd31832139c3a287e300f2384c1a1834b022105465658a5e823f004c12a8747005e008c6e68151023e07741288a68823f1d1c12a8151023e32dc6e6802f004607ac128ca4514be29941758a5b03431ab428d8aed08e206820f5c01314d106ce19d872f02b2081a04bc471012d068646488aa8287004c6a28a68827b004c54c888d14a9047e00981510e8e373412a808f0cc230c4285811f0d3e1a9409e81eb0b524384035856522023e84213413d8e8e19843e587770ee6054466d8c31027a050c7138719091a12b4065411f8e8e19843e587730e32004c285866102a2336c81587470f961dcc86d90ff0366065c3bb81a316de06843da8dcd12be1774618808f04aa00bc01184ad01961d943af811f04a2267409183ef14f62a2c55b8dfd147d0fbe00992090f2224a44758b85188e297425a8bbe83671d1c01783ef0c5505460a887470b8e1dcc0d987188763004c54c8a7b147e0ec455b41b38e8e39e496389091ad219840ee8255190e171c3ba8dcd005e3cc41a282d70cc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c2ac845b08b20efc1f78135096a094435a847105c60f2c28d831b030104d62ce81dd0b1e0b1c2aa86dd05be042c6ec87610ed23324349869d082a10642bf83eb05960d1403b81f1002e4be40e388650ba216aa07fc04b08b6002407f813500ee0bc45f481ed056a005c36e874f0ec10bc616e82d721fe01bc68481e70d450ad65f481ed0afe005c2ff84151af61f4209ac7b5026a060608986fd05be153402687550592097a09ac7b508b61b7436d82df0a9a12fc3aa82cb1be503fe004804b01fe116c11283c720ee094489581f1000e252c1f7831b062616b403b856102f218bc34f82d10a163dac66485aa81ff04d403b80ff1a121d3c2a640ff88b608941e3855120ee094489581f1000e230c1df818103ba0ad46b880ff058d0ad6614874d080d06067008ec50a160a9c2bf85ff0fa104d622d8225078e41dc128912b03e2001c4a58861139a18bc32282c7026a04042c28c2909f2153209ac25121823a3411d8345068e1bf416f813503b9012e0048b5f0a8100260048077030207ac1f7804b05e20c6c35a803b056905260f783bf02920b1a0c0c00900ee07ac0c0803b03dd06060048077063607ac0c0851b00760b1a162c6fd05be115c36f4181801201dc0f58bd7078e0fbc394872b05e200ec18d8445078e178c35a8411058e221c445893911be22bc45887a71a1615d42dd8181092e109a15ac44504aa177c28a82c703de165486682b911c632f4680847108ea114213dc44508220b1c0f782b4801300240f541578dfa31ba055c6fd0ed21d543b082cb058a0e341c4816b0ef6322c25f400985e200241f782550156012c08f82f10012055c1f7825504f637241288013088a0f1c35a84110852252c630809d1c220f7c177833b08da229c1048c930742037c49f894110ae3bac444890106221e4c0fc8cb288531ca43958411178e246c649820904b21c542148c61013a38444764429929a1f546e9427b8096047c178800902ae004c12a844503e207ac570894b178e075c1e385f3008a1272100c2ef0b3e229c300415787de055c12a40bd8f521eac30891248157055c0eb40098096047c0f580ab001207c400983c7008a0e54128400981560f1c0f5804b023e0bc422283ef002602f400482c703de372474f894b178e25343ea841104a2385c74582091ba6200a0fac23d180d00261e385690d6a0d9c29d8411008a1bf4128914b05fa002463780a502e608044a6894b03ea2222100c3130f72318431783d30baa0e2c305912a83eb1ad4394872b178e23fc70b8209055a21242928429084a0802004c2510e521cac29d841111ea2f1c48d8e1703ea0824004800d107907d6593894f0f72190404e8c6111ea23fc35a836704f607d4214871084f70c4c35a8367082223d45938bc711fe253c3dc8c61013a18bc32081f50e2232cc24888a70ba6016c13d8e1704a107d61578452817b0f1c2228d9d1296246c62c85110a36148c1638d9d12962f1c08f8411008a1bf41288e17041212840fa85b722960bf405e83bf0c5a18ac0ee86df0b2603a422d8561195a032a05ec5e30c6a104408a81dd017a0efa316c5e30c6a104405e45b7808a09442f18635082201b40348233097e0efc1e2862b022a16da315c3bf0bc618d420891190b2616de05e81dc8b6b149c75845738dfa08d462182650dcd0bc617881ea84f7182c307806f046e456c13d913d0adb0f1404344738c6a0b4a178c04b023e117c1718dc904a1012e365854100960bc40f84157888a18d4763404b8d96012c03b8541088a055c31a84728a7b187429a801688e707ac0ebc7ab0f5218441e0415787de1b2c2a0804b03ae11cc03b801302ae2d1c0f543979ba61fe20abc6af02f2252c4c1886f129a1f541ec90b312a61c9c392841104a2126438a8207072e36dc1b7815704da306c33a83be89331abc137821b047a2022239c36708bd093e2fa8bbc83af1b2c1278540813f22cc47f81d70b6e16d404f41d7916621bc1ba870d04de075a1f9c5d31f1e008a18cced919924c6c2ea428d8f8e0a7204fc7110b7209bc290809e80971b2c2a0804b049f0954055cbd703d5012e1f780ab009615b416340ab815618bc69b81ee8157111418d85df0a2a1c9c39286af082202ac1638ceb00761b8c3e6824f03e20fcc1468d5111c23ad2055c4450636177c69183be8097111418d85df07de1c9c39286af0ad207bc3a7874d002e012c18d851b07de10445c288b311920a3467685451fb60b840f880ab109e05540fa86a08097012c1f742f197b607aa025c31b0ad207bc4618e0508e6146c2b9864311ea1cd4357841100950a36459828d093216e2146c8b311923f6c17887e081a303442f04043808628ba0cfc6b50e722daa0b1c6fd05b608b43b08163046614f20b1c2c5051904762f4851511e5043608e86de81631b1421e404380861e2c1284043807628d40b18a390636249c628899b021a0c6428d809b125222cc5c28969002228f4058848314822f5c5ed8a33145a42bc2ef8ced1ee23ae402140b1947225a451a809b0161058e1288163033e132e34a84aa84af42fc00b416384a2058c255819e82c7432428581630225067e16f819f146a0904857825717d2432212bc31b002228f4518825112d2132c46a81a70e6a1ad43c88929125e232459385231ba61bc47668674833f28c4128831b0a36) (ReplayFast.packedGroup 6 0x18bc2d686a2891f1e2c494892f124e2f1c5938b790f4e384439785f910bd0ebe05c83470a9e164c02f80950692010c52190d90b460b7c23a8735068a07a43b292a30266142c5a6806f05421c747d085b50b5a0ebc25944758dfa025439a8dbf0b450eb6189914b18de09b204ac0950b461e2c4938b790692010c52187bb07a6132a04ac78b124e2de405c83490086290c2d18a3915c228b404a8a41075a1ec45ac860c812b0d243c5892716f2010c5218a3915c228b449888e512522f1c05c8969068e048c3d187a70f76337c3dc8e110992177404a85f907be017c317863f06761a44104872f0baa0d541bd817119a61afc246442399a2075a158cb791c1636cc23640b98bae0d241a385a3068a0b7c05c92a31472074c2118a4083a70b7c9518a390086290c3d984190bba074c5ed81d70c4628b205cc3490086290c2d182b1147211d452083c1075a28b41ec878b232224a4317809b0c6a21bc2948611017236da23ac5d706920ac42118a3888cb1ee446c86828563175c1a489690086290c1a385a3099607a41e98377148235944b787a70bba13242fe837107d642bc516878b232224a4493886f16f236dc1b78f610f7630040da82b10431114e1ef83e10d2111460b285d4886b31bc2974429904e109e16f8dbf1bb2123a20ac04b0a5e101e25786170ba50ea61d483ab179d0b6696882d919510b564938b790c6a178c16a43f78952174a1bbc3c1075a2cd428691df1aa232fc1fb4347895609441a381dc856b0fac1c5426d82e6175211bc13f058d0896322858a82b332bc3ff40ff80da01a42d7406b88f630a41e28563046e347a025c6030c0e01ba004c06b03d601846e481eb001201ac07f80610096180c303912b00de0b7437e8dd90ed20fac125404b84a20b8c07f831b00ee07ac004806b00c2321c1e3801307de1cac1b3804b04aa10440ac83d304da0ad40ee89e510b22c9c48086fd0d6a2f842888513058e18242ea85d3044a378c60384670b1a1dcc6af42b583d20dc41bb80170c360ad4352850d22550dde1df81e905ae126c7ee80a30b2e42f416343718a16185c352426d81fe0c6c03b815907c20f7c12881eb001201ac0308c87078e0fbc20883930742082419d84d904d90ad60b8861b07161df42ea426d84da04d400b426d86360b5c0554159801201ac0f5806101fe321c1e3826f04a20b8c18d807700260fbc395804b04aa1044136815907260e843dd86ed041225343f38eeb067e044c0ee8465020607dc250426f84a20d1c37e82df03ba37641f5869482b30b8c64383c70e521cac18d807704da279418681dd03d20564137851301460b1c30486a284df0b8c7e241598d760562136c31b00ee0d9c208885910a624045bc8aeb0f820cf431782250d6a221a112c5110ed6146428b85d309221c4480481ff11b501860f580ff00d600242a0860500c103fe0f5806b01fe2f6c1e341a387be0cea09ac6fd05be07845cb893481ff03e437e80ff00d600240f582df172e1d5489590cf0302079c3f440ff80d6002402580f907de03fc1718251188a15aa07fc6b504aa17a428a8887116a07ac12082c704aa0fa434a804503ba3284128406b8096095400483ef03e2117c0f582250a820f1c035831b0a2a1ad4443885305be01145f482510afe251434a81dc80d70fbc11283c70e521cac22f81f100960954208807707b201ac2f48135129a03fc1ce8ae1139a3004104873f0c960cea035c06b03e201dc1ec83ef08be39520cad0770a1a4d3a035c0090096095428982c70c121dac28881f100ee0f6411283c70a8207ac22f83ef0822065403587730026068c2e985d50922055413684bf02f6082438a826f06ee240c388426d899a1bf436f41a38c06181c25f406b8a260b1c304851100d616a42ea86030c0e01bc15a82dd0b1a160c63d85970d32400c76d8fd680d7144c16386090a22068c03581e70c0e1a8c2e98597056a486a0d1c1f107b209b20cac2550a260b1c304851103e20f641e381a3032a0dc4136c26d008a09421b8c773097e31148ba41a38c1207c41ec83c70b52175430181a320ee0ad4128800710c20bc43b984be85e316342c18597020207741a3833e856b10d47bc426d83e2055484991d90b0e21c42cb8857128a0772112c009190e07aa0acc6bd021104d628a8eeb11121af438587090fc233ca07fc871129a0dc41b7815b02b21c1c13682070f82192419d40b982aa1752025c1eb0096002405c80ff026a01ac036850d0c2a2f3c34f84d701fa0c4c27984b6826b03fc02580b9001204d421582a71822159a09ac1350226077209ac123026a0b1c2938563134a15e47ec9119097d04d61df83ef026a089207fc04b01720efc00483ef0b1e167416381dd01fe089427d8134844b11c465c88c3008a449c12841ed8d6a11c41e541358a221dbc28d831b0b5a159406681350af2094209ac347026a214c42d8aeb18122c7469483d303a62f5209ac30f042e060207fc59d03ba163c16380ff0a360c6c0eb8077078e13ec895907703e209441ec800721dd03fe27d859d03ba163c1638225225641dc1e381f104a2001c4618d6a8173012c1df80090822116c11283c701fe163c2ce82c703ba042c09a8393225641dc0f8845f04a2001c1a3886111864be458e8cf908d201dc1eb831b0a3602e47118072826b16740ee858f058e)) (q (ReplayFast.packedGroup 6 0x28c0f780050636173c16383bf02ba1cd43dc8471029225320aec08902ba00220a4cc550faa05242bb415d8146001418d80890b4601d41e383bf003e07bc22285cf058e10441a38123068a11c413c86fd06f61cb40ae88e3129a360c39784531825057662a87d5108e15da0adc15b02c21bf40ae41618146001418d8089077e1dac00f81ef0b9e0b1c39a87b9129a315464d415d8b46028c16f8763218a1aac38c86b506a9056e356837a8147001400f8089058e094417183470b460d1421b80a30bba012c2d682a70542175c289815b219a1aac004871f245a1ab4215811e82b710fc215805c814702242d18345068e10dc0f4800506361a541bb83c704a200f489581f1000e23d4461889b077e19fc2e7801f058e048c051854d06f611c460c86ad03560ccc63584810c9e15da051c0890b460d141a3843703d2001418d869506ee0f1c128803d225607c4003894b23be0f4c2e7873505961f0400b862f038e1a8c16886a50b56028c3ab922d02b61aac35686df023d056e39a80890b460d141a3843703d2001418d869506ee0f1c128803d225607c400388f5077e007c16382e308e20f2c0a4c3330df100f6301917506e20faa002c0890b4600141e38075075d001600f85a3011209441718347024602e42e7800503e205240ae84450bc60b1c322851b0822056c62a866d007a252c4a88bc71166140c4728e170f2e08143968eec82bb1aac04483470b460d1421b869504de0de41f585330b35056e4a682c70c8a11142f18e1105150526044800503e2168c12882e3003e056c137814882b7022412882e3003e168c1a380b90b9e0b1c32283b0800b022400f82c70b460d1c12882e30172173c322800481730b7c0088827084e1bf42cd814917d215fc34a401f8112007c03cc0110011007e2d182df011209441718347068a173c1d78075078e02e40f484370d2a165c1c983d3003e0dec0b087650a1a142c89581f1000e218403c81390c1214a423d86a305e224440254079877e1ab412881f1000e23d4635886107a615a41718411024605740ef887110e62224458872d0a2a09540ad80790e8610520adc5210ad2048c0ad81b3034e192c00b82c30e3a12447d085bd0bba16d20d9c07308ba430440e811082b7056c0d941df84a207c400388f518d6218420884ad26de056c13384150e3a1d0c259845d08362074039811121810576291815d23e905862cb8695086e0b7c66987490a02197c1f3840b0b0a4d3c8ba8c110f321d5c12e401f8b2e1a540f482df0dfa15340b08f231bb2334c280803f081616140a6801f08f502e604483450b460d1c1d78075078e1c0c2e783bf05be0944208844503be09e437e837b0d5a118c39680570172034c1888e1108da1cbc12c4311827214a404485a300ea0f1c1288347129a252c431800703e2389c17e811502e6032c06680e90bae01745ee41398962155a058cc1b1ba6119c23584a1014a12c456980b081a70f7c3a1823f0f9102e670b893916f24e6470b893916f238444a188e505c61ab449f88890faa215c09c85f9074205ec231856908da1174160832f0c5e02e461683111682034c29240b990961c0c208821b1faa1e4c12a8593017207c41ec837c817314a405c432f8d5a10444e687bd03e20cbc713809518321b142358da3014a353426f40578d5a118c1e382e30822178c31a8f55072a015c1d08dc30b3224fc49c874311122de429185211c22167c2368073043620044258274872b18d4356872d08c60e5449f894d0f2e38441b48218872b1cb439782e30d5a22247aa82a3053a0e5442887c70e8609d410d823d10150e5631a87b9072a253213cc2df04f21d8a1cac7d50d5a1cb44448dd30519058637e816083bf01d422283c70e6a334c3a4839503be045c0f883eb081e0e4c25a81d102e2178c31a8598896b11141e3862f0c3a178c2cc427980ea0f1c16f8251218a2c24036850904f207c41ca8735096909e616f83eb096a09e466944b58e3a1c6410786bf0cd6097216cc1e905b20ddc34a44018802477c1fd87b31d4e35421c7c77b0d8a05cc1c744ab84fe49cc1f585cb1e05125e25783ea8917374c20a86b709bd10566e986f30de208fc33a43cd9ba619d437b43af811200221a4c4af170223bc20a41d385fa31da0b0d14b18de03a41e640898692010c521808906aa3eac3c5892f124e2c9c5bc83af23a902261a48043148602241c98345068e168c16f92a31472048c381816106f61bf435f81d314821e2c494892f124e24c416a8b85178e31945bc88e5013a38449cc833b0fe6012423a85d722962dd463785db01d210fc22d848b097e11c430787830a9d11d6177890d067617cc14d82290e623e9c3448ad482c31c0c1a48043148602241c98345068e168c16f92a3147225a40b085d70f16074c494892f124e24c45208b850e5a2c9c5bc88e50be6028404e8e110e5e0cec103839d045105861a48043148602241c98345068e168c16f92a31472048c5eb878b148224bc4938c0505aa1cb45938b7901420274708833b02c21cd450883af865e1eea0b0c313147225a409187a50e5e0a2c103862f013605ec1ce8593145a02e671380950ee61b140b040958e32436c254806e811311d41bd809501720d244b4804314860d1c2d185db0e822f5c520848f147207a42ce84cb075e0f4c23891910112) (ReplayFast.packedGroup 6 0x2f4153809f06fa297453183fd148a145407883b305ea24a4023892686fb02f4153843307290de60f58a6d017a0a9c04f8a5d14ca1f5c53140bd813e02f41be8379028d0df61be81ea86f302f41e280bd003e44945b7852f06f20e346018285071e41521c6d125071a09fc1db87b086f3007c89283790b5209fc258893a87ab13a427643c58c2212a418388ef0a5d0de61bc85d5076f184c03743af872603121beca6d054e027c1be85a306ee1e3c4938b7915d60ebc57390af14ba298c5328a2f148a1ab419e89771c1e02743ed43af813e0a9c1be85a30f1e249c5bc8377017a29745318a65145e0b8c1d783df07c20ed6356878f124e2de4494809d04fa41ac3c9846c875f1eec3de87350c5e04e471381530c2618440378095224a09fc1c7437d817a0a9c04f837d14ba2b9c4b88a6314ca29143c586ad05d6034c8c8906b124e18fc31d86410a2e146457587db03660d2c74c40318ede25cc018437d803e0ecc6118ccf0c2618449d440bd817a07aa020c5f100810c6628a8b8506f902f605e82a7063229b457383958072298a18cca6d017a0c64078892716f20a9c531863524fd03c63c791e7068a168c61180f109aa162205ec0bd14cd0e065318e9f14bd02f653683810b461e3c4938b79238602f4573438186321cdc05e92ef129a3014621823523ce1dec270899c863307ac18c8a6c86ff24a4464892f164e249c0298983090621021bec8b30a8e138c7ed431986324a0a1bdcd3515590c6604f83190c7e19048cd897114ba299c39b878b125224bc4938b2716f247548e183358fb60cd2145c94d180a0a2a1bcc61107ed0dde2e3896886ab2fac4be4319854e298a0acc4490882056410342f385d2178482986d4856714542f5916e854f07ac17982b306aa45a481586bf0f561ea418c8dad054e36ba1aac2b322d2027c52e8a65145e0c76356854286331ea418e87aa85e729b418c82f2854f0a9c299871f16fa12ca18cd16900090bce8158ae7241d0ade0b8861b0ba90ace30287a88553191474042a591d62e144649053168102ee28980ba84db145476942678eda0b8c17684c906b106fe29485d282ef027c52e41538a5e09b204fc1eb16be298c52d809f02a60c6c4f885a30f1e249c6288d0b14be1e1429387a90f56371c310861f054e0a9428783c50eca11ec3a784e5002e1aa43e7415396be27c4536815314c6168c3c7892716f23df40a98a4514da27c451785a30f1e249c5bc892900aa0b9404f860d0dfa1ec41c9830b042e2f4c1ec91c282a7296c5af809f14c629b44f885a30f16249c5bc815304ce2edc6ce873507a6299c0bb82a92249054e5af809f14c61e2c4938b79125e2c9c53689f1145e25c42d1860d0626054c3d88a672386449404e8cd51a6a338415981bb08b6117423581be819f033c081812e837f06fc01bc2e7006d027e0f5809f14c9054617287c70fc221346c0829c813f054400889f116be168c0a88043225242bc3c6892900aa44444978b27148a1ab4464831b18b221bc4998a6312e2299c24c8ecd0f560e4c15b86330e721c9404f42b78a4615ec1ea425784361b620a9c60d0f620c1c892415193e22d7c0a8825714da07ac0a9831284af29b40f5815106262d7c7c580ef13e2168c02f878f124e2de47448a2f05c60e04576415194da07ac0a8912913e22d7c0a94199a2221cca0a9c5a31986220a0a8c1eb16be27c489481510c1a054c3178005033242bc30e8a2f19a604e43d88667037d0666306831913b2164c0c2cc1d129905b69d6846c82a70bcc2ea85d30b263dac7d085a082a329b40a889f102a607ac2d1878f124e2de447389d882a718343d4415182a2054c53681eb0c1a18841da8b5f13e2168c5b3832f05e21cd41e9816c82a729b40f581510c1a188414785dd16be27c41aa81230b462d9c178832f0f6e0adc3c7893111ca28bc5338a5b14c6054c2e3873d02823ab4342846d030a09620a9c5a316ce0bc419787b70f1e24c44728a2f14b6054c2e38a6302823ab43428187113d05465af89f102a21ec489283b703d60c1c2ec85a30f1e249c6288199156629fc6858a9c8333168c3c7892716f20c1c178832f07a61cd4713831f05fa06642b0856506d63e842688439050a0dfc23e80cb09fa095a0ccce2701d2066218fc6c5063d06661b581991ed6347c7ec855d03a23e842688439050a11f41f643078952008c00fc01f02e2334a0a8c00914da0de41bb8565087e27c42d1878f125223ac5178a6714ca1abc36a87b10726054c183815086ab168c1aa437993e2168c3c7892706ee15947d085d30c5e4a021bbc7b1072627c406685a302a7054c3c743718c120bce1898fa30ba507ee17985c4805707ec0154361a5ba49fa1aaca6306aa1e3a1a3c34706350d564938c5107fd0c6618983190ac10d1e1a38c5107fe298a1a3c92723cd0cce5b3832f9e821ee431a8a928657008c76c85d486330c4c1f983190ab90c46318863515390bc65db8b9515250b0e1b0806e84a726f4129832a8543149c8aa428b8f1607aa13cc013029d09be0f4859d0265099e31a8d8a84bb12bc2e9425b878e10c455841df8c06012c83b82dd052210620e4c04d04b5058617c8553010d05763bd86c70d8a2b320adcbc307e60cb20a4c4a90e3d028e01185d303923632044c48d15c5007e09c8e2702e500160ad8089003e))) (q (q (ReplayFast.packedGroup 6 0x1ba20fbc3a10bfa037c7fb41ab808e0b1c28980770d5a0f1c2088f2101b6230c47a894b15de028419d82e30b2a24fc3978c930f7d036e4758b85178e09f4464872f19260bca000c04700022a1c5468df101b6011c5468a330f1624a40038a490356049c2d141ab808e19fc4bc8a33151a29bc0248a810f1624a40038a490e462a244978b27124e2de449b8bc70e5e2bac1588dc3074218242948bcd003e0df20c7c05b040e22b42508507088611ac24340498f1624bc593892716f2028449b872f18ca11c4346876f025a217c19d87f7016a1fcc1a68048825b193c8c881b71b69036e3138a8e807b147428f803c816b0e845e6818d169500f602d82071126128422782568003000400880432336150c18d40198bd202d40eb4001808e036c0c7898915722aec00080191446075c2cb8609000a0a9c5324019808e2ae453b878b1252001c528892f164e01545c28bc9131219fc06e86250c1214a401e812d192e00642ee919b003e1752096c04701ba0d3455c89890ede2eac695839f040e1c540fb8cd5116d00f62fd8449025900661a6878b125201545c28bc91922325c95e906b08820b9c174803709420a741cf8018800329dc54a8a65008e262455c85131e421e2c494892f164e11c46ab80011446249c6288225000e29440f48695022600f489540018f1624a45c285131922249c628935508e224bc593805517920d3495e810508821284000820707a206aa0c7c0db031e1e2c356892911d6311c146800504f9063e023867f132a29f44cf86ad0f1631c4494892f043608745c282a518ca1dbc447871500b21fcc45487e512fe063c595804886171e344948bc704fa1cb43978c93040e1c5473742d98d5a24dc158cd0d10bd0a363978bc90e5a081c38a906b05d217843d786d881b7011c52089691476290c146878b1252036c091859710ea18240028a2f054f07a4089855b0d45036e0238a311d5e29043c5892f164e31ac4938aeb16f224a45c28a3b18e20a644b48a13000a099c3b7880510be17f406d8d8484cf1e2c49488eb1dde2324739826683af075c3c5402b8db20a64015428d808e29044b48a35048e1e2c7908929125e249c5c28bc7164e2de4628939315de14b2130c78f124e31445bc8aef06c5092e52f8c5115d62de42898b9b1c162bbc12c84a308d908ae3c7837703af21d449441c1808e11820afc10b17ed04c61f5801703c2104a068caeb25f102e658685e080eb18fc39e8d8a808f011c643804700ea1bf480882df04c101d60688075008e04c414680b9058e2a7451a831b17ae00445408ef70a8502e603a83c502be146c023800501722f6c857919b19cd02e603a83c502be146c098804700ee07bc2cd825117b60b8c05c813c82bf011c0988bd700222a3c55d8ab30bbe0c446294075838240ac0e087b5054e45a40028131049601d4857815f12fa2a5454b8a4b1dee28d450e87911252249c02a88c915d61c9c6558e8d100a08ac09481d7187508ae059886f008e2f5c18a872504fa145c115415f878a191428d824b03821ed415390af2336057a153c2d9008d070612580750f6a04c402381c1000a0f14185836717ae04a409382a705621e3c77b814514690a9e0238bd702620f14094824b054d0ac632285df0f1e05045b38929124e0da418c882b05610c2e1e287b50382001403a813106162a4c71d8a4a86171ed40e0800500ea0f141f690af0496146c32290cb1d02294a153caab155a1abc3da81c114720b8c0028ce700e9070602383bd17520a0c5ed81c10801092e0238c87008e2f5c5a3870300ea04c41e2812904960ffc093424b800a42bc72283ec80eb011c03a80088263011c16f83fd051a04c437e9011049609866998b088497011c37e826104961532146cb47008d04c60238bd70261075e023839307820c2c25c821b051904c606883fd054e466c0988ab3157629fc54780631582290c4cc8077000a1e44171892911d62e143938b410e4a086c3f285f506461c544644131808e0344098840f03ae108c54241d781a2103c023813103ae334418e440f80120a9e06883fd008e01d41e2840f15662aec53f8a8f16362e1449482a6881f03441e2804700ea1c0c1fe83ff150a049c31a840923210ffe002879100820c76555831d14710ff601d80468497011c16f875520220b2c28683c1049647321f6caab1c7629421e2c1d7008d0ede22c8f9c87671afc25584af17010e5622e87c70ca106ce17586ad18ce41ac4c1851703650e3e8c78e80871b086c69d41718a5214f40b8437f8a2a177c033437d8bba17520b8c25d0baa05c400b43798a52174c2ea87f124d10a9e0028790849f0b8c72042479466144c51a41298a2a04a2068cc87008d027e28d810b1949011e0f5804701a2010c18d809f0b46004452e8a6705c607f628a92f2824318dc0908684835b08f413a880e82ef31640fe88c881e30424123830e81a307ac02380110f162ec4023831b02ee24a4533851519d22912042c6b506fd00c628a8b850a8a111c2a38b5304da22cc46482eb006220b445284e3010902f612780d08083177c31a85151252249c4988141170a22cc5bc88e5008215142dc83691fce107c2e0404783d629b40238005017a0a9c04f897114ba298c1fe8a2f0a2a18d4780878f05c63a04494814111920c6435c86b70359011e0f58a6d06f2) (ReplayFast.packedGroup 6 0x249c6288b79125e2c9c5e38c050d5a003c00088c905c20164293816d1f4e17e451680f90f4e0e4c03381a9803e0e2c06283eb0a7a062e25785a882db290c3c6872f124e2de44978b2714723844242405994721cbc04d8a351b062bbc24240499b163a2439a80a509621c842d482850a79003e0238027000214ec5208ab1158e1ab43c68929125e249c02a88ff164e2de45758937014201242b4816d0ede44440d483670316005416082ef00fe3c9c453885104e206ec38180470f1a249c5bc86ad125e2c9c49b80a115d61dbc00a82ef121a0b04793887b102e24a402a9111126223944ca873300b2132426183a5061a02b4619800f084a2b543418c1b024b04943db85c88377011c5638abf242e0c242128cb28317011c3c68929125e2c9c4938b7901421ab449b8ab11b3a38440c541a9808e1e34494805502da1dbc888892f164e249c5bc80a10d5a24dc575886f1562295c70782c100fe20bc428927b1d323a346308bb7031f08f4105418b8a4206a20b6c78d049e24a2024c047158e1e344978b27124e2de405086ad126e31445758929132a2a6c024851d0a3e36cc039811b92ae36aa024c6ad119240041748048814f182c1834049808e2b1c4ca8a9b09d62bbc3cf4027804e004407c80270002010c3568791008e29f40088abf132a0c6c4978927028a2c9c575876f0a36148c290819f15362e74120810114ae172408d8340804f05b400080270f1a24a44758c4714da1e344938b791252012418985ad145e001c3918a4514ce0adc00f85d5004618bc30b84b10f7a005c17e80a680931e344938b79125e2c9c356893712522f1c3978aeb031628ba013c16d00020b7c0dd80271486012418985ad14fe066454e8791125224bc0038b2714b2053c15b801f0e6a0892024c027148605b40008b99133201540038a5903ca28ac0248a9d00be163c53f8c9d0e5a24bc4938c65043a1cbc0c7421d94560b8c706418f8d5a19fc14e821d200223241748037031e110c2358495106d01260248790843b1dbc10e4049924e1ab401fc51b1661009e0dd82df02da19fc000878d125223ac623803f062616b40cc8027000e095c35680491495009e356878d124e2de44978b27126e0284632872d0cfe28c451a84711b5604b419d88a90a0e121c2218027012d00fe356878d12522f1c397892716f224bc593893715d600fc0c5cdc30561061e3b287eb0a1a4ee201fc2450f1a249c5bc86ad125e2c9c49b8931181231445188a2d027e079451a805f142600fc146885e807f163c0bd85ef179a0e4c0c58187007e04bc08085870b0a1dcc3f892730a090a3632583e10f7909163c6892716f224bc593827d073a091213ec72f0d5a24dc42f826f87b2331212bc2b7003e334c112c5d5004642ec30b84a9164108761c687c683cb044c137912a837703e40b641a9808e015447586ad132a0bbc22e890d006e232488887c7043606a20ccc58f0b5a1824168837882db011c5208001008e19fc356878d124e2de4563892f164e02840dd81e5008e163c53e82570e061ab43c6892716f224bc593893701422bac494805511d605b436a8c2d098e3434023899505de11744868037033105b6023870311661ab44ca821b1a1a0b0422e816d105e1f1c02c84c91192398c25e809882db08740b641e5808e2b1c0238a9b0d5a1e344938b79125e2c9c49b80a118ca19fc9b18a7d098a04b42408c5115d6079471941bb808e2b1c3c6892716f224bc59389371252265490b83091b161eec0dd845d04fa19441718dd3044909f66e982ba81b7334c3af87610a16036a024c049148d095e2d68370844b1f1c46441f78f1e06ae4948007148904de09b86a282ef24c4472892716f2178c23241118a6e005a01fd3b5007d042630d845081e318d46c140df850a05c206dc2d7002d014628a8176800300140288079008e0004028844504aa0efc1e385f304a2047c20881ab0ad20b8c87985190a2e037c02383c7088a17cc17186e9073e0e641128077023e1ab4208872d01a6002412b82070e06086c6c7823d109219c442c405180a229740238a8d14661e2c4948007024e2922028c005008e00040288989157246345558a3b14ee1e3c494892712622e145e38cef16f22bac47280f90f4e1c0c008839f116e2aec2248ad502823bec2a580dd09461a22028c00100a2036a05dc04715622b1c5bc8e11132a467405d8a9a81b7011c0218a4112d228e45218a310be61e3c2258eef1252249c49881410e5e1cb45e6876f170a2de457588e50a963bec0c5825920a211b205cc04714d50146028831b002203e4023851515622afc3c885df12522e148008727056602e42a240518f1e24a45c2805501e21cbc06d92c500a20c2a06dc78f12521db43b780da81e3011c3c7893111ca249c5bc892f164e24a402a8995158e2ac4356827d01420b8c1da88c9222219040d781410e2a3db42fa820680a31dac35986b100a203c2000c001023e095412883bf00ba0b8c03c8005008e1ab41e384110cfe01dc0fb81090222086c146821d04ad0a361d085fd1179044658f8b408213011c33f8411078e01dc0fb85130a2e146406fc0dd01be1cbc39682590212206c13e823d10c2020419e81b7022107de35682a521e607dc4438fcf113623d42fd88e90e5e035c6358b410436063a12bc7150f7d08961d085fd01be)) (q (ReplayFast.packedGroup 6 0x1ad43c58d8b08c602d439489270c822de401283f4801f1afc1624001801e00040088060800300040244027a1b60f3a001c0910e921faa000c00f0012003c0018077001e0b1c0008645001e0ec2000c00f023e05fc1288001007e16b402781f1000e23d44a580a10d5a4f5c44d872d0e5e19fc29d82df077e053c23887350dea1d9427f802710722b5a013c17f04a207c41cc82e508221b4c704818310a62d944439133095a147428f81ff07ba167a001c00f0012003c03b8001007e003c0bf811f03321cb4397870304a2104429d86ad00ae054417180d3004e24fc49c88570fce1f544448b79126e148c29080150676167c103821b01b2000a013c3670e06047c0bf84111b86009c0f281dc804f081c06982e30d5a068c013886111ea01620a8c25102fe10440f8849d05ca2b5c49f8939043622245b2852102a1015e08f86ad02fe1cb43978703082217bc00d820700ae07c417180d303ca07740d180270b6221844a58c27100a11b20d1c771107e23244338b2700b3252c40289370675015e356800711ea252c49b80a107b23314236403f801e01e401f8049801e07aa01fc00f00ae0b1c0f78077088a047c000825100b21ab400481a312722de43de8e8907a603bc01f8048834705fc396872f0e460d9c35684111c2e081c42482e301a609d40d1894d12962224401821b19f5068e04e8db3067501660bf872300b105a639183ee804b00946dc833a81ff38440b487b90f7618fc0d14057801e000402b811e808f011c07f425b808e096a158c0470b5d0a9e02382ce854b011c2984299808e14e2138c04726c50676023819c84af011c70d424f808e248211fc04711750896023899e8443011c92a421d808e2f62102c0472129074e023919c8383011c90b41bb808e13da0d8c04725cd06be023927a835b011c682418b808e26520c3c047157d05fe02383c682ef011c520416d808e28a2096c047151904960238ab081c7011c56340b3808e29f2054c0471535026e02383c88133011c55c4083808e295a02bc00900ee1114128853b0e0601640338047088a01dc38183c70e5a020c49f893912861f545bc88e50142384402b8047078e21b45064083808e0f1c396872f088a178c1b3870300ee104470b87a70036015c156882f053a18d4356808311c223d44a5893701421ef41e1868708d9020e44886ad11d6020c62c88c9089e35343e34083916601544758099060a0c0c779907e80cf149c024801f07d614d40c54059808e1ab412883c7082207c400388f5129624dc0508e0f00fe11b4428839905ca1cbc00d8e170bf224e43748c2116ca05fc646401b8e5e13ba007c047001e2ae4313801a806f0c4c2d685d28037003c5328047001e2ae407c804700b200dc0078ab9157628ec4c4878d125224bc4938c05178e01540038b2716f22bac6e18a511fce29dc033864b03624e6462c846d08ba210c03d852311920f442be801b01520bec187407b80e6122c3db833c80cf1e344938b791b161ef439a83d305be061a02cc037001e28ec0008199008e16b455c8abb0f1a24a44978007164e29448d7804f8626007c0248497004500de0078a65008e003c5558ab9157628ec4c48001006e463c54a878f1a9224a449391b30e6e2f1c459800716f229443de8e8907a603bc024851b04090126053801f22563c0c1c5827f05fa01bc258860f004500f631a8176806f003c5558047001e2ae455d8a3b13121e34494892712622f1c5bc88e51c2e00dc3cb8d9d116e130c5064037808e003c55d8ab90f1a249c5bc809d147624a40038a5115d60004293856913120704053801f22562dbc0d880372732005435586b70d7211b42e280a50136012201bc047001e2ae451d80010a7606c401b839f053236c201bc04715721e3449488c9124e2de404e939915d600541608f2708da210c4098bc71c2e24c4472892f164e01542be85f70986088461280ad01c61494212868315aa0494378402785c61ab414e82a30f8e214410d81ac801f011c007801101f229ac023800f0636010c008878d01f21ab40a2851b00762a6a007c00f004e1e3449488eb188e29b4517804714d600dc3c68929178e385c53140378f1a1cbc4938aeb16f224bc59382d8801f011c0138001001e1e3449488eb178e311c397805900ce2acc70b872d00f62a748d282a31226081c14e878d124e31444978b2712520154356853b0e0600dc01e8803009e000a01bc8c916ba020c01b407b8f1a24a44758c47124e2bac171807b0163384c11f82bc80f7011c3c68929178e1cbc70b872d0546244c440829d040e001c8d286ad0f1a24a446485270ad229644938aeb125e2c9c381807b07a60fac19e85c909b208f405987451bea137a03dc07b07c60cf42e4823d01661f1c26f801f014e106c0e9407b8e06225435681a700f6334c3a28e270de2374c21284770f8e02c2033c78d125223ac623878d125e2c9c4938b790e5e2bac17180b505b1016600786ad004e1e3449488eb178e1cbc623893111ca249c5758b79125e2c9c60280010a76290c51c893701420164288876f00ce15a40b68fa70bf228b407c87a7072603c400f8b6f002a11b416088431e4e087c36a84210a4a0294169809b896218bc2d440678d5a24dc3968a390e5e026c51a8d83090a016c0d7812d211901660138a3914861e3449488eb188e) (ReplayFast.packedGroup 6 0x1440f8817f04a201dc163800710c2252c2d6803f07de05e497c862f05a20772028c0010016066402880e304e21e444978b2719c200fc0c34075885a2962027c5ad009e01c2028c00b0332000401f878f125201c40288a59000e290a028c92716f201449298a2c80e30b7c27d912b01550146494892f000e2c9c5238a4b270a2ff4529403f8dfa13ec2d683130d7e036c08484be807b17a428a8c9710e9002e005803d00ee07ac12a8251000200fc00482df088a05fc2f984110dfa1b2c35f82e300e2014416381ef04f6066c3dc83d30e6a032a038c071129a252c4318e9510e901c631a85f30f72119439a811d11c1014635f852900a20e4c8958c21060e085c26a86e680a314a400f80ad16de14d429e824307d61d2c166403f888a05fc2f9825100021bf40f8849d05ca0e640038ad7127e2504374894b042e240406b8e0f013a2f4c1f780130d6a36746308eeb07b6080201ec00b00021b2c01e8a8f01c62acc4cc821d14863d343c78f0114b224a4493893114da2e145e388ff19de2bac47287a705360e4c10a803f15821ad4104880d123621fc450871500a2145c11e833d010206dc1f1807d0e7609aa01fc703116e130c26386830a8a18bc2888515015900f601e8a63001600f40388a5d01721e3c00086cb145e24a45e385f30f4e0e4c14d8b85187233bc26d8a5f00ea00fc5334075926223944948b850e06010445b801f0a52130c2638b6f0d06152c31780cd01ba16a450b84b105fa35da038c0750f1e24a45e38a2f00c202e42f9930a80c304b40038a48807b002c0388127007a1e3c4948b8506aa018451c812515262bdc032c78f124e31445bc8aef12522f1c6498055273209a41e8836280c3002c01e878f124e2de4038812705be000437e86cb00ca018426d80c9146901963c78929170a0d5449888e5124e31445bc8bc70e06010403280a903a606b46098369066e208a032c01f0be61e9c23283930c5e2dbc29780ac807b2d9c038800b024e00f40328aad1bba26140928a3906f61eec3c78929125e2f1c5938c930e521cac10382e32732246c3cd80df83ea1c52032c127007a26140928a3900021afc3c7892716f22bac17193991a1a01942f4851504563f9c78087de80cb15a4294801f00ca0f4c065874b0a7a05c407280ac8197007c109871b0e32025409c8285095e0eac088403d85be000437e86cb0f1e24a44978927164e2de401e818b013a037c0c386b51a6a318432080ca81bf24c4472892716f21c0c35f80410a52007c06f862f015a1754072c5a9099e44aa06fc7b908ca1cd42ee80df0e3500f649888e5124e2de44978b2712522f1c5c282df007a17cc61c852902821e9c77d8465072618bc05680c9147a1ad463080cb866a3352064c929178e17cc3d3829b124e2de449888e51df605045c28c3919de00fc61c85f3116e131c56a93990a96037434440ad803e16a425884af05fa0ad2038c07100eb28e4092842d149d01c60388075145a3af451e407580ea10b40c3878f124e2de40d78c6080eb020c4b68a53007e1e3a038c00b001f051c000400b8016000400781ea80b3052c024400f801e002201fc929124e2f1c5bc8e170e561ca407f82068017000401f800b148628e451a8d490e6a0bdc86c400b801601645364067847e032a02cc00b017200fc3c7892716f224a40058001000e019c0a5805900931bf4024914b05f9019e94983610e6a0bda030c1d31a6a061a02cc38114cd00fe0058a2f001602e40058a6d0002002c0fb803f14c6116c22c805905fa149c37e8c6f16120b6c037810d02ce18d4072818524fd016617e85270dfa1afc03884bf18de334c0b380ed023100fe37e8b7500ae479c4938b7914c649fc31a8c6f22961b9c17e821704660182005c0010dfa0b7c0058a43147200fc51a8d490e6a016486c403f801628e40bb8a4305be000437e8a310f1600f4494892f124e21bc47f8b2716f22bac04e93991c2201fc17782c110a2229c417803f06ce019c51e90d90d6a3354670846b0abe32ca01fc177145a42bc92983d91d323a343818f61031d002e01f812501c6062c16f80010dfa0b8c06483d907c20f7c059800f0f16061c0e08929125e1ad403a8cd100aa23fc59386f320d6105403f82ef001602b442888a719660c34149900881931e2c4938b7918c21eec0c3873500b31afc087403f8002054401f40498dfa173461e403f80b2000416f86fd16ea0324024803f06260dac2ae860b029d03263c7892715d624bc59385c715662b0453f8a9d0d6a11c404b82e31d9a067c37a851f0a3a08f440380c90b8a18a46da403f8dfa2dd40a5803f05be012418980fb2296053c074860b0ac9016600082df0dfa115c02c41218bc604843d6415188b6053a086c16b0219053e16f8316821b183c19540d98dfa12fc637840280b3000401f800f0dfa015c2e3878f125224bc4938931178e2c9c57588e500b22acc5608a7f1c2e0b8c766819f0e521b7c3bd86c10d861b9c10b82331b6201841cf85e30242086202cc0010dfa015c3c7892716f224bc59385c7007e003c16f80590d561dec36086c30dce029410b823300c200f46ee837b14ea192c20a406182e60184307860b00dd01862d083ad019a14f41d78ce280b31b7c00040578b260432024c78f007a3774199403f885a003c171896d149e29645298a47270a)))) (q (q (q (ReplayFast.packedGroup 6 0x28aa014c03d001e00a40198a35019628c2019c17712d20d9c0058a310f1a24a45e3803307ce018403a8054806705dc0058a310f1a24a45e3896906ce013c01980559466284c28a896f0bce39cc3ee4029807a002c0148135000100a6007805501a200f40148055007a002c000805989f6016416f912b011e18640f3849b00e1023e27d806f04660602038c2df0dfa13ec00b80710a1637bc1c24055807a002c000813500a902365c288fb12cd01d632f81e10b2e045c9a786a303a214340cb82b080c3197c0f0858f02661a8c75b893480ab00f4007800b00020154023812d0a2a1e4449486fd01b6449c0c34055807a003c02780288067165c0f4803305ae433c24d8393172100a609385e90a2a1e3c2d38929005223ea027c00b0002011e2b4805f0b1e0ea437e81e5015e31d407e8ba307d60bf47b5838a807b00f40f5803d03e205fc1288007118601dc030800f001600041df823703c2197c02380d70b2e4d3c08b86a30a1a0b7c0a682b0808f197c0f0808d0b1e037a01ec03d017200f4517842d148a00f601e804f01c500f6030800f00160004365803d12d205dc5168047146617a451885e700ea2f341cd839d116d011e0f080011462032c3c68a35124e197c2c78b7902661a8c9298619015500f6030800b03c2023c00780010d9600f417280e9085a062c09685150166032c3c89027015224a435586b90d6a197c5c28187056601540b68597022e1a8c2c280470fe2098c23d40558f2224a402a80dd257a34ac1868449052e07ca074c1e1011a19fc21680b3019602a414c865f01bf04cc351861921fe0b74038c6fd097e1afc3aa403d810600f404181e1011e000403e878d0cbe149c2c789290d462f1c2ee861921fe1e9c16e839325a231ec035858480c301840f5800100161bf403840d784aa05fc7f881dc80e3036c0044061801e002c000807101ae038c0308176815f163c87f82dd01b61da43b08dd90eaa03a434d9013059601347b3825e80c302e4059878d124e314409f80a915d62de4494808305ca177406f80610a2a409c64b86b9015d037e04190ff01be0e4c37e80db02c5037e2c7878d125201541728b4b1602033410b86fd01bd035e03885dd0002035c4b48a43145a01d45178a3d19a61532074d0ff00ae08b48a587691bb204543478c290b09035e038800f01ae002a072cca32615035e21680d681bf149c87f86e10ac60b743b987691bb21a3c6148b4881af1774000803d0c2a186487f8bcd0726058c055c6bf097d01d63c68bcd125e249c1ce8b2716f2319c2494071801e01c403a8a431462327c51a407580ea02ac068c0a90166032e412813e815710b403eca4b193e291a038c071145e01d4038807d017101c6007800b00021b2c0388969148605dc5168a310f1a24a44978927178e2c9c5bc8c67015628cc2f3896f07360e7424988b68157149c2c7855d01fa31d422d84b30156494a038c07100eb01d40714071801e002c000807d01060b94038812d204e1ad40c380c98dfa036a038c2e50a4e163c7d9855d01fa31d4066845b0966005c05582d7030e01c4026816d193a24a44978055164e0c3c66a86fd042101f6005800f00fa10b401ec96d14921e4401e892880fb0004293858f1f66157407e8c75019a116c00b84b3055601c4055807d05ca0e645a5407d942a3274494892f124e2f1c5938b791b8601f2055c0170d7e4a9a03ec96d0926294a038c52700a1019627d912b022500fe3c780d1124d003e007807103d5003e007800b000200fc0328a6c807f003c0058001007e0194517403f80e202e43c7803f00e201f452e892716f249fc4948bc719262bac4978b2712e2299c8e182e309461ca4395891b0f36037c103407d80160004007807100fa00fc05c8a5d0f1e24a45e38c93170a0d5449383490d7e4d4c00b861b003e1bf421a85d500960a3c125407d803e1afc30485290baa16a42ee8607009612c404a827f05fa1cd4060839107260f4c68980b880e30004005800f00cb01c435f801f06920fac065821319a614bc15b86030766012a007c00f01c601dc027c0751485003e00781f103d60004128817f000e252c1ec87bb0e6a1532007c03f0016003c03e8001009e02ac3c8404f8cfe1e3c494892f124e2e145e3886f18ca2c9c5bc8c51009e25a45198a2d146a091c518939318ce2e6c2388f2115de35b4160846d05de09846ab882f115a0e6c7a78507090e0a5422081fb06e9013e3c78929000e472c4b68a4b00ca2922007c00f145e013c007c569001619fc00780c9145a28c486c8a3d0d6a359c3c5846f124e2de406b40c98002002c007803f019204b404181c1030e1ad41728791125224bc02a8b270de608ec30486fd05be03940f4859706ba1a8c21d804a81cb01340b68d2d04bd035e6c587bb18ce0f7432840c9801e00fc16f80010dfa002c6df875505960b2434a804d0f1e097c494821700aa018400390af1a562852007c03f001d02ae4938b790dfa36fc39a81af0f7500fe01f81eb007e29b401f800b000202ac064878f124e2de406b85ad0626052c93f80fb0c5e391c2ea83b702a5035e06485ad06260adc35f8cd3029604e45cf40c98b5a0c4c2c78fb30c1203242e987f1026e1612064c5ad0b1e18241bc40ab807e01f63c78a2f035602e2028c1571c8d013e0fb80b8807f002c0008199009e) (ReplayFast.packedGroup 6 0x4244543918d18ce384404e82eb1d323a3439b87a708ea1f6c02140358f1e249c575892f164e24a45e38037011a2a3c559899914b21ab43918fa70e5a0bac397805b040e02c44648915006a1c52046c78f124e2bac5bc892f164e24a401b85690d5a16fc050872f126e01441228007279a0bac00ac0150ca1020614480f880a3013c3c6893111ca249c5bc892f164e24a45c28a49149e06c452880a1013a2f34391822902820cea01bc051006e038c04c86ad0106062c33f85690f1a24a44978927164e2de45758c67126e0bac4e68e99002a232411e839480f70004118822721fe0b0a03ac00105be12ec1a8858f1d820a0c5b8850d0c2a134c0f08c750eca404c0e440378a4e01442c78037157629b403a8000806f1e3449488eb188e249c5758b790a4e01442c7807b006e15a403fc26f048a3f9c84882eb07b23a641398c590a7d01ee0008a51148a01d625d82df00ea157487f80f907720a445d4407580021e3449488eb05be0d44356843f0daa03e410b81c91f4208ec10782ff22e500de02885270b1e16b42ae86091f4200da028c56900a201560c5808301c6026409281af0d5a0bac069878d1252249c4378b7915d62edc3dd8c0118c2383c74c8e8d00fe0b04139853f10a220bc13b824d1faa1b62028c52700ce014403a878d124e2de402a8abb1dae2aaa02ac78d125223ac623892715d624bc593805507360e7412286ad05d61cb439180b111920a7415187c7122600d203ac0010a4e15a407c80750ee61ddc04584a9254e018203ac001009e1e3449488eb188e21bc5e3892706a214ec381807115660e1c35682eb0e5a3e9c3978887055a0a7415182071e4e2114428821f0daa09dc032883d072602dc96740718e061e3449488eb188e249c5758b7910de01c45558c67013a383c1758e991d1a0f64236823d1ec220ac425820a80e3000429d807107260e740ae877f05c21e34397892715d62de44978b27002a1212038c78d12521cbc4938b79125e2c9c4378bcd0992001c369806d830636da034c00101ea0a84307860b03c5019e522896d14b2293c52886ad0f1a24bc4938c05164e2de439789371c22217c2fc8bcd01f20e4c078806580020d440ae80650eee2c3c04584a917850196000835102ba0b7c3bf867705f2090c2588bc30d920722030c60b0a7a001202bc5e308e501563c68bcd125e249c2f185ef164e2de44c28ab304fa2aaa028c97114ca29145368a630f1624a44978927164e2de43978006809f0c040004049a7260982021c1030fbd005e15b8407002d00ce32783dd0f7900be766819f0241001629483f680030014000402984fa002e1ce85ef0f4d001e5e38fa71c1e1212000c00100f2002a000c0490016010c008800100661e3a000c0490016010c008831b000204a4032878f23a20512000c00b0636010c003804900020044030878f125200a452f4001805e0004005804f0ad61dcc3a9806d00d212fa027c02f0002002c00380110136013c028816321fd012600380b90016090400381f7008500be003800b00860044000802f0f1e0124019c31b0152061c28d803280931e3c4948bc706361b2c02a8dc306ee082417180490a46246a024c2e31d7212845678482805f001c05c80070016010c18d802f009100f62f18a84805f00f40038001001600441b285270f0a010c18d86fd009a299c3c78377125224bc4938bc7005e2c9c5758dc3101a0b8c07d914b21be029410b8a5b142e1ad462c84df047a203c19e83410e0e0abc08383cc807b001c05c80070016010c18d803d0093297428a8064807b000437e800b0f0a001c00885270b26015c22d845901b201a40798b4d0f0617740cb80e505fa03ec6ea4007801601e401e800b0086001c054831b05c600440c386b515d900a628d9126800f001c000803d0016010c008831b0092018401486fd026a109a014d0af25e6146c52580291439018654b8a79013e2892003c03d0016010c008831b000e04a40338187024a0b8c054863100c1019e00086cb00160c6c0088043007a0154003812905c64bca032c5e90b8608aa003c03d00160c6c00380a9024a18c4005804305c60c6c01e80a90a3600440c380618d6a09c465e40078002002c18d8043007a001c37e83e900220b1421381570ef614ac20b40598a36025a02acaad131a2a5c2f186310a361e3c4948c05178e22cc6c187970b7212f445b40498dfa0b7c214404783221f4400b8735034e105201ec03b0015001e3c78929124e001c6288de5149d00a60038338801f0e4c4b78a5c8017003c0f5800b001e00f40008009026a0322007c00f0052011c0248a6c809f055c077404994be032c52d4047805229b40148a2f005200f4007800b0172011c024878f125224c46048f35011a2972024c0470cfe149c00086fd12e2285c52d8c9d05c624a44978927126202d462c8b2716f22bac6048fe72732343422e82c1106a076c067848b00e601ec39a8081067a49fc061810107a61afc024848d22961ddc03340478002048c023822b14b9011e2cb86fd0a4e014402b86150c32116406c40338d6a0512014c03d001e002c0008029148600cc09a80e30f2224a45c28059151e17a4032849e806700a452180e3007a003c005803307ce018403a8a8f145617a482e403380520004005800f007a290c0718047151e17a428a8c9700ca)) (q (ReplayFast.packedGroup 6 0x23ac5e38c470016075c02c80630812016a02cc0010ad2001c1a2805f00b2164c07a89610ef6102c7d080c701f1014e3c58bdf125224bc4938b2716f2014c1a58a2080a70d2c7078bc71f4e2594511809d0a590126000804f00ce011402a856902461e2c494892f124e23ac5e38b2716f22bac6238049150a2aac4968ab314ea4f3435689370e5a3be40d9802b06b20f640dc823d06850126000804501f2000402a8067024601143c58929178e3e9c0318e590c5e249c5bc886f0a52001c1a280530ee601b41138b0f07260122036c7770ee601b42e9820521f101b600084a90962039c7144063809e23ac6238b851576095c0318a8f0d5a1cbc4c1854b0e5a0e8a029c001008a1e2c49488eb188e249c5bc8bc700ce015472c862f0c7e01b40298735212217943dd405380021b1c010852900a61c6423d84a90b06163483b813b1c5501b6000852900da174c2ee82050f4e0e4c87c877b0d8a039c909406d8a5212c43f8854880a714a40488535095e014c12e40678002011402a800700d21e2c5ef892716f203e403392fd00d7000417c84b11ab9019e000808b0c164bec002405b80722a1202cc0010b26022c84084d512c10156000804f000e25b452c8a4f008a0d2c5288a15148e1ab43c5846301a624a4493893105aa123c5c28b7911ca01a407c8e11149206c4381833b0451014e1028fba80931e9c0d88ae107b20bac39a8f6306dd011e1e987bd255500f62f4803c807f000417c84b1007e0eec051403780020d4401985d50ba6064c0b284a903c500ce000852f044e02fa017c2350dfa0152003c02f017200bc003808300920bac019816d0022061c35a818b063602cc57680a90f221974494892f124e366448d8eb9164e2bac291819f008e00da019c0010022061c18d84bb0065012601780070166049418d8791124e3144685803b015100de1758e3d067e041c039403383fa04b2017c053000e004418d87b500b200bc3c8893118123cd40198a530d6a00da019ca670d6a00ca017c00100b2014c02480070f0a00bc32e805b0a4e163c5a48b8f19b601ac5e7405b800e014c02c8011063629143c8893118123cd44948b85124e01445338a5d049e296c35a872b0a2a39cc0ac8544805f0164029800700221e344988c091e6a001c18d878d12522f1c49888e5124e2bac4978b27148a298c7d38a67005e296a02cc04900af000411a86fd06ae01560b786e080a700040228048808f0f4c023405183ae286a017c2eb005d01263138006806f292c02c8a468067297c01b8a16800f00cc536800100662b9c0038c0b241d00fe00084b102b500d602780568067001c00ac0450001001e00a80b9002a29b400a8a65002a00d43c68929125e249c4758bc7164e2de4623872f000e291452f8033090a3be452e4007800200543c6892716f21ab44978b27126e028449488eb0e5e311c4988c0910de00d401f8245000e0c4c3918a5f006611b4242884b073a2f342ee818d0306062453192f7142e04bc08280490ede15bc967837503fe3062024cc5110de1ab44648ccd04061e7c1b686f10f6e15c201fca45002b00d400a808301c6026405486ad05d61e344948927119e232201bc2eb02161e44494892f124e23245938aeb18a2147c28e8b1d19f23fbc1eb823d00e61e7c3788e330e720f5200ac001006a005455d8a51152a0e3c16f803f144612ec968907705523a04301850d0c5e139a00ac035002a266454e8a590d5a0bac3c691151252249c5478bc710de2324575872f0a22147c28d851d023608f440184df109a1c8c07c872d00ca081c1c987a703064b3a00ac01500a600d43c68929125e249c4758b85178e2c9c5bc8c470e5e02841228048802b014c01a86ad0f1a24a4497892711d62e145e3886f164e2de4623872f014224dc01b867f002a012652591cb0092292201bc78d124e2de44978b27014224a44758bc70e5e311c5c2803500a2001c01b4053800200d402980550f1a24a449388eb18a2311c1228a4b097619146ad8a1480ab013c3c78927180a2de419782f10f6e4f342df85e305a5014e02a83130b5a19fc356878d125224bc49388eb178e21bc5938b79188e1cbc49b8053002b0054019885f073a01b43d3405380024bdc01a8a152486292c6288aeb148e07142c0847108d21edc029880680ab0004189835100ce00d43c7892716f22b84494872f125e2c9c189814b0b7e1cdc03880071559010e00083130c1612a41f98175065100de5498a8515ee012201ac037006a299401b803514da00dc01a8a450ad21e34494892f124e23ac5938b7915d6311c397807f000e005201bc0370ad2020c071809900aa04b4356867f05d61e3449489271192145400a40358ad200d433f8043157629444c4878f1252249c5bc8aeb00fe00561ec82eb16f22bac00a89cc808700d401b805b151e296435682eb0f1a03e449488c90a2a010a00ad0511802005202dc0350f1a24a4497872d164e016c3c6892911d6311c12280f9008718240218097809a023e00080f906a20b7c0e681df1c9a020202dc8eb178e1cbc6238b85006a00dc524805b011b013c4b7820d12cd016e000804f01f21ab45238c7100862854026826705be073467883968087000430481e906a6165c0ef86a2806b013c01b878f1252249c4988b85178e2de457588e5006a2aec5558a511312) (ReplayFast.packedGroup 6 0x17c3058087094a174c31780291b15009e00c80b90022001c02b803c804b02241f5809d00da009a00cc0f9002203e401680350032009452e4019800e00b401a8059009a0064536402d81f2001c01a802d024e1e2c4938b7918a20094003800d0072012c019801f015a01a43178046805b00b407c400385be000c098404f87ca0a1404a402d800e00d4093804f004b14542f4800706ce1e2c6c88d7312520a6c01684c70049013e0058006806b03e400880f9001a00d402780670285013e0068057028500d6027878d124e314401a8067001a29b450b815f14bd019e07c8007007b025c049809d029602ba01ac78d125223ac62380f9009e015c00380f90102001c07c85270f1a249c5bc892f164e301402d8a6d14ca3f9c39786ad051a217c0bd85ef00de2f341c9803514c6163c244807b00ce001c02d803d01761dcc0608287010e1154253831f1a7e10f202bc527000e016c02580390116027405a845508f20fac04f404f81f20c4c003800d00b6016404080a7003e01f4045806f071601b430781a4801b015c006402b809e00aa000d04b0001030e2b98000817f077c00040bb84a60002044c089000102de0ae8000816b058400040b1a0c20002057c0d5000102ae6058000814b099400040a3845e000204fc283000102762788000813712ec0004097883a000204ac35f0001024e11c8000812325540004087810e0002047c2f90001022e0458000810709240004081a7ca000203fd077000101f683c800080eb38d400040719b920002036c0f7000101a6571800080cf0c940004063809e0d3a02fc3270001016e17a800080a3013c070404b874e000201ec321000100ee11a800080730d44000400d801a02e431380570071005e025800105ea007c02680168073003405c80510072048c01d8001000e0bd4260800d14b900e6028805b007a0034091803914b9016e0008357001a001c17a901f072616446c84051801a02e4028800701f2016600082f527ca007c026804b002f14bc011801709520d6a02ac609037d0146006805514da03e40038019009b000400f8050803300043c5892716f2001c00f82f50a5e013466780c517f20f4c60183f90f7616a40e58735003101560008357000e0bd426e901f20f2029c07c40198e2e12c400c809480a30a1c5b786c7029241e2026c0010f1624a45e38007072641e46c885ed0bba0c1a006c001001a001c17a83a7117100965c28bc7011900360008007241a0d4c1d38123086e049c026800d0316038c04c80b3044a04943c58929124e24c44758b8516f22394152802f030e06743938725042e0cb4066854b0bea1c3c103883303b238446068024801b000400383a706a610dc026920d02461e2c4948c05001900be003800b017500365c280f9005e00345a98978801b075c0068a8e809b000416f83a717720fa495a402f8002001c1d3801f00162b8c5b7895b07a614bc8c8862f0159002e0008529074e0bd40d44007800e002c0178142808b15b4000402f800200bc0268006805f002c01780b8807717a401cc5151ae600b40eb400b80020114005831b007600bc041809901520154059402f8c4e002a00cc0eb0001003643a80351509002e0008007068a002c0a18ae714da003400c8039005e217201cc001017229b40a184c109ba169407a859d05f24bdc89885630bba1e041c98b731a263784533401994da2b9c0499190801b00040038143068a00bc0038019028602e401c8971001900e60008597098213742d280f5221a25843bb82f9091210bc2c182db0cbe1a3c04040198ad202e400c80390002001c0a1804d868a00ba01cca5d000e0d2c522897114ca298c3c585f3232224a449381410c7e2de457581b28033000400381430032164c4b0877705f210bc5a4862f05162762006ca5b009e1e2c4938b79125e2c9c494886f178e23ac5228a6514ba1ab45a0872d0e5e3be4242835907b200340fc9191036a0dca00cc1d50001002e003800b003200a61a5816c8033000400580e30106001c1a280b3035e011404c80190976014c11082a680331ab409180e3031604943c58463007224a4493919116f22bac0e9863b0c8201a40d9812c801700040288007008a01340058bdf247a01f43c58929125e249c4758bc7164e2de4623802880170004026804500a2002c09184bb0d2a0f4c00c8a59153a2aec53f805585d6068200cd19100321914540404d80020114005805900020b7c02681cd00aa023a02cc001008a0b7c028800b000e0d1425d843720ee180c28684e700ab186c04040518016001c1a2805500a6008402c85150bd235cc016834b00a101661a58a1a8043000402982df0a4e163c5c7807b00ea07248ef90a716c200840f08133057d014e0008695086e014c0e783fb20ee14341114055800201140058007068a182404b80538002065421b40498002077c203400b8002002c02280530f1624a449788eb178e2c9c0248a7f188e29645598a9d157611c47d382eb0d5a1bd4835872f0e5a08f43ec40498f16249c5bc892f164e3194091804915564f345498a7508fe02846d984e909e9014e003805306962852024c92716f2027449888e5125221bc5e388eb0246311c0248fa718ce383c3448ad50d220bac0be4049800e4b745258a4723220cc46da400b80020154003804500a6048c024878b1252))) (q (q (ReplayFast.packedGroup 5 0x4005800f00230164004400f8002002c0cc82c7013601dc0f8845f001e0fbc009801102f225342d983be8023000400683ef03ba0b1c085811f00ee193432783bf04f207b447e851d0a3e219c03990c0801f000400580770b5a0c4c01c800f0ef600fa005c00d0002001c08f8077088a004400b825500321134163800b01f100660008019003e002c0348923058d00660008008802f0004008831300b6022c053800880230004222807703e2117c0088001000e003412a85f307b2047c35683bf00ba118c39690f30386034c3978519073a096414e846d102a38444a6895110c623942a58e6100a10046003800d0002117c0f88445023e01dc00882c703de317415c840d129a252c28f87e7178e1cb43978fa7040e0a8c250886b047a3a64860810b00c50046000807700120c4c007808f096201ac669874b0c3a01842d4807f21da071c5ea400f800200e418981f1023e022c30584a9004601940218155072623a45b28db6801b0004208400782fe000601380010032001c00b831b0022003402d91e712522e1400780b1019a259c52e400f8032005c00691e712522f1c000800f06350006008800700b600a40008779014a024405885650c2a01f2000c029000e005c18d801100b600ac058806d007600b41f88045003a0e0c000402d800e0044014802b0076016c058806d0712083c0228d27000301bc22d8000805701f430a80a28053005c00c800d068e00340a18007002e004402d8c170a4e029404885650ab602c2013c0190171005e0138011002e00340a14027804e006400880ab14da1e344938b79125e2c9c494897114ce470c35a8cd5126e0f8419a40278032297400880c3000d0066008801780e2001a008c019002200ac0544011801a00640b68027025a005c00880290f22249c6288187063614540c58647010900ae006801902da009c0968007002e00440148791063614540c3892909062e1404c87850ad6049412d85df0e4e02f47cc4017803202e400c8017030e038c0e08027013200340148791125224bc4758b27142208ec01c82df0392085c0ce40178032038c006802d00521e44494892716f2005a001c04f009600e400140178032009c003812d0096005c28a80990d5a23241768b8504da260c381818b1fce034c146846d006217142f584470055005e02d801f0502005a016c7030032038c013812d013204940dd8041005e249a013c0190172001c025802707d2027a013c02d0032009c07181c1006619fc003800d00b600e4049807500f602cc01480cb053100ce00c8cd1024900b600c80b9000e012c00c80270636038c0e08313001a016c01c80970116) (ReplayFast.packedGroup 3 0x2e003800d0002001408f8077088a002c007836700b6012c008825506fe22d449c872d0e5e0232008c04b007202dc0128cd307ce01a40de8bd4801f001c006800103e2047c00284450bc601dc31a845f081a0f644e685230a4225344a587e7178e1cb47d3872f0036081c43484a1047a38f41a180630256188a005c00102d2001a002c0010016004400080090002117c0078255001619fc08f86ad00ee001416385950a26253414f88c91132230c47a801303ba042c1e58471077d004e000851302460efc2388405014236cc2404005807202fc02985290c12015402485d5000a00dc2588de323ee01fc0419074801f)) (q (ReplayFast.packedGroup 1 0x22002c005001a001c00082550a2a17a408f845f0002095487983be801b00040028077001a0b1c322851b0016026c08f86ad0279003600580390041) (ReplayFast.packedGroup 0 0x8079000207ac00a800103d6002c00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h52 h54 h58 h59 h61 h64 h84 h91 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z4002,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1616,Z2353⟩,⟨⟨(R u71 Z301 71),Z3611,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z4113,Z1041,Z1041⟩,Z1800,Z2437⟩,⟨⟨Z474,Z3806,Z474,Z474⟩,Z1269,Z2016,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u6 Z641 6),Z3921,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,Z2215,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z868 u20 20),Z4024,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4133,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,Z2483⟩,⟨⟨(R Z526 u91 91),Z3840,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1309,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3942,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2268,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3488,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z925 84),Z4061,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1695,Z2392⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4161,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R u121 Z2522 121)⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,(R (R u27 Z1346 27) u59 59),Z2126,(R u51 Z2823 51)⟩,⟨⟨(R u71 Z720 71),Z3962,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,(R Z2302 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3574,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z1001 84),(R Z4093 u32 32),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1743 u100 100),Z2416⟩,⟨⟨Z442,Z3759,Z442,Z442⟩,Z1216,(R u7 Z1973 7),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3901,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,(R Z2166 u122 122),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨Z775,Z3984,Z775,Z775⟩,(R u27 Z1553 27),Z2331,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1624,Z2359⟩,⟨⟨(R u71 Z309 71),Z3623,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1822 u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z481,Z3813,Z481,Z481⟩,Z1286,(R u120 Z2040 120),(R u54 Z2706 54)⟩,⟨⟨(R u6 Z648 6),Z3925,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1476 u125 125),Z2220,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z875 84),Z4030,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u1 Z1658 1),Z2379⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1105 u118 118),Z4139,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1886,(R Z2487 u128 128)⟩,⟨⟨Z532,Z3859,Z532,Z532⟩,(R Z1319 u122 122),(R u121 Z2096 121),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z688 7),Z3948,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1509,(R Z2273 u100 100),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3517,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z986 84),Z4079,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1704,Z2396⟩,⟨⟨(R u65 Z412 65),Z3722,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),(R u54 (R u6 Z1925 6) 54),(R Z2537 u115 115)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,(R u27 Z1379 27),(R (R Z2141 u44 44) u58 58),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2307,Z3257⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3582,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,(R Z4099 u32 32),Z1013,Z1013⟩,Z1748,Z2421⟩,⟨⟨Z451,Z3775,Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1978 7),(R u51 Z2606 51)⟩,⟨⟨Z613,Z3907,Z613,Z613⟩,Z1430,Z2170,(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨Z784,(R Z3990 u32 32),Z784,Z784⟩,Z1564,Z2335,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z834 65),Z4014,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1635 u128 128),Z2363⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4123,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,Z2465⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,(R Z1294 u58 58),Z2064,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),Z2252,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3469,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z882 84),(R Z4051 u100 100),(R u84 Z882 84),(R u84 Z882 84)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨(R u1 Z382 1),Z3703,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨(R Z551 u44 44),Z3863,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1328 27),(R u121 Z2104 121),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u7 Z697 7),(R Z3954 u32 32),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2277,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z990 84),Z4083,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1716,Z2404⟩,⟨⟨Z425,Z3737,Z425,Z425⟩,(R u120 Z1193 120),(R u70 Z1944 70),Z2551⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,(R u84 Z1412 84),Z2148,Z2846⟩,⟨⟨Z735,Z3974,Z735,Z735⟩,Z1533,Z2320,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),(R Z4103 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1754 51),Z2427⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z622,(R Z3913 u32 32),Z622,Z622⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z790,Z3994,Z790,Z790⟩,Z1576,Z2340,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,(R Z4020 u100 100),Z850,Z850⟩,(R Z1639 u128 128),Z2368⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3652,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4129,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1869,Z2472⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,Z1301,(R u57 Z2074 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,Z2259,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3479,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z4055,Z896,Z896⟩,(R u65 Z1684 65),Z2387⟩,⟨⟨Z391,Z3710,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R u27 Z1336 27),Z2112,(R u51 Z2818 51)⟩,⟨⟨(R u7 Z704 7),Z3958,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3568,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z997 84),Z4089,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1727,Z2412⟩,⟨⟨Z433,Z3749,Z433,Z433⟩,(R u84 Z1200 84),Z1958,Z2571⟩,⟨⟨Z590,Z3897,Z590,Z590⟩,(R u84 Z1416 84),Z2158,(R u120 Z2892 120)⟩,⟨⟨(R Z760 u32 32),Z3978,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u27 Z1547 27),(R Z2327 u125 125),Z3319⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3599,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,(R Z4108 u100 100),Z1034,Z1034⟩,Z1783,Z2432⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,(R u121 Z1252 121),(R u71 Z2003 71),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3917,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1456,(R Z2196 u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z798 1),Z3998,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1585 u91 91),Z2345,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z4005,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1618,Z2356⟩,⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z4114,Z1043,Z1043⟩,Z1803,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3809,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1274,Z2022,Z2700⟩,⟨⟨(R u6 Z642 6),Z3922,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1466,Z2217,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3433,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z871 u20 20),Z4025,(R Z871 u20 20),(R Z871 u20 20)⟩,(R u1 Z1650 1),Z2376⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4135,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,(R Z2484 u128 128)⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,Z1312,(R u57 Z2083 57),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z679 70),Z3943,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),(R Z2270 u100 100),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3489,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z4062,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1696,Z2393⟩,⟨⟨(R u65 Z408 65),Z3718,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u54 (R u6 Z1921 6) 54),(R u121 Z2523 121)⟩,⟨⟨Z566,Z3878,Z566,Z566⟩,(R (R u27 Z1348 27) u59 59),Z2135,(R u51 Z2824 51)⟩,⟨⟨(R u71 Z721 71),Z3963,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2303,Z3254⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3575,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z1002 84),(R Z4094 u32 32),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1744,Z2418⟩,⟨⟨Z443,Z3760,Z443,Z443⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1974 7),(R Z2591 u122 122)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,(R u84 Z1421 84),(R Z2167 u122 122),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,(R Z1558 u32 32),Z2332,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1625,Z2360⟩,⟨⟨(R u71 Z310 71),Z3629,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4120,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u27 Z484 27),Z3816,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1291 u58 58),(R u120 Z2045 120),(R u54 Z2707 54)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1477 u125 125),Z2221,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4031,Z876,Z876⟩,(R u1 Z1659 1),Z2380⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,Z1889,Z2488⟩,⟨⟨Z533,Z3860,Z533,Z533⟩,(R Z1320 u122 122),(R u121 Z2098 121),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,(R Z2274 u100 100),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3519,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z987 84),Z4080,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1707,Z2398⟩,⟨⟨Z417,Z3724,Z417,Z417⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2541⟩,⟨⟨Z575,Z3882,Z575,Z575⟩,(R u27 Z1385 27),(R (R Z2143 u44 44) u58 58),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2311,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3586,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1017,(R Z4100 u32 32),Z1017,Z1017⟩,(R u51 Z1749 51),Z2422⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1988 71),(R u51 Z2607 51)⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,Z1434,Z2181,(R u57 Z2926 57)⟩,⟨⟨Z786,(R Z3991 u100 100),Z786,Z786⟩,Z1569,Z2336,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z4016,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1636 u128 128),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4124,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1860,Z2466⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,(R Z1295 u58 58),(R u57 Z2067 57),Z2739⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2253,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3470,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z884 84),Z4052,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u65 Z1676 65),Z2384⟩,⟨⟨(R u1 Z383 1),Z3706,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨(R Z552 u44 44),Z3864,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1330 27),(R u121 Z2106 121),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u7 Z700 7),(R Z3955 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2280,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3563,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z992 84),Z4085,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1718,Z2409⟩,⟨⟨Z427,Z3739,Z427,Z427⟩,(R u84 Z1194 84),(R u70 Z1946 70),(R u54 Z2560 54)⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,Z1413,Z2150,Z2847⟩,⟨⟨Z739,Z3975,Z739,Z739⟩,Z1534,(R Z2323 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3595,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),(R Z4104 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1760 51),Z2429⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,(R u57 Z1235 57),(R u71 Z1999 71),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z625,(R Z3914 u32 32),Z625,Z625⟩,(R Z1452 u61 61),(R (R Z2193 u44 44) u59 59),(R u121 Z2936 121)⟩,⟨⟨Z791,Z3995,Z791,Z791⟩,(R Z1581 u91 91),Z2341,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z4021,Z854,Z854⟩,Z1640,Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3653,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4130,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1874 u5 5),Z2476⟩,⟨⟨(R Z521 u91 91),Z3835,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1303,(R u57 Z2076 57),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,Z2261,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3481,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4056,Z898,Z898⟩,(R u65 Z1685 65),Z2388⟩,⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,(R u27 Z1339 27),Z2117,(R u51 Z2819 51)⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3569,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z998 84),(R (R Z4090 u32 32) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1736,Z2413⟩,⟨⟨Z434,Z3756,Z434,Z434⟩,(R u120 (R u84 Z1202 84) 120),(R u7 Z1965 7),Z2577⟩,⟨⟨Z596,Z3898,Z596,Z596⟩,Z1417,Z2161,(R u120 Z2895 120)⟩,⟨⟨(R Z763 u32 32),Z3979,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1549,(R Z2328 u125 125),Z3320⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3602,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,(R Z4110 u100 100),Z1035,Z1035⟩,(R (R Z1795 u100 100) u115 115),Z2433⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1457,Z2202,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z800 1),Z3999,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1586 u91 91),Z2346,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z4006,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1619,Z2357⟩,⟨⟨(R u71 Z303 71),Z3620,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4115,Z1045,Z1045⟩,Z1806,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,Z1275,(R Z2034 u56 56),(R u54 Z2703 54)⟩,⟨⟨(R u6 Z644 6),Z3923,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2218,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨(R u84 Z872 84),Z4027,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1655 1),Z2377⟩,⟨⟨Z368,Z3665,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R Z2485 u128 128)⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,(R Z1317 u122 122),Z2086,(R u54 Z2759 54)⟩,⟨⟨Z682,Z3944,Z682,Z682⟩,(R Z1505 u32 32),(R Z2271 u100 100),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z981 84),(R Z4077 u32 32),(R u84 Z981 84),(R u84 Z981 84)⟩,Z1698,Z2394⟩,⟨⟨(R u65 Z409 65),Z3719,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),(R u121 Z2531 121)⟩,⟨⟨Z568,Z3879,Z568,Z568⟩,Z1375,(R (R Z2138 u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z723 71),Z3964,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2304,Z3255⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3578,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1003 84),(R Z4095 u32 32),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1745 u100 100),Z2419⟩,⟨⟨Z448,Z3762,Z448,Z448⟩,(R u57 Z1223 57),(R u7 Z1976 7),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z610,Z3903,Z610,Z610⟩,(R Z1424 u91 91),(R Z2168 u122 122),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨Z778,Z3988,Z778,Z778⟩,Z1562,Z2333,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z4012,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1627,Z2361⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4121,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2462⟩,⟨⟨(R u27 Z490 27),Z3817,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1292 u58 58),(R u120 Z2051 120),(R u54 Z2710 54)⟩,⟨⟨(R u6 Z651 6),Z3929,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),Z2222,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4049,Z878,Z878⟩,Z1661,Z2381⟩,⟨⟨(R u1 Z377 1),Z3696,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4142,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z538,Z3861,Z538,Z538⟩,(R Z1321 u122 122),(R u121 Z2100 121),(R u54 Z2770 54)⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,(R Z2275 u100 100),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3521,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z988 84),Z4081,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1710,Z2399⟩,⟨⟨Z421,Z3733,Z421,Z421⟩,Z1158,(R u70 Z1938 70),(R u54 Z2547 54)⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,Z1391,Z2144,(R u120 Z2840 120)⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2313,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,(R Z4101 u32 32),Z1019,Z1019⟩,Z1751,Z2424⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1993 71),(R u51 Z2610 51)⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1449,Z2183,(R u57 Z2927 57)⟩,⟨⟨Z787,(R Z3992 u100 100),Z787,Z787⟩,Z1570,Z2337,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z4018,Z840,Z840⟩,(R Z1637 u128 128),Z2366⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4125,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1863,Z2468⟩,⟨⟨Z504,Z3825,Z504,Z504⟩,Z1297,(R u57 Z2070 57),Z2742⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2255,Z3086⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3472,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z886 84),Z4053,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u65 Z1679 65),Z2385⟩,⟨⟨(R u1 Z385 1),Z3707,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z553 u44 44),Z3866,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1333 27),(R u121 Z2107 121),Z2806⟩,⟨⟨(R u7 Z701 7),(R Z3956 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2283,Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3564,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z993 84),Z4087,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1724,Z2410⟩,⟨⟨Z428,Z3742,Z428,Z428⟩,(R u120 (R u84 Z1196 84) 120),(R u70 Z1949 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,Z1414,Z2154,(R Z2858 u115 115)⟩,⟨⟨Z746,Z3976,Z746,Z746⟩,(R u27 Z1545 27),(R Z2325 u125 125),Z3317⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3596,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1028 u5 5),(R Z4105 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u51 Z1763 51),Z2430⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,(R u121 Z1249 121),(R u71 Z2000 71),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),(R Z3915 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59),(R u121 Z2937 121)⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,(R Z1582 u91 91),Z2342,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4022,Z863,Z863⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3656,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4131,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),Z2479⟩,⟨⟨(R Z524 u91 91),Z3837,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1306,(R u57 Z2078 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3940,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2262,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4058,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1687,Z2389⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4159,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2506 57)⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,(R (R u27 Z1344 27) u59 59),Z2122,Z2820⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,(R Z2300 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3570,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z999 84),(R Z4091 u32 32),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1741 u100 100),Z2414⟩,⟨⟨Z437,Z3757,Z437,Z437⟩,(R u120 Z1204 120),(R u7 Z1967 7),Z2583⟩,⟨⟨Z599,Z3899,Z599,Z599⟩,(R u84 Z1418 84),(R Z2164 u122 122),(R u120 Z2904 120)⟩,⟨⟨Z769,Z3980,Z769,Z769⟩,Z1550,Z2329,Z3321⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3603,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,(R Z4111 u100 100),Z1037,Z1037⟩,(R (R Z1796 u100 100) u115 115),Z2434⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,(R u121 Z1261 121),Z2005,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u6 Z635 6),Z3919,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1460,Z2203,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z802 1),Z4000,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1614,Z2348,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z4009,Z814,Z814⟩,Z1621,Z2358⟩,⟨⟨(R u71 Z308 71),Z3621,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4116,Z1048,Z1048⟩,(R (R Z1820 u44 44) u52 52),(R Z2459 u64 64)⟩,⟨⟨(R u27 Z480 27),Z3811,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1277,(R Z2035 u56 56),(R u54 Z2704 54)⟩,⟨⟨(R u6 Z647 6),Z3924,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2219,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3437,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z873 84),Z4029,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1656 1),Z2378⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4138,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,(R Z2486 u128 128)⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,(R Z1318 u122 122),(R u121 Z2093 121),(R u54 Z2760 54)⟩,⟨⟨Z686,Z3947,Z686,Z686⟩,Z1508,Z2272,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3495,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z982 84),(R Z4078 u100 100),(R u84 Z982 84),(R u84 Z982 84)⟩,Z1701,Z2395⟩,⟨⟨(R u65 Z411 65),Z3721,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u54 (R u6 Z1924 6) 54),(R u121 Z2532 121)⟩,⟨⟨Z569,Z3880,Z569,Z569⟩,(R u27 Z1378 27),(R (R Z2140 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2306,Z3256⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3579,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,(R Z4097 u32 32),Z1004,Z1004⟩,Z1746,Z2420⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,(R u57 Z1225 57),(R u7 Z1977 7),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z612,Z3904,Z612,Z612⟩,Z1428,(R Z2169 u122 122),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z781,(R Z3989 u32 32),Z781,Z781⟩,Z1563,Z2334,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3408,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z4013,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1634,Z2362⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4122,Z1057,Z1057⟩,(R (R Z1825 u44 44) u52 52),Z2463⟩,⟨⟨(R u27 Z493 27),Z3818,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1293 u58 58),(R Z2059 u100 100),Z2713⟩,⟨⟨(R u6 Z653 6),Z3930,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1479 u125 125),Z2250,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,(R Z4050 u32 32),Z880,Z880⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u1 Z379 1),Z3697,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨(R Z550 u44 44),Z3862,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1327 27),(R u121 Z2102 121),(R u54 Z2771 54)⟩,⟨⟨(R u7 Z695 7),(R Z3953 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2276,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z989 84),Z4082,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1715,Z2401⟩,⟨⟨Z424,Z3735,Z424,Z424⟩,Z1191,(R u70 Z1940 70),(R u54 Z2548 54)⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,(R (R Z1401 u20 20) u32 32),Z2145,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z732 71),Z3973,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2317,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,(R Z4102 u100 100),Z1022,Z1022⟩,(R u51 Z1752 51),Z2425⟩,⟨⟨Z457,Z3780,Z457,Z457⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1994 71),(R u51 Z2613 51)⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,(R Z1450 u61 61),Z2185,(R u57 Z2928 57)⟩,⟨⟨Z789,Z3993,Z789,Z789⟩,Z1575,Z2339,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,(R Z4019 u32 32),Z845,Z845⟩,(R Z1638 u128 128),Z2367⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4127,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1866,Z2470⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,Z1298,(R u57 Z2072 57),Z2745⟩,⟨⟨(R u70 Z668 70),Z3936,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2256,Z3098⟩⟩,⟨⟨⟨Z88,Z3477,Z88,Z88⟩,⟨Z889,Z4054,Z889,Z889⟩,(R u65 Z1682 65),Z2386⟩,⟨⟨(R u1 Z386 1),Z3708,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1904 u69 69),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R u27 Z1334 27),(R u121 Z2109 121),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z703 7),Z3957,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2294,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3566,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z995 84),Z4088,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1725,Z2411⟩,⟨⟨Z431,Z3746,Z431,Z431⟩,(R u120 Z1198 120),(R Z1952 u118 118),Z2570⟩,⟨⟨Z583,Z3896,Z583,Z583⟩,(R u84 Z1415 84),Z2156,(R u120 Z2891 120)⟩,⟨⟨Z752,Z3977,Z752,Z752⟩,(R u27 Z1546 27),(R Z2326 u125 125),Z3318⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3598,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1032,(R Z4106 u100 100),Z1032,Z1032⟩,Z1768,Z2431⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,(R u121 Z1251 121),(R u71 Z2002 71),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),(R Z3916 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R (R Z2195 u44 44) u59 59),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z795 1),Z3997,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1583 u91 91),Z2343,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z866 u20 20),Z4023,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3658,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4132,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),(R Z2482 u128 128)⟩,⟨⟨(R Z525 u91 91),Z3839,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1307,(R u57 Z2080 57),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3941,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2265,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4060,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1693,Z2390⟩,⟨⟨(R u65 Z403 65),Z3715,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z4160,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R u121 Z2519 121)⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R (R u27 Z1345 27) u59 59),Z2124,Z2821⟩,⟨⟨(R u71 Z717 71),Z3961,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,(R Z2301 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3572,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z1000 84),(R Z4092 u32 32),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1742 u100 100),Z2415⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,(R u120 (R u84 Z1207 84) 120),(R u7 Z1968 7),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u84 Z1419 84),Z2165,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z771,Z3983,Z771,Z771⟩,(R u27 Z1552 27),Z2330,Z3323⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3606,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,(R Z4112 u100 100),Z1039,Z1039⟩,(R (R Z1797 u100 100) u115 115),Z2435⟩,⟨⟨Z473,Z3803,Z473,Z473⟩,(R Z1263 u91 91),Z2011,(R u84 Z2688 84)⟩,⟨⟨(R u6 Z638 6),Z3920,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,Z2206,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4001,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1615,Z2351,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
