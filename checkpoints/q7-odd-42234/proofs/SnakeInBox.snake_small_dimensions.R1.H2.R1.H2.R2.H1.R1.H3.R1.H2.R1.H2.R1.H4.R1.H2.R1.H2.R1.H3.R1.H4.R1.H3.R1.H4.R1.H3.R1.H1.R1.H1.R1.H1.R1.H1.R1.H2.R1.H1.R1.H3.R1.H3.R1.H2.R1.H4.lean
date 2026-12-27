import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2460639 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773386943) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 12214919222) (lf 29140078370853) (lf 29140078370853)) (lf 103916399648939) (lf 136903762026697)) (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (lf 140200551833775) (lf 15906709669)) (node (node (lf 7822122132367603810436) (lf 3408201) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 113812943986883) (lf 15906726093)) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835849238) (lf 5436465223) (lf 8892402629997261095088))) (node (node (node (lf 1335443) (lf 1157564759124410608) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 16912539772) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 120410684874907)) (node (node (lf 1695919) (lf 3408169) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248428193) (lf 196819963920422)) (node (node (lf 6715326495144419672198) (lf 3490133) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 128107132035269) (lf 62129856929839)) (node (node (lf 846764701413228692) (lf 3473791) (lf 846764701413228692) (lf 846764701413228692)) (lf 31339772813353) (lf 5436465225) (lf 16712130743))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 14228267092) (lf 819750800901554310) (lf 819750800901554310)) (lf 12685058205) (lf 1024077)) (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 14161584323) (lf 59930564976683)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824083) (lf 12175256455500821782594) (lf 132507192090799)) (node (node (lf 12819095703) (lf 12080685108) (lf 12819095703) (lf 12819095703)) (lf 12416639129) (lf 696403) (lf 141303956054201))) (node (node (node (lf 368657) (lf 3195157) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 102264782405656) (lf 92919941079177) (lf 92919941079177)) (lf 11732696719070832476190) (lf 811075)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 13758931139) (lf 1071985919098699946)) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 5436448843) (lf 1657386792527724592)) (node (node (lf 6644080675) (lf 16644087928) (lf 6644080675) (lf 6644080675)) (lf 1531963) (lf 5704933445) (lf 140754468831420)))) (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 13422878792) (lf 95119098552483) (lf 95119098552483)) (lf 105015911276699) (lf 136354006204616)) (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 12819341489) (lf 129757943185572)) (node (node (lf 1677910035) (lf 3539273) (lf 1677910035) (lf 1677910035)) (lf 11879702701) (lf 1646665) (lf 16980517101)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 135802102669463) (lf 12322920481182758551622) (lf 811091))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 3691323431) (lf 10201735192) (lf 3691323431) (lf 3691323431)) (lf 11658617006051033448476) (lf 120410617757850)) (node (node (lf 270353) (lf 3522857) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 136351656640566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1153025970829394080) (lf 16175145129)) (node (node (lf 819742003734659206) (lf 3473751) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691405347) (lf 128107668971721) (lf 69826572574799)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 7583965261) (lf 3080313))) (node (node (node (lf 1368199) (lf 3195149) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 15704662122) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 12839492371139302883356)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 138551887888456) (lf 12685025453) (lf 12685025453)) (lf 15235342531) (lf 13355938164155175485482)) (node (node (lf 119307280507029) (lf 3424615) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 120410416455883) (lf 140203773485231)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 745555) (lf 1153058410315055288))) (node (node (node (lf 630789) (lf 3211543) (lf 630789) (lf 630789)) (node (lf 97318121808009) (lf 128653061865496) (lf 97318121808009) (lf 97318121808009)) (lf 12819325087) (lf 1925347)) (node (node (lf 83418980840616371454885892) (lf 3162431) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 14295834821) (lf 62129722712109)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 663629) (lf 141303419363561)) (node (node (lf 11208532131) (lf 17046741118) (lf 11208532131) (lf 11208532131)) (lf 33539064487979) (lf 119311307415701) (lf 25636626494)))) (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 14630838362) (lf 11611185315) (lf 11611185315)) (lf 855787295844221082) (lf 136354006106264)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 17248542905) (lf 7449894983)) (node (node (lf 2080563219) (lf 3342667) (lf 2080563219) (lf 2080563219)) (lf 16174686383) (lf 12101424440460528091144) (lf 139104396091565)) (node (node (lf 237589) (lf 3441021) (lf 237589) (lf 237589)) (lf 135801968320663) (lf 16040730831) (lf 2023651))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 12080783412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685107357) (lf 1024091)) (node (node (lf 1319057) (lf 3260715) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 116560715481146) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 136905372803273)) (node (node (lf 31337759301653) (lf 3440987) (lf 31337759301653) (lf 31337759301653)) (lf 12282405043) (lf 8560262138234951729288) (lf 7449960495)) (node (node (lf 10551816850933027127318) (lf 1187845) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 66524279119897) (lf 132505178595533) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3326221) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 16644186232) (lf 31339370061833) (lf 31339370061833)) (lf 34638576148527) (lf 122610177917086)) (node (node (lf 14161207443) (lf 3506487) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 131407411962059)) (node (node (lf 119309428007063) (lf 3359083) (lf 119309428007063) (lf 119309428007063)) (lf 11363446580124630417428) (lf 129207314784459) (lf 1144046262788145326)) (node (node (lf 10625473221738958618640) (lf 14228168788) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101716973658265) (lf 6107586579) (lf 2072701))) (node (node (node (lf 1679505) (lf 3408153) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 139648178307096) (lf 128105521225897) (lf 128105521225897)) (lf 17114325175) (lf 15772442787)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 3473779) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 13758980293) (lf 132507191877809)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 32439015923739) (lf 117112082825364) (lf 141304358953183)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 12148088997) (lf 16107233392) (lf 12148088997) (lf 12148088997)) (lf 1548349) (lf 1558295504352788506)) (node (node (lf 1433735) (lf 3211559) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 17248526521) (lf 196819964149830)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (lf 16174686377) (lf 128106595147973) (lf 1957999)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 9076626847213796245654) (lf 16040714439) (lf 1859763))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 12483436602) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 8389353501)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 6644359235) (lf 1117024664621220008)) (node (node (lf 18143619751945) (lf 3375457) (lf 18143619751945) (lf 18143619751945)) (lf 12550856883) (lf 58829979623499) (lf 8523735087)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 1080978823360118928) (lf 136905775456441))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724715757726105608) (lf 17046839422) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705567) (lf 663585)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 1071986469458690250)) (node (node (lf 101715094446217) (lf 3309933) (lf 101715094446217) (lf 101715094446217)) (lf 99517816152213) (lf 129207314768067) (lf 1657386792662171728)) (node (node (lf 725166411895472272) (lf 15704563818) (lf 725166411895472272) (lf 725166411895472272)) (lf 16711622825) (lf 14698569923) (lf 17181941996))) (node (node (node (lf 1417373) (lf 3522841) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309471) (lf 15906660549)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 5302198343) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 15906480325) (lf 132507057660081)) (node (node (lf 15235113123) (lf 11275395112) (lf 15235113123) (lf 15235113123)) (lf 11584825526706189451290) (lf 22951903254) (lf 141304358756543))))) (node (node (node (node (node (lf 286725) (lf 1153061708850118878) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 12482723847) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 103916399648923) (lf 119311307448473)) (node (node (lf 385041) (lf 3522847) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 15637979301)) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695672361) (lf 109964519030918) (lf 15906726061)) (node (node (lf 837756402579759250) (lf 3506553) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 7449747535) (lf 9445818464107209818288))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 17046683655) (lf 2751782947) (lf 2751782947)) (lf 68723570860061) (lf 122060489244874)) (node (node (lf 927837191354318982) (lf 3424553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 855787295642878112) (lf 1612349146315407398)) (node (node (lf 711652314142883974) (lf 3359063) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 128107668906181) (lf 8523751535)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (lf 31339772813337) (lf 7583965263) (lf 17114783927))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 14630469649) (lf 1384489) (lf 1384489)) (lf 16980091061) (lf 1024029)) (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 13355938164705535475786)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 6863008549520194945170) (lf 12175328513094859710530) (lf 140203907735759)) (node (node (lf 14966579351) (lf 12214255621) (lf 14966579351) (lf 14966579351)) (lf 16711622839) (lf 6107603027) (lf 136904835801273))) (node (node (node (lf 630801) (lf 3227925) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (lf 11732696719070564040734) (lf 811043)) (node (node (lf 46732801187861) (lf 3244349) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 14295802051) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 5167996997) (lf 132507192107241)) (node (node (lf 2886000675) (lf 16912449541) (lf 2886000675) (lf 2886000675)) (lf 34638710399027) (lf 5704933397) (lf 2089087)))) (node (node (node (node (lf 548871) (lf 1148553160883421374) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 14227767303) (lf 99517145063587) (lf 99517145063587)) (lf 105015911211163) (lf 119311240331416)) (node (node (lf 647199) (lf 3359011) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12819341473) (lf 127558517031076)) (node (node (lf 30238650343447) (lf 3162443) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 44535120453701) (lf 16175177933)) (node (node (lf 237595) (lf 3375485) (lf 237595) (lf 237595)) (lf 105015642742935) (lf 14027448523) (lf 811059))) (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 3154436131) (lf 11274616849) (lf 3154436131) (lf 3154436131)) (lf 11658900734477227884572) (lf 999919527894007962)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (lf 1153025970560958624) (lf 16712016073)) (node (node (lf 1253401) (lf 3490135) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 8560262142083443769540) (lf 69826572574767)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 7583965257) (lf 25233924152))) (node (node (node (lf 1630343) (lf 3244301) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 16107044881) (lf 26940786663433) (lf 26940786663433)) (lf 139100905971869) (lf 140202699612367)) (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 139651399532616) (lf 15906250925) (lf 15906250925)) (lf 15235375299) (lf 131407546245323)) (node (node (lf 88520954929289) (lf 3457383) (lf 88520954929289) (lf 88520954929289)) (lf 93089501971846011145191444) (lf 129206509478091) (lf 1144046262788374734)) (node (node (lf 2214846493) (lf 13422362629) (lf 2214846493) (lf 2214846493)) (lf 12416622761) (lf 680003) (lf 1121531562716496056))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 17114325179) (lf 1859779)) (node (node (lf 86321931657363) (lf 3211583) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 136355548954736) (lf 11879702695) (lf 11879702695)) (lf 14295867589) (lf 68726792478797)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 7315497029) (lf 132507192074449)) (node (node (lf 11476967587) (lf 139271) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 118761551708356) (lf 210015244632126)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148056227) (lf 15704342535) (lf 12148056227) (lf 12148056227)) (lf 855787295844155546) (lf 1794139)) (node (node (lf 1433745) (lf 3227941) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 12819243169) (lf 7449894951)) (node (node (lf 3691175955) (lf 3359055) (lf 3691175955) (lf 3691175955)) (lf 11879686313) (lf 1477220814650114056) (lf 16980484301)) (node (node (lf 499741) (lf 3473789) (lf 499741) (lf 499741)) (lf 7010591510958326464662) (lf 14966972619) (lf 2023635))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 12214255633) (lf 96218610196643) (lf 96218610196643)) (lf 16980091067) (lf 745501)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 136905372803241)) (node (node (lf 18143619768329) (lf 3490139) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 8560262142083443769480) (lf 69826438324303)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 66524279021593) (lf 132505178595529) (lf 141303956300009))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89462576903014139050622984) (lf 16912449553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 139652943790238)) (node (node (lf 12013756563) (lf 3522871) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 131407411962027)) (node (node (lf 88520954912905) (lf 3391851) (lf 88520954912905) (lf 88520954912905)) (lf 11363464594523139899412) (lf 120410416439491) (lf 1144045712696787118)) (node (node (lf 10805829789) (lf 14630469637) (lf 10805829789) (lf 10805829789)) (lf 136901614280873) (lf 14698586323) (lf 8389500989))) (node (node (node (lf 1286277) (lf 3424537) (lf 1286277) (lf 1286277)) (node (lf 128104984289417) (lf 98967321215016) (lf 128104984289417) (lf 128104984289417)) (lf 17114325167) (lf 15906709731)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 139654620758136) (lf 12819226795) (lf 12819226795)) (lf 4899528771) (lf 13429734148749316948012)) (node (node (lf 120407194837147) (lf 3506547) (lf 120407194837147) (lf 120407194837147)) (lf 31339772698647) (lf 15906480331) (lf 141303419347177)) (node (node (lf 12013854883) (lf 10200743943) (lf 12013854883) (lf 12013854883)) (lf 11584834534455804051498) (lf 118761551593620) (lf 141304358953151)))) (node (node (node (node (lf 1204359) (lf 17249050873) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 16643981319) (lf 12148121765) (lf 12148121765)) (lf 33539064504365) (lf 122610245066955)) (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 139650057355316) (lf 129204361715875) (lf 129204361715875)) (lf 12685025441) (lf 196819964149798)) (node (node (lf 100615582834835) (lf 3375445) (lf 100615582834835) (lf 100615582834835)) (lf 8855234388183685070992) (lf 128107668906183) (lf 7584211051)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 9076653869361651826838) (lf 16040845519) (lf 1728691))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 783718705347707014) (lf 13422362641) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021037) (lf 696397)) (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 97322144410151951708749891) (lf 1925227)) (node (node (lf 31337759285257) (lf 3408225) (lf 31337759285257) (lf 31337759285257)) (lf 12282388643) (lf 58829174300739) (lf 110621361578709332567638062)) (node (node (lf 10671579287) (lf 11274616837) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 1080978823360086160) (lf 136905775325369))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145800) (lf 92369177608216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216672815) (lf 23622975520)) (node (node (lf 29138736029715) (lf 3391803) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 1071986469458690218)) (node (node (lf 119309428007061) (lf 3342701) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447589) (lf 981897982156300482) (lf 1657386792662171696)) (node (node (lf 1335331) (lf 16107044869) (lf 1335331) (lf 1335331)) (lf 16711622809) (lf 14698569875) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866551) (lf 15906660517)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 598087) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947558) (lf 1062963875027697860) (lf 141303419314353)) (node (node (lf 8338730055520019054755) (lf 12080021511) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11584834533905444192282) (lf 188021991850006) (lf 140204310388959))))) (node (node (node (node (node (lf 548869) (lf 1153061708850118846) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 12483354682) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 103916399583387) (lf 136903762026649)) (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 58827026554915) (lf 138549740404776) (lf 58827026554915) (lf 58827026554915)) (lf 9371806279240076607646) (lf 15906414757)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (lf 11215841098488869093392) (lf 113263121064070) (lf 139104127639757)) (node (node (lf 981871590655615122) (lf 3539321) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091763) (lf 5302214727) (lf 9445818464106941382832))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 122060489244826)) (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1153025970829459632) (lf 16712081641)) (node (node (lf 819738705199775878) (lf 3408215) (lf 819738705199775878) (lf 819738705199775878)) (lf 3557187603) (lf 119310502109321) (lf 7584211023)) (node (node (lf 2214846491) (lf 3539327) (lf 2214846491) (lf 2214846491)) (lf 66524279136309) (lf 5436448841) (lf 139654621749430))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 14630920282) (lf 26940786663461) (lf 26940786663461)) (lf 16980091053) (lf 8389304397)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 131954818023496) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 13355938164705535475754)) (node (node (lf 10330428900450345582600) (lf 3359079) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1482805) (lf 12175328519691929477186) (lf 140203907735727)) (node (node (lf 14966841503) (lf 12214902838) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 5704933443) (lf 1153058410315186392))) (node (node (node (lf 237573) (lf 3277077) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 12819325111) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 68727060930667)) (node (node (lf 7969822190145161560200) (lf 3441009) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 630859) (lf 141303419363565)) (node (node (lf 6644129827) (lf 16912523388) (lf 6644129827) (lf 6644129827)) (lf 34638710399019) (lf 1531270608053633044) (lf 25636626542)))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 286739) (lf 286739)) (node (lf 11342749859) (lf 14228185172) (lf 11342749859) (lf 11342749859)) (lf 102816351084699) (lf 136354006204568)) (node (node (lf 647215) (lf 3391779) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248542909) (lf 129757540286628)) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (lf 11879702697) (lf 1477224663142154308) (lf 16175177901)) (node (node (lf 270365) (lf 3391869) (lf 270365) (lf 270365)) (lf 135802505322663) (lf 14027448519) (lf 679987))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 3691307043) (lf 11275477032) (lf 3691307043) (lf 3691307043)) (lf 12685107381) (lf 745557)) (node (node (lf 663569) (lf 3195179) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 139650191573046) (lf 3288703019) (lf 3288703019)) (lf 1153024871049330848) (lf 16712016041)) (node (node (lf 18143619768341) (lf 3539287) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 7969930299079227113608) (lf 8523735147)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 25233924152))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 16107315312) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 119860995244116) (lf 12684992677) (lf 12684992677)) (lf 8338874188302428700867) (lf 131407546245291)) (node (node (lf 119307817394327) (lf 3506535) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782372) (lf 120410282221763) (lf 1144046262788374702)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 12416622745) (lf 679955) (lf 9445854497302006923448))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 12819292335) (lf 1859747)) (node (node (lf 99516071190675) (lf 3277119) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 68726792478765)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 893005) (lf 132507192074417)) (node (node (lf 12013838499) (lf 1187847) (lf 12013838499) (lf 12013838499)) (lf 33539064422427) (lf 118761551708308) (lf 210015244632126)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 846779546229620890) (lf 6107586635)) (node (node (lf 1695889) (lf 3309861) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 131953475846196) (lf 129204227498147) (lf 129204227498147)) (lf 17248542897) (lf 6644359207)) (node (node (lf 3691241495) (lf 3178833) (lf 3691241495) (lf 3691241495)) (lf 132503030833321) (lf 1477224663142154248) (lf 16980484269)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651925158) (lf 16040714443) (lf 2023603))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 12215001142) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 8389353557)) (node (node (lf 1712273) (lf 3326251) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 132506789159081)) (node (node (lf 31338296188951) (lf 3342685) (lf 31338296188951) (lf 31338296188951)) (lf 12148170915) (lf 8560262142083443753096) (lf 69826438324271)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 11511308765289750265880) (lf 132505178579145) (lf 141303956299993))) (node (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145828) (lf 16912621692) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705591) (lf 1144036915530023070)) (node (node (lf 14161240211) (lf 3211577) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 11953832472922519257092) (lf 131407411765419)) (node (node (lf 101715631349909) (lf 3441003) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608667668) (lf 129206509461699) (lf 1974385)) (node (node (lf 10805829785) (lf 14630821978) (lf 10805829785) (lf 10805829785)) (lf 136901614280857) (lf 14295916739) (lf 208915598770236))) (node (node (node (lf 1417349) (lf 3473689) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325151) (lf 15638225093)) (node (node (lf 117110136283283) (lf 3490115) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 139654889193596) (lf 16040452267) (lf 16040452267)) (lf 4899528771) (lf 13429788191944845393964)) (node (node (lf 102814874558611) (lf 3539315) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680279) (lf 14027432133) (lf 132507057856689)) (node (node (lf 15235080355) (lf 10201653272) (lf 15235080355) (lf 15235080355)) (lf 11584834534455804051482) (lf 5570617367) (lf 141304358887647)))) (node (node (node (node (lf 1335431) (lf 17249050865) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 33539064504349) (lf 122610245066907)) (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (lf 17248526513) (lf 1612349146315407398)) (node (node (lf 100615985504407) (lf 3391829) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 119310502125705) (lf 69826572574827)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 9076653868811560468630) (lf 8781650092566125297862) (lf 135255098540210))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 819747502366670982) (lf 13422960712) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021021) (lf 1024085)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 13356277955) (lf 61030211084331)) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 58829979639883) (lf 140203907735787)) (node (node (lf 12819095707) (lf 11275378728) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 1080978823225868432) (lf 141303956185305))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218129416) (lf 98966247473176) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216672799) (lf 1859683)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 13490495683) (lf 1071986469458493610)) (node (node (lf 6789122479188201341064) (lf 3244399) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 1053955576194228418) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 16107217008) (lf 2617548835) (lf 2617548835)) (lf 136901614182553) (lf 981901281160872082) (lf 17181941948))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 15235326117)) (node (node (lf 117110136348821) (lf 3342661) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 581699) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947542) (lf 1695823) (lf 9445818464107210014928)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 105016045559979) (lf 22951804950) (lf 140204310388927))))) (node (node (node (node (node (lf 155655) (lf 1153061708849987774) (lf 155655) (lf 155655)) (node (lf 10773132750418941878276) (lf 13422362631) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 105015911276715) (lf 136903761928345)) (node (node (lf 253959) (lf 3211553) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 12819341497) (lf 129757943185604)) (node (node (lf 30238247673875) (lf 3490121) (lf 30238247673875) (lf 30238247673875)) (lf 11216124826914795126800) (lf 113263053914246) (lf 139104127639725)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505339063) (lf 7449731143) (lf 9445818463007429755056))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 10200743953) (lf 3154452519) (lf 3154452519)) (lf 68723570810909) (lf 122060489179290)) (node (node (lf 139273) (lf 3506473) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 131953610063926) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1153025970829459616) (lf 16175145161)) (node (node (lf 819742003801809030) (lf 3424599) (lf 819742003801809030) (lf 819742003801809030)) (lf 3959873587) (lf 128106595131529) (lf 7584210991)) (node (node (lf 2214846487) (lf 57349) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 62127843418185) (lf 2039929))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 15704342545) (lf 31338833174565) (lf 31338833174565)) (lf 16980091037) (lf 8389304349)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 136352864600136) (lf 11879686309) (lf 11879686309)) (lf 14161600707) (lf 13355929156955920744490)) (node (node (lf 88520954929301) (lf 3408231) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579221) (lf 113813212455107) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 12482723845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 5704933395) (lf 1153058410315186360))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 12819325103) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 13758963909) (lf 62129722712141)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 7315497035) (lf 132507192107185)) (node (node (lf 87650737709102135901454371) (lf 17046683653) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638710399003) (lf 119311307530437) (lf 210015244632126)))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 855787295844221098) (lf 1117012018828214424)) (node (node (lf 9961593105864873607174) (lf 3457315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 12819308721) (lf 129757942939812)) (node (node (lf 3691192343) (lf 3260747) (lf 3691192343) (lf 3691192343)) (lf 132503030849705) (lf 12101424440460528091144) (lf 139104396091597)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 135802505322647) (lf 14966989007) (lf 203416228479026))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 3691372583) (lf 12080021521) (lf 3691372583) (lf 3691372583)) (lf 12685107373) (lf 745549)) (node (node (lf 1187977) (lf 3244331) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 109963645616186) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 15638012073)) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 8560226109437932765320) (lf 7449960527)) (node (node (lf 4228112407) (lf 139269) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 114912858317001) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 16643981329) (lf 31338833158153) (lf 31338833158153)) (lf 1564735) (lf 139652943790286)) (node (node (lf 12013723795) (lf 3473719) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 130307900137643)) (node (node (lf 119307280507017) (lf 3539303) (lf 119307280507017) (lf 119307280507017)) (lf 11363464596172608782356) (lf 129206375243971) (lf 1080995317913600174)) (node (node (lf 2214830105) (lf 14227767301) (lf 2214830105) (lf 2214830105)) (lf 16711622837) (lf 6107586627) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3375385) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (lf 12819292319) (lf 15772442819)) (node (node (lf 117108257235091) (lf 3309887) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 68727060930637)) (node (node (lf 87421711769747) (lf 3424627) (lf 87421711769747) (lf 87421711769747)) (lf 31339772796951) (lf 14027432139) (lf 141303419363537)) (node (node (lf 15235063971) (lf 1105937) (lf 15235063971) (lf 15235063971)) (lf 34638576115739) (lf 972894631594852500) (lf 141304358953199)))) (node (node (node (node (lf 1335429) (lf 17249067249) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 16107044871) (lf 11611218085) (lf 11611218085)) (lf 855786745484361882) (lf 6107586587)) (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 17248542881) (lf 7449665575)) (node (node (lf 84022336846697872777953286) (lf 3211601) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16174686381) (lf 1477224663142137864) (lf 9298240007368015970476)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925142) (lf 14966972615) (lf 1859795))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 100617059377319) (lf 12482723857) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 8389353549)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 5570617411) (lf 136904835670185)) (node (node (lf 31337759301641) (lf 3318163) (lf 31337759301641) (lf 31337759301641)) (lf 12148170899) (lf 1663051) (lf 8523735119)) (node (node (lf 12819112095) (lf 10200743941) (lf 12819112095) (lf 12819112095)) (lf 12416639157) (lf 941365585509941392) (lf 136905775456473))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920688686960707141640) (lf 17046683665) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705583) (lf 139652943691934)) (node (node (lf 7748434236364146507923) (lf 3277113) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 11953868503918561476612) (lf 129207851638955)) (node (node (lf 119307817394325) (lf 3457387) (lf 119307817394325) (lf 119307817394325)) (lf 103915996995733) (lf 129207314800843) (lf 62129856946257)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 12416524441) (lf 14295916691) (lf 141304224653501))) (node (node (node (lf 1679493) (lf 3490073) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309487) (lf 15638225061)) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 5302198343) (lf 16175177963)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 15906513101) (lf 141303419347121)) (node (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 11584834534455803985946) (lf 22951903302) (lf 141304358887615)))) (node (node (node (node (lf 1597575) (lf 17249018097) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 122610245001371)) (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 109963377180726) (lf 129205167022243) (lf 129205167022243)) (lf 17248526497) (lf 196819158614054)) (node (node (lf 100615985488019) (lf 3424597) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 119311039013061) (lf 62129856929871)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 1712209) (lf 17114800375))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 819750800968704134) (lf 14227767313) (lf 819750800968704134) (lf 819750800968704134)) (lf 12685058221) (lf 696349)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 116561655005256) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 59930565173291)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824099) (lf 58829979607107) (lf 132507192090831)) (node (node (lf 14966579355) (lf 12080021509) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 1728595) (lf 141303956185273))) (node (node (node (lf 237585) (lf 3178773) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 100065759117336) (lf 97318121824421) (lf 97318121824421)) (lf 11732412989545260630046) (lf 876643)) (node (node (lf 29139004497941) (lf 3506491) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 1062978719843958954)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 1679437) (lf 1657386792661942320)) (node (node (lf 2885984291) (lf 16643981317) (lf 2885984291) (lf 2885984291)) (lf 9150418326558640242840) (lf 1744981) (lf 16980476092))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 128654135607336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 15906709701)) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 647239) (lf 16980484331)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 11437233557518980268054) (lf 5436465227) (lf 9445818464107210014896)) (node (node (lf 29139809902627) (lf 12214255623) (lf 29139809902627) (lf 29139809902627)) (lf 105016045559963) (lf 188021991850006) (lf 140204310257855))))))
set_option maxRecDepth 524288 in
private def p2460639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x279c5c089bb0fca0c645e740659386300c3d68979108226640b380650002301c4e3816b10fa20a44758c0913ce1fa43f282e708bd302619c87a3072e12642084c0793c61eb44bd8837117e25e442089990f4e26c4017802907c22dcc4df8b9506620edc3c887a30726279c4108b8113761f9411b8319046a1c6439684a313ae10fc22082a11665300e0b38c0317ea26fc5de831d0642271c602c4330821300e408881d0f5a279c4ed8c0192f221044cc8bff8e461f925fec7ad17f72e9c3f44bf98bee161c3f24bf7908226643f44bf588860edc253425384a626ea5f9c43908212fc619c839697df0d843464bed84b226ea5f5c999108225843ad4be9806200b45f04be78f5a197c5f2c98117c72d2c34d4be18b8217925efc7a106620ef41cb4bdd907622925edc5570c552f6638a807e97af0d4445e8bd5908226643f24bd392f62f464c7898c979f1c8c4ed4bcd879e1f1a5e5cb1b11792f1e2358b10976f20dc4a34b9586620edc1cb4b81805e00ac44ccb9504b1001618c84ac800704d40d58105000a043c00143ef96fe0d32001c9c31376087c1f789df078e1e845bd8399073626fc18e8339089e271c44c80029137156431548998832107c4f1882d90361f72001c065135e00bc01680030002269c1aa88bd1082236449183f305be08c444c889b105220b443e885702da2e0c04743ef976e270c4dd821f00ca000c00089a7089e0b8c1188899105221f40b583ef07ce2e044df833107720e4a5dbc9c31376087c5e3878d0f5e25e4420899912460c745be8bb70f46279c5d589db0d520efc18c8393175a11944df8321138d2ede18e8065135e00044d38bb7073a26fc19089c702d611ec43e89e710521f9c42a8739011d2f2641f88c6978f26c40148bbd137e0cc41dc8bb704320d9c3c887a306c6279c0cf8bab13b61aa45b04bc587b20c6413e4bc392f61eb25e0c44500fd2efe5d387ac977b00bc0168bbb8f5e25ec5dcc98f117e0d425dbc33107720e625dac81b0f912ece4a188c49763263c48e4baf8b561c8c28b87e7173a23fa5d6c3cb043209da5d5c7230f622ea63f38ba792f22e764cd899897372db44bc4b9992fa25fc4b24b7789f21a62417c90512d226022c4c9a90052151619e833b004d0fb640d834b87861f1a002c3ed043e04d40d5810500ca26bc017802b0002269c08789c3000a277c3d0834b04ba227c4508841106e266445f8589138e05ac19c854510fa0e742be8829089e11ec42a89e7011e0b943f3458996f62e8c4df434b843e270c41782d916f626fc03289af0002269c2c4808f10aa20a443e816b06422e6c1a5891387e6243e42088d8905f1e845ce4545867215141ce45898afa1e844d889a907860e6c237846d0145001609a802f005600145cc4545936226a423c84770145001616c810f138604d40d5810500ca26bc00089a7000a023c42a882910fa1ec40b689791082248c4b589990b92087c2fb86970d2a1f944f387a308e20e7418e878e800b0014034c84100cf25e43d7400585b206ac034806700ca26bc00280011226248c4a28b8302da21ec4408825105e22dc487830716ee1c942a28588974b20443ec4ba386422e86017802d06a12e7e1e187c8973b113c1e1839a97370bfc0e48419083e278c1e1881b09592e6612e8b95914a20ec5ca4b9789d214d25cac9810f5d2e4e2898b91907a241a5c7c6ff0fb52e3630087c4971711c44f34b75924e22c64bf899e87e30f3c40f87c687db06ac16f8b7507da0fc410f8135020a019c03289af000600044d388b102da08a44e185c906962104491896b1706023c42a8829115a0a345c4c65f0f1d2e1e4e58b8589f6144a5c1c5c916fb13fc2fb434b805e00b445e897906962df44df4b81805e00b41a58b7f8f5e2d4e5a988be96f3110c25648b185be087c09a810500ce26bc00189a710fa2204414882f10aa22c4047828d16f226fc11489c316ee2514420897916fb2dec3d889de96f70cc43d083bd07312de609a802f005a0d2c45e8841128a2dde27f865f0e5e1a625bac06700ca000c000816b051622044af88b096e70c8420f834c96e319842e5878e96df0c7c1d0822906a21a7c45e8b6d933625125b5c7930bd92da637786f100d52d9e27585e906d211045b2c43f00fd2d8e16b828a96c31a2c34485790e1a01fa5adc59916b52d7e14f86e096bb262c4a8c99b12a12d6e17d80a296b315cc3ec4b578f36100c3124b558cda1e725a9c98f12f52d4608a811316152d3e1bd869b169b233c5a5c96912952d260fe868c968f03641a84b45882207143124b43830218925a0c46908212cfe087837c967b08a41bd4b3b88221e544024b398c9a192c0514b379082246a59ac33f0682009a599c6db0dc20b442b9807e96631d243a380a2965f2154596c06b165720a44244b298e361a6a593c82300252c9633785590dbd2c8e3378671004d2c86009806b1046261c4234b1f8f5e0dec58ec9791637266c4644b1992462c5e4208b1592f21ea2383c7070e0a01fa589c5570c96188a588c333085a1042587c4550fcd2c36280855309992c2e116822f1613004c047882713122152583c855011d2c1641c899096071e3c3d5896b133625e2580c4c3097e1b6257fc3c502c52bf6105836695f703ec2f7458989fe168c2c44af984321a2a57bc0350192065c0c1809100fd) (q (ReplayFast.packedGroup 6 0x2e8c4d789a70fd21f941f5873911db023c22f88a590b2257c47648298006043c5c089c30f46279c3ca89df020a00b401587ad12f226044c18841107620f44cc88a510ee05145ff89db10522074612482983921eb44bc884113320edc3f4844f0726087c4144c258f46279c41087e90fca113c3968c2513ae26ec37b879117db086435486889703043c4e1800313be04145c089e70f5a11c45ca89bf005e00b4015897b130220dc41d88bf114a0d4418e8397073a0efc10f8bec970300bc01687ad12f620dc45f8c4b170226fa625c7ad12f221044cc8c0b1729311e32f8c0f89f61a62606c6690f392e065d18351138e0c745f88465077e0e744dd821f17012eee017802d063e2eea5c3c7a912f221044cc87e70e461cb44ed89d704321aa433486f70d1100161e5800490bb0ccc21683628f830f2c18c84a2826b023c41a885c8007043c4e187a1020a000c1cf81350f82312c082810f1386000c09a87c1170e21044cc8bdf08e2279c605c44f0fd1229e20f83f48f830e7c3d0802f005a1f0445389bf1036207c5f889e313b6271c190841f0c7a0d4c4e788bf0c0220dc4e5893b11b316ac32d48a78f822f7c227881b102a207c4f189e713b61fa44cc88411272196c2d5863d139618044e747c1873e1e843e587c1188e26fa3e0c7a1073e1f2c4d48bdf16f60cc417b86ad091a0d8c0f4823a87cf25144cd88fe8007041408789c300060f9c3e089bf07861e845f889c7064200bc0168351117e231441b883d1202248460747c1821e270c082800307ce1f041e187a1005604ac0178b9516f60cc4236821f186e26ec12c88a7107a241c60647c1973e270a1f3c9c30f420f9c3e0881b102a207c5f889e313ce276c4e388d9137e2e545bd844f043e1fa44cc8841113e22f460543e793861e8440d8815103e0f0c4f189e713b62fc44e388d9137e0f9c3e548d9805e0c8420f8b73117a2304420883911b226644c883f507f21f943ea844f05021c6438e86e3072e275c631c7990db50f9e40a89e707861e84017802b172a2dec198844f091a087c3f483631332098c42083e71375318640d863d13c52ebe018802b175d317e61c890298bb26c4014863d13c6316e3ee87d9088e1114389807e98271e342f24c0792022284018802f0056304c12c8517137616ac6034c598cb2145a62bc31f06a131564e58c538b56145a626c181082d308e385807e9153110c3ee483f907e22a2451c97f11450fae39b87e487cf227c12c40038006059c082810f13860fac4ef8c4d089e308c1d983b1137626fc1988b950f222c444e383e718a30e7c3d4897b106e24744c689b100522fa44e7821906c610fc220807f088613ac4f1868d0dc61f52612c02f00560cc41db8c250725313e2748686989b308c1d889bf189e1e8c6264c4f972a11c4626c9e7187b2fec3d44c25843e0962601c70f184916263d1847117290fae001810f1386059c08287a107d6113c5ef89bf07862fc41cb89c7063a1e6c2c48c0307ce1f1c61e8c47875a3122601c02f005a206c4f1841f06a6300c582cb0511810fae08789c30f42000c08283eb073e311c4f3881508e22f7c625c9bf075a1f1c624c6ad13752e4e5c9894c988f0414001810f13860fac6238bf7170d30de35687c6970f0e7c3d0812b11fe30dc4df83ad13762e1c3e34c3791fe1e841988b7b17be30dc23687c7170e30364d48031005600a411d802103d20d8c1b38441181a04025c3c03100561adc5c34c4787d60e7c3d0881b103e278c4ed87e91332210449c865b0b5618f44e589cf18871804617c6ab0f9521c65f489ce87d700ac016814510ea20ec452890510de21044cc8c43185e26fc61e8871106e22fc3d0802f07862fc44e383eb06a12fc62328bf0985f1e84018802b16f60ef410f87c7185e2e1a622c33908f61042621c8150fd2279a5cfc7a1173d31063f38b17962e2662611c02d0056308a61fc7e5173a24e261ec02f005a00ac0a28355185621c261dc2f7014530e641c893c966f2cdc4cc4c37877a1f2261ac83d13061eb2619c65b1863160c3f24c2f805e00ac35b8bec985b0f3c3e44c2b931e22fa614cbbf0fc9304e018802b1826145c613c5ab13b53096388807e98471eb40a28c219306307e4a18876983b1ac43e24c1b8e5a1a8a60cc4e50bd5305e41c897c90f7261c43d4c158e461f9a609c6b3045226ea608c83912fa1eaa602c4190fb921f6199841080cb262443e40038356041409a8003021e01925e7c339180901964e181c900ca113c238846d08ca279c4e38bfd13be1e841e18bcf13c61fa44cc8841113e22f447f891b1816303e018802b17d21f244e78c0d8c022e1a605c3c308ca271c246802f00562dcc4df833106c608645f64bcf805e00b45e789bf06420d445fb88bc980f1acc4ed4bcf8f420f0c40d87c71362110c1988b7b06c612b413182c70d4a0c6a129c66b0baa138c2a384cc80cb270c0b3802f005a00ac03289df0f420f0c5ef8397073626fc18e879b06720cec2c489c7179e278c20f8351117e230441b88391142264460184ab0f8e0bfc13282529807207c3ea89db0c621b944e989d70ab218a25e7c9a9103612ac3e382eb04ca08ea032c9c3005e00b401587ad12f6260441b883b117e22940328829137e0d5420c84a709520efc17f825290531eb44bc884113322e541db87a30956) (ReplayFast.packedGroup 6 0x358e2e48baf0f5d358627d8d5f8bee24a46aec96912961a626adc6a914593566047885912be22240e84d5786621e726aac72d1a45354e22a83270fd2344c1be4d518f46204463949419286250266dc0230302336a5aecb5d0d89353e082837c9a9b02c405783d50c0a34c26a5c5c919f135262df879c999b0e7c1ed8ccd06f9351e37186889a8b205405980b108e20f0c2554d438ff61b626a0cc51127134fe0878cac9a7b1cf432f8a489a77025404886569a732db44c54d378b561c8c69ac7e513331d644cc8d3393362582698c0fb02c934be5c387e49a5b1c8c6914c83816602c44088c829a571c6c32f869896bf19c45af4d298672103a693c0f506d13496267852c8da71b4c20b4d23962e1f92690cb1719a1347e38c87e49073252441c8d1d933e1f9261ccc390f51346e07083509a3308a434d4d1784521e3c34d8bb7976e25b268ac37b1a27267c688c97f1199343e4cf8d0d92fe2522685c0b301620e7c5bc4d0980de26d40f6821c9a0f24ac682c94311a1340e0ad815101ad2106420896b0f1d3406492898f12d933fe26484c30a5d33f629684fb147930e661c897c99f731444bc4cf9821e17e267bc5f9186b30d44954cf5821e210449185f899df33bc1a74cf3899e17c2678c63d148133be62888bc99db3344526483b929620ec49485f699d70f0c51a4ce987a61f1a673c1cd0cb5339603585411216211a671c5c1160533863d68cdf92f2337642089991941336e2ae862a99b3203c3ec4cd796fe0d5266ac72d0d31334e1938b3c99a31c743f24ccf816602c404980910f8e12ac3d0879f090933360878a28999716ac3ac4cc98b561d82663c44f08aa12a42198a38998b1cb434d4cc38e321a6a660c5cb104932fe05880af012227c407d836702ba0cdc1988128997b1b8c3ef4cbb88860da265cc2290d3d32de2e285c7164132d63d78b1d06f932ce19a8337004d32c60a188c9133621ba657c4fb0bf532b6114837e99571e7c3ce4ca9864e1e3a653c80d0fb1209e4c48826965f2cbc04748b5821e17ea41ac8b50a8220d44884ca5821e0dfa651c3e70a19328639687e48acf1b2436285670a81327e1e9827e990b02cc05883a51909327606f834e993703845f04c998f46325e2388804992b13ec34f4c93843e1a6a648c84700d5323e05980b1073e0e94251846514692f4e5e987ac991b11ac2544c8b87621eb2593c7e7089e103a412c825164d32263d48baf975e25e2643c4fb0bed321651a8c8388e212aa640c0e1069d20de41b898c9217261c4854c7f8ba61892387c81d0e1d31f606781209783111c5e04c7b8aee15d43434b5b877e0e52388c803100e11d45ad470f8fb21c44387807f088e1f7263cc3ad18ef013c0a24c758b2a162c3c24c7388e2201a638c44306c931be3cb85ee980f301c45f4c6d86321292635c4dd0d152eee1d28bba923b179448e8837906e31864bd87a898ab305c3d44c4b92d22412624c513120a20ec4c087a8984b1b8c3434bd789d217ca5c5c4550fd12e16018802b17092e065d8897a91431c8c607483d87aa1f221b7c9df107a22845eb8c490f42270c1b8836f17022e2c4df4b818f3e279c00189b7184a2e044e785c1006200b42f2891b1082248c4b589990bee1e3c34887ec9893000c4db8bd7184a0e7c3e44c27843e0e62612c0310056309a5ebc39f000631844db4bb98b822ebe27d8b379082248c2fb48a1907a0e7c4ef8003136e04144d4802f005a2cdc45087950f421e7c3d987b51386279c18f8371074226ec40d881f13c6276c3f48999108222f41a98419083e271c5d789cb00ae058c24b84a1081e09fc13e81eb05e20902450c39f020a00c4017802d0056228440d881f13c6276c5c589c317e2271c190841f06a622fc41b89010d5631525c5c3a1189122861cf88a0970f2e744c54b3793be000c4db89bf170e1e7c3da89e7103e2cdc4ed4b87937e20f41cf89df11421ef41cf8003136e04144d889a900523092450c003136e1f2c40d8b8b13c520f64ef8bb9189626fc00189b7005e00b45eb8c6d0f42270c18f8351117e231441b883d1142248463587cf0d5a2e1c4dd4c6d800626dc62589bf17ae00c401587c70f92309e3038c6b1396247441b8901184e145a635c60510e12f5e017802d07920f744e189bb063e0d4445f883711422e1a5dcc9df18d6312c4df8003136e041440d8815103e278c4f389db17162f5c018802f00561f2c35589cb177216ac4e1851717e224044e38837117e2dca5ebc02f005a1e844e1831f0e462f5a603c98f11412ee6017802d063e2ee46034c278d4a309a635c00307b626da5c3c02f00562e1a634c7e918cf2dd42fb4c6592fe249a62ec21904f5312e00189b707aa00bc0158c4b18c2317461687a11702270c4e78be9123a20dc45086ad170e26ea62ec00318ba26da630c7cf18bb181462e89ce98a3266c4914c4b800626dc1ea8105136226a4014881b102a207c4f189e713b62e2c59b87cb184b1ab4355805d02c203ec63089ce966f2e044e7872317d22cdc3f24b8b8c0a18f44e74b87845209625c0c0fb16d520a60e481628007041400189df021e270c41483b3076226ec4df8b87172a2e045c54b8786620e7c3c88c51083208641b14b81972a113c5c348298006277c41489bf021e04345c089c30f46279c3d6897912f6210441b8999117e))) (q (q (ReplayFast.packedGroup 6 0x23241bf821f04fa38dc02b84a3036a049a72cca0d1ca62b5440a881f0f962b5c5688607024a049c1a080d1036a30342518acf08321b946688b87970e1f5272bce0115ad39564c7898d0fa9394e2198e51894636540da81289c9f181c3e54e4d825206ec2084e018e463802725c22d0cc61a6a724ca4113a210642198431085e0d3456a807f03fa139c3ea8e478dc61a3a722c7250e4e229604788a508c1390e2b987169c832c8c2084e3f853e103a71ec4111646128a71dc0c9082138e620c81fd069938de20c849d1c1938d63728ace9c67086442e4e29843e09f2706c34d03fa09da6cac3411b292c8e0d9819503b1052e1df814b0726087c59187a115a6383455f84fb0f5226044bc89691336252c491869f1c3f1e242fb4e0d877e2c8c3d08ad30f462b5c3c883391482274435787a912fa25fc49e8d230e321c8c3968ad1159e0c6437b8e0b0f020a5c2cf8e0d0723072432d414b96460e441df8a411c3e38a456883190d5212ac252827d036a06740a581d89c3f2c8c1c88105077e1e8456987a315ae0ce45208e2915a20c643d48d231bf225ec38c8abf131e1ad44c6827d1c3e015c0da849f03b206542084e1d9c3a1a62714cb230f462b5c39187a11c03348c5694b2386720efc5f88b2315a629045068395046e38a456b821f020a380461b4e318d661f1a717c4190fa9380640f8e0115a2267c391897f124e25242fc87890d3538b632f8de7128a1a6a699c759128b34cc4a24e2b84ca12aa714c8151c35389635b87ca9c372014403859b0386028a591c3bf17e204145918df9157d2cc64b4871912961a82591ce1b15ae0efc19c8395046a08dc10f8bf1020a283452089d10f5225ec4c08979131e25a44cd898d1296248c59881bb023e311420b8bcf004e1064218842f15aa1f5403f82a30dc6136459186af0d0d2cc65068a4101463894405871916621a6c713c65f159d389632585f91c4717245664e1b877e0ce41ca821f17e204143d4898112f225a44cd894b1246386c55f84fb0d3e38763c485fa9c3727445208a0d06720efc5f88395046e08d469187190e462b443968acf0632386c54787a7020a1ad470e8a650c1a0ec44c1894310ee25e44cd892312fa25fc49e897b131e26342fe84ef1c3e07240a1865b009a38862cf85329c3f29044e884ab0946207420c8431085e2b543ea807f0dc616d43c04e1d8d6a0ce41df8bf1072a08dc11a811b00ae378c01380a30a0216cc26e852e9c3710b458884a3081e03340dd8195052e2c8c0518e1b00fe1bec36c4e1b8a96155403f8027086205d42084e198eb6385e3ea8e1597a2258a709c4e70d0d384610f8e0f820a0e4a706ca4113a212ac251881d08622b5403f86fb0db218c42a88acc9c17105c2078199166538261cf83a5151e381e21684a29c071ec44bc899b124623244c089691296241417882f905aa087c51f89cf1416380c39284fb0d3e14543c4878b0bf622d41bd81af00a238160478dd11085380e4a589670eb21a6c371865d0cbe1b6c5674c238e1a308a700c81f102a2b446ffcbff15ad37f6193845507e937ee2e987dd18fe0e6e31182d103322d6403f439387361e541c94df989f637ce6f987a89bef21344af8889108e261c429899f0fd21f94173893d08ba023c619858703a20eac0878df58f5a37ce67d85fc9be311743f44def93322c3a6f6c2f5054537ae32d85810bed37a624c848d0729379e2d5871b0dca1d626f2c36706c6067c0804de388de04741cb4de180721a2a6efc5770b6d33a63598ce89bbb25b43c74ca9841a1a224b5c99b12d632a261dc0491875376e3a2847d10093766352868e9baf0c8418f8a9c9bab10cc3ee4dd3943a028a680cca91a0233e25dbc4fb0f1e2edc34c4dd1930e214a6e7c4bf0ab9373656e86011581372e01a819f180537263c78d010bed371e01a80390be13716235880a90db023c08b885912be21b26e1c3210699342e4088d0a9b8311ec1ce4dbf82c6059406381289b6b20346da4dbd8f3e204c3e24dbb903e1e1a6dcc6b1172d33f605a80af09de33f26dbc7c3095936d63cf88029b0b0ce41ce4cb3936a27c46594d5d8c02361248fc97f123d21ce4bf88729a0b35744d049079a0a241a6d9c815100d36c640a87c89b5f207c6164dad932236ae4bf89029a9f113c6a74da98cbe1cb468c4da791e6234a6d2c99f0fcd368e4da89f1004e15145aa46d78dae105a090c44f146a02cc0588455147210cc25181510241368610c82749b3f034c0c14d9d8e361a626cdc79d0a8b26d44f885449b330ce43ce4d978e321b6a63ec44f0fcd048604889f1024231f46cac0cd0821364e38d8a489b232d2c494406980d22512675cba70fc9331e05980b1089e331c67584aa9b1f02d405987190f061be46c6c72d1491331e05980b1198d22c63c787e5116225ba6c5c15f1451362622783949b0f0ccc6064d858d562e5a6c1c1ed0d192e5e05a80af172d36063af8d7f92d2259a6bec4fb0b5614326bac093012a35d26bdc3370f3935e63538c4e9aef1c2405a80b31032359e352878697671ebc4c089691296359a490c92117660d3a6bac6690e9d35ce3918d7189f635be63387e49adb341c1be4b79816602c41e78b7892372c6c48d4d6b86f21a826b4c37d16a20dea42bc857011d359e38c8d3d181d342e1cf8c851a1628c26b2c10502b9) (ReplayFast.packedGroup 6 0xdfc491860d0d2e0c7c3d5897913362324087837d06fe1abc491897d12fe24f44c08969129628fc4e78a0b1c3a13bc27e84ff19f2173458581a90a4a388432d4b2b860a01ac59588b891f7318c20748d392ee23ea0e7c2db05b20dea0c7c14b154229044e8818f0d5e38cc547831f039e29941d188d305fe0c641898ad11bfe1e4470d8ad30f5e25ec4c788bf1c721064218834d00fe07f4273868a9c73052c55081cf14ca043c7198a8f07460c7c0c786af11a60bfc189831915a237fc70d8ad30f5e25e44cd88c906fe087c3ca8791061a29044e884a70822103c0e481950a4a01fc13d84e7041a1a1c38082a29c371e545328a3f139e282c52089d10f3e2b5c3918e1b086201fc71d8bcb09ce07f47234dff82962a847198a8f039e29941d1831f0d5e063c61b8ad30f5e25ec4c7898d117e37fc29281c91c92129a6ffc1cf14ca063c61b8ad302962a847198a8f07461ebc087831f12f2266c464837f124626044b4894b12ce234c18c8ad105fe30dc3068e6291a7052c5508e33151e073c53283a3021e1abc0c78a4113a212942558419086210bc0e4807f09ce234c2928ad3186e1e443ca86870d162c8c0ec8701041a105c04e82a28a4b1ebc6108e4e839f052c5508e33151e0c7c357818f1482274402b81cf0f221e542928ad3074a1ebc4bd898f117e38e418683131bfe01fc27386870d161c040fe820d05460d3420c840e9bff10c40eb84a6839f27440c7805702962a847198a8f063e1abc5068a41186e2b4c1d287af12f625f44c7897f117e267c71c8319061a0c4c56881cf1c82075c0ea807f0146139c2d7852f0b3220146ff4e41894e21dc20c80d9069d38e62528e3904fd38de3c68cf891f3262447c4e1b9c82129a6a3cad50f9b10cc3ed45258d6e09a630387ce839f063c0e78a0d1482386c72b41cf8d6e181c3e6418f82962a844e88e4d031e1e540e78ad30f5226044bc89691336259c4a588c912461494250849d082238cc547831f074a2cd443b8a65021e0dfc357831915a20bfc3c8860d1cc21a5c1348d470eb52cd60648197020521de02b815c8a4b052c55081cf15a639343d48983128621dc4bc899b119225ec4c788bf031e1e543c88a4113a21abc7198a8f063e0e942928a65021e0dfc10f827d1c6e393c475c1c909451496357805704fe09f40fe820d042e0d441a680d90832057420781d705e20a8c03f87011c2511862198820839f063c3ca87911c9a052c5508a3f139e282c3cf87b3103e1ed456b8ad10e461f944cf899d12fe263c460898d1c662a3c0e782ff09422f2c46386e314ca396c34441cf9c662a3c0a58aa1063e29040e78a651c7a0e8c72441cf9c6628344e8805702c2231c13f819b093e083408180231669063e726814b1542063c18c830d062612745688e5f0a4a395c0a58aa11c9a063c1868313093a397c2928ad30f52260c4a1887712f2266c49188c9130225a44a5896712f6263c45f8e33151e0e9418f831915a2128417f83e1147e273c50587e310222b5472e8a650c1a043c1bf837d05c6398c72781cf039a118447588ef131224dc424885b16d2023c3ad85830ec1398e3578e618d2e1d7c70e859f09de14ca34bc6970bf939765508a8f063e1abc506805702ba03641a881fd04f60904437c1f303e2103a292ce33151e1abc18c8ad10942142440a881b118e1f2c56b8ad514ca21bc72e82690a4a1a2a72fc7990cd219b4151840e90df0c64568825f10de1b8c37286890cd22b3a72ec6af147e273c505827b1cb707f471dc3a3021e0c7c39187e5133e25fc46088cd124e25bc1a8837f06fa17f45b880db08ba13fc5854b35966a38ec0134bcb97d61f92437c10f06322b4417f8243147e273c505821f04be2174547831f07460dfc467886f12d2259c32c8760918f015c3038162831f052c5508a4113a21abc7198a8f063e063c20c84330862127c2178ad500fe139c72d831f0d5e20543e58ad70c0e299408783a311a6231c10f826106fe1a3c46586e31ca9231e18f827703fa0d3446388bf11e6263c49689a5119617f43f2869706fd234e18f827f04fa07f410f834d17960dfa0c7c14b154238cc547831f0d5e28fc4e78a4113a2128c0e488d315a60e943d4897b12f2260c4c7899b128622fc46488771c9e09fc13e81fd042e087c1a6835106fe063c087811314ca039c0eb886300fe25dc2af884b00d6109456a8e058e261f7a469c31f0d5e14241218a3f139e282c40a881f0f962b5c568860714ca043c1d1886f06fe087c13e804d028621dc4a189a317fd21be08788c911a6266c479893910de269432d81430fca37c42d180550e56381272dcad31c121ea44bd8979131e266c45f88c9069a38dc0fe821f04fe0dfc02b8e59821e2992729cb7519f1393e026805714ca043c1d581429c9b052c5068e4f0f2a394c24e8d951c99394e3c8814b154238cc547831f0d5e283452089d11ca62b547288419086210bc03f84e718f61a1c34586e303fa1f544c8897f11820d341d283a315a629943da80570a69393e0a58aa11c662a3c18f86af020a28344e88e5906320c34189849d15a2365409481250376070c02b8e4f15a60e943d58979133623241bf821f04f60834013866b09ba395c405841305461b343434e5982962a847198a8f063e1abc0828a0d1cb22b4c1d287ab12f625e44c7899b117e)) (q (ReplayFast.packedGroup 6 0x23047244e5b9ba2395e1ec8c369cab33e45324e4997562b426e8c13b1ba22b4c706c46b15ae38062278c3c9bef155c2ce4dd18276124424a8465154211ac56b8467089e283440f881b15a22b5439187e7133e26844bf8969119a240c4b386ad1c661f2c5478957157e16ac6f38acf0cd2351e3ac86e30d0e1a24267820d0a2e0904026827c92af0c7c3038a6512a70e8c59f494b92d2255a0c7c18f0f5923ae02b816491932e7466848c1873e0e94724485592fe2302429c98f12a521260ca84a6908f1e7c40245258c861ccc04788551312212470086ed0dd601aa0e7c7010db215c4343418f9caa25ea0a5c1bf082104ee42988c9039e2b4418c813b15a6063c55f88eb07ae29941e58a8f02962a841cf88470a4923266ea8ad4917f1bec37e807e839f04ec569818f157e23ac1eb8a6507962a3c0a58aa1191625e44cd88c9130225a44b3897b131e22fc1cf88530486252c0e7498d852e103a475c13b15a61494429814b154228fc4e78a0b148227443d4897b12fa263c4bf898d117e24f44cf8e0d15a20c6425284ab083210b42198431085e07245478ad500fe0c7c1d28e5b069a1f542af82bd1be2190c3f38c3311d52da66e8808e92971c8c29249238e461d7a452c2c50545149609d8ad3031e2afc56b88a507ae29941e58a8f02962a8464589791336248c4c0896912960e7c18f8525021e241627d8e1c839f0c7c5328a3f139e16ac3ac875f0dc60ae40e78305117226244248d4701be2da2452c13b15a6052c5508905151e0e943d5897d12fe24f44c089691296214c0c78abf114a10cc56a8df70dc6383456883190956072472b87190e7a311c5674e579cae1e0a706c18f157e04ec569814b1542214c452843315aa37dc3718905151e0c7c1d287ab12f6263c45f8419069a07f42178a4113a210c403f89791336248c4c0896912961b945678e0d0cd21b642b8868c9bef063c55f813b15a6052c5508905151e0e943d5897d12fe24f44c0896912ce25ec4c7898d10a637dc56883191c5e12926fbc5ab19920bfc1c884aa920b04ec5698853031e2afc21688a5894a129c18c81c915a216ac3d4897d12fe24f432d485382962a8409d8ad3031e2afc4528ad10632205c40e8ad715aa37dc1cf83d7079629945478847908e1ea44be897f133e1f9418f87a912fa25fc4cf8df112f2266c464898112d224144bd898f117e2b4472d88530b06161c28a87d302720d3a429c31f1672190c51f89cf1416023c42a898910923972423c7a912fa25fc4cf87e5139e28fc3d4897b131e26347008847130e214c18f897d12fe267c6f88979133623245058b390e6e023a6fbc14b154204ec56988a515a2207456a87a912fa25fc4bd898f117e263440b8ad7147e273c50586431bee38cc547831f074a380472ec6410fa601ac15e834c9cb71ea44bd898f131a25e44cd88c9063e0e9459c871912fa25fc4cf8df1127a28fc4e78a0b1866023c42a89891092380437186a90f02395e2cf865a9c37145428b84b109ad38063ea8427084a19040354b3985ce0b941bd48a58276380445240df81be109c1a748eb88b62cba452c13b15a6063c55f88eb07ae29940a58aa107962a3c64589791336248c464897d12fe24f418f839f07c228fc50585ab021e0df41bf82e30cb617f40e684f7114923ae09d8ad3031e2afc59c87a9130225f44b4897f12ce24f470d8755104216ac219875f0cb60bfc4754e1b9672386a728c191069d387e3118acc9673387c09d8ad30296063c55f8a0d148227444088ad50b561ea44c0897912d2266c4b389051296248c7068b390f221e5427d8de70a2a1434567804d099e382c14e829f048209f417f8c251991213e0358937109d387e09d8e1f1cad39062e485f69c3f04ec569814b1542063c55f8a0d148227444088ad50b561ea44bd898112f2263c4b4899b117e259c482894b124618247068b390f221e5427d8de71c66143428a8acf151e133c0268e0b063e0e9414e829f0482387c17f826b199238f6371868c9c3f09d40fe834d06a2106406c8e5102c238f2706c7191c1313ec701ce1f0d312ce60a58aa102762b4c0c78abf0f5225f44bf893d12f6263c4c685ab04862834520880b0cb618c40e48acd16720c342518e090832380c17e829d159e252637287d4924f18c4566413b831e052c5508a4113a20f6409d86ad1c822b5c4a48ad10632129420c842d086210bc547807f0632393c38c831f07b22afc72d8839133e13ec4bf86a1124e230410f83731c19396e68f8e4f8efe15dc3c24e499c662a3a4a4ce4115ae392439186ad031e2afc27d87911c99249e49389491c3939362d587e51a6a267c371897f12061a1c267850c9c930f6409d8c369a6b16ac69a4e418d5a04ec1ec879f0f8d38ee0dc84aa9bff2584665413b82962a841ec818f157e090c51f89cf1416205440f881b15ae2b4456a85ab1bfe1f944cf89a112fe25a4460890312ce1d6437186e50c861f4c5678b690cd238cc35686890d0e212454781fd099e262418f83530a2e21141a6813b00a138e618f810f07460dfc68385fc9c4325fc48185149c2f385c3ac4e1b8e462b5a6ffc815103e2b5c631c72315a1209e37b877e8d2f209c0094525821e1ebc4bc899b1192248c34b837e831f063c1cf814b15420f6456983cb151e0c7c3d58979133623241eb8a65021e) (ReplayFast.packedGroup 6 0x1e7c403416b9d6605aa75ec7d90fba111c3834ebb90d6215a75cc33b04753ade0e8883311113ad6415890c97c726041148be29d6701945834eb18b9217e2757cc330c762cba756c99f182e3aae3d58ea99d520ea41d78a889d5329cc1d28a749d4f0c9c1bd4ea58c622b72751c58f0b2e14ca750c29f1c153a7e2d485a3165d3a7607e8e9b88820d9274cc10f0bf93a5e74b8a750766297a74bc3ab0752296a74ac793097e18a2749c3b3009e0972748c63115c13a3e0dc81d89d1b308c03f8e8b89d61a32744c2f505f207ea743c29f117e1b6a742c8bf0db13a0e05085931d031b844d682a09cff165c2c984cc9cfb025c04d86509cf729ac6f38a629cf3070c0934e778b1e16ea73ac5970a0d331632f8cc49ce718c456c4e7197162a9c6688aa49cdf2ba45778e6d8e361b0a735c1bf0305378601b8de08cab166c32a8e69813a1d42733c59b0ea2399604e86569cc700dc01a83669cc319c4329c3350f39193e329809f0c9d397604d80970cad39363b487730db139162ea866f0f3938ce0e181229c3f341c1bf4de3838604a202ec0af00b9368e3ce85eb1b8e0cf42718da300fd2bde2e9866909c615642f886d9135a18a43808af69bbf005400b83429bbb008417882a100de006a5e7ca67021e2a8a512c66f0ce2009a4c7ca25131d2c1619b85d70f3928963ea841f144318c45484a1d86360b2c15f86da943318c44994a15960a1f52508c343008e01241c94a0d806e00d41b54a0991ea1a7c502c5f506fd280636d89fd8d1a26a60f589a893f3343463284fb0bee17f43c481050d3e087c1148393154d27d62d584fb0c82190c2fe865b192227c60d38b6893df19a42e984e313cb156426649ad8db20b1437049a9858208724cdcb010cd213ac2ad86d8931f18c4559402793ba009a4c3c9d1130d25fe4e2897e92ef27944bb497593c225d24b9c9e912e525c64ec897092df27344b74969938225a24afc9b912bd250e4de8942926f272449b493393aa24ca4c4c465179d028e4da80a2925f26d4497492b936624aa022c033008900ee4d5803a91e300a4478405d8066017202cc03300b1016e019805a80a7029c0294051814e014202ac0a700a9014e01e805280a300f40284055807a0152051c9ad0145007e00f80a2803b0074051401b8036028a013ca19004d261e506802692ff280401349779442009a4baca1d004d25ce512802692e32854013496f9412009a4b4c9fd004d257e4fa8026928727e40134937940a009a499ca11004d24be4f88026925727bc01340998132009a04bc097004d012e0258026809301240134045808a009a01dc03b004d23c64d480268137026c0134047808e009a035c8f100d5004e4788012811f24dc0474831926e20c2426c95f109920ce4af8832905725dc415489392ee224a435c97710d5218e4bb8862915b2624456486193122182474c98711d122ae4c388aa912f261c44b4867930e219a441c97f110523d64c78ddc90b3263c42c48f3931e24ba46dc98f11b521464cd8850836323cc0d848e191e6238243cc8f310f112ee4a184ba911f250c499488d928624aa0f3c96903cd1e3e4ba878e911725cc3c7488392de1e3a42dc9710f1d12ee47a84ba83cf223c0f34859911a079a428c88b03cd06c644181b0811f216c047484d90b2023a035c85100d5212e425806a9067213403540139066004a418c831002520ae415801296cf00e45b34dd18e4639125a8c03f16a12c2e0208b0a99b7176c66d471180961c42411c02f1045073e33481ce9b7318046dc4dcf8e36311a604c47b1811306e32f8c1a918f0f744634dbf8782378a5f9c33317e532161cf8c84860f02ac18341d181520742073c02d01cd03a601680e8860b02ac1824205805e0812103c02f040d080e0178202822f00fc08b4231808208c226ac03109a9134e01884d289af00c426b40538056014a028c02b00a116b605685ac80ab00ac02a40e5805a03926a3c81b0f992e261e7885c96f30f2c7194b7190362de25b1c0b51bbd16ee05a85ba8a0f012c28345038096140a282c04b0a090176022805c8b7b02d42de45b7816a16da2dcc0b50b7103fe01a80fe820300d40804103806a040a18dc0b306350166022805880b7011402d42ad855a2d8a0ecc0b103b1048e0238122824f011c0934125808e049211fc049047d04a6023812889db00e4276423d809208f2120c049048108ee024823a843b00dc10e4b2381622c8a59ac035166925f62b88dce92cf1ab43e548238cc2198c00982031046261c44849578cd21c0434448c180ae058a09dc13b08d62b5c460897d1815240e2ab8622919b155c36f48c191821e4c09d8a0d1482119c23480a3119a0c6440f86b318ea396c6ea8ad50c62387a466cad1120604ec2328aa108d62b5c22788c10e461fac4cf897f119a0f643c886ad1c661f3c5478957157e13ec726490382761194550846b15ae113c46087230fd626844b48967133e25fc4b78903119a0f643c88a0d1482119c23480a30afa28fc4e78a0b092a1ed424b87b31c662a3c18f8b711ad20e8c5328dbf00ae2afc2d58d4692db263c4b68b88918323041ec8dd09c1b1be43ed48c1918237424bec99f12fe25f43d48ad29ba32b4c706813a918323046e88e309cb7166c2c787849c931dfc2c887869183396c569813b08d62b5c2328aa1089e)))) (q (q (q (ReplayFast.packedGroup 6 0x267c42a8f1101c60c845d0899d11b607fc3ee8419069e0fcc06e863b0bc632447768882998f3af43f2899f10aa038c1908f5b198e3d74602cc051b853d763f2899f10aa2e844d1894103fe1f6476587dd08320d3c62d80dd0c76178c4d58c9111061bfc412866513b13d6e3098ebd0fca267c4ce88db10aa038c1908ba10fba10646e1834f07ea07fc06e816d10fe22047ad89ed10561f642e286ff14913d6e62d899f10aa038c1908ba1136618ec4194f598eb61d641808e9e9eaf1a943e345c58b8a19944414f558ce20a5436d4ced937a28b43878a810e3a33b27a1c5c10bf13af64de8a2d18b533b675e8a7e81c70c8420e80e3069d22864ea88a119da3d0c57a4f53803e006c0244f51967a2aaa7a7c66311e93d0e5788ad5150a0ebc3d58979173a1fa422b84590fca25ec6158f29130625044c08c4b1afe236c3098a53143e0c847a38f43069a0d3c0ff81910e5a3d2c7a6c3eb160d3d2e03288ad051a0fe47a4c0bb02d93d0e3f4845708b2106420e8f429e8f1c642e981fd06a203643968ae70cd226a436d8f458d0a17c27a1c7e9089e1f941f589e314a6287c3098b0716d22cb4442872d15ce19a479f868d0dc61bdc49a8aed039216a425482ff0ec13cfe79f8ad49e8319a4381868c9e7f133c27489351592074479ec5a51e77013c28b4ced99da3cbe4f48a5918b533b679d85d31b8e3cbc67683af1e6d33b679e87d90ba6371c62d86ff0e1233b45244f3d8ba6371c4cf8c111e6f294462d4f2f8fba1f642e98dc707c228b45acc39b088e2f045ac85790c523cdc2f848a193aa3cbc57a8a8511423bf63f28efd0d4a3be63918aec9143267c6868efb0f123be435286ab15da2284564493593c6294c32d85690c9301ac49a86489e5f3cbc52c8dfb15ad3cbe7978f3a87371f743ec839b0c493cee4e88a4118b53cbe1908f2f1bf71f743ec82d10ba6371c6fd86ff0e2601fc0cc819f0c5217c479cc59312f93cbe3ee84191a7631fc66381670fd23cbc1fa4f37819239aa79ac65f10813cce38e8b0e9e631f9c797c8e113493cb626785e49e5718fc31d8b2c9e530ebc788c3211e213c9e2d285169e4b1c8c5874879828221e44a74cb783fe080465b45c78b8a171c4124f238d4a29aa790c72d0fcd3c7678e88f50ba317444154cd388aa334a78fc7ab174f2e9c5c54f1d8cca173c47a4f1b844e088c5844f19839212a278bc4cf1e2b1a2c34382cf04393c4e63d85b69e23106c100834c9e1701041908ba1044609144158dc3083a212a772cae30b562b0a4eac9d51dca2b54782c62d15bd3bf65c5834b15553b967828efd1dca0c847858acd15ba17043d4897b12f223d46288b9d0bee3c3e34887e49e170c8477a862d1e153c365678cd115a13bf677e8f0595ae3c0e3168ae09dfb3bf47828f029e172b345678f098b9222c2782cef51e0a0c845668ad91e0f17044584f0586423bd42e488b114fe3bdc1a58aa49e072a3c3168a909dfb1aac3528efd159a2b0456d8f018b8235ca77fcb750fc93bf62e486ab0d4a3bf42fb84fb0c5a2afa77ec88d13461f943918ed98c5a2b424eaced913aa2b7c54c8a8515ea172477dcedd1df30d2c5558ef7971611541d082291ded3b7635286ab1d9f2bb46b98ac893ab27545708a9b0642172476e85c906963b3c556865f1a0229c43028a449dbb1aac56584fb1dba372277ac6ff0fb127564ea8ef515213bde6898ea69deb172451889c11d7a2a4c77a834b15120c9c4584ef58d4a1aac54a8a8d0e3a3bc632f8d609da31a943444a4587b61f3a1a5c7a1069527561908ed1148a275475e8ad91942267c68688b10f123bc2779c45506f93bc63968ef30d3229143d384ef09f62b046e68ef09de71aac34c84fb15813b4619085c91da226f45168ebd14fe22c632f872d11613bbe4ce87e49da33b4432e8eef0cbe3b42778c4e91de53bbe2e48ef51de21a94384868709d2138c26785031dde13ec2fb8929111a312c4d1850d0fca167c38c877c9deb17245ff899f18ca17dc27784fb1ddf3bbc3008d5d09d21aac779c7cf0a620f6c02c4eef9586273451e8ebc9da3172419087a70bbe372447a8841124a24ec4ce88bd0bf21fa43f2836f1da207f43968eef0e463bc65718a4d13ba3af2777c7090d4a376434484fb09d219a45614ed99db22b7c54c8af1150a2bd42e48321075e1eb44bd897911ea2e747744ed99db22a6c772ca97138228c475e8d5515253b6676c8af315c217241908a87075e1eb44bd88f51dbb197c7674ed99dca3b644de8a2d1d7a197c53f4ed99dca3b744cf8c171db63b62776c8ab104a19941464ed98cbe3b62775c5d509c6133276ecedd1dd30ebc3f287890f5a25e462886910bed3b961908ee5150629f42e48ee791ea3182772c3211dca23d42e489d5148a2b741d787ad12f22e743f28ebd0e5a2b62772c97b133a3b6c76ecedd0fc93b8e180875e9dc3116422b8b2e9dbf1e641cb4edd8e5a3b6276dc3af0f553b664f08a511d7a2b9276ac7a11da93b5e3d086051dab0f243e44ebf8c0a3afa769c86310953b460d78ecb0086115c3f28587109a2da443283210c6618bc648841b06a6370c05c83ad01cd3b3e4f48a591d7a2ba2766c5ab0a293b2e05680a90cb53b26522801f003600744994ec789aa004e00988fc9d8b0e8459e4ec39b4e0dea760c32111e93afe1ed87c89d67) (ReplayFast.packedGroup 6 0x1b6c36c805d050226a42ab83f90d1a059c2f48c7f0cae070c0ea815c95ef2b4c2e98a5113c23e0c3348af701f203bc2f586db12ea13ac14a807e9e9b11545548a6d0ba6293c50d8a5113be115c22c844f0c260c8420f83e111ba26444cf86431ebe1f543f28f610c821b8c38c8525165a2b9415983f902ce05b43348af718fe18a405b86db0b2625d40f8829b0726047400e4007800e0022708c7a11885001e22a844f000e02a405380ab147e28cc1e187a11d7e289c765893d10e6228c0a18e1104b5001e22a844f0c263d3443988a3000e3e1401f803d008227fc0a183c3039212ac17f825a9f0b107c190885501be370c0ff8f111742115c22c8f891316243c5ce87e50c823dac64883f911563e145b44f89883e0c8442a834f01b6037c7888dc31742115c22c87d50c823dac648884f1eee2da44ac8f8907f223844d287e51f1b149439486f29f1321545d080df0c82324445581ff0d7e237e2e58882800f11543098f730c86001c4ca894113162e7448788551e220c845d0845708b2237c7a5cc311d6f190475b865a91bf107c42a8dc303fe0c841a78f11109a2c1c4328f4b01ce02f432f8882800f107c42a8dc303fe0c841a78f111742115c22c86430faa19047b58c91165a20cc455888710ca07440738007017a2da444186bf07f2237c4708941134a30ca35fc6bf05193d3630988dd1322267c27888c3117a23145ee8c51183e3d347c48f8b808600fc2fe4f899f1200ae016802b000605027c4c7e50c260fac3494f878aa216da349c45708b2213458388810d253d3622a8f4d1ee7282c4ff8ed713e53d3630984f111862f7445e89910c82107c3ea8643133e237422b845508b23d847af87e51e9a1a4c4db8ed713851a4e320841f0faa190c22c8321165a080415982b907f205b4062869310813d3630989cf1ee513c64c88641083e1f54321899f11ba115c22c83211742370c7888f6b03fe3d32004c0091322215460b8c651b5613c27c2c733051913c6321864109e100263218641177a002442a8dab18ca305c2784f8395a6143e2e985ec89e32ef41908ba11e2220cc432841f069e0364596845708b21eb45698a1b0ba62c1c2f884cf09d22b1c2d08f8101b6013c7bb84f10a1d3e060738f7f817a02e42fc4bbd8642107c5278a3f0ba6029c05687ad12f626046158c4b069e03642f884cf09d2261628b8a3a80130c845de8009005a00ac0018ba1118a307c0a04009933e2374320841f0faa190c22b84590c260c844c2800914361eb44bd8c2b1e223dac7a6c84f07f222cc3f286bd051926165de899f083e1f5437186410c86115c22c86131ef6230c5e48bdd130a1eb43f287190a4a2b947a682010de20ae457586690db626a434486a704ba013c5634f4d933e115c22c8b2d1e993dee4cf88dd0c82190c22b84590642107c6e18f111ed607fc42783f911660a3429287e49edf115c22c8f6e977b0c847be8f7b177a277a7bec043007e37d450d4f7b8c82107c3ea86430c263dca7bcc4e90bd53dde6e18f111eeb07fc5904f7391ba115c22c83211ec23d7c5968f11056622f41fc8c5102da3dc62e680bf0bf13dbe3d6897b18563c445968f5e9edb138c2f546938d2609527b5c3211e220d3c41980bb1ecb22040b64f5f933e24f44438f5f160d3d8e5bf8f289ec3267c49e888110f621344428f5f9862074432d49139e220acc48988bc9dfb2fdc4c54efb8c7a021a42dcb4b10b5394e3e486ab0c15319e2c385f690eb319c1f54087810e21d25acc7d90fba174c5ac487590ea2a624eaca930e3a2a52450c723152921d651889c118b5021e4508087150a2bd44ea8a6f1df62bc407083ad064221d41a788bd173a3bf26c0cbff15d9316662c8c7890eb038420c88751b022aac2e08e530fd13cde267868a9e5f19a43444d8187860d2c35586a515922bb42d587230fce267c4d088731afe31e4797875e90eb113c22a8aab07860d2c25284a70d561a9417f81c915922bb463c85ab0e46360443a4f2f83920bfc2564efb875a278c5298a1f191625ec4bc8c2b173a3c447b14edd83e20a824eaca8513aa0ebc57883a115560d2c2e08edc93ab2a144ea8af10b823bea757c113104927564f18a530f5a25ec6158f11143e04ac0718983128225e45ce8eae810f22844ea80871e5d3af632f8ae899db0cec19e8972810f021c75e8a8319da348a75ecebd010e0ebc79b4ebd810e0c8475e8f651e6e1eb44bd8979130630ac5ce89411742038c788835101c23d7c7b08eaf97fa116422b8349869207447574f698e462baa7b3c1670c490b9616e82e504a93d9601782011e6e1eb44bc8b9d1ebe3d847b1cbfd08b2115c1f58d8e9ec326ac4f68c5a9ebf26cc0528c5a9e6f278479b4ebd950633b46144d8f9e562c1a285cc1711b90d267958886810f021c1908ebd1b1e0e841d6839f0fca267c4d1885518ca25043ee841906920d4c06c850b015e02c45148f5d9dda0572285c5c10bee316c27d8f5a86930eb401781ff04020d24632891f1d9617042fb863f0c763cac44185f90bca010c25c8c9100d6221c41288fd022213540e8850b0cb53d6e4e289b9139a181c5cf40879b1e021a776c1051e85363e3ec8cc718b6363c37f8a4d0e3a2922663c6ff0e12276438e89dc980b0f6c1e18a5e810f3af43f2899f10aa3c446638c0508b21f9404480870102)) (q (ReplayFast.packedGroup 6 0x13a436d879d15961c643d08aad09f608a43504fa795ae295c51189e7165a3e9c5388c590c022b2c0278fa91f563eb617182db04b53eae58385a18b4213dc28a4fa9835e06a40a14c598bda17ac7bc80d9099e2b2c0278c589f4f295c51186050bd6133c7bc8acb1daa2ab42298451160e13dc2d0850c8977295c51189e70642370c788834f03fe213c06c88b30bda17c43028601099e29c456580db1eee172c27984bb1f420fe47d2c8dd18ca17da7d0c1ad1ed512ee170828d0d7e1b0425d888a9f3b2f4c20f86430faa19045bf841f15ae0c8460888dd14ae288c4f38dc31e220d3c0ff884b109e036443188b30be2133c27487ad159625ec4c08c4b1f3a039c7bb804f0a2612e425b88f49f3b02ec05e83f911ea0b8435f4c0783160fd212ec2011e220ae4603825c9e47064474acb7f069d001e77d86130642021c20f80071e4629ec51589bb1f420e7c3f4899f133a21546328c1717a2236c32187d507ea0fcc320816705020acc41988810f522a0c74a8a5b074629d43d087c90c0229e47b8816d03563e6274ac5d30c0a1f242f685eb0f221e543d08e9501b203bc63f862912863e741a94fa3803a250a7d0c9bb14560c8420f86430fd2267c4ce885511b6370c1f982af03be19047cfc84b1f03224c1014f7381120a32791c321083e3c8c7c0839f07420ebc1d687e9133e26744d1885518ca236c4a083f507e62f4414081670ba6184c190841f0c861f5432082b31f363dcc7af87c9173e17b42f587910f2a3a5452f80d901de31fc314835312fe3e762c981fd0cae07ec04e823e9ebf181476589b71ebd3e6e30989df1436293c7af4f9786a602ec0734f95803a25d27c0c6131dfa244e3218321083e1f5432089130fd2267c4ce89a310e6215446d89411742370c1a783f507e607fc05d8ecb165a212c4278f6b122e218c4598f809f1b2eec4e14bbd9dfa184c190841f0faa19044898bbd0fd2267c4ce89a310e6215446d89411742370c1a783f507e62cb4648883303fe02ec7b58917115621947c0c089011606ac0d280e7051a1b9432d8143009e16b2791c6130642107c4e78a3f141604bc79183a1075a2a843f4899f133a21546328bd111b6190c3ea83f50c823e547afcc911066212c43d88651ee2039c0b68353035607fc2fe85f9096e20aa791cf231542190c51f89cf0c260c8420f87e9133e267442a8d1111b60df41fa81ab0c823daa791c7a1147e273c3098321083e3c8c32187e9133e2674439885511b60fd41e186411ed61f1c0d581a502861aac0278abe92270c844894f23947e273c190841f0fd2267c42a8c651e220d3c3218f7f0c823b4e76980e6825f2b4c1d78bfc800f3bec309808708b2115422b800714f629d47918a830f420f0c1a587c91d7e180452d8a79025e190c4fb8a2b1f2e2c1c4dd8321083e3e344c8899310aa31946bf8641165a3e047cd8353056a33247af4f9b82623e6627d85fc9f2f13dc2d087370fca267c6d58c65026f145409b85fc825f27dc5158321083e04bc426808f160e220444a86430642107c7c68991131621544878dc3069e036c0b683f903be0abc1014f8d937628ac20f87d50c823e04596412f89ee168439b87e5133e21546d58c65069e145409785fc9f031bc47afc6a515013c8e127839f0762115422b845910d320dc53d89f7137628ac190841f0c861f543208f5f0fca267c4d1885518ca25042c08861165a0af4791458190d2221c58381d10b013d7e371864314b627dc4de89bb145a28ac38c852514fe37ac59682ab0de22a0433486d90db615444d4807f0d12075c07c86a700ba29e46b2cd651bf137ae4348f5f160e319461fc587022f17f42fb80c3022d093e4fb89bb1456115c22c841f0f5a25ec4bc8bd118562e7432187d51b86190415e8b2d109e1f9458389591f19001e77d8087000e093c6f58455075a3dcc1cf8c3f14be18143e78455075a297c3028a331386174c22b84590642107c32186410bda03647c087e5133e215468683530402091c59686a109fe2c1a7c0c7230d4a2a9a61fc4551ee6115c22c8321083e1e845cf87c70c0a180451389b714c630fc4c8898b132a21546328b9d128219043218f4b1ec208044308f239f020d4a61fc9b7144e115c22c841f0c861f543208f23165a3e5c61f8f609f2f213c4ac8b2d1f1a2c1a791c6f11e4537ae00383ad147e273c22a8f7308ae1164190841f1bd626444c5899510aa31945ce89410fca19043218f4b04020d4c7bf80e710be219c5b481170b0e17f27a5cb2d1e962c1a6f5c455154228fc4e78f7308ae116420f86430faa19047ca8b2d10d2221c7af8b0703a231941f589a31282160632d8deb0b02173408b85fc9f2b1bc45688f938d4a0d2a7c8c6690d192bde3968ae4849f021c77d8007075e2b4c1d68a6d149e286c4ef839f08ae1164190841f1e9a21546d58c65127626544a086410c86093a49dc39f075e0eb45698f4d18ca36ac42a845708b20c8420f86430c823e4449d893911b62e7457b87e49f230eb41d78a6d149e286c4ef8ad3049f093c3018ac71ec23e3e4308b2d1f023e2610083529ec3221c58381d10b42196a127c3af15a6174c5278a1b13be3e0c7bc80d90bd62b1c1a984cf0402093c59685170b422c1a57bc3e1083e1f543718ad314da293c50d89df08ae116419087190a4a2b9457b86690c06) (ReplayFast.packedGroup 6 0x1fa476d897b182e30ac7b4862f1edd2e8e3f48fb9075e115c22c8edb12f6260c60b8c2b12822e8c7b48ecb1ede0fac42688890b0f07442b4c5690cb514ee1d787e91916021c4bd8983185625045d18c591d962ffc7dc85871f820fac29d45a5809e30c22c3cc8b130625044bc8c5112f630ac1d787e90fca0c842d285870e6630cc2fe812d069e106440e8f8515c516962e98c8b1306250476583af12f630ac62c8ba31302312c043812b1f662cb47e28fb10c2216942f584cf1e753f167d985d3075e322c4bd8c2b174625e4628885302560c8427485f101b23efc1a783510c5210641f281ff0a6e1f7c7c28fc50dc620742fc8ae30f121b1a7e2c1090d2e172c47a8fbd897217da7bec3af1efa1eac4bd8983185625047948ecb17463ef27e1c23907293f0640e8ada9dd3322c4bd83210b923ba447a4fbf832e032407f4fbd8fca1ca43f4845708b221347b488891ec53eee2d587590ebe0ae41824fb9903a285a7dbc22904b53b36021803d1d9a281a7dac81d154d3ec640e8ac49ed30c847b44f0d8e461d6229dcfb30c5e2cb20d8c007036214ea1a4cbff150106c63f4845708b21f940d883ad06922b5452089d1139e28fc5058ad31916021c40e897b15a23c34615872918b22c1c596855f17823e1637f87de86931f9407487e908ae1164645898312823b2c1f5891683631f941a481b09ed310747284f6383a23a7c32d43498fca18fc07487e908ae11643f283af010e3b6c4bd8983185625045d18ecb0692287c40e8ee38e46285a6c7c1ff06a1327637f868c98b30c8420e8c9c934b092c350491781c20eb4645808712f6260c6158c1f1746363c01f803d028114ee54287e5044b20743918a8083632b5440e8c6281d32bc440e8f68811b0ebc3d68b5301c5021e1d78f62800f021c0038a21000e021c54d863d151e28bc4fd89bf14e6184c7c28c59133e26744d089a3134a21cc6888dab18ca34345e888db10a635fc4a086410c8603a4544832708aa04f45968c9110f622ac04683a706fa3a9c0858107017e088411283f507f6209458387d3051a1994399853b0d8502361938455027a2974302808c827b10843ea82b307e5023652e8455064e0f6c1148383022a19044df8a2f0c863244455887b165a245c4438455064e27ec3e782290706331405f81d107ea0fec32d87d3027a02347718fb50b5904f6583828d0e6e392a074ca8f145e27ec4df87a11dae29741e187c70f921804546804f0b423ec4596884b10c63ecc7718b07021a07340d8813d1ee203a2771c6a5152a16ac3958ee29f6b1cac7ac4fb388b2115c5834fb188421f5437886a5152931660038a9b18b23e12618cc310b0e145262ccb8b0fca31645444ef3864e3bca7c2c0071f0a3eae4cf8c171f4f1ea454b4f85800e2a5c0438a9b145e27ec4df8a731f0a0ecc3d6897b13022f445ee87e90fca190c22c84570e3219047d38b07165a10843ea86e30dda1bc415c82bd15262a5474986690db62a344d486a70d113e9e1f58a9a9f0b2a5c41b8f849f4b180c7bc4f8594ba2a5c31e8a8f145e27ec51889bf138219043218b8b0fd21f94544845908ae1c641e08deb165a0aac21087d50dc61bb43788a93152a19a436d89a90d1a3a3427481d701f201746b28a8c9e930c9c79ec455163f08a458f4efb8ade16da62cc34b0d4a2282608ca310036007c00e8968800f021c0038e91000e021c5e9825d075a0e840038087097630443188aa31dae299a608c25d075e021c0038ea484bb001c043825d17a718c453e425d800e021c12e84bb1dfa18c42ef891284bb12ec1f0845908aa115c5bf87a717a6230c5e48c4b132e263c321856d0c62274c5078a4315461e8476b83c314ce1f246e6804f04ba2cb47d54bd389762dfc3188455141e290c55184f11dae3e145334b7f8c622b745e98a43141e274c5bf8c111ef5237e31e8acc897718f449340079df6001c5438ad709760e841d783ad155a2bcc76b8a7089773bec0038ad70ba62a1c52b89e70c260c84043841f0976190c0d28af311be230c45e88c51792312c58d890f183e265c1fa83f30faa0acc3208833110202fc1be8aad1dae29c462c86011596013c0a18141039a3d2205fc1ab017e05b246fcad7034a2bcc3218a571446279c190841f1b863c441a781ff1f4a26444c58d111b56243c1fa83f301763e9c79e884f1ed63ddc459808911bd3e9e05d8ad714e2039c3028ed510be2ab443d837d035605b27d2c41f06420d3c06c864314ae288c4f387d50c8217b4302860114e22b2c06d8f770b9613cc7d28f11109e22cc6e181ff06420fd41f98f6b01121afc6e441a596fe107c190834f01b23c4456b864314ae279c3208c110be2212c46e84e910c60fd43d68acb1ed602ec4c181ab034a039c60f804f028512ee77d800715ae174c54386130642021c20f8f9d15e612ec4c8898b10aa34446d5890f069e03647d38a711e7a190c1908855069e29c406d8a871b8607fc7888a571446279c7d0884f1eee0fe445982e111bf0a3433288de9e7b036456b8f3d0c022b2c02785a51f5f13ec28a4f3d8bde133c2748f3d15953e9e54386050bde3b542748aad00ba0f6c0b08105195912ee56b8a870ba63e745798613083e190c3ea86410dc612ec46188c517ba312c5a58c1f1f4e0aac37686f115d22bbc33486a50d121a1c4d4821d03da))) (q (q (ReplayFast.packedGroup 6 0x13ac33a8da28d272e2c55387a10c0a30ba268c6130012001c40f85df01d2107c19083ad0c8613444cf899d134621545e888db12822dcc5d0834f1e22244c3ea81ff01b6190422c84571d963dac64883f911561afc14688f50dca285c2e58f7689a30024003881f0fca3b8c00480e9000e207c30987e50e461f945c587e906420eb420f89db14962a9c3d083c318862b14027869310aa36ac5b9834f186207fc06d8fb30d2e2dfc2688f26977b3ecc3208b7e89e3115c22c83ad0c86107c49e89911d961f545b484f10c821bc44628c91183e00aa349c8dd13223dec46188bd17ba312c618869281d3002400380e910362a12074c009000e03a440d8ad5103e2bb45de89a3128226846bf899f18ca278c5298a1f1d8a29bc3918ef7159216ac31d875f0cb618fc1808303165a3d840d38f429def0f6c3038ef715561e846174f0d8b8217da762c9a11afe267c42a891f13c6294c50f8321075a038462c835103fa32dc26785e111061974346868b0dc61aac5648e118b563c326c0c3a106f920a62d5865b1ede074220ec5ab0ebd03a620e8f4715be0024003881f15da3604537860507b638444cf89a318ca2504074805d159216ac2e485f90cb6041441440e980123d1c07480069c2300247a38bbd000d360640f8aed177a267c6d580e91592301e02785ab1f5d03a677b8aab01d238425dec81f1b012dfe1d68c591e222cb2324c1cd165d10760048321000e2dfc7a38f7d133e26744d088551a2236ac6bf881f177a29bc1ed841d1d8a2aaa20ecaed11b6278c52986130bbe0c843d08ef91e9a310c56485ab0eb2192420e8c06977b174c3098321075a31647888ef91ea22bb44f18a530bbe1e841e18f8f0c022ef45644f8f8f9617ac26786ab02d22b227c4c4ef09993df63f38723103e2bb27a3c0091036001a5e9c419197a1d6a5dec5ab0c921d625bfc009000e116422a8b7f133e268442a8d7f17a6206c555881f0f422bb43918bbd06423d1c20e819106a52ef61cf824d17793d1e1d68a6f0c0a278c5298a1f1e8d3d361818bbd977a1d7a7a3c5d30c26177c7a385ed01b237ae190841b1f112f4e003800916fe26846bf899f10aa206c40f8aed14a6287c22c86130bbe1c8c5e94bbd8b562ef25e9cf1106422e847b48f46977b310c5644ba38c023de25bfc7e5103e206c77c412d9746188a074c3c310362aaa004c0e90012093c00480e9025a3a9249dc6a710d31bdc343412d80122a0c074812d075a177c20f832110d2267c4ce885518ca2f4446d86430c8224ec09e8f9b07e924ee00480e9150604b4434899d17a2177c49d4869801203a4541812d07420eb41cf86430c821fa422b84590fca177c5278a1b13be107c1908f4d1bd621546328f8e825b04b4127c63d15a504b65418b7f1d4900260748009075e04b4097c63d14f504b600483af01d22f4c58b83af07620e941cf87e908ae11642ef886880132efc0748009049e1fa2004c0e90c7a04b409784bb0c7a0022096c12d01d12dfe32185df00122ef2096c5df0fd200245bf40e981d204b458b8af115a60c847be8a5113c2267c632899d0b8217dc47a88b109f619745728ac70dfe3e145e084e70aa23f163468fc193521b7a7dcc9a90d113ec628485ab00ba1824414865a9efb18b456e4ee989ba1ae265bc5e50c7632da619c5db067a1e720b4c5ab1e7504b607489a11afe267c42a8321000e30cc7748a8315e22b740968a6d103a2bac0b487230836080418183530ebe03642d58ac717af180c5eb4169949e286c4ef8af1134235fc4ce88db15d61c8c2e488b111ea18cc57286630cc218bc648884f1f0a20944ac86f5083205a47ac845907e904b656e8a83000e2074190899f10aa0eb462c8f1115d61c8c5758a4f1436277c4d08d7f133e31944ce85c90bf223d4084810d0cc619840968825060232442d4875e825b2bac1d68a4f1436277c4d18941133e215474f862f0cb632440968d8f10493ba658b80e8986703a44cf8c1718662a1476d8af09867001c0748b17150620745758c3314da174c4d08d7f133e34343918ee91f4a2b1c2d584fb0ebe09243504ee994da293c50d89df0ba6184c2ef8fa5158e16ac27d899f10aa3c444d18941134235fc6328ee91e8e196c0d385fc9edf16ac0c6865a9e8f3d64324c56d0c913ba64cf88551ed130ce00380e9162e177c3098a83075a20744cf88551e2231642e98dc7134625044d08d7f133a236c7748aeb1e22293c50d8a5113be0c843918c331eb21b8c3ef841917820fd42af8f6a9dd32bac52789df187f073432d85a90c9130ce5758a4f143629444ef85df08b219242af856d17823d643ef871d0dfe2b92373c5a70dce1d625aac33b126b19c43ce486789d2184229dc33b16a906c62b2861881d3001c3f281b101d108962a18618836306c42ef8225143e294c4f18a850a7630cc43348858e5a2b9a433c3af14a6287c3f4845708b21f945c587ad010e25ec4bc8983185631444a08f69126a07444428867187e2da229dc225150a001c41081b10a763ba456f453b950a0ebc645897b185631642ef89831282021c30989811896278c5298a1f0fd2115c22c853b0fc93cfe02785128a770c841f5872d1f6621345738b2d11121bdc3348f3f1e8e1a32112c7e5000e14ec1124ba3837e18a229dc1b1000e14ec7be8007036214ec5d14c33875e) (ReplayFast.packedGroup 6 0x25ec5e88a2f13f626fc32186410c7a2a3c396873715263b8421087d50dc61a9c3348c4e8faf1bb43ea4715810e001c54c881b0e291c8654a872315351c7e22a8baa8e2b021c54b8a991536001c40e85e19a5a2a52287c66304461a6a0e8cc010f5906967dc86da82d318947df85f0810f001c0048087150e069457981690c7a2b5c1d08aad0f420e7c1d68a710c0a1f2c1d08aad1d22174c2f584e30cea33b43ce4169950e0694579841f0bc2230c45e88c51792312c4878941132e190c3ea841f06422a1c748863d15ae174c371864114ae279c40f8aef0de21b94419884f15d22224459866902d229c4302850f0bd63de407784e3159625cc2d581db0cb6074404481a9051a0fca0b4c7150f7a05a4343471582d217aa2f0c5e10d7f18f456b45e1950e0694579881f15de06945798b7303fa107c190834f01b217845658a571446279c74886410c86143c2e986050be229c40b480db11fe3ddc62884f28a1f143c74845e18c021aac2748c6f0d1506961d7863d15ae3a4431885d31f3a0692043c009000e2bd440d80868b0313ec28641118b82321a046c3211e69021e0048af50b020024003881d15de2a1c5798ad71db625e44bd8bb1185626046bf8983183e25042f08a7118a2023404383af14b2295c51189e713d20c847a181051e5618ec443884b02222ba437f86691f0a10645e08499069a3ec40fe8acb09ce1a32088c8d318a23d0c2e0832110821994333882b01ba04442f2882909a917860468087075e295c51189e7064203844898351083232dc40e8aef0bc218ec7c2884b15d2234c3ef88410dc6199426a85ab18f21d640e6871f0e42245a2c0c00915ea001c40e86be89e713cc2c046bf80122bcc57a86bf00122a1c5778a710e2a0ebc3d5897b185625e40048ae1150e314452b8a2313ce0c842e48633108217dc25c862f1d7a3e1420c834f1efe3dda38ac3af0f5626045a5897b185629644f483210e2a174c20c8bc1069e13ac06c85f08e2b29644f48f850fbe2ba4389871500fe03e428786031b9e2b2a35fc00915e62a1c1d78aef0f562604625897b18562bd4190800702d21afc20c87d7069a0d3c0fe80d90d1a1e5c2f846bf80122a1c5778af3075e1eac4c0897b185631647948983128235fc57a86bf06423e1457489790b923cd235fcaf50bbe295c4f38f850fbe2ba43718c3f150e295c51189e7069105a626784e902d22b2a268c1fd168d0d2638d8f5883cb174c7bc40e983ca1afa005c607185d0026074800b025e002c0748009000e0d24268881f1501134631884d118291a4e5e888ca89a329f42e989bb1456107c190899f133a21545e888db0c861f541fa83f3027a190437186e502ce0a04425883314fe224c44086690db631fc314859509a205b400680bb04060d4a268c1a30cad0d260058009000e207c074841f1502115c22c89f7137628ac3208643069226744d08bd11afe1f543788ee11bd6213c39488bb060a1d7a005c0e90012001c0058693103e2dfc20f83210fd2267c4ce885517a2236c26886430faa0fd41f9813d1246190431e84bb0dc60a044258ad110c61b945678669164a1b7c2a88bbd03fa3e5a5dec6890d1a1aac2764b7f8c621fa41d689230642190c20f899f133a21545e888db09a2244c5b98f110faa0fd41f98ad103fe1904372884f1ed622cc7b94913875a3202349c81f0d26244c4c58b9d0fca269e31e8c62931f19047a549238c7a28fa489c45708b2107c32187d50c8218f44e78a3f14162b443788ee110661ca444487e5134625047b14693883e0c841d686931322262c42a8b9d069e1f940708c628d270c841d6864308ae107c3ea86410c7a18c44e78a3f14162b4437286f11dc2213c39488b30fca267c4ce885511b62dcc7d08b7e8bff1cdc27c8d0507d516062e585f689e30c0c378875a89a300b40178352849b1bbc3ac424781561d7a005c0e9083e0024190800707c2002c123824d09a213c44cf899d134634446328bd111b62504321898f0c8218c437889d31486324443d858107ea02fc2ff8d81154517fe31887a118863e6456045818c8218c452189d3165a221c507845908ae3d8a288cc650bfd13c65ff824c89a30f6c3188a66849b001c00480e90016207c01e4247903e107c19083ad0c8600f4123899f10aa31941a78ba101b619043188a0f14863ddc2e58fbd1105091e3f487e50e52091c3188a0e848f0eb4123887310aa00ac3188a431779091e31884f0807b18c456d400b8012001c40f85df01d2107c2e984d10d26267c4ce89a1134621546d58c651a1a2f4446d8d7f1282190c3ea86411b461bc41238043134e27ac005803d13e6212c3028f7911a6281c26b85ab0a21091e20f87d50de2190432185d30c26177c190858112260fd47af85ed01b20d4c0178247049a07fc391869b0ebe1984056884b1ee220aa2c0c41f0faa1bc4320864308ae115422c85d3083e0c842c085ed01b20d3c1a9802f049a248c6f5c0ad1d3d16063028ecb0b0226dc5964da38642276c5258a6b0c0a17b406c8deb069e0d4c427824712b233143794693903e1f9477186929863314447f4693971630143f2881f0e461a4a5bfc3f903fe0a324fccecb1ab2196a349cb8b154e1e8453586050f961fa422b8459089e1a4c56289f914d6292c4ed85d3127a190c7b08641165a0aac2f685eb01f2)) (q (ReplayFast.packedGroup 6 0x5c00a8f5b12ea1e5418e8c3f13d20e143a287430e7a028c4ec865f08ea201c32689330b922c0a1c2c7950032005c00a8805089e0e146ef89c5079a32d44af4c3f84ba1e6401c80370d1a006400b80151eb625d41cf87ad12f22e7437b8ca113b1243e00c8017002a3d6c3b3c7ad12e9097661f879504ba27a44878ddf100a201c3a287430ece38ec0514ddf88d611c46ef490f8f32243a12ec019002e00547ad8975187e25a412e83af137a37863548fe084bb37843548017002a00647ee897b17a21e6401c803704ba106434686e30e121f544bb425d802e005400c8c3f12d23f746f089431fc61294227897916361f8c18e825c9fc71e6401c80370eea1a3212ec25d126e0ce459e89c49fc300cc01b8fe09fbb006400b80151eb61ea44ba4fdb838a06fc2094c3f9fb63f7461f89e89fc30c6413f4fdf8dee1a3261fc3331392006400b8015066227145068419063a1e6c4d98029088625dc5c5899f133a31945e888db027a1f546fe818b0ada371c64889d110f630fa7eec7951fba201c40187450e8611d40514fdd9fb60cc44e28a0d0f2a00d401980151bc63f7465a89b902ba122c40287450e86028a65ac019002e00547ad8975063a043c1d58cb49fbb006400b80151eb625d418e8035006619340dc893302ba17244af8cf9021e0eac6b64fdb8662271419989c90032005c00a8795006a00cc227845513d2201440387450e861cf405189d90c9a06e40e1865f126605742e48d0112bd3f663918e189faf0f6c3e54a15942a0d3a677c5c101c233bc67c4de18f3237826d9c79508d636ca7eac69f021a3c6a7adc79b0032005c00a8dc713a23d6c7e5c63d12ed3d6e7ad881b1f913d6e3cd8dc7002e005400c833112d20ce44e48fcb13d2206c1a58b9f1eb6182c35b80089eb7206c3ec8fcb13d21e6c6e389d106da17040958f5b1fa7331c37f8ef113b13f4632f8d5e9f9b164c3144fcb8f36371c3ca880d0fb23f2c6a883c308e20d2c5cf88050ec6166c7e68fcf023a053405182ef09553f3e01a80330726057417c81d501453f361e1807500e600547198e8f0c160e4c25586b705f20c6a7e5c80d1f931f747e3c017002a110c2198342936b26d400c8017002a043c1be88d1111a33e47a185c9130e37ec4994fc38e061c0403f4fbd845219841bf811310553ee607d83649f6310641b44fab8bf63e9e6c8869e9f4313ec027869f1f3b0f9c28a4c3189f6013c45a8c310a293e6e263858d0a0d3e6627e84ff16113e5e224844b00fd3e4e27d88f51f1f251c34f4f7d8bf63dee47a89249ea305e431449079ef62b2c27d8f51099e1e84556831f073e0f6c1ec8a71150e043c114804f06fe241c2894f7b9ea2133c3d08aad063e0e7c2748ad70b820f6c1ec8a71150e043c070822906fe246c2f24f73910626443ea49218b82038449085e4897b12f42834f5187b63d427b1c9470d353d463c987bb14e23d443d08aad021e0c7c1cf8f63117a2c6c1bf822907b22a1a7b1c7a1155a0c7c3dc8791073e0d440fe868a9ebf104416184169ea3036407085ef15ad3d360d78dd09e8f1d645cc87aa85bf0b7c0f1828a9e6b21f420a82f311493cae10c86889e4f1e2c1a6456388f6103a269c56309a53bde10c87030e020d8c1b3819f00fd3b8e1de83949db70f3442e42e386fa0b8c1bf4ec581b60c941a74ebd903e3e4a5b2ce9d16c92ca632f8b289d031e647404e9f803a007c0234da38b92321a4c2c0ad014e26126c0c96d178535be18b84a89acb031c07f4cf78e3230a265bc0d91d29320618b878296a703846458b53069d0abe0ef82af051913de39484f71add31e60f0820298df170467b4c3f8c6a02fc7a14997851a0b543a846378c6e18e477048e191c2265a617cd0d182b31947044bd99a5a2a025e4c4cf16ff03642f24b479afe1d62123c0ad048d27d622b89238e561f9a48bc71317b1244e33486ff121f00dc01c868c91f3010c01f85fa8e432da4029c84300a5021e1d781d0800f001c0f2881f010d12e6418888881170cec7e140878e2a021c54a81e5153629cc25c85ab0e421fa44cf899d1342268c6d58c6517a235fc4a0883111421d7c3ac89bf145e1bbc487830113f63dbc5968f61011627d2324c5ab0c82196c32186488e43021c54d8a730e2a079454a84b90b5628bc4fd89bf0e421f944cf899d1342268c6d58bd11afe250441887590dde23e2487c5ab009e3cec28a84b10c8618f426bc4d711a6212a47cc45708b23dbc7708b2d0b42013c7b04721810e1c82444c6430c823242418c42110531bc43ea44b9945e27ec4df8a8d11121fa44cf89a1114634446868d7f0e4613c44148a89064e143c11486a10d363a9c1c184b9074e045408984ff10621a5c44a8845160e0814029830104ad231631e8a8e9113115454488298f420f0c31e8c43151d079638a87d1010e2a6c003882103ca3eac3f445a5857a1f520f2c4551512115c22c8a97145e27ec51889bf138229cc0f2850900ba1ea44bd897913062f445ce89410c861f94320863d0e322a3c2d28a5d1e960f0415584210faa1b8c3768a930cd21b6c4d48e8d01f2075c6b245a5945e1ea44fd8979173a18f432087e518a22604625804f0b4a3ecc47c84fb0bee144c2e584d683cb29cc7d38979173a1f945468a9710520ecc52e863d0c622a3c548860303c920a65468a970f56) (ReplayFast.packedGroup 6 0x28e3cf8077902a2012039c073138a204403b8ffb13c2211c0c380151bc6271403b8ffb13c2005c00c8cbb12d20e8c4dc8ddf1ff226f41cf8033006e11cc120849304e901de4e28073030e00546f188110032005c65d8969063e028c4ba80770b7e1e4c402844f070a257c0878d6d19f10e163ee80350066122c243815c8147005c00a8019197625a418f88110f3e201422789b51372377c24587dc80ef005c00a8019138a01dc4af8c35021e00e401a8019002e00547a1838480ef005c00a8019197625a44e2831f1022061c0398039006a10a422788050f22378c3d7897b12f230ac6288cf500ee028c16a8c3f18a20c7c4d989ab005217e42fb811502263d3c7cc4077802e005400c8cbb12d20c7c40889b3135600d40198029034607543fb815d0bf217dc1eb811312861f7420c8433069a27240ff807699eb204400c8017002a192c49985c90fba10cc7418fee8853005c00a8019197625a418f89b3135600cc01480370f5e25e458d8c5106f60df410f822f045208b408a81131f3226f42fb83d704ea1fdc2e5830d014615f4585418780e6271401a80330032005c00a8037030e25a418f84291012113c23984750ece25dc6da897502523fec12087af12f22c6c1bd837d0452043c4de89b907ae09d4249815c996b1e4c4014429802e005400c818712d2204440a897712ea3fec3d5897b12f230ac46d8b1b0852202c3c98cb4969f04542fc47678032005c00a85dd8c7a261c50c85d31b8d10a600c8017002a20444bb831f136600cc0148037089e11ac248849506f60df44e4821f083e190c13a83f50c8218c44a181ab1ed5061e12e8035006e0d9c1b48187090e2022039c9c50ece2d3c03989c10032005c00a8d1712ea097401a8019002e005401b8ffb06ce0da41e583cd085a250c4af89c90f5a08a4087832712f22c6c1bf41c790662394214418784ba00d401b836709320da2039c9c50ece2d3c00b8019002a345c4ba83a5063e1ebc4bd8cf513a217747e5807280ef11447cc4073802e006400a87af12f231444bd8c2b08ea027c12e80730c7a25dc3ec87dd083210cc1a780e11372075403b8ff7030e17e442081050cba071c3fd879c9fef19343114077803201dc365855c9f9709743f7879d0cba23d22eec9d108ea006400b80150f261774326880710223f2a67ac019002e005468b8975074a1ebc4bc8c510e3200d40198cf90bf226e408281d502be006400b801512ea0e943d7897918a226045a58cf51372180c70489cc99eb33d44bc4d1788ea006400b80150f3e205440381c30372377c4af8cf9125a369c08788150f3e006400b80151a2e25a418f83a306fe08a472b89bc9fbb13ec4e64ddf806a00cc1ed815c9a2f097401a80371fed2d3e4e287190ece068c5a787f70b7e11d404e809f04ba201c40b8c0d0e9d2d3e3c489b30032005c01480150f3e25d47fd85cd0b961eb44c08b4b0d321a6c27f8b0a8fef006400b80150c9a377a3b3c9c5169e1d1417a87490ece16fc01c80350032005c00a8c3e8ecf006400a80170fee27647ee80270ece1fec00c8017002a400468b89e0a003197c8004fcf84520ea45f287aa969f271403a801701461d0c2cd85950e8e0a8c7e7876793b21fdc7ee8019002a005c32f80270e3200e401b8b4f100e1e4434587670d5e273447a89471b9d2d3e38c8019002e005422787fd169e26f472b897520033fec5814b4f84523fe45a74fff88d63ff6219840e9977097401a803719753fee12e839f074a398a3b3c019002a005c4a182290d36253c5a58da713023fe41bd844f100e1e7c3b34ff984ba0e7c1d08e639cc6270268bce571a2d3fde1e783669fbb006400b8015064e3fdc23589368fef276432f8019002e00540138075007201dc01b88110fee25dc38b8ff70d1e331c44189bd12ca1abc6f389cc9f9f006400b80150b7e3f3c4088fdd12ed3f3e12e807500e600e403b8015006e3f3c0c1846b100e103c3c884330e2e1a327fbc25d0032005c00a8327063e24dc4e08fe1885a103a7eec019002e00543118a189f9f16fc00c8017002a18ac6efc5c91265345e4a18cc78e36197c68b490f85de0c6a12eccc713721e6c6e389d11fba25e462880150032005c487897f06623f8412e89e91dda3fdc1e08d511bbe166c7e74ff7802a006400b890f12fe0cc47f087951022377c402425d9fba25e45ce87e5002a006400b825d1eb71c8c0134cc78f36371c4e88fdd12f22e744bd8c2b0032005c00a8f5b12ea243c4bf833112d20ce44e48fe1063a0ec40708c5906a20d3c20c82bb0fbe1f7440889e9198e3f2622c87e8998f005400c8017121e25fc19c89c904ba009c7ee8979173a27d43718f5b12ea3f844d580291bd6331c7a34fc787622d4a506c7290fc9243e7f0836d002e006400a8fc704ba009c506890f12f22e747e489e919a23e144b84ff588020a82506c36d1fc2006400b80151eb625d41cf83a513823f1c5064fc99fea0db47e48fe09feb20447f0c019002e00547f08976827f043c09f4ff3861a0bf27f8c7b112f22e745ff89e89fdf25b44ec4fed883e063a7f5c23708da0e4a7f4c8370fa938f601c80371c793f9e08985f884bb006400b801504ba3f8440e89769fcb116c59c87e69fc70a7436d4fe18f3632d600c8017002a18f46e38986987f17041c2c5f1130d097612e839f0032))))) (q (q (q (ReplayFast.packedGroup 6 0x38041c94ff185820a82593c8a91022206c4ba897f12e62c9c49b8ba7974e1ea27f7cb9d17152c9e454881112e6206c4ba8f75004e110c58b87df06661bfc593871d12e13f7e00a88a9102225cc40d89751eea009c2218099073e0edc248897f0e3e24dc199840f0fbe1bfc4524fdd971624da7e5c19b09513dd640e84430e121f6a78ec3a5063e0fba6d0c3cb1b413c2e3d588c9919225e25f9c49117e52c9e00a8099114a2c9a731c10d0bf138f600a8049008e0c7418f832112fe24dc3d18dc09bb311c46e3c3bf07251f263e4839699331acc3e74c97901e2012639c1bb0245309e3f1800693d30be440249e184760be46e3477b894e128c3bd882093bb0e541cc846f024527660828c2693a3166428349cd8a0e14ba4e4c23b072926ce23d880493571e8c6394913902a1f1a1c2c6610cc620aa039c6230073166c36c40378e8e192c405402983521fa200cc80b0ed2201a00bc3c10245005601c80370052278400c801513ba1c246ec40158052278400c80730f42005400b825d90361f1a00bc02913c20f0c03940158052278403983c3002e00a44f083850d5a1f2435589cd0032244c4ec80730f4209741cc881b00e6041432f80151dae274427d85c11b3a36442fd40158382005409147c985ee08ea1c2c01900e600a44f087a104ba005c00a83c310360e541cb8c370f9208ec04e82eb095605340914019802e005400c8384806b19a438b40338f420f1c40a8c368053006400b80150066250c7318039006e00d44b480290f5627744bd8981169626ac28789c90cba19a434c869b13b226cc34786a71fb926ce4298019002e0054371870912ee063c20f86c3084a109c2c284b51365272600c8017002a00cc4a18e63006a25a43d58981169626ac287802913ba25ec4298039006e1a343458f750dc61c2435389d912ee273432f818f083e1a6434d86c3084a109c27a84f91367159478e49ab805227740398039006e1c644d5868d0d163dd43b989d90e5a32644f449ab8e3201cc3c8866913b21cb44f487cd902e325a014c019002e0054014871b1f9500a60398fef08e2006400b80150066250c731803512d21eac4c18c1f13022d2c6bf897b10a630ac7ef825d136627243e68f29064200a432e86690d321a6c47a89d9043e12dc1ca839d078204144af89ab1c7a25dc7198d5093571d6c361824b0ac2050405e8f0a80531f347f78019002e005401989431cc600d44b487ab13022d2c287807308e235fc4bd8fdf04ba00e401b868d0dc61d6c1808fed12ee244c4ec879d0cbe00a23e6cfef0032005c00a80331286398c01a89690f5626045a5850f00e611c44c18c1f1afe25ec4298fdf04ba24dc3e6875b06060c047f8879d0052197c7e540298b7e01cc12e89b3135600a400a86990d3623d410f8325072a0e741e0812303463e627f8c50f00e609744d58019002e00a400a865d0cd21a6434d89d9043e092c36286c3072a0e7416f84b507820414457882b12be036c0a047cd8032005c00a86e31c7a25dc40887cc9393006400b80150066250c731803512d21eac4c08b4b1afe25ec6158039006e3d1c3af86e31c7a1a344bb865d10221a6c3ed8245083210cc6e189c89fdf006400b80150066250c7318ff09fbf005c00a80190066250c73180730f463fc201ac07304ba00d401b83b706cd398e12e839f075e398a7e9c75b1bc331544b2403380e6006400b8015077e378401387a9130235fc5a580330d5e27346e78fcb92e2244c1c24de180e60efc6f04033807200cc01b868f0d1609fc371866905fe276438d875a9e3b214c4d989ab0052212c64888ab12160b7c364854110560c9478e4c9d8cd232727bac039006e3f7a71ec019002e005471e4f6b821e3d0a71ec6e51c7a19a44b84f639f3217da7a7c4190821377e14e84169b8f0bc436d4da59a2236926b6c29d08fa105a3fbc2011ee91d9e17a841680e71fdc00a801700321d9c4bb843300e620b44f049c584523d8a4e0c2290bbb13ec71c4075903e1ac43e740738fee097401a803700e62704216836880e7271403989e90032005c00a80750bba250a68bc73316d117761d287ab12f22e744c08b4b0072006400b8015006e08a466289710cd21a3437b8bff004d01d600c8017002a177403a4829884a20a267ac45d02160df265dccfb0bf530fe58d8ca4937b34e46624075938a1fdc00c8017002a25dc03a895f002a005c00c83a507c21eac4bc8c51137a261c61f8cf898db174c2f84c3f8b7e371a4dec3a50f5625ec615831f136600a40708b5306a20aec31f863b136b10ac41988e480eb27141d287ab002e0f5c3fb8433138a0e9418f825d00ea00d40198979163626d40ae89bd09260c34250840f171e0a8a61acb511e8526f600b87f70866271412e8033006e09d410f837b089e103c17882409373207463649b592f22c6c3fb8433138a0e9418f825d002a04141be844f082206ec09447f7938a01cc4e487670fee006400b801512ea25dc00b8015003232ec4b483a51e3e27a23fbc015002e00643b3897700e627a44e2881b197625a43fb83a313691fde03989e9002a005c00c876712ee206c4dc87f70c0e18144e689d10fb217047e949b59392115419389b48fef00d4019801509170f6c0b2816103aa04a2214c367090e0da2039c015002e006403983858ece25da0c3cda706fd) (q (ReplayFast.packedGroup 6 0x254038866b0cd218d42ae90408c1f00d42ee8a510f2e024c048809500e219a4335866d0aba24bc3118ec90c1e28a431a8a4101de17c48318069194d418e05980b1015e024c1cf815d023628d412083a9074a28b46d08a308c1f19ac336892f0bba29443cc80b3015e04ac831839f07620ecc5188a2d043209fc1b386af01ea183a831c091012602543cb803500e219a4335855d0c463b242e485dd14a219b4497806f054629243cc87ad0c6a25ec4c08a4112da2d2c65385f1019203d4608831f064228d451c8465082d329e3348a490cba13a451e84fb1b9e1a645268719194d4186111882a806b00d469d505d8f321e441df83969b1b19a46c64ca7816a02cc33a86790f0100d665387d1006a417451e80b5015e19ac35386791cea14ba01ac06f00e200d282ec81720ba329a82fc5c91911417605a80b30ce61e1438c85dd14a2416e3d49059930225e45a58c511c1141560778610994f41546538a4d0bba29443d4897918a226045a580b50166382438c9058a0ab329c52690550d4e28f282cc8170f053e4e2ee8c5514a1329e04a80710cd219ac336855d125e02dc3348a490f2e024404a8651194e3e4a82ac0b501661e043fa8786994f1774528865d13da02944d8871b0dca1ea44bd897917a2214c70184b90d8a13f414488248bbb1e5c05a80af012a19ac2ee8a3d17461aac52085070a5e19e482a8d3b194e415e31e8a54a0ab19a42ee8a3d0cd602543cb8ba3148201c42ae80930122188c829c62d1d9135de6828a548bbb35dc52c85dd149a19a45248d750f22414452a880d0fb220143ee8673090e1f1a828cde712ca34346e74d778bba29342d5866914921c6c3f289a11afe379c3ac8a550dc6341640d87d88bbb19a43528a490cba02d405984fb0bba1e144098a590e5a34143f245dd8cd21a948288d7714aa024c04a87530eca1772828c0b50166024c04a87810f0e204c3a9504f98a239026b0c5c11ac141363f48a58a09710641aa5049969626845ff4f93947236e60c0862899d3206c52a4c8d816602c464645dd8f22197405980b11a8a28d482485dd14620f3c6168ce9095a12ac3e38a2d085a113c3588a39147a0c9c6dc8a290c0a29042e08f929b730c9c1d3837b119e2d2c64a4ccd895611ac22645dd9a8a28d48248791199a17045208db91d7e28f42ee8a28a09302cc057821f045228b41ec86b304f933366a28a35063e1e4432e80b301623334255880507b61cf45148a4912da249467c4ccd9a8a28d418f83450fa202cc058806f00da113c235844d095a23d44658ccc81a30344067879ca08f02c405780912089363e1918d8e9247116c4914d8b816202bc2e085e501b203846c5504582ca058c063812899fb02d405787a9130225e45a58b9d18a2356c51e8cfd148217042fb84ef0a661a9c5ff8a4c9ab731445ce89ed016a02cc05289b109f6321c2fe8e030f1217342e587190e461cb439b87e90d3e293452481af0dee3c6c6ad878099fb2e5c35384e9149a33f43918e02a08716b432d50418c463b2281fc0fb0bd912f629984bd0a6940f62678cfc913b023c44e82309c0f02cc0588e06a0771c0427086d90b32133281cc465206e065c5885037876e0d9281ac3190efd40ce3d086b3078e1f1a502c78d140940c654e8abd1b522ad23e4c7c9073140be14f86dea04f0d9c1b1819f204d40b61998363205710d421b807ea0530cd4336836706c61a24345819f0af2409e168807ea04b0cfc1a0897ea04711f414e874910161e4436d501fa03e188c312855702fe403c810c29d081e0bec36d501fa03e0a74810861f0aae10440e2900ea0431b64314859b02fe403a80fc4150c3e1b7a7eacb6d18a2380c2fb85fd0e6e1e242e585cd1fa9380e5b68c511c05407621881790341223e44789a2a03719b434645d18bb617644bf45cf8b9e174280cc195030905ae30c81ad031605aa80bc7dd0fb210f460150158e0e112c3ee50138be21a141b45011903e404425381d300fd404640f83170949403e51a801d0036007c4bf495b8cd619b44bf46f380d6256c3794fcd8ba63f3463f500d9452007400f801b12bd27763cd879313b93e6e29a8f9b0a61401e0cf80fe96cb16fc2fb4015802a2d927cbc0151f2d3a7e00a8e9e922f005448b4fc3802a3f0a77bc0151ded0e6e00a839a9ea700547a94b59802a2d62746c0151d193a1e00a8e869d4300547504099802a026272ec0151cb93a1600a8e84812f005404b4047802a011a508c0151421026e00a809a80930054024404b802a012a611c0151845382e00a8e0a917f005445f4de5802a3792601c0151805316e00a8c5a978300545e0470f802a1c3a5b0c01516c101fe00a807e966700545994707802a1c1a5a3cb4713013f7e38d8ef09cfb00543cd8e7d12ea2e8c4b78fdf0dfe25c43848027125e245c2d590070be2133c6cec65f09f6328c6ce5007833e20b273ec01501363f7c37f87130aba24bc48b879b200e403427485f1032e18a473e500d92de3f7c38480270dfe402e4b890098f5226045a58dcea00f00547ef871301361bfc2ae89710f36188c49985c9063a1ea4802c96d12f5400e07c8610a003180c07f4ffb8c06057a7efc7d91fbe1f7a7fcc5710ab53fd61618ff49fbf0054221848d093210cc5084e018332060a593c0150092011c454881b102225d44b98fdf164e) (ReplayFast.packedGroup 6 0x366c77e824107b209f277ec0b3015e08340f9827899e71ab42ea85d7125e0f6484c4cab991e294412d8efd193e00d403680ff19e6175c0658caa9dfb1ab48454cf394b20254049809104b6323c5288c9f182201b407f80230a8a33ca6a7c02114b20254049809104b6323c5288c9f18221ab405980af04fa090469d8397089e1fa44ce864997a2438c3248a38993f1ab405980af193d33ce51480d9191e29446ae8a3d006a01b41a280ff1f7e175c3ce87a1146a0c7c1d18efd09f6424450a8a39089e3d3a647c093012201b404a90751822323c5148c8b12f625e45e88b9d19e603fc7df80cb0faa438c20c8a390822113c235904c99e7323c04a8093012218c476485d30be213a43d386110bd9323e12d83d7191e096c679820d125e03bc83181fd012a024c0489075182202c4057815d02361eb451a897b12f230ac58d8d4e99e70254049809120ea3044647825b13da02cc05780a519e60364077892f07ae09fc13a86a90d5e087c11a8a4d147a28d42d5831f074a3d1c3d6897b12f230ac58d834f06fe0dec20f8f4c99e7096c1eb825b016602c4057816504fe180c3548a3d21461ea452684fb130216ac6258cf30a19439e07d90e587a20d9a83ac25b0432323c65987a912f62f443ea841921b1323e2ea84e30f4e096c01a85eb0be2323c10c80fb0d161abc3084c8f89c617542f880d90bd6008c12d8093012201b404a8c1101fe180c0ad8a3d0a0a13ec3d4897b13022f446158b4b191e1aa45268dcf149227bc3188ec8991f096c01a80b3015e1a2c13e81fd043e1a7c3c587d521c60d4420c8c8f147115162a28a351dfa28e41a090749dfb438c22a8efc993f086464f50e3883e1f5286ec21921b30f2c1b1508b8c0a0f7484146498126024404a863121163b2212dca2d13da02944d8825b14a2192451a822907521eac4bd898112f22f445ee8b4b1636437434f87d50f16198c86c864121bf190c7de884aa1bb192451a83a90f5625e46288b1b045242ba86cc2bb056e0952857c4ef016a02bc50284fb147a13a429686031c4333e451446499276428c324493b806a1e8c52c87a9130225e45a58b9d1ab61f9451e87230e5a13a4526893b1491192601a879d0126024404a8339066228e460883af1fd9096e516864904b5228e5028cf88c93357451e90d91452013c27d88a3149a16ac71086489147357451e84fb21b228a405a80b30126024404a86a51146207c75e87c70f0a28d41cf83cf0e3208a40878c110d420c7c81ec187129d228e35280b50166024c04a879f0f6a437212dca2d04b6228c52686a5103e1f3a451cd5d147a4364514804f0b5619246d58f3b207a1452324c5ab127a2594664875906020c0c4f680a51362192212dca2d21b228a46ae8a3d13da02940498091136202541cf90df0d4a29342d583cf0786304451a825b127a2594664875906020c0c324c7250c91096e114831f0b56013c4518d111b56096c12c837f1e76145418081ff096213e485750dfa1be43863cf88150f89437e86f8a4d14b21c8c6ae8d351479437e05a80b3012602546de881f21bb1e1c3c286f70ea5436630290d9149a436e3528a44a107420c3e54a45903e291286ccd5d147a435c69b8a58a1af1e7c40a8ebea1ab11c41ca50d3820a3ac2868c4390fbd433e2358e06a19b180c2f650cb853e1b6a666c0b3016201bc0368ccd0959432611a8394a18f25e46288f42a18b1ea467d8eb0a18713ec5b250a38126024404a863d0c62428c52050c1885a323285fcb69217b13fc74c50bb8e7a205c85cc46b100942de283852ca16b110c859c8110fb942c618f837ea0a7414c5205097a12e31fa857c9ed014a26c40858107161142b62388b5aa15710cc3ef4ce78b5a339a6a7c31f016602c40578f1d06a2106406c84a31a9e0572854c31f12a5429e75f8c2d01fd429601180fea147174c76450a186623b8a84fc99f18ca3d0a84ec7b70bd5426e2ed85d9125d426605980af04fe07a413e5097812201b484b8021053e060a84bc09300de24bc0c082a0a12b1be43ec5093848209d2848cb3f1a0e3a62847c6e31691366e01a85e709c6366a846c31f069d422e0c08c7ea113025403885d30bae17542ad8b5f125d421e150906ca10b1b8c71750838f42411a840c0b1015e01b40b28163018e040a75cc3971d720e4a83fc1f1082d41f62ec879ca0f71bc43ea82b70eb52fe66288b9d17f12d0e2ed8b42a0f3084c1b450778e721f9a612c4cf184941d619f892ea0e715643115071949a3c2c524472b8e562c1a837c4c10f3941b63a886daa0d70a04834c65f0d89419e3918c4098270d9c0638de496a70ec45a980e11825419605b892e9fff04142fc4f93990629626c6c0ed02b935d63ec848d0fbd329e1ce8267072d091605a80af09d214ba01acf93133e00d452a82450ce61f646c688110bbb329c52642459f26267c4b285dd14a219b4049806f0cd20a8c524803514aa1e643c8865d016602bc048809520ca29346ba871b17fe296468588111ffe1eac3ec87dd100a22a451c897b13021b8c33d8419090e30446158b4b0eb6370c13f869b048a28b2832c0b50166024c04a87090f021e1c40787529b1b00d452a8cd914b236343f25041893209d2653cbff14b1183e0c08414806b183c01a8a410f2e17ac2ee8a510f5226045a58ca6806b00d43cb80930122))) (q (q (ReplayFast.packedGroup 6 0x2c6c3578a2d006a024c27490b514aa096c371868d042608ec5c88a35066224ec61fc3b721a92e4611490af0d4117760148a3d0d4e17725c0ca51005228f46668a5919fa33c427484dd148230fc3068cb30b8224bc1e687ad04262e045c84cf1806a1a1c7a682e520e1333685a8c859766295261fca51148202c40578cfd0f5a18344bc83cd01da31447ae4bc988aa3a9a5d9c25b0dc600a451e80350d0e18f42748a40972300d43458bc906cd2e3e01082131bc928c620c8f1c8e57143438ace0311fd019e19f879c80531c543958029016a02cc03386a51b75019e0148a4d00ce29246bb856b8dca096a033c0670e2a15ac038850909da02540498751006a025436d899b1a76425a2b5c56b14611cae3718f4d05ca293452485ab0e5528c603387150052024c04a8a31103e206c5268a5504b61b945c88a4894631c540148067012602545188b8f17231d445804b8f805228c452685ab00ce133c2c0871514b2293447f8b9d176528c605a80b31acd1c560148067006a1e7c38a8023004a130425f879d102a3514037807114622e3c7a682e50e2e42d46558342971f205401a80b501662e9436f8a551492096c3728d67149928c6049806f05423fd4646471580521e7c40a8e57145a351451a80670a1201b403884ed21ae28a438a8a310f3634245c7867f174a33343e185ed0196429a5c7c0350d123d341728a4d149216ac114865f1f4128c603380710a1213b401488150f3e00d451887c5168f179c3ce4a318052351451a80950126024403380710a1213b438a8c11063e1e7c40a8e57145a435c51483a7099e1a9452685ab04523cec61f88fe8e2b20543cf83cf185a32cc3e385e90d060d9a014c067099e29440148b37149900a60148a3100ce2e3c2718cb3168e295412d86e314a21c5401a89ed016a02cc052809300de26c440b87830f0e430438c8d3d0e7a1a0c35482a5149228b437586ed0f5226045a586430d323bf42878c9109ea087c41281fb20c92e3e5a38cf114a92d1e38a8b9114a11c5652c8a51209a1ea2014ca51068a00a452a8b9114b22d1c38a8a4d190a1ea238aca55016a02cc0498095103a1e0c3c386a90e2a1d4c51c8433171d321652a8b9114b21c8c52a8b9119d629625d9ccd114912d1e3718f4d05ca293452485ab0f521c745a34b919a162e947a68b91149a0b946c94b918dc63d3452685ab1e8d00a652880b50166096c37180291722293440b8c8517661e0a5c8c067099e2cde2d587a91302266662585808053294412d8a590f52305c4cc8a4d0b561bbc3788028933329444cc8a5114b228b41d79062933329643d48979173a096c37180b501661aa468f878092bb37843ac472b949a296438e899919a1019e03380350d0e15ae3718f4d05ca2934524826d8b561c6c6998dce80cf00d40338a510d4a1ab45268a2d09f609b452c879f0ad6257434682130e5617dc2df85c1148217c44d2c3590f391cae1368a590f3e13ec2d58093012201bc04a892918a2312c5a585151b9e1cac0278a49054228a41998c0d1a9a426c829495d80de01c41728b710e2d15ae0338a510d4a29343568a2d04da29643cf84fb0b5600d4049806f012a01c42b5868d0dc60b9452487170e9e1c6c32f8dcf101a25344a78d0d100a2e446d38965089e11c46af85150eba28d43c6824b04a20dea2b5c6a5149a1ab4516826d14b21e7c27d8d090ad62cdc27d86a5149a1ab4516826d14b21e7c684856b0d0226a441d872b89f616ac47f851512c200d46e78a490db61c644d2875e8ad700d46a4426d89f616ac4f680a513621c8c701893912c223fc7b7865b0ebe1d6428a850d06020c0c2b5804f04962cb43508f61169606a44d087ea80cf00d40338a4d04da2c545b68dcf14921a34172c6e30dfe1caa136c0670f4e142435c821904c609b43d4898112f22d2c172895d1ab629624aec0950126024460883a5146a02cc058806f00da342c324c4710e761922172c067149a025404980910f4e142435c821918221ea44bd8c2b20122924136826303fa418c52c82e5146a1cec51c8b731906295239dc7a3067211ec1ca42e5812a024c0488c110f5225ec61580b301623c7420c8f8514aa2dcc51c846b0945019e27d80350eaa1aa47a68a2d00ce28d41d490630d1a07f43d8822913da26c44c0897917ba2d2c58d8c510d3e1a843c4878b0cbe198c63382e50e763ef44ae40679e9a1aa427d8509006a3d3c8318a5900ce1a34684907519b2295283ac7a3006a428c3ce40678a1213ec3548f4d1e9e418c52c806718a21e8c01a8c870b7e355a831c7b1209b26044bc8b4b1ab53d3e51687a7006a024c1cf83af14620cc4346821304763d3c3d18a5919fa24ec3044f4f872a0e642278471020a29642fe8b750fd13d3637187090e553bf638c8d3d0d35366e1988de5182600843e4472b84b62952014c99f141a24f44f680a51362190c32d87e5165a00a43954d4f83d21a2a679c719006a1a344d486db1b2532ae40884331919327e35283f084b7096c6784a15883e2852647c0e107460d3a324c44d0945151627185f084b7323c5288d5d147a096c04a80930122327c60886ad016602bc65584fb19e617c42718d9b14b234ec1ec854504fa426449782410f42353c08285fd0c9224926cdcc8f14a232ac12d8cf30be217b404986ad006a02cc057879f0f3a) (ReplayFast.packedGroup 6 0x181c841406f805228f401a8a511aba290482b8095012602441af8c11006a294403783c3146a0c7c1ed8a29005228f46ae8a4100e210646774071806a20b4528406f805228f401a8a510d5602cc058806d14aa206c6678433095901b6014893b147900d604a809301220d7c6088029147a00d4037807100da28b435780a5148213a45cb82450c06069434584ef14523d3417281fd0762293452487170f5225ec4bc8c2b173a31446688b6514b217c440880d920961f72052c029147a01b451686af0c7a295405a8a4d014a342c67840a5805228f40368a2d0d5e18f452a80b5012a024c048835f182200d405980b1015e02944d8863b0c7e079451a831f0f5a25ec4bc8bb118562e7458d812103fa09fc13c86890d160f5c10f82e5099e28a41bd8b53089e106415d84a9109e20444738a591ce210aa090c095012602441af8c11146a0c7c0148a3d0d5e02d452685df01620d441a68d1b01b2106451487dd1f0a0f5c8408811149221dc52c871d02421f9a0f2c63d14aa02440498095005228f435780b5149a0d7c60880b3015e0efc641827f04fa1ec452c81fd043e25ec4c0872318562d2c662869b14923c9c071c4191f0901b603680e3190906960148a3d006a313a071c06d012a024c048835f18220ebc1218029147a00d405a8a4d034a28e40f2881101c613a434587dd03fa1ec420c897b1856370a071c095012602441af8c11075e090c0f28ba505ca29244088a410f6225ec3ee8419012a024c048835f182230ac190834f01ba038c4f680a51362170431d88f50cca3dda0f2c35f0f4e079205ac0b501663d3440e8786834b32ac3aa8a5900da090c1af8035012602543a8825b14920b940d2425b812a024c048835f18220ebc785406d812a024c048835f18220ebc1218029147a1a9c3d58979173a01b452c8751005228f43538a4d06be00d46688cfd1492148c1728a0080db01b40148a3d012a024c048835f18220ebc3d5897918a22c6c4bd8c2b04861e9c4f680b3016202bc05289b10ad628d41ef8229063e0dfc1bd8105089e06bc12d8a55102232ac2548a390832114478e834f03fe036405c8ffb148217047b1425b805228f43538a4d012a024c048835f18220ebc3d58979163601b42b58a35063e08a41bf837b035e26045a5897b185627b405289b104b61bc423086ef1ba2143c86f8fce8ad700a451e86a7149a0254049809106be30441d787ab12f630ac12180a5136211c43d183c11452192452a825b0ad61bc432184610dde292451c884b06722dc424c840f053e08ec1ce8d9502452dc604a809301220d7c60883af0f5626045a5897b185627b44d88c8d100a106438c8ec50a1e20ac497c66109fa1a62324c7a308e200a451e86a70126025440887d9100a0b943a74461812a024c048835f18220c840148a3d083e18f41a790a31482036406fc4e90be101b6121835f016602c4049806f00da24bc11d846101be28d4641864881bf11840148a3d0d4e293404a809301220d7c60883af0f5625e458d897b185627b405980b1015e0294037806d136208a418f837f06f6041422781af094612ac20c8811069e0d3452a844d01b202e410081ff04b60f840ae86ef1ba228a47e780df0cc22c82230c029147a1a9c5268095012602441af8c11075e1eac4bc8b9d04861e9c52c81e50e4628e463e80b30162128c23084aa925f00a451e86a7149a0254049809106be30441d787ab12f2314458d8b9d13022d2c1218021004a24bc5b88a4109d2048c5c08b91146a2ecc524856b19a23e4c52a4bb3867600a451e86a7006a024c04a82e50d1a07ac0f483990f4641b25c0c029147a13a43538a4d06be1c6c52482e519e52dc604a809301220d7c60883af0f5625ec5d885df012a024c048835f18221e9c0148a3d016a02bc283860d024634946c5492f804a00841af80b1015e01b44978a4102063d72497c029147a02d4057809509d2180c85b435f96e229441af8b81145a0ecc514839f125e084c65f8bb3148234242e08105163217e2497cccd16e229441af8b81145a0ea451a8331073e00a451e8093125e1374659823b1a66296423887a3072934ce5b88a51005228f43538d2d149934260148a3d0d4e29345b88a5106be2e0451683a9146a1624678cd2d14b132ce01a8cb30d0d33365b88a5106be2e0451683b314520ea451a839f016202bc08d8d8c99672dc4528835f00de01c47a682e5149a292438b8d0b0f52232452c4bb396e229441af8b81145a0ea451a8331073e00d4037807106c61a242218f4d05ca1c5a5c0c35f073e00a451e80b3015e0864357827e96e300a45b88a3c86bf00a451e835f16e32dc452a893b8d562eca2eec32706fd0d7e5c08a51005228f43538a4d0f6225e45ce85dd006a024c037893b0e321c6c52482e50db632cc274868d04260a842358e0721120d7c2f84cb392761c645c08a51005228f43538a4d0f6225e45ce85dd0e36292401a82e50db6314452085c1196628d466683cd1c4133360148a3d006a024c03790cf054207dc1098b8f0d1a148c823493b970229440148a3d0f6226045a58979173a177458d86af145a27b405289b10a1e24ec5208cb3146a08a47e786a10f163ef427f837f06f606bc0878857145211441e690cf147132ce1db8c8320ad24ee5c08a51005228f43d88981169625e45ce85dd18a2)) (q (ReplayFast.packedGroup 6 0x2b9a89ac44f22621fa44cf89a118ca35fc2fc8465221a043c73dce7b14d144ce27d8ac4a2632b2c5778fdf15d144be19f86290f3a102c896c7a1225708fc0fd512988ca378c5c483db02060582893c1fb047e0e343ce512595ea3e6457351138d06444c7e684e909d6102c1ff817900fe0b4c18986b8a22711ac22791130b2609148559122a22711ac2279113223a1464290911f0aae448e8918aed15ea2bc46908ae6a247093c3d48979173a1fa435f51218c7a2b4288fc2450ac6167288ec46b004a13b48838571048a158a88dc31305a5446611a81faa22f1e943ce511586c60da41e88100a227444c2a48eeaa227189c1ff87dea2232bb45788ac9221f4024573510d953e2a9c6f38aa4a2170c7c58f5109863e331a883c02509da15c42ba85030b3944161cf83a50732403a5fdc44f17f5440e585837aa20301fc2a88d8aa1ff0ccc36d86fb117e323669d8c8ca1fb07040dd8416a1f706ec0668128a1f301ec03e844ca0e7176483950f784320f2c1b550f5844e1cc434d5081803a420251cc65f147143ce186846d0955228e49288cb114543c62e98fcd12fa18a265bccb70be143be03f9015202d43b604e809f0e9d43ae1978840a1d31e641b34c259afe312c3ac8c250a19437e4bd898117a235fc32188291eb143560df8339082e052c16182a291c3107c87188e107e9433e19d8096a1830f041c94c978e8a325a85bc41f129142be0ec84aaa14f016c13a50a38902120c00f509b846e0e4a84cc5f1029217aa84bc30d04e9422e08e8392a113119420850838a6e1332840c01b003e25ca83ac313054941c6237809106620edc2368a4d07314196449884aa0c7156469248438882076202ac84300a9415e3a3880a98430ecc02787b11842050244cc3b3009e2262829c2c7063541361098366a097086c705868ca08f11ec405503b866e0cd44b9502f8b823722816c2eb0635345e39a8d16a0570f045f8502988ea2012778c72d1de132ee2e08cbb0f51409e6ed88050e86293280bc0f706c94056220843f00fd3fee7fd8624a023174c63f8ffb8c4605e47fac55100fd3fc63cb86e1135a02c24c6c43b13193fae35b8601078e1f2a7e1c9dd046a01226dec6010d6236f27d1c2c305493e86106868a9f331cb441c8cc49f2f206c77a4f958dc6332a7c9c2130d193d8e4cf899d10a6220c506c3e90d8918de4bd897917a22e745fd8a0d106218da7b0c0590a593d7641b894885370a6c00e4f4d8ca2202a745c2350d7111267a6844908963a2a7a6cf4d1ea7245c3ef4f4f88ce00727a6c79b01fa0da278dc74f10153bf62188efb885e01fa77bc31f12d93bae3ef8edd887a10ec03f4ea18a722cba745c79700fe245c7454e69813e39a26fdc80f1bf53a7e23283949d1b0a4c2074e87900a201c17a859b00353a161cf83671d513a0e39f874100353886710866f0ce2250a710c6d90dbe0bd439f8d32805300a48084e0b8052409a703c029205937ee01490169ba700a48144015805200526e5c0291f2d245e01489169b7700a47e14db180523bda1cdc029073536560148dfa96b300a45ac4d9380523a326c8c0291d0d36360148ea09b1700a4742401d8052007200dc0290035007e014801e984700a46114d778052382a45fc029117d35a60148dca980700a46014c5b8052316a388c0290e212f060148bc08e1f00a43874b6780522d9a5b0c02916c10166014805880b700a402d407f805201fa599c02916651c1e01487069acf03ec0ce8fb90f3617b26aec66b0cda25d26adc029003e3e526acc0290c9619346e94d4d900a1d341ce4d4980520864795868b0af2409a6a2cb6d163632e43c5837e9a7b1e4c7bc4d3b805240aa699c029003e3e8a0a5c1c50295349636f86d905ea0a82685c029003a006c00f89369a131e443fe86d899fb00a439e8e850dba20143388cf385e60a82678c029202a1f62677c3d912cd33a63cf8db099330f6440f8c9899ab13ec6e78d910bf9333e0128555054533360b98624997f08347444cb386820cfc4b44cab8046048a528c1bb14a132360bc8414905b1ad44164c8587562a222d1c5a30eb1320e393875a98e70b7c4558c9098771d0c4014c278b163bea5d9c99d161d2e5e22a832707052e460038a8a97030a0436247ed88aa23d44ce87ec96e30b342074b6595362d4e3968a9294b30f0c1ca4a5595160c9c5444a51819a060a526c02900363a7a524c299081d29063118a3d8b1615bc2dc4a3990b634aa51ac23707291e3e2e08dc90f1e13fc27e8da71ad128b60e1874c945312044d849ed8e8e200a4d8c749100924ee17d874e920f00a400e801f003625da473c05704fd20b602b827c8e9b0be4038c02900e11d2e1a285468c93090c6134009868a0022230c66f08c115ae014819700fd158e3a580a10e99151e121800689a7010c7cc40098fc60022259c0411e3511862a3903a86bf02a46ac42e58b363a0a12dc65f19a90916338902e83cb0efc7f541a58966134a090c3390ac503a63cf8906816b0acc07440b38cd63baa058c2f11db902be0fb8ff4814b07ac7f840958a62163429a4093819a31ca048c029187501c600e8f5280df3d0c56a406d8f4200d61e4800a80530254049809106be30440148a3d006a2944355806f00e228a41d18a35069633a401a806d14a101c6037839f005228f401a8a510d56) (ReplayFast.packedGroup 6 0x2af28ccc79d0c4a188c069919792fa12fc04d5195890a464e0508656a3230cc41b3518f95ce2aac54c8a6f0e5a36966d290a8a31b2ab41d28a9aa317386487845218a4215d42db51898036009a6ccc7a11b31461e1148b28a30b1ecc3ce5183866231c28c0c64b0c4645fe2ec85db013545de27d902ea2c338043ef4e19819238627a7c3271b6f17046634519849e2bc21b7c5d90bb602620dbc51906de06dc8b98f4e8a330dbc0db9173003a0bb417982fb0ba619b434184e909d61b6c8b0897d21e2188c28c8167033206543ef91770f7a36da8becac915ce2bb45378cd5155545ee5408ac5154e2704535517781220074179866d03f60bec19a831d0db645dc32b4cd5821e33528bcc7a912f625e446d8b9d0fd22af44538a9aa2ef0bb417d844f0ff216dc3c19111a22245568aa8ab715d62a543d4850b114d45ce0e281bd18fd45862e9802122c243c20dbc36f004a06dc336868322ce45cc00e817f038a189c4be8551053e13b436d86a70ea145ce19f82f722e30a640fd516788fa11fc00e51659a1e36a20dbc67506de459426786830d5e139c35586a722ce25f48b6801d038a45b400e81bd036e113c31285bf0f3645c43a886db052a01fc2379145223a1fa44cf891f182e45cc8bac0071d562ae28b9d01506c606841cf80d90f6217945695171a2da11d400e516f95722ac47e38a60a2db0bec17986daa2cf113c28c9167038a007404882f303f60c7419a833b08e645ae8b487e9133e305c7558a830c922ae28b4ca8715e62a6c1d78a8715e62c7c55651678c4e05cc00e809105e607ec3cd8622a2cb0094276866d0d0601ec2b885198a32458e0e281bd0c4d1466010801d0122060c17986290f3607ea1c6c483090200721b7c36f0a320e34291809f0ba600847e691618bda38660cb8182871b027c1b780a11c32121419d85190ba60084336868309d6450c8b085930b361b648af8fcd071a060c03c82a4a2bf1a94356915ea2c3174c48185d3013e0284242866d067600847e6879d03061e8403c82a50719457e0038aaf157a2ad489d8ab6a2bb2a6c54a904922a5456e0038abaa0eb0cec35c8e8b077e07ec83a8274a2b32e747904c95992a2b2a70cc5190ba60dbc050809f0042192c58986231f9a16540b3818300f2065c0cc8195054a1f7c70c91578a4617b28a3c321114d38662e984cf0cda1a0c2f68e19228e1e7c3de8802a28f113c35c9147063a1e5419a81f3100612542488275009a45448aa8ac915ce36762d58d9ca2ab45543d48ac720a22b924a2c9451bcd45564bd898111b62d2c8a988a7155e373c55a51539526373c546515195d62b14624c4fb1891451e3ce81fb0fe6099c13284ac9c3319b435486c70f2a205c40146c78f3a07ec3d1823e8a330dbc050809f004a113c267866d0d06146429b85490aae16542c98bbd09da148c29386af0d4e1b1c8a34ba58dca3862363cba50d8d453e0b081630336040a8a6c65f0d351b1e238823f22921b1c18e8cb50f12452c2e08acf15a629ec550871b1f9d452e2e08ad0996b093c3d4897b11ea18f471346c7804207ec14082a500f20b0c0c18625196a124424b904506c61b1a8a4caf115da2b9c5428aab227b1c6c893c65f1f9d1b1e12787a912f62ec44298fdf0c7a2b3c32f86e50d8d3f7e5688a95193629aa28cc6830cda0dbc050809f004a00842679127090a0cec28c8bbd078601ec03e81830c4e166c36c82a503f6087c68286ab0d5a1a9489b913d06c6001c5578ab5227e3f7a89ec3fd089e43e482680d90d7e1fa44cf891f17c244e67cc8ace8a330dbc04f80a1224e1214341866d089e44e428c859b0db244f42739147a24645165e087dea28740548a0c3b706c544fe2e08ab0a27b0cec01284ed1d1644f228cc33b0d06028404f80250042133c313818300f601e40cb8199032a13b41b485190a421abc2ce831b0e321f7c410911d095a0e7c1e0913f15e22eac576513fa2421f9c5d5899f15a62a5c536891f193544f60fd807d054944e604f836f0142449c242833b0d0619b40128021089e1a9c38784ed00f601f40c186270c52166c2df9101223a0a943f481fb133e087c89c51278d0619b41b780a1013e0094010864b220e188c0c1879b00f601e427685190a421abc2ce8747054a07ec238823ea20f192c313436f81420cfc1b791071f9a174c205866d0d061aa4893513589f6096a898c491091e1e0a897c3cd1f71441e1b786a506de009433686a709da15c412291070e1e0cfc22784650f4a1e742df911d225a2b247788ae6a25b1fa44cf8c170f52093a88ec6bf15e9441e353864b0e86441a1c6c79d03f60e343d2511386d23b6c080436f867e0284889836f1f9a174c205866d0d061ab4896879c8fd708a47cc43fd959244f4576436fa22611ac19f80a1004a113c267866d0d561a0c35684ed223a01ec2b88245225e16fc3c9836f0fbe0ff40fd821f1fa244c439187eb133e343466291298d4213ec561436f8d561ab402e8021226a44a43e18fd106de2b2489ecaf515ce44ee8248dce86df1aac3d3833f0afa113c89d86bf0fd2267c4d08dab18ca34346bf89850bf217dc082836f0732443408a811309f613f45858cc515853f465778ae322661cb47e8513b8d56113c10f86bf0fd2267c89ccc650bee13ec7cc8ac2a26f2bbc7cc8ae2a26b44d45648aed1fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x461a8e1c81118b546fe1dd91909c6b07ec18e8cb52296170471a51b78b36007a466c295003a19c446651ad81ae025a8b9d01506c93cc680a9036900302842424407813e06f44be862a870f206c5cf41b7836e0e1c79886750d0645b48d684e322e6101c4008d750136195a400c40722da2d0c8088c7f01360a5c1ff86db05a61db43a844078ba646dc40087ff0db6101c3ce51b78ba6404463f829708121b6c3fe8c0ca35b0e1c33a916d1e6206dc22791c3235a07146ba91b70d5613748b551b7a35a071479883870cea45b48e181b7089e44448db859b003e46fc8e051ada3860e1c33a916d0d063cc40db844f20e62d0c8d69179013625cc2a89111177a1a9c6ad9067004d471e69d8368a38b343460751c388d63cc28dbc6d90dba1e5c2058628a35b188c313879708161b7a798d1ad09d645148d684e3036e13a48b983870cea45b4267868309d63cc4172801b1a16113c4bb91b7090a25cc00a8c1123821ab400451c1803645aa8dbd1ad22e60e1c33a916d036e133c34184e309d213ac79882e51a16006c4b7803b125623c42e9844f0ff220043ff86db0f3a148414082a109f60c7415582bf0f06009c2d5850d120223fc62588db18a2380c49f83fb0bfa1c9439386411ede06ae0d58b2e9e63174c8b6844f18fe188c8d281670306155c49b8079033233cc3ef86db12ee1c648db848512e600546088f31228d46fe3528750a36f1c648d2896f0e7a009c395c4fb0b561caa8d6c3870cea45b40db91ad038a0b9400f848709ce46dc8a28906a36f07148d7c01b003e467a8d6c3870cea45b40db9073090e139c8bc91a5228a46828d2c5db1206006a8bcc1bd012e176c3124487a222121c2764de3a0e6467a243c07d1a490e1e1c390ab036e0e1c33a844f090e138c2e990f11dee0604204879d0ffe45ac35286ad0f42458a243c1b70d060e1c33a844f090e1a9435686ab00ba44445f0846b08ca2e248b185d91dee18a46f18409166a0ff43ce87b90f6e058431e91a4a2c725fc4b98971004e250c8acd1871b73343c7904487836e1a0c1c38db922c6113c243846522b235d48cb916b0bb21384314840b07fe05e4204911300fe0b4c189851922f244728b5c975187a25ca8accb431dee17644ba897312e21ea48ac89789def2d0c8cb86229b73028417982ed06de25f45f0862901320ffc0bc84e1236135d600d859317c3176c6dc4487a2c611f48db847b08fa458c2678b43232e46043118627201e007c6ad85bf0f360ffc4c389710f5225ec48e80d906d23bdc60843879aea458c34181b7090e0e1c27184e909d62f848b584850132349c8af516b802a457a85bcab915ca2bc457590b7152d3b56579918d0f552f861c3848717c213a422791ab187a36de5748acb20122bba5f0c38709d6138c24391630d0606dc22786a917c2121404c916b1a4f405419b8d2697c3121c354838709d613a4341844f002a466c3f4899f182e113c3d491aa802b0cc41db801506c50e1e2438683036e0e1c76a86a50d5a1aac5f091ad1b6d2f868b18485014225f41b7844f099e0f3c818901509c2026419b842901b203b48d291af0fd2267c48f8be0a3772b9c5558da9150946e631e8acf12922b426dbcabd15d22b5c5778a8715362ab41908db6a35b3d3c6eb800923332ad489f8a9d14ee331c55b4f4f952a2a2c5448a93151e3d3c53948e18642238276ac487070e1e9476a47f3957a1fcc57a51958c7a2bc28bccead0fd145ae8b580071bae2a2a76ac1b7090e0e1c76a91632329448e2e08ef0a0630dac70c86289dab458c242836f0cea46626cdc14f04e912268188a76870f121c8b18683089e12243c987a1070e366c35391229b37444431481671c3246448d587a912f625e446d8b9d0fd22af457a91471535122623684870d0606dc24486ad0d5608ec8af83c316f60cc41b18d9b232212340a48ed48913121c2449123889e448a453cab915e619245414489899e1a0c24388a7036e122433a86a70d5245e42df85d90bb625cc4b88ef112dd45e6888844f0f3a0c743148167000e46ac8bc8aba8913113c1989071076e0d8c2cd858f23221064244848d01b21e0c28c91ad15aa170448e51ada35a1ea2453d1630d0606dc8dc879b0bb2176c453893712ea261c4bb8049008e25a420f832107323f1c1e0895ea37319d40db919893ab275454d51118ae212fc27648a7a2860edc2b891911c32189a3f9cae915de42dc54d4487a2c61a0c0db844f099e11c423982a9114e174c27484eb21e2059c70c91b90f2a1ff43cf87ff0fe646f4120862312fa162c8cb817700fe320435c831305a6121c13a9111009a375c8a88a97151a402454951b9a2c6386423886830cea06dc8cc879d0c9620040698521068640541b590f722620f3c35c48a788e611c48b186830cea113c8dd91b90f2a1e7c3ff86230c4a15c425f81671c3213b435786a70a3245243d4897b11b646f431e8ab1151e375c45351bda02a0da28ddc5d90bb646828dcd163233246de32591b5803e006c8d9d19f120d46c6169807ea35f2ba45658aef09f6170432f871b1abd46b64bd897917a22e743ea87e9234d46ae5798ae5158e3c8427d8d0f04b546a601589b6a34f2ba43728aeea34b2b3c5508abf14ca335456851a3a27e33e453051a192ee467e31e8986a2c7027c4be9162a33b197c671519b800e) (ReplayFast.packedGroup 6 0x454c8e9910d074a2eec1eb82650c461fc4154807f03060aac18980b7094a10640c78e950ada3b4a154c199109109963d489811696474c2678c4b130a1ae434181b712fa0284132807f03060aac1898021016e0904154827505a6013420c9151031e3a543778ed383223b4a132c6830cea06640ca925f04ca128a937ce190cea1e746cf80d303320654308926f21f61ae4139c3d702ba09cc25152718fea12a2937cd5706760f04508526d832a12a2934c0cf09d21aa42e990f10d0619d40db92690c96148493687a30fe21fec3c1926f02ee0c446ac8d33003a403c3d4896f12e2197c27d8981169632e2937cd9306164812936c79d1b3e06640ca926b902e12a43b68804a4d3174c311881724b1499e27d8cb8a4b7321c54f42a58b022a7a067c1b7019e1e4c2ed82a5006e482c3a4922906dd482e00e91b2854b176c3cd87930b7e133c152864b2416146474287a9003a26044bc8b4b18a2496c3579267229217e40829260a4cf16fc2fc810524c218f45688acf24cb2a848c38a7aa4c31e6c3c982390739496e28c87a913062504765897918a226045a58d7f12f62ec416a81db0d72474c8638233123a42b45f485f90bee3dfc886811509a5482e3258e852416007292bc7a912f231448efc63d218f321c55f42a58bb61e6c3c986830cea202c00c8719245e146431387a91c32060c4bd898100f601e45e88b4b237a32d43a782a5230207ec10f90c7229a2b9a863d1b91a8718f49308ab0996b1e6c744836e819f1a0c33a81b7196a2c4c8d785230a4e1abc27380cf0f2a1e8c6a191df0fe21fec30f92290db63a1400d904105d201fc92b8a551f96035c0828e7903ae41141cf925b15e2431c56a525ba4b6093a7e5c19f1f95496e3d48979163604148638aa1195a29ea863d0c70f51495e07891bca3bf19d458991af09ce18948ef87ef24521b6c71a807f234741049024e3580f205dc6f1c0990541033e33a8cb5162646bc27386af0a4e148c71a84cf0c261e7418e925724b6378c3fa92290db21b6c742861f050202dc065801b066e033c820807f24ba468c931caf115aa2a6453785c101c224728d1d1a3049d49760eb815ea34706247558ea912f625e44c18bb117a2236c6288c1f12823b2c93181a103ae46a48d1925d083e2312931c189083206740af91a9234649761fc83f3031e06b40b6856d11023f7c41888329bc719d43ce8b13036e189440580d30e92378a92dc33b067a468292bcb13036e20143a49235803a46d28efcb13036e20243a4801b1bc700746f189069a87350c31151afa222121c923801c9c6b19d4353873d2452121a65ac6830cea06dc92b85190f5225e46288cb50f2a48d4325897d0c52488c6cf80d300f6065427685230a4e1abc8ef8e8503e607dc19d90fb22923aa40af8e350c7a49748d14e858c9646bc4bb4cb5836e495c28c87a912f62f4434186750f3a1e8c92d86af09ce45248dc8e8512fa192c3128e19237a295465a913f0b82498620f8a8ea4bf25f4050807902ee0a940fd91969d0b1e8c91191bd1d0a18f43e98ab124bb3fb4547525ba22213b435c86230c52488c03d864b0fe2492c90290f9061a129425483d7164549664be922f0c96202292bc6750d4e444427686230c5201ec2ba864b240a367c3a2879d0fe2481a8b7d16f151549561938aa8a4a70c9c47a52518aa24512927c11309a5468e8d18a9ca49b031c023524b87960d9a896caa908aa44b2924c1830536166c3135225a48e154491486db05224892923c6d905ea1b7a922c3a50762297a8d6c09d00fe0a8407991ad0db5490e3919241954e2e2c55b5087803a421a91fcaa7152a0e941a7523d95aa2a6464d8a6ea47734b457a523987ae058291bc09d0ea24882820c74905221b6a104c31303ee08240f9904105a5433e19e90ce9c57099c7155235901648bc3115233842a0d8a918c30d094948be2ca897ca45b2af457a8a9b2457107c1fc52298ce20a6c36d522182e605f4910807ea44f06ec0be839d03e2025a912c07f054203cc04c52238c46485c31452219eaa025a90fce1906d148766438ac89baf20944444a559bae295290dc397072a011c11c8a4ca43311545505217837e386290ac4fd0bed484e502869ea4231154554520f957611545554b1d95762bc45558a6f064e11543d48e97163a2cfa906c72d161d482e3a29209902e2012903c3110f05481600d8182a4071ea428583f8a4031c8c3968ae2a3ff0f3c1b251fd8f421e728dbc4c3097e176436f916d1602102c31581c5236d47ee14b86de880f07142035169955a2a6c18f9168a35b1e6433891ac9bef192c3a38df6a3f31cf436d51c78666471a8fbc6db0dbe155c3a851f58e5a2a928accaf315ca2a0c5759159155147ce55286e5154d47c600391ef953a29dc5458aaf23db2704530472b958e1cac57551eb808a09d28f4c79f102a30b28f3c3a9163d47963ce8e61066e025a8f1c7a31aad316e40d8c5aa3c3170456a51df8c960cc419a8337229246be04c91aea3bb0da41b183bb0201476e214901502020f341b151d99322262c60b8b9d0f521f9c5794801813e20028ebc3b9232138565728af1158e2bac85b8e151bcd47560878a60a2a7454c54a51d395ce2b246e78aeca3a3405487b51438662450a8e7c1fb013147365588ad700122a3a8e5cd0b1822002484051c99696)) (q (ReplayFast.packedGroup 6 0x46c2138c4a9037206cc31341d3819e492c6f18675036e074c35c91510ba613ac0398523104209c43d2879d0e2a3cf632b8c7e8e2b06546cf42718ef609c425445238ba601cc04e92370ea220843d28c7f0db61e740dc81f705420c4c25441d3a496378c06786830cea06dc35784e71042074c38a852300e7155c0394523836e19d434180cf1bc6492c357882109ce074c38a86570a45233618482d28a4f0c9c1d48f3c8a471abc2938523019e19d40db862521f638643d2879d01a6367c03c82a924ba421c1ef8e6101311c563cd85db24be1c5405085570072233436c86df2492189c18d926c83a7027c04e92370ea2287425481d3037201fc3128f5524bf176c4b9893712ea009c4a185d107521c7a38ac29b0e29492e6f180cf0cea06dc7fb86b922a20efc27588210ef61294186831300fe0aa40e98fcd210d489602380491b8d48260e186268073155c01c51d9a46e3862896c33107720d8a7fbc0cf0d0613a435784e72286429a7bbd12d15713d96164844c9bc7378c0678675099e3fdc8a884eb1eee405452a84190d763d944ef8a4f15722b1c5788af315d62aa42d5872308aa2e2c6f791d9133e26744d086f10972343446d8d7f1156392c1f9875f05ae0a327b2d0150832184c3d4897b130225e45e88c2b11b6312c5ce89851cce1b6c14082c300fe0624904924313ce463452a8abd15de2bd454d8aad245a3d9405d8e94a413489452a8c2924de482455e8aef15ea2ab491680bb1ec948963f2918ca41330a474a8a9a9eef174c31186250aae48dc7bb9116a39f30a48d1cacb09f6380a8a8d11109da121c36c86df248e01ec0109249013e1d427fbc0cf22a13dde0cc8d9e9bc7033c3418675036e454435c83bf1eee43e427685d323463fdc6f185571fbf1b6473386229bc73f7c6f151a3813e027491b875118fe1b6c0e182c301620e4a8a8c4e90d5e139c80a90a7a39a18f48ad4ff78f2a0cec92f4fdf877e006c11b81e5061a046c8534f77a02a10fc19891d70ae2488c36f8d250f2607c45ad4ced99da3c6e19d833d126e00244b44e2b9ffe035a6f1c71505360b0c6f147158db61d348e78750802f1e6c3c9921b002e1c526eec74d0725033e8e180ce9a872b0c772858099471894314864b12f9314e1fc8c4987e629460d6816c8e2b1e6c3c9839d00e2498402442b9901648bc31341038ebe0ae43ac40cf836e033c3268d031bba040c2df87930f36174c2ed880b0e2a025a449c3f907ea0b8414647158e3202743418675036e133c38a86af09ce29440fd823f11261462528c6d5052a189c0b9807e91271ea44bc8c5113022d2c6bf897b18562f445d891431b7e48f44628a51043e01047ef839d048e04144498e1c94a31ea44bc8c5113022d2c6bf897b18562f445d888c51fbe23e412386a1112718f4558841f0c86273c5588a6514f6438c27e83b31d8a15b47bb47158d0619d40db84cf09da1ae4888807b0dbe189c5288281244e059c0d9871515e22bb459b8ac88e2b182412787a912f6260446d8c4b0e2a2954462922b22dd1c561e5924b171e03640b1891d009a2afc6298ad0820706dc067864d1a06377404e86830cea3fdc3128571036605f491080970daa040c3ca87ef03f638ac363420999461a82081c0cf0c9a18940be809703b605cc7fb857100fe06dc6818ddd24421b5438c81bb0366059c35d86830cea133c3ce880723ca0c74867810309d21ae4121831d03b60aac1048313009a0b4c20c8c4922a2224c56385ab09f61c5428b4893a2a21ea44bd898117a2236c6bf8c4b048e49cc15283f907ea0b8414688af1156224c1018f1d137e12e2081c57100fe0aac3128167099e444408185230a4e1abc0af9263049e3aac754897b13022ec45e88c2b11b635fc9378d431e3545be31e8ab09e3745bc1fc83f505c20a344558fdf048e12e26eec64d013a027c4be86230f263c6a681c64d013e06dc00c87931fee18942b8897d0e7a4882424c01b02ee410403f4273953e2a9c8048aa484cb1cf440440cf819e13a427585d30d0619d41328b131092468c3ca86b904e6006c3a49041244a0c3436d807f0bda37740bb8d0284e706dc06784e904ca21248d187a30ba61ae458984cf025209cc63f87fb2452366e0138975166e25ba139ce19030617b40cc819504e61842681c6111a06366c06b51a39092033c2e98265162613a427586830cea06dc26786130f3a0c748d192090fea48a436c86db0c3e0a0435c925f24d202dc0658337003637742f6904105d2184403f83d70312075c13a81a1009a10648a8927518932bc46248ac8a4eb49d44ef8a4f15722b1c55485ab0a2e24045e888db1ec949d63d4897b13022f4446d8c4b130a0a949398f65177626fa939cc53155d3d9641887d507f20fcc2b6845310663d92937cba1137d0a9654f85ab054949a60248099008a0d0c15083131b41497e6ab833d077e2842904c5d3162631fc4058e1901a61d343a486b9003a29348e88dc70685468e40388050e321d2400d8d59003a416c4b74ed39c0625e2424c0cf0ba6099458985210d0619d439e92290db621247698c7f0fe21e0c18b831105413b4e39e86db245238d48d18d929093099439e81b72411099606784e909d6174c2ef8683036e133c8788e190bda49a493787950f461ae4308812b21ca295470a87a9130235fc6258b4b130a) (ReplayFast.packedGroup 6 0x3f407a80d923e20ccc33a868309d213ac3548d931c0e34ec155839f081e0a4c14b897512de00ec478892b12ee257c4a189710f62197c0278c211302260c6258b4b183e22242d090f513e205128f8c3330d0613a42758e071a7601fc1cf840f052e0a4c4ba896f12ee009c4b885ab0e361b947a351dd99c225ca8ecc36902b60d8a805d00b004d454600e91711d120bac3c14ff384663fca883c0d91239399600a86831712399215cc40505320ae488391509a7334e44a45171a2e200728a8c64d003939963418015036e39945f091510d4e13b403d9113866610b488951cf8e7a44028a8c015036e39945f0915116f21ae28d7c2450136465e36c92470ea109ce1398aa8a2a31a0c19986af09ce34ec8e3840f10fa05e42b591dd052e0a4c4ba894312e2009c89e897e9ccb0ccc2b88d3b0d06103c43e91c7030215ac14b8293232d1dee3bd81229a0b0284732483da49a1f2200ac83d1a0a005289cc99f1a8736ac6868d4304b644cc6868dab054a13ec9084ced80122a545398a5d151208a439183a708aa34545874cb5a336001c5578a77156e2a74616c4fb209208a439186a0907b20f427580150d561ab43528675185a32d48d785d319da44e430291f0a273174c67685ed0ba601cc8ec8c7f00ba195c0dc81c323e20f6c0b150918ba6488c878897d013e3862676c7a119da1e7265ac83d09d6005435586ad0d0630b41e78d27228640541b5836301f60c7481d8335126e25bc4a1897f12be13ec22a83a7212120f600a86ab0d4a1a0c33a8c2d036e2ef48a8807d00f646bc35591111b3e1ab402e86a50d0619d41e78cb506ce488c2df87930bb6040489c883d0f7a055c255831b05d20bac0fd836e907b0f3c41e849f208a1dec0b1513997be3b8c082821f223a3f4489c909f17fd46be355915e996b367c8e783690bb6488a616c015196a174c0db879f0cea1a0c275879d102a201c402864d0c9630b48d78b9f241147be55791ef156d46be40a87c3235e367c1548628a44f45ec54a52119586461c53c52098ba617b491180cb24b20d0c3a4801c985b30b41e790150bd20daa8fac33b067a009a8f7ca61153a335455a51af8f3e1ef43e18807100a4964326864b0e92371c00d801d068532d600a879f036e19d434186a50d562ef4888807b1b3e1e7440a8807100a19343258cb5235e1d3a8efc63d15d9473e1b4836307aa04026cfc79b0c5204b46cf51758e4e2da2395c3af1851033e0ea83de815f2bb46be8ac8802b033c8ba80150fbe02bc8e78af315ca133c387872d0e55473e0679175002a1f7c057870f137a36da8bac0cf002a1f7c057867522ea1aa48a884eb178145d63ef80af0e1e1ae2244c4b30d3d02be2738bc0802b033c05780150d4e1aa48ba84891ea946c60878ef2a35b36a46878b0ea317028411d5175819e005435486a7015e1a0c8ba84eb22863b4e0038ab9156a2abc55e87a909f61cb47695175819e005435380af21e7447487987a922472b94563912315a543ce4bc8b9d0fca1cb486ccae720eb18f45674dc780e229341c94015815e033c00a8dc69fef20bc79d4ebb962e074a738c6e50eb5378e80a90d883a739c40e98ab49b8f378c357814f1b8e38d655c921122b1371e357814f137b4804691414f95de2bcc5748a87227a2ab20a6d201185100560678e35015e1a0c33a81b71fee3aec84385d3077e00548c585ed104218440a6811b029e43cc83a9224802b06dc34180cf015e3fdc75d908709d600544c784cf1b8e087c4de87a91302312c5a58cc51a8526f657289bd216d421e4c792010fca267c60b87a90a313dde55b800915293aee7fb86b89c9b03340234e35815e033c0db809f12fa393435386a91c6a3aea7aaca87155a08a464acaf315d21ea432f89811696325275dc09f12fa3aec88e848997aa1ea44c0897916962e742448b8b1e7b47d43f24ebb9e7a1dec75d4f3d8f2604b275dcb95214d3a0e8b78aba9c9b02bc04f897d019e0a4471ac5d30259378e4c78bd5240209cc3d4898112f22d2c5ce8b0f156a2abc6e78ab68ef7070c3bd4bd5957248448d5498f9b6e2bca3bdc1bb0c4d148e2e08ad6890f490c3f242918a321ea488e827192f248045ea41d399a22ada057c0cf0d0619d40e986a904e2174c0398487015e0a443a08e83201e007468590811a66149c4ba40af890e19d413885d309d6033c0e986a90d4e1a0c0db809d0346148c36d922118fe06e40e187a50f3a479418e80af03ee45d4003877b012e46b44bc8983138e280c51b8ab914ee2aec55e91ef153a0e7c1558b9d128204ac58f845b0c86263a291c5d3025a1c643b687690a4631fc0dc84a9095640541cf9175000e25e48e78ab88a4706cc29184ab202a0e7c0038ab918522af2243c67504e2174c03984eb019e074c3548683090e450c6f182918db648a41488f3c9bc71d047418d0b1a662c763a58c10852338d46c982912409121e1b6827109d6033c0e986a90d4e1a0c0d19143000e271c5018a3715722abc53b8a8b157a1ea41d784fb12f230a47ea8c510e721cdc75d811684e3074c35486a7019e19d40db911109da121c36c86df1c9a07c438c876d0e7e0a6c0fb8de304e204b42df911d21f23d5431381b90fca12ac4cf83cd18ca477c58e4f55a23a06cc25583cd163a495c7bb4de3825a1e4c91392090739148e91081730daa))) (q (q (ReplayFast.packedGroup 6 0x2b3a524c58f0b361e0a47dcefd05a5082626e84e321e5028e4cf865f2389021e2ec812d00e6491c00f4015810e082400a88fb1492028c31186251dee41845ab897d080a0b3405086750d5a36ca744cae915862b8c9008e85a092303a051c0151492082447d8f390c52100c04380a30f3e399633a879c9cbb1e7c4098dda814700541048087149223ec79c8629080606dc0518405025a19d434186ad232636ce6cc912a81473ce45f0809b014636ca524c8fb010e082400a81b70fbe292477b9061067e3a32524cf3917c204b472e864b01460cfc524801c81471a9404c874f0145397679c862902f21a946d9833f081e0a4c0fc807f099e1ab435584eb1b32447490091390fc936ce79c8be112e22f844b986750d5a36ca71fcca114fd36ce4a18d990fd71fac4bf48fb91f60054104867523be15c477e48fb810e082400a81b7087638fc72e8b431ff6026404d8297081e23ec6d987509cbb38fc0db80150876021c1048e5d0f3e421c01384cf0cea1ab43558c0d1b32250c4b790250b5613ec114850d11fe2db46288efa9cbb38fc0db80150876082433a80731fbe187c2088341012e195a71fc6a5010d366e78e897e8daf1e6430f86d697d7473c8808d1f210110ee19f8e3e810f2fac21d82091cca00540db84cf0cea1a0c03980870d521abc72e91df0ae2477c30f91711b3638868ef861f22e201cc7428417052e0a7403f819f1c423a246ba4e2192ea38844b44e858682100404c906c9cbb39746598d9ba10e366a659d1970c3e10441a08cb312ea3886013897323420742043c6830cea2fac21d8209002a39940db911b010e1a9c7108e5d867e0a7c43781fa9c4301cc7428e210c3e10441a08e5c9c432f8409686d91c4225d44b489730e321caa742c73d0c9a421c36c922912ea250c4b7861f09f61ea4622898112f225fc5a58c5119721e2464340878876446c7c282090cea01cc3418beb002a39940db86b909d23a148cb861f082245c43ca8086a23719d45f5843b0412005473281b722a247748ef85710c3e45c488d91f186820ce4200897512e63aa467b86daa237477c30f911aa3bf18a420286dea3bb19d400a873d0db60a5c2189100a2a31a0c33a8beb087608247328015036e1ae427484e71dba01cc74291970c3e45448b8c33f23e1454604387952237105c14b92369d13070c06b4e858c9a421c742833f1d11421e3268341030235b46ba4e899b1a3a2400e4beb887600541048ffb052e1a0c5f5908722352fae00a843b04123fec14b86750db61a0c5f5862502fe188c2ab8b4322a20b4c3b682ef0d7213a49055151887600541049087885e3fea785c23305f937ee90087e49a071d1440b9206887737ec38786750d0610ec6fd86a91a061a9c00a8209067e06dc7858f390c52492c0bc8d9321e53c2e19f924b20c13bee64387890d3d340e00a8209067e1e746818efb0c961fc429091509df70cfc311906112fa0a4c05086c69bf70054104843b036e37ec8558efb0d5e3c2c8308f390c5205e403f84eb210d418631186250ae205e403f4f0b867e492a77dc33f0d72139c77d8f3924ba18a277dc33f24ba18926fdc015041219d421d833f0d0606dc651817f02f237ec311864b22e2007443782330d72139c77d4dfb994605e419f857124ad10ee34186750412005473281b71dee3ce45f08629025a25d44b4897102f2468421d86a90d4e250c4b791dd12ea197c49588f1007637ec71e89770f5a13ec74289811b92364c5a586430b9a172c155869f0c824184425443b802a082477b8f3917c225d40db8e6512d246844b8843b004e3c2c4b951a1808e01241cf83a5072625fa043c79d0682021a21dc209002a3bdc651864d030205e44ba802712e240244b784e909ce3a1421d807e97d7082400a8ffb087710ec3ef408792ea25a40138973010e250a5deccd10e3a2faa30ec29303f50a469008d2e8413174c14885db0f361e4c3cb8015036e133c35286ad0d56444430e82450db201244b78047004e250c38c839d09f617442d582290411187614880151a8e1e5c14885d30d062ef42ba86ab0a06444435280151cca06dc8d091df0ba61e6c2df911d07fa480488f865f0c3a05fc208841708320a045ae8fd0a23f2b0c6b98ae28c3b497c20c85bf0ba60ff488e92010f361e5c32f911f0c3a3f4420b828116b9447e88f9171043e3e6292fc79b0f2e1044437861d223e45c28efc6a50d061e6c3c98797102a477a5aec6e516ba25221f3c0af07ce474a8efc807108e192c744874ea343176c3cd87930b7e25a4024896f008e009c4b8839d09f6174418f8a389dd7477c56842b990a61b12148c2b90bb6174c8d085d305720a448888015099e091416190f30ba60a4427685750d061e6c3c98797002a06dc6818019102e192c8a842c38a321ea44c08c4b21b202bc31e8ad120122afa15cd0ab00290a462e9801509ce3bac00a81b709ce1a9c2ed91a105720b0c122829085871e6c3108411082e0b0c91bc43100fd0ae63cd8793246e186c30e824508220ae420b52378f361e4c6e292370c4e49760bc925780fe492e2178e8ca4930a4c03f52378f3648bc31091f1853e105a732ce650ba600548f883330cea1a0c275879d0f72381a8f8c0151cca47c42f49236a4870ccc216912ea46f1a0c904c4eb238d47c600a8e650ba606dc868903f0bda) (ReplayFast.packedGroup 6 0xf8457982ad153600543468219150e1ea45748aef0e36197c8d389e714ae25ec4c08bd110a635fc5a589491cde1b14278869b0326159463942ad95d22bbc38d865f234e279c52b8c6117a2214c4a488291cde1b140c98565109e22cc45d82df16522d2c686898112ca1eac3ad83af05ae0c12148c76b0c264804148865d1bf6267c4ce89a11a1a214c6bf89bd13be286c5758af115ca357412d8f990dca02dc36186c50eb215fc2b084b50a82078c75a429185221dac90083e1002a184c34682191bf6267c4ce89a11a1a305c4298d7f0f522a0c5758af115ca096c28786e50cbe2ef436186c50eb20ab42bf8561096a20d2148c2910d5e1dac6fd899f1a1a305c3d4895b958e2bac6e78ae48ac71764312862302f2153403f42918ed648042b182910cba1e443cc866d12b6060420b8f5f08220a0415184191bf60bc44cf8c171d5a2bac5788b5d15c93ab66148eab073e0e524adcd5d0cda19ac3cc87910cba45840248943073a3f3c4ad4beb8502103a148c76b0ac60054148817f0d1a26a4880833f082d158e9008beb1d590a468c980150ed61ae42b1821d067e00844d4840f082e10640cc900123e22bac5788ae5052225228f8c41923e140062e985f1200217aa8f8d20123e22a143958a98a3e31ea44bd8bd12371158e4d492010ac601f416382cd042247c475681b7081e06043cd833912ea2c3411e82fd003d47c65f5840f0f360d0419c823d1d560bf44c08b4b161a007c699921f201d2c36586809aa3270054346516997a22522861c42f10de1872756c44f08ca45625f5c44f0fce1194756476b802a1aa4353925f0cd2498c7f1876b21022bcc565817f17d607148b887a909f625e46288e03190e1c642df85230db60a5c346925d04392fae33492631fc64204938866924c63f8c840817f17d645c48c94beb889e11e48b4476ba4be19a47f192630d5200548618beb24da05fc0e2917123e20ccc43e8f5f0ed547c60e291938d1a44064d4919304392fae861925f0cd21aa400a91f106661a3410d821317d6052c3b5c4371a7644042a8876b0af52fae3348fe324c6007c00d916b089e1ea44bc8b9d17d605e421b887ca4e70f3487751f18cd23f8c93189fd164a1b6c36f87190c3e49cc0e28fdb22e247c420b5273803a006c608872b1285430e92f86691fc6498c3548015218649b493992718d1a086c1099270a4e719a49318fe324da1a340bf89a9164a49cc10e846922e149ce1668211082a0d044ba526d8036356a861d25f0cd21a9c00a926d0d1a086c10990c324e33fec2ec85db012d430e3348fe324c6007c00d896f0f5225e462890c31ff549b692f86691fc6498c35386a9002a19a43d4868d13022d2c4d48b250db61c645d4844f24da49c40bf879b082d49c6936817f0c4949b64d4801d003608744a1896f09f60b34350840f0452409619c90249fc71d047f15269889e104a5b8cb710439498e2ab873f0db1497e92586a715961aa45438af315d2279c52b8f55192a13ec6fc821f0f5204144bc8c511c0613cc643872f0b9a12cc0868a7121831194860508788ce421a3ebc4250fad492e35386a9249549762f585f101f61842925c489158e2b9491bc72d0147028c3f244898f5225e46288b9d13022d2c6aa8a4713ae2b0c53f87e909f60fac6fc8c8709e606bc3c485cd0911448e17883929d1b3a34891521f9b5225c20ffc1ff0646088c42852078aa6026a8efc553003d477643e841505e60a8a8e3c96912fe25d44a1910b8752442a8c9c2cd08254586335866d008d096e12d8ae4a253176400f817f0c5540c6565841d15dd35be6b7807e9df716ac55f4ee994f608a45504e01a29a44a2580d1c706660b0477d48fb8e7a2c02261c65f0d3d100e18b88fa84132a045538229226d06de77e8412802b005401185d9097e130c1048403036e188a6a1cabb15922aac56a88cd89f60c9c81745218c0a40fa201c7df0fb218a40969185080638020dbc015097e130c0438209036e23346a185209ccb1e7c40a84a9121e20126a1c64d0bb2328c0118e6b00f612fc3cf80250d0639946a1881507863ba26a1d031068514864668521002a12fc2618087041206dc6828d42a0630f3c80a9030a2730f3c1b14d4389c60094356823b09ba350c8af90a18f4242824e4c3330f39233600a84bf0bb218a40bc812d1392192c466801e9393005425f85d9025a14842618087041206dc89c91931391454631e8aa093931ab40128d4306721e841e189c89a8744746fd899f099e13746a1513989c60052895c333085a0f3c88dc40f05d21292466c68309c23bf4466807ea10f0c442544ee9855239aa290c6a504110b0e19c87a114b1082600a84bf0bb2082431142a79c02487a104c015097e176401182c3041218a4096916084130b0c00a84c3097e06dc04382090a42176425f812d0c96007c01280230c5239ac03c82a7032a38047748267061a49c2652caa1194a2992290c2090c96148400a85d9097e04b4681801e84cf0c34251826705f90b0e1618433210d36ce6d98ac2a10f1f7c161c015097e130c04385d90c5205e409682090c96007c29082c2a0db2b543d485c112f2314490e42c3899e137427184e100fe0b0c14786830e8a0c2c3c182d30fe2100c7324efb9a76103a466c28f1199082600a84bf0986021c1044e8d9aaa2b0c58c8db38222)) (q (ReplayFast.packedGroup 6 0x84c334821b0dee34942a8855906620e241cf83b312be176c33486f71a4a154403f80f102ee0cc46ab80d7071e32ea4afd0ef12bd0e2610d82130f5625e45ce87e9066219a437b8d250aa201fc2ac9263089e2ea40bb80f10bb6035c6ab838922e532ee33486f71a4a154403f92630ab22ea40788177066232ec6ab4ba9812e2ea265dc0d7195f0e2474d4ba981320edc6e34b498bb605dc078889d89f632bc06b45d19a4a156444e87a50ba2149c4a189f78bb635ea46ec5d311b917462e88d7b12fd237607e85f0913b24dc2ed8337222d0f8e15686a907c6229a1fbc8dd133e0fcc3f382811b2d0f8e156818d0dee1a9c3548e2107c5036e06d84b287c72d241fb87a912f22e744bd88db06da19a430983e313ee28ac5428a7914e6107c19083eb0e961c6436d828118ee0fe47d9818b1bf2019405f474b89f626045a58ba9181e1a8422b84590cc622721f1c7a90cd20f8c3a54caf820a32ea64ac1f113c131de20f832107e51d2e4c0897917522d2c5ce8c51089e11643a58a2f137e2a3427d8c0f07d624143508661020a087c259839302120f0452e43f78cd23aac4bc8b9d07ed2d263348a7715160f8c3954a0190ae256e3318fbc8d7b0ebc1d98a5c87ef0f8c5878a750e962a221f1c71914010c1e5a4835083570ecc0868df4831b256c15686a70d521d549258a5713ce288c5798abd15ea2ba45438acb1eaa325411387a912f626044bc898317a2236c5ee8b4b18a2307c623872f031a0c1c3ea856d0dda1af41f983f70f1a062c0d58cae860f0cc420c842108460edc1b1836503fa086c06c830707c629c47dc8523190d0f8e0868c20860f288c4f38a57160e023c59688bb0abe0c1c8778e9314e106365e88227043e2af451189e714ae113c1f187d50ada1bb46fc8105035e0e4c583839f07762cb45388191031a31da1f1c44f043e0cc44f38a5708320f8c4b683b70a46172c2e6839306ca3ee425980c70346048a746ca7707522a72710c67f0029256e15686a90d4e3b4a41acb4b155e44d455a44899dfa366a156c291055a36ec381870102f23bf424488350d9e155c2ac81b7082a3f6c2278467067e470241acbe10c521e6c2ec841508220a7c41a44899ff6189c3cd86cf08290ab61488681055a12241db885c89130ab424482910d0219fc339895b0d5e0ccc746871700f615cc5f08e2122253a36216833300fa01e41628e6f05ae113c8ed846908ce174c11f861d22c62c3400f4e218ba6445a590d2010fcd0ab624482910cfe1b8c4ad86af1c420ce42328e6f0e2e01ec2af857317c2400415689df1436293c5758af315e22b945418a9715a617045ff8bbd1f3222c44cf830304460c94686825b09fa191c59042ad89120f84156477b873a0e541e0877a9cdf10bc162840e9c43053c1048dfb133e343460b8eab15ca2a0c8c38aa89aeb48047548c2892b712244c789bd12b50ab64de82ac92b72bac5798ae519a2267c686895a9ab7267429b877590a61b0a156caf5055a2a6a244c2910dee1aa4353870b18461dcc3ba81791dfa35d46cd8d5b1622113c7aa84892355366e19c90889ab73bf40bc8d5b038a119c6cd85d30c523f3400f855c9b373a347aa4d7582f231fc8794d5b894a12a40eb83de97372e6c33b8791085a3b6c5888b2324d532ce3b58ac898e713ec643869f0b823ba25cdc46b0cda19ac3cc87910d4e1aa400c864b0c9a205c6ed8805204e304411d8d5900361c6488287af12e225bc5cd8c468ed718f455f4621852211ac00a868d0c42084c10d86a7052210b419991dd081e06040bc82a318e601fc1b780990a9a14142664621802a1a3435482910c42205c10e89a908d607a419f841702fe32cc00e864b0ed532ce3a2831105f9188635489a90d4e0a4416382cd04220b5c0908c7318fa205c3104c7d889e11f423f8c3a98e7481c8c04c3ba01e356c699910b182118864d4812105ae44042078621037e1e545248ddb100a403c6ad8d33003e1c641d487af20b225ba518c64b187521f627d8ac88ed71d0c4044621881e1e5400c461b8cd21aa43b489a90db5183e23c84770039158604d8097013225a46e38d9a852342ac14842d78682183a148c0150ed60a4433482d70c4215842788973068206045a18039232e154430d916d038a4202278c5d909e118863108039232e154430f855912ea0d0443e861b8c3634ec208487da2da071493642d78cd20cfc122829f05ae15442ab86db042201fc3a8817922da45c2310c6210bb2176c4ba462189e22d0c4ba4561852219a43b580150ac20ccc346821b042618842788ffb0072465c2a8861f1a7640840a5887d1aea20d6227916a8c4317642ed91af004e1ea42a886210e4625e469d8b9d18fa21f22b0c2910cd21dac2b08039232e156430d844f22da071400e91c08c3700e48cb85590c3e186c2a891711c4232ca2b0c7a9052219a43b5801512f22e747c885610bb2176c8d785570c4220d414f91710db645b43a848358bb2176c8d786210aae1e6c3c981fd12d2026402380270ea21c8c36d87e71352113c6538411146217422b0c0150ed60a447c88669168615841088ffa8ac30054278809b01321d4436d82971ff513c62ac84cd0db216648cb42d7848a0a7c0fd85570db60be43a842918ed60a445798af505ae19ac336897318c22ba432f91a710a639bc29b8be085af) (ReplayFast.packedGroup 6 0x83410b92511a491506710818d04b61bfc334868d09ea26a492886de89eb110c7c24271859a1bfc33482131b961544692425b855a09c43099201109a0db446b8aeb15722b9432f899704861abc56385ab1bf6267c4ce89a11a1a214c6bf825b198a1b9c3af810309ea13e416c8305116e225c48582310a820a24364499791ae0634426895f055a229a4afc331076e110c1b186810fbd1dd629b877512f5235e13889bc91772b8c7728758909b09c4156884d157238d455484550d5e46aa426c271055a3aea3f9c39f13c23a5a21ecbbf03a50fa655b8b0f154d0ab60c68291122e1c4c3408179087a1f741568bf31c0d0ab60c68291122e10f40bc82710dfe1b8c15686af240226f45758ac715ca197c2d5875912c625844298b9d0d8a1f9c1409268855b06341488917087a05e413886ff24021c4c37182ad15ca197c1f48339082a1044140844f0d8a3c842d3c94b13410fa6572865f15062bac5549159230e113c4a381b710a62e02156c9891ae909c6387818d9c4206341388af315ea2bbc2d383e9055a086419883b9225a0e2420c8f5d15d10ab613883e90d5e2bd41568abd031a2bbc5798a2313ce295c54d87f3064219a43d4897b12f22f4446d883121c61b8c37791a30e321c9c39286db050248b463b81ad03162cba1f4c5a704e20ab40c68af307d2466c1db86690662388457d84f1107a086c1098d2512e615442ed807f11ba03c40bb85230f5225e46288e2a87d32a1c57a8abd15de2ba48d387f30e360cc41db884d17a2252420c83e906c9213638d8947109a45321f4c65f10a61b0c362853707d2488c2df896c909b258c4bd8e7104921eaa2d3c18d04e22bd41568abd15e638842d3884d0cd222ec10c83cb0d1a0e24380879b207647442ac922291772bcc54d918d1daa30044bd484d8d5e36da3f9c8370fe5169e1568271157a2ab4193818d15e62bd45778a2313ce295c54383a90f562c7c4bd845308a22f442d3872516d212e2322c6470c8a32422d3c22907522af419387ab12f22c6c1bf898116962c7c228845313ce295c72582b5a49e1a82138ce210b4e257c64a827106620ee41c4427184e232543578ac70b4e06345758723055a0efc27d82b5133e26746328d0d17a2236c60786a10cc6087c4cb844f0726041448242b584e232543578ac71c42063457882ad15722bac39185a712be2a5c27d824306da293c50d89df0fce27d41f584591f66213404788d71176329c20f83210e461f547ec8991060a21546328d0d056a2dcc1a98e1d02620ed2653c6690dc61bc4377868d165a083410b81891fea349264ac5a7055a09c455c8009152e0edc2d38271031a0ab455c8009152e0cc44af86691c422bec278883d0436084c69289750aa201fc0788e9a92bf169c138818d15d62bc41568ae512be1abc5638e1504320cc41dc8363083234e46e7495f831a09c457885a7055a257a5eac10909a5257e55c8009152e0cc45758ae50dca197c39183b71bf626745e8885312921b0c20c8f630a6e0d942df92228b4f09c40c68aeb0e460ab455c8af1149e277c7108aa908aa2c3c4cf899d134234345e888db1afe392c4af82430d5e2b1c4cb821917aa19a434686e31b7637bc3ad81890b4e0bfc41887d5109e106445d83cb21ee0c141c480f705aa0cd402d9092932f2ae45788aeb149e277c85b8a9710621aec33490e3228e31dc2b686e303160a0436d86df109e155c459899692bf09c4554818d15d61c8c1568ab9161e267c6868e4b133a2f446888af1149e286c4ef8a8304522e5c34d86610226209425c45d18c06257a1c4c2190cd236c4346427187121744156818d04e21ea25a4c11b008d20f6198868d06ce1e44335866d107909c61388669066238846758719169213c434686db0db2086c10980a50aa201fc04c80f11e612d26340870122852bee34087011c15278607b836a92bf174c57d474b94ee2ad48938a9c8ba30ab40c683f78f5225e45ce848687130ab40c683f70d5e001c35783888ac3278464a823923ed0e267bb872307110fde3d482ad031a174435c895f16920db4121866907ee113c3a585610f261e6c2ec85db194e011c7458b5a8e9725e45ce8a1f14a62b24576872307d61d2a1fbc979173a1f9c1fb83211141158671082ad031a174435c895f169225e46288b9d12f630ac5e88669089e1f9445083bf0642107c8718c010dc60ec4278868d03fa083413183530ac20e4c06c811b020a17c47a18a64980330ac5e890e3211e2dca5a4c7a918022ada4afc18d0ba20ab44af8a550cd21ea44bc8b9d07ee11545ff8aa687ef25e45ce87e711423be44bd8bd1182e107c87186e307ed257e156818d155e2adc5458a9d0e460e943d5898112f22d2c5ce8c510fce227627d8d6b120917460c689bc87df2a341d28a9e87c72a3c1d28aa0871f2abc55b900915690e2653b872b151506361568e210d4e063433486f707122bcc565838f0d1a086c1098d250aa2156403f903b12e623742ed817701e2227456b438f95ea2af435486f70cd2388454d8321083e1a345798a8715360ebc0fe83ee8713063437b8669055a38841f1868d0436084c69285510ab201fc1c489750bb60cdc0bb80f10f3a035c65787a4871338841f1818d0dee19a4346821b055a084c692855100fe23742ac86a70d521744198838914f2250c5a48a7a8713)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9432f85d315721a9c56386a915062bc4310876d1552473c27d8cb9128e30ac3b9926d08ea423c00c87630f221a340fe925d152e0e845b947738e8a11cc404476d8f461db400c848324d91db63d1848100311886710809f1f0d186e2e986a70cd21cf437b91f10d1a202492e861a819f1aa4353814f019e2ee4325864d18fa1ea44c089791696314466d87731b66408c310870b18461d8c0bc91630eda11f477e8b3a8edb007400f801b0eda25ba66dc6a70dee4324673909298fb053c35386a91c42174c21490230c42308c5cdc5eb200631b23b9c14f0ee61fe45cd86209773033c684814f22161a9c3548bb91a66473c81186210e16308c3b18cdb02f220244018c7d22ce1e5469d8f34a047449c0a74d33829e1a9c0678d0917721d0c699846b101134ce3b986210cd619b45a1809a977319a439e86f7204634cc36d8cd9053e38d400d87a912de2ee44c34e359686025a684c14f1c6a3424310912788d62e6a71acc2302f231fa684c6690e7a33f637b86db052e404266cc66924c5033e0a780cf18771c2466c40cf829e033c353864d0c961aa471091cf1c6a33f43d4897918a236cc4c08b4b18761f343b68cb299fb19a439e86f719fa342436d9229190243ae68182a09c6b174c326864b13fb49742e989fd18da17ac308815b02ae03e425584a7062e113261dc7190e8a006c00e801f1c1225ba4fec44f08e211cc61d44298ba619a439e86f708521b6a3b6c65f18e510a692e89fc819f053c8e186a70d5238840a7842900321e443c987a3239e20243b1876d0e7a1a34875912710121d0c3a287a3019d0d6e0d981952409033e0fe8793019e487c220835b095638d4312521f895212941e68b230c49033e3d4897b1856295475480cf069a2312067c419019e47da893c7a915762b9c90f8a84a1d7497463f8c6d0bd638647df81b321d5033e25480cf094910a63548e21029e473c8f8842915762b9c54287a9224e487e32f8a0915553d9e32f8a088853476c0a791cf0d4e38843d4898116963d9c8f8847508e6487c3c987950c4a188c70c91df0852086c109919f02ee006c2a4807ea45b2ac47748ea71541487e51888030036007400f871912e2311c4b74f678d5238843d48979163625ec22789ab14aa3aa474191511ece0dec1148a72a40f3ba465251f79822107c68551f18e7a1bdc8b651db9c4247028e7c817029d3d9e46d8c01228e1e5c7b351c198fe31b40de8e18a2db19a48b691af8db646ae052868ca1d7056c25550c9a1921dcc45f817921d5432614e874508fa3f8c86486dc9e63155c79851a3837a3e1a8c9c22d1049458e19c9162941325e458d8981169625ec1d48229064e28223e6c7a30f9945ce19388f50b962d446fc516b9356202455587191a3145a670e8a3aa2c711ec3d190271a99442e23d910a9877006c61d5159863e32da8abcb0b0d3d0dde34f83771081411e3d19046a26b477c2ae51278f4628c43d1880300321d14889c483120d442e3d18018a20b0c8465b50f387ae12aa875cd6d0f2a376a872c47d194e0262514c7a314513e1e2e986251c3217c2684cd090c9616da67ec07b00fa33f2684c73d100620243c88d0924c63e1a043c66f0ab2021a864c7910dae00625f9cbf300fd424e00d801f2125425e3ca8364a12b11ac46b5093930e04444b74cfda39e33f403f508f88ea1934404484d8bb22132844c47f22ce007c00d898699fb1e442a88cfca0c7488c636504b8b823eba818cd21152540866508a689feb2a2c1d88a609f870bc40f882409f5f3b047774f918302026a7b1c5d321993d7638387de9eab15242a685069e6326b48084f218466425a77cc5d90bb63f0a76ac29f03f53b4e0cd819d06c9300e05e80e68fc320743f084ad03ae300a75dc603207d171e2e390eb10493ad637d8d748c3b0cfc30e4ead867e105274dc2f308213a4e19088409d170a3c2074d698fba42543ec8c031ad206648788c6c9c6b06cc9024e2b8676432270ec0ad014e3eba70ac4fb1d3137d619c84651dfa22e25dccbb912f137be8718e829b6f31fc31185510ad631b26d8c0250cde418a6cbc5bf0c49363607690e49aeb15441224d6b991a154436f4d338cde15649318fe3225132361998c8d00fd339e3388fe3003932ee4b68946995f49b40bf8c7e994f19c419f8d8c9873091421d85511df924660358b2d123230e264ac73709fe1a6261ccce7160d2fce2e988dd01fa455a5f5c8dd00fd2e0637d85510b6a13942bd49e5803634ca4cbcdcb0fbd257e61c8eca92bb2da42d6c65b122a16b246bcd3b066622e6208840f02f21d7a426c66f13c91d7e14b807e8a8315442bd44f998da180c7df4305867211945f54291933a3d8c8b4425b80fa412a0e5c72d1569063641b90e2829f096c0c68e21029e19a437f82910d1a09c43af919a829f096c0c6870f15de2bcc7108ae90e36072c221814f0d5e0f2c10c8acb06c616ac3cc868d0dc625720a7c25b031a072c4af870f029d072e12d818d0e1e2bbc574871b15e6288c4f38a570a82466c12186af159616ac3d48981130635fc5a589410dce40c40818d2b165213e416c8305116e22e45b48b2d0396196a2a0c25b15e606343878aef15d21c6c14886e3122e05e44c4814f231a1abc7a385ab15950ab607a8c6c84e309c47c2425b9c42063412d86ff0cd21a3415685410ebf) (q (ReplayFast.packedGroup 6 0x1cb456b4db38d4a005a1cdc5d307352836876908e90b70e8454b426790b632e200bc0cf002e099c5758ae5141a36cc3578ac720a22bc26d9c0cf002e099c5068e211b6643b47c385189b67005c54180cf0d72099c5068e21029e2b9455c8aeb0a32336c5548229230e0c9c4a3894f17a2369c85b85d114da0d2608783a706fd099e0a791c3002e099c2e9851884cf005c710814f20e62c4c31286230aa2099c3a4926d02fa05cc6fb4267819e099c35c801715e238841a4824e84cf053c31185510c4a2c4c83980171c4236cc3a4926d02e6099c03f4db38aa219a46d98dbb0d9e05cc0bb926d12ea11cc7f94df792ea01fc1088f409b674884424926c9ad311cc23a926c802f283400b4bef97de1f7a684c07b0ab932ce59f8a6897e708648eb4b1f8f4612044054a0da386053a3fecf850c4a0b340cc807e8ef7204477a45038b321654266809a838f1b9469940178ef6071c067814f0a061ff449d874f05f228343d48979002e2aec56a8ae72292170432f87a31d26210454c831d076e0e5200bc7a913022d2c04e8b1f0bb2176c00b8cb2963f1ea44bd88531dd6436431186e5167528360e380cf0ef62fcc3fec0cf0a061ae43bd81c70e3238840a7809f0b22166458f87fd0f5225ec4c08979169631443108abb15aa2b9c8a4914d0cbe17043d1821f11ea3a4c18e8a9907763bb41cc462190a62f442ca87190c4616fc7758e8321b2252432f896d0dca2832281c77b019e1abc28181c7019e1dec3108bf38e9e027458f46218d5e1dec06786210a052c7e7108f868ffb18347b0477b9a121abc0e3814f0e921d1c38c8d6913c6287c5298abb120e1ea454281a3130225e45a58b1b0a1e1dec3d187ef0ffa2aac8b58327075208a458f8fbd0d42114427f88568ef7071c38c8d691a121abc5428bf30f5226045a5850f12f22c6c0a787470e92241c0d18abb14a6278c71080cf0ef62aac19383a904522c7c1bf86a108a2493a6b4cbf31a121abc0e3814f0e921d1c3348e211bee1e4c3d187a912f633346b4868d014a2c9473682131b6537de5f98d090d5e071c0a787490e8e19a471080cf0f5225ec666877b1ad21a340528b251bee176c04b82131cdb3aa47418c01118937de3ce81ed1b6736cc04b477b8cd2120c6fb879b0bb2176c6df8507012e183402c852d147a16e4380868d03d21dea6fbc6690f3a41cc8674bf3829e388433481c70e9234247c38d690d1a029436f855109f2086c5f944f98ba63de427c8c7e9b6f0b045924d099c42033c35c8d09038e41b4710814f0e8e1d2406786b91a12141442686690b7a35a4346820d012e176c6d9c17d0c4935a66dd86cb02e6189a684c5d31b6e099e10b8f40838f033c0a78cdb038e099c68486af2291342606781c715da2b24133910e967714dc69942679c42033c13386b90692071c0a78cdb1556099c54283a904522aec1938a5313c62b543d48b1f12f2114c2288b1b18a217041bf81131082146e33184d30bed0d2628d8f8684cf071c0a780cf1c421abc1a485bb0a0a41b463f85411f0d071e0a780cf19b6071c13386af16761ea44c08b4b19673bac86c863d24c91d2e3a58ab70e362ad259dc14f19b6071c3d4897b19662f443348e211a12202c3c987951d06188c31290730aa235a404e8e1910921b8c3408b3a9ad3339c37186811b76438c0b98197237a3042684c47508e6333600f85bc996719a42ab86e1050232cc227880b0f262c4a659c8db1d064544313832702ce0fea133c267038e033c281c7a913022d2c7758cb31b9e4362133ce21029e033c1a48505109a071c133847508e616f2133c14f1c42033c35c83490a0a21340e385030f26099c04e8ce7199a36ea673c669235d099e71080cf0d72053c1a48505109a140c3c986690b7a188c3128551109236ec36781950332099a424d229109202622dec01d0036467a1c4c3cb0711140e401880b08ea11cc24a849122da024400e801b0d0247aa1a4c6690142155c4d686e10db20a8438080250b7a140c6fb41c7829e033c66d8e2119ce470440587910f523e1c4c18c1f0d5e174c71081a30a363de463f862318da180c0b9817d0a6e3a5c7df91a9038e01fc2b9854d0d1a084c04b41c7868a3a5c4bd8bd10556086c32086430d1a1b8c3ea81c712f22c6c4c08d7f12f6214c6848349064e34cc5238a1314fe212c4ad8a089a67197c736434994ea27fc5198349154934265718a37954e3d9c54041c7946e071a28dc5d31ef231fc294851b0a81339e0a78621019e336c71085bb0a0a476c40587910f522604625916912f231445a5897b0ba6497463f8f8714aa059c0d1854104e6454c8aa83a51802280c55b8aaf1ba222722a0c1731b7627bc2a09220935b155c4d64cdb8f4611c44054cbb8c3625e263ec7a3100e0bec8894c3b89fa2d425dcc3cb04160daa59dd0e3237a23124fed14b24a62a9a4b5c3bf219e0e523b6c47308ea241a30dcabb15aa2aac2e0896a819f053c067861b18762bc463e824e8c37053c61d86a7019e053c30d864d0c961aa47108af1102e093c2e989fc8c37033c30d8ad315721a9c56386a9150638840a791cf09f6170459d876d15520c9c114877324da423c38c873d1c0232ec5724b3b95721d0c51888090f4647c45548ae5064e203e114865f12da3e3a30dc14f0c361d8e4078d688c37033c0a78e210c36) (ReplayFast.packedGroup 6 0x1e546a48a41150a14ac28784cf104a179442f863f01c9355e00b85911226344e31e8035879e231401a8ad693fb1f242468291843244b201acad10e461f944cf8a39157e26744298bd1141628fc4e78ab113fa12e43d08035009233345678e270dca1b141448291198317346604ccd8cd2355a616c2131ba53016193915093fb2ac44e78a3f14162a845688eed17160c9c391899f133a34446328d0d17a212e44fe8a39157e002c3c887951a9229ec7748d190a1e2e5c3308eae94731c8c61749fd9416273c5328e99021e33e427e83830b9a464a489c0170b220f3c51c88c58f3e244a2c8c0170b221e8475e83c3069620544628abb15aa2a64576915b15ea0d5c19085c11ae622c460a8ac915ce197401a8c331df21e74839833b12ed231600b8591069620543d08ebd118a00d44fe8a8f15362a547808a8c93fb005c2c8834b102a3af43d088c5006a18f45588ad715a227f455f85bf1ae523164628e83002e16441a5881507863af43d080071df218f44fec41f15ae2b4439187e5133a2f448dc866920e61e74619833b233d248656b8a8f15422b447768a650e46369248dccb914b5164652a85911576278c5298ad515322aac2e0891b15da248457a835722b630545c588b1241e35cc1ec8663133e2b9c5648d1118ca42a403785f714de041408a811309a6181c02b88c705aa453c0ea91a492431e7c40a89fd1cae2b9c6638a84923716445558a99002e248457a920f180a19a437b8db90d0e3e3c2678a6f247a246c8544c05a41e2b9c8c7865f1f1e350a490c81f0f3e3acc518876c8b2345bc77185910d7e18f430989cf147e2a3c5508ad11dda107c5c5899f133a190c5e888db21c612e46fe887b1156059c6cb8c2c8e23344c56b45919dc6005c3cf88151d66200c3e287c71cae1c44239847507b6182c2c88747199916461ed805914aa1d3c7a785910a5e133c349841f23311a4e1ed839f0d2617044908c0514b629a46638a6a8d27481c34991b89dc7005c7718f1b0cd21bdc3438db9214e3e7640f8c990632147c3c34d13951e2a847768a651716344c8544f8f8c0e291278dca551dc63c6c89f8abd11622ad278dc0171dc6207c78d83db148a181c3e387910f263cdc18c80069e6f188c312911118ea1a1c7898c230f0a0aa417d87529e37001c779c81f1cae0c641ec87910f26188c3128c75164625f425686870332308a771c81f0f3e3acc3b98a3108ea33326dccdb91d1319a437b86870d1244447e04de58dc61d626e7c6690dee1a1c34491110436084c6924db98cd21bdc34386892222085c1068d249b6744446bdd247014a1b7a673c1fd1e6d32d63ce81ed0d1130b668883271bfa220c1f980bf016a08bc5cb4c15a0962bd25dbc2cd00fd012619885db0bb227740248de495f71b8c3be478f87461e3a51cc81f002e0fc41e787930f9e18943118afb128a40542a885730ade28e257dc60b0202425c80a85510ae616d451cc5490efa1e1c1778752820303240cb8100928b425c0ab8e19037a129a093ca871de629d200bc12718b6005a310ca95151a454c4a28a92824f005c57d8e21024e20548e08eb28b7b0e841d68a5e824f049c6d980170d562bec5db8a550b7a2bb456a8ac90b8213ec4fe8a388b7b2bec5db8e210c4216f400b4a3994722b9a5dbc0171ec22bee00b86ad0d56049c6d98afb0ba6457c65a919b0cd241cc3d08f1b0f392bee09380170d5a429a4b1c65f176d251e5a68b3c92771f948248c15133d20f67bb8aee8ed70bdc120435795da1c8c57a4127802e0f3c71081270ba6005c84e81271c42005c2e98653055a17ac636862523823e1c3de86051646025c335879d06ae129a329c66d0ca51d76900871b15d119ce33b86731079094619887a1013a11bc11d8ee2824f005c6d98e210d561ab4093879f0ed62aec5768ac9150a27f457391d30cbe1c6c27d894f1a1a369c4b28f6115560c9c1148815079e28347598803089e1db42ca837b0b562714128875d0dc624ec3cb86770c563864874493b8b2a1a3410991808ed7049c57d8c2d0c43005c40a80170d5636cc356879f10061c643b58eb3127618844a389631c02443411492111b9e29fa618cacf20a22afa616c127002e38842dec79f102a1c447598803109a11d423987470b792e3e00e918895f7049c7b08016938b3e7434c4127824e005c3558db307fa049c00b86ab1b660dba3b5cab715c6197c4e2436fa23a0dbc3b587b98cbe480441c44f196f62f7c10f844f1b722ca21b7ce890f12447a093c0170d5a1aac6d98561024e2bb45648a8515ea30b4555425b866a2e3a093cdb3002e3884093836f0d0236ec38085610d5a1aac12d8aef0a462b2c5438aad0b560f3c80a8c3106d603dc538425b89e2049e00b85610cd21ab4355805d1c421e4c3ca87b90f6e41cc12d8afb0d1a084c69285570aa2339c03f809d01323b4c0788177208a049c06b44f1802e1aac2b08f8f0e4638841b786e31a6a1daa1b7c6690d1a13c410d82131a4a155c673836f1af60262673c75119cd3e3e55b914b158a2a9c22a8c688ac319a43568e210f420ef41988d5715f6176c2ec868d0ac2084c0238b7a93fb1e7c40a8eb310061d1c3b649c595022a9c4fe89c49ec320544d5404983d20122634c4fb18d13cd61989071243520e641c8c0e9ddb48645584e6d95861cb45654df7959e))) (q (q (ReplayFast.packedGroup 6 0x7140dc8bdf09462aac50e8cf9118e29ba014c3cf005100d6009803921ea17d43c7836f22de17d401a478f802600e487a863d0bea0f3c32e80e51c4e00a637b8cd90d4a1a1c32b8dcf09ce071480a80288beb197c62d80e50f3e192c326881516c618f43b68ae71362241a01cd0f518b63a0c62d80390bea1e3c1b78af506ae1f944cf8c651a1a01bc0828c9316f50dbe62d884306de344a421c6ab1a251e3e62d80390bea1e3c56a89e314a62bd41ab8aab0b821f9443a899f18ca34340378e0f0bed1e3e01c85f5006b18f456b8ad1154200d45c586ab133e28e455f45f598b63a0c75e8c5b0bea17043c7863d0be91e3e5558d431a021a768368a6e8beb00e40728ad70d3a195c75e8ad71dda2a843f4899f18ca17d4863906d1ca917d60728ad71dda1fa44cf8d0d1a222a8419386a519b238ec5678ee9183617d41c1469d903e0f3c0e281c303722f7c2558eed15420c643f483271dd2267c6888c651a1a0e0c72c906d18e62afa01ccc5b079e0394325864d118a00e442183cf118a1e3c40a879f0b8230dc355863d0eda2aac542921d15922014114892909f61c645a5869c908720543cf83cf08e242844f48dc68f1f20548f4879f079e432456a8ad108e620143a482ef186212ac2528607108500e6072864d0c961e3c817803922061ac480788cd21a943d662d8a8f213718f454c4561863a296452a436f8ac20dbc1fe5049866a0262707c4fd16a21a6a39acb51165100e601c8a4d00e22dea01cc79f090243d2009c01315a61cd4707865d0cbe2b9476791950dfe1c3c01c9251232d3b3e8e191949c1f004c82441a5878a426a074c7c501d21f3a009c73500260692490c3db0f8d004e62d8e830f12383c8858345000e248433186610026231c31e8d5f8f123b3c57a4013868a18f44f18a1f15ea2bb41ab8a6f1ae61f944cf891f18ca18ec91e8f4309aa0424009492195ae2b4439187e5133e26746328bd1218e357c490510b868a1a9471d80069cb7341c8544e3b903e0f6418c8e5b0cae071471d50ad814a1b6a707c64b0c9a316c3cf88150cbe48d423988050e92436260ac01f24152d8e71388f721911c463c28b630efd069639a86931c1e06943888c5b0c7a0d5c60a4e0f834a1c441a28ab115a22b5c39187e5133e267451c8bd1157e316c6af91cd1243195c46389209abf2b5420f90e323721b8c334803892432b5c56887230fca26745e881c50386316c558834515aa473420f892121c60f1c8dc87a1072e1b8c04390ce834b0694349cc5b1d050696388864b0c9a06943498c5b0b820f6c40a879f0c7a1db467488050c0e1c6443e8d5e91ef11cc4d846938c9a192c62d8321102a1e7c2e0863d0eda29bc402874d11ea34044928aab1e860f0c70741a5902a1e7c55890c908e6201438c874918b62b3c1908a0b139e2b4440a879f15aa107c5ae8c310dca41448dc82891322264c441894b198234cc47b81a50d56395c462834b0d251c4638787111d0540be325864d2206342a388c3450e1e1c44817906d064218f4856506d87b6181c03a502f87b6207c3c7800706321acc72d8657038a41b23c7c64b0c9a440c8644711868a1c3c88587110f1e0c8440f863d205e13ec56486b106951e3e190863d13c6294c50f8af514de483c3c78aaa8e23207c388910da066001a885c64b0c9a440c80690c92216403c1e184711b8d442e2e08d00a2071e7c23990f4a193006c00f90c8a1eb204c872c7451009231e30380570d6e3a8c32b81c30372231a86ac01b003e00744b750c9803a261a861c71b159d42b68bb8ac8a14f15dc2dc5097803a0cec1c692610f39424e2e584fd1b91423e189821711cd41c6273807e8e6b0394569801720e2197432f8ae5232a1f4437f87350d0e139c8a2507181ca41265699049157141b60ea84aaa093170431e8af12092470c57987231f5d412631e8af10e1e2baa39acd9715e1146e3c4851a8a4b1cd4292501980ae4122339c6750ce53c6e0e290188ebb1d543ae4437886e3c6a826c37d022a044c88149199d9624627acc2471eb127f633589fca097174c92e50498c0648e2489c3b7122525161e689449a9b1e8c6a6487589fe21d279ac3b71e694116233911aa0730ccc8ee5023867e430a80cc09d21a935161148d448c930d143244da58cc636924b5c46f12d5400e233912a961b45fc58647f38fe63aa2201c07d08052ea604d8ba8960301f45804ff9838a45e27f9c65f21e928561908a149fd71d2487241ff8cc607fa7e0c32124553ef63d190ac997f19b465f4f4f8ba618a26c7c3af1b1d3c6e1989038892f125c4544d918ce236423b9c8170ee53c061db91829df30cd48264ee38f423faa667c0a1199d1c560d987149d5f06cc80c4e43897e3fe26e9cb2d19222c1c6d2882491cf0f5c4734db9992248544124db38dfe3cba6d2c72704561a6a671c7e50d22338a117c731045e453266cc6f719b1224e05d88929b2f19a437f86871aaf36cc34442718cd21bfc138868881cb316c0724a418f0e39242db49fd8d0e390c2664913843244b424e827e8b2330b410c852b84fe09ec186824081cb005c2c883cf185a23144898d5715aa2bb457a83570b821f946b9899f1592247c6328d0d00de04140728aab0f420d2c19889fd17bd039656a85c10bee13f42778a1f13c60d1467c811314de002c30387910f26) (ReplayFast.packedGroup 6 0x3b0e2e98e210be217ac7e587c3215d253e4f2801f201a1d3c807802712e2461c4028229074e253c2278ec294633f7c86b88150f3e28c46de9103186200744f2801f0036435480684fb0d4a3f8a7fdc79f08e20f0c75c4feb89f608a41d3810f207a32e27f1c8150f3e0d2c1f8897f12d208a471c4fdf902a193423a8eb29f3b207c1a545a78b4e1b227c7c09d012e0d045b1cb63082d3cde54d8aad215229c237ec2970dfa1b6a779cb430c463bdc02580451ddb28f429745038b2a019c31581811cf2140a76ac3c70ea53b3e174840e9d6b41a45714d0f9a1e461a74dc66b1d1319b404c4e798cd619b404d4c4d86823132732cb870fd139763ca8791053a35da72ac7930c4938ee5a18299051e158c04c4e318cd2405421f85510e0234926bac3d92461358602d827e9a873454343857300fd323e18f8c8e9a2b1a2c16786868f1f1e3c0bf8b4322e2025a3c7c09d013e1e3a689c3dd12cd326e08083688fd725cc4a187eb12e12cbe4eb8a13148e2cba63dca9915560c7c54c8aab14de30e61d18d1a98630f6440f8e309677206c6ea430f861e28d611b827c80cf19b40334a0d9d36105249ac33f126914ce29985310aea16e2463c6ad07a61642445c3c7186d1d4e19c847714691a763ef857b1db911fe2a68edc86df34543f342ab902a375208cc7a70026316c1558b89085a0f3c109821b06de1a9464f8ebd103e23143c89003023240e46a181810e1631ec343877d09c2026c3a941198436084c66c8a1d0dee395423f863d130e0464864447f92ee0464483436f85560f3c3d38013066610b41b28b8904362de41b7879f102a47a42358e6502ae344a1b7c2ab079e1e9c0098333085a0d945c4821b04262de462d836f2072040423f8acf18622b5c0368ee91f3111fe62d87a700260aac5c4821304360f3c199842d06ca0dbc81c8181020218f456a89e315ea294c5768ae712ee17046b98875193612bc59d8b511f310dbe2168333118e22e42b5846908ce48d4161c55722fe18a2155cc5b0f4e004c155881f05861e7c1b79103146211fc31e890685870aac75e8c5b0f4e004c161888b0d3a2a3c5678a7b15ae2a84774831f19420e844cf88b11a2234345028c1a8d3b3af431e869c9117207c352831907b2395c71d87910f263bcc7c78f368d3b170454c8ae715560c7c32f888b111a487467c869c85871a9462d866919b2287437b8fe30d120b0c74489a91b8e137477e82d7187218f48648a0d130d30e64838977141b11a461c42c3903e1a9418c8f9d1e261e1a15ad15115550aae62d87a700260aac15a879f102a11ac5068e57100e2014325874d1ac20b0c5508a8f15a22b3c53d8c31063e0e848c3800b129e369c90342c398b60aac15a879f102a1e9c009846b100a1c6431e82c29ac30f0c39d42c38b82395c54c8aed15ce2a1432f8d6115921aac1a5910915550ad615587a700260ad409d8acf15ae3e6410f8ee908ca0b0a15acc5b05560ad264dd09f19410ad615a863d15e90ad62e092010fca267c48f8c6511f23d0c64385f709fa18f45f485c115322b9c4588323063e26c459d8a6e8557316c3d3801305561e7c40a846b0bea11fc01b886923690aae3d380131cba0aac4e78a3f02762a3c5688a7b15ae2a84774872307420c7c3f28d75133e117422d8d111a1a42c428782b4918f231c64d4d759a2a1fa2155c63d0555326e33487010aa2326c8bf919680170f6c00548c78e0235d2155c5c118b61e9c0098e5d1532278c57a8a53143e2bb41ab8aab063e35cc3f28ac9133e344463288830c7618fc0378cf90bee198433186950226045453784d310560f6c005845b10961e4c1bd82ab1ff60e844638a849cbb19a43d0846506720f0c0728c3317e20e54023886f187210c46dd4e5589c246dc46b4e5388f638aa71acb430ac625c2707d187150d381e1998671053e383c87f873f003a05fc20a8eb51a7504660c085db0666046471a83610296381a71ac1810bb6035c73c8b42823303b408c80d69c1f1d0414e90fe90d317d400e916710d1381e2ed8ffa9b9f193471a4dc78e16384a6e0c07b00f21c5a618cad118622b526b6c6690666084c76a4d6980f2086c5b04d439a7601fc0bc90389a27394c3e34c9b8cd21c042a88fde99271ab41e98d48991b0ccc69d8e0706ca086c07b807e84d31aac1344c738e02323200ac68d002a1a225efc071003e293480790251b812d8e7af82a296772aac0368ac89363326c08489b09473133c2894a1d8d4a00d24d8c63b1d8d11fe326847f100d0dbe3cf8e5d102628c41b790c90c9a3aca466c47f10d117d62fa8341030235b2434c17f22e2210e04e864d1c6a1e3e2ac91288beb1d2414e8feb0cde1564370436f88fa4222172c7e90fca113c38c8ca681cb19bc83e4029822a493a009c02901ca2bcc56985c11572004c54b8875029e1464387844304e22bac5728dfb1ae6267c4ce8ac71a22319468688531e8604141728331076e3c041b18c2d04321f243c987df24461b8c59d42e58bee13f452789df15520c9c22a8cf9230e2d441bd8a6d15060e7c02b859081cb00a47678ad28073205c01c8a311ab235a48724039902e201c5188d68806b19a44344029802643d41e7803918b61e2432e80e50cbe17d4682803515ea2b9c0148e6706ae357c3f286ab133e30b40e78c6505ca40540378657020a)) (q (ReplayFast.packedGroup 6 0x9ce1558273019e0e6c2e980cd0c4a188c2a98817135643ec1a1909112fa496463a85ed091e0c64249861100ba05721a1c5d3019a1894155925d2346205c3b185d30c4a20243a1835b1f0e31b42f581731f7e056c1a14553855609cc06785d3019a189431181790aa6205c23588070f22350a2a9c5d31dee4184611849f8cda084434442738736174c066862502ce188c15582eb093e154c2679091245e15c466d85ed21f61844139901523a244bc1e6805d0e2a05722a9c0cd0ba6188c312839b05d6127c00b8f8721da05cc6a187912382202a24fc46b168605e40bf91df17360cfc00e854924ad0e6e06685d30c4602844be809d1f0e174c0668623014225f4155925d05d611cc3b98625168605e471d8e9b18da17ac6a18fbf0d72056c0ab830d171a128c2b18b57173632fc78542eb90220e6a066c0cd0c9a192c15580cf05d6127a285c7a30a750bae06682ab019e0bac326864b08fe27b400d90d5003a342c27d897111e224ac3d4865f12f626044bc8b4b1c061a7c38c872f22e61f3480742eb819a193432582ab019e0bac24fd26d08ff1d1440b83110e210f9e3d1839c85d7033415580cf07ce1fec3f887950f22033432585d31e261df43858c2302f20bac2a943e7819a1934325881708d6376c40290d5071f1c6482d42eb8c9605e40cf8629141a27b42ae42d39586499c53f41a5867e007414c9167081d033615585d305d6470c34e81a5099e424427590f10bda059c30880cd0fe21e8c1848273871e0b4c1394309a02a2512169c32705a6292c50b89db158a2b8c576850b1bf2197c14182890226424c6eb42d3864e18841f387a90e3626045618ee51331034e1e88d48819b0aac2e982eb034a42442f6861121e2059c27584e31c42133c8e1869d0c9a192c23f80d302ee033400d879d00fe197433e867908e646f4184838f0ff20b4c20c849f100a353438c8a5504e60f9c89987f59c062c521f3c7a907ce25ec4c0897917a2236c5a58c5112920fd444e8ac2893f11cc34e87f505fa127c24c821f02ba01344178ac522662e4c34f482f97b62b0c77287a9105e145a5edc7a90e362f923fcc38f05020bc41ce8a550c42480a285caed152a1ea42858fc08c430f9c20f862088ff39ac5cd8dc10cda32d20d2c2ab23860bac2e9925d18da17ac308815702b603e40d287f10ffe0d0e2538f650955069617585d318da488c32581a5004a19b42ae879d0ae6360a0d2cc6d0556174c2f5861101de03e484c82eb2446470c34e8b9b0ff219ac3ce8d4306861ae424081a485d7192c155847f0d3a0bac79c84e309d643c45f0817900fe2e6c10891670cda408a5cdc971004e25bc82889768d3b2b945758af10dca328a175c2ab0ba62e6c3d187ff0fe21e543c88c6d0bd61844077815b02ae192c282864d094e12ac20c82eb003a1fe2175c2730ba6497434e830d05d20bac75581fb130207f45a58f1d22a52e6e63682ab0ba617ac30880ef00ce2e6c3fc8d589737174c03382ab0c96141423e869c8ff3193432589ed19a91a7663685d30bd6184407780991d362e6a23fce770556174c6ca87f90fe2019c23f84cf1e72138c5f08971004e36744b7447f8ba631b42f5861101f203bc48b847f0d3a2f6c04c861f16c52d664088b5899ab402c86a4ca3958e2b941368aea9737174c266861f0a9a06dc1478b9b00fd0d0e01184e324ba0d0a5edc33f1cf92e362178309094511fe48b87df08fe1a7252cd0550bd528561d18a149463024c1ce41698ba605a24f6c64b0c9a007a4b4c6051a25233e2e9864b0e8e155c798862b0cde3e42421c8430bea174c4678c110cde192c3a38f30929f006c00f80449087027c42148cf8bea373c4b48c110302233a4a1c0ef0bdd23464c88bd118ca228c74c44cb8ba617c491180ff099634222b0d0070825154e2e98ca318d90aae40a879f11a20084155864b100616548c042ab91a2154c3cc865d055628c47ef90d7102a1e7c00d847311ee35d44028e870e321d341778c4d120a29642b049058d562e322b0d17d23de3b0c5e68561244e188420f8905153e2b0c69c9210920b24142d58e16920b1b948f98a7f1fd629a2468c8150f3e174c48288d10aa628c47ef90d71bba250c744866b0aa5250e00e8942855720541558b58928720543cf801f0e9e403c4028e5708d6253c193893691a319a42a9cfdf102a1e7c2e9855311a20074482c64b1006165431148d18f3e20547ef855311a2174c3ce833f1b2a07b419a80211462435c239880505de250c48286890d16370492c8d9e92873f2c07f48d191ee007432589ec8aa71e7c2e9879d0aa6034c7e685d30f3e20547ef85530f3a034c46880cb160a435c00d8d75120a43c478a49058ba638842f848d191ee006c467c64b17b5154e2e988cf0c96026c2a98622919f1e7c2e9879d1fbe435c40a8ddd19aa23dc00f88cf1cae250a467d00f21ae4034087831d074e08a41bf88cf11a22d2c44689050d5643547f584fb0f1222d2482d00f21ae403408788150f3e2f343e283430c0211ac40290d50e3224126eecfdf102a1e7c7b08471078620147198ddc99ab28c47ef90d71fc60f6467486011aea007c806900f21aa009c66a89709aeb0f6440a879f08e635d41868807095606747474fe38f3e174c3ce831d14623f7c86b8815129e11cc04c880505de3b0c5e684e31e29) (ReplayFast.packedGroup 6 0xaac05782a70266005c01c85d3034e41cc31186250aa205cc0be807f1b76127c4ba41a78072174c5898039055602bc5638aeb0b56141427d89ef034d073e6dd9040834f04cc153801700720aac057926d0e92073c0d38af10cd22ae456385d30c4a3e1c42484cf04e21b8c2868a971b5a438a153c0af00720aac2fa82eb119a49b2138c669109236ec342817720920a9a057c13300720aac057873d019e09c41a186690dee336401a81cf0d121b6c47d8c7f109202921a1c5d3054b41cc31186250aa205cc45f922084e30aac01c8133202201f41cd40ff84363d02057c0ff055600e40998343002e11fc26b80af04e20d6c0d185050ba61ea44bd898112f22f446258b1b18a245a415289cb158a281c5578a9f09720c9c33489ef23ca1e542318a63079a44bc6168e3088c7043c1d582e3217d0a9615284cf20950a963d48981189645a41528b3713b6030a1adc1330072174c3d18cdb06622d5472291e5012e1b440be862a84e3435400d801d003e13ec01385ab0f522604625850d099e3e1a057c2ab007204cc07f8343002e09c42e987a91302312c05784cf24b90d0e07f80390266404421a807d066611ac45c42eb8e8e155c5af88ce81ff123c1758133002e11fc01c85d30fc6135c07f87190686068c3d4897b13022f4446d8c4b22d20d6c1c789cb158a2a3455784b9083e438c47486e30c4a19a4344816703fa451c7e08f1d05c2118a1adcb4b15922bb427d8c0f0b56197461243438e32005c2e990d50036007400f8623004e13ec3d486d10b5630944c040ff891e135c15582eb0266005c23f80390ba6336c3d4897b17a2160c23a880b0f220d0c07f8a8d06b62aba07fc7a91302312c4bd8bd10a0a16ec2e980ff06b62a542d584fb0a1a133c2e985410c490d6e87186e30db241cc3128551244103fe3d48981189629542828ab715162a7427d85ab074a143426780fe8687005c3d4897b17a2160c4c08c4b14aa141454c80af1556133c1d280ff909a174c3118625196e31b42f583430aa20d6c0b984190ad603fc0ad92210596128a2c1cd0b120e304480791f721c63c7437181fd1e5d135e01c85d316250bae09982ea891f11fc0998039202201f4235842f0f1e10ec45c88cf10861e542a990d5074a37143d6871920b111fe23f813300721d24239880b0f2217d404e80a10ba641cc31186251f0e15442c1884888ff04cc01c874908e6202c3c882eb19b61ea44bd8c2b17a217d400b82d50b1611fc5468aaf07de438c5b986e303fa1a2223fc2d502660bac01c84730bea02742db8f86834f174c7c384eb0ffa36ca099c64b0556069c6ac813315d6033c23f41338556069c56385ab007235642fa8ab909f60b543bd8af1149e286c4ef85d30bbe123c2868133099e497454b448f920223fc6258bd118a2380c49f84b90bfa1c944f8865a82670c8421485ab0c86190427d850d0a2a123c4c8898b132a319470189410bfa1c94099448f9062135a214c6612125069e01c82ab0c9a192c0d3873d019e205c3e6847f0e22403c4f6801b21aa007418c892b11e2030c2678428834f193432587a9130225e46258b4b18a2069c8b4848f13da006c86a801d149a382447880270b1213ec6fc8c8709e61c9480787890b9a04548ab448f834e123c01c85f50e920aac326864b0ba649742718583245225bc19b80f50bda1844718912e8b0715e46dd868501fa349c82491bc891f0aac0d385d324ba133c3d48981189645a45c28df9018604142c482a4834f1ea44c1894112f231444c08b4b12f62f44326864b0072160c5ac848f13da006c86a801d1822241c3208643125623c401d80271bf2321c27981a71c11123e01c874905aa160c5ac864d0c96184c3d4897b13022f4446d8c4b22d2162c24789cb158a2a3455784b90c86107c19090e310f61b8c043922912de19a405b86db0cf30a04629462194a20fe2247c0390b062d6416a8473091e16de2c584cf09c61ea44c08c4b22d216dc4bc8c51169635fc4bd8bd1170a13ec6fc8e03190e030c28681050f120a9434f87a3043e18841ce875723e9123e01c864b0a0a213415585830f522604625916916b20b542c585b712f231445a58d7f12f62f443a4864d170a13ec64387890d3e18843719229091d188687187d50c82190c54a84210b56332428a824b165516de3d48983128225e46288981169625ec5e889c714062adc545864109f637e47018c8709e63dbc0d3c5ab0e4a1e242e6865b1052069c6e9458b8f52260c4a0897918a226045a58c4b143e2b245768e0909f637e47b785ab0e4a1454099c65b034e04cc1af45838c9a192c2fa846b13da006c86a801d1822154c01d91a1004e13ec6fc87af021e16ac08a89791306380c4a087250e4e3dbc4fc455397be1e8c807448f81320d0e2e98a5918d90c261dd839681871ea44bc8c5113022d2c62584fb1bf213cc643850d1c06030c08a87890b06455a152c2a5154d09ce1168cc0819b086c386868e8073123c1558273019a1a7401c88170aa60d0c2e986230c4a497484885710bda0c24308434384e60aac54b82ab04e60334247869d0aa62ae440b8773019e2bc42e986230c4a0d0c0b39259245e25f4227858b15f623822a9c2ab102e1dcc23588090e8632ba247c0cd05d50c5618a821504fd0e6e23580cf102e0c5c40488070e861e542db8e6f0f0d)))) (q (q (q (ReplayFast.packedGroup 6 0xeac3d689791636314467c8e990f1a172c2e684ff140a2cfc585844f08a6235c68541c7815e1f348078039074a1eb44bc89831636314460f84e906b506a6057881700722e0439e85d3062211cc0d487851f9631b428f85ec835322fc03f830b0efd055625481550949031e01c84e9018e02bc40b80390352174446e82ab019e174c31186251646071c8e081cf202a35ba0e7c5b50ae63d543c3852f063201620e3c0390ba202bc40b877308d610b40bf87c1101212a48ef80590e861dc44e641a9807213a406381c6819b0a8c09040c7807213a4057864b0c9a031c00d874500460aac2e980cd102e0c440678e4f0aba418a066c023015e00e45f0855d0b6a15cc68140c7807213a4063864d0c9602bc01c82ab11ba06a44f6801d0096253c067852f0b6a033403f41a9818e237432680390ba207640578c6d102e0c4423984ab06ba12a2063c03909d2031a0cdc7a3090208e419d839c818f193432580af0072174c06389ed003a012c4a786a70a5e16d42ae86292002065c6364183878a015c18740c7815e00e48008c6d102e0c442398fca815f00e427480c7015e174c83986230c4a15440cd88dd055a01fc0c181a91f0e025c3388335041e0a546f186c6835342540574183813a17d40c1419b838e031e1a180af0ba6031c46e8c6d2446154407f807e819708dc7de40c78686031c326864b00720aac2e985eb0c06032c6ac89071a16304480691f706420a9a065c3430ba631b491180af0aa2156401c82ab01961e443f887a30ffe066c07981cf00fd066e63685d30bd6180c80090070132066c09f83df094d04fe3578fa0819702bc3a483430ba631b4911855901b200e42f586030556031c326864b0cd21e7418e80cb2002401c04c81db053648a428581f303da1b8c34586af07ca062416a87a90fe625ec4c0897913062f446158d7f1636314460f894124de3b2c23982fd05fe04fc54a89fb14ba2a2c54c8a890972330467c413f996e0d4423f82bb0ec2118c0d4813f0086010471c41a995563fb454e413f9bd604fc0d48b3e88c729bc7f68a60886b49146428a5c87cb2a5c55c8af11552285453643438c9a192c05782ab0bea21a46ac89ed003624ac47880af0bea1ea44c18c1f12f2314458d88690aa600e42e983e510863aec1a183ab20190f9605785f50f52260c60f897918a22c6c2a9835b80720e941a1c5d30bd631b430180d9201a33e474c813f0b9a12dc50284ff039a2c2a063c77b015f00e42748343018e02bc46e85d3002e0d6c3c88d430c450d6e2e98625034a3e1a1a1c03909d202bc0e342eb842e09da0e3c4f90071069687681bd101504ce1eb88c0818f02bc01c82ab0ba6031c2748b4311ba0d0c0e38623026614dc5728aeb1aba06945784133815e031c01c84e9038e2d0c19985d30c461894636817f06b601f421a82eb026644d21adc17f0ad615242b9835b0737084c80d435b8ac638d44bf8099004e3bcc32f871b0d5e3f3c4f24343922e4342175c47d1d150a663c88806818f02bc01c84e9018d071e01c84e90ba61e8c66d83390f3a140c3a78b431d3504ce050803909d2174c73c8b0d1a2a0844149833f0d5e1b1a063c5d30c4a2d0c0bc9000815f02bc0638133007213a446e82ab15ca2bac2e98c6d055a470c9118d5d15e214dc8f181a59a861b9455486af1a662a0c4aa8d0d230d04ce05780c705562b94575803909d2174c63692230a6e2d6457890b70dca264c4a58d32818f0aac0578d59007213a432685d308fa04cc2e888dd06660764156842d018e103a099c2ab015e356423e8aeb15ca00e427485d31ef231b41a186031f7e0a040998341141a106432f871b23862d7457841338ba600e47bc860309d231b47df86290556356423e8343053225d426291c3073502be01c84e90c9a192c2e98f7918da180c05788dd055a38cc8e18133244614dc51e82eb0b1206942978d430cda3a6c4a741a58d5e1ea474b89791636069455a8a69154a29fc1938d3e834b1ea44bd8853034a071c51b8ab6834b2aac5428f67157504ce2e980af0c9a00e47bc860309d223740ec82ad0c960ccc235842d16f2069420780c713da154c4f28027227a25c2063ce9b05d21e743f884a8815f00e42748c6d01b2174c7bc86030c963efc314853723860d6c23181330196031c0578a9315ce2ad45348321083e0a9e1d88cb6815f11cc05787a303ca0e74153821f0f5a26045a58b29152a2adc23f9104815f02bc23f865f07c911fe5768a95083e2ada1f2ca550f521c6c4bd897910a62c6c69986c90dca2a645378aab157649141f28b3e8267174c2748c6d1ef2180c7df8629200204cc26580791b821574627868d004a1abc10e44638ba600e42748c6d1ef2180c7df862906b6470c17582ab01b21934325847d07360d040638a0d083211fc057c0af1526118c552447f98123532057c0af152a2a9c231d24522b102be6308bd1185602bc4a49245211a2aaa1cdc4e906860ba414c828f18da174c7bc86031f7e400409990070132066c24484a313fa1abc1ef435b8c9a192c01c89ed003604cc2ae4343989a174c2f58c6d0c063efc2b042eb898a39d2153c39f1d5211cc1cb427195763a4c54c41a780b214ba099c07b09ca4002057ca93152a252454c4039807202bc39e8133054e005c33486f719b23c4c36d817d8d121e0417480a4815f) (ReplayFast.packedGroup 6 0x1d2458f41a991660a2a034c0691a31068e37586ed1095066e3d1847b100d031e00f801b003a25c2057c71b1e8d01263c88014806f07548794005800a046400281a9002602bc0cd8049034600dc238819b015e06a40e780490e8e031c0d18803006e12542488017089e155c00281c70cd226b437080a5016233cc13b8c2d1d521eb44bc8b1b0c7a48b20e3c19b002e031c3a381a3006e113c2ab8abb15560c9c8f38a850cd226b437080a5016209da0d1c7931205012600281cf035202bc063819b038e1e8c23881ff10161c6412380170c7a2aec4838aed0f5225ec4c08bb118562d2c132804903450996331850f0d362a1410f907312d5068e54c863f064235fc0d18a1f13c6294c31d9073219e36fc537923d076203847e38d1b099e0aac20d81fd1c8e3d62123c9cf147e2b5455890c915a21ea44bd898117a230ac46d8b4b0c8612e44978247151e012666683b704e60122123c87b0346282c4e786130642107c83990cf1b7e29941d88ec516e620940b681df07f1071e00280af0352073c0e3819b018e18f4123420f906219120e3c19b018e19a400b8005048e2aac483876d03fe0c0c3ca820f038e1ea44bc8c5105362c6c4c08b4b15762aac19389e314a624bc132904c838f2bb439381c68607066c00b87a912f2314414d8b1b13022d2c55d8aab064e278c529866910161c644978265209a0e941078a990f3641cc8f2426595562aec22881c6848f273c51f8a0b15aa2ac455090c9034611d40ff8ad10f5225ec4c0897917a22d2c62884b904721c948ba42399c9624bc660823883ff205c13241cf8ef602ba0d4c46b015e06a43c98b13039e066c5a180af0f1e00140638c148353073c0cd8b43015e1e3c00280c7006e3052057c0af2386001428c40afa38607fc002819b1356205c30981a90c7a184c002819b1356205c0d48471015d07fe12391c3000a184c18181ff06110c46473830b83d20902184c19b002e031c0028ad51c4e2a845588309061629ec50483a90f590c2e18c83cb175a30b41204309800a2a841938817151e0f8c3d68fed12f628243718c2b11ea29ec81a8b730b7e07f4311922f0d1d0c0e0d481ff8c7a07fa123c0052386184c0cd83030c7a11ac063819b15ce091c5768817100e20243a1890702fe3952181c46b1c4e2a8409d81a914f6205c1d488090f5a1c645f142fd954e0e9454a42d584723242156c16d07f10aae74a835108363e7a0d4c1a915a9091e31e824715550a9e16082a2854b08641e88362853713fc78642478f5226046bf871b048e17044bc8c5116962df44978b2912f62ec45f48c3484e70cc408e830884e31ba4181875a84733f9c412420f87520e941d58a851532034c53740af95ce02bc57641ff95ce197c65d87a883db2d8410b807e83532b3c51f89cf15a21ea4372871b12f626045e888531afe2d2c8dc8d330eb61d6449786410c860adc2bf8ce48337193432580c7003a27b400d8005019f470c8d940c7800a0464067863d018e00143bd85f50026033c0f685c114a6278c50f8abb0f5225ec4bc8c2b18a23c347a184ef020a066c2c481e503522a6454283211e5223d43d485c10c7e25e462886630c7636e20f6c0cf018e17d400280130ef60b5431e81c794a6278c55d8aab064e1ea4014c5c112f625e447a8c510cc63c340148f42819f031c2fa800500261dec16a8613139e28fc5058ad51562033c56887a903da25ec4c0897915422f4446d8b4b18a2190c3d184b910f6071c27f8b69041e17e42df8cc103fe333454741ff83b600142fa8ab115aa1d2487186e3010e19a44c386db067a0a0406581ff14f5083e08280bf035e16248a38a8e838f282c4e785f70bfa1e2466081050d3e07941118a7a819f001406385f50ef62b5400984730e92205c18880cf0efe1e14371859f038d07b619387a912f625e44c18bd1163631444a08643106212e40f684ff16d2045422985f904e60e0a0f6c5fd1d3204546f58eb6835317043d4897918a202dc7bf8099123a133c42640c7800a046400280c70026073c28c40c7800a11cc16a80c70e1e1d1440b8311019e1f34727877f0f0a1b8c2cf81ed03e60e7c0d487ac83e712942558efd202a0b440ce844c835317044bc898318a225047a188f91e1a06a42e08aab09fe196c67c81150c7e0d7a0f6cad5038f1ea40d4c97b13062f444a087d50cb6106478c40c7800a11cc0e391c31dd64364057c7a912f626044bc8983169631444a08f431e1a3b2c057865f020a2ec45f485c111ea031c2c4863d04e1031e628861b180a031a057c10517622fa42e0863d165206a410f80ae835306a455540c789fa031a0e7c8111ba9071e0028613139e28fc5678e2715a21c6c3fa84ff09fa470c56a87a90dca25ec4c08bd110a635fc32189490d8639c432082b719c906a65be8c3b1651031e54e8b7d0e6902be3d18d8480733bec5684005838e06a41558039015e031c5c0873d0ba62c4c31282a524da073c75d8b23102e1f3480a80051012403c4f2844f08d6479c1938d0a839f174c0638b130556071c0d480af0e7a0a943b18907003a18940b380cf234a41cc60888170f9a2024227846b238e342c81a86e311c1071e0d48773015d06a615580af019e031c325864d035235644f6801b003a23c449580af055600e406781a90e7a1f348078b810ba6071c6088ebb201a)) (q (ReplayFast.packedGroup 6 0x29340388dd9201e00147648651149a0014764801f003a006c09986030c89128630390d512f231444c08b4b12f630ac52680711bb2403c0028ec90486012c936801f003a006c495804511e200ec332900d01220f5c6088e3d074a193406c8351069e07f415d815504ea39047588b830926128427e811316a220244118cc28c9b181c32690d48ccb25e4628900f000a352c764464d92f2314452680711bb2403c0028ec90c9a19466a5900c8c9b29340028ec9003e007400d90190c89181e4bc8c51000a368c76445f590761a822a9ceff1d61012e30380051d9217d486a8553003a007c00d804b008a193429986010c8919362fa86ab21a9181e00e801b003e154c01390810e4642042fa90d50fca267c3268d0d0c0d19362a9801d003e006c02580450b82261c30086ab0a65181e49785f5003a006c00f892b11e2293403887e510ea267c4ce891f18ca17e4303869b16a225fc5bd87a118223b0447a8937063a11941ce4607a1aa154c00e801f0036012c02288f10076293403886630d5614cc3038601201a261c67c89b112fe2dec60845f5803a006c00f8553004e17d429590808beb007400d801f0aa6009c2d58155000a3b246d189291afe28644bb880d1b6a1f6438c8de48aa7154c0028ec9003a007c00d85f521aa36f432245f58aa61e7c35283f1182217d48078071003e007400d80450c96279440f89c1124240322a9c6a500e2007c00e801b008a192c2a98c11079e42044f285f507e21e443c987950ca2435432683170cca046474e815500fe188c2a887ea8ccb435427d85f5201e08a47648da312522d2c6d486a1018e1c6437b8a1d0db2266c888465180e2007c00e801b008a192c2a98c11079e207c3e78b27120e18048cf464d80e2007c00e801b008a192c2a98c11079e207c3e7908113ca17d480784fb0c9a25344468da3126604643028e99201919361148da90d42031c38c88268c971acc5e245538aa60464764801d003e006c322c62d130d154e4f286450aa60d7486a45538bea403c40f89c10aa64032322c61b21aa207c75f900d13ca17d44e0900e8c37180425e45f58f4230c4526807107860e4c23887a117e22dec8e545d186ba310a2ddc09b012e02642dd81d1004d16ee27486a7006a338406345b7903a38322c8c5cb0cca23d22c5c01f003a006c6058ba886170c2c13f4583866235222bfc7950f2603f480945758f420f1c4b345638baa15122b0c81f0aa718141ed86a50f9d15260028aa315b62b6439e87cc8a83290c0028a568a5b131c603452b8e4624ea291c5c91ae5147e7488af48a33148c00285038b82388a27ccaf506ae1f9226bd23300fd132e30285d71285132624f807e898f23fc6288da2898b086c03f435583fa0d5225ec81f183912063168ad488ff199c47a44739b462b1218aca9d151638e4530430d8386055212fd08f20e1052656b85230bc9051e03f89171c250246357809081a71e643cd84cc8123034c22184810122180c303814707ae015c27c8313061a01fc23980ed02ae0524593831509b233fc132852f098e11fc8ec825f097a445c2378392897b204423a84a688ff0cc41ac852a88e7110c0a383d700ae31c443b8bb9066e07541328b26862b110c2bb87de84cb136400f850108fd034e1eb8057062a099423980ed0d5e034a239c3d708e512060a383d701ee075c43b4315828e0f5c02b86af0b220cc4237905d1a910c461eb8057062209f2132c05707ae02443038265062a0e2c240807118b912060a3805707ae0574186844d06c2239a18ac0910c06118a132c05707ae02440ab82648123051c1eb805702c2120407d809109ae13142318119071612f429885330aea0c5403f44c5828e015c1eb816101da132c09981d509ae132404880fb0096131c262862308c5135e02b83d7028e058407d848109ae04641c58503062601fc2d7850b89ce14d2281c14700ae0f5c0b080fb02320e2c27cc21911cd135e048814700ae0f5c0b080fb08c5034e2c88e790662034a265c05709961abc751446388c612ec56a44cb828e04cc0ea81548993082c790801c891f14040aac651000a195a048c48f028e015c1eb816101da03ec2408149164e04cc0ea8501003e0c340aa80911b4105560a3813300ae0f5c0b080ed01f612040a48b2703aa140400f81e5061a1324263844302aa204440d87a5134a015c1eb814702c203b407d848102922c9c09981d50a02007c18684ca891f015c1eb814702c203b407d848102922c9c221848f00fe085418984cb8d5e239a247c4d90a6214b435a85af214e1f7a240c3d701ee0f960eb88ea871700140a741478d5e051a0a4c20b066a110c88a414787ae015c0a3811d0b21051e1eb805704ca05241eb805701da03dc0a383e5249a0e2c2988501149a04a41868a348717493426c901500fe0c4c1c5447f8b5e14ba23ec7a915e111ce02b82648293015c1eb814904cb2fcc132446389763c121c5c44d04fa128c1c58240889b028404e830d04fa024425143e58252082c11a827a87bf0014328880887070f3c74e435d8c0234f21a1c0fd07aa18146b3816485df0d6c34380a105de0d0c3be435b8d0e39243c383438a3e3c4a184c44310361f6a181ca9d21c62a22155c795000a1b840fb8e8119e6028404e8f4c851736dc6d842658d5e1642123c21b0d11073e00f8b8e838f) (ReplayFast.packedGroup 6 0xccc20a478f8f2e1b6c2ca86de8f0f1b6c37085730ab51e161df8bf08ee711dc6ef477181f217b23b6c60507aa03ec0b044c995ae181452283db15de1f2c2e88ad70c0a2b2c3c9877112ca379c3b68ae90bda03bc07c85eb1eda13ac6dd84c912e51dc63c9860509f616ac6d5850d099e17aa3b6ce910ec738842f545338a662b5a3abc5df0a67046478145078a0e14ca3a7c7a111151cd607980968e2b0c7c61c46d1a0e62d0c04b41d99da607622ecc5d911351b2614f8eac8d8f1ce422b87e68d3b175c2ea80970f2e04fe274813e8ccb1a24343821b09d601fa328c54b00350bce67982f30c9b11a400d46458bb6176404b46078c5a2a8a2ddcaa7075629aa26bc81b1799026638e8aea812f025c04c409b87963a7480a84d68133026c04c801a8adf15bc36c458b82e618a2185c6b30c0a40cc02d830b04f915e6569863515b90d2e40a834a896b0afc18d44a18fd22dd4758449b9b522d3403844398fca0b9c3f443818d5a23120e7c6af189d053e3d188048217430c56840cf879e2ed2063c5790bd5023e5778ae904da2b2a022c5eb0bda15e42b5403ba0de1a1a00fc4390fb9007648b868113c1006e0679081008a2794025926d003e007400d87a912f22e7458d803b126e023c038858b12fd01c61d48cd28077012c93680cf21021ea44bc8b9d0fd2007400f801b0076261c025926d008a279406790810f5225e46288b9d12f630ac49588f1149a01c422787e50e72031c4bf8ba92182304480686bd01c2363c63785c11cc62f5478640c7819e4204025926d008a27943d48979173a1f9439c801d003e006c01d8987125623c41d48c6f06ea00a2047cc11008a279400f801d0036073a01dc04b24da01144f280cf21021ea44bc8b1b173a26045a5801f003a006c49588f10076053c1d4822907d6023c3c5831f064e0cac1948d19182224dc39c9243201a031c415885708ba042c1c0408f809649b402289e5019e42043d48979173a053c1d4808f163625ec00f801d003624ac478803b11ea479c22d845f9be2256c1f58856829f012c936804513ca033c84087a912f231444c08c4b003e007400d8a4d00e225fc22f8791093611948608ba9201a1af42dd90d51b4613ec02789330a26053c78b449b803e006c00e897f009649b406790810f5225e45ce858b003e006c00e8937008a27940678b1c88bf007c00d801d12fe01144f280cf210229340388f35182205ac0e7c649126d05ae23290250739031e047804b24da1ea44bc8c512429023e2e685cb011e012c93680cf21021ea44bc8b9d1a5a0fac3f481cf0f4a113c025926d008a27943d48981169625e45ce816b018e1e240679081003e007400d892b11e22ea460885c90936192449990d5126e2e046fa408f819e012c00d801d003e172449985cb0b9a49b4840804513ca1ea44bc8b9d07d626045a5816b018e1e2449588f11a5a1fa40e7849b21aa2e040478fc91be224dc6fa897e811f007c00e801b019e012c936908111e224ac02289e50f5226045a5878912f22e741f585cd0b961fa424d90d5089e1f9439c85bf163600ec526808f096623bc7bc8603201a0ecc909897f08be2e54003449b89f637e434f81af096505ae0678ca12101033e00e801f003605ac06743138dfe19a47e2416b800a007c00e801b02d628644834279875225e458d82291d4e1144229832718a22e0c5008a0880a725e458d8229075226045a5869b0f160dfc1bd81af0cc21a842878c5117ba2274087811309a620940298fac82d7007c00d801d1cfa01144f2804b24da2934408870f0ef6009c063871b0cbe3f3c4bf84711a9904ce2e4816b0bee12d42a14045803e007400d804502662de449b4133809649b409990810f5225e45ce86071716403a022c04b24da007c00e801b182201143d483a512f225fc5ce8606808b30441898045026642040258c2924d90116025926d026642043d6897916362e74303900f063e2ce400f801b003a12844bd893319ea30ac495804511e200ec038849b039e0c64387814f120e1cdc13c8b6903fa0d342128888893704cc391908086273044025926d0f5a25e45ce8607201e0c7c00d801d003e25ec6158045149a01c4806831307ae10641a6834f03fa036413a849b02b9181e0999081003e007400d8c0b24490c4e00e801f003619344bb8645201a0f5c025926d026642043d68979173a011403886510c0e2c3c49b840f06263e1415146078266420400e801b003e40341eb86070ca304cc227908100962ff4936464d809649b409990810f5a25e45ce8c0b02664204025926d0f5a25e45ce801f003a006c912900f1fba191480683d7003e007400d804500e2103c32682a306270c4c16082748c9b007400f801b0c8a1284499840f052e007c00e801b233e05548084645a01a0f5c00d801d003e30442508933009649b409990810f5a25e45ce897b17a224ac478803b0f3219349128a110c8a403c0bc86511be205543f2863d0e321c8c2928987039e33f40634651803e007400d89770e1e009c7ae8cd1018d19360998c0b210119163cd801b003a007c250893302aa1892250c04b24da04cc84087ad12f22e7400f801d00361fa43f2844f244a403c5c58937094240341eb863112ee10cc303c9b91eb51286025926d0f5a25e46288d4a8267012c93687a90942181c86a897918a2))) (q (q (ReplayFast.packedGroup 6 0x31447868f430226452c5a783431306250458d898117ba14240958a4b142e276c14d84fd16160f2454a80911db62a040fe805304b21ce439043c995de292c50b89db063e18fc826845b16d20d7c48a8569208500ee16b860315a20f744bc8c511e8604145ce897b0792452c1e0803b01222a5422f8aef1e1a3284571848b156e10cc4c48b3510ee075c7ae448b9e1e3b0222fcad104d3001413441f58f221e641cc81f50f9100ee24583c107920b5c48b849f08be1e443cc866d0075127e3018ad100920e2c134448b8792122c07b8f0089170f2416b860315a209a4002883d02f2262222fc917028e01f48a243dd80920f4e3d48aea87930b5c3018eea85db0bb4829434380922bac1d483a51502024454a4115875226044bc805316962c6c6288d45197204543c4878b12b6319c59c8856866f075c80e42d7958a44cc0248aeb0256292c50b89db0f5225e46288da315b600145778c8709e617f43c485cd0bfe1ea44c0897916962e7434f87e908722d440d7886c80930124568811904d318b456d42158e32211a045c4fb0b92203a024c33701162a9c10a8a95063e18141348ac51496285c4ed83db21ae2bbc02487cb0d5a38845408adb074208a427d85c91b4617d4444892d18ca1ce46d3899f08bd01261a18aed007a0cdc30283c909c613ac86b8269158a1e4c10a8aef0ee201fc0248dbb0f722b8a024c049093e0b3410b82c1012e0b5c7bb43c9866e0f247108ada8793233c1a1d0d715de022c5538215152a0c7c1348ac510363bd46ca8ae324022b6c2e48962866f09a419b805d0996022c302834301b2122a1a1c337011609a402e84cb0c0a122c07c90d70116085419b826909962b145538a8104522a5427d8209144a36ec34681fd13522dbc36d87890e3217d219bc6050bd60f74302879312cd0856045860504d203ec08d8337042a17bc3cd85d507a6009a10ac2690116046c19b83d50c0a08543ca8966842b03ec30290e707a6085404b84c109be1dc403f4337866e08646c6411b81f60f54302805d068634c43b681b5023604a419b84eb1f722edc1b3411b8eda0f543028d31036a132c094408b8c0a046c265808b152a03ec30785ef0baa084c013408b868a046c26586050f420f243e5867f15de1ab47bb833908ca0e5410f9137011623ac6dd467f87921814674411b8c0a0f2467486050f420f243e586830c1e2a541348e2115b6172433f86ad15de002455b83390236022c7e8460f81f646fa288c511133d09a61ed826915b6174408c426987b609a440d88ce81170ce41e487a11dae3914045411b8042046c3e4408b86721e845128097230a0a7c3c786db0ea2183c04548eb81f217ca474c46b094d233e3188aec8ec704643e585d30ec523362958ac28e231acc1ec8c99103e0c64300830b01421c421e9c3d315f923066ca81188feb29a43fa8cb2913b196c6a08cf8911b105450682a285ef0bdc11f488b8e8e1d2400d453d8a7a3a82444c4fb1f4e321a434c397072a222471945c394fa170c53d48198f1a1e242e48ac114fa299c7f58aa28b67172457040d781ae025a08fc4750951011e08f80468b3b1c2440c87d88b1f1e7c40a90b88aa71a9c6e3414f86620e5c5fa81b503b10356754839f01aa053c53e855314ee001c3d184710c622a146a88c9710d1154e0a78a7d1d520ce423285531ffa222a2a9c39f1d5229cc1d88a5b08ca163c0a78a7d0b66167414f81f10aa516767548465029e035453983b114b60e7c2ce91a08b670bc414e855387261cec53f8105150e1cb42a9459d94fa08ec1c9873b020a0474543864f1bf2006c53c85b30a02154c38c872d0b3a155453f458f8042046c2c7414f94e60ec452d8ea9073e00140038a7708ca053c010811b189a163e4468392829f00147548a73000e29dc23280d50b1e366c0bc8c23029e29fc0028d55150d163e002800714ee1e9c20c8efd08662a14097858f1fd11df63c0849d0ef9163e371858f0ae2153404b866d11370e2c343458f8dc6174c0028623025a195c2c784eb0af5053e21d8087234103561cf8ea914e60ec452d80d5000a2f6454340d594fa29cc06a8795067229dc003814f111718c4542414f911620446a888050b3605540ea814e81ab29f4539888b18aa24f43188a851136001c53b843301a9226e40887a31aa236fc15fc8091009035653e8a8113120afc0e48eaf11b20354064862d14f2433453d488d85e208ea15fc33909460b2415f840e85930ce4767831a829f12ac25382ff11160b2418d890f205a22340a78a86911b10644458a81001229dc19c8433072a2a1472e8723174a29fa445c47108ca2a1c0048a769113008411d48698f9a1d0c1868eb88fe70cd43f9484987a22782421d09f19a100ee3e4811b22c200ec04b483b838a0552418c10f1a960e9c417c2291c3d209e336821c839b0cd419b8096828703dc1dd836481e303c404b40db875a050c0a081cd01b5208e759880521da20262cd81548fff206c72b47fd8f221e5464947f9898a0d8a3facd071a951fce19983371a4a12fc04b47f18cd21bdc76847eb894e12b4176831a86830d0404b47dd878a422a2c0c3b107462bcc556881f206504de5658aef0b56174c2c08c651b5629c427d81368b0336ac42a8abd083e0c841a780d90be2133c2c040f380fe025c07985ec8e7f1cfc3a0801a8fb7) (ReplayFast.packedGroup 6 0x2aac2c487a308e2071c54c83b10c5a2b542ed8a850bfe0e7411d81db09a60c0464145ff943e278c18e833915763c4442086911eb1176e27484710f4616241df869d0d5e37643c28e2b072e1a2c19e8a1104c23bb426645d98dfe0e34578801315be36ec23187a90b9225e4628921d01f22f5a0e3c0a1013a05540e3456980ae2bfa1c6c6ff002606542314337871a2b82176c3411819065637b86ff002601b40ca83d90702063431882c995b62b842958ac0832b1a745d1412595220024559406d8dee1c046dd806d024a0bb429d83370e060aac0ca800708be3dda0cac3c308ca122477e81950592128a2a1c04914d514ee03686ff0026147a20dcaf50c6a2b5a1c6cadb1c222b02092c2ed024a0aae355835d0c0213a45d1800b00b23e6a092c6f700da0cdc00986ff0dc604945768af506ae34d456441258a3e04940249226824b14ac3188ac080db01b4176404b902a1e7c47b8803100e1d1c23a804a80db04943cf86690a761814036879b0bae175404b82ab06961ef43e1841b100620144ee8123212e164c23d8ff085571d243a3838d06961e7c3de87c310d23aca036c53b024a01b43cf83370e0619a46cc879d16aa0cf404b84e31e2a1ef415587470d96141405942ab855620142aa90a28a770494265c815173d120e6438ac088371e7c04e8483100a202c3df886880db01b40afc6ab0c0213a402c8f9b1745049640a815e81a30344092415f8f3e0cdc0098dbb0dfe1bdc371890500ba106c75988050e321d1c36686cb1012141418681bf037202cc265815f244e14ec1a084168a7714ec5468a63155e2a7c53c841f074208a446887d48a7713ec7018dfe82bf03e4302815e89972b7c5558a85159213ec11485c90be9106e3cf8905066e004c38186ff0cd2113c86b846b11ee11d400d87471006164c15586e10f3a0a042df841b093f2a645558a8514de2704564441b8f3e24141ee892511b6106c5108c7714c229dc4e08a9c88372a3463b8aae87bb496c2fc8c87021e298a1e9c21303f50f265828e45012d0cde6dd870105da03f41c183cf202a1e6c7a2836a85db1bfc0098462831b2bb457a8adf0a462b22013c4ad05da129a009cdbb0296009c00981190ba6237407e83370d0a17b43ca87bb06cd004e37f80050dee004c5768af51a5a2bc2009c6f71b76052c013818d00261b8c00286ff06621ea44bd8bd10faa10644bc8b9d10420edc1278ed30fd2113c253418d8716063401380050dfe1bdc0a58dbb0f4a004c19b83c9185a0e7c3d68979173a1afc3f48e8308aa0ad21e4c669004e27dc0a580050dee025c2ac907301ca399c6828e80866f19a42e98337160a0f4a009c00500262bac57988dd09d214ac563424f800a009c0a58dbb0dfe44742e9833711ba03f481d868516ce17b20c6c0050dfe1bdc0a58af515e2483c09bcaf506ae3102013c0050dfe1bdc0a58dbb0e021b8c01381371dd60624371818d049e1ea44c18c1f12f22e744c08d7f12f62f446f78af5143e2aec56a835713ea3f243ac8a6f06420ec40158fc7083637aa0c6d11d031a1e9c4109067089e0f241eb863d23990f2637181d703e6129c17f84191fb106363d388210dc62bd41ab915b0f5226044bc8d7f173a1d6c3f382ff07ae113c0f94137826e0634002923a831b00140c68abd0e460f247fa8c288793001407c8f6308bd0636002818d049f34b454d413795da0f2455b4027800a1bfc37b814b0dc619a409b8aed15de2bac55b8a950232438c2e9833713162e7424387a1049e30cc0134137829636ec09b8013000a174c07c87711ec61814563852b15e504de09b814b002504de00286ff0dee052c371813715e22bcc55c8a970e4634bc87141378ba62e8c00283dd157a2bd454d90e3026e26421eec5d31746001424f83dd08bd130657a849f86ae2b246af8e8489171154470445f957a14ac55743dd8e46174c5d187e5133a26845e88d7f21c6332c54643d38ca6025a1e4c18d152905de0bb809686ab30b40788364866f174c2ac84e320c5093e3d0853a8297052c19b81188297052c19b824f066e052c00286ff06aa36ec37183d30792399488e43c982f21064364800507920714161865687a736ec0bc844f07a60f2620c841308221b3c1e443d382961b8c7f443c98f3618a219bc3551b7605e41e4414b82961bfc1aa8dbb02f21c04578833715aa0f262e986291f9a156436783411076105a19bca9907920f4c55583a50f5a25ec615863b14a6278c1f08189066e0aec4da433795322aac1d2831f18f60cdc1a843d382f212221e4c1790792122455543c9863e0e947e387ad14de25ec615834f066f036419b43559b7605e438086d11dfa1b220a5cdbb02f21c0c3808d3b06aa1b24367814b0c5617642ed8096829736ec0bc87011a761b241998a0d02960b0c00d43558cd231cc6b543438b822fe21a0c33f068109a63ef868f08320d520d8c1b1152a42d4577844307a625e45ce8f851bf506c618e8321156e0c7c5538dd510222bbc4c4816708ca3ff4219832506462bac3c68a1713b61f7c13486bb0e0a1c1c6fa843b053a05c40ba8adb012e006c257857d1056243462a89310c3206c42a142698dc60a0457192011d6a252c4d08ca080770b5c3018ad104d200ea14dca4b142e0d7c4ae403b80762a9c1ee8979173a2bbc5c58ab705ae180c568804915d6)) (q (ReplayFast.packedGroup 6 0x682483c66b01d9162e322819f0b16156406b490581de17ba481c185244603247e6855c91f70b340cf807e918703d48fe48a9841a085c03f817718fd1f1608c84628993046426484628f67331c56c4561814a028472144c99676132429dc0070065132640d88a8821713240478f9702161f14264c10b09922a6c2ce83cf0ba2240a264c59d02161324300911c89931ac440f80e8870f0d043ce410b950e0e1c2648a9b14e22b2c08587a11d7a2bbc047852d15c204642e98ccc899314cc264808f1d7a2a1c1c38a711596270455644c98cd22a1c1c38a71068a2b2c26488ff18a2368c085919b15c2174c6cc44c9870e29c45658a8709922a1c565838714e2013c27d8a39143913266038aee870f14cc2b08386898f138c1764387870e14cc2ef811b011e3e5c57a8aad15362a1c1d0919b098e1324565831f0c0a14ec11484fb11f619a417684e3118513263d984c8898f023c1c38aad0a66046c54d8a8707422b2c57785ab063e18140748ebf0f221e4c29d822909f6230c2678e210a1a131c57048c38bde1a3406c81fd13520d4436d8b3111850e1e1c3853292072bd456b81190c6a2b82462c4cf19390e1e3028387118a23ee2e9851e918b3b5c40f808f0cd218146cc903f2335042e556810b0f121e347f5410b955a043c27d8229116a3eac496878b1b4e042a0dec1bd0041156e36d86df0b2a156a23bc40f08f211dc00d47c5a23a1f0e1ae800b0f891d5e6658aee811f1d5c56b8c5b0f861f145748aef15ea1b9404747c58ba20f3c1ec805905551f0e5778c5b15ea2ba4372808f0eae2b5c355835d08dd1c1608681091611125e40d83cf0886129424b84ac8b6716cc44e446f87b61f0a085c349155901de08580770e361d7438c88c511e21c14227879f0eb220343e3800509ae0fb41ec846e821701dc3ae88c50f3e1d64478880d0f8a0014302810a918b01dc3ae80050e3639ca449c3cf11891fd62a18adb152a2a9c72d8d4a88df2a4c53f8ad9154a0e8418f87f482171c6c085862d15b1053e198814f112611bc0ec475980ee1d7400286ab00ee1ab438d8ad90eb218b456747598eba1c6c53f875921ae14b453447598e362b0a03bd20100ee2a9c9008aef15c6197c38c858f0eb200ca03bcaef0e321e7c238807691e32bb438d8ae68daf1d7457745d78f420ce407285d30f4236645aa86d10302175c3148fcd00363fe436b48ef91de283431286290b26006a477c17f1689169621285a51e4d22963cd85ea9127110c013c02706c5163645284128ac7158c1b3453181ce003444942ab89d21aac30085350a62163415548eb8e5230a246bc5d311ae381c2a886fb0c52021c0c045638ac60732225c44911d6245c07e844b0be21a1427187b891d723bc4758bef108f19b442348ef889217c4475c4eb132d23863cc81cd11a3138c34648cf8d161a3c336866b18461c3421881751119227e0cf841291330b14209488989f622d448d483995122a3452e8feb14e5038653380e1159914964c8899f1be21492413c99d1941203e39688389007172473147fd87763ee23e7c21f0c951d3e40f8ed704da1acc08d46938f5225e45ce87e9035e37e20b0c0ef02c111fe194847e88db11b4237801a8b7316e40dd80208b7339340dd8022844b1e4476f413392f231444bd88f30b9204cc7b8800f0449117e18f83a5084e39420e0c1c10245096630290a480671a4c0198a7704b20f0c75e85d1156e200c530845f155d0aae27490a70b72313c347807d104d096615583cf0ba22abc4018a6104b22adc0198a7708bf203c22f42ab80660aac12c8ab708be205486b8315155e00cc53b8a9d23da2a2a12cc74f1516207c352803314ee2a741148315155e046c27d8a6123aa0e9c0278d45113e23fc1f882590a261e44673474f8d4a00cc53b8a9d103e09b453089c1155e0c561ae890484db1814522403387b200cc40f85d10702117c55b40338ba22abc01986ad186e1f3c3cf87fd0c0a016c27d8315043e117c3258ab680671ab43d08575078e3b8c3a78969155e016c27d8033157a22243cc80f509c61a1c371838d156a3284136899f156e34343bb8e291835222655e8aaf09f61e844368ab5032a19a45a3868690db32844cf8c651a1a17f44ec8c1a90d3160c5f98c2d108f19ac04b480f800a14b455948079d62041475c4803900616743528abb148a18148b748038d262adc1ed90d70ba2117a3e1c6050f951ef66d18aae8d2b1e2c34a837e8f7307341b4478f88e20efc252444988921dce10981848ee336ec332416f808e05bc06b4759800a2b6c2a185c91a011c8617b89e9047d1c1640688468d9706143ce46bf8f16256a33fc5d320c506960df81a482d70db40b5465782f63e3a329c6451ded0f4e19a83d282870cc40a1462b8ba63aea2ebc3390ee50cf62ea8f6c830b175419e40f58676061204bc0f5012d05d60ba809682df05bc04b417b82f6025a075c0eb012d03be077809681db03b404b41818302025a19ec5d7012d03260648096830b0cf404b40b7816e025a011c023030900860108184824700840914129804204a22ffca8511322b222edc20d04ea09dc357805a8bb33784665447d8dfe004c37b838d15e217645378adf0b922bb452989e31b760624371866908fa25ec4c08979185635fc5ce8c5109f23904758921d19f213bc082810d0212) (ReplayFast.packedGroup 6 0xebc1d280d51546073c23887a315820e3c40244cb8cd2274c5e8841f21c615b4371805f11b630ac1908b73069e300415e80bd09d6138c648855b10f619e21f9c00517a2107c3188ad90cd2190c4e9803d1d4a1f4423185df21c615b4371805f11b630ac19088f507e62dcc1a78c010b4a020c26784e9109e212c3798ac11166218c3d585ab1fee14c21f9c00515b219a43e88463068a0ebc06a81cf19122b02044c6170b9e077c7e040518c621f440028bd1083e118c2ef803d1d4a438c2b686e300be0d144e9864301120ebc1d880d5102e2b6c4a486f115b22cb442587a90cd221144698981039e01446258ac10b56386a044cbd1000a190c4e987d1083e118c2ef90e30ada1b8c02f88db18560c845b9834f057a213c4258c911166218c43d881715b6252456c85310cd23b1460084eb09c619e42ad4083857a419463c403d810630ac044803d000a042c08c860514e20fcc047858116e607f403043f3800a04643028a7102161ab420f838d0cd2005434384cb03fa2ab41d18dc2807b18c401e8aa301060224748879f0f4e1f4423186051b9a299c40a8e57138229f201ec0830fa2147c20f83f30079132e27185e711850fce5e883c3070211c440a87a1129239cc0258a2907bf20147fd8747061900f675e803c83f70a040f88d8907e5022604480830aea132c08540e9814202741ef40899856107c1908083011233bc0858ce9073e0d3c06c8b7303fa2e8440a80e9000a017c46d8bd10fa2438c15e856d08c63da441985f30bda220433a879b030a1c840fd828107e60fe40d680bb0eeb18c40b64089810630ac5e8841f0fa20c843c887930f3e042c35690e30dc61a240fe835301b217b488e40838106018c04481fd00c20022044c0830d4a2f4420f90e30dc618c40318c2b0642370c1a980d90eea1acc75e826d179e02245334775873e174463684eb0d4a207c520831900111ace75e8aa281130e8c6a94085811205b2041cbd1083e1f8c87186e300c630ac19083e10c621f0c00486ad0592174c46c85f109d6138c0418669049e1a247338d052159020e0318bd1083e1f8c1f086310f86020c00486ad0592174c1908c2b21c61b8c46c85f111b647cc6fe816721e1020e03187c3083e0f845e8863121c61b8c6158321068a1e841e1808315b63ddc2e986ad11b217c489984e301ea02044368ae28107107c5e8863121c61b8c0318c2b12921f8c3e1841f06420f8400486ad0592174c46c85f109c62334040c6691185018e08c84ba80bf1dd451f889b149e029c0548c2b0642243c4818b730d4a3af41368a33144e017c0878cb12361018664c86b307b20c6430286011ac1017e0fe808501060204031805f00c2295c2a0879f1b7a30c451d8a2b0fe2022c597490f9236036444d8a4f0eea28fc5e88a4b121e28cc5258775147e226c5278c2b17a2107c87189490dc6291c334891d16e607f400a8631148524761d083a31456289c3028b6b12d1246e3ba8a3f1136293c6158bd1083e0c841a78353073e07f44818a4b121e28cc1d083a31456289c30290e30d5a259c37187910d11243e20f863121c6252452186e3148e174c33480871185240e40f890314ae00248198c99146618141d18a2692071e7c86b8c31144e0eb4515489b8f4e1dd451f8c2b17a2107c19083e10c62290c2e990e30dc60e2c46c85f1099e226c05480ad0762289c7b18a3b0cb6317c70e48d981b20d4c0fe80150d1e19a484848a989f61cb44e2489b89d21eac4c08c4b13091dd62ef863514861dd408c8a4e8eeb1704190841f0c6a2f4487186e30f4e290c6158bb10eea03741a981fd07163cb43474775864223d45e890e30106020402f88db0eea21fc457816d016a3f023bac32111ea27ac4d783848ee332c4858475d8cd606023abc18108291c5e002838b02161ab41c5467f955a0ea454346538c8a194c79c86288b2f05fc5a041a7866245020abcaf502ae469c0d3911d0cd21b8c627838b0a3d069e0ab8af50fa6069a127c669115200520d3c15715ea469c33486e30a3e005488e81fd15ea055c8d38aef15e62b2c3d4897b0a3e069c7108981189616ac2678517185619a437886ef0dc6295c4f384e309d6165c12788450c862cb22cbc1fd009e2a1c7958217041a2a6c03f83b116e63c740bb8abd09122ab2127caf314e20144121824f1536466c78e8df51559093e33483cd039a1dc42208fb8834f19a4371889b0a3d055e46c8af30a3e4474636838b0eae069c1278157122a1c5c3cc866b0cda0b441628903019210520d3c5d318da1a1c32e866b0cda19a40648ae90f521dd43144157a23a236428f85d30bd6055c5658603071631b42b985771e9e19fc31182f31f7e165c5bc81a68eaf447428f815715960e2c577890f189e093c3ae42f3825a055431142dd8f522e643b04157a23a236428f85d30bd631b457a86410c8618f44108af315de295c4f385ab0f5225ec4c08bd11afe312c664875705ba1c6448782f300fa1f5420c82b71656212c12188d31c36013c538815b02ae1faa179caef15e6246c127808705e5246e1c589158d0e345438b48d990422bcc577851f223a138c27584e915961ea44c08d7f0eae2364487c6690eb9236638c875d05e72bd43d489811afe332417f8983128225ec5e885d3049e005436d807303d60b04179807f1f9605dc46c81c91c5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa15ec6f9103a1f62159c6b520690abe56d859d15b90ab608782579c6e0dfa044c95f149e095c52181190a8202245158ecb12722e743f287190e461c44525425784ae18c4529425792be316c527424785f20c42107c5f109d6138c6e587b883f70c640fd420b8d5e08641b1879918d607320fdc3d71059077e0ba807e835b00345e1419187721abc434418b843202aa0b6d0e704160612044c08912be293a056c3391d3d02ae1988443228102a63d18331187d02260448c5b14a5029e3e184c881130224053863114861f0c08c40a78112292c51d852b0c621502044c089145e02a48b48089145e242441f80a71d7a28ca053c0ab014e0e847db40a9814e02a4358906d1f3a289c2de8a33021e08a43b840899d7a28cc0b68a3b045202ac05380ad193e1e7c52b8e1d01122424523883f0fe207f412b416d879e02a4056906d00ea289c30081190a06227209cc4db0bd504c615485b8821736cc37f86871af615c44cb40f389b617ba073ce4115b503163348246811f0cc481b4061801a3182016c53300c2023c016810b0d5a065433486890d0e083410b84e309d60614079406182163264016c5330c02181402d810b07b200b440f83190c961c4417c830a805b14cc300860500b6042c030802d118e2a6a030c53302160f640308a9b01771ab443440618a66023c7cb8af50c022b2c57785ab09f6042c35681950cd21a1c26785e70a1a3664480800d157900b65388aad0c022b2c02f88bd11fe00b455681fd09f629c41d1831f068a042c0308aef011e02ec2d58f970a1a2bd4267834f0832107c55e851f0ba631b47df862911de02f62ac8340805b2ab42998601159629c41d1810b07b20c7c28484fb0c16017c45e88ff06a20d3420c80bb103e0c64388802d094902ee06c8aef0b56143428a84cf027231b42d9405f98a23852016c2fb061500361a28051000e190c121802d005e017c46d8bd1083e0c8431890e3057a15b44198881017a02ec00681df0c4102f601688db18ee077c05dc02d17a2438c15e856d00be00bc7cf40898cbe22a2023c4fb138900b619080bd00be02145e8841f21c615b46158353005a064433c863d18560c8420f835311b62f4487182b307f202ec09e81ad0322370c02383b101ce217c43d8774808f30ac190841f06a6236c5e890e305660fe405d813d0322370c028803d15e62b4c22a804701ce218446a86490769011e0628bd121c61b8c01e86ed15ca19a46bc832111b604f40288af308aa2aa422b8c2b083e0d4c15983f90176059c0d680bd01b2370c1cf805f02560eb402d8a8303461aa4044820d0d0e0c3c27188f50cc6198407a867501ae15f4023801a817b30ac190841f06a62f440c890e30dc603646e1803d00be236c2f180bd02621bb4159813d07f206b430b816d10fe218c073812b07622b945698add0cd20e2c7c18c4f0c2104c605e85e30b7e06442b680d9005a20cc43280e702560ec456985f110ce17b206ecfcd02a90316042841f1856370c01e8aeb076229ac1d28aa706420d4c02887d107c20d1441e80d9073e236c77580890bda180c16b40898f2e1e4c3cd8185041a07ec88c408580a200f402f88db18562f4420f87d106420d141f0875521c6252441486e30ada02142ef80890c7203146e18353005a2cb4419884f10ca22cc29883b102620eb450d8af3216e2a0c33481cf158e172427b8fb30941031604488db17a2107c02889491052438c2b6805f0c7200bc42788b3055e185c44a8321068a23d42a38c78811301441a2854701120ab45e8841f1052252446d818a816b19a400a408987c20d143e88bd1007a01443aa90e30dc6107c04285df0ada20a44a4805f11b630ac19089df15ba42dc4538669039e0e2c34488d903fa3e0c1a981911066213c43288b3099614c2042cbd100be00f417089df00a22b4c10788ab10f6191c5798089083e438c46d8c2b0642192406283530bc6037404288f5016a0fd2170c08917a20144414841f1292236c156838515ae19240c5c0c503163f0415781df1f0222ba062c02f17a2438c20f856d1052252402f88db064220cc42780831102225445988f504060abc06282e0870b0ab40178bd121c6107c2b688291292017c46d8c2b0642191c107884f10f622ac44a82af010a0d3c1d78203001a0b860ef8c48810b2f4432390e311b60c842f180dd11ea05b40d68084855b2f4420f805121c615b4414894900be236c61583211b860d4c1d8802d032220cc427884b1102219445985310bc6037447a8085016a288c1c240b588ae116405a82ac810b31dc8a38085016902265e8841f007a0144871856d1052252402f88db18560c8430986350c7215e456b89cf141620cc427884b10ca22cc32480891b860d4c1d8853081132f4431c90e30ada017c46d832101121bca157c41f06420fd47e082e1055d1bce04188f48cf325b437946759436277c58445818cd247e21f9c6a920690e3e2c98e430d19068e3548319077e09fa028c005007a017c6158bd1083e1f4419090e30dc6118c75280510c62274c321838f0dca068c56d886307e60d3c4b6857581b2177c2df8cb7017a13a42f680e7099704ac30843f3800a0d141d783a5076203545518a670d520c6423890351c9200dc3a28ec8871f2f4400286310c86014401e8ea50fa2118c87186e3068a2b6433483f30996) (ReplayFast.packedGroup 6 0x32430e821f165222ea0b9c0450f22005410882c70436085c03981190f3e00b43d08793049e388487884e3019206042f6803314aa1ed4302835b19d9011603981190f3e00b43d087930f220b340228015049e388487884eb09c601fc2b5817702f205cc2f6820d006629543da87bb0c0a33b417784850551011603981190f2606e487884eb008a01fc3da87bb02f20bec4be82f285f71e7c3d08801055106e603982cd02321e7c3c9879118da17ac3da87b70f76181434581691f7e34143148fcd003615cc0e281b911f6129a166c1190f260b3417d862921e215cc5f542fb82321e4c3c880450f6e1eec61682fb11ba31b46a180c905e639fc31142fb8f2a13ac3428e0a859b04643c880150426093c71090f109c605dc332424f8f261e4484e868680e704643ca87930f22004c05a82cd010e01cc179855100fe093c07e821305f605dc1868c7e849f04643c980130f220b3403982f30aa2021c05a824f00fe1e7c10e853b202205e441d9170859b004c05a879f0f2a085c10d82c104220b3459287570a750d7e3d0835f072b316c555435f8f420e545538791076a2a941c6835f24c60d3a1afc7a1076a2a941c68395154e28741af835d153e1e7c01687950f22106c1fa839987060e6220dcaa31336368c38c8efe87eb1e841af8395154e0ed45528a1d09c613ac1c687f10f3e1e543c9879105e6093c00380331dfa407a127c7950f26093c10b820d061a187c03f873501ad0ed63d0835f06ba2a7c3cf923700590e663528c230cc90e561af87a10f3e00b41ae83858a562a7a1afc7a102322a8c31a8aa083830e640e0839486ab495455c43438dc2164c3c3427984f22a82105c3cb0415054e0e6815285d3405c03f42e1885a411214dc1ef120d009e01390b5004e042c00284628267205c00283cd085a0ccc5e3846b02660aa40ea80230042054e0768364826b0ba425a4133885a23a2085c0fb079a180c085901509ca17bc079cef90309009e099862b011200fc09980f3004e04ac2848153026a1eb44bc8983173a2c6c4a0829b21b237c41708fe5233a2b546688c290c8619043998d1706be16b2170cc51173a1e343f483750bf10a6e14d842d1e3e3a0a14dc7ad12f22e745c587e91d06113c199859705ca22e420886d10302123c26c884c826b13d409a427997162ac209ac0270f5625e45ce844301e6054c1e68279171604d455a4279804e1c3c3d58983128225e45ce80f302a604ac28487e908b611746688ad1068618ec31f829a82a744743d58981169613d4574870f15de0244707413381e6009c099815304f22b847ba841a84f3118c40e8f1f1baa2acc3168ab082a7180c07d810b202a13942f787970aa504ce07980270122054c21f81330c06042a099c3cd026609e4163885c82a703cc013809102a604cc13c842d06660c6c2338ece84f30f343d58979173a0b842218133026b0ccc22c4133811200fc3d5813313ce2a1c5708279157904ce01f808912f22e7478f87e90fca10e455b8ab315621174394871d026a18ec488813285c31e9c41081571e3e1fa422784a5085a0b820a9c60301f6054c93984e50be509de0128d24825f47244c0410b82a644ba079c0f3155618c415a8ebb0ba62a8a079c44302162a8c1fa810b01e60ed4551410b800a2ab409780f302162a82097c4430995009e09783a904ee02441aa912f070a115c55180270e1e0ea415a4027800a0f343d384cb1042009a265c3cd08b331c407b8f5288af04bc1d4827707eb44bc1dac62d15410e1609783a906aa0e1455581d71ea50e1609783a904ee0d54897915086ab0d5409783a908860ad21aac12f0752110c555862b069f18c45514277825e0ea40798aa10c7a04bc1d480f304ee2a82079c1cd0f36180c0794277825e0ea455590b5155a042e3d48979173a0ccc18e827702161a9c24342778b823b9a085c3330f32197c0858aa4825f024453a812f066629dc13b860314f618f454290b5174e2a1a13bc091025e29d40a98a7b04ee2a1c002862d14f909de0488b1706662e2c53b4153839a1e6c079c0fb01e504be048812f02a629ec1e687a706c60d94109821b01ee03b4939866b0aa62a043d4898112f22d2c5ce82771d1a0d3c1c5868114fa18d48688a84869f137433581470d0e350c5428dbb0c6a29fc53e8d2b0c8a3e2213bc66b0aa62a0453a82771e4a2a1a13bca75064e0f8400285c30f5225ec13b896d14fd09de33587010a9e35ea097c1530122110c0978a8482a70f3430180fb225e0d9c80a84e50ee617ba021c1cd06a9010610c83cb06321aa4616827f04ee010487b912d04161dac02d81530f8101061e586a904320c6413f8c2d202a11043858b610d1e19ac87484e701da016a01fc385141e00fc3188a1e807f0d3c50d8385141e1724020803f00860ed477a8a130cbe3eaa1dac59d142e0e1450785c9007e010c4068a230a222ffa1a7c34f070b00fc02183851be6286a1c2c119000a288c1c2804100863e2c494892d18ca2d2c6d3899f1836284c5ff8a1704da27cc3f4844f076a3e744ff43b5800a288c020803f008638e45cb89fb11ae00ca1c2c3851436010402186a50d56285c76688ff16da314434f878911f10e163d3838b069f283c2e48b1911f10c2e3cb866d0cd6241217dc64502ee035a170cab1157618d45594171853e0a5c0bd81710a9e)) (q (ReplayFast.packedGroup 6 0x23dc23883de862b049456080e115b20c5455186b30be6170a30ec125158203840258ad9062a2a8c3598d510b872b6c8288ade862b2b640928ac100ea395c53e80e1055e08a45488893193e42d43ac8adb1c5a2b7a157c2af024a2b0407080751cae29f44e08a6721ae118a157c0e100ea395c3d385c2824b038403a8e5714fa1e9c18a86ab0a06224c1a58a9115460c7c23182af1dea1eca070c7a701c20abc30e807501c22b6c35287c707b6299c1f88a910d66395c0928a7c81c300b403a8e5714fa1e9c4e9861f1582038475f8a6709f6301c24588fe8c3f0c54264412593822b02070cac115ba01d472b812501c200b403a8c9f15b61c8c1e7825b14ce29f428184fb030e2a8c19887c9020a3bfc2fd412580ea00b41ed87c70a061a946b98ada81c32a445608add00ea395c53e802d14ce03841d6804f09f6270455186b307862b6c3918125015a2fc410f810510f21a82092c1250059187618a84628b870abc53e8add0b3a2cec77a803315b20c842f98aa30742170c22785c68be7167423885c681a7034c1a045ef86663f8228fc0a1013a055204dc38909d6026a1ded16524190e0614382830a3d09ae1ec8380829f16741de80ab1036125c135814e8bcf07a40e0433b90363afa035c06b11f9070619d81c08bc7105c1788b6284a3025c1288caa8b9f13a47cd8f788b8f01d441143d58c0a0f5407945c3928e461a0acc4e90ba22e8c3558f9b0be61a740ac45bd85b213622d9c1850be116b63358b4903e902d600980b48b2f0cc43fe458b88f628c46224585812e17b2079c0fb01e640fa2bcc5f109d640520b6c79b02d90f4607d83d10432158a2b8c07512d20f64621805b1cae244c463456d8cd21b620acc15900b1157635483b910d11316262914288f31e5c7c9818488d303e40d04407839a2d9a168c65f0e461f944cf899d1a1a214c34c85851a6507160c08652808b01dc022414b8cd619b407640df8d3a037a04cc3390132006a096c201084a3c7204cc47916c5021e5728a93074a2a92022c09915c900560bf809f0ba615b4022834108d2105c3c88c7f025a070c043855d0cae15cc0f58014810f05fc2088f5f0aa245c42c5807e808b01140a58086808b138c335804502fe0b440e28c7e85a30e2c68a41c5804a02742e982a3025a3f6c2a68efc808b05fc04e85d3008a019c1688c7f025a071420385f108d215342ac807f0546067c7ed446980ce0bb432b44078ba6138c17690f085a301140bf85d305a2138c1a082ed080e3d7a168c5d3008a019c0bf84691ebe1e641998d150d5a440434682d1113115b60bf81c518fd14f6335866d0ead123e32281810c510e6637686eb049d0dde30c848f0c660b2a1afcea91506216c554435d8ba623ba160c2131db50aa63c5897916360ea4029848516720bca136c97918a226045a583770bf506363ca87911aee0a5c72e8411094e0aa40ea8d8b0ca201fa03ac79f008a316c1af8075068a09b4160835d073229bc2b6887d00b614f471c821f0c9606321ccc60508c50d7662d82c104da01d43cf804506be0e64564835d08c515b662d862d06ba2b521ccc3450a12368c632899f073214f464c84f88733436c27c42c18c6209b60228c5b08c6011403a879f06be0d7456082c909f61a941368a6700b6270471c87cf14f901d602287950f2201d454882c10732316c02280750a43237c56f42c1808a1e7c3ca879105820b2203acc5b0f3e15b403a85210c620d5a290c79f008a316c01680750fca267c63285c90f2615c429084628ae31e7c3d087950f220f74160cc93014d01d60228c5b05820f3c03a82e18c02118a160c5c90f3e316c1af802d05821f944cf8c65190e352c5648a630e9e18d455f42c198b61c64160863115910b0640f83cf0b921e7c1af802d0f2a1e446438c69124a113c22a88f300662c44170885d085a059c154840f0c3207ac16082a30a6e362a2b6cc5b0ad718c454c4547951a061c52e454186b6093a29ec5331509099e40c84fb0a7a2704133865f14d114f627d8a5b14fe043c32f8f7c830f13ec114810f074e22d47d5892d0f16061a299cac914de270454c453194f22a042918a7c811308a43f2899f18ca343434d878907b9020e0448082807f00fc04487048a4b00fc04485248a3f022401f853c8a3700fc04488ec822b00fc044811481b7022406d4515811200fc3fb4053807e02240294029811200a211cc03f04710b5601f808905a9030e04480c28a2300fc66044f7807e3b1a26cc0891655134e01f85c68997022428d44b9807e246225ac03f0112437a259c089007e18da247c03f0b9d122e044803f1fa9121601f86be88b3022425c44578112134a20dc089007e3b821fec03f01123d2a1fac03f0d2d0ed601f882a86b700fc41242fb807e022458342f3807e022442b42ef811200fc5b442cf811220ca166c089109d01ae044806a8597022442542c581122cb2127c0891921084604484b282e700fc0448dd080e702245a8404981122c2a022c11906ba04643cf879500e6316c02281730dc61c3416882c5059e0b2c1fe913900ee0d7c3cf802d0f2a4574024841500662c3c0dcc03d133901263cf915d06be00b40b38049091600ca024c7950f26103c22780491f7e2c8c2f687b50f7612b2024c79f005a2fdc590899f1a1a01dc4b087930f22181402485ed067a) (ReplayFast.packedGroup 6 0x84c262860303b105161db83311d3a13140368a7d036a2b040a2821303b30614275925c828b013c0368add01961eb44c18c1f12f22e744c08c4b12f62f441db833106c6464420c80d90faa30840a286e3020a19642c48f3b15c2133c3f4844f044a1a320dac06d15ba032c3d6897b17a20edc19881b506c646448a1841909ca1f54371832e836b04ac1db81b5011e405427285f10f26179c0c241b584260d8409583b706623a7404b8847098a086c2a981b508da0584829902d013a32ac1c941b58a02094a0b0c3b7066211b425181d9036a027424f8392819701b456e816114fa0ecc53380cb073e08dc80a863d159a03ec1e2c4eb05933be42d94237819601b456e816114fa0ea455183310766299c3e887fd0a4105863e8846300da032c56e816115460eac1e88a6682c3058456080cb00da2b74198823715b61ea44c08d7f0136379c56c42378aba032a0b0c0cb00da2b740488a670756064455140cb873e01b456e8a91075e0e941d88a7d14ce12ec5518a9101961abc30183e505920f1402b823702c2175428343c58c061ad425342c983aa136a065c06d15ba2b0455187a912f625e40068b9d1566032c56d82c915c21fa41f58df90872153a164c33908ca1e8c40b8bf11b7e409a065c33908ca01b456e8ac10f52260462587551afa402416484cf15b21e8c0658e5317e236fc00d818516920f1482b452d956600344bd831484e709cc533430d8f9a003c40b819a801f11ec3d183390e86202418681bf001d135603687ab15b90e2639282a886cf00140368add0fc60f2c1c4821901360d9c2678acd0a32441a075c3d701d60572224c63d05c10e5636f86db1cd216543a6413f8cda04fa1c2c1850bd617b4272873500fd0d3e0c2858486070d3c63684eb09c63bf41a088b9081e10440e289a902f20c0a1a7cc6d09d6138c77e8341117210440e28179041a0c0e336902300fd03e63718c230c620c0c07c81d7203a2a8a197c8470d190a0e47a832f05050c2e0e683c884bb1b8c6dd818f01fa3ec2053c6311555011e185825d14ea0e1452f89c3008e2ab40538a9f09f60d3c544852b22f6122c47f8f3f099e287491b8aa4869f01d41a78c9f154d0d3e1858047014e2a7c2958aac814f18040534047808e0aae5558005069d011e185838504ba016453a8a5f0b3a2a9c1558a9f008e00142968aa285571674155860109d211242f540478b3a2a9c556872304ba29d41c28a5f153e013c2d583950f12011a1caca9f0b3a2a9c6b98aac84bb097403a83d918620fc45538a9f072a18c429584d500d9150627181c489ab0014556425d95420e1431e8aab00ea0f645da825d0d6e182a1c2c0750616135440f8aa721ae2ab42a087bf18860e122a0c30b0c0a01d47eb44d5861601d475f430b9542046430342bf8c060c2a035c7a3057e26aa007cf1b20fe0e72000c00f000201aa23ac47503fd09a62f880d904d1129e0b0818300350bde2518777094d08fe2e68048847b08f411f82f705f2329a035c06b09a914fe03a881f1ead14e608c806c8a67163c40a80750786066c0568bf10b3628b225ec60b23d104c6460843302610a0e4a888410d861b14196853f0a720a0c2a0417b82f610421f8c0750c023892170c4bd05c201d430f84c11d7a30c440f83f115562a143e383db0a65187e25e82e10d4a13062608aec897b0b84053860102b304640ac40a780ea12f467780a682b3118c300815889032fcc3e442e18902001417090e10d56120230ec8150c3a0f7e1ef804a8c3b11c440a85c6893f07a411d448184d618744498481102601d43e38f9d07b6127a30ec6a509031874002806d21ae120230ecac914de09ac5428aed000a14b40364383866a41e200bc5f50be60f3c03a80170f9630b41c186650c3a025c2f48d151a8627f43138e19013e141230ec3cf06ce1a1463645f5879e211c874867d18d917ce03a8333085a272442391fe802f01d400b8b890cee27222e1c1990b7116be08c85d300ea33322d6cc270db911ce1178456871711d401b435d80a61eba05ec6ff017a0cde22187de817b3e5c38785ad071602f45758ac70e461f944d08d7f1f2a42aa05ec70f071610cc3d489811afe25e462880bd0ef642ac37183370b5e11ca05ec5d31eba05e47a880bd06b90e2e2d68f970e1e1aec1c585c30bc21aec3878f970b5a0e2c13185c38fa2277c5758ac715ba16ac39187e50c6618bc4d08d7f1996040c16689590de916be69685ad8b5e0e2e7cb838b0b59153e0d7851a84c73bd47cb870f0cd21bfc2d68f850d721064223848d09322f042758c9d03fa35ec10682630a9e06142f880d901de35941c9843519ad16be3bd8f9715e62b2c82f8ae087cb03e41f245ad8cd21bfc343856989d62f047c2430b89d20c2c6bc43e587ae0f92120c2411f861d0436d43c58cde39fa163c86b05e508de02b83c502c2006c11b82c7183201fa26dc11d0ad1058602b83c50b5a01fc04a84db058e08d45a48160858f09ec163827c8b5b13942d78534862b01b43d48adc84e709cc551413180ea0f0c5f884650262366a157c6e3061101b6036881b08c601b440f88150f860b22092c66d0b5903864d48b7080db01d472b8a7d01c20494560861d062a19a403684fb07be2a8c15782291522170c81486d90b2605522e1c05d0e321d1c2fa830d10321db428143df80ea))) (q (q (ReplayFast.packedGroup 6 0x25ec5e889d315b22ca438d86411ce220a432185bc817301b456e80cb0f5626046bf897b10a60f844e98a7d02e6088c11380b915b21c6c32086e504e241a432182cd035102e60b9821f07c229f405c8aa3010a05ac19c8465019601b456e8c2915c21e8c0a2839d070a26aa0b9c3e114fa02e4551833900da2b7406587ab13022d2c5948ad9010a07840b58c0d0f4630a4570416b9546119438c872315c21e8c40281458f460ce40e3823b0e7637a41e0858a817301b456e80f31522032c3d58979163626045a5897b1856274c18f9187045204b41bd837f15b206bc042866902e6392c7e7866108be12d437186ef05960ed405b80b909c60c1a079c06d15ba05ac56f80cb01e61eb44bc81b503be490c0a28a7d154608a45338c5116360ab20a2c1df03ce1e540a2809b15b1081622d9076836b2acc1028adb040e06d4570420782d6118c1028adb102e03cc5518ab3064e079c3ca879102d62b7c0368add01961eb44bc8b1b028a2b640428207225e299c5e78b3f06fe113c114825314f9081e39e8441202a10fc59988bf09aa43aa102c0f315462acc193816b03ce1e5456f806d15ba032c3d6897916362e740a28ad913a63c94570836714fa2cf4504835d08a60e220f3c16b15be051456c8669097602140f083c9039a138c2f8835901fa36ec34641e1810a06120efc16b08c506d60b58adf00da2b7406580f30f5a25e458d8aa300e206d2079c16b15be0cc40a28ad90a42026c079416b83c22b840a28ad902d6077a0f0c14515b22044678414583ce2b840a290b515bd05160f08aa303ce2b84054821f094e26045a58b2915b601040a241e799be0c520f0c06d15ba078456f81e715662e9c85a8ae083cf078456f806d15ba007c1068b7910222b6c53e8ae119a20ea45df41e180da2b741a289d30196129c4bd898112f2314432081e104862de455983270c8609742c882cd112a081c1028667051208b40f342058c8609741278511046d07860368add0196129c4bc8b1b12f60db453e81e11582009c5e7822108fe0812110c78d19590816253897918a225ec5a785f712da129c4c08b4b13a60cac23941e194fa129c4bc8c5113022d2c4bd80cb03c2081411082d50f160c9c559826311110b5603684a712f2314456e80cb0c8225ec4e98591046e2acc1318cf914cd098e3e8924308c508de321825d05a908860368add019619044e9878d0a06172c2e6851107ea08849218ab30c8609741274221894e260c60f89791636260462580cb06da299c5e78b3f009e0b8c2d08fa905f5081658d836d06520884333885106fe23d4144830c83c329f42538979163625ec065836d068a07f411b8205044207841bf88f504c60c365e7850324862aca102c06d15ba032c19a89d3061a08142888890866b1bb415d818e846f0db40368add063a0c9c559842d1db60da45338bcf046d0c3680284a684c701b42538add141229f212ec6ed0842063a106c81d1ba9076e10983d306c621747d1416b888616da028c25d00da2b741068adf01961eb44bc8c5113022d2c4bd80850f2616fc56c81db004a274c2fc810504c62a440288ab3066a2a8c0b5830d043e2ca456d43358f5a25e462885f90c86260c4a0897b18562f445a78cf902260c7c42085910b4a0fd416a88870b0d098e082825d0b122f3c07d83cd1df109760368add041a2b7c06587ad12f2021456c8cdd15c108360428ad923862b843878adb11920c52042c20d0ef601b456e8adf01961eb456f820d010a11ac5598471154625e458d897b019601b456e820d010a113c02883271522479c1be8335042629f48738bce841b01b456e8b17010a113c3f48ae083ef032c26d41df8a022b6a042c1f70ce2098c0ef8ab3010a2a4419a821304ba08340ff8ada84bb1bfc2a5420d80da2b7456f80cb04ba1eb43468981099e13a46258d7d158102160368add0ef607fc56f8adb019602120efc2630ce200940368add067e329c14f843b22e21d244458419033243f46dd81df09d60d843468a9103fa083424f8f1d07ce2a8a131c671004a01b456e8ae104c62acc653843b22e21c640cc80211b76077c734807d06c2364c548820d0e5629f2131cae106862b7c23e82630a97084c4cb84eb1939098e570834315be0f840368add1522001c09f8262868701b456e80cb1786032c0368add0ce2274c5e8800d1522084c3d58979173a2c6c7e483eb0d8e0bbc22c8adb0dee2fb43468a7d09d601c48a18aa283ef07dc139c43b22e206fc11cc199004107de0fb871903b62acc1a1854b15b6195444582390ef62b7a11cc06d15ba274c06587ad12f626044bc8bd1001a2d2c6288459152224bc288835b047217e408482728a971cf432743438ff6193a0fbc671004a329c1a181eb03ee153c2a5838f0db1153e3bd864e8a971b8c559806d15ba2b7c0658fed04ba2a421c2c1c300d50d8669d84eb0d1a084c1b085b28273061409c83848a0f13ec32f898112f22d2c62884f3188e1a7c39780728a0301b46968adc88ef0ce423b84e58b86105a26dc06d17fa2b720efc75f0ab505c614e829702e2006c2a58ccf03bd13562bb856e894f032c26a432f88ce1932042c085178509b613687ae84af2a8c5338bcf04ad094e18c83cb094908de06c8c2083b304046cd41b5808229f20a2c4bb01e70edc198806d1d3a0514533860f01e6) (ReplayFast.packedGroup 6 0x4c4023831f009601d40318a7f14f626ec30d8ebf14f2296c1338e15000a00b4632808b933e14943f2406380a204c402383a100562cec170863d063e012c11480630232140c0078acf1c4e23d404588cb157e41b465240638056207c02880150262011c18f804b00ea186c75f806314d2298c32f8267000a203c01640638056207c03a8ebf0c3604c4023822900a20e8400a831f0096043c71c89c106fe228c5618d1112da267c40c8005005a39b43f2402b8056012c069801502620822015cb3b05c2034c025802d1bf626745e880510c86018c4d08d7f133e0d14098804700ea20a432080b90c62003c3e1830301b200ac73d83db0c0a1d8a015cc651a222154439831f0256043c1d1802b1d320f741bf8351059612dc2e681dd076902e659d82e100c601d419780b9001e174c7e6840908160ffc29e879c81732cec0d44015802a04ec59d8448802b01441a2804b00ea059c3028b3b037a174c00a80670a8231b405c816882cf01d4677405180a21674170863d0262012c02380751862207c06e8a93151e29cc32f861b1d7e151c3c6883881bb01d464f405198b6034c06e8b8904320b84028806281130464493405181a600b402883cf2486174402580770262011c03a876301110146170863d01a600b40b3816b00a2174c2f9416b80960b84016863d00ee04c40238927023602220b3c60109910226044853081cb07ac15340dd85c218f40258a8f0f864572069c04b102a11ac2e340c9924a368a05ccfbf01b9014601c8ad1009601dc08c800f0c621f9417089a11a8e35fc6f2404b80a20b84025806280a31bfc6a3404b9f2e05ac05c818522e2174c21d8167083209cc02885bf01920b84025802d01ca034c12240e58dc62e1c17240d3805a1c6429b80d30c3102e603a80b905d9034e44787e4817301d472283330172138c2f885eb032e096205cc075019205ac0f08e45066602e4366841301a6137c0db40d38be217ac0cf8258817301d40b580c903c2391407280b90be2137c0ef807e817301d40b580c903c203947228333214a18140e28297053a1b5403f84df01a6435c2cc807508de02e475f41c58cde1b7c25f85ea81cb01d40b580c903c203940cf84130daa138c03a816b0192078472280d30bd616640e240e580ea05ac06481e101ca12fc2f840e580ea05ac06481e10cde24d436f80e5001e391420087df035107861a086d3070d077e3cc8341097e47ea0e2c6010a0903260b58ca7019201d40728f97037b066c17041b58b923dec2fc40e5853a0a5c00a90110036164c7e6848f081a0392064c16b194e01d40da81bd1c8a032420b41bd836a05ac65381850f320ccc1a086e1097e17ac30290a51f7e227a0dac16b194e061403a84c70be105ae03a816b081206d40c28c0c836b01d40b584091c8a102c49a86710ba606f403d838d0ab506a631882e082d73e5c170816b033718c4007416b80ea174c49a82c3065d04c6098816b0bae0f0c098816b067201d42e9879d033619b433581f5249a07140b58c6d0261066e23280751daa0f1c0b583390262174c3ce8e2b0eba2d8a066cb630b7201e40cc80cc82d714cc0b5418d85ca37ea0b5c3c30a7e01d4056816b00ea0f0c5f880ad08ca04c419c80210d9619ac72685e2804307c4437841721fa10c4010416b82620ce403a81950cd21b2c14f839482630464098846282b718f409d4131903604c20a5c033157104e64238138828b00b4579414383fa327209cc5f1041e13ac342899681e71c942d140cb8ce2432a008c23103c600442b340b98ed21d4205bc3bb0662372c0a187f8810b211c33e9208810719b43c8814b16920eec240405180a20612036c66b11a1017e19283b4801f003c56f806d15ba470c5708d2d0e1e2b6a007c0f31522003c29640558db2309c3c0400f80da2b740418adb0c7a2b3400784a712f22e7402a8ac115c20fac628898116960f8406581f7185237e427d82e7090606bc28d878906f21a7a02acae10d4e13a401a8ca115b1003e05c85bf0106003c0368add01961eb44c18c1f12f218f456680f31522274c02a808515b2017c2838df880bf3e9456040558b9a172c1b68c511636274c5338257215242f402f8229045a0126024851100aa3ea2042c08315b61cf485d87910dfa18f45668085017216fc0798a91001e0c7c235881700da032c56e89d3016e2b0406184cf196e17ac2f8841902b6063205cc0f31522020c007831f06da01b456e80cb15b61eb44bc8c5112f618f4566896d15b2021485d873d0f22120c2fc86fd179e02de3018138801f2b6c40b8aa30a921f340cd86bb001d020e25d806d15ba03cc54880cb0f5625e462880b9016e1c8c57080830f1a0c7c55187a31ffe1e12041c0f3152201b456e80cb0f5625ec5e880b9048602dc3218c2b13a620a40a28e950faa0d34320808305962c0c4318574828b190c39387d301e62a440368add01961eac4bd8bd11052090c0a289811afe30ac4e9864109b219a46648ac10d5e13a406f84d10d1502de05c8243028a01b456e80f31522032c3d5897916362e744c08b4b1afe25ec5e8816b02e620a432180b682e716a412640b7810a032c4e982cb09b20b646d282db0d361f9c3c5866115c20dec1da8aa3016e0ce43d18e4482d71d6c20e86e3158219a40e7414580da2b740798a9101961eac4c08b4b1afe)) (q (ReplayFast.packedGroup 6 0x2ee004898e816b002430440a980122a0a052c00913bd027e004860c813b0024572409980122aa2044c00915d50206004882080ef0024578407580122b1a031c0090c21013e0048ad2808f002454b403d801229b201cc0090f49008600486b8802f13ec13640058042005c39e86f7019619a436c8171000a11ac40b83f3178e07fc880838e804300e401086690e7a1bdc36c8017000a003c01e86a70d521f3474b87af12f231442e483dc807b1bdc334803c807319a439e86f70db2005c00280390d4e00f63448561006900e6334873d0dee1b6400b8c2702fa19a439e86f70db2309c01c80170d5201740ff88170f9a340c23a8c8122621e0c05282a109261a340948163222217a40ae40398cd21cf437b86d9002e00142c9851f1c8646aa010c2bd003300240028ea515e1005e37b8580802b11ec19c87a3002a0e7400c886f02420bc411d8015002d006619c847b0f4600541ce801903e20bc42028b6280331e8c00a878500320ce423d84170f4600541ce80050072013c8c5802080731e8c0d240218f460ce423d83970932353200cc33908f6105c0cc80151846005c3d1833908f60e7400c823b05f2008200cc7a3067211ec20b839d000a19b40f4804f037e006434440178f461e1200ac47b0672001400a84e5081d0056002833908f6005400b82f50043147c823401796c60a8c03c85b8802b005419c800508f6008439d839f002e00ce3d6897918a204140028eb1001d005e00480051d49005623d83390f46001401c8015009e07c41ce803d0e75005619c847b0f46011c1ce83970066005400b82f10932103a00bc7a3067211ec00b804788f60ce400280cd0012041401c8af108f60ce400280a108ee0bc4147873b073e011c4468e4d195631bc0a8833d15a9011e3d1833900660054002847b014211dc1788de8806711ec19c80470066018c3b38b6280c700142dc8079033237b40904047807211ec19c87a3000a013c0f880470739013e2078239082d011e19c800508f6008439d8039007b0f04091403988f6001404f809d0072070c0dd8477208e31f404c80e503f243b43b287690d1100e623d83390f460e7401990471e3606fc83f403380121e8c19c847b072e0e7c1ce821f15e22b9c38c8be6805b0d040bd401d8db605c436c4017873a1e1411d40158f4626ca009c7450035002e30185ce801300242848033048600b400b800b0f4e004c0a28717001e20542e48187190e011c49480a908e20f7c5a5821f042a3802009c0750016004c00e80090066090c27d8017009e00e41e780150a56276c24588ff0a26133c0318847007a267c3f48dfb090e113c0ca8331072e1a341098250807b002400e852b001613ec01e801680c7002400b8033009e13ec0058013003a14ac4ed848b11fe144c26783cf059100b600480750016135c1708893005a007400a852b00c6267c6fd84870b5e066a031c00909f6002c00b801d007b31946178e1501ce01dc2d780468073004c1ea800a802f005c016801d0a8614ac0044033806600f40048039003a2a04295802c8073002c01c8012807b00142e4800e80731ab42b8403380ea002c1e78009002a00cc27d8017005a00e42278455008e0cc41cb81050bf631944cf802d003a002c00980090a5637ec04d8a80802f001400b403998d2002200ec0dd0015004e00987c500160f3c03a84d70886007418440138012142403a800b002618f4170860b019d004e00980090a1201d4005860b1b5d004e00580090a121e9c00984bd0289004e004850900722b44005801500ea022417084d7092e053c17f8279134235fc15787608017002c03a80131862001403140138016001405d802d0012004c2958a948027001462d82e1005a046400a8033007a267424385d3002a02d4009828b010102ee0058c5b05c2001401680090a1200540198dfb03724572005c7a70016051400bd1c30379002e00781a9002a00cc005804708aa003c004859d0a461fd2005c07500161ffc3f1806280171f8c00a803305c2002c40f910c8017003c004852b001200540198a95001a0322004c00900162afc31e8c5b05c1002e00b87e3001201d400586ab0696224c28c80470176470c17040bb802a00cc31e8a65151e034c67c4017801200b400b804709920054019845500ea002c3ff82e10c7a39642508538802f1aac03a83ed02b1002603a810d0786310c62d8015006602ec00b90d7005a00241ea8a8c802f02ec0868ebd0c3a0b840868ebd158a02ec1e18015006600b439180090fca2a344cf83311a1a3a7426284eb0c62003c2e985f50b5e31b400b8ac31c02147c278821f03b6094205dc2e1021a0f0c00a803300ea30c4562826b017600b45468723001a3bba086c015006601d4023810d21ae0cec01682e108aa1fa44ce800d02622a341e8811a826301d4005410d808e04c40af804702620054019832714f2298c08783a7021a003c4178eb0821b0054086803282630054019807518620f641f88a63158a272c0878131001e001462d802d05c211543f4899f133a34446328bd1172e17e422c822d0a2104c600a80331d6231944cf826b171600b2086c0051aa600b2069c00d124902e627d85c91b91018e00a853a805717240da8883021a25540154051800a003a025c62f06ed00ae36283810d850056015881f16760b84028863d002a) (ReplayFast.packedGroup 6 0x1c6c0a2803d05a232847cc8bbd133e088c11380b3849621cc6868141125e000a015c4e9027e1abc10780df01b204e40e78af90d161b8c48b81fd0e6a00ac118809d0112011c32f871b238605146fd899f133a215463288530d8614dc059835109de1e342fb4231805604fc10780df0272073c48b8735095e062427486af0d1607f43718af901b204643e891c30462335c3d6897b12f2260c6158853173a307c1a891a90f160c841918325076a238c21582b11bf62ba436b86c48057046410786af09d204e457c802b238608ac2f08a9a84570ec45388d2d14d500ae08c820f01be1abc274813915f23efc0e786e30d3a02740448047007a197c38d83a30132470c4c4814502ae32844cf899d182e214c36185370056003a09cc20f01be1a7408c813f0f221e6433581390e6a493448b87d90fbe08ac11b8047007a0e8c04c848d20b908de1cf8435091a0e5a115c20f027e037c3358735122e1f7c20c86af09d21a3c0fe869d027203641158cd7037208c65498ce1153508ae107813f01be19ac39a89170d3a04e435784e9013a02240238269117a2e746688221a3860512107c119027e1a74110820f01be03747df9201045619743c887990cd649341188237013a004403b86311942356c0074237829a0372118c39f04621ea421a8979072e2e742278b2084630e7c03b8047007a0e8c3188099001e06d41cb859308d908ae08c822101be3efc107869d01ba1abc27481cf122a15cc0868631001d0886357869d09d22be442385f0841f06e408c820f042b18c4028402b86421ea4052809d0022022401e871b0c66197c015420f80a201dc5738a6f0b920ec46c0831f064208265558015157507d68e28074838b0e8c01e41538aa635a487740b9817201d2008c011028a00668e1801881d7075c075404b8d5207aa008c09d02a60044783804e80230274371804b00ee0714008814b001207d46bc80a300e907d603b81f50082011c006882683eb1f8c054800703ea46b404c41f58f321e5c04181f48023012c03b81c502a6027437180091e120664650899f1a2200449218b79007a02a4017833303ea0262017c22906910046650899d10a6267c68686eb0dda1b9405286e3008e190c2c888b10732225c4858511005e197c6628e4b192a08ac008402f8b9a32844d18941133e34344ce865f014a303c017822300ea216460d82bf050a13fc25c803c83d719b465441dd8cd6138c343404b8dc642ac0a587e302a60274371804b03321f6440e87df0112110c5e08447091a001c27585f10bd607ac01e81dd227601d20f5c047013a052c0958d6503d6328482e899f01323444104404b813a052c0a980a50dc61c3c3ef80891bf6106437488b100962672104c45512a507ae0e7806283cf04040f341db863e052c00a809882a707ac0ed804f041207c4069814b0642011c1e0804f08863c0405580b70426054c316819b0362077a104c1db009e1b8c85581f083b71b8c0ed82090fbe081a104c1eb0412076c219820684130c740a580d306420f040238fb901f60f1480a41db83d60c740cc81db0296034c19083c1008e3ee407d857883b701440a281eb0dc6490c0238323064a076c4cf8c65041242ac03b4209813a029437181c50c860afc1cc807509e60d6a0fbc06d012d07ae0fb81eb01a6026418f8047085a0cac194831d013a029437190d100ee071410481990c860e641ad84af041e104400781b50b260cba107c179030219b41098d930526100a104c1eb01320c7c02380d30dc64344103c63100ed07de0f58099063e011c06986e321a2013c0f8c63d00ed07ae0f58077038a07dc0f841ff88f2157402c83b70cd6211c339808f0bda1df403189d10a5d07de03b831d0dc607da0fcc5b50a1507d61db81f483ef0edc318863d009e06640face9d098a13ac2f885eb108e35e403141f183d601dc3c5831d013a011c190814b002a11940a286310c7a013c0cc81ed001e105c29b82810012169c65041ed83323efc2f885ed09d2018a0f5c6e32156052c1908337008d079e3ed8a0d01c9078e1d6803c8097185c47988db07f21b04144804a83c3034c3f641df8242485c00741dd8c0630620edcca1013905be0b78a6e838b027437280888387197c3978b76837f25ec1418978837b1abc34741bb8d0e1a3435789a8837301448e1856a836f0d141d88157001a29ba08ac4fb02290076065801c810719ac04140238c26008a007c629001d06d6312800e83030604007417782ee003a0bcc179001d05fe0bf800e8363153400741a98aae003a0d2c559001d067e2a8800e8337191400741998ba6003a09bc13700ed065e1d4835c832b00d44674187a47e0222035c47100d505be2ff807681eb1aa40f6403f81ea05ba001c003007d00be017851483071abc12f4031806213da0bec7a900ed020e0e6808282f7180c1f24171902e26aa0b5c7990fe505a61dc858282cf1abc847415f8d6a060a0aec29f02e105667c680a4818b1c0c06241579fea052a0a8c3ef00e9053e1f1804e82633a340a54129a31a0512091cbbb0149035606a80a88243188c007411b8c4e003a08bc7a909f625e46288e03022e1cdc39c82c6823313a4301869d0bd504365768d2d00ed00260048af6810f002404340e780120d7a06ec00902ad034e0048354819f00240d840cd80124972064c009114d)))) (q (q (q (ReplayFast.packedGroup 6 0x9ce1368d2d154e29ac1d587ad12f630ac56880e309ea2a52071c0e3191d09b62258d2d14d62a546458979173a2a9c1d581e79bf6032e135844b152a3ddc67b80ca803f110c00f81e7066612442088179122e42aa05ec6ff0cd23aac4bc8b9d017a13a40dd8d1f0db5091e1238f8484d719a437f81cf017909a654f8f25155d099e24882ea849711947fe415d886611944c48339087626347fe829d02ba092a131c3b114d1092e0bf81790302066c00d870700fe19bc36c859b0495097e53283b1151d09461288ab6825f04bc3d84259a4020fa212bc2bb0489079e221833310ba079c63842278866095c7ae82270335095e21987df1eba060c0d281a90d9e0d041978ffc84a72a9c78f8ab681ab1af406a4251954e2b8c24d8a80848313f422b83b5050e1cc44868566847705644df4237836215ea119c17900fd08c63838230844f05e4364414784320082065c6ff0196061433486ff0fbe106476e84eb0be203640a342079156093a02fc32300bd07c60cf800f0027004c0bf873e83c3003c79c81b4839322dc7dd41c1833e003a0b6c793030a05b411a81c082f71e6c3c9823516b5051e34681fd19ad04a604c81e1029504860d48120804b00940508461054503e66bd81df06d502e60cf86de81370864470809a810f0e0c1b281850a8a073201bc01d1621004e0bc814f1b220602005c2070172014409480e700160c6402380f902f6004c1cf803700ae1ad411b81fb0622089c3c08233103a167c2da8077010e00243348240810f1f940a389a30296250477e865b0392113201bc0b900a204a410380370e3201d404381f1002500de1038075010e02e40288129002600dc00481f189f634746328d0d03e217f201bc0b900a2081c005812901f205ec00980e70d5200da043c20701720144094800b0026011c18f80f902f6039c04387890cba08dc0fd8fc311621b6c04e40878016039c11d86a9010d08ee05c8051040e01d43c481290e3235c2043c00b01f2039c18c8781184e197436c865f010d07c61b986a28173039c005820701f205ec3188077103a089c103800b0c6201dc15e80870cbe004c023831f0171053e0d2866f0db100de18c8781057a01dc18c8047184e053c03d85b1006e052c0a3871903e100de18c832f03e21cfc3b7803683e319a46c5414f984e29043b7856c828f00345d940a7833e465a005c17b01ce029c08c8207001607c403b400b80162f0407c87de8017039c05386af040e08ec408812900fa01ec073817b014e015c0098047063e002c0a3814f0cd23c1c043423b81f21f62053c0a7047509360d4832e848b18fc31d842b059e2392053d1c3014e08ee0948207011214ac03a423184621b6211cc6d90dfa08c60cf807e840f08e40738013074a06e454d82070d522282103c23900260e940dc8a9b114205ec10380f903ba039c0f580ef030a08e438c8013074a06e454d839f06321e042cf87a912f2260c5ce89410be213ac1c882308473004c1d287a912f22e740dc87e51535089e11b82b2840f1ea44bc8b9d040e004c1d281b91536089c3f24207829e039c00983a502f60e7c103909b06321f82103c013074a06e454d81f1153210cc5d38a8a83e318f40a741c588b611741fe417b802610d40e2804682a3308c0eb843105ed03e607c8151014f029c0094151922e111c85940f981f2004c073839f025205440448047063e0e8c01e817b00ea015c357800b029e07c437f8917010e075c66885c11086267c4ce847f020a044c31d891f0b8a21dc0188b7e82f7054407c808902521b8c69b415181f21b8c009839f086a0e9417e820703ae05ec0a882390dfe27542ec42398b562a6404087a905ba25ec17f8bd11c5e12b20bdc20700260e9421a80e702f6053c11c86ff213508e621a820703ae03e417e81290dc63704223823b05fe0912103c0f905fa04a46dd8d21010d03e637180130e12308c38586f7014e04a4043818901ce0c6400980f9074a0eac1038a9884631fa45c5844f15163bf42514207937e2d4c3d4897b130225e44c18bd110a62d2c5ce89410c821f54834822f1be20ac41fe40f9873e011c03b83a3007a075c31880f9089e11542518efd029503e67328419083e18f40a5804f02f211a2053c05103720e94103401381ce026421a8231154e0c6435480f9155a014440b838b00261c240534013902e0c6481a8e49002503e611c80f901ce08c455386a90632093438c8781184e1cb42b6808681f302641288231154e10d441b8aab01f20ad2128c0e704622a9c35483191f6a1c243bf8719049b348c04c423184620262125c19f0241091e22381468473026411c82fd046308c46968128848b1c8c7e9423b873e039c21a80570d5e11341884239813210d4073811904721c2415a4239823208dc1f9881d056908de0fd86b50632091a118d1c30555089e39182fc830705e4007414180ae1374075818281b70d140158141041e036c3d68979173a089c6fd80dc844f1b8c6fd80f3a156466a06dc02b0282036c4de8ae880070c0400140db841e03cc06d420f868a0ebc06a40f38e5a1b5a06dc7ab1306307c8d48981169635fc32f8cdf150e2bbc53880f30a1e1a6c497875b1fe6000c12580da828300ac052809d0022022401e80a9028a1c6c1688ca11f322ef44cf8223044e092c4398d0d125e000c06d41398112) (ReplayFast.packedGroup 6 0x45554077800201da09cc001153104be0008a6e8253000456a412180022bb2088c00115e9040e0008ac881ef000454240f380022aea071cca11f32267416f82b8817b0aa447a400f8332004c05e824d001d02f605e80131dfa10441a081a5001d033e05e8013091102f637d81f0816f070424440af811a1eba055c4fd00bd0236000897b12f223d4749831f041101ae61386d8805b00b400d404d80021eac4bc8b9d09f10116000832103b5007e2138f22802705e445f801280030134225804d08863e14000804d216a051403580a9008a026404e801f02961c3c0448d0f1e65007e000804f009a18b40bd801e809b470c000806b011a00040a2806b0152011404c809d009a02246878cd0809b01ac054820d077a052a000c70f000101163878001009a02740088045216a0514055821b1e0203641db8331088601ac05480890fbe1c4c7cc82e9177a092409c404d89ea01160268001028a02bc04e8011008a01ac0448cd1133a214c064833920d6092a057c00100d6023606486ff215501ae387800104420004046804f0b8201ac04e8045015e000432f8099025222c45bc831f008d02be000806b013a0234027865f0c5a00040c5804700d60114046804f0b8209d47d7814a80d7000433486ff011a013c057809900d63d0c7b58111020a00f403a86af03d6050434340af8fc60234000804f0c5a02f2046c00104d602dc04e8075000244ec044406b8002013c632899f1716052c316822680a7098c5494001a3860002026c81108e21e8c03588051dea43b2000c05315de023422180af15ae013454387a912f626045d88d7f1696033c78080d91f0a1f7c0a48ae90dae245c69584b1201209c431d850f0312000401840cf80a62bbc0268a870f5226045a5808d08862ab48c38f8515d102ee1e681d701ee0592026c053015e2b5c046844315de279c121818b21ba082c5bc83cb155a07345658abd095e1ea4316898112f235fc6258b4b009a2ba436b865f045e392c26981c8815f112c046c053015e02348cd827500a6033c04680af00a6466c19c824b13520a0454d820f0f5625ec429843304da2ba436b8cbd20d1023605780531536038c05d87a912f209d455e8519017a023457440bb82ba02dc05d40e380a6417c56580cf016f09ac01540af80a62bbc556800b016e2ba407180af00a602dc574800b155a2a6c57789e704860f5c0798ad70f5a26046bf8b4b0dae08bc594821f02062b2c357805704f609f40fe82ff17a63c72081c5ab083a1b9c081863f09b103ce05b8053005602ea071c12f150d033e3168ad6815f014c05b8ae9155a2a6c5778a71191626045a58e0f00a62a6c5388c8b13022d2c4bd8c2b016e2ab44f38243015e2b5c647871505761b5c725863b0406225431f82cc815f090c0298a9b14e2322c4c08b4b1afe25ec61580b715d2002c5568aef13ce00ac56585ab0dae08bc057841d02061b9c37184d92156316455e40b780a61bfc05b80f281971c640cb40b7816e014c54d8aad063e002c13583d715ae1eb44bd89811856312c316804d02863e12026c6ff0fb2089c029826b0cd22bbc565804d1b2d02de0298aad153629c4645897b12f230ac62880e315ae352c0ae4053819e014c22180cb1c0a02da065c0cf00a6009c06581210f5226044bc8d7f173a05ec128817b088648041348cbd199505ee1e68c8d0e2642aa090c0cf00a6110c10c88491ea5032e27a80538196014c69689bd044e3ddc05ec6ff0fb2089c3348f8517821114223848d033e08c469291971cd220240bd812080a7014c06780bd15a2002c3d6897b12f22e740658c2b24822a54553831f13b6002c3e883e1086642ac48b81d702f2068406c818704ae0d42029c00b177e074c00380530e9610cc05e81d3000e014c00580cb019e1f44855891719a2075c0bc89d7154a2a4c53f8acf03420c7c3d580d912f63a546158351040209120e9c053001610f406580cf03a6015c35783d700a6002c2198dd52156245c3d681d702f225ec4bc844d034230ac5ce80d919a22a945498c5703fa09fc13d849510de16320e9c05300161eb44bc8b9d03a602f409d843307c2002c3d68979173a08ec02980cb019e1f4485586e3122e33440eb8179154a2a4c77281a1063e0b7406c8e95056e0912029c00b0196089c12980cb044e002c05e80cf03ce001c53b89c7153a1eac3918052828710645e0834d09ce050a0f3c66907ae079c0b386af048d079e11386ff0fb219a46cb87ad130225e46258b9d04d201362d58273009a09bc462851682bb09ac7c28bc109d6067c18940cb9a5a3b6405ec0bd152a057410780cb0299057606780bd04d600ac16b40bd82ba02f40a6820f206102f606780bd0782057409286ff04da26a436d87191a4502f6005814d017a057613589bc819f34b40ae8443019e112c7c2914b11622b8a0aecd2d04b2079c0ae82751eed057669681e714d62a546458979173a09640ae8dfa83cf34b45358a95191625e45ce83b10c5a079c5684275886626240bc8f5282bb057433483bf04ea1abc6d98217048d09d637f87d90cd2016c139cf851782111424e80b9033e02c46bd827484db15a464e42599a5a2a9c53583ab04da2b443d68979173a09cc13c8a950c5a007c12c427987561eb44bc8b9d12f630ac56889db191e1c5413c9201161d09e615d87d10489)) (q (ReplayFast.packedGroup 6 0xd1c192863b09fa00c42f24057802e083c005815f03f608d40b380b10546015c1d880610d52038c19c84650c62103c5b18efd02fe09940c040e381c62674650907481c718f403540b18dee19a410786a90632239c02b81fb02ce0ec403080ef025202c431680e2816304a411a80b10c5a03aa077c3b1041e018410786a9015e04ec31a80e381c600d2057c0af0f5103ae05c8d7b00fe06945a480ea815f25ec006817a80c30db41108119007e00a4025c11100c22af2014c1c300521ea201fc11904421aa418c86690dee00d40ee8689009613ac5a480ef042e061407a81e5054200fc39f85ad015d070e08b810283572abc08bc693022d068611a85da815f1bdc39f8780811b01440a185c90cbe023200bc017015e00620c7c9d7154a2b0c53f81150f5d011603b8045013a00440a585c90cbe107c7b940af802e06e40028051031e050c2e4865f015d063e10a801682b325ec4bc800d18a21ef2035c06b151d048e54e81ad1511038e27384dd1dfa1224104817924920602036cce1159d00b637b86691aae00d2014c97b1302003441a4017802e01bc00b81db002e00a400380e30f5a25e45ce8123034204e407b81750f5a052433486f700da18b40a0831f23ce113c065802c8247005c01480070c7a038e5478129139e2ac453d87ab12f22e743218ca107d62b3c0248aa1040a37c409680e185de1904127404992f22e7431880488053005c014806f809e18f403b4029802e00a40ed406b8252003455840498cd21bdc232806a8053005c024813b01c21eb44bd8bb117d225e46288b9d0c7a01bc0a087e908720dd401440e1802e012409d87ad12f22e74036863d02e901b62328979173a19a437b862d00d7347c016c01322e21b6c36c8239029e0a740d484310059012600b817b0092019e547863d027101263d6897918a22e7419081ad0252338c7864017802e011c02480070296051403b800f013a0024650865f0c62267c03381f4801f19a437b806d1af2267c03a8c651b46003a024c145014a01dc02483e1019e027400880091942197c4ce8bd10fae01ac45580e2819f083401c815880d7190c320820a80930c643548077029600344ce8ca10fca027438c86690dee1e040e7806a802f01243d689811696038408889e715362a1c8cd8643019e2ba43208ff30c62019c565801709f6070c261821f02460bbc1cc824f084a063a091c4fb035637e453881052181019e03380390d4e068c3c88066819f279c4bc8c510cd21bdc6bc8acb1b4604540cc80cf155903863d68979173a012400381cb01c201b40ba40e18092001c07087ad039625e45ce806d02462d4c61441238f5a25e45ce898116960fac71f81eb1942048c6f882a905a507ae5ce8e3f1942275c56184fb0d26122c08b40e18092001c3d681cb01c200e431880678d4e13a40cc80671e2a1e643358195030226a410e842f0829038635384e9067211943188195034607bc07041cb92f22e744e38a770fca1fa421c83eb039619a437b8d79155e1a4c08a851a80db1bdc33487e90fca0b9422787190dfa007410e806d1b260d04218841082b31aa437b815903ba0d020bacca102850126354831900922a6c614871916a604fe33486f71af20152045c22d051901ce12e86410589012618c86a9009204443d6898112f2312c5ce8ca10fca050c38c86690dee00d43c08d79099e167c08181f30a1901260ba808b009200e403984eb09c60d040ac813f0c62308c0cc822682b31aa437b8c0d03d60612039c17500921aa401a80170c6208bc0cc80630bd5005e3d68981169605645748acb155a197c27d801703861a7c2e580731bf108be1eb86a90f5a25e401c808b0c622fdc0cc844f00ce05440ee80ef0be1089e0bc81e0827f0d0477e83190d5207ac52086310302105450684111f86099c151404982ea1aa4121850909d2046401a81590f5a25ec4bc89831636314460f813f14e22ba45568f370cbe043c85e831f06fe23d42c8822d0b9a012209fc17501161eb44bc8b9d12f630ac01c86a909d204fc18c8631044e1e643358195030219ec3f487e5089e1c6420887810b6a3bf2113c69d09d21aa4345879d03fa0c741a880d901bd022e354808b035a271c54e8aaf044e00d426780c2844f2af40e58c2884171f5c127408b8d5213a401a81590f5a25ec60b800d157a2a740458ab482eb1aa41df820b08ca0ce41068175027e18c40f4c1a30f2219ac3a9818116c5068e6278553184605e424441758442083423283bf06321aa402d806304fa0c3c0d181e901ca06142f5867d09d6138c77e80f502ea104a110c33908ca0efc354815103d607740c28b4901de417406b868702ea13ac07a420d8d5219a437b803503d6077427580f502ea1222105c3190d521eac4bd8979001a2e7455e8ca1156a19a437b803503d607742758c4f030a03d439a803f0e7e0152104c4651a5105be2718e7e800300040b741b7800206da086c0010219080e000856a802b000400a4201800213020f9c00110f9037600080dc83e300044784137800204da0f3c00123c1076e000911c83af00040f941d3800244920e4c00106ad07060008eea834300048ad418b800222120bec00102f90626000921c830f00048dd417b80023a0a0b2c001241d057600090f880df000403741498002278a0a1c00115cd020600080808283) (ReplayFast.packedGroup 6 0x2c6c4bd88db17a2049c53a80bf064e11545e483fb027a022a003c7ab02f6000c6968ab70082072a001c00300ee0854001806f000e000c04481450e4601dc29580750c62000c03b8047028a1f944ce800d029600440058007002e003c06d80a90cd2007c38081ce802f000c00b80768023000c00c8010803f3bf40148297041100460018007028a022402380a500ee1c8c00880a9019214ac3f28075133e26744d0863d1a2234345e88d7f009e143c4978643105205cc12782cb0a22017c4b68883013a121404c8631002e07b40cc803f1cce06d200bc63103323e92008c003028a001c0448723008e01dc29587e500ea2674006814b0c7a013c08c80db0d3a19a40e78dbb0c6210c40bc8183036a06a43678fdb02a9000e00b8139002204bc1d8800702421ea44bc8c5113022d2c5ee8149007603dc00f80510c5a04a40468eb11c822e0c40185c90cd211f40c4810909fa13a40dd82110d1a1b6c0fe871904aa143c001403b802e1ea44bc8c510272007c028862d025202342e4866908fa073c0c4401f802e001c00dc1211a5a037200bc2150022005c21a800701ba012c00380dd0022005c21a87ad12f2314458d8b9d03a2001c11d8aa714d60fac18f810f1be233e4214823f06fd005e10a800701ba178400380110456001c06e81d10022001c5358c8b035a18c44bc8ab7173a37ec0c687e50c7a066c05b81ed18c50046008801b029204e407b820f0f5625ec4bc8b1b18a2007c0a0831f0452479c1bf81af002e01442e48b830179005e09c820f002d007e008801b0272083c3d5897918a20f0400f80510f4611c401d808c803f0044003801b0272083c026401b8022006c10a800701ba039c003804b01ce0744073800713b62a9c54087ab063e479c4bc812d003e117422d8b9d07d6038200dc215003500ee0e388068037004400380dd0036083c2f0401b800e037400d803b03a2001c0e0403b8c62001c3d68979173a37ec6148719007d006e00380dd002207447bb40118036002c00880510372014c3d5897918a200ec02a862d0275015602881191b46040a029c215002100ee02980508023006c005800701ba00ec008404b914230a201dc12b0036012c0ad801b000e037401c800b0f5a25e45ce8631047604640cc8d2d158a00ec5538dfb0186303426788a48097001c06e800b00aa012c0b28bab02410156005800715122a5438f8a8a8097295400380dd0016048c0d6823b0f5a2adc4bd898112f2260c3918bab17a235fc5ce8941003e05cc41481c480370f5c025805103721e8c2388e2b00a6005419c8753205636fc5a4888b003619bc40585550db2015409d863508f90156337818502dd014e029905f020618b408c812880a7014c0ac87a880a704643d4897b0c5a01aa025c00701ba17840258053000e03743d4863119d61c64900803f02b5014e00380dd06da04ac0298119015d014e3d4897b001a06aa025c007008b043406e403f8cd2119419c8d77052e00a438084eb033e13542bd40298466122200bc007009900460e48c28801f1af40f18046800f005c0058007000a00540dc8051001e083c022400f802e002c1cf881708e2001400a83190f1e12ac0ae819d03ae03d40078e8f0531003e18c881702e20e2c5248154800f005c005802900ee011c003803d075a02a401886a90632051403b800f17a2214c006814b019e027400880090faa41a420c8304801f05144ce8ca10fca027438c813e800f00a40a280170016012c03a803f000e014c0a58077001e00c201fc03f00a7027400480a2807f01dc01f8030809700a403b801700160e7c0258007029611940a882bf0061012e03b8119006318f40274029802e0e7c01489bf1536012c06a8a5d06321aa4018805b151a09f427d87a90d2637e410f898112f204245a58b9d18a21a7c21c84ca8063005c1cf800b0052012c54d80d5063206843548a5d027226fc01884e9006a014c5b28ca1133e319402a833908ca015c75881e880af005c00584650d52041482e82030345015600b80d50d5213a401a805319422674429899f1a1a055c02a85c90cbe1a7400b839f00160c640d086a91ef2037c7df806100ae13bc28e8e290d45018633581df036a49342c9846d20b9015e2748d790dc6308c36190830e690156650899d10a6267c632865f10ea22c42fc85f71cc603041968631048100c6018813880972a6c00b800b06da04ac02581171519012e00b800b073e1a9c033811909d2180c69e81251e2a2e446a780ac8053005c005836d076200a4538804b022e298a025c017073e002c107831903420ec44db812f0d52012c0298ca1133e267442a8c6517a206dc32187d70c820b3c165886500aa172402b85c104bd015e3c683390bbe13a40ca81fd1806068c1a9866b083206046cd4055916202ac2fb404b802e0ec409786690dee35e4018c63d04bd00a600b820f0762002c03080310096076c10783b106da00a409d863d0206050c0f38ef08097005c00583b1041e018401880b5073e01540258017073e002c10780310762018405a805506da015c0e140558dee19a4354831908ca015439f811d03aa1f740b182610d11015e00b800b0762083c03080ae8063005c00583b1041e01840ed8017001602c410781fb043e14241d8806100ae04a40ba818b0286079c4cf865f1162247c68686a30646))) (q (q (ReplayFast.packedGroup 6 0x1c92181290c5a0042010c021004b000c1e68007066610b4152836301ba020482290530f522fec25240218c6200460018007085a0ccc01a83cd06ca0b041b1829b03361e7401c80030582066c1e68333085a0d94646807d06c60a6c07684e10362133410480250a09003e0fb8002800f000c008800f00a2001c0108215001d008602d8589020a4312008c00f00a2001c0108011005a016431a8026805b0044007805100aa000c048800f002201443d4805312f10046001802107a20034020802b000e01642dd803b001e01443d48981002235fc1d58e7a8043000c0078589020a4314028401994f60ecc532400f8f52000c003839f001e0064010802d1d2e096c040801f009e01344bc8631173a010c6fd402d803200b40038131004201743d4402d801e011400180830042003c06e8081003e131403e855f22421ea44bd897917622e74438802d02f637ec6dd84b3014d00b600c800f014215f418d800f010203740108007073e1ea44bd897917622e7443887e9089e129420c8fe90de205ec321841a8043000c003839f0032008474b83311d3a1314275804f005a18c40cc80cc805b1ea40018007001e0064010804d073e3a5c1988e9d098a013c4bc8631173a00b2010c00f00660804001800f003200cc3d48979173a25ec5e8808101ba008424380830b2e007c84286648077012c0034019801e03741fb8003007e003c04080dd000e0e7c0238291003e4054031803b0f52096c67581c9240218c400c403b80062fcc0b6884709d6031c01d404780060cc401f800f01ba001c1cf829103221abc10c816908324054609895709ce0894023844f0dc62c844ce8bd10faa04da01fc003001e0374095809100be0f443d4806112f245445ce87e908aa00fa030c165026d017e001800f012204ac06e836d07a21ea40e189a719d5017633f805b12f23fbc8a8405b81ee0ea40a0405982820eac097404f81ee0ecc097400f8006003c003804f025e0ecc02080f6809f003c088804f02ca30f4088404f86da003c01a812b03860442026ca87076629c2013caa107562992007c631001e015c0038e970f5219fc4bc8b9d0fca1c6401c839f0016013402c400b8006066407d8003004e021c220800a809729841d58a9c807f001c0d58aaf187a0dc46fc400f8c62013c0018007073e00a43d4800f04b60164001819b06621bdc334804308820d9402580f0801f015c014800f0f5202d402e8007073e049401f805992f22e743f2863d1bed015e0208002804f000c2f885ed0d06138c203401192f6214c5e889c3154a47cc38d89490cbe34cc2118615037d001e003801100ae04bc3d8897918a201440138d4b0281004602b800700a2004402a40278006014486985888023000c02b80110292001c1e8803301ee008408180270f6204540a040338216000a013c003079a30b40c283310f46020c3ce401180ae001c07980110206358c028401180060144013812f008203dc0088141064e20c2008c0030082004400740278006009c0198588806b000c01a802680af0854003405398a2172431a90c6809b000c37b8669029e1b640e6879d0336084c1cd86890d4e4442003c007022201340e88120809b001c026805300ab18b409440538006001c02080f7022203cc02985270281014e003804d002217243d88cfb03110136003804d000e03cc0298003008203dc088817d12f22c6c62880710282003c0f3818880a7000c02080f7022200a47a48140800f001c06e800703b6000c0038041150e014c55e8055155a0c9c2e489e70f56065c77389790d22413a02ac00700a600443d585c9175e2b2a029c053000e0372029c007157a014c0018041150e2ab4114832713ce1eac8f3897908a2114c58d8c510bba044c2658a0880a7001c027c02903b5012e00181a501f1011e0018219037900ee0018665028e1a32003c0070f5a25e45ce84870c62000c3d68979173a001c04083b7003e13146fd86691b7600640cf86d91df239a47338e19023500b600b8dbb1bf5005e00184eb033217c442385eb189e0e6c2948237012d001e31880068023000c19883b71d3a13142758c23006a35e42da81fe8017000c611866503ba1e643368847069e17c433e8b66800f000c01680390f5625e45ce80410fca1c643968007031e19a437b814f0db21b6c0e6819f0f3a066c0cc839b052a005a003c0030f5600b401c8983183e010400386a7004e46a400586690dee1a240688d790426066c008402d80060edc0208029001e017405a802d0ce600ec37b803f04b6010c03c84411a4a023c0d280f08087000c00c84c4807f000c05d8003098a308c1db83310032067c36c8ef90e7e077c3c98dbe805b000c0148041001e00b401dcce120e9003e3538035013e01640fc8003006a016435383b7202a13148a180430cd6137429a8095001e1a1a01ac003076e1a9c198808302a500a600183b70662066474e8c23098a13ac2f880cd108e35e2008c0030cd21bdc06280350aa61a2426e816b0022084c078817701ad007e00183b7066201e42208ed305221faa00cc07d0cd236ec0cf8d24802f444413b84ec80171eac4bc8b9d0d8e2c6c3218fc907d60bec03288ad00e6002c0388aa48023000c611901500fe086c0628d690d1e1e6464d81e0801f1de40b0400d80060f2c10c856301fa36ec04d400b92f2) (ReplayFast.packedGroup 5 0x50c334847d01960072001c00f0022001c000846b0086001403280f7009e04d40018143002a07c432f80690281003e10a8000800711ac02a8027005a19a421d8073001e000c44587ef0366047a007c669005a009c21d807300a636ea002c007000211ac0328055004e00440168005102e003c0808061006a012c6f680e901c9003e0008817000a001c235806500aa00445918027005a12a484383171cbe039401a803b1b2500060098111021a0044009812f000201643d7897918a226045a581410222001c02181871a960092000c0210002004c00d40018026001c02180f70046050411481d3000e010c07b81410452009c008802d0cd211f411e8d79009a00040fe800f0069008e0098011000e010c0278027022211940238063184630a402d87190006062a00cc011000e010c0108e968027004c003839f0022009c02180411d2e11946cd8209007e024c89180e480271eac4bc8b9d002600646fd801900261eac4c08b4b1afe25ec4298bd1000e0f844f391a715d22bbc36b87d5165241a4699907b03260b7c2b28206803300643d5897918a20044003802d004629c45568039181a043c2df85f88047001c00c802d0072303402e80130086008c31a804880bb066c0268043047901263d58979173a2b444e78aa118c623ac5d5892308ba0bcc53d8aa1002229943d58979163626045a58ee91f9e392c3508661076a041c34a401980260374009814d000e010c01f40138f5625e46288b1b000e010c00c85df002601b40108049150e2ab411482ac80931eac00c801300da177c0108979173a3cf44bc8c511ed5008600380270022076403140138032001c0138635002600846cd80388033001c0218049003218c401bc199005200e401b807100b617c2024c7ab00462b5c00380490c620092011c0070086008c01fc00700f6009c008805d007e11946cd849f01260e4a011c039004501b64bc8b9d002240845384019802200640368ad680f7119c14e8064806f00b40cc879c800700dc00140798616000a039c3c9000501c6042800280d703fc0014067898a000a032c5ef0005018e047800280c30e0c001405f8322000a02ec1a70005016e423800280ab2f1c00140538afe000a026cd6d0005012e5808002808f10dc00140459cc2000a021cb790005010642e8002807f0edc001403b81fa000a01ac369000500b61998002804f10b4001402580720082011c003066619a411e8d6d0791008600180210336361a010c00300260a7c36486711a761bec05c40118006001c199842d079a323416082a506ca01ec076801100a204cc5e3846b004617bc0ea81350945004601280030042)) (q (ReplayFast.packedGroup 3 0x40018031000e00040028009013205143918033007a1f94087899f1a2231942fc878d005e02a4006802a8013001400080030102007c03380310002001400384e7028a1c8c019805f0332005c01e80a90dc61c042f88bcb013a37ec06c830105a23e644cf8223049202ca003c00500020222002c005000e0142002c005000f18c40014005800a00dc0028001028a001c00480570152052c014809901a61154114836f00020e7c1d3800b0079001e00286f70cd200a40cc8039008a01e427181a500d63492002c00100dd000e03b8001801e001409080030292001c00080550086006401080f70f5e05044c08b4b230e) (ReplayFast.packedGroup 0 0x18215000e000400280750a560512002c0030c62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460639 : (runProg 6 (evenMask 217) (s2460639,get4 s2460639 0) p2460639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h96 h107 h112 h114 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460639 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3257,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3950,Z856,Z856⟩,Z1459,Z2263⟩,⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4044,Z1004,Z1004⟩,Z1578,(R u114 Z2580 114)⟩,⟨⟨Z469,Z3653,Z469,Z469⟩,Z1170,Z1773,(R u114 Z2785 114)⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,(R Z1347 u59 59),(R u7 Z1965 7),Z2908⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3311 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3976,Z900,Z900⟩,Z1490,Z2320⟩,⟨⟨(R u71 Z313 71),Z3509,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1633 96),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z521,Z3713,Z521,Z521⟩,(R u57 Z1223 57),Z1837,Z2810⟩,⟨⟨(R Z682 u110 110),Z3884,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1377,(R u48 Z2016 48),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u115 115),Z3994,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1519 96),(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1675 65),Z2710⟩,⟨⟨(R Z551 u44 44),Z3762,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1261 121),(R Z1874 u5 5),Z2836⟩,⟨⟨(R u71 Z729 71),Z3908,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1407 96),(R u57 (R u43 Z2067 43) 57),Z3097⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3413,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4018,Z980,Z980⟩,(R Z1558 u32 32),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u114 Z1725 114),(R Z2752 u125 125)⟩,⟨⟨Z577,Z3826,Z577,Z577⟩,Z1312,(R u6 Z1909 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3934,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1428,(R u46 Z2122 46),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3956,Z872,Z872⟩,Z1466,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,(R u96 Z1615 96),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u43 Z478 43),Z3660,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u96 Z1191 96),Z1799,(R u114 Z2790 114)⟩,⟨⟨Z633,Z3868,Z633,Z633⟩,Z1358,(R Z1979 u47 47),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨(R u51 Z907 51),Z3980,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1502 u32 32),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3515,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4074,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1637 96),(R u114 Z2686 114)⟩,⟨⟨(R Z526 u107 107),Z3721,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1231 57),Z1842,Z2814⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u48 Z2025 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3373,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z4006,Z956,Z956⟩,Z1525,(R u46 Z2354 46)⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4111,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1682 65),(R Z2726 u61 61)⟩,⟨⟨Z557,Z3787,Z557,Z557⟩,Z1283,Z1880,Z2847⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,Z1411,(R u57 (R u43 Z2076 43) 57),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3424,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z989,Z4027,Z989,Z989⟩,(R u96 Z1563 96),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z446,Z3606,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u114 Z1733 114),Z2757⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,(R Z1320 u122 122),(R u46 (R u6 Z1920 6) 46),Z2890⟩,⟨⟨(R u65 Z821 65),Z3938,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1433,Z2158,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3294 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z878 114),Z3962,(R u114 Z878 114),(R u114 Z878 114)⟩,(R Z1477 u125 125),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,(R u96 Z1620 96),(R u51 Z2606 51)⟩,⟨⟨(R u43 Z487 43),Z3670,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u96 Z1198 96),(R Z1822 u52 52),Z2794⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3876,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1368,(R u71 Z1994 71),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z3984,Z919,Z919⟩,(R u96 Z1510 96),(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3522,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4079,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2690⟩,⟨⟨Z530,Z3737,Z530,Z530⟩,(R u121 Z1246 121),Z1849,(R u51 Z2819 51)⟩,⟨⟨(R Z709 u47 47),Z3900,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1391,Z2040,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z162,Z3380,Z162,Z162⟩,⟨Z968,Z4010,Z968,Z968⟩,Z1545,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z409 65),Z3578,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,Z2738⟩,⟨⟨Z563,Z3801,Z563,Z563⟩,(R Z1293 u58 58),Z1886,(R Z2857 u115 115)⟩,⟨⟨(R Z760 u32 32),Z3918,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1415,(R u57 Z2083 57),Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3433,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4031,Z995,Z995⟩,(R u96 Z1567 96),(R u121 Z2532 121)⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4165,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2768⟩,⟨⟨Z609,Z3839,Z609,Z609⟩,Z1328,(R u70 Z1938 70),Z2895⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1445,(R (R Z2168 u110 110) u122 122),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z886 114),Z3972,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1481,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u71 Z309 71),Z3500,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,(R u96 Z1626 96),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,(R u96 Z1207 96),Z1828,Z2806⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1372,(R u71 Z2003 71),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z3988,Z935,Z935⟩,Z1514,(R u46 Z2339 46)⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1656 1),(R Z2698 u115 115)⟩,⟨⟨Z538,Z3758,Z538,Z538⟩,(R u121 Z1255 121),Z1860,(R u51 Z2824 51)⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R Z2061 u112 112),Z3087⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨(R Z975 u52 52),Z4014,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1550,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4135,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R Z2747 u125 125)⟩,⟨⟨Z567,Z3816,Z567,Z567⟩,Z1303,Z1895,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z787 u112 112),Z3930,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1419 96),(R u121 Z2107 121),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3439,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4036,Z1000,Z1000⟩,Z1572,(R u114 Z2573 114)⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,(R u71 Z1155 71),(R u51 Z1752 51),Z2781⟩,⟨⟨Z616,Z3858,Z616,Z616⟩,Z1339,(R u70 Z1950 70),Z2901⟩,⟨⟨(R u65 Z837 65),Z3946,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1453 u61 61),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3258 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z868 u50 50),Z3951,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1460,Z2264⟩,⟨⟨(R u7 Z286 7),Z3467,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1579,(R u114 Z2583 114)⟩,⟨⟨Z472,Z3654,Z472,Z472⟩,Z1176,(R (R Z1796 u107 107) u115 115),(R u114 Z2786 114)⟩,⟨⟨(R Z627 u69 69),Z3863,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1348 u59 59),(R u7 Z1968 7),Z2909⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z3977,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1491,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3510,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1634 96),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3716,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1225 57),Z1839,(R u51 Z2811 51)⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,Z1378,(R u48 Z2019 48),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3997,Z951,Z951⟩,(R u96 Z1520 96),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),(R Z2721 u61 61)⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1263,(R Z1875 u5 5),Z2840⟩,⟨⟨(R u71 Z730 71),Z3909,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1408 96),(R u57 Z2070 57),Z3098⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3415,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4020,Z981,Z981⟩,(R Z1559 u32 32),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z440,Z3601,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u114 Z1727 114),Z2753⟩,⟨⟨Z578,Z3827,Z578,Z578⟩,(R Z1317 u122 122),(R u6 Z1912 6),Z2886⟩,⟨⟨(R u1 Z804 1),Z3935,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1429,(R u46 Z2124 46),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3263 u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3957,Z873,Z873⟩,Z1468,(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u7 Z296 7),Z3477,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1616 96),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,Z1193,Z1800,(R u114 Z2791 114)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3873,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1365,(R u71 Z1988 71),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z911 51),Z3981,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1505 u32 32),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4075,Z1057,Z1057⟩,(R u96 Z1638 96),(R u114 Z2687 114)⟩,⟨⟨Z527,Z3722,Z527,Z527⟩,(R u57 Z1232 57),Z1846,Z2815⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,(R u48 Z2028 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3375,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,Z4007,Z957,Z957⟩,Z1526,Z2422⟩,⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4112,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1685 65),Z2729⟩,⟨⟨Z558,Z3789,Z558,Z558⟩,Z1290,Z1881,(R Z2853 u115 115)⟩,⟨⟨(R u48 Z743 48),Z3915,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1412 96),(R u57 (R u43 Z2078 43) 57),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z4028,Z990,Z990⟩,(R u96 Z1564 96),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z448,Z3608,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4162,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u114 Z1736 114),Z2761⟩,⟨⟨(R Z601 u5 5),Z3833,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2891⟩,⟨⟨(R u65 Z824 65),Z3939,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,(R (R Z2164 u110 110) u122 122),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3295,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z880 114),Z3969,(R u114 Z880 114),(R u114 Z880 114)⟩,(R Z1478 u125 125),Z2276⟩,⟨⟨(R u71 Z302 71),Z3491,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4058,Z1035,Z1035⟩,(R u96 Z1621 96),(R u51 Z2607 51)⟩,⟨⟨(R u43 Z490 43),Z3680,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u96 Z1200 96),(R (R Z1823 u44 44) u52 52),(R u114 Z2796 114)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3877,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1369,(R u71 Z1999 71),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3985,Z925,Z925⟩,(R u96 Z1511 96),(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2691⟩,⟨⟨Z532,Z3739,Z532,Z532⟩,(R u121 Z1249 121),Z1850,Z2820⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1395,Z2043,Z3083⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z972,Z4011,Z972,Z972⟩,Z1546,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u65 Z411 65),Z3579,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1715,Z2739⟩,⟨⟨Z564,Z3803,Z564,Z564⟩,(R Z1294 u58 58),Z1889,(R Z2858 u115 115)⟩,⟨⟨(R u96 Z768 96),Z3921,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1416,(R u121 Z2096 121),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3434,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z996,Z4032,Z996,Z996⟩,(R u96 Z1569 96),(R u114 Z2568 114)⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4166,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u43 Z1748 43),(R Z2776 u50 50)⟩,⟨⟨Z610,Z3840,Z610,Z610⟩,Z1330,(R u70 Z1941 70),Z2896⟩,⟨⟨(R u65 Z832 65),Z3943,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1450 u61 61),(R (R Z2169 u110 110) u122 122),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3303 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z889 114),Z3973,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1486,Z2313⟩,⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,Z4062,Z1043,Z1043⟩,(R u96 Z1627 96),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,Z1212,Z1833,(R u51 Z2807 51)⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1373,(R u71 Z2004 71),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨(R Z947 u115 115),Z3991,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1516,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1661,Z2700⟩,⟨⟨Z541,Z3759,Z541,Z541⟩,(R u121 Z1257 121),Z1864,Z2830⟩,⟨⟨(R u71 Z723 71),Z3905,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R Z2062 u112 112),Z3088⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨(R Z976 u52 52),Z4015,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1552,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z424,Z3591,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4136,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,(R Z2748 u125 125)⟩,⟨⟨Z569,Z3817,Z569,Z569⟩,Z1306,(R Z1900 u69 69),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z792,Z3931,Z792,Z792⟩,(R u96 Z1420 96),(R u121 Z2109 121),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4037,Z1001,Z1001⟩,Z1573,(R u114 Z2574 114)⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,(R u71 Z1156 71),(R u51 (R u43 Z1754 43) 51),Z2782⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R Z1344 u59 59),(R Z1952 u110 110),Z2903⟩,⟨⟨Z840,Z3947,Z840,Z840⟩,(R Z1454 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3259 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z870 u50 50),Z3952,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1462,Z2265⟩,⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1017,Z4046,Z1017,Z1017⟩,Z1586,(R u114 Z2586 114)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,(R Z1184 u32 32),(R (R Z1797 u107 107) u115 115),Z2787⟩,⟨⟨(R Z628 u69 69),Z3864,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1349,(R u7 Z1971 7),Z2910⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3978,Z903,Z903⟩,Z1499,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z315,Z3512,Z315,Z315⟩,⟨(R Z1054 u69 69),Z4072,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u96 Z1635 96),(R u114 Z2684 114)⟩,⟨⟨(R Z524 u107 107),Z3718,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1226 57),Z1840,(R u51 Z2812 51)⟩,⟨⟨(R u7 Z688 7),Z3886,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1379,(R u48 Z2022 48),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3998,Z952,Z952⟩,(R u96 Z1522 96),(R u46 Z2346 46)⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z4109,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),(R Z2722 u61 61)⟩,⟨⟨(R Z553 u44 44),Z3784,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1269,(R Z1877 u5 5),Z2841⟩,⟨⟨(R u71 Z732 71),Z3910,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R u57 Z2072 57),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3417,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4021,Z984,Z984⟩,(R u96 Z1561 96),(R u57 Z2505 57)⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2755⟩,⟨⟨Z579,Z3828,Z579,Z579⟩,(R Z1318 u122 122),(R u46 (R u6 Z1914 6) 46),Z2887⟩,⟨⟨(R u1 Z811 1),Z3936,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1430,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z875 114),Z3958,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1471,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u7 Z297 7),Z3479,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1617 96),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u43 Z481 43),Z3665,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u96 Z1194 96),(R (R Z1820 u44 44) u52 52),(R u114 Z2792 114)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3874,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1366,(R u71 Z1991 71),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3322,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z913 51),Z3982,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1508 96),(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3519,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4076,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1639 96),(R u114 Z2688 114)⟩,⟨⟨Z528,Z3724,Z528,Z528⟩,(R u57 Z1234 57),Z1847,(R u51 Z2817 51)⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,Z2034,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z962,Z4008,Z962,Z962⟩,Z1532,Z2424⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4114,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1687,Z2730⟩,⟨⟨Z560,Z3791,Z560,Z560⟩,(R Z1291 u58 58),Z1883,(R Z2854 u115 115)⟩,⟨⟨(R u48 Z746 48),Z3916,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1413 96),(R u57 (R u43 Z2080 43) 57),Z3103⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4029,Z992,Z992⟩,(R u96 Z1565 96),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z450,Z3610,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4163,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2762⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,(R u46 (R u6 Z1925 6) 46),Z2892⟩,⟨⟨(R u65 Z826 65),Z3940,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1436,(R (R Z2166 u110 110) u122 122),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3297 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3970,Z882,Z882⟩,(R Z1479 u125 125),(R u46 Z2281 46)⟩,⟨⟨(R u71 Z303 71),Z3495,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4059,Z1037,Z1037⟩,(R u96 Z1622 96),(R u51 Z2610 51)⟩,⟨⟨(R u43 Z493 43),Z3689,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1202,(R (R Z1824 u44 44) u52 52),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1370,(R u71 Z2000 71),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z926,Z3986,Z926,Z926⟩,Z1512,(R u46 Z2335 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3525,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2692⟩,⟨⟨Z533,Z3749,Z533,Z533⟩,(R u121 Z1251 121),Z1851,Z2821⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1400 u32 32),Z2049,Z3084⟩⟩,⟨⟨⟨Z164,Z3384,Z164,Z164⟩,⟨(R Z973 u52 52),Z4012,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1547,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3582,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R Z1716 u50 50),Z2742⟩,⟨⟨Z565,Z3805,Z565,Z565⟩,(R Z1295 u58 58),Z1890,Z2859⟩,⟨⟨(R u96 Z771 96),Z3922,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1417,(R u121 Z2098 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3436,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4033,Z998,Z998⟩,(R u96 Z1570 96),(R u114 Z2570 114)⟩,⟨⟨Z457,Z3629,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4167,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1749 51),(R Z2778 u50 50)⟩,⟨⟨Z612,Z3841,Z612,Z612⟩,Z1334,(R u70 Z1944 70),Z2898⟩,⟨⟨(R u65 Z834 65),Z3944,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1451 u61 61),(R u43 Z2185 43),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3305 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3974,Z892,Z892⟩,Z1487,Z2315⟩,⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4063,Z1045,Z1045⟩,(R u96 Z1628 96),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z506,Z3708,Z506,Z506⟩,Z1216,Z1834,Z2808⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1374,Z2005,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z948 u115 115),Z3992,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1517,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1670 65),Z2704⟩,⟨⟨(R Z549 u44 44),Z3760,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 Z1258 121),Z1866,Z2834⟩,⟨⟨(R u71 Z726 71),Z3906,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R Z2063 u112 112),Z3095⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨(R Z977 u52 52),Z4016,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1553,Z2488⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 Z1722 114),(R Z2750 u125 125)⟩,⟨⟨Z574,Z3821,Z574,Z574⟩,Z1307,(R Z1901 u69 69),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z795 1),Z3932,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1421,(R Z2112 u107 107),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,Z1575,(R u114 Z2577 114)⟩,⟨⟨Z466,Z3641,Z466,Z466⟩,Z1158,(R u51 (R u43 Z1760 43) 51),Z2783⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,(R Z1345 u59 59),Z1958,Z2906⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1456,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3260 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z871 u50 50),Z3955,(R Z871 u50 50),(R Z871 u50 50)⟩,Z1465,Z2269⟩,⟨⟨(R u7 Z292 7),Z3470,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,(R u96 Z1614 96),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z477,Z3658,Z477,Z477⟩,(R Z1187 u32 32),(R (R Z1798 u107 107) u115 115),Z2788⟩,⟨⟨(R Z631 u69 69),Z3866,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1355,(R u7 Z1977 7),Z2911⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z905 51),Z3979,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1500,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3514,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),Z4073,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1636 96),(R u114 Z2685 114)⟩,⟨⟨(R Z525 u107 107),Z3719,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1229 57),Z1841,(R u51 Z2813 51)⟩,⟨⟨(R u7 Z691 7),Z3895,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,Z2023,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z4005,Z953,Z953⟩,(R u96 Z1523 96),(R u46 Z2348 46)⟩,⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4110,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1681 65),(R Z2725 u61 61)⟩,⟨⟨Z554,Z3786,Z554,Z554⟩,Z1272,Z1879,Z2846⟩,⟨⟨Z735,Z3911,Z735,Z735⟩,Z1410,(R u57 Z2074 57),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4023,Z986,Z986⟩,(R u96 Z1562 96),(R u57 Z2506 57)⟩,⟨⟨Z443,Z3603,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u114 Z1731 114),Z2756⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,(R Z1319 u122 122),(R u6 Z1915 6),Z2889⟩,⟨⟨Z814,Z3937,Z814,Z814⟩,Z1431,Z2145,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3961,Z876,Z876⟩,(R Z1476 u125 125),(R Z2273 u107 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3483,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,(R u96 Z1618 96),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u43 Z484 43),Z3666,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1196,(R Z1821 u44 44),Z2793⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1367,(R u71 Z1993 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3324,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z916 51),Z3983,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1509 96),(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3521,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4078,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,(R u114 Z2689 114)⟩,⟨⟨Z529,Z3735,Z529,Z529⟩,(R u57 Z1235 57),Z1848,(R u51 Z2818 51)⟩,⟨⟨(R u7 Z703 7),Z3899,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2038,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z965,Z4009,Z965,Z965⟩,Z1534,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u65 Z408 65),Z3577,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2736⟩,⟨⟨Z562,Z3792,Z562,Z562⟩,(R Z1292 u58 58),Z1884,(R Z2855 u115 115)⟩,⟨⟨(R u48 Z752 48),Z3917,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1414 96),(R u57 Z2081 57),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3432,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4030,Z993,Z993⟩,(R u96 Z1566 96),(R u121 Z2531 121)⟩,⟨⟨Z451,Z3611,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4164,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2767⟩,⟨⟨Z607,Z3837,Z607,Z607⟩,Z1325,(R u70 Z1935 70),Z2893⟩,⟨⟨(R u65 Z828 65),Z3941,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1440,(R Z2167 u122 122),Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3299 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z884 114),Z3971,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1480 u125 125),(R u46 Z2283 46)⟩,⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4060,Z1039,Z1039⟩,(R u96 Z1623 96),(R u51 Z2613 51)⟩,⟨⟨Z495,Z3690,Z495,Z495⟩,(R u96 Z1204 96),(R (R Z1825 u44 44) u52 52),Z2803⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1371,(R u71 Z2002 71),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z929,Z3987,Z929,Z929⟩,Z1513,(R u46 Z2337 46)⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1655 1),Z2693⟩,⟨⟨Z535,Z3756,Z535,Z535⟩,(R u121 Z1252 121),Z1852,(R u51 Z2823 51)⟩,⟨⟨(R u71 Z720 71),Z3903,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1402 96),(R Z2059 u112 112),Z3086⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨(R Z974 u52 52),Z4013,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1549,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z417,Z3585,Z417,Z417⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1718 u50 50),Z2745⟩,⟨⟨Z566,Z3806,Z566,Z566⟩,Z1301,Z1892,Z2862⟩,⟨⟨(R u96 Z777 96),Z3929,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1418 96),(R u121 Z2100 121),Z3199⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3437,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4034,Z999,Z999⟩,Z1571,(R u114 Z2571 114)⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,(R u71 Z1153 71),(R u43 Z1751 43),(R u114 Z2780 114)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,Z1336,(R u70 Z1947 70),Z2900⟩,⟨⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1452 u61 61),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z3308 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1488,Z2317⟩,⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4065,Z1048,Z1048⟩,(R u96 Z1629 96),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z512,Z3710,Z512,Z512⟩,(R u57 Z1220 57),Z1836,Z2809⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,Z2011,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u115 115),Z3993,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1518 96),(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4102,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2707⟩,⟨⟨(R Z550 u44 44),Z3761,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1260 121),Z1869,Z2835⟩,⟨⟨(R u71 Z727 71),Z3907,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1406 96),Z2064,Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3412,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4017,Z978,Z978⟩,(R Z1555 u32 32),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z433,Z3595,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,(R Z2751 u125 125)⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,Z1309,Z1905,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3933,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1425,Z2117,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4043,Z1003,Z1003⟩,Z1576,(R u114 Z2579 114)⟩,⟨⟨Z468,Z3652,Z468,Z468⟩,Z1163,(R u51 (R u43 Z1763 43) 51),(R u114 Z2784 114)⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,(R Z1346 u59 59),(R u7 Z1962 7),Z2907⟩,⟨⟨Z847,Z3949,Z847,Z847⟩,Z1457,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460639 ok2460639)
