import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123159932829786) (lf 286739) (lf 286739)) (lf 12819226791) (lf 121510330671253) (lf 679987)) (node (lf 2080579607) (lf 136901614182553) (lf 68725718556749) (lf 3383707)) (node (lf 12684861589) (lf 6644392003) (lf 1585320401323032608) (lf 3424597)) (node (lf 125906229502117) (lf 14832738507) (lf 16712016041) (lf 119856968712216))) (node (node (node (lf 13691617436) (lf 138554169589866) (lf 13691617436) (lf 13691617436)) (lf 417811) (lf 999917878962176150) (lf 140754200232120)) (node (lf 10330428896601853558792) (lf 105016045559963) (lf 139103322218701) (lf 3227925)) (node (lf 10805829783) (lf 55531042086981) (lf 6778806307) (lf 3375457)) (node (lf 97318121824421) (lf 14966989007) (lf 129207851638955) (lf 136350717116456))) (node (node (lf 10403094675) (lf 103915996995749) (lf 1117015867454554264) (lf 1720444884026638398)) (node (lf 50031738707987) (lf 68723570860077) (lf 52232909938719) (lf 3162411)) (node (lf 123156108132504) (lf 14430101703) (lf 6778806341) (lf 3359091)) (node (lf 129204361715875) (lf 1728595) (lf 69826438324303) (lf 117660227125306))) (node (node (lf 46732801187861) (lf 1396149973103722518) (lf 990912328639266970) (lf 17249050849)) (node (lf 2214830107) (lf 4228341791) (lf 140202699612367) (lf 3391803)) (node (lf 29139809902627) (lf 120410416439491) (lf 15637995687) (lf 3391869)) (node (lf 12685025453) (lf 14698569923) (lf 140203773485231) (lf 2080894)))) (node (node (node (node (lf 1597587) (lf 138553095848026) (lf 1597587) (lf 1597587)) (lf 167129056133164) (lf 972894631594852500) (lf 1728691)) (node (lf 5838725143) (lf 136351858360472) (lf 123709890978005) (lf 3244301)) (node (lf 1302559) (lf 13624729795) (lf 141302345490649) (lf 3359063)) (node (lf 1026919682631049378) (lf 5436465227) (lf 16712016041) (lf 136349643374616))) (node (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 12148170899) (lf 136903762043093) (lf 8389369917)) (node (lf 119309428007063) (lf 105015911276699) (lf 9298167940976811344076) (lf 3424537)) (node (lf 12819095707) (lf 125908377247941) (lf 1876195) (lf 3514795)) (node (lf 8560118005452542083208) (lf 16040714443) (lf 129207784521898) (lf 1474612))) (node (node (lf 12013723795) (lf 103916265447573) (lf 12765570287955625001034) (lf 140754603065534)) (node (lf 120407194837147) (lf 103916399665325) (lf 123710025195735) (lf 3375413)) (node (lf 6644080675) (lf 1477237857080344584) (lf 7047258149) (lf 3539315)) (node (lf 1053937981860438178) (lf 5704933395) (lf 17114718443) (lf 128655343566906))) (node (node (lf 117108257235091) (lf 3825639449) (lf 53332555817037) (lf 3187075)) (node (lf 2214830101) (lf 8523341871) (lf 9371954918371161194702) (lf 3547567)) (node (lf 55528894308389) (lf 981897982156300482) (lf 130857454583974) (lf 3359103)) (node (lf 4228243499) (lf 51132995624981) (lf 16040927409) (lf 125358553464916)))) (node (node (node (node (lf 145138219417609) (lf 136354475212896) (lf 145138219417609) (lf 145138219417609)) (lf 97318457409704) (lf 1540282755446358086) (lf 206716307046456)) (node (lf 118208171532435) (lf 34638576115739) (lf 121510733455565) (lf 3162383)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 141302345474257) (lf 3359067)) (node (lf 11342766243) (lf 5302214727) (lf 7449960491) (lf 102265856147496))) (node (node (lf 1543675923) (lf 29140480991253) (lf 136903762043033) (lf 17181941948)) (node (lf 6789122479188201341064) (lf 855787295844221082) (lf 9298167940976408625308) (lf 3244315)) (node (lf 14966841503) (lf 1026937276964839618) (lf 1925347) (lf 3391845)) (node (lf 58827831894059) (lf 8781650092566125297862) (lf 7181475885) (lf 123157382692916))) (node (node (lf 7748434236364146507923) (lf 846777897163571348) (lf 12765570287405265141786) (lf 141304359002361)) (node (lf 102815008776339) (lf 139100906021021) (lf 123710025162959) (lf 3506485)) (node (lf 11476967587) (lf 58829979639883) (lf 125909316706469) (lf 3424633)) (node (lf 4094009387) (lf 6107586579) (lf 1958095) (lf 1736788))) (node (node (lf 117108525703317) (lf 8120639513) (lf 68725718605909) (lf 3260675)) (node (lf 6241624093) (lf 105015844126878) (lf 9371954918370892693662) (lf 3457353)) (node (lf 99517145063587) (lf 5436448843) (lf 66527500738601) (lf 3473791)) (node (lf 7449600047) (lf 1531274456545771540) (lf 140753462165712) (lf 139652204838996)))) (node (node (node (node (lf 147339658756124) (lf 136354743648356) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 12617996332616565440534) (lf 141303956185305)) (node (lf 117658348609682) (lf 11584825526706189451290) (lf 139103053766813) (lf 3293455)) (node (lf 4228112407) (lf 46734412128323) (lf 9445746397716005126304) (lf 3178845)) (node (lf 1384489) (lf 7449862223) (lf 61030076801067) (lf 119858042454056))) (node (node (lf 1812127763) (lf 11363446580124630417428) (lf 136904298930329) (lf 69826438225983)) (node (lf 7969822190145161560200) (lf 1548349) (lf 69825498701911) (lf 3277089)) (node (lf 53328528777241) (lf 5839118407) (lf 15772442787) (lf 3342701)) (node (lf 102815948431523) (lf 1513262256791076940) (lf 8389435437) (lf 138550545711156))) (node (node (lf 46732801122323) (lf 4228276247) (lf 122610245001371) (lf 141304358969569)) (node (lf 837756402579759250) (lf 1135011022429847708) (lf 140202833862815) (lf 3424567)) (node (lf 12013854883) (lf 129206509478091) (lf 1044961022799544484) (lf 3539321)) (node (lf 11879686315) (lf 14295916691) (lf 17114718443) (lf 1867876))) (node (node (lf 954848893111279762) (lf 66524279021593) (lf 68725987057749) (lf 3449251)) (node (lf 14832345243) (lf 1144019321196232862) (lf 1585320401457348688) (lf 3178833)) (node (lf 125906229436579) (lf 630853) (lf 16712016101) (lf 102264782405656)) (node (lf 16040468655) (lf 121510330785941) (lf 1153052362061512880) (lf 128657222615126))))) (node (node (node (node (node (lf 548883) (lf 125358956118106) (lf 548883) (lf 548883)) (lf 16040452263) (lf 990910679573217476) (lf 203416228479026)) (node (lf 47830836387863) (lf 101716906541208) (lf 68725718556701) (lf 3178761)) (node (lf 14832345237) (lf 13356277955) (lf 123710025212113) (lf 3473749)) (node (lf 810742502202319010) (lf 14027432133) (lf 16712016101) (lf 123155503644696))) (node (node (node (lf 385055) (lf 139653681234026) (lf 385055) (lf 385055)) (lf 3959840803) (lf 972895731106496662) (lf 136904768684216)) (node (lf 10330428900450345598984) (lf 103916399648939) (lf 139103322218653) (lf 3277077)) (node (lf 12819112095) (lf 117111747289283) (lf 7181459523) (lf 3408225)) (node (lf 101716168335525) (lf 16040730831) (lf 130857656139978) (lf 138549740404776))) (node (node (lf 12013707411) (lf 103915996995733) (lf 1794139) (lf 141304358756543)) (node (lf 10404224882845128286226) (lf 68723570810925) (lf 69825364451407) (lf 3195179)) (node (lf 123156108116120) (lf 117661570228418) (lf 6778806309) (lf 3391859)) (node (lf 129205167055019) (lf 5839167571) (lf 69826438324271) (lf 119859250413626))) (node (node (lf 10182836931263069331474) (lf 1396149972701069334) (lf 999919527894007962) (lf 17249018081)) (node (lf 1946378261) (lf 8523341883) (lf 140202699612319) (lf 3440955)) (node (lf 55528894275619) (lf 129206509461699) (lf 130857454813382) (lf 3416479)) (node (lf 12684992677) (lf 14698569875) (lf 17114718415) (lf 117661971955796)))) (node (node (node (node (lf 1597603) (lf 139652607492186) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 990909030104334484) (lf 15168323762)) (node (lf 10256777031044749778962) (lf 1531963) (lf 123709890977997) (lf 3260685)) (node (lf 2214846491) (lf 14161600707) (lf 141302345490641) (lf 3408215)) (node (lf 1368103) (lf 5436465223) (lf 1925227) (lf 138548666662936))) (node (node (lf 1695919) (lf 12550824099) (lf 119311441764505) (lf 208915598639164)) (node (lf 119307817394325) (lf 105015911211163) (lf 8265136760400524181660) (lf 3490073)) (node (lf 14966579355) (lf 116561924366530) (lf 15772459235) (lf 3260771)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 1071985919098699946) (lf 116560312827956))) (node (node (lf 14161207443) (lf 101716973625493) (lf 12765570287955625000986) (lf 140754602934462)) (node (lf 102814874558611) (lf 103916399665309) (lf 123710025195727) (lf 3391797)) (node (lf 2886000675) (lf 1477237857751449608) (lf 57731139018789) (lf 3252619)) (node (lf 1053944578930204834) (lf 6107619411) (lf 16040943823) (lf 136351925076026))) (node (node (lf 99516339626131) (lf 8120639541) (lf 68725987057755) (lf 3195139)) (node (lf 4093911069) (lf 8523341855) (lf 8265145767599913156766) (lf 3162439)) (node (lf 55528894341157) (lf 1053955576194228418) (lf 130857051930790) (lf 3383707)) (node (lf 7449468971) (lf 46734814781461) (lf 17248936113) (lf 128657088397396)))) (node (node (node (node (lf 1245321) (lf 138553498501216) (lf 1245321) (lf 1245321)) (lf 1466419) (lf 1540282755446358038) (lf 25233924152)) (node (lf 86871620378770) (lf 11584834534455804051498) (lf 139103053766869) (lf 3211535)) (node (lf 2080595991) (lf 1613893) (lf 9445746397716005191888) (lf 3391835)) (node (lf 11745435815) (lf 7449731147) (lf 7181459531) (lf 1376296))) (node (node (lf 1812111379) (lf 33538661720085) (lf 136904298930389) (lf 16980345020)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 1826911) (lf 3277083)) (node (lf 8191210140627843104918) (lf 125358554316997) (lf 1859779) (lf 3457381)) (node (lf 10994736874783114616866) (lf 1712209) (lf 8389484621) (lf 125356405981236))) (node (node (lf 1220629) (lf 828761849185206420) (lf 122610379350219) (lf 17249067261)) (node (lf 120407194820755) (lf 139100905971885) (lf 140202833862871) (lf 3522869)) (node (lf 12013838499) (lf 12175256455500821782594) (lf 128108474179749) (lf 3449251)) (node (lf 368683) (lf 14430150867) (lf 1958063) (lf 1753174))) (node (node (lf 117110136316053) (lf 31339638497305) (lf 51133398294557) (lf 3326211)) (node (lf 10805813403) (lf 139650796044462) (lf 1843297) (lf 3244363)) (node (lf 125905424130211) (lf 630859) (lf 7047258153) (lf 3506559)) (node (lf 11879702699) (lf 1531270608053633044) (lf 140753462165680) (lf 119861129461846)))) (node (node (node (node (lf 1417373) (lf 138553766936676) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 122610110881991) (lf 141303956054201)) (node (lf 1253401) (lf 11584834533905444192282) (lf 123709890928845) (lf 3326223)) (node (lf 6375596055) (lf 55531042021443) (lf 1859683) (lf 3277149)) (node (lf 22542605918217) (lf 100949364644900102929465414) (lf 13355938164155175485482) (lf 123156577386536))) (node (node (lf 5570224147) (lf 11363464594523139899412) (lf 1117015867454570708) (lf 210015244632158)) (node (lf 1269787) (lf 33539064504365) (lf 69825498701903) (lf 3227941)) (node (lf 1297054836638056472) (lf 1468220762757849154) (lf 1876069) (lf 3285391)) (node (lf 129204227498147) (lf 15101206735) (lf 1639368545190641708) (lf 139650057355316))) (node (node (lf 29139004497941) (lf 1396149973103820838) (lf 999920078253867210) (lf 17249067233)) (node (lf 981871590655615122) (lf 1135011022027194524) (lf 122610245099727) (lf 3506487)) (node (lf 15235113123) (lf 120410282221763) (lf 125909249589412) (lf 3187075)) (node (lf 11611234469) (lf 14698602707) (lf 16040943823) (lf 1917034))) (node (node (lf 954862087519248530) (lf 101716973658265) (lf 53332555767837) (lf 3482023)) (node (lf 10805813397) (lf 1597507) (lf 1585320401457348640) (lf 3211601)) (node (lf 99517413531813) (lf 761933) (lf 15638241449) (lf 1245208)) (node (lf 11745452199) (lf 121510599237829) (lf 140753059315888) (lf 136353804124246))))) (node (node (node (node (node (lf 141841429446674) (lf 128657491050586) (lf 141841429446674) (lf 141841429446674)) (lf 16040583343) (lf 8117540287063797563540) (lf 1859795)) (node (lf 5838675991) (lf 136351858458792) (lf 105180088500219139439820828) (lf 3178765)) (node (lf 14832607389) (lf 13624713411) (lf 141302345490653) (lf 3490133)) (node (lf 1026915284316102818) (lf 14832771277) (lf 15638241449) (lf 125354526933016))) (node (node (node (lf 148439304618014) (lf 138555109113976) (lf 148439304618014) (lf 148439304618014)) (lf 12550840499) (lf 999917328870719638) (lf 1153058409375531192)) (node (lf 10330428900450345582600) (lf 103916399648923) (lf 139103053717709) (lf 3227927)) (node (lf 14966595743) (lf 125907840311491) (lf 7181459491) (lf 3440993)) (node (lf 101716705222823) (lf 13893198023) (lf 130857656139946) (lf 139649252048936))) (node (node (lf 14161191059) (lf 99517816152213) (lf 52233044189211) (lf 140203773386943)) (node (lf 10404368998033204142098) (lf 68723570810909) (lf 69825364418639) (lf 3309867)) (node (lf 2617548835) (lf 5436399685) (lf 55531981545509) (lf 3424627)) (node (lf 129205167022243) (lf 6107603027) (lf 1648378493627121710) (lf 123157785346106))) (node (node (lf 10182981046451145187346) (lf 1515577) (lf 1810525) (lf 1157564759124410592)) (node (lf 4093878299) (lf 69823216705583) (lf 140202699579599) (lf 3277117)) (node (lf 29140078370853) (lf 129207314800843) (lf 130857454813350) (lf 3441021)) (node (lf 846773498580123812) (lf 8043744303020015894674) (lf 17114718383) (lf 119860995244116)))) (node (node (node (node (lf 13020446866) (lf 125359358771296) (lf 13020446866) (lf 13020446866)) (lf 11879702697) (lf 990910679573102740) (lf 2039929)) (node (lf 118207768879251) (lf 34638710399003) (lf 139103322218715) (lf 3293453)) (node (lf 2214846487) (lf 14161633475) (lf 123709890961617) (lf 3424599)) (node (lf 2751782947) (lf 6376005711) (lf 7449960547) (lf 139648178307096))) (node (node (lf 13825851550) (lf 12550824083) (lf 136904298930391) (lf 141304224522429)) (node (lf 119307280490633) (lf 102816351084699) (lf 9298167940976811344028) (lf 3162395)) (node (lf 12819095703) (lf 125358017388738) (lf 15369789635) (lf 3309923)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 8389484645) (lf 117659824472116))) (node (node (lf 12013756563) (lf 103915996881045) (lf 12765570287955624935450) (lf 1153061708313116862)) (node (lf 120407060603027) (lf 139100906021045) (lf 140202833862875) (lf 3424565)) (node (lf 6644129827) (lf 1477237857751433224) (lf 13134550210374361710628) (lf 3375481)) (node (lf 1417261) (lf 5839151171) (lf 16040943791) (lf 138550948364346))) (node (node (lf 117110136283283) (lf 3825541145) (lf 53332555816989) (lf 3219847)) (node (lf 4093878293) (lf 140200551866543) (lf 9371954918371161194654) (lf 3375433)) (node (lf 10773348923201055662114) (lf 1053962173398221003) (lf 1908841) (lf 3408255)) (node (lf 4228243495) (lf 51132995510293) (lf 17248886993) (lf 136353669906516)))) (node (node (node (node (lf 1376393) (lf 139653010145376) (lf 1376393) (lf 1376393)) (lf 434227) (lf 1540278906820018198) (lf 206716307046456)) (node (lf 117657945956498) (lf 11584834534455804051482) (lf 121510733455517) (lf 3244303)) (node (lf 4228112411) (lf 5704818755) (lf 8302034753247350751392) (lf 3440987)) (node (lf 11745419427) (lf 6375989319) (lf 7181459499) (lf 116559507521576))) (node (node (lf 3422724115) (lf 11363464596172608782372) (lf 123709622493337) (lf 140754468700348)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 53332690034775) (lf 3178785)) (node (lf 1318945) (lf 1630279) (lf 1859747) (lf 3391851)) (node (lf 102816082665643) (lf 6510223439) (lf 8389484589) (lf 128654940913716))) (node (node (lf 29138736029715) (lf 846776247694688404) (lf 122610379350171) (lf 141304359002337)) (node (lf 120409073901723) (lf 139100905971869) (lf 123710025162911) (lf 3359031)) (node (lf 15235063971) (lf 12175328513094859710530) (lf 127558718603460) (lf 3473785)) (node (lf 368677) (lf 14698586323) (lf 17114718415) (lf 1785946))) (node (node (lf 117110136348821) (lf 66524279119913) (lf 68725718605853) (lf 3350935)) (node (lf 10537361557) (lf 139650796044446) (lf 53332690051153) (lf 3342667)) (node (lf 99517413499043) (lf 5436448837) (lf 8121032745) (lf 92369177608216)) (node (lf 11879702695) (lf 1531274456545656852) (lf 130857454665904) (lf 123159664394326)))) (node (node (node (node (lf 1679517) (lf 139653278580836) (lf 1679517) (lf 1679517)) (lf 483379) (lf 122609976533143) (lf 140754200363224)) (node (lf 18143619768341) (lf 105016045559987) (lf 139103322218709) (lf 3178773)) (node (lf 6375858207) (lf 5704884293) (lf 7181475939) (lf 3342685)) (node (lf 89464347826477860678582308) (lf 14027448523) (lf 131407411962027) (lf 125355600674856))) (node (node (lf 5570256915) (lf 103916265447603) (lf 1008925627905638552) (lf 210015244632126)) (node (lf 50031738724379) (lf 33539064504349) (lf 69825498701855) (lf 3309861)) (node (lf 123705863938201) (lf 13893165251) (lf 57731139264581) (lf 3309935)) (node (lf 129205167038635) (lf 15101206733) (lf 1639378441197944876) (lf 1523770))) (node (node (lf 46731190542357) (lf 1396149973103820822) (lf 999920078253867162) (lf 17249050873)) (node (lf 981886983818403986) (lf 1564735) (lf 140202699612375) (lf 3522871)) (node (lf 8338730055520019054755) (lf 129206375243971) (lf 127558718357668) (lf 3219847)) (node (lf 12684992683) (lf 14430134467) (lf 16040943791) (lf 2031736))) (node (node (lf 1237015) (lf 136901614280873) (lf 68725987057741) (lf 3514795)) (node (lf 12684894365) (lf 6644342851) (lf 12986944728738600452128) (lf 3375445)) (node (lf 125905692598437) (lf 14027432139) (lf 2040041) (lf 116558433779736)) (node (lf 12819226795) (lf 121510599237781) (lf 811091) (lf 138552827412566))))) (node (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 990910679573217428) (lf 1859763)) (node (lf 5838659603) (lf 136351858458776) (lf 105181121531399715726917660) (lf 3195149)) (node (lf 8117414157133615939732) (lf 15235326147) (lf 123710025179345) (lf 3539285)) (node (lf 1026919682362613922) (lf 14832738501) (lf 136904835899561) (lf 128653061865496))) (node (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 123709622509781) (lf 2072701)) (node (lf 101715094462613) (lf 105015911276715) (lf 139103053717661) (lf 3277079)) (node (lf 10671579287) (lf 125908377182403) (lf 13060772240729089523746) (lf 3490145)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 130857655943338) (lf 102266661453876))) (node (node (lf 10403111059) (lf 103916265447589) (lf 51133398278171) (lf 140754603065566)) (node (lf 102815008792731) (lf 11658617006051033448476) (lf 69825364418591) (lf 3309873)) (node (lf 2885984291) (lf 1477237857751449668) (lf 7047258181) (lf 3506547)) (node (lf 837765199746654370) (lf 5704933443) (lf 1958123) (lf 125356808634426))) (node (node (lf 99516071190675) (lf 3825639465) (lf 53332555817045) (lf 3162371)) (node (lf 6241361947) (lf 69823216705567) (lf 140202699579551) (lf 3350935)) (node (lf 55528357437477) (lf 129207314768067) (lf 127558517047462) (lf 3506557)) (node (lf 7449485359) (lf 1744981) (lf 17248936169) (lf 123159530176596)))) (node (node (node (node (lf 2751668233) (lf 128657893703776) (lf 2751668233) (lf 2751668233)) (lf 11879686313) (lf 1761367) (lf 25233924200)) (node (lf 118208171548823) (lf 33539064487963) (lf 123709890977949) (lf 3326221)) (node (lf 4228128799) (lf 15235375299) (lf 123709890961569) (lf 3490135)) (node (lf 3154452519) (lf 7449747535) (lf 7449960523) (lf 98967321215016))) (node (node (lf 1204243) (lf 1482805) (lf 123709622509721) (lf 17181941980)) (node (lf 119309428007061) (lf 855787295844221098) (lf 9298167940976811278492) (lf 3195163)) (node (lf 14966579351) (lf 125358554259650) (lf 15369789603) (lf 3342691)) (node (lf 1400875) (lf 16040845519) (lf 7181475917) (lf 119858847760436))) (node (node (lf 14161240211) (lf 846777897163571364) (lf 12765561280206010400794) (lf 140203706269886)) (node (lf 120409073885339) (lf 139100906021037) (lf 123710025195679) (lf 3473717)) (node (lf 11208532131) (lf 1663051) (lf 128108474425541) (lf 3408249)) (node (lf 3020251173) (lf 6107586627) (lf 2089199) (lf 139650460008506))) (node (node (lf 99516339658901) (lf 8120639529) (lf 51133398294605) (lf 3227907)) (node (lf 6241361941) (lf 140200551866527) (lf 9371954918371161129118) (lf 3408201)) (node (lf 95119098552483) (lf 1679437) (lf 8121032805) (lf 3441023)) (node (lf 7449468967) (lf 1531274456545771588) (lf 17248886961) (lf 138552693194836)))) (node (node (node (node (lf 368669) (lf 128658162139236) (lf 368669) (lf 368669)) (lf 3959857203) (lf 1540282755446259734) (lf 206716307046456)) (node (lf 117658348617879) (lf 11584834534455803985946) (lf 139103053766861) (lf 3260687)) (node (lf 6375596059) (lf 6778560579) (lf 9445746397716005191840) (lf 3490139)) (node (lf 95668787273890) (lf 7449731143) (lf 61030076801099) (lf 117659019165736))) (node (node (lf 5570207763) (lf 11363464596172608782356) (lf 136903762026649) (lf 2089087)) (node (lf 7969822190145161576584) (lf 855786745484361882) (lf 69825498701915) (lf 3211553)) (node (lf 53328528793625) (lf 5839052867) (lf 15772442819) (lf 3309933)) (node (lf 129204361732267) (lf 6510223437) (lf 8389435469) (lf 136351522422836))) (node (node (lf 46730922074131) (lf 846777897163456660) (lf 121510733373595) (lf 17249067257)) (node (lf 120409073868947) (lf 851282596235411612) (lf 140202833862863) (lf 3408183)) (node (lf 11476983971) (lf 120410416455883) (lf 127558718603428) (lf 3506553)) (node (lf 499757) (lf 14295916739) (lf 17114718383) (lf 1835104))) (node (node (lf 810733705035423890) (lf 66524279119897) (lf 53332555767885) (lf 3416479)) (node (lf 12684861595) (lf 139650795946142) (lf 53332555735073) (lf 3457359)) (node (lf 125905692565667) (lf 663629) (lf 1908965) (lf 98966247473176)) (node (lf 12819243183) (lf 119311307530389) (lf 140753461969072) (lf 125358687682646)))) (node (node (node (node (lf 1679533) (lf 136355146301546) (lf 1679533) (lf 1679533)) (lf 417827) (lf 999917878962176198) (lf 140754200363192)) (node (lf 13745439023113) (lf 105016045559979) (lf 123709890928797) (lf 3195157)) (node (lf 10805829787) (lf 6778691653) (lf 6778806339) (lf 3318163)) (node (lf 89464347826474012186542088) (lf 14027448519) (lf 131407411765419) (lf 128654135607336))) (node (node (lf 10134659219) (lf 101716973740197) (lf 1117015867454570648) (lf 210015244501054)) (node (lf 50031738740763) (lf 68723570860085) (lf 69825364451415) (lf 3457321)) (node (lf 123156108132508) (lf 14430036163) (lf 57731139264549) (lf 3482023)) (node (lf 102816082649251) (lf 123159329751244) (lf 1957999) (lf 116560715481146))) (node (node (lf 46732801155093) (lf 1396146674166186006) (lf 999920078253801626) (lf 141304224751841)) (node (lf 1286173) (lf 4228341807) (lf 122610245099679) (lf 3359035)) (node (lf 1351717) (lf 129207314784459) (lf 15638225063) (lf 3375485)) (node (lf 11879686309) (lf 14430134419) (lf 140203773485263) (lf 2064508))) (node (node (lf 1677910035) (lf 136901614280857) (lf 68725987057693) (lf 3547567)) (node (lf 14832378013) (lf 5033746499) (lf 1585320401457250336) (lf 3391829)) (node (lf 125906229469349) (lf 13758980293) (lf 1908905) (lf 117657945423896)) (node (lf 16040452267) (lf 119311307415701) (lf 811059) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c3f149eb837a0aba348c691004911fe23f89e9858a18aa4f3c1f103de096a4f2c2eb097a18fa02dc05b058a08da4f1c0ef046d27861d285a28d1b006438f868c93bf12fc4eec3cb0821276e23587e492a30854042826904be254420b49d98612168a335c66b000923a647482ae93af070c15749d582b2055c15749d3810a1df24e8c5ad0fd5273e0de82b2939b071415749cb844a0aba4e4c4dd0c9d271e2c3861e938b0f2c3f249c383f61692375c75b0dd5270610e82e305290bd6096813110f10bce17a802705e51ba63b2872508fe1ba431549bf86860e7c1d685f4937b21a411a49bb894e129401044a38942128c01049b9803a007c16b49b784a6093c0808078936b16244a147438e86180a4d9c5830fb126c60b985568ddf0fbc3778348935f175c4d6c2ed0c9126ae1e2885c9353160c2ae49a783c20b5a4d2c1f70be5268e17889a183ee17da4cfc3d30852101a186c45d08be0c341b546918eb61a424cec30506d5253e301894f0821266e10b82348e070fbc381854c9333194432349978cae18724cac1c50b51264e2e385628e031d4c380499186ce168a4c7c5d90c8d1aa63a986a8931b179c2d146e981d613ea36ec6e90db9262e29585549313013406c498780120cfc0498424930b0c7c1fa498382d208e24c0c65312ff173c323489f913e18ea4bec1910ac91bc639f86f1069125ee30789798e0a0fba4bbc2290c1525d61e9841e92e71d3c30a49718af6155234ac695004925be294896d8aee15524b5c3cb096a251a4b4c0250d2e1cec35c813a8e4f1ca4393493f8012035c49f49678a52155a4b2c2bf0c55258e47b862a90ef14e443b496185ba19224afc06d04a925761428073051116762ce82b692b7017c11c495984b61dbc36cc7530db1255e3b988a907dd255602f86778cee0fc24a9c5310b45254638787290db5253e38587630e851c261e18708929b23c43a6494b842a08da384c05f12821a0637e80850d021c24209494987860fba4a3c0850825251615c8632928709f430f494187860fc241bc603106e185249fc36b08c524f6329862e92770dac23049318d021d0449849398ada183a49bc3c70792212a49ac57d0cba187a499c65d0c5d24c610e8602925f124c317466b8eba19aa428c851004924b604284148b37085412e43538b360dcc1a946858d0a006245fc8bf0c2524ae1e1892980be0fc2334c2770c25199e33486668e7b017c11b45c5804a171434c871f0e79249e182837f066124961ea845c8ed31a043b4883e92470e0c2aa49218ba606542b2491f90f60da2482c341120924761c3832a9237002c19f89198ac6245e2b385d3032d24561c383309227174c2fc49118a521562052c273001e0292487c4b7100d215624c8854921b05cc485c52f0aad24263b786790c1d241e39f86f0920b17442b149038a521552480c3270aa923fe0bc855691fb0b8c46f4705914a1d3a33ec7050c2219f43ab48fb83c6008247cc27f0c3d23de44e875e91eb0ae431848f38b9221c2386c7530e1923c63b58708915f05fc45748ef85a618c2476c52b0c151a6e03680d700a10e3e2958556871b0e341c74675804a19d434d48eb857e0a52474c6070b49239e30083f291cb0b3431948e381ae0ada470c0210652156a41cc8390d99237e25c863e91bb139446dc5e30c8d2366100802c91af11ac27d47518afa187227fc4bb09fe0e3e1c7863a8d971d8c36547318ec61cc2355c7290d5519e633c87508d5b1d6c35648d582620bda469c63f073218f2468c2250561233e01280c50d261abe3ae86ae919b10441cb863a919709342ad46bf8cc218ba33dc67b0d7d232632a862e918f1b2434087690c7523162e7864891871854460c62b117f1d3c3b0c7630ec122f621486209177211436448b98b12228a45bc4b70c7d221e1e9842709a610820cfc887033d22d626f842491270b3431846d584b6224c36a48b382fe155a369c3d50da522c645682348da7122422e467f8cfe1b4a457c5850aad1bfe21688828cef19dc37f48ad8d9619de33b88ab8e9e184a454c67d0e091cce1f987038e661cfc38148a78e0a1ca436846ef8dde22963b186fe914709f431148a190c21b3a44fc74d113b1dac3b4489b89ba109244cc46b0c55225e378873f0ea922563b488938d0222463a68612911f0a4c36fc6810dbd221e44386be911b15e430e488b893a18ba444c70d0ea61dba443c67b0eaa1852442c61510d321a436548838cc61872440c217057e08d243fc31f0a9921f608284af070216a243dc3810c5d21e61e98429084121ce1d6887290ef07142d54875832216042b34873840a00b2438c6570c8d21be2ea86530c8d21b6329863090d71cc4434c7630e9d219e024860a90cb0bbc273864e90c7035c22e48618cf61cca42fc08504b9217618f83ee90b714c4305485980b20fc242bc55b0aaa161c0c14849800a05ac4244855892e0082429c5c90b492146349866d803219b4343484f8326081a333c6670009213629b83670b51212e00288498032199c3ad8684908f096c3a688458ed61b52421c2cf0c6521061b284e108b520fe171863c907b0014012866b0eba1a4a41dc693004920e633c8764906f1d043b5874c906b0c1c18285a2906706442b34831864e156a417c17104a520b6415882d04de05fc3c9482d84ca093c415c26b0f51) (ReplayFast.packedGroup 6 0x85c3b68a6f0db21dc43f4877d01021bdc28d85250af201fa040c76f0db21dc410b83d10a5215e4171825d0102286a4d9c9b30c3929ee2bc878494f31dbc3808a7904ca09cc31084310efa21761e2885c94f305a453bc76f0d9a23d44cd43458fae0d143d44a4187a219ba1a2c7e1068a063c3c98a770fb229c413a8571148116f62de80190e7129de3ee84290ea129d6214861c9483290430843458fae0d14539c7e114e312dc3ea47698ed21d32537c523079e1ca2535c13b0a010d161a287e0948b10ac201489f913e18421a2c3451489299633c8a5b8aea1842234c469148f0edc27c4a458ed61dbc33c8a210fb928ae18985548f33248c1df43918576059411a4345831e10a4446418f943a0e440c783450fde202440987fd148e20a21a2ca1d14d60d1441388150f4a1ffc3f8880b148a1eea1a2ca6b143a0d143f187fb0f2e1fcc3d687f5078a119c13a86130e9e1d343ab88a50e26227439383f1089618fc02f80bf14550d165358a1d068a1e3c3db876b0ede19e41378612868b28745358799068a1e6c40882751482281a3ccca5b0f310d163b583cb0ede1dcc380870d0cf21c9c2088a650c2609d41a2879494cb1fb41a2c467068921ee29585a30c5e18c443d8a6494d71f8450e8a6b0fc61fcc3d687f5078a085c233858314ce1fe43b5876f0eda1bdc536c7130b261122535c58314d5291e1e18467148e1daa535ca1d0faa0f2c294861f0ed61dbc36c870d08220cd42b3818b04ca29a61718a1a94cf14ac31786310aaa0e1c532c1050955298e0cb8a25829e155a1cdc8890c750e5e02f846707e1063e1c88a1d144a063c40487fd10520f2c2c1876b0ede1c344a3861d086e1e2a0c7c7e10f52063c3eb43518b06155a0c7ca1d072e1f4a040c081031606340c7407f85c6097412d808100fe062c0c7c18f0cde15942b386950b7e0cd41a883b507350e5e1cb87d494c3031403286a10d61253e171825c872f1e4c1cb851b129d29761d68342929f160c2aa875107f618ba1cbc3cb042e0f9c4a787290d321cac38587230eda1b2438b84130c7e0e5c0af8a5c94bf14a42bc856294bb160c4b34a258f521f8450e8a5d144a1e8252eca1d0ed61dbc33c8a550fb9296e4038a5984ea184c520ca410e990e461c887d894af20ec2d7866c94ab09d43094391943a1f4c1c887d494a715f430f439187221ea2528c76f043a1bda526c0c110950e465278a4d042e0f2c1c887290eda29421c8c39114a318fc3f043918a3a148428f83cb0ede1db4386871307212936232862f0fbd1ae63508688872f0464172863b072e1a2c34886a30d72294422584fb017a2932528c21708da11a434282bb0476266c018827300c9293e17187e0949b0a3409d82731335292e10a8728948b09d41e184670c261d3c3a68757114a23c45224345868a13e251cc799100e05a413a861314721d3a1a2c34507dd292610b87288723112c22480c10cde1bcc1c88410948f1dbc3b987010e1a291639383ef08220d1427c485d88ce2172514ca290185290e086803901c2030a1c8c39106e60d52515c2e51455290644e876a947f1a9434a4a3d827619cc35c4a3b8eda1daa51cc217114a1b2c39482391336147c290806100b20aec333868508ee28de19083ee946b0d5433786f294671ebc25a87ac94631f9c3f284b50fc528be33380bf145b1ad409d4a2b878a119c27c84fb071a1a2c35c813b01c203a422583f10e021c52514c6af1075289e27c83b30be120f6233874f0eae229438987290e4e0fc422584490a3e148427c8033071220f227fc4fb09fe11dc4284a258ed61dbc511c6791443184c50fc26f04d61e3a50eca1d143e200425f87f4943f12dc25c87f2943b20543ff84b51015286e10e825a943306dc2d34a17902211ac40344e589ca2856273802c882f021420b4a1384e209bc3ba4a11902a11ac4054a0f832a15aa506c1c50b49282e1d385a2812f04bc04b4a098ed61ef24c3c12b01b1246e41185ad10391dae171863e8ec7009c27844ed8a72089c30544e989da00a4274475d87ae14dc305475b825e02623a9c5330ac51d2e3a484af08051d26204810308051d1e11483d90c151d160ec85a48e77001c114873a8e87007406c472d82a21cb23a0c16911011cfe22985a28e7701b4397c25304a2078c0c2472d83b6060a38fc53312351b9e1ee898680331b9c00c40058dce0012012c71f00491a5e39d86968d171cec34546738e7619ca338c73b0ce119be3a5866e8d771d2c35d46a58e961a92350c74b0d411b0e3ae86c28d3f1d7434f46c18eb61b0237bc7530ded1ca63b187428e271d8c38946e18ec61b8234cc76b0d311c463b587108e2f1ca438b470f8e521c3a1cdc73f0735180e3a486028e571d1c30146f78e8a180a34cc7410c05149e39785268d2f1cac293468f8e5a149a1cdc6f70735009634c80248d171a5c01240198d1e0062344c689003119ce3458018800b19cc00246718ce20012337c66f0009281e3098810927f0f8c49f49218a6a248243ac53510e926761bf899c940b161c3114a03820a12c4500c01f05b527fe1b2845a93fb0d042b549fb86ca168a4fcc5f3074617ea4fbc26910bd27d6174863c93e719e430946cd8ea61b324f8c3db0c151cd60be85568d271d8c39a468788fe170401286930eba1a1c2da85b3003127be09582b093db)) (q (ReplayFast.packedGroup 6 0xe244068a070e9e1d34370889d052618f42c881af0b7e14a42d2880e8d8716640d946c188f225943af889d0c7e12ec25e863d057e085c36f829303d60a543b286cd0e02110c35a868b10761acc062806104760fc40a3834c8d6f018411d46af897612f423c89650eca19e43578a210f411abe221847912ca1d943668701042e0afc41d86af0d6a0314030823b07e205841a646b587922162352c4c51199148e13a8217057e1d3c3a687610d961b844b289b3133611bc11b837b02c201641f486850d1219bc34c86ad0d82148c06281b305310e3625d838c80ff01fc3d443198d2220ec5178319069a19da18cc05d00ae1a1418c866a89ef148428f866a80ff1f5c03f87de869b0f1c1e4866a814b1b4435588a90d9e241c430805f001e0c7c34780a509ee0d3227fc15f12cd0d160ab81c683df184c3a786cb072211bc3ab87270e9a22740b082330d860b9c1728639027501fe1a2807f03de1f821bac3c30ffd07be352837503de287c3d041ef86ea1a9413a87dc82771adc09d84fe83cf085c309874f0d9608e402f839108de1d5c393874d113a1d5433d863d0c7e12f425d81e70d2220ec35a8685145e04ec28041e783ce07bc2ba819c8d1f0c7c2b983ef0bfa21fa338c1eb10a10bf639483f305fa1a3a119c6130e9a227431f84bb097a18f43a786cb08de1b844528161042e19c437088a502ca05840b4821708ee28bc27e868d10761ca42e181eb0d1e0bf4149823307e519c641e8671078e0fbc17e87288ce319c433786b30d2a03140f5829a8d87184c3a786cb08de1d3444e88a50c7618f425e84bb05ca1a4434a883b0d0a28bc18c883d0cdd0dd635284430f261b0c1ba84bd09761f7441f86390c261d3c365846f0dc2085c318862f0572119414a8293060220f61e480590ced0c661e3831907dd1ebe12e89e7147e022a1bac6c3042e18fc17382e50fba184c3a787570d961c9c237839109fe1adc1ba813a8d6f1ad435b8691145e0e361c684f886eb017c11c816106e91b0e3b786790c261f72352c79304ce1a9414585bf0c6218bc24c82d703c215f42f943758c6218bc15c846500be08dc36888a90e4e24a41fa84fb09f2020409c83750d091a963528a77107d1a9641f8793107a12e425d84bd0ede1b34237876d0dc205940b0821708861a941728695107618c415c823700b21b0c3d7866e8d4b1dbc366846f0eda1b8436c8217088618c415c8237052a016402f80c50d621a94045825c907b1e4c31d876f0d9a0e4441e82e70c761db4370876f0db2085c31882b9052a044c12e483d85c6110c31d876f0eda1b84366846f042e18c415c8237052a016402f80c50d661ab435a813b0ee61c9c339847709f51ebe1e385230ded1da629c81bb0b491a7e1e1841288df085c15e8061046d027e2ba87a3104a11bc25d84bd04ea184c3a786cb13661d344228755120e1b8410b87690c72027c15e834b846e038c14a409f8b7e1b2c3d1882504ea1ebc11c825d04b6279c018818b10761a7c33685290ad6019419a809f06951ebe2df87a3104a09d412d89e70316066c41d866d0a5215ac19a834b876e0d2a3b4c7a3104a09d43b4861288df12ec25e87a3104a09d4309874f0d9626cc3a68845042e206c1c482bd0ed211bc3b8c9e70b891b0e35786c303660a6401980c48c1b003c1a645978a5215dc2ab446f8b86295a1c4c1690ae222144cd434580fe1f7c49787d0860307ac467429180662982060c3a7133901fe1a2807f0f761eac3c787b10f721ebc06087b706021ecc51087ab0f621ebc23383c5096e1d3c3a68713113a112c224863f0c760a442df872910f6165c3da430188ce0f1425b85710c1e1d3c3a68713113a112c31f80bf05ca0a4441e40c18f561ec43d78467078a03043d98389043a0c021c4c7b10f5e12dc3b543018ede1c0437b83ef0a360c4c0c740c1843a12dc3b58467078a1dbc3b687730e021bdc389872707de147c290851d0896112427c832101820e2451a42bb88de28da03fc07f0fad063e2bc855480ff1f841a2818f0f2601fc13a8301096e12f425d87e51012183440186130e9e1d343ab88a50d962274393877110761a5434886b5057626cc517892907de0fc4030866d06ea29aa517c47b08ee19b24d9c2750723085c1c842bb8fca09d410b83c7079219bc0b082391336018402f83e9057604ec3368501876e1402306c2750c261d3c36587310c1a085c0b4857114720fae11c85fd07d61532180ca590f2501fe03f87ef1012209425b876b096e119c1e282170ede1db43b987010dee1c4c39389290892112c3c580bd018202fc2188301136501fe03f8a710ed51dc6172863d0b7e170c43d880489fb05840b28936851b119c1e2821704e6017c49486fd0e0e1c4433f844b051a08da03fc7730e4e1db4389876f0e02085c145807f0fda201c1e28467096e1bdc494844b0892146c05e80c1017e0d3c18088190b26207c43d86310c5e16a408281dd03fe12ac0e3838702a2156a180c3010a3a148433580050d6e1bd409d84fd06e20e241aa407f94e201fc3ea4081878e0f24333407f8ede1c0453c807f0ee20f142338929136610c43c380810f091dc63f487eb0103160c533407f936610c403f826504e629ec30f407f8ede1c043b6821714de1dcc393871300fe0f1423386f7089624a427d8525017a0304517407f8ede) (q (ReplayFast.packedGroup 6 0x287202dc21704e6016c25b8a3887130f9c17186c90c7e1db43b0826701450d1e47886ec85cb10c431141ef8786104204fc4b7141101fe3ef809f0cba01fa0b2c3a506d5044e0f7845a813f027c0b287a104ce204415f821702260b8c3f686c108f225943af86df113a0a54149863d08f618fa089c8110f420afc10b8113100e285c25b86c912ca0b9c17287650ebe1d9c3668711113a1c9c440823707220584367871a82cb027c23b879b04ea0d1c22181650fce281c36882e705ca148a1a3c347071105961f382750886059417384f488f707ac3574477943e225404f82e30c7e234c25e861306960afc3a7876112ca11f4338411385c60d2c1f382e302250c66086825c8603057c2cb409f813e1f743c9876f04ea27ca04fc09f0fad0bf629c860a857b1c4c228409f813e1daa146c00f069107be095846083cf03d40208076813f027c3ee413b81ea102a04fc13b07ce079c04f87a283cf07bc13b86130e9e12dc09d82e30faa1b8425982170926249405d81e683df07bc09d4233842e08ca0f7c4b70faa12e4259821707aa07bc3d1878b0ffa09d452a842b0e9a2114171884683df12cc24989250176287c309874f0dc225144e041e7928a0a5209dc13b0fad051610b8237052a0a4c02c8117060104ee0a28a710f2604ec3e8863f051a0c64403847b08ee07ba09dc7d102761f720a2c14503ce1daa0f7c05f04e618fc17282e70c76085c334887b0e9e2294365823902d205840f7868d0b8213f417e4233857a278a0f3c465042e12cc25c81e70f421e543cb83db08ba02ec25d84bd05c618f41198a230dc508ce14d829503a207ac517883a828b1dac10b84bd097612e40f387a10f2a287c30982e3107e20f43a7874d114a1b2c42287af1436279c02f8929107608e40a2834c83cf079c3e884430fba12ec25e81ef05ca08ca0f3c7d108861f7417181e6863318fc17282e70fba19a40f787570e4e0e32119c05f04e6085c334874f0d9608cc11c41ef80be09cc10b866910f61d3c45286cb0472058418c413b8c7e0b94173887b117a29543ab87270275079e13a81ef03cd22f613a861310d211ba43dc27510f522b616081d30525221610e894e80ff01fc3d448598c7e0b94173862b09f20e34160837710a1211e12e807d08411d6642386108e6f0df41df407f80fe1f8234bc76112c9111623c89da80ff01fc3eb4389900220441c482bf042e2594309874f0e9a1b8444e8295088a18fa1a3c811068e19fc3ac8a5a868f20441a3838994ca1d921a3c2bf133605840af8217046e0e444088389101a20044b2837b08ea1a3436287370d2e0d1c4668a6f0b751a5e3a786110ada259a1a3c6e10d2d01fe1a3807f05c61b243ea471b871a13ec34880e914591b3e02d80550d9d1c661e984088d9f12dc1c684f9107619b43358371079e1122364c46b096e259447b863e8d8311e44b287650ebe19e444e8613121e18fa1a3c3470fc11aa62e385a48d2f00cc01b82990e5207a44d943478d82110c03f83470f360b8c1338165842e0afc34b88110d521d943af86cd0dbe227411b82950c7a18fc46980e30066059408b88ce8d53085c15f896506f6216424280e701de0a5411b86cd0dc51a5e10b82bf09ea1a5c3af86df113a0a5408b863e8d2f085c15f896506f621644f984850dc6039c14a4485890a19cc38d44f5917e0afc1c4821712ca27cc37184f501de1526456823689eb0dec10b82bf090a1c6438e871b0d5a00641c881d30b6a1b2414c80c50002000c01e86970d310d1e3608443042e01fc15f82e30d521e541ea834704ca13d431f876f0eda1b3433c87610dc2259423f8295052611f40e986890d421aec2a487a10d9e09a43ba46cf886e18822a4c2770c1e074c36780650476051c2a446cf800200cc11d85498a9205b227ac26509721e5c50f88bd0f410d1e10b82bf06960d1c31f876f0eda1b343b086e1133608dc4b282950526073c0a3803308fa1a2434686730d761b14359816d018a16b401181b2868f0d2c10b82bf097a12ec1a387650ebe1b3436f889d046e0a54149863d00660c021a3c4b90f2e12ec25e84b30696085c15f896508ca11f427a86710c261e84214899f14ea100c4ba80530ada0c4c19a82370d9e241c1a34671842e1d3c3a686cb0dc222744cd82930c7a075433846a984ce0d2c08940a381460d2e10b82bf0695044e2218217057e044c3b2875f0d9a1b7c44e8237052a18fc01984bd018a1ac43508a3900c9044e22180a3842e0afc4b2847d10b228d431f876f0eda1aa436686e1046e0a543398033110a1a8c089810b00ca003c051434b88fe1d943af86cd0dbe0d2a02dc47f1072016a51cc4bb097a085c15f8a350eca1d7c36686df113a08dc14a82930c7a01541804a35897612f410b82bf12ca11f442c866d0d1a20ec39b8a350c7a1dbc3b686cd0dc2221414a4a35842e0afc2e181eb052616ec37186cd0e81216610b88588d731ae40324a2188fa291a4d9c595036523364cd839102c2212a447c3270805221610b8391046e19cc01986b3018921ee45689b28d831f8403f82e30d821f5a0b2c217057e170c0f5880f052614c42be86e30d9a266c3a0815f0aae203200bc2170eca1d7c36686f70dbe0a54149814d0b3206cc00b8165018a016411d48618d5a1a1242cc39103a6223c36446d18f36085c15f881104ea) (ReplayFast.packedGroup 6 0xad409480da966f18cc168c2d1166b0b3c01048e18c0a2382599c6050b492cc6329893d165f18c416789ba965b093c4ae8254965716b43fc4a978cc22a5a594c3d30fa52c9e31e88d30b892c9606d802102520b3c0dc82ae9647172c2e6802c9643206c2b887a2963f075c1634b1d8786278c3094b1b892a12440104b1989c2138c0164b17912a29aa3f3c3a907b6118c44d845b01f21f9a58ac03f012527be09889ee8937126c24f8020962712442304b118b52168c0ff81c6961f168c2d38539161b07f40e34b0b892e22f43184b0980160d8c0e44b07845a08ac0064b058bca193a3f3c1270fcd2c0e2bb8564960306f42d24aff8a3a20da048c09100192bf6096805095f717c439bc39d0e6d2be6171821d04c52bde0ec8210835306440d44af5885a107a579c1e3055d2bc644e87110c7e18ec22481f107261712577c36706852bb62d687b295d716b43da4ae9843a1e9a573c38106d52b96231845b01f20362571c01b09611f9e02380d8888b11143f3847110012b8608082da95bf07f42d24811840600b2052c273014919a61e28810895b09dc3344017845e005a254c4a9003a12b227ec57309f902962b980a49023085c40840178c6e005a372c2170dc9282e1d78a0a9527174c5494a0f8a6a283a4cac539132910562ec841480b7074c02d434583f60d124dec1511379201e0238806945711e45158948936f001c0bc89b695bb0d0c56dc1970acd2b66115860a95af0f4c3054ad5896e11ac27c4ad3914a2522568c14f0acd091620582450c152b3e0038076959b017c1348236959701cc13d825282b305640cb4ac982a2061244dc3db11352b1e10a825e93ef08544fb4ac5801201da561c9630c792b0621b847c8a030dec2804abf829e061255ec00701b12aee31f81198232104a55cc3c312f52ade241862a956b02ec4684ab387c2182a352c8f1113a1a92431c3e310c52ac60bc8254955f1dbc3808a2b07dd2ab61b3845a91cf09dc334805f11cd04de09b84fa90d7183c435854c9557035c15a458f8e9e1d34389889d0892163c31d4331860e0cc2554c0d708c12a9e183832c90cf012c4334aa58a5228aa05cc0b7017200fc04c4aa380e6101a4e5c2cd13950d2e41a834a954308941278a9f85920b2c0104a9d8e2e1dca520c3d314812a6e297855a948310a420143cf879e290254cc225117d2a5e31784a314530b3c31840e788a2112408a80e714512a561e28836952715fc510c1930ac90ed651084f909f60ed407588509523006439c85ba951f150c42448cd87aa23344924a8d820a03e41594a8b897e18ea544c37f06d12a1e07b80d8950b127435f49bd83b6071a423c26b042a26f430844158a6215aa190c3210636211a1cac415072a104a541c163043208e2382c70507e52a061e1873380be1cca148c2911101264e29885dd132529fe2ec864894fb194c32443b9801e18341dc83488e6715cc18f873309f90a3618f828c94f711c44bd4a79879629e227ec16909fa17fc43f4317862e147c2a64a79897e104a53bc3bb0be129ae25f863e94cf11e44a44a6588b60ebc2d14a618bbe13843274111821e044431f4a5b8c9e179c3254a5984420f2439443b987160ee252bc2cd04a9295618d83ee948f11c43154a3f8cba1d4251cc3c508e20fc251ac6630ea11c662158718945f15fc2b24a2d8d7605b2511c20505ed13160e182ed056d0ce626283390821285e2c08622940f16241414681878a24ac25f8680814b017c05244fd82d215cc27e494d8b821a4208dc2eb04ba046c31f48a98c26253420a472b8b0a15722a5c72b0c061ca4454867f0e9e0fcc11c854b0c2927ce1ea840a93cf12dc31f844b05ba02ec15846e5878a279a163c6730dca0b1a4f3c05f1021278e34c874c93b703c4076894093670ba44f3863c9327070c2d243ed87da08e24b6c8a50e5215041f749678ba215924b2c13102560aca052c169014a08e227ec31f10fe08e42fe84fc929f10c41408620925316e428f85211095243e05c80b5024204fa47dc02b05e1233e190831b109523361d38460824b049409f44f5884e13d245fc07304a122f616982d50041229e318862f0aae041447d487b8dba180a1cbc3c5072d21a615881dd056d21262ff8234908f058c424483d8a62264a41cc52104321ca21e6c66d0799204615f8471046e229c1f84807824e024a3cdc5330f2f14d400643cd872a047441d41ed84ba07b412f4337879a0cdc20a471b80aa086c11b46ed8b8e1592368c1df0aad1b3e194896c8cd3017c33486c990d208da0e7c147039e06ca360c14902d91ade1e18413129a184a357c8a90e5519c63e984bf0fa913de41d84f70d31149e18483a50685148e24d832c89fb229c1f944f587a6101a002c0050a4d11f62be862288f71c943748a210d0905360a687a888ef100c1c4c30506970dfc19642e188ca25120f5c3c507dd058605d8298829b005c3f040318062022a08bc42b080d01fe170883a802f005c3eb405b829a26ca00bc79300fe0afc10b805b05c61b243e8847912ca1d7c36f889d052a18fc469863d022e085c3af86df052607ac14a87650d9a0094345883b0d8a1acc00b83c9069a03140b086b6852320e44b240a3907208da02dc07f057e085c1f38389096e12f4171805b04ce0d2c05187650ebe1b3436f823705220a521c8c3d307aa)))) (q (q (ReplayFast.packedGroup 6 0x193c00e801f162617bc27184e101b22624003802d0396081c2af860a85f32e4c3ec42a18bda160c32185ed0a9e0f8418382a105f22c6c22f833106060c141d182f70b1207dc305818715590e8e17683b116d621c41d1802c830f08940c345ed8aee17b222fc307060a0f842d48ba1106a0aac231813108bd2dae17684e1005917b62a78307060a190c15082f9163617a42a782f90542124c1838303060a0f8432182dd0ada0cc42f68b8d176a118a48ec26b0f6517b617683b1005a17b41d088da8bd306f42d443b185da0bbc01684e10baa0ec2198c1310661061e11581868a9f24742f483d50c86153c588cb070c15249e1128926961b0aac2314a2994522152556c2a7053a0792505c13100592306460860e81f30f8407c44ed8c1613b45b540f980120d9c07c49ff891e00824d1c7ef07861ff2321c5770c8526863e080850ef125264c48462923b2474150467d8cfa252247dc2bf0f511d0e50f87dc8c87190c1794645840a2682321c2a105f212243a184e117761384322864302622efa3a1c2f907aa0a842f48009060a03e22f4c2a106970e1c1964331805204a44ce846285f30a841c3833281f3118c07c812901b10a865bf88fb05f21d0c2a7855317420cc41938bab05422f2400642a1968a24940de82a10b4a17a40f24331866204c417c88fb0e86153c5d08bc506950cc647d82f9178a0cc2493ca9f04a91d0e3a182f911f60f541c48461055614c42d4434b8696117e1d7802c8697168c2d3860505561182198c45b08be181415585a885f30cc41a58bab11f6153c5d082f906962eac47d83310a9e2e845bf89271416190c32284cd0b4a2eec0e381d90bed249e5d08925124e036400d8b0d0b4a172417c434b91f60cc42a78ba1069604c4505802c869723ec198854f16fe0b7c1a5492787c627fc016434b978a2ab4195433186962dfc47d833117560be45bf88fb06622eac1a583d5108200b21a5c8fb040a0d2c4d14331924e2e7c4d1802d1716116c50583af0662007c5874aad803e2c424d1c20514322c3a47dcb7f155a154c47d89a317622ee417b49a3805607f40fb8b8b133a2aa4230800d0542033c19289a2979300b41d38aa987c62aa25d8c2ed16320bb45dc886317862ec24afc22912bd2f161bf8305065523ee47d82f29347079401048fb91f619145dc84e1099a2eec32189a2971f2e3c3e089470ef12ee6014899d173d23ee5bf8b8b08ba116c09488fb13392ab63a18bb916fe2ddc06b8bc317562f145118aad001a0c0c183856a978f0f543054bc585da2ec25e1c30500192f06181834297730bcc3a18b7702522ee427086450c8613345dd8bbf934200b25dec27b04a12eee1c183be97731d0c1ea8bb78712116a3a1c743124e0cbc1f0830708c22ed6154860a976720ac3ee474396fe1d0c4938b9f05f2249c5d8c02d175f13845c5845a950f2a1c3194743924e2dfc5c5874308c12e660208b988e87009c3a14b8b87c20f8c0064743865e0ccc004874285b3007400f82d896ff2dfc5c583d5175308ac5c44b9d82ea07925bfcb7f17162eac01681fd040a0f545ce852f0b4a2ea44ce845b005a08140058a0f175b106c1a14bab826204a44924ba987aa001c2038b9916ed2e765ce853917412e760138b8b0016001c5bb80d9003a0cb25c5cb7f00162e745c5852f0aa62ea401680d50262117c4ce835f06552ea61158201037f06fc0ae4ba785da2e96177802c97472d043084b9d96fe2e725d0c20515bd2e76005832f065614bc2a9801d06fe2e745cfc1310252117a5cec007005a236406c81fd08c218240ae4b9b8f9a1f263e385ad0f912e6607a80d896ff2dfc5cbc02b00520bc2475c21711d51c16382860e971f1f041e187be970b2e143f44b8d89662e525bfc5770afa2e3446682a10c660b742b68b7f171e12cc1d38995172b246c5c38b90971f2e341ea800b171e116a5c9c5ad0fb52e4640f88190b5a20925bfc00b16fe2e3e1ab832c971b15dc5c5c00b065d246e48d882896ff13845bf424f84fa093a5c4c5350c152e1e484863e970b11e4406486b8a3a21aa5c1c21504b52e0623c87d696ff116c5bec3d5065d2dee1c1832a96f300841af85a2955b080417b4099824e011c04c42df87c22ab203fc2df00fd295e1128a5696ef0f54466899d08c1152620580530a912dd62fb85f103e607642c2821096e725241f783c50fe506a60b881a896e317643274b6f8c162db61138b6b845200325b4c60704a52d9e29485630ad615ec0cb49b18a5215ec4d84b65965210ac5514b6388561c640398407070e26ec45e825782f6095a38cc0730e312d86046842496bf14a42bd8564949b02f45264b5d8ca6222a53ec5d714f92d6e193852d0aa901de204874900ed2d663f789d193a21fa2517c5cf145d19a602f87bd0cd21f7a5abc33f00192d5619f856a96a71aec3444b51868200b25a7c5df0c9d09e6299800c833f09e4007819e969b0e7c1a14b4b886a126c20340b5802a10ec05a494d8b8625325a4c471089d2d1e1e284670ced2d0e5a1845c968b0f544928b4388b6033c1af802092eb10a44ba49eb859e27aa5a0c2710ef5222e318862f094a22f2127c171049d197e32f888a94bb159452e8566838307040164b3f8c1205d41698254967b0d0c2b54b3b8bca1922470cb3b05a60b544704b3b8c1209541fc86329673) (ReplayFast.packedGroup 6 0x21de53083650bbe21dc5c58b0c945319745144c51845a27bc4348ae100a1313e31d85bf14192ace29b8ab2989b009c06a845d08c60e045018ae309620ad40818afd189a0dac00581c8989b0d9c0e2800c9897161c4594a2b914a28aa528ca510ed524ae495878c9893251c3c64c478cae2cea4e3c281138d31162958ba0988701841f846878b861a1a592c0071649067e2ba819e988313cc00b4b6384f62d8a5a4c3c5169130fe2ec8531187729fc46e864709ce30ea61ec66111de128c3174c3b974200b20a2c39902892bf606b8afc964b2c9406e4c038ca6300a473c01f11cd2d8e1e98b6297ff17845ff4aad842e2ab207cc0f905bd2dae0988b6a849f089c1274b65881e2d92589c3d51625306e2978c1a987308bc5d94bad87562eb2584c02b16111b3e29486ce95130c145444c37806606ca60bcc170fb927e62fd89f9077d274e4e987e2986b0f6c210852b0c16155c0248153001930ce0bc890a986326742aa4c2f887230ba312c43904fe1892617c2810c4930b65e2855498572cac4de85a898532e5c3274b81820e048c0a0473397022eaa139c3c304e61cca613c2690ef5309644287a6984711e43e840f5808203d403c46af8d5e0fba38ec65d0e392a6e0bc8a9a936f089c4db4c2183be078412a4c1f8012024a60ec2e30f7d0c1e1838812983705dc2ad4c1987520daa465c8cb0c65305e58e87d28fcf0eb43f34c158bbe27ea05bc123025a02da498c7cd0fde24c43fe492f8ca624ba609c2ef001a2fa61f18be8982314ac2e54c0f8702118a606c5c918152e6649289f302522e62605c52b174216944de855a976f08b45db4c098ca6263a603c5d70059301616e864c8e8309d43a04bb788aa2eda150c2a11041300e014802b0baa0bc43264931878624c2600c65308bd2ffe506800c94cb14dc1b38a6497fb1d3c3b08bb097af006c5eb4bfb8ca61c725fcc08d00192fde41f87c09617035c006471d961618ba243c0190e3a121a2cdc26b0b3505760e2815c97eb03ec07e825097c32ddc5f04bf384560ad25f8c1f30bed2fbe0fe82b097a7085c34c4a198b9a28621f5c7310d960fac3944645877e191257ec22d17a62bf40164bed8592083c0de817b03c92fae29b8990961b2c342d34a0d8a7228325f4c22d17a52d1658d8b44973b06ec5ce4be7917a18ca5f2c1bd00412ade1628ab69593076c5644be38906276c3154be180da27ca186c029099e0c325ebc3d500ea2f5a5efc2bf042e0a4a5eecb1b12492ebe1b58aa8971b2e345d74bdb89c2236a514ca290c5d2f6601482f6955708b455549398cf224e25ebcb1b08152a1e11280d7150e218a5eac3e108ba116c067835b00412f4e06b886310d20ac42318b1b13fe04141c084b097a3156c540c72d1502060a5a1c9ff1685275e5d089d693ff122c4ff4af395e6060a2e5c3650b96168a5e7c2c30c552f36201840b00e610fa5dbc86916352e361b0800c95c7007c5714a8788c60e0454f88d1056a07f40e442db83c60b6a540c1e305650cce1f0802d01aa118a03dc07b1502124c1994a818aee1f2422f49f1802a2e32473c927044a076c5e7486b83ba16a23bac1ff03f615aa199c3870aee0cca2a9c22d00190c1e2d6880e85432edc407407b8afa0a8418283e108b60a8418283e1001201ec5e6846102262a1a03dcbcd127a0a8418283e108c2033c5e68553166a23941838a6502260c4c2b6857f0c660a9454b807b005627c203dc0cf024a0ae400a800900f600b426d843b01321e7c05987430eea20643f687a10ff61edc54087888eeb183c3a788a50fb221ac5e887a902d2239c3ba4bd18f5605a43ca4b358c660c8c59a4553864a154a5e7ca9f055d2bae3d98aeb0f712f361508305060e29942bb845e979709bc3c94bc98b5a2e125dfc3a1075e17da532c3e102262994595802c939b195c4d74843855a16a240fcaa90019205e11589cc8f6b08ac5df455390860082197c0d5056d0a8619782a10aee0e2455485528f3f207c40b87b517921e7a0dfc22b0a6a06fc0ca802c865f0f54197455f8abe1e8a5e4c169108d2efe0e282b69777089430549f193e213c25dcc329124d154e3cb8b10865f154c1974bb788f21faa2a9c5530b2d06fe0df802c854315f4150476380561d8a5dac02917310a460b4829097631f7c5d5c62b173f23ec3de42a18aee0a82551c7d307861f4244bc4351545183630788970c192e5641f87bc808f011c00648b587b622d21bac3750fe129961b28a648ff31f1425c87c08f0f2d2c14441e98ff2251c3c341b385320a540f481b2971b0a140584b7f8e0a03bc4bd49e393c6183a364c6c90c212df6144872e9657168c0ff85a895d305bc0ae4ab981a60032556c2bf0531296e211803f807e00324c3c53903821692150c7c90541245622d83b108c11f261c486438b8e254a2a7c21515d10a865be82a0876304ac5cc42a18762153c5db84b3054215b41c4832d065e118400e86330176261c15c89b90afe1cec13287e114121dbc3b686790dc2185c4e087ca87630a841d883a28bdb1fdc59587fc876315b448d84b3172a0ec417187cc87630b8c3e443a387120cb41c3845a85430a84189856d07460f541ed8a5b122a133449e83b10fbd157e0b487b88a9f124c48a445f85f21f7a1d8c7db0b5a20643f487f7170a2ae21d1c2a10b9e0e24196832f0c92)) (q (ReplayFast.packedGroup 6 0x6540fc43338a520c9c56c85530c1507e647183a3071207e41994195873a138427180c1032a2f0464085330a5227dc40f439d87aa26b447185cf0c9e0bbc01681f9073a116c4318b8c873b00b41ea8b1b1752003406b8463073a0e942b4819717ab083c2fa41f98a6607e25c6cc7f0a6a2e324d6c4e109c6240c2e78c0113592ebe0c98b5e96f31384271832a920314a43058579175208b448049f789222a9c03d8c80932f2de432b857d0b9e265c5ed86470c92138c178820113ee21ca5bcc65717b6173c60989ad935a00b25a1c225124e0b240ed82b495fb193c0948ae708c629de184875294530d0c2b14a218bc630a2507c5330685281632b8a52831f14a40c749f78ad214cc5d649ef8b9e21c2480c901001926461c485a68bbb1774510432b868632020c1c5570aaa060c00f832a92db31fc1848c8092c717742d541f783ee258c32b8c1292c707dc32b89cd17b600b24acc00b005a0d0c2f28a0e832b14d4115802d174e17940ca493b97ea04fa471c2ed160907e62f1833d0ac507de0ac81f90a6614d429881f701aa04c44954763842217d20fbc1f7145215f40fc85310a6a14cc303860502b21e6c06b893f0056174c3b18bef11c625642b488d91275256620e841b00a2092431148e39402280c5d741f782b215f41978663099607dc4ac802d11c607cc48949598f3607e242ac855140524fe17b8518927707ec471492b804e0034116851890eb2484016458992c618ea0fcc159096615f451483ab03f2002c1158921005a133c26f80d5026227bc15b87b5032a0ae40a881570b7e159c19a8589078221d43f887ff102a20a448d8a2b0e16104243ac63b0eda1d843ef8597054116265dd8a03140224ea0fcc1590afa0eac5148b8b177621d42e38b0116f2033c0fc8589132200320fcc87303f200b243acb8b177628a40ac8875004e133c06a8589001a24ac184811315c6280c0e489649257056443a80d5026228a42be8b8b1776162426783ab19061184060818f08bd21d62be83ab10e621d4006802d03fe238a43ac57d0756002401688750ba607d463e43ab87560ebc2b1487589e22d5c6404589825e04c4628451998ae0ada283c439140907e62ee81c30b56238c1b3800c83eb07e40fa8564865f141c285861c83ff07ec0ff856482b30cbc0ac85310c0a146449f879a82b30cbc0ac85198afa198c2e88a7686af1ffc3dd89f70f190c363f8892b0ffd0566197857d0cc625b40ac8007001608ac490802d01aa2b9c1ed861f0c3a10e418688750686159c0ab82b5056e048c141851909162a7a0acc32f0afa25b45c5893f001a2f54642835706660c240ac43578cc615f41058afd122505662be8b8b065e25b449f8c8506ae198c2b18c810ace16fc2e980d50316182c10981590c3e18742c482650a1e025409982dd12b21f8257ec50d0c3925b62be85c7107a2c045a18bd507b60d0a1abcb5715e90cbe514832f0c0a14d4298879b01ae218c49f846315c600ac1ab8c4c927f035c49f8862865f15f4197896d12422f6457e857d12da08ac0058a29065e0b7443980d517d20f6c1a1822b0afa158c2b385bf029e055c15a82b90aae246c31e876d0ec20a843ef4a01803a280257ec96d0b8e28324b6c57d171625b42e88c7f0ac6118c19e8b0a92db28a4197857d10e604b406a8afd05ba2fa4198846308ba084c1168465001a0c242b188b50b7e1f440c7891b0c7a17b43ec876d078625b257eca290afa172c57e8872989b12c40e48105155506e60dc82b4981f00ac5ec493f981e24fa5f4cbbb18992bf606a8c55001a0f8c57e487399022364439856495fb2eec22e846314060e041b384b1001a040c1168bef15f90cbe2be8a2917d231e41ed879b120a2ea41974c7994522fa42be879b190e00ac2e889670ac60cf4006822b032215f463c89be990f15f4197800b0456248401680d5056e055c1a18566865f28a45f4857d065e00341f08c8519060c2419984630ba6033c2b284b103ea0e142fa4c8588b6117406a8c8106120032641ca2915c615f42b38563001a174c40883e1039203545dd8a03056531c610a87b2865f31c44c9802c832b15940ca8157065e00b2640c5671022158a43ac34310ea003263fc3a9074a158a617c46301ae0aa463f860a8b13198c2c48c2e83ef288c0fb82f698ff14b4297800c91c708b44714c7d8cc617ca63dc1f50be509ce3fe87ef10361ee43d182730f1531e610881d903c20aba5eac9ff17a90c361de850d061907de0fb85f898ef07e40f985a498eb14ac2f44acd842a2b32639c5e913fd31c662a80d517d21ed40064c55804e00a462a4a0585022812637c26912b531b62c48c6498d71d846118baa95b314bc56c4bef97de0ad25e4c5fb0be207e410840a58ef61e4c3ec87a9042a0292150c62b17920a820d5c20d03550bf611582fc8bd717ac0d542e584fe0b92634c1010c65319e44287bc98cb0a041724ae788c62b9c22e4c6382fa1572630c63306b60b4262fc5550c660c941684c5d860615524acc9590c79028e051862a98b7195c4da4307860e2032110c2210cdd31660c0855680df089454f8aa104a20604037802098af21a40e44c1389c60bbc3254139827213ea5ffc2ef182513165ff822d01ae1312609c0d50f6a009c2718c1318ab0d9c1994bff8bc2070c5ff853718a70d9c2d54b0d89c2) (q (ReplayFast.packedGroup 6 0x20ac5d58465133e014c63388bb10a920ae415876490bf10a41e9885f00a6101c23285ca90bf28243b786cd0fbe21562a787a9046e0afc3de409387a6108c20f812f012521063b7882b8db2319a236ca710fad06e611581b881272c54049840700121294196413988da04e2222c4451012204c23387ee900f09ac10a856f15291f9e41c82190b761f2e29287288e8b160430f436b98fe0daa278c6070c120c42275c4eb014a13c23a1c3c507861fca36ac4a11179172e50488f717551336294860a863330cc0cb410f821e0c6220ac7d90ef6087407c43618e8a17ca052c361014a13344bf4405885e201a1b0c65b014902d628e87d8814b029405a897e84e70c241a140b58cae02d207cc7d30fb6217c28e887a816b02d43ee40d981aa2b9a05ac0a5016a03e420a80f904e6304405a8273080a03e42e583db014a30bc56c836101b11b4e29485770ac509ce07c8b0d04e5172e2ea89c884e7101422f40d984e6029406c800d10c62b8c0e48a8710aa2aaa20ac7e7172e2722202c0a510de03e620280a504e602d41ed802d082a2ffc06c8b710a620b7407c812d024604a4210846308ba11041af84b1020613b436a89f1031628ba20ac0a51812101605a80a504e600b420283db025a04a42e5889a816b1d0c05a86d3082a29843e5860518291f2e1b285df01b221045718b0e8f4303140a38298882b1d0c05a8273014a2dc407c8415068620f236ac54f10561b5220ac5310bb215fc1a185a5082a1e660ab81968e8702d40528877174e02945b880b48da702d40528c088bcb09ac3a141ed8d121a1433785e5010e07b205ac0b50fb9138e29a872e816b03642718273014a1b4c51087d30b9e193c17887d10fbe1e643a780b50aee14a451587d68f33184c307856d15fa18145c5856503222f2a369c7d3014a173c32784e30f321f2c2b688ff0a521314369818b1056184c3a7874d108a1f7c16e8b830f4123fe17c856f10351f2e27187db0f32183c3a788a50e9a21143b080a50b9e193c16e828b0fae1f7c23c85ad0c5625043ec80ed0b66131458f818b18722e0a3d0ca2b0f611b4e29486d317751d6e0ed81c88e87085458e46d391fe2e2a2f2c6910cce021c1ca45618a5222ba2a9c05314ad138618f870484e709cc2f280a510e109ce27085e104e61f4c4e485311741138613984e30fa6175c4e4820108be13162948b0282fb155c0be802084e70364271840f004e00ac0528b0511c6179410084e104e6154c05a84c51721154e01585530da51316307856d098906260aa818889c702944c044e1801214cc2b583e106122b92139c529167904362bc85291901029658c80a5021a09cc62344dd8a6216042ee42738a62178427084dd040207f420a8aef0b55027623c874f0e9a1d5c33c88a511e21c9c374894103de1a7c27c84fb07160272103cbcb0c2504363ee80a50a620434309860f0ada17745e5410d8f3213743e980a50e9a23c429885e1096607bc19a8560814b175c0528c470cae15f44d2409d821a02744b440a589c2137427180a50aee14a439f8c80814b02945fd845e81e715c43c940b58e9a0be422c8930814b036426e84e309c2081c05280d90fa213742a787db0fb21d0c28e8c16814b0bb453e8b59050a02d43ed82730b5a029440640b5802a10ec05c813f01e603ec07e80b50eb60ac2103c57f040d1d6e024875a8f3f14b462f479981b21f423b4c51d17a51cfe5e085548da7009c0158b710a6221ca2e5c463074a0c2457344599042147440d42918e9e1b2c4a587a883e70e2419685a7070607ca116c7990be907ce0f985f4841f083c0bd81ac8163005405841f9804218cc0f18556832b05dc48540d981b213740ca8b7103f203e4148822d0aee30341fd8c34852303640ca8c3f0a62172c32d84dd18122dc40fc80f90bb2265c1168465163612441df85a50ed2076400685f50e8e15b42bf874308b2206441287a10f960a443db445997fa183a116cb710a620f54420845d173204a403d887283f3176429884dd11c627ec432802c832b036426e83d5045a14a42e785771392241422c887281a7034c57340d987aa07e406c8489099a1b4c42082df16e204a41a188d9082903660fc85d90a62065406c8b7101f2172c1a184150ac62364100857f025216945ee81bb032d03660fc85d90a6206544cb84e109c62c6439f8a930aa603645bc45538bb214c42a98367068615864e184148aa714c44b1898d03fa29fa1cecb410c2507e62e7839d03f206541ea8459098b193c51084c50a6621ca262c64f05e2288410083430ad111660148afc880b173c327439d8aee08b20fcc22d0aee07e206cc01507aa0024299896d0ea624542308303080a036404c8bcd050a10fc07980b0845b24bc22f42078bca064c2b28a0f0ad107e62948903064e2de20cac1950a6217642628b1913f62e945b84195832a15dc0fc898108bd07e60ca83d509c2138c4ac81f91636114c103802d05da2edc00642078b9e14cc5b58b19036a082c103807b0ac20c420fcc4e309c22564266819503f200b449e899707aa003411680d7155201ec5f7836b179a28020fcc93d099a06542bf85770b9e265c5b58b19118a17bc03d83d5179a14cc2b6860b042607e422c83090ad607ec1598b910572287c3cf854915da1ee20fcc533062211842b082ad040d06561ea839d0666) (ReplayFast.packedGroup 6 0x9f44518935012e10a422283db030a0be40d4c83d067e08fa0c2c0f504fa24d43ef409781ea09f449a857d114601e404b8437088a06a40c287de835318141f083e3001a064452e41858afa03d44518097086e012c03c8b8504fa24d40c281a9047e0be20d4c44508ca16b4532880e830b03d42be88a3012e10dc611409780f203d413e89350fae025c0c281a903ee11120d4c4650fbe11ac3ea83d510c608420c2c07901ea1f5c2be89b504fa316c00981598ef61f843e987bd0972021447e876f0db21c340c28af8812f15f403c80f518b609f449a89b50fae12cc04b87df0ef61f843e98479010a1f4400981a902b2245450487bd0ede087436c870d04c6061620b818b066a17ac2b4415989d20f54112860b0a661a6c00640f588ca01e449980f50fbe1f5c05282e481eb119449987df08ca056407a818508d615f43ea83d5080e100c122806d001a09b62998306848b0f5411ec227171106162be887881eb01e42328159126603d40c287df0fae1f84235895f085210dc3bd87930fa61f54136808509720f54108884114110846112860b171209e20c2c159085215f4232804b030a002c29983d712320c0c122418588ca08443028535030a007c196885f0815084652e8abf029e077c4df891881eb0564214804b0afa03d430d8211049a09040f1872f09c62afc0058a5c8423056402580f50c361cec3cd857d08ca056407a861b00961cec108824307ee182a108c25316d21824113840b12320c0c00640f580f2012c2be861f049208f410880f4860f0c0c48c42118422007c61089f881eb15f40ac842900f21194499804b081627cc1eb80f5107a0c1c18cc7df05cb11ac3ea421197920e0c4fc8aa703ea08420acc46500f2056405286570c5e11120acc4651266092a007c1590496012c0f4871d0afa0b943bd87d90f261f443ea87bd078a087418f800f0d5e20f428e87da8497056412587df00f21114025857d05ca1dec3ec87930fa21f541e2800f107a2e4a007c335001e15cc18f86ee849715f402581590e3e0f6c22f823f8a6213b20acc0790fae05640fb804b03d201e450e822f0fbe1f643f087d10fa61f5418f8a670dfa1c0444e885484031c343b7885483d319744494159954601e4025857d02b209fc49a87e10fa61f5c48a84b911be1dbc3868411066a20f417c845914a21f320acc079009615f421e8a3f10f211f413287d3122a1f641008335107a246c25c88df0ede1c345c781e90a3a0562100c7d1122a1f8425c88df111207ba03ccc3d0afa198c4a18079001614cc10085c7049508062be8663128601e400585330402012c11f891a8403198c2be85cf0aca065c1008319065e1932130c375014a098211fc57d0cc61874219823f03ee189437f87d1009618dc48a861f04ca0f943de423f8096198c2be86250dfe250c30e843300f2002c2998919066a08fa125c565032e07d42f9423f84c208fc3e887d904961c2c3e9892d03de12fc3c0424b863e22945b98471121508fe3c587a30fde1ff440d88ff001e24b42b98347069102d605a87da80f315f433186ff01ea01e411f853515a108fe2be804b0cc6250c37f861d01ea01e430185cf0b7e187c125823f048e2b240af883d04ca10cc31281851232007c610851b0c0a30642fd8c3d065e143422d82610dba1d0c1de84150f8e1e443e68573063e1c0c23887c28e870ad4157812914451b7616e82af1229180e2b185690a6a1d0a07ac343169a21ea03cc57d0cc6187421989430dfe1894025883d00f224643028607187a180c0fb82610dba20442df85d301ea146449f82dd025a00340288053077a242c48186fd113a18f448d43bd8fc61fc44e987e514f2222431e40f581ea0ef2408c5690e8731ec0cb46dd8afa173c4e681970ad1180e2be8663187a180c2e788710c9215a426c820105e1180e2be8663107a187c132861d08661bfc312804b17361f4420ac91507cb1f4c1e1841484c3226c3a187e282b3245410e86030dee1b743b78261031615a42df8b9480f315f441e86630c3e099430e843312861bfc312804b000e089c29a85630ace16fc2e785d11022062c03c83e5099e05644898915949e1ef2489c91b04c21b643b78b9484c3286c4d0826087cb15f4331861d0866001c11386ff07ca2e22485c803101220162d68804920728e41f988ff863e206a1dec255124e0b241de407980f2095416988bd077b0ef45e44079849201e408186348097012c47bc1790b2d21ee2e885f0809714a42be804b10f6317452f487b90f6012a44dc743138921de3ef84710fa102c65278a1a809714a42be8c4b1136012c0588b4d06860c640cb8966863307d448940b18a52245c369404b913614a42be8c4b18b2012c0108555070621dc2e885d315b9012e18c86630cba15f4294800d0e8e08a430583e30952226c32b804f009601141e08c4b11ee02c40a08107059623fa058c27f127602c247fc445143a14a43e887e1155e282247bc89b00520d0a45dc02b042122ce01381969137003429483df12ed21ee294857d0aaa174c459830315b50c66369857d0a5222cc2b385d3063121e630e86630fad21de2b285f503ea065a127c27d049e094442fc06d0019144e2698512827f21a457082b081fb03f408f813e90ab1d9438a876b08d60f2c22584490c560dcc0728b1e9057217c259887900fa))))) (q (q (q (ReplayFast.packedGroup 6 0x36e00480da812b002404a4007800e036a39dc8770fa91ce64048813096a1ff2399cb0711d91cbe0298a388e4311c4340471d8faa0f143e8470b89ca107a384c86701291c1e3a3875d00190336066800c8e070f0c3524279878625e4309406d820626ec249806d03b609e22b8c57115fd02763a6809d113a0c52377c071092a101a376c5e916351ba6013824a82b322344e385790a5210dc47c8159144a1742046c08d0f35034e098887280ef0f540698463178601da2fcc4370502285a1f1c20508bd08a62b281a50bf1034e1f180090052034a092c607044e08a2059c421024a02ca13ec27d105d1b7619f87528dab04040f1824d05ad1ae632886b5965e18ba357c4d30c8d1a6e331867f8c3a281c31046698eca2ec2333c3f107de017c189866718161e122f0c7d10ef61ea433487d483830e5c0e08b328bbf177c2f0802c8cbb309c3d4422984522d5c48c45fb8fbe1ccc3e845d7897e1f4a049c41f0846024c0978b150811143660e87f0840b15f4102405180a20032250c6490262191a1c2c02d09d6175c43842058cba18bc31881050c3a081401081e10bf614344fc42058cba041400f84a1094a0e145e48205136a0b5a101c20318f5199e18f877c8cab1eb451984b9014a1eea326c1a30aad0c96506839684830904192855a8c6b0c940104625826213aa30fc0a50caa12aa035c06b001917b64918bc88307135c2f641598a5215540ac8183067a2f02301c3af09d50d4629583508bdb136401645eb801614d452e45d192ce1cfc2b345bb872e13321cdc0850735164e11282b487bf176c4fe439787be0f74006420583ee12a432e820484970ad4157812905ed08163e881f7095207a4102824b072e11940fb84a903d211b63e987a90e121dea1cbc2810e89092e3e8894f0fae1ea43ea824b0ef5091646e8ba711ba192c59d8a14840b1f4425981f709520914323864b040a0bbc437802c848b07dc25481e9143a11b440588150f76253c3c683970e0e19fc122878c88db07dc2364573896e1f5a271c21518dd069e0e28bf282df05bc0d38ae8812f14cc19f841f09a2108c04b841e88fb0eac64044418882108221ec40d08160f4c21f441d80be05a4133821512b6228427e4417887228d220ac5d30ba200b2208c5310dd90fe632d84d30c990f9644a8a0887c326e419643bd937218d207cc7d3079603e20a7c14f032d08fe0398435047d0e6e535888914f108d60b18001150608d407686b887071f841bac0a50fa90d262b7860e868f11ac2fe8a6c862b18ec0f8863e860f2e5c32483af0c950b964dd83f9167d09fe1e5844a84f308941668b391395098e389889d13cd076632a88c90daa18c20d3c1d9034d093e53c84bf0735092e1cb87070cfe091647a8acc847f127420340d784fa035a108c409070e267a107c67907390806047808d10ea00320d4c5630c0a2d843cd4097883a04bc640400f812e003a0acc529122e297a0abcb29080d00d60828537070e0c14435802080331d8445283c5148e0fbc0eb80ed06f21a1433980190d461ce445283c507de0de4389831f062a16ec0ab8063006a00cc39485931691055e45283ef06f21ad43f38666816301e43eb80b102ae12cc4f787e082af02c43f081570096029432b81590fe6200c61f880482b315f4025809702ae173c32b85f30be20ecc27c87230e2605641e281a911e614c453f83ab03ea282a0d4c62713a229d42f6415988920d3c4a982f882af055c06b827f0ef5055e0588097009615f43f086570b9e289c392870d0c4e105c4b58335107a246c052890a816315f4025809701ae09f43138637049602c40d4807902b2080449085350016089431b8bbb07a60e4452e8157041e00a41a185630b7e1d0c15c8588841f055c11282f713aa0adc16580da82b30f640ac420181ae09f43138637049600341eb8211016106a61ea8159977614c417c40b181ae09f43138637049602c41ea804b0afa0be441e85310b8e276411f40b181ae15f4132807900961f5c538863705f214c42e385651412062c3b786d901621ef206bc079140a035c3eb8a73126a05643ef418583620a4a0acc159030a012c17c418587b615f40d44159940a01e406b81590fad035e06b87d100f21f5c50287e1012e24d43ef822f030a1bf44528701113a1c8c3b281ef8dd213e4315837703ae21641634185830a1f4c2be804b012e24d406b87df04020fd40f780530eda1d8431582b904a2089c11482f916ae20f2100c31f0fb107be1f783c5141207dc3ea4185926a1f7c2be804b012e035c17c883d066a1f643e881ef063e2b4c38540d780f21f5c23e8429140a035c0acc7d309721f8206bc935140a1f7c3f0857d012e281449a847d0c3e2b0421487d300260614107822f048a13ec27c80d70eda1d8431580eb06ee05641458b1e81af08bc50482010faa0f5458d8bbb042214c406b8be0848b025c02587230e421d8444e8a090fb208942d6862b0fb60ae43ae824e830b11f42148ac1126a281403c822f030a1f843eb87d50fa62874100c3cb0fbe1dec1008946830b11f42be893500f2012c122818507aa1cec131823d0019098e1ea8429001614cc3a9856506060cf45eb88b309d62f1c1128948848b012c39d847d085215f41228a770f2e31fc5144245809624d40c2c5c708bd03d65088828812f01e4025857d01ea) (ReplayFast.packedGroup 6 0x9ac00282170dc222b406982e3104d00de3658217057e08ec3b0862b01de266c37083e9006e016c0e988ad0532045422380c50d621a8439e405b806e0fa4077837b0ce61a8c39e40558d96085c15f823b0ec218ac077899b00aa0fa401b873d0ec20afc315837b01a61b8410b869d0d461ab433985b903a622b440e829905ce111c06240558d96085c15f823b0ec218ac077837b13360014394805b04ee0154494881880b7085c17c858b0d960afc11d899b000a08bc02d891d10310196523806480b71d8415f862b01de0dec37082170b7220e4339868d0d661a8c362887b036611c43b08ab7057e18ac370821707d2016439480c5022a2f7c47588f900b504863b082bf0c5611d41bd86e1042e07cc0904161839e2f7a090c0f50e51034e0908761057e18ac1bd80830cb6029437082170faa1ca428d85cf01a61f6c2d281af02c230141494161842e0afc37080830cb61d8409080050fba173c315837b014a1f5439480d30fb60584313873b08ca135c26c89871512032c0e340d38a4a16d406941218ec20afc31584650106196c05286e10c4e085c39d87d50796111c3e9829509a6109c44382dd0a26145c1fc83bb0242301a134c52b10a5034e3708a6f0b2a034a0f9c447079e051c5564083814a1d8415f86270106200418c862a838f30e42a441618b4e06bc4b0829281a7293414c40838ec20afc44c87d6800b020c002876105f21b842fd82bf0c56119406940f583aa2d4c36040d38982195c47985c90c920b740988bdf035e169c4c883a714820e12002c005014a020e0b087e0800b00143ea407f8756034a002c2bf02c2071c07a84c10c4e1a5c222846b085210dc3fa87830796085c39486cb04d222040a4815f0a360afc38d8085038e10a429d86e10af224441938a5d03162b1c36d870f072a020c19b807f000903d63b088a50c4e202c07a8433085a10e43f884710619071e36585790c46099427f888082c3058440885fa82c31f5c2fd86e10ec20afc313821708fe18ac1bd8465038e14ec0f9815f03aa26a41a8868d0d7a005c0cc816d0632051c0b08b7683e71d8415f862b08ca22642fd86cb042e266c11d80530faa08bc1ea8407086e19720e3c761057e18ac1bd847f0dc2085c17c858b038e2a4417188ac838f1d8415f88990faa1d8417c82bf0c5611942fd86cb042e0a2c1ea8a650a8608ec029840b133e01ec196838903e60e8c00e801f11be2c4c08983af157a071c4c845438ec20afc31584650bf60f542dc858b06f611fc44c86e1042e058c2a1868d0ce61b1435981b30176117425982e314a22f7c01e81cf11f3008c062473d84d201922fdc7610c4e08bc14585fb0fa21b2c15f82170cc6294c20b82650e7a1dea354c5310d511b062a186c091eb1824558839691c72fe402848e18ec22ada46fc11309d6116a111c52104461a6207ac0f50c5620a246dc48901aa133c49248cb80d21022464c00b0a7221ca338c6710c7522e64de802b151122ce1f787d082ef05dc01048a3864e1cca435c3d7080e100c0388b34825f0f4c2148975084604bc43548a180d2101a44dc129000d21ce2d285a907520da2404c80907dd20be015802709d6238a3c8c3cb0fa519462b183410842193c09688728c3b187432889990f22128446e841b105d1876328861c911f14cc29a885e87bb10b41ee8af50846135460f406b80d60142444c2c303aa21221c1c4b509720e0a441c3cb13c521ee0328001186d21e643c883193760b4c418487990f621e446588038a5e200a43dc7ef081621e61948be6906326ec0c0887904aa181c4188b6c90f326ec0c084010ab6306c401487788d62f3a209c183082505be0c8816e8e8b2b14567874490d72c5460f832d08111f962988b108f03054c305473f82020aca32cc4750d1113062608a348bc30be440d44c180f228141328205098210cc21c80a50bc1068e29485790b9e28bc52f81a317822442260c4c105de0bb401686590306236a086c5d10056009c08645d194c61742086c73f021919be3c0805f0fc9130632c8b3b0cdd104e5d2864a81070f2c26080830825219e23a89e8906f0f2c41b4863886e1d4242cc28314a5191e32d89af0306191a42ac5cf10c921061e2831f14f520ce20a882f91b215a2415c4b512a11f2e238801888fb087c3e5408d9056108c20f808f011a11f2415c60510660e5a100c33f06820802101c4c71575053e10e826f0ae1049e2628203029d011e0238127000d011e023812701b5204e135821502350fb62a283ec902310cc51a480f886e2b12404c579154920162c18882900714b442f47f38852081463688b90cba20aa1f5c16307d620e23f7c8e102f2032a3f3c4830f87017433b479b89020de413c4111897a044427d4019914a006451c479783ae2a3a1f5c5fd0c020faa337c1830c9506162998535007d01fe10e866f0cd61a5403f818481bb10d420380dd00d11e4632886488b9b032c305414588de05120f9c5cd03e509b6005826c8e170f74385474781a224aa3a2c39714b51bbe1ea86ee84fb089c13e409787ba025a007c0d7001d0f662ec895281bb0f5c44740cb87ae0372006c0cb00190346068800c80d301a4006406780ce0032026c04d0019010e021800c809f013c006404980920032022c045001903761ec800c80830104006402f805e0032004c00901b9)) (q (ReplayFast.packedGroup 6 0x1ef426087e10cc6294c08585bf01c620fa085c5290af219345af40e38eda17ec3d440558f521dec23886810fa5012e1a78994801f012c2be8055001d012e02580e307060d6c00740e381c60cf4007405580aa0be2071c00f0cae003c4f78131001e038c1768245005a05641d3839881c704c45cb84eb086230fc44682f8805f171c17c400f87ce1f5c01787d503ee1ef43f08479001e05342e58bab173e0b8c11987650ebe2b0c63686cd0dbe19740a287a8805f038c3b987270ede1c043b683c502161f5c23c83ef0b0611e43f08761096e0f14389844906e618ac0eb844b01ca14ec1898685039e26a42aa86ad068e055429686f7005e0a3c06181370f95038e3eb810b022a0f1423c8808806700cc07180c2822b1f8425b83c508f21bf438087110eca18ac0eb844b01ca11241b9863f0c760c5408a839310a1042e3eb87e107ce042c3ea81f7122a0eac31f8233172a11e41f4875f0dbe1d9436687bd0afa003c5cf814d0f5205146328c2682170eac3f08479078a12dc3ec89ab0dfa229438087110e461d9422584fb0c56042c0eb831507690eae23c876d0ec20fa41d587d487d30f9c31581f7001e2e7a1d5c4790fc21db43b082f90b1618ac0eb87130ede1c041e284b70892112c1b980e513562a421d1c05f0f950e0e3eb8479046611b202ac05507050e661ec82f8872b03ec0a1410d8af204321c7c2050fbd0a6e14d85d0870b0da42d343838a6217642b285a503f707ec3cc435b8cae15f42e78751067a21c446e84e7083620ca19ec6571189089e005833d16cd01861138ab080b30164030884a837312944dd849305a22c940dc4351894a26ec24981bb119109e62328278866f062c2df84c486631cb4579432b931e01fc53f432589e22c1a186c10305aa0942185c0cb08150b9617280ca822f0f4c08b42e7805617543b1425784f6095a15ac85f080d0a6e01580270655079631981e5137503d630480f483932f244fc88bb077d056e0ad80ca834714a450286570b9e068c369839f0451056e0c885ea82471b442fa411382fe1caa06cc6d50ab502de296852f00cd01ee54f8bee80ef01ec1ea807709263184089407780ee01ec1ea83670a6e1bb4089407780ee117a054c0a9014e102203dcb0700f60f5442d407b87aa2c1c01480d90262035415b874702b6182a03bc3d500f601dc09180b7109a29940de8b1a816f0c9c296800b00f601dc06a80270a3208942aa857b17a101ee06a802707aa2b6403d8b1b17ba044c09880b70816048c1ad836700420724080896482472b643998746816f0f54193873316ed01ee06a83d500f60c9c5838733066221a203dc3d515b2035403d88690c0e08942aa858717a101ee1ea81310b060ad203bc3d5026203545ee807700f60ad42bd8409124a0a6c096812311b602dc4f8843e80f703540988bdd025a0f5403d8327160e065402840b7916a133419f8b0680ef0354098892517ba0a6c1ea83fd08020ad403b857b002a0a1405b407787aa035449283fd092a2b3c562873300ed0ad60148555131614b406c429b89222d0c0c08aa112ba1004401857b0ab10a6613588b0850316d42d9868484eb2fe4210425986ba168a11dc9d7049508ce3eb83830fa508862b785750f39087e4ca83811191074624d84f4808f0c945dd403b803a21ca01cc04708450096370821d107e1dac17188851366046c1cc87af004a00ec01c86c50e52270414d81d10d8507ce4ed8b1e83ab134426a802c83a7242445b41cf88d618ac224844b03ae0dcc0728a90838f087c11041b391e21a7c043889d0e0618fc18a825909ed06be32a87b0818f07140de80d1018e0d7401040d795f6168a02ac0550502281202ac0a500aa1f52051c71308920d3c1ec40558ef6160429885d909ba15940c880550316158c19a84c10fae1f4c41580d70f51015629885d90ac61304052861d0dba0e5c2728b5116e2194443282f508621ef402a84ed088a19743ef821311f61ea433480a30fa21c0433383c50cdd06662408a3682e3196c32389af0baa104a0b6c8030815058600b88aa828f003401041218ade1852069c0d301eb2b2c0b880ca81a701cc565817b169503161c78c590aaa30ac1bf8bc513762f9a032c1dd0945016e1ac85a680ab182c1cb830b13c20d0a01ec01704ea25ca01bc1bd0569008e29b836718e6299200bc0d30fc20016002803d0ec20afc31586cb045e310450f801700aa0192002c761057e001431586cb0332008c61c823280471d8415f862b06f600dc0ea86e1042e19cc07a86b30e520314173805b004600043d040c58ec20afc31580370dc22f7c4758147088e008a01ec0050fb9008e01b876103aa0afc315837b0d1a1b1434486bb0ce61acc370821702da16b40d9803d018a008c08a816080cb08cc10b80370ec20afc315837b01ea1ca40ea84f30d9608dc1f4805b0909015601b876103aa0afc315837b0dc21b2c10b874105c609d4475823704662a440e383e900a9016e01b876103aa0afc315837b0242196202ac447090900de3658217057e08ec4cd86e10ec218ac1bd80ef00aa14ec01b805b0ce62a4435986a3035e09dc394859505260a6408a803300ca03120d7c761057e18ac1bd86cb042e08ec02a853b01de016c548803701a6001437081af104d071e3708217035f1ca4171859517bd016e36582bf1336) (q (ReplayFast.packedGroup 6 0xc8c192840310ae11942e483350b7e1f841e587df0c761dbc3b685890e1a1bdc38981d70fb210642258521010e039442540ff8a6e0acc2d4887d060a100a03bc077109903ee35a886b00b718b44e789ba804700343e9401d8eba003405385bf00461f4c3ea84c10fc212fc463822504261ea42fc89010f261f641338982803700ec05380a90eba089429b82fd001a006c080810300e203ec15981590e12070c2cf801d07fe1a6c02d401d8076029c054875d001a0c943a483ad086600b42ec829c803700ec05380a900360c142cf8a8d0815006e1ec800d0076029c0548537003610dc384843305fa16a403b87d50eba0a8c59585bf0fc213a450e801d0c66041c3ef81350c7608a43b9401d87f603fc1928133075a00b200dc2fd0076029c05485370b5201dc00d800d080e126c07f801d00b71724020c4e902662c8a00ec7d5001a029c03e85c90b7e007201ac5e70c4500763f0824f0fa50036053803b07a60bf401a801d001a02a200ec3d308521d2400d801d0a6e0c9c1828303025e2cac211841f0dde01c45a5870b011e0ebc277403587a60bf4053803b006a0084108804100b602a6583859d1621016e01a80210eba0c8c1ae833f06490106020875d0a6e0d74421403587a60bf4214803b037a00d4201899f027e00e63038b07060a17a201ac03b07a610a401c82cf037a007c02d88690c0e2c1c2f4884d006a0c242578423083e0f7405485050c41016e01d83d3085200e416782c9037a007c17e82a50eba23b4094805a807306f415782b30c0e2c1c2f4884d061200e2053ca0d0196029c0de81e90c0e2c1c154842905eb168c41a835d0e920082154c0a703d20ab458386070076283403b81c3037a032c2d1883506ba0c241b18021005a1d2421984370e120aa4274813301fe03ec20542a98c9218643a9429d89d204ca114c72711ae1f5a10fc4030e960e042d141e9941a14c42e64077838606f403b8b45163600b41d388cd103e0ab455940a78076283405381290c0e314c58341298eba2c2c15b40a7807628340538129027f1d7402082b6825304a4053803b141a032c3038225160e16ac1828403086e2b140f3873e8253029c01d81e9141a23a42d28a9f05a2181c29b8041027d029e09480a703d30e042d340a7807604a454680a682532834065840b11462642053c5a5007600844738a0d0196181c29b852b13d6087c02dc371095d00ee05382a9055604a43ae803b01962c2c02088ed0732087c02d86b9094a303c1c2405b814e0aac01d80cb05521d7402088ed02520e6410f800d161607a460784c100b612ba10fc991081507a605382ab05521d7401d80cb1616010409483990b4e0da45448381081500ee05382a90eba0aac17e853907aa00ec44d40a7872607a405381c5034e23241028a0081c3071410f40a783d20e4c06583ab0eba14dc15380e108520bd41cc85ab060a0c241b18a410e9210244ba84230e8a2e9c2778505014e1882070c3ab0eba0a9c14e853707261f5416e80e10cbe1ae450e87e10c7e1db4389863308ca16a41a78791089103861d5875d054e14dc2d483ab0eba0a9c29b80cb03d20e4c3ea82dd06ba0c141b18ba701c220443a540e18fc21f7c1458433086e08cc11487d70b4a11ac3d485bf0fa621dc07043ab81961f921b8c0cb08661a6c1b8852311950846214821083d307a4058c0b10fbd0e662ef8a22872701dc0528a2307aa2fac3f24371819610dc45040e1896e0f2c54587730e2e11242258727049e13ec27c80e114860dc4430415d8a720572139c403101e102a0abc27302ad0b8617083ee870728342d2828f0b46031c46840258a5616942d1873716e90006469821d004a00043d74373900615445dc416d8c0a20c4194816c8483181c1208b6c86c317f42a28704856b18cc15c85488263260409882b486b718cc1a3c8e9037a26ea08ac5c90ca60454324433d8e9e1d343b0889d0d0e18ea197c72d0b2d0cae29885db06820f7c2b1818b0ada1d62185c5370b4506e625381b8800b001451d42ed902e1ed409580f7000d0b7e4a28292858f26cc59342b58ca62312147ca9f0652156c0bc824d06150a0e12a825100c205fc065878684e721ac034425d841a09162f9850b0be9066e5f28872828f08544d940c7838606f4063802d06b22c240a340ed81da0b1a086c08904ba047435b406387e62dfc03140a1842a184c3a68845113a26cc3a786cb0ec21ca44448ab704be0974050877f0f3622a41e686b68143184c3ab86ab0e9e1b2c10a805f09c619dc050819b02190576115815c84531d943af86d9113a07de31f835683df105426241cf81960ad20acc07714ca2c1c58582b7119a070c016415596da1c1a0a4c5310655051639287650ede07ba09bc531177504c62bb807e824f2efc601411585de0bb401685d510de0e9c2d3829f0c6104462bb85970b9e049a086c48309021b2c45283f3047208dc1f68149058628b434440b7816e2da2085c7570e4e1d3444e811080f3071440b8a011191015663f8272801f015403c800e81c7169457b85f680ab003c26087e101c6198c085867f085a01543ea85310afa294c2e3883d05060d8411489ff065e0b7c5a6410b882e003a071c2f9001e038c216880481c7038c3ea810b001e13043f0850700a9038e00780e30af21bfc085c5290219038e00783e703ee) (ReplayFast.packedGroup 6 0x1f520e7c3650fa9070626d87d483730d9c3ea41b586be1f520d1cb8b0fa9066e1ed87d4831f0f543ea40458bfe01120a3c26b028d060e31382a082fb16140be415b8056089a0acc5750c19054600f8b4282930f4c0ad40c58a5603120a0c53316a904fe29885dc8277173c2624137845606e209ac0190fc104be59080c282530c0c5bd412788c61f5208fc5310ac500160028282822b00145d9410f800a10f2083c00516f90416002844081ff00144f840fb800a2cb2072c00505110386002828681a3001414240c7800a1992061c005104902c6002843e814f00143fd40a5800a1fb2051c0050f6d020e002878880f30d54227405d8196217c0e7834b0811015602a856280831d8405287d5173e22643e280830f610066002804100321f72020c86d0ca618bc02081150b92029408282d703c2077409385a50a6e247c2d340418ca604542e488ef0c6218bc45e864907022c3a00cc005014e010402e8019096608cc5b88c3905ba2e9c10a832a8033001405380a500f20c643ef80190fb2017414587d5014618041e8856f069223043a7874d0eae19e416282c30e262114393847b09f630e435683d9021e030c1a7844c8147029403c831900321f643ea834901461d3a053c0a500f20c6402087df00321f6402e828b0b921f543d482250a62029c11987d30796283438387d10b6e0f641a784490e2a1c5c380876703e618aa053c3490e9e22944d587d107a604da03cc0410fad017602e801900ef15bc3ec405d808202943eb83190f7a1f7c3ea860f0e9e1d845d588990fbe0b0429880a500821f5c18c80190fb217243ea874f0e9a16dc1ec85a5069e087402e83c10bfa216c11e805b16da1b7419f8b550afe1dd40cb405d8e26088c22787290a3e293202dc8830fa5010632d88c50cb6172402040458a3e14840f640418a62263c56f8182806b00145a087dc8033006432d85c90a56168c35780408033016c022809b022a09a40e185c9141a00e401a852b0b460d3c05287d500ba0bbc14f82a7105a00b41b18b110782032c22286130e9e1c4c2248739003228c202ec00500b6011413485c9141a14ac2d180c7006a01744c5855b0b0a005454088d1048e2a7c165824d0702243c1c1843a80bb172429585a3014a2a241d38b4e808b00142e4805b141a14ac5808035008a032c21f82f50e6501162e4852b0b46016c08a8269141a031c0e180a50952017432782ef053e0a9c016814111da0d8c1ac8045020e066a02ec05b022a02942228637006a098401c852b0b92168c1a787d509660e9c2248a890e2a24e44c5405b8a5617242d180a504d215dc29585571172262a01ac0390a5617242d1834f04d2029461d865300b61cdc01a802b004e07f463b8a890382193c2fa84b30ada0174215821e80bb02943ea84450c1e1d3c389871d089100d62e482690a56168c01a80a509ca193c02e8a89181901762e4864f04d214ac2d18b97006b219450681c3005a0e5c272803480b717242958c3b0ca6168c13480a500b6193c622805d05de2834155829f054e00b40a0839715ae0d8c1d28359084a12a40cd8b15020d01762e4805b0c9e311413489bd0b2d016e2e4852b1876194c01c85a3014a1f542c584b309ca31dc1a787370bea15b4307874f0eae1c4c39387df0a76012c460844d0fae075c07284f9076e2a42025c46b0fad0106369857700a900e600287dc806b0d8c1d28bf90849003e1f783f100ba233a003c2c9036a164a002c2050fbe003c3e882050fbe15f4002865714ea0524020803503460be2002c0070f7a010401c814d040a1f7c00787d10fc2001c10287df0fe6010401c80070f7a08cc00287a880830814058403b817e0a5a01cc38f001e20443e8401d802e1b5a00dc1510eb5001e00e80070a52006c2bc818f064e00e45838ad6807314a414d4007800e0f8a01ac86310b1008e3e9896b0ef5007600d802307a608143ef8007003a0be2011c2050fbe001c17c801b0b02056c00ec90100371f44007838e800f08143ef800f000e1f42006c7d108ce1f5a003c03b014e16fc006801b07820f543ea80cb0f6a02ec00e80070d721f841c889950ce20d3c15e876c800f00ec00d80cb07aa01e400e800d0466006c1ea87d50076032c3da80bb05da0f0405385bf000e192c3f0863b0eda1c4c0258450800f00ec00d80cb102e0b2400683d50f6a03dc003802901c20f5c3048605051e008c1fb861b0c320d0c13e8253157e159a011c03b0036032c3da83d5132a205c07b800700522a2407080a7081a092401a401d8076006c06587b507aa205c07b8007023e038417684330cbe145403c8a9f06fa265200dc0a705fa006c00e80d11645007600d803b0eba14dc15685a9060a0074546813a803b006c3ae82ad0a6e16a4182835d069e0bf403b82250176007413987d5001a029c2df8465095e1ae43f08a1d089a2a7431d401d80361d7415685370b520c1411284330812014c00e8ac4803700ec05380a90eba0bf400d802300721024205805b086610dc020405b80b61ad201cc32300720082020c0770faa003411985370e121d7405385bf007611941fd84af06ba0c9419a85d90fc2010409a863b0ede1dcc386872713be13ec3fa402385fa00ec05380a900ee1f5400d875d044a084c29b82fb001a014c5628437003a03ec119802301fe06f42cf802106de)))) (q (q (ReplayFast.packedGroup 6 0x283403480fc81ff14dc12c40fd81621f2420140f9836a0a0c04cc35501aa2c8a02dc03901320404205831300120454309874f0e621ea43ed87d90a3a15bc2a68633057203d4118805a80470454011409980122a1406d86330202101c20580b1071201b459a827d01fa03541348bad0c06026407f857f01f1040631982b90012014c08a80f481f306442b440f58522184a06dc0cf00da102c20180710161036608080f708160e2414140c1842a02d439440bb87122a9c2d440b3831e11dc13e4095831e040407b806d081500265ae8009117a129401c809516ca036416680f50fb21f842b786170e9a227405d803901ea002445e84a5012a2d943e980d90fb215bc30b874d113a0b343f08073016612fc50440238fae008c309409596ba0252011c74d11e2008a04aca8500120b3401c80950fc224541ce874d113a22dc3eb4095812a002445e82cd122a129406c8039031e06d413e84b306d61f8205dc2331411025661e8009059a245445e84a501b200e407a80bb0fae025406087d7122a12dc1b54095812a185a05dc0f50072002416688bd094a036461e80db07a60bcc16a82d3047a072c05d840b071201b4191812b04fa09ac08382ab082a083442740db922a02c4309874d113a23c4005816d06a203062b7881c8017063c00584068177090c447860a816712941b2888a81270dd414483a7075230a2047ca8b0c7612dc3fa406d850603041394029879605b425f82dd156a112a005c18f05520a9c201400996ba18cc4dd800910620b9425284a70452127401c80f5005201cc11f8221002a01b4049871908560cb4005808f0165024e48a86170e9a22740b687e080db08944f581bd02a21ba460780db050e095a014c633001212744188229007203d403689150c261d3444e80930fad002e29b8b230b4616941b181b7005900265ae86331062129425389bb04521274232803901ea0024039823f0442002c38c832d00521f5c3088915012b1d3444e8093916e1f82014c225124e06140a8400b8442185c3a7874d0e262274005891502da208c40e87ff0f9e1e941e5814e8017054447380bb05ba05b440a87ff06e209fa004c63310621294004800b07f60cb41818092801700243198831094a26ec114800b012a00a45b6409584aa05d40bd402985da0a2401483a70dcd002e3198831001226ec1fe8013111e024c19f8b6d10be05d407d857f02dd0026319849d094e050c41884a5137608a401c80f5050a0ca4200832d001602541818369122a0bcc0048133082a05ec10987530ada074c07c87d882f705ec12a4369844a249c0bdc17b020d0ca607a80390c661274114883101620b94204832906d10dc625a84b70ffd0da63ec86130e9a2274478856f06a10ca6112832886a324540b681d3102a25ac3ff4329911e0b94305416d916e29ac3fa40d9917a0b343f7832902da0364205406d86a2222c31689bb044a2fb407d806d020d074e3c181d30f19095e59185a6830b061406d423f85a6095a07ac0f516ba1f8207ac035023a2d8c07a823f04ca0da443c803906db18dc48a823306d71f642b78b8686d30b3454c436780720d243ec411d979600e208cc11d02310d960c78407081614241bf827c86bf00844dd8c69080d0d7608a861286b306d42d4412b850609f4095898886ab0c2c5068268861706e4185434f8a6a25f21a0c341069d0cae294897085fb14a4195832502e730b413e415d82e606440ae4275885e07541cb82fd04e90c265958995005a068c108827c839f073c63a899506110d3e1d081a8863314c42ed831886870d0c2d1434b8b462c041a1c1b500410cae0c78b5b121a0bba064c0c904e50c9648681a28633073c2d143118a52241202ac0550b450c2614a81a3060b073c102827c85fb10bc04b42fb819e0a0a17ac20d0be50bbe1348272825304a44b742ed801614cc19f839706210a7e28885f2852b07a40f980208527033c0d8c63504d105961748690817f0c240b240bd8dc61dbc14a8293017e02f42c881b10d0a19042618690845b094412a817f01c9065e2b085290aee165c09d85cf02f2065c14f81f5045909b6294857704da1552159c12704e60e041b541ff960e00b443a81ff05650b9e44e86990b1a18ea165c57b0a52174c0c9820d0ad217d40948554845708ac3cf8268858314a42bd8734857b0f4c52242b78b0a05fc45783730ab90ace13482b6855f066c26642ad8b262fbc00d4185804e006c374400783362394112823d0c1609241138533004209a40a8800700ce061408282ab843e070401642a984fa0ec414142a7818226745da8272854714d42998068854314d4588403b8b2200ec4a6429f8bc61b4c1cf85610aee31641734087810e19aa0f7c8d903dd0a7600c82f8853715bc27040458bfa0112049c3d3012508d610c8234813b12e404e4297878a240a0adc5e302b50a3e22184aa8013110c00440db8886036a144c44306d90a1e2218368850b110c274428388c21f5213ec45b0fa909ce22e87d484d72ae43ea426996161f52066c0cd0fa9099e22987d4849f12443ea424d892a1f52124c4990fa9091e22b87d4819303243ea422b88aa1f52067c0cf0fa9035606a87d48453124c3ea4227892e1f5210fc4df0fa9084626787d4840b132c3ea41fd89921f520f9c48f0fa907b624687d483d3122c3ea41e18912) (q (ReplayFast.packedGroup 6 0x132008c51b115e15dc0084069800e0254034803080ff1f840188095000e25bc189806900fe184c08a8561023901fe48a85ff0bfa01943a7874d114a1b8444e83ef172a2824232859905be1fe2034c5fd00d20454309874f114a1b2c3d485fd0b2e25bc0af831305c22122034c225059a239441684650492089c33b8069004100c63f08095000e165c2bb852912de00c408a86130e9a2274045819b055e0c440a9899d009a12cc10f82ab00fe282420a8baf04562a02026c59702a614a413e81270492089c026817d04d9022e3e985e50f5100c64b783130aee15840088065023a184c3a6889d046628243e9827911c9004609282ae800f00e43f08367000e0194004874f114a1f443eb885d0fb1001e3ec801106ce1f6c28e80650fae00243e8874f0e9a227431d8315141227942e080d910761f4c00381150f520854394834d0ade0faa008c011096e02fa008c0e7033602fc25e84bb097212cc03280090fa21f6c3ec8011022a1ea4309874f0e9a2274422808b0c7a1a4c365851d05d20854345867510761ca435386f5078e0d341a981631506052c271803104bd022e3e881150c261d34422874f0f521f643ed851d097a12ec25c84b30c72170c34586a70b36296403e80f7011500463ed819b00ca002400387bd122a004441f876f0cf20d9a008c7d90fa216fc4a6868301fe09c41378bcb006a00442bf81a901fa0d9a07fc0010c2503f619a87550ade0c7c37840018e9e1d3444e8845110a000403e80f781360412073c065046502fe03287d6815b16bc2d8846f126d027e0b483c50a3a18542b8874f0432086c39888a50b62153446783c508e6310a032c039013e171c29885a50cc218bc0328630813f2a5c48a80ad0fc2027c0738c3d0a9e184c3a6889d108a2e5419b825a813f027c0048c3d022a184c2a781150e9a2274422811b13662c9c3e887d90f7a1ea41e28768813f198461e81ed033607f404f8273077a02fc20f8405084902c62a781150e9a22744228b9511a61f4405887d281eb15fc07140e7987a0452056c7e1187a045454b80ad01cd03ae3f5851d0fd103a606a821104e5039e0f686be808f14c411282cd1776011c1cb81c50e8503661e181b28177084401640b5878a0aea044c4c701121ada058c10d0ee102be23987c2813f07f40f6819b04f9025600487d080d306042a9400b83460bba004c0390012002c29486530d9e15dc4534009950a00243f080950fae0454309874d113a027c04a806900150256005857716b6165c367800905a22c1c31989bb026e0b040ef81db0b760cc437489bf181e20ca034c57716b6165c36785290452063c31981f903c6025407b835f0d52171c1398bad068a15a2011c6531302173c02d857f05ea1392005c069004600240058a850ca623142e7863111ba128417889b90c8901a60058a850046016e32988c513020c1c31240239662002a001c00305fe039a005c009150a002c02d87e10072008c0c7405b8fc200e4005818f150a0e440658009022a2ca4309874d113a313c3d487d90ade085405a883680171f8401c800b00d200245428023822a15cc1f2400b80722a140048069004608a402d84b3022a002c2a7821f0f522c8c185863307c20ad2005c22900162824215820f0edd01a63f080390162008c2078009022a01a421580af017615b42e386dd0fc902ee35a8611113e1d342df889d141a18fc0ab82dd0c5a0d1a057c42b096602ca034c009150a0454058858b00d2189c309874d113a02bc31f863b05ba16fc1ad82b905a20dbc3eb81150f521f643bd856f0c261d5c3938139108e05ac2de40b18072002408a889500d202bc31d85bf062a2a140048023022a02c43eb809b07ce1f6c3d487d90b820d243a787570d961c9c2d88469046a02ec08b846502161a541e7858e8177014c1518b110c16050436e82130d6a17bc2bf8237030e07ec15c81e48167107c210833f05422fe2058c0af00122a1403487d7022a184c3ab874d113a18ec31f83150e4e1f6c3ec85c108d216c43bd813905d62142057ca850ae601a65428023001208a402d821f055602bc0348038815f08a40e18257036a2cda034c009150a008c114805b0382087c034840b071201b417d8633059e0a9459a860b04d206240df40698046002411487a9015e0af431982d106460a8403440af801208a40f3806d0012045411482150569016e059827304fa10ac0f38389021d008e3f080230012016c01c8115015b184c3a6889d0bae282202dc0ad00b61f82056c22900462a14004862f0c6626e406c82d7134e07740f180bb0816100c15480b1037202b405780690a7216942f381ad029a1ef202dc039004608a400481150c261d3444e805b08160e24047c27d0966282202dc009150a0454114800b07fe282411481af0ff2085c15a402380b6008c3f08039045226ec1678a850012045444a808f02da16fc16e834680471f8401c805b045226ec0e68465150a0024011809b022a22540b6808f0c7207c430987570e4e1f6c3eb80eb0b82042c23484fb107603a433640eb822a22540b6808f0c72184c3ab872701ea1f5c085846909f603ac51e405b950a002402d863305a200e407c81150c261d3447880fd102a1ffc1b883cb0b8e190c50680ff18920e24034840a81fb0454309874d113a03e404785bf01fe03f43e4840a81fb) (ReplayFast.packedGroup 6 0x15bc309874f114a1b2c2dc80310bfe006a022c0010fbd006e2fe85210a3e066400d4033858a230c07786c8806318443a7876107d616dc2dc8ab70d0a02045254023809e183a006c039001a0dd43d4801902e2173c32d811500461fa407587bf0ade085c41b86af0fc5008e00687a9022a05c400c8375078a0a74000881b08b21f345e9874d024100363e88023022a00c4006809b008a10bc02c82210c2a1d3c0238017009a1f1c0378032809b008c08a800d008a00c402c82210c2a1d3c023874d108a1b2c4528731009a1e940b4887f0d1e18a4424404d885e026c03781fd03360134059807d18cd011e00086cb114a1cc440d83eb008d01662e3857f027e0d3c13a404780021e8c2af84fd10fe1a3c18b884906f6075c02c4045804604540238045103a1fdc3cd85e50112184c3a7874d114a1d84365889d108a1c0c5f1888900c501160238023022a184c3a7874d114a1d8442288f10b722adc03c87ff04c2066410a85e5021a011203cc6130e9e1d8455b85b90e9a01a63e988f1108a22741e1879b0e06080c031c66d028e20ea023c001004604543fe881b1346085447f856f024219f43a788a50d9620e439483f30a3e0dec3cb8058804700043dc87bb0f66003404d835d0e9e1d343e58845004610bc0fe819b009a02cc03e81151849008e00088f1108a227404d87b90f761d8445287ad00462f8c1018199022a15bc18f85b9114a1a2402286a114b2018a018c069022a003401882f9008d01be309804f8f961d3a023c001085e208440d8459008e15fc0468201100e01360fe819b0841011e000881b085e04bc3d1804f013e1f34019c1fd033602ca018c2f9000201a43fe84590bc9003601c800d003200c41ba817100321ea41e282f90002206c22c878b0f9a09dc02f82170a95003601c800d0fa100c60008b58801b0004019811500de00c429885c7001a206c3c28c7100be12b430982bf0e9e1f1c4528b011472283414a81fd033609f40dc800a801b01bc0188033022a011c3bd853100be0454309874f114a1d843658a390b722adc541819b0c16084c4ad800d009a0f2404083210d0a12041fa40478002171c3c588ff00be107409087a30e9e15fc09f834f114a20f436e81d5072e0a5c1fa8b5104d6011a018c0010bc200cc08a82f9000213cc41084590f16085402f804d078a04843a788a50d9616bc2d8898500622b32019c001022a01bc27987b90f661eec3d586130eaa1d34483884500d214c42e385b7006615fc1a786dd08220e5c0c58b1114d21e9a019c31f0ade1ddc207878f006605641dc833507161be437d856b0dd6062c19d819f078e059c5bf866c80df00e43e880010f520454037881b00f22072037c06f026a1ea408a807f0c261d3c3a687610d9621144788ab70b72021402f821509c61f4c0068b1c810b1dfc3cd8089008a179203fc001134600043c5805f053501be000806916b2045417c806e80f31e143fb83c3010a0282037c001103611643c589a3042a0132034c00115d501963e780618ef21f0402dc08514f1013e28e86150e9e1b2c1f580ad1491013602f854a808f1194139403f8372049a019c777051a1e3a018c0f1090d008e3d583c30f5900261e289ec8003002400085290261002601c80010032002200dc0590472003629f8360801300041ba809500121ea41e281150c2603043a740098072000400c801b012a00340118009114a1d3c0198022801300240008375078a0fbc1898a9b0b762db4176809307020904319401b8002025401181d90062006c02d40338ac2081a00dc00106ea0b34112801b105a014c5a34031800207643eb401b8a5207641668225105e182c52b8061055a006c027803113950026294800100120b3411288930c1623942dd88f502062a6c1c3861e8063056c5d34029878a22941f7831b07e202d43898729043a00fc35886f3006601e2006cc3d00020dd4004800c8047008c00c800080471f64000865311261f6c61e800106ea02541e287bd029e008c3c9400788ce12dc1e28030800300e43f08029022a0004003858b00ca00240264031808e1d32014c0390fc200a40008065001201a43e887d7001a1ef41e28031059a08943a782630e9901a60008007005201941458a4f018a15b42b98b86805300040038065001201bc0148039149e1f843e883c50fae1f6425b8069170e14f4528406f80721f8408a858b009b15cc309874d0fa21f5c1e28467008f042c578402980721ef43f08225000e23940008065001200a4132830d051e0e043214029800e239423282cd000201940238613112a1d3c3e98713005100462e384c4800300e43f0800900ca004408a86130e9a2274003858b009a24545ca8a09016212cc207819b0fae1ef425e8000809b001c2e385310b4606d41858099132628341a58b0705a20ac446a8249001500fe3008a55038d004600380650b8e14c418c85a3061616940da8b6d117a2f9c1248267048e0d0c1a581bb03b606dc1798255005a019c01f83950265001e01c8011000e0194004804d0fc224543e8896f06261f5c034c3c5116e119c4ab404d8022001c018874f114a00243e883c5000e0194004896f062600341f740318c260e741328115023a23940378387022500463ed87e100d201fc018800700220454309874d113a2824259819b0aee25bc1578311133a))) (q (ReplayFast.packedGroup 6 0x342bb80010b9e1b7429489050da6010442a8b07005a2b5c0fa804880031f8401c8007051600040218013008a000c04d805e8007000c04280a30106029439080a68007002400e8613097e1d3c3a68713113a23c4352801b040629ac18a8a7913be000c043883a800f00040218013000e026c48a87e10072009400a4007809a001c2a780090c2600743a684bf05ce006a012c06f00a61eaa00ec009014e01fc3d6877f0fc611c44aa4015962e01fa003c08100561eea000c043001a15dc2948013000e1b3c00e802501a2005401880df0aae0084000806916b6076c0138b07049501a620a86cf0aee14a42ab802116b606540ef8123160e26fc1dd88330661005600a8070804b003436780430aee14a40098007029205f406f849f004a00c63f08039073a1d34022804f050200c43e9401d801a010c009800700d20054068801d00e301c436785770a52105403e401d922a007203ec435017204f42ab8021032a077c09180cb053e0372034c915001a1b3c02185770a52004c003814902fa127c012801d803a01a425f80a700fe1f040b087ac80f32a2c5fb4071804e15dc03e406980d21d3430987e101060e6c0534069913a21140fb401d81021eec1ab801d0f9d010e01c800d000e004c02187a90c261d3c0348044809b028c02687bc809315dc09485f4808715dc29483d3084e025c02184d5084202443c08596808715dc18888750b7615dc1888875082a109c04b83d30a52010c02481d109ea1084281812280a7058430987bf00a61d3a034c0530fa1017e03787d080a722941d18a38809b029404286e5010500ae3e7878d0dca1fc2009c039001a15dc2948007009a01a4009821101aa014c074812703c230b2009c05f00d215dc20a80530026078414a80710056027c01640538aee068c490809c8027004c20a85770a5201e401680e1012a014c0468c3104f902560c981aa80f315dc29483bb040a01e413986cf019e048c010405f80d215dc294805f012a009c10880d5013a30b4093409d864a01f204ac05f0aee1054038802b005a027404a8295013f082c2f985110be9027643a81a2812b10542bb802d00f202362bb852903ea0912015c0690aee00ac03ec5290ba101e6294817280e3105403885770776081403c8bd5052901e62bb82fc80e30b2c01640698aee14a40fe819b120a01a438f807101aa03a415981f30b8e0d2a038c5770a5207bc0ff40698aee01a42948905033607f4549802d01aa03a40938295178a318a034c19b03c2109c1998402809b01343d4405f8d9e063c0f08435080e165c06e807102ed013603e8044807f027c140402593620372003c0390fae1f84022800700be184a00bc09d0fa5001e02287e1001a001c02986130e9e1d343b0889d0f5200fc3ed40078fc2005c02286130e9e00342bb85290a7631ac00387a90c261d3c3b0847f0e9a1f4423c8bcf00d1001e482819b15260aac01680d504e6049c232808d0702013406f87a90e9e1d8431581d7000e1f4200bc00d0a521b3c0c7817d004a02043dd81350c261d3c1958017015a1f3a012c045001a1b3c294817d049a063c04a86130e9a227403c802501b501e6309874d113a1d3c3d4801700f1025600686cf0a5205f4126818f0aee0252043c47d010d02564828a9305560324016405f88d61d5c393874d113a19e425b863b062a042c1c685c5067a0512029c32f0d51001e00380950fb5001e3ab87270e9e22942c58007152202640cd837706f2069c27c83f50966014c02f81270ef606e458388e2812b1d3c3a68761113a00fe23f8094804b022c01280cb0722313a012c0250b7e18ec31e84b3096e0b7404c803f015102562da85b3012a1a12056c0cf049a01b2006c00d007102862e385311326168c06b873701e9027e4a689f50d2102564f286870c7618f425d81648003000416d409380020b62046c0011405022e00080c6810b00040614081800220a203fc0010ff9013600084b08067093c07c400d808a0a740008033009a15fc022800d018e0be429885c701ad01f6309874f002e1ef203cc7f91411003600681e100f2002c17c40798afe00343d48b9f05f2171c2a780790422081412e802c80f307840c7827d0712152201ec42700f100ce02687a9001a00cc000881b007a031c031403d8002206c17c879d03c2002c110803d0f8d00ce000804d0066031c022806385f214c42e385a50b461cdc5f880e280671ea4022800d03c213cc1f382f90b7216dc0058b9f0a9e088446180330909002e2e383190616264c50680bb001501363ec8001009a20a409a82f8809b184c0008045009a1d343ab87270afe018c06382f90b8e17c41d98ad50fad018e006806307a6109c17c80798afe025c2e3883d027e0d3c5a881d501221082031c5ad009f006c3e9404d809a1f62018c8f1113a0f2c018811914d501363f087a9008a03cc308874d108a22743c981470b7218443a7876110ce16dc34686c704121a2433685ad0e9a211444e87550cf605a40ce884710260634314883b079e130c578404785c6046c1634031913a006c4a68a8a803723c444e83cb14d62a2c101833903e21712006c0390fa20454000800d0036206c5c2880d0f66184c3a7874d0eae22943b088e1113a211439382f90c56162c00c82c31522207418e850102160e341fa805f028e25a200dc7a9008a) (q (ReplayFast.packedGroup 6 0x184c3a78761114a0014004858b000e11c43e581eb148e00641bc854703ae2a42002c00500220052002c045000a000c01a4005800a000400a40058012007400a80050c221d34478857700261fc4011803b0b7500163f080150012007415780050c221d343a78761114a0004005c89d0fa21f6c3e9870317c6022401f40018006002400e857700021b3c01880e5008600840178024800b1f8400a8611000a007c02c4005803e000c004800500820394023800b0346005c006829500860084067800e802f005c3e84005801214a4002402380061f8c02d877c803f0024001801d0b7601240ae80e5008d006e52382b90e5e015a005c01f001600f2009c6110e9e1d844528009051611c41e28a47004607ac3f38379002500661e280ae800f001c00d801d013200dc0034015808a0a7400a400f803a2fbc0078272802b0be401980150032002429885c71602001c02940198066005409a800900560062019c03300120074024858b000604d45d1804f0e9900ce004804b0065012629883d300a20152019c01d031e00cc04c8043009a2b2402440158fa20f1423880090516183c460897b0e9e075c1bc801480b31d3447880030fc21dec02d87d28097063c0048003003a00ac02580330132010c01082b1005e09345c04005803a063c3054003800600440024001856e000202bc22d00010156383800080a308f4000404d8b260002025cbed0001012607d8000808f26dc000401380262c7a021ca9f000100f65508000807730cc000402f80ea0002012c25100010076112800080370b24000400b83020002002c045053a000e02280010012000c012809b003a15b4018802f000a2f2c61986130e9e006c14a81a312de002c149806c805f000c012801d004f14a42b6803100750076004800301360074013803d000b0004294857718b2089403986cf153e0012013c001000614a42bb8c59004a00ea00ec0010012000c01285290aee31642cb896f007605e400e829503462f14005806d05f606c2003c2950015000e0228047004e08840178043000208845e580090006001c4614047800200bc0048073086a011c000822509360be41648c21037a2e74125823b00ba0c3c50c4047800210d40398009112e10340658389132a0be200ec00103c2063c44b400785f20ae404c80070015000e0048001044a119417c8099003a000a003c0070b2500be01380528033002400e8018802f005c3eb4027808a009c01780770136008c0008009044a034c3e8402f80ee009c0178043813600f601187d0805f000413d8009044a22fc15c807700962302013c045004e002417c802b800208945f68099003a0a54001c1a30506000c0da807a804f0be404580a1001100760008099004d0066000860f0e9a22740048099044a068c00c859317de234416e88d505ee18f4093812d0b7e16840dc801d0695009e0e281a70a720d6454f40198002183c3a7876100120ae454f88c10306119407c4015914a1d8400a4009801200d40048bcb0002009c00c8008804f011414e800100122f2c2b08009004e00ac5e5804500a20be2015c00100122f2c01a804500b2158417c4027800200243f08bcb0116009c2b0836c804f00040048bcb008a00d42b0802f000215fc36e834f16da019c01380931779009e2bf85f106820efa00ec06b00010066132801c801f081405d4009808a00240078011800215840cb865b02210026000800f004e15dc008803d0c2619e42b0896f0626006401583c100120494266403d8002003c0138577186600c4294856112de2f1401d82950c261d3444e87e10346023a01dc08b0bda0722013c001001e1b3c2bb8031004201d406f80270ac2165c5ad817916da032c2dd89150c261d3c3a686e1113a23c401e8b4b000a1f8402a8065057201e401d8280807b022c0e440278002063c007857700620044367802100ea0934205832711ee009a016c5750f2900a62ba87a480330dec23886290fd61fc43df850d0b6a087405e40118aee00c435483450021003e17c8047001e00642c58135122a224444e884514d6010c3e0400f808e00a411086110e9e00f4016874d114a1f642dc800f0fa100b63df88410f8d00a601e8019008e14c42c5857f026a2a4c48a8905005a0424309874f0e9a2274422804d11a60f14238802b0fb21504014403d809200041e980190b8e15fc01e8411069e1b7404585f316da217c0d281a104a501564788845113a010c030404d8fe2010c3df40498b8e00041e98531047a16940aa81fb0281011e023804d0091014e0458062809b0dd4179804d00a3171c2bf853100a90136000857f0b8e14c40cd811f0dba2a4c1a78b5116da0aac048826b084204cc02882730156143c1ca40498b8e14c42d185a50a4e07ec2b540478002066c2e3853106162dba021c21d008d01062b08000806300042948c588057184c3a788a51165009e066806c803b05fc2c2801c804b00040bf858504f6007605b855680371f2c3e8400f801e1f2a00ac013148e03b451c400f878a11c451c822300ae003a009c22f000100360f4852b036a073c1844007837a0a52001c0e9060a00b2000c1150072000c0228001001a05c43d48b9f0a9e0c0414c400380021ea400685cf02761b4c0c583350006184c3a688f1108a0dd410a825b05ba193c25989dd0fa5000e309874f008a) (ReplayFast.packedGroup 2 0xe4022800d00220054001800f14260034004801d0c261d3c45287610036001400780290006284c00a800d0026001c309874d0e9e1d84452800100120074157800a8027003c009800c802b0004007802d0009004e013800480030004006400f8082003603b8004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h54 h58 h59 h61 h64 h91 h96 h100 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u115 := (R (R (R Z4096 u32 32) u51 51) u96 96)
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4132,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),Z2161,(R u57 Z2928 57)⟩,⟨(R u27 Z480 27),Z1421,Z2346,Z3341⟩,⟨(R u70 Z676 70),(R u1 Z1659 1),(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z889,(R u70 Z1940 70),(R u115 Z2682 115),Z4023⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4160,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2219 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z551 u44 44),Z1457,Z2369,Z3415⟩,⟨(R u71 Z717 71),Z1710,(R u57 Z2497 57),Z3758⟩,⟨Z978,(R u71 Z1993 71),Z2745,Z4045⟩⟩,⟨⟨(R u65 Z399 65),Z1300,(R Z2275 u100 100),(R (R Z3237 u59 59) u61 61)⟩,⟨Z599,Z1490,Z2395,Z3517⟩,⟨(R (R Z790 u72 72) u96 96),(R u115 Z1789 115),(R u54 Z2547 54),Z3833⟩,⟨Z1043,Z2064,Z2820,Z4080⟩⟩,⟨⟨Z440,(R (R u27 Z1347 27) u59 59),(R Z2327 u125 125),(R u120 Z3304 120)⟩,⟨(R u6 Z635 6),(R u27 Z1546 27),Z2422,Z3591⟩,⟨Z847,Z1889,(R u115 Z2630 115),Z3874⟩,⟨(R u70 Z1097 70),(R u121 Z2107 121),Z2847,(R (R Z4101 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨(R u27 Z493 27),(R (R Z1426 u91 91) u96 96),Z2356,Z3375⟩,⟨Z686,(R u65 Z1679 65),Z2467,Z3716⟩,⟨(R Z896 u66 66),(R u7 Z1962 7),(R u120 Z2691 120),Z4029⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1252 121),Z2252,(R u54 Z3178 54)⟩,⟨Z563,Z1466,Z2376,Z3434⟩,⟨(R u71 Z726 71),Z1736,(R u121 (R u115 Z2516 115) 121),Z3763⟩,⟨Z1001,(R u71 Z2000 71),(R (R Z2751 u118 118) u125 125),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z408 65),Z1307,(R Z2297 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨Z610,Z1512,Z2409,Z3563⟩,⟨(R u1 Z802 1),(R (R u36 Z1823 36) u44 44),(R u54 Z2554 54),Z3841⟩,⟨(R Z1053 u69 69),(R u57 Z2074 57),(R u120 Z2834 120),Z4085⟩⟩,⟨⟨Z451,(R u27 Z1378 27),Z2331,Z3318⟩,⟨(R u6 Z644 6),(R u27 Z1552 27),Z2429,Z3620⟩,⟨Z860,(R Z1900 u69 69),(R (R u115 Z2645 115) u123 123),Z3880⟩,⟨(R u7 Z1124 7),Z2124,(R u120 Z2892 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4144,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2191 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z513,Z1440,Z2360,Z3382⟩,⟨(R u7 Z695 7),Z1687,Z2475,Z3733⟩,⟨(R u115 Z928 115),(R u7 Z1971 7),(R u54 Z2704 54),Z4034⟩⟩,⟨⟨(R u1 Z370 1),Z1277,Z2259,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z574,(R Z1477 u125 125),Z2381,Z3445⟩,⟨(R u71 Z732 71),(R Z1744 u66 66),(R u121 (R u115 Z2525 115) 121),Z3776⟩,⟨Z1019,Z2005,(R u54 Z2760 54),Z4055⟩⟩,⟨⟨Z417,(R Z1318 u122 122),(R Z2302 u61 61),Z3291⟩,⟨Z618,Z1517,Z2413,Z3569⟩,⟨(R u65 Z824 65),Z1866,Z2577,Z3860⟩,⟨(R u6 Z1065 6),(R u57 Z2083 57),(R u120 (R u115 Z2838 115) 120),(R (R Z4091 u32 32) u96 96)⟩⟩,⟨⟨Z460,(R u27 Z1385 27),Z2335,Z3323⟩,⟨(R u6 Z653 6),(R (R Z1581 u91 91) u96 96),Z2433,Z3656⟩,⟨Z873,(R u6 Z1909 6),Z2662,Z3884⟩,⟨(R u7 Z1130 7),(R (R Z2140 u44 44) u58 58),(R u120 (R Z2906 u118 118) 120),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4150,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R Z2196 u59 59),Z3095⟩,⟨(R (R Z526 u67 67) u91 91),(R Z1453 u61 61),Z2365,Z3388⟩,⟨(R u7 Z703 7),Z1698,Z2485,Z3742⟩,⟨Z951,(R u7 Z1978 7),Z2713,Z4039⟩⟩,⟨⟨(R u1 Z379 1),(R Z1293 u58 58),Z2268,Z3231⟩,⟨Z579,Z1481,Z2388,Z3472⟩,⟨Z752,(R u36 Z1751 36),(R u121 Z2532 121),Z3817⟩,⟨Z1035,(R (R Z2035 u8 8) u56 56),(R u54 Z2771 54),Z4061⟩⟩,⟨⟨Z431,(R u27 Z1334 27),Z2317,Z3296⟩,⟨(R Z627 u69 69),(R Z1531 u96 96),Z2418,Z3575⟩,⟨(R u65 Z832 65),Z1881,(R Z2591 u122 122),Z3864⟩,⟨(R u70 Z1086 70),(R u121 Z2100 121),(R u115 Z2843 115),(R (R Z4095 u32 32) u96 96)⟩⟩,⟨⟨(R Z469 u66 66),Z1395,Z2341,Z3333⟩,⟨(R u70 Z668 70),(R Z1586 u91 91),(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨Z880,(R u54 (R u6 Z1924 6) 54),(R u115 Z2675 115),Z4018⟩,⟨(R u71 Z1146 71),Z2150,(R u120 Z2910 120),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4133,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R Z2164 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z481,(R (R Z1422 u91 91) u96 96),Z2348,Z3351⟩,⟨(R u70 Z677 70),(R u65 Z1670 65),Z2463,Z3712⟩,⟨(R Z892 u66 66),(R u70 Z1944 70),(R u120 Z2684 120),Z4024⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4161,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),(R Z2220 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z552 u44 44),Z1459,Z2371,Z3417⟩,⟨(R u71 Z720 71),Z1724,(R u57 Z2505 57),Z3759⟩,⟨Z979,(R u71 Z1994 71),(R (R Z2747 u118 118) u125 125),Z4046⟩⟩,⟨⟨(R u65 Z402 65),Z1301,Z2276,Z3247⟩,⟨(R Z601 u5 5),Z1499,Z2396,Z3519⟩,⟨(R (R Z791 u72 72) u96 96),(R (R Z1794 u67 67) u100 100),(R u54 Z2548 54),Z3835⟩,⟨Z1045,(R u57 Z2067 57),Z2821,Z4081⟩⟩,⟨⟨(R Z442 u2 2),(R (R u27 Z1348 27) u59 59),(R Z2328 u125 125),(R u120 Z3307 120)⟩,⟨(R u6 Z638 6),(R u27 Z1547 27),Z2424,Z3593⟩,⟨Z854,Z1890,(R (R u115 Z2641 115) u123 123),Z3875⟩,⟨(R u70 Z1100 70),(R u121 Z2109 121),(R u115 Z2849 115),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4139,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1193 120),(R Z2168 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R Z496 u3 3),Z1428,Z2357,Z3376⟩,⟨(R u7 Z688 7),(R u65 Z1681 65),Z2469,Z3718⟩,⟨Z898,(R u7 Z1965 7),Z2700,Z4030⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1260 121),Z2253,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z566,Z1468,Z2377,Z3437⟩,⟨(R u71 Z727 71),(R (R Z1741 u66 66) u100 100),(R u121 Z2519 121),Z3771⟩,⟨Z1002,(R u71 Z2002 71),(R Z2752 u125 125),Z4052⟩⟩,⟨⟨(R u65 Z409 65),Z1309,(R Z2299 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨Z612,Z1513,Z2410,Z3564⟩,⟨(R u1 Z804 1),(R (R u36 Z1824 36) u44 44),Z2557,Z3854⟩,⟨(R Z1055 u69 69),(R u57 Z2076 57),(R u120 Z2835 120),Z4087⟩⟩,⟨⟨Z453,(R u27 Z1379 27),Z2332,Z3319⟩,⟨(R u6 Z647 6),(R u27 Z1553 27),Z2430,Z3642⟩,⟨Z863,(R Z1901 u69 69),(R (R u115 Z2646 115) u123 123),Z3881⟩,⟨(R u7 Z1126 7),Z2126,(R u120 Z2894 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4145,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1216,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R (R Z521 u67 67) u91 91),(R Z1450 u61 61),Z2361,Z3384⟩,⟨(R u7 Z697 7),Z1693,Z2482,Z3735⟩,⟨(R u115 Z931 115),(R u7 Z1974 7),(R u54 Z2706 54),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z373 1),Z1286,Z2261,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z575,(R Z1478 u125 125),Z2382,Z3446⟩,⟨Z735,(R (R Z1745 u66 66) u100 100),(R u121 (R u115 Z2528 115) 121),Z3780⟩,⟨(R Z1027 u5 5),Z2011,(R u54 Z2761 54),Z4056⟩⟩,⟨⟨Z421,(R Z1319 u122 122),Z2304,(R u120 Z3292 120)⟩,⟨Z619,Z1525,Z2414,Z3570⟩,⟨(R u65 Z826 65),(R Z1874 u5 5),Z2583,Z3861⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u121 Z2093 121),(R u120 (R u115 Z2839 115) 120),(R (R Z4092 u32 32) u96 96)⟩⟩,⟨⟨Z463,Z1389,Z2336,Z3327⟩,⟨(R u70 Z661 70),(R (R Z1582 u91 91) u96 96),Z2435,Z3665⟩,⟨Z875,(R u54 (R u6 Z1915 6) 54),(R u36 Z2663 36),Z3885⟩,⟨(R u71 Z1139 71),(R (R Z2141 u44 44) u58 58),(R u120 (R Z2907 u118 118) 120),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4151,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),Z2201,Z3097⟩,⟨Z527,(R Z1454 u61 61),Z2366,Z3390⟩,⟨(R u7 Z704 7),Z1701,Z2488,Z3746⟩,⟨Z954,Z1979,(R Z2726 u61 61),Z4040⟩⟩,⟨⟨(R u1 Z383 1),(R Z1294 u58 58),(R Z2270 u100 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z580,Z1486,Z2390,Z3491⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1772 u3 3) u51 51),Z2541,Z3823⟩,⟨Z1037,(R u120 Z2045 120),(R (R u54 Z2776 54) u56 56),Z4062⟩⟩,⟨⟨Z433,(R (R u27 Z1344 27) u59 59),(R Z2323 u125 125),(R u120 Z3298 120)⟩,⟨(R Z628 u69 69),(R Z1533 u96 96),Z2419,Z3578⟩,⟨(R u65 Z837 65),Z1883,(R (R Z2592 u118 118) u122 122),Z3866⟩,⟨(R u70 Z1089 70),(R u121 Z2102 121),(R u115 Z2844 115),(R (R Z4097 u32 32) u96 96)⟩⟩,⟨⟨(R Z472 u66 66),Z1415,Z2342,Z3335⟩,⟨(R u70 Z670 70),Z1640,(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨Z882,(R u54 (R u6 Z1925 6) 54),(R u115 Z2677 115),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u71 Z1148 71),Z2154,(R u120 (R Z2911 u118 118) 120),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4135,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1156 71),Z2165,(R u121 Z2942 121)⟩,⟨(R u27 Z484 27),(R (R Z1423 u91 91) u96 96),Z2351,Z3372⟩,⟨(R u70 Z679 70),(R u65 Z1673 65),Z2464,Z3713⟩,⟨(R Z894 u66 66),(R u70 Z1946 70),(R u120 Z2686 120),Z4025⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4165,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1249 121),(R Z2222 u123 123),(R Z3104 u122 122)⟩,⟨(R Z553 u44 44),Z1460,Z2372,Z3425⟩,⟨(R u71 Z721 71),Z1725,(R u57 Z2506 57),Z3760⟩,⟨Z982,(R u71 Z1997 71),(R (R Z2748 u118 118) u125 125),Z4047⟩⟩,⟨⟨(R u65 Z403 65),Z1303,Z2280,Z3257⟩,⟨(R Z602 u5 5),Z1500,Z2399,Z3524⟩,⟨(R u1 Z795 1),(R u36 Z1800 36),Z2551,Z3837⟩,⟨Z1048,(R u57 Z2070 57),(R (R Z2829 u51 51) u56 56),Z4082⟩⟩,⟨⟨(R Z443 u2 2),Z1375,Z2329,(R Z3313 u96 96)⟩,⟨(R u6 Z641 6),Z1549,Z2425,Z3602⟩,⟨Z856,Z1892,(R (R u115 Z2642 115) u123 123),Z3876⟩,⟨(R Z1105 u118 118),Z2112,(R u115 Z2850 115),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4140,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u120 Z1196 120),(R Z2169 u122 122),Z3052⟩,⟨Z504,Z1431,Z2358,Z3378⟩,⟨(R u7 Z691 7),(R u65 Z1684 65),Z2472,Z3719⟩,⟨(R u27 Z900 27),(R u7 Z1967 7),(R u54 Z2701 54),Z4031⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z1261 121),Z2255,Z3200⟩,⟨Z568,Z1471,Z2378,Z3441⟩,⟨(R u71 Z729 71),(R (R Z1742 u66 66) u100 100),(R u121 Z2522 121),Z3773⟩,⟨Z1003,(R u71 Z2003 71),(R u54 Z2758 54),Z4053⟩⟩,⟨⟨(R u65 Z411 65),Z1312,(R Z2300 u61 61),(R Z3261 u125 125)⟩,⟨Z613,Z1514,Z2411,Z3566⟩,⟨(R u1 Z811 1),(R (R u36 Z1825 36) u44 44),(R Z2565 u58 58),Z3858⟩,⟨Z1057,(R u57 Z2078 57),(R u120 Z2836 120),Z4088⟩⟩,⟨⟨Z457,(R u27 Z1383 27),Z2333,Z3320⟩,⟨(R u6 Z650 6),Z1575,Z2431,Z3652⟩,⟨(R Z868 u2 2),(R Z1902 u69 69),Z2647,Z3882⟩,⟨(R u7 Z1127 7),Z2135,(R u120 Z2902 120),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4146,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2194 u44 44) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R (R Z524 u67 67) u91 91),(R Z1451 u61 61),Z2362,Z3385⟩,⟨(R u7 Z700 7),(R u36 Z1695 36),Z2483,Z3737⟩,⟨(R u115 Z937 115),(R u7 Z1976 7),(R u54 Z2707 54),Z4037⟩⟩,⟨⟨(R u1 Z376 1),(R Z1291 u58 58),Z2262,(R (R Z3210 u118 118) u122 122)⟩,⟨Z577,(R Z1479 u125 125),Z2383,Z3469⟩,⟨Z739,Z1746,(R u121 (R u115 Z2529 115) 121),Z3803⟩,⟨Z1032,(R u36 Z2016 36),(R u54 Z2762 54),Z4058⟩⟩,⟨⟨Z424,(R Z1320 u122 122),Z2306,Z3293⟩,⟨Z622,Z1526,Z2415,Z3572⟩,⟨(R u65 Z828 65),(R Z1875 u5 5),(R (R Z2588 u118 118) u122 122),Z3862⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u121 Z2096 121),(R u120 Z2840 120),(R (R Z4093 u32 32) u96 96)⟩⟩,⟨⟨Z466,Z1390,Z2339,Z3328⟩,⟨(R u70 Z664 70),(R (R Z1583 u91 91) u96 96),Z2437,Z3670⟩,⟨Z876,(R u6 Z1918 6),(R u36 Z2667 36),Z4015⟩,⟨(R u71 Z1142 71),(R (R Z2143 u44 44) u58 58),(R u120 (R Z2908 u118 118) 120),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4152,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1229 27) 57),Z2214,(R (R Z3099 u122 122) u123 123)⟩,⟨Z528,Z1455,Z2367,Z3412⟩,⟨(R u7 Z706 7),(R u36 Z1704 36),(R u57 Z2493 57),Z3749⟩,⟨Z973,(R u71 Z1988 71),Z2739,Z4041⟩⟩,⟨⟨(R u1 Z386 1),Z1296,(R Z2271 u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z590,Z1487,Z2392,Z3495⟩,⟨Z778,(R u115 Z1784 115),Z2544,Z3824⟩,⟨Z1039,(R u120 Z2051 120),(R (R u54 Z2777 54) u56 56),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z434,(R (R u27 Z1345 27) u59 59),(R Z2325 u125 125),(R u120 Z3301 120)⟩,⟨(R Z631 u69 69),Z1534,Z2420,Z3579⟩,⟨Z840,Z1884,(R (R Z2593 u118 118) u122 122),Z3868⟩,⟨(R u70 Z1091 70),(R u121 Z2104 121),(R u115 Z2845 115),(R (R Z4099 u32 32) u96 96)⟩⟩,⟨⟨Z474,Z1416,Z2343,Z3337⟩,⟨(R u70 Z673 70),(R u1 Z1650 1),(R Z2459 u64 64),Z3707⟩,⟨Z884,(R u70 Z1935 70),(R u120 (R u115 Z2678 115) 120),Z4021⟩,⟨(R u71 Z1150 71),Z2156,(R u57 Z2926 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨(R u27 Z490 27),(R (R Z1424 u91 91) u96 96),Z2353,Z3373⟩,⟨Z682,(R u65 Z1676 65),Z2466,Z3715⟩,⟨(R Z895 u66 66),(R u70 Z1949 70),Z2688,Z4027⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1251 121),Z2250,Z3158⟩,⟨Z556,Z1465,Z2374,Z3427⟩,⟨(R u71 Z723 71),Z1727,(R Z2511 u51 51),Z3762⟩,⟨Z1000,(R u71 Z1999 71),(R (R Z2750 u118 118) u125 125),Z4049⟩⟩,⟨⟨(R u65 Z405 65),Z1306,Z2283,(R (R Z3258 u123 123) u125 125)⟩,⟨Z609,(R Z1502 u32 32),Z2401,Z3550⟩,⟨(R u1 Z798 1),(R (R u36 Z1820 36) u44 44),(R u54 Z2553 54),Z3840⟩,⟨(R Z1051 u69 69),(R u57 Z2072 57),(R u120 (R u115 Z2833 115) 120),Z4083⟩⟩,⟨⟨Z450,(R u27 Z1377 27),Z2330,Z3317⟩,⟨(R u6 Z642 6),Z1550,Z2427,Z3613⟩,⟨Z858,Z1895,(R (R u115 Z2644 115) u123 123),Z3878⟩,⟨(R u7 Z1120 7),Z2117,(R u120 Z2890 120),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4142,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u120 Z1202 120),Z2170,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z507,Z1434,Z2359,Z3380⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),Z2474,Z3722⟩,⟨(R u27 Z903 27),(R u7 Z1968 7),(R u54 Z2703 54),Z4032⟩⟩,⟨⟨Z368,Z1269,Z2256,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z569,(R Z1476 u125 125),Z2379,Z3443⟩,⟨(R u71 Z730 71),(R (R Z1743 u66 66) u100 100),(R u121 Z2523 121),Z3774⟩,⟨Z1004,(R u71 Z2004 71),(R u54 Z2759 54),Z4054⟩⟩,⟨⟨(R u65 Z412 65),(R Z1317 u122 122),(R Z2301 u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨Z616,Z1516,Z2412,Z3568⟩,⟨(R u65 Z821 65),Z1852,Z2570,Z3859⟩,⟨(R u6 Z1063 6),(R u57 Z2081 57),(R u120 (R u115 Z2837 115) 120),Z4089⟩⟩,⟨⟨Z459,(R u27 Z1384 27),Z2334,Z3321⟩,⟨(R u6 Z651 6),Z1576,Z2432,Z3653⟩,⟨Z872,Z1905,(R u36 Z2661 36),Z3883⟩,⟨(R u7 Z1129 7),(R (R Z2138 u44 44) u58 58),(R u120 Z2903 120),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4148,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1223 57),(R (R Z2195 u44 44) u59 59),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨(R (R Z525 u67 67) u91 91),(R Z1452 u61 61),Z2363,Z3386⟩,⟨(R u7 Z701 7),(R u36 Z1696 36),Z2484,Z3739⟩,⟨(R (R Z945 u67 67) u91 91),(R u7 Z1977 7),Z2712,Z4038⟩⟩,⟨⟨(R u1 Z377 1),(R Z1292 u58 58),Z2265,Z3211⟩,⟨Z578,(R Z1480 u125 125),Z2385,Z3470⟩,⟨Z746,(R u36 Z1748 36),(R u121 Z2531 121),Z3816⟩,⟨Z1034,(R u36 Z2022 36),(R u54 Z2770 54),Z4060⟩⟩,⟨⟨Z425,(R Z1321 u122 122),Z2311,(R u120 Z3295 120)⟩,⟨Z625,(R Z1528 u96 96),Z2416,Z3574⟩,⟨(R u65 Z830 65),Z1880,(R (R Z2589 u118 118) u122 122),Z3863⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u121 Z2098 121),(R u120 Z2841 120),(R (R Z4094 u32 32) u96 96)⟩⟩,⟨⟨(R Z468 u66 66),Z1391,Z2340,Z3331⟩,⟨(R u70 Z667 70),(R (R Z1585 u91 91) u96 96),Z2450,Z3684⟩,⟨Z878,(R u54 (R u6 Z1921 6) 54),(R u120 (R u115 Z2674 115) 120),Z4016⟩,⟨(R u71 Z1144 71),Z2147,(R u120 (R Z2909 u118 118) 120),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4159,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2217 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨Z529,Z1456,Z2368,Z3413⟩,⟨(R u71 Z714 71),(R u36 Z1707 36),(R u57 Z2496 57),Z3756⟩,⟨Z975,(R u71 Z1991 71),Z2742,Z4043⟩⟩,⟨⟨(R u65 Z396 65),Z1297,(R Z2274 u100 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z596,Z1488,Z2394,Z3512⟩,⟨(R (R Z789 u72 72) u96 96),(R u115 Z1786 115),Z2545,Z3830⟩,⟨Z1041,(R (R Z2059 u72 72) u100 100),Z2806,Z4079⟩⟩,⟨⟨Z437,(R (R u27 Z1346 27) u59 59),(R Z2326 u125 125),Z3302⟩,⟨Z633,(R u27 Z1545 27),Z2421,Z3589⟩,⟨Z845,Z1886,(R u115 Z2624 115),Z3873⟩,⟨(R u70 Z1095 70),(R u121 Z2106 121),Z2846,(R (R Z4100 u32 32) u96 96)⟩⟩,⟨⟨(R u27 Z477 27),Z1417,Z2345,Z3339⟩,⟨(R u70 Z674 70),(R u1 Z1653 1),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z886,(R u70 Z1938 70),(R u120 (R u115 Z2680 115) 120),Z4022⟩,⟨(R u71 Z1152 71),Z2158,(R u57 Z2927 57),Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
