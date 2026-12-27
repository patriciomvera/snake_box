import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2460609 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 128107668906181) (lf 13208364209916567371846)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 16040714439) (lf 8523735143)) (node (node (lf 4093878299) (lf 1753174) (lf 4093878299) (lf 4093878299)) (lf 4094124061) (lf 999917878962176198) (lf 1720444884026638398)) (node (lf 15235080355) (lf 6644392003) (lf 121510733455517) (lf 3162407))) (node (node (node (lf 630829) (lf 3490145) (lf 630829) (lf 630829)) (lf 4094042157) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 116559507521576) (lf 118208171548823) (lf 118208171548823)) (lf 101716973740181) (lf 5704933443) (lf 1144045712696983726)) (node (node (lf 14832345237) (lf 2080894) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 977398781112287384) (lf 3195139)) (node (lf 1368103) (lf 117111747289283) (lf 8523604055) (lf 3473717))) (node (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 5436448837) (lf 136355080093896)) (node (node (lf 119307280507017) (lf 128654940913716) (lf 119307280507017) (lf 119307280507017)) (lf 101716973658265) (lf 8043744303020015894674) (lf 1728691)) (node (lf 12819112095) (lf 516143) (lf 122610379350171) (lf 3178765)) (node (lf 126455515512999) (lf 12027664488512367419458) (lf 140202699579599) (lf 3375425))) (node (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 6376005711) (lf 130857656139978)) (node (node (lf 102815008792731) (lf 119860189937736) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 990910679573217428) (lf 1153058409375531192)) (node (lf 10805821592) (lf 139650796044446) (lf 8389369947) (lf 3326229)) (node (lf 101716705222793) (lf 1035945575865450695) (lf 1859683) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 8560262142083443769540) (lf 131407277777123)) (node (node (lf 954848893111279762) (lf 116558433779736) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840787) (lf 5436465229) (lf 8523735087)) (node (node (lf 6241394717) (lf 138552827412566) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 999917328870719638) (lf 141304358756543)) (node (lf 1351717) (lf 13624729795) (lf 139103053717661) (lf 3424553))) (node (node (node (lf 1679533) (lf 3359079) (lf 1679533) (lf 1679533)) (lf 499757) (lf 120410416439491) (lf 7047274569)) (node (node (lf 117658348617879) (lf 126455112319016) (lf 117658348617879) (lf 117658348617879)) (lf 101716973625493) (lf 5839151123) (lf 909417)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 1794139) (lf 3293443)) (node (lf 6912548903) (lf 116561655931074) (lf 52232909938767) (lf 3408183))) (node (node (node (lf 5570224147) (lf 3391859) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 630853) (lf 136355079848104)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716906541208) (lf 1531274456545771588) (lf 25233924200)) (node (lf 14966579355) (lf 8523341855) (lf 122610245066955) (lf 3293453)) (node (lf 22542605918217) (lf 118210990497987) (lf 1144036915530088606) (lf 3506497))) (node (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 1761367) (lf 208915598639164)) (node (lf 2885984291) (lf 4228259873) (lf 68725718605901) (lf 3277079)) (node (lf 8560118009301034123428) (lf 40136939708425) (lf 7181459523) (lf 3195211)))) (node (node (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 2080579607) (lf 126454038577176) (lf 2080579607) (lf 2080579607)) (lf 12550824099) (lf 663629) (lf 140203773485287)) (node (node (lf 10805813403) (lf 128657491050586) (lf 10805813403) (lf 10805813403)) (lf 4094074909) (lf 136903762043081) (lf 140754602934462)) (node (lf 95119098552483) (lf 15235375299) (lf 1135028616763637916) (lf 3195179))) (node (node (node (lf 647215) (lf 3506535) (lf 647215) (lf 647215)) (lf 11879686309) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 13745439023113) (lf 139649252048936) (lf 13745439023113) (lf 13745439023113)) (lf 828761849185206420) (lf 14698586323) (lf 7047094321)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 1135011022429913244) (lf 12765570287955625001034) (lf 3449251)) (node (lf 6912598055) (lf 47833655337027) (lf 69825364451359) (lf 3522871))) (node (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 11879702699) (lf 14832738507) (lf 7181459499)) (node (node (lf 7969822190145161576584) (lf 1523770) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1531274456545656852) (lf 141303956185305)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 999920078253867210) (lf 3244303)) (node (lf 101716168335525) (lf 127008023060679) (lf 6376103969) (lf 3227973))) (node (node (node (lf 10182981046451145187346) (lf 3539325) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 401449) (lf 14027448523) (lf 1024077)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 1540282755446358038) (lf 140754468700348)) (node (lf 6644097059) (lf 175925887369248) (lf 6241820701) (lf 3522841)) (node (lf 8560118009301034107016) (lf 119310502125765) (lf 15504007363) (lf 3490127)))) (node (node (node (node (lf 11275534473) (lf 3375457) (lf 11275534473) (lf 11275534473)) (lf 3288703019) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 5838725143) (lf 139648178307096) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125476) (lf 14027423944) (lf 140203773485231)) (node (node (lf 10805813397) (lf 1884262) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 119311307448473) (lf 17249059064)) (node (lf 94569275629730) (lf 46734412128323) (lf 6376087631) (lf 3457327))) (node (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1679437) (lf 136904835915977)) (node (node (lf 84122774184073) (lf 117659824472116) (lf 84122774184073) (lf 84122774184073)) (lf 170428463464486) (lf 14430134467) (lf 679987)) (node (lf 6375596055) (lf 516155) (lf 12765561280206010400794) (lf 3383707)) (node (lf 127005338443943) (lf 56630687899719) (lf 140202699612375) (lf 3522875))) (node (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 990906280989769924) (lf 131407411962059)) (node (node (lf 50031738740763) (lf 138550948364346) (lf 50031738740763) (lf 50031738740763)) (lf 11584825526706189451290) (lf 121510599237781) (lf 140754200363224)) (node (lf 2214830105) (lf 140200551866543) (lf 999919527894007962) (lf 3178773)) (node (lf 128104984289445) (lf 127008023109831) (lf 193520355475488) (lf 3227975))) (node (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 13893198023) (lf 7449960551)) (node (node (lf 981886983818403986) (lf 136353669906516) (lf 981886983818403986) (lf 981886983818403986)) (lf 855786745484361882) (lf 119311441748167) (lf 210015244632158)) (node (lf 12013838499) (lf 5570601027) (lf 68725718556701) (lf 3277083)) (node (lf 58827831861283) (lf 128107668906183) (lf 1053968771877191842) (lf 3490133))))) (node (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 119310502109321) (lf 13208364209916567371814)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 417827) (lf 16040845519) (lf 7449927759)) (node (node (lf 6241361947) (lf 126458199326806) (lf 6241361947) (lf 6241361947)) (lf 8389107771) (lf 999917878962176150) (lf 1720444884026638398)) (node (lf 12013887651) (lf 13356277955) (lf 139103053766861) (lf 3211559))) (node (node (node (lf 147339658756124) (lf 3514795) (lf 147339658756124) (lf 147339658756124)) (lf 401453) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 103915996995733) (lf 5704933395) (lf 1076488969238724782)) (node (node (lf 14832607389) (lf 128658296356966) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 1117012018962530456) (lf 3219847)) (node (lf 2751782947) (lf 117111747322053) (lf 6376054815) (lf 3506485))) (node (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 6241787981) (lf 136355080093864)) (node (node (lf 119309428007063) (lf 136351522422836) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280873) (lf 1744981) (lf 15168323762)) (node (lf 14966595743) (lf 516127) (lf 121510733439179) (lf 3195149)) (node (lf 126455515504802) (lf 12027736546106405347394) (lf 140202699579551) (lf 3408193))) (node (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 7449747535) (lf 130857656139946)) (node (node (lf 120407194837147) (lf 1638472) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 972894631594852500) (lf 1153058409375531192)) (node (lf 10805805208) (lf 139650795946142) (lf 6241869853) (lf 3162391)) (node (lf 128104984289417) (lf 1035945575865442498) (lf 7181492323) (lf 3457353)))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 7969930299079227113608) (lf 128108608643271)) (node (node (lf 954862087519248530) (lf 117657945423896) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550840499) (lf 5436465225) (lf 69826438324327)) (node (node (lf 4093878293) (lf 139652339056726) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 119311441764553) (lf 140203773386943)) (node (lf 29139809902627) (lf 14161600707) (lf 1135028616763703500) (lf 3457321))) (node (node (node (lf 13691617436) (lf 3408231) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 129206509461699) (lf 7047274537)) (node (node (lf 117658348609682) (lf 128654135607336) (lf 117658348609682) (lf 117658348609682)) (lf 103915996881045) (lf 6107586627) (lf 909393)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 52233044189211) (lf 3326211)) (node (lf 3154436131) (lf 116561924366530) (lf 69825364451415) (lf 3424567))) (node (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 761933) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 116560715481146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858458792) (lf 1531274456545771540) (lf 3080313)) (node (lf 12819095703) (lf 4228341807) (lf 122610245066907) (lf 3326221)) (node (lf 10920940892388331929636) (lf 127007083520195) (lf 1144036915530023070) (lf 3522881))) (node (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 7449731143) (lf 1024107)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 52232641470487) (lf 141304224522429)) (node (lf 6644080675) (lf 175926021685296) (lf 68725718605853) (lf 3375385)) (node (lf 8560081976655523119240) (lf 12101532530700077023300) (lf 7181459491) (lf 3260747)))) (node (node (node (node (lf 145138219417609) (lf 3244381) (lf 145138219417609) (lf 145138219417609)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 128653061865496) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 663625) (lf 131407411994831)) (node (node (lf 10537361557) (lf 136354072559706) (lf 10537361557) (lf 10537361557)) (lf 8389107765) (lf 119311441666201) (lf 140203706269886)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 1135028616360984732) (lf 3244331))) (node (node (node (lf 148439304618014) (lf 3539303) (lf 148439304618014) (lf 148439304618014)) (lf 12685025453) (lf 1053955576194228418) (lf 8121032777)) (node (node (lf 1261025489527685140) (lf 102266661453876) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846776247694688404) (lf 14295916739) (lf 1657385142991847472)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 1135011022429847708) (lf 104575551798932480008470554) (lf 3482023)) (node (lf 10847144907794660253730) (lf 56629748359235) (lf 69825364418639) (lf 3359035))) (node (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 14027432133) (lf 61030076801099)) (node (node (lf 7969822190145161560200) (lf 126456320278586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94902964506261946789871642) (lf 119311307530389) (lf 141303956185273)) (node (lf 1318945) (lf 69823216705567) (lf 999920078253867162) (lf 3260687)) (node (lf 128104447402149) (lf 118211393151171) (lf 6376005665) (lf 3342661))) (node (node (node (lf 10182981059645553156114) (lf 3359103) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524526761) (lf 14027448519) (lf 1024045)) (node (node (lf 837756402579759250) (lf 1736788) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 1540278906820018198) (lf 16980345020)) (node (lf 6644129827) (lf 1597507) (lf 8389369933) (lf 3162395)) (node (lf 1400875) (lf 128106595147973) (lf 15504007331) (lf 3375445)))) (node (node (node (node (lf 13423018121) (lf 3408225) (lf 13423018121) (lf 13423018121)) (lf 3020251173) (lf 58829979607107) (lf 1071984270166999238)) (node (node (lf 10256777031044749778962) (lf 98967321215016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1387141674136125460) (lf 1728595) (lf 140203773452495)) (node (node (lf 12684894365) (lf 1917034) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 136903762026649) (lf 17249042680)) (node (lf 98967322140834) (lf 46734412161093) (lf 8523604059) (lf 3375413))) (node (node (node (lf 13825851550) (lf 3342703) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 5436448843) (lf 136904835915945)) (node (node (lf 101715094462613) (lf 119858847760436) (lf 101715094462613) (lf 101715094462613)) (lf 170428463464470) (lf 14430134419) (lf 203416228479026)) (node (lf 6375858207) (lf 4228341807) (lf 12765570287405265141786) (lf 3178761)) (node (lf 127005338427555) (lf 47834057990211) (lf 122610245099679) (lf 3277117))) (node (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 1695823) (lf 131407411962027)) (node (node (lf 50031738707987) (lf 139650460008506) (lf 50031738707987) (lf 50031738707987)) (lf 11584834533905444192282) (lf 119311307415701) (lf 140754200363192)) (node (lf 270365) (lf 140200551866527) (lf 1810525) (lf 3195157)) (node (lf 101716168319113) (lf 963883583378350274) (lf 1585318752055590944) (lf 3342663))) (node (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (lf 434227) (lf 14966972619) (lf 8523735147)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 122610110881991) (lf 210015244632126)) (node (lf 15235063971) (lf 6644342851) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 10994736874783114616866) (lf 119310502125705) (lf 1892455) (lf 3539285))))) (node (node (node (node (node (lf 141841429446674) (lf 3490135) (lf 141841429446674) (lf 141841429446674)) (lf 129204227498147) (lf 128106595131529) (lf 13208337187768711561254)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 417811) (lf 8781650092566125297862) (lf 7449927727)) (node (node (lf 2214830101) (lf 128657222615126) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 972895731106496662) (lf 141304358887647)) (node (lf 15235113123) (lf 13624713411) (lf 139103053766813) (lf 3309863))) (node (node (node (lf 1417373) (lf 3539297) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 129206375243971) (lf 1908841)) (node (node (lf 86871620378770) (lf 119858042454056) (lf 86871620378770) (lf 86871620378770)) (lf 99517816152213) (lf 6107619411) (lf 1144045712696787118)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 1117012018962432152) (lf 3227907)) (node (lf 56627600613411) (lf 954875284611965122) (lf 8523604047) (lf 3522869))) (node (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 663629) (lf 128108541313192)) (node (node (lf 119307280490633) (lf 138550545711156) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280857) (lf 51132995624981) (lf 2039929)) (node (lf 10671579287) (lf 1040447) (lf 121510733439131) (lf 3244301)) (node (lf 1384489) (lf 12027736550504854511682) (lf 1144036915530088654) (lf 3440961))) (node (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 5302214727) (lf 130857655943338)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 990909030104334484) (lf 2072701)) (node (lf 1335331) (lf 1144019321196232862) (lf 68725718605909) (lf 3211543)) (node (lf 128105521160329) (lf 1646665) (lf 6913024067) (lf 3490121)))) (node (node (node (node (lf 13020446866) (lf 3440987) (lf 13020446866) (lf 13020446866)) (lf 129205167055019) (lf 8560226109437932765320) (lf 128108608643239)) (node (node (lf 954862087519273109) (lf 119856968712216) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170915) (lf 663631) (lf 69826438291535)) (node (node (lf 6241361941) (lf 1785946) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 136903762043093) (lf 140754603065566)) (node (lf 29140078370853) (lf 15235342531) (lf 995415378645057692) (lf 3522857))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 11611234469) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 1253401) (lf 136350717116456) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 6107586579) (lf 909361)) (node (node (lf 4228128799) (lf 138554169589866) (lf 4228128799) (lf 4228128799)) (lf 851282596235411612) (lf 51133398278171) (lf 3350935)) (node (lf 56628003266595) (lf 116561924391109) (lf 52232909938719) (lf 3473719))) (node (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14027432139) (lf 7449960547)) (node (node (lf 7969822190145161576596) (lf 117660227125306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858458776) (lf 1531270608053633044) (lf 25233924200)) (node (lf 14966579351) (lf 4228341791) (lf 122610245001371) (lf 3162383)) (node (lf 10920940892388331929608) (lf 118211393167559) (lf 1144036915261587614) (lf 3547567))) (node (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 401455) (lf 7449862223) (lf 876621)) (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 52232641372183) (lf 17181941980)) (node (lf 2886000675) (lf 175926021685280) (lf 6241820749) (lf 3424537)) (node (lf 8560118005452542083208) (lf 12101532530700077023240) (lf 13060772241828601151522) (lf 3342667)))) (node (node (node (node (lf 145140366901257) (lf 3342685) (lf 145140366901257) (lf 145140366901257)) (lf 1053944578930204834) (lf 1663051) (lf 131407143526599)) (node (node (lf 5838675991) (lf 136349643374616) (lf 5838675991) (lf 5838675991)) (lf 837768498751226002) (lf 14027440332) (lf 131407411994799)) (node (node (lf 12684861595) (lf 138553095848026) (lf 12684861595) (lf 12684861595)) (lf 8389107757) (lf 136903762043033) (lf 141304359002361)) (node (lf 99517413499043) (lf 1613893) (lf 1826911) (lf 3260715))) (node (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 1053962173398221003) (lf 8121032745)) (node (node (lf 1261025489527685128) (lf 109963242962996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163456660) (lf 14295916691) (lf 811091)) (node (node (lf 6375596059) (lf 139654889193596) (lf 6375596059) (lf 6375596059)) (lf 1135011022027194524) (lf 12765570287955625000986) (lf 3514795)) (node (lf 96218610196643) (lf 47834058006599) (lf 69825364418591) (lf 3391803))) (node (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 14832771277) (lf 61030076801067)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 11584834534455804051498) (lf 121510330785941) (lf 141303956054201)) (node (lf 270367) (lf 8523341871) (lf 999920078253801626) (lf 3293455)) (node (lf 101716168335497) (lf 127007486173379) (lf 6241787937) (lf 3162439))) (node (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (lf 11879694508) (lf 14966989007) (lf 1639378441197944876)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 1540282755446259734) (lf 2089087)) (node (lf 11208532131) (lf 4765294659) (lf 8389369885) (lf 3195163)) (node (lf 58827831877675) (lf 110514274869385) (lf 15772442819) (lf 3391829)))) (node (node (node (node (lf 13423149193) (lf 3440993) (lf 13423149193) (lf 13423149193)) (lf 368683) (lf 12175328513094859710530) (lf 1071984270166999206)) (node (node (lf 87421443301523) (lf 102265856147496) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 5839167571) (lf 140203773452463)) (node (node (lf 14832378013) (lf 2031736) (lf 14832378013) (lf 14832378013)) (lf 95509714816837451367415836) (lf 136903761928345) (lf 3162371)) (node (lf 98967590576290) (lf 1459208065542299714) (lf 6376087583) (lf 3391797))) (node (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 5167996997) (lf 128108608430249)) (node (node (lf 119307280507029) (lf 1474612) (lf 119307280507029) (lf 119307280507029)) (lf 170427658059798) (lf 14698569923) (lf 1859795)) (node (lf 10805829787) (lf 4228341791) (lf 122610379350227) (lf 3211529)) (node (lf 95668787273890) (lf 56630687883331) (lf 140202699612367) (lf 3309885))) (node (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 5436465227) (lf 131407411765419)) (node (node (lf 10404224882845128286226) (lf 116561655005256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559987) (lf 121510330671253) (lf 140754200232120)) (node (lf 270361) (lf 105015844126878) (lf 6241869909) (lf 3227925)) (node (lf 128105521160357) (lf 1035941177416278210) (lf 193520355377184) (lf 3375433))) (node (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 16040714443) (lf 7449960527)) (node (node (lf 2214830107) (lf 139652204838996) (lf 2214830107) (lf 2214830107)) (lf 4094124085) (lf 122609976631495) (lf 210015244501054)) (node (lf 11476983971) (lf 5033746499) (lf 121510733455565) (lf 3227941)) (node (lf 96218878664867) (lf 128106595147913) (lf 56631493189671) (lf 3359063))))) (node (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 128107668906121) (lf 13208364209916567142438)) (node (node (lf 810733705035423890) (lf 109961363914776) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840803) (lf 1712209) (lf 8523735119)) (node (node (lf 4093911069) (lf 136353804124246) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 999917878962077846) (lf 141304358887615)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 139103053717709) (lf 3375401))) (node (node (node (lf 1679517) (lf 3309923) (lf 1679517) (lf 1679517)) (lf 368677) (lf 129207314784459) (lf 8121032807)) (node (node (lf 117657945956498) (lf 1376296) (lf 117657945956498) (lf 117657945956498)) (lf 103916265447573) (lf 5839151171) (lf 1144045712428351662)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 1117012018828214424) (lf 3260675)) (node (lf 3154452519) (lf 112163609419970) (lf 8523603999) (lf 3359031))) (node (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 6241755205) (lf 1117020816129196200)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 51132995510293) (lf 25233924200)) (node (lf 12819095707) (lf 8523341871) (lf 121510733373595) (lf 3260685)) (node (lf 26940786663461) (lf 113812943986883) (lf 1004422578034032798) (lf 3473729))) (node (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 6375989323) (lf 129207784521898)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 990910679573102740) (lf 8389369917)) (node (lf 2617548835) (lf 4228358177) (lf 51133398294557) (lf 3227927)) (node (lf 6789194545579406164104) (lf 44535120453701) (lf 6913024035) (lf 3162443)))) (node (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 5436448841) (lf 110621361574202983892762670)) (node (node (lf 6241624093) (lf 126458467762266) (lf 6241624093) (lf 6241624093)) (lf 4094074925) (lf 119311441764505) (lf 140754603065534)) (node (lf 1315075283132653602) (lf 14161633475) (lf 1135028616763703452) (lf 3162411))) (node (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (lf 12684992683) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571348) (lf 14430150867) (lf 7449747505)) (node (node (lf 6375612447) (lf 139653681234026) (lf 6375612447) (lf 6375612447)) (lf 1135011022429913260) (lf 52232909905947) (lf 3416479)) (node (lf 6912532515) (lf 1630279) (lf 69825364451407) (lf 3506487))) (node (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (lf 91277957943850287122169894) (lf 13758980293) (lf 7449960491)) (node (node (lf 7969822186296669536392) (lf 119859250413626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858360472) (lf 12544200348022960848916) (lf 25233924200)) (node (lf 14966841503) (lf 8523341883) (lf 120410684874907) (lf 3211535)) (node (lf 10920940892388331913224) (lf 127007486189767) (lf 6376104017) (lf 3178821))) (node (node (node (lf 10182836931263069331474) (lf 3506557) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 401453) (lf 100949364644900102929465414) (lf 876589)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 1540282755446358086) (lf 17181941948)) (node (lf 3422871587) (lf 175926021586976) (lf 8389369941) (lf 3490073)) (node (lf 8560118009301034123400) (lf 12101532530700077006856) (lf 15772475619) (lf 3440975)))) (node (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 58829979623499) (lf 127008828350631)) (node (node (lf 5838659603) (lf 138548666662936) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 14027440328) (lf 140203773485263)) (node (node (lf 14832345243) (lf 139652607492186) (lf 14832345243) (lf 14832345243)) (lf 8389107741) (lf 136903762026697) (lf 17249059068)) (node (lf 99517413531813) (lf 46734143692867) (lf 6376087639) (lf 3309867))) (node (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 846773498580123812) (lf 1053962173263995074) (lf 7047028777)) (node (node (lf 1261025489527668744) (lf 116560312827956) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228177943) (lf 14698602707) (lf 811059)) (node (lf 4228112407) (lf 1564735) (lf 12765570287955624935450) (lf 3547567)) (node (lf 127004935774371) (lf 56630151028807) (lf 122610245099727) (lf 3440955))) (node (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 14832738501) (lf 13355938164155175485482)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051482) (lf 121510599237829) (lf 136904835801273)) (node (lf 2214830105) (lf 8523341855) (lf 990912328639266970) (lf 3326223)) (node (lf 128105521160359) (lf 127008023044291) (lf 193520355475536) (lf 3211591))) (node (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (lf 11879678120) (lf 16040730831) (lf 1957999)) (node (node (lf 981886983952629915) (lf 128657088397396) (lf 981886983952629915) (lf 981886983952629915)) (lf 846779546229620890) (lf 122610110882003) (lf 69826438225983)) (node (lf 11476967587) (lf 5033730115) (lf 68725718556749) (lf 3244315)) (node (lf 58827831894059) (lf 119311039013063) (lf 15772442787) (lf 3424597)))) (node (node (node (node (lf 368669) (lf 3473761) (lf 368669) (lf 368669)) (lf 3288703013) (lf 120410416455883) (lf 1044962122311188646)) (node (node (lf 118207768879251) (lf 109962437656616) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 6107603027) (lf 1144045712696983758)) (node (node (lf 12684861589) (lf 2064508) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 1117012018962530504) (lf 3187075)) (node (lf 98967590600869) (lf 117111478853827) (lf 6376054863) (lf 3424565))) (node (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 630859) (lf 136904835670185)) (node (node (lf 101715094462601) (lf 126455917625396) (lf 101715094462601) (lf 101715094462601)) (lf 170428463366166) (lf 14698569875) (lf 1859763)) (node (lf 10805829783) (lf 8523341883) (lf 122610379350219) (lf 3227913)) (node (lf 126455112851618) (lf 56630687948871) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5436465223) (lf 129207851638955)) (node (node (lf 10404368998033204142098) (lf 117661166649416) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 990910679573217476) (lf 136904768684216)) (node (lf 10805821596) (lf 139650796044462) (lf 6241869901) (lf 3277077)) (node (lf 128104447385737) (lf 1035945575462789314) (lf 193520221159456) (lf 3408201))) (node (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 14966972615) (lf 7449960495)) (node (node (lf 1946378261) (lf 119861129461846) (lf 1946378261) (lf 1946378261)) (lf 4094124077) (lf 122609976533143) (lf 1720444884026638398)) (node (lf 12013854883) (lf 6644359235) (lf 139103053766869) (lf 3309861)) (node (lf 102816082665643) (lf 128107132035269) (lf 61029808136231) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2460609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x178c30049938bee264a58ac27b05312c4e33b870e962301f41594b0f86ce1762586c2cb01060b3a585cae90d852c2632d82f8960f14545314b05868a1c02398c63315f61cc43634b0395f62c06391881895ff144436f4afd8352180a57dc4930bad25a64b48a5693c706a435d860313c6212257cc34514ae2bde15c8af590f21eae42c87aa95e721e4578c859105927564ea84ca95df17bc330497b8b2a1d3e365873990a61c8e39c887314ad1c8600287210e461d3c4bd4aed85fa0b5a575c80510461eba574c007001217e23fac7ff10d22122397c72f0fe92b9e0ae86cb0bb21cc6398885692e325c455f4ae584e20732571c09502ba13c43fe87391032176256cc49d15b12b860ae85d8937726ec3fe4adf949e214a56ec49d158d2b6e13d829a8e6b1cd44024ad980d62afc3f980950e721ff42784acf959e0a6a56bc32306b92b5624e84c895a7124c568c5970bad2b3e527879a959b19ec37c4acb897e03ca564c3af08192b1e04a84f0958b19dc3864ac385f61bca560c2c30db52afe24e84ca957b05745204abb886615623e5c5f90d851cde39b87ca95731a2c3004ab78b421be255ac6250d8d2ace15c81c706d52ac604a8aaf86720aea3d3c2a30de51dae3d388750ed52ab614086ba95570bec1564aa98e2a1bb2553c57f0dd9019e0ab806701652a9600287831547218c3904aa182ba0dc24b0c96100652a7e1d784f2953b02542794a9b844a087c1b84a9984f60aea4d5c15506860dba414c9ab105127d603589f4952f0bf41b64a9584fa0bf414c4a938c7a186a3a0c741004527b618989ec93d727ac3654a91893a257603584ca8e3f1c7c4ae4a8f877213ba546c86f13a6132a545c3130dd12a26035829a93e312dc4f84a8783ea07e429a853101ae036c542c41b082e256237fc33f0dfd1f9e43087e686630e1422783aa865f0cc4012832e950712c42a94a8190ca1ce4439894e94ff01540524a7d8376187a1d2c457074929ee22b83aa94f3238c31b88a694ef242c28688fc92cb16144b24a75879e186a397c72f10361762539c8550d9129c643c8a0d0d8d1f8e42287e294df165c2ec4a6d875e188a535c1a1057129a61a78a2a94cf1fe439ac6c90e6a2172532c3450df5298e16286dc94c30b1436d4a5f8bde186a52ec9c510c9296e17d86ee94b3168452bc3450df929562d08a2b14a726c42774a5190b220024b8c97109dd293e43a87fc949b124c3fb8a4b8e62175a524c3290ddd291e2f18627148b0ee43004a1786461d5e2bf86f288c3118450b472d80661cb43ab46af8e020dbc35785dc94870c2416b4a418926177251fc82910ea1f7251ec4a51477165c29a4a398d7e198a51bc0f10ab1287650e84d0946b1fd4434881a94671ae42664a3187060f72346c68d0df128be19186f2945b03c417c478d8e6e1e323c4c8590f11250e37489430f3d28ae2d086fc94531704513c69b0e1928961e8861a94471be4510c9c51031287e12f803a943b1fdc2ef87318e6220724b4c96910e5286e2b085d894331e743e14a1788c61be23cec8690f391dbe411876e938f24ec34089c6942b282c3644a1387a2141a508c7a7141f21d43e04a0d8e62215a3b9c8610ee5282e42b88590f89282631f89c8940f1bf423686fa940b0a2c1794a038066037c3a7877590c61dd2500c271039d27fe217855693fb1a1c37c49fb8e7221cc37e49f986460bca4fbc6ad06d527d624e84cc8f170c0c37447338e661e2a4f9c6bb0f3621d442349f18b6e10b42ac49ed93da1b2a4f7c6cd13db1ba44f5c85513d321a443349e78a1a1b7a4f2c50d0db9278e397882a93c3166c37e49df8b2a140a4eec5bb0a11276e19186ee8f4b1cdc3d249d593aa1fd24ecc73910e61bea4ebc79d13ab1cbc42a86ca93a71cd43fc49d1853a273e3fc89cd90461e8a4e5c8690fe9272616186de938f1bec42989c590ea21ca4e1c6cf0c02269442949c18b7214224dfc5610dd126f643989bb8e7226e642986ca936f0b543d9c7390f6526d61e889ac8fcb1cd43f249b3877e13bc23686009363200442c88788fb321443ec49af8bc61aea2d4c4a50b520efc27749ad895e142c28249ab8e72214c3664987930e1e724d4c7790f2b20e43ca49a784fa0c2414c49a590ea20a24d1c45700552686091859108a2199a4cfc4510dd92676257850d0a05266e13d887310f21ce4398879b0f821eac14d836d015e0aea4ccc481131d265e34e8995890200ea4c9c20f0cd126460db863b0c3d263e131803a931b082417c47878c06072c41488750f0d262e36082e50aa526260ff82f4930f21a442a49858132025c4a449838572180c4c0c7ad105f2114417497f80aa1b0a4bec35b0b861c4a4bdc341006525e6179814f0aa525de078855292eb025415d497383520ae24b8c9690ff925be397879d053525b62f786c292d7019426549698e721fca4b3c7390ffa13ba4b2c5830055258e38a871092c31d3c3a1c0230e461d0a4afc6790c05257638e800492b717d4217866692b30014011871d10c21d024abc2b910a6255643a87a692a70c943794951885a16f42a8494f869e1bea4a6c3d10a010f1e1e3894b88520e4a4a4c1af0362251e00280330e42218c3a749458e9e00ca4a1c73110d525061c383850cc124fe0c982b0927b020c271493b8c4e1b1a49cc62711e924de48e86271231) (ReplayFast.packedGroup 6 0x23ba635c775128931a63f4841c98cf319c2cd85a111fd319e4858597122d319614082b898c708043324c618b82317e2e1803a98bb11d423f841098b700341c6850498b30ce4181836a98af1244246896098ab2354629c33905ad314604a84f4989f052407a4c4d84ba09840c34c4b8376188a624c20f0cc5311e23d8660988b11fc23d8392988705340544c4188ea125a61fc47f07c530f62b08910987705240794c39869e1bf261bc34f05a930d62e284830b9600d40a686a70c1e1412619c4830d4e30c601a85cc985f17dc2e4c28d0d8517162e480370b8930b625985f50d8530ae1cf840a985305340554c278be2186a611c63512392ec614686c302f60ab243ac66b123521a62b0890c90c721842c884de90c3138c09084de90b30a3c25a86c29097001c147884a90a32cb445e484f8c3a188c1fc8648909b14fc330484b80fa211e15882af046a0662422c4b1085e109c29f83a709bd20e628b88278c721b7a411c33906d5205e2178392901f0a0419c81a90572202e508836a8f7f06a40e68ac7002909461288c2280471efc01140058f7e00123b0c7bf0ec100ce40b80328e53205c394474790721d1a395c8390e551c9e41c87268fd720e43f5472590a21c923bec8510ef91d9e42887668ebb21443ae473f90a21cfa3f4c8630fd11e4643187908eb7218c3ad478f90c21e3a3c0c8610f011d8e43087628eab21643aa480990d22ec2402c86910151ed643487b48ea721d43a947cd90ea20223dcc7cd0f711dc63e6877088df208c23747f19046203a3f7c8231009093e422824e8d77213c35d4799909a1aea3aac84b0d751d4e42386ba8bdb209c2f6446f8fe211ba3a5c7ef08dd093e3cc824e80671d5401947478ea600ca011c74b00451d163a280228e571d1c01140058e560012394c72900091c9e39380048e4b1c94002405b80b2016a5c0c4bf17012cd625f8b34948f19e452346e1858e1b825f4c2c717d127e614589f894fb17cc53e49918be626425f6c22d17d92ea62278ba8953f0afc15d81a10d722a7c3104c258326065c109471d8bca179c002818f0e3a21843bd4c23845609d2610c1230b26307e0148334935f10b42a8484990d221244d74c1d885a198260dc42d0bde1a4c3304c19885a121260bc4b70a0130561c1861e98270d5437d4c11802e034a607c9bd156d1e7e42c879e906b21a441a4c0d82920bca605c20705e11d363a68032962f0ee458b4c098aea0c6e18d86e8980f093412582b886af0d5c2d386fc980b11e433047498046205c3a44c038ac223c2421c843108a207a600c27b012a0af457584f497ff0e243304bfd91ee19ac47d4aa3954600125fdca3905e11f4642887d097f308fc11e82b897ef08341784bf580be0a6a5f9c6b9158d2fc631f86da8dc318fc28e86e097df0134089808a97db05dc0ce4beb82fe05f41784be9802e14740684be78ab617625f2c09511112f8e4d88ac697c3147436f4bdf845a0bc25eec1af0bce180a5edc68b0df12f6610382f497af166c58f4bd5841e0bc25e9c28b05e12dce1498b7297a30f242804bcf8b721c4a5e6c66b11ed2f2e31f8afe979318fc36f4bc788560e4a5e2c4a511e12f0e43c86f8978300cc3a6873a96170964331405b80b62c2a3eac8610fa9283e140834f05ad0d860a5814f13390d7e1b0803506bd1ff60ae8ac706da283c3fe4b898c5a0ee43638adf09e92e0e435881d0aea2e24374482d970620b25dfc271067e0daa5dec98705312eee2c485870055076e0ee81db08252ee62cf85dd08be13ba5dbc02700520cb25dac28117670ce415c4bb190921aea5d7c3e70bad260e2f18982975b20c43004bab895e14342704aad829614221c7c5530aaa0e3c21947f5955a1fd4563474d90c21d325d4c38508652e9e489851711c12e9635d87f509dd2e8e38d870c974309f414c4b6f96de13ba5cfc15d06d92e762d08b2697371c543864b9982ba2c042ec4b9784e21aca5cac5430d852e4e10786668fef21643fb4b91885e19825c7c6910e191db642c876c971b197c2ac4b8584f62e145454b8b8d72132a3f0c8590fc12cde2858b369713041c2ec4b878bc61a2c57e4b8590d61eac15d47b18f9a1ec25c1c85910f21bea5c0c00900a62aea42bc93b0d02215a5bfc65f05f12df602c80f296f712dc3614b7986260a6a5bbc6c710af215c42c8b7590f229925b9c05305e52dc6277860116df20bc4014b6d94e21bf25b5c38d16d30a5436147c796ba1f1a5b3c1b70c39219e434886715152d961a28a989003216440084ee8e731ce43674b63875e13ba5b0c27110f62d7e3598b5d908a210a5adc28b0d852d661dc8b5795f62ca42774b55851e1b0a5a9c85910ae1b2a4e6c4af0a011fe63fc89cd0535299e53384c896a31a041dc8b4f94a61be2260c007001613025a6c6b705712d2e15d898505711d463a880329693296c1b64b47903a21644008ac6968b124c5a1c15d0bbd2d062528597158d2cfe566841c967b28842ec4b3b869e0a0437e8b3995ea0aea410c82310412cde257894c966b00240788aba96671b04217855905de256a598c6bf0cc1292e2498a4b10012cbe1718666965b0c243744b2b89621b0a594ca4f10312c9e34086f8964b0c4c590487390e621d441e4b238d4e1982590ca5d0dd12c7e53886f8963b17643748b1b93d2206a58cc679162f)) (q (ReplayFast.packedGroup 6 0xaec59682d7026215cc6634cff8a5209f42d08d1100c223bc4f48cff111101862d285a704fa0c24688886b10ca1e7c3d989c505360b5c16a86fb00c2280a688c5a50b4e09f41848b2d0ae626dc3a189450d121bec43c88770f3e1ed466382d6936f09f44db4d0f807e12a42784d0d89161772685c4a9008e13c2663c27d196a0a6c39580410ef2037a32ac9210dee0d3c663429f84fa21ac432879f0eaa1ecc16b82d502e619540fd801f031a037c032829e936f32d410e89b70f35331e2b78b2d10ca271437e85a50b4e1bec184827d0f660b5412382d710d61e7c3fb852912d61d1c4a2877901be01b414f84cb02d2341a61bc06d053d25ae251896a969311ac2774b398ce61d02559c5b314a61a32230c5a508c127663a68c3712891bde55986f7118e231444d8d0d11860cfc4ec86fd1a1621fa4ecc5950b4222e4376855b1672220c0ae8b490f82276437782fb06da1f2441085df198e14446428ceb8d0222fa59cc4b70dda25942c2858305a2145467585030cee0a044a7808f167102de03480b69a1b231419f889b0d96217c685c7370dde0bec64c4c378e8230dc5514d098b42338a37bc6f7123d341e25084a3154534163a689450ea21c943a08ccf186d340e0be82109a031c94098877701bd33fe25b8bbf8a2a277e3d4887705761bf404789de8def2efc55986f7124133f617e8cec99f712744854cf78ff22afa67ac51307a21412677c24712c1331636588551396331266ec37b101133163a68751128a1d046678c370e4a30e6251806513a930de250839909911e5650687b68def14a437b8c371872169c2d285a1067e1e5437d827d05fa33b413e8cc50f3625543d982bb18ee011c16b4cc584fa0c1c14d806518ee33143d44c778576301c63b809a998b1ed416b8a0305a930e629487951871118623085d68f2b21e43cf8cb5060e09f443f873710ee1ed419f82fd19c20dac16b82d517420a6c134816900ca037c3bb87790e4a1e5467781fa986f09f429488ad067e0bf461b86cb0df61bf442a85a70b4a1e743da830705360b5c16a806514051d9e03284cc8def33743b38cc519ea1bdc37782fb19ee2e8267accdd198a33d267cc511190933d637782fb17421c8c3cd4cc5998a30e42d386ef05f61bdc67a8cf78f3a1f0c64c4cf58dde0bec0c6818b04fa14a4183829b00ca09c433d868906d61f0c3da82d705aa26a606f89a903f5332e33d891a8ecf253c67a85a10b4e0cfc43c879f060e21dc3da87ab04fa14a437782fb05360b5c032806b01be1ddc3b38cca99eb337466286f899e714746424cf18a22104a677c4a10bd21d5266ecce50b2a168445186ed12ca16142c1827d05a2337433b86f705fa33ac4408ced80d62e7c50cca19053533ae25b85150a061404050809f01e6156423c8389086633a60068ce78bee08143314cdd99ca1bb44b282170b4e14a419f8cdd0df5339619f86fd186f21fc39b88770f6a21e43cf82fd067e14a45d08ce1186e3372671c49d09e1338617e815506d930de182827d043630da66fc0951101337643c879f060e21dc3da827d067e0bf416b82d517420a6c020816901be1ddc3bec77d031d0c1e13e830719b701b414d4cd9853603fc16b47918eea1e440fd82d90082037a64bc01107dd2efe5598bbf123d325643f873710ee1ed443c879f04fa0cfc17e8c94977f2efc55388fc977f09f42948aa71142325c2d385a5067e0bf466c8bbf0df61f143e1879f0f6a0a6c16b82d5008203fc501c2471405336617e827d10f221dc43f879f0f6a1cdc14d82d706d62e7c1b6804101fa09a466bc0710eba1d425dfc6ef05f62efa64bc27d0a520cfc17e8c970df9324e0208c9299ab11ec5d44cd38bce251a668c7b910fd333e2b8856d0e8532d613e8cb4999b0bf464c46538eaa2014329853093a301ac4e8895c972f124c5cb448f8ada123a665c09b057533262ca808f13392ace4908ab31136231445d859b067e1bf443f873704e2296c4114cc7892622d2559c921114e24342cd8ab2998b21e443f879f0f561cdc19f82fd06d62e840e38c649987143436c4cc18b36243265fc271104532f62f484ab8956202265dc2fd053532e62af848f891e175a65bcb37136a2894241814d0b9532d61828cb3831a0a62658cbbb0dd92d862498b60995f124c47349b9893a21e443e87f714a226e43aa496792ce214a656c8210bad32ae37686ef133e3292511c68114462bea654c39d00de1d843e94ca78c3e06841a78c64994b048c2c647698e4e1da25a8c49d16a1328e4d886f8994301ac2ae84ca993f1cdc43f4c9d98720d3c0d48af518c9326e0d48c64993309c41b54c9790f221dc43f879f0f6a1cdc64ac29b05ae2e7c1b680fd008204a4649c0df00e21d743bb4c91869e0aea647c5e30d16202443b86f8991b12041ed4ab384fa30e443c887f0f3e1eac39b833f05fa2acc5d0426b84d61aca645c35306a22582644c879190f0a043aa4c858c721b62641c27b101132064808597121926e641084ef07ce175a407c75313711f56138880e800b0e7400287d287cf0dfc22f84cb099201941f384410fa931fe140880898fb31ac06e4c7b8e4a1dda63cc12b008e03f406e47d5873a1f3c3ea871f0bce0f0a63bc7670ea131d64cf839308ae1bb2639c55b0dd931c623283c3000a1f6a637c8bb0b2e22e2636c8f10b2e) (q (ReplayFast.packedGroup 6 0xdbc083836a888711042218ad4821f043c1b68109020a2afa087c10f02162afa6b8c5130a052b0e561836a86d32174410885b16ba1acc1b485de8b6716cc6b84dd580ca0a6a6e9c20d0cc537461a282b89b9f05745a9c36d16a61f126e6c0d3019e02840af4dcb8a2a372616386dc9b8f0ee458c4acf893a01ac5678ac69b8b16ac52b4dc381a6033c09f815e96b312745ac4dc194422bea6dfc6910e1d36f630e86231b7718e41ed4db98ea621926dbc693166136d623d85569b67051c1ae4db1936e0db2614cc29019236be0a1815e9b5b0b146d5c083055d28fe51f83ec9b530ef41df89469b4f0ca4195802a93471bbc37683290656268a658c3251961369640487fe9b47127c6504da1893a01ac3fc84cc9b3f0e0c1f14d9d8b3e31426cdc8090f51366615d896f92de1ea26cbc33911b53656179822f05f1364e18187d49b2309c431a86b29b1f0c5c0ab83709b1b0aec6bf83430e99362e35b82989b130c242b289cf8536273c2654d878b821a6c3894d85828a02926c1c5f11b0317cc0064d7f8576092415e495f8bc6257a6bec3a30f1d35ee282847f146135e62d786f89aef127c29a4d758096021a6b9c06b044d261e4c3829a9ae31a1c1da8b4e991715a42b58c8a92cf12744b34d6f8f7221c26b6c3f307060e9a6b5c6f9159a1a04491435186a235a634486fa9acf0e6c1f54d658e7600526b1c3b91ac3180435a84ee9abf19cc6af86710e81357e2ba830d0dd1356e0ae836e834b179c0d286029ab3137c683c38519ff113c1d34c93992622f2663c5531a4a139264ac33f173d324e0308920986f1cfc3a249b78e6e20923d0c3b119c91e5e0ad810d0bb11e3e257850b09bd0d3601f809a853f143c2704247896215fc27040fb869a2512030c27d0f1e1b94184829f00c222842b78b2d10d621943fb87b3138a0d3c3d082d705aa1bf45158a070df604d41238595114625143ba88a5096e035445085530ab211442c980fb12d6037a030c29f0f1e0c24030827d069e1e843cb86fd14561654451899d011e0aec5c289550ba21f041b647978986325214fc78f0612018413e89b7069e1e84649856f165a21943d989c505ae1bf450386fb026a09f443287b305aa091c16b886b0f3e00cc3a389450f2e1de414f84a31a0e037c0c58c3699271e8467f88f0936f1e3c184827d098635642cd85a7069e356c66389b710d621943cf87b30536324c16b4d5b8b36356c4db4d5d895e12c46334d5b90e21cdc6894d5989860d3c3d08c950df9339625384ee950f2cb458d85d694071584596478f80c209f43c8833f05fa1e3c4508a870b2a166c2d285a1114a228c25b8cfd11021454281808f13be0aec3ce87b50f620c1c501887f0df52a1e17e833f04fa1bf443c88770f6a201416a81f319ca229424f855d0eaa14c454385e1082a199c4554ba1819e034408c815e8f1f01843c888af05a21e3c2ca859b0b42229445184b10afe14344ce855309c205140298d25010203ca3c7c4c30f220cfc37e887910ee21fc3cf87371a723564452827d05fa0cfc3da82d701b6035c16a8af917420a6c121816d04361e3a6acc4c30a5232526abc5150dbd35561d78d53893a13ba6a6c0111a99354631c8a248f2309f419f82fd04e20dac3e287c30f821e7c3da89c505362e8465a82d70dfa1bec50380ff031604d42cd86890cf61e444a248278a3a209a6a7c1a118c9353664b83ed072e0f124a6c5111299352e2cd8a5696c71d542f08b630c3d1e3e03887590f1e1c7c65e81fa9a9330ec2ab4d4795f623aa6a2cbab1a4a2a0a694cd290aa1350e3ae80709a8315c40368abe9a7f12442eb4d3d82560aea41bc78f03f519d63a488370ce9018638c80609a5f158c6974d3b90fe1cdc69cc33f1a6f0bf45cf4d3589262bec08485dc9a6717dc3614d3183e60b52697c0d70a6929b60d08a6c9a5b052402e4d2b9a4a155a694c1490aad349e2ee84430bb13496089804d010d348e08984e49a431ed43e14d1f81aa2b0c16b4a0384fa0a6c16b82d500ca04d45014d1d999e251268dc44b0e85346639b836e9a2f0d3c67ec27d19f90c2e16a81f30cc50876185821d05a932461408c909a2b0cfc689406180c222f24abc62f0352255c3644d1386062e7a688c9450ce21d0a677c56f0f150186030892098072bec47646f78ade300a030c0610dee0d3c3d0890c99b312bc27149d7823a034a3d0c5610b362cb452e86fc80c30184490477d8262011c06f46558276167c4a2422793ae0a6a030c6550a521bdc1a78061114212c413e8309198e089c37e887910ee1e7c4f487b517422cb416a821b02d215cc3be8744844f331c13e83090b4e1694113886b10ca1e7c3d989c505360b5c16a86fb0082280a113c5a1114616942d38595198e09f41848b2d0ab615cc2e782270d9622b42868bab1986137c4e6805f0c4a0e541d783f30536227c3d087e307d5089e13e885510a61e743da89c517420b5437d822719dd01866638060936f26dc663c27d06123362030c52904fa0c24663886b10ca1e7c3d989c505360b5c37e80410b4e037c3bb875d00c201c2663c529136f09f41848b2d0ae626dc68886fd10f221dc3cf87b517420b5c16a87410316331c3c7802d0cd607ea67fc27d061233fc66ccc0910d621943cf87b319b133fe294827d061233fc37e887910ee1e7c3d589e90f6a) (ReplayFast.packedGroup 6 0x5346964f2b88f20e242184f298c761872793c69d0e253c060a28f009e3f053c78f4f2581d20bda791c2070cc53c861e685009e3f051c2a947818606383a3bdc7810ef53c7633588c0906f217c39b885312aa21543da89e906060a043c5867318ca0b5c16a844b020619ac3a0823d02da20da6f2c0170a4504d629c8531026a379278dc1f3046d3c6624e82811bb13c5e0a5805c83c3078400c4f15812a220a789c09d00193c4652e8a569e1f10bc1ed4f0d850222ca785c45108653c2645983031ca53c1e0a5835c9e0b15642a8811701e53c0e01285929e03014c0794ee98e223ba43864eff91063b0c4594e579cae22fa238c471089a125277ec3310ab2154408b84570b253bee0a98be89df30574397895c9c5701ac715416182be058408c8017019d3bde08f83349deb12745d286bb077e0ef43d88b4a9de7096c3314ef18b821a5c3864eef84c61a8a059c27b012a01ac0ae89750ed602ca4b7c96f12e93bb6207841108a60eaa775c66110e93ba60a589989d47098401d43e78d6a0f9a6ebc62b1bad018614b8060959f12bc75146a184f62b3a34fc1130055163e34f80390d41162e2c580270b1d384e35b8e1280c31bd403048298c5a20a26c4c27d1b1131c61be8c70988f120c6234ab98bc62ae262dc6bd18b53b9e3148dc6989717cc6254b938bee2e4a681c2591a05201e23c88069c8305dc7204d8580a63612772c66b124529d653a803a9dc71a44331494392862c52357c09502ba16843578d0894e329c455b4ee185221b0a76fc4af0d853ac611f8eb09dbb168456649fd8b4a27f276dc303197d3b661a2899b14ad1a362d2868c9daf020c16082b09dab2eac025899c9da7146c768c2c70dbd3b3e1a28e5c9d9b05fc0de4ddf9bbe20ca765ce19197d3b260bb81988f771eec18e4ec78a321382762c0830565270625b89c09d870ce46894d9d8e9a0efc6ce4ec18c7e104a41dc27b05791a3e41d868e9d7f002c1ed4ebd80be0bec1574ebb84f625d275cc009010d3ade111822906e13ad622584450bbd3ace0ba819884d309a43a6480787120f72357c345100e294439b881d10f21aba758c6890d653abe084836c8ad315ac2b48742826f1bf409b84f09d5b12745334579862e15e437445778aee0e6c2644e4f84da393a59cc71f16713aae04780ca9d5325243024ea7867e2f8c37e4ea586c605f417c4c13897a1b0a5a4c689182511b62368b4892ef12fc4bb4a0180222802751c6c1097602241594ea1868a25d274fc42f0aa13a761408aae946735cc0358a329d370e341ee4e998d5a2b0a523c6f305f62b6a414c829148d3a5e07882f69d2b01dc2924e939c320db2748c5cb0a053a3e0ae8b3c9d1b0e1c1d54e8b81e2155a744c27109261acc4208e8795e22bf2742c82115f53a0e1c383a69d032fac0de497f80ae25fa1aac3550d121c0273fc2830346374273ec2e70de539ee4a083a69cf30344069804b015539de04184e097ff0f8c1c68bfe97a70c8c5e94cff928233fa73ac8db170e2352411c3390502208c69082d49ce70a2c1568321863e0c84015483b8e5a20ea235c5a10df213bc23583c29ad30d6434c8712847f08fc6b44e718c762722186c6e90ce20c343a04d61934a293c6b04e6f85860b1400c4e6d8fe221f2734c4af1cd139ae25f85bb01da154a734c50d09bd399e1458daa98fb0c9437741338a7614c4099810318f939960dc861c9cc72cdc4da814d014939864f586e90ba22d4a120c6fb140e04bc12089449c27384c14187249b6b12c46da8a829cbf01b472d8a35157d1fae20e87eb0ef1397613d82b89c6f12442b68e369cb7056c2b885d89cb3047c0434e578cf2230272acc9b05720aec0d480951121394e44d88bf0faa22ca64dc903193623321d2c401074939460f586d703cd393e137896099cb0dd46724e4d8246045c17a4e4b8b561be2724c519010d391e22784309c8b08cc13a4e43822a03ca720c22d042138fe08b80f4977b09ec5de86c89c7b17bc34886229c770abc15982c3033138e62f786229c6f16842eb446989e611a42784e35812a02ca6e9c5ef0d2a374a719c3b91c6312942cb84ee9c5b12947164e2f8d161bea716c5ab09e138ae0ae80b29c53088c0e74e278b561bf2712c4a50b2e13c2711c56f15a938862a88e1f8906198270ec6970b7a1c4a097c12d025e1bf270dc25504e938664f487c2847b092411e4e1782de059c14c423d847a0daa70acaeb09e5384e14284a3101125661cb8958953f1eac5288a9e9c230c8c1594e0f8aca1ba2706c5e10d85382e24f85650995382624986b299670c3c6594aa587762a940d94e07861e0a6410fc21f06d538160dc86209c070c440ad8b529c031c543774dff8bc2187266cc50f19b137f62b78a8a986f30dc009486790ce1f0a6fdc26306c537e6106835905f1071e3cf87ab0e6e0a6415c81c71be937de2d58af89beb0c4c1b54df384f60d0c04c82ba99b70c4466d4a9786722a5a6f8c67b0df504fe09f80aa9bdf18ec36f4ded8bc61e62686c31300d615bc6f54a918b3e34323fcc06b0ff22a426f5c29b0f3e21ac5454de992aa20626f3c1bd0c45379602080dc95bf2b7c2794de38afe378625884e48f771cac3dd4ddf8f620af26c4c49f1b11377604c84f09bb7255415e4d8980d636226ecc75310a5375e33c85e313c5338619e8ce0820f)))) (q (q (ReplayFast.packedGroup 6 0x417c1af506580b6418e72186f2a0c30454379505f8e121bb2822c04d20894176384835ea0a30ffc22983aca097009c01483329fef0fcc1c183a89a933fdc6a49055007641448258d4905c33f9c1709004a0b70c4c45e50598da62ec2825cff71a924154825803aa0af13ec1ed5055829e051c54150538e2e1b72825d04b20a317dc826504b806a3524258800b000e3f9c0799045004e410c1d3502f8412061a814c3591c5f0d6c01d4d499a923fdc00583370c4a0cc41d48b9307e640a40a7803b06b2412c717814f00760d643128337205d412e2ca86250c7240aa814cb93066e18942aa80ef0076098c1ac8c4b205238be31f8b8792422bce4538919123638bc5798b869a93002c003904b0d7a0eac19880271a921542827c6fd0df61a0480d504d84c63bca825cff700160eac1989049004e00ec131866120960d7a814c6252051412e00380f30aaa1c243768ff4a093053c0a38554a08f324c4685045822603ca821c40109c1290e13e8a429dcf22fc45c88c11dce22d2820c62302fe1b0a7fbcff7207f00e401b835ca07b033c0688119011540ee46988bf1a6e224281cc8f70bc623d281bc8cd093a232a81ac40107e61402819c56f11e540c62de8554a05f1654815502d9236240448c88e307722ae2815c92116da2472814c921123a1b2442989c50df61a2e48d868b1231409e37e88790fee283436388f90ade1322807c933126a403c47e50258d8e247280cc875203115a61618568a033406447550239202246477388e2a0430b0c156501f926a1684484501d8b42240280dc5a112053fde7fb9012a03324d4484892d124e2e7477350178cd6224a80ac91b0bc62462809c039006e0d8a808c90b1c4623f2807c56f14cd40362d08906a01717cc36150099fea401e38c86eca00b1bcc7fa5003855a0acc16080889fef16f47fb9003083e3e1a801c55520030b843794b2b801619041d485f316553ffe48488eb124e20a44964ffd9e3a23127fbcff71ffa16f4258855108fa1c327fec3311ff72e4c7fa4ff98f52215436388951d76241a7fbc5bd00161c1c7fb855109620eac1d4845307e612127fbc42d1feb21d448f4ff3864e00aa7f8c28b1a493fbe4a482b89fdb109c3304f2586423c927f5c14500a602aa74fc29305f10d2e25e8e9e81f70d2c07d4fe98a0a140c23f8e9a9c230a2c7084fe7896236d45d48556844f139402f82269fcb33fc3304fe3840a199a7f0c6910e253f7e35f82b09fbb12ec05185089fb73e2c2878e769fb3143c7ea808309c2115c5dd8da71faf065c15a4c3782b6057461b4fd5810633627e9c55b1d313f4632486209f5b0f447d64fcf84be06f27e6c33108193f2e6308b369e43142c7904fc989c621840434fc78c7a3da2121c03b07a6090a7b4c69b1ed13f161eb800c9f870c4c1b64fc18fb21d127dfc3d70c4531161c98c4508691cbe39784ca9c53120c0a7898e82af087c71440b782ae02da7dec4bb097200327ddc6950d2600ea7dcc42f1e653ede1ec803a9a271c6c3884a158c6a28541a94a078606344c50387c29f6b04840444fb383de07b411882749f631a5c3894faf8cd6239a7d6c63d0c413eae7c4890888e711cc1ed4fa98d361a7401d4fa7803a0342121cc6109721422088c0c90222057a120c1670486086c1204fa5851e0a340064fa3893a2e926b3c4431acd2b7e24e8adf0d8d3e8603f82ae961f16842b789eb0dd21b2c429885d138a20845878a2a9f3f159429c4f9d893e15744ea477b8ef6154a68dc4b115061dee2a880e9084e00aa120c1b30ef6063a084c3130f8a21ac43c8df506da2a2c11182410212346a7cdc7ab0eaa17945a54f99897a3e5e25f800c9af32984531851d0c89323628689cc98170c946054c8b8dde1bb42c38da6940f27a44df45b190fa2084520456983260ab21a9c2711ab50d4630e8c8d0c3d0c3642a885313d227141a88569061a1a1c6bc430d86a619cc645874d061915a642989c506a221544f486730dfa281c2d8874d128a15a41864f5786723d5a105c20b0075353e19c8d4e9f2b07cc19c828105a93e4e360819506520aca7c8c69d0e1d37662f18dd89f1f0bdc0a380f49f1b00e41b14f8b895e24027c4c66b12093e1e3798f85864e3e0e192802a9f03241433d8a649eff1af43314f7d8dde0c945dd4f7b855a2c341594f798d7a1a6c389847f0c453dde1dc8ba4843f089410f4f7581ea00ac0a383251ee7080c1784f718e1e1c4412e8f6f890600ea7b6c0771d8d18be453862f123138fe17b82f1028e38fa7b5c49d101d128625084a312913da61e786209ecf16042be802a9ecb1b0425984b50562064c0064f638106046c08e8dab0d8213826ecc27d1bb224ea7b0c5bd1ebf16fc01d4f5d8b2a1c427adc4ff18853d661a282ba9eaf20dc3644f559632260415d4f53897602927a8c2351e9f048c1994f4d8c721034204851d00313d2e3658339106d3d2628085090a2602927a3c327064a0b840158965084e15527a2c47d1e8712dc2ac89c10aa23d0608b8f009e7f3cf428184af0976022279ec04b01493cee1ac82f104ba1c4a606c14f18193ce635f861f184e3cde13081bc9e6b15f42ab4f338cce198412e82109e5f198479786649e630ce45a5475b8eb61d92797c5f704b60842796c5831b4e1bba5cec82f10f62e72318c1a90c621812696c6bf0d7a) (ReplayFast.packedGroup 6 0x2474880c91f21ff3d5c46850fd8c7a306c2f790f71a0e0e9c84d86611e6a1a540a4803aa15f3fd40cd86490c860fcc87b90af21f743ec7f050af8c8617bc823884b215d43ee2f78c1b1b7e16fc3828e3d0cc6096401d50f98bde306c28085bb00763eec33186230402340a87bc5ef183629ec1d583310052199c694820b1e6543d634e81b90c4543ce0cb82ac90970a3480547958f2a3f9c42584e0a1e311f45d450ef845e0aca306c6c705021832876c30905b143ae28290e980960032873c5f70416198a7f1c5f71fc5439607180ed21c733a401550e18aa2212c2ab469f8aa61a7c0268ce89e1b09ec7864f6f920a3dbc51550df9fce091c425c149208904fe069884b027e033a86ec5510f2a0cc2862c33f11a1426e68383a708ae1542838c33f11b13dbe19f88d4970f15fc53d47958aa220dc01b8ba88c1b1e5416c43a580b603ca1b2c21504ca1834361419b86ca43147b7819b21460d948628f6f097a426c1c38385074a066c22b83ad0c7e18e43129071066e2e1a862d0dd0336115c1d283650ab60cdc6b683ab074e12c42bf8f6707fe18e410390df218a1afc2fb90e10a7e151c64682f705f6247c4908b21209d438633282632116120c51bca370019437e1ac835b2195436e86d8c8ca1bb066c22b90a30755433e12d8255046d41c625e90cd20e10e961b283a51ede066c85190ce9edf0e1c1c284bd0cce41344a082ed0ab2053c7b750cf833641441d28383070a12f41b2909b1fea259419290cf21b3259419290bea19f0d6401d85bd090a1c1c3775097a12e2402866c3592121431e1038666a0e341c42ac43a58336431c866845721b20e943128d6d074e18f42bf8ff5219e0cdc8128853138a413c49050cf9ece433c1318c630a7e273286dc5b70075426e0a7909aa1b3066c1b290c70afe12c43218ff50bde435e36190d58526434e148800ca1a31afc2fb90a8a19f0d8c0a5814f0a0d43360cd90c706ca15fc22b8d6d074e0ffc1ad83591fea432e01d8c198b7a1a5c60c50c981e2003260bc5b9182d0b8614582e0a18f29ec0cd50c5a09a081c3318667085a1a9a861c2ed0ab143060a5803aa17f1c6437749a38e32268a63ecc7d12c942f617482dd046d42ee29f866109061a9a1d2c4d7074942e655b88cc9e133c2446250b7855a0ad414780889e5f12f4797509d8d8630bc84e4f2f801210bc79750b595f62372859c8fd118e3be444c50ad829e16dc50f803b04c6188a84ec28f001942563fb8a0d212941f60908123056541ae131870c80c3018464988cb206e299a6a4c18700190d966a4819b06ca14fc844814f06b90d961af819b1a9241ac83e839f09ba101420083650962189484e863f0c7242b4131870706ba3c1c36e8141028e032c1648559185e1964857c859001942b67b3857f0b0212c42ad833719ce1c3436990ad0296051c006805d10961afc13c866303e642bc858c8d9118a428617e90a0a15f3c244688309165a35bc16a50ad82be0d74069904d2112003405486bf0a8e017284ec57f0962156c19b871b0e1a098c1ae8f070282051c06585590cb2427442c90ab985e003284ed09d11b224c4462889705fa373a84ed09d110a235c45983131b9d427618186e9213a27a47fc88c2a153017400650a78f162342835c45720d60eb21b2c19b08ae35b425b83650b72429a1b2cd49033642a40a7853f21120d92854c4b70336115c6b690a7a14e100428050a7896e115c1d68d070b02135c852506b8962341c83583a6a14b141c78085589a93066c6a490a38afe3fd2850c8d9124e1f54457509f8bc2188c80a509d8d8e21544f486e91b9e225a84dc037028e2ea42ac4d498336115c1988a7b1d1a002425e8d491fea15641af84bd0016002438486ef2133369c5b4509791e63ab448e50958d8e23e456a8906a11f0a047b5507d94f612f4198906b80123cbe2ac8d49822e051c07942e186420aca0cdd06b20aa066c8478f2f210a0b846a4907d21270e7c006507d9a0e38a483e50918b7a00ea797d08f20d64154258819b05c2352401c826306b23cbc83e8d0708020fcc7b684e11e7a26b42e6508f83360b846a4834b211b25dc006506ba0d6066a845c6390d4d41f633086650d7a0bb42ab4f2f84c625040064a0b8d9e282c64c49af897e26bc01d4cff828e003425f85528337066c6a482e11e5e415467f8364a0873a0c7994cff9a920b847979055033612c44a8803a906f12c42a885531a0e4114821419b9a920b8479790550962098c844894119fe109c006840109c24114541835f00fa095412d83370c4a1c24376907d033618fc48e86c711a220dc48f4f2f86624124844803b1f32154462384831d1a00a4797508984c6318c797508792ee41ec2a85085807611ec745c4bf1d15420e03b84e096230a3c58850818a12140428a8d849ceb234c73a889c80c3235c49980611185326e64d88a2a0ff235c461827d05ad41f603e807b065e08dc0155067a06e2334563888495db09f4576505d9926236a170d06705c2417283dc38500194176833905509623fd47f386ed208a091c2008d0720ba154283cc07d001941de1f9907587060f6a839c2c1055d379e31d8de6a0e30bac361506f8352257a833d06720d70cc46a48f990aae03c4175906b001941b63d58a98a0d70e1c36150698b7a3e642a85067866235247cc85511fea)) (q (ReplayFast.packedGroup 6 0x3fdc1988a7b228e452c35e85510aae373c02d8c3aa2970cc401480272096452c8aa515f8f562aba8aec8db12521f5445848af9e1a236449388af20e206a43408af7129d456e25890e11fce2ea401b9044a2b3248c3ea88aa9647447c7108b22a2af236c4948d93116145565be9145056612fc870514783b2066c8ab91470c72341c1d383a9004e115c2588b7d21c21b0c270860922a9455e0ec8715154e29ec3765147833607648a391530962341c1d3909b004e115c79a85bf0b7a438461d803b09c2016c34c91558da21c3a8a9c91f03b218fc8a8c8d11232453e6c988a6a29b05ec423514783b20e5453d83ab07520cc47fb84010c7e305c8a6914711e6247c886886b0fee2b54480514d91e615bc48f5147a096009c5be8029228e1af487082b302f638ea8a3c0290d8612fc8a3914b833205dc3338ff486cb0d9448451498ade249a8a3c0272096451615982ad058a02225bec6c10aae34a45be4f119e221e2a540ca810f15450e0d48bb4a2830c0c18988b2a27f1ba446c8909112e2ac61408ab09bb7376c3f9513d88fe0f7289dc93311b63d5c49a51399e02154a89bc0530019277625b89dca26b23642b788caa01f33ec8075133867e234a806d00d126544c60a2850899f733ec47e50b9929e42e2836d06d10f144be2878d850a1138862168e20a25b082c6a44e1f885a387a895c5a1119935263318ea31a9144a62a985570b7a2ea239ac735151d449e19c8aeca24b261c1f582b9007e0edc1d98948a247006c16681e6a1fb240c5638890a1e3235c456c8ad0faa2492122c71321e21552111c2230d6507ee16c82d7048a07ea87cc71d1b1543de071802aa0ef0ee43184c9b919a0ce464d506785022e9262ac8f511de2a3c46e4a718d8231347cc497591ae22b46c9892486cb15bc47741d994e22e1c376871906ca00d453881d90d7a12c41988c550cce390425f800d02fa07cc5c383ab0752101437982fb1fee12dc0cd86250b7e43ec2aa8643176e391406a81e70582419c46b8907112a0a0419c82d312ea1eac3db50678c1a234262aca71170e076425883650936401c37982fb066218942df855501aa2474363885511a20a0462a502784e2229a62ac7b510120b643288c5486cb076425883ab0052009c19884bf0d7a29c45c383650cc2199c8908f3286cb29c40ec84b106622e1c25f83ab004e03cc2aa85950c4a0d9453881d909620cc45c384bf0756009c07985550b2a0ea420284010de61bb47fb84b7093616f4382815f176e1a7c48e902701120a9c73c50278c4a1b1c42a8853149e2404278808f0196419c7fcd01518fd1a7e01d8c4b001907665388b870dda1c645388b8703b234a41988d070802091c02f80371752109c37982fb1b4e18942df869f0cb222f43618279130e247278ac0971b51261e4c386c89d4f17dc87447fd893a3a9a0ecc1d914e22e1c0cd8625204e1904200840507e61ff437983a3048e1bb441b82fb1b4e017c822811f0e320cb46da85b90e0a08cc11790e71e1a3c5446b88c3001a3db419c829b0f3a3fe278ac00d1eda00ec13286cf03422154429879d12aa0a6c15e8f1511711ff65c383ab0662009c2a8855721c23c042ca8dcf01aa16f42dc803b0d32199437981f305f6057c065907711ae241c47c8895093a0ce43fe50778d8e214c52788550f6a419c140833905a5409e0ec8a71170e066c60d90f721fa192441b840107e643e487d85cc9657127448043a5859e211a0ecca71170e43740ec86410802437c1d58331004e0e942ab43659242431481542158d4222520ecc1d914e22e1c80341d994e22e1c86e819b0b7a16e45d4855721c20d9437982470dda045420085250e0a2df401d83a70c922cac36181b900522edc10a82c104ca07647ef4365a0ee0eac1d4803b004e00a431e869d16fa09dc625836494e3066c1ca8ff514e21af425884bf14f60eac198802700521984333911f1e66448401b90270d4e16fc68950278cee12dc258849b0c4a1a44807912311ae24c4806834f204d448e3638853138a29ca890c0f30416120c2aa511f8cc209743334a73929e2342538c62514e21654539891d215f42bc363510590ee295a857c853138a3dc652b89209b9f29ec1d58331004e00a42ab8d291e0230ec003850518661734108c66500720842539cff5215e43f432083f314e216fc1ff8c1903363dc448e8dcf0d7e29cc7b3910b007529ce3128ff5215e43f4320840114e20fcc1ff8c1903363dc448e83a30b7e13848828a729b9f3fd485790fd0c82066c53883f307fe30647b885bf1b9e3d9c29f803b22371a646314dcf8c4a3fd485790fd0c8210041f983ff183229c42df819b1ee20e8c6e784e114e7017c88d802b14e6066c3ce803b0d3209cc100826503a608dc78682fb223b0a6c45e511b80f6446601d91158d324446873800c9b9f44142ad84dd1b9e3d9a882c4e100fa0214015803b0d3233a27b8c5bf066200ec34c86650e363dc2538cff5215e43f4882891d0c823bf41d183f30802189488a855b09ba3d9c4e68a711f4a373a538c91d2222242449389350d0229c288bc191030d44562a8842d09c220dc34f9113806a1a9a888c6c710aa443e4f4910c9b9f065c15982b105f60b04364885513d21ba446c88970672373a886c85111a1442e34c91098402198a883c0ed001944160cd8d12a207) (q (ReplayFast.packedGroup 6 0x44ec1cf85950ab625044ad8677040e351e49090b910fa20846a38f119e22234289dc2150a82066c85750bfa23e3fd2857d16303b142561178264a01f232444f914311c9268e4d185b90c4a24742ca90ae9d0b097412c86229c3f2bec5108d6a934708544d1855b072a189484b4989864a26224d1c9a3214608524d1d165070e002c10a853f08ae0e54312894112b6387c88f8677225a00ec2df8e85201e3ccc012822f217e164a030c9a300c1403e2df85950ab6081c4b2900f0df2425443c4e85a2ca085429f8387223e387c01d85bf128219dc4ad85950ab618941cf8f670afe081c89d8a57163e21f474288e8a2cb08540cd81d908ae0eac2a08f6722c745848048d94a2c30a4410182f8a2bb146c73b51578de6155c69486c305ca390a896c5b70b7600ea86dc5bb21b5421e24186a4a057431480e902a842b08541c284bd001244b484385571a52418a8aac33911a144b68438215070e0e1425e85571ee73dcc3794f838de60e847c14dcf9b9e239a843c215070a0e1c1228ff4a10b43d43245031812a20ea7b9c2e50d85388619082f09b9f23dc4918905177b12745474b7f83fe2ef411b4245897a34a4710911f0075085612281d916fe3dcc10a8dcf206108567b98b7f042a09140ec819b0c4a165466a8e8b0aae34a407482e505ce421419286ed0e2a1b0c006900b0302163c84385b70076099413382770c7e248434586f910f62d74359849311c5421e192802b0c4a421c1d4863f1b41421e1d19086a05b24044908b9d2059421e490868b0df221e4578902ca10b2dfc7fa4f7396fe09140ec819b210a421c81882911ee542168aa829105e230460c286c296ff09140ec8c1116fe25dc2a885530ef6262c0778235085a00342fb912c96ff066c0ec908522a6066c0ec9085048a2dfc8174c1183b2066c5ea8c1121193d7e17786669823066c0ec8bd522ae454a26dc66705de1b0a10ac215048a07640cd84db210a45748b08f5f089e30428b0cb7f22a545760cd81d9042a136c8429153042a066c0ec84db210a455e2a6900905e542165c9854d17bd2dfe35f854d16fd2f561488bd498233d7c2a68bdf20120be4103820d0056047c0068c1121094026149800c9ebf155c6a4c2e70ccd2f7e1488bde9823053402e4a338b7e0a4c0788df92109136e10a824503b2066c4bb85510aa61dec216820709b6434c17844db840e03bc4bb898b046a35242fb800c87e706d41324215a0120764122912901d203bc8ab8291000e304426d819b072a18943208401080a0fcc60b8f5f0b2a16f401d820905e20bec7fa83250056057c1d1808b1fd622f40658a3311f208544834a338d9221544e588f31466223a7afc2911ebe40c28abc1d9048a421c8aaccd522a73a2c00650318aa2154c22780e9005530460ec819b1822306c6e990310522083c87dc03b211703bc17c5031982207642f78245205f00347fdc2930d85304612281d918223f9c0788f7900193fde23f84830c453de62f98ee09ebf080c1788dcf864a3fd2608c24503b2136c1d583a906623fdc014863d1d1634a42a8819f201216f46e786bf1821373e00685f3205e184434f4c11a1a61b0a122c1d9096212fc1988dcf096209141d4863f17d618946088da195e62482608c24515523fd25f5c639075109160ec84b1066212fc6e78f79048a401a5dec1d304c909161ca84db0d8212fc25b8beb03b23de400686430de60bec25883ab004e022c1d4840106621af40cd86251ebe09140af82f90a961c4c33b8ffb030e06240ee8c11117a2ef46d04ffb8c8618940d081d7182222f47fd8da191f2241c44a827b1b413fee80a86c710b620bc301891897d73de480384b1075600a426d83a90c7a067c7fb8331097e07640cd90fb17d600327bcc4b1066212fc81881d897d71b0435e82451ff62fac7bc902e9ff71b0435e8f5f05f2061c2a586110e252f7e10782f889b707640cd828b2116136c22b84dd1ece0c845ef82e089b7422c25881d9051645547fd840109b61b5c68382b10d863a2c0bd800c9ff7422c25884e103b2066c8a98d071ff52bce1a28af29ff712c4270807d1ff5454e03e808522a53fee0068a2f1ff545560ec908b22aa10046838e8b0c8200342589156a2ab422c25884e103b2455403e800d22af0a2c80551538516454a8aac1d9211612c40cd84e100fa0214145864122a70e8c190802b05e2080c006508b94f6422a8a6c2b3018e0ab2122c0ef0b7e0912845c1d9066228bc74590319ff600327afc2e7041209148188f5ea05f40bc01d4dcf97260032619c661223e1a9a0ecc1d9228e30cc5c386f31b9e2edc1d38e758c7e411a6e7c1d918662e1c37686d10de6369c2278dcf096243841234dcf98662e1c0ec86f30656369c2278b7d06520bec37686d3228e0ea431f8dcf0d8643848a68fde9b9f18e431f915d0c4a1af424d84b72116405480e8a5710f22bc43aa82811ce930ee8628af29867451c0ec8dcf186618ec82386391a0e0e9c013845716fa18ec258914f09b61b5c8058846986300e46184c3383b2373c8a391531a0e0e9c013802908ae12c48a7850d0aa2155c6948c3318761734003821100b5453e25890e109c1452e8a788d0a243455c49a4dcfa28e07641d4863f1b9e411a845c639223e2c8c3308f330cce12fc84580372241373e0ec83a90c7218fc20083ab004e) (ReplayFast.packedGroup 6 0x19840c18b94a1b3009486c5069854230b2828c8eb20d2414240bc4bd102d476e48483650f16233267fc5bf19fd476604f800ca3af148c20551d581023b1a8e9d0e11bc1474625b855307f2014c72151cf88e2125423b8660a39b081c74b51cb9f0a1bba8e4c25902fa070a8e3c3bd1309471628c84dea3870d1c62b51c1885e0032763c4b11d8d46fe11a823303cd46f62138f84a377094413986630cce11f435350b7832e42da8dcc02722f946de79686eca36346c449051b5841e061a8d8d1b1123146ce08c811b055d2f465e88fa4a363215c48e4045808a01c28d7c5191ced46b60cc817b02ee3c928d5c79d162946a61068e96a34f0a4417b51a584b60bca8d1c27d0ea52b2e2a88acb0aa9468602f8abe9ff707fc1784ae995d23fea8cfc9650a7e15048cec325040e431c35f82f6a3370bf41b5519981aa2bb28cbc6b5130a1812628c3b918a1465625884dea3270c7c0cb828b05593ee600585f51f7146460c88205046d463e00983eea31b1e2c46950518f16232278bc29320a23c5c01d4f259e4a109c3334f2585163c94015518b84f61d528c4c5f51721430e8618664a30f12dc078829320a227c417c91858b76460e106803aa30317dc62445db825e176a8bfc29320a1346e7b38d1aa17317d421790b89fe745e46058ff2a2fb369c379517985e60bc40749178902f17d440b517b8b4a169c4a287430aea0c5c3745179840e00aa757c85f0e6e21544f483171d5e1ba23bdc9650ef545de21384589d9308b476451759bc21464692517395fa229a8b8c07d1bc145be37984271b4d45b628c893ca2d71794300493d896224f21fcc50907f2140a86cc4b1010a43628b4c30904fa0b528b3c345126545967b38a82a0d323ac2b788dc8a7b14f48344c7d98fa1bb28b1c293097e1b0a8a6c29105f209948a3c0ef00753a5e1498e96a27710bc1c98661090230ca876cb93041e061c216866304c21a9a86ccf6709c9085614580f1042a25da85cc3c90725429625e85530aa203a4211802aa0a303c44bb8d9505e615647b3812308a2164a815c4b11ece139472484de878f0f1c0064f038d820be2746d04d17ed3686403850886330c643744d4789be13940418524987736547b3453d8852003226dc42900750eae0148f02842b156422883210337281417b825b0425018610a84570756018429e8c3b0afe066c26d8fe11fe9136e1d580610c72085422b8c3b0962341c29e855909b60e9c74186c304f203546b68c8d0afe156c7fa894112b619dc0f98d47203e459c85c887712c727a485344db8756018410a8457187612c431c8e831a0e14f42ac857f09b5018629e821508ae156c1ca862500c215fc5c383ad097a40d484b4061833614f4689806083b312f401d80ef0ab101861d5821512c615fc22b83ad0c7a36840ec83830b0a12f429e83850ab23c0400480f313ba156c1ca862500c1368610a90d912c526060d18cc492c714f410a896303b2115c6b684bd070a156408b8f01001203cc4ee8625205624824b1c2150a7a066c87684b11ece258c2a3907a92c743b425883ab0a7a08547b3855901e245941c38d8087ff407452b43ab8a7a066c89d905112c644ec828853d07fe085422b83ad075612f431f83310ab216140048e8d0c4a36840798037186626026d0c3ff042a115c1d69051227618fc19889651d1a18948638da0a0a30ffc10a8457075a10046b6855b072a18948288c17212d41461ff8331042a115c1d584bd0a7a44ec2c283ad080235b42ad83950c4a41448529096a0a30ffc198821508ae0eac25e853d227615644b290511d1a35b40cd8325218e03bc321858f090a00ec1398b7ea1db085422b90eca277085422b83ff21db0eac25e853d1df9436e1a78d96a197369c8a650198d8215146ca4d6f892623726b4c1a911410ffe29e82150ab6066c258858109ba3d9c2bf913b20321c4438986d307fe451c0048385070e156436180d501e609e401b80350d46256c0f9822f045a0ad448f88bd11a2429c6b790ec87ff14f410a84571ada40640cd857f1ece12c486d83ff073e458c7fa80ef1ad2432a86dcd071d06156426dc4db1fe942be0cb82b0a03344ec29e821508ae35b4646857f0b0212c485781d900120e141c3839f0ab203cc01b8c33203142be10a857f03363fd47b390af040e256a710c2e1051608b471050b9a172436a8b3c6e910ca27143d990b905b2236a89dc2150afe066c320839f03b242bc7fa5117836a445a857cf67215e1afc2fb90c91b2942be85790c6a1b70c0c46d507b8ab245846ca829320f542be2a39162987718e41d649a3845e199a29ec9a3042a150429f84570336189429e85b90b6e16ec85790db0c7e18e4746803b186644ec4c0cc3b130144ee7fa898912c9436e8578215217f115c1d64981925222c449788db20de26048a150af842a15040cd8f67217e0e7c85750bf842a15fc4d1853d0a7e115c6b68e83217e436a29ec9a3042a14f422b913b22ce259438a86ef064a451c004800b070e42625afc8df11462bec249827116be207a8b3d13b0b7e16f410a853f08ae459c74690bf0075459e89d82151ece16fc2de853f0076446c7fa5165a18e3fd289dc9a3042a115c8b289650afe44ec6188387075a18fc31c90bb0c4a36828b2c9a3042a115c61891651d1a0eb431c90bb1fe945967fa82151ece))))) (q (q (q (ReplayFast.packedGroup 6 0x44348af886a842317dc25b8b710a123a6c240821082f33d0428a801b1f7212dc3618179001a3ccc02a8da082f3060c0bc8b9502fe199c23e81e704ae1a9a774c91f240e24823fcc8fd12161fe444c48af950244848a588ae95032a0490e902d00c23ba47fa50af851a2ec43618181237d3ba610d84b1185e0b0c774863f21b242bc90f800ca05b086c90e863f1502189491091d120594886030821b0c7e474416184b121b2487c85590afa2e20a3c03e90af1ecd487e40b823b07c1416682c8710a43b452c48f520f94e624828f0c68b0cf224ba82cc70d207e3bba51fca3f0c012a0648f920f1dd2234449086811dd224848198a809dd312dc10d8ee90c7e263e7a086d10e22347438691e11de2263a774c4b70436191428883f90a022f445b883cd07923ba436186d31a6217dc90e90589a6343a442341bf8c8a12dc10d85110a020f241e68bd107f240d461786c316e234c40df90e90cb2197c1af826504ee08c411982b2a41f247c10d8625229618fc058c2c311c623cc81989010772127424990a710d621bc3fb87e114a2208426583ed09e6177c02f800f011e02c40a980c9111d481e47188f3206640745ac8900a3af28448a1413f81060b1428d813ea3a314347a051b182ea003252ac3b914a93d0625b8f410a05466e03084dea20f00240524f418a02201c5b84d1d8e1a1c447a28eee96e315447a08558962f124c49286790bc6241c58b83b9093a20c45788b710fca208442085a30b3e0fb4359866d044630dc1368d1d0bbd437613e8ccd0e6e1aea59cc03f093a0c0c374886504fa01b43a985e71671150e4b285431fc53c661a591070aa5366619c8cfc8437086c48e4d4f812e01946cc4c7f919622cc7158884957711f4219460d82ba224a203c57f23b9086e10d8625080e126c3638855202a31fc46844299dde1c42203c21b080e4864320860d0aa6154423e8429106e353a306c21b080e48643209207236218942ad857f0b0616143068f4515752ad6715888e88530fe47808053004e3d241e48432880f190c10d8641240e46c43128ab508523c64363885310ba25543b784071a9f234480a8901211e23ca203d0dd106e46546f091af006a101c02f89a90de60aac1538e451a9e079a5c0c679120526a646691e5110910a655a8643240e259419481970afe156c10d91b10c4a10a4306d097202a23444d482810d8e214c4aa885b105e21548aa880906f22cac47a88ef0c1a2e02214c965179e10a49104f19885247443794b8191ea2d2c4774abb87f22aec2898b810149362e63d80de9353405478c460d877e2c62214d1e1179d08ee01b8009085203cc2ac421b8c86481c31289a90d7a1b0425e84b1097e45bc10d88d1001a064c8dc900322fa0bec21385550cce03540f9860c8437189490389a922de126c46886f31e1a1b1c42f873710aa1ed43ce864b0a520bec404915505aa22f46c582d7043608ea8bac041025145be25f84bd12ca150c5ffcfe3001926a65ff92070c4a26a42a9855101aa196436186f304f20bec36488550f6a23448aa82d6a1cb45d48ca49a9a3622ffc34c8697240e18944b289a911a21b1c42a87b505024554872842f12b615640f9920ea1cb00ec84e8659242934c61fc8d31014600ea4d4d20712ca085c32586250a52439437786c705f6215442f879d0f6a1cdc78688d122aa0b5c16a88bd04770a644c38169008203fc094c36b06da08ec09489a8a1cb481c4b286250dd61b2442a885f0f3a1ed439b88d122aa3c6a698d0b900192ffe8d892070c4a2ffc35e87131a3e34c47f6cfed22f934c668f86c710aa1ed419b86bd1e1a2344379866305f634c268fc6bd0a8619825ffd1b1240e43943208bff156b46c49038ab510be1cdc42a87b50f3a3c34468915522de347c2a9516f92ca1c3438986eb066e3c6e45e827d152a0bf48cd818905aa099c78d4bffa43e45bc8db91b112ca160c375819700c2339c9118037092a2ffc40b800d051e0acc156807503ca475a911c1970e264886867835ca43f46dc81a90b907f22f3c6178f07001a014c2a989650dd6065c867516fa2de1542872c4b10afe439290ed04b0865486e240847d0726003290cc037006a1a8a90bc8d31192233441488d4a42b15647f191069e8b12047a2521380a62e042ac84510aa5484625890b90a160fe476f84e310c23e9401d80a100aa021a32ac5e50bce2a8c6d4865509dd305e1e68c16a41f035416d5207a40e247a904d2090e2148361df83bd1e61482e17e8986a38f0efc8e3520984c612dc8f089991e8a00ea798c2811e61481e31290fea40b05040a580d0a4071a8c38952018afa1604258850b15770fe460b8f0107922aea872c551084e2a0c1a590e5106f20dc8ee51ff86ba2f3a8c6c35b001a45fe25f917ea29323d48a4918ca3fb11442ac4307952a32d46708307031633128fdca831bc2051c822430b86061ed41854f1991ee24143638f1911a947e64b28a2ea3e347c44714c3b8a8230ea8fbc009086547d61e68ae91e9147ce48091e5111d47c648c88f3177a24028f7c8dd11be22d424e91a2a3db0024005839116d147862dc814b028e47842ac51eba066429a8f4c91923cf450c45351e582ba38d28f1c2fd04fa089a8f0c3f91b41477e8c0800ca3bb12c42a9904509c909162fa842f04892e3635e80f1171a3a5a5cac5f70cc6) (ReplayFast.packedGroup 6 0x11c41988412816305e405885d1169a31ac0f0880a96a322d469c888683c312dc28885030a021b7c36c8b71079211c41988cf1017e0b246c281e103b6154c4b286eb232208dc006865f00aa2dea5a6c7b9169a246448088f3203a2d444714b4d82f22d3473a87b918d6321c46988cd206e221434085a117c62c12643d0db17c2413c47a8903203621e424e8a5121f92f864808681129e21e43d58ab1111d2d3663581791a3a42dc82347b998d624822e8cc6b02f2321c2e88d57058e0b1482347a3867e253c6688aec8ba331ac490868b0ba2234c47a8903129e12741408877202a20222e8c17918d6321c5f08c6b0a523c342e88b4d0a5231ac6b385d19e1a242c47e892911b624bc67d8d97118e178c17e8ef523461aec2cf85a30fe61f043dc810f152e0b5c2e887a2990f386464384b71911321e63590152272321c4669037110a23542d08be31db9321e635901522721a2c4a7887910fe1eac39b915f05f6466c6438c951115466e4778ab11111457e0588e190de544e648588db113233ec1408d9b15612d3646988cd206e2d3282cc6f3022a0cb270ccc6b02f2386482c82c51aae2344490868b202a253c43c88f317c2240c643c49d190d2f861628be11521416670c855b18d605e482c88d112421a2c86d9121929e21fc39b887d1042223c0ae83530bbe124c45388e30a22272282cc55b1242234434590591202253c43c8a51093a1684563888ea0b323bc44488f70b423a3c76e4e1998d605e468e9047058e355c49088d11acf1a2c80a8f0d129e21e43aa8b2b965623ca3fcc7f9118d347659c8c6b81621c548db80b102f21c5436c8c6b0db62e6c38883371a3a1a5c554855b0b06125437782fb1c320b1c6b34e199e1a148470c87e5119641644594e199e1a1f9470c9059016a220a82cc96f111d1f963f288b89c3323bc45b88891b4334dc5088eba9a3b02c438a905897cb2f944774d158f16386468a4c6b8e1a34743888ef10d3236825dcc6290c56227a4b7c06b12dd2d3646a85a1191d2b2631587a983522d3457e40b5893a057404a8ab10f521ebc4e5876f0fde2b5405a84f3072a003c56447a399ee0dac0328c6a86770bf413e849d02ba01ac67e8a8919ee0cf419d879b0f461e7452788210f862ee41b8894504de333a635c0df04da31aa889c075055d39d628e8e74a16f147476850b198ae177a850d03f0e253e6e5088ab09ceb0b1436f4d99875e121c2044affa3ae0d4a058c0b1123d086e46c88c51b3223ea058c21b01620b0c8a848af90e21cdc76140b1843605e436f8919115e145428e88e30c5202c48a548afa066429c438873711a23b0c447421b91e6086c4578919058e452a457c8af02f22bfc7a0851511e6086e46888bd0436223a457c91902f223cc73a86b7117a34344478be1115e18a44714e7591e63c342b7910d10d62cac3aa4da1896e144401d8147029636842ac4c89a05a154c2888d850a052b666448a56947f01340898088931f1454768421b84fa34320dfc909203e2b6444b4179843605e40df84b1154e15fc368919a8fcb23344778cfd111506fe3f28179043606fc5cd87150e22098c19b86770c4a39d431f898f1e1a0d7478381411552156c4b286ef117a246451f82c711a223cc6a7ccfd111d28fe17d8217038a238c47989010772124c6a78cf700be2a040078a3f07da1c748d587de9ceb086c0bc81bf0e2a1bbc17d8d6791a2246468bc7d5114d327690a86bd0ccd2e7636b840a95031b7406485208fcb05e410d81bf069f1c547968aa8837f06fc10d834f0fca18fc405cf410a2a2ce23f2c1bf208d0d3e10d87e50c7e246446888e3124223cc480834f10151f960df87e515012ce646888bd124223cc68b888e9503324c46941bf843606fc31f8a81152224620dfc1bf12312a464718921203a23cc5a889009503086c161863f02f240b47a085830b0a259428a8da7216d202e24e8a5487f345dc8be41bf843605e432281bf0fca12dc1fc851116e214041c484790866009c2c19138837f06fc3f2c8d10b67229c490901d193905e60bc891889d7202c72e4179843605e425884eb0a1a267464685b3131e40d479083c909be138c90090e91ece17dc88592108b67086c5408e75043605e48e884eb84362a04275863f2162086c6b384eb923e086c0bc85b30c8a0714540862511a2238c45e8901077209f4249915509d61f9452286b51672429c548855b0da22a0c41b81470e212ce643588651f36167c6b04a918962429c2ad919a89d74554468827d0cee1a0c3898b390ab6429c5c28a8710d613ac7cd47e589261894415883115e227a43f288211082429c604867307d60fb435984490ab61d0c61b826d106e2a4409389449673415441b45b395023c34468862511c624844808b95069e2e742d986b5148905e6540821b02f22ce44c7863f1e12452c774d0a111b1263e25b898f04352ce659c891f0436359e31f914a9673247c5408625115f23cc46888e3117a240481990a7093a0ee413e886b0fee1f845288755157e359c27985e5167105e610d88af0c7e05e410d902d1dd116ce53988790b663e6a816c4b70aa61544403908082f33fd40bc88ae972b1a044904211806e444a0bcc21b0c7e156c54083ab1dd212dc7a086d70a2a05e410888070a12023c5ca88d911f624d444b88c520e233f25cacf0d11a2)) (q (ReplayFast.packedGroup 6 0x44845c68a05186230341b1512181e20a2c19082a7084e017462185589fbf127435e8fdf1ce6017c2138abf0ab21fcc2ca89c5149e295c89051ad9d92066411a8e96a2772b1c48f8921240e2462876c32323f247340064f978d8a078452e828b1f2e43b436281e114ba3e5c0c9819523593e5e36281e11f2e297285dc42706412c8e25e842f164644ec88f90bb1df93e5e14586c3164a3e5a8ebc19723f146362df918ca3ab151c17a4e098c5238228e1c27f00092b0e2ad8ac2a37f26dc2ef51ab9b2a084a8cac31118ad46461a0826d06dd45ae2498e4f0d65173e66785cf0445457e1de916a831b1cec3a08015031a073a8adcae1110543e62df835b0e212a2613d8a889ad300d40b046b182ba1774358837106de0c3c188834923852f0e6b48ece94bb22f452e88f31242246480e8b951786240424e90f9123134667278d18a29705542ee510b868a413a87cc7ab14a213bc1df83bd218b09ec1a28b4a94bb297436281e121871c5463e4a5d917a430c48f892111e615bc48c8901172a2a2c52e8ab6a1871b140f08fed1fe942e601d905186b63ee27f6cc1320523ee46fcc03b1b27364c14980f11bf13ee60778bdf1e2b00d42df8e1923193b4628e8e358c7e3b4270cc42f03b1364e34c820d1c3217d4684c42f0cd1304e2de8e1d085a1a5c5f8c9931f32430a5f0c293181a365477b805c977b1be433b9180964b17d46094a55806a03bc2a9855908a230841d5859305ee048478b8a550866002c1094a55885e083c00649ab91de23ec47e8b2514b11e4e04c8f148ed707ec7f6425383e207b412981c28b670574558876b1c6907ee29f911b12c9078648e891911a207ec35a80b103c21e4c4808921218a295447189ab0b651e4e05885950b7a16fc3c9834f016216fc2de859517c22402221c5e70bca0c0c2b786e910d621bc3fb8a511042388c55f8bbd19c6175c01f844300092f86479891f17c208e401d47938bc6178445c88b7118200ec11c8be1118a1c543c94be18bce1ad4181856f0dd221ac43787f714a2208455f8ce309de1ee401f8da883f702c42ca81e103f623d448188d3093a2f8456c892897c323d446980b10b2a240c45f8287069e249a0fdc1fb11a12f0643c8a511a112a4657a8a5683f72a440f088f303f616ca548c1e1016223cc0fd8a911357436c5f0892083f707ec38a89aa958f0b0c5f849aba36e22f23eac289111d1efe4c2895e85132b1c5758ab083f702c42ca81fa850f15bc24e878b10d621bc3fb8a510eaa20847118abf19ca0a241438e5b0bb21c7c0ae875900dd07ee0fd891e86cb1efc4d58bc083f707ec3ea836511be476c677cb1b15f51f5624e82810ea62e9443283b920a107ee0fd914a8827364c45141fb83f622e48ed8a0910e2147439b8ec3111507ee24e82810ea6219467741e183f6249485c85e31256178446b827d11f2241c24e84130b2a0a5c29481e105fa16f42df8f610d3208e4873910b1f72003401e83390faa456c3e0879b1c0e43e28adc955149e37cc72e84ef035e36a2872d18b10f1434604a888683f7104c85c81fb12310cee5758eba83f707ec35a859506764394466433b83f60a5c649833b21b62a4219dc297167107ee2df85bd0bc617842ca88f303f61c548ad833b21a223528adc90521a31e4c01d433b86760bf438a87d5114e1b8486888e286771c5401d85e30bc21e4c19d88928f271a64826870e83f723cc2ca88d10bce17942f186b70a52456c8ed82fd10d62194438879f0f561ecc39b8b151cea2a5c19c821f02b61e4c0fd515b923e1ad414b856f221a2a1c43587f714a20f9c27751398ce6315a85cd0b91231320e64187fea2432b1c44c50b9a1722342872c8db0d0209ec1a28b0510f21eac86fca511be60ae415d84ef036206bc78a50db8a3a005c31f8c5d0b9a05340a18be8a173104c479859521722402868cc7316b1433617e8d16a17309f419c8ef49bab19e447b47939baa1c920fdc7770f261df40fd50b780da15c426550ad80da132a32ac6b50ca91e5625887949eeb001c7ba496f84f625ba80dc57f20353d0e1eb8f42a0df18ac8374f398bea3ce279ac2c11e693e7e24f8f9ea1331a442f78dbf14521c342e1904d00751efe54787be98a71ae46294111a08a04423cac79509bd41fe7c290989e2f03c478b4c9d92b632727bacf7501f1415e8d788bc95670efc55950418afe43920cdc28b0335406e86f8c6a9fb717cc8204fd9841e3dfa72fc5711cbd06b62f381ac878f3e641e34e21805238827b6c4dd22b53d0e2f890ac9e731af48684f35895e3f62797c00b1e712b462ae8ad09e4316e47a14e7584f62aba5e8c6c117a1391e2c091d49c331a648ef4db98bf64782519ca3312ed359e25e90b89a733cbc1a54d1d829e43322b4c28d0ad133c625a8f6c99a312bc7904c9589d23f6a644c4b11e69321e16890da98d715fc8ca4a718d7a29c25f1c47f20ad2d4e1c28e46969b1d0c3a08945035a1c7a499c27d0ade36e4596480b88920e7219ec33d02aa2d4a3dcc5a30ba305542ec41ad8d0a06b43014413816224720f0c92511f2241c4618933201a127413e82fd067e295c43c887710fa29443aa87b5104234242f285e720fe396c3be8d0b18f502c64688c6b02f202c45a681e10f72436c816855b1e82145448c81790d0244820f0c4b70a22140c36f8b711cde) (q (ReplayFast.packedGroup 6 0x18e47f986c1097a003478186a503fe29c4178832517a6067a781c61d037605f487d498b816235244bb849713161b0425e83db0752003484586a51e06153c0f1508b8c461a7c0be908aa26719ec49050c3816244cc86180b10c7646a44b290190d863fb486a83cb2292187c0dc81d89fdb160c7c28965040e3fb28d4c0b10c7625dc7f9849b097a00344c881b7075e18745a7c67723491fe63fc827b118e2d3c45c47f98ff22d3c45c89d1111546964808b4f1241461647788fd169f16845a7512d8dbe0fec0f74ff38d8615442a9912d21a935264c586c11fe6109c3798d490aa9262e361898b0de5430e05890c3226717bc6c18b350b0625da861c0b10c76430c2ad896520321b0c13c829105260a2c0068b33226645264b283890a8e186c4c486a4a26702c431d81d90372187433b8ab7917a23cc4808921203a26e455b50c38c7625dc86184bd0aa2154c896c38901de433e30f8ea30c35430e1ed8991001942f623e84790c353a062c18f851d0141fe30e84810c3d41de2118458a05b34cc74b90d2945b0a4c5164fdf868a09ec0d4868115ed3ee648088e3123241dc4534f5b8516281417880e901e23b248a24f0383fe3c0c2a9496f921625bc46341ff92ee08240ff90a5001925be4b788989e1709ec6f5434f830a03bc8bf8bdf0019061601a80371c3102c61a781850b7202c48618f0b069e06142dc80b121863d6c7cbc03b1b263fd27adc03712fa0d6c7dc92189e17304c7fa4eeda292249a728c4b705161b0c5b0800d01e23e5c2dd8f5b007601741538d33a34a0bda5b0c2911a65123e25b85010a0646a41e68e5087fb12dc2808503100e46120c2c185091e0ff45b088db1b2e24a44588aff11312d8624783fd030a02c42ca8a5710f221fc3d587371dda2d82208c411081e114c24a4b61a26622a41a9889087fb24845b0834f0a2a123c0c280b10b2a411c16286df14ae21fc39b88790f5612dc1fe8eeda3ce23421fed1331152234c1388c9106de023c0a9850507fa03425b0c48f030a0d3c322904714e70b146ab47a3823e1bca247c185069e123c2888a090dc72ce42d8c63f131d123e490848f0a520d3c0c280b10b2a16c438b8515058e298c3718ff50c4a192c3d14a2194422462247c1850162165424789210b6324645ca888f11c629cc0ae85b0891f06140588595069e12dc28a82c71aae123c4908d6b0d1621e45788b61075e14140478d6b10f21eac64888d08ceb2a6445b448f8dca248448c88f30c9618943408a5710f621f45ae882111c6124c2478e5b044619d23d1c92112323c344688a5710f221dc43f879f0f562bc43da8737117a0cfc34082fd0f460b5454b8e75162a2f740ad8047043e04a25dccbb9115218dc4724b2384260bd20c2c18516463fd2728cd85157315647858552830b2c8c1a784b715d206144908af3069e144448c8515157216545104bdb8c1a32bc2ee4a219236223c471815d0926288255cc34f0a22145425b8ae9205a160c2c2896507223e1404483af15712dfe3068caf0bbd0e46345891911c60d14314839095731454288801b21021424052803502960bd48b08e2117da09440e18e508d631544242858309310616591834f096e061455c85950b76029428283af15e624843458d6b10f221f443f8af110421cdc5b089c90d16405448c88bd111e1ac43004b61a02a18943008918957312dc28191a91b0a02942ac8553006e3c2a416c40f070e3bb22c7ca791236238c4538b6115990e4648c891b105a2ae20c2cb2315e63f7c591834f058e355c31f8dc90b1e12dc5bf86bf030a0e441c3838d0a0244b462081e312ca150437581ff05ed078e37984591f09061635f89210b1e12dc2fc817b030a2f6c2db85bb00763a6c282808f20fe078c4b285410dd6433c6ca41e38aae2fbc074815f01a6078c80083f2a0ff16546b588790f56153417c88bd066e2a625edc4b70a02140c8cf83dd01421bac01c836305e12dfe1a782c71aae18fc25b86c3052200345bf85bb225a0b1c8ab858512ca1504045815f131209cc85e81df01a52dfe25b8291001a1404281919f07120f4c050803b0b06259483f855904e60bac5bf4a218bba28845ed52018f563d628fccafb11c9455e8ab91e18de6108c7c251a9896e14042818389230b36142ac4b23869e12dc591828b185e1b0c59290ed001a461c0788f9713e216ec01d8dfb041a3a5c19084270cc92c8e479834f230a1b942b78b230bea17dc006892123522e346108976a35303c44f885950b7640bc01d82fb2351475e11a819ea33f12dc28088070aa140be5908a56964746141a784b716463b84817425784ae07ba817c4b7205d2c8e3728b22a30b0d3c48f919f18fa1afc8eb80f1235a27c417b91851719475e2fb85f50019475628891cd8c7e1b628d6c6eb1f0a109c745519f896e1b0c89dc29105260034122919f166544861a28af69fdb47548634af795ee1bea612cc251d9129764908b95156d0d3e480834f0d8a078452e8fed1fea0c8c70050bb800e16144b2819522893fb61a78ff5069e2bcc36281e11fbe2972579c9191242229c3158af29fbf0c8c14591d720413e5e07886bd171a42ec2ac4971893a25c204ec075013a01721a7cf9714ba1b140f0834f1fd93e5e36281e114ba0a2c7cb86bd0bea17dc8768717001a23cc078913b1af2247c8d6856f1fbe) (ReplayFast.packedGroup 6 0x1844058819f0b1e00ec0cf80b10d363e64006854717363bf2308c0b1033e163c00384bf01e225dc01d85590d3610b420f8b9b0c21163e1ac8f268a871a6c5cd854287ab409c1b541bf8d360f5430d419f8162067c0df85f10be617bc2c780ef029e27fa05fc6bd07a2144441685050dbe02fc00c458f964202c431c81bf0c7617bc0cf85951242267c2c74b21816206fc2f985f10d7e1af40cf8595164211fc006803b0b9a03c427f84fb1a66017436f82fb00be0a9c4908a5710f222f4599c79f15b52c8605881bf0bde17cc2f886bf033e2c8401c800d01e20d8c6a44b219642287c599862096432c8401d8621001a09645164b21a10e0974516800c93ff00d400682931a910f1e59086f8875b11fc241861a837f067c0588c1b22c606fc005829120162dec2a58b5f006a053c5ef86a51e0636ec84541bfa2c60f1c05881bf22c6306c0cf8b5b0d8609e41d680350b7603bc0a7800d13fe1a945ab8de7071234a42ad921b124127fe7f689fe96af06fc0cf8c1b075a16ec0589163001a1b0c13c8b5b0b2a09841d783cb071234a42ad921b121633ec5ab88ec875b02c40cf9163001a00ec2e68fc51e863a145f0898905ea25941d68f8497c3458c2a09156875b108c2ab41bf9836067c05881bf0d8212f425b854b075a2d7c01a814f05f22f7c0be86a51b792d7e01d820905f2252c131863907b6312a1d6cf99037f02c47bc80b116b6306c0cf81bf1fea374c01d80ef075a003421789ab8cc201843078816837f306c0cf80b11fea06fc2e690cf1296461c7e241bf9fea2d6c0cf80ef029e0eb4006842f1a52308433082f30cee02c438b86d90db610bc694855b0b7616544d581bf075e0f2c29082c714f22d7c24e91a4837f02c40df8f2e875b05340a78be0837f16ec2ca842f102e34a41ca855b08ae26ac1d690db1bb606fc4624ddb9bb63a0682d86e89bb721ac43287f7138a1be48084d49a3560be260fc25904ba187260dc19f016200e47fb847f0906186c31d8c1b1d9a1b0a60dc039006e1b047cc854b1d49150e2a18ff4972322f459ac9011d76223a538c90b118e3aec44c499f999624824c5cb91001911ce078847312ed0e3e610838f12df009c60f46118756164c10981231d2d150e2168693132511de2aa82910b0625947c2834f84060bda0cfc34f202602c40cf86bd0bde11dc6a480f108e747f459a419f8a863fd405884730c7218ec4b782910016001c2a1820f131612dc87d80ef05ee3f643088187046a3c940cf498b852202c44cf90c288e70d3c4b782910a8602c44a5899f08e63fd23fccc99116111ce058894b01de0a4419b820f05ee199c17d820f0e2e02c436c84b709360a44005842706423f6433b898b075e0f6c30c851d030e06248c284730ade1fe24c5c61f132206844c586fb10f21eac52ad2070571267e5ad8a5492df150c7fa8f99069e25bc07882ed12b600324b7c543069e15642a98451085e164c82681211e2e00324a5d0cf143e266430e454381623fcc1a783370162458c4a5800b0522402c5bd8543166629c431d8639003a0f6c34f862301de052c0a0817d05ee23cc17d832706463e1404585830aaa267c36880cb123646a44b74a71869e02c44a582912016150c599861d143e03bc5384b3384c61a92538c0b1069e252c1488b7b066e06840db817d05ee0bec19191491317231c90888b08a873d1c2a186f29297458c1e3916312961b0c1758559131600341c48a7104c6097c311498b966600324a5c00d097a1b0c175855916660e2413046b1814e058c0a846a18aa2154c07790cf071200322a3c3d5129511de6c180b088e7407c48488970d4223121e3c4bd00190d3e05883c7096e11dc239917f1dfa360c1a78c1b0a8d0d3e05883c7096e11cc8bf8d831dfa11dc1a785479dc20eac0068fc5072611442c98e4d1d0a084a239c0b1078e11dc25b85831f0a11cc1ec85010a1214445b98d830d6111ce2c184730bde3d6a239c9650b0612dc7f68b7b166a0a4486a84731f8a41ec2a3826088ef12dc4bb85531b0611ce36182911f8a42021e3c0b1078e1afc2f885f3001a03c48bf89771b2a25921e3c98b007200dc05884730c720f3c53a8477242a376c8bf83c70016264453d8f4c878f3e6477e83c69bb748542ad80b1131600e401b84730c7229d433b907f034242f41e7858512ca3a040af901913221b0c2ac8feb04f20a4c5f483c7072a448447e890b11322b5404a8ddaa43723cc480901d117a26e41ff5215931602c401c803708e618e453a869320fe068490a8a2f1fe948564909149917a09ec8a4521184e213aa8a4d01d15f111ce4c580b108e6306c7fa86b1816200e401b858312ca0eb480c86c305220a4c86a921b07aa136c35844739316477c23980b1131645247fa51df807200dc25e84db0aa111ce4c583a923be11cc23c81e2a40f09ec45e51df931625dc0589149001a264448d8921235319ec80e858ea29325dc349834b23bd262e4c591491fe926ae4d588b6a29302c41a7c34f2267374c01d42618c3e186c13086a4a187430c8c050fb87b61a7c861c6950075262e058898b1fe717bc6a485831eb72cd46c14d49816225dc6c14ab787963cba4c5c98b1fda259480c86c304f2160c8618f851eb6156c48d9133156d151e4b290191fda0e4c2a3898914e31a946f3498ba18602c44bb8d491316)))) (q (q (ReplayFast.packedGroup 6 0x433a3cad0a30f293aee31988e28f2b01cc3ca81d9096215446838d471fea2da625885511a0e154c6f1840720b2013401b80290866002c2f88b689d2b47ec3894795a1461e526edc69d0372187475d86208f2b3d8403981d90b7a376c2f883db0f2a1a7431081a1037224744688a790d9e214c4aa8bb49beb32fc44f4ddb8f2a16fc2de81d90962376c8678dbd070643846f18ff48f2b428c2de85bf007616f42df8c1b03b201cc6fa85f100c21e540068e951bc137d67fa81d900e6406c84284b117c60e0c1c490e11bc507660ec85ef0d22364c7b08c1d1c5e3f826efc07d1fe5151e2f88547007507660ec80611bea428c0398ddf0b1e0764258855312ee03bc304c6091746386634d803a8c13434c361860920021c4a6facddf0b1e01cc25885f10a8e00ec87c80ef16ae154a6efc1d900c216fc2de803b00e616fc2de8c1b09620d647c88b571bea00340788ddf1d2a137a6fac07306b23e445ab81d90c9231042f890f50712078c38d4b578afe1c6a0ecc4b116ae37d42c7909b1a0e07626facb570b7a16fc66a8b2120ea433c2f8901122a52f862a889770a7906fe2f881be96af2d5c2c784b11fea15fc2a9855112ee03bc01d853da17a17cc29e4b5796ae2f846354b5780e616f42df871b16ad2f8603985251fea15fc2de85bf164212c42728077188200342f88dbd03c5103e48e873111c501ce0398fdb081e16e459b440f9fb6145c03986390db21c54258840f17c217bc348896d0c3618741e583cf02fe0034027885900aa138c27083f5109a3f8419b8a1f0282032c6fa901e90730ce4442440f9fb6145c0398639107212c47bc8e1920f6163c84080370d360f3c7b48a75184e06f435f908d001a38d40ea80f10152103c26e805ca10312c423990930962137c2be800d092a0f2c204507b9c3212c40398f791fb6145c31c86d90b7a16fc384803b0c220a4c0788c3b1fce137a7edc07309623f6c2dc899d191a0f641eb907b1e021a444b68fe100aa00341b090e69e032dc42198ab9004e3c0283dc0730b7232341eb83d909623de470c847300193f6e03984b117c217bc3488e191fb616f42df907b007641d474286629fb71a442f78fe11e2a34e41ed8e3d0c363f6c12f8de6a0f72f8470c8073096225b434885ef0b7a16fc4268c1b09ca438402791c09c3301cc258896d16c2364c149848f001a3d8470c4ddb8b7a16fc6ed41d98be206fc0ec50118afa3a0c03090ce9fef056c1b64ff385160b8418f822d05ed3e6e0ae888e9e8f0e246134f158d36428275dc5f107b52f865f08eba9e1717c43614eeb95f6238a774c0ef0d61367e6cf8410853312c414c423786263c2a039c073046e1c545bcc4b11fea0a666c98b61053200ec247c4b10b7a1a5c2168c1d0ab217d48644299806e3c52039c29900e605e428d86df058e08dc38a893d1dd10a6603982370e2a12c42948eeb0a1a26748e88d85091e154c8b2855b042e247c32591510e164434432887116f20a643d9873711a23bfc19c83131f8645a4521815b02d245d2775c2370e2a37d448f4ea38012002c14a8c2c84af00ec751825680e708dc38a85bd0b7e1c14039891f0a363bac71a91509dd73fd428d8845096200ec77590e718c617d40068f6721053d0e03b84e2927b146c162893d00c21b7a039c2370e2a16542dc84c30a5237d446c889712120ce40ae8ab1203e0a242d987af052e12a441085d91a4e1e5c2bd80730ec31d8440a4df591a2223c19789008e17145c504432f9f363b0a11bc2371fee3aea11bcf431b923aec2588aa71fe63d1c38587110e1a0cdc34c835d028e15642a99165203e19742ad832f1bea099c11b8189221a0a66786886b10e21e7c39b82991dfd37d66fa910f0f8537d66fa8efe8e173aec2de85bf20223d0c6e4870aa03f236444b88c51b422422385cebb0e1616fc1ae8ff3188640fc12d90e7096241344ad86650d7e00342a6901980ba017c7704b799e1a21ac438879f0e6e2de477f4f479fe63d0c75d8ac7158205e42de85bf07c23d1c808cf970e1d3d0e75d8f431fef364c87c8ff71c3a00ea7fbcd9321f23f64848870c9fb31a5c8144f439e862a9c774cf0922a23ba27a1cff31d763d0c7ec4ff3998616e4904870c9fb31c443878e1d0b7e3e5e34c803a9e8712c475d8c2f1f2e145c36c81790b7e1c2c1ae825b1e86137c270894120f13e5e81f83e11d7612c432286d91e8e1c3469c869921360d7478391fb213a051c26c8f389e8f12c461785bf0e160d7412d8f431e8e3d6e68386649e8f205c8b8800c9e8714fc3324dc98a363722792c2c323253c0e15d8a111f853bf61ae870b028e15648f68ab89dc3223c46885b312010a6618982989d772a9c7fa4ea58a2e47326efc4b122523782318c63107721ad454e4631877206a404a8ddf0c6139961d690bd0ab11a5634a8e649bb70f6c8674dbda17a0e248674dbb897a10bc7824c218d2a19a208bc5590aa2045c11d45438162067c2a185bf06b643e4591cfe117c10e3e077835b0b7e00d401b918d1a9212f41458553071e0eac5914c1b801600ec1ed869d18952f8638a8ff496bf0b144134b218be60a4401d90290d3a3c0a2a1c19f0a8616f40588b210e2a2d5e01d83591f212c860cf85430b7a3e5a308c69d001a0f2c6134543833e02c42c786110a8600ea416d1b302bd184605886111b06) (ReplayFast.packedGroup 6 0x16fc1138fe71c864012113c0131bc2089c08f90048f2b190c00c840c8ebb009c1d182268c5b360c36142278962137c7248de083b33fd42dc8013145e1bcc17d8f85064a0c9c1d1902b1bc633c402f86cb10aa21743ce876f15b6045e45c91e51105004e03980131239031e67384b1007210b408b800d0cca2cc403e8e4121dd03160a387128027004c06381d909621e540628845044e254c31386c710ba2084316875d006e20dc2ad86270d8e258c42a462d818e004c0ec84b1185e18b47a0850f112e23ac249875d006e20dc2ad8b428ebb031c00984b1185e18b4039875d0075254e063801303b212c4617862d06791d7638d8ef08c5b12c42bf8f190c59089e0ec8073126e031403988450f2a089c4ba803b024e254c4c5875c950f02546bf8d9c931712c44c54a4781da15624c5c6c710ba208442d882f0fc621544f488d11abe240424983b907d60e546a3855b15f6167c3a686850362181a4a9c07303b2031c00980c5108a254c19e497580e6031c00980c5123e254e258857f0696426c6a34845818a1e5406380131a360c7c014828b22f20d6c01d848f8d2e10b44c9848e906f0d2c2a983dd028a270240ac4b1198d089e00980c703b212c44a8842d022e15f41ef8499183103160ec8815018a0cf431390ff102a247c062c1d9002605e406384b10afe154c2a8862d084e038c78c80ed005617dc37982fb046608d468386c31bc2137c13c817f010e031411381eb1ca520563ca80c70026346c3ee88150d2e42e240ac0c70026346c3ee881380e62e8a3eec57f12a51e560398013018e364c34c8035174618b6258857f080e0d2c84d44638a7e446a024c6b905ad004e03985b903b216f41f08595018e12c402488e91ec224944838d930d320ee4314849311ae18b41f683eb072a118c4988975038a004c6a386a19ece14fc631401385020ce449888c3150e15cc2ba86730e8630dc39e8f03012a004a316c62907721f744d28a4f1ac22a3c3d084f50d06465a231c57f0962378c635881721c21494213879480931654024862d102620542dc807308c612c46a380490b7a16fc039871b0076031c34c870f04b63d6a316c5bf0b7a37e406344638092165406386a11026118c31688158ab61cc2231c0490b72076406386a1067a204c2ca839508c518b603985b9096218b429284de902723ac3aecf4b119118b606381d90b7216f42df86a10c5a109c7cb83e1102e1e546f0462d8962474a19ec75d11a501262bf86ed0afe1b9403985b903b216fc2de85950962130c294833d1a8e0e5431688e300922402316c8e5120600ec11c84930c661cc4363885b10ba1f8c41083eb1a6a17741da81550c590cf606386a10b7e16f42dc859503b201cc19e88130a4a2112409c0c700e607642ca85b90b7a16fc38286a1067a109c2178d071bc61e5603b808121c50cf62bf914f0a4a130c2bf84b121c2378c1ca80ad0f2a204c46f88b5119200ec313893b05fa09f411c885310ba0cf44c38a4f10421e5c68780710eb21d3434183bf1ac1204e261857f096243846f18395015a118c3ca462d8e5a2054225857a88c718b4363885b0fc6217c39b885312aa3c3402488cd117239d42498ce106720bf489240498c5a1b1c4298a4f10b620bc3f183b917121e8454783eb1ac2012404c86b508c63aa23cac8e5120622fc469803b0c66124c17e86cb04fa08e4398833d130e216c429810d0fc6293c1f58d0f076a335a350cd931ec110a60cb81ea83ff0d0c4a440c780e6247485180c6820b007406440c783b212c40828551100e154c0ff8ff500e612c4082855103b2031c21446098c4e1a82214cd070c11031e08280c70962154c2a8897701de136c8698e7d20020bc47c2841f007507fe897919e818f00e408281d900e6031c38d84290e19031e01c84b1020a15445d480350aa607640398de318d64774089804d06b207fc5e980870a1e031c0628359006a00e480a8641126e1b1c42d882f0e26095c7dc4209852200ec104902905e11d767a589268d4318cc4724105a14604142df81d90d423f9c8328ff48c13351c49b891d0d8e485c42d882f23c63b9a082d0a31fea01cc0ec8d1d0c121afc7b086a1070e17e410482f105f606047418439126e16e42de85950962130c29486e517a632c4382891d229a1b1c133885310be293c39b88bd120209ec1b8898700be343c08284e10a4a02b4038875d102615ec20746a183b201cc2dc84b11bc2017c7fa891d1a8e24dc363885510b61e744178a471dcd182668e8ff50c123f9c0748cd51d1612c43618f8321a518267fa81d90b7216f41f0807309621b0c6f18c6b15d2149486980811ec20e4c2a68423131200aa0ecc1d90c121a842dc8b571fc217bc25889510aa647ec0a3806112951a8634885ef0b72163c60e897d007518268518ff503b216e425885530c12154468391dd028a39ac4ee83d7001a360c5bd828d16d118260ec86090b7212c43ca869b08e6360c85185530d4203bc59047958b72163c03984b112fa2e8c01d857f17c1182685181d90b7212c42a885531a0e18243ca860f226220da3cac5b91d29182625885b90aa61544039858f12ee03bc26d860883b31e540ec84b113163f8469c909b1fc247ec5abc6910e1a01cc5ab4b0b961638f24c5c5bd0b7e306c3ca85ef0d223d840398fdb07b600244c54fdba10a)) (q (ReplayFast.packedGroup 6 0x15341ed800d1d3e0a4c0f9825104b234cc17d86c30bc2043432381c503b223a44958b1711f10766363885510b6214c41a882f149e3b9c6e7823303b2023c6718b810cad076602e805f03b108ce47788dd1b8e23d2086c5e11fa2067448e82930d8e214c527803d224602b4184823300be0174047810d19c62402086c10d00e21d842bd43098d8e21744108855106a175c65782998d56195a119c8bd03b309ec4c3417f82961c4a08bc03500723f842f7894a818f18bc36440c5983a156204ec35b0e2501ce00b81ea80b30d648b04013818a004c03984b1022e0e8c02c817f080224dc119828f00fa076414c81790612031c01b80ed0fba154c04e805d0ab6135c0518d9f115e0062063c03b135e1a5c0638f668613004c08b83a300b203140bf81d9131508ce0398013022e05fc200893700b20e8c062823303b20c2482891028613045c0bf8309018a08cc01d4309818a004c1cf8233006a44520bfc0590026045c1d180c5096216e42de85bf0f2a0a3c03e803b0d321a846788c4300ba15340738c63005501663ae8073022e0c242008059018a05fc14c891d126e12c43d38697007603b420385528f4f016418488128ebb01cc02c8309109e0312200c013074603142588b571fc217bc348895120aa118a02cc30902fe004c0628073096215fc2a98a3319e20164026896d048e142c200448f983e198a231ca1f129635b43114309822e03142de817f0b7e00ec6c980730b72118c20085bd0b7e00ec34c8013096217bc4b6884d009e0c2427044638026045c06285bd02fe16fc01d83a31c8e33c4231802a8807223c8138aa0880324dc1f8c9531186235c483889506723682184c3f10802186a0bfc0c50f2a05fc119c4b1091e2cc20bfc0730026045c3ca87a7126e0e8c1cf80c5096205fc1199051001a1f74012891d0612021c201850b09c2101e2ad8c18861303140098117046605fc82887950f4e01cc184440387461f740bc8127126e12c4363885510a627a44aa8a4f12321d740d0891f10a2101c2ad881508061382203cf0d11a206a44518407110120560c888148ebb3c343ae8a86902b0b340f647dda1ee4592184c937123a1b3c42a89e90612017c763855b10a108ce0098117073e4464062417f80e6004c08b87950f4e24dc1d1839f018a12c42bf85530fba03bc071800d028a05e401585f70de63c3417d8233046a1b0c0bf88151a4a0b3427081e90a1623444a988ac902b05e4258857f126e146476390570a06017c6cf8987002e43c23eec4b10f2a15fc2a9811700260e8c830802b0fba03ca3d3c01307460e7c06284b116ae3f842f7869112a241544a58d6d0d3d1e5600980c5022e16fc2de8f97073e444208bc0c5002601cc2588117102a156c7b3857d0afe2d5c4d4916d0f4e002403e84e30a16205c49b88af0f2a1a5c0634795892a0f8c3ca48af832e2c4417d8b790d8e235c4988895115e1ba25bcc85510a627a44aa913e902f12c46c9848f1e2d1e9e4d480c5002612c43d38d6721551e9e00989a922da031408b881516ae15fc2be8f6700e612c45bc8179166212543d3803b024e2ea433b8c3f0812136440b4c3f926e0ebc48e86c710aa216c42989e9105e25545278c3e902f205c2068795001a065c2fb828d040a0ac40ea8186987f247c48c86010d6e1d723d3c0351b760f8c3d3879496f315fc5bc49a9902a031408b89a900e62d5c2bf855b187d306660c86c6987f24dc8128c1990aa27a4428c8d110a2247a5d4cf67231233a2543c909112e40c446249a9818a045c40a89a90afe2a1a598c037085a3c12184cf0d0d8e21543ce88bd11a2247c184911c950f123c85c49a9818a15fc4c5c073109f1a645d14815822e031400984b112a2154c40a91af21b245c43c78de100be213c8a38ee0909f00d46c980f2902b045c40a80128ebb23444478901080f2a1c6af4117822e14fc7b380c522363d8208bc4070b72031400984b10eba045c8d790d922e23784870842f084e11c4598802b0b7e16f4062801300e61e5401d87a7801a08042fb828d222d045e2dc875d080e12c46f0805f0026137c28c8073022d1d767b08407018a1a442f7801300e612c426f8de112da4384027842f001a262c0bf884e880f16fc2de8df90189045e49b811711ae241c2d98894822f1b1c42e876f1352478c08b40c5802603145d483a31fea07662bf917c818b3fd45d4875d03b212c42bf8553080e0314258857f1bc645c46c187a6975301cc48e8ff5002630643ae8f6d00e615fc1238ec70a162ea449b895392a61b1a5d4cc19096207642bf855117521d7478a4c19a146306260ec47907122ae260cc1d9002612c42a990411fe9031690c80c4902b12c48e28814942f0d647fd475d9fea285c3ae4b8986b603bc6ca475da14607647fa801312ee1d747c345c99cb21bca0ecc07303b224721fac3f503d5076685181d8844f360c4ba41d98b7e16f401d8013044e07648b883a322fa3fd20eccff503b216fc009901b0b920e7c7f3840107e2003453e90648b9312c40398013044e17242dc8b891bc1172631289370c22360c2e44b89a35e017c5b4c6cf166b21743b791f296630e2461f47a78f4e1b0a223c4470882175a4c5c63d037218442f9861c92eb0f2c1c9422783b2004c1138cf10b721b2c4a9c8bd10a625548aa8b34908b2edc379422783b2) (q (ReplayFast.packedGroup 6 0x63600980b10bde1a642df85bd0b72097c12d894b1c7a19a431c8f0e80bb004c2dc830700ba16540738d93031a07820dcc9eb1dd904a647788fb11960c0c19c86cb05023abc42a885310be1ed44aa8a4f0e6e087416a82d718ca05b46858128831b08e419e818d0c4e1b1c42a885310ba06e44f489551042476c1df83bd1e62236489a8e5b0465063620088ee80bb039c1838407031a178435e86bf0bea17dc49b800d002616e40738d9303c21b1c4298a4f10ba208442f873712aa21543da879d0952240400985950b7208e40738d9303c2110c01e8699093a338c0478e5b098a07ec906859521fa0ce4140807500ba03542a686f30cca0bec0f982d2898b338c786920d117e0ce404c84c5176512a600985950b7208e40738d9303c21b1c4298a4f0886217c39b885b105e354c4818339095106361838937080e0c1c0c685b91202004c2ca85b90472039c6c981e10d8e214c527844312aa4834363885d1042165472d8853149e338c42a885f0e6e25543ce869904720ce41408c65012e0264262876b117d131617e8e07199a385c5528cc4831b004c2ca85b901ce364c0f086c710a6293c0c644a98c0207ec74c4443a06e234c46684ef09e2025c04c8da90bce0a0c7b5440781ce364c2dc8013060e078411c859511de23d4200c93911960c2619c82810d9e214c4aa8a4f18ca0aec0d78097013236a46b084ef0d06129c7984307923a1b2c14c83070b722402183c0e710a6293c2f786990b2a354c1d78b0a850f27ac8ed425188860a1a0dcc85510a627a45278d5323b5039e2dc85bd01ce004c058830704a2150c2ca81b916be101c47941b984a223cc46886250b2a06e434e830884a3094453c43079236039c00980b10b7216f42a18299060e16542008b5f080f2344480849d0fa9100634e825111a2240447188a706720a0420087c5103a210476d8afb172e3f4c48f4401893a1eac52887550572354c2f08a6c860f1a742ca83070c7223440dc83099e1a240419c849d0612178430e83f1917a409c0d082fd09d50c2619c8ba50d760ebc3d88a6b0c4106e62ca869d03723ca47688f0d0bc2078c1d783391f461f92183c2511202234418388bd204e0bf43288822860f127446888bd114e0ce486e42518c76376a073c0e7123907fe25486b903fe2d2a073c5b91202246c073893700261b1c4298a4f0b2a23cc6718d53093a216c4179015123226cc1de87be81cf247407382510b720c1c4808299093a18942ca86330c6a1a7447188a711a206e40f1861d075e178483343078b7224040738251053216543638853149e354c1d789550d3a234414091551ed60ae40d0909e8533004c47942518d3a0d64145870f04a21c6c4fc80f10c59039e073891c83b30ef41df849d1b1a06bc6f987cf1b52202c3b340e7802616542dc80e703b108ce2eb87b92271089e4c284f083b324dc086c91b0d8e214c527885b105e23cc48089191aa6338c8e3895e81cf247408680e7002616e434e81d9117a189431a88f31202234445386cb093a06e44298dff234507662ca869d11e622f448d86c710a6293c11c82270c7a06e40ec422790be1cdc42d8b5d10aa1e7448088d1114e397c6708cb5060e315c08dc67d1b21043648e83590d3a039c00985b90b7e16f42ca810d0c4a2c843088a2d04b218841d788f31202259c365410d86b21a74387871b01ce043408d41e38c7a3812086c0130b2a16e447986c710a6293c1ac869d0b7e16f40868b210c2228b412c81d98c420ebc0c6cd531201043600985950b7223cc2b8856d06b2094434e83e50c7a04343638853149e216c39988551396240424e8ce309de22f44539027099a023c1d789f5031a017c03281d901e20a4c02e41d99896360c006862306e6068438f818b0395043600988f30d8e21543ce835904a21a741ca84c7021a18b40788d3305f62b6c45e411b81ce1a741ac870f0e3616e40099097072a04342ca86c710ba208442a83090bae246c41a835904a218b47068a2d1d1607cc20a8298821b094435f8293052200341e582270c46153421182591f0a0bd2073c0130b72165428f810d01ce078430492170d8e216c429885d0fc620bc52788211dce373c17e827d0466046c4c38d730e62124c02f84c7098a17741f78dd902a6003c48188911d56338a08dc8e50bc647ba073c59501ce156c20740e79fea046c82f80e6823716e42de8ddb0b7e04340098a79003a147c165811b1cf20fc208dc15f02361bca073c5bd0b7216fc60d8f990d3a043432481b903b206e43618d830be21bcc5db84330aae039c19682732129076635f862307b60e2400490630aad04362dc859500260d6408687050d3a076418486ec83b33ff45fe891d04f63ffc3658f8910aa214c24e8a4f1dca21246e7410d86b20944387871b0612043457483590e1e1c6c184825103c60762184c9650a822622128c6c10a9626347cc41e386b21c3c38d8c4100261afc3798f8504a2078c83b854d131a0032128c3870751076638d81d90aae1b0c14891e1001907667b9871a821b04341ac85bd0b7207640048a2d07b6096431041d98b7a16e42df8c1b021a0d64387871b188200346c18c271b7a41d40f1410d86b2043438d870e821b16fc2de85b9021a306c320410d86b21b943128c41002616e42de85950a523e640308f87005210e422c9077082a) (ReplayFast.packedGroup 6 0x39c00e82cb1cf22e42198c0e90b0a25dc29e855481cf07bc363885312aa0d6c01d833701ce097c7cc8559183a18840d08a5484bf17cc12f40e786b600ec0df80f101ce003435e825f836e41fa055c0130a3e007c1ad805b0c4a1924055828b064602ce05982f7184a3844156825580be0b0459a902481670a2c07480f102be400c0ee81df055e39e451f40ab80ba192431280130a3e007c1ad833700b623cc12a86bd0d8212f425f803b015600340db862308f211dc0748bef05da057c0c381dd019a097c48388c30166225212fc6c710a625545c842558026016c02e801f066e0d6c31288f301ce154c2ac855b12ca160c26d9097042e10cc48e845b0d8e103c42a885f13961cdc480891b11c6043c2d1867f04670e6c4b040e786b603c4175902900e701b4805800c80db004c8ef90bf0a8d007e00f806d097e12f4360849b00ba1c4c33b801300b6386409380ef13fe2e244fc82f905e609d40bb817d05f60c9c774823300e623cc07382399846229a119c6250c7a23cc073c91b123a1b1c42a885b10be272c5ae8737117a19bc85b88a7193236441a08c56803f0174389869b00da12f41ed86c10d7a19dc009805b007603bc4ff847713f20be420a843302fa10e430f8625123a23cc09386c710b628345ae8233003e15c407342339202238c249916b0b3e0ed43a5406d84660174389869b08e6004c02d8e1901de360c2a9855913f22ae460e855b12ca1b0c1b9821700da0444797406d87ca189484b890111e6247424e89d5089222f403680230fa60e72119c05d0e261a6c33b805d00b6004c01d80ef0aa627e42ad8965042e039e07381ef9d762472073c12711e62474363840f10a6255407381530ba605441b4808f021b2a6445e40e78d8e215442e885f1396208439b85df2322124c62b88df1a8222d202dc05d0026016c0588f2701ce004c02d80b10d3a01745cd8ff480b7016c48e40e78bde413202dc05d00b61a645d1823300ba00e411c805b0d32039c49b810d179e0cdc12f82551a724224213805d02f21b1c4298955059a1b1c4298955096e0a048a182bb011e270428183dd03de229a166c4b705020aec04789c10a060f740f78513115228544484233847223420f7c51307f607bc0f582cd032e25948be4111866211c40ff8de50811039e02e805b0d323c9c2f78ef280b708e4086805d022205e425b80350072004c11988f711aa248c140893b0672255c429885f1156255439b82b90576068404789c10a06039c55c83dd0a260fec449860d19fa0dbc460826703d6064c02d800c84671b2c11c810d022224dc11940e78012039a119c85312aa216c417805d007205e425b803511a208cc5e7825f04aa246458c83af1382140490980a50182030c0f791e68467017401c88d110a6255442d882f02f212dc01a891916320ebc4e085012426029406080c304ae479a088c10d096e08e401a803900ba004c793869d066e097c1198f011572270428183af07a2149c48d8ebb0d8e216c3f18b5d01aa121c471849309520fb45cb800f114e0b0408844a990aa23443da80d50502193c16d44878d9621543da88d115da22f211cc2390d96216c417810d06b22f3c33b803900ba364c25b84730b1e00d480a89370c020ebc4e085011e92029432080c10186095c8b9410d821a240211cc05d0b1e2462086c10d1239059e3be816682af0c0c19c8e60821b055c11c810d080f24dc8804239821a01741ac8d1283c3168c6ee411b90a6255442d8b5d10aa0ce41408bb30576202404b80990bd217ac5518783128a06cc246811a821b14a411c801309d2055c14c810d03c224dc48c86c710a6255420388d10887167c19c8f3100020082203c239002613a40ab829903c212743638853149e2554277920d08850436086891c85a7168c39689450fa6202c2e78eac83b319b48b5410d85320d646c98157002608e449b82d30cee09745e9810d202a1b1c42d882f093a214c52789190c06291430089b30b461d44363885b09da20bc8af885310aa272c4aa8e1303b222f2169c359044f0174389410d89d2043210cc6cf10b6214c417895522be3cc20ffc4711f9906361de83bf03fe089a0abc69d00ba3c9c12f80350b1e08cc14c818d123a167c2d18337047214a40ab803d0043167c2d1849d0d962154429885f13961ed44aa8737021e1d1c3a6877901be23441408c6502ce2ac4010874082cf0bfc1b5821905a500863a3875f0d9621543ce89cb004215b44ea89d900de059c54a43079c9e1d0c17f836a82af00e4274869d04be0cdc2fd8239006a360c00686231296059460d83af0c4a0f9456f86c710be1cdc429895510b61ccc42a89cb012e02540878033128a1d443c2873f002a234463281b302ae333c4ec4233801217c40738622831b0a6402e8f2704be163c48e869d0d96214c5278d53075e38f484f908f11a1039e25e83891e0901767b080e700ba004c05881fb031a36fc38a8d930b720c1c468823323b6228c200c3031d9508ce183859501ce364c02e823311a20c0c00980b103f615bc3c5886b10de21c43fb8a5110421cdc7118afb0bae0e546fa84871aaa3d32183c0e7060e0172185c6d11f4d0c1e0c68013016236fc38a891e8467004c02e80b101ce06346df81fb1142364c465871511f60c0c2f7869906720a0465f830b0f8507ee2f7863b0d29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cf4365897710a625942c189551fe60432036c4b707b214044e08037013e144c0368072804304a4010805b0076027482884068253008402e81ab013b017400f84b700b600ec010809d02ae34e4094814b13820f740d7801303d2007c02e84b700b600ec0ab814b0042027469c812913820f740d786cb10b620bc49b8f1f12ca0ebc67381c30532059c84e85e1031a23443008178831b007c02e84b700b600ec0ab814b0042027469c812913820f740d786cb1e3e156c093896519ce070c14c8147066e0ebc0b3909d1e72017c4ea885312aa06340bc85e110b620bc49b86050d0612820bcc85f0e6e214c4aa805d00b6007c25b803b02ae008404e8d390252052c4e083dd035e3c7c2c1833702f22244166815d04ce0dba0c6c6b911a61a0c25082b882af04a4010805d126e004c00f8bcf00b6027401d81571e422774217808f014206e43648f0d10a621744aa876f0319055e010805d0026007c5e7805b013a12dc01d8157079206bc0f4c1b902ce23ca0dcc4b7213a30bc32c8a47001906be0508d7082cf234445e91551a9d055e0948021126e1b1c009801f00ba214c4aa805b013a05e425b803b1e823a6c40383dd106e149c4688009001625940e18c9d16f63904115829523d20b040f4412980ba016c00f8021013a12dc01d8fe10bde426419b8d391e3e2594375909d11a21b2c42f873710aa1e743da8f1a8043007c02e805b00760084076c4b70296051c06289c08043016c00f8bcf00ba1a8c01084b7007604a47808ab91382035407686151f8a055c36588550f6a234489388bc82af0a345bd412980b6007c5e786a3004200ec1eb85f113ba023c365885316f6255413c8aaf11a1027625b877b040e0c9474b895b1c5e2f540064021803e12dc02d805d002638bc010803b01de0e3c0058ab88043017402d801f007603bc25b8559183a2774050808f13f21b2c14c885d0ede2ad445e401f923a004c010809d003e192c29481f5050e06e409488d1093a1b2c42a885310be272c3da8955149e1cdc01881e105020ce45d9810f057606c40d78945012e1dd40b38d04825323ec0948157119507d6010801f00ba06ae3488ba2834f05f40de40219202007c0108691126e027414c8529034d008614c80210a52027449b81a791a2069c48c4021803e0a6402e822700b602741ae8db30356109c69c83370bde1b2c4298955004218740d08e5d18ca07d2010c6cb10be1cdc4298a4f12aa216c5ae85ef0a521894468828117660aec0d080970c460ebc6a9802117f2301c1b785d30d6507d64598da7213a347c37941aba092347c2ac41a78d8e214c527803112aa45546328219036217fc2218d52831b2abc63f409d813a007c02e818d0d2e2e8a0c6d029013a017468941858d2e061204ec09d003d061621689931f321dec1038664813b016c02e809d0d2e40a401d818501de2f7c63e800d12ee46b45c68fec813b017402d809d0e2600ec2168bf081cf1d143a0872501ce025c6bf40df8e3e1c943a0877703ea0c1406f82d8823717cc423401f803e3fd2059c22d0425007e48e801f123500c61df80b2803f007c0098529031a2404018849d034e189c469833905023dac36585e90bd62154429885f0236272c3da89550e6e00b40fb8d7f021e0b6c04b8d8a834f069c363885b16ba19e424e85e310a6293c41789b322be257c41481b1130a0b4c67141a78d8e215424e8ff911a500c647a88cb127219e410c80310b3e0c220c6c901003e24dc00f801311e6069c22d86c710a6293c4aa885b105e2d7448c88290cf2257c8af8b1903620b4c0c641a780b60174351809d0075044633f826a820f06240e540e78e9a1c7c04b8468803f007c48e40b38b3e354a00fc013003e23cc48d85fb0a521b2c42a885310be272c3da89550e6e24044689155093a043c14082bb0572046c7b5809703ee06ac2f48d0105b502ae249815d110d007e00f835b00b6386400f835b015602cc009833711e60b44372823901ce0a5c48e89011236229c363885510be272c39b810f193219b433787ba81cf007c1ad80ab016608e40738337120224744539207117a1b1c701885510b6214c3ce8b5d12aa32cc6c88e5d1be6069c62b40e7923a007c1ad80ab016608e4009805b066e23cc16886e50d8e214c42f8a4f0e6e039c14b803b1202246c453902708b612740f0867f1932041c01987bd0cde0c72073c01f06b602ac05982390026016c19b88f30d8e217c39b885312aa21543ce89cb0076240448d88a7240e22f422d810f1be619fc6598981057102ce02d805d002618f401d8a75037e0f3c12f86bd022228da055c01f06b6016c70c891d03de004c02e80ab11e60a2c00f835b066e016c363885f0e6e02cc01d81bf042a095400685f320fe1b0c8d8849b1c22017c4ea9027158502ce0f7801306460a2c28f805b01661922055c91d03de004c055805b003e0cdc1ad88f30d8e216c4298b5d149e00ec480891b11c622f422d849d1c0607840ec406d8d820a44036800c815724740f7805d01ce0a2c055805b003e0d6c01d81bf066e1b1c42f8737042a095400685f3217a1b0c23b85451d31095600384bf01e206f42ac8c1d0c4108560f7805d037e097c7cc800d17c208540788583032e39cc12a8ff281cf02ac48e81ef0026016c02e801f066e0d6c01d833102be147c363885312aa) (ReplayFast.packedGroup 6 0x231c46d815d05fa286454b407386d2263c28689c9060a0c2438a84af073e0e8c03989ad133a0f342ca82870b960d840a4838f07660e344908a57111e0e4443e805f015e20845f384e0871f0c144d683cd0e2a267414385cb006a1a9c0a4836107463cac1cf838f00be0e4c1d9cf8521aa0bca1c9c99d0b2a0e44490438f9e721982143c595060a0e8c38a850d095e091c18e85bb00be349466a838f1e1a0e4446388db1b2e0bf450c82868723234445e8a5710f21e7c7868cba871f44ec7c29179014734cc1b140738a1a0da44e4898f00e6091c2bf8d45029a3cf2039c369131e14344e4830506120e44039858917563b5472c80a2871b3c341c6868b071e2992051c5890de501ce18283a3072232347958cd11b0a0e7c38a802b00e63b54051805500760ecc3758d3306bd01ce6c2808f060a1c5428684af001a021c27086eb1fc60d3c1c6868b07261eac43c80731ad50ece668808f0e2a12bc0038ed50146015401d8d950d860e342fc8c630cee0e4c3d5887907650e4e7868f588723023c38a850d095e16540a68f3d014a172c27080390dd60d8c5b98f0d071a295c1c7d20110f10e3646388db1b2e39d45088286860b143418282ca86d30c2431f863b06d23cd414ac715095e0a545dd8e6917560c1c0408077011e00ac1d0800d071e0e34490438f96c221121c6c38f0d161eac5ba42958e2a143425782950a0a1404047809f014216541c689211ad621e43d5838f96ca22f21c6c38d00c231aa1c6c025189e172c23d919d071d0a560148715075e201c6b6829507260e341c88920871b3f8c863838d00190d3e148834e872700a46b68e69100e0ebc38a8625095e24841c7868b0726002c1ee847f133a023c80a83b310f21eac5788601068a2a6445f43b38df201ce4a7807287272dac006438f9d462ffa1b4c63b06121b4c31f86250e2a143425783691cd20b2c635855b17761bac87986bf071e26742828595186a0ebc4038661202a24843458392871f0da47348bbb0c76143431f82cb06121b4c37590f304f21afc0cb84af003642bc7928c6b0c4a1c540478a7f006a05340e18c8d03ce0ebc8dd90150ab60e3c345839300e6253c43c8af10c020eae2cd890e8727295c43c887d15e2208430091f8871f24a44978d971ea90da631d863f060b0c14183433195f6232218ec2470afe34aa183c50d095e0c1a184c50d095e3a9466186dd1b9218ec16182cb060a0c1e6bd899c860b143425782d305b300dc0a68a3119190b4e79e80a509c20024166c587074d0b2e25784e31f92012c004899d227a141214cce63136a2cdc02580a3048e172c62e848303aa3eb214ac51b096a3d0a143c2fd1a6e1fe4768889884d70ecc1db894684ab23cc2ae890c844f1bdc48a855d11f5086645e890d093e157477c42158bd620220fcc63b0db507d66d680830dd6369c1d184e683d3267c90741c7a17a10ca0dcc14d031906ae35f86c1072506362e380130b99059e0c281670995061624f849d11fd05e637b86e882cf1bdc2ae891482af1c5c36c40d3810a0b1428d8f6301a505060d48786825b242c6338b588253127c463827b113223f40ae855d1b4642cc4e887fb139616743d287371036336c8c88a9b2161043644c815d0252043446d8ab10b660a243d787ab0b3e168c41087c523220db44a2810b1d6a0c1a094cd97021b0c8c3ab819e806706cc3c18785154600cc253859f077613ba084c183147103b6189827110ce0daa062c313068a2a2c08481c710e102f6382870702a101ce2bf859b119d01b60968d3c80bb1a74386405b860622ca00fc1f905a9004e00f805d002602c403986910e1a17bc7f0806d0a86016c6d98f07017a12dc2a98503018a1b4430e40bd8026007c2a1805b00ba02c40398fe10d2201b41ae8d390bde02f431c861d018a030467f40c58756340c33140bd8026007c02e80b100e61a442a18fe11a7217bc02d80bd07b638f430d8de7018305f433140bd8026150c78a80b0816b18ec560409da0fa4512045c38907b501ce7fa806d8026007c058805d0e2a2e6c388869100e603b40368013003e02c402e8715144e027436084bd097e00344c886ed0b0602d45c384951e9a022a05ac965065242ea045c013003e02c402e87150e2201cc04e84bf097a003403689910a86234400e86bd0282052c19b86ed0b0a022c54082c901961b5c1f8861e813b017400f87150e22004c0588b9b0d22289c2a1805b0dda3cb477e40738026007c058805d0e2a289c02d803a80db004c00f8543075e017438a871101622e6c348899701da183c36c8147018a126c51384bd07b633cc03683f711a231cc44780b5120101b647788cb17ca38548cd401f803e2472010c0ef1571007e02e801f004201cc0108c1300da3fd2039cf45207e2f3a036c021003e017402d806d13e238740c28db280db008400f805d006e016c0368f4523fd01b60368021006e007c25b805d00e647d4009852707f901ce010801f00e6144c60b407380ba007c0368937096e1b1c42d8853105e25540398337013a2704280808f018602f454c88bd06460a2c157409d875e246c58c891880e7008400f805d00da24dc363885b105e190480a84b700b62f3c33b84811232180c4e0850115fa068406080c31f66229a036c01f00ba00841ec89c1011e361c19b803700b63c5403680a51b0a)) (q (ReplayFast.packedGroup 6 0x78c01d4617a1c23fc42ab461583422bda308c1750379183e7138609936238b226ac5ab14a6389a198c45702461642109c9010faa2342101d03f0e1e120c388419b977613547c9404b86460a2c4ed87150406001c004819b0bf6182402584b500fa18441578e3b1cde1b4c36a802909c6377c1d380eb1f1a367a025c609066e276c0cd85fb0b9e080c38a821305160c8c30a8a3f00a2012c69986c306620d8c01b8c0d1fba17a628185111d350cc62fd85e90c1d066e198828b040612ec36185cf000e276c38a82130646184430a805f147e01e430b819b0bde28bc448892911ea243c2ad815d093e166c39746178052163451746158b9e080c003828b064638ec01480250b1a45f2308c609040612ec2e789db0e2a0a2c1918b110a1a01cc1b08ec906c60bdc01c80531d210cc619889008c1f242c47f8c6711de1574184839393f62062198c9db0e2a173c633820304260a2c1918609066e0cc448b8899094a183c1c988fc8c1f12d403e82af0daa13842ad8ae28b9f080c004800713b61c540cf85cf12ee3a2c8b890ed19a91826101800705160c8c4fc804d1c4238ea198cc67007a0b4419881850c12223435788f086630024003828b096a01f458882af1c760b0c36a8029045a3fcc270833101aa03ac2ad8363007210c433285411dba21dc43f88050e6e183c45284a50a69183e1a9888e8a83224c2a089108c13389c43c887710fa2944402882109de13c45f285ff9cb6157456887b90a6a14c422f80dd06fa1ddc3ec8ad30785080e1018a2e8bd317a463381850bfe23f448b8393113117fe2ff88f117ca1a042a345ff8d5e223a2f4c8911252240c35788f48b7f224455e88e48407276c38a821305160c8c2e78e3f0b7e2eec7928207045a080c159800d09aa1b0c2f88af28b7f02740bb822d0b7e022471d45cf8afe067a2dfc025024238ea109c3230dde0a2c19182c5055e01d41568e670a8601fc2de8177001a08b401587150b8e173c63385e9006a084c21285f50cc219dc58288790fee0a2c19182c5055e01fc733854300ea16f41568177045a1c54517855b0b9e0614633805f0b7d17a614580f51a660d8c50245cf85160b14157807500fe399c2a18515001a0a2c25c86c318b617d405080f5033516f614583230b79171e38a89208b7f16fc4788abf11fd16fe43e882110ee201443c87f705160c8c16282af00fe017c156853501aa0bdc764822d0de600ac22b84550bae171c28e85be8b8f132c6b745bf802e3b022decf8f17a516e628683d10c722cdc2d9cc5d0821168e76482ac86a30d441c5861e8b3f111c264457b85be19922bcc49722ed15360d486fb15ee21e435b8e868a972dbc30345479c5a16ac65145458b2e15062528ae28a7b296c5444527835209ec04a863115d620ea28fc4e308ae2eaa27fc595010d13b604b89850c0e18143428cd282b313fc0a690ce82230eb4867814d0a09004667c88e309260f1484c891b016a229c583888f0aba29e400887df103620fc64b8eeb0bbe19bc088839b0b3a16640ac8960802333e44718493078a426448d80b5114e2c1c4478a790bf613a44e58805002216742cc84ed0a3e1f84420866f022219b44b0451f992e3534337839b1f8113b6583888f0aba127c26d40118022124c2ae849f15f614c440e841708321db43f08d4d0fae19bc05b8742878b157424f8b0719f202d453c85fb09d2238c490888f114e124c2cd801115f6207440d88190fc220144e28c9707da14c41cd839708ca0f143eb87e9167d136e03484ca899b143416280d301063732263cf370c3d131648584a991320a2446d44a79f161382250c1230bea115c1c289a30055121e00080411f3e35dc233c467083911de0ad810106e111ce656887c88d309c43148493002205742ef881d103e1e243f08b5d15ca0fb42ff8e08888b115c2c84443804a16421ddc88f07762432219cb41111d07de0fb82d4881f3a4c37444079212158447f43fd8d7a12f425f800d036e0d421fdc55b1212158447f90a521190fde2d083450dfa21e43d58a5117e63a821f8c819079f27146a5426990ee21f443f89e910421cdc2bc85d90bbe0dbc2228eb70b3616942d3874104d222921ddc15d0767166c59e8d4a8727157457143918b4228ac4d88d52871f33ec009818486630bdc17881471bf50616198818511dd0e361a28d9686d3382c48f4331830a2f12184cae111150a666438c64833b365477b82f2810f295c1a2906c80e7143425783090e2a0da436f898f139201cc14c80870ab6161c2bf86eb071a1afc2f885f31d06138c87490eb133a0f642ca85cb181a3c340ce830514ae21f4410833115f62d421c6c50d095e1b0c1c683ad0b96053428283d7074e138c0278fc8871b14342578c8d133a0f5c02a83a71f910c762cd8afa860b1f044e287c50f56295c6648f58833b23b444c88c711b6057424991bf152d021e1b4898f06121c5428686df00e60a6400d89c9095e39a45d58d07063a06740e8838307b20e9c0138029010e3b5402785cb006a09d40f586170d850b4e43c87ab1ba1074625785050a020534169419d83a206741d38e83182906760138029010e001c0ce428785b23cf2039c50d06d227244c783090e2a12bc0398e6909c631ac7e485871776017c69280070012012c02790eb133a1b0c79585950bf2467478683911132) (q (ReplayFast.packedGroup 6 0x439452b445d88ae138a223c0810246138212bc5b70b7613ec12b8e0500750f8e1c7890b009613140868c6686d3292c71941618a3a005c31f903d17d200240b0803707c61042096c81d10361fdc4f483691d7a383a094c6f50a86195c37a812900960b0c38b8bcb03f2238c511891881a3150c2ad858b0096019c38a80d11176231c2cd812996022bec45a8ed122b5034647985430b16019c38a804b0ab604b40948cc101a22e6444640d18a86156c2c5804b00ce0344479812d0e2a04a46608969093e25742748a5704f6021c43c887715f21d5440281710a6214d41c08131008e1da404d41298252245a21ec7fb139606fe39b881b232242c2096c0d10a86162c03387150ab616c432b8509124103462a1858b00ce1c54025855b18ce061406890b3025a06fc4778ae3111106fe633846f037e0b446e2887910ee21f43fb8a51100a20844b58ad509de339422385ff175e117c8e18c8e825b22dc44186af117103462a181850b16019c38a8c670096156c06888bb1172231c6a5887910fa294441084f115f617640478efb1169034616385430b16019c38a8c670ab610f40688827025a23bc47e88dd1b823b72096c5430b16019c38a8c670ab604b40eac8ff08ba370446f412d8b4a2bec40c89c5159a2482068c43d0a86162c03387150ab60344768864b030a319c29e85a5025a243c0ea89288b4b23840ea88ec8b1b0bdc178814706c503461638c6711e223bc47e88f504f60adc6fb80870c7e005c28e81a1011e03446b48fb28a7b192c633890b1c3e237a21ec5430b16019c38a8c670ab610f447888fd1a9621f44108afb1da2237222fce5f10f221dc43e87f714a220144108ad512d633946bb85311c6e097221ec5430ab6019c2c58715030a319c13d843d11fe245c72f83450a7a272c3ce8ad514b221e443e887f0f562944410873709de339457d8e370bae381c22f90c51f820f0a29ec8770df910f62a1855b00ce162c38a8185015a319c21e87ff103621dc22e84f10bb2023c0a98be91a96300a22ecd4b121510f613d85430b16019c38a818518ce156c402843d1216021c4048d770a622be4023813101360e040b88768887b0b442a1855b00ce162c38a818518ce272c85b896b15aa201413d88091aee14c41bd843d04ba20743d58a511be613bc06e858d076a1faa12ec7b90bae037422e87ea837f3be444540b79d1e352a033c067016e156c0df825d0dc2372c471890116b22462096c27b025a323c488890503aa24ba12ec067016e150c2c5804b0433086444741d584f626e46a541bf80ce02dc2a1858b0096156c2fd863b03f21b64163825d0a4214f42d281bf0e1e1c447c8869b031a05240ea840d8522130480541d58b1627fc6a485f107961b0463a91ca837f0d6c1ac803b1f8e289c23f8475037e075453d840c8b4b18ec3488b8f03f617bc6df814f14e9163640288091aee0dec06e87770fa20e7229ec543030a0b44859846f14ae21e443b887d14a220144108d770612342c2ff84ee84bb150c2c581f9058e019c05b804b0ab647541dd825d0a130d1437e887d09a32084775446f91763be4446425d922e127c859413994520972033c0b70a86156c478813900ce18ec0fc86d9058e148485a8819138a352c47e83bb945240a412ec7111f22317a033c543016e04e42ad88f500ce097415bc8dd11e223bc0c28ad316522a3a12ec543016e04e4478855b216a20644e28d4b11fa088677890290e221c3c048c69918c1019e2a1858b009602dc47a903901220cdc6ea813911ba18a445b855b068a0d0c47e87110e1e120c90c86a3031a09746e58e4d111242d42c6881d103e10e43b68af116ba180c3008e09056e0edc0338e4e8273156c09c40919baa23dc478855b01221064246822111ba04e637091d502722222110c629076e11bc5d64091916e09ec04888890dc2372c46e88ef030a3dda048c55b0122475409cc8ef030a2b8a048c8dd216a207440f88250f562d7439b8a991c1219b45cf80910622393a05bc5430b16012c2ad8595016e22dc47885990b3616742cb88fd11de1c34388902923aa372c5148ef10cee0cdc46e888911ea23dc3148b45103e20945ae873703b20c445cf40b78b2a150c2c5804b0ab60eec38687110cee098c19b835b0076266422d869b0d2e32042ca91d51b9602dc24d86b9093e1424470888d011e2d146f482ba816f02dc3fd89cb13a61dc439b881b07d204e444884d1112504e6715815d02720dbc5cf85df232208848ca44d184f637b21f4c883168a22d205bc53d117e220c45d88b5118218a4249859d1686207440f876d15e22d7458c81d9016e01a41f484d08a7b09ec4ae90b7111a221c44888930b3a18a4424883f03b10eee2a1858b0096319c1dd8917118e372c44c8da30ff61e9429e88988777150c2c5804b0ab6166c63388bb0b4e169413d834523aa238424983bb058e2234035815d19da2d0c50e8311104a0e6c68c43bb8dba14541dd407b80f60032397c9291162450c46d416794a21fdc0c2816718a91bde24f8e0b099215dc034806312b11a8610791a68957179425546859f6600d412b467d879610261cf840882b314140ac85008cb30eb4867465799822482328c14f1559191e2f7803b1b7a36da26ac4a509a918c627384e5095e1492071c0e30aad18be4698ab1112118b62e085c307a2) (ReplayFast.packedGroup 6 0x5d4074802708462edc044800d1f4a06ec0f6c2c3127d06ee00980b9016205d4074841f084600342f98261075e1bcc0cf8bb71f4a2dec805854f0a92126c013835f0d6200ec60f81bb169e08c20bac013017202c40cf863b208e1bb436980b9016218ec31c86f305f6004c8be832b0846107c044800d1f4a046c1588b7b02ea0f6c311867707c6299443f81c78e6e100a074c0e91e8e36040e340f187ae309a074c47d0d4a2aec01a8d831b7902e62bf86f301d231ac28d8517003615fc25880b91bc6438455386d50da2004c078823522e245f415184230d8600340c0900b03da2bca11ac57f0962438469285c9176e36d48fb40f1823e08d4155832c81d302e47b682470a2e15fc7f384b11a0e34a4832857f096202e47b682470a2e341c2a88aa7175634a40c684830b2a3f9c28d86d101aa130c37982fb00260e3407488db14ee12a444c8c53012a2a7c3db40e994ae21dc3da821318a6234205cc91b0b9e15fc05c850d0a3603a46f185c90afe001c14940e9897602e428b86d10a36143427b857f0962004c7f380f101de341c2a8859518620634843847f14423de4613800c817313dc2bf85cf0962004c26f82471fce03a40778d2502be13e405c8af300e62fa468385510b2a35ac43c8af1204502e612385cf0afe12c426f8fe71a4a02e405d808f097613dc07780e902be13e445e8e791aae0a5427f903489f315fc25884df1fce03a40788f791f06003227bc01312410a4e258801301e20a4c4bb8db51862173478f8d4889772a9c2a141f9858e07e202ec711144e01747174469968e17721f8c71507d33df437643dd896e1c54257892104aa238c48686571b82352a189c66b122109de107846e84cb17ec44d88c719d60d142a6421b8e2a426210ccfbd132213e46f74187830e12bc25b821883bb0fc42ee4187895e1a7c25b849b1f7a061c13281dd20523bc480a84b70936086c45e827b0ea61fcc3ee890c843712bc47941dd895e1a7c25b81dd09363ef40c382650ca1077634f81dd030d082e40e886b221a082a0eec4af096e1f5419b8fbd02ca126c0ee821a84cb1c5410d87d50e2a0cdc0b281dc843f132c035888e80b7089c45d88b707d2231402d8b1b1c1d07763fb822703ba220c45d88b7116a231428483150ded07763d5879f0fee089c13d8a9912e607741898b1505362a2c01f875510e21c7439b821e83bb225c4ae88fa830f1a7c25784b70936061c2e087111f621c540ee821b844e207443583e91516082e44b8b4511d507763ea87f70fa2178c48f918b1e39061e34f84af096e12ec25c8fbd0d821af41ee81dd0e221c4c38a8227030e141c04780a51b0a48645ef81c1221a21ac437876d0f5620841f48e7518fd070610d8896830f1c5400d86d50da2082c35181870d0a46c40be81f104ea199c0148430830f07043ea8227123e09dc1328189030e083c3de42779136220c23488b484cb0c4c4a1420b8e2a1a647fa41dd9f7a1b0435e84f70b8600ec105870f0db21b7462681dd0591082e25784b70b86165424d87150e0a089c10582771e3a09945e64277912e231477c88fa84cb3be480b423184ca061c118827684173ef41058f7e8fbf1a5c7cb469f8fbe04e46c38b23097612e427e85c30e0a1a7a3f0c1b71e511f7e3ef87070fc212dc2578715044e1c2425d891f0f7a40a41ad83d9014a141a3dec90d221a21ac43787f710420fa43de88f31b12223a3f0c6bd0da213e430d47dfa1320eec25b84af0ca23fd23eecda3111d1f463e888f68fab224448788f50f4a23943e7855d146a2d122e3c5c723a91f4644989111b4623023e7c891121e328445f47bf8e2a0eea3dec8cf119622146d188b28f770a3c7e284c68f7317bc6df8b8f029e311c0c646518dde2edc32847a78b3623c23d2c90f093e23d23cac49f11e51e1e452849f11410746280850503a2053479e84e28f0b240410984a512191df62cd8ad88ef734b46c147718e1e053c38642198cae0864479476f85860aba082c1050a411dae46588ef20721fd20acc5110c720f444a6848302b105be2f3880902de1812263c4c70c351da619f8d4b193e356a284c15d0a111d9e56988430bfd1d8644786390d5e24043aec51107a2282400c84108eaf0cac377447388e6295a008c013121a1c54008474b917231bc2d08013118d1d1e5e08edc8dc302542a345b38b2e2d6203fc07f13ad10462d984110a02141c01b8f528c6f18dc2c5469b9cda14c2328c6ed194a1bba03cc079001914ae2958b448bff18dc5cb45e98e2a1c4438792190b6f120c0c6406780ce1bb22d2c2c51f41162e5cb8873129d14f631d898e8a1336c45a24183a05a34cc0c19008898b11fc0a6803a88f30a2c17b446f8d7a198c23e866682270a2c23c81130bde1b0c2578fbd0d42083c51f846f055d11e61458039041a34cc17882631b0a11e415982af1efe2d8436184c5033217d4286802918c6150c21844c580720a2c5b086c30a0a06642fa8e51005210c46314479851634cc0268a3f095e30b45b0800c82270a2c23c82ad055e3b2417882f7028e044c01d4479851611bc764820f05663ef436185f5001a43a402682f308f200ec0a785e90ca111e601b83630b823bc436a850288df0bc417b858d028e361401d85c10d2e3bc436a85030a0e1af423c8668822701340898a3f01ea14342db8f3e88bf)))) (q (q (ReplayFast.packedGroup 6 0x10bc1eb8061035501e603c90a88edb1db469985530aae11ec01d476d81de25e239ac6270e691da636084de8b5f1a1c2d78b1e8633158418c44898b32157c24485d68e1b1c34387835918c11d862a188d08ea705743a3c49308d1099645f889b0dea18ac13246b18c161ac237bcf3d220e0e9c27146b187ae1732357c11f05e9099613288be8d4b098c860435da07e0d7450f869d0c4516b6446806b11e1024e25285ad012613c2067cc6119a206bc01d405785820562028c05700a2033a204c3c9081115ae22b8e82863715ac18d46a384f627cc544469f879e2192326c64d12351a5650f86208b6b165c60042158506085209bc5b5026d1a1664091f08cf7166c3a741458cf60514003467ba26e051407a462997da198a30bd0990f71182605f8b5f027d17ae61790788bc718246e245d18a363ae22e7c5171909169e2d3914a817318e425b80b88b9b3e9436145b38aba16ca2e4c51b0dbd16f643590a68b1724f405842bd8d6e17f415e45858e2a19422a7c5111412006431c841187a210420fbc66b005f127c29a8531090e0374017841c825f169c09785d881f70a043928aa30ea203ec0fb454d829a3eea2a4c7150e1d13fe07286c289db026427644cd97721332195c4e9065512e67d28d30872312e41c844f98d82185a25ac0eb13fd0a367de90ea847712c411d41ed851a07b207cc69115dd039625980f8801b039400640eb81d6003203bc077001901d603a800c809f013c006405580aa0032028c051001903e625a800c809b0134006405780ae003201ec03d0019002600480f881eb002407a40a78012029a003c00701e9029600380a4899b22a44488a0111c912fe1e685130a0d12ee2ae85d0895324542cb890888b30d043a844238b2e124c56985dd0ac20d7a20fc5610a89104e3148d6284af221c12b8afa87fb1f3c47a43e3868a24d21c8cc610a010d7e0ae8896865b25fc053432ba1fa13c454790d085571eac5288c9b151e18ba14ac339140d0a4e484890308262332147c8fb11e2232c503888884c32164616800c84bf234c48788a9112209c43b442578b362232123ce851841090634a803b0d2629d203ec121177615fc03e822d0b7908ee040858109c104fe00e84cd027d08d68638f6684632bd453441e98a361b720ddc7150db1027e31c8cf50172027c6c1419f9b06182c04f850482eb053c4a540e980e603a20acc0831b8504f628b9052821b056c2ee40e98e2e330a05fc51b058e37ba05cc159144902267fa80538172014c4b28089017e0ca407481970586408415a828f1f6903ce3688a4881d302e405880bf0026067c04488f301e61d8449040df851a1eea05fc08902e9027644988f719fa2302044c0df00a6259405c80b1017e0ca404486bf2226360a044c05312ca02fc19480b90162037c04e8bb101121b0c5aa8fa5217e03a428a8fc50a0214fc0d540e98172004c044819f01d203ce009823481d302e40298965017e0ca404e8013033e161405886c31f4a156c04480df01d20ad4086823b071a18ec1308921075e08c4079410d80be16546189087021a18ec30d8921075e03cc4b88900821b30c4843859500be248476680f314ae188c43e83af104225c457d88de81d302e405f805312ca0ca404e8b550d86037c04485851e5a065c152801d1b86145461480df00a602242c180b90162004c0cf86d101d23c145b88559027a041204ec6c1097a12fc04e8195001903ce4778d6f0b4211ca05fc089017202c42fd8013033e02fc0e289210026246c78688bd11a20e346f888790f56397443b87b50f3e0bf458a824105a9037e04480130172067c16382c5017f0e34649810d20b9014e00980b9033e014c05f80b10a7a022411a40bf81722cac00980b9033e234405c8053011202c405f8013033e2484294838d123606ec31d83fd11e6238c0f48901203a124c1c8874710ee2b6423983af0762026404b87b50bc217ac2b8856d04c2037c45e80371cca46e45aa80f283770a0446840bf8026014c04480b9033e02fc27b410d91aa2274464867b1be221cc2ff40bf83762342044c0b90162004c0cf8b5f1da2411a029c0b90026067c044800902ea3e941c680bf058604344908bcb00a60354026824705f61dba029c0130172067c044817500123e9405f810d05862f2c25f80532031091e12388770f6a283c46588850d5e2332123cdf11edd043605c80b102ea02fc73882c30c76004c0cf808900123e9425f801b0a42095c2a980d5009a1dbc17d838d124204346f8891a821b21dc3da8a0f11a102fe0448175097e2d5400980b9033e02c411a8639017e23cc3b0890b071e043211ac8d1124206ee4718a79133e162c45340538172022400984bf033e023c02985530b2a234459d892082eb02e4009819f1671022605c80b11b0605d4009819f011206ec37981150aaa155c25b84bd1862003484387e1208d06ee00980b9033e02240588d8302ea411c05c80b10c76004c0cf8b7d16f61b0c0dd8f9904be06dc3528f28811346e40ba80b90162004c0cf8b7d0112003425e8f0a811302e40448175017202c40058013033e2df48058f93005608d45f5863908b2125c6208037159508d605c80b10026067c5be85f316f60e3447983e3046a00dc1d68aca846b09841d78231872224020ddc013006a30c45654175817202c4009819f0de6) (ReplayFast.packedGroup 6 0x186c1d78013190213bc528881d1dd5070631d85ef0d22046c0fd861d036e016c0d0861b075e004c44781c11212245425484a50b6a151414488c5044e23440728b5a8383004c0e0890c841714c420a80f88383223c31d86910bde18740fd81b700b615842a289008237186c234831280b717bc348861b0026046c0788d511f7a31847db8fe107b225f419b83610a2a23441c5909d044e070413c830300b6082c6f5828f0fee087c24f85ac86a31af41a846799dae064c07246578bea2d6a329c59b0df1191e1cf84de8a9b0e7c27144f78bde0f5c31185010a9a1412210c4210cc90e2e3618fbd071630141ed4445858e020c6d58e77127a138c2238444889710bc6948646843b3afc0de410393d2040c501890c831f040c4f486e5031d040e08184f682eb0eb40ba418f844e2cb2081c9e91516112c3da833f1486040c13e821d0f3a45a43a4877f134e05a43c8818e86f30de466e44cf8e761cf43b98743087e112409a84ce8c9f0e7c75c84e28c9b30b483c448d891a16642eb460d86ee1072305cd29031a154225dc59d0975128627084e309420e9a2dfc72b0e8a1de439283770269038e7cc8123023e038c21790a88a8301dc2714521801617dc0c043e39f3243242ab91bd0ed909a6490871707c6089c2908b07123e23cc32b888f14ae0d140ae82688a430f8c63382271242148431c8901123e182c1fb8f11205e017c447828b05f60b14157452187c6319c113892111e6240452b83f710f221f444787f714a2208428e85be87c71c5c49080b10c722d7c2908cf907c619dc66585ef0a82030430e43e392420f8c2a188d1071a299443f873706060f521f1c89707c6242437d809510f2151c3d5891515621d82305cc6712322c9c113818510f21fdc26588f28b7f2b541ca85d71b32354a2a0cf990d85148655b8fa489f712cc27084df01023e0a23fc0bb060d116e257850d191a14140a686f686bf01dc270433b828e001a101c28b189209820c0c6630cce11f4218409d807200d40c6858e802319dc008809d033e06047fa899f173606ec2a487150a2e053c0c68039075a3da42f981bd00ce080a189cb9b02ea15220c0c677002202740cf899f06763eac33b8011013a067c4cf833b123e3ebc33b809d133e004c008847f06be0c4c00985970ac22b4c40e881b14a227a440284f109de116c29a808f075e0354310861b184e060445e86bd0d7e01d4854435f88fe267c009819f0cee004404e833b09f623ac254889706be1d1a27dc99f00260c4c4cf80130b2e1584335854088ff19dc008809d033e267c19d80131f56129418989148677004c3628b9b0376152438a8595066e053c0c6803908fe0eb410186210bc217cc02581a1037a07e4290833b0d720ae43d7882109f615ae25284fd91be2af444544fb974e2af4446433b8a42240427d833b0ea62e9a27dc88304f6366c72e433b86761d4c45a446988fe2e6a231d0a710de20843358b7e87b3186c1ec85030e26052c4a5419f833e3fd20f0c4af0a1a2eac2b584e2833f027466580110cee248408dc1bb0e2a2e6c2a48771145213ec34a409d9996004433b87bd10ea1ee438a85490db60cdc08d867908c6067c661870d11a20784161809c833f046c33c8905023619e42318ccb0f7a004c488867710ea1ee45cd859500221c5436c84690a2e067c2ae854088d3332c3de811b0cf2118c306801312221294449867710ea1ee45cd8595195e11a2231c11b19961ef443a80110f721c5436c80130a2a146c28e87cf0f75046e66587bd0cee21d43dc8b9b0b2a004438a86d90026248c487811b14c2146c28e8e57033e1e943dd827b0aba2bec40e86531035046e66587bd10ea00443dc87150db219dc2a483371736165436d87711122046c02582c3040622a40c683530a221f2441085be8237224466587bd0026243c33b88750f72152419b87151cae046c386833b1205046e72b8ccb0f7a19dc00888750f721c5444886d90a920cdc5cd859511a240ec67e87c911ea208428b811a88b72a2c3358c3c86bb34ec6a542a98be217cc83c42a78c16435a0f0c2a70cf2078458382fd118100460088158854f19e44558aff1125078633c9158833f375447a411b8b7e19e45ed40119fea19dc4cf81e10e2a1c3446882811fea19dc4cf85491736078463087150e1a1dc40cf82a906ba17c435f8c4b0c760a9c08d9079002223ca153cff50cee267c2a48b9b03c2318438a870d0ee2067c154835d0d7e312c583875711a218e419b8595054e292471d82fb0d5a0dac3e187c90f6a208416a864f17b50aa61eb84fd0c161732153c6d705520a9c1508f3d159e1b0c3058504833f3fd433b899f0a922e6c0f087150e1a170431d87711e1a1bb422d84af0a1a161c36e82c9033e118c271805f117a3fd446886770a920cdc17e8a1913ed116e38a80530ca1078631c81e111c50cee19d8b4083c3267c33b8ff50e2a1dc45cd818d03c2012c10141e19fea014c4868ff5133e19dc2a487150ee22e6c2ca863b031a116c48083371236229c90388bd0cfe193425281e105760ae46f980970346251455183b11749078625287af0fde208433781e11a6a32e44b047cf8cf2375448885b31209056648c86791235034e162851b01a605623decdb912511eee472867911cd1ee6493867912591ede28690328edf17bc5bd8fa501be)) (q (ReplayFast.packedGroup 6 0x15bc134818f121a150c25c88d1071a21c44f48a2b0e6e24041408ec3096e2efc447418f831e09a62b7887713d212e4134890c8973130c2a190a684d315bc490887d104203162cd8eea817302e449086e5098615bc13480c4831f352c49040b9898602e42a1890d0aee12e449040b98aee248426188d1031e21dc34f8f710b36243405880890bde02e234fc5771242130c0c7887707fd15de26189211da215dc0588543011217bc46880b90ff224043fe888e8aef2434768863f124215bc37280b70e2e2b0205bc59b016e220a25cc56f0d3e2a2a1cec39d0fa619cc011448780b612e21cbc49f139627a4402857709921ba4335839702161d143a087250fce121a405c3390aba2d14284881905f627146a58e0112411e6619c8cfd117a238c1cdc339140e247c140855d093e2d14284881d1032208417f83010fee271426484cb1a9624841cb839b00c61c543a280b50e4a24642f3879883ef26dc1a9406980d2018c2ae815d093e1e2c75b844911a216fc3a0816500060a0c3b987e710161fe40fb480b85163ef436185e10f311ffe07c887483bb1e9c0ee406b917a223c17e82d11e1a23cc24f806b04aa273a3f7c11902c51f5607582f28d6319dc52f8010814b1ac425789cd0a0a053405242318462324232bc517179116e62188664897317bc348861d04b3198c0d3c259034d078e1e88c8d1f9616e438281e300310d9641888330fde1e3439b8364860f25f4145882d23020a267de865705110296052910709710b66257850d00263fd418386970d3200ec63082d9191a39a416588071d36110c6178b5b1e650c1e7fa8013060e1f54257850d08ae114416584e30cc230bc2fa90788fab39ec3ea472f8e5e07842fa85f700ed1cbe3978fe505b21f7a397c0130faa39a42288661223e1a5c630803b0142267201cc0390e251bde37b88de8b4316842cb872e8ff31fd480e89208feb004c640465990aa214c255895516950eae34083aa87a70f4c5e345bb966e0f442dd8658869f16242a082c18b0e2eec2bf8f851eea0d3a102c587177615fc102852080ff1af42704057802e0b0403f80568fd7081c71d47e1a30213fa3eec68712890c1e7348bab060e3f944a08ea6850f39a41438baa8fab12bc2868e6910c21642209caf114a2104a3e8c3530c561a543e04175971e05d46df427784ee3ef23e7c1ab21a900e601c803503191f1e2608c2e865f221c19788de8aab16542aa8c66850f0a1c18347bd8fb21d423ddca571992324216cc2d9060d1dc622b8d6d08b507d638585171af2087c0fa47538bd21c543a98eef0ee107660ad815503b11ee60418bbb0dd61e420cdc19b01c91ebe2e08cd085a706a4169429f895e0a7a221c02908851ea64718cbf0f8e17fa3c8c2c11fad1dfe83c84e08edb01cc16489e68ec300e43618ecd20fd10ce219890c8a9b153445c4753831a00ec83587108e93020c1608f65235d1d1e2f889748e7b1b0433c473b87ee1514397c9210e43004c486471d87ee2b8c4638561002622ea20fc891083e243a169c2d31a951b160a68a7e8d0b055472742358a32139a071c6c5114e08e45054021804212c4071857f23c234a2071cff5004212c421785f5046a34a2061c0c30176138a010c0ef01c62a0c86a91651b2a004c010814b09622d8485484d900ee140c25ac4691241038e01090d50962053c0a68c3b01c634a2010c4b121aa00dc010814f01de0be460884b481c703bc1798d95084e2f7c071802a8b47241c80685970026244a232c5a30cc5046e40289e9044e19ac37485350a6219cc338810106fa1194011811a82c324846338a5710f21eac52881850fee0754278808f10fa20840b08c550d0a157456989b911691a164878a8f11c1058649081610d090756633892111fe240c47788b91b4615741a28a991fbe222c0ea808f1146058616381608c5f18bc48146f7968a222a291c52311bd1b864b9871c8d730c447fb46ad9172129445d4695934a25543d446859232229c7ef88bc8a4f223c453852711c516d6746858c8b5b240c48786e1112111a623489008a9b0fdc4414533895221e2291c3f7110d12a65288c51111d11a61fb888e818b22f490388a7018a247a22ccb9308a214820ebc6db0dba144432241d39f4a188c0788ecd03ae074c15a43d9938a255452b872e848318f42f782408303009c0c043c39f4a0ab2189c1450a090a2603a91d90199087e7d286c10a32020c2a641c1937638c20ccc55d11dd03864808a9d111d00c61ad82f1040e0bcc070802b08722f5407585f506e6070406a8c0d1fc2004c093864b0cc21bbc33b8715043e1bcc2ad8bbb08aa115c361893709363ef4363885510a621744028a4f104200c4487890315a612342cb8e31078614cc63487d6806324dc5ea86c31f7a1b1c42a880509360bcc06a803111e228ec4774031926e2f543618fbd0d8e214c52788551396126c178820705e60354265805f0062384415781990a460b3c0ed86848333017c839819880631b1c42a89cb10ba20844298a4f12aa216c417880500620a2445c896b04f62f7424689490e420ae2018c8bb11fe2f744b5827b00621c9422c8b4a8513165c6bb421f8dde1c5448e41c1841e081c07580e1084a00aa08dc7ed0839016e0e0863b0d220b1c0fd85ef0c3a06dc02d80bf0236209c009822712021bd41c785ef0d22) (q (ReplayFast.packedGroup 6 0x1624160425197aa2f7c0a48115000d091e24182110b950426348810912d9067e0728647033d0916072864702f9087652787a10772358427a868309d9082e27d807680af146402b874883ff179c39241c7852246d20dfc86b10ca1eac4e286fd14e1067e07284df09c20e8c03d802a82fb03943bf41758042091486a90c905f236d48c141458afe051486a83e282df19fc4a241679f4a09820abc5ef02e904b627c812c828b15fc122412f8e4620f2096c42f0bde0d2c6f08c470706091c01d411b83620d0415c411390be1cdc4298955068601b41b6410784f621543ce829b10be1cdc42989551c0e2a645cf8745007e350a07fc27b1afd036e42e882110a6271409740b9816222243d38ed8811700ec2e585031e7a361427084e3066234ca03ac63f02ad01a61078bd512de1482031c00311e500e685e808a802b00fc15d400381fe0a5c01c80b90026243424f856f0006005447180631232455446890a707360c0c140886b10ca1fdc3aa87b3099617942f382d701b6035c03787270ebd018e24980750172004c48680ff0006005416188750516018c28a849f0ade1b9409685df02a60a242b481ed05f6017c54686e880c715bc372888f025a2d14471401580ea02e443a800301fe00e4009890d0ade1914539888f052a234408982fb0dd2071c43840038ade02e4009890d093e000c374886b0fee21c439b878901fe01d428880150b2a2f4450480390996017c2018919204e229c162862b0352041c158400381fe00542ca80750a222f4417d80b90026243424f856f0006018c265805f055e0b14447406380060c0c4688315062e03fc05c80750a222824009890d002a16742cc80390fe61fec4d289550e6e19c43a0874d23220d9c447891902ce2b244534003862a0c5c05c8015002624342ce856f02ba10f405c815d062a0c5c1818013121a00542ce8599093e15bc26584c900c6000c4088805037d000e24f856f0ce219ac39587410b7e1de43f38003083a04d200ac01501fe02e4009890d093e15bc570881d1036209441087f713d2201439b84cb00d2132200ac88f01fe046c14580b90026243416281450029059e16285150cee0c1c0cf41458ade1b940968afa802b03fc03a8a730c4a0b14583851502360a2c05c8039002624344718e35002a0bec2d282ad1d920bc423c87092052051425f40159232229c0d4902705a2127c2b786e910d6219443887f70f121f3439b81cd0a6a19cc00a8477099d053e20a8b928237234405c8013121a127c2b7811b15f6175c248814f10d621943fb87cd099214c469783770739053e46880b900261e04486411b92c6206a03ac03901fe1fe403a88d1052e2464128890080eb01d437280ff01720a2c3fc8039002624342b784c30236240c472841f15f609a4162881d05f60abc02f8166823701d401c814f1772130c37280b90ff2004c486849f0ade05f41348afb062a207440d8af102ce046c0b7839682fb01d4471414f80ea1b9407f80b905161fe4009890d0ade0b0c0968eea80eb21d40a780ff01720a2c3fc8013121a127c2b784c30c961f1c03a817d0416132c264805f072a0abc71d8e6f0052081c33284711e562e740ff420b8172004c3f98a4f00a1053e05c88750d321a5c01d835b0986004c07f87c70c960a2c3fc890d00ea05f460682f1029e1faa0bec2d1093e15bc17d83210dd210e4435886510de1fdc52887cd1042132c26485310a6a0c243cb8d0f06ee09720a7c7ef147e054405390e880eb130c05c801301fe1f1c325828b0a3a0b1471a884700be01d41b980b905a21fe4009890d093e15bc26587f313961fdc52787cd10362e0c2988535120219c4685825c822f0a5444040ff8172004c486803901fe13a445e849f0ade24649038e81046e3434435886510e201943d587550f9a1cdc2f285e715461c943b28777022e14d40a7806d06863f0a0a7c09b1cea010208bc7650b3216744a2809b1afd03fe05c8013121a1fe448088bd093e15bc6fe886b10ca21bc3fb8a510f9a20842658e2312d6389429a85d919ca063c09587551266010413f8c7a80a310cc4804039807201442b789010e76223a028c0b9029e21d410580b90072006402880ff0bf6004c48686f50d22045c369864b0ade1194436886f10e22d744108737096e123425d868f1f36464208bc0b90d2200e400c805101fe05f4078861b17c6045c7f0420b817200e400c80510ade42641dd846282fb02e401c80ff0dbe0b2406f88750d22198c4b6861d02fa3ef2028c6390a22104201cc0b9090e014405c8013121a127c2b784b9007218ec36988750d2217bc7f084650b2a21943e6820a807302e4028887500b61a442f78fe10c3618741d68039091e318201cc039043912e602880b91b7e21d2028c0b900a2121e31c848710e9014605c8051029f016c43a40518172053c383870900a221d408bc5ef022e18747e78ecd201605f47bf40518172053c38487070026243431d86d30da2007490288750bde1194438873700a2234476d88a680a3163c01d85ef01f2198c215820f00a2435a232c56f1c1e429c74082fb0516119225bc8e30bfe229a0a7c0b9029e2e3c43a414f829e02e425b8359007611ec3ff44b7829e40fc0c683e7a13221d2134c56f19de383a0c7cd5307ce2b4207fc5ef10e9010602080ff01b902e605c89210986) (ReplayFast.packedGroup 6 0x9d40f88c27028b240445e8527083d048e2e281508153208450d407f9282137c43184510cc101ee03a918100ee081c0728c2d09fe01fc1798123015205f426f819f1d0625bc03a918109fe17bc0918c2d06be01dc10380a9033e0a1c1ef80e509c243a403d84df1d06114c03f865f004208342a485c502c612140a8803a815301d48c08c2d02460d7c03f82f300ee13fc2f791c90cbe1784010890d041a143428b801b0152012c2a483e91c8a2fb449085550daa079c52b826510f221f413d8755104215aa054c075230230b403f80e50152060485440a98a1a1fe403a918100ee00844868c2d02460d7c103808f0152053438989210bc60fec1a58a56824701d403f82f305f646040728c2d00ee0084486820d040e156c0918bbb0056247c0a2803b031a42a40c1808f1e2606e43fc871312420d24374419d894a3694278418d80ee01d48c08207177601fc0728c2d0301051603a918100ee081c5dd807f05e6048c01580e5185a00dc0a281818bd606720a2c0e5031a42a203fc077230213fc2f785e101ca30b4010890d040e003402682e7005638ec0c1807f08ae1fe427185170a36051203fd18109fe17bc0728c2d009a01dc103800d0056060c1738e3b0bc20084486835f00fe145c3fc8145920222f42528c830655008610682070042346c7b3803b08f636d48a982ef164901de03a918100ee028c35f8d0921a9028e61690c905f101de03a918100ee028c09ecc2d009a0be2051c0a300ee01d48c080e50d7e0a2c86a8669070a137c28d8eb91a4a1aba051c07700ea04f48c08bfb0cc60c847c286bf0bea01340ce4077814601dc09ec4510cc901de03a80a31c9a01da051d18101ca04f427040778cc601d4015918101ca1afc6058591030101d603a82eb05da051c616807701ca432402684ff028a060405183f10b0e404c2dc40a380ea0bb403b80e505d630b402684ff028e05140c0800d2192028c2108590830301fc09ec4e50a2e3d6a051c07505da0bac616807701ca43240268147028a19942188b5308a2139203bc07505d630b41768b610bee12c40c0833a80eb0cdc03a813d00ee2d842fb820f0d4212bc045852117264604826846f0052113c2268677205225bc4908c671c361a9c381887910f61eac5ae80a3072e068430c8f4d1d9e03f645a85ff1135028e5b084af001626440db863b07b644b40e3851703b5022e107845880ef01d403b8c2d0bea0ba40458361028a19a41c4842b191a40a42e5408b80ee30b417482dd0bea01d4486833701160fc463389210dfa21dc40286f30ab6199c20a8531094a2402045c077185a0ba42fa8667123e01dc61682e90bea039409e8075121a0cdc1c2842b20522484045876909c6156c02f8415121a08dc45c86ad0b561a6c713408b9242247c168851b0ff21bf40df887d1042198c2b0854d0cee0c2418c80fc80ef039409e8075121a0cdc86a90d70146197c17b808b0406247c4b7843108f601da101c2fb01ca435c2f783e907e23e143758921089e0d7c82784e510f2017c599854c8117435407290d70146197c17b808b07d23e14375844f1cd1022e28690d501ca435c051865f05ee04f403a808b12de0d646308f2b0a01028e86a813d00ea243419b80a307e2247c101870900ef158448f825b00be43a403b8237133a22e43a586ad0e3a220a12dc91f01ca0cd2101c07501460fc448f835b0406039486b85ef21aa04f419b870d04b6156c16f8335a152023c5c288bc85bf156c48f87f9121a017c03b84d90dba0b247528237117e22e41b488b484b7243448f80e506be02a4854856100be0846903905b1bd622f2051c203011646745dd857b0de5022e80980e521aa04f403a8337123e028c108850d06c2022a108c90d12421fe40df856115161532051d0d501ca01dc1af90a90886052c19a80a28407039486b85ef028a0d6c108418d81ca060c054851b08ba0d7a0c1c50d0a3d04f603a890d0096247c19b813d0d7a126c07284af040619dc0a2835b12421bec43b8805172610543fc88690a6104f61458c2d16c22d6c2f590a9029604f40a28665040e0b7c71d41458fbe37ea09ec65f08f20c84228844f09c901d6009802106c601d412d84790642109c644407589622d840108013066e404c1b18dfb027a2a0c2ab842f21ae0d7c2f784b116c205140108013031a0a1c2868074827b004c49084b116c2051448f855b1ece462486b81830bde0bec3748c6310ca14fc4e286fd0ff214344ce850123b2201c03ac075059204f219ac12306690d7e072851b06bd03f62cd84a51c9621f43f885310a6a20842a385d90bae03f463c843b0ee61d021cdc8a30bfe237a1cbc1c723ae1bca0e3c5f7038d0dc648c862b114d0d2e43c887d14a220847128308869321ac4378a51104238b4184433180062f32188c54308190c3e0c28c54857f05541a4836c8573137c2e884e48497393c1b89191061e25820d9c339152e3484576402d85022154429885f197a20244aa8737094a12b415c8e9d15461d943c181b3005a2fe46ad809a8417082c253410b86220a6a037cb831a4e1d02021c24b0eb20054037810b1fed0056021801484971d8c3a6834d04960afa183c9d51716128c63b41cf8c6a073a181c08320e50b5e3798bfb040e2eea160c2bd09e50a2630186070bca0f0213fc66d0e8109a66ae874e84bb))))) (q (q (q (ReplayFast.packedGroup 6 0x295c43c80b721ae028c6e980748147150c02587ab12420b44132890d0146020205bc7ab121a17842f7826504f61d54051c49f17861e92045c069001a009c03b892100ca00847de804b05f60c9c04580a321ae17bc05c80b714ad02e67de91d901d502de43b88050a86243405b80d51aee02e445b40eb8a2a16c47f440b7a1aa3ef404690a9011e021c09440a39f0a17d42128b2f0d85022e17d8069001a009c03b892100ca012c045409180d2003401380771242019402586ed0dde034417d808b94ae150c168887f0e6e24341a2836b04e2226c3c3808080ef1c5411040698b2a01dc034892080ef00342a18cc080eb06f41eb84f70da2131a032c021004e3ef4274804b001a150c486855b0de61bb417d8f850e2a10e4490834500ca1bf437d8677075617bc36182e30cc5019643f873710f21eac3cf83450ac6157445b867504f6381c4cd829b057e1d0c3b2834c804f012c0068543121a01d4032855b0de61bb417d871512420d1452b887f0e6e009c1b582710aba2282013c1c5121a06640c2892114ae21e452887ab09e2025c04c887f0e6e1e7c2ae88b704f62c5422f8ecf004e05ac11e803280cb01d4006804b00ca034437687151242295c2a18185121a0b4443e8821010202dc57d8ed111690196006854300ca01dc38a8919195603e203bc07700ea00342a18185121a0b44490808184f6295c043845f15f221e443b81710f3e201429a8531008e04c41c087250eee010408580dc80ef012c45e406580ea00342a1804b117a09ec01387150dde0bec0324075801a150c2ca8c6700d32e6c38a8fd90e21019613d80270e2a019447940278bf62434490802709564412032c27b0bf606141b880651242009c45386810bca278a032c27b1202229c81381a919ee13ac032833706860d04589854b077e36a41b281a4804f319c0c2892102c2295c43c87f70f5629441fe81d51ba213c45598984804300342a1820f121a116437687151242166c0068543121a083c22c86ed0e2a24845c9841516c211bc8c084c1093617dc0258bbd10ee201429d80d517be413471486a50d4e00840c385111425008628a850707a20f72006c07500ee19dc006849b096224340728bdf01aa00841f889211aba0202010c075001a03942588069004e1fe400684b1121a01d40728bdf01aa094424d80770cee0084388892101031be443b8805029e14ea010c075001a03945ea831f004e1fe4258890d17be0454003803701aa12cc360849b0d7a2e4c20a853b101a2014528881b0042145c28d84d30daa1b441ed81ed05623acc30f832b080e0c22010c075001a03945ef80d50962243424d80270ff22e4c20a853b101a29445ea8115000e00dc5a9808b09ce020c028400d804e01dc33b807516c2020401090d521ae003486480eb0cb61f7c17880910ab60bec4908c670146161c1e3891e81473e142c8409180ee2d84040802101d61f7c490802706be11a2010c08100ea30b42fa82ef0cce0e140108e4d1a4500860408c2d05de17d43338385084a10545b080210516035415c890d004e01dc33b855b0b220fc44908c670a6e39b437c408180ea01dc09e8c2d16c20204051811d09c61394048851b0231024604883e8823b0e840be802a8233145c01080270ff217d41968c2d00ee19dc03a855b09ae1644212911f0f9e12041f08691124204740a98b3d0df102a627084e307421642051cb6100ea01dc09e8021010230b4145805f1d72146c051891f0152081c01583a109be156c10840a98bea0bd433389a1070a137a010c02112b5028e1f484fb01231bac5ec8bba810301d403b813d185a0a2c2fa8b61004e028c08f81210102046417a81750de60cb4106865d01520e7c48f8869012104763fc8677124217140a8803b0d261be42d689010a66238a054c07500ee04f461680270f9e2184240851707c200ec3488122814701d403b813d01460e1432e8e4d09c9028e012807500ee04f4616828b0bea2d840138667223e008417180a30a2e146c00d80a907e203e43ef8697123e0f840d58bed09ae04940a1871104ea1b5436881f1028902a6013807500ee04f42fa80a30a360cb45b086670042243461682e3223e19dc49085c518ce04743798125123e054c37c80a910f9047626b811d0f9e05444ca40a396c201d403b813d0bea199c0108025185a0a2c013886109c20e7c2ad8bbb0123247c4868e8110de2084026c90115a6238a013c07700ea12bc5b0804d004e003409e4027895e143443080270bea0e7c1c2838308b6447c282850104760e4405084830b9501362578b6100ee01d4051802b03060134048813da1aa2c2486b4091895e2d84051802b0306013403b8c2d0bea0e84212828b0f9e0f4c88f8c891d720f5c01d80a1133a0244123404d809a30b42fa84251ebd028e2578b610a1a01d410380a309be2eac09e817d8d7e43541c290c6814701d4257850d00f60c9410380290146365486a895b0b21028e03a84af0a1a01ec192820700522d8417280a30b2101ee10382f105ea1afc86a90c712b60e241894077a302039403b820700f61afc86a817d0a1a19844a0842510c200aa0bec07700f60bbc17190d505161afc03a91810042083410380e50cc225042128389085618a4015803b10c2145c28d832d05ae05f42e28151023a0464272417d923e006c38786d50da2) (ReplayFast.packedGroup 6 0x3446880d10169016e01b854f003600342f780fd058618ec10c805b03f61b0c1c689211f6609e430a40fd806e02942a780ab001a23443b7890d01be034638a89210b3623cc2ae80d081bf00dc3b7890d213202de1e288f2815700dc05280730a1a12bc304854f016e02ac2f786c303a2184c06f40b7814a02dc38a8921006e01cc304854f00a624342cd812f096d02de01b86090a9e12bc05b89e481a3253c43e80b99042022a01bc0371201029601b8901017218ec006891f014a248406880fd214e156c8f580611cd103f600688d110ca27144a7876f00210346490800d121a15842cd8f10814b034405c863b003a247c00180a501a623ca052c91f0172029436983e6814b004c05c863b01d612bc28680a48173247c001800d11a229cc07e82c3016a279c38b80b9111103f653980e70026243448f8561001a234408b84010f1503ae48f8003001a234419c828e81cf247c001800d11a2248438b86d919861edc68a888881a32d7c31c875d16be247c0018037001a2344477888b0b9e1c5c05cc013052a243201bc00d11a213a405c8037121a034448f822700061e2c435886f0f56208456988dd16be466a068c03709d202e406881850b42003410940d181a207e405c8b5f006e24342d080e7019220644e28d4b01d6185c49040e781a207e45af80b9006e243400688d102a603ac0738617190d03ae00888f311c615743b388a681cf034453181f9017213a45af82c5006e24342d086ed0c2e156c490847314ae183c6b78879011e1fdc8d0810481a302e42748b5f058a00dc0c2890d0b420034468871512420e3452b8ad909aa183c43c887d0bc20ebc04787ab104203240a98ca70c760c2a064c5dd0bb215746b740378172009c2d080131242295c43e882110f229443fb80b909d203445af80c900a646dc073849b1f3245bc25e84ef09e20ea41d7808f1322007407586d1174200dc24b83f881d73e644c8805322de1b042f78b5f0dbe0d4453e861b0c221a4c2bc90ca81cf014c2f791b716be212c3618fa5085e039c07581fb0896156c4b286eb216a46843c840eb89d2131c3b083af0c16354c2ad90b481cf014c21785ef1355034600989210b42295c43c8a510f5613a405c85a1001a23448cd8add111d032649085a109d2003446882c3058a0e3452b8281046221e443e887f17ca025404c87f70f5629444108737093a354c440810f15b238dc73f8cbf06fe0bfc07340b98172004c49084b10c12168427480890bde1b0c52b8fa510fa2084064855b0afe2bec38b85cf0a45032621784b11a5204b205cc6090b4213a40068784816f023415080b385521b0a055c4af0a1a17bc27b85cc814701cc2869052813f04fc5af81f481371c54040c00d0ca101de00688d1050239546488cdf193501a6034890100cf004c00684af0a1a019c0398077050e110c046812109ba16441658451185e17ac2fa8f3280ef01cc397406980ee01a203ac50d13ca330c6e582c300ea1dc416540778a1a3fd40398645037501d628684af09c239a423f828680d32414034805d801a0172033c50d095e19140dd89e70e5e023416490690bd501762f4903f0ea501460bb80b2809719e4222400d80ce248400683f100ed0036033892100260174028800d123223cc001891f009617a419b9015120232049038ef480cf0174480806700a22462033c067123e012c45e800d00a62434252805d00a20d1482788790f561bd4633827b21bd0176006801100ea019c48f804b00a62434028837100ba405448d88bd240e229c48c8af3204e06a48378e890e2a0504415883313ca375c0c58cbd0f1a0b24256871f039a02b46b2405d801a0174479807500a200340258543121a127c1b88011202a246445e827b13c6229a03ac07500e601da03ac8f30006247c068804b0a860144006901500ea1c546e586f105f622f4486849f0d46223a02ec331123d0146051809b001a0b4443a891f00a61bcc37788bd121a156c38a89210b36014448084a50101014602e800d10ea247c05186f30b0e1624377809b00a212bc2868f790156138c04f86390da61dc400e8dc2813f143425784e30eda027c0f083a70706131a055c05d095e3de428680a30de6161c00680530136137405b90d5069e02ac3b640b7895e17c41eb8c45139902ae153828c8147003443a891f00ba3e142c386ed0e2a24840088053121a01442cd86f910fe1cdc17d834507a9027604f81e28137012c03b409191022d04451408d8a1a12bc0c184e3074e0e0c22d408b8bae02ac2ec405180a201de48f8067801a21d2028c05d017e01cc033871512420034008805314ca21e4528805080cf0fa402ec8f30006247c03b871500ce01dc4798003123e1c5402e85950f7e0c4404e800d0022012c2a1890d037a1bbc1938daf011633cc00e88e3011a017c04880cb01921b5c480809b075e131c310877b0b6d026e2ae8d5314a2207402640918b2a127c04784c5029a3ea484f890109e20674401827b16ba03f2046c49f0aba2934265408b9b5e0b24621808d0db61b7431c810480ef23cc03ac003123e24840258543121a127c168855d0b36020445e40698cd6247a032c8b70cea1ae400a8b9f00e2018e3ad809a804301b41a1840e801b0084006802780c6247a010c00d0a86009c03b892100ca00847de804b00d2024404586f301a2)) (q (ReplayFast.packedGroup 6 0x184033807305b1019e4798053004e00dc02d80670b2a0b0c02e80610006247c38a8b9b1eba1bbc90c826315ad019e029803700b60b0c02e8061004e3fd438a8c73004e016c0088053006e0b0c02e806101123fd438a8ac10c4a23cc36e875701e600ac21c890d001a2344471849f09262bec40d881f100a2d746bb85311a5e1acc48d80d90832393a030c0a300c1017602d8027006e019c48f805d00fd019e013887480a7014c48f8003004e0034468801117fa019c490806d00ee0e341408af7060a06a4761888080ef019c01b80cc80cf00dc48c8053123e00dc001802700b62ff448f8013121a158400688d100d213a42d08369065d014e02d8027006e2ee4033805d09d22464034800d11a20a04008833900a606a434a8983107a17fc473405380a6243400688d111422204405889e80cf00344688281004e014c486805b006e0044490838d0b362bdc05b825f00ce0f640d482871032220444f855b1689016e02d806d806e246202dc02700da243402d8003123e004424f8037202a003446882810eaa21e403b8ac70e2a253c490407780da243402d849f004e00dc80a800d11a20a0435d87b123cd01b6013808880b714a40138037001a016c161870b179622240c28c6d0ed5016e453800d11a20ce400688d10502009c01b89730f5a20bc80a801106e22bf2013c05b11e600dc02d80b1121a01dc01380eb00da2b1c05880eb121a01b405780910b2a3d7456283371232223c3e888a68123157400688d1012222a4448833903ee2b82048c55d001a2344048881d1f361762057c00d11a22434490838d0b361bf412f809110f101b624f855d001a2344140871512420e342cd8ad907661bf443c887d0fee1eac41084cb09920a64648806d091a0054057837b1292224203bc037004e016c058890d111e01dc00688d1067215743cc891901221f1440e8353168a227a048c7ab23cd01de02d8027006e02c4075800d11a2243444488dd1ade0ce40ae81dd124201dc38a8a5b0a1101de2ad8aa9044d0186058890d001a234449080610b361574444833f02ba0e4c064406181622434490859b01a1016e01b805b004e1c2c0308091004e016c3858061006e0034645871512420e3403b904e8123003448f80cd002624342b085bd001a23443d58a510c5e450c04840cd8ff2019a030c02700b6145c03080859f4a2f441e486c51359018602d8517095e30bc1228027185a17ac2718085019a110c009806101cd03360068f4f1c75021600688d10502009c02d870b006e322c2bf8715121a248412f82d3114d016e013803700b6021403984af185e191404689e720d241e2042c05b19161c54013807f801a248401b838d0a46413c43c887d0f562084317901d095213f202dc05b004e021448f801300fe2432042c05b004e12d202dc05b006e279466182c30c89016e02d871680cf2484006838d00cd01de57a807680cf2a4403b405b923e009c01b800d11a2004c486805b0586019c19782930ff2108c25282ab1039016e01b805b019a143404240cd801a1b7c32281970326039405c84e309c2341c22b904281730a94326408580262434013891f00ff1fe42b0800d00fd016e48f8013121a1584006802700b614343fc807fa14e02e4437405b8026009c01b800d00b61fbc04280cd055a019c35f86c11f4a0cb4004807f017b02f43ef40cd810a004c006904b05460ccc616822f0a4241e202dc2b1056a1b040664027801a0b1402d802701a6172428d808303d21c54062801d03be07b415a80e5019b412c25040c58106146c16285c901a6003410f84051b560ac47a884e6804f016c01b80c51da235e438a8026818b016c00980270e2a2c1c640805b004e1c54376855b160e004c01b890d123224041b488e2818323d463682b6813f056c342405b924200dc02d858b1da224342cd8a5710f221f45288821013e0294055c8f30aba3baa052c0831b9207b43dc80e522b9027e49080370b1624342cd8ed1058a247c82980030a2a146c187405b80b600dc38b8d7880b700341c6803700b62484162809f209e02c443c887d121a319c3fb87ab104223cc480855d15f6183c55f85d9201e023c02f81530a3a033202dc00d11a22484162803714e62c1c28a8717071a191404f8281016224342cd8a5710ee1ed440288f30aba127c2988ad9082a178461986610cce120c5e881f31d922aac16a4037801a029401b805b0cee00442f780c10c7603141628b070e2a02ac1c68921121a166c52b88770f6a198c00688d1050207cc0d38ec905aa3efc17d83c2818b029401b805b018218ec00880c501be1c54052803700b6030433b80110bde3544062863b01562434490859b11e61574068cb010115030633b80110bde354435880f10c3a3e94060838a816f24342cd800d11a21be443e8821016e15745cc8256818b12bc286854f109602340e883d720f102ae3b7805280b700dc052800d11a202ac02d8b0716be14f438a8921129e21f441080b50ede243405b855d018902de46e8637114102d602988f311c624342ae831c80b702ac01b80a50a9e016c029890d016a034405b892102721bbc19b82fb04aa03f44718053121a0034468880b111d03f6444850911b902de01b86f5016d0346029890d001a234438a8921067e166c3808873096d02d6052805b00a6243401b854f0156) (q (ReplayFast.packedGroup 6 0x54607e8104829f01fc1f4414d80fe322a0a4c66f04fd051623c8d3300a1050e2b884da8283052407b413f95b601aa09ec5f321ad012640287b51a5e035c0244139876a04c6337866d02b607643a1816e821b18cc367885d104229040aa87310ab6124c08687211972217c39b8853149e216c5ae86f51c620ed48b5868f049a3a62097c44102aa17542e989450a621fa4306412d87821f5c3ed8aa3035a1cb2094c7af015e40a47c282d6824b3ef413b902917a9048e2528734813f124c6c886b304da04941db81230b3a1d4439f8129013e0574224918e8253177c75a85631c9d049624986b304da088c6c883ed07d6112461b8a410bbe16742cc856312c1048e24985dd1972027a08fcd0f195103462cb80d0823b12bc0e8404b8aea012a042c50b010900262948008800f14a400340f58a5203d208cc529086d045e2948434822b14a421840f78a5203da087c5571219042e2a8890c820b154c48640fda1922432079c57d121903c62c0890c81df03bc48640ed8afe2432075c583121903a6216890c81cf10bc48640df884e243206ccf991219034e258890c801717c400583d7098d03462ae818e805f159401740cf8d7e074a066c6b70dc1021610f8084819316ec65b40c58966193a033c33d00cd030687f8060817f03942a0402980523fca01bc5c1006d02de2fa83d2816b12bc06740b18a161022057c5871af902ae148825c8153156448640038006168a052c0030c61028e00183a4813b000c0f7409b800608e204cc00322cd02460018f7a811b000c803408980062c32040c003059d01fe001871880ef000c38d4075800623a2039c0030a4901b6001890680d7000c461406980062252033c00312490196001864080c3000c48e405d8006192202dc0030c85014e001893680970c5c0ad8b1c80733e6c2ef4037879a144c28040338072186a013cc610e122fda006c00d1929008613d86591201007686a87d48027000c38d8dbe8023000c25784e3055e0acc1c3817b032e4764167400d9faa115c1818ed71e6a0c847a84003804200440138921006e003405682c70066247c00188ef017e195c034400d806e0074008800d11a2009c4908013121a012c17e83390042222c3f28b9f02ba1f0c3e481b30206208448f87151d4a237c29584fc806f014c00688d1067200dc3d58c65004e2484009890d094a0074786805b0eaa17f448c405b8b422002029c00d11a20ce401b87ab18ca068401389210026243425285a114a2008400e8f0d0c762d8a01bc00d0096234419c87c51a6e223c0138921001a012c46882fd0026243443589bf123e1c5419c87c51a6e00cc2d0881d00423b446e480aa80670044445801d0026008438a8dc90101009e025800d11a20bf419c8021038a004400e8f0d120240741fb8a6904622be4447887910ee21fc04c809714a21ed439b82d5047a05b476888e300661a042094021806e007445e800d11a20bf40108cbf114d0086013800d11a2004401087c30f92040c410891f0e2a173c48086ed0b42156c77540279232009c03b891e804f003446887150dde0bec68b4021804e008448f4027806e004c030890c804300dc00980528023009c2fd8021003a016c03287150022075c32282c90a2a06ea008c06500b6017400e800d11a2004401385fb016201ac4864065801a234400880270bf602c4274801d123e089c001914102f20ce445b886b10e208dc3d5873719c2019202ec7151b95016e00880270bf602c448680211242166c52b887d104202aa013c919004e00dc01380110026243402d90990e2a018448f405b8026004400e800d0b0a3fd2013c00d003a0044013853d1671009e0088013004e14f407540278026014c008c02109d200442fd8069004e01cc38b8074804f00344688011004213a42fd8069004d0046008804b803a22f2008c011114e00344688339095e1434010801d1e1a01cc48f810313be2484009890d0ac208dc02f804b0119004648c800d11a20bf419c8021199a1f143e187c10f56040c4e2891f0f761ea4490821b0021008602e805b00ce246400e802100b601b402e8067001a01dc48f807f14b6394a03fc021001a43344684077803a003446891411a2d01b600e802100ba016c033800d11a20ce4009890d0e2a247c784856101da229a033c4af013a173a02dc02100ba004c486805b00c300344688339003a000c2b088b701da2282010c00d11a20174009890d0dea13a400e8f0d0b8e247c00191410ac226fc43588710f3e1eac39b8061067222dc14d802100c90186006805d0dea171c00e891f2282004c48689bf10e21cdc43587ab0f3e18fc2888f0d11a212bc7698eff134e0a6c0c483391cba39d462c805f0342023c13384e307ea26b202ec01d001a2344649805d0c7e03a202ec00d003a23443718c9280b7247c029c01d0135012e05f8918806f00344688027992600760298037003a009c0fa80c4804f014c01b801d1da235e40139015001a2344058890d11e6000c24f891f0e2a1df4490401d806e0074058890d00961574479404b91c6009c00e8037016224347fa8011001a234402589210b361bfc43e88210169012e01b801d01622434029871512322c1c06085b31201007602982c501a6172428d8083127a00740ef81ed014a012c15a80e51f4a111c0544053806e016c02982c300ba) (ReplayFast.packedGroup 6 0x25841da88e280671c842cb88c9043a043200cd155192a240402d809d0d9e217c39b836d10a6293c42d8b5d0e4238c40aa88e30272246a008c48b0b321772005c00706460bec030915500161b2a007c6cf0017217c39b8f9b06d9002644c88db1562242a003c0610016001c00480830a32087c159830303123b240a687210de6156c5dd85890b0e066c0ca84e312da0e7c0078037016a045488d400f81361c84367885510a620144aa8a4f001e326c712808f2152035451e400f81361b3c42d8733006211e40af8feb0196003c4539027039d002600386f3191608142c481630b0e2eec076855b0016018400880f901461afc13c8fa5010a0dcc004814d014e02f4331866103e608b4100842b07120ad401d8081024e2a4c02986cf10aa214c42e87b512aa293c410862f091a00645da83391d3a252402382da803322145a088cc8023001c37982050b0e002c030805f09b241e42fa814d239e004402c80851dbd00462fa8691079619f433186230c7a069a003c00b00c2006439080070106146410f80571d8a0624379855b1776066c10b819509c60e7c01e80331dbe00442fc403381361b3c42a885b10be246c48088a7204e20143998737094a28f42cb81cb08ee14c40d18a84800f001c00c87210016018401a86f31776161c0bd80a31f4a0e7c01981ab0e8e0ebc02980850d9e216c429882f12aa293c02e862e806700cc390405d9c622c6448240358d8202c407240078032002c3798bbb0b0e066c01a805d000e322a02ec0190de6066c2c3805f0016018401a805980a62da201ac7210552212c3619079051605dc019c11708f611f485040198016018400c821f06063b1476486f301da00cc49089bd13c100ce19b8bd30719006600580190de62eec0cd80330a16138c1cf8fa5014500ce379801901da156c030817b0d960e34429885d138a20844f080330a8a226200dc9bd0ca5006600d86f301da1374005806112420064029868b17ad006628584af07a20064154863d022100ce06283088037018436586f310a6271407680b31241002e03086f30ab603b45dd85870016053404e801b01060164050805d0d9e214c42e8955104200d435f828b006603da01ac0610de6053404e800b1776161c00d80a10d9e2174410885312aa020c02c819b01da156c4b680f70de62eec00d819b029a002c4b68061013a161c05086cf10b620bc041805900621f7c79185e11f71006e03886f300c2053404e86cf10ba2084429895510b61f8c3998b5d0b12058c00d800b17760814645819b01da156c0bd80a30d7e09e47d2800900e601f40328091006a070c045842901020ad40c4822d099a198c33b809f201d022e42989550456198c05e808f057620e40458e9d1191024635f8a7f0fbe4424121407d9f4a1afc34883d70cc60804067407380e6029c27180bd128101c603086f3029a0274367885d1042214c4aa801b001608142ad84d920f217d4038807d1dbe02e408e82a107ae0194129900f092600e2005c6f30336161c5dd855b00c20244041805900ba02ac7ea850f074e0e0c00585010b2a031c268885c81571bcc083809101062eec02c805d0b0e126404e819b0b1203b42ad80610d9e215442d885310ba20145ae8955149e208407a80f71096030c35f80ab098d030e4258083018636aa07bcc9b15a6403a061c6c31d0617c406190a901aa050407b81470e2619dc51e839a81eb00a47108a4920520d6c383870901ea046424280ab875e38c448040918de6156c030809d11c6223c367808b90ba20845a2407d80c21bcc04e86cf10ba2084076855b0116165c37b4071833616245dd80ed051602ac50b807d20f201c40488065038607ac115847917a60d6c07a40a385660654051417b8b0e2eec05580f8820f018437980ed013a248436783cf10a5028e05182b281f30a2c17080a3832e028a062c5970b36242a05dc8e31f362902059cdc51f01016e041805a81630acc1578193010102867ea850f1a0e0e9c1c1911b072100ce07c8691006500462858011136902263d78a17205231847e5920280e30a2c0598e1080230aa4008405b874608d202cc3290f21009600a8070802f217c39b86b9020d001e00387af015e125428584af002e016c04480b1004a05ec02c86eb0301016645e805f0b861ebc104806103062342012d0791b4e2ec200bc0af0a16005c0be8da7032e021405883c9185607941564007804a02bc3d784950a1612bc59b8503000e005c02b8f3f243205fa003c0610a1612bc2818501079243a4057800717a2369c0ca8090800f142c25785030a020f24874802500be1c8445e8d750306028405a800700b2234200bc025095e03140be85031aea43a400b80b5017606440da827303cd03161e480c5002e30aa0c1c27d0136482a0bec70518c212bc139862d02fa07f40bd4181895e02bc27086f322fa017c17d8f85117a0184468827d130e014c04d8b371f961a74316417d895e3184384870507e618b40bdc04f0f9505e60158bbb0f4613820bbc39f0e8d046622881188223044428041758be62d9a0b7c6bf0bea03f417b416d97ba180c30081b104d505ae34487dc82c32d241ab87dd0df103a62f7869301d1054e06f802a81d303a43304137894a392c1aa813708d611b43de40198a161e3c7ea83d1166e0064205845508ea12520a4c71f0291)))) (q (q (ReplayFast.packedGroup 6 0x216c32592070aba12ec4048c39099212340108005001e0272002c37b16ba1124727916b04961acc002812f02e205cc1a0824e8043301c347401d8d96007442e882110a6293c42a89cb01a2240200ac0170e42005401084e9002222f413d86cb10ba2084429895510aa272c24f891b0aba3e746d184bb197a08542468c390e4a2a8c3a88765069a03fa00ac003002e1c8400888bd11e6005448086cb10aa214c42e89cb149e208406840158006005c37a838f0022007445e401180c2005c01a864b0e42000c01388f322aa2344365849f0aba0a0442a885310ba3e7440489cb12aa208400a84c918ca12ec246803b06f205c40084027802e00d414b872100060c8c14580310fbe23cc2ae86cb093e215442d885310ba217c7ce89cb105e255452788210e6e132425d848d005a13a4386802700721c4c0298919066e005401d803706ea04b45a2804302d900ee35b837b1fdd00de00a89c30c0a010c4a4815d02860e64727836e805b157424f84c91f3a013448083e50b2e2d0401b8ce5005a047a01cc323051604944b64035802e1c8400188f312361b2c24f855d10aa216c429885d10be27544e58805042a2d744aa88210e6e132401c915511a200d400a8281197a052201cc7210aba123425d849f13aa017c48d8323051638440a280d50a7235dc20b841b0b2a3cec0288bd3066e00540028633092604c42ef403582b60c041b6402d8ada167a00fc49f1396201426580411aed007613d880e802f0184490801700a62ddc49080170d02246200bc9bd1242299449086890d0e19dc010801d0bde01fc365885510b6214c42e885f005a1e743f1895510421cdc1a28d4b003e22f49038ecf1c0e1ae40d080170c46027447183af09260fac2d38232805b0ffc4904021800623ca00ec061137a0074490401f8dde1bb40758da6803b332c5324019893e159c856401787a238e2007c62500a6002e1e88a5e800f03640a8400380c2002c0038003117a1c84261800f11a2246413e82fd00a61b244c3885510a6217c4aa873711a21e7454a827d22aa005c70380150199005e17e827d0f3a1ed42558809152a0a6c57682d5095a14bc06b852d02d22b9c393875f0089004639485ec801f001c00188bd0016234417e80110bde1c842618ea322aa005c2578edf0212015402789b5013a0064007401792021b2c2cb885d002e20842af8d3e80333364166829e802317ec003800b000622f439084c31e1a23448aa891b05fa1b2c071801110aa071435a87b5003e00b2008c2fd0d962154429885d0226005c3ce87b5042a32f44aa882109120a6c54c803f01f5002e0308011001603940b286bd00061c840038f8b0d96214c4aa8a4f003224649038e251c62046c3c94019841e3b8a008c0610016001c3658f8b0006126c42a80110032246448d9207109100663658853149e1c847188e250b2e2174410895510aa0f9416888bd0bf60122008c0610016000c04e87211f16238c2cb803480170184001800b002202bc28587af1f0a40a400c83e902522d8438287df0a020f2400e4019815e3e143d7850b0e4205e408b808921aa0e7c1e487ce8023000c04e80070d92008442f873710ba208442d87e316ba002c45e872111c6246404f81590022143c27483e916c2082c5dd85890b0e1bac103807b003240a405b80be8043001c001809d0d92217c39b885d1042214c4aa885b0fc621543ce800b117a1c8490388e309260044287803b0b2a1cc45208cb90ab6138426f805f072a0a744c383ef044a0d9c61b81c91cb9004647184931f3602ec01c80110b3a157c2b1824a801701844808007000622f439086cb10a6293c712800b1232214c52785a9094a255442a9207023637cc04b80210caa2022005c0070d96214c52780030e42129400584ef075e22f401e8e2510ba20844aa885507ca0b442fd80470093246c01b84a5100a481c6f98097042a32f463887250a761ddc06e40478d2217bc71e8a9304b100f60308003013a002c4718901006b1c84364885d1042214c5278e251c62216c5ae8123006900de0ad856314dd00d6520810d076a04ac098400b8fea000e490800304d20182001c061137a352c4bd8003001603b428584e1029e001c0829045035e3492005c6cb10a627146a580070d9621540a78853138a1ed4076800a804b039c0bb400b94ae16543a5912b020a0cfc8cc400180020df409940039242002c00184af00da001c035807501ca05946ae80d3013228ac30784d504f6025c43c887d10fe0ec43cf88210e6e1c947038cb90d721d12005c269000724840a78003001600dc261800709d2166c468833f00d60bf452b803506ba21e443b887f010e1eac0248737007e00946708062806f19ec005c007000603b40058595029e3c341c6803700d6234417e8a57133621e4034879f17ea0a7a01dc5010a060f5c09e91d8806f000c00380ed12f6002e00581050216143c6928d07014900d609f83cf0f35000e490808d0ab603b433d807500062c0a019c4e51a0e043a00ccd071d06199a005c0d31ab2042a003c061000e369c2c3800b00b6053404e8c950d9e216c417885306460bec00c864b006a00cc19c88cc80670ce40194035800e369c2c3800b192a240400382fb00c2369c2c3800b00b6053404e86cf10be1cdc1b6836b10a6293c390843902b60554718826d04de) (ReplayFast.packedGroup 5 0xc0c000404790960002022c0570001010639e8000805300a4000403f85c2000201ec321000100ae041800080370abc00040178516000200ac1930001003e000808301a614648d784e301e203cc1cf802b05c2065407e8028801b01e40004009801a0002001c02100060274060400390ea002439080030d9621544f490a70aca23ca001c00900061a442f7801701361b2442a89e90f6a429c46886e71f2a198a004c8750d96002442a89e923d50026000800f0036002402b809b01810026365885312aa0054004401b800617bc1e8850b095e044431280c0801f000400185ef001d005e000863d0bde1a4454981750796059a00ac853149e0c3400a400f81a6003c2e640138d9a2154429880912aa293c16040038042000c39080530d9221544f48561214d000e00180170026006c4e34003800624a446d86271ead000e001838d138d00ee8bd874d00dd00e614b8000806f0064110402f88ce00ba01ac9fd1a2100c62d78d10804f28f47128c7914dd009607880f30055000600080608007000c033401b800641c200cc00300ed005e00189268027000c49a400b8006164a000c003123e00040058721123224ec42a89e90ac23a02005c8bd000224640298921172a000c4e3891f1276214c4e286f9027621544f4867310b620bc5ae868d181e302433889610e8a08fc12487d9003100060008721003a17bc34880170026189404e861b00160ebc0e089008027000c0008721123e1584009401780060004390891f0ac2026c009d05b13dd0016001824106b6004a000c921117a005c0008021003a17bc0028625013a032448086a9181d0016364885510b6214c4f4810316ba27143398c0911a227f400288e309263ac4338801a800b1b2442989c5001e435400283550dfa2ef419b80fd05e60bec4f7857300372584093801e800b165459b901c800322f42fd8017004200942b0859b0e6219ac471891b000a240400d86890d0e1b2c4de885510a60c344028a4f0001009604d86c910aa27a418d86730d9221744108853138a19c43a185610b362f5c0b586ab0bb500064f0859b094a000471840218006247a00fc0e9226500760018ff48003000409b4017802e018200cce090511005e45e8003123e40cc4f640078216039c0034015910a233404a8e2c8023214c4e288550b3615741ab81610eea007a005c63d0015003e0698024800b18f42f780c88007018400880170006005445e87210d962154429885d12aa208400288f3093e481c48c855d0976123408d8c390ea212ac0ff8808800b1c843ca8691117a1c8437a88f30bf6007436588551396006442f873710ba20844298955100a)) (q (ReplayFast.packedGroup 4 0x4c1418285169a36a41368d8e803b297448c4019923221d400c88571241006601b8002801300240104011802e17bc34887e0801f240449085ab0e710026007802511e6002400c800305a20074014862502ae1b2c00889208053003c012802911e61b1c42a885310ba272c5278821005900a600c8003003a0884490867b004b1c844908003001e002400f81272066003c47986cb10aa214c42e885f139627144aa88210e6e2c3c01c400f80060024018809b001e005c00e85ef1ba615844f782fb009a3b24771858c801f000c007802b00120094077801e804b00a401280d3006500c60048003002e01140208049013a0bec01e89ef003a156c2b0801f01be03bc087401f803e0072013c01701a61b0a004c0090d96214c018885d1042293c42a880513d2000c1688561120228f401386e90b2e12940808779045214c421f872a80632714390910b1241002600c8003001200c411088748063158402989210b361b1c5b6804b01b60d1c33980308013002402984e90e422484479856f0d8e036c42a885310ba217c4e589c512aa208439b803988c202b41a286fb00860c1a004c0190006005c0158009053e336422b801d018e00f401f822110a63b2449089c50b6a352c2fb816e805b00e4016400184c20002026cec50001010e01c80428093) (q (ReplayFast.packedGroup 3 0x192c00c800b0012000404080130006005c00f8dd301de40cc4f782fb0b1a3034350820701b2001c00d80a90242054a005c8750002192c00c80030026003c06c8001002e007c077903313de0bec60682f3000e02a40a580df01ce0034005400f8bde005c00a81b72369000643a80230006005c0098001001d008e00180130bde009a000c5ef095e011c0004019803223ca00eceb50075006624f856500060b4436389ef14ce215418b831513962014705844900461cac3f68779026a0ddc0174013801219c4339888f1232006448086c710b6214c42f882f138a25545278737003a1c8425280930b52038404a82bd077a) (ReplayFast.packedGroup 2 0x184010800301360002001c0070002027443a8009000a000a003c6cb000e2482004c0530001001e42e882110a6271442a89e9141a2d2433989fd06ae00740ad80348003008443a800700021c843258018800f000c0008013002221d2000c8750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460609 : (runProg 6 (evenMask 217) (s2460609,get4 s2460609 0) p2460609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h50 h54 h56 h58 h59 h61 h64 h91 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2460609 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,Z1839,(R Z2615 u59 59)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z641 6),(R (R Z4125 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1484 32),(R Z2217 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z834 65),(R u1 Z1659 1),Z2362,Z3498⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3762,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),Z1881,(R Z2645 u123 123)⟩,⟨⟨Z507,Z4037,Z507,Z507⟩,Z1298,(R u57 Z2072 57),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z677 70),(R (R Z4152 u50 50) u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R Z2271 u112 112),Z3319⟩,⟨Z898,Z1724,(R u48 Z2388 48),Z3568⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3828,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R u6 Z1918 6),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z562,Z4058,Z562,Z562⟩,Z1415,Z2112,(R u121 Z2944 121)⟩,⟨(R u71 Z720 71),(R u32 (R u27 Z1539 27) 32),Z2306,Z3372⟩,⟨(R (R Z949 u67 67) u91 91),(R Z1768 u3 3),Z2425,Z3614⟩⟩,⟨⟨⟨Z424,Z3866,Z424,Z424⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,Z1457,(R Z2166 u122 122),(R Z3103 u123 123)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z1583 u91 91) u96 96),(R u48 Z2332 48),Z3420⟩,⟨Z994,(R Z1797 u67 67),Z2488,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1846,Z2621⟩,⟨⟨(R Z469 u66 66),Z4021,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1235 57),(R u48 Z2013 48),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z648 6),Z4130,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,(R Z2222 u123 123),Z3247⟩,⟨Z845,(R u65 Z1679 65),Z2374,Z3510⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3784,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u54 (R u6 Z1077 6) 54),Z1889,(R u56 Z2653 56)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4042,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1309,(R u57 Z2080 57),(R u56 (R u54 Z2860 54) 56)⟩,⟨⟨(R u7 Z688 7),Z4157,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,Z2276,Z3325⟩,⟨(R u27 Z907 27),(R (R Z1743 u66 66) u114 114),Z2393,Z3574⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3835,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u54 (R u6 Z1924 6) 54),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z727 71),(R u32 Z1544 32),Z2313,Z3378⟩,⟨Z954,Z1774,(R Z2431 u112 112),Z3618⟩⟩,⟨⟨⟨Z434,Z3875,Z434,Z434⟩,(R u32 Z1168 32),(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨Z616,Z4110,Z616,Z616⟩,Z1465,Z2170,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z798 1),(R u32 Z1595 32),Z2337,Z3427⟩,⟨Z999,Z1803,(R u57 Z2505 57),Z3663⟩⟩⟩,⟨⟨⟨⟨Z161,Z3741,Z161,Z161⟩,(R Z1051 u69 69),Z1850,Z2627⟩,⟨⟨(R u27 Z480 27),Z4026,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1260 121),(R u56 (R u48 Z2025 48) 56),Z2843⟩,⟨⟨(R u70 Z661 70),Z4135,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1493 32),Z2257,(R (R Z3260 u123 123) u125 125)⟩,⟨Z872,(R u65 Z1685 65),(R Z2379 u112 112),Z3519⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3791,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),(R Z1900 u69 69),Z2657⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,(R Z1319 u122 122),(R u121 Z2096 121),(R u56 Z2878 56)⟩,⟨⟨(R u7 Z697 7),Z4165,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1530 u96 96),(R Z2297 u61 61),Z3333⟩,⟨(R u27 Z916 27),Z1748,Z2398,Z3579⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3854,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R u54 Z2707 54)⟩,⟨⟨Z578,(R (R Z4083 u50 50) u114 114),Z578,Z578⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z3095⟩,⟨Z735,Z1549,(R Z2323 u125 125),Z3385⟩,⟨Z979,Z1780,(R u48 Z2439 48),Z3635⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3879,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z1988 71),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨Z625,Z4114,Z625,Z625⟩,(R Z1476 u125 125),(R (R Z2193 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z808 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2342 48),Z3439⟩,⟨Z1003,Z1827,(R u121 Z2528 121),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3758,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),Z1866,Z2639⟩,⟨⟨(R u27 Z493 27),Z4031,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2063 u72 72) u112 112) u120 120),Z2847⟩,⟨⟨(R u70 Z670 70),(R (R Z4147 u50 50) u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2264,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R (R Z894 u66 66) u114 114),Z1698,(R u48 Z2384 48),Z3540⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1905,Z2681⟩,⟨⟨Z555,Z4053,Z555,Z555⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2104 121),(R u57 Z2928 57)⟩,⟨(R u7 Z704 7),(R u32 (R u27 Z1535 27) 32),(R Z2301 u61 61),Z3341⟩,⟨Z931,Z1754,Z2420,Z3596⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3861,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R Z1952 u118 118),Z2738⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,(R Z1453 u61 61),Z2156,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u48 Z752 48),Z1575,(R Z2328 u125 125),Z3412⟩,⟨Z990,Z1789,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3645⟩⟩,⟨⟨⟨Z453,Z3883,Z453,Z453⟩,Z1216,(R u71 Z1997 71),(R u56 Z2807 56)⟩,⟨⟨(R Z631 u69 69),Z4120,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1480 u125 125),Z2198,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R u1 Z1649 1),Z2348,Z3446⟩,⟨Z1022,Z1833,(R Z2537 u114 114),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1035,Z1840,(R Z2616 u59 59)⟩,⟨⟨Z463,Z4016,Z463,Z463⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z642 6),Z4126,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1485 32),(R Z2219 u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z835 65),(R u65 Z1670 65),Z2363,Z3500⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3763,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u54 (R u6 Z1073 6) 54),Z1883,(R Z2646 u123 123)⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1301,(R u57 Z2074 57),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z679 70),Z4153,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R Z2272 u112 112),Z3320⟩,⟨(R u27 Z900 27),Z1730,(R u48 Z2389 48),Z3569⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3829,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R u6 Z1920 6),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z563,Z4060,Z563,Z563⟩,Z1416,Z2117,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z721 71),(R u32 (R u27 Z1540 27) 32),Z2307,Z3373⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1769 u3 3),Z2427,Z3615⟩⟩,⟨⟨⟨Z425,Z3868,Z425,Z425⟩,(R u71 Z1156 71),(R u7 Z1968 7),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z610,(R (R Z4106 u50 50) u114 114),Z610,Z610⟩,Z1459,(R Z2167 u122 122),(R Z3104 u122 122)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R (R Z1585 u91 91) u96 96),(R u48 Z2333 48),Z3422⟩,⟨Z996,(R Z1798 u67 67),(R u57 Z2499 57),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,Z1847,Z2623⟩,⟨⟨(R Z472 u66 66),Z4022,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1249 121),(R u48 Z2016 48),Z2817⟩,⟨⟨(R u6 Z650 6),Z4131,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,Z2251,Z3257⟩,⟨Z847,(R u65 Z1681 65),(R Z2376 u112 112),Z3512⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3786,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),Z1890,(R u56 Z2654 56)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z4043,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1312,(R u57 Z2081 57),(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u7 Z691 7),Z4159,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,Z2280,Z3327⟩,⟨(R u27 Z909 27),(R (R Z1744 u66 66) u114 114),Z2394,Z3575⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3837,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R u54 (R u6 Z1925 6) 54),Z2700⟩,⟨⟨Z575,Z4079,Z575,Z575⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2140 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z729 71),(R u27 Z1545 27),Z2315,Z3380⟩,⟨(R Z973 u28 28),Z1775,(R Z2432 u112 112),Z3619⟩⟩,⟨⟨⟨Z437,Z3876,Z437,Z437⟩,(R u56 Z1170 56),(R u7 Z1977 7),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,Z1466,Z2183,Z3200⟩,⟨(R u1 Z802 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2339,Z3432⟩,⟨Z1000,(R Z1820 u44 44),(R u57 Z2506 57),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3745,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),Z1851,Z2630⟩,⟨⟨Z481,Z4027,Z481,Z481⟩,(R u121 Z1261 121),(R u56 (R u48 Z2028 48) 56),Z2844⟩,⟨⟨(R u70 Z664 70),Z4137,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1494 32),Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨Z873,Z1687,(R Z2381 u112 112),Z3521⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3792,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R u56 Z2664 56)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4049,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1320 u122 122),(R u121 Z2098 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4166,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1531 u96 96),Z2298,Z3335⟩,⟨(R Z921 u3 3),Z1749,Z2399,Z3589⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2712⟩,⟨⟨Z579,Z4084,Z579,Z579⟩,Z1449,Z2147,Z3096⟩,⟨Z739,Z1550,(R Z2325 u125 125),Z3386⟩,⟨Z981,Z1783,(R u48 Z2444 48),Z3641⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3880,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1190,(R u71 Z1991 71),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R Z627 u69 69),(R (R Z4116 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),(R (R Z2194 u44 44) u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u1 Z811 1),Z1640,(R u48 Z2343 48),Z3441⟩,⟨Z1004,Z1828,(R u121 Z2529 121),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3759,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1869,(R Z2641 u123 123)⟩,⟨⟨(R Z496 u3 3),Z4032,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1292 u28 28) u58 58),Z2064,Z2849⟩,⟨⟨(R u70 Z673 70),(R (R Z4148 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2265,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨(R (R Z895 u66 66) u114 114),Z1704,(R u48 Z2385 48),Z3563⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3825,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),(R u6 Z1909 6),Z2682⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z706 7),(R u32 Z1536 32),(R Z2302 u61 61),Z3351⟩,⟨Z937,Z1757,Z2421,Z3602⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3862,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1150 71),Z1958,Z2739⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R Z1454 u61 61),Z2158,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1576,Z2329,Z3413⟩,⟨Z991,(R Z1794 u67 67),(R (R u48 Z2459 48) u64 64),Z3651⟩⟩,⟨⟨⟨Z454,Z3884,Z454,Z454⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1999 71),(R u56 Z2808 56)⟩,⟨⟨Z633,Z4121,Z633,Z633⟩,Z1481,Z2201,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),(R u1 Z1650 1),Z2354,Z3488⟩,⟨(R Z1027 u5 5),Z1834,Z2594,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3722,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1037,Z1841,(R Z2618 u59 59)⟩,⟨⟨Z466,Z4018,Z466,Z466⟩,(R u57 (R u27 Z1232 27) 57),Z2005,(R u56 Z2813 56)⟩,⟨⟨(R u6 Z644 6),Z4127,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R Z2220 u123 123),Z3245⟩,⟨(R u65 Z837 65),(R u65 Z1673 65),Z2365,Z3505⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3764,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1884,Z2647⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4039,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1303,(R u57 Z2076 57),(R Z2856 u120 120)⟩,⟨⟨Z682,Z4155,Z682,Z682⟩,Z1516,(R Z2274 u112 112),Z3321⟩,⟨Z902,(R Z1741 u66 66),(R u48 Z2390 48),Z3570⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3830,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R u54 (R u6 Z1921 6) 54),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,Z1417,Z2124,Z3052⟩,⟨(R u71 Z723 71),(R u32 (R u27 Z1541 27) 32),Z2309,Z3375⟩,⟨Z951,(R Z1772 u3 3),(R Z2429 u112 112),Z3616⟩⟩,⟨⟨⟨Z431,Z3873,Z431,Z431⟩,Z1158,(R u7 Z1971 7),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,Z1460,(R Z2168 u122 122),Z3158⟩,⟨Z792,(R Z1586 u91 91),Z2335,Z3424⟩,⟨Z997,Z1799,(R u57 Z2502 57),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3737,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1045,Z1848,Z2624⟩,⟨⟨(R Z473 u66 66),Z4023,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1251 121),(R u56 (R u48 Z2019 48) 56),Z2823⟩,⟨⟨(R u6 Z651 6),(R (R Z4133 u50 50) u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨Z856,(R u65 Z1682 65),(R Z2377 u112 112),Z3515⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3787,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1892,Z2655⟩,⟨⟨Z527,Z4045,Z527,Z527⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u7 Z694 7),Z4160,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1528 u96 96),Z2283,Z3328⟩,⟨Z911,(R (R Z1745 u66 66) u114 114),Z2395,Z3577⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3840,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R u54 Z2701 54)⟩,⟨⟨Z576,Z4080,Z576,Z576⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨(R u71 Z730 71),(R u27 Z1546 27),Z2317,Z3382⟩,⟨(R Z976 u28 28),Z1777,(R Z2433 u112 112),Z3620⟩⟩,⟨⟨⟨Z440,Z3877,Z440,Z440⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1978 7),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,Z1468,Z2188,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2340 48),Z3434⟩,⟨Z1001,(R Z1824 u44 44),(R Z2511 u50 50),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3749,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1055 u69 69),Z1852,Z2632⟩,⟨⟨(R u27 Z484 27),Z4029,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1263 u91 91),(R (R (R Z2061 u72 72) u112 112) u120 120),Z2845⟩,⟨⟨(R u70 Z667 70),Z4138,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1496 32),Z2259,Z3291⟩,⟨Z876,Z1693,Z2382,Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3803,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R Z1902 u69 69),(R u56 Z2665 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4051,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1321 u122 122),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z701 7),Z4167,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1533 u96 96),(R Z2299 u61 61),Z3337⟩,⟨Z925,Z1751,Z2401,Z3591⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3859,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2713⟩,⟨⟨Z580,Z4085,Z580,Z580⟩,(R Z1450 u61 61),Z2150,Z3097⟩,⟨(R u48 (R u32 Z749 32) 48),(R u27 Z1552 27),(R Z2326 u125 125),Z3388⟩,⟨Z985,Z1784,(R u48 Z2450 48),Z3642⟩⟩,⟨⟨⟨Z450,Z3881,Z450,Z450⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z1993 71),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R Z628 u69 69),Z4117,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),(R u48 Z2345 48),Z3443⟩,⟨Z1013,Z1829,(R u121 Z2531 121),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3760,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u54 (R u6 Z1067 6) 54),(R Z1875 u5 5),(R Z2642 u123 123)⟩,⟨⟨Z501,Z4034,Z501,Z501⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2067 57),Z2850⟩,⟨⟨(R u70 Z674 70),(R (R Z4150 u50 50) u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1506,Z2269,Z3317⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z1716 u2 2) u50 50),(R u48 Z2386 48),Z3564⟩⟩,⟨⟨⟨Z368,Z3826,Z368,Z368⟩,(R u7 Z1116 7),(R u6 Z1912 6),Z2683⟩,⟨⟨Z557,(R (R Z4056 u50 50) u114 114),Z557,Z557⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2107 121),(R u121 Z2942 121)⟩,⟨(R u71 Z714 71),(R u32 Z1537 32),Z2303,Z3352⟩,⟨(R (R Z945 u67 67) u91 91),Z1760,Z2422,Z3603⟩⟩,⟨⟨⟨Z417,Z3863,Z417,Z417⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2742⟩,⟨⟨(R Z601 u5 5),Z4102,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1455,Z2161,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1581 u91 91) u96 96),(R u48 Z2330 48),Z3415⟩,⟨Z992,(R Z1795 u67 67),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3652⟩⟩,⟨⟨⟨Z457,Z3885,Z457,Z457⟩,(R u57 Z1223 57),(R u71 Z2000 71),(R u56 Z2809 56)⟩,⟨⟨(R u6 Z635 6),Z4122,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1482 32),Z2207,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),Z2360,Z3491⟩,⟨Z1031,Z1835,Z2610,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z1845,(R Z2619 u59 59)⟩,⟨⟨(R Z468 u66 66),Z4020,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1234 57),Z2011,(R u56 Z2814 56)⟩,⟨⟨(R u6 Z647 6),Z4129,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R Z2221 u123 123),Z3246⟩,⟨Z840,(R u65 Z1676 65),Z2372,Z3508⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3773,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u54 (R u6 Z1076 6) 54),Z1886,(R u56 Z2652 56)⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z4041 u50 50) u114 114),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1307,(R u57 Z2078 57),(R Z2857 u120 120)⟩,⟨⟨Z686,Z4156,Z686,Z686⟩,Z1517,(R Z2275 u112 112),Z3323⟩,⟨(R u27 Z903 27),(R (R Z1742 u66 66) u114 114),(R u48 Z2392 48),Z3572⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3833,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u6 Z1923 6),(R Z2698 u120 120)⟩,⟨⟨Z569,Z4062,Z569,Z569⟩,Z1421,Z2135,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z726 71),(R u32 Z1543 32),Z2311,Z3376⟩,⟨Z952,Z1773,(R Z2430 u112 112),Z3617⟩⟩,⟨⟨⟨Z433,Z3874,Z433,Z433⟩,Z1163,(R u7 Z1973 7),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1462,(R Z2169 u122 122),(R u54 Z3178 54)⟩,⟨(R u1 Z795 1),(R u32 Z1590 32),Z2336,Z3425⟩,⟨Z998,Z1800,(R u57 Z2503 57),Z3661⟩⟩⟩,⟨⟨⟨⟨Z141,Z3739,Z141,Z141⟩,Z1048,Z1849,Z2626⟩,⟨⟨Z474,(R (R Z4025 u50 50) u114 114),Z474,Z474⟩,(R u121 Z1252 121),(R u48 Z2022 48),Z2832⟩,⟨⟨(R u6 Z653 6),Z4134,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1492 32),Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z868 u2 2) u50 50),(R u65 Z1684 65),(R Z2378 u112 112),Z3517⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3789,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1895,Z2656⟩,⟨⟨Z528,Z4046,Z528,Z528⟩,(R Z1318 u122 122),(R u121 Z2093 121),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z695 7),Z4161,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1529 u96 96),Z2289,Z3331⟩,⟨(R u27 Z913 27),Z1746,Z2396,Z3578⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3841,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1132,(R u70 Z1938 70),(R u54 Z2704 54)⟩,⟨⟨Z577,Z4081,Z577,Z577⟩,(R (R Z1426 u91 91) u96 96),(R Z2142 u58 58),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨(R u71 Z732 71),(R u27 Z1547 27),Z2320,Z3384⟩,⟨(R Z977 u28 28),Z1778,(R u48 Z2437 48),Z3632⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3878,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 (R u32 Z1178 32) 56),Z1979,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨Z622,Z4113,Z622,Z622⟩,Z1471,(R (R Z2191 u44 44) u59 59),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u1 Z806 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2341 48),Z3437⟩,⟨Z1002,(R Z1825 u44 44),(R u121 Z2525 121),Z3683⟩⟩⟩,⟨⟨⟨⟨Z187,Z3756,Z187,Z187⟩,Z1057,Z1860,Z2636⟩,⟨⟨(R u27 Z490 27),Z4030,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1269,(R (R (R Z2062 u72 72) u112 112) u120 120),Z2846⟩,⟨⟨(R u70 Z668 70),Z4139,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1497 32),Z2263,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z882,Z1695,(R u48 Z2383 48),Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3816,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1105 u118 118),(R Z1903 u69 69),(R u56 Z2666 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4052,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u27 Z1339 27),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨(R u7 Z703 7),Z1534,(R Z2300 u61 61),Z3339⟩,⟨Z928,Z1752,Z2419,Z3593⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3860,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1146 71),(R u70 Z1949 70),(R Z2726 u61 61)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,(R Z1451 u61 61),Z2154,Z3098⟩,⟨(R u32 Z751 32),(R u27 Z1553 27),(R Z2327 u125 125),Z3390⟩,⟨Z986,Z1786,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3644⟩⟩,⟨⟨⟨Z451,Z3882,Z451,Z451⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u71 Z1994 71),Z2806⟩,⟨⟨(R Z630 u69 69),Z4118,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1479 u125 125),Z2197,Z3231⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2346,Z3445⟩,⟨Z1019,Z1830,(R u121 Z2532 121),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3761,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),Z1880,(R Z2644 u123 123)⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,(R Z1294 u58 58),(R u57 Z2070 57),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z676 70),(R (R Z4151 u50 50) u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R Z2270 u112 112),Z3318⟩,⟨(R (R Z897 u66 66) u114 114),Z1721,(R u48 Z2387 48),Z3566⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3827,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R u54 (R u6 Z1915 6) 54),Z2693⟩,⟨⟨Z561,Z4057,Z561,Z561⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨(R u71 Z717 71),(R u32 Z1538 32),Z2304,Z3353⟩,⟨(R (R Z948 u67 67) u91 91),Z1763,Z2424,Z3613⟩⟩,⟨⟨⟨Z421,Z3864,Z421,Z421⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2745⟩,⟨⟨(R Z602 u5 5),Z4103,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1456,(R Z2164 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1582 u91 91) u96 96),(R u48 Z2331 48),Z3417⟩,⟨Z993,(R Z1796 u67 67),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3653⟩⟩,⟨⟨⟨Z459,Z3886,Z459,Z459⟩,(R u57 Z1225 57),(R u71 Z2002 71),(R u56 Z2810 56)⟩,⟨⟨(R u6 Z638 6),Z4123,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1483 32),Z2214,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R u1 Z1656 1),Z2361,Z3495⟩,⟨Z1032,Z1837,Z2613,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460609 ok2460609)
