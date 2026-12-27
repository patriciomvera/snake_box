import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 128655343566906) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 7181475939)) (node (node (lf 385031) (lf 3211591) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 61030076801067)) (node (node (lf 2080579607) (lf 15435874309) (lf 2080579607) (lf 2080579607)) (lf 11216124826914795126800) (lf 13758980293) (lf 69826572574799)) (node (node (lf 10537361557) (lf 1786001) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 52232641470535) (lf 2040039))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 14227767368) (lf 2751782947) (lf 2751782947)) (lf 140200551866543) (lf 55531914428452)) (node (node (lf 1187857) (lf 3178845) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 56630151028807) (lf 68727060930667)) (node (node (lf 13745439023113) (lf 10201653272) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 7449862223) (lf 140203907735783)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 136903762043033) (lf 2072701))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 136353669906516) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197728417) (lf 61029808136231)) (node (node (lf 3025491222364862709779) (lf 3342703) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12685025453) (lf 44535120453641) (lf 110016824881924623630434348)) (node (node (lf 7969714099905612644488) (lf 1785991) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 5436448841) (lf 9372026984762097385646)) (node (node (lf 106113677910173) (lf 12886278184) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 8389369885) (lf 8523726910))) (node (node (node (lf 630813) (lf 3211569) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 16913219708) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 136905372803303)) (node (node (lf 83418980840616371454885892) (lf 12080021509) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4058562945784431853606) (lf 129206509461699) (lf 139104127590605)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 4228276247) (lf 51132995625029) (lf 132507057856689)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 140202699612367) (lf 141304358969537)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 6913024067)) (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 486447590205374506)) (node (node (lf 5838725143) (lf 16107044869) (lf 5838725143) (lf 5838725143)) (lf 132503030849709) (lf 15906480325) (lf 61030076833839)) (node (node (lf 12684861589) (lf 15436226662) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 51682885648454) (lf 1892567))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 15435874376) (lf 6912548903) (lf 6912548903)) (lf 1144019871287689374) (lf 130307766132901)) (node (node (lf 663569) (lf 3195235) (lf 663569) (lf 663569)) (lf 7315234859) (lf 98530627489893313900199942) (lf 59930565189709)) (node (node (lf 252219172996694036) (lf 12080701492) (lf 252219172996694036) (lf 252219172996694036)) (lf 417827) (lf 16040730831) (lf 140203907735727)) (node (node (lf 10671579287) (lf 116558433779736) (lf 10671579287) (lf 10671579287)) (lf 279256166205636634) (lf 136354006220952) (lf 8389361724))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 125358687682646) (lf 22542605918217) (lf 22542605918217)) (lf 7121298999747529801888) (lf 56631426072614)) (node (node (lf 84672462880915) (lf 57349) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 40136872591368) (lf 132507057873101)) (node (node (lf 7969822190145161560200) (lf 15436144742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 101553901283135817486237712) (lf 62129789829200)) (node (node (lf 864779649745649808) (lf 14631108648) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860061) (lf 1826911) (lf 17249067247))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 128105521160329) (lf 131956697071716) (lf 128105521160329) (lf 128105521160329)) (lf 13624729795) (lf 132506789388457)) (node (node (lf 99516339626131) (lf 1572869) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 1053955576194228418) (lf 8855504637150434525356)) (node (node (lf 837756402579759250) (lf 12080783412) (lf 837756402579759250) (lf 837756402579759250)) (lf 34088618967062) (lf 50583239802948) (lf 132506789224625)) (node (node (lf 29139809902627) (lf 128654940913716) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 1144036915530088606) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 1786048) (lf 125906229469349) (lf 125906229469349)) (lf 8523341871) (lf 106993846205060452603936802)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 1026932878448541828) (lf 131407411765419)) (node (node (lf 118208171548823) (lf 16912449541) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 5436465223) (lf 69826438291503)) (node (node (lf 2214846487) (lf 16107315312) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 122610110881991) (lf 17249018073))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 16912449608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744829) (lf 129757943210148)) (node (node (lf 1712273) (lf 3244397) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 127007486173379) (lf 68727060930661)) (node (node (lf 119307280507017) (lf 1572999) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 14966972615) (lf 140203773485263)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 14899962010) (lf 140754468831420))) (node (node (node (lf 684626317392527492) (lf 3211559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 252227970163589156) (lf 136353804124246) (lf 252227970163589156) (lf 252227970163589156)) (lf 9445602264933327044768) (lf 15638257863)) (node (node (lf 46731190509587) (lf 139269) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 1486230763086635074) (lf 130307900350637)) (node (node (lf 10404224882845128286226) (lf 16107233392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 131955422757008) (lf 62129789599792)) (node (node (lf 2885984291) (lf 131952670539816) (lf 2885984291) (lf 2885984291)) (lf 11658900734477227950124) (lf 8523604047) (lf 141304358756543))) (node (node (node (lf 1679493) (lf 3277119) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 1080992019110461608)) (node (node (lf 117108525703317) (lf 14227767301) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 7315497035) (lf 1957999)) (node (node (lf 6241361947) (lf 1573009) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 29140078370853) (lf 139650057355316) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 6376005665) (lf 1157564758855909568)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 16107700336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405471) (lf 55531981545509)) (node (node (lf 1433759) (lf 3195219) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 1630279) (lf 129758144315562)) (node (node (lf 963857191877664902) (lf 1187847) (lf 963857191877664902) (lf 963857191877664902)) (lf 7084346957107568115856) (lf 6375989323) (lf 132507192090855)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 14967038103) (lf 16711884985))) (node (node (node (lf 188423) (lf 3195163) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 125358553464916) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 1892455)) (node (node (lf 5570207763) (lf 3211631) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 1035945575395639430) (lf 68727060930605)) (node (node (lf 119307817394325) (lf 14228185172) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286629) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 2214846493) (lf 138548666662936) (lf 2214846493) (lf 2214846493)) (lf 855787295844155546) (lf 6241820749) (lf 140754468831420))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 15436824678) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 1071984270166769830)) (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 120410282221763) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 16912539772) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 5839151171) (lf 132507192074417)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 12913288357382309134366) (lf 1153061708313116862))) (node (node (node (lf 918828892453732484) (lf 3227973) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438613270563) (lf 139653412798566) (lf 32438613270563) (lf 32438613270563)) (lf 46734412161093) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 1785861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 6241755205) (lf 62129856929839)) (node (node (lf 4093878293) (lf 14228267092) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 118761551593620) (lf 811059)) (node (node (lf 88253503491431971867082756) (lf 117660227125306) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 51683221176352) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 131953878499386) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 6778806339)) (node (node (lf 647175) (lf 3227975) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 136355548954736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 495455339820105802)) (node (node (lf 5838675991) (lf 15436128358) (lf 5838675991) (lf 5838675991)) (lf 11216124826914660876304) (lf 15906480331) (lf 69826572574767)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 52232641470487) (lf 2040023))) (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 14362001480) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 486444291670442020)) (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (lf 1417261) (lf 56630687899719) (lf 62129722712141)) (node (node (lf 18143619768329) (lf 11274616839) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 14027448523) (lf 132507192058063)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 136903762026649) (lf 68726792364093))) (node (node (node (lf 1368199) (lf 3244321) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 60480052543558)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 44535120437257) (lf 110016824881924623227781164)) (node (node (lf 7969822190145161576596) (lf 15301640199) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 106113677910169) (lf 11274879016) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504349) (lf 68725718556749) (lf 8523595838))) (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 17047437438) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 132506789404841)) (node (node (lf 86321931657363) (lf 12080685108) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 120407194820755) (lf 11274616849) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 51132995624981) (lf 141303419347121)) (node (node (lf 93469629776035) (lf 14631206964) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 140202699612319) (lf 141304358904001)))) (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 1572936) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 6913024035)) (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 139654620758136) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 495454789460115498)) (node (node (lf 84023517438318590189256710) (lf 16107217008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 1062963875027697860) (lf 69826438324303)) (node (node (lf 846764701413228692) (lf 15704342545) (lf 846764701413228692) (lf 846764701413228692)) (lf 136902151184565) (lf 51682885648406) (lf 139654621610198))) (node (node (node (lf 565253) (lf 3195157) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 15704342600) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287591070) (lf 128108474179749)) (node (node (lf 1187977) (lf 3309923) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 98531217785703672605851654) (lf 59930565189677)) (node (node (lf 252215324504653832) (lf 12482723847) (lf 252215324504653832) (lf 252215324504653832)) (lf 417811) (lf 13893198023) (lf 140203773485287)) (node (node (lf 12819095707) (lf 117657945423896) (lf 12819095707) (lf 12819095707)) (lf 270248416591036442) (lf 136354006204568) (lf 68726725247036))) (node (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 126458199326806) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 60480052314150)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 43985364631560) (lf 132507057873069)) (node (node (lf 1269787) (lf 15704342535) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 132505178595533) (lf 62129789829168)) (node (node (lf 864779649745617040) (lf 125355600674856) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570810925) (lf 6376054863) (lf 17249067231))) (node (node (node (lf 1679505) (lf 3309885) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 111063963566275) (lf 136904835899561)) (node (node (lf 117108525670547) (lf 1572997) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 981871590655615122) (lf 12482723857) (lf 981871590655615122) (lf 981871590655615122)) (lf 30789681332246) (lf 50583239802900) (lf 9445818464107210014928)) (node (node (lf 55528088969251) (lf 131953475846196) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 1144036915261587614) (lf 141303956250817)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 15302393956) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 1876069)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 129204361715875) (lf 1026937276495052932) (lf 130857723322570)) (node (node (lf 118208171532435) (lf 16912523388) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 14967054551) (lf 17249018041))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 17046683720) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 127558718357668)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 127008023044291) (lf 62129722662989)) (node (node (lf 119309428007063) (lf 589831) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 16040714439) (lf 140203773485231)) (node (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 122060489179290) (lf 17181941948))) (node (node (node (lf 756683911430455428) (lf 3227943) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 252224121671548936) (lf 138552827412566) (lf 252224121671548936) (lf 252224121671548936)) (lf 9445602263833815416992) (lf 15638257831)) (node (node (lf 46732801122323) (lf 1187845) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 113813212455107) (lf 139104127639757)) (node (node (lf 1270031589472165906) (lf 16643981319) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366442524820) (lf 5839167571) (lf 62129655382064)) (node (node (lf 3422855203) (lf 136350717116456) (lf 3422855203) (lf 3422855203)) (lf 11658900734477227884572) (lf 8523603999) (lf 17114718431))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 131956831289446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 1117020816129425576)) (node (node (lf 117110136316053) (lf 14228168788) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 5436448837) (lf 62129856929895)) (node (node (lf 2214830101) (lf 589841) (lf 2214830101) (lf 2214830101)) (lf 3825639465) (lf 14497259716) (lf 9445818464106941382832)) (node (node (lf 55528357437477) (lf 12886425658) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 6241787937) (lf 1157563659344281792)))) (node (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 16644571256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117051) (lf 59930162274341)) (node (node (lf 1695903) (lf 3227987) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 47833655337027) (lf 130857655943338)) (node (node (lf 963857191810515078) (lf 1105937) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855234388183685070992) (lf 7449731147) (lf 140203907735787)) (node (node (lf 4228112407) (lf 17046683665) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764056) (lf 999917878962077846) (lf 141303956185305))) (node (node (node (lf 319495) (lf 3244315) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 126458065109076) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728441) (lf 61029808365639)) (node (node (lf 1812127763) (lf 3244399) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 1035945575865442438) (lf 68726792429645)) (node (node (lf 119307280490633) (lf 14362001415) (lf 119307280490633) (lf 119307280490633)) (lf 31339638464533) (lf 5436465225) (lf 9372026984762366017710)) (node (node (lf 2214846489) (lf 139648178307096) (lf 2214846489) (lf 2214846489)) (lf 103366643761306) (lf 8389369941) (lf 2089087))) (node (node (node (lf 237573) (lf 3244331) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 15705260138) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 10201636888) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 129206375243971) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 17046683655) (lf 102814874558611) (lf 102814874558611)) (lf 4228325415) (lf 5839151123) (lf 141303419363537)) (node (node (lf 3615787041520735256611) (lf 12886376500) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187757) (lf 122610245099727) (lf 141304359002361))) (node (node (node (lf 253969) (lf 3293509) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 61030211084387)) (node (node (lf 7822230220957683957892) (lf 1785989) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62125695688745) (lf 7315497029) (lf 69826572574823)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 14295793812) (lf 679987)) (node (node (lf 88255274378863047984037892) (lf 14631256122) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 6308888608) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 136351925076026) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 6778806307)) (node (node (lf 385055) (lf 3293511) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 138554572243056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 495455339820105770)) (node (node (lf 47830836371475) (lf 15704342533) (lf 47830836371475) (lf 47830836371475)) (lf 97318524526761) (lf 14027432133) (lf 69826438324327)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 47834326425623) (lf 2089191))) (node (node (node (lf 73733) (lf 3293455) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 1785928) (lf 3154452519) (lf 3154452519)) (lf 864796144299262110) (lf 59380406452260)) (node (node (lf 270353) (lf 3162463) (lf 270353) (lf 270353)) (lf 3020251173) (lf 56630687883331) (lf 62129722712109)) (node (node (lf 31338296188951) (lf 11275395112) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 14027448519) (lf 132507192058031)) (node (node (lf 12819112095) (lf 12886147096) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 136354006221012) (lf 8389492828))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (lf 141300197695649) (lf 60480052543526)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 43985364631620) (lf 132507057873125)) (node (node (lf 7969822186296669536392) (lf 15301927012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 7583965261) (lf 1974385)) (node (node (lf 106113677893785) (lf 116559507521576) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 68725718556701) (lf 69826371108926))) (node (node (node (lf 9887797121271134814212) (lf 3326257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 126459138850916) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 12482723845) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 129207314768067) (lf 9298240007368016167116)) (node (node (lf 120409073901723) (lf 11275477032) (lf 120409073901723) (lf 120409073901723)) (lf 4228177943) (lf 46734814781461) (lf 141303419314385)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 1144036915530088654) (lf 141304224751857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 14228652116) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 7181459523)) (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 139654889193596) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 131407546245323)) (node (node (lf 87421443301523) (lf 16643981317) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 1695823) (lf 69826438324271)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 47834259308566) (lf 2039929))) (node (node (node (lf 1122437) (lf 3227925) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 16107044936) (lf 6912532515) (lf 6912532515)) (lf 1144019321196232862) (lf 130307497435301)) (node (node (lf 1319057) (lf 3178861) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 98531217821735768159698950) (lf 68726792478797)) (node (node (lf 252219172996694024) (lf 12483354682) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840803) (lf 14966972619) (lf 131407411994831)) (node (node (lf 14966579355) (lf 14630977560) (lf 14966579355) (lf 14966579355)) (lf 279255615845777434) (lf 122610245001371) (lf 141304224653501))) (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 128657222615126) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933595545760) (lf 495452590436827174)) (node (node (lf 29138736029715) (lf 1089543) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 43985364615176) (lf 139104127639781)) (node (node (lf 32437673631771) (lf 15704580202) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 114912791199888) (lf 508967238280806448)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 8523604055) (lf 17249067199))) (node (node (node (lf 1286277) (lf 3162431) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 136905372803241)) (node (node (lf 117110136283283) (lf 589829) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 5167996997) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 12483436602) (lf 1286173) (lf 1286173)) (lf 34088618868758) (lf 46734747664404) (lf 9445818464107210014896)) (node (node (lf 55528357404707) (lf 136351522422836) (lf 55528357404707) (lf 55528357404707)) (lf 106115557138589) (lf 6376104017) (lf 1157564759124410608)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 15436611686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070832476190) (lf 59930162520133)) (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (lf 129205167055019) (lf 8412670172895966150788) (lf 130857723322538)) (node (node (lf 711652314142883974) (lf 17046683653) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607917) (lf 7449747535) (lf 110621361578709332567638062)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 14564384967) (lf 16712016089))) (node (node (node (lf 1105927) (lf 3277079) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 117661971955796) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 129757741613220)) (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 963883583311200390) (lf 62129722662957)) (node (node (lf 88520954912905) (lf 1105992) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 16040845519) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 14698496154) (lf 140754468831420))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (node (lf 252227970163589128) (lf 139652339056726) (lf 252227970163589128) (lf 252227970163589128)) (lf 1597507) (lf 128108608413863)) (node (node (lf 29139004497941) (lf 1089553) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 16644104312) (lf 87421711769747) (lf 87421711769747)) (lf 101167217803412) (lf 5704933443) (lf 132507192107241)) (node (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 69825364418639) (lf 17114718399))) (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 136354877866086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 1117024664621465768)) (node (node (lf 117110136348821) (lf 14362001413) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 6241787981) (lf 69826572574827)) (node (node (lf 4093911069) (lf 1187912) (lf 4093911069) (lf 4093911069)) (lf 3825639449) (lf 118761551593620) (lf 9445818463007429755056)) (node (node (lf 55528894308389) (lf 12482838586) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 6308986960) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 16913006716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 59380406698052)) (node (node (lf 1695919) (lf 3277139) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 56629748359235) (lf 1941613)) (node (node (lf 1253401) (lf 1187975) (lf 1253401) (lf 1253401)) (lf 8855301943827497320592) (lf 6375989319) (lf 132507192090831)) (node (node (lf 6375596055) (lf 17046839422) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 128657088397396) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557105825) (lf 61029808365607)) (node (node (lf 5570224147) (lf 3285391) (lf 5570224147) (lf 5570224147)) (lf 15906218155) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 119309428007061) (lf 14362402902) (lf 119309428007061) (lf 119309428007061)) (lf 33538661720085) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 2214830105) (lf 98967321215016) (lf 2214830105) (lf 2214830105)) (lf 104466155389082) (lf 6241820701) (lf 69826438225983))) (node (node (node (lf 368645) (lf 3309867) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 16107913328) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 136904835916005)) (node (node (lf 83417800140907063963435012) (lf 11274616837) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 4228325399) (lf 12470386349580669698066) (lf 141303419347177)) (node (node (lf 11208532131) (lf 12080185396) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 140202699612375) (lf 141304359002353))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 136355146301546) (lf 58827026554915) (lf 58827026554915)) (lf 55531042054213) (lf 61030211084331)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 7315628109) (lf 62129856897103)) (node (node (lf 6241624093) (lf 14362484822) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 118761551593620) (lf 6577340466)) (node (node (lf 88255274414894044026257412) (lf 125356808634426) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401697948) (lf 6174670880) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 7181492323)) (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 139654083887216) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 495455339819909162)) (node (node (lf 5838659603) (lf 15704563818) (lf 5838659603) (lf 5838659603)) (lf 106114751783085) (lf 15906513101) (lf 61030076833871)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 106115288703145) (lf 52232641372183) (lf 2089175))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 15301640264) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689390) (lf 130307766132933)) (node (node (lf 401425) (lf 3318163) (lf 401425) (lf 401425)) (lf 4094009387) (lf 56630687948871) (lf 68726792478821)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 14966989007) (lf 140203907735759)) (node (node (lf 14966595743) (lf 10201137176) (lf 14966595743) (lf 14966595743)) (lf 279256166205636650) (lf 119311374647448) (lf 8389492796))) (node (node (node (lf 1122313) (lf 3293473) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 14631485526) (lf 31338833174565) (lf 31338833174565)) (lf 141300197630113) (lf 495452590436827174)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 360328107062231048) (lf 139104396091627)) (node (node (lf 7969822190145161576584) (lf 15435874311) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 7583965257) (lf 62129856946257)) (node (node (lf 725166411895472272) (lf 117659019165736) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 12839492372788570325020) (lf 69826371108926))) (node (node (node (lf 1286289) (lf 3178813) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 128658162139236) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 136905372803301)) (node (node (lf 117108257235091) (lf 12483338298) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 981897982156300482) (lf 9298240007368016167084)) (node (node (lf 120409073868947) (lf 12080021521) (lf 120409073868947) (lf 120409073868947)) (lf 34088618967078) (lf 51132995510293) (lf 141303419314353)) (node (node (lf 24741763391523) (lf 126455917625396) (lf 24741763391523) (lf 24741763391523)) (lf 139100906021037) (lf 1004422578034032798) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 14362869846) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 7181459491)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 954875284410613892) (lf 130307900137643)) (node (node (lf 118207768879251) (lf 16644087928) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 5436465227) (lf 69826438291535)) (node (node (lf 2214846491) (lf 16107044881) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 51682885550102) (lf 17249018089))) (node (node (node (lf 1220741) (lf 3277077) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 16643981384) (lf 6912598055) (lf 6912598055)) (lf 106115691421881) (lf 129757943210180)) (node (node (lf 1450129) (lf 3195245) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 118211393151171) (lf 68726792478765)) (node (node (lf 252219172996677640) (lf 1572871) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 16040714443) (lf 131407411994799)) (node (node (lf 12819095703) (lf 125354526933016) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 14899962058) (lf 17181941996))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2066251531580122365960) (lf 131955757547606) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9445602264933595480224) (lf 16040927463)) (node (node (lf 46730922074131) (lf 1106053) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 1663051) (lf 130307900350669)) (node (node (lf 32437539397651) (lf 16107044871) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 131955422773392) (lf 508967238280806448)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 11658617006051033448476) (lf 6376054815) (lf 141304358887647))) (node (node (node (lf 1417349) (lf 3211583) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 1117024664621465828)) (node (node (lf 99516339658901) (lf 1089608) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 6241755211) (lf 9298240007367613317292)) (node (node (lf 4093878299) (lf 1572881) (lf 4093878299) (lf 4093878299)) (lf 34088216215574) (lf 50583239688212) (lf 8892402629997261095088)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 6376103969) (lf 1157564759124410560)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 15705047146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405487) (lf 59930162520101)) (node (node (lf 1695879) (lf 3162451) (lf 1695879) (lf 1695879)) (lf 129205167022243) (lf 1026937276964839556) (lf 1071986469458493610)) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (lf 132504104607913) (lf 5302214727) (lf 110621361574202983892762670)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 14967038151) (lf 16712016057))) (node (node (node (lf 73735) (lf 3162395) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 14631469140) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 1062977070777794724)) (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 1035941177349128326) (lf 68727060930637)) (node (node (lf 101715631349909) (lf 14227767303) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 122060489179290) (lf 16980476092))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (node (lf 252227970163572744) (lf 15302606948) (lf 252227970163572744) (lf 252227970163572744)) (lf 4765294659) (lf 16040911047)) (node (node (lf 46731190542357) (lf 1187973) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 129206509478091) (lf 139104396091621)) (node (node (lf 102815008792731) (lf 16912449543) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 5704933395) (lf 141303419363561)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 11658900734476825231388) (lf 69825364418591) (lf 17114587327))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 1117024664621449384)) (node (node (lf 6641530511650192507012) (lf 14362386518) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 7315529805) (lf 62129856929871)) (node (node (lf 6241394717) (lf 14227767313) (lf 6241394717) (lf 6241394717)) (lf 8120639541) (lf 14497259668) (lf 811091)) (node (node (lf 55528894341157) (lf 116560715481146) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 6308986912) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 17047224446) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 59380406698020)) (node (node (lf 927837191354318982) (lf 3342675) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 47834058006599) (lf 62129722712165)) (node (node (lf 18143619768341) (lf 10200743943) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 7449731143) (lf 132507192090799)) (node (node (lf 6375858207) (lf 92369177608216) (lf 6375858207) (lf 6375858207)) (lf 1116998273120665752) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 131955623329876) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728433) (lf 56631493189671)) (node (node (lf 5570256915) (lf 3309935) (lf 5570256915) (lf 5570256915)) (lf 11879686309) (lf 40136939708425) (lf 110016382146554406048989228)) (node (node (lf 6789122479188201341064) (lf 1785863) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 7583965263) (lf 9372026984762365821102)) (node (node (lf 10625473221738958618640) (lf 102265856147496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 8389369933) (lf 8523726942))) (node (node (node (lf 368669) (lf 3178801) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 16644784248) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 11275378728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 1744981) (lf 132507057856721)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 122610245099679) (lf 141304359002305))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 138554169589866) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 59930565173291)) (node (node (lf 1677910035) (lf 15301910628) (lf 1677910035) (lf 1677910035)) (lf 11215841098488869093392) (lf 14027432139) (lf 62129856897071)) (node (node (lf 10805813403) (lf 1785873) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 1761367) (lf 2089209)) (node (node (lf 88255274414894044227608580) (lf 126456320278586) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 9298023808194401632412) (lf 6913040483) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x87c3228371016202bc056806b00d21bc43b886ed06ee25c458289689777263430081e512ea02bc0558bbb04d6087c32286490e0a128c5e0cbc513392eee4c6860103ca25d423e89790c8e11c430980b1015e01ac0348bbb0de21c143b8899d0dda2f043248bc789462f163c3897c97831c1c5e2840517820e1c1c9896912c20c7c5de8368978b1904382899d0e0e1bc448c88d301421f643c385c912fa2b742c74bc1811e02342028425178225a45e1c3e50f652f0648c88d301420cc418f839b06d2167c56e897c9777190c32284a3097e12844be859f12c22ef45dd8969177f0e1c4b84bbd9232234c05080ff02022b6a5ddc31f1232234c0508369025a04ac0c980cd15b5191e05880af01561674336897d0ee609bc25186f1043e191a5dcc5c90b612ede4088064976b2e944ba4bb38836113a5d8c55317552a7e54f8812975f10141da4ab78fee2ada5d6c4a30b112eae06c856a975303641a04ba78d421e925d2c47d0c392e8e0458713104a229c45f4889918a22221fec4670a0212521fdc3fd00e60fea5cfc7e9173d2c7e1f98b1e9743141c282862e973b1ebc37086e317392e7e3d786df0dba2e7603c8b9b87e61eca5ccc37f172f01240974b9594aa16745224b938a5e148c3b94b9187de0d4a5c7c31708952e361bb8b3a97170bcc1394b898d3a18ba5c3c6f10f7d2e1623285729707102c5a04b81920a1a9c47e4b7f805600945834b7d91e22dee59a88f496f319843338b728003040c0004b71904622f44384b6d842219a43184b698c0e2d262518642800300045b6890d07062cee014802716d5234610886690d8a18c2001c513169100065b6890d11c20004474837d11ea009c01287890f0e240448a812f00062d7c4884003836e2db4486837d0006237447488d10f821f0c37d8909165a0efc2f787a8965b0e1c59648d1805200942028365081623941ec844f089a0be41c38b3a914b2314452400191ea23a400089110fd22342000c8e9000224543f188d192122326015802516d1049601580270249016e1ec8350800708a44684001804a009c5b6890d06fa04bc474810111c200043c4890100060d9420588d111ca23741ec838706a208445b8400380ba016c00187c10f8623243888705103a207c3fb87fb10ce216414285ef0f520f3c19383ac904f0e1c18b84489013022c404882696db040c5b64b77878a0ea25bac5470bf52dce4808b71963223f2590c02b004a2c825b7c77b0ad92db63c188f496d70c7c1a14b69964223b25b3c54716cb17242fd4b6387ca1eda5b0c6d900f12d7e1f787b296bb1b143b74b5b8e1e1efa000c10300012c8e36e8b2296b31bec5abc5ff0c852d562518b538bfe19225a8cb3511e12d3e2ff86fb0c892d36178809e8003000447a4b4b8ba217ec5a4c5150f7d2c8e36f8078800300045a4837d16452d260138025025d1936382864c906f231441b4b47836610aa5a2c7c30a421f0241cc8c710710006081800096871ac457d4b418b9a1f0a59fc5890a3e1efa59ec7010f7d2cee12788dc96730f941db4b37869e18d259ac02b004e154c2b64b338bb6138c2db4b31890e15ca592c6e300f104962dd856e8003000447a812511d210140a58029004e0d843c38915081623945538b24965f17243e14b2b88362a9a58ac5dd0b6100060008125162a2374468c029004a094a464c8d111921f0c3e0852116552c561b38779063e0c9c47088e511d20e1c1ec8b1511fa08441a84b2d862e114a000c10300012cae388808a96530e54593c31704e52c961a188e0963f0fc403c4001800204941b18365163d2c8e3c1890c9643151c2664b1f91ea237410f8029004e23a43c487871202245458c88fd1636242418b86690686238458ec387042209b258dc6fb0f812c662ff8b14962f1ac447e4b15805600a43104b138942190a429c8c310a52c463ef87ae96170c84581c029004e0d0a000c197044a23b402d88d100022324581808b1616207a587c6cd0f612c3625385890a42190a585c7fb1072054a584c029004a095a441c8c311052c1e25184c8960700ac0128b02960b0fbc2294b03899214442664b0186420f1419f4aff863e0dcc1a14afd88fa188257dc5ff0c3d2be635b86b900c92bde246857106ae0fb41f5807895eb2224462887495e718cc31885090db601e2578c6330c6214242474aef852e1a6a576c6010d3e1a12575c7190d352ba63c484690a5612d2573c6010d4e1a0a572c15f02ce0594572802105160a4403c84d5013d2b960af816509b2137c03c8287013d2b8e28182bd00f12b8628185b495bf140c3d74add8212041c56dc22d045e2b66550800c95af1fdc084881d01152b560f2863495a7032c1a14ad1876e06cc2d84acf82ce16c2566c10306d12b2e114836695931fe40064ac78c6a18bc3358214955f00340fb8aae958b0fa45564ac38d2a1a6c164850300f12b060af8aac957f207c55ec06515771fec4094ab98de6191255bc7f500192ad627286989567036c558c00d155f01943fa88c510212ab636a86d300f12aae2718aa98bc216ba553c3d9076d2a9620587c09547137c2354aa181161fe4463881e953f1fec54ec81f01152a6e2338692953303cc2bc4a97842218ca54aca93152a0dec10889c0952b0dc41a88a9386ee276a548c169001e01e2547c02f018a06040b4808d00f1) (ReplayFast.packedGroup 6 0x1bc43e04c998946325e2a384c4992b199c3ba4c938cbe18ca648c4a316ad323e32f862e991b0d943254b0586ee2c144b448219042022a645c4a30b19322632d862e954300341128aa0990f19a44b24c8588da1872641c0fd06d13206358861c98ff07d44b24c7d8d3a18c263dc3c50f5131e61bb896898ef1f4c3494c7581fa0322639c22906d531c64c6871b0ee131be390871b1312181c4c64c6d812202342f54c6b8d621e92634c5ff17d1319e3bc864498cb2a9c4b64c638e821a4a630c405077e112262fc0ad01560dc41bb837d12d2258462ec59f01e6052262dc6fb0f7d316637986070c85315e18f833e984f12646134c5581da0d5a629c2110ce931461cc80f3073d313e0fa8afa989b2e1c3b84c4b842209d2624c0b1015e1f943308772988f1a7430e4c4581b20d0a621c5ff17c531062a385f4960b02bc0568371160a25c261fc1730bed30f609e8133019130ee4ba8c398aa62eb261bc14712c130d60658c1698670efc3d44c318aa6162a617c0cb01b20d4c4b44c2d894625d2615c6f10edd30a62a98568984f1bc43214c259322308e37a87be9843180434f861e983f040c2c54c1d880a1f0a60dc34718330efc3db4c178aa615aa60ac7811311304e0dd85fa9823019426888891021303e3ef8970981b154c3be4c0b8c02187a604c7dd0f5d301e3c1897c980b1c143214c038dea30062e687be97ff040c4b04bfd8de22f8e114864497b7151c3a94bcf894619223fbc4050816113c1ef896c8feb1c143224647931a1804323896503ea25a43fb8bdb0fea0d2c4b883ef13321a9c5fb861c8feb191c4b28bdb03ea25a43fa8bcf12c11fd6323896503ea25a40f283570fea191c4b28bdb0196040c5f14bfb88f618725f9c559156d200603288171002228c2e34be78b9216ba5f1c371025601244ba4bdb8c8e25940fa896903ca0d441df864712ca07d44b48be717b52f86079835497b72f8c4c647f78c8e25940fa896903ca26343fb8be106a11fde4c6864712ca07d44b487f512f218042a981e5012201ac03388d717b626643fb8bf306ae03e400e80c509d216d44c04bf3931a191c4b281f512d22f865ed8be713312f6e4bc860117e51fde09e8be106ad1fd6323896503ea25a44be87f70fea2f3e1c489708feb25f43fb8bcf0c8e25940f581f303ea07944c686010fea25e45ed899917e71a9c5da4bf18b761e925edcbcf0c8e25940fa897d0fee25a43098bf100d601a43d987b7073e1fa437447f592c225944b4839f12ea01244c6860117e60d5c2b887f513322f6c5eb861d13221a745fcc7e90f712f6e23d847117b51fd630086a70f4a187427c84710fe92fde236857a97eb1a743db4bf3877e0fbc5f14bf187de0e7a5f4c2290c912f6e1b8891911a602842bd80cb025e2f6c0de8ab097b70dc407f812a8feb0dc448c88d301421fd23fbc64712ca2f3c4ca81eb03e62634300891911a602845f489990d4e18742368bf112c20e145f78975009211ec23887f597b60194408857b0fee032c3fa812b01fe00325f8c59f17df25d45d2897897db16f45f5c5550aae2ac25f4c64712ca07d44b481e506a22f9e1f7897097cb1804354847f0c392f3e4c68601179e187434e86a70d3e26645e9899097c726645eec6a70f4d2f3e5e7897497b717043d24bd38fca1eba5e7c64712ca11f44bc85a312c20124238847b17a6186c0fa896903d607cc0f2898d0c022f6c5e78bdd06a226645f0c3e512da2f7e193877c97bb1e9c1df835097b7168c4b0897d1232234c050855b001a1fd43fb881100ca06f41bc810302592f3e1c589708c8f079405780ab0c8e26245e789950cca09d45ecc39512e12f4e2ce897508fa25e25e7c64713122f3c4c6897117ae26445e986010c3a02c4057869d0d4e1dd43f4899897af18045eac69f0c392f4e30086630c3a1a7c4c84bcf8c8e26243c48bce8ff3231c3fc4bcf8f1a26240f280af01562f3c10f826b159216a25e7c97d0c361e3405680ab179e03f4081896117a60dc41bb813f12d203cc2d24bd392fa186c5e7810312c203f43c68bd306ce2f54564c39312e11fee3fd847715912afe55f808a97ab101405780ad015604fc06585a501e625a41a083bf089225c25e9c1e5064e0c7c4b68969071a016c4b84bcf92fa2f3c2c585cd17a31e144ce4bcf815e02b43bd836b06de0dc41bb840512e225a422483bf07de1e9c4cc4bcb82061632402c10306d5191e4c686010c8e264434f86f30486079448c88d3015e02ac050861d0c8a190c3a4874b043e073c22b84f3097a1444155826b17960dc44b481f9071a2124425884f12c21fdc3fd8805177a1fd4406887b001a013c24080cf02552f362a387489797090c48c88d3015e02ac05086450c861d243a5821f08ae13cc25e826b06e22f2c3fd87f9102621dc006806509020c940688557068205f42b54bcb859e028443082fe978f0c7c1b4464783ca26343008647178e25a40f781f7177626743828919014219143218975093a12843df87c105b6067c045881f0ff62164445840b05062f26345868509e213425e3c98d177e180405780ab04d6087c3228705133a2eee3f189708c8f18e44c680b1015e024404786470d3a1dc437887430c022eec3214bc581aa0d025ddcbc712e9191e0f2898d0c02184c05780ab0c3a25d423e89790c8e26545dd837104d6)) (q (ReplayFast.packedGroup 6 0x32cc67d8c011a2223c41ec88271a3e06dc51c8b4b0bf635bc04585410f4e209403288a7056222fc57d861f0c021c4a43bcd4b1482068c51f87e3148a1fa45218d11062e25dc478893710ee1f043df84110ba2022c40f88c710262b044ef831f06ee35b46b18d730f520f2c03283bf09ee11240db85fc9ae716fc3d1806515cb0acc19f4ac1862e24e44bc83d9104e347c5728aa7076a28e417781a115821a9c04f871d147921de6a58a41034628fc3f18a450fd2290c5108d11062e25dc47889370de22b944ef831f06ee34846b68121036e11241df87a70f520d0419f85bf0be60acc0328811102e231445e881d108a022c0df851f024e132a090cd6d063e0ddc69086f11a22090c4bb88f1126e2d2c045881f103a231c462881310ee202c6b1869d1ade28e4334876f0a7217ec2fe87bd0b7e1e8c6b88369068204840254d718996133422b84849adf1aec35e80649adb17041e687a89ac71e9c3d283cd079616fc0324d2185be0b741b34d1188262dc62e987c295cb0c5c49c897911e60f644138d1f036e28e45a58ac10d3a1a9c51e83b51a420a3c14b82950386027c688869295830f6449c8977126e25e447987a50b7e28dc6908aa7076a070c572816704ee16bc2e485db0f86027c2088413052a0a440458a3d0042207c3008455118e1a2444584d08347352c0d1843b16e2358c5608a349ad72a7c57c4ac18f761d144bc88f30fda300437a8a3d146e1edc56083b69ac72dc46a58a21034610ec6b14d6981aa0f341a04d638f761d146b187ec9acf104455f4b719442068c1c989a9070e277c18f8371074225dc49b8a450a8e1e1c51a810306d20dac16d8d670b9e172c5b84d678bf6163c0dd849f16e135960bd83409ab7307c3bd836a8347068c5228d4b1442356c51a87450fda151c2e683df1ac9356e0d18a451442356c52183df1ac7151c6b18d689ab7068c6ad4d5d83be0ed20d1c1a3144224e44bc88f30fbe290c3c38547146a354c3c28a3b094633b426584c5147a011c2368d0f052a0a5c120827305f22f6c34e86b10c5e28e20d1ca21034629146ae8a4307be151c6b38d6997ea1d226b3ca210a8e0f7c6b18a350b9a35962fd81b708920be45fa87529ac71bec6b0c7891475357e49c897911e617ec2e48a370b5e16c45728d0e9abb068c6adcd4b0e8a1e843f6481980ca229c40c4d598eee18720d1cd4b14821d14510893912f223cc3ef8a430a8e1e1c51a85a51aa61e1451d866f094633b468f84c5099628f44ef846d008e343c18f8377052a0a5c12081a305f2097c5ed8d578d3a18d20d1c26b03ca0cfc1a183bf0196068c0a28d209aa7151c4bb88f1126e1bc43a486a1147a1cac51d84a30c96190c68987770c1216242e58adc9a9b1a843d34d4b92f223cc1ca87831a9635343bf8a451aa628fc18b844b07ba0f6c03c8317146a35543788c009aab1db428387729aa71dfc5228783146a1e0451d8d518df630026a7c1a708a135363c18a35144219ac332866d147228ec51f84a30efe2d645224d4b8f0628d43f08a4518021f8452287eb147e1bec3c08a3a9a930c7c081837506d5351e2df87a49a8b118432147f98ff20032693cd27089d21ee453887a9a871bc43ec87870f0a172451a8a3b02060dac320858e9a830bfc55dc0651576218269fc0650902205443cc8c310f134f616882cf06cd34ee1df8d3981960d0269bc8c710ed34d652183df0f6134c637887bd1a6134ce062818101f534c62c784990cb134be0ef821a9a5b07841da4c9f820626a20d1c449193e068c08d4d2b845a182c3224d298dfa1bfc5b8c08b16e21052693cd1b076d349638287be9a470a5c1da4d21876e346c2244d1f8422016a68ec3d90899346e0d0817f038d34660db85fa9a27344c3214d17877e1e9a68ac4e108d5344e3bb858c9a23135c270807900420f740ad83b69a1f0ef41da8183158534361ec84489a171a743a94d0985662af25b0c58706d51b9e36d8b608dcb1b9403b86e69a0f0bfc0458cd110bd21fe462887e9a0b187c31286030901340e193840b0751340603a80730dd133fe3d984298b6216bc164818315be01e2213c4290132109a67ec4a30b1d33ee40b88bd108a2044462881d0f861efc16f841301162d2c28f81bf19f3040c2c74cb38b8232cc3d44cf78826175c3e14cf5896a1494299876e99e70bbc14d4cf18b9617ec677c5110b1133b62a386f30d421d22675c35506a2062407c4af195e200cc3194ce98a0e1532673c5ff174933961028630969b010c5a64ce388fa2892670c941013d337e333863699bb0b041fc4cdb8b3a15da66cc955013d335e2ff860114e133560c185b499a70c843be4cd1918a2072667c46709d1333601781891645332e01780330af522de46288b699930c8419f4b058fbe2c12663c47d0989331635a861e99871c146004cc18d4e1e9265fc5ff190132f637d8cbb8efe26725aec0b1015e1c645ae4cb988fa15a265bc7eb12e132d605880af0d3a1dc43ba87190cb626343538984990710146414cb382ea17da658c6070e0a2f8a657c405089d32b6108826a995703642b74ca98de21a52653c7891311329623e856e99470e4c2244c3786e20df461b4ca1880a1f0264fc0c7076d31fe63f8342989302c405786f10ee2312436389890e0a26323fbc0af015a1fda64ec14112c1312e1c38c4a9937) (ReplayFast.packedGroup 6 0x21cc006486590e62192045c8a70115200e4538802911f229c4474885914e2212423c8a7108d205e45e8816900f22f440347ff917a1ffa40dc8c310351ff646187fc909b230c4264833918620ca416c8c31059203e461880e8c23231c3084897918e225a44dc8c7115d222e463888a90b3231c42c484b918e212a415c8c710552096462882490db23144364857918a215a308c8a90c21226645586108abb22742ae489791321572412c8970ab9208e44f855c9037226c2ae408b904a022a40bc8230115019640d8064902b20540324807902e0192006c8070019200e401800c8fff1ffc00647fd8ffa003257bc03315ed34a637d8d2895bb00e456e4ae9808a2ba256dc03b15b533d60228cf49b031bcc5b4464d8c0e1932085c03902150c0605383008607029c18141bf814a06fa06fc02701bd038601380e085ff029c17f41fd805207f20fcc02903f107fe01481fe83f700a40fd4231807608c2254c03d095112b601e84ac895700f425544838056120a240c02b090112160158484809b0094026404b804a012a2a4c0a90a91013e012804e81bb009c06e4d2f857234ba6bfc38b00b50c76057831c9a3f0e1c68f4ce9816233a25aec65b16b9153e058854e896b011425a44b9808a12e225dc045097512de02284b6892700cc2494053807e014a2a8c0b10aa11536058854c81ef00bc07b40f9805e03e207dc02f01f50c6e057831a863302bc18c41cb815a072a028c03f00a1071e05681c6822b010408a41198082046208bc041022d08fe021823e8477010c11d411b8082046a247c033091d0876018821c839302b40e4423d808608f2120c043048112560198494892300cc24844978066125a10dc0310435085e0188216843300c410c42158062085268dc0ad1a3534ce0178d32999f140466743fd80660ff26bec203041a0a6a18ec2b7063935ee36786309af301dc2014d5f8fd234d2090cd5f14761e2451a8121083629146bbc4051681357e090841b148a24e44bc84170832027c20287c10de21c146af8a3c9ae71b1c3d84d6f89c61a4a6b5c1c508a5357e2028b411abe28d26b4c5350a4e1dca294c76d0a521dd26b3c4e30b5d358e271872d0d25357e51b84e316660ecc34d4d4b89c614da6a1c375159933ee20887c0953f083c13a481f8d1e16d240ec20f0c61204e0bf844c902335b4385808b103e231c4098d630d5e1ab403247218d9e1a4c280862e834706b41db41218346350c0908a9f147e0c5c6a58a41144233ec1c989a9070e277c1b88721103a30044088a348243068c6a18a9f147e0c5c6a58a41144233ec1c989a9070e277c1b8872102420efc40e87a682432a7c51f831719f60e1c4ef87210346352c5208a21089e06dc0904ac18d921b2c03c4a9f944233ec1c9838713be0dc40d18243153e2b026a9c28f07692a7e0d18a9f1a87290c69ac3df0f652a7e3908cfb070e277c4bb88f1126e1c043818d431a222a7c6b14d2782f61ea267dcd4b14821c840d18a2112ee23c449b897911e633ec51f8317089611441df83d907be0f741ed81b713be290c03c831f06ee048419f87a709d60acc6888d6d0f822d2c6b34cd199a2022a67dcd4b1482288439081a312ee23c449b854719f6277c18f83771a4e1d243a882f91a7a112c22883df036e290c2fd85d11a85349e510854719f6277c39081a312ee23c449b86f10e061c0437a8a3d1a4e0be43a9869d1a6a350e6888d6d1ad5349e22881b71abd33ee39081a3127225e447983d90896113417c830b06221d443a98aa70de21bd434e81a102fe28f404f807909ae1a4a5b2c2bd05351c865108a450e420e4c4d4838713be0dc40d1831f1a8624e44bc88f300a2090c5608a3f062e1e1c51a810306d6087c69383bf067e0794137866314762be62518d1295830c7c4d4897711e2151c3a487510d3a0abc69e82ff10c2231c4098d351ad22be2390c1a314422b041ef8a4316ca1a7467d8a3f062e11440db8787146a354c378871b0e4228f45b48a3a9aa71f643b885c90a7217ea67dca211a9629040d18ac107be290c5b2869d19f6277c18f8377077e0cfc0f283db12f223cc1ee80790f0e1ac43508a35147228f46a986930a0218d25b2ca2103462d9451f83171a2e112a5b2c54717b61d2417c86f108a21f640db8b6499f7068c51083d91583112c22682f9062e06dc51f85470ea217ec43bc6f10b921f620d1cd4b148228844bb88f1126e068c51f83170fc61fa45228a4310ee0dc41c983871352277c6b6881d1ac6204451a85cd19f520766b6831f1a22090c4bb88f1126e20743e087bf08221744045881f118e204c4258d6f1ae61ea41e5806509ee13ec2fe84cd0246049c1b58343039e07ea40ec31f1a2228fc090881d0ba2145428f85f509961e8c0938340903b0c7c69086f10d3a35b451f897711e224dc045881f104a231c4538813117e35bc6b98a390f5219a41e5876f00ca14e427d86ad0bea131438987bd0c820d9a408cd1112ee23c449b8d631022231440e8ac10f821efc20885d101152b0647889771ac62044462881d063e344449b8d2101161c3c6b048779a9629040d18a3f0fd2290c51087e3148a0c5c4bb88f1126e21dc51a8c010b9a32cc67d8ac113be0c7c1bb81211ac606dc6b98d7598661122560c1a3147e1f8c52287e91486288443b8a35168210444bb89370b9a))) (q (q (ReplayFast.packedGroup 6 0x2e745cf8a6b150633fe0fa8c20984b37ec3d987af05920efc66583a1184a172467f85b10b5e01ac0488a8f1cd215ec4c286cd199d30966fd87b3077e1ebc66583a11cc639a47358b9d0d9a1b5c612898c9cd7332c4c28def173e299c6118a689cd307d46644e678d3a399623686249cc71ecc3d782c90d3a332c4b883f90852060c0c485b50af614b42368ccf0d9a284c730c1f50c4938f61f98b1f15be14242da8e3d0af537ee6658965085217244e08def173e37ec4e74e4991f639245468e5f9b3a173472ec78314a5396e54286fb14ed39261d08e49133a33545224e499c92396672c89c488531ecc21487ae9cb323cc4bc8e5914722e745064e5991e625e40fa8a0d173e28fc6108def147939261d08cd50f06392266ac7b30f5e0b246658cff19aa1b3437080791ca7060c0c485b50af639462968cce9c931ecc3d782c90742019c4be83f90fee2d0266ac7b30f5e0b246658cff19aa062403c8adf0b6a38f60628da899ab0b24665857b0a12124403c846719a923ee47d89e29be318243058ad89bbb1bd455248fb94c623ec6ee89c91c7a39442e985d1146e23e449f897f14c237c452b8e49153a2084668883f1ca6395472b8bab0ad215ac06d8abd09e638b272bc5bd0b722af272ac3811c330c8470c4e53946e25fc49f88f907020c842aa85570ffa07a41a18cc901b603642b183c1037e2af42fe8541144939464e48a370f7e37c452b8a611c26296c3828e309be30e043c6832103ea37c4727c3431c9b1ddc2b286209c971bec5524e49881a1f043868e1314b5391e0f481f117d5391632e86329c8715542ab8ab69c8316e47114e3f9426197450a48fb91f6278a719c69d17b523ee71988fa93031b0403288b491f723ec4c08a6114b637bc5084e3588ae12b2719c9c91c66377471a8e3d8f06297a71dc5470dea1d2271cc987128e2afa71bc30104ad38d6190855f0afe0e0452b88f912fe18040fa877d0c3e188419f834301721aa4355845b078620945db4e339bba298c5308e1314b638bc718c78914b138be3828aa49c57275c519899b12b62454309855f0a8e38ac37c8809110e366e2bf84ad1b3538b60df85fc9c570c841c087510e920bf417d86a319a221d45db8d710786093419f4e29844e088c56c4e278376334443a4d9b9466151c2628d9b08da38962cf85729c4715042fa4e21836e113a70fc1e50c613876319862f058e085270dcba10a9938661e081f1067d385e2a38a249c2b29ec2a38a2a9c271b343d74e118cce18c2707c3970f3d38361b98aca9c17102c1b44e098c0e1df2703c48b08d5381617d87509c07187c54e86a915793806207840d157d37fe48789951bde29f26fecd9d14c52aee55d83009bf7308c4e84df9905a20526fbc4fd176d37d62a384ca9be702a405285fa99c326046704df191f224fc4bf89c914be07d41c08de49bdf1ebc3d983f3155937b641988209bd71a743d74de9837e379e40388449bcb0c843be83431992180c30280db01a60f0455b8bb71bc716e46f0c47f0ad1377e2ff877c9bbb298c6ea8d9c9bb717dc5a585b9157d37664e0838113b5375e1bd8377137937565318dd38b9a291a6e8c32706cd373e14b8d0e9b9b24344a98993150626dc2fb85f5037a06ec6e5c5450a7e2afa6e4c58b020626ca6e3c0f507da0d4a6e2c37d06f6267a6e1c3850092095a6e0c1a7038d36fe3738079091a18d26dec2ef05e6078a6ddc29715821a526dccac10d2536de04e852d0d3624e414c4db58a6214b42354db3836204623fac6070fe936c66ce89f29b4f369c6d7ca810d4e29ba6d6ca81150e29e46d5c6f30d0536a60d681689b4f2a046cf8a6e9b4b335c6d1c6a70c39368646588af1b3f180430e4d8f9b1e29ec3538a689b3b102c3e14d9b9376275c51985470092132a6ccca6f13ae31a453c4d978a6a1d046cac0990bd517a6018802f06a917962f4809b0bc9364e04b80930bd536463ab875d0d25014e05580529b1f1a843588a669b1b006c175829900d200526c5c1031359362618d82c31b0f0adc34a4d8588ce121c4aa4d8380ea05a2697c5ff045225763be864912b316141b549558d2624e437749518d2a253631a893583be24d24a4c1f5160125160c88cd09283122c49ec4e508d524e634982bd0d3524d615c821492632a6c24684e70d2524b60f98afa8043242c010492991ee24b2492c8f31251248647589249227244c490491d921e247248dc9171235232e48388ca918f23bc46348c591c62312461c8db118522f648188bc915f23fc45748ab91be22aa454c8e71151229e47d88a6813f235c04f489f91ae227a44ec8d5113900fe016803e806b233401a4873804621ca467c0311a5d0c76171831c80a700b40294051805a0142026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f233c04f40198032027a00bc017013d005600a809e80432544010492d927a0082494c93900412496498802092432564010491d92aa008248dc95d0041232e4a68020918f24d401048c592520082461c921004122f64a48020915f251401048ab924a0082454c92d0041229e4a08020913f2474010489d9236008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a802090e7232c0104097812e0082020c041004101964398064801b) (ReplayFast.packedGroup 6 0x3bc277fced50aca102c77f8f071e0a1f0a784c01711553c162e689c71bae3c12783c7c30ba2174c6b6892311ba258c73cc3c518f61e9c2df8e789e0b1e0c4e94e79864233241d387c1056639e277fc3731dfd3c0e00b891c9dff3bb43e18ed3864217345818ed30f0625ea769cd6d06423b4c01c83689ddb3bb477f8b8d12193b4e2e885d318f616fc70c8abd1da62a726fccdf901bd3c064bb88f114820e0477fc321078a31ec6b683a90f8616fc2e98ee49c4716fc7114efd816a156c2c54ef5957a3bd454e4efb8e0a29d277cc0cb0aed3bde4208a9d037e14ec2fd4ef58ba223ec0018ef38b7e37a42fd4ef18cfe0a12000c027004a00040954eef89ba1532776c321078a25dc05180a90682032c2bd846d1dd713344b94edd881a103c76e4ee9999238640f48ab09dbb386455e8a9d0ba23b72773c48b0ae53b961908e190682201c05b8ee3907a054a770c0070016157276ec8411dba2a7276fc5d11dbb000c0df85fa9db7064c2fb4cf1837e33c276ccab7176e3b5e23c8a329dab39ec2b24ed38f820c841e282d9074d3b463408284967f175459f4ecf8a3e1622766c5d516b53ade35e86bb156139ee2dd8c7a91f7174473d447399a211cc54e4565874223ec2b289f111c625a44f78eb713be276c71ec7af0f6638f42144ecb8dea1f02764c60113d13b1e4f586fb13cd3b164f486f513d53b0e2e6878313c13ade75b89da9d83334454e8e571d5a15ac2b4847f08ee2edc06887f89d7708a44f34eb79d763adc4f74ebf88fa132275bc7c112d2238c75b870d1bde27a275bc7c30ba63ada75ec5ff15f93aee4f7840f081a3adc4ed4eb999a22a7472b8eb91d5a15aa75cc0d7019e11ce5db84730ff13ade4b488e3173a27944b389270f5e2e7c6f7869d13d627a430086f517ae2f943418c2308ee1464268888b15391fee74c877d0c420cb43fd4e998c0a180c3fc4e378b9a30c2612c19d06d11596612856513aa2a3471b8e9913713ad672b8bab1d5b15542ab87f89d472a1458d8a769d3303641bf899712ae0c841a1840b0c4539d60f082989c6f27541b98e369cbb2d0472e4e3793aa24444cb8957023a2e6c205824e9737386472481e90c463ab4207840d0f7a376a2b2cc2511f615945cd4c498aa629525cdc9d718922a2c3c18a550aa60c8450f899d122e2e745cd87af14de2ab45408de58c021df2624c99d1336256c48a891707023aac5378b9d143d159662485651bca375c4e94de586e6159244cc5ed098915961908e990aca22645818e491c320d0c06c8eb51bca39d4127840f081a376c2e88cd1153a202c41f885f176e395c0df85fd0a8215140268e369bb73a8c0df8dda849f0c841a180d901a638647248b030f821f0c2e985d11d3e3a6c6688a9d101620fc42f8bb71072395c0df81530bfa0eb42a0854503ae0134180824e9d6b0c845818eb11d563ace01b803b04a53ac605180a704ad09e613c83aa9d3f0b4c16e82509cf30b6455f4899864200a40fa81e903e239246f28e751d5a188c3de840f081a376c75181bf01b23a6c0018b5b0e1617d42dc8e47103211763be856d08ba226273ac8cd12322e744a146238f8617442e987c11c9207a401483210c4607c40f481f500520c842dc8e571c8e206454e877d0e1a1c4416c889908ba0e9c19e856c9bcb23540508b9d1305188e75486230aaa15a43ffc45d0ef9188e3ff87fd107a20840a98e9e8acb0c844b1896511ba237c4918b9d139639d41a18de50eee15946f586229ceb259446f8b9d1396248c46e89631cf207bc73a8eac9d3f0b641d647b59d3e1ed2757ccd1153a2edc72b847f0add3ab672487bf0f82174c2e8840d1d3733444108a9d176e395c2398ea90ff93a664e08e9b0b9225c44b7892f11d22a947558e990f5d3aae19081f51c9e3792754c55701a615aa239c55508e615a2753c3210682034c4a989931bdb0da46908ded02153a962b4846d0c693a6e19087c3081e10344b7892f11d2392470c8ddb1d4606fc06c8e9b06813a8e41f884119a2395c73dc0030be9312673d837318913a863a48547144d31266248aa49d3f0efc1d48e97829616c2624ce7b18923a5c3d94e9d88fa189274dc3bf0f653a5e1df8cc8989307d474b8c490f5d3a5e0fa83a11b3a172474d8e991d2d3a6e033806907f21eca74cce9308513a5e0fa81e5142638fc3184e958df62852748ca171846286271fca131c7e199c37d8a1898933a4c748898518921b344c886f513193a4e47f86cd0dae241c37a890a9d232e6c5ce8b9f155a3a3e53486f514cd3a3650b8e8b8dea2862744c78311ed3a1e3c18a489d0b1d2c3a482fb1b953a0e3008e8183ea187a73dce7b0b9a39fe3c189c69cfb0a3434a4e7b8f7e270473ac8df12ca2e7c4e886f51ce939e646f896503ee272c5ce89c09ceb37bc4e74e4986420f0c06d8340984b23ec7248c251cea2a3273bc019002a010a73acd9d1ce717341908aa50f7a39cc5294897912e1df2739c9d515120e041b38e6f845239ba738c04904a913c634284f10d1539be3c48a769cdb02dc0a94e6b8d8a394a731c6d10c69396602484cc9ca7196c3184c258742309448b899d13ae291454583810f661ebc21483bf059239a45378b9d0d9a394c1fc4c25984a3962701c6b30a8a1d226ffc6010e1a380a6fdc1bf0bf130966658dfb184a0e044ca8a1b1bfe)) (q (ReplayFast.packedGroup 6 0x1c00581d9112d37d66e68df5129e1fa44974df580920e0c2e685d10ba62a74410808b157a220c43185410602132c266825508ae08a42564ddb807a00dc6fa89329b9b282c3f48a2c8c23102c13cc2291ba1093e66585730aee16c42d780cb030203140b484670a020d0404d808d077e13a455687b6810717342e885d301020c842b2808312ae265c4ea87ed07021d142058aa51a4237b41b48367011602f405d8229117e1df41d686810e25020e12785cd0ba2174c19085650106375449f897f139226b42cf83810aee102c55280cb142237b41b48367068634843f48007001202f411481f5153a29743be86f50c21020e2e685c906420e842d885af029609e41c0808312be25ec2cf85730aee340c28080cb151e0efc1a187b703ea1b8c4c142798b9216c40a585af199617341d08965138e267c2cf85730aee340c233850101e2039c1df81690f6e026c55684e881070c841c0827907021b7c5858e550b9216c40a585ed0b9a17442e9855f0642102c3e083a9075a0efc16c87b7153a20844158859157a220c27c80831b9a1bd4142800703d2037c1a14dcd945a37446f684c50452002425646df86423ca2127c5cd0ba2174c19085651e5e093c49f89c914c20e042058aa5142237b41b48dd11a421fa40038009016a02f41148a9d1e722972127c5cd049e27545298381081639bc6e8424f9e5e17242d885af0296332c2e685d10ba60c84127896511ba248c6eb89c7133e167c2bb8573154a348468180f10a02205c1df83c3078201e442287b70dbe38b44e8424f86420e041278279807200ec1b5424f87022c2c72a85d10ba60c8420587c107520eb41df83c305b21edc54e8817157a21140df8e2d0bfa150451680838fd21b5c3638a13142e07d46ff40818aca09e404089c9049e28dc6e68a5f0b7a16e4041424f946e1f0c12785bd0b7223e449f897f14be0e0476e424f94be37cc6ed40818ba6174447c893f12fe27245308a3714be020472a8f2d049e103478f88171422395c42287e9037e29746e585fc84f3159413c8e191b39117636687b6810703641bf87c3081a103c3df83211caa2c2c1a18df303ea07a4799881901062d6c3858e4708b93ca61e18d649c330c842e48e19138a16c40a5892311ba258c2e885d308161f04753c3ad07520a9c16c8e57153938662f685d10ba617241908ea706fe386452188f112ee24dc5208e550b6228340a586230fd228fc79487c1075a1bc437a870304ee28f454e8859157a1a5414284f90d9a07a40ec862114713ca63de8f1f0e9213f455e4e1986fe17bc06c8e19014604ba70cc37f0ba2174c0408a89121a254c79487c114361fa45418703153a386472b4ea78ba2174c2e483211d4e290c4bb893714820e0472a85b1141a052c3f48a3f08162a946e88d21075a1bd41108a9d10b20a12753c5cd1d4e264c4bd8381081637441148789130d3a9e2e685d10ba63cd4544890d12a6102c1b98aa51d4e0f0450d8e570fd22a743818a829e57132c4b942798aca367419085d30ba2173413c896311ba248c4e989c51bae102c5528ea91bda374469080d917562a741a181cf1d5909e62e885d306423cac1bf8279148625dc49b8a411caa102c5528a0d0c460da46e88d210fd203fc1108a9d147e20e442c86f502a60a141d642799e5e0204544840b04f22a92040c5d10ba63ccc20680809e5717342e885d306423cac5218977126e29041c0840b154a28346f683691ba234843f48007001202d405e8229153a28fc79cc3430efa1bd40fa86109e573cbc2e685d10ba63cd4544890d12a6102c1b98aa51d4e0f0c1e08a1b0fd22a0c3818cd11b963caa79ac3210816093c01c803b06dd093e1c08b0b049d37361bf87c3081a103c79a8a8914361fa470c811d1b993cde0f483429e6b3cbc47d8f32978b1b3431a462386420f0c5e2427994361fa454187030b923cbc040890d12a6174c2e88a9d04f2188a75acf31074d188e4a9837f01b23cbc54e890d06420d0c0f48eb4810303641bf85d10ba60c8479980810c460d0a13cc32107822eac2d88ead029609e2799c0d906fe0c8472a8b0b068607a475c8039006e04aa798c2770d29376e3e1840d081e0e0472a8f2d1616376c2fb85f512ae24bc0df87e91082253c2a28abc9e5f02a405285fc97373344795424f87022e6c1274f2d87023922716cdcb1c593cae41f8e2c9e531ef45524f27878e1e9c15483a69e431c0c7024f1f881e103454e45658aca27c47908f1e9e4b000c28f84ca9e471af44964e0b864e382a790cec31b393c7e2b28f1b9e3627c278ec7c3081a103c3d487a50bea23ec1e384f7157d3c6e4f68d9d1e2b26f42e689e11bae102c6e882291e293c6627f854c9e2f25a400a8019002e231278ac78913cd3c4647d8cd11dea20fc27b8e2c9dff16ec51b4ed58f06291a2b2ceff13ae0dcc76a8eff13ae15947888ee4832f065c05d81529dcb31ec1e28321068238646b6899b122a16fc40a882d075228cc77280b7032e063c06f804902593c4676a8eff1e221592789c78314a93c4678289d69e1f0b4412a4f0d8a76127c2654f0b8336064c0964f07833e172c54e4f05878a31ec6b687a70b7e0f1452283211336256c48a8cc91c320d040f488151032032c416885d0af611b45198f0501be3ba402484c908c611843be4f05816e02e41d5877d05ae) (ReplayFast.packedGroup 6 0x210440a85450bfa06540df4c258b92266c4ad89150eee298c2d784cf0d121a0c13f82810a4211cc0cf8c249ce7158c7398ed78c1e1df26fdca81150e184c4cd895b122a0d0c7a08dfb0ad63b5c7234dfb8b7217b472b8561102a1d243a988810efa21e429086f90de609343068483153a132c2e784ac86ff02042b28e5d06fd1eb654d848e86ff275c5458a4506fe3cb472a8381133a245c19087f1150e37ec53183bf0f5a2c7c19f834103d2034c4cd895b122a3ca454084dd0d3216d413b8e6982960eaa6fdc45d150226ec7968e55133a266c4ad8915122e0c843db869d0dc21b8c03c81c51cd2032c069818b02963ca41408dfb07593ca673985f50a8a2edc7218ab71e4b18343be4e738b72158c40a877d0c1a1ff26fdc99b12b6245420384091d0a1bdc6fd4e699e5a39541c0899b12b6245419083431e823d143be856b1cae210451985470bf61d240df86810326063c1d6437f8c263cb472a83811336256c48a832101b20dfc1a183bf1e82287c3f48a871e8a2eac2dc845d102a2a0443c87b70efa1a7430684830a8e2e643a481bb0dee1be4799424981022a342b282491cbb1fa450f424f89363b4a124c081151a275c5458249049e39a472e8a6e9cd3020454589d7150e15943f88e731cd226ea778c78914f139ce0408a870102275c5b0811d0b9215ec04185b114c5093e12480811516275c1c085650fe22a34190824f1ce602044dd89d7150e39a61c0899d122e0c8473483bf163e0d042468b9a9cd3267448b87b70d3a1b84371807901e215ec2368a330a8e13343a9824b1ba1093e04089d715160e045468321049e39ca72ec38106423972127c0811516275c1c08a8706422d841278e2b877e366e1a08b9b819615ea127c08113ae2a1c54583810c4639544eb8b61023a2a342af899b122a298c2b9857b08ba1edc0418a810d3a1b842d885b50a5a13a422a824f03763c942fb424f93ae266c4ad89151d0a1bdc37c86f31012221c6cd85a88493020454589d707022a1c2b287f11336256c1908e69033e093c19f8341019615ec2368a330a8e13342628b61049a092428e875105be205c41a836b0b0e02d40854b6188da3cfc519424f81022a2c2b287f1150e39a40cf89d707023954546832107420efc1e183a316c238ac53189bb033e17244cd895b122a093c3db859f0d3a29545198e850b96151c16f8b9a9c57020454589d707020c847158e7394de39760fa834301962fdc7394e2b810204745438e2b14c52b4e0f28ad29c5717244eb8a8b1caa0e044cd895b122a0c841d0824f0b5e11743db84cf15021a7474286890a421bcc3068e2b0b512d861e180811cba2d8273fc59f0aed2d864eb83811caa26ec2f683c30b92157c546899b122a0c841d08a631e522004127875309f2167c52a8a33099a13141258b609cbb020472e89d69cd30204778808113ae0e0473f8e6914de395436f8f690abe2a344ce899b122a245c794880109d613d458f8f650e913da64eb83810dbe397273fc0811de202041e183bf13ae39542af8a8d1336245473f8f69150211743db8a6f0d3a07d47018e730e92187c40a85470c0621e42404f6987460f0c794880109de1a1a73fc0811cfe0f0c1df89d71caa157c4cd89151eca29bc79488011ecf13e47304f6585be2a3422e8a810dee157c4cd895b122a200427a84091ea939fe73f8ef1988228ca73fc9d70786397672a855f1336245440084f909ea396451941d983b23bc2040ce5d0102102c5a08e7e9ec7151c4e14f6185fe1d427afc48f0c690dfe1bf8ba89da715642c44e5d810239746ce840b06e63b4a7aec2fd0d721d2a7adc6b70e913d6605387509eaf02a46e54f559be638b42fd4f538aa616227a8c5470df61d227a7cead0ef937ee54e88171cae21146fd4f4d8a8e1d4273cc1bb157d3976040840b1cba102c73c87c09ddb36a42da4e798aca02043f287e714321bec3c08a149c6b38d42d74081810239e44e983731dd93c06362862e9ddb3bb473d8a409ddb3bb44e94e7986ee0204780892311ba258c20587c3168a174c6b68e789e03020473d8f4d08163c027a6c0811ddb157c2058eec9e9718d47a4c9350d313d1e2de80db182d3d1672385610a8a17d27a1c19106d13d062b7856d0b72391a79fc5471cb13cf632d86d70c613cee53e860114d53ce62fb85f5032206fc2a28de69e6b151c62081770bf53ca627e88009e4b17ec2a288009dbb150c35187489ce70e047348e61077e2fd2040c0811b3939be02484c89c6b06b42da4dfb9b9637ea716c1bf102e211270cc5fb09ea17da44bc0491e49020e0c080c501ed020604085650b92020c5448a5f121e26542d785b108161f0450d87e915061bd453e84dd09ca2c7c3db845d155a12440c0857a810739cc04183830c462c2c2e885d30b920c842b2889712c6248c4e485b10296270c70c87c1075a0ea415382d9077e2a7404587b713822af4431869d0fd2150417f875313a1386649189630ba2174c20687bd0116270443187e913a237fe2a38df58e921d4415782fe912f020c1c18623161617342e885d30102159472a840b0f82225c49f897f14221fa452e86fb0e06372c4108883144a01242658e350999225e1c186231616172419085b102960eb41d48897014a028c097833d1d61225e16c85cd0ba2174c2af8df50dea376c54e8859050a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4084810311b623bc62085470b0617f448381b71a5204fc1b383931fed1cde46a88cd06d2410439b8d29094e344a820c5cf1db540fe084858aa07b004c008800f1cf6332a548c02f00620d541ab8a91085e1f6281dc02f0026004400780310f0a17a41aa8357117a0e1c1c483d91156230c4738229020640e6193836aa06f201c43483ce952300bc018835508760d5a39ac0130022003c39a878712511cd639a8a90a00b178c2d74a918de2241c3c28902920f235401188ef1ed2128c2e5858d0c86192c3048adc8e6f235446680231f620da440b8cd110e23dc420a47358e6a1bc40c6877711aa004c0088023001e1e143c388bd11ee156c2ac86430c8a129c56d47358e6a0bbc39b8733120e40145488013001e004470488bca06b0f7c1da5033805e00c4818c3ef06ad17a61b883770bd2238a548c0130022003c1939031083622a239ac09f0e62241c0098011001e1cd445e806f05362a448029032a063004c008800f206140ce0098011001e3824818c327063e22a4471902f87b20ed2802c033005e004c008800f0f0e403c47b4a91813e01c4037852f0a6a235c036841b1522004c008800f20092dc62078b70a05b0e0c5d4502b82fa05e460b50298a8e23ba813c7010ba21efa812c547118d408e0f78eaca0430e4c6e0501f846e0c2c17b501d878a1e9a80dc68f0771406655e9017953a40562088d210f81404e14a8694a023003c0088013114d403e2a9857b1249403630a87a48acf159c1a1500b95fa231a30ac77d0c2a15a2665cccb124940260168031062e09d2803cccb0b7623ca802c5b7114d400e721884903f140063018605156d3ffe0fa83429ffb1ddc2b64ffb88fa231a7fcc6c70d253fde11488aa9feb1ac40104ff388fe11dc5584ff18a5a16d27f7c1a703913fb60fb8c0a9fd71b4436780789fd308a4304836b1fcf041c3fe4fe581e60d4a7f1c3bf06ad3f8625284a715b10fd61fa83f700f13f7e66a87b31fbb1ebc1f383e90a1201e27edc15f0b6931ce50f878314aa1e0453c831f06e20e5c1ca89bb13ae040c6394fd98b9633e27ebc3b7077a0aec2014fd5876e0aec1de4fd3833634a27e8c2d503ae0a0a7e7c3b707760bb45b24fcd842218c27e5c61f1f931de419f4fc789da12027e2c2110da21b3c1a88355031201e2557c1ef155d3f0e1e586bd0f4d3efe30283230ef93eee2ff86fb1f76190a7dec03d1f7d3eee37d87bf0a3a3ef401e87c11f76067c2ff86b11eb22024443861d0a3a115c2e684a89f831e0c4c94fbf957a3ed27dec6fb0bfe1ac43a484bd0c393eee16d8b4e9f731df41b483670c1203fc0808ada9f6f0e2402d4115835204527dac51d1f67067c54e4fb186d20b6c1b5449b8ab2126c2c64faf819a0c941a04ab98c0e2ae27d6c6290c56142a7d5c017003201027d4c46d0ae53e9e2468c889dd702a40518eea9f4b0c543b84fa3860209427d0cef906853e7e0e882a505093e760ea81fa9f37079463e4f9985820c6a7cbc6b10e913e561d3867d0f813e4e16483f89f233e3c54e47fb81fe1fea7c7ce990ef93e36234852b09693e2e2a98c1e9f13183c3fe4f87894628827c2c7bf18461bec5384f5981523d627c1c40d1f031c0c3e04b258dc22c927bfc47d17ad3df675881f513053dee01e80390b193de6405804c9eef095c7bac253059e0c027b9c3bf08993da62518f1b8c861ddc2c44ec39e3609244f88ec31ed13dc679f8f6d176e3dbe2df86b70f493db62e08f6b87921ea27b4c24913e23da43e14e798a8e310471185fb0b8239e27b4c249081627c27b2c48510f220527a2c2fd0ea53d066598e23176d3cfe1e38f338d721e9a78dc2491e353cb615987a69e530f1c3d34ee984aa094c15583009bf71abc3d34b61824609522b2c2490aca27bc5b087e713b52d8612489ef13e215946fd8ee913b627b44ef89bd12ce249c47087e913d62d842e68f2913c13a9e19383691bda155c05a80bb1d4e15aa794c7891dcb392c4f34b618a8e390462087c30f7e16f45b087011c020bf46e182b30ea53aae30582230c8937ee12489ed1bae09244f689bd1dd227c44b389270aca276c3f489eb0a8e3aac6fd8c4111f63b92755c54713e2047472c846d1b3a17247554f158ae63c16233850109213ba612489dc9bf7092449389f11bf62d82772c5fd0b92174c4f185b102960c9c5528d211a0605d47164ed9877e340a755c9e31ce716c472ac0830af537ee1248f1513e12d863e187bf0bf6103c206870102ee3d52124c5650102275c124837316c239ec5224b6193ae287c6fd8a8b0fd62a1c6fd8a8b078a0c841a080cb0aee168c2bd8b61137537ee1c08e7b1e0a3b92124c0810aca2a3412487e7143d0dfe25184c4849302044eb899b12b624545458381049229141bf8eab14dd118e2fa81950bf90dfe0408a8d0aca39740408a8d04920dfc5458a450aca118c3f84c258a8a13ec3a448998a8e28ca231ca8d13ae2a1c7968e550702266c4ad8915064237ec2318a811132034c7398c250efa15a4307860d1db130964eb899b12b6245419085550f6e30941df86a31dd1226660c834088c70e044ce899b12b6245448b832108ba0efc58f833f068213ac0f280d31c8e3ba431a877d08c611b42b48899146537ee54389d71336256c48a83210d3a1b345408dfb01b2034c7398c250efa183c30687f90ffa) (ReplayFast.packedGroup 6 0x231401188c30b762ec45484023804623fc016890f0bd2245c01785a111de23dc2a985cd006600c45d68e45120500be0168d13121d008e008800f002600c40a2802d121e35fc462802f11b60e5c477847d0046237c0a880210d6218743bb85bb1971008e23e831f11aa2334011837303ea2bf47ff8e610c0a180c06d80d31d6d00be008800f002600c40a2802d121e35fc462831f0bd2245c1ba80d9005e240c3328fff115519960098011001e0e54332900900420b863588bf0805f3eec485802f11be0e540a8c66d201100be2ff80130022003c0fa900a805b05140178031005a238c1ec835680e31bd4576402d828a17a448b80130022003c01688ab00e223fc0a882e1122519563858cd085c30ddc18f88d5119a00cc00980110046003c01888f30caa240c319865b0c6a23bc010869d0a7a1e943d383cd05c21c046908a9d157a170c665465586ee0c7c46a803300260044011800f006208a41b387f50822232c31a869d0d8a1e943d38021079a0f2c37d87490f7e192c27a8fbc82a3004c008800f115601c447f80330026004400780310c6a1a7436b8e93004240a43a440718742004c008800f00e2244c1ef81511142219c41f81f506ee0c7c1a1833f02f20f4c03182ad056a095c7408e610c0623cc32a8dc308fa130c0df85c70bf9195643a880b009a03642404151801e004400981f506ee0c7c466802306860cfc0a88e810c0a180c55b80d3199505460bc800f0022004c48988d500461a7415a83d310d620643598bf9121501c60fa8377063e0e8446a80231f860d0c19f83cd11ce2af45db881510c220dc43c88f300e2036406681510caa1ddc74086210d62116c2408dc31a7a0c02479c41306d206743e148e78d76398430ac4f90f4901c60fa807106ee3f0c011831f067e0f3446a87a50d7620544168343119a185406f80b51f623c4230ace4d0c2901c61bb81f5063e0cfc1e683431f86235446680230f463a0473086050c0613e455b80b51f623bd2016c02d200e01c232ac31f119a008c3be8fbf0c062adc07f80cd018114f61e58f328a6f104c223c10106d10b8646a88cd00461efc3e08749033e104429e8543157d01c601685e9122e0b841bb831f11aa233401187a90f4a35b468888fb07961a7403888ff0d764062170c033002600440078031004231ac47f809f9aae1e92038c033006219a431b402d848605142f4891700260044007891307be00b4461807112161fa43d94071801e004400983a119960ddc18f88d5004603645d48343056201c404f85bd0b7201ba04fcd11056223ec04f880b10ce0b540de83d285ab17f40978547009d027e46a88cd0046390c66881cf03a2104469e8d2105c101c606c88d500462eac2b6817d09f201be1e9806d900e21a2016c0130022003c1c988e7004205141ef8377063e1e34037806d005e00b401882d5027e06dc0e1807105f210dc1858447076e0ed414d809f161e05ac271853704e219bc39688ef1c661a4a29bc2f90026004400782410e5a1a4c34e90250ea501c60098011001e239c010814507be01bc036802d00e200c41358275043e0d9c20283b7076a05ac175829b013e0904271872d0caa23bc2a88b670a6d239e0a283df005a004401883172012235c1358663082e090246bc7e9171d0b561c9814507be0ddc18f806f00da00b4008800f006203f41b4836b080a087c1db83b504d606a4171811b02d60a6c04f85db1acd05162f488e705aa235c47988db122e004c008800f123a244c81988c506ee051420588d5119a008c5a08b710f822d1475341458022003c0099033118a0ddc48b840b064e00bc016892501020e4c1b480fd028a167c5a088f691e7004c008800f1996245c00780110026244c48e837d206623142058327006600c406c836711e637dc47f86d71ca618dc45e86691fed23ce0098011001e24744628917081600cc0188021163623cc7618903192623fa6fbc343043e2354466802d00260044011800f0062073c0fb81f511be0c5c137866311de22f423e85ff0ada15bc30e8e491c8637da479c0d906fa102c19388d5119a008c1a18d9d0f822d141b48367039e067469080ff153a3a647a748d7801e004400982d5122640cc46287e711ce0c9c46b88a719aa23cc808837511b63a2481d8d12a023003c008801305aa244c3f388d7114e335447988e7064e4044744903b8aa600cc0098011001e00c43c087950c6622f46ef88fea023004400780130bd2245c68988c31522239c807c40b064e2b32689c02f005a003c1cb8783029205140e1811a95231e0c49449078b861e9216ac8e70026004400782d5207a231216ac5e9122e239c205832711aa2334017802300620d541ab8371077e1ea47b68f27074e34445a283670b7e2edc16a8cd08fc30d5421783568a37146c39bc45909a117a60078011002617a43bf891d006600bc3c388f72022178c2f0809f059a403c008800f00261e1c47b8785117a40ec46285c9063e235446680230b16162408481071fc21cd6305877c8bd31cd4017802d0026004400780311522231418f87370fb2101420e841f0efe1e1c48e878511ee046c2f488bd04820d9c1b482290206237c46d839304d610dc09f47378022003c0098a91118a0c7c3dd88d5119a00bc01687df0fc21f8c489891d004217a481e87850f0e22f447b90070e6e)) (q (ReplayFast.packedGroup 6 0x66c37882df0f5a1a743d387a5077e05f45ff89790aa6170c0098589153a126455e865907960f1c4b4896d12e234b468f823a97ff3b9c2e6857f012212d432c8577020636744b0896d01ce34b444f47ad8b9a15fc05880af01221dbc4c88c23131a1eb43178631091612d432c81dd113e15dc0738bfe8f5b01ac3d6862e993b40ac55e4c3788da18ba60dcc1b0d9a1b5c4c68c031321306e64380fd186e023c04680910c5e18c423681e521163c5c64e89790aee032c60d4c9d815a02ac2a9856d0196036464e508b8c6218bc23680fd015a02ac105908b12f2154c846c56d019605045ff508b8916227c0768576986f02b40558c36a10b11b45c487a4990f421454789890afe17342c5858f0f7e1f0c64390879a62087c4ac5085a10a38dc2b98978a10b42142e6858aa10b17345478989210a154c4bc848b0c4e196c4c8865f12ea1efc61186f1131a1a542bb89650196421c4b09089870a012409550878f7603cc0738ec3113e0a5c4b6508592ea2a3c4c4806b130a17343df86f10936163c2c58c310eee156c4bc87c305be42144b2866313221bd44c6857308da12446238a9aa10b15cc4ba849f130a246405088d308da18840f587f919ee2a72643c0ad015602341b8837d12c2030e0a381490186046a547c5cd151e25d461dc919016202bc05088d309462eb42c78f1b0eee156c2ac86f10df61c1438787c30c9226444c6819b0d8a38a4643876e951f17344c28091011a17fc05680ab011e2a3c4b08c3b0aee032c0798f17210e03f40a383711c664212843cc2d0b1d421661689190142234c2c4858f0c923c6c2ad855905ba1c3c5a087fd03362082547c9850f7615fc04680910bd630ec2bb8fa9151d420e2d88ce0951f04742ff89190142023c04688d301221874310869d05663384547899918023eec65986bb1d9a2d043888065157a225454e819b11c633f4840c5490bf52a3e034806b0f6e16c454783e5010530ee61d8978a0ff16bc670507d81e615da83dc23504dd41e631087790685343605780ad1a1941de36784890d2614cc2355075862e1db2839c3f3155941c61f283b4a0df1a7c34149598ef62562836ca0919622802835c2970d31418e1aa83510312418a834c35120cf0f841f18078a0cb0d541a886310c6606242849063859201e2830c2df0b9a38dc2a9819b0b12147c5d1505f852a1ccc34a505d852a0ed417a86949f030b447c0505b8f4a1ea435b83c9176d41661ee815f0315415e0bf816aa0ab1ecc3d783e91645414e55683f70f6541462bd862d06ad2fee35d8bfaa09f388c2fa85f70a7605d455f504d9eda16fc79f8d40a09700ac0148624a093236c19487fca08f019445a86bea08b03b407a816a9fe33fc42d8504392c2005c00c8015118540f618f8ddea07715142dc8ea6a067062407b50298de627a27efca4b04f227e2769c4571da512fe236857b019604bc25f8974801f003c7ef4fdd801e3f721fac00f07e93eae0078faa964b003c5924feb801e3faa7e2c00f1f8910a600784289cef003c73b4e3d801e38f26dfc00f1b7d37be0078dee9b77003c6dd4dcf801e373a04ac00f0129364e0078d929b73003c6dc4093801e024a020c00f0081025e00780968087003c0214045801e0112373c00f0dcd343e0078d0e9583003c5604ceb801e33aa591c00f16452e760078b9c963f003c58f4b9f801e2e7a571c00f15c52bce0078af2958f003c5634079801e01e2561c00f15852ab60078aac958b003c5624d3f8efa1e946b6845b0b7e16ec69f50258a121242804c4910af53fee28084e69e9f060c0b44b65801e2d7c3ef891b2012008404980951e9e22a42168ffb16ca3ff48128ddd1195409648d869520331bc45524ffd85720a625b2c3ef16ca0d427fdcb6507de0d440078b6516be1f7c48d900907de025444f8ff7058e0d4c7fe88af04222c9418d818508913d3e5af87df1236402401083ef0f6e3fdc7a786f511952d960078b5f0fbe246c804802107de025421a8ffb11520ed43db8ff716c940460c2844ea013003c44f8b9ea00f0ddc62b4cad870e32b27d9c5131f653ff601086130dca232c37a87c1081622a449083df1e9d3fde007889f155a0fdc36380210d9a1b5434e87b31fee1f7c4904ff79242246c7fb88a91ff72e0c55289290df61e2445e4ff787ee3fdc1c3821706ae06043d9843516713fde457805b1b8e07944928ffb0c493d3e007809516ca2ebe5d787c09e670eb475bc1d704613a9e2e685f4955f11fc23b8aae9d271c6432c4e898b1a14742c54e45844e3a7c3224ab183e607ac5584e3383de0c8c1a14df7820604a25c7c0d9171d355e336879e9a271cbc809490b8092242a665cfbb0041324e22684490ece1fb25c7c1f51ffe1de457e4a918e0a1f0248bc4710c061882487c80b0095242e24e84c8920716ec61448ff8aa6163247bc6090c161ff2477c5af11d714d434948e3832606543e148df9fa2134434548db8656155c3be48d58bfa144c2a448cd88fa3ff45d2466587ca0d5a007c00f11d517a621083b48b43167c2bc4151968a37b20a2c84d03f500ce28e86428063214c118402d85ea10aa011c29508420ef2009c5d5093e1622008c6030ff9003e0a2800f0022004c011891307be00b448787e70f6500be06c8ffe80470044007801319960044007801300620514016890f1afe) (ReplayFast.packedGroup 6 0x101407e8449027e0efc862487b863e02bc05680ab200e0d0c1df80cb0892320c09f47fb8ff6167c4be85cd005e26544ba824f0abe0474048808f011a191c78b897112320284469839312ca07d418f9007068605e477e80df105220ac55b822106ce10442098ef68ff70244047808d0c8e3c5c017899512e2004c4be8c5f063e1fec1c9896503ea3e823fdc0af015a02ac0a3814901fa431463083688c8f2ea43fd8999131a1a9c300887b12f2187c30e86471f512ea65d487fb133235d44c886b11ab21bc43a485ed0f7d35d64b88d590de235d43e08aa512ca10144b683871a1935664b8887b12f20234047809119c21eec632869d1d7216bc63685930ae635646424eb98ff6266434e87a7077e34445d485c10b7e1a3c75c8405217d3ae648c80a111a61f045a08b4512fa1e244c48afb0e220ac455f4c658d261a5461790df0f8636742028c64975325c43fd89990f4a1ea4660869d0d621aec35e83bf131a264485d88fb17520dc421a838712ca428c75c896ca147344448c80a111a63db45528327176e34846684ba992e221ec4bc87fb133202bc056808f011a019c0488449080a1f0c1a985c901da2ea4670907f82d216c243dc7fb133216ec635899112e202b443d83d91752209c4b287a519821a744c68eb9876a2a9c61786931aeb1bc438c8c43131130be047808d0122436c6704ba9811e023404884050f821f0c37885c919c216c41d987a519821a74851487b8ff626644b68b710b7625c43dd80af015a023c0468aa51b3a10b42e8887b06e235d243dc40b064e16ec48c80a111a61e947b68f271a421aec55f47fb92e20fbc3db887b12f202b44b883ef015e2ea4224838712ca113c3f4899120fe258448c80a100ce234c3fd8c2f03e607ac1ab80f9018a0edc4b68aa516e23e0c3808eb8985f1a7443d89791d3a25d23fdc9710d3a21ec4bc80ad07de02bc5d4844906e2113c3f48991070e41fc4b086131232028403488d303ca085c30f81df0eee1de41da8d1112da2a942058f830e020da43fd8a9c975341fc4b0887b12f225c41f790e70d3a2d7c84f843513220d4461781e50c3e1ddc2ff856d17522622873c97121cb0fbc3db50e383ca187a83fc87b12f225c41f7838906a6032c5fa88cd12e921ee4b883ef10f62e6e1c48fe490f725844b883ef17ea427c4c8907f0abe21ec4c4846d17362ea243dc5ff0df62bec5ac86450e961d247018457059e0aac12282ff0a8e120443d8862975300bc4ca89190142234c3c4897d0b9a040c769837d183e306c67c87bf02521ddc2ad89590e0206ec5d4861ea0ff25844b883ef17ea18743bb85ff13121e244be85cd183d37ae2ff861c9ab317fc653402f8f0225d4017897913121e0c4be85cd094635642d18cf912c1350e18f8d429ab3184c01789790f061eec048808d0bd6023c03585730922119c83f4bb5803a03da547cd590ad100be60a8a8f132225c401789990fce2ed44ba8deb17992a3e4b88bb5151e4362017cbb512e2023c04680911f7626443f590e306e20e2c1ca83971e2e25944b0831f005d438e05780ad194211425dac5ff12e202c405786f10df626443f587710d3a2ed2870c5cd1ea5437e047808d0122172467090db0b61437627e84f70bf9436e27290caa1b317fc32250d78d4e18045ee861f077e07941a850d583ba085a869c6b5176d43463ca8572a19f02bc055827503ba09ca866c27504e6077410d50cb811a019c865801b052e05a2865c08f00d2227c0b38298896f11a425b50c98d8e1eba863c7030ea14316065834101e625a2861c0b1015e1a74353876f0cb626126c2c48b1b09430600d8168a17f0ed4205896ca17b1f0c0cd858aa17702c405780ad0f4a1ea434e83bf0ee2113c3788ca0a17317143d450b78b8611e42b450b595b61922859c62f0c6a098433a50b18e0633ea857c6b90f4e0ab43a54ecf8a423b3a856c20b06ad2e262368b88a15703e41ab50a98a2614843a450a789ca16ba852c70315392e162a9858b123202843df87c30e061c040cd8b84a1471a544c64ba9953a073c3fc4b6f87062ea406c8b6ea14302cc44f509f8fd22d7a84ec31f0681426e34e8c0f0f5d42660b383baa12f1a9c30f5095905a0372656c0af0156023c120837b06ee25944b88cad12d1424e35d87a4a123088c3fe4d27879a349c1a3508f848209aa846c57b018a16c2845c5730af6039c2d44f8f8b7615a279bc5c920fd321e2dd8ba698ff059c2da4c71816202bc34e86a718e12ece05780ad17652ffe228841b08012a3e05780ab043e08a44b283950cda09ca3d6c3231e6d004e54789890f5a004c32d89910cbe259464380fd12ea246405680ab0142234c0818109020e25840a3814101962ffc2e6824f167a306c56c4bff86f62ffa60dc4110e061f125ffc08f011a0244194897107123cdc78b4013990e03f405680ab011e023404889850b9a1f0c009877b06ba040c4b08971028e05041c48393019631fc78b4013930a17344ba8c870f861efc16f819b123202840098b85953a2464469810706c23e3a3d6c975151e2624643857f01221eb44c285cd17fe25e43df86f118362e1425a4c1b81fa02b4055808f00d619642b984910206007c4b0897104760e4c0a34bff81fa02b4055855308fa42323d6c975151e262464389190142023c4698c1b133217343e187bf080a))) (q (q (ReplayFast.packedGroup 6 0x30045c24be18f761e840088985123202c405780a111a61bc438688110ee61dbc4b487ef01e6372c1c4862d06b112fe2e085bf06f6344448c80a111a6012425f870d0e162a7455e82b117770ab46e144bf8f7e17b42f784cb097e1332582cbbb160a305211dc1dd04752c164ba8b0517c22642582c6390022261433380b1015e023c048877f0f222c125ddc011130a2eec3c0898917de26443338cb70f3d2fbe4ba8be18a8e32f43a44bbb8f2e1dfc5dd8991133a1e043c189891aa225f25ddc011130a02c4057808f01221dfc4b887eb0f022c163ba87730d8a1d0a1eac7eb1c1d00465f78010805f077c10b4011802226740178c0f160901b603683d4960b00bc582896100222674047808d012226645dd87450d621fcc5f08f171f420e4c4b28c4f1d713e860178bbb0e8a1fcc4cc86b10022267405780ad1f42106c7e5cd1708913e86048808f011a2f8478b8bbb13321ac480e896c97c300bc5dd87450fe626643588b0512c20e245f04bbb805e00444ce8bbb13213dd623e81e50ade032c1ac4dcb8b7625e4638c0f30af5252614b8694805f26545828961015e02b4017899918e225244b883891aeb345c2294bff81e60d5a5f0cb0512c21e9c3d283bf0b763f944bc494992e200444ce8091011e023478b837713322c144b08be1072625244b24be1815e02b4034806717fe114a4a4cc71002226744a48dcb0f4d00be4ba8995002226743d787b30d3a0efc01789651aea0ddc0fa8fca805f26543d983bf0f5e1a745828961011e02340488fa112f22f8478b8377005e26242ff861d08da0c7c862857a97c33e844bc8011133a1ebc34e8b0512c20e345f081e51eea187a7d0c011133a1ebc34e8ba51eeb17fc75cc785131131c6008899d0d6231c44c84e678d62313a582cb051332399c4c88011133a023c046809112e21f8c6388f751d723c5a7bac011133a1dfc4ca837d160a2664008899d12e2399c4c887e3176625b4017898918e202bc05687a7077e113c596840504f225925d9c3d917653cce6688ef7894e3f6275cd01d0f4e25b41df89710fc62eca6bacd7512d1399e01789890bfe2c144cc86b10c3a11b4008899d17de26541be8c6b0b7625e42bd80cb0f0e25f408181290bde17cc60f858f0e9219044ac4dcb92da0efc5d94b05960a26545f7c01119752c16008899d17de2c144b84bef802226745f78d7592e235663ef8b5e97df00444ce909b0122023c0468f1717de00bc4c485ff0c3a11b44b88011133a1f7c3d983bf07be25b41908d9a9a771204432c87d10ca0bfa5f7c011133a426c01789890bfe2fba641c31f06d5320623e8c808ff70404096464790be0bfa16ad0cb0b61092630281cf0c3d00be5e880118122023c04686471e2e00bc4ca80a111a61fec4b0838305aa25940fa80110eee1dec7408621067e0d0c62282b509f6116c1df80d500ca20645fa887d10c6266424086b100923dd46e140118122023c04686471e2e0b544b281f5123202844698249133235b47e188e71f7e205400883250ffa245c4ba401191a6028401789950122023c04686471e2e1fec4b08383049226647e18d6d05aa259447388151f7e07d448c83430efa03340084249805e2654048808f011a191c78b87bb05aa09244b6896503ea1fec4b0838312e20f7c6418343188a032c4bc87b71cce15ea641c9710122023c04686471e2e1eec16a824912da0f7c4b2877917ea3a025dec3df0f6d0b56017899505aa0244047808d0c8e3c5c1908d3b0bfe1df464187fb12c20e0c3118b71123202842058aa506d237446908705177a2a7422d883910b218840cb8f9f075934ee017899505aa320c3fd89610122023c04686471e2e0e0c3118b710642090c48c80a108162a941b48dd11a422a74410883910a6065c7994c838ba2367216ac7fb12c225b416a85d116b61efc4c4851f19f22e163c4897c85ab00bc4ca8091011e02343238f170ff6258416a89991f8635b405088d317521aec55e8b8498c31c443e082db21b12e161c1891901422e125d4cd6d0706246405088d30f4a16fc55e8b85863e14dc80b42d584860244047808d0c8e3c5c01789950ff625841c189710c2602bc05683df063e14dc5c28ba9089e1fa44c882d501960364066897917ea317c641874b18c2341e0fb82ad067d320e048808f011a191c78b831f005e26543fd8961070614dc48c80a111a6348454e857b1d32321216ac091011e02343238f17063e00bc4ca87fb12c20e0c29b89190142234c1a1834103ee2fd462f8c610e961d4c6908dcb104205d40be880f05a9318648c80a11a7a341a62fc53f0e021d225d4c971086a1eca5c2c091011e023478b83df063e02bc05680ab00d201ac224840506ce087c13581e504360d0c622801f019640244bc47fb92e20244047808d0c8e3c5c3fd8b85063e25e408e802f132a246405088d306ee34445d4839312ca07d41a180db01a639343be8e991062210408581bf1f622d2c54e4ba9805e2654048808f011a191c78b837712e20c7c05780ad015621ec0f281f512ca09ac10f836706d6101407e84491a7604fa5c2c9790b9a30c45a083610aa6173448c80a116821efc3be85ff0c022e1483047fb8122023c04686471e2e00bc4ca83770ff60244047808d0c8e3c5c017899512e202bc05680ab063e21ec0f281f512ca09ac10f836706d6) (ReplayFast.packedGroup 6 0xe0472c824d067e0d1c19280de997712fc35c86b70a8e1d446b68cba9b970ddc1a04cbb8a8e004c23684c50a3a133448c80a111a620645db8abd109e218c4068c2f19a23ed417f819d0702092c1b64c2f85f60b3c02583831d72004448c88d3093a19143bc860b03f62adc5f7c0cd0685227e25f89190142234c4ce8d6d113e26442a386b70d72409c7078bb70ba633445dfcf81218d227e4ca899d097e1a7419880130022261405880af011e02340488c79010225b45df86f119761efc85d8775196a172467085bb0c561d0c2d889790b5e30bc0b3848b047e078c44f4bbf866226544ce808112da25941c084bf0d3a1e840098011130a02c4057809100d61dbc32d8989177e25f46e58705131a1a543498a9b185e0a5c273889f17de16c43e1859901920c7c6888f11019641ee3d183409b9712fc34e808f011a02443df85c919c216bc66790df0d2932ee25f869d002600444c2808f011a024437887570f821efc20285c919c216bc66790df076a0efc3188ca783ca401a63cc99d097e1a740098011130a02c4057808f011a0244334876f0de21efc2e48ce10b5e16c42338631040a227c0b38c71954a25b23fbcccf0b5d004e3fb897d194e00444c280130c5e40244c8854717b2263434e8bd0987726445e8c6f30e9122ee45d89908fef00444c280130c5e40244c88bd9131a1fdc5e889889177300c4ce47f7802600444c2862f20122f644c88d811319004e00889850fee25f400989950cce19744c889891976128c2e686fb1e35004e3fb897d002226143c688bb0cbe196c4c88c3b0c5231e44c68785133a004c2d285a918e224d4686c64f0d2931e64be8bd198062f4261dc8bb0022261432d89910c6a1a745ec898d1c762f4245dc7f712fa00444c289891176264461d8d81131a18d45ecc011130a1a743668bd8987722ec3c68675002226141088c790fee25f44c488bb132200444c2878d0cea08446c0898d04c207945df899d0122023c0468f17015e02b480383bf18762664580896d12e2106c2244c3b802211744c248bb8fee25f44c484a3002226143a28669201225941bd8bbf0c6a0794114891911a6192432587770ef2181c3058ecf1d3e1c547f488ba977f00444c285cd18751fde0088985177e26443338669132a25941bd8bbf1322402400889850cb6262433489650fee25a431a81e520f608a41298787133a372c3bc8367080a102c4b8896d071234326e5c7f5131a00444c286350416023c03486450c921bc426086950d260a6486f85f51b9626641f2845ca0f700444c290090c6a07944b080490452094a3fbcbbf0fed418600d80f68fef00444c2899120120c7c3fb89790c6a405e569857a8fef00444c289910cce196c4c4866912ca08a418f836b06ce066c4b887f7133216ec3c38f11933212fc4b884050662246405680a111a626742088d6d0f520efc15a8c931e2204741ce47f7a0122c443f487f71339402600889850d3a1b5c5ec4c0f8de231bc3224bd9897e26625dfc97117b21a745df89990d42263435c86b70a8e2efc4cc8fa1181d3f4e1df90069f431d14047808d01221eec70785c919c216bc86f86950f121d02707d027123202844698cb30bf61efc55e88e321492efe3a28011130a023c04887a11622019c22e8bbf07de0f7c3a0896d0cbe1592033cb11133a023c0468067012201ac4c68c230b9233842d885af0f6e13a41ef8cad803a05a25ecc547097e1d244cc86f112e22efc4c686f5181d2efe0088985011e01a4366869508ba18d40ef83df053112fe25f8bf112f12ea61e28340960b03641ba834090f70dd462244bf8022261443d8995097e023c3358b05015e02ac5ec8273219e090243dc08f011a019c0488bbf1e2e21ec6708ba901ee020c3d3901d077e25b44b88acf076e1724202841b0f8626725d4c87b160a2624048808f011a2efc78b89610f1a15dc2d48787133a1e9c1e58ba9159317445ad487b897e2b240088985097e383c1028b05195a0794048808f011a2efc78b887b12e1383e048808f011a2efc78b8b05131212fc0088985123202bc05580a11c1e032c564827504d619a410f899112ea151c18f83770e920d041b58367078a3f4a707c4bf15922c144c484bf0022261405780ad0156052413a859f0cd225f44ba89910946151c5fb84c4997b03cc65bc38d06a92efe0088985097e08443d383bf177e0d42616c0f30b512c163c28b04982b00444c2865f015e02ac102907a97df023c04680910b92420a582cb0512da12fc00889850f4e40741df896912e22f861088bc1870e0d42582c99d097e00444c2865f015e02b4055808f011a0244582878912fa1e044ca80130b52046c5648275027e079410880cb1e2e0ddc5b54b058f12023c04680910bd62b3c67044bf92ca246405088d3160a265425f898904520dec5f786490c961e9c3d287790c162e142df85c106d60d9c55e881503363fa45f08bc0981f1e1c4ce4bef86f608a448c80a111a630b44be8787133a1e9468887a70b7e17045c28abd17c21efc3e084111f692f8648c80a10e221c3c54e4b8585620ab412844bf97a22c144b287a1123202bc05680a111a61eec3d28d110f4e16fc2e083bf097e26443f68c5f21622a7455e82fd0ea625c42f68c1d089d12fe1df899512ca344400889850cb62d744c68b8517c2258425f8974970b)) (q (ReplayFast.packedGroup 6 0x3f760088fdc87eb00441fa4b2580222c927f5c0111fd53f160088fc4885300442144cd58022335271ec0111c7936fe0088dbe9bdf00446f74dbb802236ea6e7c0111b9d36e60088db8802f004400b40158022005200cc01100311b9e00886e69a1f00446874ac180222b02666c01119992c8e0088b22973b00445ce4b1f80222c7a5cfc011173d2bde0088af695c700445714af380222bca028c01100a101e60088078958700445614aad80222ab2562c011158942ee15a9036a14b15542ab8adaa14707dc57d82b5067d42863638696a12f180484b4f0380220064781509b819a0d0266cc0110bc2178c66c50838d4e339a83bc01104223f34319850920c541be5f4877906d5419e0089066a0a70b241638358a09303bc1c48352a05338dc2e685530b7630043d285690ad617dc65987c30f5213ec08f82df056a3bd2804c5cd0aa616ec6008d6d0bee2eac47d87c311c60b7c4be4ffd8b7633027f6c011155a1a52784c01100323c220d1c1b30345389e6b88e270bf53f86250853b09953f4e2ff81f50c413f1e34c869305de0a627dac011002e005400c88a89f671f543494fab85da0a627d3c01120a61eba7d0c0110fce37ba6abc3950fd6355a0a7c01f09c20a6a068c1590b61030655e87f901a2053c0604f39840a36f260ac1a918293cde0d98e749e2318045ee86a719821c3430f8bfb02fa0ac455e85d315393ae60af83ba9cef1c144f44e75835616c2723c229045a07e271cc6070d0538b67e88857176d38a607580c89c1f087c86c4db7883e107478b4da58aa62f7a089c1130125368e2918f189977102c193836e996b04340494c979d86276264acfbb13d531e615b831898e708d41384c71858a0ed2637cbb710ae0a0a636c70516ad31963008da298bb0c9c4ec4c3b93fa07d44df4c2f94061ac44fe4c15818e05a2607c47d192d301e00880151f5530164f5902913cd2ace2aa81ef15652fe60088017003200544894bd983ca2d0a5d9c2f3016300440584b5d8d4e1ac4526871b149d2d3677f87a4933b090c4ce40818662020258ac6791b492c463558fec8e7700440c080788e731ce404e873a956337cc79c4aaf8ef241224cec7bb1d8526660148ab0932b00a45574991807a3f824c6c3311d8526260148e4681031eec0404985807638a2269c4d320ed25f60528e2c92f3240471c49758c0241ba4b8c6d91f4d25b629a8db692d3181c602496581523eca4b0c03d1f69116622c8fc692331dfc63941d985520762295c2eb1ce912de29584b691a7077c7fe4115818e045245dc011002e005400c88bc8acb004400b80150032248225fc0e701910b560088b4c8163005c73b40af8b761ea2056ca43151a38dc52940a18b923672048c60717c500460088974811f0c9c704408d88163742035c01b041633aa033c0cb0add004e7e987b6802325c4033808d002240245ec898d0f0622ec4be401180ce00444c280b1015e004c33387eb0ee9004e03389910026263403580ab133101ae35084be8027004c033808d014201ac2478091011e02b43a08011130a02443c18695126231b416a40ad8f02019a055c7e70f5d028605080670d3a40245ec8991131a151c3c08c3b13110286009808d00ce023c04880a10fd61f9c4c88999097e1a844c68a9b0f021d02050c067014226442a3801308da1e044c484c50946301a050c011130a02c40578c94811b1dfc03340698452181c5e74067802611b403380691322151c262878712fa128c75c40698aca25a400889850026023424580ab133212fc34e8067123202c405780a1011e01a446987e30ee21dd45d98cb50de231bc38d862b0cd225b414e8989131a259435686af1eda190c6078eab176e127410f8ab703c64282046c0ab1332019c009846d011e0234048806b12f2123c2dd84670ad2154c4be8ce10bba16ba055c99500cf2674588899d0aca25a4033899101560fbc5fc40ab933a019c4c88013011e023404889990156263466780ad1e6e1efa056c4bf0de21c14861898881572674033899118f22594008898500ce26445ae89890aca25a405580ad0f7e1bc4632489f8f5217dc15a88e3209d02b600184bf09ee19e400889190142023c04680910b92174c2f68ce10f5216bc15a90df0d7e1a5445686f119f63342055c56512d2004c23680ad0156023c046809100d6131472c84a1094625844be838919c2227c2e485af08ce3174247489f923202843df85fb19661c444718e2c80cf15944b4854700ce266425f86a10d6e1ae44c68e0f0b9a3e844be4067802226141f7845d00cd1596198889f133226544ce8b110aca2c544c84565933200444c280b1015e023c04887e90ee21dd4334865b0aca1d0c4b683df161d2c564cc8995133a2c44047806900ce2c5437886fb0d2a26243db83df12da0a6460a8564962b26644ca899d162226644ce87b707be31c2588c69d20122f644c88e3b131926565889009132a26445ec898d0de63ae24cac69d20122f344c8489f932a00444c280b1015e12fc34e889f162a26443f187710eea32d4334898912ca08a46074b15897e1a74009846d012201ac2a386a1131a131461786f10d2a1a4c54d84e721961e144c484a3162a25f2617c547002611b425f84c5099a1ae435b80a111a632ec62087a30b8216ec7a08819100e2af43a8884f10c620bc4068c2f05fe) (q (ReplayFast.packedGroup 6 0x2f546c791c8a42f363c3d3521594de29145198a8d14f236bc67352139f762a0a908c493092e00746c1520f8a0a125a906c5050ee1480e03a807707fd06a60d48f37002e47cc901520b840e0b2a904c7710a0a12428fcc5c923f1480e90181a91e6e005c2108ccf0b5e172420b840523f1480e0d48f37002e0bb416a92030c56078a903c7c323e116462c884b4a3bf45b45bbd1df14062ddc4f5520594de2a045eb8a86a3f7363c8fd8a6ca40747cc04c801f003644cc0b480750921480617891ff8522078a8fec4210846005a8fdca7f0d3e2a128fcc7c3143d47de3e187c123261bec8cb51f59596267a8f9c2f505da1a528f8c9d7151627c41c089d7159629e28d8d1b1151547be0d981ab0b6547060c081688353026c0d4809d238210b28f6c6670cd63b0c8f5c9f513f227fc50091e99b02280a8f3d1dd13d547967618a06a3c73b0c5024bcf94aa29e45e78a32a38306a404e809b0036178455585af1fe213540b48073030605fc14e91c0a3b30c845bb51c1803e124431591c10f0a1dfc8ec8674a3c3360452851dfa3ba2ddc4fa89f913fe360450051dd93ce27844f48d8113b9476e5398a2d160e293a8ecc1e30f9a097412d84530849475e3038644a3ab154c73d89e0a3a728fc2a98a4ea3a328f43038a3aa39f1bcc048518fa31e29528e6cb1f0f6d472e4fc855313ed472630e91c78f4a47162dd8a38a3871edc21887aea2bb17842d941a9813a06a47f883b322ba18ac8e0c6690cb646028dfca81151a2c5453751bd8f8646ba8ddccd722bd46e65338a4914ca289c8dbc4a312d1457e3108b1513d207d44e7515d9fe20ebc3db915d0a5a41ac236915f235e46d62e48c1ca36710d42198770a36329f45488a74a35f369c54651ad99ae1f0431091aa9df73bec53e51ab94ce1c1453251a9951a3e3c52251a794fa46963fa8a74a34702748c04c6d86321fbc3b841a9813a06a47f883b30f0231b4315916f8cd64602636c1a90f023fc41d787b722de11b48ae85c90bb614b48358c6d22d946861c790ec98db31b47c28da6a33f0e3c1a84c6d950e29cc53d8a69149e4634636519d94da29dc4ea8fd313dd466e54685cd14a546662e68a48a32f1734525519593ae29bc53c8e6713e1464e54385cd149d46462518a4ca31f28cc5228c3914f1463653984a314592f565428a7f17aa29b266bccd714ce181c5325181847e078a8add18d14a906a68b7809b22b618ac8c08ff1091a0ecc1d7815f03c601e432981a905960c4433a5181a2b618ac8b791810bb614b43c585b50ca60ecc0f1518d920629128c0c01f0b5e1354247515b803e456c8c0518b8b9a29428c4ca7b13a229a474189eaa3033fc41d787b7076645bc236906b0b5e176c8c051858ca6078a8c0c66f0cee08d40f181e5230246148c08d8f1b4e45dc3128c0314cd461e3db87af07be1fc28c2ca7f184229b28c1c35106ae0e3407c518194f629a48bfc6010c4145f65428a7f17ae29b28bdc7c31b4d45e667f89c4a2ef29245278bd7149945be3bf916ea2eb0ff42d751739f1e28d28b8c5b3075e1eda8b7d15f0c5645bc7f8848d07660ebc0af87850cea078c03c825b059545be2f0801f091e14042d7516d950a294c5188a7722d7360453f5169941e28645058a151b02285a8b3c9ef13d627a464389dea2cb0c7c56551638f4a45862dd8a0ca2bf17848aec5af003e456e26a8490a2b30fa403c51578a0a123a8aac15f03120eea7dcc7bb002a006437887051196343c8a4828f229601e26f8cfb90efa10446f851538f1244128a8cadb06cd452e0af87830b6217242ef85990b260054781915122960eda8a8c015007e0efc833818703123c5c2bb8141063e24948169042a29f1aec15a8abea29b0a3c8a48fdb00f1452e60e910aa2930a3c14a82970f1201d426e9149228e1a4c3678aad0b6a05940b3910b003222ec5fc8ccb999622ba8a4c28f0bb643d28a3c07909ba36e28a2c6950d922b0475cd0671d7106a6178842a818f06a4063811aa28701d403b8400a283101c2048a9ca27f084489ec38706b144ee11387090c893e8e1118fa2a217005c88551398d62187a89bc3170cc609ca89ac47d17ca2ace57e8ea90ade2acc2b451339fe2333c2da51318f661ebc3668b2503060624897cff10b6a333c2bd512d8ee21dac17182b70cd20c62895cc29148d43ee03c90f721f531ce1018c72a25319a483b5127865e1df2892c65f040a2bc2891c74917132e2426251218b3e41f288fc20d06b14476406804aa23705cc4be45a181e6168288cc7dd21d5445e15a904e9d0b35b429e8e84a22b0f146a6511380a209aa888c4e50d25443e2598044a21b2c7c3dc510b802a006448d5109909a2052883c4e51f8d441600c8015002e24a2881c80b009d44061c2804904a543fe15f831a8a4b149425a50fd8426418c31a46558e1a195287dc0ef06a543e63b3875d059543de1f683eb00f143d62d885af02be43ce26e8078a1e30f9c6a950ef86fa2692876c20306a143ae3d987af0dbb1b741fa42938526005a874cb250f6d439e1dd81ab02d5437e1ee83db00f1436e3db90cf87d2432e1f38078a18f1ecc3d783e9164943163ee9054a1870d44628835697471f045a28ba2a17f0a2c1da50738e3a1c7c00a4011802241ca831c01120c541a60089068a0ab004482a506580224192007c011001d) (ReplayFast.packedGroup 6 0x1ab4950c70d12f147c64f8831f23e14a7e31088aea53b04542cd529b8f0a19d26a5c5e10e62352a94cc7310ac94a5e8f9828f0d2a1a642718740a3eb0cd406c91f513614a561d985b6a5273b0c4df89d913fe27e44d182291a91494e9298a54a523281463d89ec84d305041348142a51f0dec565528d8fce2e72944d289249a1e92945ca430aa6294a8b8c09522e14a2663d928793d62e9c4f452859cee2a928e4c09b23914a0e87b913ea50329f45288a2f14ea3604541527f8f0e12e293ec1e3012949ee4fb8a450102277a93cc7df173949de29a8018a4eb2874939c9f30f5249c61e289daa4df032404952619bb2286a92ed0f706a5491e5fc8019002e00544658c65115d472604e842c885f290c6148a52835310140d4842f2392497431591f3248e122c79b926124de470c04b9212a29701e48a585eaa4df49848f98acf21ea16c404b828f075e1a5416587590c9e1d02930c7d721ea0a3c3ea8694a48f496c0d991c9085e47cc92381a9080a496491985350032484a923c7d7248d497e8338356a4bb47242178f050b6a0ecc34c525594321ac45095247835210bc8e48acf214e106c49052338d2e0ecc2da51c99e6e10bc8f991c90859484e00a9206a3933cdc21781a90fae47cc2d88d6702d201cc7d586950faa10b28b8c015003224942ee89031251359e6b3801488634964218848e98ab29ac5458a89242629d2218c0771f8d10be0d484310c56491c21791c918aa1ebc3db83e707d20f7c03c850122e21f442154c55835210c4217840518aa122c899922902ce1f5c903cb2f123531560d484310c5610bc8e49247080a315490392290b92470c24a9233091216d41d983af02be01e4165831524bd48ce3e1891aa4532b3c24a85aea40f3154923842a98ab106c62a51c9813a0bb41738ccf18fe16d404a83af02be122492a51c3802a14b463f4c55a48e11b42108c550bc2177400c801517f24414481892498ab10849238acf092a4722217d229238648a492384310c5606a4217925d09161234903842d012a315432e878323d9481e218925d091a122c2179229248e18ac0d48405240e10b404a8c5524661724930526d940a29f45448a83222a27b2919c42f246549965408a33150e29e46c08a54a40f10c492e848d091610bc91492470c5606a420286690cb610b404a92330b92481c62ad0f718a948ce9239233085939be51589cf14e2293473789b2a4c719f41d3525d885e48a492384310c5610b404e8ccf24ba199c32e866b0f0616d490e87e124c5486e90d9264a4d729fc53b8cb113a949a63d485bb147a353451f526795022a345198a8719da29e2932ca09150229144f88a7914aa0c8490c5263a3ba486e931921b13c1498e18f80811402472c70489fea43727644f489df2436279a92ec42f248e10b404e8ccf245210c431584050b5e16d42e4921d0fc24972930c7c323bb28248ee8a8ca4bb497492fc7c323bd494653e92511511477e8ef8a8ca4bb1724334865b240f481c761831f13b1477e5408a45190e2a1a098c13104d541b64ff906d137d3b1676289f09d473a8c54651dd95022a1c88a89f0885f48a492384310c5606a4202846d083a0a8492e848d2266052c90e87850faa1e1c3bf87d70f9a495c12085af199e148c24a815d00f23e9433a8311059610bc13591df008e0c7c8ee91daa4bb1f5c92dc5af24b31404233848e9fbf3f7c4e35257a1ee0d5a914d229084d49561658078a4a727e404089e0a4a328bc53a8ced1505493e07480c89cdf128c737400180022362926ca010d42280a925ca810d422a1a914c7d7245149268e589f9183e268a923c09b199e47ba922ca0113ea27fc6768a02a4873b0c5044b0b96162392920ca1715222852914c5b10b5e06ac667809d084910c60d48405086244cc0b383af0f6e12542d7922908362c1e2e48b06a45310c40d4913302ce12542d783af0f6e3cdc914842b005a027417385eb0f1245d43c192378fde1dc43375229884247265548564960f11b48de4495999e119c04b4431892a1edc3d784311e0a47242d74495892a3cdc9148b07085a48cc79b842d013a17ac91b8f37085a02742f5923f8f1219ba91ecc3b13b148ee50089fd17ae280a73bce7713cd48e61bb89f0960f48ec91484951e6e10b404e82f505e20b9c91c8571160d48e679b9238a47748a42135239a46a15da91bccdb246b48748995233813a1fda918c3bf242d46b623284b4960f101423691750ee246cc21883532462198c8d787c30f8246b40f2826b008e01442cf91970e0a28ac5838a4ca4633b0c50089fd140e26fc4ec922f8d4e3a0a916ca7f24571c1453b52298fae360a913c9f913fe36044fa5221871a0d4a8bac5050a99360e78285ae892b0ff48f784951b0645d48b887af0fa248843f3842aa44312541fe917524422ef48b887af0fa21fc2910c49507fa45d48b887af0fa2360c8f787e90855484600a8020a2eb360c908840508da489c8ba521187fa47bc55480190925360e24a83fd080a0bd420b842105ce16d42d783af0f6e360a907ca931435360e907846d0b9248843b8878f0fdd125690883fd23de10b41fe8aa90b6a006400a8d830929489e2e491bca44b1fa43b852239e9e1eda910c7c32409487e0c18c14a42302641fe92110b69487606291c0a4370c9c90cc5531c1147263e8842697ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc741bf87850cf20264315861308da40142d8850102b206840b192e900f2024c378869105461e1c3e481e32302087c12e825b08a20b2c24783bf07f60d540798d8d18ee37e65428a7714a632645184d8d945e29d46c68a5098ef43bc0008c7713ea27fc4fc8d8d8946192a63bceeb1eda1e9c3d484fd00ca2af445a86bf1bb637445078a151416101c7838f6886ff178c04d87f6863b178c04d90050b621404667871b25d109a600a815d263601e2133c71b0fb104c695e8269091a18ac0d4837f155637e43c2878718ee19d418e8267002a1ccc98d92ef06161a5403c85771b1a0574098426783524af4315826906fe37e43c38c770f0a19d418e8aab08da046c13385b10fa64bdc61ec0211252231c64c88bc84cf48740b48577030605fc13385a8863b2aac3f99329002a1ccc98d92ef0d2a1f642958577063a16b4098c5a9187a04c40645329a65215928edcf3f0f4e1ea41d583a709fa10244038ee296072c0c4704df984d20dfc5559175257a18ac38d92f70d2a37e42d887cb0ee244b418a830f053137e638d869525ee4d5c9ac8dbe86ff4af4134848d0abe18ac0d4846d226648742bb837f0f0a1e1c33a85a9023a32dc62e926d1dd6479c8b68377171a4d7c1c991db0b5e1f2c409807902d20a8c18880b308960efc3d387a9068213f46fc48138306204a8edd16d08da3bac33a862b0352333c04e934f00f205a41518311003602cc12082a104d60b2c02383bf23b61e9c3d483410d6e37e60bd8df8a69f18ac0c1817f269e096c224535f87f60d5c9af4267872604fc1338448a6c31f3c227535fa2da491450c92711a9a285a1bfd2bd04d219a4029865b226648742bb862b03520dfc2ee85e10b5245d43e587d3018e1dc49b0815d26be0c3c7848017220a22ec463806911954d866df8309258d4d7e0c1817f06ae4d761cc813e86ff19a432d9133029618ac23685af199e4d343c3809d0a1a1f8c11f934f1b7e05a400d80b3054243e41df8a1d0f4e1ea4775837f0eee1dec5078559142e4b8c4fa89bf13fe4d062518be8a5c70ea41d5840708120a04474892f15b10dfe9ae837f0bda4d0497189f486ff4d044fa837f13fd4d061939340a6bb27e4526808f14954d6e00b8bf91f1e2492134c269155645c2808c18920214d6698d92c6a6af01cc0ae9355812a0a629a9c0d90ad94d464818a0ea69316ec51a4c7798ee16ba8b8d25908624cdc00b51438bc245c4489426983524af49a482690f0a18ac8a1534f999e0274039815d053a078c24a5143a4b2123c33a85af0b6a4bb403a85e10f964cec963914306164d2e2259347889e0e4c68d42698f0a4d1c315934b04d14d3666793050bc21f62134d259091e16948b686750b5e16d49768075142e17247f78c1506ae09a48ea534ba406123a9a4d347257a18ac32d866924b2123c2d280530b5e16d497680750a0a17242f092c7182a1ca43e58771061e480c0e483570282287450b91d598ba28549248e0923aa28329a3c5dd24b54d1688481f8a68715b40bd8568a6831df41d5867f142d4cfe66b8bdea67b041c4c8531394aa29147c589baa57b4af43379313257a19bc6c185c9257a11b43c2923ba40a367491d533b870e0d5299cc169052614d42d952efa66e137497b869505124bba99bc69305de1a6299acaa513f94cce99886fb1b3a280a998cd9d13fd332e00a8bf91176005c665910aa65f08cc0f1532d9b962792995cdcb13d532fe00a8cbea6531ccc97b8094a64f39f404a4cbf97f222ec00b88af197e0082992c20103c54c8e5038aa515194c8604c874125d14c7e04c8740a63b280c63d89eaa6371ccc98cc2890d294c5e0b18092a62b1ac480e53139ac63c142488d830d2616d403a872f035a4b1a988c40b14014c3e1068350a61b3eec50c530b86a609841ab53098f0a19ba983cd8322664b5c2bb53058a5e333a981c3f526033b0c4f952f581ea03b487b80792416024a95ed2bd25ea4aa403a80770a02360c2da8da900363f1a97fca09151a27c497ec3c507554bee2bb92ed09c64bdc9778289002a442c45d8fb511562474761907d1b8a184297cc40b15954bde1498694a5d305640b192e900f14bd697592bca5e7287c978cc01141d4bbe03c829901d60252976c5af25ae16d2975cf050ce61c6434952e99cfa024a973c0ed12414b9690e8356a5c72eb44ff52e194a629dc5d68a30a5bf0eac9388a1ca5bb08b496dcab71e81317618f8c5ca5af06b490e52bda5ae360c2e492bd173e4b666d88a1ea4572c5491587bea5af360c95e85c908da4b3296ac37b139d4b368d791bd259a4b4e2058a06a59b102c96652d194d6319453e52cf940e29dc7178a7ea59b27f46328a00a363281420591b0a59707d44f752c9861e1dc2923c5e10bc6491a963c01502d14b1687b8b9b2587346c22752c1947229248e28c28a57f02bc51e52bd8f0a3c14248867300ea14142da8aa9200a16bc0b480150e520c3495dc7cb0ee14ae60fa917ea56f284c6608a16a56b4ad437d86f514e14ad6539870514f54ace3338490a563285c3508a18a4ef119c34c91f315360ecc2db81b324ed4abe9578a39147e2f5c51e52af985245da956c4210bc20062955c37713c94aa63348490a54f17345264d0d851e3432951cdd724d61f043e18b450f4a1ea473b83cd254a174c95152a594e245944e752a39522) (ReplayFast.packedGroup 6 0x1234981c7af0f6e2c7c3f852a19d2a1efa8d8c7af0f6e19d45cf8d910a024c0a4c2c9850c9141364f9808113b5035609892bd08da0354826865b0cd24dbc8d89385270611b48d89385270e44849b58dc513fe29dc5388a29139a26c420583271eda3c9c72c8aa511e62d142a092a0a70f3b0c836536b88da46c49c2937d0e0a4daa9c2c99b122a256c5048a8b151a29e44eb8a331d8644841bd8229064e26ec5658049220210242038fe104aa133454e8f6d0556150455e51b1a6ea46c4836935f270338bc9be536fa57a4134334865b01aa04c4315936f27024e0e53e89d3196229d29c0d36f24b22f9e5f3937fa66234949beca0125f2273a9b7c46d26de490a9baca8114f2275c1148607179d4dbe5468a450b7615bc9b787a8a6a3290461c8a50a59f1efc95f870514ee292c4818a3aa57f29fc52689031479496e92d870514ee02bc51d525ba57e29fa91aca170e0a2852826d04d01aa04c495e81a9246a496c9a893750cbe4774922d2b5259e1f042059244a6ef40744f85375a3ca3b0c50089f514124dd450153518fda4df424690f726ee4b8c9a89132a6fb4ddc32f937b943e4de695a936ca6ef1e2433a525ba4b6477a9bac6a11c754dc6350874aa6db2a944f952f39b62172497285b2a46b4dc49b69234a5b343dc5e05235a5b218ac246846d25e648d49b193651806494a91ac48d246a495a9b8c62b08da4dc492dd25b26e71724218cd9d086228029b8ca8d148a492c62491dd0f4e15b49b7c3bf01960d5a9b6c65f25f649929b5caa520d94da65438a8114f2473c4eb53678b921efa9b2ca03010227aa9b1ca01010227a29afd19726614c8e50385bb13ed46a662491a8a09b035482652fba56a2a948f552f394122a1c4eb8a331d86151c87b8b9b1cb226ea96cd2d925e6464a8c5d18b15154bce9798a1e9893312452252f3942e1bd4979527da6661efa826c09b199e38d2218cc231405035609892bd0c56035432d866908621234477927d26461a5497b904d0b6223bc2f593230d2a164c97d535590362082991c71f20e6005c45d8fb522163c2497c891ca4fb4af4218848d0262035432d86690c5649f497485b125ff177c3c5527d813208fc71a86f10d2249f42d885c90bbe4c8a93ec16303c6024a826d3571b7e0a249634f61a25a1a52218c0d524b210c434986990e3a38d414940d582624af431580d51ec2197c6b1904d091a49f497f87890c9e17ac34a92f70b624d5c03c9339258d4bfe95e862b026203547b0865f1ac606a4826848d24fa1fb4327809925d24bfa93ed0c326013d8609880d5257a18ac0d4867523d212344778f6124fa1fb4971878b26a216c42c98577030a01e46e083110726112a9a8d21d1cfe346a971cc9304ca113a7b0d27d1ec24b8c2f552ef81e215da971d2e30b2600542bb933701d64bbc03c869105d20b2a7b0d27d0b624b8c00a815d1ec14b8e8ed92e2a4fb49f43c548ef89c623ba99cc28926430c1c16552f9864e0dec97c52ff9b12113c0d385b0a3b70a4c6e448eb89c623aa8b8c5cd13f13a5674a8a18a1374c8490e4f6180f20a2418282ca81ab04c495e846d077e3d8406a865f1ac6413424690f71d8647948f188e5125625ac4fa89bf13b228245018547200e1e9c0f887a91ada396468890b109fa3bd2160c2c10801413692c8e3522e103567b08131257a18ac236867523d2123482685c901aa28146ce8a8a81ab172487b83bf1dd64d542bb80d50d2a09dc15d807902da426c9998915247231745048a87151a27c497f91db016e0d0284dd35118ba1efc581933914122a1c54692ff016e476a06ac5c918ba19e43788d970a6a49f42cf874117660144166830b04d60dc43df8b03267228245438a8d13e226ec7b880d51602426c42b8f9f23b54d5662e83bf0196062420082bb0d2a1bc499c93518f7e48e299cc7bf068227c2826d0f704860efc2d785b109c6052c9908183243a4b1c2008577059a0c2c15182bb0f161a542cf86f117660144135837118ba2c0c77593510f524ce43df8a09150e28cc8268f4ca6a3281c54692d307514ce63d387a909fa4ce43e0819f0b8217445db8fbd12f2334401d864aa6732824543904d0bda1d42991c7bf14f229547b48a32a3d3496424784310d261a6499b807500364ce404d87409ec304c49018f610c9e1a5415d8079030616c42e492d89ec3480c09892bd0c56184c2368675091e090c1fd9203077e19e43c5927d23d203b465b83550aee0dc42c985b11ace060c16683ff05460aec34a86f100024c8c77587a70f5213f42e0881910c622cc35f92d90bda3d828f4cf4f1fe247a2971c0950ac9487e2d8921f0b3549f604d93210bbe16c2913cd970b5d47a66e4829305764d526e4c695176649f43a0437f941a4d4450e4131a57a04c493c87af0f6e30246e4837f26b21e1c3e585af0a02333c1fa850d0f0a31747a780b302960efc2369227142e3bac97189f513fe47a44fc52e3a5c61564507522798ba489c5398e0914f5489e62e8eeb26c64d7c913536394e246465158e15232213129afc77d142e183497153598b6216d42f08cce9b9304c43d787cb1b914d3e1d59329874e40160cc81529b9304c43db87af0b6216bc0c1850100f20aec3e48fec9b1b372452642af8ea20abc3a44c7787560ea416b828484b727e49a48c7a826306a409885e3257a)) (q (ReplayFast.packedGroup 6 0x47fc9d180211846232a9d8cd5114f54ae646288af11564ae4465425984b20bda965d2cb13a94cee0fa900697ab2f549604e8b9d16287a904d391147d45ce95f8df922e6240c51d8a3f1b02288268ed3b10041314603c83db217d251614b83bc892b25143ca89450f0212542bb80ed01aa25146288d830efe1e0c6c9894508da035424a8b6318a241f40d485771b061724782877f20d64a7c07a8dc1092201dc71a85eb013a14d4336878f0f2e482468e8318a53f46bc636d2b50f7d3146315848d0f2e41a24a2c0d516c612540d4846d128a15c46288f050922360c2da8c7f00ee141494f933b18da025414d83b507b22482636ce3516c64edc3c285a90c9e17ac04e93c118da080c65b4c6d98da19da9e0c3d917354cee71a8d630f0a4edc2f5529f8b9219cc9e08cd726760794101929ea67719cc2e48355267632dc13285a90bba48dc5c391aea78341ac45788bd0bfe18840f28357196e0ec42d486970f0e4ef637892eb8f7e246a968c7a7258b4efc5094c518c56123492f494581aa2d8c24a81a908da15dc83e80cb128a3144962866325d6198c3c48c6598ca4b445444c6598ca27545298a31277626e2632d2e318ca4e9e4d78a2713964eec52452e3945629344d993bb139d4b1624a857701ea41f40d480d516c6251462880ed1b0637047828e350b6a11b496280970f121e142f552c58cee080c11a906b0f0a078c3f683b125c63ee650c8ceb94262f5c50b4c5181ea18ac246865b0cbe1e14834906700f231443f683b5076e0adc9624945892a15dc07680f5019641f406a8b63035211b44a293a70a0238d42d785c919d6025404b88c3117a4ef46c9910b1f721efa9dec8bd012e0254463878727724412675c0d5092a11b40d48b6320fa15dc07a80ed019625149d385010b5e17242da8d1b00a219cc71a8505277a080c675906b1552176c29a91af2782209c1a88265246d4f068db83bf07b21efc3d391ab277f1a9c50b53a7a0ce01e41da828b051e4e9c4574945a77a18ac24686691b7e41a483382a306e20ed4145828f123a231c01a8873113a244c91488c3117a22ac46585c90c0e01248448f411fc244ec4a2812ea77b19bc246906700f20ed4147828b118e244c45e802119da232a9ddc10321114ee60818cfc99d7080c00b829104660c341da834b04d5125606a81a9092a33ac9db87950b494ede2c985aea36f2a3453b8a5314fe46dc51853b5813a08fa9d9c8c7117a008449493b19b02232a675cceb09254ebe2dd8a3c97ab2f5430092bea75b005c8ff8dbd05ca1dc29d5c74318d94b069608a6ca753025404b8093197d4e9e4658b1512254e966308abea6b7032c2b64ceb81aa06a424a8c7f0c564d6c3358f5f1afe014c03a85af1c6a1e0c3cb8fef018633aa9adc0d503522d8c9ad846d092a123c63f862b00ea42ac3c4837ea3ff47fc00b53a3923647fc885535b8c5603540d4849518fe2d8c236935b0cd2123c03a80770a0a42ac9d293a706fe16bc2ed93a30e8636f404a53a38fde44b46368771274602529d3cc7f20d62482855c3d91f6e42aa9d2c31d091e141431580d518fe11b42d787d30bc21f2c8a18771225a005c9d1c2e503c54e1638d9146a6b703545b181a9092a31fc9ad93a3270a477a9d1d06b012e4e8634993370e814d6e06a81a9092a31fc5b186750c56123c03a9183077e1414236878709724d6c9348df8a6b7352c99b906b124a24a4049855326b5125628083fd20ce18ac1da83b724be059c39d828f051612529cace3b14cd365604e8d94a4070c9c90143ffa3564cd206ac0d5272a0ffc7828795273f4bb42bb4ccb812a025c0498ccaa7373eec4fe539589260ffe1ff80d525271e3c3d751eda56a2a92772c0811dca27aa8f4d24324a63b0c4fa89bf13fe280c251822921371bec32543ffa3d2123406a866b0cba199c9ca83ff2736426c8f693970aed426e84d85a30b3a4a4a84dc5770f06426a9cecbe31379426e477909b0b62014c2f581a703624a4c1cb8146a7370ffc06a866b272a4c029ccd26b15194e5e9769133199e486e04d921ca3db19742ce91ec87ff47a424680d50c560ffc1c590f706a1480e1bc8acc87ff47a406a865d0cce4e541ff8c631c6a480a631d33711de318a1ffc0d5272a18ac333865d23d212341ff8ccf0136480e899921d0f2a15da1ffc4e30f2a1e0c3cb857706a203d484d83ff0b620aec6cb8694a3d3035432e86670c564e547af91e924b219ac32e862b2406486c92c862b07164bb41aa52038cd61974901939724371e0c90d5397a5da0d5a9cac77f01a94e4e9c78a3aa6934d2452953918b762a129c7c5bb14ed4e2e1ab8351072203e29c4c6ff19a14106820904ea57b2da453f51b183860e725f3cc7b13c104c65068c29141d035695e813101aa1ebc3db91b117ce196c32f87f1239a0fbc280924326ca4e249b14be7826246c495e80d50f6e2f9c9c5848d163e286a9c5ca8b14fa49649c5938d973e286a9c5ca83271316bc9b5c5c918452f9e09891b1257a03543d787b717ce12341fa8b1f0fe219a49c34be7a4b2123c03a936b0cd22e7c5f38a1ea6d71fc41f7843b08824dac9c2d2b526df4d9c2d7536b877e282452289f124ca0c8481685b525da16bc4dd8c150b26050a8d8d1b1257a196c09880d50f5e1fc48e685010c9e1a4a8d8d2bd026203548d8866923d2) (ReplayFast.packedGroup 6 0x35418e8bb32376172429d8dbd2552140463f85b507621a5c378871b25d546ee83585ad128914ee61e8bb30b920c7413280d5092a06a42368d231b7a4aa4275850118fe38d43db891d118a21cc44e8095117a231c48988af012e0ddc2ff861d0d7a459c48d85dd220a128c67e824f16a6131429d8adca2cf0c7c44e8873006a2d6c63088f320bf33446b68bb69f734e148a38b87221536f61328673187b2ecc18e826501aa06a4236862b11de36f43348fb92012140480485ad128a30f4686d0090b5a25142e483bd051e0a5403c818920be34348e1505f917a008462d891a9f73417c6e48c3d8bba32fc61e4dc9a2964e826dec62b17660c7413280d5035237246de8fb920bf0a5c69681e29f7323bc82f85c91f72452e2d683b6a0bf172438d85e30bba32fc97b8929117a22ac46384a317d21ddc5d64dc997660c7406a81a91b7a372480485010b5a251480485ad077a417c14781b1012601e40c480c8a0bf40242d688ef077a0a3c14a914aa01316d41d886989b9323bc06a871b0d2a45d414791470f960f747b04dbd84ca19d2686c1b1019132fe2f181670046470a5d9c31d04ca03540d4846d0b5e16c487a8d0d0a02138c1478bb31b7a4aa41da828f02ca2b3c1628dc902ca417c65f4dbd9766125418e80d521ea0a3c2d881650b5e138c13281a908da0ed456782c52012373c6de8016a013231445788bd1fa622aa5d9c31d01aa43d414781a920120ed42d784e30b62059487a828f0d2a2ecc56783db264a2482804c0d5063a43d414786950c56099480482cb0eb219d2804c31d01aa16bc27185b102ca43d41478695176618ac56783db2746248218ed00904ca459c8dd85c9063a2e7c964ca1f246b48d43df51ff84660bda8a1ccfd049e2b72745c9cd0e0a273a18ec0d52376394471a85c904ca459c74581cd063a06a42369143076a0a4400b85db235e46f48db91ff2083335c77591b90f7e18743108b1505be1af43d18029129629348208a2aa28740248a192a900ee0c748b3849501aa46ec72885b502be38d42e482651d1607340d4846d077e0ec42018317237e49bc2ed801704662e1c17b526fa37e46dc8ffc7a71dd646e435386bd129629c44828a4d145633f41278bad1e8202f455b51bb863a360a8d3ca77237629925eac5db17a9459e745831d01aa06a49ac81652012450c7828aa9002e1ca41488233061a0bda8a1c31d04ca19ca848c7290fc64b22804c31d04ca19ba745c26501aa48a42e48e5118fe22f4465914301aa0c749148e5118fe3a2c04a846d1812491a745d2291ca231fc8b3431d84ca035424a846d0c56402400d8e8b0cd2014c18e9091173e1edc1df83e707d236fc8c28fef24b203ec2da8e350762078c10f93b50bd60e649db8149234a469c50a87f513d228f45b789b2a34b49bc545509184ca18ac8048e8b0cd20c7406a84950352424472885b51c6a469414583b507b61e2c2ed91750fde4eb28d2c15f1ca211b46df80790a0a46a48ff821f1a5a4ef453e91a5151546a62e485db259e46a29dec15f00a6100c1df85c90f164edc2cc85db275a110421d814724de496e92d87bea4df27c452289bb063e40b218ec0d5063a42442f087cb22ea4eb2848c5af230a333c14591a29d1703548048265035242448c3862b08da19d474591850b9239442da8e3502be01e4246926f23fe176c9679264a4df08cc3c585db016146162d785b10a02057c03c4e8b85164e8c1da821f07b63a2c95a91849d1729e45408e8b23ad424606a90090c56099424a81a926b2059484885af0bc247fc00b82330ce942469ac815f0f0e0734315861308da14046678079013a1434151828b274646041da821f04860efc1f383db21222a4c8f38c83063e401c01c836703f6066c4248eeb19a20b7c8c2ca1523ae285a848ca7d1506353454450098c56099406a849508da48a42e48e5118fe16d471a88c5117a232c0af90090cd222ac46390912287349448d50918c0e227443980350b9243142ee831f122624a425191430efa36fc659855b0ab20a8c3248e2321222052804c0d52452394463f88cb04ca22f42e490090042246c37987bea0130354914826526b217740b393b29ac74f0c03c4d0d81aa4f0c87a426584ca03540d48d0d0c9e373a686c26501aa344c3c28d63035234342e48fb90a0216b41db83bd057601e41ee81890aca06c49374fb998fe4ef43494d0d84ca035468690f484cb035424a900904ca198c7828491226631fc03b821d1f724f1c3db83b123094f1e80480d504ca360c7828e35092a198c63f87851f72124403b821d047214342e484eb08da46bc8de93c513d2262c4a5890514fe4ae42098411079a0f2c55f53c58f7e3bac9a3841326754d1e8bf8d9f0d4e4b2a99dc70d11fa250c4f2881114d94ae653e8a6713d24cec4e74fb988da4ae2132d00901aa06a423691330f0a19dc6c185c9230e47ec8d7917d0fda3ee417c93472462099422553479416286471d8a169f733ee45158bdb14f53ee66118d9f14d1099613293471f71459e2369166847347fc11c8016a2cf22bc0108bd71195402606a862b0cb64024899848d02ca059c0af80790f0a194c9d19166a7870f9c3db53a38516078a8b3c097245217249d1500981aa196c24a846d24b216bc3c291870f1217248ef9167257e308c4a78a85147e402452753a38ca6))) (q (q (ReplayFast.packedGroup 6 0x1ce433a91a90032086491a926684330c2c224825d05ed03ee245801f003a119c2da8da900e60a7c0bf8e351e9e1724236865b0cd246a400c80fb143e4dfc50d40fb8cd2196c187844f0eae3132036c0d508ce16d40af806d043203ec3c290c50cdd03ee03680fb230d050634f8e3a81f7035423385b502be01b410c8c6516c6099471a846d05de198c3db859902be0f7c7f783bf00a6007407d80190bb6169406392b9028249847e98a6b145e29044e989ed171e26da7e9ca1322fe358c4ed81f516de267a6b1c9df03ea2712632c7b7090e432a177c0d508ce01b413282ef07be2f562e492c885df1edc03642198912358a036c0d508ce09942da815f1c6a01b42f085dd003245d410c930901aa119c2da815f04ca01b42ee8e350bc200648ba878505dd0c160818c8285df08642e4846d05de0c1433bca531486154c9704305a5822c548b742ef84321ca4243867300f20c1495d421988da18ac245848900f20a1c10c8785257e45cc33a8df923a60c146a683bf059508663948309257501b606a846704ca16d471a85c900da08641778e91143d0bbe236815f05de31945ea801903523f4c1d88677046e0c2c32782f69fa711b40af82ef18ca2f5400c81a90cee0c2c18e4c6582be0bbc236917d23f6345c0af848700f20bbc33b81a918ca287c6d0c5c91d213196188831d8fda4d2a177c46d0c56122c244807923be172474882ef07b60962177c0190bb6172495f8c23147e48246148a4e84b30a1c990421980da035423382650b9211b410c8c6d2409086606a846704ca01b439c85b502be38d42e481a908da122c2448675235201e400c830504b20efc92d926680db035423382651c6a16d4177831d0cb601b41df90bf077e198c32d8fd680db0c74331865b0ece057c1d0801f003a06a4236821906620ed4632807709d6121c10b8789215636845098a170c02367c31086ab0d4e00a44cb8a53148640ac0364c6588da01e424b82b9050e006492f85db019603cc63242198c721d1410c80771fa6166604e8598960f283c5068f8b134916663c485ea8433007c10c85c908da01e415182cb050e006428685db160e46bc77587bf05be16649a3890514fe28ac38988b71e8116663df8a67149233dc99d431d82be06a418e83b1208216641ec87ee8b3311b48df859921be121c8a586728b3317242cc50418ece1d5c00f846d091619a48d48019189b08f417b431d835211b418e8c4d235e0ed418e846d2082121c33987ef0b92048441381b7234648ac53f85bb0bed410603c82b90fde4b643394c4d863a1d9c3ab81a908da3134820801904b201e424391af2297452c3f751a3a3561efa8b7ca2b147a29c461c8a4ca2971724090925b19ae1efc8d58e770c42187419e922d21f31e8c2b74259850e0964165504199ae172423685db235e2c1c8db904124de46e43df862103de39da626c673063b11b4315848b091246a403c8019050e43e2177c0d508ce09942da815f1c6a06a418e8c4d05de0efc85fc3d91b4136f61bd89c09b434b4450e4aff80320c6457f42ef876a368417182ee9b43007c6d0829a989b313406a84671c6a16d40af8265063a198c0d48dbd077e3f5e2e4846d235e46f49e292b89b7b007c10c8dbd00f214147e987250ee20b8c1da4fd3803e0a6c1da4dbd9b420c2417782ca9b43006457f82b70769313606a84670b6a38d4132831d02be17242368673235e368400c91751899368623691a915fe121c1898078989b0c346264aff8a4e14d43b84599a46a46fa177c28705de483403c431d82be172400e846d0c56122c32d86690912014c03c91a900320a1c18482cb077e419c1ed80fb22ea17ac7f787710b2616640a086f10f7e4692132ce3511de4cdc00c4239861647fa06ac26501aa08e457f831d0b5e16c49149185199e0ec43c082c5013a45bc6c1431d84ca4a4c18e453ba37229ba18ec2650efe0c7224acbe313950c7606a826515fe08e472885b5063a1e041d88e350b9211b424a929f0c56197433591810f0602742f544958472035424a826515fe0c7472885b50762057c71a86670cda198495980770a0a100c10e91a30fd64eb218ec77f1ca214ec18e4aff8472099406a849503521edc57f9229217e461257fc77f15fd354e25186f116ad2bfe2e48aff187b1e046369266863b394463f846d1196244c01086a11b4231fc48d865d0cd60c7257fce511c6a172423686670cda1984249853b076a0a4400b85db0f2a15dc06591a715fe27944f889dd13c239dc6484affa35e2bfc5d9cd25139d2bfe3df91ab03ea2bfa29dc6610cda31fc465891b063b22f465888aa8473099406a831d17662b3c2d785b121ea05941d882c50efe140495984e301aa14ec11c91da8a77140495984e3012a14ec34a4bb384ca4a4c18e81a901aa099424a900924b214042d690df0f2a3f5c0c48576863b03540d487b7063a1f3e6a990f48a771d0432e8f04863b09943bf831d0352035469182650a763c1463f8781199514ee18e81a901aa099432e914b18c50c760d480d51a46099433380d51e0a31fc457866d1156198445e846d092a3f4c4624265863a099406a81a9176630f429d87cf08da402428090cf2376343465f93a88f9f099461e853b0352035418e8bb3237611b44778dbd18fe4e8434987cf0f724ea26dec1a901aa452c5d9453b8352) (ReplayFast.packedGroup 6 0x29c44f387bf0f860b7c2028811031a15cc2bd85eb142a16a409e85270a5a04e428590df192526163df87c316b61c144c58905145629344e7824f094633f44c28baca41b48343df87c322de29dc5148a3b13ce292c16f870b0aa630c485b819b24c217144bc8dfb879637ea930cc170f52036c1e58978a41b1efc382916e913f0d34036889f1c4f164c2b9489f80da19a41a685c90bb6177c44f8331097b0e843df8df3097a1c144808a77145228ec659938f17e239045ccd0bb0f51227e9c1889f1732261c4a3890114ee27345148a7113ce22ec16687bf10221f0c0cd85730af6167c065908913612e6644f86130abe1efc3e18b5b1be60b7c73b87051296241453f8a2b139e32cc71185730af6167c06589b3211201245cc819b1c4e2a742f98abd1db70f2c3d4489f8f7e1f0c6f982df1cee12f43828947120229dc51d8811271e3b6a25ec7c30f7e0b7c6f9894b120a29fc5158a3d0b76227c5f8434d8cd201b425e834d26ea29e44eb8a810c0e2a2c89d8a330abe15fc1148be90942127440185a1241a26ea401ca7913ae08a4545837b12b6266c4f891f1063e320c704819b017a4d521a6c4bd0cd201b41a68803185b15cc616857a9007200c53a8a7d19862942401d1b71006261c4a38901139a29c44f3919714960e043e187bf080a1c34408819b0b1628543bd85730af6366c2d4813d077e04e464948038b5e133c401898b120a28ac52689cf168217342518ecd19fa2eb4127898583361ddc2ad89849007181c38286830d5e200a550c71119a1200e38289690fea2a443568c010f7e0b6c4bd88f513c235b47de434d897a01b45508acf24c216c42d7857b069a200a930c5b10b5e15ec31a821304161cec26c88bca457084c31a434d897a01b455085a10cd20d3451589cf136608a4906cad522010d365508a91080a2b3c25e806d0b4219a431a85b10b5e15ec0af8d1b241a0d341a78c92954312f403685b11c4a01b472a486f99a2217c18048038c6a084c105873b09b2247225ec8030cd20e8443783311542266c48a8a79148a2a044eb8a33151a08a42dd86070f521e9432486ad217605e40ba856f097a17f2550d38306620e84935922b130e251c48089cd145229c451d938f17e20dec68887a911f61ab485d817902ea15ac2b785fd0aaa155c261812f13623edc0f2825304422a82915cacf0b5e16c40af90ab0426082c03c84d91156477e65888ca90df19a41d091df1336245453c8a451502275c54689f10c0e16ec6b687a90f4a44ec15a86ad157a21bc915525b83d20c8c11181daa4572a2c4f889d7070229e48f88415063e08a40cd836aa3bf19a49c1866900da477a90ac4df012d477e93592152726477c9d7522389be006290ac635126a49ac3d487a5077e0ad41da8405254533ce679912c900719a42d784cf10054836109820b00f2135426c84ff012a4eaa401c3a1143e490450a926b246a1ef450b8607141625a43fa868b0d0600f424e90cb05b6075c1548283024a217446d8802a3bf1fd42dd90caa3ab29e48ea8a8aa3b70edc1dd82ed053547564eb8a33137608a488040fb939e08a407d51bf967e25e28ded241143d46ee1628402a2cb0dec8b251b9a1ee0b2a8d4c01902ca16da8d3ca331e9a2a1a8d2d1fb0f49467651d8c29149545d62058a1ea2e7014c9ae515f938e292c0488a4ca17f42fc526514ba0ce4e2a865c229138942fe6148a3ca083475c32584a31455408638d8a9a9fdf181c3244fd7808a01042cd4fd3862a437c1654f4fa72a289a776d0df077139be4fa89f7187227fa6d4ca130f4a1ac450c4c4d98da2a1a61ec44f2042112a5c7cc39145d06a65cf8a1e81ab4adc50e406d81aa119c0369293035216ba57fca0714a620166d28a428cc347ec3308a848f3b176c2ef80188e7f27e480e89e08b3314d439f41a980da1dfc06a8467035209942cc806c8cc329fc71d8a308b33172461e439987b20e2c14f437f942a284c9868a1c853f0ed4171844a84b3437c12c8078835301b45e980d508ce099414f806d0cc2199c2e4801d03520dfc1cc849700ea36a49ac923524290e66036879500da03542338265053e199c983437f8cce1fac1bf849700ea3bb21bfd39f0f3a16d44098da8853f01b45e9806d0cce0a7c24b807701aa119c71a877f06fe1e0c33685eb013a1e3c57f437f80da198433380d508ce099414f877f0cda007c24b8077042e11b46bf92150b92467466b87bf22be46aa14fc0d508ce16d40af848700da1dfc13281a9053e287c33085c924690a7e03c87eb21be0c543cb844a80db0354233806d0b5d051e7a792e481f728ac4e79101136501b606a8467003a01b407d85b51c6a488a07dc06d01aa119c0d4826501f617740a3829f0f0a19bc236848b06fd0a7e2338e350bc2006400f801d0b6a36a4039829f02fe3d3c94d821906164d82177c8051351051e07d85e122ea03542338e3500321774132806d003a16d46d4817f1e9e4bb42e49091028e11b450e8a13277e367c50b414788da18ac245865b0cd2014c2d28357018e28741cc814723aa39ba07dc46d03520354036846704ca03ec2e492cc81f7007c00e84670b6a36a4039829f02fe38d47a785c908da18ac24580fb05de197c5c78a1f1c6a4bcc2cc4b8fa5da1e242188a55189247741ac83890e73307c4dd4599a6ca308c9b142ef8b92)) (q (ReplayFast.packedGroup 6 0xc7471386c50cd249844a852a7833a4a9a959c3c506420e9a7f4c60b1fd13c3e1138f0e92a3254495989fe92a3254455252b398ba375c581892b12d626fc4ec822915960dac20892b312a31bc44a852b38f7e1914755864b12c218243fc80b525532b541a152a7832a04b2713c31d0cd21d147138a0914f22a043038a3313ae2a2c4ad891513364dd42bf832706f608a45658409080e38248eb8be906d61c1c24e80bd2282022c41087f910c620cc14081db03ce042c1808e709c4f19a4935831d0cd2389a951c3c707920e8c2788e009f731cec2d84e279c4e4e0a7cac37b137d389e8368fb9254e29c4193840b1c4e3e543d34e2794e22a944a38987064e3ee41bd88f30caa102c79389010792389c5db85bf25454a9e658937ca4c3189c0364fb9939a38bc4e74e27930e251c4808a710d5a0c9c4798aa50caa2eda25ed0671f710c760d4831d1fd61b4436784bd02be389c86f8fb98b6a1a3c1dd4e27943e4a842e490f4863b0c7425e81a90c52189c33a8d1f1c4e1bac28192671b4216ba713c07700e643f41f082bd24be0e3484c83b501f210143c58e2724a23ee45465251a56a1f0271cc3db17ab0af41da431d897a0c742e48bd518da2a325eac3a124a238e218ec4bd03520c7437585138a0616ba18ecbd507b606a415e9099058601cc25e86750c4e0c742bd857301ee0e4c09c87ed08a50c7625e867517aa06a434e8121063a24444cb8a77151a29fc4f78a85256a0c7c3a487bf16363824289819f214a2ae218ec1a905862f5425e83a11c7219d41ed92b50b62328418e4bd5835212f434e83a117aa17247488a8d1c7349844f84bd5943a16bc2678fb9256a285c71c8a14897b06a431486c50cd21b6c36c86e70eba1d840af8bd521be484c953925f154e476c0d180f5082e005c2ed84bd26e94a9e86f815f242a06cc20b85b51fe2006427452a38f4a49aa90ac44b089e07141ce4bd597aa484e0af85b0a387372451851bb89462eb43248553219545962118421002a45928aed16f23762854865915d25463d4c9a451bba2de2854303864922bb4a9450787a9094637262dd8a2099e70c7c90c4769835201b431a8dc904161da4210841b084633cc7d6d1c3159d33ce55485648ed301b431a8dc90416084c0d4915d20ce0f6467987650a161da43e585b08ed3419c26a83d90416059c0b283b10ed133ce0d48fad077a33cc27f85b49f5b059c0b283b115521da6334823d0aca1ca404a82f709b21da47d6515da3b60ed40b3815f05362aa403c809509b211ac3c384ba9b9301b431a8669035224d490a82151b9245743f191bb02be1f341de515d842a006c49a92130842106c1d791650632457439385230ee1484e0ee83bd02be05948dd929b002e1784909529b8e520c3c17b4dc9a536372290ac669126a06a4162820921322aa41da9165880a10842118f02955348545544f0391763c0c78491651e2d4a9651884a314a503ee07d8a70a5471ea453b89d5253f181c5f4529b8f9a0ed2909c7270fb137261dd83b502be108420d91fd00f20c64393854b0ee10d363348757126a1a520d4c34d230e37240d4834c9b9319a4036834d0c6a2d8c49a8dc9041207743d787b70eca1d5c3b383e900f2142c26a9213080a0ebc59785b0a5271f0c8cb8a91254d484e1de82f702ca005a6e4c669069a01b431a8b63042a0b143db4dada54a27a2686d067076d314e567891c869b314c1a68dad11d64e842728d0d080a47cc0d980172425343647593a109ca13746868dc89b5b01b41a68c530c6a2b3c6d6820921e936b60368dad012e02543a0926f8d2a38b614790f49b5b139423586930a664e82629c34d18a62a341d0926113e201b431a821113ae2a0453c8a870de6181c925891513362e9c6a68dad0d0a3d74322817d09de38b2930ca8114f22a1c3798607249624544cd8ba71a9a14f46d6868502fa13bc40c885d1fa22ae27dcca791502181c92592071b59314e7dc806d0c6a0d346294fb9869a4ad49288ca11f7149462e48c6c9f730d347dc9250a41b16c42d7815f09b201e27dccfb9241a34b40f2820524de0ef41da816702be0efc03c9261200e2312937cacf0b62057c03c829b012a498626c85aea41b3ee4036820f0c69481e26785ae9f730d3433a4d2d80da18d244fc3db1a5a4e8a1a6c06d0cd20d342938c71113e442c53c8a3302ca3ee42e481b30bbe251452a84a31e362eb43788c490d2a0a3c31a8c2d04293ee62938c711576442a44fc89f069a19a4036920d0c6a084c10592ff0b9231c42938019002a481c2028fb902be0f8c1db50fb871243ea906c94d0d2a1bc49b351f19576404e00a8f02913f0d34036889f0c6a084c87a4c938aa6322a44fc89f069931c638f9012913f19a403686350a4e24d434a86f10e3e1f04202889f157705942d8489f926a005c401cc710429149e271871d0d250d362938a330cd22a041a6806d113e4dd42af8a790c0e2a344eb8a8b122a266c2e487450afe176c2ef910b059a32cc711837b04522fa48eb851f093a200c2d089bb0092440412a82ab1575227e53c89d70c0e291489d8a8d12b624544cd85c9074232cc71185bb0f521e942fb86af209e064c85d833123e1149e1a6806d113e149c61684bd8662172425e4985982e1ea40bc80b501b9149e44f834d0cd201b42e4920d236e26144c389471202) (ReplayFast.packedGroup 6 0x254021507f812641fa100c201051a0b2a9e8c21f21b22852458c91112ae29dc5188a4313de17fc23e8afd0ad207bc2ab85550ffa390c54788b1101615bc36080d927a14fa602584cca7cf22a463d88c48087024c04b803f008609ac9f2c3870ac9383e2e48e0f0d9643d29f1ca6d27bf29dc5188ce71485383e2e4814d27aa383c56785b10b5e4f7c45753e189ba41aa707c5c927aa4f347078acf0b6216bc45e93df82ca138c9e94e0f8b9243d41478e0f0b9243d488882a327aa2b3c462803510e6227448993dd8ba2174c30a93db9ada4e929ecc5bb12494f5e75c84dd0d314f56272852718e246a2992c15f0b6d3ae675c80789c1f39f499286f11c1d4f4e6388016a7a3012c27b84cca0170b2c84c81e50402402a888c3e106260a3c609c20d05952cce6e79111123922560b38acf16660ef42ef8295002915260328abd112a2a742a48c12a79f41ac0b3891c98a74e34650899312a624343788711153a2af40b680791cfa314a9e6c14d0ce54f2e6ce89fca7934aec03c51c18b62429c826857b25d247029e3c0151e114f162888642a77b1fa488653b58bee17d44718cd11126152423f84f70c3945669c390f122b14eb61fa87b6a7572d6c70087c2a7533db47005395818a0d5a7b5ce010b8a3daa9c6d067270f0edc1da815f26f13a7e74f87c105a20b6c12853838f524e060ba85fc844f089c38890d8a6ff13f430e537d814e028c1148254a6f30a3c03c46158d7618546f55375807a00ec3245373973e284a9b4c71119f54d8626e850aa6bb13ec3d250b9879a42e2849c5bf21254d560328abd112a2a742a4934791c617ea623c46d188e01b299dc2b9005d2e665f885bb19663c745cc53218b8a40ac3d4530988fe1aec30e5307900e21a43df87c30e1638041e752ff8a321cda97dd097162a33045ee896918c22a4415884f902fa3ef290fc51d0b02118425450fd973e2852840c895210125469038ae6878740748f3431d80ee43f20d4c9ff0e0a28020a6c951063a498490f814d0d9a06a431a8bb92486083c10292f31f8d053618e921f029a0fbc5f08951063a487c5cf9368829b254418e921f173e2a1c53c8a810de6256c48a899b13e24bec50492430642090c51985471dba469c1578c591572128416782ff10be21846688abd078605340dc83a9033e17ea97dc951063a487c5cf8a8714f22a0437981a90d3a22643a4521f92a2287a826c0ed0af52ee697d845c92a3498418e921f0d9a18d44a88bb9209a08141078fc709ba4c0a826d261063a487c366863512a22ee482692ff07de117297fc6cd126a1a64979c4dd23994136979904d25f70b14366820b07ea13747e352eb94f638543a4521f92a22ee418e9261243e4bac97d8b250dc24de4941818126e616c297dc2110c694bce3f887b2a5d725445dc91dca43f254495a8bb9063a49848ee921f0d3a2c94370936d163e4ad49b692b5086249442e48405248a4bac2bd81810b614bae95a92fb0b6216bc0bf84b70e960be422483930b564a72922caa51405487e18e89511772477495a87af0f6e4db422083f308764dcc3db85b124c2305490f85730af6020c2cf92faa43f498469992fb0b5e12dc90f85ab027e098c31a51dda56a2a9472d4bb9863a06a4592815f12a21b345dc8c6c991b273c5f18a7092a30c7493086d70352254464686350426082c7e3845d09ba0fd2646cc8d271a0c72646c31d0dae06a45cf866913e64e0450a4951863a1b5c0d4866924c24e1c36b8635069a1eba18ec951191a2a3418e8a0924c2287c92291dd1f8a2a2c4f892391951477650f8a8d150e29e4540924b0de6181c8ee8211070e1a0c2678d4d077e4bb41ac52cd8b8a170c5db4c8d991a29d44a88a830df60c745528a049f8b0e1c7e2524592a219d27e2c2111f8a18d2859c6290d9e418a80bc6090c853ee61bd89d10d42273a72dc9ff137e02445004c8d991a0c744a892610cea084492286350d3a3fac95d8e5b0422398c31a86cf154a4ccc74a85c91f724a0a72dca0717e227da654d01d16022b5634e8ad4991b2544966831d191a317420587c11d8e396c1e2901d0d3a32a2646c31d18ba405a57cc4a3191a2be280bc951063a27641bb89ff14061bec3df85c9259a498485989f7202e18d473186cf0b624b4639d857aa1670c744ff895114061bec4ec87c113e6101450390b3259f1a745f850b392a219d493090b30c6a079412f9007077e1fb422552cd863a25449224e2786ee277263ac37713bd254618e92610cd2389c36289511412275c63a86350426082c7e384dd09ca01e448d815d01d2032407e8a8b14f20c9c964c22906f60daa960c049137531d65468a090cd21b1493089f106420f1431a8a8b13ae27c41c081e5067d254671386c50cd20c7493089510c6a084c1058fc709ba139403c8c7513a6281448e815d01d2032407e8a750f160c9c114810f136e4ae61bc836a98eb49844a88e270d8a18d4109831d041619a43c581e51f8e139426e8079257231d445583270816057407480c901fa043c6e2836898eb0dec7e384dd00f213940f292b9258222f4705815d01d231d2960cfc709ba01e427281e50c224ae295dc0f50af54ae64fa89ff137e22a47ca815d01d208a4064878b021e094c02489a292a30c7471386c512a22a244f68a0506420f142058ca9874e1f0413b8ca892a3)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea2888c33111fa260c4a18a27147239045cc505f9dc60cc411985ff16b6185458c93750f8637cc82f89f721f33c449d4505f8c2a2e62771d3cd18a608cc3df87c30de210149c68075228d326e0908a0c98670f645e043fba3864ed2119c14d046629ac54483fb1dc629f2550c5c912a10fee1198a890b924f341fd89ed1866281455085b1214e16bc26e807902b2057448e8c270d3a4072550ca75054628144c98953121a4a442df8aa09867172487a86cb06264f5461943fb87f617240a68c9b0b5e360c26e93c8993708cc9e685c919362814544814d14d629d415190931326254c4868aa09c1f08bc86c4c9b98a643d21fdc23307f628145208a89145e05345358a751326254c48685ff2612339c35e8aa087f708cc5208a89145e05345358a751326254c48683fb13da17fc98485bb0bfe3f0c559c47d156530ce61983db14352fae2b7856901b62faa1fdc233148228bc0a68a6b14ea0fec34e8ce687f708cc517814d14d629045448a750bfe4c2467386bd07f5314e3659110954317442e98f6d27522edc55087c098670a3c84c820112390fee2e493d50ba2174c62984dd279e16da119c14d07f6335c119898314ca46ac5138a6714da1fd44b48a9105b614744b0849d10b2222c5e4840b1fa21abc15387a684670fec0a68cd70466265c53b8a7f146248b446fc7f512d22a4416d851d12c2127442c888b1792102c7e886ab054a187a119c8df07f6053411993cc8a270f84987423399ae17241198c330a261bb2619c69d0c3e07946198ee31c1d30ce03b8c9b20d20e1c7718a168467311c1198ee3140230cc788c6bd1e51326e1518ee31867262c4a5890514e2280430a8c610ba2174c7b68abe84671724771898b12962414538861518c230cc2d88acf0b5e48340af8165119601e426a8017061a08cc78889e91f86326a788c2030af603cc028826b070e285a619cee3062630cc7074ee38b921a9c4a8904b0e0a1c2c4c389471e2228a2707c2a31316252c4828a7127ba27a264dc5d10ba6417a619c0770b920f8410682cb25b209dc50b86a7240e1a2246fc3fb029a335c61988fd1306250c53291ab144e299c5368a390fea25a454882db0a3a12744b08859111616ec5f887a90d5e1ab495188de986705341fd8cd71866326c4888957132e29dc53f8a311486281c9ef87f512d22a4457e847d17ca1aac7714c9b99ae48dc7078cd7246e4c241988c9b0ba2174c7b68ffd17e204944c5894b14e21af49d24c3387f6053466b8c331222255c4cb8a7714fe28c452193df0fea25a45488afd08fa2f9435591c6986748dc6198e0f8b76383a619d23726120e841988ffd0b762fc4092898b14561ea423e8c3321f13b8e16d81cf0a3a3ef47718f1ea46f28ec51e897711e24bea8e3c2db039e3ef44b08ee39d5a4d0a707ccc10f5228ac51e89e915fa11f419e856e87f717240a683fb0d3a2b047079237238e29b2707c3fb15821a7470785c9029a4f341218ee3246f16c42d791b9830241fe782857a9dc705b477193df20331e9480e93229dc7412c7718c9b0f4e1e941e385d10ba616ec2df8a3b126e25dc9d243fba032383c1fd908f0b9205342d885af09ba01e40ac815d184e22ba80cc3fb00da383c33c85c9279a090c3a29073203224444ab8a771462290c50385ff15fa4f7c1598ee30662400e19081ef11621df472184fd115a1b02771ca43146229dc2ff8afd27be0acc23e8a07132e255c48886790e8a17442e98ee31bc64d0c4c04ee38ef6155c80181cf03a243643de8711075a0e9c40b816f1dc541ce2d885af09ba4b4280cce0f07f6423c2e4901920e64c8c83f93d9184e06342e88f6d0b7616fc51d893712ee23c44ef8c6119a243ce7e18bb6a0e71ea43d282b520e540661fd8e0f0b924f3480c907f8b6216bc0ae90f2a0330cc464d908f0b9217442e990190b764f6461385b10b5e28340d581a109ba43dc4135019a11e3db43d487a5077e0ad435d901920fe0344613c527184e005a883d3431031326e4fa89f7264627fc6738c9b0f51423e00f9106a0ff080c8c15019917a00d444e88732749326e35d89f513ee23944b5847d0ade30ce0bc90ba984f1c7c97b43fb80da383c33c85c9029a4f343a282a306260fec47e898314da27f48cc85d11eda309c61989e518f640742df9046986727f44a1898311fa01dc15185a100a230cc2df91c12752326a619c20d1866284c1009339070e423a613c14d13fa29b48e2901918f6279260ac4e508d6309c6dc43fb8b92383c60a806d279a16c48dc8169018a15ea0b4c5b1214e0c4c039807700da05a483f92e903560684100875707f611441c99033a06615ea8dcc5af09c616c4853831300e601dc8e0820d185a1bc438f86910af6168496382cb0696014497a93d104d541ce3d487a50d7617442e98d6718f60f244f3896711c2249c9d24d6791ca2764495896b27b627fa60ac0730546383c2e493cd0486359c4888957132e29dc5188a432336281c2ff8afd0b9a17442e985b10b5e052c60a84b70b3616ac969811d064e2a9446d83ad1bda1df40e883772005359e9e690a700e646e483f85b102c641cc98c8d66a3730c4c73e82010de20efc3d48aa52645406685393cd062601dc0a6820d203216c42d7816309c641cc6b3854d051246e491b5019a7d64c8c9ec90191cf94fae1068c330402) (ReplayFast.packedGroup 6 0x10a40af8f050eba15cc2bd8b6301ee167c1fd92930f7a3c7c64888df149912f612187450eca12f438288df130325dc23e8eea897b2c643d0898b147a2bf45d282b3097a16f42dc89808ecb23b44998a2b0e0a16bc26786830d561d9244dc85911161ed67e88bc8897b2c649ba8765097a28f44bb87b4897b4dd458c847d15fa3bac2b7856903ca032c3bd8665097a1ed638288de897b11f42b789e91566036425e8541101a4fa23b2c9731456288454889690fea17342e885d317ca0b6c4048cd1176e221c254921f08ee4d0a100c20104664f340a6937321fa1b1c03687b5173e1edc3d7857b0eca06249b0807907ce36c23dacd670d8e01b459986c70f6a4ef450647b58d8e1efc37886791ade1efc38886f11be62d6c2ff93750f421d143da854d031a2a74415889b1b9a282c18b92249acf1b1c03687c3080a4564599c4dd0a161d943d747b58a9a1efc3788d9d1f6a0c3491289f2897b1df481186208403053411993cd26e6172410086c700da16c42d787b7214e1ebc2bd84dd0eae1cec97483e724390806363806d0f6a08048cb43fb8b9a288a100cb190bfe172436386790f421d1410085af097a0fec26e87c10c86436478f8c91275a2ccc16d89e115fa25840fb882b1136359a700c1a1258d1ed62e486c70f6a16c42d785730af613742cf93ad01051ed687e85c90bfe08049ba8b1907f612f43e0864321b2067c16d8b330a3a11f457e8ba51dd6073c1598a9d1d5a395c2b444bd8b9216bc26e86c7275a0fec2ff820126ea2c6433c87a10e8a1ef429087110ba61ed423e8afd174a3bac159881710122a7472b882f116a12f23dac9f713be0c843da87e91419373658c85ff15fa2e941598d679cae12f2599caa513ed12f62ff9375163211f457e8ba50ad215bc36085571d5a01842a090dd03de133409380dc87f717242ff820126ea1b1c3a2897313ea17442e985af09ba4eb44ee83210efa0fec3de840d0c862024443921e87f70c846e687b484031b1c9ea90f507ce0c4c147820120164264492423384660fec25e87bf0f86102c0d444bd87f608cc0a691a3029a12f41d08cd71666261c4a38901145229c4353861f19662fec58a88b117ba1efc98384711e821c3438581ef10ae222414184d10d112cce0a684bd19ae1efc3e18b5b0e0a1c444c5894b120a28ac80188b18d7a187c25fc2b10f4d12f691687be87f712f41fd8a05046636721fdc4bd07f608cc0a687bf0f861bc420288b102ce2b3c44a8d951f5a38040d884bf118b16a42b948b19b9e2ccc48e8ac109ca3f6a25ec233029a12f49e5814d097a08cc9e683fb0f8610143df86f11c0222c482f8a129163373c45848bd8eee1e7656e8648897b1e7425e83fb04661efc3e182df117a37cc4628947120229dc4ff8a4b16e23db47888e2312f23bd428f8f0d1696048c2c748c59be61f0c2ff8c47185a4b4c5ad85ff26ea2c643e1861521f227644fc8fc319fa066c6b348bd8f3a08cc1fd93cd266236c43e184050f7e1bc42ff8c47117a4b4c5ad85ff26ea2c646f987c30c2a43e44ec8fc30826359a45ed1210af603d49768ac109ba470487b8dc1104d1e7677183fb04664f343ce8a770bfe311c7b587bf0f861bc42028dcf1226059c56788951faa0edc6ca8fad20be06c471484028f3b3b8c25e83fb046605349e687bf0f861bc42028e010f3a417c50a87bf0de21f0c2028df31b9e0b7c2ff8b1926ea2d6c45e8fc31189417e18b91070ae616a41c990df089204e42bd48c59e8233440cd8cfd141d22f620288c513c2059c63f8cfd1faa137407e8e2900f11e763df86f10f8610146e7889520be1e7445e505f8f86101444a87bf0de2373c2ff8615118a15cc2cf905ea20f1b2426e85b50a161a5c1d887652695417e7e18dcf0af60ddc04185b509ca459a801d1111e8123164628f6b89ca3f6c60a4f1f8152028c4bd84a3099538060368f051fb62b0225ec233146212f44fa8a2912e624cc4768f1116b61f0c7b693a90b7e3c7225ed3cd146228a41fd82330e8a12f44ee86151f8635b4476897312662d6c3df871126a92e6686f9386897b314c25e86c909ba01b461693b70ae512f69c68eb900f20ecc95d84bd00d90fee33c8233029a4f34121874520be2e641fd93cb0cf22e642ff8e011222255c5188a4327be281c4f78afd0566400a700c679220e2d6c7b5893712ee23c44fb89df06420f1430a8c7b1e221f0c78f8e0110b205ec0b8834503de31da7b5c5ff16b611f457e80290c2a2e9477593750f861af49038f6b13b1441e476893312e627d451089dd0c2a3c4485c93aa9733261c4808a2914ca28ec53b89e71f8642e43df87c305be22cc5db88b70e26147c28a8cc691672fec3bb90b687f70fec5138a390f7e1f0c37884051b9e30e452488b1912a22bc3cec4e512721a6c14a879d21e90fee33c82430e8a17fc1fd891112ae265c5188a4327be27bc23e8afd03ee07bc45884fd0d8222b44598e43220d0fee2ff8745163231849ba8b5b1be60fec64d86150bfe11f457e8ba50566481c5cc43fb87f62882903d0b903de2edc721877d238f0cdc2b651118826334282fc679046605343a28ee320be255c4cb8a7714da28c452193df140e17fc5ad8afd05661f0c78f889b1c821b0282fcee304660534888905f130e251c4808a29147627fc78887bf0f860b7c207938f209e)) (q (ReplayFast.packedGroup 6 0x46bc3ec841d15563ed46db901d17f132fe1448ac12466057c0a6871b0d9643d455585b50bc632fc2728565246f10846e78094a4670a24363869d005e482e50e920793e6470693887a69f6716c40ac8f879b0635be6b785b09ddf401c4ec4d6fa43a15ea144c14d0e3619cc14487e3062e1dc408783b3876617842a6410f80ea043a1d9c71b0fb23ecc2938eee8513053438d8f870ce60ecc2f085e3184e09944908015061a1dc46b7854d051201d49c243b38e361f647d9869523e6137427283b29f0f05343e58f86a1ab29dc61c8a4284cb13941324f878e36149c34984dd09ca16c49748269184e248273ec7cd02991d7e21084230ac9010e8658a3a805f0534017804315821e1c07a92bb0aee3c1433985b5030648942d44043829a00bc38d806d0ce64aec02187e3235e4e141c392bb041a0fac596835901e6071a021c14d0086043e03b9384808701e438d804305762b0a021c20d1cfa1a4c1ab84e525cd00be0a680430eba1d8456086cb0d92043c1f6802f070e2cb40c283528973005400c9206805f1c6c8d784b921aa085c017869b09c6005c20e929a8973495c0c090110fae16c2087c14d021e1c6c02187870d921b2c560875f0ec21a74339920b27c61e9c1df91c1003e12e46a5820306ae418c976818104ba1a3c7c351c1a61603a48e092eca44b03bc910520ba71a1f5c87a5207a20a22ec4928c39118d3e1e2d885e30fae0bdc00b4043829a1c6c7c387e30ce60c5c3b8804300ea2aac2a651af883e178c3ec4f87829a1c6c8d7920700ea01cc8478695241624840749357124216c406485c90bba03f45078c310b1e3e1c51d520b984e178c97485b0a40f05349c2814d0e3639f49054043a70a1c6c73e820d0626149c34a869326360aec27292070085482e29386950d264c6c15d82b909ca2484903d395002a178c2d843b38fae0ecc2d851af829a1c6c8d7807500e6057c9c68eb90046108c91982971f5a47062728920a35f05349c28c530ce5043e3ee8fa68083043c02051a393e609e44e043b3a5d20ecc21251678dfe4364167874a8e8f1acc5db8e330686390c30d856c88c71bfc3a38463153945660698994a27b1acc5f5512f8f661ebc1f283f50a12140c893d2ed0af544461af877c87830f041558cc8a20f223c431508d8bfe4232562cac50f65438e26e92eca11b2bec4ca861ca0bf154c6695023954a2762175c2eb03c20902805c4a515b9400e55289f89eeb1dec2b54f6b95ba2f1a78ccaad0f6d34fe0af881f1d71305649c90f497db1e9c1998d3e82d3316c53b414d82d205343374bc786ee2f1a5e7c29703c5237e0c2818706a5225651f8fbb14850f9e5278fbb14a5080657e81f707cd05a60b48b9f17d905a60b485c9029a08045378a790bfe2a2c4ad891513362a349e68a33188e2fb478c8a45112a282465988df13e20f141908fc317ba1df47a0883710ae305452a8bcf19fa093c2ad8197156e075c97e4c1593e2176c2ef910b059a48e419083c516020d040f78f9f017231dc80292b291bf0c5c53785ff070e30b42d0857b0bb6177c02880f51b82237c6d7861f0f4e07941df826b05aa209a46fc57b01ea2b0446f489594de29e42ff8a8d14663c6452285c912b624544cd8c1513e2225452a8bcf175a093c2ad8fc325b92ace1168ab6912b0e845198a6f151a17fc5fd85c9122a266c2ed85df22160b3420b88951b5e2a048d78fc30c3e11c47a081ef10ae222455948959ed61c7c44a8dcf123530562ff838700b6435c8268dc7040630545404f198b7611f457e87a90ade07941df80cb067a44f44f84ee38172037a46fcc2d0af641342ef80f511bd305660a891a9adf1dc478c869696671c1c56e48df982a309c48d416997da2e7c0b447b98fd21ee422981c5164505a60a6820114de29e42ff8a8d11be28246b793cd188e2ccc4f8901d0d3a36bc839908d02d12cce0a6820114de29e42ff93cd188e35bc46f8a8d17da0e1c2bd80f521ae2a0459983eb20e52cce5608b329adf080446f8a09151a2fb40a68a6f14f217fc52285bb18f61ea46b789f09db30df44dd4dcd9b9a2eda6b7c3bf0ce60e1c6b74dcd9c86449c55b48df84022fb40a68a791b9a27c446f85af099e28cc5378a8d15022c446d783a10bfe24544cd91af08f6187c0f789511ada1a24727c70918dd237e56788df214e437c48d8e298d924f826e6c201151a2fb40a683d911be36bc5378a790bfe19cc1c390e306a135be5198f7515f9359e10b81df27ad33363d9875d0f6d2fb61008a1e966716bc26e85b1214e01b48e087590d2215ec826873b2416246a559c2830d0a1a2438384d091bf2b3c853891b052e348c1dd81ab02be2b046134767984e442c48d829521311d961718770897b0bb41db43ff8f6643243d78b23199a060c89743af9c9e1df2119c387041a09aa100c20104660ebc2e48b9f24690ebe100814d075e0ffc1d08a67144e46ac532898319ae1fd44b48d2515220b6c28e849d12c2216444585af1792133c7e882a90d050ebe11983af21f90f9e19081ef15662fb43be43af875e08cc1f38705173e4db21f3c201075e08cc50085b10852052c3ae8ed90f6d0ebe11990fd04664f341008acf097a16c42d7842902ca1d743ab87670f6e0f9c86783b1075e483426a8d25119647fc00b44bd846605349e68201159e335c25e85b10b5e) (ReplayFast.packedGroup 6 0x498420282ef18ba375c07d93231b6e0d9c75d89bc81f710146eb8fdf18ba107420f8f0300a61e943d4869d1ed61c9c2d786350a46079407d42ef9d2e49ca07dc771236610dc06180fb05de303460b860723ea279a177ca3b21960bba7b5cf17078a3ed2781c71b0d8a32fa663c02f24c2331a034ca7714fe2754518806914a5010e9918dbd064e0d9c2dd80429d834b942d84e97a64636dc6e6c5bb13bd36de74b91d89a5f05343f19272998f16c42bd81ab243932fe8f981378d2a234c31a402f829a04dc862802e840304f4228402f829a04dc100802f19b2108453a8a6b1512201453e89930bfe146a402cc711582057c0114201805e04dc5358a75029a20143f1841b0f0e08045284c1589c6305209bc137173e2012623c6c7181104de0178a0514ea29ac2ff814d0f0e294409b8c3d864e30345204137805e05344028a7514d62a243f1878714a230f41008cd9197e29f40178a6b029a336453a85ff188e2f741df8136997f05343f1830f25362b0498d9384840317fc1004c3d805e2a245358805029a107c20e90130fc633647d9887714fa360c663492d8ab6173c56d48779582149a402c02f143510be0d58d6e84031f643788b49145d00be0a6802f19ae1e1c61e82011b6d0b7651e8a4d1b4a2802100c201173e08040a68805083630f43c3802f19ae0b7416c842f10ee17246f9851b1222255c53b8a4313aa154c618892d22762c341bd81091a5e0ca476048778fc63c0c53b8bfd13a910be16c841b0fc60484217938f238630e443b8b68900b08045cf8c3d029a1e1c0178cd7197e0b646e68805140d37366608bdd26460f1489a4cbf9316252c4828a3d149a29fc63792bf14024c242a987a508ee3db480686bd065a373261ec14d04021e1c0178cd7197e30f45328a49242a27f420d8a27130623f43f18f6aa42b4854513495d86f608a4193895ca42b260c47e8b690946450e3838649217f0c9c3be85590ab62b7456d85cf19f92ff65fe87d89e07254437887d8987b30f43394137829a1f8c20e830f2536112c2278dc1026e15ea61eccbf029a08043f183ff0f0e00bc66b8317188e1f446168c3d08363c0c4888a771462294c7b5cb6909461bc438386490fb217248a14f0397ba0efc2258573072616a261ec02f029a08043f183ff0f0e1f4465f8cd7187a244453b8a07146227bc5298b6909460c8437887070c921df42ac8f030b922b7467e4f0392221f642028f6a987b053410087e307fe00bc66b8c47062e32fc3538bdd077e331c2f085e32466107494d8c3c998f254437891af1add32fe0a682010fc60ffc0178cd714ce1e1c5268c4714fe29c451584a319222fec32486f1185a27a465f841b0fb217249514cbf94fe24144a5898b140235b41908fc30efa2edc559c5590ab62aca3e8c9871e3e25ca16cca351ffa294a100c7d1029a1e1c0178cd71b6e00bc0a687870fa20b7416c83310402335c86291348fa3053416c8787005e335c90a4761802e006445742d9829a1d8416c85c90f0e080401790c5197d1b7600a8f0285b3053410090c505b10b765338a71147a28ac526916f094611f466385ed217d0b663b0814d0f0e00bc66b8a170dba4d2416c82dc8ec305343b0878707fe08040178cd70fa217249518a1d142617246f985e30bc21594210851a8fa31d841ff802f142e287416cc201005e335c50a8a1319822c5458c82d88ec308040178cd7029a1f743b085c90fa237cc50b92fb143924b6355892ca5f7284c28dccc1162a2f743539097005613e41df817d05620ed45db827711121a1428d8688a5bb4b9c5134cbfa2de1b748e1934925ce32fc86a52a39be6335c5338a7114fe27a44a58905145629342518fc3049e2eb4324855b25b91d86100802f19ae285c509814d0fba287458a8cc100560b6627c8cc117ba425c158817d0d4e0e844a885af099e1a240e882d90ec144d621791c326920b7458a8bdd212e2fec015847d02fa0ac451d8977102a128c4268e470c9136de5328a271472292425185531926333632483630ef931be9d78a7e8ec325bc637442f9982290c518847d085d1b7666b8a13142e33044888957132e290c51893e313de1aac89a4201829a1d846db83ff005e335c3c392a30b924b4436e8ccd25ce080462e92f5981a2832973ca65147230e45244ccd9442288c82f89dc8dbb302436e8ccc840337cc51a88f5127627847208200a5a327fc4fc89f523962eb295bc6f10e5222ec00b8015003244144638c91115d4a8e3b084291b6d423651d8a35192228826dbc02f1b6e28740a68787005e335c8469215985a311c509508da58a481a16eca771486154c5868a6d17ca265c4ab891114624f8c97084a3169211f435585cf0c920b749a18abe8ec300bc0a687dd0ec236de50e92b7238a4ebc65fcffd14191d863b0814d0eba01b42bd857301e61e1c2d44761829a1f743ae806d005e0a2450e92b7264647148e086a713d239ec51e4289943a4adc2bd80cb240e31743d1825da77e4cb2017c14d0e3600bc144875d0ec21b1c56086c9197e097420d8b9884bb05348d7816d0f0e1a746db85c90bc248cc20e929b1be609741df87a712ae29dc5368a4313de294c618810721190976225844f242a05fc12e85b50d1e0bda919d23317f14a6e0a68787202215dc2d48673038a49c61c98450a4673ed480e8f169b6f))) (q (q (ReplayFast.packedGroup 6 0x60c2d8473d8fbe37ba237c4f926fd08664f285ff13cd05fe04d80990e7903463998564813f00bc33a809f130a4984017814d01a21e1c0bf40d181a200bc04f82190e7a02642374219930a027c930802f029a1e1c604817fa2da08640bf446f930a49846b7409f930a498401786751a96090c0688a9508de49840a687310e6600bc33a8d4b152a12ec49e809f1a5e18d4102809302c616c2697cfeb0d1a05642d9409f802e005469793d90422027a6a5d0730aa3083c73140d1805e03445428a310aa229fc53b8a951b02294a2a8c02f0aa219d265fc6090c161fe44c88f070b111546068814d005e261493082430aa2153c54a84bb197e11be5188a7714a6128c5428547132e255c4888a4311fe042408181071bf2132c86a846f0096172c56d880b0c92182c55b4cbf8b6225046b74b779cb627fc50186f3140103460688b77005e19d44c28a95043249840bf4219a412470c9a493931b0231ba0bfc7a50d3a18d4108928881a32614930814d005e154454a84bb127a2ddc33a8cbf1f8a034420f841d1a5d03460a6898524c200bc5bb8cbf02fe026409b80d11fd505fe930802f0cea05342a88a95097624f47e28d2f0b5e16c426e82691fd61a3c0bf8183043109a697b8269012934be00b801527b24f9a65fc7f30fb232fc34e9162952b1e1c0a64551813a138c54a869b0d260a64367801f0aa249fc6a54cc78c0e36aa64ec96b206d2dde0a68c090f0e261401792610a9e12ec3e88c2d0b6235bc62e814b031a25048f38b7706ee32a449589ff140627d44fc8d2915f125060ac8feb12824d849744c09930a498404d8d6e952b138c49c4985805e19ba4aacfb51176006400b9105002a249445783270aa6377a402c4e312a91f86253900a8ed3441c17f475f8d6a187c155874a8ebb05e42b544b9802a005c7fa88ae869b04245e3410f870e497207dca7314ca4e4c6354069a3a62f7a021c41d083e2fe2017c14d005e010c53a8a2f01f601a42e485dd0eba4d42034c14d005e01a407dc02f008628bc53a814d01f6177452884a30bc6178433489d3069a043c94f8a7c81f7010c07d8a41005e19a44e98a7524c2053425c878714a2154c3af8229143619dc80991af0de21c6c820475f940a1c9c3ec8f03011e29f23aac7dd07fd19de394841d0fb103ee0218a75029a00bc93080fb14fa181c517866913a61e1c9a08a5089730534021834d8fc6286a07dc71b0d8a3c0c31a87d90f0e30b41a64043805e19a40a6804301f619dc2e485e10bc617743ae84b922de1da436c86e702be1d5421083b7077e437c8ae4755802e0064882801511761d5446344b98d8a20149e984b88ebb05342ee80fb0cd2498410087690dce1d662b9857b01e216a233bc02f0cee010a36ecacf012519de0a6806985ba30240a682dd00d21da21d9c41b0ebd0b7690986e680d31c6c362926e808700bc0a680fb029a010c01785dd0bc617842e4866924c21d740348677021e45bc96887d10eb21b743f082dd059a261454a83b323852a5618787a90f4a0efc34e844f089642441c4854d00ea071a4c2c8f512764d2451182ef0f521e94204911685bb0b7488247e1880a107417782dd802a22ec16e8f088dbb45bc3f091c326920ece3aa9392821f1c6c362810f07661a5497b8f611f4a0d26848829880d3177410080690bba178c2f08349185a1b742bd85730b5204f409c80f108a2113418a84008fc31ea43d285f51ed61a7429c90908dbb101420e86dc8693177461683488403177438d86c504021a523acd16f1416283c50a87558c0e46ea1a4cdd924e6481c62e87a31b36276a100cc2d1299010e017814d008603ee36b8c08808700bc3349261029a010c3c3875d0fb21bc43aa87590e3618d410087e10fb21c9c38d87290de21e1c07d4131834205fc96340fb83ca03ec098898507da0d242288e010b612616227844b0712346c2d8413198ba375c09887a9067e3732098c3bf152a3daa07dd15f0fa2282c4c280fb026231bc5068b69271d261650b927316d216ec51d42018c6a30b44c285b10af615cc90e80830342080254ac44f2362112a4c2ca0b22be07946168c5d1bae15ec065834313d22da44f3475d829a1e1c01786690fc6331c3ae8a1d1416283c3e88d2f01f64584098c131142a1e943d4802b094613ec15a8a170c0e2da49ba864923761c248658c9d1e0d03ee507898526460c9c6de80fb1429261650a87a9130a0efc0658a95182e36da697c14d0fc600bc334875d143a49846978dd7264632a44ed475d829a00bc33492610f0e1d7431a8c2d1bae31740f287e30af6032c1a189da998f00bc930814d0eba18d43ab87e30f0e1a54349834d11a60ae40ef84e5270a02549ab92bb01d2032407e8a0b141e28546498a0c808700bc3349261029a1e1c78180430fc329dc5038a7f13aa294c16ec60712b903ee16e92191b6d010e663814d1cfa1e1c202802f0cd249842d280fb1e06010c20f841d0b6216bc90e92230fc2084c105898527b2057400a84d500f1261619887a9130a0efc1b88352930b1e943d482b505de1f445a88e97147646744ff902b09f60c9c1b48acd102a20b44c24e9796a21e943d482b505ba1ab43038db72056303419390369b6f27dc8658dd085bb0b744e7877915950bbe7ef837b138d010e202866900861ea450a83bf152a468a07dc7870cd2) (ReplayFast.packedGroup 6 0x1dfc2d38a79141231245228a870d1a29142dd899b122a463c51985cf0a8e379a346c3271336256c48a85bb0efa305c7b886090c16033c55b45a79fea1a343bf85a697cf2fa44cf468d97ce29dc3468a850efe2a348cd8c5a97cf1a343bf8be713f24b9c5044be7a5f64d245f352fb8d1a1dfc972d2e525cf17349998c00a5cb291473d89f0a423492c5f851cb97062912346c68d013e1dfc94d921118ba4b948e58e0914014b9604f868d1fea1dfc3f592e5072e0bd418b8ec285eb16bc2d89259172618bc70d86e70ee6204c17a8742a5cb3b0c3f58317072a16bc2d88b931a36333c229862f03061b9a94dd29b1e914b86108838f20c93d26362862f0c6249647a452c783ca0d62951c6f10ea13fd650a877f1fea41064fb89f9208228227fac77f1fe94a7e362862f0c624964109820b1f8d4a6e362862f24eb18c492c820f040a3f1a6f3c5fd0f4a3db479f81bf0d6e379a578c20b15e148ce92c9135a66e234c34c41cb941a16ec93a41a5831606940e5508386ea2692346c77f21061a3407d4c8199021ddc65c4ba986420dd45d450838d1a1e0c84190fd951a466c8d187bea1071a348838e5f9cbe44d244ac89514711a363c1868ca0e7282c8418a168d1b1a348464fb38d3a1daa346c7830b4e1a344ff8a77147629949c989e714960c842a9900c8d1b027c3f585a70b5e3ecc3468fde9f673ecc7efd0fd14d93ece7d992331fbe31ec8394fdf9fbe27827d9d29b13bd1a362dd927b1f660c5c26e84e30a9a1dd43468772a537290c63d89f68b4f1fac04f838b0f061e7c2d885af0b4e49fc87b84dd0a0613fc26a876b0eea0ba43a140f9818a060407c527f86a604e490e81ab0899499e70589d69fbf3f7c4ee5233a40629ba87ec5ff15fd42364f98ff5943e102c3cdcb41141d030e8cd92e0813f027c061867119aa1e6c2bb85b10ae606040368aad272d303e2518c0e930b279434f89e88ce3027c3bf80c3013e19c4946866b26021e3c3d9898507e919c604f87831fea3174061809f0ce219b487e908d14f228a40558a14a11b317487e908d13fa47d686a8a6ea11b42348f48a1ea1fb29cc51f8a690bfe48ca338c0c30ce247d487e40ab8e8a02ac3f38def0d3a4ad45e6508d8e8a02ac3f38def0d3a479c859908d0bfe2f344fa905f1445497676189fea467303452751f59fea47d2901ca33189232e28fad2431d8641ca7fac0c3013e47d47fa9203242327fc53c8b831495480e9018b79242147d604f80c3044e280c5398a690bfe3fd48fa5211a42214ea901d2031f4248445379215a332316a908ca1f0df6392c4fc8c9113e9480e1138a0314d217fc8fac22700d147a637d8a0b1922283a5bcc7e716bd2a5651e8e371499089e3f290ea8187027c3bf80c313fe29e42058227013e1e0c8fb40fb81f629da061ca95013e1e0c04f8b790cd6030c11391e896f3027c3c18a95044e2de45428a6d14622a3452991e189462d625bcc0c3044e441c5bc8a6f233a4cd25bccb790d623eec9bb4b7996f22a1a8e1c015115d46ee9b28a86a3630bc412051a3950a1bec546519d94d21bec537516f81364c7a061d19d24c245bc061519d8186360c8b7d0d1013d445e99a8a6ea1674ad43798a808187027c3bf80c2863b005c90840c3813e445c33580c32732030c1139267256a491418e8a2b1b922e9a18ed2b5248a33b45528a008187027c3c19117044e027c335805324c21e5c3ca90a7063a42cc31a820b1f8e138c26e916f00f2026404a88df01d205740618119019145be3a08136a2c7280c8aecb83149d445e04f8783222d456623e8a32a20f441c5045117844e445c5368a43146211f46fc5117a22e089c04f877f22691d8600a8760a26b29bc54382e11489445e1138e5f220f4e6c5014e5f9cbe43568cc8d9c9cbf1eec7dd8b79a3263672113c09f0efe089c53c878326bd089e04f877f0cda199c1138a330f0629542518d98844f027c1138e5f140d09e64fc85cd1b61089e04f82270f061dfc336866704f227f44e58a491d8641f44d7840b240509e604f878304f22de44fa42798bfe027c336827913f2128c848cbe9137d09e604f82270efe19b4761907d1706271c13c89aaa0fb168c83e4e8786a2079457e4227813e3a1c7fa822720e727e44fb90419fbe27d2113c22716f30fec6ce42278cda17fc5bc8bfb1eda3c445b8822720172e0c4e342278bfe4dd41138be9094612844bd8abe9feb1e0c04f4e87813e199c5138e8723324b9a743c09f0afe3a1a13cc40b06f209e27efc5cd18713ece51a8e63948a398c6004fa5881627da7b0ccb114553c2619389fc9e0f128c5f489ce9e0729543828a4c9d7739dc4f84e7da35629ba731ca3d0e0a291254ac77f013d261637087ae82ff05fc8d7423986e627b204fc02f013e08e45418a7d145e2a548f08a748aa3083c1654239805e19d40a685af09ba16c455590a71cc6027c4c2926104721ccc80981590aa201e211cc4dd1cfa3fac347815902ba404c48e841d04713a5e06d91589cfb4ba413490129cc7027c50d4c098af64aec5928b37966e1eda04fc14d005e027c6048985152a49e48b44e5b98ba1df2700ca191842284a6efca49149e25d46ecca4b0de6293a6e6cc0d141d36de19f89da9b5711742d882c51a97060c03c4c09805e19d404f814d130a4984366855124f218d4108845d07f2)) (q (ReplayFast.packedGroup 6 0x8345b186d31a7d1b763bf86dca2d72a148b58a309d23082c5e746dd8f1a04dc48c86dd1d22199c983929b003e082c579807507c6057c75c83b7052210ac04d84e923dd4a6e983929b25e94c1e039821315e54bd6833807902be476a94dc6d925354bce63f891aa53718bc28092f29d231b7450f85cd1d211b763c6813712324a6c33392e50d8a31c4318820b25ea4e3483392770856068c36e52f589ba4bce2448c7f12414b9e36784dd18c54b8633592e0a53f419c8348353042603bc03c50858d9e3ae271fc63500da18c248cca0f12322852563ced3095524663c68137210a4b9c48c8a0d143a1dfc3098a1f1c7e34b248cc6f11fea4a7c48c8a87256a1b345634919a53e1bc430986f30df642cc48c8ac78d261a5492c828f052e2b1a973cc010efe287a7eacfd50535405e2529016809b202c5db804d03e2095a972c6671e0107760ee8240a53f1f6c863529b943e3a5460052918b7a06f42fb51cb884648da8e1d1c3246e1d84011d1cb02ce008a91bc165128a47d28e1c42123fa108c00c91c2a3eb02642f186dd235313948d451cb8e660a5491b84e50d35463e2ff8b490c86380c2528480a10b276c5078a0d1426397c50a4f5f8f861efc20286f11b9d397e2a9903c9b4b138c992887697730f9c5244b8f82124cf244ac8951489169e9868a12826f04dc2d38671951628148c58d9c8b4f169c09b8a51140a2ee493c8a75151229045c785c90ce234b62dd9085120530f60838ab71ee12ee653a8a6b0bfe30f254dc6cd177234b49af45a7826e286a0e5c27504e20b94120413783964a446d291cb25e60e2c09b8a3b14964e3c53b8c170f52032c1df8352826f4a440e592f31b4a472c2d385c90bfe181c3bf813714da29fc98392f4826f4a446d291f50efe04dc8c789f8826f1dfc2d38d97239636543038e5f231e4d2452687a50d3a23ac9d0813715361a5426e88d31ebd463e2d385c925ce463a8fac1cb1b4a4bcc3bf85ff23ea27e450492e513f947d60e58da525e61dfc30385ff0b4e17248fa929b0cce4a7c5c18a80a60f199c94f52f38b4e17244f389e113be30e44ee4da58b4e17246d2877f20834cc453c4da58efe369482052e58cce330c94f8a009b4b169c3bf85c91b4a4a6e6ce8a549b4b36943bf8a450b4e17247d287c2a52328542d385c9141e283461c8a0a9cdf2b7455c4d699b4a283a43ac97517ca13420e5c1cb140a29d452088751cde17fc3038a6b14fa35a494893990d9a2e7c47592f327414a46535833124f22a242dd92909cdf072c9bf4d698396286a48cca6f0d9a2a0212dc9190f3d072e43a8e6f0396096c8e58a1484b7072c51d89ff271e31ec53b41cb8b920cc42ff86070efe072c8e5825b141227f450087bf0df6280c333929a84b7096c3bf81cb0bfe35a42e492e525eb2a3462d8a84a5cb0cc49724d698b920cc496e86671d86353e3f58395062e35a42f581b31a9d072e4f981cb141d4b46366931f23d3234c34a41cb8efe0cc49688ec30c0e17fc0e591e90cd648cc9d88a80a3d329bc8f48a68a5a3072c7fa930719ad072e19881cb1439472e9468fa119ad417e2dd927299d31dcc674876c9cdf39bc51d8a4b20be27fa737c8750b924bd48e5877f1cde295462d8a4e9cdf1724737905f0efe472c2e48a3f18b629128e5c5c925a22e7c3bf91cb20be096e12d8a52a397472c51a539b802a00649cd53ab8de64c2a9d4c0150032005c463539b802e24929cac6f314794bd64f98a0f06424bd29b9c5590ef949fe97481591fd521d62d38a41140a29d433893950bfe181c53e927f2731120e55b883f10ea4dcc279854709054e6673d8a88a72b169c9bfca4126fe28129c2c0db0b7a15aa9bfd05f14a14dee6f19357157a395c06d856aa6af1ad40fb8afaa4ff48cc5354bed80522fb265fc777197d20463868810a0b73cfc82d51f78f7647da824c3ed209142ce3a290b2a2a30da4084810722a13c766f98f1c8e8f1ad43a345499be61522827cdf3209d030675680c09a7f34fc03c4d05a096341259ec38924fd17562ea8b3c993b239464e486f814e21ba14fc417053d45363c3914ca2931e1c8a4506f845241ba4cec331133908ae305822a8973006425c4399882e0e627e9c0771fa5449600f9124a277181c89d52378e6648da119c311046542ce31c90b2a4b7182c92d52ff82be4d5a97ec32125f94ab60d992ac8f5b0e043d646778fc619da276c4ed25fd16462988590829f02740a7473789da1cda82bc1a120ad3fee2338ffaa6ef2af45db8a9d04562ada9b9c553175617d42fe85cf037d4d566128482a63f1b34318422b8dfe08ac32252fb8e1208bc8eb45278d8a149a90ac0b718ed169e3c192fb0b4e4c7c7d0877f26e64d528f4d1e9242948ce366862f246618c29b9c9f322ea47da9afc6cd177218c29aac77f0b4e4c7c7d08a1ea6a3335c3be5339820638da999d1d3149e26d48c98c1e8dd3140c374532d842618c298cca4526322a1a98fc5a7263e1f9c97d877f26f54c7e21485a6a63329bc52a8a79181e28ca985c69f17994c1e3f290c89feb1f947fa52fba5f6169a980c7750a52153297dc7e508513fd636b87ae993f327c51a468d9bce084413a8271061609022d3c7830efe169c34690fd14ed1a363bf85a70d1a292c5278a550df6400a346c5a725ce1a325f9c55b17e5379e10590648d1b) (q (ReplayFast.packedGroup 6 0x3eec4d745a78b4e2852562c633058e18ba4c2c98502ca2b3c4a28092930b026404d91a89253279c4f889ef192a2792490c07500e61bba44ac9051296262c55f477591fa250c4c18abe8ecf27bc18f89ef10f626e23a1ca771d7a29b236ed16124e512f625e83ba892f1dd43b582e906310f9e35389e887331ea43d38c6f0d4e47121c8cffd1425072e10d81ca871f26144f5434b94f229bc5438a3327562a0217aca15138232c450b40ab8f0602aa10ec2c5043908361648402821b142424b40c3958a1eba055c77f0186292c51a810d0f1a04dc1068a4901562e7c52982f513c20e3c6bf834b16f20e44494933b042e1b2c55a42f5818604340558b9f14a6292c1068a49146a0bd41c7ca4d0d4e339c51142f5818604340558a4b041a29242ff8a350f1a04dc18f8b79138e07d41b983ae8157030c1068a4914aa292c0868a4f07ce02ac511420d818604343c6813705ea35fc1ec820b04260e3c33387eb073208348ed92f502ce1b6449484890c5d0836109820b0a4e4b943629105041a2484049438f818604343c6813705ea4a345299349149e1d0c52a92e70dba4e3217ac0c3021a4a349a4878d026e0e3c44a82f514963c0c8af438fa51a294c527838f0e872e9c526438fa5ce295436e8b9881871dfc061810d07161e3409b83d906a6032c3a18b9f071e1d9c51d438f818604343c6813707b235fc1c78ccb0242291499d8d770769332e061810d07161e3409b83d906a6032c3a1838f199534fe6be933a99972e7c6658a6d146217fc74340c38efe030a48cca6514e23ff453b40c3871e04343a18b9f018624625bcc7eb062e19b46a78da521ea01dc365854d0ee9246651d89e714ca29dc9c985531231030e1c7810d0f1a04dc0618121147227142ff93411441030e3a1838f021a2e7c06185bb16f234fc2e692029a7f30e472f89dc96f329bc2e692dc8e871dfc3a14767a726305a3a1c38f021a1d9c5bc85b307161e3409b83d906a6032c665810d0ece2de43a147678efe0e3c3b38d3f23f616cc5f887429a7f04343c6813718cf1f9c69a47678efe1d9a48dcc3927511d9e1c7810d1f4216cc3a193190b76154c3b389e714ca246618f900c8ecf35445348e5f13d51d0e1c780c30b650e3e086878d026e0e3c6bf83d90416084c48c86670fd61dfc1cc876723b64bd40b386d9174218bc3b58489012e1d0a3b3c6670426082c29392e50d8a08348ab876b0de2300448d89210ecd24663bf810d071e0e2c3c6813707b20d4c6bf82131a3e319c69f8919147534fe086928d0f1a04dc1c78d7f04260e2c1ec835318ce46dc0658ccb8b76305a633c3d925ce4e1c39d84050832105c5708b4122152b8627185b4871f1dfc086838f251a22545708e6314752b8606186671a590bd608687eb0cce0c5c1ca8d4f05e9030e2a980c2912b199c29386c51e921fac333831710ef386c3ba438f8efe0e3c086878d026e225443b8121123328f452290cb0fe922565398a79180629c243bc10d251a0e3c3ed921115191f6e95a8c00871f1dfc1c78a3b147e3544522438f821a1e3409b92e721be0e3c53c91f7080a4e1a1c7c10d0f1a04dc97390df270e0e3c20286dd13e2275c18f8e0c8dbb10148fb438f871e19ac696438f821a4a3487e410d821a283a113c89523ea4412106c48924ee4e32103cc6706cd04363bf8a0d1232081c113810d0dba0e3c10693bf143908365378e7d1801081e506878d026e246408686dd040e08345098a1520e645aa3c9c32b0ff908361f287db0f65081e08686dd0f26287c36e820712321e3409b83e5021a006c5b18d012716077c83884050419081e08686dd040e1e4e8fd85b3071f2fc450e420d8b9a0e3a103c78d026e24641f2810d040e059c84c91db1f9e0ae43c987b0840f1e3409b891907ca043436e8207041a057c9c58217058e2d8a1c7d2b50f8908368ed83bb00ee01cc99d914a840f1e3409b83e5233e083497a91db16c6142428181650b5e4a6c6c9410d8f1a04dc48c820706961dfc086434b852e2b848a2871d002e05941dd8e2920cd043648c82070dba1e3409b8ae1071e21dc0b38fad07220434665834b15a1332e83484dd18fd0e3e3c681371232081c570838f18a621dc7d68921233e41a436484dd201124860b3810d12420d3c0d190f49243059c0648db3159d0436072810d019121de3c681371232081c570887712412b8638f8295228921de2728919040e1e3409b8e35003210ac43b80752719081e3bf820691d722548fa8564912b008c00b91fd246d0d2e0b39067069613740648db30b6d0e4699d8217058a4262103c6dd0f1a04dc48c8391052e081c0f18895047e0bc41798d0e912b1e3409b919f07c20f8c5618d9721e916ce44a8a3a840f1e3409b89190dba0e4447582970406081c6b38eb90d3a140c5778d970b6605940168d23077e1e9c50e48eb852e006c1f2907123420eec0af8aad27164a5c6b343918f1a04dc48c8d3f261a23ac1a88357072203e41dd83b7052a3cdc21548eba0ce0f8426e91ef1996059c57085b711d64e82986c78d026e4c3410b933b058e0b1494b83b4a61b1e3409b820d23de332c0b38ae121ea23ac2f593a1034613748334ae195c21bba8f7c4e523de1bbc28490a71c6a4a6e6da85eaa3df13946314d3f87ca3e9c69f87938f260d4269fcd3f042e0b1c94b90f09a7f) (ReplayFast.packedGroup 6 0x16bc14385b102ca057c56783a10f0a00bc267827f043a10142b284d50a462aa403c81cd0546035418987cd0ee503565498cd71c52287406a87d108de285458c8dad17ba1a9c573868902fa393a13fc727256d08763bf8755039616bc2d881652446057c5678785005e15ec2b98083027a04ec13f84d50a462aa403c828b1d060ed410e918084ff335c45d93a9002e1d845fc8f1f0a3509ee3c38287039616c40a585af0f0a1dfc1728309113e2ccc2369397199e140428685770b5209ec87b8b9a84f747ac88a8d1d131e253c4848a7b150a293c95692890b7e173c13d827f0b822afa599c785039616bc2d8828705ca0c2444f809f099e1dfc6168b331ade05646654b33a3d647ec94d8c05203a45b244fc41b159e057c0b292232766005c26a8c5088432c9403c87b7058a18c2183c3b115c61eda143c787039616bc04e8ccf013235bc0e585af013a333c3bf8c2d050e107433b85b10f0a2b3c0af8da5084215ec2b98ccb010619d409e813906160c1c90693b31e7247fa210c1cb050e19dc2d7809d199e1dfc6168785061245b42d88acf083a02642bd8573010604f409c8307241a4ecc9188290880735045ed43098fbe10a2143c787050e1e143bf802f0eaa072c2d7809d199e02642d88c2d1ade1ca404e842102be36941da820d080635e41849276850f1e1c172425d81e60d620e5c2870bc617843c2877f005e2ccc14387850efe00bc0e585dd0bc617842e4825d0fae480c783425d850e1e143bf802f03961d542ee825d0aea4e5c899848b091a178c2f085dd0b92227c783c8bb220a00549d480171f6a128c4658873113a181c8a18f1a913f17842a6889f0d3a1b9c316920b03060d5a44fc7290f961daa2bac57b0ae64bb42d480f1199509760e582870eaa1dfc2ee85c90f0a097423685751426285c3538deb142915d64cb889e84bb28746168cd70abe317454992070efa49cc5818df309fa1e8c12e80cb02f602e42ba85a9023a037c41788070d7a1abc5334b33a026286c3ebc7290fc60c3c67441cb850e1e143bf802f0eaa178c2f087cb0fae1f4c6748b3319ae072c1879203002a005c5fc8761113a146e28d88ca96671f4c3e582870bc2386c3b586d90dce057c59991a083970a1c2f087850efe00bc3e587d319d21f5c3aa85dd0b92072c2368f07061a491a783c7d119ae38a444f851b07852cce2f0815f031216d425e920309d1227e66b8a771222294c5188a7f14da128c67e8b49049e2ccc5a941cb8bba1dfc61682870f0a00bc3aa85e30bc215ec2b985a901e204f409d8a1d039601e40e5854d19ae4adc44f8e83862609d4163876e8397335c03b8d790522072c44fce2907861a9c74143c394e229347838a2a8523005c14891fd07690a1e1e1877f0bba1e142e482871ee6227c2369397091a44cc2bb814b0b521f2c8b48b3d222a47aa59ed0f7167944561938d1d14e6263c4a78909149e28b453d8a85255a33f4303827b0502041c9b992da9a3b0c9c68e911525ca1bcc8c852e7871a41da972d1151bf235341d48a4d15f228aa88aca7113ce445453b52ad950a4bf44f54d1d9bf20f148f34bd593ce0f1453b489f8efe1e142ee8f73050e30b42bd85730b5204e409e80f10f961f5c8b482c1889a0b0422842e58f0a45a2143c3c30bc617842ee87850efe3dcc940828724c23944245848d226631fc0af80792766082400b829123fa227c31883b517aa0832143c77f0f0a17743eb87cb0af615cc2d480e7027a04e42f084bb0bc645a42268451077e0a1c00b8d1c850f30b414382e305ca078c0f2900723cd34762f185e10bba480c45d8d1d22090a1e2bd85730b52039c14380949ee70f0c3e5913087873dcc2ee8785078611b49568e3d0f964b763d787b3225e3e4e6808f92a55b335c96e43c39ee61dfc3c285dd185a4ab48fd91eb078645b2956cf730bba1e148b48e3d8fbe38f27b9c77f0f0a4ab466b85dd0f963dcc2368fdd25b93dce616857b0ae616a409c813d2502479c18f83771b363dcc8b44fdd9fba1eca956c5e30bc21774956842123fa22ec88280151a3b34749d452dda3f645dc30e8a6514d2289c6c08a66850f11ac2d684d91dda0a1c3ac8078a57329b44f78e8113a93d8e7b19188a53747ec94bd2eb0d0618047508a68a51b1a7c3a45009a0120062183c3db060e1122651c1c3194549de2a6876ea46f29f453586a715113a0e5098a1713b63a0c4e05211988228aa5d4c9a51752276a7b1d2eb0e92276c5098cff1ec5480e2f085e3003147d62f08731182947be00a8019007d46de193810304524ae28d4cf050d35003e0078572a06744bc3d9800f206546869ac857aa33f4d042518777179545ae3968804a2c31cbc34d514b95be31fa8a2ca4f23a616227eacfd507793a1e7438a3ea1fb07d44e150e1851e1b2c34a4e8f9d1e29ba839c781015535e603a8d78a01312c45514fad946a28fc6018a3c9e93288c5168c0314553cde51e90e114993af65098a170d3e286275cc31f13c93a1e37a8a3c96f32de44dc4bd5a0ce2f543754e638c0e1a1272fc37f143d169e2d38a1e9c5329245138a652682272a706c2951a1d36965678291050e483404a4d7d93fa27fc5048a031f76281a4cfccb1133d359e87b83eb09ba1b3c7e34d4f80a209d2665cac50c5e3256281807897732ee45254b05863e2c125bcc9b1136a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9628d80d101aa1214184878505ca1f4401182cd113e1cfc527894f1212280c4f5931d0b9e172c7b683c5203a16fc54e8d09200d1cfe06a87330046026404e80d1214e16bc2d88d6f09ba11b4134869d0a8e1314251873e913f02646fc875588da35ba28dc0d101aa121418482e50f0a008c04f82cd0eaa146c3ebca2d13ba27d4713901d16021a7435881e50c62289a28dc485059a0b94068830901aa008c04c8785113e35ba242c77f0f0a034406a8023013e1ccc04c84370fe61f648f9869d241510de6b78d83091a36ac98f42e58f0a034406a80230513027c53989e713fe0b94184820194ee2f5480e90070d3a1ac40f2863114c9034606885e10f0a1dfc1008cd905122a0c01787d685131dfc1008a2f0a8e1e1453a80d519b2008c50285dd14a2128c068873d1512264c486855f098a0a242368c2d13d90a2619082890a8e31ec2e085bf09460b062628f3f203a2054358887909090a26304937284030354068877f0bba1e142f185e10b920a2438d802f0fc61f5c6749203002a4ea400b88bb220a0c5c44e887309464f1c0e5822908da2d4c1008760851317743c285e30bc2172421b87d10582480c00a93a9002e44147b488730042128c67e8bad049e0a22160c5dd0f0a10dc3e8851b01a2172406a82cd004638f43aa82c111da28b44fa8f710bba288c49988ed01a203540118e3d0e661dfc3c285e30bc21724616846d1b0a2aa42528b3d25ee231c05980ed156e15dc30585a907122e6c1aa8d6703ca18845134b3d8a1240947f5862d166703d492b4aa9944628b447687d10b1e162478d87770ab21bf43ce42c18b9217743bf80d1086e0b3406a80231c7a146c3c28a9f185a1d543e8846d058223d449d8a4f1c463db42a38f3f0bf613142668abd0942203454e8e790326012c12182ee953f27e450187cb8946151c262867d88da30b228dc5dd086e03442f185e10b92035433e8e3d0a36480c7da80152752005c8828f1717f2388c7b6889d10e600d40108cfd175a093c3e58f688a37035439982cd01a2177421b867d1c7a178c2f085c90f0a1f443aa851b11da28b44ee89f51ee23db41e28321203a20dc34e826525ee231c0598695118b09dc9a748bda00a0eaa28dc5c90bba034421b80d50cfa38f416687850a36227e3e88755113e11b416088f51276293c4f08e231eda151c79f85fb098a2af42508a9d0326063c8ec451b8b9217743bf8785086e0354068867d0fa238f41668755113e1ccc2f084bb0bc624f445e89e10a36407245ec0d50f0a17742f084bb127a17243bf843701a219f43e88e3d059a1d5444f87330bc62dfc2518bad0eee192445e851b8d3a4bdc28d48bda03a1e9c7118f6d13d60f1c2a38bdb0996092c6a0489f91ca24ac4fc8a0313b2388c2518cfd1e362eb41278f350f97151c37e87770ab617ec29e819126ed1d564ab8a3114a62a147b484a319fa3cd42a386fd099617ec0c8812312f919f62f185e10bba17240119203002a4ea400b9105006a00842518cfd0206151c0848f1b0dfa1bfc2bacf351ea910de068877f0bba1e142f185e10b92035433c855f0f7624044c38a29149629cc45d8c410a8e0b3401187331c7a27fc53b8cb30b7e3cfc7b8824f0bf622dc21b8c2d08da131424f89790e2e064c0c8818f0e92162c3d1877b075110de4808987102a21e453b89e717aa0c8480e869d0d6212142628695093e09dc4bc8193074d10ce78284910d2e141421942e58f0a2852068c0d108da1e142ee85c905c9034606a85e101a21e143bf87550bba178c6168437097624f450e92070d3a309c2b2851ba1160252219c2e30edd03463bf80d114350a2637e88bc81a317743bf80d1185a11b43c28a15141617243e88a19141e2c840e540d181a217743c280d50a36285450585c908da0a22068c77f0bba231406a87850bba17842f184330a36449c26e80d1097624f42bd8a1d01ce03c490380790d3a4c9c2b2451b8bc6178421bc0230ac910ce06a87cb085f44c43d787b3155a060c0c4907f0b690b9650a8a0b141e0b063e88b7f03950a263e88a9318ba2c0c50781cb894633f41278bad098a3c6c05e81090eee145485a40d58f0e1dfc06a878503964a0417287e3085e0a242d785b1185a4e5c2808577167a16a2144c0d50efe27b43bf80d503961e14160928105ca10bc50287e30cee00bc54485af05124c1466785231f664072217c77f0fc619dc20d87d90e4e47c2172c77f01aa286a160c0d503961dfc1848a1a850f0c4454f427f8a7230aa13dca711982299206ac7870f0a1dfc13d802f050e072c2d885af01aa09fc3f180c705124e5c667934d172615dc2198317086e16a4029813e8513072c2d8877f185a10bc3f187550b621f6439381311ade15ec2b98159010604f4160427f81aa1e143bf827b005e0a1c0e585b10b5e09fc9cb8f05260a333c280809b0a4615dc2d48289260e4b9c03c831902ba1dbc316814685131dfc06a827f039616bc782827b0eaa1e1401785b10296317450e8a15051227744ec89e113d24b7c8e0867d16d10a2654989f323823e6c580427f8efe09ec3aa8c2d0f0a00bc06a8575051103563c2877f04f600bc0e585b10b5e057c0b282e501aa1f8c20d87d9199609fa172cf0524524614373821d841218c206ac1cb0b5e16c40af87850efe09ec0178ccb0efe09ec3aa8c2d0396) (ReplayFast.packedGroup 6 0x1e14452927919ae17665ef89ff094a1762452c7df1a69227e04d88f112ee28f48e88a3f14761bcc78d84a7094a219493c8a430d4232cc5d38d4d0d064dc42df82ad182121963798a390d3e30845eb874b1572463c155824510c91fce52687c9149d1f8660f897c8faf064408f897c8fa31774507809b0b921e14506855314162eb450a47cb813641ca3e4d349174e294a3aac5530b16041c0848c1f1ef63d4c54e88211056220c06e84ab1da615b20f6c4a50212041c9bb89910d6a07b430f45e980d2280a293cb0d0a4d17664ff8b0d1cdd149e2528e6e8a2f18045ef42198432285225dc09b141908663f08ab8820b30840f7869f20962f945888bd70742154c7bd8f5318623a5c7a38995176e041442b88891d5e0a0c37b821889733d4c5074485945a2e9453444598f663e4c3d742198d0e08646cf443792ce3df44b1439b84de09c4188839a884b29b45ab8a76860b294c4dc89ef07060c12211c37706fa26821f0cd1b08910b961058634858736942f442c183763d5a144c45915ea1cda10cc5170e6d058e27c84f30be903de53f860114d9035684e89da81a31bcc55c874b0556391a04dc0d501361c6c3c280d105ca027c07b86c50a4e386c34a86310ede0b8c46940f781aa034404d871b0582086204dc77f01ee0b943c280d1013e0354144809b214e16bc2d884dd02b2058c03c8feb043a247204dc7850efe03dc53a8a6b051228bc06887871b0629446a980d501ee0344853877f0b62058c48e85af09ba056403c828d0f0a026c3c38c2d01320b9409881ab25d21f645618fed05860b1c3f984491ce60e4c8c042898efe03dc5178a830a8e1e1453a878714a2128c06882e50efe03dc1448a2e861311b4262421984320b9607b80d50efe008c8fa91cb2025051e1348feb0c5a05740a342919462294c5aa8a6c841b27d44fe8c9113f103de06880d50f0a1dfc07b871b005e083416082910d8a149c78087210c621a5481085b104d2234a160d0a70b5e16c426e815915824ba2148c0f7041a08660688f86841b0354068871b0403438487a40f78f0e03dc3bf80d501a208043c2809f05ca109410c8291031a1f4410682c111da28b44998a2313ea3dc41938a0b0612289c1f089a707122e6c6f38d6687c3040c1be8fb11e650c26358867d1bd50b0633c82c10cfa184c3e88309149e2424501918d03963db426285ed0a821ea43d283c7208d0c263e883091bb62c842a38f71098a128c2508cd10dfe101c3a482ef0d3a3f32184cc9913f10b063e882c1149e253c4848a03231a29a45a985ff064e42fc114822d0efa3f847ec8bf3121d0b0654f8ddb1642151c7b887cb14921ac43a491670dfa3342106c77f0f0a1f4406a80d105ca03dc100842504320a440c6809f120228a453989ff1496151c7b68f711e7e08341608d2f0de23f343a487512246273435b849f05f625e2160c9ff128e063450a83270e4243dc5cd89b102060df47d88cd1093e3f62148d1052752005400b88bb0032128c010854705131d5426242198efe035406880f704021e1404f82190cfa37e210cd35f041b360c616420181ee0b9406a80d121ea0f8403b93870846106c8fa856481ef1e1c10682910f0a034404f82e501aa1eec21280f70de2080410c82890fae0634378809f0abe0c243e882c1149e27ac98e918d19223da480e8a690bda2e22160cf6d0a8e3cfc59087491ee21ac435b88a5157a210416085470e921a748918631094612840f289e10bb22c042fd8383037d0b0652489e50946405c16043098de227e450184a31922151c26289fd08da34bc31742899462294c54284a31922151c8918a6c84331e14068820d05110806378809f11764ea400a801700322fe488280210946151c3a49123097103de10684250efe0c24148878501a2027c17280d5040210dc20f848501ee27743e489f481ef1f4462e84bb0a9e03dc3e489eb13c223842a38f7109461314236893d11c2249c4f085b1211625040498219039a2fcc3be47c9a03a1a7434990a70b62137497440f798ba12ec4fc8a0313b2128c2a38377098a11b407b4485813e10dc62e84bb13de37e4236837701ef24f42d785b11b3615ec2b9908b09ba04c40ac83bf0e7603dc09e92e90586112221bcfb517f23c5c7b5901d200e1a7470f84b8884b2aac06a420194e6279c10089fe86131e1c505878501a2083406a8309142a1094378809f086e27cc8e0869d214e16bc2d884dd02b2058c03c8093043a284c6488b5c886f08341488a1c884b0b9406a929906130834148877f0fe60b9406887d91cea1092148c78501a2027c06a84290b62429c2d7843709ba056455687c925d1083606880d521ea01dc106841b07b64e1a106c0d505ca083439888ea841b1dfc06a80d121ea0c243f980730f0a49bc3ec820d1fd60b0c1638423182a0a4433791ef016209bc8b243098daa4f0a172c78705ca0c2406880d50e66008c04c809d214e16bc2d88d6f09ba2cf413443098efe035439980d10132008c3c2809f0f0e0b9421b82cd0fe6285450587d923e61a743e88309090a286485489f311d224bc5078f710a37173c6684485953e23a44978a0f14323da467e8f710dfa2b5a184c78501aa02640688023013e10dc50e42e581aa008c16680d10f0a1f4424283090a360b944768a2d146224cc51189f50b9e172c39fccd11ee1)) (q (ReplayFast.packedGroup 6 0x11f42b64147863e303208cc479157d023e517847d14d5008e3bf818f004619dc04781ec820b391c1b34023831e0e44399809b020a008c0478099013a1e1404f8787146a4d2452989f9149e39ec4f08c6b141e29243d287210d3a4bdc98d862f0a4e429c87d8079028e04649274391813604140c7808f0f0e0e4220ec9f7140e28046438a0287231fcc33b8a0e820b1e1c0c7841d07221cf40824527a14e025228dc97514250e463c383908a1f27d47bf89fc8723008c04789f90f0a292c526809b146a181c6ec893b11ea0c9c69588db0efa15543fe888d072249e45074391949e37645248ddf251a143c43a4023811e063c011867703db1e1c50740238136023c01181ed0f0e1fca0f6c787031e07b4082ca0f011f1e1404d8105031e0e4404f85270a36154c4768677142a2874487808f12061b1461b490f8cee27ca476c09b031e04143c283910a36149c04f85e11a5a154c309857f059a2a144cb891112ae10a447585cb153a18ec57f47dd86f60ddc1be89d513de4b9c4dc47d191fe19041b5463b8b96182430587f9020e324c47f863b0bb91cd653f860715fd17866968a768a37290c4fb85e1147624dc4bb88f1059a28fc7b887350b96146a293c18f0722041429387d10cee28742a985bb142627cc193900c8fa3149c2a987850722026c08282cd166a03ec7bd85e30b761f4453489fd1306416c47684290b9633423e8c57f0bfe0b842f447298bfe2f7a2f1c57f1fbe03ea293c18f013628e42f0809b0f0a28ec1c889f7020a290c04c818f147e1ac45a187a7203a07941df8ec113bd0e463c28105031e008c2f18527005e0e4404e85b10b5e057c6678cca8723008c0c78677142e063c33b83911439149e04d81050f0a008c2f187290c260b342938c6f14fe29ec3d287a90fae1adc35c902b0b9e172c44a45278f922cd42a983a10a4e263c54293911c121f2e3d48c170f4a40ac19a86ad2175149e2a98607161a1bcc6c08c59202e154c7bd8b351eb21774293858a8f9329cc53b8c8714e11ca616689190e5229fc53d82e114cd1ca63948a851ffa29a2394cb350de62ae464384a514d9178e082818f00461e1404d8a4304d2178633b8a0c89732bcc107807886c70d8c32444298b9e40fa134ca3d147625dc4788a3f0d421bcc5d39269198e1d2c3a490170b7e1704156850f182104160c787850852154c082809f097249e41348a1513e6023e0478a1689731e142bf8105031e107425c8a1914061cf439444b98f0a10a408284b90e7a28542ecca13181e282a25cc4b90bb2356450b45d999ae154c7bd8b35059a178c58686f31b02316455c8f59202e12942ee85d90b1512e666b82198aa6396a082c18f0f0a10742148553059a008c2f081ed142a25bc49788e91436286450b81050c0e1bcc6c08613161a316480b82190587177461841ed87be0b0a082ccd70aa62cd47bd8105161a1f244c58a6713d212e47a3858b03da16223e4c5531ef62cd43798d811572405c7ac84a50bba162c75c92ab06ca4542252cf5918421a7c5f281cf0e96091415582ff1a8221847a3884b03f104162a98f7b166a261c5388a6513ce1294082472994f629cc303809b00d109a604c809d0e661b34390931b211e09a42d845e3a67e27fa2f0c3e5058517762e78809153a21f49aa8c290bda0abc72b44b98aa6262c53d8a6713d2173c9bd8a9c894b261c5388a6517ca29c453289e70b9e172c5888f47157d10a63c2809b059a28ec506873d173e49e451e8865147d10763ee8428831f178c2f0818f0bba44142e487851176026c48d939a83db041c25384a502122b6c2a985ff1bc607b437f90d8831f1f2c39480230bba026c3c284b90e7a107439982cd0b921f444fc934914a6063c3e48a4e831f0c9c49d88f519661e9479f85f50bee1a747ab86950812063c13b83ac8fa31f4439480230f0a12e439e85c911db0b3447587d78b76154c6598c171ea630c47bd85f50bee14443eb48eb932e29dc4888a07064e231e2a9877d0c163d4c5c78c308fa31ca401185dd01361e1425c873d059a17244788977126e28d451d8a4313ee1f4444fc735147d1f4604d872909721cf45218785083a1ccc2e487c98fc60c3c01788c68e6b0c9c6598f3f1ee21cd42538cd1021210242c58ab306dd1cd62c78cf902122ac47ab8ef2897312ec3c285c90e52008c2ee8df3059a27cc25c8a0f11d228542a98c31064e041c0848735132112e62e485dd09711ca604d87290f0a02aa394c7850bba1f4420e85c9113e1f245cf87290fc60c3c0178a53118f1db43b9869d0a72231a3e4c09b0bba227c51a8a4d0f0a292c3e882cd149e37643e48ab924f229248bb869f18424a3423b874b1cc60914152853f0ed221d244fc78501361f4420e82cd0b92227c5cf87290fc60c3c017876d0ee61a7429c88eb0aa630c47bd8f53118e154c53b84a70bea17ec60f81090b7a25f2475ca43118f1e9c2fd83bf1c41227e3c2809b0fa20b342e4889f118e23ac4a78a7b24122a1453986070aa632cc60b8b0d18621f5c2fb48eb91d6252c5388c6f182e30c47a985f7023e129c0c8911a91d730c47a98df30a4f2cd42a98c8714ee181c2938a76918f1f4404d85dd0f0a49e466b88a50bd21f443c285c9059a227c93c8c311be63d4c2a98f7b166a335c4638a7114ce2c346f181ed0b7a30fc60b48c78fa2) (ReplayFast.packedGroup 6 0x27c69642199e7e4b3482d4043831e008c3c2809f013605fc2f0861317f2010c11387dd04321bc43908268843319dc50383271222265c80b821922a109a604f85e1150a19dc0c68a07064e255c48889970c261bfc3e888eb153a03f408185870c7626e432481c315ba06d422a927e84332a1480b8677140e255c4888997080e2be42ee88ea82ff23c44bb8937146a290c4fb939b1476063420f8227147e3dc40bf86fd271105fe1938d2b202e2fcc4468ab7045e101c083836e826f01a404d80c101a2063c5078a0d0f0a027c6968a1c80d3026c06880230f0a04dc034841f12a901a604d802f01a203043c28137031e089c07d817f2692294c4fc8069149105fe3c2809b0182063c017802301a204dc11380fb02fe149c59a8677043209a44aa85bb12061ea47b6818d1e5e1e941e384fb157a2a740348a6908c608ac1939141045e405c61e836e80d317fc635806884d3026c06880c10bc5099e37f8e0e8433086450342278fc6099a10cc9fd05c2280a0bfc023013623c44bb8937146a290c4fb939b147628e4193818d0bfe1df47b6817f0c9219142c285810de20dbc8d784070fc6227a0bfc55b0ab208bc1168adb17e626442e58fd9107e190c0df85150bf504de5078a15141a154c509872913e50306060802f0e7a283a060c02f031e034409b872b013e030493c8a9b263e317454981e508ba0efc6db40c1805e1cf40178c47026e1cac068817f0a4e1bc459a8553085227cc193896f1432285450986771a56405c86c822f15ba17fc6f18a9d0ebe03020bfc73d097504de04d80d1005e063c623873d0f0a008c04f8a0d25a228542ec8a1881a300bc01180d11556089a068c02f031e03443ea813709c64a5434d4137876603460178aab01a2063c567802f130a026c011878527362fe400c8017117621cc01a93d902fe1bc438d8021185211b480b8d2b026e184c2b2848317323c5c3678fc50cea18ba0bfce2d1a1d04de04d939b17f20b848e140d1831e00bc06190f50f9a43c2017c09b01a200bc098c785026d03463c28269013605fc011818f005e027c0688a3514a6293452589f90fe60c9c73d87e313c204c416e89c7251e10143ec86f122bd04c616c8a4881a31e140c7802f013e05fc134809b043204c42a980d11a5a335c3be827b064e280213dc77d1ffa3c22098c18f013e008c04d8a43147a28ec8e889f7026228e413d82dd12ba271216ec317070e2c746f3824084f7026c3f189df18ea40744ae869d138a41d458081e50b5e4c1431b4131813627dc3f18023031e1a9c4ae89c50f4e407418b83bf13be16bc2d88b2d172604c210cc219083a154c068827b065a4e444c78a7b129e24243e588850f4a15a434e832f1f7109ee0688d2d04f5034639a8a76805f09a40bf8023031e026c20d802f0fe61f8c3ec872715764412017c09b031e05fc13487851232106c567802301a21f2447b802f0fc61f6439387f712360b74317491b88361f8c3ec86f10136246c1ec8aa7076a057c69f90aa923716ec2a98cd7182e1df448d87a9066a27a248dc77d12a23ae247bc5bb0836026c3e583d9154e0ed40af88f723491f2e3e58a7a8f93026c0bf82690f0a063c48c80d108362b3c011827b0f920f6455383b502be23de855820b04260a6a3e4c5bb0e8a154c0928c170f924a1c85c853d0f4a149c79780d3063e1adc3be88f7102909ee2dd87450aa647ec9578c17190e09ec3d5867714ce05e42149167168611fc158889481a3106c011818f12ae29fc53b80d1150a1f8c3ec872715762fe248cc41b146a28ec8e88121043227143f18bfc910b0c9c606860d0c1e1ea43d28f6d08520f1c35685e890eb0ddc4f0486586ee27aa3e5c5bb0aa615ac01392870f4a149c797831f1d52036c35686af181a20543068f888bd320545db87fd111a041c7d844a582a60eaa241cf471d52120c614426981361e141348a17141a28543038d6913e50cbe23682110c6d09a6507817f0f0a12ec1d08a15143a285c30385bb12de23a43e58dcc843309a4521417f81361e1410c9279114a05fc5cf832d99ae17a20bfc78501360864452813724f2335c3ef80230e8a05fc197850d065a25ec49d8a35149a292c524917713f2129461083771c92236c4ca432d8136008c3c2821924f2335c3ef874502fe2294197850d065a219451e8a67181e28aa432ccd726ea034497d8864865b28ec19689fe865f441445d939b002e005400c937501a2232a196ca710aa6251c4c3890114ca4d445eb8f7f065e0cb423b87f9001a1ff44408891095621d47a986f90b9e20821b1c2b905350b0e108838d06a1086650b8a0f05861e141b184bb142a181c04d85e9223208621b1c7850586221425d92fb218a154c2148b350c0e263c90c832b065226441b1858c910b431453942c38586285a33bc4a70ced03463798f590aa6181c58690171572360459a8429045e2b7454e8c311096177434f8c2126f60342161c2c3141d129662c8745149245dc34f8c211efe11dc06884a9110a213a161c785013612943098b51141a154c16144a58f0a026c5068b35142a284c3798ab9045e1292161c527142a25bc6c086f30c0e405c55c8b0d045e2b74161490f82be2c9247fc6f91c0923b635282fd0e9522366688ab7020e3a2233bc5cb1ea5149e01e803911fe24ea287c50f14010e46141868883db))) (q (q (ReplayFast.packedGroup 6 0xdbe1a9906901ea0b1c03c434da0e6298a18ec0ab13f50bbe01189fa85bb3c149cf424b8496008c3308a8c849701ac16e8a6914f6008c54385af04960bbc30085af063a11b42808d9f0d3a473218ec5af099e15cc2cf8e7307de1edc34e832d0d050bbe5348023150e29ec4a7898f149e464c1b742dd80d616bc12582dd05de0c742e68a4d0b5e3c142b9859f1ce60fbc3db869d06974bac196c78925690c762188023230e1a74975834d25690bbe16e806b0b5e092c61186f50b5e133c782857305de46642cf8e7307de1edc34e929685df1a7c94b42dd804629bc902846d05ba008c540869f215230843008a330a8e4a343a990b30df20aac53c87891336256c52a8c2d0b9e27c46688e810c8d0b760118a6f1466008c540899b122a157c1d186f9063a0bba125ca19099e285c16e86f50a3501ae035834a831f087c32c406b80d6063c0118a8714f6253c4c785c91a4a31b43df87c31a221c2c38688091042221c3c491450766092c30684aa849724244a791d3149e0ecc2c5824f0c1e3f9a0c7c06b031e0cb45428023150e29ec4a7898f0b92107c4f5831f06ee008c3df84311b3a34448c38655164a219c0b6815f226615ec6cd80cb07a60ac41a1406b8b92008c25d824b065a063c28a85c900d6308c51545158b9201ac0118a32837731242148a5480d72e74011851507de06ec21887b7164a1b8c370815f25ea43ec553843500d506ee1f78df31502291462085471c8216f42fd87b70d3a1b8c37087490ea642cc37b86f914f215d417c895b122a04740dd805119a22edc17e89d70cbe312a2bad0fb137514562ba84311846306c51e894b13d238549088e4106ee0c7c2fd85bd0a4e14548c387010d3a25f444a8753055a40b22bacdf3122a256c5408a45247227c462085471c820c7c2de85fb0aea469c3a482af1a7a1a746a091870486490a2bac31f0a4e348437b897d19a240b462282b1176d149e0c98f4284971724011824b09772a346118a7e84970cb40c784bb04950e8e2a38c410e9217ec0bb83a28977172425d8f848a2b151c3a484310d3a461a25dc5c90046308c2188e15230e17ec59281b702be416489980f10ae6120e3c485a884971724125802314f22a0497d8023150229e430390b317c6266c48a8a331882151c7a68edd0bf60abc0bb8d408497063c196841f0f12008c54085c91b2a29542cc824a883f0fbc60487b71ca244cc592862d06ae057c976424b8046256c91c89f1063e28cc2a38f35049617ec2148589183e127c4be86f91a7a469a125c023133624542af8c410a8e3cd4125875307471a8c35288008497156418f899b122a184c1d184c50932092a1d1c55f08da0e8c1568d9a849713342628959043e092c32c865f13ad0e8e0b18f64865b0cb41a5ca7d00462a2c9b58a82865b1724011832d151a29fc6118a84865b1724011832d189a17247c2802306950cb60c7832d074629a453d860100462a1c2e487c30f120ece8e98a4f0b160d843be43a3804618e43c485c91be60e8c2188c2307be28f45338a4d152a306c2a98c1f020e04246c683b313d20e240d18b910bd6032c286856d0ad611f42de87548767154c81d89051e8e0ecc35a8abd112a210467843b39296241462f8a9d112a3a640fb861e8747256c5408a6f148a312452a9205184230c439c81e5020e0e8c4f88fb70a2e28221d1cf4713290cb61968a69129e263c53d8023150e17241b78789149d0e4639b839086df180401184311b3a1efc67b91870e161c3434e8a9d0c3e367c42c888b0e6e1a240e882a505050cb62e4832d069b1e2401184311846461c5338a4d0d3a317c67b8c23149a262c4a5890518362a741a6857308da18743bb8e99020e162a1a6cc1b0b52252c08e8f491c2a15d2197c41306990cb62e48023150229bc17785df0bb6442c166831d8d3e1804011899b12b624545eb861f08da15cc519859f0a8e11ec4dd85fb251a1d4c0de81bb0dee0aac55f42ef80462f5c236857b05de48e41be80f313750bbe52a8bd708da0bbc61689f085df2f5c76981630d3e157c588831f19fe0bbc946874b0a8e34f469d42ef82c6266c48a8d211466151c79a8d410ea5063e0c785c9246a0b720c7ca1d05de063c01187f1218d0b6602384cc831f286450e818f05b20bbe2e4843105bb008c50f42d980461fc42e487af0d3a1ecc1f287f10f660efc6758a1705b229bc74787be85b30b646118a8a85b31804549861f184637cc522895b13e23a5c84e427b948a4564537408f811e29020c7c18f143a008c3f892dc84d32f5c509418f943a008c3f8912f1fba461c3d985730af61a741df90cf15be38d42da8c7f0762020c2cf8d952012364c0c781e503c608d47b18ec5138207d4747418f831e302c50b418f94d6401c4f2417f8d96361c3b6413780320c72098c65f1f9903464d18b0513b1030635686af1029027e00c8015002e232a04dc6b7120d01a60e1927080471dfc0114043948628fc6358a3880471e1c011402f940627f4503932318d5008e04d80d10262008c555802e804700bc034809b01820344011818f026e1e1404f817f008623d44bd893b2692294c4fc91051496107c1938e7b044e278452787a90f4a3dc434e862f1f9a18c423689c705de07942b4822907461ddc0ed8e428087026c01780d1018201a409b8043031e008c3c2817f0f0a) (ReplayFast.packedGroup 6 0x246c8858019002e005444e8873006a229c18f80b70a6e0544454821b07b60f7c86f83bf17f213ac19f87a71ada1a741598bb70536027c40887c10f7e10442e88cd08537137487a85b50b920ec43df86f10d2d086e00c8015002e246c8858f17016e054445488a704360a6c21e809e8f9f1e246009104887b246c88587c10737246c88587bf080a17243e7429b9e2e02dc10d8019002a005c48d910b072e054445488a7023a00fc05886790f821efc20285cd220a1e241da814d05360ae41cd421b9236442c00b8019002a011405886f10436027c38286f5117604dc331865884370e5c48d910b063e348400c8015002e054445488a70a6e011444e803f10e600d4058821b080a1ef421e8137062e25545cf88bb029a2fe4387826f19a2079419f83cb1e824ea221ec6f11236442c37d88bb0f12343c2cc828f11e9086e3788acd220a1f0c2e4878911762c6c100813682a30c7c29b8019002e005444e8035154a382c2058623170637446908b45220a2a743c4883910b222ec0cb8a91045a0eb468182a7050902de78b831f002a005c00c803f180e02c482180b707260efc19f834103ca032c135843d027d02de00b8019002a02dc489904307263c5c453891b221600fc058815111ae227c55288a9076a0edc97f8a95053601e422e8aad043601b42a79360913f246c8858017002a0064821839302a2235c010889f114e1bc44ca86f50816027c4548d0f1e324bfc1db489f872e404c2e98413065e1f1444f910482a3246c8858d11123610140a8499592360546885831f02a118f648d910b0032005c00a803f01621c3c38088bb226e04da0a8c36706d2006400b8015113a00d43e08b41168a44146f68789017a22ec31e877c816f410c48d910b1e2e005c00c8015008a227401a8c07016e10143e08b410f862d1488285c90ba6166c3c4831f06ce37b42cf88bb0c7a236c49240b79236442c78b8019002e005444e8035063e23cc4ca88a91ed62a4c552840b17060d0405b8150932b410c1c98019002e005401f80b1076a265414d8a9586220ae41354a938032005c00a88a91ed6340a4cac01700320054453891b22160ed49c384dd051e43d42e48599170e45324c2c8fb12fa17da4aac6631d25250618f8c44872f1e0c8828017002a00641cb80210f0222ec48d8d51221524c648d910a872f15940588019002e005401f8397123b19b45944397872e41cc6704397a78e1e043c188bb220a4ea43f584a3233e410c1cb85a30f3e31a433387609237008c67049198afe005c00c8015008a02c448c86590f15246693086271261241e00b8019002a44142bb87891fae15cc45d85c9091a1e1c8858d9d1a4a22a404f856521be1efc3e18c5b0de2101409b90e10e760eda47bc073051e3fb247ad0f519c123ae3f48d728fc31ddc00c8015002e0ddc88287bb0f1a1e2c378804501621964197831f1a4200d43b0865b00424ea438085470b9a3cd43f085fa9197156479248ab8046442c2028d0f051e22ac03c84dd26dd22ae2028075173215920c0c78911760f641da8019002a1bc437d8705026e027c0c09149270d060655383d902d6415c03a8181104e139c92f933b0d8a1a4a44bd10518021bc42e68d110f76005400b8019113a21cc01a804501621e343c586390cb240a44928b9b2086307c081837d19f21dec2ac855b06d6147c54e88090ff2221c11084ab115617ac32f87608bd7005c00c801511561d7c2f588cb113a21cc01a8d11112e16fc2e08a9d01162af445f86bd0f4e0ac41568afb17b6425c38945eb8e0631842f548cb8e1e409c2f5c8bb0bd604da44bcd11002e006400a88ab0ebe2274439803518d633043d287a911f604dc04f82b50d7617ac45d8c61153a413c2b28abd0b9235b47b688a71e2e22a428990f48ebf005400b8019124a4f6423e87a90ad215bc1df80cb1c9a079419e8f1727ca0d622f5c7890f76005400c8017008a02c488285eb18021bc432c866327524f1c6008b4105be173400a80170032227443980351b3a34444548565112e0a8c7e186bd03e63c5c3d393c1055a370c3af48979c4632cc7a08ef5112e3342461c015002e006444e8873006a24949ec87c31a2210446598bf10f5223ec8a7489f8df622363c488ba83bb077413a4885948a16ec54648778d4a3d1206bc0d70ad521061c39076900303d482847f7819603cc2b58a448fe7298c2bb93970ae5144e1c385128fbb1fac2d183970f061e043cf8d5714aa28cc53c866713ae128c6348a6e8fab099497947d192fe008c4cd47558eaa287a3e6c7290f97008c39347c9944a11f452b475f935a483456788c28eab008c50847399892008c2c04735979626b2016c3bb076a06ac016472ba2ea27ca394cdaf15191c9e52b8a610d4e296a371cd8b148d1a8e518847d14d916062c08a368393027418c41a182aa493a0c3c18703420722330d0cf076d191e98780788c771acc86945e794f208a464145e3893a128456c45e195f61d2c12482ab048a4d122eece8f222d17664fc89d91a92268a0d8c1b10b3109c65228c490ad9086e13982710622086a2ccc5e7004617aa2c2c023029916062a98a468aeb080c1f791828a533bfc530451b813a0264185827305aa112228ad0f7223e01e225dcbb914a9046e00e811a883f0e0c1928bee87670e8c04e82e91c361daa1d1c52910ed)) (q (ReplayFast.packedGroup 6 0x1f0c2028b390fc3102c9244095870e025c2848503209a02541f783510406024c235910f0f0230b23b9c6f51505191e331831704d9025604a83d9077e025c28187730d3a4bb43d38a60812b0e1c1a9835101da080c323809381260252323c0970a120e1c7f285030ae60d4c0768351040611ac88787810b51025e1c38dc721ee191a04ac097012a00523b9c10f0a1215ea3acc7e10d3a1b1c5608a8d0eb2282480e87a5143e27c444283871b8d1d663f08759143e198c38c83170ee62b04531815f1b4616d453148738f4a2a323f0c7590cc61c6483a8a1e8eb339743ac47cf80ea0fd491247598cc62a343f783170d2e1d7c34e86c515821e2452a816d14de2a2c3b087cf08da1d623e7c99b12b6245430e86250eee1de4302860303ca1e9c3d2842925b20ac42df92390bd11d8613d915a8ebf0c5c38c86630e8f1dbc3a0cda30d251a5e38c86c90ede13fe27f86928d1b345c0c5463d82fa1d1a2f5c1f506e625020eec66d0b4601440ee82728acb1c94391801488af31a44de443d8046291a1d8c02314b90b7e0118a5e83cf0adc18d4181803e01dc2848fc682a33c142d78e350b3223bc284916a826f0c9c4fc40b1807200ec641409f8f7e0b7c3e14045a72a28fa01fc5090ae500d63e286fb14b900862b985770a121cea00cc3e521ce41c200bca270d3e28aa00ac93103ce00d404f818102a22fe401088bb007e4f1c00b8019002a011405886f10dea196409b865b245e22ba1cbc6ad0f4900d60f38021117600fc9e38397202606041c0815117f2005c00c8015113a21cc01a8789220a0cbc18f8d21087a0ec44738fc303ea349c1a18abd176e205477e8a9d105a400428f83af19f2037a1d8c03f03020cc437880211176005c00c801507620e5c8098789087a1f0c2028d0f126a0c7c88285650f761d843f08c0d124a246445386350d9e2e6221ec397202600fc9e38381063e3484882832f0032005c00a889d10e600d43de8521178e2a7408385830efa3a643f04181804222ec0c0856507623c5c1ec8397202605445fc8021117610443c488968763006400b80151152102c01088bb030306043e1429b86860cfc0bc82b500dd05460a881e780421f3c45d41818b9a454a0a8c56502a2027c37a8b9f026d0546378803f002a006400b856516ca1eec01088bb0f123b0c2cc88a911ee23d2010c56503ce005c00c801502a2244c0c088a907be246c8858021163623ac09b402183ce005c00c801502a2244c0c088a907be246c885863911d600820f3c019002a005c01f93c71236477c8854181807e005400c801702a2244c5b28f171236020488541518536005c00c801502a224941cb9013007e4f1c48d910b10e600d40c087c306f608a4947836d04361de45578ccd08ae3e3a0c0c91b22160ec43df8711002e006400a8151124a2274439818118620d844634181872e404c48d910b007e4f1c1d88b5b0f7e1c4400c8017002a227401a8413153a08a41bd8c5b0536220c4198151124a21cc21e864911b606043bd8ead0aaa0dac254810b0092440412a81e710dd060601f93c7002e006400a89250452192443980350efa0604557443d924a21cc01a87770ef2182c304836b0ffa02d49ec856a87630a6c00b8019002a05444928397202600fc9e3891b221621cc01a87bd1d560dec114821b17c61de4304836b0ffa02d42dd856a85370a6c48d910b007e4f1c00c8017002a227401a82290822104c1cd88208537246c8858019002e005444e80350f821f0c5a287110ba620820a8c397202600fc9e3891b2216006400b8015113a21cc01a837b04520e6c0a88779063e0c9c195832917c63c5c45487112782410c14d87fd1042104c080836c8537054401f93c704521de43248181893a4ea20a8c397202600fc9e3891b221608a41cd837b02a2006400b8015113a21cc01a877d251e23cc2ff860b0c1210443b0818110420a6c3fe439b96b61c3c28e864a8537441401f93c7072e404c114837b06d603fc821859f120d06064798fe91d9a20820a8c03f278e1ddc0c0815108c22fa20c0c77b007e4f1c1cb9013017a4b220a8c3972026246c885803f278e054404f877b0c72006400b8015113a21cc01a829b0f7e2d6c3e186f10e2210143c5837b11e6367441088a90ffa343c0c0827724b63c5a14dc397202600fc9e3891b2216086e3bd877717c61ef494741519236442c01f8cb1278d05363668f4a816f08a41bd86450ef20dac1b3819b0c12192c7558af90206041c4c88ab71ef23c3a010c0210e821bec4558ce0807f159400c8017002a246c88580b716ca2fe401f88a907b2347c45781510b92053445387c112a20e6c04f41518032005c00a80b7007e22a468f88af07b205441cb891b22162d945fc83870f86230c2028dc7038e113441387ec829b006400b8015016e00fc4548d1f115e090c48d910b072e404c5b28bf90bd64ea201fc3972026246c88580150032005c05b8b6517f20544821837d1a220e1c44e803f10e600d40588327154a2e0c690863d220a334445387891ee20534593813682a30e5c809891b2216005400c8017016e2d945fc8387048600fc9d4821b11522a945c181510bd6441404f8761114e1e247e292610d19086e05b93a9002a006400b8b6517f2347c9e0875f115d05465528b830e0a223488240b7872e404c78b83771e2e) (ReplayFast.packedGroup 6 0x27bc5f889de95f3008c366884708d22be4583ca07151a2bfe6ce878923352be6366869d08d24062423c6cd0d8a11a434e884715f2008c54692d31d452be60118af9141227fc37d87490f7e17b43d24af9804640744f889e7124e23844b38af598b617447c1873e908f2a144238a0295c328246a889f8908f40744f5481f86f627441be8a1900d626d20aec15d01251d9e6f380e906a5149e272848b224d11a6234876720e511a63b3852700461b3457c85c91fd61a74234881f0f8622143d5481f82be0efc40f81b315c212f400a44699fd6057c2028469103f0efc40f83b888d311a4293476795f23fac0af87668a4f2bd436686c515f23fac0af8a851512149c52187678b6a3fc434783bd22aa06cc2bb85930b31149e4ab8023151a27bc48885c902da2bfc1bb8c1b0a4e16e44cb8911074205b450e8767056201ba3b3c9ef06ee0c7c3b388470685149e18f85f70bea149c29f8f57056221ec4be4aff863e0ddc8168a1d13720d04423c0cb108d2be69098fea95eb3fac0af86d115ea1a3c2db8feb02be1b3c83384bd03462b8400a4af5a10a4f5a578c553167d2ac618f89eb07de0d440f2877914ba1edc34e82c70c3e29a4105845d0dc24bd41938a028ac31ddc3d285610c390ec61d891928a23104469087c489573d4c61485f70bea3b4c0df8511107e21fc25547d7813e1f5a421c37b016e41bc5f481090eee1de47f48ecf1a422082197c00f0afe16941d88a8717062ac42bf83b123262a1c2af800f1506280c9e089eb06ee0c7c1978842908f071482c4843801e2a0c4f5811d131e253c04f884326560d0c1588ae507a6219c4358cd1108e3b7a572c17502fa17da421c09f1dfa210c0bd8c3e9087037c414882d19a2210c76f4ab18afe0ec48c98a87145a003c541811d131e253c4848cb319ee027c6ce8e231dea280c9e089eb0fb70ddc18f879d87962b943d346e5812a04c210eca2d231a29cc2bf898f121229740118a8723262eb4127858f0eee2d6c3ce400f8f022ac450c8a5d15f2168c0078af1091612343bf87830f02293c83e8a8725de01e410e8feb0fb5087671f821d058a083c15c809321324d92007c783149e003c57c8a2d0f0229cc52e806d24c229a43728d5315e92be62d1857295e3003c3bf878114e629a42ff8a2d0b461e0c5278b4915521bc42b987e79e0a2bc2007c5a30fce003a57ac06d1b0a4092578cd85204a1a4a56bc3b1150d2b3e04280870e25003e0078a5c9577106c2264ab387da1122558c0ab14b92aae33683951aae1fac18b81dd013a33a2554c7db05f72a0417d8a86953f159432c4a239502425c5374141944629245268141149d2a6e2e48b0684d309a483942fb9466360453c426984d2335417d93970f2215da17dc26915363352134c2fb04d22a6e3c8857284d3319c50b83ff143211b4899815f04d2123459290da85f741cc00787b30b46433c8a5903285e30bc411f411985f6046472c4a958e060aba399cb7913751cc63988733002925464f5895113c92a4e84189da892b39f424a47e58eee28944e4934114b11f1e7d28a4487ff2f4c59187e50f660fcc87590550d8e3fd43bf872b15260ffc3e38a1e952731743c08cd70f0602ac54940c98192024a068c0d113ed2a4e2c0877c932b3b244f2418f8932063a3e3c77f0f0637543c087c714b61c1452c4955a26a0d52483c3a3120e18c24a8c9dd1efe277a447c28310ba223c27649418046272249ec9cf0d4e272a498c48b0c690cee19d856c858317dc16085f4924b29bc0118a56923727844f185cd004627c248cc01f15e1244e0d98598920f0ecc15f831881d303a404948f79742125a47ac5350b310c6e3628e1085cf113422982e706350386096812f016a038231ec71d0e3e005230dc0d907061ad430d856d16de1dec31e461b81b20e0c719861b083e0d1c0be8ff291bf1bf49e2874891af1fe423a8abc91871a5434d850309cd22ee04183b6861329142d183d5150e1e043c18a55148a168c5198a790946151c18485728bc34d5c35a85e0915f28b45188a271f7628a2455c3bb076a06ac21548a99e9a2892453c0eb0125227e86f83b690f70c7c43d473f8ba61cfa0e3c8df038d227614b83ba912f1c4420687c0911b18c43178213091a01e23f0c4d700291f3e16382168f93197c83b4657a48a2a1a328d04b11f911a634e87a687fb0e1c1fe80e50ca21f3c1fe80cb012a00640358feb021a12cc23486570d361f2471a92ed052a40223e7c3fd01ca025400c806b1fd604341c387cf06a11f2651b85810f9215b23e7c2c704061bbc049850308d519461a88203012515d620c83b487fb0e1c1a942ed9f560bb40d0c419002901ae03a807307da03bc89f86ee8033068403580190f9e2ab2035c3ef070e0c5c3dc4019870e0fbc1a98b5f0fbe0e1c0d0878107de025407780e50aea2c943d0878906a20b1c37483fd1f9e006403585ae803300640b580991a7d0ff697683fc84bf097c22943fd9baa0ff20d0c1a116bd0ff691d843104f506863c481a084671f843e141a18fbe225c028865f0fd20fbc04a83870ca60d4c3288351046603e4101888d0b6a16c428183fd0dd236542968db300f224f40d048978fd21f7c1f78095070e1e241a9884106a203e41638203111a16d42d885030dd236542968db300f213940d0c01503423fda446cdd52626)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9407a83f720a11676393859d166d1c9e2bd859d891a4eb2038ca8500e229fa250c4a317962f9a1f3cd1110210a462e087a8848f4b1460682910f42091c91b87430e4e16745ea85a300a22e8425083e71b1e467c6a4893d0f3f087c48e47278f42091c91b8c0b0f42091c91b8d8f1aae24f41488c0d16ca335c9a044a18522363c3d08247246e1d0c34e84a117421c9c1ea85a300da2a62250cc0d0f42091c91b878317aa128c2508cf88e871e84123923716ca2f4a250c7a1048e48dc60487290b9a302a123c7a10f961e7c2508521048e2e8460687a105222d9460d87291cfa31842e98bb90b8235b47b687a907ce309c0bc93c1194a1d0a250c79f048e2e845b28cd7181a1e841488c1b0c8a190c2508c090e52226c63085d30f821a9c35e8bb9182a262c6b6896107ce212c72393c115fa1d0a3cfcc09181a1e841488b6519ae1ca43cf8c0d0f420a44659872911362d9466b9375170234445f742478f420a443e686a7187a3024394824719662fe2123cc0d0f420a443e68c090e521a9c61e8b6519ae4dd43c68b811b1e1a742e9872717de16142e081bd0f5217f40bc8539187e1bc43b78317127a091c5cb4c3f8c8613041be812e987b30345b28cd70f421e7c394802314b51f363d082910f9a226e53386af130630345b28cd71702306c3cf91ab0fea25a46928a9105b612747de89611eda226a606cb65181930de20c8165076d2fe660d8bf898571e248cc4b658f4230243948b650f122f52613ca010d4e27f25b2cb650521306e35d86ad14cd0b562b282d50cb1305635386bb1296262c48290f9140130465559072981f177c2ed8014981b29943538a7098171e0c5ea4c098f421f2a603cec301d930161948ed697fb080c323427d84fa2f225b2c5cd1966388c5b288fb17f12d962e684fd1be61efc2e08bf90e162d2c24f890514ce163c35e88071e1a21140918b6497f3027c3e1841317732ee453386bd11292ee635786a70ee9091e123893d17720dec91b4bef8d4e1af44c58b6f14e12f7e2eb90bc97ab29343538a4897732f545dc878120fa2f4a5eac247127a0dcc1f34743947a1a9c51c429194561a9c513424793aa091c1b989ee848f27545dc837b246e41f43c08a430f0629dc5188291048e1d0a5e9c0ab0e4d0f9e1f389e497732ee44ea837913712ee649e8379174326cc35389ae96b72edc31d81f70c4900ce5ad870f00652e7623e87770c422e940fa81f703de390c4058bb709fa13dc2b784cd01b2012a5c9c65f0b092e3e4ec80ed140a31746e54ae186ee0c7c479479f8e1e2c4a2ecc31f06ee159e1e68d650f510c7633183171b461dba177c6190acd03b63c0831d13fe03b45c78a0281db03b433389ff05de26fc4f9878313f20f544d1919f13e90f562d183d485df0bbc1ca89f285df17641778b928bb303b433589ff0f3e1e0c3bf92e10b4601442ec89f3043e2b8448e8a0285df1fac4f940ed85de27d450489ff01da27f43c189f90bfe2d2437885cd09460c746d88aab212103b64ff9107140e27ec07689f29727280c4ff8b8f8efe1e0c570463f8ef218fc1b54b8983de0ebc7df4b7f8a422dfa5c3c547179a1d4c8548b7f85a633425bcc5c326ba30a25b7c61527492d9647181be96bb174c47185f696ab0c940698342875f1ddc3bd83ae91af3a6430f861d03de235a59ecfeb11192cb62bb8b299dce039a593c5471509178603185e096431de47f448df8bfe237a3eac0230fa910ce38f843282d7008c63140ed9f4209a2049c0ed0125056e0ad809282ab0554049416182c2024a071c0e30125039e073809281cb0394049416782ce024a062c0c5012502ce0598092803b00740b54117803a045a00dc01b02d52c764dc89d5211228c2559c38715652c3636680eb14c1246648c8a62960f29745318a5915ff3544523400f801e26d248cca5d1232296257cc0eb15ef1dfc53149199ea22892338c6c50efe03ac5318a5d14b2354476a45278eee2f8a17bc29505ed120e10581e288d31bec52c40eb9fd603ac234848301564aec07a862d0aee1e641aa44838f0211a624185270b0a03ac01186cd0d8a11a47f5869d0f4e0efc40089190ce2172485388dd82ba16c2423ce4b140919c63d2927d1109149e241802308d21e2433880230d3a149c50f87a5103f008c0758feb0d9a221495d80f50c5a2bdc2bb452781d611a47f5869d0a4e1e9c5f883bf100227da293c0eb0d9a1b147f5852706fa0dec40f80eb0d8a102c34e87a71f0636745a283bf108e237439f8039007632ea46ec96f12be0ff44b1484791d223641fe88dc8a4f1a7436686c50f4a1e9c1df80eb1fd60c9c2058d9d154a382c5a28d21007220049048bf111e225dc39f448380461b343628469151a281c969840315fe29da201ca8d23461f02075c0230d9a11a44238b0d160e2be423480230d8a3fac0b6869d01d60474977859f0906090c201901d13e22e0c4f0440391ca25ac5018a0913b227d44fc85cd18021e9c6208703079616fc20144839d86490c9298a03125627d42e68c0116ea1c0438188e312f903ae01184690d8a3fac0b6869d01d6490c761936511ca25ac49589d90f4e0f2c3d28d11204e42c42df8abe81d72be4423846901d6081411a878903c61a3c2d4939e81d711a457c8527108e3fac04980eb090615da586c781108d2be6366869d15f2) (ReplayFast.packedGroup 6 0x1f42435cd570cda0e5418b85a31a9d211642280cb131e39ec4bb87431326407434e86b1130621ac58081e51c7e25fa435c37512be168c2bb48459cf625dc3a1899300fe01f403d805900aa015c1e2832106820d140f2881f131e0dcc4b187810efe25e44cd8fbb130640743358c7c903f1dfc4cd80811aae168c1ba895e8e870f1419087430196372a3ffc6b10ea51fde33190748e8739ec4bb857b0e2f11b4775467d81960d140f28e3e8c2f0ddc66444f38c2e3e72256c023127d11de22d87fe88eb355c50f43d788da019a12fcd13002909360b383ba84970dec4eb41bd8cb616120dcc3351ee906565f1822906d60db41938d28820b2a1c0438a1f020a22640b6805f15162a1c30e846d0c3e184c4cd895b0ea61d24169819502ee16f42fd8a63148a17242b981b913e239cc0fa859f05fe295442f85cf16fd06e63d083ef1e32092a0cac7490ea60b4c02f861f03ca266c48a895b0bfa17d40de81b9215226ec0458a9d10c60bfc74081eb13e20fbc1c4835901e61fdc7568a44820b2a1c545861f0c3a266c48a895b020a018c27c847509e6380c0b185fd0ea642a40ca82d312fa2084045886305fe07ac1c282450ffa0cac0a8c0ff06d50416543861f1336245408281f511321d0a082ca871516187c30e8087143e27c4082815108e228ca0a8c55f133624544ad815106e20e1c1c489d7137607cc4cc8815065603fc43c836b090209145ed415183ca0fbc2af899b122a256c1ac80cb01e605444dd881510f212042a38743133203fc844415187de079415581f30e96275c3db8095070e2cdc1ac80f51e31041604389f1143e0fbc543861f03ca04140f98bc113ad041630e8a4508ee27c430f81e50f42266c48a895b176e205440c8abd10d60f5c082877d0aae390c4cc81d113ae1d0c1c3853f00b628248a083a6820b24544ad8aae810f2a1c546825f0d62021c4428872810f2a1c12f8a8d0d622a2c4cd891512b628cc2a38bb9020a27c43d5808722723a045fd8742810f1ac45ed82d30bfe1804635853d0b7e2edc4038d41116e400442281f50e2e107c04390a9037e2dd2082ca8d150e097c3588a1f151628cc5dc8bdb02a204142ff8ef0820b15fc1698a870a8e2a343588a630c26266c48a91390c3a2fec155846d08e216844dd867d14123db47b88d4110fe0e141268105099618e428f84ac8cfb07944cd895b07b2016c1ab8371070e032c4eb824d211204bc07f81bd133105465468a8704be1ac40a8867d0c39054612f8a630c2617fc3008a791502054461647ab879a17043d542ed80820322130c417266e13745cc425f94662a1c2a38a1f0fda0bb4546825f08da133453786b90d6e1a744cd891504c21e8c62085fd0b9206540ba8807108a06fc024812713ae15bc522848b091a298c297c52f1c7d09861768a8d14de1a745318e3f04c222143d4426183ca2a34176924b150e2a2c5198a6314de287c3f6825f24c2151c23684cd0d3a09840f2804913ae3f3440f4261943e2a2c4dd8261103f401c4f8426187122cf41f68fe484bf2a2c519854714de2a3435c86b70d3a266c48a825f0f46298c44285bb0b82205431786350af621e45c981e51ae2275c0249007137603cc4f8425f951628cc2a38a6f151a266c48a8c410bfa06dc0ca87a9077e05d440a880710f221140df8261148a266c48a895b0c5e18d40f2825f13ae01246e184cb0a3a0462130ca6f122a157c6b8862f0c6a01244eb825f84c2097a176ca8d0f4a0bb4519468d9c6a16642d742ed94de22143468a630ae615ec54685bf0b8216ec3f68a1f150e266c48a854717b62ee416986f105da01dc3d383bf055a350440a824310f235c402489bb027a04e417342ed950e2a34537857317b6151c2bd85bf0b8216ec57c881f04ca0bb257cc2f914de2a344cd891515f22e4c3d389d7077e0ab440a88791ae201244dd813d0272114a57cc62f158a1baa346c7ed143e2a2c543846d10e6298c44292610916123451985471772131428f84990de22a345ed82d30b7e17044cd891512b60bb459b87a70cb20ab410f87891a822edc52a837b19a2256421442ed951a2f6c17c881f1c7e1a5447781df05720bb403c901102ba16c42e48b75036e1a32569c53f0dee4a32547d13d151d01be0fa838100de33141569001009923760ba8179025d1f76162818900f114be102820f11ba01e212dca3313ae096c4dd87830f0214bc53c425b869a1f7412d4579841201e212dc25b143d0c265568c6484b70d342af825b0f1e0c2212dc2fb069a41f44f889d706e63e845468a87063e168c12d8781232a2be42bc926114c515e62bc8ad30c692f4e2368bc48fbb1f7450f452f94aa14bc3bb93408a5f29542518bca89cf1a5434c852f09cd2ee65e68a8685f71e0417d8f12974302748d649419282275a5c0c2fd0d722f6a56bca5d0dea296a568c781256a2b4459b802315ad2cde8598a7895af29643798a5a95a34ad456b410580462a640828d7c9533468c53b4105864e34840118c6b1e7e1ac432887a7203a0f240828987128e29e499887010e7d04161938fbb16861bf42ff895b133611bc55e881522822134082493d8e321a5244dc0e901911f363e684bd0b6216d429680148f9b059456847cb8dea25d23aac3cb1e5a3f223a1c7490ea60aac1698d408e4f17343aa459d81be001c90a43f78b3a)) (q (ReplayFast.packedGroup 6 0x19ac33886310c5e0814107848b091a01e4453857682e31e0c1a6815305f602fc309817114c615cc78285af0b6a4e7c6cb815f15de0c240b3417182a62a1c54686b114f217fc1a680bf190a15ca0a9c25b08ea02fe3c0834d0b46014412d8a1f072a02fc18b891d15560bcc0ee40bf943e0d342af8b95146629e42d189bb04b60bec05f89f114c6054c2e493b882a716bc26e8096817f29e44dd89151336157c5ca8a33010b128c081837519062f2c24d93b91dee24b2007c33101823b0c0078243029600a43a183c5064240743d482b309fa201c036883d0efa054c042800703a222f2007c0c1017e003c54583c506621ea491c86de82a7052c95981d1010902fe0a583c50f52170420592b303a202fc12180c1131902fe80e83c50f5213f40a580290e860c84036877d010b052c80e82b3078a1ea427e87430052206442e8815109a201c41e832103f62f7463b80bf02a602140cc843282970c841e28345004e05143a1901d0f5213f40bd81710c2607641548807208e20f43be867f02950aa619080c1001e3c9c15483c50c2d0aa62058a8a83b30c841e283450f5205ec80e8cc90e86158c05c81d905523c9c1d5819902a620ec4168aae83b302e42b1817b09fa009c403882f155d05c619083c5068a1ea40bd8027199205c42b180b9155e0f143d4901d09fa03043a18321105220bc41b88071f860aa47938a6f0756103c0a9417186420f141a287a902f6407427e80271992003c3a1877d02e20e0c066895314d640048794171864240741238679078a0d14664800f066205c49558a6a82e30f143d4817b203a13f4013874306423f0c7df8807103220f4417885d0b3a13cc63b414581820cc40a282431d8505160b884a5203a1ac41e287a90a7a35340a2417187420cc400780c1203a1a7435883c50f5205c42af84fd0a7a35343a18321121a297c53591e3172618c40f28cc9068a05ec4038819105e21745bf41718e86003c0b8890d0182290410c8857106e42e454583c50f524074190899d0cfa0d142b180d309e61df40ec83a882e3030480e86b10a7a0f146a687a9094a1d54522899d028b19f40b892fd05ba07440a2885a8cfb00a480e86b1078a1ea427e853d1a9a1d0c1908807103201b441e884f10ba1df40fd82dd017e19f23aac4a50052407435883c50f5213f429e8d4d0e860c8485c8219103220dc42b884f05ba13cc1a0838103f6001c33ec1d1265113ce85c83c50f524074190856301a61df40a9819909e512961e280c10f52407427e853d1a9a1d0c190833119920d141c1802702f6201c40c883d105e21742ce856301a61df4279923903b3103420781d9094913ce95991d9103e0762219cf9f25650b761e2832107524bf416b8f9e8533254c4868ad881830a64011800f0e860f143d08321203a1ea434e84fd0a52295c52f88f91ada0b7435080c10d5e2974416884d176e0ddc580834103ca394c52c8e090017032c2af8d9b017211b42bb80df144a04742d4857f104a002c48581fa85bb008c6b6800f078a1ea452f829914ae1e842948a5b05ba0ddc47c83c50f52407427e869d0e860c84580834119520acc05c848d09162edc273883711890b7614c8023078a1ea452b8d6d11f2003c52f87a10a52157c80e84fd0e860c843be837716020d04654875500da11b440c8815208e289442e882d0a8e39642ce42998046226414c87e314210a6601188990c26003c52f901d048e1c6c1e287a91dfe1a7419086930532101479892b28533008c3ec852d1ff60ddc6cd400f8efe003a036c2b3221213ca007c06d001e298a036c78100da008c1d080ab05320b742b9429980da003c5378299262a2a1a14cc5a3137619f412d406d801e01b414c802304b61e0405585a3137610cc17d867d86ea2c040f2886b143d10ce01180ab0b4626ec1e286711c7e079457c431b891a4c0214cc00f15ed052e1d383ab033239b2036c00f078a1e84190877f04b619ac80e87a90d3a18c40f28345019615dc442400f801e21fc3a183c5064235b480e87a90d3a13f403686130296079401482b319be0c6c40c884f0102090c43581fb1422074473491328297003c03683c5203a1a7443f832119920d1406583310af615dc24685a31526199c3f59301062e0202036c3c50f52407427e8d6d001e1d143a18321048e19e403688fd208e102c793406da03a091c33c83c50f5213f46b6800f10fe1d0c7e1806d11f2284440c880710ba20bc0a581e503ea21ac4e4414b8abe0f141908cc916fe0d12036d01d048e0f1434e800f10fe0c841d0826502960d14065857b19b601b42488f050866360c03a80770d1a16d471a853521820a648d4414ba03a0f143d48fc30cf213f46b68743064200a40f7881910ba31dc0a580a10b61003e3a183c5203a1ea427e867d262a3f0c5ee800f1212170440c880710ba20f4681840b06ea4acc5808faf108919f63c083c50f76407434e887f06420e845dc80810cd61e0c583867d0af612342458bc10a5e18c46cb8d9523d12f0643f83c50f761e0c5838321203a1a7433e857b1a06052c8994bb98f7629948ce83a126692dfe1ba859c95f30dd4664487fa0e621fa557c37501bd226698a8a5c90ff1e842948c7a908b3e7c40fc08502a51d0e4b78e7b12ee1d0c4c98845103e2c040f2886b12c607d44c186670f060f544bd895f201e) (ReplayFast.packedGroup 6 0x131a0a5c34502e2251c32d862f0916394c4b8892f02961dac3b783a9062e110c03c8767042905561a28171128e196c317848b1ca625c4497814b075607044938155111907060f2892f068a0eac16e8923041e01e40aac1c102a9052e0b88947068a394c0f289710256255c49790f721be249c0a5892a87570794102820b12460b744934155914e05540c542dd837a0b744a943a9837a254c0f28171128e196c983820f124e248c16ec3811d6504ae497834502e2251c09582dd1bb6253c1a6c7e912e2443216ec12b125e1a7436b86cd129e252c16e87df12b61bd45e6893285bb04ac1a29131127d04ae0de895302560b741bd892285bb06f44a982dd06ee249a16ec345125e05c44a383ef012a1eda095c2dd006e00e41a6891f0752032c09543a9925e00ec01c836b06da0c9c2028b91206224ac81a838726750d3649783ef17360d16497893712660d341a28942869b00dc01e8ebe868b00e4256895b007632ec495834512460d3468f82dc869b0d1449184ad12b606f44a9803b007232ec1bb892b1a3e249a1a2c1bd12a60bee1bd80370076094c256895b007232ec641892703ca24ac49783d9006e00e41ab8fb7068909860b889470cc6376c4a74201807200f42c785cd061106f60b88781128d05c6130893b0f06254c18481710402253a0b8c639007600f40de837706f6249c4978923026a05c20dec2fb037a248a17dc03d00762d4c4a186390072320c17d8926837b06f401d8037007a0954100864d16a6192c17c894f1296250c37886c50ee224cc29c84ca85f704d449741bd837a080418441bd807600f40b8894f037a0d3449941bd85f6253c0de893e869b24bc3f1895b007600dc01e84c90c9a11b4780894a826b08441c383170cd2379c13a826d069a44fc8d88051026a209a1a6c66904220fb45794345819604ac48f4309895a256a17dc2610f0624ea16ec0b1124d0986499803b007200f432487771915080601d803d213505c65a98942825f0ca43c940a980aa30c40838af10f86027c1b08f90814b057406440a3852e0a3c0b0815709b601e203fc099115501f655280ec80f7170c6f0405982060dac1b6877b033e307a012c055004a00dc55f405580aa25ec16e8df280ab01547e0405787be23aa02ac0a512d6028c4b9807b00fa015c03f805500b225e40b8897b0f0e266c2058261154a3744320834c814702944b589730f0a266c3c4897b081609843e180a30152382c2c384ca814b0294202812e82e31e342bf83090f150296052812f80fe01f403d805900aa015c6f985c905ba25ec3c4878712f2266c54887c1163625fc4c586f10402263a053c15b00f102963e8878d014a02a44b785fb0b920b743de897b12fe1e242c285b102be16bc0538e391929029e2d785b102be05940978963014e260c71f8ccb041e4612053c4cf014e01fc03e807b00b2015405480570ea2263c5cf8171132e2b9c44a42dd8b9a1f42130c96f025e258c130898f05ba265c17d87df13360ddc1be896712be0fbc7ac86f50df6262c4c383fd0f6d0b7616e812f12c609844c783a9130608441b8835121ee0ea44c1878d025e258c05380a90ea625fc3508b931af6262a17dc2fb07de0b7217dc261131e029c0548d0b0f61098613082dd86ee259a130c30904c20df44af4261933609844b5840b025e258c18b837105ba265c1f787b885bb02940548eeb168217f4236897b0b7616844bb4261825e258c4b9807f00fa01ec02c805500ae347c9e089810ee904be097899306f60982097c07b00fa015c03f805500b204bc4bc89730f063c7a130c07b00fa015c03f805500b204bc9be8978825f0bec09781e506f63ac2097c05700fe016403e805500f6098444a812f12ce0b744cb922f068a260a1a6c0a30152132a1a2c05700fe016403e805500f6098444a82dd132e0d144c7865b0e2e18ca1a2c0a7015210ca16ec12f12ce1e044c9838100ae01fc02c807d00aa01ec1308895014e02a416e898f1efa3bac23686350d3a1d3437a834485bb0e0402b807f00b201f402a807b1e7a1dd40fa8eb0825f015c02c807b00fa01fc02a812f0eea098416e8997075622545ee83bf06a2032c207896e825f0b744cb83ab0196015c03f805900fa015403d8261112a028c052843720ca0dc41a6898f15e604bc077895e886f029c054865b131e10ce3508752881f028c0528371071204bc4af42dd881e0eac06580a3014a04bc4af82dd06a20e244b7440f86e20b741a843ab8756265c818896e8757098402b807f00b201f402a807b112a0d5c1df87a71a9a1a741238e53131d098605380a304c21e044c9837b0756095410f86590932028c0548f2a878b0dec12a43ab814e02a437887190ea2263a1d4c0a701521ffa1a6c0a701523ac40f28d0b0c610d163c2899a86131eec3e842ff8d8a24f217dc78113250aa698f86cd0c5e44d428093ac84c309843c08789132625ec154897285bb0fbc4b742a986f6015c02c807b00fa01fc02a87750486028c0548437099a11b423e89770af6029406580f31bee257a130c9730cb609844c780a7014602a475884cd03ca11b4685863484c319741bd899284b73e0417f41d9951a48b42124087817e021a0ccc8d50bed05c62718c710029054e130815309ba138c86f8c370029054e83587d4817f1e041a6815305f602fc12d817114de))) (q (q (ReplayFast.packedGroup 6 0x2a6081837906d900de01b812e810b00dc054405580aa021214cc055053101b602a806c8e4f01548234195806e01540ca471780aa37a236fc055006e2a3a037c055006e01ba36dc03700aa2e7236ac05516b50f9e01b805507cd1a4601b8055170d1a3601b805515e9046602a8037023119fe02a803711ad19f602a803716dd19c601b80551085178602a85e08c3700dc02a861a8c77015431d42c1806e0b02336c03700aa1cfa2f1c03700aa178a05bc03700aa02da335c03700aa3fca14dc0550535197602a88c68cab01549a2464d80aa4dea2f4c03700aa17a210cc0550431072e02a81ca8c8300dc5f9461780aa3502026c0550099168e02a803721f1118e01b805508c5168602a90368b3b01545f6458b80aa00dc65f4587806e21ba2a4c0370a91158e02a803717d514ee02a8037174514c602a8037228114be01b900089e700dc02a8e8489d300dc02a8654899700dc02a8df0898f015485d44ad80aa4292255c037209d129601b80551331126e01b896488eb00dc590447380aa2582221c0551e8110de02a8f70886701544c8442f80aa3ef2216c03700aa39e2207c0371d590ffe01b8e42878b015472b43b3806e3a621d5c03700aa3a6a1d4c03700aa26221d1c03700aa3bd21cac03712f90e2e01b805508e50dfe01b8f56868b00dc78e42fb806e01546f6400d806e0032163c0370ff10afe01b87fc857b00dc55b42b9806e015454e42b7806e0154410429d80aa00dc6684269806e01544044265806e015440b408b806e0154045424d80aa201a104c0551031019602a806483c7015440a41dd80aa2af20d8c055176d069e01b80551a5105ae02a80371021031602a8adc8157015456d40a58e4e283a03ec7830f0202ac03e80a504d205ac062869d0db60b2415e82c722da069c1a883570f2e0e2c562848b05f5069e3c1878123ce069c80e80ec834f1dfc5688baf017d03ae2029292818b05ac03e8e3f04120afc109820f014a1e04055877f017e03ac9309133091603140b3857701da1e441d18ee482d7029403e878101561dfc05f816b034e38fc07592612266123424580790e7605740af81590aee081407687910f323b941d98907085a204a0d3c07d014a05ac3c187810156069c899848d091618b401080790f221e642d1815d02be06c4667868c83631dfc05f80ed0816317404e91c9053a204c0f18a93043e0d9a0d3c07d014a05ac3c18781015609a43bf857b0ae6032c3c887950f32168c3198e73010636542da8ff1002a140c27481b3034e1f7400f8fd5089a03b45d48a1c82d71e04055816b036216d48998503279106c63c18781015600843ca87991bce06c495d857b199603143468db50b5d06c6246862d20c505ae3c080ab1c7e082c07592612266122c0ae888c81d7434431740a580fa1e0c3c080ab01d638fc0b5826511de1a3426e807903ba03d410580a502ba06c42d841dd8f061e04055807d01d605ac477868d09ba099471f834500f21dfc10a8c0721ea057c489894482d701f40758e3f0efe083c10982b904120b1455a824d180d01f63c1816b03ba0adc38e868d02d6077415b863d0de21dfc05f869100fa059465083bc80fb0adc378877f00fa02fa15bc1dd02d61e0c3c080ab06fe0adc34685af0d26449c1d4896c856f07740b582b7228e1e04055877f017e0dfc076840b1e0a41fc95d80f1165e39ca15bc6cb12721a546d182b70ee21e3c3b7437f8f0202ac870914702be16d43e6818920fd07760ee83ab0f061e043bf8a4b149a29245298f0315421e043c18a4b0efe293469280be83bb0eac3bf80bf0f02077453b8a31245a4af20eec77f017e17343c0816b01560dfc91a866d1aae30441ca831707aa07740288b8a86ff1dfc3c187810a760dfc076877f017e1e0417a82470efe02fc2e6878119ae1f0c3df84050f4e0efc1da933b1afe3aec02a8037048e187c32881f507ce273a1bfc77f170602fa0b5c3ab0efe1e0c3c084bb15520eac3c0877f0f0612ec05f837f02d62e0c6be416b8f061e04055877f078a01dc26e85b521ea05ac3468d970a621424577857b154603121e2c77f0f061e045cc84170832005440284e3244d0eae3c080ab07fe09a421787910ae63c140b585b50daa00821d4c01f20490d16297820f040a06c42d68079114e0322184c6e711190bee04993970efe22ac90083b485bb2d943d24261a12e29b452180f70d461882100c1ad11e9079e1938a0483831a6c29688c2820b29e453785ff020905be55289fa8177015401b8327154a36742058e0b202a23cc2908ded011602f405d885d0efa340c1d682a71da100763f1802307120f64595841b02de204c0e1801d003606f6072835282e30b8c0f3416f87b22aea0aac77b0b9a2d041b0858a829705cc255412b87de412478c40b1806e027c65989848073015459a8038807b007c7e3403b874e0eb40b78196807340ac85d4037837a254c0b88947006e24bc1a28039124e025417d8922806f376c01b4039816206f41bb8952806f253c499814b12860c24100893b006e00f42658539099211b4095803b04c2248c1a281bd12a600e42b9857b0b3e032c844891e825704ac4ab8171128e1bc438c87bf129617b4660403b925e06f44a9803b006e1dbc17c8317078a248a0a5c93302e2251c01b803d0cb6394c317846d02aa15941d5814b0a72) (ReplayFast.packedGroup 6 0x3932169c24300fa249c52f88f9144a0df450889ad092e4f0452b89fb05a6297418b892d048e1a749e089fb2242291c5c18a630fc61c6c3498da30ee124b607987a7077e09740f28e650af50b4e7b685470d6231ac79f8f9717b616fc1698616925717fc019867c924f01f452f837713c5226630f833986721e9a41ac00f13f5111e124832906cd06567dd8a630bfe01f452f83bf11f2284441a89e3227207948b388df113226b45a6837d032a27ec21b8327053a10242234195935a01f452f8a1106fa30cc5958357139241140c681950f0e1b8a491c1790b4122660f283bf019e097451b48358bfe187c2ff83cb079a23e48b3883517b6167241ace810c2e2fec2ce438b94b20c7c3ce807d14be298c18f901515c242e42af88f9106a08b449182b911323aa41c549239592298a41ac8f900fa297c531831f202a2b8485c8c830736157c14e82b904ca06c444c883516f21e9475484fb1956042a067ca250d6215840f288f9216e1e9c23e88cd174a0efc158934301960cf4302860313c619542528359019e28441c489ac923f3b3c8548cef0e91247637e847486ab008c3dd83871f8a08443fc835508da28dc39c935a821304241b48913833e30c206ec56d26860372485cb3f16f21cfa438c41504ca21c2483c7190edd02c65ae80b091df1a747f588d78f4e03d47f148d582e20ee2463c48d21be348a462c4710c39230e2bb857301e212342104345996617d43d287a9068a13dc26348bd89f61c9a44cc8f9146e170c0ee487f853a06c41bd8b8490df0e14738486b863e3ec242dc08b10c5211e0778af2908b0e4c6b5476388921d8c226483783e208a441b4843976627321cbc5bf072d20ee4f480d913650bce34a8c790ee10bc64a889e8847b08f411f82f105e6373a41bc58704a920a65da9024904b05841db48219dfa14ba40fc09f0571089611283668f9b13a40d847439e6a0e542fd45859f321132233c4670c5d124642c82b888d3034c06d8742881b054c20686cd155a1b4c07a8b330af6124400f80970f9d1036872815284bb0e2412e43c188d2297210ec73d1f422e7c8c38def0d9a2ab43698dc701ea025c21a8665267641c20a9cb9f02a60f7c10e873d1f42461c34e8918843b3c640af87cc82a72e7c10e8a5d02a6103410ec153043a01447d08b9f0b0a117478c87b702da1a741e08a83108e29d21e0c8210782207c4f5482193ea280c7a889fe8783194419083c1145a26d45398a6916e22b241c188971bd6428c14e847b03610f061e08383134e3d444d843c1933a3e0c5b89027053a217c1e0874b0ea61bec2a38a2887830f0412d440d944a29644f189fb0a8e1bec4ce87bf1636174c2e8840d053a0abc3a8885f04b516166f783bf0e7a3e842c2881508763b0c8f1923d1ddd10ee1f8843f0876433240fc9dd1d8e2f320a9c21d00a21cf45318fa10e7a37bc5cf8585102a041434e87b702a60fc421f843b219a490a10ec73d1f422e7c0f0821d103e28cc53c8a55193211b4531857b01e22ab40a990e32605087610e8a4e903f2e7c0f0881f13ba279c76389e112363da240fcb9f03c2047440f882118b61cf47d08dd52332161440a48218e7a3e845cf8a7514ca1b348c387d4903f207c5149197149631045ba81770baa1efc38188e30729207e40f83fb18b5207e37d873d1f422e7c8f08bcd0d3a461c80147d59f422e7c366881508ba19d41df8b1f091a2f140f29135040a136c2bd80cb01ce108c1a341e18b3e1f5439e8fa10f6e15dc8c383bf019607847618b8e83c30e4c6f78fa10f6e15cc2bb843f163e121c246850101ce1a6489a81e1247e09b240cc4af1a29205e1f780190f6d2056366862f091a2c7c22e438187023ffa175c24105d61c7c34a48118412218a21ec43d097520262e0873e900f1c0415c48058c8206c23a6c5c90e99200e0d890b105391ffe49a88028ffb027404c859887ab1dec1ea47f99f8a123404b47eb86f22b2a1a6c6d706991f9660f89ac8fc3019443e47dd911206c23ecc0930aed1f569778aac8fa3222c15c44b38966381a24bc0f3071a08441aa41c9892e4c040e4854c8f2f12343cb47b981ea48ac03c47b181e2062a3cfc9e320e227ea002c0050df642a43df400598461e7c58d819f04d2224415c86fb198e398c3d387a502fa0a9c27781dd000a13423cfc6fb0e960b3c3fa47998df63e043a5477395a21dca3cbc6d90c6d07c60f883cb200d1e561018c32892b1254532479394fa0ddc4f447918d520a6a3c7c2470f491e3653790d914f11dce3b98a7c8f072a245ee8a6a8f03087c0558bcf01651dfe1bb833e8ecf0f7c50d41138226032239dc6af0d5a06c216fc2df231508e66eb823913a516361058fb688eb1de41bd80b708ea348415b43d5999a163203ec73b00fa1e0c1ea8a468ccf343c1478e0d076e113440981c31b721f8403c428d851a01e21eac77f00fa1e0c6ea878107aa28dc52c8c3914490f5603e878114b21d9c3bf8783144a2c1c3c68a570cce0f544d68051233e35243cf89c88f1b01f43c08a59144a1dfc3c18b070ece17fc81e8b490de22aac3f247678efe1e0c03e8dd50f02278c3b38a59144a41f42518cf913591d9e03e87810efe1e0c6ea85810e991d5615f82b68e9b29645d68a2484a7094c12a82ab0b0d1d0e15e81b08e7f0a740d8473b80fa2842097c48d21bd)) (q (ReplayFast.packedGroup 6 0x1b8c71b416f82aa296c1f78f1900ea1edc22e801b01ea1f3c92b414b8f1228dc5318a470b02375460b8cf7183e31040a585f681833564531815514b6030452e83ef14b21bec0b789c9045243640e0c45d14ad05be0aa8a5b018229746ac8a6314b21bec0e08a571a3e05ba0e0c38702aa296c0608a5d1ab2298c52c86fb0bfe05bc10e805b146e079457e8a2482ab07045238679066223e40aa8a5703b62984169878f17ba425c25f83970a5217041df81e504ba1684371832711960dac0e781d483b7070452381db14ba300c0ff41db8382291c6af89fb1706446453141558382291c0aa8a6103b627ec5c181ff9ab2298a0edc15514c207045238bc31abe1f7c52e8c0314c5055630981c1148e0cc447c82d3072e05541218d1f13f60c9c7b683691196082442781ff03aa183c60282810b02076c11686e514b107567b6836903620c9c320873c82ab28944e482d30382291c0ea84270e62127c3bc8155064e298c4fd878109420fa224fc1c1148e10a4169839711f2232c39e89fb0f0226b439a86e3183e2b3424f8fb11ba621c23c0c3d90f420e249e08353146e14a461a473d88523db41b485e88e630e5c0e08a4711f21dec2c085590ab619041638731278227ec7b6836903611cc61698a47135a1b8c56680491f623c3478582b8884f070419482210c1e076c1b5877d05021e020eac9c905a60704523833103ca1cf4398822103aa0dac3be84270f031b8c2c093c113f51cc625f861311f21cc40fe8641109112fe35784be8e7b01f452f832713f60f647db8357135a1b8c496473183ca0b4c1cb88f91196382452c84a70d3a1a847298a5c894f10a43d287a70b820ac42f4442780fa07045238b8314c6297c4e4895d07d31e1452c43698d5e3ca20e0c78714c61e24198836914c20fa40e08a59026a32c44e443e99a220e5c33c88f914ae1e3c5ee90970b820ac40d885a1078313a45524369a13e07061b48a5d0cf20cc40e08ad71d96377420289fb0f3e09dc5768a571a3e1e244e491cf14b10da652e833114c2070433c8ddd124d07063c38a62828b1f6452b40c187de23aa00dc145127629840a2801b0382295c06088df13f50306169807d14be051400d8405126e2964060832713c64a3c1b4820b13921e1c65e86e283830b4c03e8a5f028a006c202893714b217fc0e089fb0182278c3c38a47064e25741b489c90dc6080c65e41c1828a237c00d41458036101449b8a5911f2298c0a282970382298458d8a5d0f823d7c5a286f10ba636ec34a816d0d3a1b143d38a570cfa0ac457d41cd9682291a0e0c07d126e0514061893f081a1fc20a2c93714b2006c2028a6313f61f5452b814514c21f041e08b9f084d051647c87c30ba617447b687d2803724dc52c88f9028a295c00d8a610382298c56483e913c607344fd8f1116e23db433e41cd852e40bc50841c1828a295c49b8a59003629842ff801f11f21e1c52381c11b9e1bc4398871b21b2190c80b818d14ba129c5ec878083831e1c523814514ae24dc52c801b14c217fc0e081cd11f227ec193877d0c8210dc4a341958d6237ac0ca87a687d32b2447c8fc3001e35b44fd867d0ba63d7a00dc93b14c624dc52c893f14ba392c4fd8dcf1a4625148b783e9003505160e0893714b2252c4a189fb028a278c1058787148e23bc39e894794ba089c50848ef8d9a251a39eca6111de18d42368c9914490516508873d044e29840a28a5c9287007c03e8a5f1a4625141df81831fd6139c246834f128618d24a5c937003e01f452f87d513f6373c6918945077e060c00d8feb09ce45bc03b834f1b7e250e65389e28fab298c4a18a61161a1f544a3c20b275a12345e247d594c6250c5308937074201f452f89e30faa28424a1c07d14be24dc52c88f9001e278c5b88ac9112e0a7421b8a5d0d8a2db497c89c88fa73c4433e41c18fa6070249fcb9f14211f4e37885c90fa61efc53141c1926e296400f8dcf038227ec0ef8943127e17243c38dfc927f01f453089fb148e24fc349800f0a5a278c7fd8c2c928727ec2e4893b1bf924fe34e89fb14c21e9c80e83bf13c60d445088389070e26b48db89c892771cf450849378f0a24da49cc7891ba924de49d8a631aee298c49b8a6100fa24e44fd8b8312771e2452349399b9e0a5c0618719206a1fc249bc6390cf223e448989fb1b9e348c7af8d110de21c641df85d10f8229743d387a908221adc35c880892270c9c20582d311f236742e985d1202a19b429d48df883628423b4cfc303ea06c420f852f22711d2e0cd8912869f419c2468635069e15ea324c04901c103162518607049e2da432487070189199607c86648a0f4d5c67f869f17ae1a0c3a588df22ce1da439b44e7a6f2139a26bce0b0a6e03fc055414f863e4052053c7c105ae141a051c295051e028c00a84d7029e029a3eec07d15c2297a283c6850d0e183427785190fba134227fc50709fd068620b81a09267291c4d686e31ab524be18b8387089524b60659088924f1d1447c8a5b15ae1a846a68ba726e21d240be82ad09ea16823ecc13513911dc63d088f90a520d12148c8dd05210f5e59887d884333e0c14e821885a701f452f82d306f62722169c9270f420b4c51b85290ee2295c1088a110f521e941df869d227e0f5c31a477185a628dc3d08529124e0dc43d483bf19c615a42b780cb258e) (q (ReplayFast.packedGroup 6 0x1c143e084f10d1625a48eb82db08be1344445847280af002c53080550296291c02c8a37006e278c02b8cf314b5052e523800b14c201540a58a5b19862294531414b94ba01540058a61029622945318dd50069052e02c8a37148e19dc2c0800b14c201541ef83a1006e278c47c874b034e2bfc53187df161e295c86c864d05b60ae202cc00b14c218e420680588183191432586090951016603e8a5f006e278c0058a6100aa2e7c52e8639114a296c3038a630df60e8447c831f06ee2f8c02c87bf1636174c2e88411011634ac5128919109e3b7435281fb053501560058a610c7200dc02a8a57144a030451b815314b62e7c9d58a5c8183015452b8a2508fa01f452f85ff13f600dc4f188f915fa07dc0f780c1101620341ff83c50ad103062ff8afd03ea11f4060804b07064d4c31186da818317fc57e81ef03ee2e9423e84cd099213dc24e856308d216f436d856c80db11f42ff854715fa37ac0fa81f703de1b7c266861b078a447202cc5ff0de6141a02ac00b14c249e4512803713f63b0c1218a6300b2002c530805514b648cc334889716e22b2452e808b0df6151c4318df480b327ec0058a610c7200dc93c815314b601567178a62801700dc4f18835006e278c47c805514c635b4564800b14ae3f0c688867c80170154531806d0ba601f40058a5d00b228dc5128ac9006e278c6b682d314be23e49b482b901821f04202814b139219a40aa8a5b072e37ec0ee415580361b14780848b091a139c0ad889e82970ae411481f1106e192c0ee84c1009216fc0a2c3950bf90316318876f062e0852060c03713c60c7c03e8a5f0de21ef4382928f14b6272436283170cd21d1a036c055144a298c564803713c635b416988f9013e388c3ee831f05721e740ee405585a600dc4f188f90f0e291c03680550ab615642e585cf0b0602ac641405580da0b4c3c38a47006e278c47c80550182296c51280c519f90156523855b0ab223e44d689331a863bdc02a8229045a02ac32091031e1503060058a5d0e36016451b803713c60c7c3c38a4708361f8c16988f9144a072c2368d9b0ae615ec1df813d0ccd01b601b89e300160c7c52e8787148e106c31c8e0914b61d341134059828a00dc4f185bb00b2157c47c87a9079603040368580828b16ec3d284fb225601b63c382d30c7200dc1c589e2801700dc4f1800b146e1e842948059217223e45a6809b0a7a07740d8806d018234ac1ff40c18efa15ac305860908d101b637e846280b306e43d4400b806e278c18f803713c601f41698059048603046b688f90a7a05141a087a90f4e0cfc2df86b100da078c0d8877d105a21340054145806e278c29e8d6d0dfe1bf447c814b0d6e1e8c0a2414b806e278c29e824311f21e942df861717b628920a2c1dd08c5030602c8243006e278c45480cf0a7a35b406040cf8a8a3d6a060c2d311f2185c16782d1040d01661d089c900fa297c01b89e305a623e418f91cf0452399c0f8836706d6296c52b819b0036069c6958be30c121764279869d0d6e078c15f80b3016a122c954403780fa297c47c80c114c20b4c0a58a59028a0e8401b8a5d019e4f044d68155139208a402c878714c6344456486fb18b62f8c325821b0ef218fc05bc0ff0995016611489ad00fa297c47c8a470dc6065405b8059034d0556067803714ba05140a58a59018229840aa8a5b0ff207546194195959a0db43bc877b06520cac1ea822f085210ca067c03714ba05141d0814b14b20304530807d14be0b4c47c8a370a52033c52b8d1f139208a40ca8787148e16043c080b71b1610a40d3836c832b08a4530807d14be23e45318d11159242c462d87a9013621fc10d875c806f05140aa8a5b006e1c6c3c3841b039a291c1138581003a17243f240378e8a05141ec83a1029629640608a6105a6055452d833111f2298c6888ac926d20a7415c82b7032a006c9e089ad039a1bc438e863d1a5606845538d1b02c2209c22a89c9058e00dc1148150839b055452d801b028a073487081db15821b1407a81ce83b70f6434986950a4613840518093154e46cc1a9419594c228dc2948bf10f5205be15a8867112622b41e7806102f205d40b786be828b052c52c89fb032a29740ed8a631a222b240a241db832a27ec19380c114c23db40aa88f90f0e076c51b85290b0202bc89587a5201a0f1c45e41db832a29743c38a470fc627ec193814b14b2030453082d302aa296c00d81db173626b43718acd06d61014114892f1391076e38d83ed21ee0fac5618ac109fe0d220cac9fb064e03040a58a5914c201f452f82d302aa296c47c81951c96295c5318787148e0d544e48acb12ba02dc204891c819f033c5a141d583ca2d0c52b41cf87b20d5c1a98387042d07361ec815514b60684691902f154e0a540518ce102ae36e20a2c14b14b20304530807d14be23e47b692f90fa605120b7c56f08fa06620a5c78502aa296c0a58a5d0e3218e40608a610662298c48989fb07b21e246ea81cd0ee23d7c20293c1205e2a9c0518d1b1b721a4c4138075100203d43e7925e829718e4060816f0a521e140a5416f8f0a055452d801b0e8a18e40608a6100fa0b4c531891313f64f043c48a471baa07343718c0112661014378821f205e2a9c69880a3185a1a4c31387e68183030440b815514b603046ac8a63025605bc51b8789148e) (ReplayFast.packedGroup 6 0x2a271c4e30015176e2ed800a89ab135400544e589ca002a26ec4dd00150e2e3bc838a80bb01742f0404d961201323acc74525d509863098260829f0ddc0a74225882208921ccc7a10731168e84985a28e9b4cac29f474b874249f239ecb1d0a0d0c161828506897319a425c4575870a2e5a234c02708d101fe2ba807e8cd700ac335465580461fca280c0290ca9060628081808a2b0e1c28a47358da24cb2333c0230ccd1cc643a84e68e37389c27946ffa556109a37ecc75094d1bce7ca80ec8dc748e405f46df971a1612232c46522ad1a966208b750b8216fc29e809f11c60e8a2d7c5af00151a1e607800a8b6f16dc005416982d22a1233fc5bb19010dce3b7876b061e148a10bc0f507690106020837281d301e40749257021e085a03ec07d1df519de03e87928ceb01f4907423980fa08e216fc07d05bd19ce03e87828cdf01f48ea41e780fa079a14cc07d0531041603e81048cdb01f479d466780fa1d62047c07d011d193603e92368c7f01f48b9461980fa30b22f2c07d18a9176603e926c8b9f01f486145ab80fa478a2d4c07d230d169603e85a4873f01f41cf458980fa274a2c2c07d1219160e03e8a1a8b0301f43f8454580fa29f21cec07d073914fe03e8a828a5301f43f6452380fa1fba283c07d151113ce03e8a2e89e301f42d444e780fa2942270c07d0b55129e03e8a40894301f44f6449f80fa26da248c07d0f1511ce03e867488c701f453a445f80fa19ba213c07d14d50fae03e867284df09bc1c9805087d3080c99743d5a70e002a1e7c22d1a562d4c28f8714876b40942bd438b8c0618142f4437f80fa43bc50d40a38d2a028c349437381c603221b7c71506db09a4460436394a6466c2c44355943e3a543e043498b0a114217dc5d10cd9005e00b8a2c85a70dcc18f8c830a6e21ac168c2210ea9077e1f38c00838f077c1b141398272071a167c4910505089e05f80238046002a10ecfdb0015059e0b3800a840f419c1b741ff801601f42e487670f6e243c2d840ed81da281205fc0bf1515076e82e88aa83ab215c44482830e6e1a1a0e0c1f51d020e0419f81790c75069e84a81e282e71b1434a86931b4644b20b1ccb31c3206c20abd0dd1a8d045e5a283270176001c17d40fd8eee18642b640c5850a00ea02bc0f324410036006882280ab058c24040379c561eda00dc325057d002e508800b14b205cc02a8a61006e278c169814f00aa298401b89e3003635b447c8a5b072e37ec0ee8d11006b06542e882b8803700dc4f1805514c2002c52c8057001e27ec47c86790f0a298c6b681a714ba070406287a7077e0f2c10481dd117e006c56081cd01fa2bac14a81d505720e8c29d850d169604742028035002a06dc0ab81b50f12045a0eac00b14b200dc4f1805514c20b4c3c2814f14c503f6005805514c2296433c803713c61e1453181a7038223e46b680c50f4e0f2c10488bf039a03f449c809e839b174c56787be81fb006c347800b14b200dc4f1805514c2003c4fd8785034e297436488f9038235b453180c50f4e0f2c0ee81cd0a5219e415c83a30a76143408e84051ff63954776401b80aa2984169800b14b200dc4f1800f13f61e1453180c50f4e0efc0e685290036069c52e87190cf21a4c34a80a30fba0c7c80a853b080a0eda062c055039a14a400d803713c629840058a59001e27ec3c281a714ba1c64870869d0d2603f47e18a570cb6368c06240fd806e278c02a8a6105a6002c52c8057001e27ec3c28a63034e297438c869d0d260734294801b0d2a1f740518d130f4607046b6867911f2078c0ee872710a6075415c853b0a1a2d2c2028ce1036e315c0da81f503de03f41188c8283ab00dc4f1805514c20b4c0058a590f0a069c52e87190d26298c18e89c903ea3a7a0e6c1c10016296401b89e300aa298416987851ada298c47c8b5d0f4a1ea447d82b503ba053c15c41c18016296402a8a610f0a16fc3d284f7127217d20d3c05514c23dbc0d38a630ba60154530803713c614f48138d6d11f2200a0d3ca631a2201545308a63013e00dc4f1853d1ada23e40d3837f03ba16fc2fa41a794c6409c40f419582d61efa0b9c78514c505860f78641094d054e68882b880af002c52c8789001629643c285e480ab054c01b89e300fa297c1bb831f0016296402b878514c6144402a8a4719ee36744fd83df0f4223e452e8c2314b605842af845d14ae05cc3db8f190d3a05b40ca837f0bf61d2438082b9072a19fc2ad8c1e832b018c0fb85c70686187c41088a082e70ddc18f851119ee310475385f70a8a14fc15c829d1a6e05cc1bf863b03ee34120b9cae502e60d020b0c057001629643c28a631846296c02a8a4719ee36744fd83df11f228dc2c08085038105561bf87170bf5054e0058a590f0a298c02b8d9d1abe27ea0a5c44d08921fa40b840599d6e00ea02bc00b14b201543c28dd480ab002c71840359a460edc1da8161052a3382005c07d14be00dc4f188f90016298402a83df00b228dc02b840508360684531850d063e0ddc548836714b608b411780350ba612b49c283ab2146070201ac40507be23ac01a40578016298402b8059146e01541ef803713c61e1c6af8a6314ba1bec3df8a630df634ac1da827711f2174c2e8814b02a6191411784ad270a0eac70b82ae82a717fc0e0414b94b6181c53185d114b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56408d86c51fd61b341bb80230cea108c0e2886506e2207c38d411b861608e40ac8377004627c421184550cea0dc47628e770dce0dd408d85d913b2102c3e187891235046e0e28669034206cc16a878915d212d408d8783028506ce0d581b30b610dd60ac8423047219d41bb802306163b144f88e7706e20dd43c485a486eb1b9c0e286d9062e008c4f883750b3e200a1bad2ef0dcd0c2e185871b02b20ddc01189f106e219d42118405081627641ba85d98dce07141ee876286eb1a745e68864861705641bb80230f8227c20acc455047219d41b884a106ea056436b86e70a0e127c18581a10803003c076430b838a0c5c34e8fca82b3008c2508375093e115434e82390cea0dc4359852902b2070c0e280151fd60c2c28387a70bb20efc0d0844a82b31acc01185290a0e14fc37184a108aa08e433a837108020c2c00a8813089a056420580ed07ba437c7f585030cee308c2e485ae82b33b2c3e185450b9205647f548138d3a0684229d01d01d910062298451059210140d087c3080217240c185b082b305642d8474f9f1a16ba359c0230dc61b3433b87730a7e07fe6ee87bf03fe03b222ac023103a13cc359867506e211547f586cd0a52138c10e800b2392204a22ac6b3103a14fc25083750dc619d41b886770ee61d3c2838ced08c6308c40e84548e9f14fc2a3849f164a07143e086e10d3a0dcc17c874e903b1acc34e867506e2108c1bb8865103a071438d881f0d9a3b145e6481f8a8e27bc294875305f235d240ec6b310ca0ddc34e8feb1d8a2f3438d480d87e621123fbc4e30b5d1ace34e86d70dce1b6436280230dc619dc0b682390cea0c5c359842306ee0df44f7880d0f121fda406c675038a1b8c1b8880393c220065a08b83080a276486f84488fef23844f38e77072e1e9c73192fb1a220a9c1d146b386e212841ba849f038a0dcc23287891522118a1b9c4050816112486f80ec836f00543348565061a0dcc4b8854c8327057c2d84155880a151c3f98c4116ea06dc0bb819308920be43a987510d6a1acc38181548fe7174c2e887bd0ea20abc7c0885b04b51fc60af87b08fdf13742d747178df6190c3be8c5b0aaa154c2ab851d0ba608aa214c4e30d250376211811d10ca1bf40c885530df63b3c38184291ea630c42a982b706ee041c4168883158e03720c8d03b0b9a151c79a8b7516a2175461881910e2e2a541ca47ed8b021eca3f2c42309420dd424f47dd966e2a1a3cfc1a1076d1d9e672872582ce16c233dc05104e51836024837904a912a630684a88c9b104414e44a98c1e11a218dc669062e0c6c317434d86a60d5c108839e8123024411341bd9852139a048c34d0a8a06f40488789094e139c16f85530efa19ec3df42998a7e15143c4829884df0c5c137864688cb0b7c3e1430d8cbe1c9411b830d0cb21dbc232862e869b0d342c144678f76431c2c0879f0cd233942d8816708ce16ba1a6c69d09522ef4326842701220d342a284a708c612a468f84a10a0e1ab43578585217207745488ac91a22104415c44a980fa2a940764419952215121a6c5890ece1512048c64d084e151434e8583069a141c254809101da106423185070fbe04d43ee47df9962162220cc0ed0a0e25c420c80970fbb003c25044198cb625c407687bb0f12139c761888d260e371c87d8371201e127a048c34d0a0e12a42c1864d084e1a7404887890a8a1614273823b1a3e077c250423b92e2196c3e790df1ca61f7420c84170aca08ec54f852519ea10e43b547dd8cb6394c6ae87cf0ffe0edc0ad888c81230d3428384a90c9a109c2a2807d08c61f7404885888fbb1a7433487cf19ca059c3ecc7bf0faf17242d8427784ee40ba167c2d7059d1f3e245862e869b160c34e8bbd0b06151432684270f9e118c1a6853f0fab377407647cf8b06193421385450d3a1ebc3f487b70a7e0fbc58f848d0af61f3c24f8e2509e6360427347cf8a8a047404185b10f3f172469247938cbe207222ac78905bd0cae0b380c8865303e43c9429985be0a2e61180be837b160c0f3869d063e12841ec87b7063e1284326842705160e241ec8d1f0d3a16340de929f091218bc2c485450a0e12a400e879f017d0a2e14c864d084e079c18f84a11a3e16241ec832b065215142c2869d16c6141c2548023017e1f543e785c10e760af422a828b076e002c2d8852d03410a2e0af8167041636fc1458fd28fab008c05f85c90b621e7c0af888c8f9f0c7c2c283448f3f196c3b3429983ce0c7c25083d9094e193418f84a106560ca424f84270a8a008c05f879f0f12118c69285d30ba22a442028411076e0a6407c8455215a059a3cfc4e705be3e2a3cec4cf0b5d1e4e1dd84bd038d1d9e658846281332d1415c407f8132071c03f464d8c261d9c326869d0b061e2e3f487ae8f0f1fa43fb40d78b7a035a3c1c5af25ae002a3c0ce51199e486c2d84771949e29343508a528ecf151429f869f084d12a62a286a10a7d08ae2548881110e0b1c11582688ebb181c3838b128717041c16343038eee0e2a08cc2fd0231096e12d830280bb017c02e42618cf20982338c5cd0fad0bbe3bc82ee8b6b128c33840a39292028a002c6a10009002e2da800a8b6316c400545e1a62e002a0aec15d0015137e26f800a8b5b16b4005415982b2002a0afc15f001505960b2800a89b3136400545df8bbe) (ReplayFast.packedGroup 6 0x14f40ee43d1859614fa1adc703100d0b2e8588d11100e1efa073c5071ada14fc08e82cb0ba6174407342cb8a7e04740dbd0b11a221efc380839481cf42c41ca40dd8fca04741bb802313e20b2c4f7871b07a2278448d80dd10ca31045ba87c30b82104420985d5072903761bb835b13b20b2c07380dd077e08e401180070fca19d41b88317089206846518565002a06dc11b901f119e191a224c23901ce198c33a831706ee0f4448d80dd077e001c1b887230ede14e42518d190891128e1bb83d11236008c60e89f088531cb421443d18f12039a1adc377004627c40738b8306b50b2e1bb802313e2001c3f2867505960f442518aa517063b140f08730894716a44ec43d186ee1f9437e82cb10ca008c4f880e7023a1c6c0c8835b8f121cc2165c675041f001c3c540e781ba0ddc01189f113ce039c4328ec7041e1bfc7dd8377169e2d641338e4b06b601741e887c510ce14742e9829c841f0ddc01189f101ce3b1c06e83bf0fca19d41b8820f059601e40e284a30f821014294844c8947128c33b80dd06730efc22e42cb86ee008c4f880e71d8e279c16583390ced0b2e1bb802313e2039c4328ec713ce03741df88e11a56392c9b487c113b210141ad84131a461914325839b056e182424c82bf0166122426d846a841f08e41bb802313e2039c76380dd077e001c33a8311041e0b2c2518677051e408a251c377004627c40738ec70672279a073c377004627c44f380e70cee3aec19cc4b523ad039e11c8377004627c406e87e50cea1d14003811d048619e419c86ff0cd21e2c4f78ac91a224da414e880b009615f437e87cf1e02339438d80e708da13242518e7f0e6115f613488b5053a16ec5f882b502de1afc7b68375872a437219cc377004627c406e87e50cea2384003811d173e27bc30a8c611592344414e837506721bc486c84b586b61f021bac7a515f6170415883a28673238435e81b102da0f244ec827f8d26438426e807881bb0ddc470802313e219d413f83390dfe03744f38ec70e221c3c5cf89ef0c2a1e9c3d48d110d7a202206ec3390dfe09fc06e823906ee008c4f887e5048619d438d84b510ca3b14381870106e912d619c86ff06ee08e433a800704fe1bc43c3831d13de2f74349867688ab1e9c3d48d110d7a170433e4375823a151c1ba81e113c2246c67b874286eb23844f783738d62056219cc27f04720ddc01189f1067219a432f8ec68673037413f837711c208e401189f1000e1f9408e867506e20ce44328ec51d8e1c0c40a879313de18bc38d848d00f205b40e2881f0d6e1ae468883a286731f9406e80070f9e08e467280e704fe1bc41bb802313e219d41b883170ede14e42bd8e7f091a278448d8d1910010c2e3e7876684ff0ddc01189f1000e19d455289d904fe2ef44f7427f86ee08e401189f1154a2764470800704861e9c3d487c10f7e34442e084110b9217442f6829d0fe61cec2d889eb0cee046e0b2863d014503761bb827f004627c408d8ec70f12037208dc37704fe046c4f7802313e22a944ec8007004616a206ec27f06ee278401189f1123603743df42d595e233dc15c427f8dfa0ddc00386750f1602bc4f7411b815e1bf2008c7bf04fe17d2003c2d504720ddc01189f10cea1f94008830b13de238408d86ff0e361a7412187a50f4e424c5f885c10dfa0ce4236847106e62b0433b9097056214042d081e3000e30145c1881a86e703c42bd43398c3a189430282b10a010b56011867504721f94008830b0a0e1a7416a8bf10df90b5633a82390fca0044371833906e2046c18b82d50d922b040e280f106e61f0c2e485af1e0a15f216ac2d502361bfc34e8d9f0ced0cee208841307450ce633a82390fca00441858507062e12842c2869d06721f8c3718bf1094e167c273833b06e21b2456081c506e6119219cc67504721f94008831706e20ce401186c915821b8c0e2884503060dcc3eb87c28673046c33b867504721f94008830b0a0e12842c286ff1ffa129c2cf84e70046077c37142d5804619d411c87e502360044250808f0dfe11b418585070d3a0ce42cf82d5158219b444c433989ce1b8c33a82390fca0044250830b0a0e161419c81c515820cee0ef8676867319d43f2801106e21b8c16f8339183a1d8a19cc67504721f94008830b0a0e1a7468b430b862e2c8c3f4880c85ab03c42be41b38f12118a008c1b30236004437f869d0cea0b543bb830b06720784047861c86730044279853f00461b8c34e877317990c2e0d980230236004418542d58366008c08d8011061619d400881b3023613cc250831f0dfe1a743be866d03c21bf404782d486171e242f24293802a0a4c8b042d586763a720d9c01100461b8c273853f2162175467b801100461b8c11c824302361bfc25084e7036614fc34e829d10be0b54185861f0ea607dc12d430b823a19b4556816d072a0b7c2fd42d5802213cc2a3853e836714fc34e850719ee42c419c853f0baa1a74312850709e61a7423d8fc3053a16143d581b081c7057c44e818b01c61394005401186e219d411c824306ee238408d811d004627c437f88650e3606cc34e8bcd1d8a00440aa8547168234443e187310d22078440586fd009611f426641b38e360ddc4708239004627c408d88650dfe1a7412189ef02b3151c5e687530e0631ac2e085bf0c2e0ab43d3411b8d3a)) (q (ReplayFast.packedGroup 6 0x103c9c245df94d216465338c031491153e50f8e8d25e111fe762891b0f7d116658881b08843405429d410998ba001c9b68b45141a042450743f9947a180451c43f585720a740ee863b08fe37aa0c4cb8903110db62a9808482130424690832386da1c4a190c3b30ef90b3e46585e88593057c8744129947e29ec534860102510b160c98b248577187c57e8016825304a43be801715fa0cdc0f641298c3e07dc0f78129031228ac5d28a3c8313308c76586f52152067c1674129890a28fa06ac27b240900de01180368187215c0d84037806e27cc50f83f513b619d4040832101aa030c36b866903121edc1df833f03ca4c7c2059240818703542c08e13059100de50580d5218e160415d8a150dae287c1fa89db11d219d406187b7142e49048678ac90fea34944b482db033e123415b849d006d033606680ff025100de01b801b8646006a15dc0d50dae25c486d41898cb61b5c3e78f3d12e21edc21082c50c8e060c2a7893d0e3216c42c8852b0cb1035601180d4827b07bc31040c3818618fc2c040d5943e0fd409e80d50276172439587c2827b287c06a83f50276177c343813d01860a542c0864b0d8e137486d413d81aa0fd409d85c90f1248d209dc70f0b6216bc2cf86e281ab03543598a1e81ab035422c83f521921b1c3db83bf03120fe466e82bb058a1a642bd8573019613c409d813d15861d5c13a8ec3247a276433a83468d67035436984f108b21acc2bd8f050b5e17246d846b387ea19d4369857101e22c8c6d8891b22e20c8401b40d588b2035431fc6c70f6e433c0c3c4dd0236002a06aca1f07ea11643988b230d6603542bb857b09e23c1435f8c650b5e061c0b281670b22172447a80c70c7e48d4331874881ab1cc435983bf07ea032c33a80d48e9308d432c474389e2020c35f85728e63057c35f857b0ae603c427844598e62160422c87b30f5e0624556445987ea1162398c5810186287c164cda105911cb616f8c228e3b27944f4838f1b3d06260c481830e3715ec782800a8d333c1434c470f9e2a16ba37fc5731186123431390da8dfb340441446e3810641fa323c18903061afc2bd42cf859e2bb21fac0230c8e0fd489083e521190fd601186e30c8e0fd41f2872b09ba47e42d746e38c8e0f9437187890e5646f2371c4f10da71a442bb46bf801639442d846b38fda2c8c3db46918f061e042b946478046191c3db8fa70d8e1602323c02307ee284c50b87b30f6e180434e861d08da191a33bc7cb0b921e72323c57b01ea191a330cf050f05192e31e90a08c8f2c8c2c045f989e215da2f1c7bb0e561e6a2eccb9f076a1eec34e85a9262116e6647848d239915465098ebd0c39153e03c857703121eda24dc07700ea3c6455683df03010ed61da849b163e1f0c3e08b410b9216bc26e92b50f12135224dc49b0f8514b60058ae30771137e3db8f190da6057c10e852d0342198224dc5c90b9a16bc2d8849b09aa1e2492844d587623b2c526449b9e3211748dc43b58f76160459782c98f5e1ecc16485af0b622b7c6a5403f8b52068420b8d35086a0ed42788577007e081c04185b10a5a002a1dac6870b5e16c426a84df02be081c3928b2520c20ed2249c6890d0a1c2c268420fa1da024a088c4dd0d31039e1ec84291a26068400a8165076d0376378853f0ee61bec2298462800f008c37180dd000e1bc4088806985be1efa003c0dd02220b7c01186e301ce001c11c867500d219dc107807d0f7d083e25087870a0e139c2c281de80d3008c06e867501ce2e7c283811105be1b8c27384a10b0a001c3f2811d047201a433486ff212632cc7e1833b1681080618e86928223008c08841ff81560adc65d88330215044606e867504721f9400380e703fe1e242318b9f0a0e1b8c2508585022201a433486ff1592424c6b693691a220ae47e181dc836b13943494069862e01a43b74111973e141c31e871d001e070c08880ed0342177c0da4069973e141c18b84a11b46080403a854b08020c5c0d08db90c7a1d6c03442019b464c043ad869283ff1e2406e84a103fe03b400780dd01ce19d4107850683ff0374073867503fe357c28341ff8dc6037423180e7012219dc2508007047207fc213866903fe109c69285c90f4a16ec18584a683ff181c44c41ad89ba4e820c0c42909ba3f1c00585af035a0a4a073c0230dc6039c06e853f000e1f9433a8181094e16a43db8b1f0faa15140f084dd0d26002c10085ae8303126c01180e7000e08e433a818101ce008c37180dd0a7e13cc33b8773261607fc21341818abe16a4214854f0f6e2c7c1f884dd0a163f1c0c091250925126e01186e301ce037429f8007093616a407644c989c6068225ac7f30f81128e2de85b907a60934434449b81ba392c23144498b7230942b740e78046039a1edcd2b0c8a190c11785e284db42c43df849b0f810816102823504d90f461028311846a2f3a147c31107b60a3c2a840e78dc6037429f84a10fca039c1e885d30ba2112485882b8889319d400380dd0942141c37187e501ce0f44224853f09e6151c2c287490d6e1ae46b681dc836b05940da44539a26252434984e309ca13740d0801521be2092224c5d30b9214fc378877306b61a4c27184dd089231ec07680a30342227a224c5850b8216fc2d881dd01461ae422943d18a7e13cc2a385070b0a35b42fc85bf07a2) (ReplayFast.packedGroup 6 0x2a9c817933b206203d417885c9060e16ba178cdc5184624144d982890f1229346c68cf90ab2156c4ac82cb058308841634289a56a335c6464267939e1bd43e58bd70d3e409c5e68288831304ec1d080171b8a00ac3d0839d031224245348a7b13a227ac8c48ab103ea1e420c4c01702760e846e2802b04ce0f9414081910ba617440c48e8f14ce26bc4f289cb0f82036447684110f5a18fa0c4c1891d8a0e3c4f4871d137a265485886830c3e1a140f981eb111d06260c489cf0bd626ca133c017027600ac1ef826708fe16443db81470d3a273c4d98a4d1d0217343bb8c1e84cf099c1f08a6684cf0ed4202802b07be1edc0a3869d1a0214b44e789e91cc2020c5fb420d9d8e2f8c4f341c18766070202cce4b011a382c193840b00b101765b989fd134627fc37d826721b2017425680d707e9062634f8b110311064614080070f42308c4d989e9063e14448168c4525220ac425182c08253001c1408a6913d629cc0a783a6821328fc4fb8e4b1ac1016e15884a280331fdc2d881650029005e084802b09c2006400b8387006210c42e485cd028200ac40b84b6806300ac1f7805b06522e4200bc1090032005c21885cd02821e2495a8581248a2a9428740178056042400c828109c20e8409081290f120bc425b80310b92005a094d3331e9205042e68f8b0321005e00b820d14d226d409492910db508366118c4114ce186c4d94031806208340a386f51d4108365348601090900c65338a2b1076233200cc10900620064106933300da2a9437d8439232e1d2a21cc8170055083600c810909c21e2425b85c924f901164fe89f7174a27d200cc02b00620e1c0848051008a2e4407c8b5f154e10e4106801901cd083622f91b104e501b68b892488063090c0848051027601b499980310d3a137c22f820c88772a943a587bd23ed08360158def08761eda018c0310df6392c10644df821201b4999813b048618e4018869d00561edc124c49b163d00c662e8007046646648b890a91f06023447982b7049200c208ac1150b6d01b6084813b0f120a0427084b70b921d2c82089fd140627644fb806d13e912de2d785b1096e4a721a5c431069645c209dc02b07be137c0c98f18821300ac084840d0f1204ea330ca030697102c1da413b89e204ec0e3c5730cc215da09dc4f100560f7c26f870e821304ec08484f10aee1a442d485730dfa15da09dc109038e0d2c09d8430869716a434e834b07c3308c09dc5c90275071e5348a7b076a10142058a0300560f7c2d4869d1b3e11b445d857a8213071c1218109086217741da87f3028e3852084c02b0b52205c34e92b502121d620e3c02b070e0fbc1da84050816280c619902f1672071c17183e087cb0f9451c4675805619961f78be08c9729ec5398cb113a1160651f8a3b0f8e2c6a2b6c2db10dd15464f48ddd13b1034e069856c8a4311f40f680d38daa034c29744678f42034c5aa834105620f4a1f2ca3d13be04848bc436f947a1f1c76541478cee308a084cc231d96172420285af1c721ba2052c08126c627f461d8c208057008c015404587ca22741018664806f28ec4e291d1008a2f8a015c03700560294084836f028e27cc761866924650c3617f830d11a5051e3638fa70552051c6c841098212160a1b7c02b014a1b1c0c380a500561b1c86d43378a420dba152c3bf0979042650f8037054a19d41408109066e1cac62e8a0d1426276c4f98a150bfe0d9c6698b71159212b219bc109006e0a9433a8281014a00ac5068a1313b6285418f83370822104c1d3c5ff15922e243be840f05710cde36387c10f861bc42e481b512921c92084c037054a00ac05286790e8a18e419b872b0f12042219bc0a500561b1c38c869309ba06d408d8d131292433c1db8b470e490a96052802b006e0a9419b8a0d0e5623a450989f3142a17fc19393690f861df42e885cd0ba615542ab84ad03fe0df404643378d8e2d8a152c02b014a1b1c38c8ff9028f13749d640a58b06285c0a380a50c0e1e2450a4147943e029430382a5142a051c395877900561b5c9b68db10d0245c43db83bf074d051e01586d716c619d44ed86d71e7a079460c8fc8814b287c01582a50dae02940a3923513b62854920831f0e561df4233821b1381051e15280a500561b5c50a8cb116da2702052c337054a02943c48a0f028e276a052c02b0dae1e240528b631b610cde01b8a0c854b0a9450f41d783ae2c443008b8907fe1df4192866b0ada0cdc8bf41f38c021aac0f942a5854a48d450982a5006e28344748d1106da1e2450741f383e6187a152c0370ba2174c1528cd711d2283450b8a150e0a475c1af924088b3103c3be435f895a4442152c7890149075e5f284588057160c0eb85811c2600ac0eb8581143e00dc4748a0d1432284c74a8a151f4e276c0368b4f0bfe1f041af87168057075c2c08e130055021636686950d2624d492c8bc480571e2450f8037141a284c47480a5141e154c67b808480530a5434340278056009c014907911c10a0636f88e083af075c50f864b256a1604863936c83af192c66b8a1f256a00dc5068a171432284c75e8a150aa20a046368aed12ea38043cc86450742075c152888e874b1a645eb428191d23a3450b8a19142627cc5698aed16e23e0c3e083a505020ae42078de48d331cdc3e5464b8f12153a31fc2b90756))) (q (q (ReplayFast.packedGroup 6 0x280c8b1840b0afe36742e981172489013600b806f0062013409d80852466193c239404d80560e4c09d86cd0f5e48cc32f81d7008f151c023804d08b9011e023826317a61332037c017029a00c403781918b521bfc592859f0e61053601580cd08ba2c7c24684dd029903462cf8288809b00ac58f83f1087e044426e852b226a09aa018c017009a26d40689333032207444f58031065a49120e8ca7b1a2228fc48480170c262c1443d814f03a20cb455241d1856203643d084a317563aa447d856f0eee155414e82b704d2219c45682bf11220f4c0e8873700c21b0c344419181a201344da9333147e005c08489eb0cea274409d878914064be4539410986722c12068c04d002e00ac33083b507be10143db8b2502be0eda026c017009a04240688191006210c42e6820d0f124772106c43100da102c26a403180560fbc5e18031086a0edc0af8b250b51064601580d1022b0fbc22e801681a304240268dc50002005c3d08ec301a204542e485d30ba206442e684d5123627e452689ab138e28d420887bd01b22c1443d88ed0f5a0b1415c81e50946103c75241918212013476180d1022a172400b878903122dda08acc23032228f2068c109009a3b0c00b845d02760efc0684109802e0fdc08a810909e21d0c2bb41158212013400b8789256a045461185c90312377483641098056103400b802b04921172026c0170cea090c00b86130f420134140820d045604242e685d30ba2246c52689ab146a13542088ddd0dea0364582887b053a09a415888491122128c0fd856f0c1e0744276868a84570834026824306963d2411592b52526045410b8c228457005c01585b90e622c92106c04d002e0334106813b087601b2106c0cd0cbe04ec91940cd8d9a00ac2dc840c809b013406681090b921e240a041ffa4a21fcc2a381d79452392c4fa418980560f7c16485b08283138425b4109821200aa066c04d0f124ad42bf800704860a041da81151846409c2e987f30a8e17c451489dd134e033462c831f045611842654115805617649754109886236740c88120809b1e24026810903ca0452026cec7154a013208ac007022a04ec62e4115802e0ce419f4109802e04243668bc509c249649d086930a6a14cc08a859a82131034015404d8276276200bc02b002e0474106804d121229a4501840b02121f0c2e685d30ba219849228a3f022e0dec4e88129102e29ca094c3270bfe225c3be88db0aaa07fa084c04d000e27ac0848a7b03ae0134106866082130834026916314060c9c00b802b03c228fc6ce85d30f1204a2026c04d041a0422026c20d009a0624218836f0b9a143c0a08ddd1c961e245384189809a005c106806e809b005c026812b0055029608b8aa4809b083400b800718ba0134037855103120292037c34b0b3e1b4a026c04d002e0474106800718ba009c3d082bb1d8648f493d89bf13b2401c1d78b551bc64e143be852100dd0aee106800718ba01340c4c243004e409c85888f3053a0ae415b88671072214c02c89d9031227da026c007004e083400b811d204e0aec76189bf009a276215dc3b5081600ac1c98243023a078400383b5004e45c493e849b163e05544fa420d802e00ac1068a69027629ec30082bb1f6e4f0451681e515fa28fa15dc20d027629ec01583df002e001c4f582bb03af28fc5348909145a075c5c48b1117ca11f42de8562857729ec53487b70d3a0aec2368d9e857700ac712857305130cbc527420d827608345338e8f0512272c3df9199239e1e24532428994ce3a3c12187c11846289c10bc5470fe5083609d8017023a00ac106821707123edc9e08b9103ca032c6108a2b147a0a2457e4217874200ac00382bb042e0f9215dc007004e0e842af8267028e27a4813804c841b04ec00b802b072608347db93c11722079409080cb184228ac15d82898eee07b2106c13b002e001c1d0802b004e08340908217804e409c8588d11053a09a415c8867112206241d289e8841b00ac1c9824307be04741da814702aa28aa0e0c20d1379062618f8b89081e4e143be84670765013685887a1063e2b840fa8381053a401c0bc886707a60ab431d806304ae1d4c73084c3009901763438018802f005c0c4805d0bba0704325878922c507060c4805d002e10c42e985cd204e42c41348891074a0a243c48a4c80bb062400b805d13a2280c193840b22c64a3c3c48a7280bb062402e810993fa102c58d8a651856367202ec0171b8a06240e0800100ba01b4552808d1c160c9c2058b8316e2045c1ad8c9f01fe271c1d9822108b101766e280010afe0b442e985d10f12042402e8f831c960234705832708162a9408b82b9139a088407f840f0641070600b8dc50312070485883b5204e344420582b911ca26fc4d1821722e227e467c8c1f12b215642ad82c0842f00ac1f782d10b921edc78c85af09ca085a168c78924f907066e28c5d1d8627f447289d9137e268c61d8537083e409c858829d03820ae20c4c0171b8a04ec0c48a7b13a226d46588a7305a21e2499942d193a232c45398d1112120ed420887890762293c3df8cf9183e1c2c13bc9590ab2156c16841898276005c0c48a671396473c6118c2b14c906260c4813b0056005c1788277147a26cc14487892672293213bcecb0dea101413b8aec85e3005c0c4813b0056157c13383b5080a) (ReplayFast.packedGroup 6 0x424c0ee88b910c2078c00789f7024227146b18f771d3e245c02483a3003607345ae833f0f46313a08ac00700261d1408a88fd14da47144f28a2721721e3c3d487a50cf2008c1e5872714de11e486e8b5d11f615bc06c814f072904560118185022a061407e81918f1206260098a8d1a2224448cd836d14a50616009802313de23844f889dd0b762fc423e8cb916ba1af435d87a90ef615bc47d817903ba405415c414d8026287208ac023029a03f67e18185160603f408a41858ef21dec084414d802624445468a770bfe2e24630831f074e1df485185d311c62d741ff8e190b7a06c207ec7770c0a03f20a5c71908a503f6301807b08d203f41a141498d7a1aec5c48468827f155c335856e82132e243be8fc32172042209ec5d70f86066c67e413b8ab2156c03281b110fa0af4240813c8237057c560811a825717fc0198ae10cf904565c4811482333b345ef867c822b3f0c85c930903620ffc3be8109864a19ac8e38620820b2f7c48540db941e154c5bc8af117be07740a782b881af004c521824714720fe474089c5203a326c4fb40d58b5e139439240cd80262a3453789d7245e2a02042ca45196228ea029c5d10e161efa015ccd70929004e0098b9f0055004e0098227002614fc042854500a61cb2042c053010a004c23184e7005613cc20684a705be30e2042c01300a60b7c29f80850a8a008c145408580261e1405f801300a6139c09d8b8301d9020e8d58aa480a700ac5cf8023002602fc0298773012214fc5e684f280df057c77640538f12004c29f80bf08c604ec01fce4b01d9005e3be8de3270a034a009c023002e2a1c04189d7007e004c0298a79239e2a0409d84730551014e0378083007e00ac00983ef010a014c3c485a521d20e240e280ef0291021601f80170106275c1bd806f150e291448a89bb0f12295439c81bb1f16035c2e58a330a8e012472c811908da1d4c56a8256810700fc0158665002501be01f83f7002500fe00b806f007e275c5438013005609ec51980d50a8e396409589ba80df005c01f802b00260fbc3db8b9b13761a7408289d7150e28cc2a38e5908da011e3c48618807f005c015801307de205c3db869d0209004e00b806f008e00fc0099243150e2a044eb800713e20644522802b07be245451987b70a8e21dc47f802b07be0c7c34e8b25179a1d4c0b681c502be1bdc0c580cb16d61eb412283ab06ce066c6414013802e011c54089f1150e24541218083148a004c53c87dd25f634ac51985471e9a3b746ff82af10be185c1ff9384802701bc32f801713e2020c522803f008e2a045438a330f12295439c81bb1e8e021431881e50025021608e802b0d3a2f3448f86f904560e545b34083805600fc1c9804700de005c5438a330322151c32a859f24ca197c2dc869d164a1d4c1f981c501e20be43d8857b040a122c0ae403f802e011c540800700de27c454389150f4226ec04289d71d86490c1ce8a330a8e012472c887708da00fc5228b0510f611e425188dd07522eaa01fc02b07be00fc3db857b164a020c0c2814b0771021600b89f11376011c0378613150e24541218085148a2c1406c887b03ca0ac40668a790fba34ac22481fb1092213c1ff9385041103364dd89f1148a036432f86330f1211b413840858486005c4f889bb008e2a040038a87122a28cc2a3808514f21f7497d8bd11e9a0abc76e869d0c2e16a43118a08810b01bc00b802b0b722c943c484f10e621952023c017008e04ec9214047810a01bc01583930d9a1ebc09d8017019a2a1c519804724650216037801713e226ec084814d148901be00b8a8713e2001c037920501aa29bc540846d19fe1a7c18f89151b3628cc2a3847b006205f49c0406f802e29bc0378085148a2a1c4f8831f000e245409d8a091c9228cc36d877d1bc61482042c017150e27c4003802b03c204ec9218243072624540158a33081a151c24d8b1f0f6e3c6434e816d038a03c40c58031018e11ec16c813e80df005c4dd89f1000e04ec504862300de2914537891504f628cc36d935280df04ec015840d038e01363c484f08063151c18f8bcd0ea634846838616802f005c018804d00de021406d8431022a0ec43c4864a822b036c218802b07de17341248789256a075c5fa8bcc81b700ac1c4929f0dc216a2042c02b009a0fbc5f0801680df00ac08a804c80b7084c1a8404d809a005c018806f147e27ac003814f023a0214688811d0b52016c59288fb02da0e542fb85c90311016e4f5831f1212001c01587a107420f7c2d48b25038a057c0c580cb0e9a016c1a1404d80de0834761804d000e00c408e828103a249ec62e9363137e27d44ec90271a22089437a88ed0a8e0ae41e2831f1e4217f41ca80db02ea0d020e8c02b07be001c0378281041a3b0c0268031002e1e842d4869d164a07440b681c502be27a44e78a3d14563854975818b063e3c843a9870101960bf41a087ad09460eac2e98c40849329346ee89f8841b090c026806f0062005c015820d0862172411581ff83fe10c2115c3930cbe16c42d78d3324b2332c0e287890b4a031c0a1420d805601bc09083df0742001c1408243009a00c400b87a10b521a7459281d102da07140af89e9145638540c5831f179a1d4c06583410e060ab430b84a308f215ba0e8cc230b920b12026c0070062047409d804d010b)) (q (ReplayFast.packedGroup 6 0x424c82587a7079a078c0ee887900aa05645e6876906b6174c35240cd8026052401380310a7a1d1400b855f23f61e3c3288d6d0b7e078c032887911223d3c8138d6d0a7a099c1d281f51d3e341444a805f8a8e174c9a340318026009c3a2814914da01c40668a31164e28740098243204e244418f90b111e6022c132885510c620f402c8a0701c61d4c12d805f00c600c2071c69d0d6a114c12d92a2819b004c0138a6d0e8a005c0a4855f13aa28c45938f21019a1e2452940cd8026409c48885cd1e6a3a9c5ba88e304ca0a74451863b1ece171a038c01314da1d1453f917d00e21f2c6118ecb05ae1464276819f0fa100d60098a30804f004c0a48027151a2a1c53789151466003c7e18d6d141200d433186671502369c3008397212e11c450f831f0efa06c40f281ef04de0af410f80bd190500d60098a8d14de3f0c48a8a8713ae03340fa88e70412218c50f8f7701c64b02013c0271426009c01a8a18829710a412f40358026052c01381490cc600d4291817f031e1c640e8869d0f120a0450590930036283a0e8c7410ed5063e1d082470f4e0a041e583cd142e425c8498d9f00a60c7c80a83e703de07540d8417f8292058600789f28297009c50980271432004c01381490c72148c01a80f70f4a1e9c2df85c10796412c4e081b103ea48bc74f8e81116e14bc0e6841f074503de34e82470e321a543498da30eca0bca037c69502fe1db41718318806b004c50e80278292009c01a8789002629a453688fd0c7229248cc8c0101ee1e9c67b81df19660f2c3d28b41029e0c8c2df833b0a3e3f6201ac027029201bc0a58161121218e40078fc3212635b450181dd1a22053c01a853b14f6101402e872f052a407a0b0c9090762293c6008cb31f86424c3e1809f036233dc19d829d0a3e33e20a5c7890502003c7e180f70f4e0f3484981b103ba34440a783a3053a00d42e88b450f7e101428f8fd913f229340a586c9158208740af81d681ef0c5c331869d048e1a5c214854d120d01be0098027150a1e240098149063e0c5c3318a53233636745038cf7029e1efc378806f024e28c412780f701c7052c3648ac121be071407140f78026244407b8a7f0c3e1df402981ef0ab61d52093c01314a626e4182818f19f101be00987bf0de2281c488869d03a2052c3b7801103ee29fc29c84fd09d217ec0bb81b0804f005c0a4802713963b0c4fe801314da29a4069855f0f4a16fc2e087a70796049c0378a6715c2029e0098a6d0f4e0f2c3d285c10b7e23f4029819502d6029c3ba412791fa0934417820910c606c45249199013e0c040b086410ab607a43d680df1eee049c5a58dc30a9105865ef8b3f0ee9009e00981490c72005c2af8027150a24248dd89d103ea48bc7e190931ada3a7c53d81b10412078c45b886310f207347bb829d0ba21efc37884530d3a058468240278f12009a037c14b00ba1b245608417052a01ba02ad0fd1a09009e76181490c72005c2af81f31f8608143d287a702fa015401390930362082400d88b710c6271c0fa922f1eee3a7c0e6816180920e8a00dc7a70f4a05f47e181b103c61734127801b02c2187c410834280ab1e9c3d2817d1f86009c02a89c703ea239c3f08d0480ab1e9c3d2817d1f860154312861d03de0ccc3bb860321262f7c2f4405582fa13e40f185cd10f23b4c02a42059f8618e434e82470d4e1aec38c845313f248f48b889bf161632cc600809f0412218c45f8f77039a1c4c1d18b4b024e2daa0f9c0131d86052431c92cb14a6466c3df809f03a24ae43bb860117be2cfc19141d180261bc450389110d3a114c53f86a9063e0a6a0c2c825002905260098639002e157c4f788e113ca27c40c282430292000e63586b10f4e05f485881590b7e34440e88003056234dc6824149830a27c44ed89eb0cc6090c18b814883c3147c1914149802627ac4f288e113de18e40a487a50f4e05f42df8d1103a20a8c1588f11212e187c4ec89e90ef21c6434b901508a601e429d815f043a10140ebc68f1dd907460ee85a110a20c9c205808d202a111c11841c782ea131a0c2c9e5002e157c0c2801313de31ac4de86b10f4e05f447089f1216216fc8138d111d860adc2d0887905622e04682418593b6004c4f589e5137a27c447089ef0c7205243d287a7077e05f476189d90b7e34442d082b103e63a7c4f4853b0e3210142298ac102be406c10e4149802627ac4f289ef0c721a7412386a70e32114c4ec8c5d0213102c479842081af0a5402e40d38d3a052c1234017800e005a001c2b906b6000c7cb40178026005c213850701ae14fc25384a10b0a026c35887a52172158408482ef01a503f67a680c0802f004c00b8a431472277c06b8a3f11e231ac2df85c1004629147e1902703ba053c0a9401781ae005c4f2801314da471453490b90a7a026c492902716ba42c43ba4017800e005c06b80fd0291005e00380230026035c0a48b89150a24440439027063e344485882b9081e1a8c00b4149802627bc17089ea827f004c72f40d7800e004c06b84a709e6141c2dd84a1084e06142318ce7197215540a4813e830b035c253808f0f12004c283890309cd04fe00985070b761ea41e590b9084e38cc09f41158026141c2dd8bb109cd035e08a89df06ee04544ef8a3914421d1406b86790046291450680131486277c7e18d6d11e2) (q (ReplayFast.packedGroup 6 0x151458885851ada05ae0b581b0858306cc25042bd9986151200dc01700361e2410242bb89d233ec14e416b9a2205ac3df87c10ba219320d9c00f0319006e00b8427003606ca009c0130ee105a60098168855f004c6be42a98026248214dc0130ce50a2e00992a4810f004c043426180260982144c01315310a0e00987e684df004c399426b80261cf2133c0130805098e0098b2684bf004c439425b802622ba035c01300d5095e00986a284a3004c945424980262212122c0130975010e0098042805f004c017423180261072117c0130b6508ae0098c6e81f7004c07d42278026466a10ec0132411083600991e48413004c9164205802617920fdc01324d507e6009917c83ef004c9a441f580264c8a0f9c01323f507be00992d283bf004c95f40ad802602b20ecc0130dd5075e009891083ab004c53f41cd802614a20c7c0130a4506360098506830f004c4f7413d802626e209dc013148504ae0098a84823f004c53b411980262a3207ec01314a5038e00986ec81bf004c37740cd802629b2062c01313a902ce0098a06803702fc31c801b0122151403e85ff1a4a1724053c5af099e1a0a00dc01b0103046408d81a10bb6033200dc0130942100428340178046006c4f28027002e29945348a6f233a004c58d8a6d0f7e067c29e88fd159230046b680cf0eea017e0f18f8105b6220c07e40178046005a014c11b02320096264800a802f006c5098013003629b4537802713ca005c8cc8a49180246ac00789fd0f86101408c40178026006c5378a6d004e299456489e5001e27f42bf88fd004a042c08d90df113a3ae400b936911e6182430582b9058e02cc08f8028804b004c5368a6f1cfa299c12387bf0ba6029a00bc013003629b40138a6513ca005c2af8eb90fb6004c536877d15924da447982651dc20ae4425882b1ada1dd42df87a509ee00940fd8b6b0172037c2ae84610bea43740718642804b086c2fa401b8046004c01380170abe0094043892916e6017c53b8a732126003c7e18d6d0d62409c6be814714e2020402e9197087a027c00d80610eee04ea040c2cd15c225e202fc013004a021c0138c610bfe00cc494805f23462a143df84250ba60a74134885f110e0c7c5f1877d1bfe487a02fc013010e2dcc02f4025804e009450a8025004e2dcc50f89db0026287402fcd6d0bfe22c40954025804e005c02f8025010203145b9831f027a05fe690822f0f1904f600985ff0efa22c46b6909300ca224410488bf10ba078c43c800f0abe04f43948a811b4e187c22d848103de1d741c8413d8bfe1df450487450cf2046420281a106ce2f1c286822d017a1c546a282be8233046c085889e818b009c5b980c482171b240c340c58bfe22c418f85670255020602f80250bfe22c40138b730e8a005c2af89f100663184040877b021615fc0628f6d0b8227643c787a9077e046c44e88f30572099408c884b1dc2090c0fc862108b615740598345023f13942e485b682331dec4de845704520dac23080bd0ab9042e2ff80330c2a22c448d89e1196624ac03288e3027a4202040c9f1004a009c5b9805f010203147b685c113b21e3c3d483bf02360edc25e81a10d0e033627185b6818b27c42ff88b11a2224aa040c5ff1162246c4f08cb30231009602f802714f2031400b855f004e1d144f380810afe1d140a78fc31202424c6b6824d001e077445c81b11dc2222442b8777050600940e686a7162a425c24988c50b3900967e18901212635b412681dd11723b844288861004a08c4418877b0eee25e41b580bd0216157423b88fb1696187408f907a804b1ddc0fa922f1eee3a048038e9f039a00943d188fa818b005c2af80270e8a279c04089010e8a003c8498d6d1f8627fc0ee81b111720c7c3be8cd70c0214bc08d81cd005217440a7897880531efc7af86f10166139434d80290b6d02064809197149632cc8498fc3013e01843bd8cb31f86424c0d8864103de0cfc3bb8209117e027c09d801b212e07343d184aa80c32f7c8df405f80261d1401380170abe27bc53b8a8d0bfe00cc630805f0afe02043bd90a3018a0e84479826504d2022c770889110ba0a0c0668679023601846f5845b0aba02e405e8341178e0efc202889d077202cc14a84e502931a1c2db4061802617fc0198c610ef623cc13488b504ca3b84434882f21462444360806108de13dc1e9834101723b8c006846121ba17d45ab80e3823e1ef45e340cd80262a3453f922d03b211845e440c5802629dc040877b214631842ff8033140e2dc4132808b107a2174969808d1c162a44055c22d01890206009903d14ed017e0098a8d18c217fc019891114a6017c2ac855b19ee02ac4ac8b5280bf17fc3be8fbf064a004c546891114a60d8c5ef843280ab0ac430f403194f239142f3831f04522b2c5f1819b067e09445c287070b0d009e01180270062004c3a280868063009c0a4803100aa090c040805f11fa003c29e8d6d13fa409c5138547177e038c3d28bdb0b7e185a02fc149004e00c402a82430d62017a040c0130e8a47ec0408e8f1d410206009874523f6090c02fcc6b0b7e1704328853d04120774431825b0ea617b416540558062009c0a480810a7a033402a89cb13fa35b48138a270a8e3c8407187a50b7e017c3ba40e38d3a1adc3ba818d029501560a48027006214f400b855f0d62) (ReplayFast.packedGroup 6 0xad41df81b900222a041cb8e0922761cec0ee83ff075221847d140d9801a0b0406c820d030e047c06281130d8a046c18f928f080a061437887d881b3002400681230582184c3a285bb17e204943d483bf01b2056c4f389bd068a32c42e4816b13d1056e2dd87a9077e0ad409286130e8a35b4008861302b503662dd87a917e20ad447d8b5d024a3b0c4df925d13b232c46b6872709f643742b4856f0eee036419e8e450729048e3a289df027623c451d89c51ada2b24865936915c207c4641829d0362161c41f85bf04aa1e9486e8123037d06ce0488bf0832b0b7c23287bf080a1bc40c24089823605ac44e85db0d0e0bac0d0871f05ed003600482c10c26003453c8a450232245412489f11cf6282450f90b904be1ea415a83bf0372004454086070e763824436888907fe155411683671906066c20a80890e1209f2008c7450cf21c9c27b81930be90036004800d002228340a680ab8582184c5f889db0b761ea41df82b5024a42e43388a0f0156035e0308a1681571d1433c8727023613dc27d889d0bea15bc2e480cb01b216dc4d284e505d900464ed801120be0532008c13b001e27da006c00901ae00340908317058219a43098745002202ac338815b13c100465bd86c50022047c07e8227015a2d0404f83610cb900462dd87a900220efc0c9c5c902d5035e006800901ae04820c2c11b128a1a54349827f036a0a5427183dd0309035e16086690c2606540eb811f1592035c0ea86071a4a2a442e9819281af1b1408d87d70f7e1bc406b8694832b0c5c3a28bf10b76049434e8b5d0f5223ec00883bf0b9205ac0ad89e913ce181c548819386be1fd20adcbf10b761ea415a88fb16ba049485c815b00c204942dd872709f643749b4856f01b20e520b5c11b02c316dc271879e828b19c44f0400d801a05144f389d91c5e27a20a2c145001e082455241458166028e472804180c22802006c00905821b1433492751e010026004858300120b04250800d1d8603b423180bf0146139c16f80410579028e0768463010215140c684a10b0a0512020c6c50f7e028c3e1400d8b0602fc248800d08c616140c680410a8a05165648d11057635b41cb82ca80c335b40a2400d836603b2004c00d0012287a018c18f006100260048ec3001a27cc160818f0062053491a8281142e01840ad89e680c30e5c30387051522190c4ed91d71ada37ec16d842e806305cc378871f0f7e172400c400d801200340188a7914aa275c48a85b5146500c600680091d86007c0188029015500c60048ec3001a007c3a28029252600c44f08e77180100c60308ac9006232c436f8d11078611d452640619ada24048cb8a29149629c44e6809f1c4637ec0ca81b103ba0184471819b0c8221842fd858f03d213047bb4031939e330c4e3401f91ca27fc4fc89bf0b6a27d2006c0091d8600344f889e713b202044f48e770c0e4e72006c57f0012157c3a2801f14f224544eb92431466020454086070bce00c418f8be903d2382424e80bd0019007e0048ec3003e083408f80c50102044e65881d4803f044c040801f0dbe1a746b6815b0f4e1e9456483cb0b7e34449b4873e803f044c04086df003e056e6b68a71028b37ec1cb816a803f0b046b68ac9063e34449b4829d028a007c49887ff080a4a3c54889ce828b0b040a28635091a0b3412c8dbf047e1a1c9d18724828b079449a9007077e0f2c0d883bb09d6059c0af857881473d7c20286f121c2028c10a8dbf07ba0eda089c74511ca27fc4df8d6d159227d41148d1126d207c415c81dd0b0e15042df860d0289002600484908157047c1138d2503a9002600489db001205340048a1f058200240c7816101561234245811305a2123424581130cd24c0418982cd00f1044e33486c503a212e4672863d02b6229c08940ab8cd23c0491a85c90156064c37340ab99ca1f3c31b81e5054900261608669062e00244f880ab13c2300437881a91ced02ae00489e7030e27c44ee8ac926d23444045826904ca2174448883d01560e8404089e91cee181c3fa8969072e12742688bc90d061abc7e840ab93ce061c4ec8c5d250a102c0468e0b0cf23c9c05540f1845a0a1205cc369072e0772004c317058219a40788119023e00241138d250f7e075437886c51e021dbc2368539006a0a2c262400981e2047c08c81d7062e0b04334831f050e102c0f78413082200d402081d50412181c02986450efa0f6c0458269001202e442e889117920d041538fd0850f2a443e081d50de206a6362874681e3124416081a9062e19a402082c9091a03c402882cd0dce3394980848b091a437c1668167076e01e421a828685a31b9c166c15f0d7d03c625c80f11cfd0b26160866905910a960b3857b0616032c34382a5068d0b2616082c58c6607942bd80cb16d5010618b86690d8a3c041628ce50f9e123417590df0972056c02083b700a210d413941a98cd2003c47289ff141227d40d48f01059211b44fc9171039506a618f88e513fe282450081a90f7e2b242b383970ba60aec165cdfb03610b2633486c51e020b143188ce50f9e12340f284b9114e0c5c80383bf02ba062c1758e7f088a19ea162c6c506350b06011801b8036005c2c1401b802e006c250842705820b7c05f818d0a7e3f0c2c290931ada077416542c1802e02fc16080ed031a109c84984a10052))))) (q (q (q (ReplayFast.packedGroup 6 0x8c00b8007004e0184004812b030e075c04380ab01fa089c81387bf0de200d45ba824f1e6a06dc08e8103183e049c2ad865f05a60312030c02300c102b609288f080c3001c0558009010e018447089eb123632cc04f89dd16ea238c02786b90f4e0ab45ed40618156005c05680090002021c31c805f001200044da83b1149e0c7c80a8ae100c233e40f087be815b0024043811d01622cec02f80ac816300240438b3b00be02ac0048087023a005c013800f167602c4501806101a229ec1e88b2c80bf42c4570805e815b00244e88d6d063e07c46889015074616fc0ab88fb072902ae3c4801680bf14f46b6804fa04e0ae47b781dc801b0a240068118809714f404d90b903b9005e004804b002e075c0c3811f027a04ac1c1831f009e03141148c83020203fc02f80230231017e62d8ac90436132a027c017009604f412180230012047c09581870706021c14482670156316c209841115921fcc2e682b70be2203c441804f00be030200bc0170096108c00480ad11c2008c4f389a113d627c44de8c5b038208a42e985d10eee1de40a884ca815b005c0258023015a108c004808702461bec62d8b1b05020c7c2e985d10822159c15c853d019e0772056c423001229cc48489d1136a0c7c0f880ad0046021a056c22906d603fc080928f07361044265829d0b0e086c5b08162802f008c121804b0846002404380171d8e279c4d089eb18021efc58d84130822174414e82b71016220c10b87f3009e03042f8805f86ca04b200bc009010e090c02f82811ada005c29e9027015a42c468880da815b1bec58d80cf082202b200bc0090096108c6b68281002e29cc9b48ac9063e01846888a7b0572036405a81dc81b30f2c3d382b30efd02d627585bf21be1e9434e84f7051e17d403c85c902be058202fc009010e090c140800f13fe280c37d93691ada14f406780ac8097012c02f8023030e0ddc00b80c50012047c09591cf03aa2c3418f822906d64a3c0cd81d7010e0a2456490b11a562f8c15c8609058e02d45b584731c3d017e025811d00460024043800900be238476389e713d626f460087bf163608a42e985d108220adc15c88831eba033c06081dd0a8e17049c1405f8472036409186fb1802017a091c9cd063e08942b381f11a22409c06dcf6f12f1017e37d8b1b0f7e174c2e88d6d0a7a033c140805f0745036611c800914e624244e8831f04524a3c0f88567082610441cd83950572055c0ee40b1801208741d880b08097008c02540d7965239fa025c243009602ac01a404b8012021c121804b1d8e279c4f587bf1636085c4ee40ad83ba185c1368750809704740568009010e0a046b6804b02422fc42dd80d70d6e2d7429e90b10745012e0048087023a02b4025828101b229cc1d88a4f145a0cbc7d481ca80970a04121811d01b2035c025812081b335b429e902701b242c4688839502ae25e206cc6fb1636033c19d404b800e005c2af80091ada0a04309811d14e628b4564831f1a224da415b829d072a203c43c804b01b2055c1d18d71079617b43d440d988860f2c69c8e7e81af001c2dd87a9079623ec5ae8bf11ada0a0400b8613001229cc030936906ea1c9a056c009010e035c05681ef023e2c6c09540d78012279c4f58e4b13b102b662e8009010e001c007828113fe280c37d8b1b0ace033c29e833a8157047c004812b010e098c13387f302d1028e24684dd09fe142a004c007001102267b68b7112550026011800880df196c3a786588023181c053400d83de1f02004c0110b0600440c6800d094e0b04004806f1d8603b406c81b280df063425382c1015606ca006c011001a160a020c671141d00c638c806e802300440a68a1f05820024018804100220a0406b89da8063004450f8009002200c40a6878913b61b746b68c9b050216ec76d80da8063004450f8011029a0b040048971097200443c4808900621cc2044c9db001e09e2008c011030e04640eb82c10012003409d80891d8602cc06c878903aa03f41138251015a2bc404f8bdf056e0c7c602810711960afa044c13b0232075c05581d5029e0c7c3c480fd04a202b446582d5180a0e2a006c01102320024160800d1d86010405180b2801b0b044b88317097200343c480fd17061cc405940118582002404480d900221e240918a45049227c454087390ad61ea43d286ad066a0ad4254877c8247048c0a289de8247044c1408060822728f43388a4c81b31c64362845280230044160800900820224051c78904761cc437340898582002400880411d86490c0518c9680830bfc49a8e6a802300240448011148a09244f886670f521e9485c83cb03722a043568789122a1ce452a81bb180a0b3a008c2c10156004409082810ce21e24526806113c1004600889d91eda0102008cb0b002102ae38c86c508a60c347354089862e0b040048971097202244f88667001e282432d82cd058902260b682c1001a0104166815f0ae61cc42c985b080830a0400889d913d22dc45528369072e1f32008c00f0081003632d8719035100261608009001a3b0c00880bf0b06129c0c681b301da1b140ca811b01120f7486f827f09ba1c7c0a44089811205ac18786868023004450f8009001a00445068ec3029a02ac4f94011801a002416086130e8a036453c8a450232245412489f113ae490c85c87a50f52) (ReplayFast.packedGroup 6 0x406e87a50f4e05f405c89a322e227e44fe9093183e1ddc00b40b9800202e4807809881bb30bc35890d481b701dc0c040d9a60e001a06bc15d0d7d026652a8a49026e3c445b890931eda102c80a81dd013102e64dd8b8313550036011800c80bf44a40034017801227f4007c8b10b410036007800d0e560d52007c00d143e003450a872b031e003c54887c10de205cc50b400d802e00340038017023202cc08f800f026a1844062401780be005c043405f800e005c5048a79001e184c3a2813513ae035c5228229064e2454124928f0f521e94203840907920f1c02f872709ee13ec2fa8569066e149a02fc0b91fde017c8eb40d7800e04d43a28a7913ae08a41938915251e101c204903901ae2954083858b12b9035e53c89d7045201844dd8a330cde21bc02482ab1fc2161a068c007091a122c315808280c70c240034017802e124200fc3c703620f043934017802e007c007806324fa17240a08007039a0e248f680cf00e60fb407781c5227e0b9a067c05b1fd60192060c0771fd613747e34063802e007c3a28063120228ec8208f6d16e22fc42e88327154a405414e873b0645018e003800f003e04d4060800100c500f692c803d091d018e44b8f6d00c5030600f857f023a029205ac6c500ca02ae02d807321f502965b8840b0149019626e93370d0e16ba02dc00721ee016c03c406396e22b2415c883910b202e497c80aa802f018400f8017000226c4514806314e63cfc7c1902705f610b2031c01f002e2dc47b6874520821744193840b154a40547938323072e25e200bc00f00c2157c2bf801f0c26000405a80bb002e01943468062817747b405bc7f9000d02d600380610002157c2bf86130e8a04d400b806500c7002444b8f6d16e22b2415c829d107220ac42588591a6e02e442f80ab00923ba40708223016a018c1e38d710be61ea205ac00903fa3dda055d267032e0c9c205808d075a3c9c0784065a5f2270a00fc00f00ca001c4ff917118b6280c09a801e80cb003c032800913ee23944ff81f517e21ea45ae82b50156280c04d85a102f205d42b58f750bfa1ddc2a387168157002400389ff15921d1409a89bf196202260b7936905390196032800e8107024c92b4065800e27fc5648061134627d40328b1b0f821f0c50187110ba604d414e89bf10be01a602482291dd1019603089a311ca27fc0328a030a8e316c10b80691e42174c0248291009d01a637d90ae80cb001c4ff8ac90e8a04d44df804901563c3c11482528097465c820400f801e1242010c00709ba1e0c4aa400f801e15fc0104017817608b4046400f8012003c00b8a6514de27f447e91171472471444b8d110d1a2b24193808d1c161c143d4857d095a02da00bc00f002e29e45228087122a28242ff8ffd0e8a3db48498327116201940d8817f0efa23041e783fe802f003c00b89ff14763c442dd8f6d1a22424c47d832700d1005e00785ff163222c40448009055e27fc4fb81f513fa1d146308bf115921ea4660816f16ba0a72007c57f0042005c5b9804b001e29e449289d71b3217fc19390931eda3c8c5f18acb03ba017e28f8530801f2dcc0078a6525f2272a007cf11001e41048498f6d16e20c9c80a85d10e7d012e0038b73055e27fc50489bf13fa1d149b48f2321263444564867d053a170444987a9077e05d40bc89f31736268c2ba81988043075c08f80b3023203340f785ff064e4da43e08b4515222dc40468e0b0116099408b84d710ba20f423b803b1f3e188200bc05f002e001c1c3801b012e01dc26e804b0fde002c99b85930041006e5b98cd70036020c5374069a02a25e2030d121000d017e15789f313fe239450489fd0bfe22c40198d110cfa05b42e087a90f1e0efc5608007070e0d4404b84dd2269012e34387ee8037001c86b8a71150222c40444017942a23a450989f3143e003e788808880130cc4003c009000e160a004c00f002e001c0048a1911d2008c02f8a1e802f001c0a6400f93b6001e0038023002e063400784a70b76002405f853f0942012c16f8115217206dc2fb400f802e02fc02584e71802005c00780090a7e006c05f804b09ce300c2a285ab0de202d403084f101ba01a43688021113902d61ee90df15863fac246894c80971e24025400f802e012c05f878909ce300400b84a10012006c0258789031a02fc00780ed0cbe1bc43b983d10e42437c03084f100d31dcc2bb8ee701ba229c7f54061802e1284004818d017e003c076877301ba3fac0e287f08097005c00480bf0a7e118c37d80690012005c03085ab0b12118c0e684a1031a012c05a84a70b760c7c114839d0f520d9c1df8405089a112c68d88d4816b012c004801700c216ac2c4853f08c6073400d84a1031a0e7418f822906ce1014279847319da151405a83491a3625141db812f1c3902d6706829505d20ef468d84508097002400b80610b5614fc2318589017e006c2508585031a0c7c1148367080a0304253804b0169030600480170a7e118c0c684f319da15142cf8e25118e035a05acd1121622b2415c4061802e002429f846309e6151c12180bf0df612d43df40278162012401388dd0f5205dc0bd8574804f17540248061004e07741ad82b90f823e042b640278bae009a058c6b905fa1e9c1588dc28157238c3fd40618d6e150c3d284f91cb1009e78587c2802f)) (q (ReplayFast.packedGroup 6 0x4ebc2dd80851389007e3d2801f0f510266055800680df001c0068dc506e202d2036c007003600346e28b7307d6018408e80451eda01bc6ce85c900da026437885af2092137403c8ac1062a1d1a04cd11701321f0200dc007008a003409a801b1db20df45b88f6d136223644d78ac90fa5006e0038135003601140368007008a006c08e81351eda01bc6ce85c9001a0dc4050820306a20efc1f68ac1017902862d7800709ba1394072810e80df00245b98a7914de092413d8a450bfe22c446d856f2612069a00dc007026a0114006837100c23b64037801a813317442d1406f800e025c05087ee80db091c7b6878f0f4e09242dd93af0b7e0f1c5b888f10209011600380090e8a00344ff88e514121bcc09a837d13fa268c2ff8ac926d2115403080171a2227dc0fa80450cf2016e14e816e801b008c0064039844e1f0a006c039023200340f781190f861e2411340398046003401c80e880b3063c47b81c8808f001c32f821111ae2cf2013c027139d00ee003865f108100e60118039008e021c02d869d0f4e1e940fa8dc9043a0f1c7c18e3b1b3a2a940468e0b08160c9c854819d056e0d6c429883910b2016407f803a80b700e402380870132003403687a503ea08747c18ddd1b3a382c11590a9033a016c14e8001086d01b601c8087008e026430980a5000201b4218806f249a49a45b88f6d0ba22a9400f82191d0d01b601c8047014a0004043800d0cf202e408a878900d9029601c8047010e0264006811d00b649345c180a480b7001c1c48131039a021c05e83bf00b601cc0e282e680b7001c21483890262016c03b80c109ba0b9c0e18292817b1ea40fa8aa508160c9c3788eb4810728b44e889b52776293a037c6b70d5a29ea023c0070072026400686e50abe008c04381170f4a1e9c1df817d00de011c31386290af6097407a8feb0862174c2df85ef0ba2020c1e382ad14062f6c4fa40838012000405e4047800e002403780390132003437281170f4a1e9c0be83bf0046021c2af8047041642b4319825d01ea14240008b3d03b204242184047800e011c284848b0c5a020a023c047000d01be00380090072026400686e5022e1e943d3817d077e008c043855f01b601bc068820b05ca42b412e848d01ea000421880790213174c2df85ef0ba20a8c05ec1e303621684416829d154a1c3405e40d1800e03442bd81090c31045e01180870d3a036c21885cd0f12004a084c00701261ee426c84b280df001c318862f0f9e084c105848d00dd036e00380db21ee042408b80d1215a194c07a828d0905045e00387b90af5042600386310f9e1cd4105806f81261e2487d85f88073045c0068785007201bc3d24039822e003404c865b0f0a042434e862f0f1211b40ef915b16fa1abc35681270f5200e42058e0b154a36741e48b450e1a067439f4039801227dc01c89f8824f1e14084812703e904b620287c3262501be04c800d049207d40468aa51b3a087c37885c90f1201ba093c249275e1e8c2058aa5064e498a092c0090f52248c2b74123800e196c4204117801a0264026c00712e243dc32d80d900f203d41a9857707120132084c65b01b21c6417f8e6b1e0214ac46987891742196204cc023013102f60048a2b136619244e740998132091c05e80170ca2485c0438109022b3674083cf8305f504061238a6714f6056451540e1800e367c2368618817b02f44f980bd0132091c3d387a50e8a038450f40bd801a026405e801705ba091c3d383c70792194412491c5020e08aa05ec745017a040404c82470ca21e9c3d2801702fa0f1c0848a6f150229544a08da7212e145c27c81eb1009042604c824701c21e92080c0070132091c3d383bf1736040205ec0070e8a0264123878f0f4e05f48908101002e03845378a3312822a044dd8da7212e1804193846d09f211c43be857b094a032c05e908881c30f1c04c82470ca205f4006863901c2042488b8d110e161c342df877482130f1c0be81078c0211bc5b88105878206c200bc2470ca21e3c3d3817d140227f4300846f002d04060038051013200341c38663062e44dc13a821f03ca288c04c808d1402425c4fe40ff84420a1206ecb170ca102e60068639150e03845014099801a008c06e80990f1202e40038023143e4db437882830c3102e64f98a1f16fa36a492a8a190f4e3cfc7c1817d1426283450785610209026601180dd01fe0264003802301ba040434e87a7077e03fc5cd80b8820303fc01180dd020202665be8087005e2e0c04c41018012003401180dd0202041c37891170cae31ac3588f97215e1e9c27a817d193a2a940434101800e0034078c0db012d037606e800d004603a63c4908c81bb008c33c800d01fe040407480dd0d3a2b04078816d16fa1e9c0848a0914de291451989d7137629541e388b3174a01247c592a7060504263a2800d0c72038403640dd800e03fc006810101d21c6401186930d2a06d426e933b21ee03741ab80cb01f204243eb8232821309ec13840e9800e00341c38663062e1a5c87b875f15821b2c0848051226e31cc2958aeb09ca03a2084d225000d040600387190202041c56080f5209217e2083c00701b61a540da933b24ae03d414680928203001c38c8095040103fe3c4800c81e3412400340e1864e042206ec00721ee0e241ac80e501de0a3205cc08722c6) (ReplayFast.packedGroup 6 0x1bc40b9924080b728545068009001a0e844e08cb117e216ec5ae88fb0822016c3d4405f800e0e3402f406f802a2832025c04b00c901ae0078a1680970054025803d00cf005450f404b800e00340258015031e448430c80671e0a03dc005811b1426038450b4067800e4484248400f801218043d2817d001a0e84825846f001d012e0258065802a0532025c0150096287c01ec045001a0e8401e4045801a0074021c0070236010a00ec00d023600741dd84bd076e10145a3842b0f8216dc0d786f10089012e003838d001a3f941df90670216091c3d3404589ca1a3c05c827e80870a5c44e90670d92044200ec007001a0efc833810b073100560118043000e0e2400683d9003a0d4c2c680e5253e1364161807706a212242358087039a0b9c14f81c321fe005422584b109a612bc0754043800e007400683d907124a7c1a9858d01ca122436c8c8909b211ac24885970b5d00d651989c31ec228a200fc08109210076003800d003a008c00f8119278204ec09580cd07120f640e6829f00e201740c4402f81ba242200fc007003a007c00693c1074200f401a8043005e002400683a111fa47145348bf10a8e1ea404d81c70bf900be003800d005e4b3c073402f96e616ec0174043945a289c6e48c6a806b002400683a111e2271451c8a21008628fc5c086b1212617042d087a6803f008c003800d2782048400f8257003a03340fc80070232003401a812b03ae090c1c483d9023a0554022804a803f008c003801d001a4f041d0803d008a001c004800d07424f0400e803d0cf2021c0908243003e2dcc2dd8bf1068a2d743d480650d62085c58d8a6480cb00242dd88fb001a0e840448a72808b001c1ec83fd01cd00be3d487a5056a00341d086bb08fa049200ec007001a4f041c4802f003a011406280cd0276095c0038035027600341ec804f03aa09845f281e506b2032c0f6856f0aaa155c2de84a4809f00340408188808b001c006801d2782005e00683a1002e00f600482470f1e0e6432891c51b9205f49d7860111622fec2d0402f800e00349e0838907b2048401e802f03ae046406682570312344404081d500a6367c5f282610d560aec0f281b106b216f4033403d800e0c5c1ec8b2b08361f8c9a5402f801a048400b801b848e2fc200bc007001a0f6408d8081154e1d8420281930f850036011800d143e1cac3cd8789001a1cac00d8354801b00bc00b801b001a1bcc01e80b5049636740568106807b0dec4e84039810e091411785cd0ce205a2017c017001a371400b800d016a003400b801b00c2021c3798b7122ba3db47c18f3f1192013a00fc25b1465005e00f803b048600f40178039002e011400f402f803600e4043802f16fa36741d883fb06e6466200bc01b002e1772022c007012a03c200bc01b010e424c0f980170ca23db47888b71020a040201ec789003f006c043800d003e49f42e6803d06fa26aa01ec0070036021c006801f06e201bc032821100d601140528bf1019e1a7403a8073007a18d2035c01b010e003400f8065048602dc05d81ff140501961be826e8097099c08f401f8036021c03291f70096102c00f4065800e006c0438085092e0294032806b1fd50196003801b010a125c04380a524fa1724108863524b202ac032916f0b6e487494140ab8036021c34980a5a3da08c2042c57f0036047404382af08161f0c2e885d300c208bc5b980fb0f8204a48ce401b810a287c00d87890bc50216042800d0de602ac125837b2015021600d8123001a0dc405080ab00720214278809d008a16ec3c787a50d3a1d7a04ec00707ae025e04b8006810b02ac00d812300720c5c04280bd048e029404e86f10aca1f042028ca3077e0e6204ec09d0036048c04280ab017a00e412380a50182140c08680d1000e027400d8123010a00341b880ab0b4a02f401c8247014a030428183170cc6355405080e50192031c00540c9800e050c2209220814b029453740c1813a0c5c00d86630ede1414059831d001a0dc405080ab010a169405e8075024603040e180c901a3001c01c800d06e211ac24c8f370f1e435c8e240c9800e039465a81428183198c00a8599046e2a7c2928cad0b6d0276003801b024600341b880bd0142198c87b809d261e038a04ec00721ee0c5c3b7854d013a47241508827038a304c03c40bd800e0c5c331875f0d2e2b0487b9224810b001c055801b001a0dc405083170cc6025405e876f010a159201cc11903de00e2042c0c1000e02142438618810b001c0798cb50109030600381c301e643dc28a8ca30356062a05ec00701e602f428a854d038a472455940bd800e141430c40b99136001a05ac37b018902ce391854b0edd02ae3c4801a814b2a0413d8d9e8143001c11a8bfc810b1784064406d818a0e1409e401b80361cac50f908d0afe05340368085000e00341bf8dbd06e219a44688211152e211c579835903061afa042ca0d001a0df44f988e9142a284c2dd87c316ba1744094406d801a01841bf401b801a006c036806f86fa04f2036c00700360464059811f001a07bc1bd80c5026a033408e811903ae2b243e182270b9a174c0308129027501161be89a88037006c248401f801a45c44fc89f50f860d7467e401b801a006c125801b001a371403080ad008a3db403686130e8a2dc403780850f4a007c35692d4810b))) (q (q (ReplayFast.packedGroup 6 0x2c066800921b207ec10f8067062e444c0f28260802b000c066811f0bfe0464005813b03ae04ac0b4828904ce190c0cf851d06be2d3a007c003001604ec02780cc8017000c0a680030016003c0118119001a022409581cd00e200743c48042801f047c011800d011200240e68267080a044405a8d1b089e113403381708017000c0a680030012003c0058789006e01b4062802303aa000c07e8119001204f467b81d7044e014c60f809f04ee33e2007c003029a000c00580230232082408f80cd001e310c062400f801a0224001800b004604641048067022a025c055809309b24d9c2d7400b801a00a401540038046005c001800b0f1e021c115821d028e4712005c00b001200540018017007a003c1cf80091536003400485b1003216bc07c8d1309ba033c06f400f807a003400580150006005c044800f148a0734021400b802e00b400d800a805b003400a802d0006002401e801b15360352016c0730621006e00a8003001a048400d800f801a4b3c07340038006005c00a8789010e00bc90b82470bbe1e94007817d001200341d08a4d0b7e17340778d8d0eee22c2005ca13048e01ac90b4003801a00543c480170016000c3d383bf005a07340218086805b0034004839f01a24cec01681db0d36137407a4043801a002402880e700320aa42e481a311ea37043e18d89195d000e00a800d003a090c00b855f0c72021c017800906fe284c0018a18803b0254073400b8d3a038c0738d1302ca00640058b4709ba03ea00bc01d048e1e9c00b801d048e01ac509401d808a005402b800d002e010c0c780f70f4a0074124404580ae005c00a80450ccd015e00b802b801a015c03d4017802e00ac004803d00de101427880e90e1e11b42e4917a80df003400a80370012091c0448111267602b4065806f01c24e9a037c00925c500f63c48014806f003404480090cc6025c18b80950166068403783b6805700a40064015804600dc00a802b16e6335c123800d07421e943d388b108de05f40774037892200dc02f813e806f00f4006811b001200dc00a808902d602d42e484050f86275c53c89bb14aa08a40544037806e00f650f803d001a005401c807b8216046c06483bb2676034201cc491006f02040064015804602dc66b8247007200dc12187a50f4e284c506817d0ac201ec458861f002a1df205bc039027e003401c80370086007450f4039806e003409080b7006e031c01c800d0012022408d816b016a172409640c7801a00dc090805f016f335c123800d07421e942e285c316e61e9c07788b1054e29945378a672356398a02fc00d00b30174028c417052a044201bc0370046017c09f805900be0024006808900ce045404b8107016e050c26c812700fe014422f85af026a146c3434059801a016406387a7077e003402e84bd052a00b434d81390b5a0352063c115012e02dc04981270ae2136c2ca846a80bf019466b805f0afe01642af82430f4a2dcc50987a702fa187c458846f01e6093477081d30ef90196025800c80bf00340448067022a02dc0a1805f001a03fc04b81150112002426c91db1a3616bc05d85db0341017e04b86c900c9016602f86b10e8a091c34e800d00460164509405f8046017a05bc0ff023901be68d80ba80cb003407580090112019c18b8115012e04740a18c71090e136c1208819034201440918d9104e5017e123869d001a015c50c80598112019c08a809701fe04740a181ad20ba00642438db480af003400480eb0216046c064809700f20edc05c81a48097042c08d80c9097a0172004c00900c900560e980f2801300243c480150046287c03780b7001a012c2bd8057091a18b406d4057816e15dc2bd81290916031c08781330655012e00a804b00ae003401180b700121e2438d816501c61e9c1df81370af64cec78288ab0ffa16ba02bc0090096003402f811700ae032402c81f301c613740b2800a81c71a740a581f280df01040374009801200de01184908013038c03080150096002401b92b117e10026006800901c608f407880150096008c50f92a10b920352071c0610012012c006805f025e01d408683bf01c61e9c3d4869d043a18d4350925909124ebc83580e48013012c00a80230b4d000e0048002800f2db400340e781ce001a0a1c20f000d05061a6800682730fa4003413797fe001a09ac139000d04c64688006825f0b0c003405780ae001a094c34f000d049e1eb8006824724bc003411d839e001a08bc7c9000d04563ca8006822340bc003410fa15a001a086d29f000d042609a8006820f30cc0034105967a001a049c093000d03960728006812b025400341018262001a07fc513000d03ee686800681eb081c00340f380121402078ce91000d03be00485a081d7314c00340e98c32001a071ccb7000d03769e0800681b7497c00340d18b9e001a067d053000d03268338006818f3f9400340c1a0d2001a05ecd1f000d02ee4138006817303d400340b781e6001a05acaa7000d02b61ab800681570d4c00340a587c6001a044c3d9000d0216109800680eb084400340738406001a033c387000d017e1c6800680b70e24003404b8046012a02cc0071a2e015a025c015029a019c003800d0096017c00a805b0cb64c1c02c80070d8a1b9c1f1815f01de42b47e7405b89220054025805f0e8a063c030805b0f82) (ReplayFast.packedGroup 5 0x41c04b80ab0216049c0a1807f026a003c8da80ba8013000423180bf01da00240008005000e129c21384f319ce2b2484980af26d21af41e481dd02a5002600081e701da02fc23180090b12003424f80610015003620587ea80172e0c2734009800202fc076840b08c6106403380970d920082003c0010b090016000818c800702e403140018046000400180050276002409e878901fa089c7c54003800205340008003000a003405e8009027a1e2407e810304d613c477c4005800205340008003001a02f408c81fb001a014402e849080030004001800500120dfa002c00d001202f46e240018002287c000800500061e24005801d0f12153c004800d0cb6001c4b880d9073e032403c80b9015500060028003001a1e24005800900020e8401d801313762a0452a89d7002e29149908019150e353404d80ef016228ca00cca450f12295432d8d2c802f00140018013009a021a009c0050f12004c00b800b00123eb49998c870225005e00280130f12002c001865b0012044c00b86710b9a30045a089a9193e307c8438cf8802f0e5c0048003000200341d08a3503ee2fc434e86af191211b40924013800a000c3c4803b00160024000804d1e92005c00480131806009c4d94013802638ec5264017801213c477c80828017001400b800b143d005e001800500321e2400b801d8082283200bc00d001200741cf8017004a029405c8140804b3fac08280790c9e028a00ec0470d3a040200dc65b02621b140c7803080330014005c00d0006039c3678feb002a057c0124005800a0064005800d0742245453c924b15022a1c3ee87a50f4e2ae47318cc7215e05f47e884ef0185001600c800b00064944202801b142a285c0028a18803700340048089017a044405a8171039a4b0a00cc00b010e12440058003001a017c95085c90032005420283548033137436781ad20d616dc2698166802b03241ea400f89b216ba005c491001e002c0018015143e28544748a172482181c3fa803308260d7a00ac00d0d8a31c402e400f801e002c00a8a0c802f01dc04280c0802b002c001800d000e0bd450f400780ea19a400387970dce02e406d400f80ca1242005c0390e8a000c00680bd006a002c0048001001e29e44eb8a810cde0124114913b072e12fc14888111dd1003e00480010006003405e800f139a29c4024839700a6344414882bb0e7606c43d384bf1775003e0068003017a0e8456493691a220a74045826910be21744488069139e210c74586070fea25a42e480a7093a1abc3da400b801226ec4d8899f1365000e0118003029a000c066800b02760644001811f002a003c0ea81190412)) (q (ReplayFast.packedGroup 4 0xa0c074400d8f12002600085830046000423180bf0012151400687de8013001c0008463017e00246a884e6801301640008009000d003600380010006081405e8009817e00fc23140078006000429f40038002001400184a70012001c32d800d1a5a139a003c001000a000c25385bb011e00340de40038046002400389710cb6036403c80030af6122c00780d70c8e043a007c00f0012006c003400f80120134003c0230002160c0008005001e0e84213800901a600a42a2866d212600040028007084e1e9414d85c100aa03ba007c0010022162407680bf001e127c1bc800d201e139a008c001001e160c004806701421e24278809c801f00042c180230002037407680bf08161194006c7890013008c24880010b060004006800901020244000800517e2129a004c001001204242c480bf08c6004c00080ed017e2a9400080090d8a04242c480bf0de21a4c26e800101da102c0f38463001e1fac24f400f80b60262006c00100c2127c00080bf08c6003400f8545012201f469285c9002100360008009021216241bc8463045202fc04680ec801300042c18001000a02fc004800d094e16ec000800f0236020405a8d7709cd003e3c78004801b000400480bf08c600342c4800f002732c42a2400f80961242006c0010012022405f8067022a) (q (ReplayFast.packedGroup 1 0x40068007000a039c36782df183a0052003c023000202fc076800d0015001601180090002001c001800509e602fc213867f094e1e242738c010de2) (ReplayFast.packedGroup 0 0x8c00180050012000414c40058046000405f85830012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h48 h52 h58 h59 h61 h64 h91 h100 h105 h110 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z872,Z4085,Z872,Z872⟩,Z1532,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z293 7),Z3644,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,Z1715,Z2713⟩,⟨⟨(R u27 Z480 27),Z3927,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1187 u32 32),(R u70 Z1938 70),Z2814⟩,⟨⟨(R u70 Z664 70),(R Z3998 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,Z2181,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),(R Z4102 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1575,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z315,Z3742,Z315,Z315⟩,(R Z1056 u69 69),Z1752,Z2755⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2837⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2259,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u91 91),Z4120,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1629,Z2613⟩,⟨⟨(R Z391 u137 137),Z3825,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1097 70),Z1806,Z2777⟩,⟨⟨Z575,(R Z3962 u45 45),Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),(R u48 Z2022 48),Z2857⟩,⟨⟨Z768,(R Z4035 u32 32),Z768,Z768⟩,Z1486,(R u48 Z2345 48),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3546,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,(R Z4138 u45 45),Z992,Z992⟩,(R u1 Z1655 1),Z2678⟩,⟨⟨Z446,Z3907,Z446,Z446⟩,(R Z1132 u151 151),Z1890,Z2796⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,(R u27 Z1334 27),Z2122,Z2898⟩,⟨⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2422,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4089,Z878,Z878⟩,(R u27 Z1546 27),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4165,Z1034,Z1034⟩,Z1725,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u27 Z493 27),Z3931,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1193,(R u70 Z1950 70),Z2819⟩,⟨⟨(R u70 Z676 70),Z4004,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z907 27),(R Z4107 u100 100),(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1583 u91 91),Z2580⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3767,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1768,Z2759⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3948,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1994 71),Z2841⟩,⟨⟨(R u71 Z723 71),Z4021,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2274 u100 100) u112 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z954,Z4125,Z954,Z954⟩,Z1634,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3895,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1103 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2782⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,Z1306,Z2034,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z789 u112 112),(R Z4039 u45 45),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1491,Z2382,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z997,Z4149,Z997,Z997⟩,(R u65 Z1679 65),Z2686⟩,⟨⟨Z453,(R Z3913 u32 32),Z453,Z453⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2802⟩,⟨⟨(R Z627 u69 69),Z3984,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2904⟩,⟨⟨Z847,Z4058,Z847,Z847⟩,Z1517,(R Z2431 u112 112),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,(R (R Z4093 u32 32) u45 45),Z886,Z886⟩,(R u27 Z1552 27),Z2511⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1041,(R Z1742 u100 100),Z2742⟩,⟨⟨Z507,Z3935,Z507,Z507⟩,Z1200,(R u7 Z1965 7),Z2824⟩,⟨⟨(R u7 Z691 7),Z4008,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2201,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,(R Z4111 u100 100),Z921,Z921⟩,Z1617,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3813,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1784,Z2764⟩,⟨⟨Z562,(R Z3954 u32 32),Z562,Z562⟩,Z1269,(R u71 Z2002 71),Z2846⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3500,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z973 u52 52) u148 148),Z4129,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1638,(R u123 Z2628 123)⟩,⟨⟨Z428,Z3899,Z428,Z428⟩,(R u7 Z1118 7),(R (R Z1874 u5 5) u45 45),Z2786⟩,⟨⟨(R Z601 u5 5),Z3972,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2063 u100 100) u112 112),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z798 1),Z4044,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1503 u32 32),(R u48 Z2390 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3610,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z4153,Z1001,Z1001⟩,Z1696,(R Z2696 u100 100)⟩,⟨⟨Z460,Z3917,Z460,Z460⟩,(R u71 Z1153 71),(R u6 Z1915 6),Z2806⟩,⟨⟨(R u6 Z642 6),(R Z3990 u32 32),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,Z2158,Z2909⟩,⟨⟨Z856,Z4062,Z856,Z856⟩,Z1522,(R u48 Z2444 48),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R Z4098 u32 32),Z895,Z895⟩,Z1563,Z2551⟩,⟨⟨(R u71 Z311 71),Z3699,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1051 u69 69),Z1746,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z525 u91 91),Z3940,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1210,(R u7 Z1973 7),Z2833⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),(R u123 Z2215 123),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z4116,Z937,Z937⟩,Z1622,Z2594⟩,⟨⟨(R u1 Z377 1),Z3820,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),(R Z1796 u100 100),Z2768⟩,⟨⟨Z566,Z3958,Z566,Z566⟩,Z1280,Z2011,Z2853⟩,⟨⟨(R u48 Z743 48),Z4030,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1478 u125 125),(R u48 Z2340 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,(R Z4134 u45 45),Z981,Z981⟩,(R u1 Z1647 1),(R Z2643 u113 113)⟩,⟨⟨Z437,Z3903,Z437,Z437⟩,(R u7 Z1126 7),Z1883,Z2791⟩,⟨⟨Z610,Z3976,Z610,Z610⟩,(R Z1321 u122 122),(R u57 Z2078 57),Z2892⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R Z2408 u45 45),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3635,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1009,Z4157,Z1009,Z1009⟩,Z1704,Z2700⟩,⟨⟨Z469,(R Z3921 u45 45),Z469,Z469⟩,Z1163,(R u6 Z1923 6),Z2810⟩,⟨⟨(R u6 Z650 6),Z3994,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1383 27),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z866,Z4080,Z866,Z866⟩,Z1528,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,Z4086,Z873,Z873⟩,Z1533,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z294 7),Z3645,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z4162,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u27 Z484 27),Z3928,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1189 u32 32),(R u70 Z1941 70),Z2815⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2183,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨Z902,(R Z4103 u100 100),Z902,Z902⟩,Z1576,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1754,Z2756⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2838⟩,⟨⟨(R u71 Z717 71),Z4018,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2265,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3471,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4121,Z951,Z951⟩,Z1631,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),Z1812,Z2779⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),Z2023,Z2858⟩,⟨⟨Z771,(R Z4036 u100 100),Z771,Z771⟩,Z1487,Z2346,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,(R Z4139 u45 45),Z993,Z993⟩,(R u1 Z1656 1),Z2680⟩,⟨⟨Z448,Z3908,Z448,Z448⟩,(R u71 Z1139 71),Z1892,Z2797⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,(R u27 Z1336 27),Z2124,Z2900⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4054 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,Z2424,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,(R (R Z4090 u32 32) u100 100),Z880,Z880⟩,(R u27 Z1547 27),(R u57 Z2503 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3663,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4166,Z1035,Z1035⟩,Z1727,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,Z1194,(R Z1952 u110 110),Z2820⟩,⟨⟨(R Z682 u110 110),Z4005,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1414,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3413,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,(R Z4108 u100 100),Z911,Z911⟩,(R Z1585 u91 91),Z2583⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3773,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1769,Z2760⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3951,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1997 71),Z2843⟩,⟨⟨(R u71 Z726 71),Z4022,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2275 u100 100) u112 112),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z957,Z4126,Z957,Z957⟩,Z1635,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,Z1105,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2783⟩,⟨⟨Z580,Z3969,Z580,Z580⟩,Z1307,Z2040,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z790 u112 112),Z4041,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1499,(R u48 Z2387 48),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3603,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4150,Z998,Z998⟩,(R (R Z1687 u105 105) u113 113),Z2688⟩,⟨⟨Z454,(R Z3914 u32 32),Z454,Z454⟩,(R u71 Z1148 71),Z1905,Z2803⟩,⟨⟨(R Z628 u69 69),Z3987,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨Z849,Z4059,Z849,Z849⟩,Z1518,(R Z2433 u112 112),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,(R Z4095 u32 32),Z889,Z889⟩,(R u27 Z1553 27),Z2541⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1043,(R Z1743 u100 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z513,Z3936,Z513,Z513⟩,Z1202,(R u7 Z1967 7),Z2829⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u123 Z2202 123),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,(R Z4112 u100 100),Z925,Z925⟩,Z1618,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z368,Z3816,Z368,Z368⟩,(R u6 Z1076 6),Z1786,Z2765⟩,⟨⟨Z563,(R Z3955 u100 100),Z563,Z563⟩,Z1274,(R u71 Z2003 71),Z2847⟩,⟨⟨(R u71 Z732 71),Z4027,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R Z2326 u110 110) u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3501,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z975 u52 52) u148 148),Z4130,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1639,(R u123 Z2629 123)⟩,⟨⟨Z431,Z3900,Z431,Z431⟩,(R u7 Z1120 7),Z1879,Z2787⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3973,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2067 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z800 1),Z4045,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1505 u32 32),(R u48 Z2392 48),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4154,Z1002,Z1002⟩,Z1698,(R Z2697 u100 100)⟩,⟨⟨Z463,Z3918,Z463,Z463⟩,(R u71 Z1155 71),(R u6 Z1918 6),Z2807⟩,⟨⟨(R u6 Z644 6),(R Z3991 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1377 27),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2910⟩,⟨⟨Z858,(R Z4077 u32 32),Z858,Z858⟩,Z1523,(R u48 Z2450 48),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,(R Z4099 u32 32),Z896,Z896⟩,Z1564,Z2560⟩,⟨⟨(R u71 Z312 71),Z3701,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1053 u69 69),Z1748,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z526 u91 91),Z3941,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1212,(R u7 Z1974 7),Z2834⟩,⟨⟨(R u7 Z703 7),Z4013,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1424 u91 91),(R Z2218 u105 105),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z945 u91 91),Z4117,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1626,Z2606⟩,⟨⟨(R u1 Z379 1),Z3821,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),(R Z1797 u100 100),Z2770⟩,⟨⟨Z568,Z3959,Z568,Z568⟩,Z1283,(R u48 Z2016 48),Z2854⟩,⟨⟨(R u48 Z746 48),Z4031,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2341 48),Z3211⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3521,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,(R Z4135 u45 45),Z984,Z984⟩,(R u1 Z1649 1),Z2674⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,(R u7 Z1127 7),Z1884,Z2792⟩,⟨⟨Z612,Z3977,Z612,Z612⟩,(R u27 Z1327 27),(R u57 Z2080 57),Z2893⟩,⟨⟨(R Z814 u145 145),(R Z4050 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1509,Z2419,Z3291⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3639,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4158,Z1013,Z1013⟩,Z1705,Z2701⟩,⟨⟨Z472,(R Z3922 u45 45),Z472,Z472⟩,Z1170,(R u6 Z1924 6),Z2811⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1384 27),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z868,(R Z4081 u45 45),Z868,Z868⟩,Z1529,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z4087,Z875,Z875⟩,Z1534,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z295 7),Z3649,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4163,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z487,Z3929,Z487,Z487⟩,Z1190,(R u70 Z1944 70),Z2817⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,Z2185,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3388,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),(R (R Z4104 u45 45) u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1581 u91 91),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3750,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),Z1760,Z2757⟩,⟨⟨Z533,Z3946,Z533,Z533⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2839⟩,⟨⟨(R u71 Z720 71),(R Z4019 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R (R Z2270 u100 100) u112 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z4122,Z952,Z952⟩,Z1632,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2780⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,(R (R Z1294 u58 58) u154 154),(R u48 Z2025 48),Z2859⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,Z1488,Z2348,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3551,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z4147,Z995,Z995⟩,(R u65 Z1670 65),Z2682⟩,⟨⟨Z450,Z3911,Z450,Z450⟩,(R u71 Z1142 71),Z1895,Z2800⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,(R u27 Z1339 27),Z2126,Z2902⟩,⟨⟨Z845,Z4056,Z845,Z845⟩,Z1514,(R Z2429 u112 112),Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,(R Z4091 u32 32),Z882,Z882⟩,Z1549,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z301 71),Z3665,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,Z1736,Z2729⟩,⟨⟨Z501,Z3933,Z501,Z501⟩,Z1196,Z1958,Z2821⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,Z1415,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3415,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),(R Z4109 u100 100),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1586 u91 91),Z2586⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3810,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1772,Z2761⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3952,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2844⟩,⟨⟨(R u71 Z727 71),(R Z4023 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1454 u61 61) u157 157),Z2317,Z3199⟩⟩,⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z963,Z4127,Z963,Z963⟩,Z1636,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z424,Z3897,Z424,Z424⟩,Z1110,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2784⟩,⟨⟨Z583,Z3970,Z583,Z583⟩,Z1309,(R (R Z2059 u100 100) u112 112),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1500,(R u48 Z2388 48),(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3606,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4151,Z999,Z999⟩,Z1693,Z2691⟩,⟨⟨Z457,(R Z3915 u100 100),Z457,Z457⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2804⟩,⟨⟨Z633,Z3988,Z633,Z633⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨Z852,Z4060,Z852,Z852⟩,Z1519,(R u48 Z2437 48),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,(R Z4096 u32 32),Z892,Z892⟩,(R Z1558 u32 32),Z2547⟩,⟨⟨(R u71 Z309 71),Z3696,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1045,Z1744,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z521 u91 91),Z3937,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1204,(R u7 Z1968 7),Z2830⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,(R u123 Z2204 123),(R u123 Z3086 123)⟩⟩,⟨⟨⟨Z88,Z3427,Z88,Z88⟩,⟨Z928,Z4113,Z928,Z928⟩,Z1620,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3817,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R Z1794 u100 100),Z2766⟩,⟨⟨Z564,(R Z3956 u100 100),Z564,Z564⟩,Z1275,(R u71 Z2004 71),Z2849⟩,⟨⟨Z735,Z4028,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4131,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1640,Z2630⟩,⟨⟨Z433,Z3901,Z433,Z433⟩,(R u7 Z1122 7),Z1880,Z2788⟩,⟨⟨Z607,Z3974,Z607,Z607⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2072 57),Z2886⟩,⟨⟨(R u1 Z802 1),Z4046,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,Z2399,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4155,Z1003,Z1003⟩,Z1699,(R Z2698 u100 100)⟩,⟨⟨Z466,Z3919,Z466,Z466⟩,(R u71 Z1156 71),(R u6 Z1920 6),Z2808⟩,⟨⟨(R u6 Z647 6),(R Z3992 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1378 27),(R (R Z2165 u105 105) u110 110),Z2911⟩,⟨⟨Z860,(R Z4078 u100 100),Z860,Z860⟩,Z1525,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z4100 u32 32),Z897,Z897⟩,Z1569,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z313 71),Z3703,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1054 u69 69),Z1749,Z2753⟩,⟨⟨Z527,Z3942,Z527,Z527⟩,Z1213,(R u7 Z1976 7),Z2835⟩,⟨⟨(R u7 Z704 7),Z4014,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1425 u91 91),Z2252,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u91 91),Z4118,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1627,Z2607⟩,⟨⟨(R u1 Z383 1),Z3823,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1093 70),Z1800,Z2771⟩,⟨⟨Z569,Z3960,Z569,Z569⟩,Z1286,Z2017,Z2855⟩,⟨⟨(R u48 Z752 48),Z4032,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2342 48),Z3231⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3524,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4136 u45 45),Z986,Z986⟩,(R u1 Z1650 1),Z2675⟩,⟨⟨Z442,Z3905,Z442,Z442⟩,(R u7 Z1129 7),Z1886,Z2793⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,(R u27 Z1328 27),(R Z2086 u45 45),Z2896⟩,⟨⟨(R u65 Z821 65),(R Z4051 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,Z2420,Z3292⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4159,Z1017,Z1017⟩,Z1707,Z2704⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,Z1176,(R u6 Z1925 6),Z2812⟩,⟨⟨(R u6 Z653 6),Z3996,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1385 27),(R (R Z2169 u110 110) u122 122),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z870,Z4083,Z870,Z870⟩,Z1530,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4088,Z876,Z876⟩,(R u27 Z1545 27),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z296 7),Z3651,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4164,Z1032,Z1032⟩,Z1724,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u27 Z490 27),Z3930,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1191,(R u70 Z1947 70),Z2818⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1412,Z2188,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3390,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,(R Z4106 u100 100),Z905,Z905⟩,(R Z1582 u91 91),Z2579⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3756,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),Z1763,Z2758⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1993 71),Z2840⟩,⟨⟨(R u71 Z721 71),(R Z4020 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2271 u100 100) u112 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z141,Z3473,Z141,Z141⟩,⟨Z953,(R Z4123 u45 45),Z953,Z953⟩,Z1633,(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),(R (R Z1821 u44 44) u164 164),Z2781⟩,⟨⟨Z578,Z3967,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),(R u48 Z2028 48),Z2862⟩,⟨⟨(R Z787 u112 112),Z4038,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1490,(R Z2354 u45 45),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3598,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z4148,Z996,Z996⟩,(R u65 Z1673 65),Z2684⟩,⟨⟨Z451,Z3912,Z451,Z451⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2801⟩,⟨⟨Z625,Z3983,Z625,Z625⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2135,Z2903⟩,⟨⟨Z846,Z4057,Z846,Z846⟩,Z1516,(R Z2430 u112 112),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z4092 u32 32),Z884,Z884⟩,Z1550,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1039,(R Z1741 u100 100),Z2736⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,Z1198,(R u7 Z1962 7),Z2823⟩,⟨⟨(R u7 Z688 7),Z4007,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),(R Z4110 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1614,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3811,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1783,Z2762⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z3953 u32 32),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z2845⟩,⟨⟨(R u71 Z729 71),Z4025,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3495,Z164,Z164⟩,⟨(R Z972 u148 148),Z4128,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1637,(R u123 Z2625 123)⟩,⟨⟨Z425,Z3898,Z425,Z425⟩,(R u7 Z1116 7),Z1852,Z2785⟩,⟨⟨Z586,Z3971,Z586,Z586⟩,Z1312,(R (R Z2062 u100 100) u112 112),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1502 u32 32),(R u48 Z2389 48),Z3245⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3608,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z4152,Z1000,Z1000⟩,Z1695,(R Z2694 u100 100)⟩,⟨⟨Z459,(R Z3916 u100 100),Z459,Z459⟩,(R u71 Z1152 71),(R u6 Z1914 6),Z2805⟩,⟨⟨(R u6 Z641 6),(R Z3989 u32 32),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1520,(R u48 Z2439 48),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R Z4097 u32 32),Z894,Z894⟩,Z1562,Z2548⟩,⟨⟨(R u71 Z310 71),Z3697,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1048,(R Z1745 u100 100),(R Z2750 u125 125)⟩,⟨⟨(R Z524 u91 91),Z3938,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1207,(R u7 Z1971 7),Z2832⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u123 Z2213 123),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,(R Z4114 u45 45),Z931,Z931⟩,Z1621,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3818,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),(R Z1795 u100 100),Z2767⟩,⟨⟨Z565,Z3957,Z565,Z565⟩,Z1277,Z2005,Z2850⟩,⟨⟨Z739,Z4029,Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R Z4133 u45 45),(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1644 1),(R u123 Z2637 123)⟩,⟨⟨Z434,Z3902,Z434,Z434⟩,(R u7 Z1124 7),Z1881,Z2790⟩,⟨⟨Z609,Z3975,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2074 57),Z2890⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1507 u32 32),Z2401,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4156,Z1004,Z1004⟩,Z1701,(R Z2699 u100 100)⟩,⟨⟨Z468,Z3920,Z468,Z468⟩,Z1158,(R u6 Z1921 6),Z2809⟩,⟨⟨(R u6 Z648 6),Z3993,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1379 27),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z863,Z4079,Z863,Z863⟩,Z1526,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,(R Z4101 u32 32),Z898,Z898⟩,Z1570,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3706,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1055 u69 69),Z1751,Z2754⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1977 7),Z2836⟩,⟨⟨(R u7 Z706 7),Z4015,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u91 91),Z2253,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u91 91),Z4119,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1628,Z2610⟩,⟨⟨(R u1 Z386 1),Z3824,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1095 70),Z1803,Z2776⟩,⟨⟨Z574,(R Z3961 u45 45),Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),(R u48 Z2019 48),Z2856⟩,⟨⟨(R Z760 u32 32),Z4034,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,(R u48 Z2343 48),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3545,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z4137 u45 45),Z990,Z990⟩,(R u1 Z1653 1),Z2677⟩,⟨⟨Z443,Z3906,Z443,Z443⟩,(R u7 Z1130 7),Z1889,Z2794⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,(R u27 Z1333 27),Z2117,Z2897⟩,⟨⟨(R u65 Z824 65),Z4052,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2421,Z3294⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,Z1710,Z2707⟩,⟨⟨(R u27 Z477 27),Z3926,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1184 u32 32),(R u70 Z1935 70),Z2813⟩,⟨⟨(R u70 Z661 70),(R Z3997 u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,Z2170,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z871,Z4084,Z871,Z871⟩,Z1531,(R u57 Z2490 57),Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
