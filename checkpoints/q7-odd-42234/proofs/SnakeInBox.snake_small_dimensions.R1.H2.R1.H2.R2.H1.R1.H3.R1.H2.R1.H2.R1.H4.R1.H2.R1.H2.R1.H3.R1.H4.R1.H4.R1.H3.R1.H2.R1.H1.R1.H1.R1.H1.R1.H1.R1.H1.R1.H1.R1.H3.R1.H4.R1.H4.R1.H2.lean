import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2475485 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 119860995244116) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 52233044189267)) (node (node (lf 253959) (lf 3326257) (lf 253959) (lf 253959)) (lf 8486322024707295297670) (lf 1597507) (lf 69825364418639)) (node (node (lf 7822230218758660702340) (lf 15301640197) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686309) (lf 1044953874094915720) (lf 130857454854310)) (node (node (lf 120407060603027) (lf 15704342545) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 1957999))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 128657491050586) (lf 55528088969251) (lf 55528088969251)) (lf 16980091067) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3211591) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447402121) (lf 55531042021443) (lf 6376103969)) (node (node (lf 100615985504407) (lf 10200743943) (lf 100615985504407) (lf 100615985504407)) (lf 7449468967) (lf 129207314800843) (lf 59930565173323)) (node (node (lf 4093911069) (lf 126454038577176) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 102157552558725185994768402) (lf 69826438291503))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 8389369933)) (node (node (lf 369309464572100627) (lf 3195235) (lf 369309464572100627) (lf 369309464572100627)) (lf 58827831861283) (lf 47834057990211) (lf 7181459491)) (node (node (lf 252219172996694036) (lf 15301640199) (lf 252219172996694036) (lf 252219172996694036)) (lf 97318524526761) (lf 14027432139) (lf 129758144315562)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 12416639129) (lf 120960776315028) (lf 7315529777))) (node (node (node (lf 630813) (lf 3277089) (lf 630813) (lf 630813)) (lf 56628540203047) (lf 140200551866527) (lf 1135028616360984732)) (node (node (lf 46732801187861) (lf 10200743941) (lf 46732801187861) (lf 46732801187861)) (lf 1053944579064422562) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 12080021521) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 5302214727) (lf 8389500973)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 122060287959190) (lf 8389492796)))) (node (node (node (node (lf 286727) (lf 2089213) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 423388948615282762)) (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (lf 26940786663433) (lf 6644342851) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 15704342533) (lf 47830433718291) (lf 47830433718291)) (lf 15906218149) (lf 58829040083011) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 34638307581975) (lf 663629) (lf 7449960495))) (node (node (node (lf 1089541) (lf 3326217) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 126459138850916) (lf 55528357437477) (lf 55528357437477)) (lf 12685058221) (lf 6241869909)) (node (node (lf 401425) (lf 3195211) (lf 401425) (lf 401425)) (lf 128104984289417) (lf 13758931139) (lf 6308986912)) (node (node (lf 118209782145171) (lf 12080021511) (lf 118209782145171) (lf 118209782145171)) (lf 16040468655) (lf 1053962173398221003) (lf 495455339820105802)) (node (node (lf 6241624093) (lf 139648178307096) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 46734814781461) (lf 131407411994799))) (node (node (node (lf 1368199) (lf 3277077) (lf 1368199) (lf 1368199)) (lf 6641602578041397330052) (lf 11732696719070832476190) (lf 105181121517887267174711324)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 102816082665643) (lf 12027664488512300269574) (lf 59930162520101)) (node (node (lf 88520954929301) (lf 15704342535) (lf 88520954929301) (lf 88520954929301)) (lf 797232803100295312) (lf 14027432133) (lf 8389501035)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 136901614297241) (lf 1761367) (lf 7382630448))) (node (node (node (lf 1417361) (lf 3309861) (lf 1417361) (lf 1417361)) (lf 96218610196643) (lf 1564861) (lf 8523604059)) (node (node (lf 86321931657363) (lf 12080021509) (lf 86321931657363) (lf 86321931657363)) (lf 4094009387) (lf 15638143175) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 12482723857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32989107363876) (lf 7449731143) (lf 139104127639781)) (node (node (lf 14966579351) (lf 138550679928886) (lf 14966579351) (lf 14966579351)) (lf 34088887476250) (lf 14564384981) (lf 16980484317)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 125358687682646) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 414381199000682522)) (node (node (lf 1433745) (lf 3309887) (lf 1433745) (lf 1433745)) (lf 252227970163589128) (lf 6644392003) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 16912449541) (lf 47832446984211) (lf 47832446984211)) (lf 3288719403) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 981886983818403986) (lf 92369177608216) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913847318) (lf 6107603027) (lf 8523735119))) (node (node (node (lf 565253) (lf 3260685) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 139653278580836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091037) (lf 51133398294605)) (node (node (lf 1450129) (lf 3195219) (lf 1450129) (lf 1450129)) (lf 8560081976655523119240) (lf 125907840311491) (lf 6913040483)) (node (node (lf 7896026202252887867526) (lf 12482723847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819226791) (lf 6241755211) (lf 495454789460115498)) (node (node (lf 14832345243) (lf 116559507521576) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 46734747664404) (lf 140203773452463))) (node (node (node (lf 9740061023700435124228) (lf 3277079) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1368103) (lf 17114325179) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 129205167038635) (lf 15503777987) (lf 59380406698020)) (node (node (lf 88520954929289) (lf 16912449543) (lf 88520954929289) (lf 88520954929289)) (lf 1482899) (lf 15906480325) (lf 59930565189709)) (node (node (lf 4228112407) (lf 128654940913716) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 51682885648454) (lf 2039929))) (node (node (node (lf 1679493) (lf 3309863) (lf 1679493) (lf 1679493)) (lf 127005338443943) (lf 1548473) (lf 6376054815)) (node (node (lf 117108525670547) (lf 12482723845) (lf 117108525670547) (lf 117108525670547)) (lf 7315267629) (lf 15638143173) (lf 60480052543558)) (node (node (lf 32437539397651) (lf 14362001425) (lf 32437539397651) (lf 32437539397651)) (lf 270246767524872212) (lf 14966989007) (lf 139104127639725)) (node (node (lf 2214846493) (lf 119859250413626) (lf 2214846493) (lf 2214846493)) (lf 12685107371) (lf 14564384921) (lf 2089087)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 11658900734476825231388) (lf 121510733373595)) (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (lf 92919941079177) (lf 111063963566275) (lf 1144036915530088606)) (node (node (lf 84023517546408279781031942) (lf 139271) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3154468903) (lf 129206375243971) (lf 15638241449)) (node (node (lf 1946378261) (lf 116558433779736) (lf 1946378261) (lf 1946378261)) (lf 12819292311) (lf 5839151171) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 139653412798566) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 68725718605853)) (node (node (lf 1812111379) (lf 3162463) (lf 1812111379) (lf 1812111379)) (lf 1400875) (lf 15369674949) (lf 7181492323)) (node (node (lf 18143619768341) (lf 14362001415) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 7315529805) (lf 131407411765419)) (node (node (lf 12684861589) (lf 126455112319016) (lf 12684861589) (lf 12684861589)) (lf 101717107974313) (lf 119311307415701) (lf 1144045712696787118))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (lf 56628003282983) (lf 17114325167) (lf 1135028616763703500)) (node (node (lf 46732801122323) (lf 1106053) (lf 46732801122323) (lf 46732801122323)) (lf 129205167022243) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 119309428007063) (lf 10200743953) (lf 119309428007063) (lf 119309428007063)) (lf 1532067) (lf 5436465227) (lf 8389501029)) (node (node (lf 10805829787) (lf 102266795671606) (lf 10805829787) (lf 10805829787)) (lf 16711622825) (lf 122610110881991) (lf 136904768684216))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (lf 127005875364007) (lf 1515697) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 14362001413) (lf 117110136316053) (lf 117110136316053)) (lf 11879686315) (lf 15638143113) (lf 131407277777095)) (node (node (lf 10404224882845128286226) (lf 15301640209) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058197) (lf 16040714443) (lf 1135037413930598572)) (node (node (lf 10805829789) (lf 136351925076026) (lf 10805829789) (lf 10805829789)) (lf 12819325083) (lf 136903762026649) (lf 8523595838))))) (node (node (node (node (node (lf 286725) (lf 140203773386943) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 52233044189259)) (node (node (lf 385031) (lf 3178813) (lf 385031) (lf 385031)) (lf 1384489) (lf 4765294659) (lf 69825364418591)) (node (node (lf 7822230220957683957892) (lf 15301910628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12685025453) (lf 1044953874766020744) (lf 127558852591782)) (node (node (lf 120409073885339) (lf 15704662122) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 1712209) (lf 7449960551))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 136354072559706) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021045) (lf 120960977551514)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 55531042086981) (lf 6376005665)) (node (node (lf 118208171548823) (lf 10201653272) (lf 118208171548823) (lf 118208171548823)) (lf 7449600047) (lf 129207314768067) (lf 59930565173291)) (node (node (lf 6241394717) (lf 128653061865496) (lf 6241394717) (lf 6241394717)) (lf 31339772813353) (lf 1744981) (lf 110621361574202983892762670))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 139654620758136) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 8389369885)) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (lf 10994520702001000833058) (lf 56630151012419) (lf 106993846205060452603936802)) (node (node (lf 252215324504653832) (lf 15301927012) (lf 252215324504653832) (lf 252215324504653832)) (lf 11879702701) (lf 13758980293) (lf 130857655943338)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (lf 16711622839) (lf 118761551593620) (lf 7382859856))) (node (node (node (lf 630829) (lf 3178789) (lf 630829) (lf 630829)) (lf 88858040197222780681601030) (lf 140200551833775) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 10201636888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1417261) (lf 14564253893) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 12080783412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286613) (lf 6375989323) (lf 68726792429645)) (node (node (lf 12819095707) (lf 126456051843126) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 118761685827734) (lf 8389361724)))) (node (node (node (node (lf 548871) (lf 2089209) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 138552693194836) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 3468402267056396386330)) (node (node (lf 647215) (lf 3211583) (lf 647215) (lf 647215)) (lf 26940786647049) (lf 5033746499) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 15704563818) (lf 30238650343447) (lf 30238650343447)) (lf 15906349229) (lf 58829979639883) (lf 15638257893)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 34088619008038) (lf 14027448525) (lf 8523735143))) (node (node (node (lf 73733) (lf 3178765) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 128658162139236) (lf 55528894308389) (lf 55528894308389)) (lf 12685058205) (lf 6241869901)) (node (node (lf 663569) (lf 3244363) (lf 663569) (lf 663569)) (lf 128105521160329) (lf 14295802051) (lf 51683221176352)) (node (node (lf 118209782210711) (lf 12080701492) (lf 118209782210711) (lf 118209782210711)) (lf 11745452199) (lf 1679437) (lf 495455339820105770)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 66524279136297) (lf 51132995510293) (lf 140203773485263))) (node (node (node (lf 1630343) (lf 3162391) (lf 1630343) (lf 1630343)) (lf 8412490009117514285188) (lf 12819325111) (lf 121510733455565)) (node (node (lf 1237139) (lf 3342703) (lf 1237139) (lf 1237139)) (lf 129204361732267) (lf 12027736546106338197510) (lf 55531981545509)) (node (node (lf 84122774184073) (lf 15704580202) (lf 84122774184073) (lf 84122774184073)) (lf 1499317) (lf 14832771277) (lf 7315742797)) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 52232641470535) (lf 7248412720))) (node (node (node (lf 1679505) (lf 3162407) (lf 1679505) (lf 1679505)) (lf 100616656707747) (lf 1564857) (lf 6376087583)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 7315234859) (lf 14564253833) (lf 61029808365639)) (node (node (lf 7969822190145161576584) (lf 12483436602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32989107363860) (lf 7449862223) (lf 130307900350669)) (node (node (lf 14966841503) (lf 139650191573046) (lf 14966841503) (lf 14966841503)) (lf 32989308600346) (lf 136903762043093) (lf 16980484285)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 126458199326806) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227950124) (lf 423388398255423514)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (lf 252227970163572744) (lf 13356277955) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 16912523388) (lf 47832447049751) (lf 47832447049751)) (lf 3288719399) (lf 113813212455107) (lf 15638257833)) (node (node (lf 981886983952621714) (lf 98966247473176) (lf 981886983952621714) (lf 981886983952621714)) (lf 34088551759894) (lf 5704933443) (lf 8523735087))) (node (node (node (lf 1122437) (lf 3293453) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044227608580) (lf 128658296356966) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100905971885) (lf 68725718605909)) (node (node (lf 1712273) (lf 3277139) (lf 1712273) (lf 1712273)) (lf 8560118005452542083208) (lf 125908377182403) (lf 7181475939)) (node (node (lf 7896026205551489900678) (lf 12483354682) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16040452263) (lf 7315497035) (lf 131407546245323)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 50583239688212) (lf 1144045712696983758))) (node (node (node (lf 11342651529) (lf 3162395) (lf 11342651529) (lf 11342651529)) (lf 30239321546787) (lf 12819292335) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 57349) (lf 46730922074131) (lf 46730922074131)) (lf 102816082649251) (lf 14430101703) (lf 55531914428452)) (node (node (lf 119307817394327) (lf 16912539772) (lf 119307817394327) (lf 119307817394327)) (lf 1532087) (lf 15906611405) (lf 59930565189677)) (node (node (lf 6375596055) (lf 136351522422836) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 51682885648406) (lf 16712016089))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (lf 127005875314855) (lf 12685025441) (lf 8523604047)) (node (node (lf 117110136283283) (lf 12483338298) (lf 117110136283283) (lf 117110136283283)) (lf 4094009381) (lf 14564237449) (lf 60480052543526)) (node (node (lf 50031738724379) (lf 14362484822) (lf 50031738724379) (lf 50031738724379)) (lf 12416622757) (lf 16040730831) (lf 139104127590605)) (node (node (lf 2214846489) (lf 125356808634426) (lf 2214846489) (lf 2214846489)) (lf 12685107355) (lf 136903762043033) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 139652339056726) (lf 1400995) (lf 1400995)) (lf 12685107381) (lf 122610245001371)) (node (node (lf 1433759) (lf 3293509) (lf 1433759) (lf 1433759)) (lf 128104447402149) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 87421443301523) (lf 1187847) (lf 87421443301523) (lf 87421443301523)) (lf 4228243499) (lf 129207314784459) (lf 16712016041)) (node (node (lf 4093878299) (lf 117657945423896) (lf 4093878299) (lf 4093878299)) (lf 12282290327) (lf 5839151123) (lf 69826438324303))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 136355146301546) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148511) (lf 6241820749)) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (lf 32438613270563) (lf 125908377247941) (lf 6913024067)) (node (node (lf 13745439023113) (lf 14362402902) (lf 13745439023113) (lf 13745439023113)) (lf 3288719401) (lf 6241755205) (lf 130857723322570)) (node (node (lf 14832345237) (lf 128654135607336) (lf 14832345237) (lf 14832345237)) (lf 101717107974297) (lf 121510330671253) (lf 1144045712428351662))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (lf 56628540153895) (lf 17114325151) (lf 995415378645057692)) (node (node (lf 29139004497941) (lf 1187845) (lf 29139004497941) (lf 29139004497941)) (lf 837765199746654370) (lf 127007486173379) (lf 130307497435301)) (node (node (lf 88520954912905) (lf 10201735192) (lf 88520954912905) (lf 88520954912905)) (lf 1532051) (lf 5436465223) (lf 7315693645)) (node (node (lf 10805829783) (lf 116560447045686) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 122609976533143) (lf 2072701))) (node (node (node (lf 253969) (lf 3178801) (lf 253969) (lf 253969)) (lf 6715398561535624495238) (lf 1515681) (lf 52232909938719)) (node (node (lf 117110136348821) (lf 14362386518) (lf 117110136348821) (lf 117110136348821)) (lf 11611234469) (lf 1044953874766020804) (lf 131407277777063)) (node (node (lf 10404368998033204142098) (lf 15302008932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148056213) (lf 14966972615) (lf 1067481769849749676)) (node (node (lf 10805829785) (lf 138550948364346) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 16711884953) (lf 69826371108926))))) (node (node (node (node (node (lf 548869) (lf 140203706269886) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 51133398278219)) (node (node (lf 647175) (lf 3244349) (lf 647175) (lf 647175)) (lf 26940786663461) (lf 5033730115) (lf 105785658223678075989245982)) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (lf 15906250925) (lf 1044953874766004360) (lf 1071984270166769830)) (node (node (lf 102815008776339) (lf 16643981329) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 5436465229) (lf 8523735147))) (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 138553095848026) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 122060489179290)) (node (node (lf 139273) (lf 3342663) (lf 139273) (lf 139273)) (lf 128104984289445) (lf 11953868503918561476612) (lf 6241787937)) (node (node (lf 118209782161559) (lf 11274616839) (lf 118209782161559) (lf 118209782161559)) (lf 11879702699) (lf 981897982156300482) (lf 61030076801099)) (node (node (lf 4093878293) (lf 136349643374616) (lf 4093878293) (lf 4093878293)) (lf 31339772813337) (lf 51132995625029) (lf 140203773485287))) (node (node (node (lf 1122439) (lf 3195157) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 139654889193596) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 56630687883331) (lf 1876069)) (node (node (lf 252219172996694024) (lf 15435874311) (lf 252219172996694024) (lf 252219172996694024)) (lf 11879702697) (lf 14832738507) (lf 1941613)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 101717107875993) (lf 120960574849172) (lf 7382859824))) (node (node (node (lf 9887797121271134814212) (lf 3195173) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 88859811084653856798556166) (lf 140200551833759) (lf 6376087639)) (node (node (lf 83418980732527781374738436) (lf 11274616837) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703019) (lf 15637995717) (lf 129757741613220)) (node (node (lf 7969714099905612644488) (lf 12214255633) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638464533) (lf 7449731147) (lf 68726792429613)) (node (node (lf 14966579355) (lf 128655075131446) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 999917878962077846) (lf 68726725247036)))) (node (node (node (node (lf 286739) (lf 2072825) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 139652204838996) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 423388948615282714)) (node (node (lf 9961593105864873607174) (lf 3244351) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 252227970163589156) (lf 5570617411) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 16643981317) (lf 47830836387863) (lf 47830836387863)) (lf 8707709976289488486564) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 34088619008022) (lf 114912791199888) (lf 7449927759))) (node (node (node (lf 172037) (lf 3195149) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (lf 16980091061) (lf 8389369947)) (node (node (lf 1187977) (lf 3293515) (lf 1187977) (lf 1187977)) (lf 6789194545579406164104) (lf 15369543875) (lf 6308888608)) (node (node (lf 6715326495144419672198) (lf 12214255623) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819226795) (lf 5436448843) (lf 495455339819909162)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 66524279136281) (lf 50583239802948) (lf 140203773485231))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (lf 8412526037914533249156) (lf 12819325103) (lf 139103053766869)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (lf 102815948431523) (lf 13893165251) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 16643981319) (lf 101715094462613) (lf 101715094462613)) (lf 1532085) (lf 15906513101) (lf 7315742765)) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 47834326425623) (lf 811091))) (node (node (node (lf 1286277) (lf 3211559) (lf 1286277) (lf 1286277)) (lf 127004935774371) (lf 1564849) (lf 6376054863)) (node (node (lf 117108257235091) (lf 12214255621) (lf 117108257235091) (lf 117108257235091)) (lf 3288703013) (lf 15637995657) (lf 56631493189671)) (node (node (lf 7969822190145161560200) (lf 14227767313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30789882642452) (lf 14027448523) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34088820228122) (lf 119311441764505) (lf 16980353213)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 128657222615126) (lf 1351843) (lf 1351843)) (lf 11658900734477227950108) (lf 122610379350219)) (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (lf 97318121824421) (lf 13624713411) (lf 1144036915530088654)) (node (node (lf 84022336846697872777953286) (lf 17046683653) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228259887) (lf 120410416455883) (lf 16712016101)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 12416639127) (lf 5704933395) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 136354877866086) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 51133398294557)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 8560118009301034123400) (lf 14295867589) (lf 6778806339)) (node (node (lf 7896026205551422750854) (lf 14227767303) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16040583343) (lf 5436448837) (lf 131407546245291)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 121510599237829) (lf 1144045712696983726))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56627600613411) (lf 12819292319) (lf 139103053717709)) (node (node (lf 29139004465171) (lf 1105925) (lf 29139004465171) (lf 29139004465171)) (lf 129204361715875) (lf 15503843527) (lf 59380406452260)) (node (node (lf 101715094462601) (lf 17046683655) (lf 101715094462601) (lf 101715094462601)) (lf 1499299) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 6375858207) (lf 138550545711156) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 47834259308566) (lf 16712016057))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (lf 127005338427555) (lf 1548465) (lf 8523603999)) (node (node (lf 99516339658901) (lf 14227767301) (lf 99516339658901) (lf 99516339658901)) (lf 7315234853) (lf 15637979273) (lf 56631426072614)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 12416622741) (lf 13893198023) (lf 139104127590573)) (node (node (lf 2214830105) (lf 126456320278586) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 16711885013) (lf 8523726942)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 125358956118106) (lf 1351717) (lf 1351717)) (lf 12685107373) (lf 122060556427466)) (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (lf 128104984289447) (lf 46734412128323) (lf 1144036915261587614)) (node (node (lf 100615582834835) (lf 1105937) (lf 100615582834835) (lf 100615582834835)) (lf 7449468971) (lf 120410416439491) (lf 1117020816129425576)) (node (node (lf 6241361947) (lf 119856968712216) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 6107586627) (lf 69826438324271))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 138554169589866) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 8389369941)) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 58827831877675) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 18143619768329) (lf 14630469639) (lf 18143619768329) (lf 18143619768329)) (lf 3288703017) (lf 7315497029) (lf 130857723322538)) (node (node (lf 14832607389) (lf 136350717116456) (lf 14832607389) (lf 14832607389)) (lf 136901614297269) (lf 120960776315076) (lf 7449976913))) (node (node (node (lf 368645) (lf 3211553) (lf 368645) (lf 368645)) (lf 56628003266595) (lf 140200551866551) (lf 1135028616763703452)) (node (node (lf 46731190542357) (lf 1089553) (lf 46731190542357) (lf 46731190542357)) (lf 1053937981860438178) (lf 127008023044291) (lf 129757943210180)) (node (node (lf 119307817394325) (lf 11274616849) (lf 119307817394325) (lf 119307817394325)) (lf 837769598329962642) (lf 6376005711) (lf 7315693613)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 122060287959238) (lf 68726792364093))) (node (node (node (lf 385041) (lf 3211569) (lf 385041) (lf 385041)) (lf 8486285992611741450374) (lf 1450145) (lf 69825364451407)) (node (node (lf 6641530511650192507012) (lf 14630469637) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12684992683) (lf 972891882010476680) (lf 131407143297191)) (node (node (lf 87421711769747) (lf 15435874321) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 16040714439) (lf 1135037413930401964)) (node (node (lf 10805813401) (lf 139650460008506) (lf 10805813401) (lf 10805813401)) (lf 12550758555) (lf 1117012018962530456) (lf 17114718431))))) (node (node (node (node (node (lf 155655) (lf 17114833145) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 128657088397396) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 51133398278171)) (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (lf 22542605918217) (lf 5570601027) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 15436128358) (lf 30238247673875) (lf 30238247673875)) (lf 12684992677) (lf 1663051) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 16644186232) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 663631) (lf 7449960527))) (node (node (node (lf 873787397950718084) (lf 3227913) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 139652607492186) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 1810525)) (node (node (lf 270353) (lf 3162443) (lf 270353) (lf 270353)) (lf 128104447385737) (lf 11953940561512599404548) (lf 6308986960)) (node (node (lf 118208171532435) (lf 11275395112) (lf 118208171532435) (lf 118208171532435)) (lf 11879702695) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 6241361941) (lf 138548666662936) (lf 6241361941) (lf 6241361941)) (lf 66524279136309) (lf 51132995624981) (lf 131407411994831))) (node (node (node (lf 1237127) (lf 3227925) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 11732412989545260630046) (lf 68725718556701)) (node (node (lf 1220755) (lf 3211631) (lf 1220755) (lf 1220755)) (lf 10994736881380318609451) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 252219172996677640) (lf 15436144742) (lf 252219172996677640) (lf 252219172996677640)) (lf 11879686313) (lf 15906480331) (lf 7315742821)) (node (node (lf 4228128799) (lf 116560312827956) (lf 4228128799) (lf 4228128799)) (lf 136901614297257) (lf 990910679573102740) (lf 60480387940400))) (node (node (node (lf 1286289) (lf 3227941) (lf 1286289) (lf 1286289)) (lf 88859811120685952352403462) (lf 9371806279240076607646) (lf 6376087631)) (node (node (lf 83418980840616371454885892) (lf 11275378728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3020251173) (lf 15638077639) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 12215001142) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 6375989319) (lf 110016824868412175078228012)) (node (node (lf 12819095703) (lf 136351656640566) (lf 12819095703) (lf 12819095703)) (lf 34088887476266) (lf 122060220711062) (lf 68726725247036)))) (node (node (node (node (lf 548883) (lf 17047716088) (lf 548883) (lf 548883)) (node (lf 441375855776923683) (lf 119861129461846) (lf 441375855776923683) (lf 441375855776923683)) (lf 68723570810909) (lf 423388948615217178)) (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (lf 252224121671548936) (lf 6644359235) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 16644087928) (lf 47832447000599) (lf 47832447000599)) (lf 1433647) (lf 12175256455500821782594) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 30790016876566) (lf 5839167571) (lf 7449927727))) (node (node (node (lf 303109) (lf 3244301) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091053) (lf 6241869853)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (lf 8560118009301034123428) (lf 117111747289283) (lf 6174670880)) (node (node (lf 7895918115861830975622) (lf 12214919222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16040452267) (lf 5167996997) (lf 486447590205374506)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 50583239802900) (lf 140203773452495))) (node (node (node (lf 9739988966106397196292) (lf 3227927) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8412526040113556504708) (lf 12819325087) (lf 121510733455517)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 129204227498147) (lf 14430036163) (lf 59380406698052)) (node (node (lf 119307280507029) (lf 16644104312) (lf 119307280507029) (lf 119307280507029)) (lf 1482915) (lf 14832738501) (lf 68726792478821)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 52232641372183) (lf 802898))) (node (node (node (lf 1417349) (lf 3227943) (lf 1417349) (lf 1417349)) (lf 100617059377319) (lf 1564833) (lf 8523604055)) (node (node (lf 99516339626131) (lf 12214902838) (lf 99516339626131) (lf 99516339626131)) (lf 4094042157) (lf 15638077637) (lf 61029808136231)) (node (node (lf 1269787) (lf 14228267092) (lf 1269787) (lf 1269787)) (lf 32988905898004) (lf 14027448519) (lf 139104127639757)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 12819341499) (lf 16711885015) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 122610379350171)) (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (lf 101716168335525) (lf 13624729795) (lf 1004422578034032798)) (node (node (lf 84023517438318590189256710) (lf 17046741118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449485359) (lf 120410282221763) (lf 136904835899561)) (node (node (lf 2214830107) (lf 102264782405656) (lf 2214830107) (lf 2214830107)) (lf 12819292327) (lf 6107619411) (lf 61030076833871))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 138553901154406) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 68725718605901)) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (lf 8560118009301034107016) (lf 15369609413) (lf 6778806307)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 6241787981) (lf 130307900137643)) (node (node (lf 14832378013) (lf 125355600674856) (lf 14832378013) (lf 14832378013)) (lf 12416639157) (lf 121510599237781) (lf 1076488969238724782))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (lf 30239724216359) (lf 17114325175) (lf 139103053717661)) (node (node (lf 46731190509587) (lf 1089543) (lf 46731190509587) (lf 46731190509587)) (lf 129205167055019) (lf 15503909063) (lf 130307766132933)) (node (node (lf 119307280507017) (lf 17046757502) (lf 119307280507017) (lf 119307280507017)) (lf 1499283) (lf 1695823) (lf 68726792478765)) (node (node (lf 3468267126628559306774) (lf 139650057355316) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12416524441) (lf 51682885550102) (lf 16711884985))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (lf 127005875298467) (lf 1548449) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 14228168788) (lf 117108525703317) (lf 117108525703317)) (lf 7315365933) (lf 15638143185) (lf 60480052314150)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 12685058213) (lf 14966972619) (lf 1135037413930598604)) (node (node (lf 10625473221738958618640) (lf 128655343566906) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819325099) (lf 14564368537) (lf 8523726910)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 126458467762266) (lf 29139809902627) (lf 29139809902627)) (lf 12685107357) (lf 122060556427418)) (node (node (lf 1695919) (lf 3162439) (lf 1695919) (lf 1695919)) (lf 128105521160359) (lf 55530505150531) (lf 6376104017)) (node (node (lf 118207768879251) (lf 1187975) (lf 118207768879251) (lf 118207768879251)) (lf 4228243495) (lf 129206509461699) (lf 1925227)) (node (node (lf 2214830101) (lf 125354526933016) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 6107586579) (lf 69826438291535))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 139653681234026) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 6241820701)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (lf 58827831894059) (lf 1630279) (lf 7181459523)) (node (node (lf 18143619751945) (lf 14630838362) (lf 18143619751945) (lf 18143619751945)) (lf 11215841098488869093392) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 8117414157133615939732) (lf 138549740404776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639145) (lf 990910679573102740) (lf 7449747505))) (node (node (node (lf 368669) (lf 3244321) (lf 368669) (lf 368669)) (lf 56628540137507) (lf 140200551866543) (lf 1135028616763637916)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 1053944578930204834) (lf 127008023109831) (lf 129757943210148)) (node (node (lf 101715094446217) (lf 11275477032) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 7449747535) (lf 8389501005)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 9150418326558640242840) (lf 999917878962077846) (lf 8389492828))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (lf 8486322021408760414342) (lf 855787295642878112) (lf 69825364451359)) (node (node (lf 7822122132367603810436) (lf 14630821978) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 15906218155) (lf 1044949476048404616) (lf 130857454854342)) (node (node (lf 120407194837147) (lf 15436226662) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 1794139) (lf 17114718399))))))
set_option maxRecDepth 524288 in
private def p2475485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c4214ba793061acc2f789730bea2e964b78ba38b1e1f3a421c91b11b6028c06980dd14dd0ee610e80b1015a0ee44bf8843130e1c443eb82b69087210c4c18ba18d662e7e3a386ce90870ee44bf821d016202b4421896704e60efc1564843893625fc5cf8842902b234440a4b9f816602b438984d709fd2e760468837102621ec19f484392fe087405880ad1086094438982b0908725cc10e86cd1086043c4ad83d717392d163c087bf168a201253dca7b01192e7605880ad0e260ada5cdc40108fd210e05880af071e0e4c1d083a7086e258c23f8401085a1f844c5481d875a0e3a073c84301cd205e087838e8773260c35987470f060a0c10e891b11b602c405680a30d9e1bcc37887c30f8a094410184830a6a156c17682ad17360e844b1822f07a20ee4431886510d2256c4b38813102e20745c98811104a226c0098051094a034c0a14b9b8506246c46d80b1015a028c37986f10f861f1412884830a6a0ab41d08b9b102e205441688970026019425280d70b2a0dac0d485ae97370c4c051887d067d2e66398872b0a66143a5cbc3d3056d2e5606d836a961b037c5864b939236236c0518107021629725c8c2510de52e3e38986fe971b198c30f4b8b905601925c4c809131d2e1e05880af07420e9c23f844b12cd2e163a487de97070ad41398966970317bc2fd897312b62dfe2c78b7d81be16ba5bdc49b09fd29ce4098a7296f3037c1b548a7919e229a5bbc4950a8612f25bac0cb02592dce1df827305692bbe2188aee96e309d43804b6f8a9e12f25b6c6250c3a179c064865303192a163298a8496d7135437f4b698bda178a5b3c4ad0dc52d9611b826905652d8e3c087f696c31d1436e4b5f84a21c1a5adc6650d512d4621e8b14969f17cc3ec4b298bf61f62590c1ef02d52b6e590890d15b6043c4768b2907662d42223c08d088e223e41e88c9111d2ca656d810f11da00bc016834b06da23a256dcb21121a2b6c1d98ad495b72b6c5a888ec95ef157459448b9919e22e256dcb21121a23a447c810515b624444048915075a00b40158147169e1fe421e834d11e12b6e590890d075a23a408288db11aa00b4015814703de2d6c48a8b0311ea17a455e84d30bc2135c40086890d26241447e80a115ee2b6c472840107962d761a2847e960700c40168b0295ef096c57b4b5b8fe22c845abc7db101d2d3e018802d0cc61a842d988f5108317a42f04821811a20844204b219642043c4768b57169d2d6620383e896af2d5c58785f511e92d5e1d087d9069623a41d788e50e221c5c5aac90515be24025a7cb21021e2d3a5a9c5970cca18325a7c8ed101a24441a988f1169e2d461a588e8969f00bc55d4b4d886e1fe2590c8f90bde23e40828031005a20344888b211016245455985e30cc6135c5a1890496971e7c3fa4b498cc6179a2f2c6630bc92d1e33187f8968b198c3564b438f161fd25a0c4b90db92cfe3c58b3d8d621bc259dc6b10de92ce63ac86d4966f2c3c47a4b358d621e2c3794b3384e61c02598c4d70dfd2cbe3d087f6965b0cc40504b2b8ce61ab4594c55f0fe92c9e41c808d164b19cc5804b2387b21f62590cb0311e92c7e016802b028d2c7625a85bc90a7233c4294b1b8d22028258cc08d02f620e442ac8d110a92c5e3ac8ab8962b19bc3fc4b138a46188a588c5d10ad21fd21bfc37f0dc92c3e018802d161b163c2d84b0b8d0e2c262908624960f1dd403c4b05899e178a581c63d0b652c063c887f495ff198c3fa4abf806200b455f4afd8e362ba257dc6690ff12be656a88e895ef00bc015828e95eb1a2c2f34af38a461892578c4d1149d2bbe217807895d71c6c5754aed897e178a575c3d915d317bc3ec4ae787a61f62572c3cb048a0aba571c78b0fed2b7e3588ade95c31c643ac890095bf00c401786d295bb1a242f34adb9012244456cc62d0fc52b5e1ab8355004d21be466886e95ab00bc016836c95a7135c55e4ad189721412567c7910fed2b3626385d10ad61bc2565c4d70e052b2641d8ac7919a228a562c6b90f9d2b0e2cb8677098e1742560c4bf0de12afe2c885b0957b17a42f14abb880e0da255cc6b10da12ade0de865f0a8a154c3a04ab58ebe1d840324ab38bd61782188c31105852ac645388cf11292a962be8aa4955f1ec42be80a0955b0b643a14aab8d661d1c3954aa984da1c443814aa78d661d3c3944aa5866a0282166c183031606245528027059a0b4c03c851501412a960c181890a2e147403c82c901412a8e2a382ff00f12a862a38622953f0fcc30f4a9d85920ffa54dc1130222297254cc21d0dc92a5e230869310092a56067836c9527062c30f4a9195122012547c4a10d9d2a36087838c9517096c1c54a898d1e1a340504a878dca1b7438b824894db004c1168a6c950b194403c4a83884e29aa540c35906b6009a53fc73d0e860c2c2a3807894fb1eb43d580a094f720e453cc06514ef205c4164a758f061bca539c811002529c6291874094df004c536c0651022233c4154a6b8ee21dbc03c4a698a42299e346861c94cb10f43fb4a6389ae1772530c4cd14bf147424c4a5d84be098452dc013011a2054468883894b320e40464a57892a1cea52ac5030a0215242c64a53878a05aa528c1250bc5293e1398702949b03e42e14a4b848a1b8a524c18d002a01e2523c035018a06b40c6808f00f1) (q (ReplayFast.packedGroup 6 0x3024601898b182a3012604cbeb13162f443138c0912fe177426e8c4498932eb44b14c4591be247c5d68963182a2a044b54bad91be247c5d64c0992ce31140828beb13162f4431385dd1892263c6048c4b0f02201421b838c9813019c0358c090cc1312e25f8967011e247c37886f70d62094412d897b12be2dd405880ad07ae1c6415a4c49897e259c05880af0f161f8c37b87f70802096c21b895f187e311e1eb847e988b2f442f04beb97a21784404898f0c4e2f44296864d12de2fac09285dd12b612fc62284d712fd31163c586f10f9a16bc06f8c02988710dc3fb4beb92ce20244c78bd1016202bc048808f0bba2fac1d083a712c610b423f8c41869a119a5f5c967020a0e344b38105016202bc21b843d12d6108423f8c3f17d60e3a61fc08f123e2dd25f5c8df123e0f5c4af825b12fe1374540483b8f06260a296cbd10a5a189c4bb8c3f171219a45f586e914c625cc2cb86691236028c3fa87930f221aa43fc81c7011a20ec46688a30ba2182424584ca987f019c035865e987b189c6034c3b84da1c025eccc0917b2259a61cc71515a130de24d85ac95a302cc0568ad0986b2a0416d4c33848a1c343714c318e8e2ea2617c70d0db930b641d808c8a5b25dc033806b0cb6197c2fb8b890c4e17a44ad8973162a19a43fa83230b2e246c05186a90d4e07cc57b808d1072234445486090ba214b42458bab0a2130ae046883d119221840fb4b83876a2e0c4af4c1d88a23072614c02303162e9a613cc231501307e31387de983b2f444028c1d1012307a612c1050719308e2918a7107fa189260fc91f11be2a045e8862700d6019c4c586610cbe307c291862507fa29c4610c7450fbd307e4c58359123e237c54086270126024403580690f6e1df416e83ff180e18644bd84b30dba1be424c4c1d97a2189c0498091123e01ac034806711be1fb44c58a8106b20d341f988050cbe189429184950f6e1df4603897b0dca1b74386824898371d643674c19897e04142eb4c178b2e2f32606c80b130d2fde05880af100211fa5e8cc0d0c4e2f444c58bf70126023c34b86150fbe1d143a489830ffa1cea60ac4070fc5304e08285d2982310043f14c0f84b60e3a5e8cbf717a2024c047864d0d2d30365fb8c0b8126023c34e4c078eb21f7a5d7c6b1175d2ff63dd873a97ef2fdc049808f0d36185c30a8c0712ce2ff44c5898f0cc6189c605846b08e2024403487f50ff21f7c3c0843d0e8a25ac1ff83590e760b72605cbf717fa262c4c786630c4e02c405787f90fc62e6e21b8b9a981302bc05683a1074e0eb44b1895b0bda03e40b64c0797ee2ff44c5898f0cc6189c05880af0ff21f8c21b840108fe0edc4b18407180b0d4c4b54c038696258a600cbab13052ffe1e187d897fb2f44049808f0c9a1a6a5fdc7830d721bc25fcc7bd0d4d2fde033806b0d12202432f4bf582de18325f9c0cf0936170a5f7c22b15712f9e24d84fc97a301ac0338bd117ce1a2432d4be7931e2f445eb806b00ce196c30a8be712ce198c5d58bef13052fc65f6873a97df263c331809100d20d4c1aa82db0e862fb63c087f497d72d0c4bf4ac1958213f25f3c98f0cc62f9a5f4c7450d9d2b26564808c97cf0e0c05880af0122247c5a1897f09ae1fd43fc87810f0a10dc21e898312d6108455687070dfe11fc14f827a97cb02cc0568be389ae1c3c2f7850297c3037c1b64bdf84b61bca5eec0af015a2f6e09283c102d52f6605780ad07420ecc4ad812502d52f5e03580670cc12f5603488df042a09225e9c16b12b52f46049808f00d6019c34e88090cc12f3e25f84fc979b043c2e94bcb931e20444c14bc98b1e16b25e3c4010fdd2f162c785ae9787202c4c7482b80ca143c453882a970702c405683a1075a2e0a5e0c2770e0d2eae3c287f4974b20344c340e7974a039c4c18ba98d661b425d3c5270c492e963a3898290271e5437848118f0a0ee633787f4850f1e5437940e78772257c5d3822b12c6039c1e6895a81cf2ea41dc895f174e0e845d285a30456258c11089830d66246c46d834b0f9e259c2cc859b021e0e3c0098bab050e20440a28813033e039a5dfc59914e52ed6331861c97570e840a18287076e0e3c4b34ba7974a2e9c4c38ba90b920ee44af822b12c608745da895b076a2eac1c0834b019e259c087838f17730a1c0a14bab88020ee44af822b12c610b45d54bb5815e02b4047891f01f2058c1a8834b02692eae5dc8982974b260c5d486b317492ea61dc895f0456258c4b98bab079a260c5df896f1752262c3a78bb18c7a1f7a5d4c9830772257c115822904422efc4b7895b12c61b145da849b1752189c5d84bb58772257c1158973177e258c3628bb5176310b4035806917612ed61dc895f0456258c4c186b30126023c48f806b00ce196c5da86150a4e125c1a58b750bcd2efe2f48972977b126c2e24bbb8e8a1fba5dcc98b176f1d3c3f04bb592be247c46f834f06a20d2c0138967093212fc26e897f175f096c37a4bab8772257c1158963043a260c5d7898b0e9e17a42f8896f175610043f2c63d0fc92ebe5d785f112b52ece2c9859514dd2ebe1dc895f0456258c10e86c5175e10b40358069070216dc5d8c77b0fdd2ebe09b822b12c608742168baa975b0d3c1a880268ea31acc3a884a30d9d2eae03388df07020d4407f4ba98d661b3c2d985ad0ea2) (ReplayFast.packedGroup 6 0x2a5c58d88048bcb280c4b788f7198e28343c58b35167e094425f85e509f2203c66184210e8a335c1a38ce18fde2a1466fca0119bb19a43fa4cd7855a11fc65a834d06b20ffc17d824e8bcb28342f287f4998f280c49b88f71012282c3ac8cd709f2331a66bcb051501332e38d87d894ab27fc52a8cca99a720b44328ab50462036c1b64a558e322954506835313b60d344e3810519ae26641d2838f04a2336449b88f70f16334c66e4cd7869a271c38c85f100a61f6450483a7071e094415a82b308fa087454a816c94ab0d4c4ed834d138e1c64082893711ee202c4048a0914160e9c1c7825114aa334c66b8cd919bb11fc19c87c50e8a2a0466dc4ad0db93366200847519a9335e49b8781152e2dd252ac93712de048c2f8805314aa0ad440283390f0229f43e28cd18e92281a52ac6910bb62952665ca031976332c65c8cd099ab0da410e82ae99a7076c5ba4cd1941a1e2c6688b57141533462108353126e25bc47b835b025a07840f481db0fea11fc334834714022a1430f4ccf8f16330a65cca031996283465c89fe999b133c2ee4cb9940617c465c4ccb86a6276c35889ff1012282c3ac86d1043a33243c087c50de60ce4189825119120aba664ccbf1009331e6608cc38d621b443e286f3043a330a662c6891009330e19c8251055932fe4048cbf141533063c08805197f1a245008cbd8c5a301a65dcafd13fd32e63c587f50cc6177465bc4bf167d32d60ec81ab03fd32ce33785d09963189c5c24c9f993e1bc2657c6cf0f8632b624d858309f932ae3e2821d06720ab2654c4010fc1329e3ac87e0994b147c24c4ca38e321b72650c5971401327e3e685d4993b1e2c5024c9b8b06140a64cc4b70db9325e1d083a7138e325620d847e99270234632882299231d143e547798e8a1cf23bbc77700ee1de2647c7590f861f1455c858705da2e72644c80914161e044b68935191226c43898719140a280c35887590da21b3c37887c30f8a120c2ad82ed067e32362648c8b90f6227e467889e99131e0412d8a050e161e945018a070eb2321e35987c5050a1b42642c6d10daa1ad42524c83887a0fa2640c07500e61dea63fc4d50e0531563218c550fc531f622286830ff131ee32b865500f131e633686ad18ef156c2e84c7589da178a639c2390dbd2cb60248b2c98e300d401c85c298df17ac2e04c6d929e0282635c1e70bcd319e35886b314653196467883698bf12542934c458bea288a61ac035007217125ebc52d131625ec31387590fbe262a451c451100914b64bd8bd7170214b4624864d12de163c2e480b3015a189c2d688a3093617f427e84bf0ba219bc5c448a392fe3124296864d12de163c05980af015a189c2d6849b094216bc06788a30cde263c61a84fd02ca12fc62248a3826e246c05185d10ba61a9c354855b038a067c26588a3119a217c0fb4c358a5a024403488df123e039c3d287e918692f5e624852d0c9a25bc2c785c9170225ec5e8891b0146236c31386b117ae17f409b8c5f0b5a12842d786f1159a1bd42ea85d106422a6c05b867110a3023408a883d1192214262fc4bf0a5a19345c08c490b92189c5e88bd70bfa1ba44b7858f016602bc0568809131e19bc2d685d30936041427f85af019e058c1eb871c97af25ec5eb896e988b04142ea4bd78d62163c48d80b3015a028c46d85ad0936128463284fd159a1bd42ea8a9b188a259a5c0c80d17012f0e3a787de97032e044bf8bc3170225fc4c58bd718be30e44bd86b10eb2319c6328c6989361b3a633cb81167a25fa632c0b3015a2f3a631c6b11835317e2fa8bd697871e2c5e14bcb827a1aba5c0c52d18c6193462f870f17962f443138b810a46189462887e918452e064b788df00d612f45d68963016602b45c0850498c7317c5e5852d18922f4446f891f18c62a0456b896b12ce202c5a8898e98c701a403585230c4a31443bf8c2298bf2f2c387852d1892189c62f898b0c9a1da44b78c618dba163c61b4c5f80ce01ac3ed8661187317d461c4c5d897e140a62dc0e712f52f2e4058bcb189331244c3880d12e631244c38bd100ce01ac33085eb0bba17ac405898f17ca12fc4bf8b3f187225ea62cc5e914c5309621b8c2498ab06843544c538d721e545ef4c358e761cf4291821b186931265b6897297d7008c0648ba696db2db42f48bea987f1f444074c09886e259c05880af087a25ac210847f02b230fa5b6cc4917a214b42f381051812259c5eb8beb016202bc047891f16ea05645b6834d12c60e9c1c68437084211fa5b6c9670bce0414065891f011e2dd40ac8c55004a02c4056896b16da0d7429180e712f6314c1c68393075609444af8c57848a0ab262ac8df123e2a04013896b069e258c1d3838d18a710f45c44c4989ae3122628c08f00ce3136066818c98932f5c4b78beb0c4e133c4bf84bf0be2256c62687cd16fa3122604c52d17a23024622cad7092e312c3124c0997a214b44b78bd7188a25fc048808f0126179c092895b1812260c3db86b90f060d4c1cc834b12d62db440289630a0e263c1d980df0e622b8c1f1836a9813023c46f891f1811313e06f85b2989b1bc43c58b8895af237c48f8ad69897023c033835306ae0632622cbd717a202c405784d70bce1fb41cc839508fd30262f3812906a60d545b68523004d300e01184dd025a179a5f5c62717d6))) (q (q (ReplayFast.packedGroup 6 0xdaa44bc8d1112d2a2606281ad02051796109824e8553014c0b1413382660d4c4ed85e505520d1423e8a8914061c6464b8ab5141a31744cc810f162531761a689c706a6276c50483a719852ad61a989db0bca04cc1548a8914060d1464b8a090b920d344e383a708fa0ce41f0896d11ea24d43f888091416330c4cc85fd021e0e3c1c6831f18ba29540fa81f30892222c44888d1117a20b441f8ab5011a1f142af87ca98bb09443f8871907c224dc4b6893511ee3174502870309a22a0262ecce50f92327c2c18c5c99cb223c37781d50bad330e4e38719126e25bc47b805302c6033c1b6821d056608641408a81004612b4268810309fe1bfc03a85730b19325e23e880b19aa28344cc8ce50e3233ac6778a0496270ee43c58cf714092a261a989db0bca04cc1548cc319e20d1c1a28339126e25bc47b8a89141a203c3378bab140e325c1288b35140a2a0426886ff0f021e9c66e80a114022a140c48b1299ef19bc1dc85d70f0233d625f86fe992f2a24506866f192e2814679cbed0e0133c623e880b141a33ac5028cd513323394677c3b90f021c02672c10f04a20d344e38cd9874a0e3a66ac0530bf605aa661c2a9068a0ce42f28713140a325e5a28a89926e25bc4048a0b0eb21f143c0880515122804647c62d0fbd0aa61a989db0bca0aa438c834d138e325c2008477191e1c643ec85fb1332043c1d28ca919a9325e1a989db05520d344e387190bca25b447a896f11ee11fc0f78c9714120e9c52a82b7056a0874121825106d20db41c781a5021e04444cc80e503fa211c03c88cd0a5620bc032840d141620243b98a0d0fde19bc31386a8992f1c643ec85fb1332043c1d2838f04a20ad4026814495231c1450242a9855210042108a911415323e5048c9706d2336410e8251056e0e3c0298b29821e2662548cca714050aa65018c8f06a6276c2f2847f03de2ca45048a55056e0ad410e82a9141a094459a8a0504e22a444cc810f10392a4649b896f03f6028433784d51756281c3d386fe855324dc4b7880914160aa43ac8a050da209c435987df140e18b43d28a9114012ca623f8a03191e179449b896f11ee202c5948a0d196a33ac3378a05198611fc65a83ff15021f6426884f30e061bfc24c82710af21ce43dc4cc391ee0adc15a82111756281c1ff834d05a2093a647cc8f080210846538a0a991f0d4c4ed85e50e3628243898a0508fe07bc52a82a9168b33ac50642a988fe07bc40482a91415295602680531332043c1d6814485531d6455c821d0d621b3c4b688f5055a330c1288781168a1bd440287cb098a198c2c486a9094a190c44c88cd105e0194116834d138d04ce1a989db05520d344e38719020a17942e4893711ee04cc1a2834708ea0d6c09a813103c207a40298b2914120e9c1c78251056608e401384ad19ca20141ff82dd0e6a1b72099c35313b60aa41a689c70e3204142f285c9126e295450483a7071e094415a8cd900a611fc0ed813294ab24dc2e487d90bf60d6c09842a9991e0d141a38475126e17942e4835306b604c40298a0305522954672ca0d19d62814506893711ee0ee43c08a8119c3134437f4a55926e0d4c1ad813503d20784677880507fe28143d28a54991f280c15485e50b92323c670893706a617942e4880f084211fc1ad81db026933865018353126e20345058759165204cc0ed86e0991f280c154810506a6276c2f2880b101228245058759191e281467086d1043a0abc15b825100a620744cc4ce18f9a1acc2e98a070cc6335e3d28804991f0d4c2f285c9140620245058759055224dc37486b119c2014c098813319ca008466b42a98bca17243898a05191e0aa46758a0d19df0d4c49b880906b6282c09a875903d2330c676c7811009323e38d8a090e262814358810506a6276c2f285c907c20a0c49b896d126a33b4506880914161d64368821d069a271c1d3838f071a094413082ad00a604cc0e0888f191d33b63898a050bca33ae3c583b899c3172449b8cc30f0220140f4835b026917961a989db13fe179450284d70e260d3457487030dfe271c504825104e21e041d38cc1926e25bc1c781050bce330457f8a0c998f1e0437f4cc18ffa2c6a654c251071d29561ac82dc8dc332a423f45e593fe295437085e49973097c35e86f28dc31c64574896f11ee32e419c834708ea1b84506878b0f8a1d14670880e8dc311f41a28719126e25bc47b8809198e282c3a28749140e2c6c3fe8a7d0bce17840f68185099e138c01382390dc132e638c834d138e0d4c4ed8ae914120e9c65c8cc1141a2ba449b896f11ee203c210847f150232d425684cf09320ffc36e85e70e6e198c673cbab140d330638c8ae914120d4c4ed834d138e0e9c49b896f11ee20245058cc10802107c20e836900f2087425b87e10e8a1b82447c78d0f1e02344478448998311fc5408cb5095a133c1ff86dd09320bfc39b8cbb8a8e1df265cc5f100a605a40b580cf08fa0db410e82b68bcb32e452a89ff197617946608ce7141933a63ca87f499cf280c358896f11ee1e2c59a825119ca0ce41a384750f8a1d143ac8ce114153396501896f11ee0abc10e86d10e8e1d645038a0b084211fc1a68359196a093c671c2d107fd330650186b1126e25bc4048a0b0eb21b4410e8cc7055e094466086f299af026c1404cc786720d143e287811637) (ReplayFast.packedGroup 6 0x9a48ec94f004d23564ab802691a3252c01348cf9256009a466c923004d23264a380269187250c01348c1924e009a45ec933004d22ce49f80269163247c01348ad923a009a04bc097004d025604a80268097012c01340498092009a022c045004d00ee01d80269127235401340998132009a023c047004d019644980648027224c009488191262202414c8931051023645e808c915322f44564831919220c240fc8c9103d206e464881a9033233440c4867919a219a427c8cd109d211e4668846904f233441346c391a21b0a41ac8d1106921d646888a890e7234443a486591a22192422c8d1108921ae46788729097233c435483f919e212a361c8c10d8520f646186c28b4322cc2d0483591621682046c83f011920c641e808c80cb20d4032482f905e019240fc83100c9004e40f80129037206c00948199032004a447c78b111d2a6e01f8a9a94bb010452e4c03803e300a66ac3dd19a9342e1d38ad4955f012c5574117807e045a0fbc0a703ed039601680e4867f02a419f422f805e08ba119c02f046508c60178230823300fc08c4115807e0452132c04104c9098e020826284cf010413344c980861322265c0430995129e01884a6894b00c4252404f8056013a028c02b00a1038e01680e296eb1c5457445e585f617925b7c03916dd16360238b7489c3012c27043498166163207ec03501f9040601a810081ff00d407f4103806a040a188c0b106910156022805485cb0b9418841ff815e07fa552c04b154904b6023812c825f011c0974131808e04c213dc04904f504d6023813484ff012413f428180920a0213ec04904f912f601c84bc849f00dc127424b806e092a126c0370499092601b8248996b02bc65a4a89806a2a2262fc54318bd2dde01c8b769a13014c0b54d078a421d02682c4df0e0d340e290873a9a0309441c54cfd8a421872099c13308a2283421b8cfd0fed33fe29087a70e7533f60998451141a24dc4b7844d089e028421b8cfd0f0a281c3c084370ff219a45008b0b0a420fec3a14cfd962a27fa67dc5210b0133e633a8b9c99ef0a6427f4cf188861fda677c05302d9339639a86de99b3090c36f4cd3895a1262664c76b0e76150c36e4cc38b2e27fa632cc650119330617f82dc997f160c3564caf8c86327e20787e299370c8c190838a992f111462ec6750ff12fe60d3836a9067019445e8832969319e458dc5970ba12a463e686ce94ab281c44dc7490fc122363168a009073043c66c4837820a0e3a40ac7170fb111e63588a02859b205400942ab917a226a099c35313b604cc1eb899907420aac5018719059a043c1c7838d08f228341dc82510f022a4223cc13307420d4c4ed83d914120f2c4e383d713320b34087838d071e17241558a0307c2202450585fd08f2043c1c6838f063e09445018719050620dc50287010f4a33445fc4837821e0e341c7831f14061c64141896d11ea24d465c8c9f097e13142638837179a166c52e81c714aa326c35648378fe225b447a867108922fe444588d118b911e63f882510e3225b449a878119ca1c0450242cd82660f5c4cc835313b60f2c4e3847907420aac501871913fe0b34141896d11ea24d44468a05107228343fa87f70cea19cc221808d163620dc1c488cf104601440a180d114ba1aec378848d0f9d2c6e1c786f7020a12fc53ecb490fe920e640488391415223638c84d70e0609441388cc0907324dc4b688f5126a25bc65c888d04a2098458d8bf90ec21d245038a7d03823174468883910fa023419f85870f9131763b08cd297f325b447a8c96963724dc4b78b1b100a0cdc34482d71402281c540c62d1709223665c87f107c223d449a838f0de60e2c37b81d1020e1aec25f801310322334660888d061e1122166c2cd18ba2832166c7811012201450586630d1228043168bf90fbd0aae09983a106a6276c1e589c707ae266414182ab059a043c1c7838d063e2a0465783b9141932be4b688f51012282c3ac8c978f8a1f0c3f08589081e103453bc33f00ca29dc43e4a8184a2043c3c08a81141a2a463f985d7097e1bbc5484a8192da23d440488051416198c3ac8bcd0f9a2a02646c6b10de21f3c24684c895031f843ef86cf081e1034320848711330194252882f105b233444c42cd93fe0aac09983a107b20d4c4ed83cb138e0a0c4b68935105a283462e880f059a32345408a0509ae3304128870295032cd41308a80991b27fc62e828312da24d41878a81140a135c644c2710e052a066448b3e859b3374500893712de23dc3a28747140e2a041688aff150a1874166861e950329c45404c5d8f021e2c5988a04905b0e841a989db0796271c141896d11ea2024505875919921e043f087c50f86103c206858900ca20b4468887d067e309e18a831307150aae09983a107b20d4c4ed83d713320f8438982ab140a1ac4613810f071e0e3462e8a0d167e1e2c3fa85cb0f9d31762e486b112da24d43f8880919ca282c2fe8c9f0eb212fc6574c278e262814099835313b60f2c4e38283126e25b449a88f718ba283459a8b3f0f16098466e8a0119121d143a38a0715fe309a644c6b115721b3c3e287c3045a120c19f8587191931764ff8713140a1ac41a989db126e25bc62e8b1b0f021bcc1308c8898bb27fc3898a050d620d4c4ed830f197e20143c08c890de52c4e2008ab5819e)) (q (ReplayFast.packedGroup 6 0x35fa71ec2cf0e7938ee2c785d29c431014070836a9bfb007c00d80488a13282c6fe866f0ce619d433185091432282c41acc590f1628da284ca19137e290450583b11c3617fc488898912a21fdc532843f13d229646fa89a7106a0da41b5821f01a2036c71b82cd14f2142435f874b0e5120d650c8a6513d2282c6fa89a7131225443fb843f14b226fc5208e1b076224442ff840507ca0f8c53c8e3b06da03447108a3d06aa0d5c48e84810a46374c166883509ba1f3c35e8a369c4338e435f8e209c7729944f483671c7628f41aa8357123a148c2678dd29c7729944f48911122626244a88e390f9a1afc35c8e21146e02d406081050bce0d5426e804a9c731cac29987309bfb19bc50c86730cea198c4df8a410762386c488898912a228bc71784051c7237f462c8a369c7324444c489510fee10fc52c8e3314f138de42a8873058a0fac05c817a9c6b1db43724e338eb616243e14dfd84561ac45f787a11bf938c60fb86aa9c5f08ac1b44e2d8e8a38ae24d86d49c5308ac36a48b780ca22dc3244b19863a2c62713c57718bd389638586e29c471aec35e8a5a9c431b041668a59087e1e743fb4da38c62368a70fc78514c9387631f863b14f1386e1d88de29c330db42d4c7cd0b521b4a70bc62b14f138563e686d09c271e2c5324e11843e089c5d94e0f8bc6178426e84d90d36026c13e4e0d8c52382e2c88b7c9c130f941b54e078ab21442702c5930b2a29ca701c12502cd380635b88189bff167c40c4dfd8da6296429e8a789bf70db406785c117e6189c3e6860c9bf325f44a28a7a9bef08ac5f9c6d317e60db26fac5ed1be704942f04df18d7e37be2ce87ce9bdb1ae43e7859f0b3a37ac3798799185a2064160821f041d37ae12c825514b537a663288949bcf31645698b310afe07a434d4de58dc61b7418482489bc7100c11383689bc3227c44a4ddf8c5216ba6eec43d0719376e38486fe9bb31e1466e4da9947212fc4aa89150dfe1c0c19987b90aae15e46e98da9016a044446a827713d5374645284ca8e4b123c2b487251ba2072c3094dd78d7237563858a389ba31b0439287891ba1374e25984989ba3184c61681771031373e19d87c89b9b110421f8a7a9b97039440d88489b9305dc5374d9b875e04246cd83689b8f211c4174dc5808610fc3fa85691b872b242654dc18156029c3564dbf8d621acc4fa87a513ed36f65088665143936ee4bb801f003600744594db9894e004c44e4db5891e156c2d785ad01b214d46da4d959b2a05e26dbc1c50176065c0bc4dab8d621adc6d54db5894e225444f8a730d7a132a6d9c43f10a136c64278c2c9b5f0d5413e4dad83ee207c4304dab808615846d4c4cb002622926d3c7cf06da0da435a86b701c203642018a731716369631d8da3894616b26d0c6b10f9d367e4e5866513913676500866513fd366e2018a6e9b33216c0fb4d978b2218a435386a915ee20c443081f7032e18326cac85514b1364e2cb85d29b231aa4595863b14f5363e6c783ab0762270a6c7c9ab074e26b26c5cd8b1b1b19a43378a0e9b17286c3328a269b130b2c39f4d878c5a288a6c2c6910d26007a6c1c5710af6140a6c0c90d129a26144d286a90d4e07d40f98d7f8b12161c53d4d7d821e175a6bdcd7b135a0ed44ca4d7b875a0eac4c84d798c5a289a6bbc2750e0d35d64f389f91aa2290a6b9c4ab0b8935c604f85771adf1d0c49782da9adb025404c86969ad7012c02385e29ad315ec27042878d720a1a6b3c62d1441356e6ad8a3f0e9e28c26b2cd511ac72eac4f24d61947e28e46afc7830e5135760f2818c9ab728fc6a98a309ab3319c6abc74f0d9d355646888c31aa71acc3674d51887a1fe25d7ca31138228e45d789ea9a9f1a542bf869b013607a43dd86f90bc535362bf87bb0d33026c34e46958d32027434a4d4b8132025434e4d4983d204ba6a3c4b509f9351625584fc9a8707a409a4d4187020d3c1254d3f8b8617042a7865f036e13d40b64d3d84a60e3a69dc7490eb228aa69cc18d0c4534de25985230b8a1cec49786230ed6291a69ac62d143934ce4f08957138534c64ce810f13bd34ae012821b0a4a1d0a493c9271a561f7a697cd2d0cbe16f2696c5c3037616f24a5cbd10c96252a695c7e1080e18b44e54d2986220c1417c873c9a4f03e40b34d258c5a22ca691c495095e343a690cc150fbe1d644e64d1f8e0213a43834d1d86ba011c024839e9a37188c6878d1980ea063268bc037006a0e0268ac04b00921c1a689c7cf0dea34462e6838e9a1f1cec497877e9a1b1cf4372892b842624aa4abc22b1575254e473895f129f170c2e0854f12971854327892f00f1249e49387de928f17d44a1c70f0fb124fe259893b8a46126249bc5f512671c543ec492f8e760bfc3a1492b85f60922493c62d13e1248e1148ab8804f23ec013491f91ee249a477c8ef12452476489891e91b3243c48e48d5922e2352468c90b11a1233e47588ce919b238c46648c9920e2322461c9031185230647388c0917b23cc45e48b391fe22ca050c8df014122c646f88b0915b237445640458066011201dc8d70075224e01488928bcb00dc2f2405580660152027c0a5009d01460528050809f00f40274051807a0142050c8d90141007e00f80a0803b0074050401b80360282013c93b004d249e49b8026924724bc013491f92a6) (ReplayFast.packedGroup 6 0x187c73f816f05753c7672a8de306da087c74f4e6b81be0ebc70d8ad506da087c749803f007a050a0cbce6b137e25744af88e7124a3c743fc87f5088210fc3c08bab0f22065c4dd4f1d9322198c3378f0b13653c6e33789b30cc604942f384bf11ce257c1f084370fe60f04736839f13723c6612886f69cd739ac3fc87f5088210fc3c08f19141625bc47b896d126a339c3c881969e3337043fa87810ff210fc2208f171482243c4c3894d17561e4451d819798ca216c0cb4e6d824a0e7c1aa835704f2347473684dd15e9065e35481f7032a10140cb8a6b07d60ae439e4f178ff211041d88e1b1e222b5435486a71e2b07dc42e858914f139ae331866f1cd62664783cf0b13fd39ae7838f131cd53c1e7838f138156029c3574f0d934a3c2c50b4e6b8bfe39ac4d288e112423962735c66f0bfe3c3450b88f9127239661d88e591cd53c1e783866f1e2226947868a169e230ec47104f0d8cc63c2a783c66f1e0e01740318f0d142e24e4787c3b11d553c363318e1b134a3c2e0928f098be21782783c43f0cde19cc33a8f0711f224e47824f079e0e00c401685b29e0f10fc33986751e0e0f044908f049e0f1fcc21b866307c23c1c02188d70082248409285e706aa0d5c68e84dd0dee2512783c43f0ce619d4782cc6510b63c0e0fb8d7f0d5d373e3c98dce9e03110421f8a589dff1fe421f84410fc61f7c3538e49081214e453d4efd8bee3ada77dc6630cde27242f68df51386363c77cc43d1def0e3408285e09deb258c00d801f003a233a779ca590ebe29e2707c125073e0d541ab8e0f1a39223631e888c9b33370472486a918ca067c6cc4ef18c5a305248cc511115e019448c80128397072c05d817a9ddf189c7724eed83aa19b452c4eeb982a189c2038a0d1c5e28c4774c36b1dcf033c772c4b90b893b8e00e88c09dc3363c1d98ed513213b7e00e88d89d93279c76489a4956b305431384070cde3b7c56a8ee112e22ad46374ee1995e3b6c01f838d12593b7e60a86a10cde198c76f8ee1014a25c46fa8ab312b204140a24ee1982a19d42038de30c8232bc76d881f000e21640bd83e89a17342c4764edf963e23e46fa88e09dbb1fe449a896d11ea3b6e3398675182a19046f18a7914b23b663c987f69b8f371c0724ecb8bda3b2a76bc5d70ba202f408a4ed58cc619bc6fa89b29da702dc2cd85d29da31e5451a4ecf819e1702766c22706dd3b2e0928b69073e0d541ab85bd09260122764c6630cde37d450b4ec78bd617e44cd4ec58c8236b435647238e460b12761c02d00562b6c0a14ec193b626642f989fe9d7f12e43734ebd824a05a2755c43f08823aaa75dc0431d7300fc2eb4eb7897216f275ac3691bc6087c5374eb38b3602ec2e94eab9bc629e452c86731d553ac625985bc9d5f082c1334ead8f2229622d0c00d00221682755c85d14b22bdc0fb86ac9d53071c3544ea783ee31e2393c72705893a96070836e8be717cc6f94b119c420dac06c817a8d031a045884ea38ad21742750c68116953a7e24e8e498ce6392224ecc65093a296274ecd7f0d4d3a6e35989d09d331e2c4e74e8f8f0a2742743cc6514b2387473f85af0b5a128c2508b8b01ae0b32731cb1513921fe433a86630fee15ac3c08961125223a472e8e871d2e264c731838b04b6094474689ce9cc7397433a856b1cc23a3c2d7863f1cc53a5e2f885e1020a04941c689c29d0f16a46328a59011a220c7458871016e02e406b838d1d0e0fa274ac22104523a4e6328a591c3a3a4c73f85ae9d270374069849d971612741664e63811a396c4388e62991b10fc21e844112c224a447486630ce619bc3f988211392229474785af0d4205046468105139e3a4626b85e69d1f30b44278a5910aa1f342ca86d1023205040fa8e5b02f60bac1f54e8d89ae1c1a745c7cf1d131adc35a82cc9d0f3a1c20c4e618ce619bc6328a59011a30b44418871109e3a1c20c8e1d0342069473085ae9d0f0bbc17b828d0da22ae435b82669d0b19bc71d4e8383a60e32740ce1d16fa39fe2c98595059939f610b82da9b6711046d94e599bc6388410f879d1cb2110421f87f31b2139ee07080d9171620bc539882704aa013c1474e798b1e286a73bc1250be2178c2678e7586aa39ce1ab88d49ce304947374e6d9cda09dc2f386871bf939be2f884d70bc539b613b84df1bf9392e3c28a3a9b23392c0fb8d909cd70db406f8de31c422b543fb87f90cea19cc72e8e6998ca296442d8b8b1c3a399e0fb85890d5d399605280a905250aee15d83ea9cc71f3c35b86b104ce0cf41464e618b2a04640a04e5d862e0c84146483d8f9e16c4244883c8f3b1fe433986750fee388410f802f1cba089c10f822b005e18ec70e8e11106629643e7879d0f420c7441e848907ce0d9c2d84e5d9caa39742c985ad1cbf12243e74e5d9036206442c8c2d02f60c741f64e51844a388472a8e5d06ce394272ec5af0b6638142518b8a9cb7319452c8b8b1c3a128c2d94e599c421fd43fb86750ce610fc72bcc65185a29645c58e1d093a395440c4da7845638646d34e558b2a03642d7449d8b2612742d64e5386d603644a689851b630e3464d8db1022d39461f48b1907cd393e2d68e4d89361b92725c85b10ba319470e8e4995ee1a9a723c9030ed21e144854e458f0a28aa721c6b3142939061ed83c3132938fe3e287c30676)))) (q (q (q (ReplayFast.packedGroup 6 0xaec4df89a714320ec46fa85ed1df227a215dcf130cc6193430f861d02de19bc33986750cc62c6447289251dc226cc4c88df5135a299464d8c831062101420182ba963319bc33183b11632339e01f8041124224e41c78df512592c661d88ad51c3619cc33a8b190fee0fa41f68405063a3c1258cc6730cea10fc3f98f01106221844398507186a3c0c202836906d60fac10f80cf01aa0b142e282cd0e3e150c62f86bf01261ca45778bba8f3b189c729479b8e162cc20cbc36b07d20f9c06c81cf1631020e0cb80830ff2110421f879b12ba24944da89b10b2218a45be8d968f371fe421f84410fea1e741d7879b11ea25b449a8a091402386c3c88b951e0229e46bf862b0d4d1e6e7068e51144618fc31d879a8f3b1fe43fa879d11ea25b449a8a0914020ec43c88f011c36339c3178e1699cf24d44b688f5107b1fe421f84410fea1e4441888611b223664202836a8f3b1fe43ce86290c7e18ec47e893d12ea3c3c511479d8ff210fc220879d144625344c28d968f3b370478b40838cd219d433988fd127a25d44da8a011446020c70d8f111cb210fc78088311c3a0aee4308f02832f17fc0cb82bb0ff21fd4220843f0f3a25744728925137a26c43c88a5910aa387467383b31079339e3fa878b137235444d6895d0ff2239c4af843707c226441e08e6d1366163c588c7f50f161fe42208e9d0f9d20f6201836916220b9c1f5479d8ff210fc22087f50c4e1e741d7883d141625bc47b88f512da24d45048e1b19ce1e445ca8a5914f214ac29f853b15de394c7148a029ca71da43f7483d875e1fe421f84410fea18fc31d879b121a25344c287911ca51e6e06f83af0ff210fc22087f51c362b541b68dc10456087c7358833010a2d2c3cd8e1110791e763fc843f08821fd43ce88f512da24d450483b10f2220c44308e1b1b2236ce2028bf89b2307dc6bf86ac8f3b1fd43fc843f0882354431f8d91121a25344c289e7134a1e443c58a59146a38743ce8403044e285c2c7836f01b236cc2e94e9d8ba2123c6e24d918ff210fc22084370fea35441f083b11c362b546e08d9111ae246c4968ebb124224e41e08e6d0f16251215dc6270cc619d433982bb12ba239449289bd1362187c0b78e9d13220ecc06f836b080638747808f0c9d3b2494472895d0ce619d474e8f0d8fee0fb41f482e9063a387452c4e9d887a3c6c4d642bb8d3e19cc33a86630c4e0aec1d78e9d141623d44b689351412386c30f816f172a3aac3fb83ed0f021e143c982b9140e29644398a790e7a0b1429d8769043e08343698a029d571fcc78087c30a7e29e274ec3af0d42037c74e80a5028d3a761d786730cea17fc041890d129a3a743fb87931ca7394c52c4e9d8106253448683af0ce63c04729cde31c390aee33786730cea198c31382bb12da24d4504899913fe0ec470d861f02de3c2c4ed843d14ca0e2c64d83ed0f0a094c52c887305890aee33785ff0576394c4c2896512b225c41d8843d071a0e2c082825b1cde25f2729c66f0ce619d474e890d129a279c21e83a314ca394c2018e1d0f26296274ec6730762386c56a8e1d1d5610f44968f00857719bc3318f0d0576256478589708f3b261c48783e1086e0f0473642bb8cde19cc33186270bfe0ec470d8ad51c3a0aec72c89211e1624e215dcf0111ae248449c81250c3a179c1aa8357092e012a0cbc3e1032e0aec6a88d75135a276c4b28e9d1e2d0aee33a86730cde0aec4ae88e5124a26f44d889ad1b1e10f45328e551b620e2c64d80df16fa29641b682031cfd0aee33986750bfe1e741d782bb12da24d450489db1c3610f45328b95071a0e2c64d810704a6296442a88730f0a05ec16283ec857717fc78980831482279c21e82bb14c9020e33986751cd610fc041479d8cde19cc33a879d12da24d450489db07623c8e21e8a651b620e341c58c9b001a003c05b80bd04b629641b687cf0f0a08ac361479d9e2619bc33986750bfe1e74486894d13ce10f41d18a651ca6101420187931e091e76788879d1d57396401f80411ccf0e4c4964e5987622b5472c479d87622b543398675087a10fc4968c651d56216c7334197832e1e743fc8441087e3a744ae88e5124a26f44d883b301be38841b586a7080635fa74ec7f9087e11041d78e5111ea25b449a8a091c362e5474e4e51875e1fe421f84411ca2378c09b8d809e43087c1b64e519e263924735479d8bfe19d4339879d137e25744728925137a26c41d980df0b6638841b5836d0936100c10e8f1d0fee1e1472889bb136e3c7e3b486e49e3b19cc33a843f0fe63c046328d7f14f221ec29e833f0f8d1e7633986750bfe0ebc3ce8a0b11ea25b449a8a091c362e5478e87f70f021e143c98a0714b235fc42a88730d5e3c7c1b6821d0456280c3b486e50e760d541ab8495123d3c7e1d780d1027e05ec1f483ed06ce0b14104828e9e3b19bc4ff893512da19cc33a8663086e10fc3f98c651e392e562028b949e3b24d44b688f511ee25bc6bf8b8b0d5e1f2429581ef06722bbc23f835506ae0e5448f84cf0bcd1e762ff8f131e3a1fdc0418a4105771e4c33185ff1e26020c486890f130e253433a867314b20aec4a683af01be3c4c52c890d06da087c740408381be0ebc33986751cd6020c3ce836c9e3b0ebc71086750ce610fc735890d129a037c1d78f1c85770b8c2018a8516fa) (ReplayFast.packedGroup 6 0x3c362fa8eb6922710f41f08f0d1226198c337880d13d2269c2f9c5f314313c3621e83e11226198c3378137101a3b244f48a191e0717ac55985dd0fb204a477c864f01fa13942e14ef998de3b86523861e9a6f15d429349138fea1e0469b864b1702193c326891313d201e45d58a3d125e0d5c1aa8523123934de3fa8781101a27a45d58a3d06ae0d5448e8d1b9a6e148c68d8b1196221872764c3c31d7720344f4408396ae020a755c63d18293a76372892b0e8139ae49586de9cb318fc0708bc49ca312b43724e319c2216942c486a69c2f16cc2d8863b1c2136ce51d86b31459243e35486a7038a3c5247fc5890f91210629f88b6907b1ab42c488b6872b19342f685c101da16f461a81250bc6124c1aa804a863b193430e88410a361ccc1ca42bb876238bc71484011775020e04185a307c20aec3fc87f5086e1e0441e89bd148224344878987129a26146ba8bab0f1628ec51a88ff134a0f044a78a231b32285c2cb8953063936062888612863b1fe43fa87911e02211418e8403044e0dbc76980e492a718bc0b9860c863b110421f88310639253e3268e6d10820d5c1aa8db31a2923fe1f08d750fea1e2c51a8bab1476261c48789bd0f0204dc41f884114460ebc5ca8de3026e1fe44a689850fea1e44780890d087e29e43158d809083193430e835706aa148c68a483f907e1a541ab83551082345241fc64d06ae0d5468a85230e8624bc31182db148e09e468f894e907b203c15d87f50f021fe421b8d5101060f8441e895d135a2eac3c589bb137220fc4c883c11c2e37d447f89b312a626d270bc8e71c2e366434a4e1791ce257c3268e6d06ae0d544608db39ae2148c34e8b1183ca188a41fcbab13761fd43c589b91aa226b43c083e1026e20fc47f89b50fea1e2c4dc8d51135a25743c0835706aa23044a989b309ba179c1cd870692a7165c58848ff8c9a187430f8523019a0d54460483f907e1a541ab8355118221066b884dd0d3607a455e483f8c9a0d5c1aa88c10a46188c3a1892f148e0b6c4a982791a3d20f604182bb0ff210dc6a883e1076220fc47f8ad51c36210434a8db31079383e6bf8e309b67235c490892d078236662f68e0e90830ec470d8ad50ff210dc6a8864d186a20f4490892d10820f047654ce78d5a14dc3544c0b8a761a9a4bbc2790e0d23fe1d88b9515aa386c3fa87810ff22eac3c8878b12ee1a5447f803d00822514147822b0f3625024bbc64d12ee00f4020884105220a3c1158c0a92ef19346e08b95087e11047808d7f14f21a9c29d853f0f9638a44bb8c0b8bd2170475b80cf14520db4569828b020a050a4bbcdc1172a3c0453c843f088235fc353853b0a7e38a4295864d186a302c5778ce71632033c4bb85c096330db410f828b1632050a673ca151ca6284258cc109059a16643e7848f0ba125de3268b190b8920fe15d8083107e25dc6a883b119ce2b5470d883d9b8220f26c8c60f0a0e1cea673c921125a37d4420497787622e5456a8e1b0fea1fe45d587910f1623fc4208c59128923fe6e0843f088235fc78086a714f2189c315853b0a5614fc47f8977144238a45778e53143920fe1d887f50f021fe41f0864d0c3e20fc09b8e1b15aa2e543618a470b8a1e443c58b190bd2210258cc49b1b8210fc2208d7f1e021a9c53c853f09c613c425c8e290dfe28a2523c1ad018a03f241fcdc1076220fc4208ad51c3620f2420cebb127120f63fa87910ff210fc220883c907f0ec43fc843f08821fd41f0879115aa386c36185ed1b82248441ec83d106236cc18ec8611b210aee04186630cde0aec4de8a41142e0c743fb878b18b228d2284c1ad0b890c763318669144619bc50b843d063a3b221cacaef0fdd0c761d783e107290aee33480830b460aec2848a2485770aec1d9866f0cd2198c04183e1063a26d44d983958bd21b0a18ec2bb0cd2198c0418e1b072a1fdc18e8d8b0f16316450f431d8766198c1f0864d0d86187c0b783ed07d210043f7831d014e02940a383671cc90c7618e86630c9a187430f8c350cde19cc33a85e9127225cc52c88730f0a2854162852314d608040c08026872b386c1d98b9515aa19bc33986750cd2198c2d18437087a1fcc41f8a471b1624f447f897713be3c0453c852b0b122bbc75587c90d5e0ce40f7847f072a2102523c3b3172a2b5433183e1148e1b0a41fc3b3014e016c0528f13028e051432480d1116a20fc08c4a478c9a30d43f9866f0ce617a449c89731e0229e4295858915de2eec3e146c38c9a30d42de85c10c3e187406781ad018a063424a854306d6027404784010a4e29ac3f742bb8106203c15d86270cde19cc33a86690cc6291c6c5893d12ea26d44ce8df50bda0ec44ef85c1087a29940678db1071a0e2c1b68c9b001a003c05e825b045629643e787850d85291e313866f0cc60f8430f861d02de339c1d88b1912b225c46fa85ed12ca16f42e08c830a86033c523840106da1fbc115877512f1339e331861f02de187461a866f07c2257c4d989911bea17b44d685bd0b82320c24a854301ee03b4200818d0fde02745358526963319bc33183b119ce0ec46d98ad51c36198c313861f02de1a7c33986750b463aac3fb83ed063a296442288730f0a0b14006821f01ca0db215dc66f0ce619d433486631e260aec6c5893d136a26746fa83b11e46277a15dc66f0cc6)) (q (ReplayFast.packedGroup 6 0x168c4c689150c4e1c8c4d48b19146208ac6c9836d0bfe033c6c585ed0b812c664d4862713820ec458c85ff1b1637ee2f68eb6963326a43318a4507c2289c361c5f70d851c8e04189c10762386c2d1898d12aa24543918a310456364c1b6862b0c02034441787cf0d6a3802391c0830c4e198c4e08a45131a255448a8e53147e1c8c2ff86671b1622de6f68c5914711c8e09b8627144e3b847774267810627041d88955122a099c717836b1462033c39184b9116e26a42fb85c2916f386c1d88b950d521a9c0f9813f1d9a0c7c42fc31505211c8e04189c10762099c7178a3113820ec41b580cf1ddd099e04189c10762386c522898d12aa245420283e50e4626a413385f7108228c425c8367144e18342cb859f0b3a170c50d80cf1cee0db44f5821f087210ec40c885f1c1d2106115836d019e15946fd8a268acb19342e043678c9a3ada133c0830e46101420089c10762386c2d18a45131a255448a86270aca099c51f8e530fde28c43a2822b1c660aec368882f0d6a20b4252426787c60f9420288410c5639046f8882f0c0a209c43787cf0d821ae439088191c7e021c21d81d104ce03040278367051d210642088b70a621cb22b2c0830e460f94202840113820ec470d85a3131a245458c8a3104560db46c9862b105e019442388af01ca003c2cf87cf0c261acc2b285109b27210445b853b1c512c661918627135210dc522898d12aa245448b83e11ca628fc3c38b190bfe18ac53c8a59087607444f583c11b32364c50d4b198c4e26a421b8a450b46263c4c68955122a245c42088b70a5614dc3f787cb0eea0ce403c81fd08fe0f04799843b13d51c8e20289c10762386c4c68955122a1c8c35486a703e63b34191831f062a38fc1468745043a08ac51884b90dc91c8e1f183e5080a10044e08e1b148a168c4c689150c4e1c8c315882f1e4620b458c8a3104561fbc3a28c849d8317a42e04b19931a2454315882f158e189c4aa8e53147e37c458c8e410c0a1f3c3608721103238fc06881d10181390630987cd0e612c664c689550f020c8c3c18787147229640e884cb0f36175c50d47238c4e101420083b11c3629142d1898d12aa245442088b70a7614dc15d86ad0f861f2c51881f30646394c25c8eb7147e17142f48787019e286c58c8a58841b08343914933819e05a241ac5fb126517ce3af87c2810717cc41a80831d5626c255acec90dfd020e41a8083156a24944ae87f9162a2b3c3fb86630cea26cc3c9878b0bd617745598c2d13721374082886f01962304100835504ca0e4c4d64ab5810620d42f9843d135a0f0c72089911daa2ad2720c835010610f44d683c30be604dc72086630cd219bc4da8f031365390621e89ad07862ad660a843d135a10dc3ed83e10c4e18b455a89b49a3721fc58fc33f0f912ad647387f517561e044dd835706aa346c68e48358be6020c41a8ab51d562c7c3fc866f0cc63b041d18caf1db934fe38a86de963f101c3fc8b01075e2c7c65788f5126a3b6a580c3af16f12ad621e8ab50cc619bc5808c150c7a3b02580cb1f16023aac49a4b1f92da18f47894b01982a19cc320863d11ea3cd255accaf080e30543f086410c7a23d44b689350ec22c046e649438972170a493c5990ba120d604185f3080e1f6c41a86630cd22ad46c585eb124e250c4ce87d91bea34fc4ef80cf07460daa493c66912ea24f447e8673075e32bc4938eda956b19a458f8ecb1c820e8c55a4e419c8230543378ec70cc63cdc79786730cea190432187f7080e1e4c3c58a590fb21f843b087591e6229e2765c66f1d8e198c21e8e411e6e3b2c60a4f39867a1d843e24f37924224b46fa89389d9710f421b866f0c86198c79786731d963c02797c95912ca37d44b84b1f8cd20ebc55a8b1f18293be605487c8963f0ebc09b866f0ce6198c31386410d422c7c7978f351df224e279acf231e013cbe77c8970906b17cc41a8f2f1de224f2797c7f50f221fe42f98835124f0f8460a8caf124e1904316876111fa25d46e6494387b63bc44ce4835810617cc41a89429d9b02ac6bf49439aa21fd47208f2f12421e2c4a189449d9731c431386410b823b2c0678ecd14f13b2e47688f91d962382797cd511c821fe43fa87910f163cba799cdc118561ab2798c9010e122412797c43f088217d44a3890512fa31944998a291c6f101c60a8caf0fc219043b28b8a906b020c2f985ff0fea35443fc883512ca24b45d587911c6d20d63fa83af078620d271bc3af1576087c6f1840706d610fc2208caf1c6e3c0241ac5f5128e24cc4ab878b145117ce04185f3101a26fa2f9c083106a20342f98a0a9e530f6c4a14ec9897e39a62c785d08be724444c489511e5219d43398ec9134e17cc4f483a314ca1e4c6f18e211cd13b263378a191d921fdc3c0878b146e3cb63878b309d93037c1d7866f143210f47648b75145e3cae115836c9e5335443fa89e90f021e2c51b870f0dfe1c04268827706ae2472793c8a10991250e2fd89429e4b123c2654f1794b220c470e88611c1d3c3e2f78a6296431ab40828b20906b020c41a8f17144a19a46a887f51d923c3a791c3af172a378c53c49138ade0d2241ac9131e2e20d278dc3c3128d20d658a8a190ff2198c41a87f69e2f20340414f1588022eec3e249139226020a2f9c6630cde17ca766c4031d993c3e3c58947146d) (ReplayFast.packedGroup 6 0x189c18e86630cd219bc4e589c9107f187c2f48a470ac90c7613389ab117227342d189d712c224a44b188e911d60f846a887f90fea2eac4e18441087e1e043c5879113a229644e78897107e0c744e5862f0c5629e43ae8da784523212531c267132624a44eb8b1914c522e613388b913ad329e30f8a470b8922e645c864d0fd2272c33487f50f160aec4e74b1984ce3bec4eb4a638ff21fd43568441087e1e440d18f32917312e46ea89c90cde1fd45d5878b13a2273c3f5c76905771c2c5a042678106099c20382bb194e28c215dc9c10576290c3f583af13520e8441a47eb93821fac4ab8a308fd71fac7558a0c9083164430447eb93820aec521840706d6033c392c5f512850aee1d88eab1dd5099e0418a45101a020c4e0898d12aa245452183b104ce283415d8da714611b0e35381c90d5d0aee0418a4504ce1b0c4e08a43141a3c4470d87250c4e1fa44e083b10fd61c7c15d88411bad0aee1d8898d12aa24541b682bb0b5e16cc29e8e108fd71b144e0898d122a28fc3f588410f9e16b4244849b0dca24ac39e878110c222de417882d094d21862c4853d0f85210606f89a90cc626344aa89150f9a163c2c885931436210445b85891cf6218245bca1b1352198c35781c903ee216c45c86850ace15ac3788861947217c45314841843e3844702858910b621823f5c36d0b6608747264725948a27047888e1b076226344aa8915116e210451f8b1901be03644d487250fd6375e3e785ad0d72126c51c8dcb8e161b723f5c9c1131a255448a85930fde1fac200874b1d692c665e3836a90830ec44c78917108122de4e0898d12aa24543a28769147e0aec06f80d913521c943f587cf0d821afc166881910ba20bc2c488618d5e07240fb47eb8cc626344aa89150f9a163c2c88a1b144e18742838f0b0e5e1ca44f582bf058215ac24e81d51d051c962d38b190e471b043e742bb947e1b144c68955122a0db410e8e1709360aec2d787cd1c2214bc7128d60857718ec2d282bb105d1b0e04189c1148628343618f111c360ec44c789170e4a218431386290e46289c20087eb15de0da41b5821f01b226344aa89151b9628fc28d87410c460ae40b783ea90c326a44c68955122a243c35486a703de16242f8881f10c207dc0e3838d13d60f040928167019e0db470885ae8e47394c51f89a91e22386c4c7898d12aa245448b87ef0e8a1dcc3ba807903fa1c8c06780d9037e05bc6e582c1116e0fb26e5cb190d4e16245c58e0514e636a635f87ce963318ec2d3882f0f9e1afc40c48b7935226344aa89151cee27ac21c843b1c7e1e1c78b47239e220ec44c68955122a0db410e8e17093638c439147259382290c50686c30d8a3c4470d83b1131e26344aa8915122e286c71d890f0c4e18ec4178725147e1da4420ce5308022bbc1b4821d096e1b92392c82d0b1e1f3c35f86c11032036425385b08d871b147888e1b076226344aa891501be2c041b684011c2e38c45be86270c76394c4178a3f057720b43e786bf094d099e0418a451382290c1d882670576198c70786630106290c4e083b10e4a26a43618d8b0bda37d477b89ea8e4b020c52187250c9a1fb4513866b16311c9604189c1076212e409b86630b8a033c523836b0802394c51f861f1b16289c333866b116d0aee0418a4313820ec452285a312aa245415d89a90e4a28c41158e2f06da10140678e01144e17dc4208bf302ee1ad435b8dca8e4b020c4e083b10e4a1fa425c89a90bee170c0678d9b95320db2392c083138226a436183b11c361c926c9c4b91ba91c960418a27135227043928dfb14351c964c68955122a165c4a987cf0ba61744247890f0c561c94729840106d63b4c75a4725891e28fc36086b91bae36a2361c3b1131e245c361864d08022bbc1b584bb0e491b0e326898f122e1fbc3b9877500f203dc2fb85648577020c4e08a430762386c5228955122a2e543618a3104560db415d86270d521a9c0f9813f1d9a0cec14942bb876208ac1b680cf05751b0e0418a4313820ec452284b90d8610043f6883d86d61c9606785c48d87020c4e08a43076212e44c7813700aa2e541338e1b148a1b0c392817503e6075c354810d0c4e375450d4725922a26345ca84b9131e255448b87250c4e31ec35385830b0e162403288af107a286c2f48d9309fa28fc26b8ded147120f635385830b2e17443e78609097e123c27f8dd70a211c9648a898d097225547298a3f1be2375450d85970ba220f43e785d3043a1b046cd87250e9638fa6eac5e90b7920f62cb87238f9e375c37146c39382290c25c8a450b460ec44c68915144e19342e28e530fde033c51f874506da087437186c303e620f435446c3938226344aa89151c7e1e0c6ea42678106290c4e083b1148a099c3618e2f06d628c406784b90b8a170c32685e91b151b0e0418a4304ce075433189c10762386c522898d12aa24541f08401080a1c8c58c89a90d86362c5138df50cce27ac21c8f048d8726a433186c29633198c0418a4313820ec458c8e0f946208ac1b680cf1c02362c2f48c5917e61ac451c4e018c9a0aee5de82ba9633020c52181370cc627041d8898f122e2c646c58a270cce22dc51f8e5318f6364e25c85e91c6a170c54ac21d152922de4e0898d12aa245445b4b198cc6193430f8a471dc91c8e202840103aa020c4e083b11c36))) (q (q (ReplayFast.packedGroup 6 0x6400b8f4911de0d4c1d08f4b11b20d2c46783b311c63cfc5248e550c4e18a44598f419e82187a75ec26f08a60e7a700c8df00da01bc03880150032005c7a488ef06a60e847a588d90696233c1d988e31e7e29244798039006a00cc2e181691d7a23dc08288fb0b2a03640608e01178a3acc459862717193d4e00c8017002a1c2c38c8f5311913d267bc88f71eea245c7a48019002e005431e8f769e93006400b80151eea3d2448b4f798032005c00a8f75122e00e401a85c50c4e3d267a48f77901224727a3c039006e3d1a7bac7f10706006400b80151e9623644078f3d1eea0e841d38d1711d53dd67a587f1101e006400b8015007200d47bb891f18e217147ae864d1166167c2f48f750ba623ea7bbc019002e00547a583830fe2203c79e85951ef216c42d786270c5222cc3f78f770e8a391c4818e5312161f0c34f8baa9ef3036406988eb11c60f3468b4f778d8a01c403783830fe23d2c4078f3d0c4e1fbc3bd85950032005c00a85ab1eea03041c6816f086e10f431188bd0e6e0ffa7bac0350066006400b8015020a0444083802711c617c40b2847b02d13dce2218c9b0fed3dc616b873c9edf006400b80150c4e18f461a891e9edb00e401a8019002e00542cb858f1166247c7b5c64d0b893da636387de9ecf16ac1b646c78f9e1b1c2d64f6586da3d8e36685b29ec308ac3684f5f83d607941ff4f5d807200d400c8017002a1714326866911653d6e71d88fa9eb31ad435b8a729eaf096c1464ebd806a00cc75e4f5587b61f627a5c0150032005c7a5880d1239244e28089130a093d4e12d88c09e973d2c03680710fb619842fa8c709ea318f43f14f4f81c23d3625184a114dd3d2e61a88f7002a005c00c880d123a18f47a4c039006e1f7c7a3c7450eb21b944814f458b1e2f327a1c7a71add3d062bb86229e7f00d401981fb0242058a79ec017002a10b4210835c9e7708b45d44f378eda1dac03c4f3584b61aec1c78111103110d626284c714b510ce219843500f13cce24984e09e6319b46be4f2f848a1b7a78bc52f094929b61128a6c8ecb10343b287e09e231adc3e74efb8d621e2c77d86f09e07010c7814efb8f161fd42b380430fee3bec0ea86b10eb2389441088a50d9e159c241866f09913c1643e833e9e0729e47774efb863e2cd277cc7cf071a0e2c35d81070216297277bc1e102593bbe2b38eeb83aa2962770c38d063e0e3a76ec0d106d53b6e38c80530a0129d635c8a749daf12d46ea4ed5803a007c0234ecb893616f2763cdcd1e0214ec73f85b09d6b16443064eaf818603f2752c20505ce0b1274bc4cb0ba93a5610382309d17037c0a14e038782380a73dc58f136139de7458a589cdb1f343784e6b845630c2731c7f517561e2c5194e6188060daa720c0cf0b6138c601e8041128238be115828e9c4b02ac77c4e17887e3b62583c773160d383e732822b12f138062c880d902ee03026fdc043007e17526fac823009d18c6309860902ee05cc3188a6e9bdb10147524dd789461d6c7144dc5907e28126ccc33908fd2c6637887cd0ba122e618e826713ae22e4331866f163227226cbca6316ae2e2c646c6410ebe1f7a5abc64308161f8a58cc5ef0bba178426b84cf139e1e2c3fb843d138604a41aa88ce9173099c18e88b913ad298e204894f8ec21f8245cc7f9087a270c3fa88eb0f021e2c4e7870f0e021bfc13b84d106ae012218ecb57022b099c4ea880d04ce274c4ea831d138e26ac4eb88b90742363c1d583b51326298c4c989611252258c47583e10ff21fd421b8441087e1e2c3c88d97139e30b44e58e6d109e272471d8ed7022a003c6e248b984ce275418e89c713ae253c4c98b19087a270c45c8a638cc619bc78589c89173264c21e89c3078210fc220843712c224a44b188e911d626ac1f087f51b2e1e2c3c88a631396273c7808c2d139a39b4427886f139222e42c78ed71c3a16b42418dc496331fe458a86631d2e27224a7c26713aa0c744e389d713aa26ac4a78b19139a36645328e330fee323419e875d0f893236339896112523c0421f86690cea23a47498a79044203747308c8c9b3319a4339867512c224a447487f30f263a547314b19929e19a44e5866f139219cc33a866313562584494896311d223ac5318a650fee270c21f8b19139e369c74982e3150a366430e4da78d7a09543794d9992c623ac19e87c50e8a1d343f789d10a362bba58cc4d70e161c0c1cd85e694c71e043c2878b13a220fc4e7494f9356258449488e91aa21fe43fa8bab088210fc3c0878b0f22274452c8c2d139e21bc41f89cd11723a4c70e82210d6e1a9c3de86d091730cf43ae8229051a3abc368483f8ed21c2c1cace6b0e790c7613389d7063a264c41f88b90cc619a433789cb139231641ca89cf1c26270a45cc99313ae2584494896311d60f846a887f90fea2eac4e18437088210fc3c0878b0f2227441e089cf129e1aa44e58d99185627242cb8952907f099c18e899313a626ac45c89cd0b46275c4b0892912c623a447583e1163235443fc87f51756270c21b8441087e1e043c5879113a20f0452c89cf129e298c44b89cb0a6e1ef43178da6863b099c4d588b9139a168c4b0892911d2275c09b831d1bae198c334866f13962724326883e9baf39243fc87f50d4e1aa478085890f7a07d444b8da79b4e29e218ec26713ae) (ReplayFast.packedGroup 6 0x241c2e284ff019e06b47c38ec706da187c115822d116623043328f490e26174408488c9098a10d4539878f1f5338cc5c54907802a0124025849b09e21b3c38189069f4f1fa47cec015008e012c7ce8fa5957a009a7cec0151f3a026432a83490c9a22cc4588c7b05c6189c023804b008a00ec45688930b2e19947a486a90d4e07bc0e285b71f4623340fa8bcd1afe23bc1a98809117a385c46a4fa38bee05927cecf9d0fdd3e8605b8a729f3f150c2924f9d802a10b42348471084234727cdc1af03193e663c087068b6f06ec32d85bb0b6e13f27cbc2fb05b53e4e00a8f929f2b0e9c1b44c578796315a775c55d1dd53e464048f909f271e043c58d1511913e4646a8f91069623ba7c8c0150092012c1a688bd14ca1e043c5870711913e3e1f68f8d841209927c5c66f0d4d29b625184a114d93e263f78b130b89248e3588f8512463e247c54f838baa159c2e949239572248c7c14f8b9bd6296414682f114f13e2612c8e5d0de53e1e08685d3039205027c2c2291f0708845374f8188ae3dfe1df839e9efb043c0a04f718f523dc27bdc67917553de62cb86650ba132fe65f84fc9edf1fc445c494f84fa0ccc4a74f538b2e3d4a7b6c7950fed3d7640488b89eb7160c27f4f538cf2174a7a5c6790ff13d262cb86650ba53d1e31e8bc89e7f10047a84f3d8b1e175278ec6bb0d7a2062754c61d1cc315fc39d4e478f561a344024e01838e07243fc4c5d8b2a1f3a61ac6330fc52fc62c886330b5d2c9e2ed84fc95ff219c1184a498ace1bc24a7c32b0e79245e3c287f692171ad440c49078d622322481c7110fb123de1668eee91e719945e648e78cde3d12471c27b0e0d237e222838d03a61fe246ec7631c5214ec3ef48d7817205e2208c40d129d045622280a182160e32038c051028d01be20b881f110d01b632287de8073121428740378ce23aa201ac1130ba500ce31e8c068053207c443841080331a3c30e401780a2050a00ac0351012005400c8017007223bc01a80370066189c7a588d90696233c1a988f30fb6237446b8029122e04543fb8cdd05061fd445986631eba19bc47b802700da23341d980df172a2de42d984031e3901b61df835311be01bc03680711e7e04945248ebd0bce18942ba80a0806f1e0400c8017002a00e4477834b06a623cc01a87db1cc2245c48181148067005400c8017007223bc1a588cf1e96236401983b111ce00dc730891711c6240e3c5890711d71c4c59948e38066398448b8aff120500de47588e300660e8400a8019002e00e44778f3f0696233c7a588d90762239c61a88f70f02240c331857f006e3af4050490391be01b40378071002a006400b803911de0d4c47588e307423cfc52480351012187c48b8cdd116500de08281251eb500ce59388eb11c630d447b8019002e005401c88ef06960d4c47988df00de01b403887f111720f1479f8a490066337470087f48067005400c8017007223bc1a988f311f6385c1a588cf0fe222e43c0878b0f22241c0198b33006e240a475cc3511ee006400b80151e96236401c88ef0696233c1a988f3006a0ecc06f8b9506da0dac20082f30fde202448b88eb11f7110462e48eb802a006400b803911de0d4c4798e170e8a0d2c467803511ae00a476687c30f2200cc7234039806a202448b8bf10032005c00a88eb11f60e34082890b004e179c79e878b0071242e47d8e61162a245a01cc4d7120d00de01a8019002e005401c80370dca1c343b488c90f06242a79ec8fb0fed345e29a8537179131c60d481a5178923ee47d8b279cc2245a019c8dd11ae2964632803291f7006400b8015006a110c21e8445117a0d344678b27123e31c47ae85e90bee23ec4668f6d17992c9e475803511ba235c01c8037164e1e4452c8c650066240c72386e4806700cc46e88d70052345c744875d0eb61f3c5c58e7f01c23b1e112836c964f2c9c31388eb11ba235c01c8029006e3b1c37289031c9238cc52c8c651a2e1d747b280e117153b1e59387e900692c9e01a83831e7a237446b8c350fde23dc3a28ec71a2e2c9a763c0350032005c00a8039006e240c3718e5312163d4c38582871191345e01988d700523d1a5f8c019002e005401a86631cc2245c5d588d11d8e1fa468b8bf09d8f00d41c180170032005479e86631cc2245c5d588d10066237446b8029186a23dc3f78e530e8a240c7638443087a111445e834d119e1fd43c88a591e8f3a243e786d1044a39fa763c6631cc21fe448b4d17803201c42bb86150a4923ae1c180350032005c00a8f4b11b20e841d388eb1e7a345a730c809006b006400b8015123a3d1c7b787de8067006400b80151e9223bc1a58353119e23cc019891d1ede3052019c809002a006400b8f4911de00d41a588cf06a623cc00688dd11ae00a448b808300662324571878b0fea19cc7ae88f701b239547108e611d8d00ce00a8019002e3d2447783bf006600dc139871305653dd620387e09c032e34459403591be01b40378071002a006400b8f4911de0d4c1d08f4b11b20d2c46783b311c63cfc52483b111ce00d401980371c02058c082812507360e6447d82ad0b36174c1a286630cca19bc05088b3122e18942bc88049c0338041d08017003200547a488ef1e9623641a588cf0766238c79f83b111ce054c75e80a11eea17dc48f4f7591be01b40378071002a)) (q (ReplayFast.packedGroup 6 0x1fc405880af079a11fc820c091011e0d2c620503f885a1b1429687f1207e126c82142ab855621fa81fc6c50a5a1fc481f842d20761b3c36a86b1043a25fc8209043816202bc048808f0b8a0d2c1a6837508ce11fa820c42d0b720e041d083b7069a2eb44b3896b09262d7a81fc6c50a5a16f42558baca07b1ac4367503b8d8a14b45dd4fef804603f25f2cbe51fde25fa5f2d03b12de17d405980ad17ca251c387897307860f6c281866f12ce256c25f8d7ca0772034019898a95232a442d642d98122023c04986630cd236ec30f852305b140e635886f2a06f18a435450358eba2e2a819c2b7056a084412742d9811e019c819802105b20632819c09100d222c40c582daa06312cc56b502f819e0dac07c89629a4712cc691502d9236028c223502b8f761cf2814c7f9204f07442e950258c8e1f8a811c0af015a019c810c16d02d6030c081501f982605aa6d7cdaf073d407630487df0a0e1d1439d4cf18f2633c280dc10d0d06174a751c56b1d45406630f834d18a1405e2918baca02b15742b587c29b87148c30e448f8b1e17442e9891b01461ac424787f50ff21e4c3c881d11b85404e3868a4e96f30ecc5bc501183e61aa2807c1a906d5403623487eea017126c5d05009816602b425c84fea00f2f244b7500588e20ab262bc0b1015e02b404883a102c604744b3828107560e9c4af8c5712c5400e12290018e320ada7ffc40706d51d8e3b187de9ffb18dc3ef4ffb8e9e1b427fccbb112dd3fde4b98091011e024c344862d1b753fd62c885ac9fe718f42d64ff18c661f7a7f7cefb1fcd3fb60c586229fd718f45c24fe7901a262a7f2c21904f52b463858ad09faf110c3c987fa9d5b0f5c0b54cf599ea1742659c16d02d6030c09a4b6189362d843ef4bd399d625fc48d80b3015a236c659897b0cde3f94389895f17a6175c2e987f5097e1f342cd85990f2213f4265849b11421b4c11082cc97a733ac4bf8cb31fca1c4c4af80af015a041475683a1076a2f4a756c10512fe1c4c4af866f12f6246c05980af015a028c048808f11b6024c7eb895b02ca033c7f5896702260444756849b086613f425f85d10b1e1fd44b787930f2203e452c8ef51d8e0b32756c0cf0122023c0498ead0b6225bc07c8fe69fd702b40578165019e05ac389895f0122023c04983bb1fcf3cac77a4fd792fe1c4c4af866f12f602cc056806b021e043408489671fd213f424d8fe71d5a12f42e8848112fe246c05188db0fea1fe43c087910e0e09447eb4fe989a22b5a7f3c71312be126c25584e50fea246c05188db0f021e4c3c8870714b209dc74488b10da608ac1a889629d5b246c05188db0f9a16643fa86d30f263ab27f2cceb196619bc4bd897f0b9202cc056806b0a06141425f8493097a3f942eb81051fce256c6be8ad712cd3ab611082cd1d593f9e05780ad0122023c049816502d6033c07c8ef506da08ac1eb895e9fcb02c405780ad0122023c04983a11706256c0b5816d018604d407c88b104ee3bd415a83b112bd32ce675897f016602b43858ad10a0625bc25f858f19653f8e07c85c09fc3140c7998504992b02c40578c949fbf0a5423f4fdd8e1a1dfa7edc43114d53f663a387289faf132c45088a5059a2084110831505193f5601180fe9fa70b643a048cb9042232a7e8c66f0fea17442b484ca9f9f0d641ad88ee9f9b1eb44024ed9862a3b62573c71115cd3f2e3ef87e30ebe102c5c54fc993c23bec4f14fc78d16061c30f4fc58bd616f27e1c553037a01e26ffc59d1bfd36563098609039a06746ca4fc184e21c027dfc967003a006c00f88ee9f7b316456981e902593eee018802f0da92d7e21e8a6507161e045af4fb792b6007400f801b11993eae2c4863b1f153e9e0dc80fc924f2a2c50944338906249a00ac01508653b5600a8ed4960f00545834f37802a3cda6fec0151bf9025e00a80969a9700546a5494b802a252a04ac0150129011e00a80469a3b005468e4099802a0262024c015009135ae00a8d6a809700540254d15802a345263dc01518f52bbe00a8aee950b00545424aa3802a2a8a543c015150d01e600a807894ff005453f4a6b802a29aa541c01515053e96412805097a3188c5e886249f3b20244c5416182c211fa6b6c1bd03620ffa483c7cf0fbe32bc24386410c7a2262459c0151166230c0258fa51f4e3e743a28045120e13fc2a68d6c9f4b3e9c3e98015008e012c7d2801511b222cc4618fab0b9220246a54fa7802a22cc4618fa71f3a22c42de849b1f6e29ac7dccba111a13ede00a8f9d1f4e16f42a888b30936170446187450096011407d88cf1ada140c3678e290d62230438988c89adb005404c83489167005404c8f9d0ed21dcc29388b1160e3e9c023804b11662af425c85c5035a188c6b64fb590121a6a459c0151f4e3e743b980990ed2149c46880470096179c30e80271166165c00a804b008a026425c834909fe1c2c56288c89f570054023804b0bce009c7d38f9d0e8a02644588fab0b2e22cc30f861d0a8e149c53581ad0b8a241c2e04fb38cf21fd27d8c5470a4d3eae7d588d11f5f1acc3e74fad8bee03f27d5c01500963e9c7ce874500923e444678fab0b7a126c3678e290d62230446487130e053eae00a88b11f3a29ac0ca8f91119e1dbc023804b0bce009c7d38745008a026401d88ad112617dc46683490766) (ReplayFast.packedGroup 6 0x1a41ad8359069a22c412484b3127e1b8c27485bc97a30244047809306a60d2c4b58f751de92b5e038897b0fb601a40358bf7183a2b5c1aa8c4b069612cc5e882490a461df43724c1d8122023c0498c8f1b752fde3ed8bf7131e3074038897b00d201ac3d2877d05753076048807112f63f94606c70b0e01258e4b58c51080e188c80b896297ef2f5c3ed904097af01c461c897a8dc3125c6b745bf820a3d22211c2130495099e21187ee80e3099c4c7880900e1130e26186f080e301c44ad8267131e1b14048808f0126262c3ac8bf71dea1b841d083d70782257c1158f6117de3f94359897f17ae301c4c187a51c520db431e8d1f0936033c2df896e8dc3262c3ac8267131e02c40578c0d08a21b82606c0930122023c5fb8ef513161d647ba896a97ef262c3ac807112b6099c4c78091011e024c1e68c070fc2189c31684011b762fdc80c4be588a232525eec5f70b81242e60e85c48ddf0084081452d87a217dc07c8cee81cf31942638f3080e3242c4c58c0704ce263c405898701ce25fc358890b13161d64367849b026e024404780930c4e18f4320862d12de36ec2e280cf0dde01c44b1852d075a212e1a589668ddf019c34490190d4b031c07e452d92e60d2c4b3810f02821a843528bcd0bae1f0c3778d1080e3242c4c580e712fe0ecc65787650d621d6436780a311b6019444e80710a5a1bc424184a480e3242c4c5875901ce25fc5f783b3195e236c051876514f220940288065113a2e2c4258b17044a1ac4367891b0f1e1e34632807103e612940a284830216098c37a48dd894a220644e8881067d14b6073897f20721f0c3e28587062601c6073897f01be3b1c48d80a311b62fbc55c822d1d023a4c41281f300e1039e073890b1315039e073803312dd123e01284bc81cf1b145eb8091011e024c46e8983091e039c13b827312be14b47358ef48a5b1b142968351116114b62558bdc891f14b4133848f131d2376133898f0f4a1b145eb81370122019c46e8023004a12ac26885c50dfe1c1c07e8713069609ea46ec267131e14b456b848f92ce2374247838e97bb316c2de4b938d6e080c36848cb91961e8a485c267171114b6128852d12ce039e7f48267131e02cc05680e68a5b14b4133898f04a2043c4b984d70e061c1c38987810f4a257c4c18747190d14b6133898f11ba14b2073c7070f4a260c0738be7174123761d68c0c8a5b099c4c782510dd23b841c6852d086e25bc46e890b12e6135c38187070e261e043d2895f13060a143a387c49217080c48d80a311b6163c71d8f830ce230b4749886f04520992296c267131e0e3421b852d0d8a2f5c4c180e71d962e8246ec267131e30c44c1852d8f4a20143838663097e135c6be8972891f04140878ad312e5099e0498091011e40fc77a8be5130e123c4ad83b30a5a257c11582670f9a3d841b4840120761d644c5426791b6028c5f2898701260244047903f1dea123c4ad83b304ce262c3b28caf0a5a257c46e882f1e2208ac48d836d0f9e034448542678d8a2f5c5f2898701260244047903f1dea1fc4296826712d6257c115848f12b60ecc210836d17c2033c4b787ef1c5a1712595c4210fdd14b60498091011e40fc77a86c51236028c46d8b2b07c223ec5928ecf1726259c296898b1c6e2f74632452d877e2d0c29680b1015a0244047806900ce024c331866f0cd225cc6dd861f031a0084094824f0bc2179c27482b697272f944c38b2b01260244047903f1dea3b3c35887cf164a123c4ad83b3172a23ec48d80a3087a3544532838d071619a464d879517262964243885510e61b4c0e58ea507d93b3e5f2898716562c94247895b01260244047903f1dea0ecc5ca88fb0506246c051897f1736259c21e8d5114ca0e341c5866919362964616885510de072c7c74b9b816202b43898b72965725ac5958b9a97bb1e843fb831f20712e6e5f2904096570a0c0498091011e40fc77a8be5130e123c4ad83b30d8a14b4210844b12ce04545cd80cf01be03444b7903b0b522f743e28b2b045a31a6177836897bb024c048808f207e3bd45f28987091e256c1d981151236028c46d8c9b14b217147448c689737024c048808f207e3bd45f28987091e256c1d981151236028c46d836d06d608b481d85a916561f143e58c9b1afe30b40d0882700e12cae48d80a3184e2e722d4c5870f221f0a225c0b1015e0efc225847e891f024c048808f207e3bd45cd848f12de04dc5f289871236028c46d8bdd12ce0e9c64b8ecf07ae257c115836d01c203642d487cf1d12213442e811703ee3b845958a589d9f2f944c380930122023c81f8ef5074e02c405780ad17b20874115895f055a09441c5838f086e041423f8b1302c52f7624789730be22f72247c96f0b1e19bc24787ce973717dc5cd4bd9816202bc0568f9506da1004067847f184a058a5cdc0930122023c81f8ef517ca261c05780ad17a625cc6248bdb17b2259c5cd83d712be08ac767836c973702c405780ad02d605b4082902f17360e3281fcbe5207e41063f8880ea07f1b14296842d0fde40fc4b780af085a02c4820847f07420edc4b383cb12be410c4ad90470452088448d80a311b60d3408a896b14ca385c3c88e92a08f1d14057842d0162410423f83a1076e259c55c897f069a2eb44b584d116bd41063f89040a08b08743685043885a))))) (q (q (q (ReplayFast.packedGroup 6 0x189c314863b0c7e36ec41d80af043a0adc36f86e307ae2b4462f895b16f20bcc4198809111218744c784170cc63592057c0930122023c0598ef500e225ec2d180af06da0da45f080cf0802256c72983d7204620244c182a9131e1e1460487f690770c744c5808f0122024c1db862700e225ec38c80b31dea02c40568b9b077e25fc40482b7056a263c10e8251050e260c1b484011ca50ede038897b0e320c744c580930122023c0598ef5123602c405688db076e259c5cd83bf12fe202415b82b5131e0874128878b050e1bcc37b89830f9a0da46da8ad10802312c3f743b780e225ec38c80930122023c0598ef5016202b41db821d056e1b8c1eb849b189e256a1dbc0930122023c0598ef5016202bc41d836d06d2256c067840107ae0aa4612847e863b01c44bd87190126024404780b31dea02c405780ad00ce18f43a2831d076e259c425895b07ae0adc15a821d04a20db406788370551212e0498091011e02cc77a807112f6037c5f085b3043a112e24d86e6876f024c048808f01663bd460a896b1822112a18ec63d0126024404780b31dea30544b58c11170d0b6616c831d076e262a41dc0930122023c0598be11de90ede033874501660a0c038897b17aa1b7a1cac071168225ea18ec283072a25ac40480b30fa20c721cac809131e10841f0807112f60b640498091072a0edc4c187b910221e6c4b943b780e225ec5688e530dba0aec3138c490936401a1cac98f05b20a0c059807112f60244049897f0f760edc4c18ad107290ede3c586b917561fdc1438bdf164a19d412c902c85b3024c048808f01663bd41d882830fa201c44bd891b0146236c385897f1096263c3dd831d0f1625ac16c898b08422b5c4b98c491c5a394c3f7896f13061d1441d86b917560a1c3e185a90e520cec33a83b7067a35fa1dbc0930122023c0598ef51236028c46d80e10c7e0edc72a84851bd50b660338c5107721d144c18c4905b21fd256bc07112f602cc4088bd3130613c45688d0c90973e74038897b0126024404780b31dea0ec4385897f15ae259c12d838f071607443f8891b0146236c033876110961d7c4478da717be1bdc35d8caf00ca20bc53c88a51e6a222c264808b08912b5e0498091011e02cc77a83b11012262c602884b8126024404780b31dea01c44bd8407182a3aac1b586271dce25ba421ce6d16f90ede0498091011e02cc77a891b0146236c2d885b30c7618fc708836c81670edc4c380b31096210a485cad113062e243be484b81660e84038897b016202b4801484392be0eac42543b781660e841bec07112f61c545ba8973101a3182059c07112f602cc4068715079e262c5ba8c5b12e502ce038897b015e02b405987190e16257c4bf8b6d06fa38b44b7880913160edc4b3825b1086256c2f883cd106e05aa421c0670ec21d7c31e890b1b4e2f7c3e686bb108616ba485c0670ec218f448d80a311b61e343c787bd0d4e1abc0e481f51de50df6059807112f62db4385897f012201a44b98bad0f021e0c4c18ad10e7a2b5c25c86e5047e0b6c2288c9506fa242a56bc973175a1e04059807112f62db4385897f0f06260c568873d0e32257c4b783b712ce096c5e883cd15ad2f46048806917ca086c16d4bad816601c44bd8b6d0e1625fc38c895f1236028c46d8da7175a25bc1db896704b62f7c37b8f35098e0e3c1c581d1021e30b44ad8439079a2f944b543b7816202bc1db8457101211fc79f898a975b02cc038897b0e1625fc38c895f1096096c5e886f696db01c44bd870b0e32257c4bf898f0f16261c5b68b97877225ca5b6c97f131e1e2c5b68bdf10952db65b6897f131e1e2c35c87f513062b445cb40b380e225ec71b898f175a02cc4b9866f00e225ec36e8ad1180138de05989731012318662d898a816701c44bd80b3175b12b45d640b3816602b46304e2d8b9231240388d9312f5321e21e838a98c313fc2678bac98b7019c3a2807112f61b7462d84b912dd20ee3a28ad110761f1262dc07112f6019c31e874518c1315e2008f9498a31d240334c4b8c4e3e2c6244c1d81a20db25fbcc5f0c392e5e0488093131e1eec16cc73d05b21cea5c4c81117112b46038897b0e8a1da45684b81804203f2568c0671315258e2f885049163037c1d2836a80cf019c7fc46a589661712033c07112f622c44c38b8100ce258c56885c501221c5c05880ad20621a9414083d905691a96038897b016202b411c82190561019e458898712c62fdc5cb80670d492fde038897b0e2e2fda5cbc07112f61c5c05880ad172d22c60338c4b11621a94038897b183e3b925ecc673169522c64b183d700e225ec60e896318a208e44588ad101da315c10e80930122023c6258ef5015e02b40b1811d17b2259a628c96300e225ec05880ad07ae4002625cbad183b01c44bd84b312c6307412287190dc53076038897b0966307c2e285bd0046019c7d64b97848a2e5a5fbc5f917070f743ec4ad192c601c44bd870d0122023c0498c3915a212e480489870bee1b8c61984d112b6087411c8ef5170622c455d835b12d52f5e17982ef05192f4625f807112f602cc05684b909fa17dc56bc81712b5258e5eb898715ae25fc4af8bd112ce0eac12d8091011e024c3f087df0c4e18b46dd838b086e258c4c186b9050e2b1437986f5131e34443c08ff71009258e4b1807112f6) (q (ReplayFast.packedGroup 6 0x3fcc50450c78cde285a862c6b31ec1430e1a3830ca18328f46188a2ea17f28f45d08a2ea17b280c5d08a06a17739ac4d850b994222e8450a4ef99fe627fa711cef90f9e110c71150b784b6205a85aca5d071542ce77d88c2a163154c39d50af83c2032409a50ad859a42ae21c843b14b142a612283cb0701429e0f986a903a60512852c2590f321bca830c01d20c1428e3ac86d0a1433d0462f8622a13f2f242d68591141d427625484ff2137150424c5099846e312284bc34f06a2012a84ac6ff0e0e1c3413d5093824e179a848c7a51661423e1a8834f20cd42362f6908501f217042a78c7b002a422e1208380a113048c5e85087833e242a842c0f91f2d3726386870082e705cc6e4504b89ae412a841c33104f542065bb84fea0fb1a4c83e507f98b22b4c349869117a141f63488070a0af0d5c1aa88b2a0931c2c6fe4d85995e104471f427784ee1a4c34887fd01220d5c13c835520ce1c1a13bc35704ee2014824835520ce179a13bc46308ca1ffc13b9057012202646c2839d0e0d41ee3148b7ca0f304941e0839ea0ef101c44d4d338bd234ca83ac22514e541ce2e18d2d01f941c62e2814f0b792bc63898af0a0df0f148354fe78e263f9a836c3450559361600f84d91b093f9e3d78fe6a0d71194834c121073d419e26e804aa09304ac824506593161c0a82fc4df08aa114c82f506389ba1c1a830c01b003e235282fc01d20ad4176069895ea0b71ea43d38bd090cf219c41746fd8d2604ac37e85e6a0b3148c71b505789ba137c00d804a84ef09dc00e87af1a09415600f801b003a009a829cc6520a3208c028504f8f562012826c74f191d412e3898704a0931ebc3d88bd09b0b36142f3504789a6177a821c9ed06a6276a820c351069e235281fca1d140628442c885d0a07718cc3085031885610a403c4ddf8b22377a817cc6f1f8a06e42a88078a05b187c30e81830a3601e2811c71b0bea0f1c3ec501984721b8a80bcc651f95402602a84fc85ab0b5400e441f883e107403c50078e16024a801c4272003109403c4ffb87f638427edc0ed17b9019e0338fda9f87019c7e1401580ce0052583c067160d3cde0338f36803b019c00e401b80ce006a00fc067003d36160338d8498f7019c63d4aef80ce2bba542c06715092abe0338aae9547019c551405580ce0152552c067154901e6033807894ff019c53f4a6b80ce29aa541c06715053fe617b80289fef164c2ca8a5c9fd308b455c82f706d13f9e26a87049fb3019c038801b003e007402587049f3b019c327864b00f13e5e2f685c29f1f1acc7fd4f85860e093a76fc067003e3b7a636c0670d1a1a3c6364f3f80ce31ec3be4f3b8aa2154c2e24f1786160c241c04ef781ea0f346a04ef38cde163c31e83b9195e1aa45be8e490ff23804191890a9ddf019c535873c9dd717742f385f102593b9e0338079150a145c30e4ee380ce007c7714ed58af23b3e3128add0c3a3b2e0d88bd29d7b030c0964e818d6208ac3694e7d8e061bfc199827a9cdb192c3114e378e821cec19782da9c5b019c00e801b003e22f2708c32d05b537f603384b91d6e1b743718d2d0aa60c2403c4df98aea125c2924deb94f20b3406b817101812b2e3898aca9b6b0d6c1ac88ce825f008c0974dab8f6220126bfc78b19b92f4e0f08bd29ae31d244e84d5983d6355e0f1861e9a67134c2ee4d0d939a3bec4ea4c95875a270a630c5870f85235e12d825f045d073e3088609039e235a62dc1270129314639c86249897046c04a4c4984da0aca61cc6b31aad30ae2498b6e984b15142934c118cca1a9a604c9f3135e25fc4fa4c0593e608ac4d74c019a6626b25f7c6250c3a06c40c64be580e619825eac75913e52f4e064818c97a3019c00d8ed4975b047c081816c974b2e5c312861d03622e6e2a58660972f15b42a0834897132ddc312861d170f06c42a7866096db048c2f04b6b866a1eda596c067003a007c00d891c95af1384568c5010a06152425e4a6d8e8a1cec69d498f80a60ada4c5c33300e3019c0384987911a1f7a4c1c7cd1b6925fe3ac8bee92f70d7c4b3497385063dba041c35f010525be38f8d5892d70e9454647b58ea63cea3d9c067035a01e232ec7b3013e1ed232cc65900ea1972318c5910c61243e6e0890e92cf0a0c45c495f805e3e124adc02f14d910d6021843481071fc4041491b808237aa485c0a71855236e4828df890971acc7ec4491892236aa41dc57f1ae1204e35c8812876f02ac775439580863bba1bec7a50e0d0c761df8ebc85d7121478b420d85d6083216cc32b1cf902ce1098f968163032477b40ad8a0215bc28240a380ce007400d801f1191024e5b5809180ce006c00f801d1a29023e0338b2c80e300746fe406b941629147428a1880d30f2441a406780d2261c7f38069130e019c038897b074201aa033c0930122023c0598ef500e225ec0348987187225bc38a80a307b6256c056898b00ce1d1436f80af843a2f82056c0691749028e034837d130d01ae5ba89730e2a316a034c07112f601a403582d912be1c64051896f1c5a0e544858972814701c44bd82d912be1c640498091011e02cc77a80b1015a168c18e898b01460e841d383b310120ad44b3895b131e09cc811897f0be21e2c5cb40a380e225ec16c895f0e320c744c580930122023c0598ef5016202b405188db076e) (ReplayFast.packedGroup 6 0x450c331916d035e2d1c3269118a28745dc0d784e5168e16d48b685dd0c9a10dc24d914322621c4c45c834b2256119a8bcc2730e0d45de0d78b4709ca1934313849b06620cd48b98d38a2eb177c5e98624a2db20048b6474f965a007c00e801b0e9d45ce3838c66a2e3008c24a8d56a2db2d1c0d7864d0936139422c916d22d545be1aa8357013145b631384571a72319c3d7871311c534e68878d3891c743a4471516ba256317c00d8d56a25702740f18c5f0c49306e5168c1b14812d1e0d7849b16ee2dbc0118b470c4a200489543998732178a899d109217d443685f8627221334ec3ef500d96ee2dbc0118d57968e189269cc7df173d2d1e0d881e3031906be8068d57222206bc69c8437221244cc0f5910d095a2d1a6abd1091aae35640d7913322d6443469c843709562d1a8b5c44d035d44ce0d7900d1a72370c549902d05a2442439e88d5086e2d8a884c451035d355e0d7900d1a7210dc5bb91091fda18746ab9133100615fc00f8b46a2b71c3c3dd51338e7e0fec3114d57866a295c04b41afa266355c2598d391ab2403488881af107610dc8ad801b168d456e6ab8d59201a44cc69c84b3100206be88884370c3e187467e816f031a148445e8073035e38443f7873d123a1ffc233834b16b23bd26abd00d2266444469c849b1aae07ac41d84b722b6439c596515b83d6006c00f8663086e456c8b3c01b003e247c34491669aaf403489991111a72126c6e184f109ca12dc6ab8cfd008e177c873916a99fb33f400d516b923e24748b3cf47004d44de6e1891f013241542c7849b1fe544ce8b38d39201a44cc6ac916922d6006c89b8f40a2d7459c69c900d226635648b584f1095644fc6a5516b9a7240348998d59100245a689b861ea2cf34e480691331ab2027c19a8a57012e13c427285c12206030c30f8abd10021a728b2c36b13ad458e5168a4314823bec51a516193c20eb44cf513396ee44248a4913310761872899cb772265452619a873aa01b45248064b47968e23528aec8d511a23db4464515b8ff22352886c01b0aee3fb2885ca93228e1872806d00d221612e4886507793f228ec520907713a544368858715221945663f18a558c7a29528a8c9d1138e44944e7514d8ff2452e4fe915d148944368ad914d221634e421b914b0cc645448ac871922194566331870d11721fe44fe5151a2b645448a68467013e317c88586d908d211ac1c091030c4545368ad9151221634e424d914d22b20d2c38c84371df1457e3dc8090a2b3198c22984370d0e007c00d8e2d165a0d2c467840722b13a3e74789d6a2bb28fc83b89d6a2b7442c69c915b097642848a8910308ae442c36c8d39019a0d74818846b0701456e22c915a924f277449389b2a2b7454424d914b0d1a1a2400f801b165a41547a3891ea2b31f843fc91549d873b0c47051578e9227da8aac749147d454e87289ef179a265a8a8c09d18be44228a7c8b913f9453669c914b8c3e18740669146a217442c8a4c3f92141446621b9118a28f317c24a8098a28b30144e25143a22e356a8a0c9eb074e275a89fc687003e006c6b5513d8bba2f4409484d9009544ee69d8f75227327345d089d0a217442c85081e3226f440c87551358e22238a88cc49b2231448e596874f91a2230c3a78d54a217442c5bb83f90c45442e5bb849b2246442c30e912b8cc610dc895513193ee2e844f9510b96ee44245339131221544ce3119131803e006c68c84bca25f22e44f6512d9f361fba895c7f9224144a60d78bd2a2472ddc31191230c39449e10e82aca207031488151258b1e2b12864ca091482285c2c790c8a247026c27a84f1013e1394400845308d611bc34e85e322370324058910302d9437669d87e09a7334e486e8d59223534e686e8d59003a444469c512194622e8451f4d39813634e401084f10b82440c850510f9a76443c517511f8fc227cc20389cc9a730d6469c511d88be118400e511b889a007288cc7f91ab5443e3a38a3c9a73437469c870b0e321c548878c5f222200740f591111aae007288bc7f90fee44563c590cea22727e44f68b79132d444619a832d0e79443e21b861d0cc607ac00e834f06aa1164886c7f91382290c4eb83b1138228e454589ea9a73009425e8b7700ea34e2885c8010c4134e669c910983d6078c3104d39804234e286ec35921ba13c404e80211e82440c2e05107a202441645c89fd13e63bec4fa5103835a0632880c8b913f543ee45c89f8a1d713c42e050e984321c1a86ec359013e027424d90dd21d615d4290857709e21c2c38c90e90bba202487d50ff82d205ac0d98102a1fb1ae437950fb88ae43c41a790f50f9a439487c8a07140a26c44ed878317bd43e62c790f79d56272287ac7cf1fe643ce50386b9140943c651e89bf13d228dc877c78321db1ae45ef50eb86b2027404f8a6721d30d5423350e795de1fba77ccef9117243964f7858f13d9438e3f7880ea1c313c427285dca1bf18f450150dd86b202745bb8021004a12f486dc0751a71356e6ad8a449da33b4451d50d994561e5451450d78da628ba740ca2f146e26fc74089d4a1ab096c59a50d3948a19bc50c50d18cde2842867c66f142543364e08a31147225fc4eb4c6798ce28ac35c8a28973f28f45cf8a2ea197291451e8287146d3be677c8a451432204451e4ef99df22c547a38a0ca193))) (q (q (ReplayFast.packedGroup 6 0x33fc34787fd06fa1cf41958090a3cf0fec30f871d09e2478425a849b0b8245a48e880c5012a1e941a791e5a20222e45ea89f3228a1b528f1ccff0bba2b4c3458bd120b61cf438382cb05b1478667f8b6f097a2ddc03b874116220b5471b51b593ee3dd44e8511fa21e42fc367911ea3631ec489dc2710e0d30e640291310c392e7e887849b217a42fc86f86cf1aa61f347f98a0687f7126c1fd8c39173e13c489d51899df6278261cc6270e2646c25cfd10f09361c4c6338d39173e1b3c86f43fb893613c41fd91df2276189c8ae88b9187244028aec34f06a2462289dd15d2142472c2e051318af2317a1fdc4e509ea13c438e81af093646bc8ef91e10c4e193c2dd8f9d07f61ec43d791b518be189462680cd012a0d3c898913b217d0fee69c83fb0f9a2014874917311c6198c68a832b064e0d44065824d22620c3423b8fa3217246344d385d3021e27a28f0d15d214217043479102a3bf2dbc25e8b7700ea47763118b111899476e20383eaa3b3178c0618d6aa3af0b5439e51cf82fe061c8e78078a3ab01e416d80f1012d474e30e91cb0c45474630f91690f6603148e7ce3d0129313e504863d189d473621e89da8acb42842b291cb83ca440a8e4c4c50ba1471e4fd843d13d130e64f98c3913ed471630e915d16ed470e2a7861ca38308ac4ea51bf8c9a2dba8dac68d0d1e1d3a8c1c01b0319457630e91692247027462f43fba2de0d541ab8097012a448a1f7ca031422437c5e441afa2ba12b40d743998f161e1451941af873245741fd83ef035e126c3878627101a46c28aec3ef22ba1b6469f515da2ba06bc2a783ef073212f47ce870f08a246aa8aec3ef0732460c22884370e120d6c1ac915ca30706bc2a783ef0c4e126c25e864d0e1e46c2895c6cf1456357c51447ff869a46d21f7c3ef095a1ffa87cc625036219823ffc39907de0fec25587fe87f712543a0911114ae0fec31281eb23051ffe0d784f109de0fbc24984950732189c24d912b21f21c743ff865d238246fc09951c1889a007c34385808fff117c00f868d0ffd43e687c90bda17a46fe5e490b8a1f343e42ee51bd93c20e9c4e651bb85a21d02683ca0d1792286a1f7c1af07de1934683880ea37319bc50a512b83d644aa8dbc35b06b235aa721ce43142146d61ac824ca3671a343d58cfaa363319c69c51af8d1217721f7c1af07322dbc36c8d0707dd46ae88882d10e7a1d0429087ba87df203c542846d07dd469e3a489e49a0f11441cc4b47a33a009a1f7c3f707de0c32401c68921c10e660d78b470732444468387151005341e0128d57107607ac00f4803835e13c440183992222469c7ce91ab03d6252c683857f227e1a728d3c1af10060e645a391110e16469c8d6c6150e7615fc3dd51ab90060e645a39111035e469c8d4c64d101d469e313849b09e2139438c919908ce079c2ef917f2231466631385dd06964462401c399035e200c405919890071854401873aa34b30544e351a393f2468660a89d2a33f0e041a880fe96130d746268b090035466e38687a509ca238a8ccc1af0732355c8cc84b9168d46661cc8b47035e1c2c38c9199233546765e4891ea33744442a7845b101219840d886250a42007400d8ef51c5a2cb4755891ea33310dc1a5834f06a2232446c88c111de455e1d58a8a9aaf008c2918d5687332d1c2568398a1f307ac343808f003e0cd43834399968e12e41cc4ef9a31a455c3ef43999df207ac0d78b470db2153c313849b09e213943858719100243e4542919923360e6488c519b88ce2bbc8a6c46d2299466600a834b08da119c8a6c32d061943e63318437229a10dc87c51979416163c50c5195869e0d446b5518f8d1243d48b8918d230d45c6346834b069e0d448789167812e459a77cc1af22e23be28c6cc1523172e144e84c4f9412269462789d2a30f282c5e48a189df32d1c25c8ef8a2d70d3c68a515193de043c4cb500da06242a277ccb470db206bc2a78627093613c4272870b0e32403477c8a850bba2bbc236830d22320cb41a782e0a23322e487ac9ed219343942d64ef9a192153c21b849b0cc206c487a8ef921f30d441a7915ca1eb177c0f3862508ce027c62f50c988a64322806c8091a7e177480647ff8ffe1602864d16f22d540362a78627086e126c33090c90362115c87887e3201a0d3c1a891470c4940366c789271792454420389ec99a30d3c87a90e521f233425a3c1af168e40340f586152292446452b91838afe007a88ccb47035e403430a914903d6460c88c91870d3a45bc23351879006252a8c1cb6f004a20ec00f500da2322d1c0d784e509de403432684ab2306462c3268f9d0c4e461c04e809b231a02541a8918e983728b451a86b11835463e8c7919393f628644f4919196a229128c7c7df1a422f528c6ce3d0f021eec389834f117227bc1dc89fca3174614407871b0e1e462c19a916f22b5462e67d8453165a44161a59104a30b0d548c251899186301c48e4d07859e341c00e5187a222119a8c2c3570129460e0d78b47201a12ac7ce864d09de1394313845b08b246028bdc01d22f546068c187ab003a46028c1ccfb1c7a4606596801b180e230a8bfc35122fb0d3c04a517b965a006c051917798c6230a8b6ca8b135d450e4f48a37151626fa88ccb47035e153c27290e103d618543439149003e2f4455e84bc968f) (ReplayFast.packedGroup 6 0x230a8cdc16506b205948858e271fda23447dc88c90cc6466c67488d4a3370594885849b23fe1a3c0c58183097212dc8b3924700f13ee60b283591f7247940b2919b24b2492e0b2902d248f10943f7519b8e263ee48f2919b02ca491c24d92591526492a8f2c1af09ca47928cdc16506b23ee40b28f7106a6466c92a92598cc6495e1ad88d51f261fd292acfb902ca3dc41a9919b152640b4025804711aa0b4439e87810bce0ee40134fb98e1605940d790a10312062c7dc8b2b101d494e2bd857f0e0d3ee624d8c390d1a13947dc801d0f6215927dccfb9118549461ac9248a49f39ac4d6524d85360cda8e0d1c1137d492e46788c3123a23043ac8e28a18b28bc4df89d5218a28f2924c097013202548af5247869a0592922cd6b1a95490e5e48026a48318f4503523f877228521f7c3ef145d48f604b8099012a45ea8efcfd3013208ee39d91f70f7505960b2880d02ca1c3c11d4699813e1a628e8c14908fd45c68e985c0847748ec8b881650e36441c8ef84b502ca48ec8b883cf20620d448e885bb1f3a0e0411d8b6f812e026404a8b6ea3a3477c27885c123a248d28eccefb13e547468ef84b509e2170407d807901e613948b891d1247a0d3c8ec523d9a96353471e51dfa3be48ee38a8164a4731e2c37b523793562f7c4e15235a3a6428462f922d813a440a5fed1f71d522ff28b8c80b02c9302660489c4968f0fec5024803a2e228621fdc63d146d05961fd816509e2200c3858719246a2d1a914ca6513cd2d1e326862709362d1c88c914f225e22e44d789f50f1616b43e6922d24512d1e3268627093646545a352359012200a919c78f18c948c648e922f970a2342916c35506ae35aa8fdc4bf1025200e407816507f612e424d88030c4e43d48c38c1523f62d1e1a78351168d48a65ef89d882cb0fec0b292290fdd48ae48d86f4a45312dc577522794ca484e90987f4a44b28f450a8f47140d488e3a487c4a443198c90fcd65175627da90eca3f1472270487789eaa43727dc14389f4a43327dc04189d0a42f0324023521593f618f44f6520f83d2483a909c66f13b948468638a42a41f07843104e799cf22832906d15d0fe9482e1ab8096835706ac626520981ee1702754c5211d51481e165920586860c32901c04700923dfa730c5211cc1480633789ee82cb059440751298c3e44a42ef51ff8c3e188c3468c5e82cb20240b251fd87d647be1f381cd02f547b65098bcd1341478e50a8bcd13450bc63e482f10f85313e1f583e906360b125fbc17f00f106d64f79171182905960da868f0c3e061c04a820102fe00642a183fb17ee473c3c081e103b21c7c8bf91850972150c03c82e30c3e05bc24d8803020613c427a871902ca47b46278d8f15f2478c8fd840713da3d1c4f751e3a2260fac1f4831b058a21ac7128d9697ef1a3c04e8bf69673006c0c08b3900f106d61fd84b903690a7614e847e9fe700745968ff3123d463e4ed9137a1de26c2668d1ef13d9303e50289db181e26c20dac3fb19a229a425b871909ea13c4401849b0bfe463c89b86630ffa475c39d873d22ce186c15c80b5018e006c1a880cb167201e48f191ed23c606d462751e383fa05920dac1951b1e37040da81bf03fa3b0c58491e3080e47ee4e48f47138d06d60ca8401036a05947618b0923c70fac1f387e10fc607340bd853f10b2298c40f513794d2200c0d7861f100a03343d69136a31f0d2c1aa8357119e247448f8eab117945c631e89fea26f007489b8b2c99a30fec3858803035e126c61c86630d1a317c31191d3189a03340d584f109ea1c648b8918f22ce0d5485790f102ca334431e91e31611459e3469167123947be20389c6a3c73dd44e35113a22627128f0c867045d46fe2d881a70b5915960488d771a290fee1fd91bf0aca02745888c5f238b146c8735153822210d2584d15313b115962b283fb237e471427884e5161212d487340c38186011a584d1bf16ee18744048b08a38b15941fd91bf035e33fc8f0916909e213948f191e50d3915961fd91bf238a13c42b291eea3f32f4c2f151f78e760cbc3a051f3874e0ecc4ca51f193e646ce53289e087f70fec407515d8f1642ce4fa8d5113c52dbe00d8b2d01460074859906096132dbc25e8b7700ea01dc3118b1117a6357401085e31a9a1a7439f809f05b50fee1fd915d0e261394584868f09de46cc24d91f123e647dc7ce51f389360fec8ae871309e22c2427284ef236647c425a868f23e617026c4c7ad1b1147ce8f98079093647de59c917aa3eb27844e683a706d547ce07891f30f5a475c04b51f3965a028c00e9176a3e31a3c5b791ef897a2ddc03a8c4d0c4547b650c8a0b13aa2c344d34b099612203a8f5c3d702d1474630e85210b8245a48e88ead81361eea584c3fb22ba1c4c5c484ef09ca13d40d7849b1d5a189c3278b091f39460660389f296731eb4165873c96130d1c40287ad236646048028b09012a461406580cd050207b423d82ad043a2ce486b8a2f0d6228da59ccb3923d334844f95005868e086c11a8219200a0c32584cbd1131600747bf8b08a30345fc8c051e78eb23dd2756c61f22ba13c45c484f50b8245a40f081d922fe3ab4523515d87f606bc24d871d09ca479c313915d23cb47a466b515da2ba47928f3c3fb0e3a13c427291e123c6126c8f391e923ca33fc8bf869ca3d3)) (q (ReplayFast.packedGroup 6 0xf9a92acc2d249b1af479a524b87620ed44c9485f84b2217a4bdca65135a25ec4e151df935e0eac4ec51ab8dae16027f6c9b9139e25ec4fa4c5787321fda460c5530c39109e7ce861e87e30fe428e862484ff0594407827f0dca491c1f88a851ca6109c03c851b1fda477a1f8c30723560fc4729427f84fe290c40781650dca087413389d71182090c54283530fde315c4f548c184fe0d4c90e427f901e0594372827f0486230213fc80f02ca1b9413f823d11832a14595427f8dca099c1cc865d06b609fc46888c911821ae45ef835311dd09fe1ad8a6104fe113c226801e84cf099c1238a8484ff0924180892b035e0d4c0c4827ea48f148c24c873b0afa08ea91dcf9d0b8948c62678498a3ff198c731519d8c3e18740c1851700f146665fd8a3ca233189c7e7c5070c393ee67ce8fad8b8a3eb42de427f84fe0cdc00f4a6194c2026276fc1650dc906be49581af0491341e00d8ede97cb35b433047d386a63f3a3a7c40d0fc51b6628e801e87eb01dc5f241af860e0ffa0b2c5810e1e1b6440481af0b021f4c36c8cd7100a44c43d786f91b560fd43138d070e9e059476784ab0936461a3a7c49b0c4a06243a74d07835e16043e986d919ae201489887af0df236ac1fa86270936341c0b28ecf0966461a683c54f0c4e30a4628862503120d649178b2c98a3007c0c486248db316041fa880f0c9a153c628871309e23ee40b284930ca61f4c24a862517a6008c0c68af503b22a1431381af093642f488c8a71002a0be48cc847f07421b646834c519f72314287aca6513b53ee61fa880f0c9a2a143e9862709363ee42728b77237613c42ee90bc9f731c2c2c04a9fa21e1f7a36cd0f516be27745e489da8b033ee44068fb9101247fc36c8b7707ea153c25e87d31f721894329802309e21394313849b0b0245d40c6809d047642f22c0d1ff0db22ddc1fa854f097a1f4c7dc8625150a13bc27281af084a46ec0c4871d0cba160400f8341153d3ee68ff86d90fa62e2236cc6d918a312b491d4b9f9366284c50a90ed13b91b6636c88090db247fc3e983f50a9e06bc24d84f109ca46bc5cf8661030635b46288804973f189c8c346d98db247fc3e983f50a9e189c0d7919d150a194c7dc84e509de12b41f8865d173e12b424d8c2921c2491a8ced1ff0fa60fd42a78627035e126c9188079030635b41ac835b0c4a451c291852105ae13c46b5809523392e7e2c08619173d491e8ce924386b202528cec01d233a4152918d1ff07ea153c5f252059362096c4ed51ff87ea19343e9854f035e126c25c84ab02ca47fc5cf818b06b248f28ffcf9d05a246ec30c910487e346ec16886190a420d641f883fe9ab7012c02385de973f18941ac835b228d295e3378ce88fa7295c1fa86150cc6126c5cf86890d0e1c54387823b101a1f4a5cfcb9f1016295a5cfcb9f101a295a5cfca5707ea198c2a781af24621a645cf84bd0cc2009438d870f00e635348d682dd1ada356a5cfc4ab173d1f563ea847e973f05941ac835b1a95295e52b91ff0d1206bc1fa8617240a2a145cf91e5153a124c24d84ad2486198c890921f0fea1e044bb52438cc6398c8904ea9865e3aa28ffc3f523fe295c313849b217a48c62568b9e953b109454e5205a3fe295c1fa86270936461c344880ea30f461c5c29224a3ff12ac5cf51a98592441620f83fe94af2e7c1fa861514ae39848fb878123ca007c34791050cc6189c24d87f51a0d44165cf83f50c2a47dc730801f0d1e46a25cfc3f50c4e126c0b284f1173e4414326835906b6247c6b59242a20b189c1ac835b24612e7e1fa816509e21854313849b06b20d6c3a08d6b05a2009c7ce919c87eb0fd40118495220a2e7c30e51058fde188c58883f31f352e7e5cf880b0cc60fd424a896f173e126c256870f0fa5356e24d84ad217e356c3879104a3cb1a1c345801ea2ef15fc3dc51358c7a276a6adc493004a126c89a8e630e2a356a896d12d1aa62742896cd531c5226ea7dcc41f1f7201e25cfc3f5092a18741fa8495004645dc5cf8623162244b28cdc34508fe0a7c19b517787ea12543118b9f07e61fba805c9c7045626c2800c7ef095e40025cfc3f5092a25bc4078689095a12ac5cf4ff3883a3ee616492049d530cac3834a9f85924934186496f96223aa48fb801e87eb05947f98a9f02ca3fcc1fa8e2707e6188a3e9ce6312dd0fd60b28ff3153e3fcc7dc816506b20fd4213842500f2201c3e985431fda49121fac16506b23fcc7dc849b07ea47941ad88c9123a1c548bb43f582ca0fd40b283591f7215dc38783f09fe71fbc7dc880b02ca0d647dc8ff32015459e1fe8740a0171c3c1ad8b6e9fe71c547dcd00b1f7205947f9919b09360fd42a1900306b2459a8cdcfb91fe605941ac849b0fde459e1ad923c87e30d6c1f8809720553fce805919b1ca63fcc3318165093612e48b3835924ad0fd631183f50e81466e7f98165093612e425b900322ce0d6492c51678d1e0d6c1ac91669fe7402c7dc816509362a4c30e861f249614840c48ff306b2025c8bd4ff3a016059481682d10db23fcc8cd90c29fe70594805902d05a21cf43c086d92496187c0c4861d0a422a4c7dc849b23fe0c341ac83530652232446088ef17be12e43e68ff2a3ff402c0b2919b883a40b24b7ca31147e25bc522500b82ca0d640b2919b2216389c7f688d12016) (ReplayFast.packedGroup 6 0x5b40b580f7035a2c2c5934ac187ae014c0b2929315822c863f7842115de10c428d862323a62f4c0b44ac187ae189c3268651150a281457783472546232408f816902d6033c06281fb0b5e2c2c3e680a3240e0c7410e89e3074e4ab22f2c27f0e3a0f5c02985e50e8a333a2f2c5e50f161ac413f871d101e0f5c0299129158217dc56f8e25166a2cfc96b825119561d1c50a866f1d0a4a6c26287fb020a2a6c9534ac184fe1c7440785e5225205941eb8053026e33e42de8f0723721d1c5608a150b0619bc5908e8499f309fc38e880f00a633e2894c0530be233e43f78421167e398c25f8663225133e63c586b10506189c3288a8505c638949458b351582160c1a487c90d4e155c1898cf89e0f1e2c0998a0713da33a45328f068bcb09fc38e880f07ae014c71592d309ee13c42f88b3504a232ac3a285e515de194494345e58f162cd412885e50fdd32ae3c58cab15714b5e1dc89fe8bcb0f5c5428771068e4a8c15685e514e20ee4013835b13de299488b89dd086e04741cf52d58cde3a145e286a9033e243a969c80f25a6108457784310ca2146c8ee52d384fe1c7402992d30e8a46e2593c3490c46187c5bb8b26a5a7438c13f871d101e0f5c0298e2b0ca22a143b88347166a2b041288b9706920ab42b985e50e7d44fe6f981fb227d4b3e59f8ac1097e2e5c1a485710c4a45d40c58098a59b17dc2de4303860e0c0c15651b98f161f0c2c18ac18d621e2c9428ac0a08b29ac3f74e2b901e09fc38e842d1c56319c1cc92cd25921fbc3a28c81208a0d341a591dd0a0e1ca48dc921ea08b0f2c822834d07020d448ee834f01fe451c6ea50458e8a319c82252cd98ce10b41e58053259e1fbc64092cd069a0d2c1c0835123ba0d3c07c8f91172e2ddc2a384970ef613f41a392ab02ba0a04198847ea59f10b45428241068e4aac1a5834f05020cac3f4830c9c57203c216827f0e3a0f2c96392c90fde1d1471592cf25a3087496552cf8da22ae43e686b512fa25148678a1313422c943fa8fd12036496e3c98ac89c5710b496392c90fde1d141e592cb043a08dc96786b124b638ac94952cb885a0e041a792caa59f10b496487ef259b1d1482252cb885a1fbc535834d01de474c2918f90a5930f2c216864d150a194c120919ea58f0f2c2168053258e1fbc535834b01ea07f40df816d055217c485752c7885a2a143f48241068e4aac903834b25460a027e7cfcf10954b161a484fca58724bc94a52c19e2e3e7295fcbcd13d5346e0468ecd1a350e261c487faa0db17c484284ab23290e2621b8251020a0e247bf89e884d309a483652bd8bca0ab295dc3a7071933366669194a5733bec50552b79df6286295ac5f71fc54ace70287cea5630ecc4d452af8b1e276a956ce190f9d4aae1e582410559480e1aa835724054aa641088a525014a9e21b8f7f13c944fe18e913e976716cc2d680e117654a961ad92a311b141660129058a54708d4167830ca54322f460a88cea53f148c497529d8c7a247a94dc79f098e1bc294cc34f1ab54a5e21984a4a52b3e7481652938a4648c2875cf9d247603ec875529180363b8a947c55b0de1005600a87ee9cbb39743fb8315063e0a32783c66313b626643378f0684b309643d09038a51b14fc367528b8086010437a5289950a40b2943c51b0aa9409620790248ec719043b1528589362fa42c0442385f6108a743c6751d0d4a0e2b18038a503159c2e5848d099149fe86887f4a4f322742525275912e129290ec22b1f1d44664db8bdf13c12a9e5e19119154d482e1d88a98893b133c025427f893a203c8d5921d0ed209fc3728e9f2416453a90ec719093a49d41a5921ca4eb127493a8719229d49d624e83530e324872939c0f30b893a7e93a9278893b203c8d59273093a1da43728e9f241627e493e88b89d3f46ac407849d0ed21b949398e9f241708e41218e37150a471274fd1ab101e12743b486e5248e49cc93e892b1d3e1cf43a0851b0a42439c3dd8a85047a482a93ec42d24f3091c5428e529d3f08743b4892b1b1e1cf43a087810a36148487387bb0c4e2a14326830f05c608f48978097117202d4478893112d227d44ec89c5135e32e47ca836d04b62a2c0d2838f03a23a7a93ac3070ed208fc00a851b1c6d25ee03a90e6893b25ec1a5849ca437091c54287ee893b1c644bd9273101e12743a28b070ca6398c3318399243222e493a89f4893b398c331849d0fde10c42178ee711720d5c1aa88bc893b398c62b81d50732189c542864d05c644bc90c88b911e224c44b489f5138a26bc35c8b251caa486c3788da7214a246c24e8593090646fa4bdd273101e46ac4bd927924fa2c1c3b98653201a06b4910861ea4fb0914372527992f649cc40791ab24f21d145838653073249f493052678742499c6bd527d8732487c532866313c6279493ac6b924ea187293cd27924f710b43f75279950a49de12386e492f749cc38c839912f6498293ac5070e5149ce407827f160e194c0c18769171949c687789e6a4df26ec4f28bdf14652e361cc8647971a1fd2322c6470c8a2e2a936c62503623cda935c5f7149949a608e8046a4cf03d41c052658d761bc2931d1a707561d244dd526193ea26bc4fb90ed13b1497e2f384e90bc12a667ba8abb0e8a2a6292ec9c7074e276a92dc351119148ee07d923aa4b3034448d5257880e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7440780db14521e2c2c08a290f161fd433191c50c3916061eb8053026e2404313864d0ca22a145018aef05c61dc41a392a302ca4b5450885f12526230c08f835b02d644fc8f842a7901e09fc963871c81b7203c06d8a35054e28ec2c087e91e0d191e454887e8b03036c1538a3b146a203c13f871d1e0e19445428aef068e28ec3a38a350d621b4451d8a350f162b02153c0db146a1e2c2c08e2b13a6203c1538a6b0ca62b245048647218e1fd2323c78b0bd217045238646959306543a286b1130a25344bdc7cf0b2a20a63588828854f203c0b282a711ef19342e28b2b21ce146c8e942a781b628d43588a09054e0c62414cab912b61b3a153c2a7101e2cac4bd8165101e438c577851b250e188c27384f723f10a9e06d8a0902ca28d43c586b1101e09fc38e8651150a2bbc1a38b21254627e453289e7054e0c665d18a16854f4a4c1ab88d881b709fc2ff82a70e8a036c4a2831918ce0e6451986cf0f861f144258bab0fee14d457b8ed900720e5643a83b6863338ac06d89cf0b02268413f871d101e0a9c1ca87450b520c6450288290fea198c867861f0bd22e32414c80f01b60a9c13f871d1c5616041ca89cf13421d142d48319140a29ac0ca894512fa1e043c988290f9a1ad447b8a130bd2170452381b90366187c7a086230cc61a2c39b87f9014610dc8cd48f79fa2406c5644829939e16a448289450da24a14367822d1baa17148678a470c3e3d0434e81c11d9a302c46d43198ee20ecc482894512fa037c763912913ea40b4331835313c63f5c08a8b7917c20bcc74940db84fe1c744078e2b0b020a9c1ca8745050617fc47b839919560c642d18b27176a01844d1903d167e0ecc0fa80db0906051c25280511052227218cc3990d620a0c593805f0f860c6431f869f19d2281a5c6ca470b8123de13f871d101e38ac1538745050629ac0ca88f7164f1e2c3588adf157240f471287c50f8621849458b3f166a089411683130b0e01944198483113a229443884a509922c9c13148f78d623a644b088e90da21f147198b3505da2e4c8f043958e8a0a0c2ff86270c9a2a14171877118ce0c6487a89ce86330e641ca8319133224d44b688f5140e04cc1d989ed174216a45718f0110c22e5453c4395873225844e889c715221d4442587c5167e398c7b68b2500723b6443a8394854f1604715880f04fe05941538c67073223dc5c68bb514652e361cc8cab197e17145238b8c997f0e6465f874710961f0c28385830aaa439a65fcb3525160e6456f89a3140e0ecc18c80df1d8e0e647128e6318ae2c9434f8675063e0bc47494cab976a274247bc2a7073209fc63385811c56203c38e86270c9a194454288f7197e28ca47bc39911ee32ac18c893512da281c4f6874717422b1457187c30b52121c780853524e932ae4b0892919f22cfa47bc399200632ac099831995be38949458b3f166a407c4d1874717422aac6748f6d1caa2e4c250831911ed407e1d980df16fa3b1c73f8e6311424a02655ccab13a10a9e2c08e2b101e09fc38e8283054e273c87a901f21cd44a61d988fb1c2e2e545928b7917c20bcc72b50f593420ecc482894512fa189c3268a85140a0b8c06f8b7d1d8e16cc73f8e05094620945c5805103ea051a80fc0750a362cac8ee4cf999f21fd2153c2a7101e439c28d8bfc854f1ac42c08e2b101e09fc38e864d0ca22a1417182a715be4a2c577878b167e389496b88cd0fea159c67c866f133627bc33a80df0766385c7108e5a919b0b4453888cc9d0f2e5c1a485730e750a9e4078a8505c61944326862702ca1604715827f0e3a17249498aef068e0a9c27c878b119a1fd459a82510f16389459f86b125162b7c2b38cf9203e087411282ad077e3a1c87a89ec9d0f44a470b8e86a25327641308e86a03f2cfc2b3878b1c4a2cd4358928b15be2ae4369875b0906132445088a5112e129472a82cd04ba1fdc0ea882099f3159c4e286751c2e233e95487ce919b0d1c95182d102660d6c18688cd119e08741d98be0854f0a9c343861504750a9e407865115de09fc38e8a85068e4a8c0b292930ca6356c1ad92cf09da0a9c2ef9175240e049c2908bd08bcb27141d989968b03203c2c08a350f16179451d8e630cc633e43f48fce99f333e42c085e5147628d4783c78b19d2198c7e74cf98b02179451d8a3504fe1c7440783d70ca22a14577834719f2431c7314cf98e8e014c2f88ab919d20874331830d055a37cc667c32b042e0a02593cab912b6044474245e58b0228d42f290c716852c862108a85068e491c95245e584fe1c7440783d700a617c4593827f0be2160451a871d101e0f5c0298e2b02ca2c8494985f10f160f5c029864d0ca22a14577834725464a9446c89f9023e05a40b58a8903f62c2c00d831d2451160613f871d101e38ac2f289cf0b0228cc1cc8cbf0fd22ed265fccbf176b212c5d58507176932fe3288a8515de32ae1a38c311583087418682b9155516064a2897d07ae04dc2c084f70bee13c42f88a05219e284c2c785d3195604145608a6b03fa0aa406785b109422c9488b87f51fa2074492d4ac1a50e439a2c0c3d700a604dc56090cf142632ac65f8581250a29ac3e681fd203d32fe2de8a051c76163c08285d102d612fc0f78cbe99572414313864d150a281417192d495830f5c0298ac1164f1dbc535865303fa) (ReplayFast.packedGroup 6 0x34e65148b47180d2e9e4f9803313d905c628d90b081ab1c7406a80da803300646338171146e28bc51e87831f9e28f4517910f0b4617fc3138d390e521f0c719855905d62ac401c42fd8c96193c2f48ba682e3006415582fd0f6e026c0b84d1ba21e307a5d3d25f235e2f4c2678ba685fb036c17e8bcf88b6201217ec01902e3443c60f90e281ab407c40240198b460aac38e828301b62f3c00c8a3713f613e40b88dc30c3e187428d88050f021eb459681c102fe461403c89e905c603520b8c4f9146e2f3c4fd85a305063e7417183471b7e1e043d68b2d038203544f49111230a0c2c17e8a7081ab286451786b10de213142638e33207226244a889111972098454d8a5d1a3631942cd817110c6225406084a501aa08bc86b4dbf900a13e622c845b1659006606d871d0556407c00c8a2913ea1d6460386270fc23dd430f861d0802273c28d83cb256a200465a8303868e11fa00cc8050f021eb487a8dbf1b86187c00c818702fe146c3998739012a01e40b28201046a0d1c186840108e210a41aa830304a240e4379890112f225044f989e1237a47d435d8d971f420e3a181c30309f216f26dfc8050f5a43d43138c210c4e1f8c2008f9d068e05949518dbf0a461ce404a830d06a2087458b91e89b7f1f8c20087810c4a07640c3847f012a0f2c24c8d21097e27cc6df86f0a2230efc23f81d90c4a148c8c250f5803e006c00e88c3180e189c871d169164d407e22c845b08da11ac00f801b014601c400e88c3008a1ac489390a2979f17a492f90e1235e4a4c2768b9d198a1eb45e8812703c2356c31284270e6640125cec459173a2f42460c053179d0aae15588c1203e438a875c1b11899438e633910f195640b43ef90df168e431e3c18aa6a05b282c5d18a18a03f2304887809f013a1c7406d925f09a63b3c2ee85790be213e4402846d08ae11ac77580b10042187c1408627055a0afe3ef821d21810aae460877702ca1c7404e8c67164e189c1558a29180e28da155c5a3221e0a0c3138f9d1a720b8c3ef8a2f13f628f43c1872b0f8a212c15f833f05560baa460c0db0a42407c86388c1205a1dfa863c52101b61eac39d502d87ea29a2810ca0b14322dfc4ea501f8a42036c04e8a690c4a193c626501b86b602527fdc6b918153c1e4dc89cf241627d2739ce73224a39d2749c5450c4939d6902838b13b539ce4dd8a8b13c9249e49389b307562772715cef5080e38b26b0c61f0b8a078c8814b27964e187a689d11119f31cf405986e4997f14849614cab940e2e8c50a4c0b8756096c6894bdb803a007c4614bc7a48228f25dad183003e2e9a5cec68903ce497a5c6c359012d2c9e88185c492df148c4b748cd80e648ea400d0eb00f10a9e08f804684ff20047fd862481b7036c13f8a311472203c38e8283054e28fc4668a0d0c9a2c9c5c68c81173a2e8424d85c5148e03f47a0862300463ec25cec5f70b7a126c8904b8d81b62c9c4eb880f04fe1c741418a39054e2334506864d148605943f785bd0b8a10042fb80cf25624592593c80f01b609fc38e828314720a9c4668a0d0c9a28c451f87470d6210b43f78c81069a47742838d60919b28fc3c18a310e8e255448a898d1862235489087c514ea1284176833f040621ec43e8a7310ca387472a822e854f036c13f8a3114721ac44aa8915131a203c38e8283054e275c466874514d60654329897b141a2c84368822d11aa4a146ea85c5148e187c7a0869d03823b343e187cb0f1a2e72590c0f717b925ee358897a91ef014c1eb85f121fd23563c7903906261f12466c80f02ca23dc06d82a713ae09fc5188a43101e1c7450688d51352037c1d988cd178e45924adc75b12b62e2a466c9d713520ecc50680df1d8e255448a898d0c4e19445428b7d0b662bbc17188cd1c0a128c4fe8ac9972a2e2a46ac2a704fe036c521880f0e3a23541eb805302ca439c3f78075250e11dc27b902092b73b1c1b68e050d9a16c246aca390ca22a1457782e3068e4a8c46789fd141a275c3138e55026e059451886b112aa24544c688d52282256c2d685af094203845648a1b159a2bdc6d2882914f22e2c33886c314e6296412e903895ef243c71d46c38f1e1ef43618a5895934a4c739495b9cf24a4c73a48d593ae283472a8a3112aa24544c68e2110521d6c46a82250d9a2eca46ac9d7141a28c435892ac919f0b441ad8a7111a90a9e06d827f146228e4358880f0e3a10b41e582a725921fbc3a292d10da1204e06c895a8b03474c2e240db84fe036c4bc8941145216046338a2b102629d46748f6d164a19d418f88ce95834a043e7458181b609fc38e880f145a28a43c5894112f224041418581133e2b044e683b315922bdc3a28a6b0ee21f142d48195164227cc70b88fb1a36100c1768368964306543a287c5076625044bc8901205a0d4c33189e1022a3f5c68d82ef05da3e5257bc27f0e3a203c06d8a2d14521e2c2c08ac1139a2b244cf83b3128225e4480828302ca2cac4f98e1711f62e543fa8b251a3643442018dd516f2280a564c99f139a0ecc4a089791202189c3268651150a280c57782e30ee2037c46685b313e6218459287f71c423732560d2c90fea10b43f78a6b0796198c6e192cb0c3e08dc0c08f908b03036c13f871d101e28a43c580530b0229ac0fe87710fea198c86885f117b64a248f8458184fe)) (q (ReplayFast.packedGroup 6 0x20127e7c52121f13d5e38c8c3d8032036c61e8809146a290451690c71475204e0708812987b036c4048c3c9673473c59c8d06987b00645168a410eb21c7406d8c3d0c3e187428d8f5713a63f3c804cbb114113f3e81883cb21c6200422d81d906053d5e00c8f35945a29043ac8f7513f130f600c8a2d187a2902783c775047a1b9276aca850fd249da6dfc5790a4d344e2e288cd160e0dfe1bf87ee88c7118c402418d813a008c28e818d0c49006600c8d039012036a655c12717a12fae4ed89c316fa26525dcc53b25192e9e4e686b1139d29be04e809b0f6d24fe3af8a6e85fb1eac68141d78afa3b5200ccdbf127e1e0400c8ba703ae0bf479c86c517d6461c3f187df1df200c429e82f7069644442058e25170a20bc4168a3319561aec25342fd83ae24fc6df8f070f6e026c5d38781003246ac92f810501920bf451b8a0b137e28f487890fd069604944ea924b134e2f8406f8bb885fb0bf45f5c627168e2f1c30e87491a250bf67e78f350fbe011c3a284cf0dca3bac1a58248819303245f586250a8a187a0ebc93f1b7e3c1c3db830f01362e9c3c080192356036c59386271f3a192c17182fd03ae141c293848121ea28dc4df8a3d14321ae44c489511222357c5fd8da70f9e1d2c2cd85cb103210d435481f1105d3c1e783893e9e7328dc5058a3d224a2862783c579013a3c1a79ac7df0e8a1b9411f8ef89e0f1894875861c83af46ac59386250c4e193c0b79103031a170c05a85f721ea24444c48a37137e28f450c89a717f61ae48528da7086a19c401b810d03e6075a739c5fd201136fe49f87811b7e28dc00c8719137e3c1c6d380db0f561eb459681c113f6262448891ab1eae286479a89e90756096c545838f0dee10e48a94dbf9e0e006438c893f01b61eb43d5878123563d5c6df8e730dca02cc538917f042a0254124818707ea187a79ad1851dc7370c1fa897a9b7f38b4051801f003a415400d8dbf11264a7477188ad00762d5c1a587df1e72369c7df875f07562f7c79a882e9eaf4a4c92f8bd103c2049c0238625042a1ccc3724f0780321c6449f80db0f5a1eac3c091ab202e45a47838a19165a07044df89fb146e2624488917f230a363c4f4914304b62f7c21c86f7071e1af48a94f0781b600648d5893f0e321eac3d6913f038245a43c0917f230a363c7398af90dca116c10e82150492025417181870196187c0f6862703de1f7c3578e250b0e1f047838f5715323f2c4d589c312523194130828c9eaf26bc7ab89d8a2d325ec3b68e3522cb0bec538513f964e38b400d8f9d1dc638d490582471de9405e94985e924be170c696919517a2048c7574eed836a2722739c7451e6e1ccc3ef817f0c4e18824bdc5231b8649b482c493f8032036c323897b127e1c648784d138a0e357a49fc019235624fc4bd80db0c8e27a45d389bf075628dc12d89fb131225444888a0b19f62a2c50c843b0872163c1c781110f9e1aec35e82cd086a3bb42e8493fa16224fc5934ba78e3200625cec6bd14e525ee06d8647003225ec38c8ba72222344c5ce913f22b22d5c8c387df081200c429e9263234e2e145198981129226ec50a8cab249a20ba689c0db0c8e155c00c8719174e44444bd8d1322b2102489f91870fbe39cc01891a7087610e45c289811292405a89fcb47178e18f48c74e73924e1f7c9318e7322532e145195111a4c227d43c189f69a27027492f84d301963baa5d3c0db003225ec88891ab100a116c22c8d13003e007400d8745174d444629087430e760ae43a29111224f10dc40251118fbe189c90a862102de0fb267dcb9d09a62e9467d4b39a3ae2ce404b4dbf803a006c94e92a0973b2e7406d497b9b7e006406d91ab12f620126afc6b91abd43d63138fcf1f3924fe8588eb70c3e13dc274893ea163193c7ce8f371c6a0bec39e497b9ac2116c22c864f0c9625ec5da493f82fe3cdc49f9287239d2e766628b9d24bd36fe06d8019235602745938f9d0c9e189c32387191b7e20127e7c7df0e8a1b941238ef89bd714844974dbf886e25ec3ef874524c6469c3728247231a45b44fa497b9e6e344a323c45710090fbe051801f003a415400d891f1186163c6d041dd898a2a6a06ac1dd03ce05aa00cc0190e3a0a0c2ff83ef18ce443c06a8a37145e27ec51e8a0b0f06235485f87510e521cac3e187c50ab200e415e82ab8c8e0cfa06ac3ef00320aac06a8781221e1f7c31390df1f9e2f1a1f7c01905561c7406d8dbf0f021eb41f7891112a2262451b8a2f13f6282c59686b1207238cc0e086f1250a12fc49d918513d225ec65c8261222228642c784c7098a296454d8deb0eba1b4417687c492f712fc358902d0c4e282c4c4895125263b3c2f39093230a146c091809513d219844d38195037606f41d6901f13aa25ec570c0df1ec90fbe155801901b636fc3d687810e3a34e45708dc32162070487a911107de437c53186b115be1d6494587e111aa1f0c0d48ecc87df0fbc3f151118c3e078492f50f5a42a4602858c01b003a435c5d3d29d0fbd2b8631387810fc642c45d383ef881610243ef8ae10eb225e41f7875f105e20b4253848909061bc286bc01b003a1d6446150b18c4e1f8c20087ad24be43849498bd1024e078404a86250a3619840dd8ba7182a1f7c3ac89cd203f0f2c11b83809f430bcc0144dbf8556036c6df82ab01a9) (ReplayFast.packedGroup 6 0x39861a5880b00d2198c7308a1b238b35444ee4e6197464a3218cc0690cc6202c5a189d6836b06d44fc8a3514124b6418c86b10d7228b451d92eb0d324b6c3b48e61047646b48e252eb86be202493bca410c7a468a18cc1b5063149b65188769147d06d696c880d036a27d49368a36836b198c405880d036a2d0c4fe41b5a4ee06d450c52779016198c93b9229a452291293bc35f19d649da974c9fb106a43d2973cb7f13514afe95f89a8a5cb006c00f92e499ab17ec029871b1b061a740f481df19a94b9600e891e9053395441452e38a9a0d22970c5990f9d4b7e1a38243131d4b7625b80789857140c6158504a5b301a450489f9146a00641af92d90d621ae45168a3b25b620243b492b111721b7425b8243150a439a96dceab14814b0e539885b112a4b0c29a84a6a5b301a418cc31914114b5e070863f0b5d4b566d292d114f23874969c0e10b5d4b463ae822d1571241e01789069f97298c7e551eb80a647aa689ced51a2542361ad92509def10ac77b43d187a2423281dc591207540be7e1902ea16b0e34089811121693bfe6e08efe92b71d744ad41978ad6065a71fce251c7d4aa600f917aa3d717dc8f549838086260a642cfbb190945d60229174a237078488d4ef780e63bda4b9c35f12e5499e35e92a8a1af007c86b5235a4ce363a2ddc5bb2469429635c90a4a59f009473e4c118c523042767c6891d9d2c863278b20a5570d1c95551698dd245a26abcd571b8540be185902e9e7f154c79f4f2187623c82963c64d0b794a0e2979282807314bc01c41ab83b206aa6dac34d1b693e7e24a8f9e9f870c2c7e152c594f22e2c52c92a914e5263e1eb898ea587163c5be86a70d5e19c40fb51c99716395c539867123914ae643084a689873fa441482250eb6395c5c5878d098629ca958c7690dbd4aa63c7825d0de54a9e3c68a58a4831fd43758ba28f331e6413090fca3f302e46274069901a01a28f6c5fb0c3a2e5c9204f5b897e3d6a7f6d1ed13c52ca659489fe80d301a48fc83c3079e0f644058fed254e177425f914f11721e2c4ec89af04b61bda953c5ef00d147e60348b7523f132ee36e8cbb09314a961a7824525370adc1598345050101a64058069072d4a1e41a89a680d301a440592871426286c94d834b13b94a865c28a14a5371e2c53289eea50f01a41a5928723f201a494683cf106a4a22946c80b141a28143c592d6977f166c5df52898b1e33ac4f190cf23d94a1e8fc8069079e202c51c89fd1cf22834943883513514a1e4c68955122a18f43e78bc51b2e1aec35e919181a629ca771c2450dc612b48204069901601a41cbd0eb146d01a677691f9232201a4405839714ab275c74c83b8872f0e5c4f6921521ca2df44cb4397803247e48c8880b078622e452a8ee306ae0d5468e8397008a11b415a526d968e305252ac40714aa30525a2cb451409464693689fb143227a44059190a4db202c93689ef22ba27f2936d26d101649dc8aec66f22ba0ee293bca0d1d56275a93ac399077149c68aa8bb0a4db200c60a89c892f71db44bd5263a3ee49860598740a4b706dc0f643dd87ba20d2920cb7709f6125c2ba84e0a47712fc2c184faa3f3202c8fc920b879e0f6488351f99a72482c8fc90eaa453463c3fa520b80322ba28fcd0091df647c68c6927ea3d34ae450151d99512058a8e6c9cd0e8e27428d5c0cd224b008c6df862481ff03fc78b4f57940e3a1450a4019803220348928f56a287020c4e74f579eae1c5400c4f579eae28e44fa80192286273c38d8082a2873d5c51b8a29147246ac8a18a3307322a9a07fc0c701fd46e65198a370e922ec450251ab80321c547ab8d399a7228da7abc0190e2a006440580191eae46aa8d7c3a312ad46ae38d9106a3370cc4140518f8f1629128c6c78b14613ab604e8eaca04340844d351878aa61dfa7abc0190e2a3d5a8c1c0950132025c5da4f5780321c6c00c880b1ead45d60258099258945b68f88a309eaf3d5c00c85f522861ddc0b285c301e616f4325926b00aa2334633834f16de06341a484fd097e1bc48b4c3990f0628fa8a1d14309560d441a78b6ea28700642fa926b0b8603cc2de8f9d069e2dbc6ab8523248e0dd41bc8625060a44fe65a847ea1f3094453a4f5780321c547ab4cf98dca491c123823f1c6e148467c8351012d33e63dd8cf89eaf43e47ab51259016006287cc0190bde333287ad1d913f93d5e00c8f57101643ae52290d316852f6e00d8bdaa013402451850e3901627f27abcf570032438c4058a30a1c73d5c00c880b201300cc5064f579eae47627e7ca2b102228427abc34b1df643446a889e09cf708440244d039cf626ca61ed1cd13d90c1e1d189d2803330f438c8019060e340c7ab4ecb8c3a3b2c3124f57937a28ec51a9077069649c2739c749201133ee0878b3987520e3a183c0db1012006461e91ab01b60c1c6e18a690c3e187428d8b390f5a341c0c3817f11b201e411e8e349673036c183861d0a36187c5348dc3003230f459c8f3702fe405c6834307803230f48d580db19f63d5c4fc8a410f561eb4683845b137a0c1c3138ee322fe468a183cf9d1c6a08741838301048e274c55d83a1075e11fc0fd89a499f730f48d5801901b605c48588f5719f63f3c80b8d071a52116c5d286611dc606f40db81b109c211fc0f68e7302aa056427e501788b2))) (q (q (ReplayFast.packedGroup 6 0x1b748874d4b8f521d0a670c80b07e1238e3d88ce1012d176622f8daa87e32d1438783f10bb2238c1ac868b168a406c1ad92af1a95406e2ec83592036238c29183f10bb22d144068b1107ea461c39d87810d16026c33184d10e060d4c7f28f2902661fd450d89eb1e8a26a2471cb450e1e17645a2908d013a238a2eccb4507e21c3c83292fb0d3a13742ec91b68c37186c28b9104a253277486585d0a0cb15ec2bf86fe865f0cac19787009d272734722ca1113c225ac4cf4ddb9436275c4f5896b135130a650692e7143530867228a30955b062c6148a928db314843d38aac87e30d6436c8c2106b60fc404c4c299d2630a2610c6d9168a113c5528be58e1e2d12552d2fb011e2a943804bc18f0a212a3ffc04900961c0a36ccb45101a0d6c36c87ff178230841ac8b4524922e2452fc4db14bd2f0604f83f50e1231fc5e0877d0dbe1b74108854f05ba2f925e0c7a706b2376c26d8d148fff0d643ff8b4506b6492438788e389a24c5a3ffc6d9168a20343ff91290e1e41923ffc70920ca3cdc0c18d6d0e6e189236ccb4515261ffc98c86d92492187404f8579248615d45e0871111c51ffe5498b450c3a187c0c4915b22be4944406919d092e4c5c64487090ffe1ddc7f9515b95262d146e183590092012c68a809722b61c0a67fc01f003a4912610ccff184244a236cc09f013a1b6430e53199526370c1ac8098a0cb0d6c5a78f71003e00740259064a62f1c0c37f83330f7132263888c88a0cb41942b2531589a24b3a989c785140d4c465cb84fe984319448018a850ca629ac1688c20a60f1f6427582b4a5f71c0c4c586fea55f1344256893aa48715e42ba86fe9d033a044d3520b8d721caa8c4c2d11e6e1d0286dccf90dba151c03c50cba55e2772730ce6114253a064d08efb133d33e637183090db92ff64f58cf913c52d3e5a78b6f86b6490a5a7c09b013a46225a2c80b00d32d1474080690d161a1c5fe85ef25f6203418c910f0eee482c57e87d902ca432c5a7835700aa0d545b784cf09fa2e5c1a4854b21b54bee5a28e8100d2198c97d4bfd968a3a040348663101a4bec9058afd220e0d3c5fe52fb96ea0f0c1e783d9241a453a5fec35117f934364e78d0d13ad2ff65b7852317fa44a48ee90eb80ea01cc3bf4e81968a43ac3458e81101a4c1c1a992fb0632443c865cbb1146e26fc4f4825b21954bee2f78359106a0d6c97d50eb968a17bc4068e8106a643ac2ee85e1106a134c26780c906b22dba987c9091292260453d530d920225044bc8a7a8efb154c3be52458096011c2f34e81968a2034983930d06b61a2c2f7835306b2491497d91e50a464a4c41a91f7069a126c18c874517623a02986c5ef26171774267835906b6356a984cb1714614c1e5758b44a60b27544f489a726070e945f05301813a026c0c4809518a20b742a29104a5ff09bc15a52fd895a379297dcd6b025a2c12875c5dd0bc243ac26992faa1ff0a1453b4c758a0614042a48348969f17bc09283c9169e31d41a5812507920d5c87f43c78bde0f1c66552fb816230963128c250c3d4bc64f0874713c949c63298a85160e3362875c5dd0bc2125c058862498434bc48dd4b4590162d1440688030fa206d44068a192542203450c835906b6009c61092fa968b43ac5a24b4786322d1c5e250cd946246341dc4c2b979a269a5a2c80b168a203418c83970c7a49c44eb90cd18564b9a938c63d0b1e33ac66acf69145130ae66a8ba518552d165a290eb8fa20d340da502b8a42188a69fd1e314ae4afa5a2c80b168a1f440da902b1a7e04cc5038a0d050e0d4c902502b947220445194d3f901a2d1493a927114892d164058b450fa206d41a98d3f1472278c8678f45106a268269fc7d1036a0d6487592fd0fa206d41ad8bb10e8a4bec69f8099012e24ac81552fda1d61c5c5b0483587b620d2875c80d21d54bee2918c231a9a1cea97cd1ad23d241528d6cb8d23e2007218cc31914092a863bf918715412ff62918bfd248e47dc8d68b88a5ef01d4039877ca5eb43bc4c842678ed2099c979c6e502ca1b7a978c61907fd4bbe5c68e4723e2028a976c43309951f4e00f87d284ff09fc3a152eb8fea291296ccb7f161a042496c52e9898a499296dc8231716013c1138292a5b318ec6dc52b78c7e47b60fa86a898571c6c02985fb185647b2946c4830da54a268f88bdb171b0d6c5c651f186b247a604d868f2312406a5c1c5fb0e362e0a8c4c52318a12e363d682d7171a45762918742a2a71ac43788e33098a1292894c3f5230d398695b8a1099f346244f44a558226454a18cd1e9141906d618c81b5148648445a18a34836b0c640da89d3142e29541a589e694ab27e452a8809146a33e45208a091cc2198c804c01916c318f45b08f469cc325344c2890d0d7a1aec2c785d31a5304445398d9699f32e8c5044a55901228b4504803314810c660da83190f9a203452a8d29140a284c1fd8a3710163da47a38bb11452126c3a28cf9225134a640680690cc6202c91481b5063229541a5880b00d2353440686990d7239846948803142a1f7c3a2873d016634fa694c0691a9a1a641e78715069e457451f8ee31a5220ec664869d206207ac0ef847e9cc31ac48f8900894ab27244058a54863301a43318319139e202c51c834b21650c6618c83cf101a202c73089ef13da4ba44fe834b2511) (ReplayFast.packedGroup 6 0x193488786270fbe0334164864d11461ebc3c085d9221e192c51e8b2d08c2062431291050a0e0ae439642d3859203342fb85c305a60b2432685f711820b243268d1a918328dc51e8783221e23042c187c29183319c8879343146e23048cc42d38bee192c7ce88a30f5e0d2416984610312189461284971a8a441420f81fb02be0be423f42ff93aa3e544f442d38bb22abc00e92e709f90b26066861f030618745498fad2262228a066c80b019a12e41698a3b05920bfc6aa8f9d069633e44f387190e1626f48778a349aab12e44058a3b0b8a20248e98a4126c2141c3a48d5f14690bfe16982c9101644ca164c34d10160b4c636845f23520b22169c0cd09721a2416986271f3a193417f8247069633e437287190e161d143ef8ffb14790bfe1698f9d05c618543268627019a1a3c346866305fe355485b801b061e3be44888951236a269a85bc68f0d1a1a2485b9319003a2cb44688e2b113542de25c8cf90e321c2c85b4d5585fe0b4c32686150c96189c06684b90d1217dc82485c301da35546fe8719216f3be451e8a3723323fec25f83551ba6025a6aac68f0d1a4c6400e917485ff0b4c30b864b1f3a033425c8451220a0bec17f86e485a7033425c86890cc63adc2e285f705a623344048d5523a6141c9b0834b21b61c646bd935f142a28cc4d189e5216e26ea9afcd7b1ff64d7c3a4889b1abe284c4fa8fed13c61f3454683e30e5d3fee50c8a3713d23fec4df4d55869a0b4e06684b90b8a1a3440480c705a50d061d9883c85a712e42e28eb70bee291c3118fad1aaa01cc97b852716821b94012871904910b2606684b90b8a3adc2fb8a470c464d8c344880926c235a4405845f06b612e41a0832505a60b242e28eb70bee3eb47d3809703660d4c23f8cbb0e320f7a9b1c68f0d1a4c6400d8d550a4d4d863859338a6bf268497a899486830d6c1a05251802a320462651b58d4e1aa40fa916b83e63b32899c80920ed03363fe80cca1ff0bac55880389f83443c39491b526690d062de85c50bee291c92840cd8d1e1a3406686270c9a2f6c1a083511f81430624d91329f830334326910f0c4e3f0424d87df217d3f06066864d061e0d048878f9d05c61854313866324d63f043ef93531b8228f48608911134e42fc3c18a750d523ee43e281f521fd3f062dd916a8683033432686270d1e1a341a08bdb97b6301c5964341819a193434483410c4e198c88785a31aba3f0430d4d5da21e1f7c6ae461b8fbe43121a0c45f23510336347868d0d12198c2d1861b019a4c6400d801d20aa38b45ed88d1112600ec3a386b30d9e126c2198fb9094a225444f85c523a6141c39787291abe0b043c38bbf09961742066c0cd06a203341a0880189564d621a0c8090eee202c34480cd256a186c34785bd0b8a23348e981ff172e20046b4871d06824d661a780968683145c03c837906f60dd41a0914d08fd200668f834f06f20dec193832b0092238c1868517100135a624b8d689d73227c5df84cb1d713f063898fc0a0eb28f43598a2e9f7314ec29a86a69abb319c3e78a3d14323ee42cd85891ab93e6e9ac8a368b77134424c40cd8b763e6c06690a09f37031c2e24d5da23e00c43e784871b82129444a882d1a923be486e8643105e102420689c49a9343044a88a2f20ea27522ddc61b0d1e352424d84ab0b76428404b85c11aba3e6c2718c8121d21fbc995cc67223d35263468d550692186c344880b0b7a17142fb91d31a92149c24b802526561c7418e835c8e3b1c7402a84fea65725dc1ae4d5580ea12d47d6461b8d1e1a3430d9319003600745ed88d10e8e30c46aa834d0d1e1a3400e801b2632234435988ad1dea1ed448393291659186e1a6861a9f7328dc5178783265d186e30d8fb906b6107c1ac80970956319c404910f08be198c2e28fad019e06cc0c18623220a141c15c832508fe37041d0872f146628ac51e903d13a220f41b682f3120d3ee625a807700ea0d6c7dc461b88be186c1ac932a8c3712ac268870709320cac30d535d8e260aba46bc78314ea1f1417688d6a6b747c46835359939e27d48f38a28a6af091c71a535588b63312073c10f075a3b8407351cf9eea30543a286270e76370c30f851b239d4d4e3ef8a36a6a319c4632534f98ca365a9a6c7ad202d4b8635d92e0a3fb0ae48fe534b84be2efa225c24708954d265198bc314514d1e11e86dea6672c9c5379332a68b03e41c05343945e27547b089bea683061c612533f8d12228a99ec7a519ae3e746f593372677116c0485339a486317c36e92f721b51b5e36b8164a66f11646d55335947a212c51753339ac220128d7ca2d148226f44fc89e7235e274a998c5470fdd4cbe3a387c2a65b1a34347809094bf297c00f532b86b6025a994c35911654c9e20e834308fd46a67ce864b0c2e46a2992c4b306b24c928cec3590dba33e479f919d264b0d6c3ff4c4783f6311a991c2711b914c867658527184a01d45e9531f818e0d7298ec4970dfd4c6e1d28ffe9e673ccc63a53198d1a1a3c00f5051977e41428f4d1e9171a3bd465fc68d0f5632fa973c01b003e01128f4c09d23d14b063b686de9fc7008c012835c85970b2c1a08336949b03b42e143d58bf23f8c07c83d5258217e41ea8a4d02ca1f6259cc10f04b62ce2928cfa707fd457e3d48fc0a2b7490c24b92faa11b148c5f7501b8e8a)) (q (ReplayFast.packedGroup 6 0x27cc073840f1f512b264888989145e27ec50c89a713aa27a40738e3307662b225e7cf9b0de21ac4593c9f31a4228ba58fcaa70c4e19340ff8c4d006e033413e8bcf17b5205e5308d2113de265c4ec85e5102d298650c89a713aa27a41d98816806f202c06681ff154e4cf46268f9d05c619343138cbf235a47c47db91e91a0e2cb4051801f0fa641541d98893007622b40878caf151a0e3c770803704b6228c0738ecd0f0221ec58f415f83fe2a9c62680cd267a19343258f9d101617dc2e18a61003237f413e834902be2db4593427d813a14845f7415f8032033c1a48fe109f6052c029815f097e138401285231aae09f4497839f0f0246bc7cd86f1167a2e9c636c9f3145e101c8fa4a61819a32fc8d691f114c131369a680cc964f00642fb85c309f61414076814b211a17842704aa783fe03346e18aa724e60d348be8b26954f07fc1694aa193e60d064cf89e114220afe0738d9683ff0334346868f03fe0afc7ce864b0c2a0d246268aa724d60d0498c8071003a006c025837d15410d061a080cc989b3e7432790b11e6e38d43d69260954f202415f81ff019a0d04466c68f0d1a2cb47168ef521ae3dd21a0c7ad12950afe0ff8689019a0afc1a092b5119a49cc2e291d30a46146c5cb8d6900f24d5c550c68f0d1a202c38e935900e2007497392aa907324a44c989c513aa27244e18d97151a0dd621d80e6868307fc404868f0d1a202c2de85f706ea31b45968ef51f6e38ac1a043798e3240621bac0cd0f5a07fc2e291d30a46033c2de85f710162024347868d0d12198c1ba80c71f5a3e9c04b820105aa475c1aa8219042a1d14371871906f20654187923515f2370422c8337067220e44948993138a27544e489c31b2e2efc5e64839907a0db417987cb154231345538041107224e2626c9e91eea2762553caa71eea27bc7668f7d038e2a32553c9fb14323b3421d8a8c9543269c7ba899694df28dc4e78f7513e90dd606687ad03fe17148e9852310121a3c34680c706e912368f98c9513250dd62de85f70b8a291c7d68375012d0afe06687a5265a07fc15f437993a627e452089e7263626921bac0731542475a15fc0cd0f4a16f42e291d3018e148c04b82191a3d07fe404868f0d1a1a2433180cd10162e348d68c6d263201c4596801b20aa012c456889306fa07fc313864f1f3a18548c48c07251107fe0668b8d014646b43e982bf23d24ad40ff83ad1f6d0afe0668b8d01461f4c1d381ff8b7a17142fb80cf1f6e2f346be8f7d0b36123468884c703e629720c6c781154d03360c684b9019a07fc15f8379096a0dd424d910d18ce443c30e850722550de625c84b506ea1ddc0b284ab06f2193c5378d4906a2451a5dac29904f529be3128a6f030e45f2537cc4d0c490de630e924318bd0dd6326861f0c3a448c928418d857e07fc0668809031a0dd400c933319f23e721bad3610e160d3c2dd83510ffd06361ba83790c96189c40481ff057e2334066818d0f0229bc8d58cf717dd0636402845908b60d3c5da818d06a202621bcc1ff019a4cca1bac80903fe0afc46680cd266e0dd4313864b06f21e043d78bb5196233de2838d08996318940c385bb069e460a1bcd337119a201422d8a5f069e0d448c143759012443c0ff82bf24d6033430f8d610b8a32d4402878106ea0de430dc47f06721f1215fc2bf0972126c404910d03fe202415f84b909364cac066861d057e317c2ba8809226212e43bb81650dfd0afe06682bf05a63e740ff82e1003233e21aec243055d0b863858cf8857f07fc4058cb10c9a41dc658864d0c4e07fc06685a30bfe0afc00c82e1172e186455884fb0bd20d7430d87810c8d2ac62ba849718490b8615f8cb10c9a189c0ff80cd0c4a3b2c67b80c506ae0b8230dcc671aba447c7e0928315620baa170c5a30c3647ac1704cf783fe03347658625057e32c4326862717de29bc0ec86470c360d74460907286bb168c2fb82e19df2346a15fc0cd057e18945cb8cb10c9a4cdc0ff87770c963e743138d4905c20d7401191250a4e20142ba861b08da11a47f3871319ee0c326a4c0250a4e36fc2ba90e886bb033415f86250a0e07fc658864d0c4e0d7432387811a13443c3ef9334857f32c432680cd266e07fc88787771f3a189c6848021030e006c17087af100a11b423482bf061934266588619019a07fc32687771f3a189c5f785bb230a0d7410a82190c361c4c1a390050e06263c27590728c37443c30d4cb1819a0b4a460c3d71a110b4e9668ca6859308fc37241ff869a033440582c909722304313864d06a607fc51d8b85148107fe16484b903fe170c06780cd118232c41698745234e35c41d38d9a94c3007c8ba42d3819a0b2425c88c1183e32c20ffc0cd05920b4c25c88c11f3a193c40585f706b607fc25c835914c107fe4518a6f0f6e2dac0ff8cf90e320f7c9934cb185a619347ce84b9147a28dc35c8783196226fc5ef8d4586a627a2658c71919f10b4e25c870b23390b26066880b059228ec516880914820b4c8638a349183187c54981831f590b4e4058a410bb2228c3d78d07031232c430f42c98592193431390c106a60b4c46082c90c9a443c31385a30fbe346e8878a3d122226244a88a2f13aa269c51b89e90f0647cc81c87c3174209842c385892332120c2528895113e352463284c90b3603447c348c18592) (ReplayFast.packedGroup 6 0x1ab4751890a92d72c3c4fd921513b2477c4d787e10d4e044c6388bd71d9909e627980371012116434487ad171a198c47a896d126a27fc50589ed18aa298c6cb896b04f225dc25f85d10bae2efc082834b063a0e7c4e389b10742087c55d496b806e2e344f6868913fe24d44b688f50f5a0c3c347868d0cc6276c4a584bf06fa0cac39e87430e8a148c7ba856506a2271a4a5c5d71afa044c4878ecd1d8923362c780b51da6025c2d8849b127520063b48edf2561130e35884c289e700dc3448801142a20242794801900200dc1878663119a2024471894914662f1c5e28e3b1cd21aa409c84c7038a421a471cba30d723fac51b41dd961e163c7f58a370d720d4c51b81dd13d1233601b85ff11ea25b450390f3140a1e0c58c84c7098a2024505874918aa2e1444d872924461904177882a91031e0c501874718622e843e28a7522a60bb41428880900300dc3448809100221162798a1490730f2c1a2827126b92006400868f0d1a1a2433180371cd212fc97d858f10121c2c88788170fbe2f1c7d790de902f41d481648019012200401b8a0713da282c3a4803712da23d4347868d0cc631545318b851eea19044e3882f056220b450192971741200640088090f62198c73484bf1aee205c3318e69097e44ec385910f069a2ec4862480187c200dc404866311ea25b45038133141626c462a8b85113619041ac880114061c2c40bc35b11c520066188e6b1f4116d60e2813912150fee1fd934889e7200c5c28a1886eb16542c98e7f1032228426485870d4e0bc431d882e8683163c2e9811102262f346fd8e6914b230b44228ac701c6132c21985b083bb2b340ee8a74857f13140898111258a10d43ae82230da10ac638592fb09a2425a0ffc89f0ba6175c5df84cb05821e1c2b0872c830f2a1430b8a9c82bf014c7d140fd95621892066c9611c1e257201bc0fd06a200dc07e815f100203342558809057e0ac425c849b22fa4aa20afc0fd06a21a3c34680fd006e12ac25c849b019a057c093917b006e12ac9ac80fc824f0d3c7c840fd83fe03f406681871a6617a42f08127269a006a0c3c0fd06ae0dd4405803703fe0ac424d84b91012033407e83411836006425a84f30f021eac00d81c1030e2dc430f82e30c4e16d4799883900a6205c0208cb090732c9c7cd44f386ea202401b84b903fe03f406684f3107233f43138b1e9073202c01b849b097207fc15880cd01fa0d0460d81870c3e189c4b544f3819a0d042fb80ed100a116c235846f0036059c2908eca86eb07fc6264341971a2932158c0cd267a335c3d28a691ab2023c55284e50e0d07fe07e8357006e126c25c80cd0d1a03f4347801b171a20244058689068207fc60d8f9b119a198c6e087ad004211641ba903d05621d147ce86151b110dd64808941139a267c5178a1113c239141ba8d968563126c25c8f9b207a1ac494282b123e61d644ea42b1893640f435886d3043a2b7c6e088390456252c1a282b104a21d6453042b1896a12ac165833705624754279494b8eb226fa466c9fb18c627ca0ffc68d0d1e006c3d6894b018e07fc2e04341819a1a3407e868f00361eb44a58fda83ff138c27886fe81fb03340ff80fd057f32fc13e40fd901600dc25c81ff068212d4255849b019a202446691f1012a0d545b8807318362a8407e82bf0bd217749aa85c1097e1e043138bce9543033401b84ab119a02541aa880923e207fc1a0880b0bee2db459042bf896a2dc41718019038212e424d8f9b154e1e04550825100822b2464a82bf0c4e2f6c279c4f30b810afe0208d7b1812300457c825b1366257415f899097b708d45ed4aa1a0722984480897912822a825edc34705612dc65fb84269643006425c84b5093617dc5908f3300f2014c8d78f9b154e1e045b880cf17ba189c593cb270d621b4c8a28d2123812dc65b88c6d13992dc66c786b1246e1b4c1b59145080e4702553ce3d0e8a40f44e689f3239e28ba466c809006e12e40ff83410956126c066923d269a00721a0c4ab019a4cf466b87a514d2356455284e50ac907fe0668037093612e4255815f101207fc347868d119a1eb404b91d70e8a3e6c81e89cd13e63dd451741ff8d1e1a345c692890146318c596415f8d1e1a343d28565265a34542728b70806f00dc1a8803703fe03340af85e925264a620afc03724d603340ff8aa7267a19347ce862710160d3400c827d19f2057c5ed81c119561e0468d84bf06960d045168b3d1469346e49d917c868333dc68d86f70de201043ef86b117aa24044bc83409a3728a43ac935299ef28bc59e8a3699573e7494f917c82bf026c8469358806f07fc5538c4d019a4cf47ce8037149a006467c815f1a6617a465585e082bf346c40580cd03fe2a9c99e803702be19346268a4d1f3a0b8c31387810f562f3c00d804303820d5c67b4d1b83fe2a9c01b815f0c9a31343138647163d25ae323912712d52c7e0668a4d1016201421b896b1e6a274a4b5cb1f1a4227144f7899712d6276258fca19134e27544f483b31519293665f91f10035057e2fb8a4c806f03340ff8aa7267a3e740af90730bd200dc00c8cf9154e03340ff815f20e617a401b827d10164cf4626864d1f3a0b8c3138bdb03822c7c3c08bcf008612fc49d809506aa33de65891a3148132c67cd8c9595921f8c6908e2511e227144f7899713b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x401a56fd0750f9d2a9e4f4858f147a254448889890bfe27541d38e59006a2a9c4fd87cf0d661afc3608ab10c762b2408880d90182382495d4ac994e620645c58857057a100c1f5c17b07d52ac672c8e5525862f22553c0370386032422888a306b61ebc59681890c3e0fd41ac9300831b202401b8a0b140e070c0648aa7069a063404e87af100a11ac2348ab1200e280a558c6b3180e428c313821d0702440c30f418d806e282c50381c301924b9422d8805031a280c5c286270e164ce45884aa78e92271c7ba89ed126a25b447a8451026620144d887810f5e1d2497281c11b092a767f588d713d122064ed87991101112e3138a850fd2112c5e44a5585f60b721aec4c706b9235e3c18e250b1e1ae456692e914ea2c3c01a82611536296471d88650d1e1d1c61892d511ad262e0c18b06927f098481c487da02609cc415906f155d20ae1398dc88d131d342ecc33d0f89117e6328a7302223e0a1aec66d1cd10bfe021803f1e7a24e2117c26d18fd032601b80c910fa2d12064c1c3006e032450488091482116440287ad03bb3fac51d412d804608ba064c1c3269a070c04f812d006e0774404884501364cdc80b80190f022dac4c58329019241e41ab8bef0a0e317c1ae82ff18ce0d2c7e0435d86aa025a17fc037174a1a2427f8055077e0d7465d40c9806e04b440481c3266e055c0ee8845202e027c3c085ff05fe0fec712845f016a032456e84bf23321bdc3788b031b2e010435d8b9c88bf00dc40481c3013e04b40ee88450136405c5f7845f184a34646df445f838608ba17fc8f512da28145058a070e92365c3ef8d5f0f862fec453864109161564287415793da27ec7f589f6825b0d4c40481c308be00dc0ee8b8d105621146628329013e026c4c5878106b6176452a8e25025a2f1c51e834d13ca462c65c8a3d006e2f1c4a489090386395454e86bb204a1f7c208893e825b00dc662878114aa0d6c7f58bfb21e212fc1a68add0bba04b40ab83d702a60ab423f821d08020bfa54ec6f1097e3baa52ad0f313b604cc5ef89b09057070c40480370bb22e348dc422f899e3baa0eec5ff006e070c404887d03ba20ac117801912d629543d6846316c2163c36285c9061e2624488895113d200d44a5866d14b240b433686bb0d7a0b340888f3d0dd61a3a52ac0370386202443e81dd0bfe20ac18790170f02238c2e48feb244a27dc5ab85b510c2298c54e48e391c628f24b5cb61146d20ae50589ed140a24d44b688f5061e20ac3d6846313b6365c158866d26a108be117858f10fa070c0ee803710120c3c5878dfb14aa1eb42318aa10c7a00cc4f9897913c23f2c4b580350cda3192550c5c91a7228bc358902c94ab163c63387ce845f00dc43e88091416070c2ff934d1055077601b880910fa2e3452a822f0d8a0c3c0ee8bc7147a1f7c3f185b50ebe1d846388a9d8ce219b498741dd87f6163c35c8acd0f062fec974858f1bf62c3c712868f03ba174a1fdca371fd628ca117c30f07f608bc51e8033145508be587878314ea3fac1178a2e87f70fec51b4a5590122e3443e80370bfe29364158a0a806b19c401a482b940e28144b688f50e921e0c5c291591abe1f143e192e90c82190c1778559105521f60e19336845f389461887470ea2080c3e2828505da0cfc53b887d1cb22194117468f8ce2208452c889d25722f2434f82f11c391a365cb90808d13125c5f741c38d1e1a340e1801d2632006c3449055006e4b943318a4d10122cb494e8a551f7e1f4c716834b1d563bd252ac0a3006e4b9400e801b115a224c01d82bf8b1e16b42198fb9178a38ec7348bcd1da61aa408984c7033e242c15f92671b710afe08884c7098a044c52e858f0d62369415f878f207129360e180370d1a1a3c00e93190036012c038837d10122cb494e88cd8036007491741c39016070a279c03f10a109e6388915e838713cc5c68689006e20240e182790acb28641a58eec84f3159418786630b6a198c27980370d12202413c8b8d036a15940e1858f061e262451b891112a227ec7348e3b097e04141aa834b063a23344ea89bf1c361f3c2c792d71cd213142638e3b0d621af496c91c90c76243a0e1c4f3171a1a2401b88090f5a0c3c3318a4d13de200c50c89dd127223e462a87df14c61a9c35487451d9a1cf421d81c305720fb2526c56504f22024331896b861e252c2dac63d0b1e31545e28e691c7637ec35386a90ab616d24a5c989146e24444f4858f0f9e1af47348a551c7515962798b8d0d1200dc13c8809061e198c2ff88f512da24d44ff8a05141627b415889db18aa365c4298565098e31944a585d3177e25ac4bbc34b138d25ae1008037171a27b45058f75182a1d14313896f06ae247a4a5c1cb03a20d2c5ac89c68acb24d447a85d10bae1f345df81050dea0c7412a89b0856331545318d971296131c63281130876174c9a5839284f313cc4048279148200dc504863d171a1a2401b8a09142e163c347868d1ed2468c1588a2c84f300dc27988090d122e34347868d04f215944f788031432301c50882b121ed159613c84f30f5a198c2b28ec912ed159613c858f09e600dc40487ad171a0c3c347868d0cc62c3c7348e3b1bf612fc1be91b104a20cac39e87430e8a148c2b2896b176238ec2c789e9137e2f340898a4d06a22752526c58f1bf64b5c70d8ecd1c7e) (q (ReplayFast.packedGroup 6 0x4140f0861f0c4e19840ca81bd0376407c2af8d211c4a24444f48a2f260a27541d38ee11caa130a17ecd390de233dc37b82fd0f9a1ac435d86bd008224044bc90df133e0fbc8c885ae87eb0fd48c390588727048c78442fd93e62cf44fa425d838603240488171036a116c66b41718122070c06481b504ba33143db809104ee02440e18037019206d412e8809174a33140b882fd07263b3c57a913103c24c8430f80250e160fd43be870309fe2ed4373439389ae024217ec1710386024406481b504ba2024662878109ae3b3c57a850703c2187c3138d0884ff27cc4fd9215180d09760f381e301fa2b720dac01b19fd05c604880c903862ab40b88cc51012035e3db8091038603245568171198a00dc06b8189184a187c01283f5260105c6230911d003e491206bcbd1155e2b72048c03701ae05c404881b50f4a09742908deb0e860b6426a870684bb035c0b881c3006e02440da80c91089024606b80911c8e115c04880d7038603240b88e47086e00dc404825d003211b413f89ff100628644f78a1313ba455c7558c071366272443e8a1084ff070c06b8171101202443d580c91c8e11b4235825d003210dc290803704fe0e4c6f582fd0e861d1405982d91c220abc1a78d8f14de1b8c24d8f471ce90e4e06b81711012024412e87ab1c8e11ac236827f0a420e4c31e8a6d0fbd0e4e01b8a03180e189c534427f8386006406487ab1c8e10dc2908a3713d2455c4df8deb0e8602cc16c82ae84bb070c06b8171012214843d58cd71bd61d0c708802104f9024601b880902e2035c06481c304ba0e4c0488457100a1e042b284f9003225ac5b0827e88bf0f0409081fb055236ba13fc58f165a09fc1a5845e84ff1af413f86f088bf117c4ea92e912a224443628bc91caa21846dc44f9941627b49728977182a117e3138dc323090e4e06b825d006e20240b880c90386211400c82b1072623e44b88939100628644f78a1313ba3aac4e487e30fbe365c3a286dd1e5e1b7c24d89b3124e08742d6825b07c61f341078e04872700dc06b8171101209741c981c301922114158884520110fbe53186451f950e4e0e180c9108a00dc1588b2d09f2070c00c896b06ba27a448889890d8a20143c092e90726455c85a89bf074e2754797897b22fd0e4e974835d13d227ec4a88911131210e4347894a856323d44b6893513fe282c4f689db25ca28140e08d9705621e3491942b199724ba45df845f14e6098421c811107250976404817101ae00dc06481c30562024422b88050f020fbc69c85cd05fe4ba4587858f0abe0d74471863d1e8e2d5c78987e30fbe102486b853d14f201945c581c114b2227425386b12072097495948e3965a33dc13fc4bf04fe46122e6c8f512da24d450589ed25ca280c5ab81c1207238cc5318759162e2e4c7ba8e3f23c10ac601b880905620fbe4018a19180e2842158c8e3006e202406481711a720ac417f8b0f06ba157c2e683ef0c7a3d1c3f18b5703823c4c3ef84090a7a29e452c8c0713c21b0c93390ab04c24ba469483928b9b00dc4048aa08b971e3c49f455f93f600cc4f942b1819200dc47a896d126a27fc50589ed13b64b945028a0303821ac43e78b570abe1bd42e685cb072610e4158455f8b361664130825f14ba2efc21a866d1e62216c37881f70abe1ab2471c0d70192070c422ccd70f4a4cea232c21704f5024666b87a508ca024213fcdc31276189c61b417181ae03240e180371012117413f92f90f561484533862507ea060c0b8807888bb0e0c22e8e47169e1f4a3a6c7ab114509fe228827e8db305c4330427f9012070c1ad80d7169e00dc064827f25de391c40292e5165a3efc00f801d0f02224c01d929d25d232e436c86c5156236d236cc03725ca2cb4019928884ff335c3d284610122148436c8deb04fd0636404818c81af202406b818d948228ec01b8e7281af00dc40480d7031a21143a680370bfe29344718feb178e0d2c77c48e38bfe00dc4718a4c8e9b0d4c0c6c0371012211406b81c3031a006440480370bfe1d32466c98f04220a0243ecae5069e0a023a6ca4d1e722d8443e418d901200dc42280371012035c2ff818d0e9a0d3431e858f16062f141fd918b204a10443ef82ff1e2603643af87cf1e3a20ba43ec63d0b1e443c85e8bc51fd64d243f3835d13ca28ac0d2803511aa2c5c25182f3261d1d364a88a3d153a28da0c6ca4d13fd035e0c680d70c7a4a840c680d70e9a1c2c5b0474d8c7a4422396c9dd074e272215ec01f1199035e0c681c3101203242ff8a1901ae191c3d78b2d03820d4c4fd82bd0696275215ec58f147a2544488898915be1b1415e83b30762269c43e89be857b163c5d186bf0d822ac472c863b159203642d8836b080622da06bc18d101228642c781c3147a03244f48aa7069a27ec56f80d70c4e18ec31f8b1f0f021ebc59684f9057a0eac4df8c3918650af60e0858f12a224444c48ba30d7e1b0459082bd0e9a1cb42838b10963f20240e1818d1432163c56f80c9163d035e01b88090386063450c858f154e0d344f489fb15be28f40648b1f0f021ebc59684f90382035c1d589bf0e1a30cc79792f70aa2198461c40d78b1e25444888989174616bc35f86c11792126c61989bf0d1221845908c710332035c0cf83e9059a31e48554b21905e2e2c40c845f02223b8258fc80508b6) (ReplayFast.packedGroup 6 0x9f46b189ea84fb09f41ba842d0cc600dc4aa8a3f141a0d0434780db14721ae45ef86f311ae27041288a1b15ca1a2c343834520c10d0601b8a3f131a0d7c3c091690f0e1e2451c870b0f36286c22583410fde0654583437586ea09f63318bab140e398c33180370e1609f434c8a1522ee2ad21bac663006e24544aa898d147e28348a089d709f21a3c51c86b90de632e4378879911ae0dd435386a90b0e0d9c2d48ff716f90dd631f837515891a3e01b86630e1609f434c8e79143645dc67a427d806e09f2322ce79006a286a2d4c3671216159607081a106d513e651f898d12aa1e048b487870f1228e43cd8e79143600d42e88821114a36a42654367838e07141c641278cc600dc0c3815506ce198c7318663024e13e46b141279a2612cc1a8812689f32eac4e883a709f10d9e0aa86630aca00dc51c9169147e1ae44f5864d0de21bcc1b39141075a4ad44d44367806e27ac51f8a390d7245a45ef85a90bd20d9a2d4c037147227ac65c898d12aa245450d836709724ba426385f71ed62a6c4d48d3f019e41440a14565806e05542b289d7228213e22b2c0371a2612cc82044f98e1612e43718a951ed505560aa84c3947600dc521845d8cc62eaa0aac663006e05540c3ca45175628f20aac1550cc600dc22e81871461117622e86631cc6319c01b8a3912aa27ac51f8a0d22d22f7c3a386f111ae30c4997858711aa44843e284a105da0cfc64584c888bb47fc2d18663006e28e44f58a3f14621174231d169146226344aa891514362c6426384c5224240e465c9153153622545df85d282ab118c33184f902aa061e5d58a2a82ab13e401b866302aa2eac1a681dc82ab13e401b84c30d0e1a2c3318bab140e27940ee8171084211340c387ef13a20e9c187844d13022524484874525c616a42b289a31cde0554082849b071e44b42e6c251159515965f080df022a08b495b8e5a82ab135c1d385f11cde13ec27e810502a21c4c0aa838f137611fc1288f61065245ca27cc03709861a1c345866312aa263451f8a31141a418461886b3043a44843a8849b0942135c27c89d7085a20e44e085cd0fde19441a4856518ba26a495b895e8b9b28c451f8c310452088410e8a0d131a255448a92e30aca26a495b8b8b1c0a3eba2b2c4d70be239bc1e684fd02960e0227cc751061e1d1c4c689150f6a39ac4e08713068a44ec4c7878113521f1495b8a768987198c6e084c3243e2eac50389e5145628547ab8fd70b1e2f34088811309f20d344e844f98b1e3eac4848e5909f21d7453c930f10ba3a9a27cc949121216a452c930f1d1208b436844c3947e28c473c8fae88c7198c37484630dd211ac90f84c306b63ef2261c5ed258e12ac8db446b9ac6193490f8bab165628ac50a87450b5231f45d58a15130225244848fd714b211ac963849b0d9e1f3474481110ba511ae4c08fd7129230b45638a150bee478c4d18599099635f2231c663006e28fc51881ff08bb19345d0849b1ba907fe01b89eb1742126c9638f6b03fe45041d680f9135107fe50d8ba108663ee43a389eb12aa24542d1845d13ae12941a680f9112a27f44d4810f03fd11765d084331f7230c43a389eb0b461ed4735822508ba1f1461388dc88bb10cc7dc89150b461e1c25285f7112a3ae495f427d8d0e135c98b423d8e1a4bea0eed21f147d075e12386de83871eb423141bd8e1a3cba0c6c997116227120b8c01f0036007446840d786763192064d01518ee1f0a036c75f00d902462c783a71fd239646d2835d006a29ea01bc80b0192070c01b809102e2282406b89f91012290431e818d03ae341c0de8ecf2126148c46c834f2341075e01b87ab04f906f60b880d713f200dc5048809148218f404884cf212e46820c6c1710319035e01b8171141203240e180d71012290422e81dc81af05c406481c301ae1d349ad40d7901202440e188a301ae02742bc857d0c4a062c77540d78386228c06480d682e306f40e1809102e2075c6628457047909f65858a6904fa060436c423d82e202440e1823d0bba2b7404e85f10b190bf6505825d980e280a11ec17109a602420dec35302e2027404881c3037a0d6c77541bd82e202442be933e82e3024406481c3036a05c40958add099e46120b8c1c3012205c406481b5101247c412e81bd0726116c66287810d8a006401b81c10b920bf411e90931d9e2bd428d85230e6604140f080470c3e08041a786270cc20654789846b008613e42618565182a2c0c4c989c31f960eb4702838f0dda1f3a2b2c9a7260a275410e80df0dce157e24d85b289f3010c78988f113b227ec2f2899722262714770840d16fa395c2b3837488d713e4235423d8122070c06481b502e2202401b91f104ba06f422d8cc50f020e4c17e86c5003212fc267909708d608f431384f989861bc437b87cd0d761af402085ad0b5e00c44308db901a639544c944c3946e30544e7423d899e3f1c30f8b11009607840bf851b0e66178403c84e3047a1b9a235d215132e27d442189c485fb070c01b88f512da282c4f689db140a26641d68d9719720bf48498ecf15ea148c0f080470c3e0d3c31391a485fb24d447a84bf099e425c37889c70d76101c76e8a72837b02440b880371012070c5c480c9036a47c412e845b07264a4c6628781174a070469c85cd05fa010c25f90931d9e2bd438e92450a36))) (q (q (ReplayFast.packedGroup 6 0x12fc4c782ad0e320ccc195874303ba40fc3cc839d1f5d006602983d7008e05a407580f90a820d3c7c8842d0bbe047c03c824125560d341a3834b131e1c4c140833306560cc400c830d100a014c14083330656027c77792e317ce362c067898f0e3207743cc839d0b61047e25484fd023b162c08dd2e30a961fba023c2b1023e0494091834f008e133c775814f0236047438d84e105621504272811f069e011c267880902460494029869b09df027c2b8828109fa4aac254807889cb139427782b10246047c0a78541024a0f5c029854918820d1419882ad255608dc03c804709521464918454988b22f44269854889df13940a7811d05621c643bb84ef2329152634885dc89df053c2a082b1024a046c08e871b09c2014c01284cf09de13f4254903100f20904955914d050115061eb80f50a5b07f467744ef89de12642a0856d0a511396158814f00a613948ca84cf09fa426c0a783d70a5a33bc0fe877c8a5b0f5c07a814902a513961588123024a047c08d814f07ae014c272814903fa14b45e8877d0952011c11b82688a5b027c8ca802509520a04955807889cb0ac408e84e50e360494091811f029e0f5c0298cef01ea054c25480c3046e09a45e8880f0d223baa158c34b056214b40fd883885630ac441c44e78d1e1d342738a190eb2261a273cf3d1e9212fc512888d1e8e32b435744e1806e036a158c11d0e32046c0a7810507ae014c04e81fb03d233bc06780f50db2139427384e1092e0ac42a4834d0c4e00641ce85ae8a9327fc09980190a910ac60f38153013602749078555108a0d3422f82b0908b20241a68a6b1b16319c0ee8799073a1f3a3ccc9ff1102281236cc1e702a6033c082834f018612a427e854b0a9a1504907927b08be1a3e4ff85499e92280222fc39d108a16ba1cec5910b1e283a08ec11b029e0f5c029811d013a048c09081fb254a14b41ce802515ad0e760a783d7023a07ec677811b0242014c09ac37b2535047608d814f07ae014c09a8cef0f320e745e884d3099a1b64010811d050211f415a439d829e1e6408d83d700a60d144c782b5046e09bc347811f099e176c92241358236053c1eb805301d603d40a4834f01860e7428084cd099e2f4409a834525fd0e7606184a9206201e41a3839c8237053c1eb80530e26236408d8bd109aa1e6428180eb0ae62ccc598813482371c4c1eb80532132053c08d81e703f6025467784d101ea140c280854902a740c41818078829f0f5c029845f0e2642640a7809d02a6235c818414f80a60f5c22f871311b2053c2f88bd109aa217481888dd11460e0246ec71316e620e242ec45f0e26014c42e887c91b309c41a282b491af046c04a84d12139054e0a7845f0e260f5c029909902a60e043db8bd10236079c04a847f09a2228e14a870290fb1354438c58b09fd217622f871307ae014c84c84a906a2011a3a6ca1d1e92284222fc74d07ae053c2fb85f102a6014c425885d10120e0401b887108fe0a941a2887d111a0bf445182ff17a2117c84f8d39180e00c44bc89e1143a2844468c665057d228e01b82fd153e413c2b8857b16f6427a43eca0b1432289427cc6290cca13e2438c45b08ae20e242ec74d006e17c42fb8105080210b44218a191e922892421c88d0fc51d3602983d7029e212c2f885f7020a1d341c08401085a210a425c34b0e324a92421c3191ea201aa3a6c14f0be2212c818834b06a204d40f38c47054a1d34421484b848a08742f885f7020a212c11b8351008e17c40a78053085a0d2c09a81e7188e0a943a6909c90971b9c18c806b1d0a4c2451c4845911a18a451248438be242bc12082450bf6053c0a985f707ae014c81880790f6e06fc313868d108613fc24d84bd004604d404e87bb101e42f43f4873a908717c41a4809d069620e61a88134873b1edc15a847f073a0a023dbc09f01360d1415a808f08fd1e661eb805319de140c28081fd0a921df6818908b00f11d361eb80530e9a047c26984cf0246011c5b28bd08e9b0f5c029874d056a263c108877c8d1f0a0404f809b0d1d1df61a8834b0502026c09a474d897e0f5c1a2847508fa0e04854901f0a5a08741a8834b069a350c0258497099a3b2c3dd8d8b1ade1c960ee8c31207d1b9e7308a1a8db3011c09a823704d60aca347c4e1004604d22d4c11b03f60aa22acc3b3183913e65e48f790d4e126c7ad44c381f61c92260c591144d11ae38d8ee288c709944368871059a02342cc866d09821742225c21b1a561cf42a38742872b086463f87010f521ccc588801c86eb165c4794341a2ca416213ec27d138228e435c916917bd09f61cc8a6513ea43b44d7415582aa00dc5228a3d0f0a28bc83a910f12a217fc425932f0ab242fc3958bab0fee00e418d839483ff052c2ef41878e8a439a0aac1270c9a1874283803702aa27ac4f28bc113c10556093864d0c3a05540c38a2b03fe19bc50a8dd518b2126c2a18c6717d2439a0ffca2b0c9a487c595874503fe375462c849b18ce1b3a0ffcb4308d5061e0aa81270c9a1874283878510962eac8688dd51a66317a0aac64d006e25544c68a3f14621d1c618912109364b1c7b580cf02aa40546ea85f7143626a433883ad021e3df40a186a3265e1f2c3c4828b20a5055601b8a312242126c51f864d0b46375423181fe824f130c3318037030e049c0aa8663006e) (ReplayFast.packedGroup 6 0x33c1b6821d08fa0ab242ecfbf006e36ec00e801f0036012c5e8837520aa3bac55e8663206e247a422cbd100e23e047df80371b76007c00e801b115a224c01d801923d623dc48f90550c5223420b8c01d003e006c025807106fa1c0c0b8870d0d66230a09ac80b003a006c00f9061108a028c3c58134908b1c3c3ff4135908a04d482a48458bde2112428c457073d211600f801b003a35aa305c6a70d5229642c4885510ea36dc288860a907301cc1688eee8f3316646d447978b86153c637474d941a18f452247258bb607a497d46d981ba16ba34ec4d717c63cb42b993168d33404c26e870d06ae0d543ff469787561a3e1a589ea8b9f033c07c85af141916a628587970e51155625985c51f861b922a4c975006e26322a0c00f017240ec75a85630a21149e33786650a2b27ac01b89de8a27278c6bf89ea89df01cc32f44e9948a19a451244e59af22912266d13513d10e7673c803707130e241ce89fe88df34c45074389873a32821b8c66913bd0cc63ad9034854b09cc565428186b64ca2134c21d06e109764068a44849f18bc8f642418f861bc42c3823d890613220f3cab90f8a2e4c176828523c106464468a250c52282a0aecc2122d9054e9218526823b07a40a740db904222942c78e3b0ba2214400784ca808f4b7c96e402780a60f5c46c801908da11bc15a898f00e203540f3845b0bf617dc0b1880f008e093c02480271cf6031e26884ad09fd012603c8b071931011e03980c70205009e1eb80e90b5100661a880db04d2012403c804707ae014c389909911b200642f88153186621f408e84d1004d054e38984b709520264013411d81b609a40248079008e0f5c02987132132236400c85f1186621f408e8027812a009c24e8fd9006e1e0409ac3b920c1047600c8053008e1c4c2fb8c330d1a16ea06dc269009201e402383d700a61c4c84c88d9023a08f40758f9109a212a427f4049808e1c4c277404784d200642f885fb008e0f5c029804901b61c6427884e9026a1df403c815d25560d3c0a9834b233504d62168135203e0d447c884990a8a4cc209ac4e1085a0f5c0ae8135068a0c7423f8331066a0cb42268459055a362c10e8eef048104d6075834f1f220574270842d07ae0d2c140813510121a5412e834d055a064423681ec84bb13844048d8b013a1eec10e82a508fe113c1208a6b0a321cea120c1dd186228a48c6916c826b03ac1a78f91003e144c24c40db809209a41eb805301b60d1c1a28079047a0d3c1a58134847b10b402383d700a60aa480f835103f613347c840db809209a400c85f10bee011c1eb8053056a263c10e8245048208dc03c823d06960aa408f8351069a07ec1c4809706660cac34c909d097e3bbc06d8d8b0e4908f6134898f048201e411b83d700a60ad4024842d003203ac0ae8e7b0f6e08f4266411d885a0472024c351008e0f5c02480cf055207bc029884b003217dc2fd85f104ba138427284e794162864512862916b5139644686a9180e36f224ec91d11863494603425d808e0f5c02480cf055207ec134877d00a6212c12e821d046e127415a8345099a247446488c30132435c55c44cd8952007c2668870893b00642fd804707ae012406782a903f6097414a880f071300642f8834b023e027c1998331029e201212ec04707ae0aa41c08473131d01261eb80531096012400c85f70be2097418c86e70b1e2d1c2d7863d0d4228bc522918f00d60e2459a425d803217c42fb803704ba117c505425d911a117c12e4049803217c42fb85fb00920ac601b880e847b0a5411e828084d3011c1eb80f503fa0aa211ec455188d047e1eb8053119a0ad2024c49d08be367200cc04707ae014c0b488c1019e03e407581ef03f6006408f804904d2139c158823d09ca00dc03484e118e908f61588049008e23040fd805307ae05a407c8713047a236400f8ad089cb139463a42b1808e014c1eb816901d6047c46081fb009209a4273801903de03e406785410096134424b851509ca011c460805307ae05a4075854101f2006408f804903f609a4273804b09a2125c28a801f063a07bc06792a50561145601b806909c218745cd8fe089cf177c2678d5a8093047c02390470a92047c02983d7008e05a407c854109ce00dc03484e100920d1c03c858b0a2a470c28240498a92011c02983d702d203e401b806909c203ac2a082b5131e08440248241099a427403c45498a82014c38984d50a06162c03c84ef84820d1c4c744e78032011c46081ef00a60f5c0b480f9019e1394158834b2549139638c82b189ce127422f89ff1402173c7bc411f8032011c46081ef00a60f5c0b480f9019e198c08f8d830af615c438c87130e36138427e849b05621a4424ec45f0d52223450542b1863216c42c88a27144a287c77d8a1c823f011c46081fb00a60f5c0b480eb029e09a424e8047118207ec08f4269846e09a400e411f8bc6053a00cc047118207ec02983d702d203ac2a0842d069e3e4400c82b1023e01e41208347131e0d2c389871b09de13847da42b1899e13340a7c697006e1a7200cc05307ae011c0b480eb01f215041a78f91118207ec00c84d1099a007c18e814f01b700dc0348ee701b6090494d414f808e014c1eb816906f6014c1eb804702d203ac07c834f1f22133c46081fb099a007c1a288091b160d34268831d092e)) (q (ReplayFast.packedGroup 6 0x2f4674089a88f571eac3d6801a94cf299c5064bcf8bba178c0f48d4f0d3615dc39d4bb584122e625d2c26d15952e6e5cd87b9013a300a5cec9f113da265c70689c4973741f48bb4b8d86960d448338e7c96f7006c09084551b5d2dce3348a0096e326d42c889b096db07a475e85c296d727742cb89de96d3286c2cb8a2696cb30f4506418d93b206344f64b4f9d362732260c4c1141922a62f7870f09ae3c3c2bf87248cff158c16188791152023433f9282966712cc3724b2d9b1e2ccc01b8b2c969b133c5a3c5f114a12cce4da89ab166626fc4048b2d91722cb2599c62d182a2cb61a989ae95af0d3c56b4b278d5245ac3534b1f9392367c337803713ad2c6600e85dc962f17bc38a8be309ae1e6c2b98c7496170d3c1a8809495cb2ca42ea4adf8eea075a0a2c3af028a050c0f9925895bb15fc0a74ad7869a0d4471b849501290d6e1ad809495a30f148344ab98bea37f255ac3591bca0d6c259809495634c946f246fb804a008473d86fb0dbd235e06f83b311ae2de2557c78d251e1f0a556c6b10d6e0992553c2cd093e29e2550c73d0af21d0254fc7a71a092a7639e87430a8e14922bac5750e852a4e2e885d50cca34c2537c5f91ea929a6691929f1f3a3f12533c629144d079e968875d03cd297e3c58fb2949b1a4c00d497b81e202524bbc675269d25ae6e18a930129252e9148a36927f12cc37147a18f4210fc3fb445b8d7637ba01dc45b08b200ea1bcc4b906f1076e0ed81be8e4b178c39285dc923f26a43c289a2923b1c2c47b43098612092a47bd06525f523ce3d2888106f923be2a38df911dd238e3ef8a4491bb28c43348a1c91670b5c52f47ff8f4e1dbe3d4801a865b3844196861b889e006a2a8c07500e610ac07a90a90efd03be00c80ee81ff26a41d689ea81df1c4c40480ff01de0d3c1a58351055e419c98b809d20ca300a077ca6b0fd215440d980ef22be10b41e58745069e0d347c890670a521bfc3c0861b03d631aa2a8d15f14d610b41e58381203e0d341a88f9120ce14a438181f9052a237207fc7e9101210b404c83cb01fe29ac8af85510702407c1a5834d06a23e4429481f9037e078c0bf847f1b160a54679854c8aa3026407f915f14d620243f483cb035a03bc0d9834f069a0d2c1bd8f9102624b2c34a8d8b0a9a14a45a681ec8a53006c8ad8f4281ff14a44048099079603fc61984ad055d15364d489eb14363d1450640ff990203fc3bd4529813220343b7854d0aa217f440484fb09a20abe1a783512491025e50e8c311441025604a809681331c4c4598351069e1ffc1e584ab1866238c3bd83090ef60d1c157827109a216ec37f92430f7200dc29440978132025c00d46798cf23542459c8b3069e03cc3ff84ab09a216ec477c7330dfd238e2a385ba916722cc79d83cb1e2e40343bf48b387963c5c0338c7b203e0d446b988b291bb06fc0f1847e91af06a44ad48d1941218cc51148cd8cf22892464c4d7236241fa461c037141d0c4617c8310917b1e0453248ad842209ea449c225001a3b1c1b481a51b8d223624185b091030b643a147218e42182242ec03710ba1cf439d8e1100ee37e242ec0370ed61db46fc8e110e8516067ce858090a300fc020838f12591f4e3fa83230ff10af6388808281471c645a040718aa216f2025c5bd0b8215443d9401f8bd6135c3878c59003b360c63a401b803a007c00d804b123a1f4c4049060809700ec051801f0fa6418400d801d009600dc038837d1a4a0af2422c36d06d2069417b806e8fa7211442e41b59f7216b201dc03b20c21f4c0da87f48fa700ec3c59060836b198c01d81b520c1182e5a5879f0ace1bda24ec7cd17be1fcc8ab403b803e007400d80370076202424e40458ed23a7201dc01f003600747bb81351a0e0114948801d003e006c305891f006e36ec2c888ad112600ec5e880710c662fc461a87df0b5a069417b853d14f21f4c45e88c910a23efc12d838b07ca42ac81d85630c191f4e00e801f0036182c48f80371b7630d45f881a50c661f7c17b8893115a16442d6853d1716214c417882d0d8a0f840e78485094d182e01b8dbb008a4a4409a8d07003e007400d88ad112600ec4048b2d11020f843e98d2521de22347bc8f490b2e2b0c42f81130cca13143c7860a9103007c00e801b1102230c47748c9803e006c00e88bd182a0d2c77a48c3806e36ec56c834b1c55220600f801b003a22f409a8d07006e36ec0229291009622b4449803b17a22204451c3ab04b60e2c21c843b15864954605488d803a007c00d804b17a2220655e905490bf096c1d586f3071e0e2c0e886bb0dee369c0878111086a29cc6fa885e90a30e841d5885111dd21c638687029097165c33c8d950ba2122c288404590960114830885d8fea198c0dac66f0369212e0229061108b007400d801f1f2506d60da905482e3392448586a8808b2f440388f81006e36ec00e801f0036011405181710f9e165c2c8884520aa3ef448f4845803a007c00d804b17a2165c2c8905516d2247a022c8450dd22f440388f811f7e00dc6dd801d003e006c025804510ba3edc1ba9055157a247c7068ef51f220f2c425849c90bb2f4401b8dbb003e007400d804511820f5c0b185f10bee033c82a891f0c522f12422cbd100e23e047df81351a0e007c00e801b008a07bc42e8fb700320f5c77a83a7108a) (ReplayFast.packedGroup 6 0x18a42d787e3034a16b43ef853d12d20bdc5c588a710a618242428b850b221834304854102f20224288493f94f23b8452c48f38cc6176c7cc87f4919f19d470086a88f7f19d480846a581b20db22e3ce890da21b3c1128aa68b5317a46fe4551a5164b120cbce21032d079e03181e68a53490473444e78d622aba22fc0250a510d5e01b88ce857f00dc92342a18f4a23ca120c6b90b510716611835a83171e9439d40f395e230da04ac0f3012905f60be8094830b061404a412982520252074c0e9012903b6076809481d703ac04a410183160252065c0cb012903160628094816b02d404a402380460402081c0230205063e011818e8327008c0c940218042063a0afc9b50c6626c208ec11d038a057a0e3c6271b25071679b81b18bd212e4696415f8ed20d4408e85c9146e01a4512898912a23cdc0ca876b0e8a1b145058591032216b44a581b1086e057c3c7878d19da198c3548fb9038e296444b845b094d057e2c885ad1312254448886c50f861f142c38315038a1aa40e3890b1d9a057c19e89be838b1f1418a87c30b0e19ac1db8c2d112e2b1c95c86bb048106c63b48a0b00d2064432c8a250b2225444888f37032a1dac3a281b103de07f435489a70cc619ac0af89bf038a1f1419e8e3e83631da40348a250b2229042d780cf12a2244479b81950ed61d140d88b7d02be27544df9031037e05bc15087c5067a0cec71f866b164d0a863b48069144a07143318eb4838b2904676845722ae27a20d8c5910b5e033c4d385f11c0627a40d889d5257604148ab88c1137d06c62a89157137d057e5be85af13aa033c806411d8ed201a460483511432290408e89a7144a165c51b8f37032a1d144a58f791e922f3425f8105021a27a41a589d507663834505815f137e2544488835313f6378c3e786eb1c7d057e25c845706960efc38c8f8106a60d5437183571a3a0a649888498823b1da450c8351148228dc0348a251e6e302408e81fd0362286451b898912223de45618f49098a041454d815e836326244a889111416064415f415f9312254448880f70bee12e40af8fa302ce171c4df804d0742189c42f82910f7e1a9a08ec76913d21da450c8069144a3cdc0ca81fd0782071407b811d148a3d4c08285f702cd047607b81fd08ae070c08e904f003604840f6918503621a9208ec1c3023a15ec2bb8dd322dd04761e0814f023a2dec835816305320a8449f91848387027c04d814f038507161e08137143228dc51289511416117c4a58ac31e92139c0678457020a071448582a9061e36ba38bc05314a5044e33d81131c750d463a2876900d20d442c087171572300a604ca250cca2862601c3d90322300c3ef92869807064409b87df2041252e274894a957316041ec8b748e2f160438b8ab894f7272c04189f09103362c3fa4581872a202c1a887150ed21d1460d84c386b24bf41ad43958e2a2ae2098c0cb02610d46405834d1e6e130c1a5876906a229144fd8a371c2627a21a8c76900d21d140c887de81e327a46158a1880d31db401b8c0301e230241a8839500d10d460788351069e4abc04a43958b022c2a078c0370ed2300c3b68c251102160461b839501e229048808c3d13a90e56440876d1f3a3c32078c03711021db46018581186e3cdc0ca874501e2453c45c88f112d224c44e289d90fc210343ef8c97164a33c43208a7a81e31db44408f9d184a1dac3b48fdd072a1db460188810b023e7479b809501e23b9261bc35706aa0252440c7691806310461b87450ed200dc6018881183744045d8912e91031da401b8c2506521db4601870911021d1413c8135255e46142f79193183627f43a68c1513ad306e3ef863d100619bc60d48818a421e9c4408c7e8127457c0494c41806e1da461f4c3d948a471c4f483a70fee0e2c3c082511b91309601b8769187e309261ccb430ce6385c4bb4c25984a1da46018b45186f49dc5044c258eda3e7401b87691e1a203a60ec105118106060c080948b03148c259858098372834605cb650ff1300e6048c0319c1302601b8769101d300e79b81830eda3e74311852306b530062c7868086b70d641ad409380361e9c0494bf789ae17c47388bef824e17722d2c7cd0fbe169436748f3925e23ca42dc44319361fea0fbce6917921aa4353843303ee156c42d889f09952f8e3548627208916d63e985b4973706840d486a8971302640de4ae781ee193c2e04aa98bf21f621d1c6b1074637da552c01324f122a60f58aa485cb225444e886b18ca29cc03282e50cd6167c4a94817926e2d123d9cf9d0b7a170485084b50f65149e2f58b2289d7054c1f8c5f506510f4e29389dc86530f6448142af865218948a39072845f22a45984153968a3ca41ec822f02a600dc1f8880d06ae2bf41574329804602749a0422f806e2d141178329004a1c448338bdd19121c0c1398b9a8653203401b822f168a054c38883f109a21c0c13982af97c6205c8878bb119a108be5a28711006e0254117826d15521c043dc832907b24c1a0a9cb450e2200dc57383d306a2054c832931709d6134484c809482a72d143888037055e054c01b8b45055e20345c485ba82a700dc28b815297c7443c5f18be9948a2f9e3a687de97c7487c869866f10061f8a5c6c34f17192f6e7948b4482a72f6c98e815297bb137437f4bdb8af21ee46df809b22b5)))) (q (q (q (ReplayFast.packedGroup 6 0x207c4178859103212140e7406f84560ec40378cbb05de3d6496d44e589ca1f8c52247bf834206940a34715804a15e234ec64d0fdd160611c824300f2060421344e98f7e3f3c5e1923e8987091c12e84c30e1e2d14406819109d2252c6038b43145113a646e866909d23bec50f44c3848e20341e78ae90fb217ec3478b4517a20e241a58d8b0dce2f345fe424789860f3c5ba869d048e160412e469d89862f6c5a244c3995a091c41a805504ba130c34e85818f7e2202261c80d048e16045058a25146e16442614581901a0644123825d0f7e1fd43348b851441130e5628a3c848f130c38a8bdb0b021b7c36e824715ad2f6e38a868e89871c5445c84c306511a7638a869c96f728843198a06926f2f2424d86a7247639a21ead2b10ed2498c36e8f9f096e12b404f80b30af10976406825d0e2a24dc1ea86df043a1b7425684b7072a27045228b7b13ae24ac5ed89a9075e2aec1948ce10af12f6e49b83950e2a1b7425684b717b615e25bdc25d0e2a0f5436e8957895a2c2a1eac25d126e0e543a2876900d2261c522425d84ba0f544eb8957147227044bf8a3092af1c3c5188957101a29bc59ccb391489255e4d4880d13820f544eb83af146229144ab832916f62c662fa83590e1e2c6468ace7d17cf13441ad4b7b99c234521eaca3107aa20341e78a45128e2ce63ac8be68d1f0d2c98a8b0a87ab1a3c1ea4a698a9613f21eaca3107aa203449b8a3916722dec81c878114d22c2a59ccd1514891a3e51c89c104b61a3a1eaca3114722ce440686b1148a1d645d887cf141a0f545b44b39938228e44d4834b13d62ce450d4d15997a289a662c5c10b7a03dc535900097d303e46624be5982a0ca25bdcbe5168915e639e87410af2149249bcbe9141a2dec68a8501926e0f6402a85009a2b28fc5f4880d148a1d245068a311786189c2fa8d078b7a126c6a94b7b97d228345bd8be9141a17e451f880d148a28c43bb8cbd1786289c3138d058b7a05947aa410d821a042452d4be9947e20347f58a449553202c3df8d0515521f6c683915507b2251c5f44d079552341c3df880b22a9341e3df8d051552341c3ed8f1b10162fa2683caa90fb634143df8d070f02345401b8d1b128e308c1e787771a42453a68dc03717d1345655487bf191e345268cc80b13d534564058a26955320345544c238bea4122554c7bf18450f261e48aa899f71b8c1088de49957286c67d89ea9847202c5224b1790b205e430847bf9a0e34643ec83db0f0a203451e87f11a363a3c48f87910f26308c9898bc701be34543df8a15162e0f1c4f283a50fc632ac207840d0ebe4c3a58bc3990f0a203451e87f1123e308c9898d1b1d1e2f1c68a8a1501be26ec1d78cab162e34ea655cff11ffe32ac5104c238fe2346c747891f0f0a203451e890912921e4c1cc8d070f0234744dd8055075e308c3bb910f1842255c3f08329081e10342fa801f163228543378b271ace34862fa8359049a1ecc7f9827b0e01308e61183989a3b0fc41cc4d1b9a0e0f3c3ec8d198f0a203451e85ef0bea28549898bc71a2b3e2c3de8bb09a271e145104d09a2d228e2682c3991a0a202c8b44d078e1e0e64683880b147d341e38783990f0634164058a3899ff28dc3c18a3c99fb463c51b4cf78e121b725f2cbe5171933d61e68d2699e733041ff4cc5998a170a2aac555070130963e187cb05da0c5c53b467b81ca00348fc456f8cee19ec616450189721c542fa85050a0215bc6124cd18a22182233ec7910cfa1fd22aac55516150dfe65f837f160e03ec2e28cc589662c2a1bfccd1198a0dfa668c5c5198b12ec00a4cbf8cae31ec583824716662c2a65dc75d0da11d3e316874e8b0b199c31585850d4d32c673785f1024624742ee4cad917232ae6708328994306e41ff4c9f8c0a357a64cc78f254d32564ce80df1401322e7b783288deb165c33d810d0ba50c8637a83210de132260768168949b1a445264c7f8b2e1f3a63bc639193d31b63458687003531ae45c832898c7178c2ee812311ed293e52784dd186d1a0e341902888a7114c22a801a989b10f44964021989a07840104c4da42e07840c7484b8b2e212c759800f1b012d2e5c58331045a1b52524c6d30f9e08946ff479f96961e7c5244c418e1a138261ec0e1074e403c2d94c03844a1b4a5ffc3a711bd2fe61d38bd5881e2fe43f14af18d963d9a55ccbc50b5a39547a74329901a27ec55c9181101a27ec19489d915e21c3c60189ed163217bc5b089ee96331c3c5ff432986521c3c578432997aa0ca48a889ef180627b44058e8513f90ca65ea8af10bde135c58c832900a930ae3a28c8e962f2dd458b83d900a9300e4068af107e22bc46018bd500aa308e38485f50972140428284d51849300e4f989fb0eb22ae43ef4bd59e522bc25cec5f91fdd2ae655c8c03135e2e744f6862715e217d44a38f0d0b7a0f3c4f98bd5093638a44e24c03973a27b41f88af0973b168c4069214845f1c3c1174af19806308c5a28af1079e2e72578cc2315e22d144f889f510162dd44fe8a5f13dd30969718b4098470e545784c0398062bc64058af113e9306e0828dae980727d45bd8b4521c635fc4f84089811227ea5bdc3db126d2bc687a8ab9901a27ea376c6ed071d2abe1128e191e212a9e74f8800953719348734a538ad60c5c632460d8a3238da044c8f10b22) (ReplayFast.packedGroup 6 0x68e1428155101e1f6c0d18a42827f0a1450681551486203c3ed813f13ae45047b280df1352068e0d18200850b04fc50681551486263448a895513ae0a144d488d707662b82142c9d702aa068c1428a1b073a24543ae898d141a1d1c51f874512aa0c847888ab88643189c53382bf92de30da142c5f106a6453c18e871703f6006c528857b1be5080650689d70eb6263448a895513d6450410085f1057e2114366822b187a0a144e042bf93ae263448a895511723884142c3d700a624cc4ad4201941a2e8c50d41f5849e04242a841a3827e203c0aa8747147e1d145218105034607d410087ef165610c45778bd3096a375450d8f49144e146c3114201820a193432b8a271e92286c2f481251d5e0d542e184ab025107d60aa8747101e04fc4eb8a3f0eb61d743a28a43131a24544aa914103ea289c7a48a1b0bd22fcc10e86cd045608944e0820118f61fb41a3830d05a227f43e78a490b3a21dc41781730447101462742018fde2c4c2e041f58c9a1a7454d8401096a20f20d1c9d70eba263448a8955141a068c36982250fb218fc959833083471d740fa8a0d020a275c3a38a3f0e8a263448a89550d9a12840d182010b56235c31f8e1d135222840928a1b1c7619b479e869f0ce2396c265878f20720c4c3e44201893628344c6891512aa395411182011e9a37b41ac89fc844707c49348129185107c629185bb057d068e4eb9141255904fe40781550e8e28fc3a281a3027e07c40fac4c10f9d07c621687ef0c4e041450681f114362f2479e849b097e24ec58541f1885a1fbc542865303e21b4c10e9207069a41046368bd315e507c624d81d3a5262c2a09fc34b141a1d1421687ef0c4e1d6c3ae8a43122a25544f581d30d4e1aa43e087bd03e204dc95b83ad164e04fc4e092c909823b8409c85ae827f095c148828d027e3d8a0f8ca0d131a24544d4801913820eac5ef8367147236b40cf85af1cde0e720e9c747147e1d1421687ef0c4e1b1433181d313520f3400c81f1073a362c2e78381084629c458541f18be2177c25f84d7175d074e33189eb0e8a10b43f786270eb61d745218137075a07c451392c9138207d432281d303aa3a441c8825b147107d633189eb141a1d6c3ae8a430d8a263448a895503ea286c7488a39175e172c2b38821117e1a120fac3ad178a19b408780dd127d07c63318a0d131a24542ff85910cce19ac6c585ad0b5e128406e80d30aa23a4451c41a3901e05543a2842d0fde1a740d185e903e207ce3318ccc83e341b44d48745085a1a7451387ef0c4e1d74521891512aa093c59381f1020a0d2c4f583ad1dc107c62f48ad314722bb419041a3944e189c50d8d8b16d23d24354810503de068c1a592be834717dc67a415594861b1440787db0da21b3c10e849b03e606540d185830b0e088c0f889d7085a0a144d481f50d52198c20c849f1b1619340aa449f8bd2333220cc80f0fb610b414289a903ea1aa433181950d8a283406e85af073a0b9c8cf83a10796050438e83b5820a3a42173c4cf16150a161e6838101f2173c1a58b0b073a130494984cf0be22fba0f8c49b043a290c4c6891512aa08ac11289c103e2168c2508e59102616bc72a82cd143613044128051050a26a402982e6850b07d444441f193820d7c0ca849b131a255450682850bfe07c42f48dd50b8631ec32a80cf068e0ed44d48eaf03ea093c1d98ad30cd6051c51c805111aa324a1dac41900a612fc2db41f18bfe01844c689551436362c7bc84330d522b5c25281f111aa37a2142ca270c9a4b1c16985f70cc647b44d44223832a018424d8a430d8a24544aa86270d3e18bc31f8a27141a3dac96381551baa17dc4eb8fef14362e041128433016a2a920d1c19500be290c367849b0da21b144c689550f961f0c18b82230c4e068c317863f0d5a289c5068663258e05544eb8ca7045617b419f8a1b10f619c452941558fb610b41a5904502a9088e3e187cb062e017c368821d131a24544aa86af0d4e07d40f890151352023452c887f067e3d8411089d7085a0f341c080f90b9e39fc50641f394861b44367898d122a25540f980630a76127c29a8e331f721abc3e5901503920c5c4858c2d011a21fc19f8f6104420ed414289d710320d2c4f58107071d07ce52186cf0da20874407898d122a2554111822b044a08b44e08c25171620bc413805103e64acc50648898766051a173c5f109fa141426b84e083e724544c6882f105a126c2d184a509060b9c06781f3135210642fb834718f616f220cc3d700a6263c156871304a22cec51c41f3876607ca173cf6b144e3de450d85e90b8507ce48a89550286051c08281f30d463b3421988d514362b4c51c42238da21b3c40789d704460b9c2408b0a85cf168c4c68915113210b410e82e305da08a463d87c513821fbc04c83cb1a120e0407d90448447203c4eb86d10d9e263448a8955141a128420c82e705e60bb411187cb0b0e0d2c1a689eb13fa317485683e688331b3c50684a113ae1b443ed898d122a25545c5883314f2222420c87cf0b2a38144af8205184a0d2c2c3834d13d627f485583e6976708744c68955019e0e041e583cd138241744d447e7881e190c3f342499fa60922534c5e9210a37542e18d2d00aa025403c84cf14d12ba638584e095af132c6f084a491bb161c3c3932e8fb32a443ad8bb2890b)) (q (ReplayFast.packedGroup 6 0x83636d80cd13120a0c2358037041a29c41ad83ee88d71cf43a087a71f3d0fbe0418968819b0a44066897925621da410e86dd093620344c283ef12c210661d88e6487df10b493e8e5312ea189c65f8ff512d90fae958927d07a90336066836f901a2612066c3eb0d8a0a0c05480ab0f9603343a2842d0fde189c789429185220dbc1f5c3ab076225941a5896086df1c3c4c242918e160a0c066829106962592148c70b050602a405280cd052209441a68b0b12d213441be8b5f13190afe25585c2857b02a405587ca84bb3b6419f40d78f8a032406b42559b4e095459d8569099108363ed819d101d07360348ae91681069e38d8b22833b069c0ce8b2304b9069e38d825c833b17d40ce8a31101a2ce20cec25d101a29140ce846b13ad06763ed85f50bde17ec3a68c28817f0af424f84071eea1f8c44d84110a7e02fc2d1819d0bfe18e40d3836906de00b440f8833109221e433d83b31b0d069e0ce840705ea226c20887e31eea14fc24f8639005e20cc43c86d70c0e21a41af87cf12ce10620cec2f506be259c0d382bf1eea1d6420387e30822226c0ce41a787c20d7c3ed82bd05ea3dd43a28759080e1f8c31380bf0b4614fc208889b093e24345119077145a43ec4b78c410dbe08741b4836f034e207c419884910f219ec1d28c3713cd02fe24f82bd07d6243417a8a0907de21ac42990251486139420387e31eea25cc05f836f0b4e03640e687cf041a0fa21f5c4e505ea3dd43ac8411080e226c3f182bf0a6a28344b9819d817e06748ed86d7040a2bfc43b40bf805e3dd43ac84070fc614fc208889b093e207c419856110b221a443c87cf04621b5c05f83ea8a6b0afc0178f750eb2101c3f1853f0822226c24f902507de20cc429886b10d21b5c0e6836b076208c400683eb840a47ba0e6d025080e1f8c7ba85a701b21f3c0bd81cd0a690afe20382f50fb61f8c3138f750a7e1d14208889b093e0d7c1f0836906de0ecc01681a7103e20cc42c884910f219ec2d380d90f9e14d4106914b144e0afc8a0420d887e110410683ea8a6b495c5ac85350419139620382bd05ea1f8c7ba853f0822226c24f85ff186a18e44688a0d11ea24d440f8833105e212443c897309ca0da41b783b30cf5139620387e30c723dd429f849f09ca1b2236bc40707d2476c18d8ea48d9315843e746978d6228422bcc94d121a296a272c6071bfe08148ed42f5880e2b643ed8037080e1f8c0c882bd1b0e479c69a8f750e8a0d7c17a83b101462cb217ac037195e23f43ed84070fc606448f38d350b463dd429f8745093e2aec1b582f5106620bc5c58879108e214c44d8a210cf63b7454c84bb096647f42bc42bd857a13922b0c2f510ce1062297c52f057b158415e803723ce28c22b0c4e5006e0af42b08c150fb617d43a644e5880e0af440584e48b3b419445444e58fb613922b0c2bd0a9a202c12e454d87b2205215ed1e7057914d6043817a857b0af429a83950fe214d4514918d0106408c8d942bd880e1f8c3138f750e8a14d41af8ad90a9a287486e896f186e278421e82bd010629bc2938e928a9b0e5429aceab0a5e1fc48f384070fc6189c7ba8745195e190447a8b45093e0d7c1f08a030e121b7c10e836906de4564208896f225e207c11c884901e602d407283a513b514be2038842893f016c02b807d00fe016403d849f23ce4c32280c7590f95127e755896d080e3bc44ba8f750fc61d143138ee5019e0dbc10e92f288331b2474a4391806e24f21abc4871cbd0c8624486091cd214bc2488561050b129c6f084ca84cf39542d692d71e99082e1ec82018bea332a0d7c4ab1fde170a06ec03701ba06bc158846b04b906be0d78ed481bb00dc10080dd0c9a140440740dd806e275c10089a90c4e082c5428653035e2c1c4068f0719f203746208357229d082e01b8a45101e33845f24201806e080412e880f0ca606bc5838dca840300dc38692711e52203a0d7c6d7150a00dc9388adf04ba275c1af80370dae49c48a78a85006e290c1af86d70eea4d1c979927106a627044f58201035e10dc1ad915709264b3c51c42018dae2a143ba9347095a04020e9d10b1c4e188a09fc5870cce1a9a06ec0dd019e283406f89d7101e10b485489c101a61f6c093813f0b5a126c76a89eb026e28fc4c6891512aa187c0588e91143619142a68cab0f9e1e6433682570416296a09fc39d01fb1c2c5c640dd948627ac1d68137101e28343ed8bc50b5e286c26081271d220414058858d071e03f404e809b04a21ee43834051901e283402885af0f9a130409f834d154e28c2028c71f0dd2203c5068051146249b46e5849b0b5a1304585880104ce0d02028ca0d01a6037452183ad131a24544aa813f0f9a1adc7ac8e890b5a1b1c7a6882310da222c46381d3184e0cf45568051071e0e2c8538139089242ac2c386ae83a71f143e58c9b0b0e1e8a0d1ca0d14861b1440786270c7618fc0d1842d0fde1d140aa87cd0d621ad43598a39147e03bc82289c11dee1a5c1a581d3176616ac36a41d394ce28342d8849b03a627ac4d48a1b0a9a1a847be41a3941a18fc31d8a43131a24544aa89d704020a140d186b115e228e48a083b101e627020d1ca43141a275c4c6891512aa05540d188d713510a165a585b10f9a300c702420193ae283431f863b131a24544aa80df01b216ac4d48b4b1eb2) (ReplayFast.packedGroup 6 0x29ac8fb404393d612043e686b31fa227944ee8a6b0be22f3c0b281f08083015c00388fb161612041a688ed0fa2278c3d08bd910422294021804109c20dc4906404380ae1f3c2c78595099248aa020c34d0d621ae44f083eb13c9002e00c89ad069a26bc00585f70be226c44d98d03008226fc4048b51138101065858481069a26bc472803f80ae18f42d68f6916ae1f7c3f1853d05ee22da005c05700322c2c240834d135e26b4472803f136201044e08037136a2dc43148809137e16b40058b5714c601b445b404180320d344d78b511aa207cc4d9403f961600f607c82be8017057c6034009895a26b400489c114ca387c3c589bb13721dac6e5400987c200dc5b880091372002c56289ba80171dac28c926280131c2c2688e7c800f00244a6800b000e00f449683ab075a249400c8920807b0d2c003c00b00122534003894512520ec41d3892501e624b2005c00b007e010c4a0803d0eb2254201fc057007e001c4a2800b12723164331804309ae00f44a8804111a6323c49e803718da25543ef87e10fea1fe462a86410f0244ec4928e3117ae24a4014834b189902060fc897b02fa06fa01ec03d0016010e01f8939000e251438585a8807b00244a6803d008609c44924043801225340038945042e0204490808512520e9c4968a4f0085021601f8007128a10b404c880907a20d341a5869d12aa24e4498892d0cf224f2040c009129a0eb41d98146807b2504042892910a2010401e80811c5e2492040c007128a0a94021403f926a00244a68291124202044928007128a010401f82ff054a20744964291926a001c4a28081124a083417f408180122534040827187560ec40a3c271125902061418291125a02144948353126202040418954810b0a440a34081801225340428925010224b41d58291808200fc1c74081810209c61a58928849b135c3cd870b0f5e1c0c37e92fa810302144928081127200244a68007128a0ec413b8850810b085c004894d010a24a40408939000e2514527892d074e214210bc0070e262512042c007128a021424d8c331282020449c87132122252401b893d101241344a84085926a021401b8ff51279083638984d70be2318a042c0370c5224f2040c5c905fe24d2004c009008724e4005c03f0086175c7a4866f07222552004c007045e2512003c057000e010401f88d30086083494586f717f625543e68781129200dc404893d12a218b464787e30e8a1d7c39d85070c2218240cd86631ff2191c1f28e66800f015c1068955006e24f440489510c5a021400580090102001c46982f5191e1d3c5408caf25161d7c48c881f0f9a2c5a106c041008648e20a3c34b1259033675f824318f502ae38584d7166213ec2b987248153015c71d811118021f4c73b40a793da27ec61a89f0814b07ec62588c080ff233450c407d88ea01ee15a82b704da3e1202dcaf50d1602c45798c5a80b30f4c89440578a6a02944c2832f014e2624066895d014a26141ec80a5130a01ec03e805900fe015c02d80a9041a236a054c46b0fe203344ae80a5130a0f6410b8902814f0dbc052c05900b601ec03e807f00ae029498680a9015638943e587810eb22624053897d028e263412687f31b810936126841912ca3404272414789ca03344ae827104a210644b2824d028e06f621b838a828f1394402907d0a69029e02c805b00f601f403f8057014a4c342728251166a0a42052c4e508320af405280a7130238943c08ccf0e79029e03d807d00b201fc02b805b014a236c87c84e4814b03344ae82bd037a258412680a5014e0aec4b6856112b2037c0a345618a6a152626b8cb0857b1d1415e45018f061f0a272c0cd12ba13944be850112e2412c3c08e2489cb02a405380ab09ca25a43e487810f1626342a48451100a202433189890c5a1aaa272c4e5131203344ae80a9015602fc4b087cb0e8a1d644bc87191e5d139640484e51319127e38c824516ce2c2a20cc34b12c210644c4849f06a625a220cc56105210936066895d049a2624404898d0ac225941d383ad12c200644ac424d849a25841d38965083215842a4424d815201fc03e807b00b6015c05580590f9609343a4930e8ac338943c080cd12ba1e2c475897c8a7f1b8461b453592e2140623580a7015619bc35640cd88d601ec03e805900fe015c02d80cd11b613963c58e2488d70a444c48549083318b478943ef8cd2398a106cefb16ea25e2066c0cd04190a46404898c819b0d2c4b2834d12d2016403f805b00fa015c03d80cd261e0a444c488091c3e2632197c80b13190b6e25585bc841b258416d8985076208343858e0e841b0ec41068e0e85b703345548e248523016403f805b00fa015c03d80cd261e02a405587490f95033614182910d1e0332126cdc11e26198c313862d12ea370c5854217931a370433785ef12e1083605480ab1cca087464886de819b03344c480a900fe01f403d805b00ae02ac02c820d0a024c32106c217041a0a4405480ab049a1b7c3c087450f8d093610682910dbe01a44778742842f0a4412682170e010936106829119c9085e148832f041a0a0c10b827b06a6085c96082da841b0a0c03f807d00f6016c02b8059041a4c341268211019a262414880a901561d641f7420d92c20a0c495820d043a0a4405480ab0832261467b8cfb0e8a0fbe38087810f8d))) (q (q (ReplayFast.packedGroup 6 0x24e005869300121634569400b8016024c26b8cd706fa424422c87131fc9024e049849f0e161a3a049c00b006e316440480898322443c17e87df144a28bc51e80858b223eba005c00b025a2c2a02dc713012500fe54f876e8017002c26b809b16621c1c389834f04f5002e00484d7013602743dc800b069e016a005c7d118b2002c00487d10f02026c04e87b9069a010401f40519faa030a01fc80f034600fa020c7f519ba0dc453289f0807f27ac02889a8801710b44074009808217c4836803f00160064042812700121004818841b085610a429580890d8a12dc055800703221f8c5128911141628dc6ef859108b61f3c2d680eb0d7a02dc6dc40898802172409b80a70112135c20081910fc628945058a2f0b2205c478886c7017a238c1be87a505b229fa075c7e3071e26fc12d8a368113064469c87e3144a282c517801d8b223682004c04105ce0f340048381003a01042f885e302962c2c254909b09f9002600e8077010a010483685f1007e002c00c834f0496152425b8b0b099e126428c85e3069a04140ab8c0f071e0fec12d8008803b01040a3808902b603ac17385f10bc6054400e40eb949a116434885f120da00641e6847f06860d2403c80f502ce0e042ed84fb02be0d3c25680ea82bf123c125415b8be20e4c09685e1069e0a9a0a3c041007e002c0ad808902be07f403c8a4d08b21ff41738343079a17c40a385e305f60414654833682bf17c46664147828e0e02010c0210bc5056e04280410be20f343e8815b09a613b40b5816d024603d400d8079068611fc22c880e82b7049c042804120da17c42ee8659079a30fc526869308b211fc1a1807901ea06fc1a6834f032603ae07582a702cd02f602b800714ca354421e8ddd1ee6237c2b58db1011a02f405d88790f9e320c1f682e90e4d051e0a485e2824f00dc044cc3f010b01042f88019079a1f44044814703fa02140ad81491cde138466685f1003a133c1a780ea810b10b43ed8381010a0d3c5858ccd08460c245388126828f1f6c02085f100321f446668127028e194c0f84147885a1f6c1e6812718da07c45358a850c2a0d0c8a4847e811300640208809007e002c2f8834d069e2c2c66684cf0cc6178c0828123071e1a6c128883b24a609f40ee4041828e202401f8147007a006409b803702be01041a6808882fb0c94188404180ae00dc0c8838906be302402088f913fe283c2d78c35130e06940368ff8808300dc0c8835f03f21f8c3ef806d0081057e02b819107120f840be815f18121f7c531840b0ebe072c0fc8b0f03e507e63328a008397015c0fc415f80ae0f840be81910712057c3ef8a6308161d7c0e581f991f227fc0f9c065113a07e20e5c5d3166e243a0bec191014e1f8c604815f80ae001c0c88389144a26fc50c891102be282a0b8c7cf0fc641d20a3c03d028e00fc0058019079a04dc0be81cb02e2085c4018811178d05c60b884012062106c28d82170c4e485421e8d5107d2198c0b7862082e307cc4ff817116a20d3490a41f383e609c40678381069a0d3c585834100d20c22138c8030b1e16c429d8057000e300463e8b0f0b1e3dcc5d1835718ca208452c8895114a129c74486b102223a5a10bc17103e7015c0038f7311be39246328c2d14b2225442781f311f226cc50c8bb103f2165473f81171a7907e62d68f6906ae14f425341f380ae001c7b988df1c92319444a8ba31f16163c5878bc90cde122468b80a9094d05c64ff8a0b18fa19bc0b841cb801600fc0a3817d0032072c0f886270fd20d340f989ff16a227b20f9c057000e17fc46f8f7303e610f45328ddd159e1e04418873d10b20ae402141f380ae001c87289ef0d0216b43378821086617442948dd083e310b48228e531ded072e0a3803f02fa072c50a8b51069a27da0e5c147007e05f40e58e1f069a43920e5c03f028e05f400c87d1069a1f3c90f86b30d7243448678ae90d1d05f63e88019073a30fc0e5817d147d072e21683cd0346173c1c0834d069e2c2c93e83090681068e31381a31ca628c20bec019138243bc51c80190fa23ebc3478ae9146105c600387d318aa05c2044c9f1011227b20a3c03f003200f40a34165975628820a3c137069a015c00383891b16051c48a89c1144e299c5068a1b13fa057e4a98035114607da0a3c00700ae35443fc87f50fa627c44f789ed088a1e443c288211f5622bc425404180ae2c3c02040f98c66301a021c3e707da066c0e5404198e23fe201fc041007e189c95a84cc807f001c02089e911da1f8c1a68b0b007a276424089db081600fc2c890cb13be17c407c8ccc8083010401e89df13b616441a689d9026e18a4021880913d5010e00389df06e223ec72486a90fa6254c485404180ae001c00c89ad11da002c09b87d1006e27ac1a68b0b007a27644ed80410dd21a3c2688ae913c23bdc47d8e17164a20846168a59114a209c021804f0f9e432c73f85f1199a178c11088f304a20a3a042cb072435002e003800b075600f44ed8019161612041a691df11da021489a803f0b22432c4ef85f1199a2d5c07cc0370cc63bfc4f5408580160eac01e808513b500f658585f70079021602b800700160eac4f48019069a477c58587d10b4620244f588fb00821ba434784d10e16278477b8b251c2e208445280430f9e164486589df0be233345fb852323ca) (ReplayFast.packedGroup 6 0x13ac417881f06520d347358b1e903f3bec86787f11b1613ac45c881f09850fd61fa8dc2906721cc0b340a981b20384054482f8db626ca370ca150db719bc332819d006e204a2dbc3cd268907fe093842281ef38040fc40ed8bda1b8440480ed1656108463d86550c9a0b441ad85ed0956133c26c8f971d0e1b6c0ff84fc81db17b42db80ed099e2102076c5ed0dc220bc07b80ed059e20ca417c80913fa17b441789f10cd21b842e082cf054e2b4c5a189f489b31364652484194a23f8a2dbc3e1105e3d741eb8053106229ac2db8833a08a3b5c57745b78caa0b3c74385b71f2e05a425582a68b6f03b426785b6906303dc296482f8c9a2b9c8b890450a362bba415cc5909ae1a2c47b4715885a03bc3f74013802649e2167c65518f61934167871490530ec4795452d87ae14b2410ca1914221b9c65e88c2903707640f0816a85cb004c44e426f8f06357c9058e330f8a0b94175426b80a60f14135801b04de208403c84b50a0a152c2de412182421c5a135c053078a206c03c80ad0956208413592691911208615983010569206e25a858b0a09204e4058803833a204c4108a7b033a200c50e880d144a3bec50f881310362c64500482786b23452410c19d100628744068a251df6287c40d8a01103f0f3c4a3481d8f22059a40dc80d100628740198a24903306741a988158986322a409c80d102a0644409481587b21f446228cca902720544018812902b20345124813980e2872401c80d072a28040c8880310260f641a689cb106a2bf44ce8b7f141d204e1ca880b048d08ee24b823a9007200c1ca880b093e130a401c329101a0e540c88a25182a272a400c4b306b508ee26c823a8fb312641ad47b9813e026c0a747af82be21bc13147a395de394a3c7caef21851dbe44b81668ed72b1c0af476780ca22723a6c80b03391c9e54385f917d11c960a588c50ecd1b6e7af869a83631c6436d40cd8e32364c0d88b0701991a463488d3289df01dc277471d80d24bca37ec7a70e851b863f4920914d51b6e3f480cc8adf064c2b746d7848a1c6475f464fa4c61b92301c4b901460112298c1e90b19143e4e582e9869a27c2002c005050f1e2c80a87f4800b2eac1438ae303aa055c45781670f16357c90587e10fbe06a417485310c06049c002850e850f1e2c3e28313050d074e08081d2884f2aa4725441d8f0220ac1cc42f9813e0efc2298b5c8563089c2068f94855f24544828795121105861ad8025031200dc1a686d702c2187c32682b103f60abc2fa880e85bb28ec4e883a713c90ac6227834d0312058430f864b220a109c17c86d7006e193404e862518be10741ad802503da11fc0ac86db055d05660ac814d0b85058636b844f069a0d6c012818903be0ac458881d30a2e17142de82dd083e441403982f902c23fba158c03706b6077c2278189069a19347ce864f0c96107488282f908fe0ac436dc7d7101d0ac60ef847f05620f6c0d746d7889e0d6c0c48523162239b47ce82d122090b76012809b1f3a0b745888f5f0a2e107a364d1f306d11b0e3ab875501e91a7650b92110cca00dc51146978c26183c1b8862f028d0c1e6c789bd060e279a192c3ab0aa20c9464d815e8cff395475092e118fe2c0c35e819318fa1f4c0af467b872a091a33cc1cb10b111e623c8a048cb31a5c50940d7997a28a2054c17101e9001e00380a880af001c02b80d68af3015c2bc4267800e015c13341f580ae07d2318c0571b5912160038057090901be02b800700dd15be00380570add0436003805702191856003805719310b96003805705c917ee00380571871171e02b80070b8d111e0038057088d173e00380570cfd079e02b81e68b4f001c02b88d6828b015c0a2433180ae0cc22b9c00700ae20a22b5c057112515a60038b268ac3001c02b89768aa3001c02b885e8a6b015c00388ca81b7001c02b80da8a53001c02b8f4c88c7001c02b846289f7015c42244f380ae001c56440e780ae001c07344ed80ae4b52272c00700ae2c82048c00700ae0242270c05709e5123e0038bbe8913015c2a8446b800e36e221ac05714ed10ae02b92da8853015c00388128847001c02b86c28053015c014441b80ae241a20cc057000e42aa0b9c00700ae05ca205c0071eb10fee00380571b090fa600380571c450f9e02b8ff887a3015c7fb43b7800e3bca1c8c00700ae36521b8c0071bfd0dbe003805712bd0d0e02b800712450cbe00383b6864b001c926431180ae365a17fc00700ae18c217dc05708690bd602b8f0285cf001c73f42cd800e381215fc0571c390af602b8f228573001c744419780ae001c0cb4291800e38fa13ec00700ae395a138c057000e396a125c00700ae3c0210bc057000e37320fcc007121507ce0038ecc83bb001c02b8db08027001c00941cb800e206a0d1c0070599064e003881882e3001c5394167800e015c52c415f800e015c616415b80ae001c6324157800e015c4104155800e015c418408d800e015c046415180ae207a0a5c0571065019602b8064828f015c417412780ae29e207ac057171503ae02b891a8187001c02b888e8157015c52e40a7947228c43588154812739a48e2408981123aa423240898e8615dc34d8a9d0136009413d400b8016198c26b8037149a1a4c40487b1123a3aa404981910112352c39e85070e8a1f7c17e88411449)) (q (ReplayFast.packedGroup 6 0x204c51184cb136a0eac26044e99026288c1d680191339132e4098a2304d600644ce83ad09830d2c4ef426b8982272a090c5f7106209ac0fd81208983204c51183a713be0d4c230c0bf13e10a663ac8b851f1e354c35987890a7603d443588a700721cbc10282c281431ac44098a2311fa11844e590a311aa139c14c899d0696277c1d6834d13e20c440ad843b014112460d280288533087420082990b6e2802230c6b10da21ac4206841a87771f144308434872b1ac450e83818e3237f2170c6bd03250a664098a2300121d642d28401043a0eec1c080cf0b621b2c3e740c99d460322136ca1d006e28c2071c5b1237e038a06ec1cd141a09b406e839d0531037606e870b0f36135c381833318da179c058861e853327ac4d48a1b021e275c06f819d148612343748ddb1dc24afc7c185d503aa057c563888d099509b64eb81cd1352289c26081cd20f628320b1c3d701d2058a10ac70b0f4a016c6e486ff08c209b442e41cd8e162d0414c87691bfa17d4407870b16820a646fe85f5039a08541bc87a511de4c8c803849116de35ba14cc2e106b61c2c25c82150dc613441ca829910e1124610a870b09721b8c268839505321c12170c215097230cc1bc870b16820b8479f8ee501e64c7a169c6631b163e74169445f86960d546f242158e161a3c10a439589721c2c5a080c70b7615b497142158e1612e437182151bc904a638584d7025604a4256915b093108e611c870d18910cf62de85c1096a25ec03c42bb919e3924223429385ae006a137cea30f12059a09ec13d13ca00dc4ef8a81052509063168c8f0e4231fa09ec5f7027a26b42f4803716d627744ca89df1e92042440489dd1ef20f4c4f48241191e27843a280a2827b00dc4ef826f027a2782149c80913d104f606b89e7050623b42fb84b90bd226546bd89dd07a61bd47a48f79049e042414982bb0dca278c10e8ac3098a03ac146828f06760cf409e81f30d590a4e3a28769191e27a2137c809006e277c65e89e8848323b44f4862d0c12124463f40d79a323aec06b82411f91035e1ca80d68483035c120870f128e0f3c405882718d5090610580d793b601ac75d402f9abe0904286826e8003003c00080d6805700ac0178292867f1eb4526431780c61614719875b0b1218ac3e586a7062e19ac19f83f5811a21fa1eecc8f146d0f264e880df13450f1e0c988aa877b040c15341cb84564c0a0bcc1cb109103c628881ce81af1d9c25340b99cd22c3c4c18c1080d7202c03580b900d2035c078819d0fea3a647558353065103c603585a301e6206206bc34b00d502e603585a301720ef457e84c2817302e4035835318d502e61e3806a80ff02e40cc817880d701ac03f819d0b462d144098669048e2d0c06b407f845e03c4387806b033a168c034807f0986322c670815309aa13443fa83590f021c0454e82d704f5054e5f686fe81e301ac2d1824680d701ac0ce85a301e2338440986690e361fd43c08be70dfd01fe31e84e880d72bac0ce85a301e2338440986690b2201fc03587db0c7a2ff4730867f19a903c603f85a30a5e0ca203fc06b0b46067403f8b4519c20ca411780690c7a354460389e080ff01ac409807f069a32f44e6407f833a19a41948d51197a2782035c3dd0e36067427585ef00d2127c0358b61139101ae0358b6113b901ae03580df16c2266a035c63d00d62f144cd406b8c7a3d1447c87e318aa10343e98568803f007c405806b045e2d144a5406b803e01fc5a2880b148a465c03590d302a63ca4078415399c2054c40a407f9016291403f83c919fa1fd21e4c01f101628648cb8a4500fe174425f870f198e202c522807f0fe90e5e769840a84f31f4c0b3415399c22d140a98c3704e61c4413c83f508be07a42ce8f7e834f095c1c5401f834e0f2400f87110a4d007e1e481a7072e015400f4095869e02521e4c3c9041626fa330cb5106510f26141880b21a628640d38397134e29143e883c90f02109c330867b13d20ea40878ddd13f605841ad85231a4622cc3a1467b86a60d2c6454661834e198478d89e88cc328644058803072e0dd44d3464b81a20ae22c0c4a50da50f2640592ea834f17d40d3880b00d628bc51b8cfd137e0f248808d450d622f7a1e4c9bf101601ac5178a370d6233f41a58bdf13d10e5e5c1839707921c3c1cb806b10160d4c1a59106872f26fc0358a2f101629144f4839721aa28da1cbc70f14dd01ae405806b0bde13aa035c80b072e16044f48a19048e0f744d3810f00d50e5e61183968b03202c1cb854d878603cc4a38246872f202c1cb44eb8a9a19ea232c0370f4a1c0437f84d509a22a740e2c32b08c901a63ed806909d607144058d8b0b022c7c1238b450e124ce46708f2f18664bdc58584b10cc247722c0c4eb1016362c67080bf065107160e2874c89d7202c0ce8395038b01a40e2434186b21c2455841c589d64342034c6631016362c0ce86e10c9601a438e81c50682498c194851b1616160445c46e19016362c67083290dc202fc58f46e18cc6202c6c587db16162d1467083f515e6370c0348709170e1b72325d0d10dc20ca43f88d8b0fb6198c37e8b0b0696148c6e183d30c9610f45b18d0e8dfb434437086fd07e2322a370c7f11b16198c670929505a21b8437ecefb219d1b861ad85230dfa352c62844eb9df6433c3f88d8b0dc2) (ReplayFast.packedGroup 6 0x1f3436086bf25ae09f40d180d90d4a0bcc1b5431390ea280433986750cde198c47e8c5d0f9e164c1738313026e045c1c6838f0fe62ed2189ca01002a287c00589cb133a3a44981810504060e3a174ca010016272c00a8a1f11fa1acc1748313136a277c7b987cf02ce0b9c763820d19290c4e00589cb002a287c47e82e9054a26d2174c6b30456386436986a5155e1ed496b852883c307844048d8a83c3005450f800b1396202451382e903c2277c4f881ff01050ba600a8a1f0cc6289c01f89f10437135c5af41ff84e62a7c2298f7f186e04ac82d906283c336343318041007f108400a8a1f1026288c00589cb074e064401f84dd06b500fe1d385e7020a0e3c12887070e0600fc0f083ff0e7243843ec4191886e11346808a9e802b005451282e9140207fc1f086e911fa064451086b90f0643f44048a271756315c5ec8675063e111c0d4c3d10f9d06461748015144a06a40ff84210016272c4048a271686289c500881314461ba447e86630cea19cc10d8a1d1ca60d6c3b48627090208ec1a98e550bce277c08283a70321086e331878b1402204c5118b3f097e17742f385f1020a267464a83b302821a843518f650f8506a600a8a2504361fc40d442e9802a28940ff8809144e1e2c0d485c90bd22b8c3fa81d50ce60104221815f158e0a6c12d89b5072a2b04378429b8de61bdc35d84c88123172c04841ff8536287435889f1002a28944048a270f9e2d0c3d088fb17b207fc59f429b802a2894404829a859f03d43a5829085370054512800b13e2289c45c871907aa28843ca86b90f9e1bc467487a111f62f640ffc76b2501005600589cb002a11820dec1f90d5d04b609682a6832302ac1c740a98bee0b6a050c40d0ec21f9200ac00b1396005450087db0322409447e898700da104409380f5009e028416683531972277a050c7cf0b5e1af435d80a8809f1e3421140158016272c1358015009e02843f187e10c4e1d647748a1c8143002c4e58411195e1e3447e80a10ebe1f740ff40a18016272c13587df0142189c50e871909723b9454a86e2809f0054141800b1396013c1198411195e06f2119c5890be506f613588fd086a0c4c18a838b0081013e3e287450eb2028c50e401587c226d400a804186a6277a00ac8131446002c4e5826b11fa43bc12d897f05620e2c1c78a21143a074400a80c319722f7c35d8bf907f61d143af8147032602d405b84b31b3500ee08383e88053110c597400b91fa0104512826b06960d344f88a6316ae00a4510800b143e0de450e81bd0ebe049c412874513be384c5138b0b007606447288a1f043a09144da825b051a0a3c1c787c11796013a01dcb0b005228840058a1f00822894135834b13be12cc9ab864f0dca147c28c821d06e60dec1bb8245007601e42e289b5036e096c6cc828c837b1f7c4c38627161612cc2e2837b01f63cdc37240a1814240f2005c041144a0d2c4ef8233008228944098a2304d60d2c00581bd04a2002428641bd8696204c51181bd00160e24507802914420df425f80091525002e4098a230696002a0dec81314460d2c167800b0052288400a834d16161e940208a2504d60d2c4ef82e905420df437f851904a240c40de838f19ae11bc3dc85b705363f92174c7a5092e136c3a1892f1ade0cb43dc8daa859f0104512834b13be08ce513856105d106a65138d8b168501061a58809144e277c0208a0f16a20ba2020c809008208cc4ef8a2709d206a2119c80913be0104513834d13e22d445078813144626d41d581a9869a423c5af89f0808320245138a1f0f160d3402040298352283c38f835f11fa08cc50e82cf144a09ac8848bb71f1e156c28081910c86100410e85b700520d2c23789df0f320e3c10185748467130411982cf144908ce36281a9141e0d7c47e826b0a021674141834d13e22d5c2258799029621a411985750d821c8c1608389041e097c5c48a1e8aeb2d5c22580f5091e15d22cec813144609ac28083830352283c47e89b5001211bc2ce8723069a27c43cc85748b3b0e241c781cd04b6287a2bac03516ae112c272455b8eae0bcc3f0450f806a1f7c3f0864305e61392280c6410eaa1f7a225c75708121f820d4c1a9059f13041af821b1c3e143a10dc809144d06a64098a2309820e0c38f835f144a1d243ef863d0352289c0058a1f0a0243bc5fd8d5f0ab626d487f849f0a7506a638f8e1f0351005600a8a1d0436287c1678a2506f31d6481e80a10fc10b3e1aa8809144e086c50f89df1c2615b200ac01506b227c4167834f13950b3e40480bf144900562b68a270436112c512811d06f20b3c11f801509763c7a1bcc3791171112e10d8a1f11fa17ea11bc57f1d5a1a6a10dc2370f4a43a410d8575089508de513881314460d544ef859d144a16941d683ab074e26744da89cb085a08dc2db45a5944e0d544ef835913e216945a88c87141e094454f844a8b4b22f4513459d8ac215b61ac89f08ac309ac47e8d510ce63dcc2b0453b943a288469d8d528a6f0d4c4f8452f86a627c4404834b144a02fc4e5452783a2075471d433d8b26064a16dc2db0679139e2cd87ce85574b44735874717421ca43e284e711aa0aac01c4335866a07ac2bf801a889b113430d450d93be11bc1c741a991fa2884689874911362e1491187c303520bbc29b8028899717dc5f4426b84d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4d403c8a6b060a05340d985c3148e13bc30b8ab302b247420d9c5eb0926177430b84ee829b17ac2de8c6f0926291c2f1814d23a104d60398d6d009504c617482fb06b604c42f5837280e3154c038413185d20ff41ad834d053e0bec16b8353101a202c34a83730bf204c409a85b91fde01d40d981ed0036147c39d87d909b60d44687413586a60a7c17482d105f60d6c1b985f90262202c34a83fd05ae0cb42e283770e76146428f807924b604d21bbc29f065a17141a982e905a20bec1ad83730bf204c44058695101a0ff416b87370aa61f6403c81b703da006c26d8351230d0cb6196835a86e7203469185bd1a5e154c2a2873a865b203469143138bea170a17dc2d705a205847ce801b07fa3d02174c2e922ba0d6a174c2fb05d20a7c1a6835b0e8612542de85f91fde291c65042fb853e35b4189873d14d6197a174c2e905f60c4e2a985450e7d0bee14f82e91ada0d6c7778d230cbe1712174c5f50b810a7e1fc835b101a007c226829f0016147c1fb8c2b0e810b6e2f58796853f113481585211f3a189419a8dea853b203400f42998c5a442214bc80d003e01ac09942958b7a2e742e2427b901209ac334800b0cc610843f7898b0c3d09e619489f884d70674521426398f60b6a104c21d1e3d07de1158f6110520da40d2833083d71e3463041e189ce0bea0eec263041200445cc40bd959e02f400681dc83bf17a44a140978f9a1b2c2d8408989a6006a020cfb9094900563f48014807f1fbc00ac73d05a231ea005c00b1396005450f803f144a010451087490822261c0e68a1d012e14ec359841a8083002c4e5803f144a005450f8089017e27c40be8040813708ac72e4041807e2894646809b144e19d401f8a250016272c2088b25195e02fc4f888fd024e059c6788040813700fc512800b1396289c05f89f103c200fc5128a270fa6002c4e58411195e23f404d81f3024e1904353417d88a2335a04dca27164a09e2044c03f144a005450f800b1396022404d817d03ee289c29780bf13e2077c0f583590f4a09ec60641eb807e28944098a230016272c0fb8a270a5e277c04481df136a0ac40e0866311fa28843a4850118aa0fec09387890f0e059a0efc015143e002c4e5803f144a022405f89f102fa07ac0f2809b0e1a077c51087491136261c20083ff0ada4c9466086dc83bf005450f817d0e1a07dc00589cb007e28941358089144e1a4c05f89f1141e14bc0ef81eb0136198c1ac87a5212a372425f82511cd2143450083d7264a3324371841f1fbd07de3f8869502fa198c00a8a1f0fea07a63c0879a82fb002c4e5803f144a02fc4f88a1d011209ac47e835313be05f45138693141e1d943ac87e70eb2301c31e8641028e03d4416835b09023214112848f0a1d05f650e86630fea1e440f440898cc60224513869b0aae05f450e81e9807e289400589cb11fa1fe43fa8323017e1d943b18caf13e2049c0b381e1992e01020bec0890d3615fc00a8a1f013e401a044c015143e022452687b10f3600fc512800b139602fc50e8015143e02245268459061e00fc512800b139623f44f887590fce05f4510853b243a1ed41dd8787053105f616b8f7106b6352c875818f0a8e4412044c03f144a005450f800b13961a543dc8add029e14bc2bd8577017e27c40be808900b6289429d849b0fb105f62bd8015143e425410c92528113005450f89b50a5e00fc512800b139628741ac921d04f60df4510403f802a287c01f81f7141e202451381e1011207a40be869913be35444f8870d03be07ac04e880908420d6c26e8871262e4ac414a829708fd05f601f808903d2077c0f58015143e07dc50788091026002c45c89f108423d7c1a9817d06b60f7c26e8cb083d3005450f803f03ee283c404869b09be2472044ca1d002a287c01f81f7141e2024513800b13960a744da8a7b1cd628840f4869b09be15fc9298353011107a600a8a1f00160a74409803f03ee283c4048a2714f6108422781df03d23d7c1a9817d1cde0f7a14ec015143e00fc0fb8a0f1012289c0f088131446002c4e5829f0f02344c0ff89df074e35444f8842103220ba40ef829d06b50ba600a805b143d0a7e4048a2703c21fd214ec4dd0e0e2f7414f829c83ef00fc2e488090d2900fe0fb803f141e202451381e106a6005450f800b14f61fd458a82730f0210dc3838c191efd07de4ef800b1396204c51183a703c22024513885b007e283c63e8d5113e210843ed88fd175628840fb85a305d2287418986270fde41143a28195065a07cc35687c30f22059c0fc85c70b362f32196c063045a19241b686d1072e22d2189c3a710b631f47c586a90b12161c0b3815b112e0c4c0f98331045a3212189cb9b033e0daa174c015039a287a0fbc1e10016272c00a8809144e2eac510803f141e31f46a889f1084223f450083891e8a39640038a1d1ca6189c0fb416583e618c4356403f9012289c0f082e913be35444f8803f02c90ba6005880905d20cb20bec17d08fd0ba600a82a5143d078633188091b16078400a8a1f0016272c4098a23074e0ec41d989df136a2674139812520f2417c2f341e1802a287c33188091b1631640f040439f1a010a0f0c00b002a287c4048d8b144e19cc33a81e114420ba450e831313be1a64196c8b90a6d0c4e500800b139619cc33a88fd1ee6059c0af884f0626) (q (ReplayFast.packedGroup 6 0x676274819d139a13ae0d98809197a2752274c8e90366272458f8597101227540ec86091ef231546478a810fc604fc245853307ce14444538310833b09344e7880913aa06745ab83531389067640489d5036607648c587e3191e0bdc474819d024a04ac4c987ab0c8e198c526830f0ad10676474880913aa06cc647875f03b21f8c17b80f5114e227c1f381271502172409f804f053609447c0819d13562af42f3845b1b4e271c331851105fd015e13780568483165c12044e7949a04ac89e44df86be0ecc1e780bf134d136e2c7866f178a1a0434187d3057e059a034c7cd00d102e633280b880bb017c02e423b89ba08ea26cc66f0b69063e2f4818e800b1d2400244c380e64622260c5ff0cbd12be2ff865a894b17fc292400b8c46002a24ac61f001506060c0800a891f147400544858ca6002a241c619001505fe0bf800a8307060c00541898312002a238c64d001511be28b800a88d7194400544618d16002a22cc5210015114e343800a889f148c005442b8a36002a0f3c1b30539009601284dd1cf902e631480b8805b00b4242405d80ba079a015c02b0855095600882548007000c2b5444b874e3dca0d3c443034d01f6238807c88473eec2e3441f8c661502013c713004d106e4158de6881b0f8490643fd94c20a5a1fdc92705290fe603b878e87ef120c56b410d95b60432023c719008d00c6018852887e700c423543f18bee20c21efc71925bd0f161e5877c818f1c2c0634335878a0cd21edcd0b05f50f6632a8ed683af1db40eb43d58e5a0a521e7c5e504f10f0e8de8200873f49741234397a28209aa1cacb2d06090cd6092833487131874005437b8c42002a19ac273073e30dc26e9063066a179a1bcc62500150dde1d689a0803f007c76842dd803e0b72183c01f060d0dce00f869c86a3007c2bc4341803e35d2053c01f014d0cfe00f8db2865b007c8b14329803e41da189c01f23450c2e00f90fa860b007c4de42fb803e2432174c01f0bf90b6e00f8a3a8587007c1ef429f803e279a14ec01f101d0a5e00f8a40852b007c50b4247803e282211bc01f13a508be00f89a48417007c51a4201803e28b20ecc62d13a906762678c3681af141c304406b81562cea034c6b50d6e139201bc0370fc6226c5bd40218bee37f200fc80b03b20674100806b01ae091c010832907b220345ba801f00d23542035c19d078615344068b75168a007c005806b13fe297c502420183b208041a5880d003e01ac0108329017e271a100c1d90402035c406801f03b201ac4ff819d00421982100c22f101a007c035831883b30764405820104160d2c10585f5031f41b40c7420b841600846354201901606740108201128e0f641e78c8a8403202c2fa880d09d61b9a0ecc1d90786008419482011016084e1a588b883b31b6c010832901ae202c6a8819c83a708741b441b3806e002a0c7cb0b199a133c2988abc82031a5c315860e80e3177429885e2804301c4406801f00d20404010880b1cc606720b0c21314a904c641982c280e317bc40680710202007c035813110160c62098c0710042443c3bb801f0262002c0b08c1f036505860b0835306b6163458241318042063a038c071052e04c4038810100420d4c06b8159940e44dc50240718bd60d6c01284b31d6234b40ac8071101a074a038c07700e21c9a0e9c1010cbe0f6c40b41598bd60d6c25985c31a5a0d347f7410182b21d140e98101100233da0e9c159004234ec14e415983a604041a681590681074e406834d02b20404010801f0bea1c3c0ec87b31e520d6403b80732212015448981af0c4e074a0ecc01f191e002a0d9c5f91a09063e14c801e830b26441ba89b282b30fc4080414d93920dd44c94101820204c6035829c820308bc1a980d7026604044e389ff19c226c40108a07001639ac501883506ea2662080c80b09850086080880b033a1e2c406801f00d600846708cde8203203400f806b004233840058a05101606745b981010e12054c647874519ee124c1ad41018042203400f806b14060084406801f19c232f400540c5838a420c1ff4021804204c43c08359018a053408081850f5622040ce414d818a0a7c1fe814d0e8212540ac8d6d0a11056606283fd029a1d0424a85190a0e06cc1a6816f052a002c01086270cbe201c6c5860e829b0a7c06283fd029a35b45358745183e007a0a6c34d018a05342e285bd035a2e720a6c0c507e60d341ac802102620a7c25784b3029a01e418281590b823fbc53787d503b208dc0c74159818a0fcc14f85f9196a056211bcadd12d505663eb847e829b01cc406877e818b04c414f835b069a031439a83ff06163f0c541814d095e12cc3bf414d8b8a16f40dc8b9c818b0d6c0628159062612bc0a6807882b30a7c098835b036603141a68fef0bf2056411b82d105ae1ce403c84af0fb2202c2be8a6f0df21eea11bc3ff0e822adc24a85bc83670bec5384159998a04d63f68ce318f503162fa80c506b50086010835b0bd603162558d2c80430d6c1ac8135004201e416d80c5026212bc28c834d0fb213648fb8e6d1fde137400d812315660cfc11b40c5818a14648b34021826a17ac01085bd029b0d6c24a91ba80430a7c2f5813500421094168807706b629c432f402185a20ffc1ad91bb14e2125c01041358bd604c414f80710e6a40bc1a6835b07fe) (ReplayFast.packedGroup 6 0x12341d081ef039205b406785af0b2616440d983971c920cae10a8b3e86371aa40f7816d019e16bc2c88b430a29038e14f848d073e0c1c1d0858f0b5e38ec35480cf020a07bc1544035891a0c1c09b839f00a639a425f8bab05ba1364047858f0f163a8c3c980e311f600d44f189d90e2613fc24d8bc913d210843138629208a394c5bb82eb8306002a071ce691c76163c06d815f074e04444238ac725da038a047c39f060e12342c18b97011e02741a4854b00a60bac0f28c1100150bae24685c9063604148578f4906f5023e0478571073e160c5cb82eb060e1234029831b873e0e8460881b3072e19bc7c586ad0c4e07bc8ec837a811f0e7c2c18b9705d60c1c24683a10b920d2400d814f00ee152c0298345011e40cc27b8169151230441bd408f860e006c1a2848d00a60d242a585c9029e4b8c5cb83a10e320ad4199808f06561cfc16e880507123dec1cb42eb8b92041417583a707a638ea175c5c9020a2c7c71d42d380a612b40b180468517165c7d987d30d063f44751876a83631c7c14185a3036228c44eb829d22421d1c61888dd093600f41a589a91af627ac1458fb907ee35f450d85e915a62db462c428b8cc6316450d8665021e11c42e280cf1efa050c351828b0f9506c62d187850fee2eac33181d518b2434435987470d9e2f04555901505d60c6c3b7414586be073409e81b10512051445c8ec305a60a743a2833b229e270451c8a1b13523424595868917f61d2c35c92e908e2131c7a486f503eb19940fa433b87321fdc73190cf03aa480435c8a7516561e7c18f8471088e3ecc1c18b9e828b04f40d881cd09720514169ca3f24ea28520f5c33b021905160a28a39219e398a0a2c28903d60512144c35f07620e520f5c7951a11051676186b906be22e416989c1143626a40f58da70de64ba43e290a5021a0a240a242d38d7233a462b920b0e520b4c0ea831b0ac60b8c379844704be04c20d8c1cd05b6082c1358a57052904f62a6813d03623b9425c87190dc6087452580cf039a14dc1b6853285a70b4c731454d839a14dc2ad813d0e3212e4525854d101215844e789d70ad72c7c5a145618ac20ecc4d48ceb134115360e68537027a0b6c10582951012295c135453382820ca64e789d113ae295c4e4413d865204f414e43298e3212e4525413d8366073429b854d065204f42cb8a1509d6327c3ef4329839a14ca09ec329039a14dc0a0855b0a9a06cc2b5813d06a62a0405f89f68ad72b1450a89a3021e1f3c37685d4827b04f48d38c1f1d6d0ca60e685370282156c2a6856b045e0e942a98353065115ae0a083b323e6268c1a987491eea0f3a2b0c2950766266a2adc7190041154e38c813d1bf915360d98a19147a28dc2a0c597158914de38c85a88a6728cc3a483dc8a3f137424c451784e63dfa287c3a5045d125e24b8d3689d3198c24a40fd901209aa00fc01f04d60f9c4048296803f13a428b8247003e147c11b85330402143c07e87450a6e126c6e5453b869639f229bcbc9052914ce3a286270c7a49ec14b451f8a1e007c16d87f109d2080429982790a3e0d4c012c35b0e160092299c0830a1f0b6c3a284e9003e143c48b451d895a01240b1c1fd02c5143e100870d0dba084e07984ad053e10f41ad8278803f1d1427482010a2e084c287801f0a3a10843f7848508d601e412185318e321b7a28ec51705b6091c105801f069a08dc14b85250eaa1d5c17d9025024e3db45ec8c970886059a160ca65053d007e13c85170a1e0b6c00f824704162b142ca859319d23db433986750d7210fc125835110ea0b045cc450f85b6082c28782468427084c13c8353060a0b6c298820a84270c1416d820b0a621fc410945178a2e1472298cc53053d04c618d81308a2f13a410087450a2e10843f784710a5f19a40e68e628a53082c16d830521de14961a9829e8a2f0b6c27482010e8a145c2138cdd04f21fbc57784bb0b8a142423790570a47387c14f45178a2e0b6a290c70d19b1145e6ec84708727121428b42c98bd212e46ea82c91a5a32fc5348077098104b66f985e1072604b228fc373175609aa28ec3e7052d146e28383888a2f11ac03c450f8b222b12229c46108a6006a1d7c3af045d143631f86d889d31b1427440958bda179c52384dd012914261c491cb001514067138c5f245a1252277c5f7163900c6069803089d728543a48a1889d30b6c3a3820087cf1d2416d430f869605020cec66303390986106805309f2272210ac4c903b3228445281a324ce055a0cec6330b2240720bac6dd0dca1c644954141901227540d98c8f0ebe07643f182f709d217240ce89c311d204fc0ba866b0282264c1878127042a18c44508167060e1abc3de820d139e098414d430f8282264c0ba8663101227540d981d9231613a45ab89c508a2095e40283930f5505060ba86631012275411b81b303b21f8c647874509d62734274819d13860eb410a81a503422fc40a089c7020a497c5a04215836605d4335880903b204fc4ea8c8f0ebe1f8c17b918b09d627340ce89c311d20f9c093841902ce0e2c128826104ae273c4d587a51b9105d60d9880903b208dc09f89d5191e1d7c3f182f70e8a462c27589cd09d206744e188e918aa1aa41f3812701ea10640ba815b0c620c3c1d68a4d0716098412b89cf1356085466b4175836607040ba87ab1b21))) (q (q (ReplayFast.packedGroup 6 0xe1c221844502ca174c3f082f31c2903a607482dd060e00041d3814113ae00141e1891717560e1458f820d166a273a074c30700020e9c535806703fa0fc41cf80e90236121407189c482370c1c0a089d7000229945a88e99041a0f52074c14113ae35fc4e7871304c1038e0c18359037e03a4008c44f0015001608d80050ed20042056c70d00a6236411c92e30036031c6258162802300041d3814105390016002800102360e9c0a08e8e800b0c1c002839f027a00141cf811b091a0c1c1f88f36800b000408d83a711d20c1c0a089d70e8a0a0c0028f370ed2065407189d4800b0c1c38c800102360e9c18385a3091a00141d0801107aa05b410681fb03fa02b44e74011823600041d381410022275a0b6c5f100a605240f6816d00360ef40dc87b68237046c14e811b072e1da416e8001084e1fa40e441ed824605220e4ce1f0fea09ec13c41498be2230208dc8090e8a046a08fc0530e32258a002c745000a20240008141074e046e14b8c8f036500163a28001060e0e5c0028237074a08bc38c829d0ed20b74213802d01ef204414a402d80a6027c10684d30be2047c28183390b061f1a002c00500020e9c2468745060e0fc41cf802d0ed22ec44ea402d891a001418381fd00020e9c1cb874505ba4bdc218802d06720cec4e7820d10222722002c001074e12341cb8307160e3cdc4ea82dd000a273c386805307be011c43e807881c71f8403687c519e20bbc21a407b9ca60e242158aee80b3060c24a40218cea19cc3f987c905e23b641fa825c80030a7c24683070742014c071802113c61c4c000805908e601ea000c29f091a0c1c01089e3041a0f4c1ea871301c600041cb89c307660f7c0e6839f011e13343fa86a91cb21e4c3c880f6811f10c4024402181c60a7c2468001072e0c1c4e1878b011e0f0c38c8021073e337408d83d5244e0edc4ec842113d1046e246830700a60e842f880d5015a06e429640d5824607ec06a881b08c207b2047c6e911da1b143588bfd15de040c4ed83d9011d040e3c586f10f9e2d0c2c9858f0b2a159c33a821481c70a7c2468001072e0c1c02980e303f607f4081820d0be2278c3c580ad07862ff435881490392126c37884bf023613f20e4c001053e12341838103041a038c0fd81fd13c60e5c3c580ad17fa0f0c0e4834513b5072614f848d060e040c10689e301c607ec0fe8001072e1e2c05683c30d62172447689c303921b4c81e863f06ca089419882a7859a16c208dc11b06910526000829f091a0c1c081820d01c607ec0fe89e3072e1e2c05683c30be2172402984d3054e13f45cb85710bbe05247cb839f1afe07243138388854f000414f848d060e040c10680e303f607f44f183970f1602b45fe83c309360a9c1a2c0ed25e240f2153c29f091a038c0fe8001072e040c183820d13c607ec3c580ad054e01e4171855707861ac42e488ed073e12f40e482bf09023c9c37842a789a6027c24685f1060e014c2c58d4709fa2ddc2a78d7f08a60e22056c48d0be20c1c02983a10e32011c76d80ad097e006c1a28f190569040e14f848d07a60f5407181fd03f607bc0008397060e014c1d088110d521ab416e86270b062d0c4f1871311b2006c26a90450a0617dc26640e380020e5c02c89e30f16484c000805907622ff4071829f091a0c1c02983a10be223040b68103077a375463d8303086e0a9a1dec6ef07790a9e14f8001072e12a4246410387420a7c246830700a617c40b688c1000201641d88bfd01c60e5c1538079060610dc08184a981da245c16e4103820612f2153c4b509521bbc15343b180b2038c14f848d060e014c1d08719008e1edc1d885f1118202b484443b180020e5c4f1808f87a62d0a02cc29f091a0c1c10683d307aa023c25f80590bae17dc60e408f853e1234183820d0e26014c1d0808f0bee32cc04e8c74811f000414f848d060e08341cb83d50e26014c1d0839f2196023c2638e8481c70a7c2468001072e0c1c02983a107e20e7c07183b10e2608341ea90cb00b2023c74284bf098f13fc082849b1c820aa21d8c001053e123418383f1072e0f0c02983a113c62ff4289878b167e121425f9213063717c40b68a8900162ddc5cb84fc81c70a7c246830700020e5c02983a10e321edc18d80e313c6047c3c583390f92160c1d883d50be22304281812301110ec614f848d060e0fc41cf89c300020e5c3c58cdd14ae0edc16e89e9090a394a071c29f091a0c1c1f88001072e014c1d0820d04720f5404780c701d2058c0718c4b1022006c16e905b06f7116439d431b853e12341838001072e014c1d08745005a0ce419d89e304720c6a19dc78b0f890c6e14f848d060e0fc4029820d07aa0f4c865808f018e304c0b1402d87420c1c24680530e321edc1cb811f053a08343b483d50023204416e4001853e12340d9880913d218b418d81fd060e23b44e18c0707860f7c2a98079073e14ac2c8862d180e028481285ad00ca000444e80bf094e16bc008802c863720240d980e3060e27a4316831b0aa6301c1e1431b836627a431680cf073e16442d740e3860e0e8467785f70be20e7c1ea83d30c52038a0e4c6b1091a0f542f8830700a623b44e183a125a2395418d81c90d5e160c2ae8589067603841b2857300ca1b4c3de88a50942132459e433b8b5e16cc2c8849b036613f465b83968393) (ReplayFast.packedGroup 6 0xc864cb837513dd0c2625287428607002c71384948503142428085bc84eb19943348a1a84d3198c28d423588561422108c6630bce076e05881db0b1900d61c18001085a00d43f741ed83aa409a0f2cc2f0a4212ec63d90e6835b09a437241818cd6059a0bfc77b00f231ec2e081b90fdd01d60bf866900e905fe38f8e6280eb06cc135846b0e3e2eac62b8663086e0e242a3846f16561fbc13c842d1c3e22e4901829e80cf01dc03a904514d61084033416d95de025632a84ee80972bec238804b15de108421887f90fee2c543318389092a150c2158bd30b7a17141cc80950251012e02587f882c312ac2dd414980162a8c1ff412d88e24114175844f0501012e57d86630cde012a094c9171429012e23887ef092a0e2409490450ee21164227873302fe06b40c0804b0036171476084e309e2445c13a87048253141c62b81cd18b243445e08a1482371c2c26b8e7c81d308bc7068236813f09ac38584d70e0608443cd83330f02007c0b08bb1052e027c14f88ad14ca1fd43fb824304f219a421b80490842060c1ff409f89ae1e6c3c0812914f902662158740806b026418283a9069e08bc18485b6805b113c39d400583f607b2000c001006a0014135802d03660a5c1cf8633046e2fc41b187e2805b03a418385f7070200d4002826b0366000408d4027805a05b2002c0010fe20a72000c00502922bbc3f78035060e03a40138809072e11c433486270002027c14a85971e960c846a8843704f22fd409a409f841a03b4731402790120e5c1cf83450786052401a830701d2001402983a103ca121403c8347004e08342f8830307f208d404f86630259027e1838149090a01e41d080e900a60d1c1a28027041a0c0c2f880d5000a1fc401a83210682027c550801a804f0c1c0a4848500f20d1c3f8834515de03a40028053006a0e841b983212546009c1a0830306932a84130409f890a01e404f8260804f014c38988d900be3a1c00d8027188d07962c884af1b4207f40dd820b055208340f2434582922bbc01a830701d200141d083df00f207f43f78485037633bc15485f103cb04147a482948293079403a8035060e03a400283a1068a05241b94345806a0794002880916560d020a4c3d9029211dc3f74303999e4af20a4c5f100a62eb40a441e590120e5c01a8307000a1954235854b0a9e0e7c2c881e504163684651820083cb00d4334839f01d20c1c0298713041a13fc764829480cf017c2158e3700160e240f2806684c30b448dd844d090644120f1c1e502fe078c1c4830304c10cee31f863b082e0544443431b8c7621842d942d785ae1eb439e430d99e21fd419787f685e302ec30842dd8f26207216accf1192e20743fa40e399e2325c3fa879103f1017e3d3837a806b00041d38141053a038c00083a70282275c074803500be29945a88e8f01da0f5202fc9d70fb6017c4438cf1192e2c940aa4035860e00041d3814113ae03a416a839f041a00d202fc41300be105216ac0e300020e9c0a089d7139e3a6416a83c31df60e9c59a8b3f0b96384c1c2805d08261fec44185670cea056a16ac001074e050414e82f105ba0c3416a807900020e9c0a089d71d32038c2008e5319ba121216ac001074e05044eb8e99139e0c6c16a82dc863700041d3814113ae3a644e788e91972384c01487f7138a0e1422283590de61bdc305815f0d7612fc0c980b50962146424c430d860e00041d3814113ae3a640718401000a0d1c121830d05e20b741688a6513890bc600083a70282275c74c89cf05ab43f41c287f684c310ac03c40e380020e9c0a089d704c23a6416a826101c60c1c00083a7000a03a40a089d700a60fc42fb820d13922d444e287811d1e1cf439d82d1172e01e42a1850485ab098400083a7060e05044eb87131d3109860718001074e05044eb800514ca271413089d508421fbc13dccdd08e1098600083a7060e05044eb82830fc61fdc3fa869f0041038e00083a7060e05044eb80e901c63a64106827a81c70b5400083a704c227540a089d714ca2714210800501d2337418d82f10306121424a80e30cc60c865d582dc85e301e400083a7060e05044eb8a65138a10841d08c4306050b5600083a70282275c66e80e9000a00041d3826113aa05044eb8a65138a07f416a827b05e201e418dc46b16550bc6074830707be0e8418380e900020e9c23e8053041a0ad44e78ba717210b5613d85c900020e9c0a089d719e22c9464b815f158e0b544e78e990fee0e1414d42d58e260c1a13dc001074e05044eb839f006b272458f8e85006a0e1c3fd42619ea20e7a002c00501d30004246850f046d019e00d82d51a950016033880901d2001403381b302370f0c65e829680cf0e5c0748237000a0f0c183811b00ce0b7419f87cf1bb21d1413082470bee11c4683426185f6163c2ca8593052a08341058287207a1b445e08225078e00e2033c307000200141e180e9072e046c11b83a114d6019c1f8839f04f61214130427b85f61d142c886690c523684105820d052a395454883210f9d09861f881fd00a6038c13085f102920c6c88d85db0929098613c825d96a20a520b1c1fd090a038a08dc297046e0bec3a287650fc22ec43b18caf00ca0d8444e8c8481d304dc00283c30e8a000418383a70282275c47480e913aa343410689c9163e301c3fc86430c82)) (q (ReplayFast.packedGroup 6 0x280c4e389b11332402c2ac88df164a0b540ad808d857207da028c051010311c40bf4051869a01342d1842107c219f43fc87d3007e1d140288081132a277437a844681030b540c28897029a02044cf8375142102061158e291f723212028c34d03710136077808d0102487c33786690cc605740268269028601441554143a43e19cc33a86690732315c1628a650496279443a803880a31c545d28e91090a11ac02883c481df050c046804d010219a41bb853307a6489c709878101de433a1bbc08d02860204334804d050609945aa86750ce60f241f682c50762384c1bb43ed93b627b47098a04879319cc33a8b550aae0b1470b815f02aa21bc42c804307632784186c41513c5010e7098c871bba10f402142c596aa27cc4ec899713ea1e2c2e5903900ba0f4428683b082870204026808d028615342999227081a1e04077426581de158c3d484528287302c2a6920d0c520ba428c8713126e2772046c34d009b02041ed808d04ca487c0ae85090cc619bc334826902860134155c533142a387c1e94143a43e19a41cc8c670ace29940a182ab13c50996046808100020f84099817b0cde09941ea8a1502624342132c081011a0f84099817b0ce6150c1328e8f139a27444e1932f007221d418642658102000404683e1026605ec331854307b6013463381430262065e0818a2882631d1c3da8130828728ac20a8a32809b000438984d71d22041405883790a0e1a34026814317823a2c4cf414393460f240a1417b87b600043ed8bab13ca268c4e8885b16f22f8495b82f3067615a2046c08100020a0c2a5808d0a66385c91388fb164a1e2c0af886f158e05ec58f90d10cde0f4c3f989ff07162abc132417b8a32276c4e1899513ba432c58684331fa10236040800107b6152c20d871f0aa6198c33a86730aae158c2b38e17035202340aa8e2102de216424a817b0c4e3952046c00107b6159c33986751c2e06a40468879032e45b420a8a6513c5065e3f9878b032e0fb45148403155e0b122b3c9f3082a27d22b1cba51d22016c0588c5b0abb113c1bc455793b627b4709821b1409154e2a5854c883719a420d854da41a1fd43c0853e8a9702041f081330692150e3148669119e01fc3fa885505b914fe3898b3081df03bc29ac02d161514ce9008b088a57489c88a840c8a333544584423b889e08ec24c434982fe12142358a6b00f20b441a4417f88424114175844f06b504b68db84dd00e10206096817f08e2020414085e909d314ac90f408182fe11c4096851909d20204295c3d30a564802040c471241a1fd4033878115de41140b087131876020402d44e98bd20abc2e0920d148e13a228cc42d208a03ec6b98b0a82ff04b40bf841b99ba2bec3c587f30a3227844ee859705161ad43e7417f825a05fc157c713083505fe334920c825b0d34096817f08e22cac640835b09563fbc2e2417f87c2168c0bf8cdd15f60f543f981e1055d05fe2f483d902fe01cc0d7835a86cb17a41b1412d884204b40dc8cdd15f61e043f983650f16284c2cb8fec86cb0d6c2688b8e837317a41b281b88a5710f4025451b85721b3a28ccd5106410e5692583948a2b26846d0899e8907120c501450f841a267a0bbc59102ee041c06980c08a1327444e18e1f138914164dd8e1f135906a64e789c3174e3a643798ae3168607540d445018fb60364352836b05e6105a241ca07138e04cc85d4269940e2d9448b4113975609a45e0406982260ef41d487cf155e1ad4034822d0eba0da41b686a50daa100c2d581930906215c455867701e113f62c88cc2822304447a944f79fde30da041c083243227cc6028c3089cf28145628a0689c71af426cc1a3058d134e05c8ba2899b068c263c2c7097b19ac1b386a8858f21340b381171dc1097e1288836841f097c163820e89630ef455f83c285c3180430386051772000c080428588b60b843e741b58c5204fc2d686651ef210cc0da82848953326c29a41818cce0602241ce550b2216b42508f110cf201fa23ec4f9143511ce3588bd9155e1f3c1738166836b18ec0da407f8b2201fa237ccdb06b50f0e1e186b3155e0b343e744318d661d4c218407f8b5e01fc75a443184521b42212c2e70f9d0f0e3a883c2882b1ac408140e39c1a038c35443db87b623a2209cf25151d00e65d0803917810ffe6ec89d087f3059c1fac27d05ce4b5a1eace8f163e1fd21e3c3bd07520f0e3da80f4877b164431a92d2876f450c4fa426f8f123a8c137815f03462b1c0888f250ba90ec60b3815b024e0cc4251903c82632abc0984011802230da1d4c5911b450e9615c87ce80b3016458341319756245c3c2901503aa04c21d0ca071ef627fa1cfc83918f60e5e3b487ef0802400c25d85c5019e06b21c8c4e70bc1088e1b8817310ee088c0a34323870a45e2172c7fd261500be112802e855f284447c8e43142a42e43e78c311be201042cf822505c901ae22d87cf0b3e085403541ed986e05862278160807f1fd43c0803e83c30c8c3f98597169207b4340815f158e0e447e886e90dd643641578f1103c10e46007848b07210e1e0d28368870b0d5429f437b8bba13748db436599ba1e0400a43638b7a12ac1ad436183062c1a0dcc5c106c206e42128b8104c50d868228359068b01cc131433395421292098c131155508d632a8281046a1702140c2810b81) (ReplayFast.packedGroup 6 0x9a428480830506010c4f289d91c420f0a026c4e908e217b4140402b802a000457c802b009a27644e189db1c42385c47d8b25155e09f4201822d06d101360158007026e00540008af90fb6013445c9145225e26bc4e28f951c321a946d292d700dd013600a800100560134141804395f22c9467888df02b6059c0af888310aa21bc02189c5012627b2026c66915f6354403f8b648057000400a8007026e2c9402688b913b226bc01589c4809b03b4025804d08e2018c21e83d300a1018e076804b009a11c49008051a41a019c57783f1208901360008b2515f219a43e98b43009a27644ee88fb0b2e2d240af87cf158e3c92026c66905aa10f44f7859702220e9200ac007001200540268a2b13c230844808007026e00044e68051136e1fd40d386630cde19d433990d102ce057c34490ef109e28a40318483057e395408b838f04a60fd2031c5ed06f501465158c21026e3374031813317564344480850f18ce065a026c015000e04dc026800907c200040288483021a0234062410d80020ffc03f84b113c9014600083e10b4601440868471022627944e88b250055043600083ff0cfa39ac01589e4809b001c004801507c2001c000804d00c604cc08689e50262270a086c3e1009a018c099808d95f22c946788c9702b6055c0b38883115e024c01c89d080c711c42fb8362809b0fbc3348cdd15f62eac10681e1142900561a6806313c201344db83ab12020f840038137139a005404080a9017a280c51481890f162a2c65c825b0f9a1aec2a88443088a182c96b84d902b6220c280401587c2005403f8a02802b33743c0801480c7018c1a6800080c70f84003834d15f2018c0468081015202f418689da811b19f43348afb0fa6111c0e88f4913ba03b44ed86290575018e003804d07c204dc0468081015202f403140ef830a26aa031caf9164a33c464b806302b6059c0d48883012502f65358b2b00be11ac1308078815310840b14093955e0b9c96b87cf0a020ae2046c3e1026e19f466e807f0f020054031c9b10056271a00ac66906b2108401f80150ee202a2015ccf10fb62ffc115882902b63e540d28883082e0bbc031802a809b0d2400383e10cfa0134289866915f61f4c22381d1041a3d244ee404d86920f84003807f009a04ca03fc66900fd013621080810cd200fc1f88a6a800f001c046815d000e023490f8b250cd201344f289d9122e00e443a824a809b001c046804d1af6487c33a866f0cd22c946788157115e00e44fb80ef04362852046c007009a023404989e113e610f45718a291aa22bec03890d081270134003808d017a23b44ec89951c2e23ec592815b02be2b1c08689db02860f4c04989dd21964adc5a18fd10662104a0a1cb2511f6385c0af8ac702ce26544d688ed0b92050c334807113c61e2c5718b3504aa38cc02e82e70a1a085a0a1c40d00e216443148ddf1e2216b406983570325043605e804d000e276459288fb1c2e059c0ad899511da0234216818f07a6277408684710fde41143a2877101f635042e2847b093606fc367851b02de1f34769811582120302086c24f0b2e3d241988f1102120434219851a817b01346bd8007011a045476181430a66489c6438ddd087a2d4447d80bd05ba2ca408389b30572094c21241439af63b0c2e481430cd219d433980710aae0b1470b8e13190e377421e8a65017a059c4dc8253020e0b9c1d241439816354403f920d00e32c2c5c6844f09ba147c278807080ff18a464b82d510aa01fa08ac04d1af6001c0468cf100962c9464b843d02ce23c44d78997031e48044f78d7d179a34442cc859b028502366bd88b913e623c44e289d9135e265c60281150ab22c94678815b011a059a003c34d000d050e12981a281df0e64633926e80a326ec5d58bc117422c9433490fe800f0134003805113c203164f2924f13850146026800707c235ec028848307b605ec33a8673018a3084515899f139a26dc3fb80df0d12110c79083f8818b031474791cd13a244e44d58b4f19e21ca4368872b086208842e740c5826226ec0e589a280a3013400384211af6012c06283d507b63f3c02884710fde044c3a289bb134628547b0866f0f9a2f32062c0c5184233742388364818b012c21b842115f2014423887ef02261d146408149137627447148a471779014622284430cd20ffc33e8cdd17560b540ad891f137620a432581f6800f0d3402680510322001c02680510cde031458f90d113fe26cc0e5899a818b001c0268669058635ec76183e10fb603bc0a1899f139a26dc0628b0117c228a4179849d0299050e0778007009a19a41618d7b0286264c4c8822b018a386428a414381de001c02686690ce60b0c6bd8ec319e2050c0e580c50351050e003804d0cea19a41618d7b1d8626ac23980c5137103be003804d00a219a416189b1018a3274502847917bd014600386690101001e1a68051009a35ec761819101de050c0dc899b133e163c64b800683733d144d989c9039628420c8c9e113b6270c4ca89ad01be20a20a1c04d00a235ec210814301dd0626514878b2231061674c8bdf139d053619d8b7c818b10846bd8191025a0d640628d1f0f521ffc22981890aba0d6a0a1c2c31af63b0c1ac87f50ff22d0c5928781086e031474681a9137228a41159303134103167f28327227e0312077cfd71d86)))) (q (q (q (ReplayFast.packedGroup 6 0x265c4e289d90c4e022489783b70f16096c37987cd16f9024e130845909850236729817f08020632044c8b900f6063489789c5132e10045f080df0107394c10e86270abe3c7a03dc17f090a02f2021c0070072005445c86690fea1e0441f851300fe327201cc00706fe001c01c8043039a05141944043800e010c2388d928087010c01c83ee808707340034039800e1da40218039097205d439e87811a9a3374238807a8087001c3b48d930972077c1ec860308e2195c0ba8fef066500e63f58006802b001c24f8283000e1b143ed801507b600e404180430cd219bc33a867307a62c7c50a899b13fe04a42218e1f0f0a037c458930302b6055c1798863115e0cec11885b30d820814941873080b31fa402c4083807201ce09e8006807300540038023007201cc1a4852b0a6501ce33484fd16863fb201cc0230ed21c34290803900a30e4c0478e5280731da43348cdd09fa1e0439d8cc90a0e2bbc3ce860880471da40514015800e0054011803907de010c331804d00a21422026c04b009a090c1c94051802a00e40218663004600041f78399000e014410e82430726012c1348be1132a29944cb4051802a00e4021802300020f6c1cc8283000e315c01085890e321b7c3a28b070f8a065418a843505da31a2026c04b0fd214c2025c421092a0d843f74023802a00e401186690087487c6b2817b0265008e01c8001000e1c3400a804304860e4c02589c30a12271c7478a6508422cac1ad817b160e008c26e82108097001c021821d06d20db420080cf0fde2c1c3b981db1d22198c23088f7243e125c17540438dbe1b8c3ba8b0707260c0c058818324423a42020c66919ba35940bd9312807303340034015800e005406680390082087412180428073270c4e38e9914ca00e2021c001000e0da41b68401034a394c313839319ba19a428980e3193901060038719256100563b4870d185e14840f292b1043a005400089c3138e086c01cc07f0692271200ac6c90802394c2a78079090a07a466e400d8e260482003c00706960032008c78119b9003e21680fb08e24112006c007001a003c0088c2114560d4c4f988b901e628a40288125063a337422991fb0bcd0046007800d000e0e0c00888b9050603cc1cc8c67002a337470b88fb164a398c0af81570cde433c43788af142a077459a4015824a0c7466e84531e150046007800700220d4c03992188023003c003800d00220e6400a87f5002f198c785920080230d4c19a89f724022eaa007c007001a003c00a89f3117203cc5148b430cc63c2c868400f801a001c1a9800f0022005c45c4005824a2d1c002831d0111005e079813707062d5470b88fb164a00e400b80410cde433c32c810280832d0c06d8a1280733c2c3318125063a1fd43c08385168d005e5928e1711f6057c5638c9d140a11e43fa8ac1167d00460078007001a0d4c47889ed0ace27b4592813707061ba4738920113de1fe43e9852701b5003e003800d06a604dc1c180ed164a012c21b80111172385c47d80170bee0fc40078471046a00ae5779044801f3374334878b14263d24145800f09c1005e1398517186e2b4482d832322f20b2c2498c7b20e1004600680ed0096001c1a98b2507820e0c3ed88f1138a48044f78b430fa627d422380111c021a0c144914519ce1f3427d86d08023005c238806720ae0d54577844f00220e240d581e31076053a00bccdd16921e0425f9178801b001c1c180410056267c4e68a0301060ecc06f890112e6385c47d8b2502ce056c0af8b7917c22194411884f080608c426d800d0232005a015c0410056001c1c18353164a013470b88fb02ce056c43a80c5011a010c1d988e113460f1c01c408d91f62c9470b816710ea2be40498e21011a0f0c4d140c593a20ffc01c4093940e4c4c66e8038809b0f3c4fb904302622712015c041000e00ac45c8353072a4514897899717c22712015c007008203cc5aa802b0086024c1d984151341010e4cc83b3138d00ae0038041164a0d4c0798b5505060e0c0218675009a385c015809308e602344d04093939e2e9c081408d9c42037c5bc840304e100ae4cc89c7140a2e54015404d8ace27b2021cb2501e61fd43fc8b431d323274021824b1342037c55782e716fa16c457887ce80830104003804d1172020e1a989f2809b0104003804d1452018c028c78b24fd010600a804100a2486445c8073a28a30c2028c041000e012c21b804d1cc60fbc33784710226014450a4041800e01041ca804d00c615842b589ce80c717a41aa826300e606bc61b404d81e6001a020c015000e0e0c0258b25008222e44d7899700c60edc12c804d1685018e592804b000e0e0c031920113de1f4c22386f503d9018e62c8ad3073623ca020c04b086e00542d1800701e60144141804300822684675899a8083385c59288fb02b6092c57c80410fea2c7c01090cf172a4b440f94041912e2be43f9878b1d32284c5ca833100c60d5c02040638d9e146c3e680d11d660452028c5e924060d541a281ae80872c941c1804313ea2cd45a1831f009b19d42234043886e0e0c0ff8517240230dc09787d30382111a015ce1725a21ac45718b350f3e085c22087af0eb62e4a00ac353000f001c004802b13c200544f9843d00022b8c514821b21a23542015c00700120054003800115f200ac90f8669009a) (ReplayFast.packedGroup 6 0x1c4eb8001122a1f6c00b89c1117208ac4148369034a011c50683a90d4a01ba023c00713ae005c4e08829000208ac1b481a5026e24542d180ed143609d42cb8ed30f9e3c4407286b502f1005e38f800713ae27ac0008915002e28342c88ddf0c52036425e813f008e01a450d4047826e24542e4820d058e13b451c401787ae001c0768a1b04ea3d2408283f10bee014c0b581ef08ee2f8a00ac0071462275c4f589a9002a005c4e0914f039602045064017802a001c4d48a3113ae27ac0008915069227f45ca8017141a22c406f8be108063b1c04b8043014e1b3c01084a10946286c1ce864509c9010e06f85a71ec900862b1871309ae118447b4017800e275c5188001135200541a489fd172a0a0c4f5891508e2005c50d8ddb021e10ec21c838f0042010c51c80a701ce0cc2021c6e900ce118c5778bbb172500862cd80d11dba0f940604017855e0f640c380a6802b001c4d48a3113ae00044f583751c1a286c50680151382453c2f4812d074628e200ac007143628c448a82af07b228e40538aef0d621d143f78627097a04fc0354007800e0d2c00a8009000f008400a800706a6010c45c801717562d0c90c83b70ed2372c2568c368087001c0108043010600541ef80f3072601cc20e87f50cc619bc78589ff219e285447c80e28043011c45c8051002a001c0109111243e152490040218106011c45c80510086005400380590c4e0e4c171800107b6040c5d58811018a00844e189ab163e43bc2a489ce8043233c5928811122e2eac09b80211caa033408683d3057642942a489e2821b2c9467882c703e6038496b8f2105cd0316062854913fd00864088917175626b44d889b3004233c40f9854925ae26e41e88a74820700041ed89e513a226ec5038e55020619bc33a8673142a15241cc926f14661aec12d81d90535040e35386a910b60d9c2b281f280b310840418047117201440008043002a001c3ed8b2b160e01640ca81fd030624244e889bb140e06fc067836b06da3c84113833b082e39542d7833d110903366e786af0aca07e2023c0510106010c00a800707be0e4c066921f0cc619bc08185f1092a0e245448b970a5a011c08f410393ba285470f89ee819b010c00a800707be0e4c029871907ae0144000842116562c1c0fe81830f6e06fc067805913a20db410e82b7056611b410c8cf280b32eac331805880a3001c02180930ed20004041801500a222e489789af138a23c44ec80cb1ca6189c72a80cd076e1e2c12d855117be2a2c37b86bb088a2c9410a40cd9b96126c2a490c8819710045778369096e0822049c76902fe0e4c235809280a30f7c38c805081670e4c7294083802a001c02184711df901fe23880231ca62bbc25d842b0089010e04180b300860d4c08140438166010c04188b90cd22eac4f2807f140d02ce0418007016619a40578b4306a60eda059c043010622e400380af0cd22d0c4f1807f140902be3b4870b107e372c95887a7096e12b449584a50e81020e0418043002a001c1f7866900a61c6410683a109f22eac50a4083800e1da400a83df0e32014c63986dd0a3a12b40654043819a010c0038769010500e6011813c802b00541a58039002a001c05780b311720d4c086870b186e12b422f41039bb24862059c0af007200541c180070506107405980f306a6040c47489c713a2038c4e74103821a044c08a83b316f2315c201840507c6110421f8be115aa2c9413e8217040e040c71c8a32822b23844d180e31341044e5038a0518ae139c5a18441087e19bc339815521fa16843d7410d93ee23c44f689f501c71ae408140b3800e0054057841d19b902be01c8015000e1b143b480b306a6036c1ca88b9225e27144cb89af01be3c8405783b70f160c6c0718e530c4e16cc72a8b7d090e0fca071c40115de12dc0d640af8e1602bc95840db8e324ac4121805081332bbc2178475013210ac16c9263055902ce0038039002a0e0c05988b90cd21fd43e987f916861e0415d86291b8902ce0038769002a1c6495886dd048612dc256808f0092394c0db835305f2498c059833280e70d4c3b48e5315de10bc234920306aa1832021c04300e5033629780068087001c3b4802306fe010c49580cd013211c43d140cd800e1da4011837f0107010c49580110e79010e25c8f1e8083037c45893030802020a00ac007002a35ec01c8ec30082010c1a6921f04d22c943378675019a02341cc911118ae385c282824b14ca056c4ca89e313ca369c34482e70a1a0b3a066c2ab243d02361a7811a8087010421680071ca6010c044c39312ae4d5a021c007008219a45a1834d07d61c2c8594041807200546bd8ec3000e1f6c45c80430082023433186750ce6022433783d302522c7c4f78a15133626cc4ff84430fe6037c45893030d123c8402c8167043a0cec1738e4e811300e400a88b90086023433986750cc601040038089073244440258627018a03344e189cf13a21ae407740cd9af63b0c72a80cd17d6278c4f289ad0b2603ac87e40cd8d8a03344d192f51341033606f8b7d0b660c6c2c984a719e21dba062c15913b502365d5817b140d02260218039002a22e46bd8ec3000e009490f8509225e27644cb89af164a19d45f08cf102ce089c10f83f48083010c01c80408087005401c88b9000e1da40218d7b011a0e4c2358093135e)) (q (ReplayFast.packedGroup 6 0x16443148ddf0b5a126c0188a3904b643bc51f8f1f043a0a3c00489a902760e3a018ca0d069e164436286e9036a046c50d402b802a127c0054017802a0dfc005401580160d2c0038a31001627ac00b89c10056005451c80a70d6243bc3a28bdf147e1e0429a40158056001c00a8a0d146227ac00b89c10756002c48a8009135200c451f91210d6630c446e875108621284110803d0b920d344fe8faf18ba0b9c1b788bb08324adc7418684807b28c41108a0d122a286c1ce86450a1a1392018c007001600244d486e9005600545068a3113d6005c4e083ab122a01c450d839d0c8a3d140878a8d1b4a14343368f3d1dc2057c17a8ac704523c9465d402b800e00545068a3113d6005c4e083ab001624542c886291bbe0ea42d6813f001212844d4850d01a60dbc618802b1472029c2e583430eba19ac2b4402b93d626a450685910a1a18a409f89c114621ba43638f11097a00c425485d8802b001c00b89c1001610b41af801508e21fbc3a280a70dd206c451f81612081005e003800b085a005c01e802b090a11ac1e28b0b00123f5201ec42d08e200ae38a87ef0e8a029a00bc00b000e27ac5188915002a28342c886291bbe16b42508009027e0d344d480ff13fa034c1ba8f110346286c3638419014e17341c54015800e27ac0058015007a002a00ac9a906ea063c50d400b80160054003804280170054005800701e628e400b803900560f7c0028393073a01cc5628a3e8057001c0058015002e275c0798a39007228341a989fd122a26a406d83b301be2f845bc8a3f1a123884562831b05e629d407a82030599005e00389d70016005438c8039141a16443148b7d1352014c002847c802b002c00389d7122a27ac0008015147e00ac0208017138222e48a790ef14720734506870b008a033c2378421160e1fa40fe8183037d01163ed836d06d60874113833b0abe1b8a00bc0410056001c00a8a3f13d6002c4eb83d7002e28e46848a7504a20f7c38c805307260acc15a821d06723c547ca4017800e275c00b8a0d00560f5c0208015147e27ac00589150dd21c341ef8053041a012404783930472236450d839d0c8a06540fe87ef0e8a02b404e804513fa2e8c23387990e4609bc23f83390f8e160c2c480c7016a13ca022c2eb0aee012a020c02b026e001c00a8a3f13ae27ac000800b0d8a010400b89c121de073451c4041922a28342c88ddf0c5203646f887230f9e068c05c813f098d00ae0038015147e27ac005802b138243bc06e8a388057001c4eb89a9002a27ac00586c5122a0a0c00b8a0d1162037c98182f301ba28e46848cb9063608c44318869059a4b5c0a54017802a04f400540158016001c3b48017229e024c5958627002a28342c885ad09363c7c022892b0a8a2a84257844d1ad90056003800113ae005c4e0800b229e00544f5891501da0e7c50d8781039a154451c4017802a002c3b4800713ae00040118a0d002e0f7c06580b2802f164431485ad0936328a00ac00b0ed2000400389eb13ae26a40208a0d00fe008c8a782c308420e5c63d865505a2130c550844d094a04d45998cb5060211fa005c00713ae28c40058015002e00ac51f8e6b138200141ce8fae8057001c0058043000e28c400b8a0d0016005409b89d7122a00ac029800501e6286c1ce8a39014e1d14023862706a60f0404c87ee808f0d7496886b11b4a396472a85ad15ee12843388488805704dc48a83bd0c5200140798a1b04ea28e49688af6802f005400580071462275c00b8a3f0d661d1c7b089c102421c4c0534017802a002c003801708e20d4c0154017800e00540768a1b00163d24082801700870d4c8a7401787e217dc0b690450e2e189c0f78b5a802b001c4eb89a9002a28341d9800b146224541a9914f008603cc0534015800e275c4d483b3001628c448a85a3002a28fc8908e6b1862126c112801308e23e242e28c8109ed005600389d713520ecc0058a3106a6453c00a847103da029c3a287ef1f1212d4577401593ae26a41d989150506018c18b8a1b0b2e1bd47bc8f49097e041400a8a390d623fa456684c503e900568bc851708aa1ffa005c0071462275c48a89eb0002005451f91210e8e39ac4e0800b002e28341e180a71cb2083450d4017946228fc2d181370936245400b84712599005e46e8747175208943da86b31be23ebc2cb859f05c21332005c00713ae28c400a8a3f0e8e2ea41128e6b000227ac48a89a90016283445883c325ae1efc1738fa48017001c4eb8a31002a28fc3a38ba9044a0004890849b1cd624542d1801308e23e242e28c81148e3fbc24a800b0aee3ec2009cdf1062e3ebc2cf8012802b001c51889d7000224543ed8015026e011c5068017138222e411588291bae0da435280e100dd005e0038a31002a011c5068017026e1c7c4eb89eb000224541eb834913fa3884029805114360e7432280911b4a28e438988d900ce01a43a2875d0662017c3188059003631e406781fb02b60aa40828ee080d3032425487c480cf0a0c19c8c2720660b8c21a405180a627f471083d7146224542f8820d1472029c7f485cb0eb60cc40938059019e33bc0b4805103de041431392bb0d520cbc357405986da3b1c36682a680a3014c1eb813702d214b40828bd32576125421d866302c9011e00b8007010211c4015d14f07e213bc0154017826e) (ReplayFast.packedGroup 6 0x232400387a5036628647bc84bf171d004e00382830366443c83a8a3d217e1b441128012802f001c57c801d028206cc00585a3137e39ac51e87a5002e4d0c71487cd005609dc4f48ad304be3a32015c0070dd228643328f7901923ee41fb4017800e05044df8e6b147a1e948e081b30e8a062c39e8507002e09dc0e28e8c802f001c50c85970cca3de478886090c2618bc759833108164a340b840158ebe3ff2005c0070016080414b87591762091a005c007001600545058319036618b417e4015800e002c00a8901145e437c4e68a290142409472a806d028e007c0d98016803f16441424017800e28bc3ef8901024e013c4508a31219a233c5718b25261a0c7c14d40158016005c00a801d036616443198f1116aa1d941334015800e005c0058a370d62005400082890766269c002902c802b001c488801e8017001c01589c714160054003802b1416280c4e388f5180e19043168643036602fc506876504fe2c94093813306a6276c0058c9702cd00ae01589cd000e28bc86f8eab04fe4094208806d221200b4518826d02fa1e940ce402d964a233c9868cf106a62782015c007005603e40f3402b802e00440038911002e007e0f38aaf0b2218a46ef83bd09620ea409f8e550b5a099c21484a106d2064c2018857115603c200ec0070539005e003803313a900561d380bf20850046000800f81e60a22005c44b013626b2003c00b0022202400a800704d600b41b98669001e11c47604011801610b400880151ca60224404800704d6007c14f8669002e0072008c007048e007c14f800b04020054404826b002e09e4012802b1b42082c0088373005b007c0038809002e0d02015c80904d60a7c2c782950022384c1054011802201c40f883cd0fd22c2c5c6823b005a13c427a80d50ffd00963348d50802f0d3400540159012001c16d801f053e002c135834d0079002e4048015000e0044135800b002e1da403f8669004a0c2a00bc00b000e09ac00a801f053e0b6c2138bab039219a4238400b800e09ac00a801f053e0044100803500160c2c14a80810b2e1f3c1b9829505f6005a012c421007d005e16a8111057100564048015000e0044135802b000e0044185800705b609ac0188007002e007c00a80110049005e0088528802b20240038201048e0044182801f053e09ac01a800b052a0dcc18588e7045e005c05480bd0029005e2c786291636035c00b4035800e08dc00882db060a39ac100401f90120d2c00380110045006e3378e69097e054a008c00701fa001c00f8007006a091c00d8011052a1da41b9803904161c340798c2f18e60a7c7428f45020a0b4c117403980360044003829514be036a01ac0390037001c00d80fc8063001c07b40298d6201741dd86ce80370044003801b04161e2c013c3730fe9007e00f82da803b354413c401b81e6001c00d801d05b5007e00880f6803b001c0088295102203f200dc713000e0a7c404826b0036007400c8053012a17dc1f8807d122629ac03c84ab068e4a8c052805a803b004414a822f021e00742388081006a377413c401d80223d4c14a401b9012001c1358713053e00441b98295048e163c7a285d1045e12fc029868d002e0d245a88278802f12fc00386290b5a354424d87d904f10046003801710120d3400d8007002e0044404826b069a09e416d82a50a4500460038017101209ac008820b1afe0d2400dc34b04d609e4105878b058100460038017101209ac0ff801904ca004429f40179012005c003800b046e007c00e8247000a001c16d8699041619741358427045e0d4c706871906aa33a43fb8663086e480c26784ad0bce1b8c24c8cf902560e6c5cb848f05be13fc00d82a3066d007e00b800704d6002c21382db003e08dc000801d00521c6401883d700ea0f7c03c81fd004d00c6003829f04d600c401ece1f04f100c6003826b048e08bc706845d009900a60038247053e09ac3868acb04a2027c1c582130dc5007601c8017800e0804135801d048e172417d8029054a082c1a9801704f100a6003820104d6002c16d801d048e0cfc00f823700020a7c018820b00520a1c3e785950b262eac557867506a100c60038247040209ac106822f1c1a117474880b106f2141c5e0401d800e002c16d801d08e217a41b18280803b001c6ec826a80170074003800b04d600ae18580930cd202bc5a1820a803b0074005800700470d4c185401d800e002c182820104d60a7c00a800704d6002c185801d048e01ec33485910c5203a42f884d700461ffc09185e280473a340e280d70e850076003829f04020c1407685e9025a005686a820a8017001c11b800b002a00740028007048e08bc70680da803b001c00a826b0016091c0ff820b04020d4c13c85c905f6005e6d085950b262f6447d832a802b001c005824704d60a7c00a820b0f16007466e8093002d0076003826b0416080400e8349002f384c13c40158016001c11b820d000e091c1178e0d0041002e003826b00460abc105878b04f60f645778007040237543f7849b0e8a40f2003c80900160d2c003802b13820054005842d13d600c400b8a3921de28fc0448e52802f002c00480150062001c01589eb002e283400589a900aa023450d82e91e8a043c3318f3d097e1c2c56f850307262e5c1c44031800e00ac4e089eb0756005c50680150016))) (q (q (ReplayFast.packedGroup 6 0x134043866b038e15a200ac051000a005c246801511d205044e789c31326275c4d58b4301de096c33a86730f9a00a200ac005002e00740d9801513c6268403580bf0e8a1d244fa8a331c1a0dd4502803314250056002801700a200740d9862d0fe2123400a87df0fc61d143b08749081e101c1ed813f00ca05440a38127114a22bc42c804f006a024403e8095011632e422d84bd06e202340c94053846215640c94051803a05040d98283000a005c24680030d8a18b402883db017e32bc2088c8f150204fc3af814b00ca05440a3812710d222bc42c8035142627740278cb908b60dc41188511039e0db2028c01d036605040028017091a000c02889a100d61d1470680a31409014600b83db003a06cc3168141000a123400180150fbe1f8c3b08749081e101c09f80f510a6229c04880510a6e04ca028c005002e123400e81b30c5a1f7c0a087e3081e1d8400a83db024e013c0a3813f080e01d44ec845b097a32e40b38193020e3b8200bc005003a0504029801706a60e540d9862d0fc6101c20787df0ec21d1400a800300a2265c47889af024e03d40278c371b4e116c5998171043a1562029c01d00a60504002835300e1014e00e81410366001405f8c8f0e8a0d4c00180a300a1005e05f835313e900160028053009a011401f80310512023c024825b22ae0e3c0e8801d0366005c01d859715860c943e7401780a601140478049000a0a2401f801d0366116c001803121de012c08e825b071e455c04985c903660744022804900061b140268137005e378c04b862f002e101409f821f06d602dc26c4097887201340f980970c5616140de409788720134392812702ca405420c408f800a014c022828900060f0400e81b308ae023c01d80811e92070c60d408f807e41e41aa825114ea012c08e894e80a704dc0028053003a05040d983070c5a023c48289e3137202fc5ea87df002a0ac44fa87450e9228cc0498a13097a18c45ad409385ae11445268256811f00140298137003a05040d9862d0fbe1f8c00a8761081e023c1ed8065024e22940278093012b04fc4ee89b304b60a6a03ec3db13b226bc2a8807c811f00140298307026e00740a081b30c5a1f8c203840f0fbe1d843a48745002a1fc42e4807d07b604fc0328151028e049c4578859009e02440458cb908b612f41b884d9011b14440b3861101763b82045c9e50066276a03ec30713b223c44d7845b0296019412d9157112222941c781d10186112437b808b0991014e1a98005003a050422b81b30782014c03e80bf038627bc2df8dae80a72d3461b4005826e001400080030d8a00740d98141011a013401f804908b6014c2ad81330b2218a472a87cf027e12f426984e280a700fc0d9845b009a04dc02985c9011e01042c886291caa1f3c09f84bd09c5023e0478002811b02341f0801d028206cc0028001000618b41ed8c77191e1d3c540813f0ebe01940a888af10b202442ad8132812719944878f48812316446ef85ad039e0d5c288408f8bda0e02046c01d028206cc002813700a601d62e481410366000431683db191e02fc63b874f150227644fa84bd027e1d7c22d8065024e22bc0b382c70a223b842cf82f0800b00740d98141000a0d4c029c053007e00ec2cb87cf0d6200e405c855b0081014e046871900a6156c03a80bf09f227ba046c0bf011332f44f94083a4960ebc11b4081836600ec0258541007d014602889ed1c16265a03fc4cf19a501f605f89f713de1994120407580ea271a03dc6c31ffa03d203ac041017e27b2016c047005a0802039cd5101e60a7a003c007098101c600384de80df001c275406b800e0f72034c00721d5019e003882080c7001c8cb4061800e41d202fc00705f9017600383fc80b7001c80d4059800e34e202ac007065901460039214809b001c488404b800e28f2024c00713d1011e0038296808b001c4ea4043800e269a020c007141500fe0038a36807b001c522403b800e286201cc007145d00c600389be805f001c4fd4003800e000c5178013006206cc00a8901139a104463b815110b202fc4f9800b005e18b43a28d3b0066208401acf4916b636dc5a940338bd21a441728a9705261cf2018c003139a004c5148a31231a001c5718a2f0fea0754208890117b20ee46578233261a051c18f8ac7053500be0038c8f145d00a601d838e8007001c009801d0366000c65e8a36800700b4009801d0282002c00385a3036600bc38f92d116aa1ac40148061006227ec5ca87cf08b6000c111402f800e4b445aa86b1221e42fc51e88d5005e1b42018c007036618bc03092d10d621c7c1a989e90b96005c3e7845b044a167c1b881a311560604019836b0336068401840338c5e01840cf819900631aac703810080534b445aa86b10366168c014871f00621f3c2cf80350b121d6c46a8032806b116c35887cf25a2051c111882d044a1602014c00716aa1ac48878cff11aa3d8401486f28063001c4fd92d10d6206cc38f835313d2172c3e7859f006216243ad80339ec2108c78287ca80631ac40a3814b06e221e4112820e805b0074015ccbd0365005e1c3836c8027001c009801d002e1e940d98a2f0c5a05043ef80bf0e8a29b44f9817d1ee2141c3318a4d0c12165c5084017800e00740d98013053228ba009c01d036632f457c801d0282002c2d180170026) (ReplayFast.packedGroup 6 0x5dc21c856e80430004002801f003606cc001802f009a003c2a481cd0e16135c3cd824d0096010c02087030f0201242c882510e4637c40bb81a30716127c29d841900621bec28586890e8a405417f401f8006006c003801f0076000402481b300120dd4021401f800600e4002801b000e007c00081b30006001400480430042164400b80408043135c0178049007206cc02687cf1e22018435a87a51d1a0a8412881c50a0e0e3c1c5873d020a041c21c80690a8e2af415c80790082060417182fe803f06cc38988c921220104042804a8037000c01e802f000a001c0248a65190e1e041288e8d16a200ea00cc1b30039003e00081b30e161e940eb8cc9181a1bfc16c84d509a20c22006c0010e16001c5c6820d0041000e000800d000a00740e6870b093e000c004846503663b0c00784fd00321f843ef86390c6618dc4f6899913fe281c4d884090dea01ec0938056803300040d984fd0e8a016c03791a70dbe126c11f80371cfa1f7425f85ad15c9003e000849f0e1606cc26b879b02361c0c61586fa801b0004002801d000600240d9800d0366135c007829903661e941be8c8f038a1de2007c1b30e26424414c400d991e1d644cf8a1106ea2782002c01d000a00bc0098043007e01340d9800d008216443148ddf027e034c003804908b60a1425e800f0872057a006c1b3000e01241ba80170075001600c8013003a06cc0068c8f1d86000436281b30c5a2b6417b849f000a2d5c0038a81062204fc3af889f114e049c0a3882d003e013c00d92e90b2e1994668401f940a16442d68357094d006e09f804f053648142c885ad047a4994253400d8032001c000801d036618b40098c8f15b21d1417b86d7059200347618b570ebe04fc093801b0b2e19947bc8b5318fe18247f6848b0d7a05ca00dc9dd08320fea00cc01d036600640448b5500b2323c69d871f0c5a2d5c56c805f05ee16445f885ad0a7a03d40a388a7083e007a00cc01d0026001c0d9808916aa18b45ab8c8f15b20bdc00b80670b2e3d243328b5301763fb43538539050a051a00bc18f0001000e001830e800b23c44f6806d000900562658000802700041a5800880230064000400f87160e3408580aa801b0c844ec400b80020f2c122855501f63cdc36b400786960002002c003186a12445f8400386be0006002823700061b1400e81b3000e00040e680128007001402382010056002a000c00304ee0002005c00500060004003826b001e0dcc0058083060a0d4c03982788017001400580030002001c0068022801f001c0018001000a0a9473880830609001e0028047000e06cc316800e800f00141058055000a011c00382470c7a003e189800306a60002003c00504d61e2c0138005000600041a985370615000e00186c5000a00740d98237008e18b40038011001e004e1b98295048e164402382fb1e8e4b5c647875f0ec2019444e8433094d00460088046801f007400781b3000a001c1238591008e18b411b801316fa08ba009c01d036600140238c2b0125001e00e81b3000a011c316800700230f9c3ef40078006001400e81b3001e004414a8007045e0dd42924007800a00740d980130bee12e477e8d2d000e3cdc03b854504921b92009c1b3008e30ac0514011800a00740d9804700222a0416d4011803a0d6c259801103be17a46ea81bb035d00461ad84b30bda34b479b8092801f00740d98005008e18b41894005800a003c02280110002004c362801d0366005c01d85970f9e02e400a4017803a06cc00280110002004c00780450036005c021401b802200140008549002500460078045000a004402183b3002600740d980179c1a00560e680408023003c02280050022001400786e900261b1473881cd0e1600ec0208063003600f40da81b2801f001400e8141001e000400981b3039a02fc64780150e161e6c26b90910f621c0c5268251234e0ed41c7400f803a0504002800f005200740a081b3000a004c0e680168053007413b8004802f02fc00acc770c5a1d3c6478a81027e1d7c00a8b0311e9005603280f5115e214c048803513fd00160028015009a011401f80430766000c3628017009200a4018825b21de01741c7804b020a042c083811d00a200f40d98e0d0082014c0178de30065014e16b8ab5149a497a019c04d0766096c1c7810b020e014401e81b308b6455c5ca8439006607cc2c2862b08321abc0d181391e4101465a18bd9093a0fa2014c015008a005c024800500860ecc001801d036638341ba80410a6e00ea00bc015008a001402183b3000600fc0268029006200740d984571c1a010400b803b01023d247bc8ac30dea047408484c5097205d407586e50e7a08743c0828d1b4e07aa00bc3b306a600bc6f181b31c1a010436283b3009a2e5400b80330b1218ac353866319da0a443a5804b1f9a17a41aa839080670ecc5ca804d057a051c30a8da705220dc4562872480530054002804500860ecc001801d036638340208029010204740514029802a011400280430766000c01f801d0366383402083bf08ae0a0c9018353090212cc0178b95006600a4171840306d220f410e86e5023a3cfa019c1b30b1218ac35386af0cc607bc67688ff0f860ce43a2847f166610040e940298086383402080170d8a0134093814b028e21a46c98627027e059c9338052802f)) (q (ReplayFast.packedGroup 3 0x2d4a009c003052a165c00a8373179a08ba000c0030022082c00e8013000a002400181b3048e09e4647800b001206cc3b0875f002e1af435d8173000201fc283903a802f16443e74013800e005a008c0030059002e00182fa8013000c023400196160002001c003000b0d3400040038002000c0028013069635ea002c001000e002c008801b048a00740d98003001200143198591191e16b43a28e4c8017006c005813c8037000c003801122c20074015800980920eb4021400593b60eb44cc40038002006c0d98003004200ec2cb801f005e0134002800f039a012c020800700921c8c3cc80230012010a011ca8d182e) (ReplayFast.packedGroup 2 0x8009191e0062000c0010012000c1f34001800a0004008800f0006001c14f826b04f200940018007053e09ac13c800100060044006825c8003000c00e820b000e0044000800303660a7c009829503660014001800904f2323c001800b00124b8412386330ec21d7c00b86bd02e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475485 : (runProg 6 (evenMask 217) (s2475485,get4 s2475485 0) p2475485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h89 h96 h100 h105 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u36 := (R u100 Z1799 100)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u64 := (R u128 Z3264 128)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475485 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3247 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z4114,Z792,Z792⟩,Z1481,Z2277⟩,⟨⟨(R u7 Z292 7),Z3551,(R u7 Z292 7),(R u7 Z292 7)⟩,Z950,Z1640,Z2399⟩,⟨⟨Z471,Z3925,Z471,Z471⟩,(R u70 Z1095 70),(R u100 Z1849 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z613,Z4005,Z613,Z613⟩,(R Z1321 u122 122),Z2005,Z2806⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z4135,Z849,Z849⟩,(R u96 Z1511 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3644,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z987,Z1701,(R u48 Z2439 48)⟩,⟨⟨Z506,Z3943,Z506,Z506⟩,(R u7 Z1129 7),Z1892,Z2706⟩,⟨⟨(R u6 Z647 6),Z4026,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2086,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4165,Z882,Z882⟩,Z1550,(R u48 Z2343 48)⟩,⟨⟨(R (R Z391 u25 25) u137 137),Z3767,(R (R Z391 u25 25) u137 137),(R (R Z391 u25 25) u137 137)⟩,Z1022,Z1757,(R u57 Z2506 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3965,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1190,(R u70 Z1935 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,(R u96 Z1407 96),(R (R Z2166 u105 105) u122 122),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3472,(R u6 Z262 6),(R u6 Z262 6)⟩,Z916,Z1576,(R Z2381 u112 112)⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,(R Z1056 u69 69),Z1798,(R Z2590 u113 113)⟩,⟨⟨Z569,Z3983,Z569,Z569⟩,Z1280,(R u7 Z1971 7),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z723 71),Z4070,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3294 96) 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z4120,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,Z957,(R u1 Z1650 1),Z2420⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R u70 Z1102 70),Z1858,Z2675⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1339,(R u56 (R u48 Z2025 48) 56),(R u56 Z2810 56)⟩⟩,⟨⟨⟨Z35,Z3359,Z35,Z35⟩,⟨Z858,Z4147,Z858,Z858⟩,(R u96 Z1518 96),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3663,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z996,(R u100 Z1720 100),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z516,Z3947,Z516,Z516⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4031,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,Z2126,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3417,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z892,(R Z1558 u32 32),Z2354⟩,⟨⟨(R u65 Z405 65),Z3823,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1032,(R Z1768 u36 36),Z2548⟩,⟨⟨Z554,Z3969,Z554,Z554⟩,(R Z1212 u120 120),(R u70 Z1944 70),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1411,Z2170,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3495,(R u70 Z272 70),(R u70 Z272 70)⟩,Z925,(R u128 (R u96 Z1617 96) 128),(R u48 Z2385 48)⟩,⟨⟨Z448,Z3907,Z448,Z448⟩,(R u6 Z1065 6),(R u100 Z1833 100),Z2594⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1977 7),Z2784⟩,⟨⟨(R u71 Z730 71),Z4075,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R u100 Z2251 100),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z4125,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3611,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z976 u52 52) u148 148),(R u1 Z1659 1),Z2425⟩,⟨⟨Z490,Z3935,Z490,Z490⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2682⟩,⟨⟨(R Z631 u69 69),Z4015,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2070 57),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3376,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z4152,Z868,Z868⟩,(R u96 Z1523 96),Z2334⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3699,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1000,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z524,Z3951,Z524,Z524⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z668 70),Z4037,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3427,(R Z164 u36 36),(R Z164 u36 36)⟩,Z898,(R u96 Z1564 96),Z2363⟩,⟨⟨Z424,Z3868,Z424,Z424⟩,Z1039,(R u100 Z1775 100),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z558,Z3975,Z558,Z558⟩,(R u121 (R u89 Z1252 89) 121),(R u70 Z1950 70),Z2759⟩,⟨⟨(R u7 Z703 7),Z4058,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3505,(R u70 Z276 70),(R u70 Z276 70)⟩,Z931,(R u128 (R u96 Z1626 96) 128),(R u48 Z2389 48)⟩,⟨⟨Z454,Z3911,Z454,Z454⟩,(R u6 Z1073 6),(R u100 Z1839 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z586,Z3995,Z586,Z586⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1993 71),Z2788⟩,⟨⟨(R u48 Z743 48),Z4081,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u89 Z1459 89),(R u100 Z2258 100),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u89 (R u65 Z832 65) 89),Z4130,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R Z1507 u32 32),Z2311⟩,⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,Z980,(R (R Z1687 u105 105) u113 113),(R Z2431 u112 112)⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,(R u7 Z1122 7),Z1884,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z638 6),Z4021,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u89 Z1360 89),(R u57 Z2078 57),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z4157,Z875,Z875⟩,Z1545,Z2339⟩,⟨⟨(R u1 Z373 1),Z3750,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1004,(R u100 Z1733 100),(R u57 Z2499 57)⟩,⟨⟨Z528,Z3959,Z528,Z528⟩,Z1163,(R u6 Z1921 6),Z2742⟩,⟨⟨(R u70 Z676 70),Z4042,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1403,Z2158,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,Z905,(R u96 Z1569 96),(R Z2376 u112 112)⟩,⟨⟨Z431,Z3898,Z431,Z431⟩,Z1048,Z1783,Z2583⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,(R u121 (R u89 Z1260 89) 121),(R u7 Z1962 7),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z714 71),Z4063,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1419 96),Z2201,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z942,(R u128 (R u96 Z1631 96) 128),Z2394⟩,⟨⟨Z463,Z3919,Z463,Z463⟩,(R u70 Z1086 70),(R u100 Z1845 100),Z2626⟩,⟨⟨(R Z601 u5 5),Z4001,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u89 Z1301 89),(R u71 Z2000 71),(R Z2801 u120 120)⟩,⟨⟨(R u96 Z768 96),Z4087,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u89 Z1466 89),Z2265,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3257,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z4116,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2278⟩,⟨⟨(R u7 Z293 7),Z3598,(R u7 Z293 7),(R u7 Z293 7)⟩,Z951,(R u1 Z1644 1),Z2401⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u70 Z1097 70),(R u100 Z1850 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z616,Z4006,Z616,Z616⟩,Z1322,Z2011,(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z852,Z4137,Z852,Z852⟩,Z1514,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,Z989,Z1710,(R u48 Z2444 48)⟩,⟨⟨Z507,Z3944,Z507,Z507⟩,(R u7 Z1130 7),Z1895,Z2707⟩,⟨⟨(R u6 Z648 6),Z4027,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1377,Z2117,Z2832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z4166,Z884,Z884⟩,Z1552,(R u48 Z2345 48)⟩,⟨⟨(R u65 Z396 65),Z3773,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1025 u5 5),Z1758,Z2511⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3966,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u96 Z1191 96),(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4048,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1408 96),(R (R Z2167 u105 105) u122 122),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3488,(R u6 Z263 6),(R u6 Z263 6)⟩,Z919,Z1578,Z2382⟩,⟨⟨Z442,Z3904,Z442,Z442⟩,Z1057,(R u100 Z1827 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3984,Z574,Z574⟩,Z1281,(R u7 Z1973 7),Z2770⟩,⟨⟨(R u71 Z726 71),Z4071,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u96 Z3297 96) 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z4121,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R Z2298 u173 173)⟩,⟨⟨(R u7 Z297 7),Z3608,(R u7 Z297 7),(R u7 Z297 7)⟩,Z963,(R u1 Z1653 1),Z2421⟩,⟨⟨Z480,Z3930,Z480,Z480⟩,(R u70 Z1103 70),Z1866,(R u100 Z2676 100)⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u100 Z2038 100),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3372,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z4148,Z860,Z860⟩,(R u96 Z1519 96),(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3665,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z997,(R u100 Z1721 100),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z519,Z3948,Z519,Z519⟩,(R u71 Z1148 71),Z1905,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1384,Z2135,Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3422,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z894,(R u96 Z1561 96),Z2360⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3825,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,Z1034,(R Z1769 u36 36),Z2551⟩,⟨⟨Z555,Z3970,Z555,Z555⟩,(R u121 (R u89 Z1246 89) 121),(R u70 Z1946 70),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z697 7),Z4054,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1412 96),Z2181,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3498,(R u70 Z273 70),(R u70 Z273 70)⟩,Z926,(R u128 (R u96 Z1620 96) 128),(R u48 Z2386 48)⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R u6 Z1067 6),(R u100 Z1834 100),Z2606⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z2785⟩,⟨⟨(R u71 Z732 71),Z4076,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),Z2252,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z4126,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1503 u32 32),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z977 u52 52) u148 148),(R u65 Z1670 65),Z2427⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,(R u7 Z1116 7),Z1879,(R u100 Z2683 100)⟩,⟨⟨(R Z632 u69 69),Z4016,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u57 Z2072 57),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3378,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z871,Z4153,Z871,Z871⟩,Z1525,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3703,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1001,Z1727,(R u57 Z2493 57)⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2729⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3441,(R u100 Z187 100),(R u100 Z187 100)⟩,Z900,(R u96 Z1565 96),Z2365⟩,⟨⟨Z425,Z3895,Z425,Z425⟩,Z1041,(R u100 Z1777 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,(R u121 (R u89 Z1255 89) 121),(R u70 Z1951 70),Z2760⟩,⟨⟨(R u7 Z704 7),Z4060,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,Z933,(R u96 Z1627 96),(R u48 Z2390 48)⟩,⟨⟨Z457,Z3912,Z457,Z457⟩,(R u6 Z1074 6),(R u100 Z1840 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z3996,Z590,Z590⟩,(R u89 Z1297 89),(R u71 Z1994 71),Z2796⟩,⟨⟨(R u48 Z746 48),Z4083,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u89 Z1460 89),Z2259,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u89 (R u65 Z835 65) 89),Z4131,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u96 Z1508 96),Z2317⟩,⟨⟨(R u71 Z311 71),Z3639,(R u71 Z311 71),(R u71 Z311 71)⟩,Z981,Z1693,(R Z2432 u112 112)⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,(R u7 Z1124 7),Z1886,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z641 6),Z4022,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u89 Z1362 89),(R u57 Z2080 57),Z2820⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨Z876,Z4159,Z876,Z876⟩,Z1546,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z379 1),Z3752,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1009,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z529,Z3960,Z529,Z529⟩,(R u56 Z1170 56),(R u6 Z1923 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4043,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1404,Z2161,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,Z907,(R u96 Z1570 96),(R Z2377 u112 112)⟩,⟨⟨Z433,Z3900,Z433,Z433⟩,(R Z1051 u69 69),Z1784,Z2586⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,(R u121 (R u89 Z1261 89) 121),(R u7 Z1965 7),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z717 71),Z4066,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1420 96),Z2214,Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3545,(R u7 Z285 7),(R u7 Z285 7)⟩,Z945,(R u128 (R u96 Z1632 96) 128),Z2395⟩,⟨⟨Z466,Z3920,Z466,Z466⟩,(R u70 Z1089 70),(R u100 Z1846 100),Z2627⟩,⟨⟨(R Z602 u5 5),Z4002,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u89 Z1303 89),(R u71 Z2002 71),(R Z2802 u120 120)⟩,⟨⟨(R u96 Z771 96),Z4088,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,(R u100 Z2269 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3263 u123 123) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z4117,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2281⟩,⟨⟨(R u7 Z294 7),Z3601,(R u7 Z294 7),(R u7 Z294 7)⟩,Z952,(R u1 Z1647 1),Z2408⟩,⟨⟨Z474,Z3927,Z474,Z474⟩,(R u70 Z1099 70),(R u100 Z1851 100),(R Z2645 u123 123)⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,Z1327,(R u48 Z2013 48),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z4138,Z854,Z854⟩,Z1516,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3651,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z990,(R Z1715 u36 36),(R u48 Z2450 48)⟩,⟨⟨Z510,Z3945,Z510,Z510⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2712⟩,⟨⟨(R u6 Z650 6),Z4029,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1378,Z2122,Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3413,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z4167,Z886,Z886⟩,Z1553,Z2346⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1027 u5 5),Z1760,Z2541⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3967,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u96 Z1194 96),(R u70 Z1940 70),Z2753⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1409,(R (R Z2168 u105 105) u122 122),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3489,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z921,Z1579,(R u48 Z2383 48)⟩,⟨⟨Z443,Z3905,Z443,Z443⟩,(R u6 Z1060 6),(R u100 Z1828 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z575,Z3985,Z575,Z575⟩,Z1283,(R u7 Z1974 7),Z2771⟩,⟨⟨(R u71 Z727 71),Z4072,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,(R Z2221 u123 123),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u96 Z3303 96) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z4122,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3609,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z973 u52 52) u148 148),(R u1 Z1655 1),Z2422⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,Z1105,Z1869,Z2677⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R Z2061 u112 112) u120 120),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3373,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z4150,Z863,Z863⟩,(R u96 Z1520 96),(R u48 Z2332 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3668,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z998,(R u100 Z1722 100),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z521,Z3949,Z521,Z521⟩,(R u71 Z1150 71),(R u6 Z1909 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z4033,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1385,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,Z895,(R u96 Z1562 96),Z2361⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3854,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,Z1035,(R u100 Z1773 100),Z2560⟩,⟨⟨Z556,Z3973,Z556,Z556⟩,(R u121 (R u89 Z1249 89) 121),(R u70 Z1947 70),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z700 7),Z4056,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1413 96),Z2185,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3500,(R u70 Z274 70),(R u70 Z274 70)⟩,Z928,(R u128 (R u96 Z1622 96) 128),(R u48 Z2387 48)⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,(R u6 Z1069 6),(R u100 Z1835 100),Z2610⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2786⟩,⟨⟨Z735,Z4079,Z735,Z735⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),Z2253,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u89 (R u65 Z826 65) 89),Z4127,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R Z1504 u32 32),Z2304⟩,⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,Z978,(R u65 Z1673 65),(R Z2429 u112 112)⟩,⟨⟨Z495,Z3937,Z495,Z495⟩,(R u7 Z1118 7),Z1880,(R u100 Z2687 100)⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,(R u89 Z1351 89),(R u57 Z2074 57),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z4155,Z872,Z872⟩,Z1526,Z2336⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,Z1002,(R u100 Z1730 100),(R u57 Z2496 57)⟩,⟨⟨Z526,Z3957,Z526,Z526⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2730⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,Z2154,(R Z2854 u120 120)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,Z902,(R u96 Z1566 96),Z2372⟩,⟨⟨Z427,Z3896,Z427,Z427⟩,Z1043,(R u100 Z1778 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z561,Z3977,Z561,Z561⟩,(R u121 (R u89 Z1257 89) 121),Z1952,Z2761⟩,⟨⟨(R u7 Z706 7),Z4061,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,Z937,(R u128 (R u96 Z1628 96) 128),(R u48 Z2392 48)⟩,⟨⟨Z459,Z3917,Z459,Z459⟩,(R u6 Z1076 6),(R u100 Z1841 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,(R u89 Z1298 89),(R u71 Z1997 71),Z2797⟩,⟨⟨(R u48 Z752 48),Z4084,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,(R u100 Z2263 100),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z4133,Z845,Z845⟩,(R u96 Z1509 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,Z984,Z1698,(R Z2433 u112 112)⟩,⟨⟨Z503,Z3941,Z503,Z503⟩,(R u7 Z1126 7),Z1889,(R Z2695 u120 120)⟩,⟨⟨(R u6 Z642 6),Z4023,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,(R u57 Z2081 57),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z4160,Z878,Z878⟩,Z1547,(R u48 Z2341 48)⟩,⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1013,Z1744,(R u57 Z2503 57)⟩,⟨⟨Z532,Z3961,Z532,Z532⟩,(R u56 Z1176 56),(R u6 Z1924 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4045,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1405,(R (R Z2164 u105 105) u122 122),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3470,(R u6 Z259 6),(R u6 Z259 6)⟩,Z911,Z1573,(R Z2378 u112 112)⟩,⟨⟨Z434,Z3901,Z434,Z434⟩,(R Z1053 u69 69),Z1786,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z566,Z3981,Z566,Z566⟩,(R u89 Z1263 89),(R u7 Z1967 7),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R (R Z2217 u105 105) u123 123),Z3178⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3546,(R u7 Z286 7),(R u7 Z286 7)⟩,Z947,(R u128 (R u96 Z1633 96) 128),Z2396⟩,⟨⟨Z468,Z3921,Z468,Z468⟩,(R u70 Z1091 70),(R u100 Z1847 100),Z2639⟩,⟨⟨Z607,Z4003,Z607,Z607⟩,Z1309,(R u71 Z2003 71),(R Z2803 u120 120)⟩,⟨⟨(R u96 Z777 96),Z4089,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u89 Z1471 89),(R Z2272 u112 112),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3291 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z4118,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,Z2283⟩,⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,Z954,(R u1 Z1649 1),Z2419⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,(R u70 Z1100 70),Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,Z1328,(R u56 (R u48 Z2019 48) 56),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3353,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z4139,Z856,Z856⟩,Z1517,Z2329⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3661,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z993,(R Z1716 u36 36),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2713⟩,⟨⟨(R u6 Z651 6),Z4030,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1379,Z2124,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z889,(R Z1555 u32 32),Z2348⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3820,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R Z1028 u5 5),Z1763,Z2547⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3968,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u96 Z1200 96),(R u70 Z1941 70),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z694 7),Z4052,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1410,(R Z2169 u122 122),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3491,(R u70 Z271 70),(R u70 Z271 70)⟩,Z924,Z1586,(R u48 Z2384 48)⟩,⟨⟨Z446,Z3906,Z446,Z446⟩,(R u6 Z1063 6),(R u100 Z1831 100),(R Z2593 u122 122)⟩,⟨⟨Z576,Z3986,Z576,Z576⟩,Z1286,(R u7 Z1976 7),Z2778⟩,⟨⟨(R u71 Z729 71),Z4074,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R (R Z2222 u105 105) u123 123),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z814 u25 25) u145 145),Z4123,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,Z1500,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3610,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z975 u52 52) u148 148),(R u1 Z1656 1),Z2424⟩,⟨⟨Z484,Z3934,Z484,Z484⟩,Z1110,(R Z1874 u5 5),(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u57 Z2067 57),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3375,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,Z4151,Z866,Z866⟩,(R u96 Z1522 96),(R u48 Z2333 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z999,Z1724,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z522,Z3950,Z522,Z522⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3425,(R Z163 u36 36),(R Z163 u36 36)⟩,Z896,(R u96 Z1563 96),Z2362⟩,⟨⟨Z421,Z3866,Z421,Z421⟩,Z1037,(R u100 Z1774 100),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z557,Z3974,Z557,Z557⟩,(R u121 (R u89 Z1251 89) 121),(R u70 Z1949 70),Z2758⟩,⟨⟨(R u7 Z701 7),Z4057,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1414 96),Z2188,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3501,(R u70 Z275 70),(R u70 Z275 70)⟩,Z929,(R u128 (R u96 Z1623 96) 128),(R u48 Z2388 48)⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,(R u6 Z1071 6),(R u100 Z1837 100),Z2613⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1991 71),Z2787⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,(R u89 Z1455 89),(R u100 Z2257 100),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z4129,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1505 u32 32),Z2306⟩,⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,Z979,(R u65 Z1679 65),(R Z2430 u112 112)⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,(R u7 Z1120 7),Z1883,Z2688⟩,⟨⟨(R u6 Z635 6),Z4018,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u89 Z1359 89),(R u57 Z2076 57),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z4156,Z873,Z873⟩,Z1534,Z2337⟩,⟨⟨(R u1 Z370 1),Z3749,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1003,(R u100 Z1731 100),(R u57 Z2497 57)⟩,⟨⟨Z527,Z3958,Z527,Z527⟩,Z1158,(R u6 Z1920 6),Z2736⟩,⟨⟨(R u70 Z674 70),Z4041,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1402 96),Z2156,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,Z903,(R u96 Z1567 96),Z2374⟩,⟨⟨Z428,Z3897,Z428,Z428⟩,Z1045,(R u100 Z1780 100),Z2579⟩,⟨⟨Z562,Z3978,Z562,Z562⟩,(R u121 (R u89 Z1258 89) 121),Z1958,Z2762⟩,⟨⟨(R Z709 u143 143),Z4062,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u96 Z1418 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,Z939,(R u128 (R u96 Z1629 96) 128),Z2393⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R u6 Z1077 6),(R u100 Z1842 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,(R u89 Z1300 89),(R u71 Z1999 71),(R Z2800 u120 120)⟩,⟨⟨(R Z760 u32 32),Z4085,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u89 Z1465 89),(R u100 Z2264 100),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z4134,Z847,Z847⟩,(R u96 Z1510 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3642,(R u71 Z313 71),(R u71 Z313 71)⟩,Z986,Z1699,(R u48 Z2437 48)⟩,⟨⟨Z504,Z3942,Z504,Z504⟩,(R u7 Z1127 7),Z1890,Z2700⟩,⟨⟨(R u6 Z644 6),Z4025,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u57 Z2083 57),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z4161,Z880,Z880⟩,Z1549,(R u48 Z2342 48)⟩,⟨⟨(R u1 Z386 1),Z3757,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1019,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z538,Z3962,Z538,Z538⟩,(R Z1184 u32 32),(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨Z682,Z4046,Z682,Z682⟩,(R u96 Z1406 96),(R Z2165 u105 105),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3471,(R u6 Z261 6),(R u6 Z261 6)⟩,Z913,Z1575,(R Z2379 u112 112)⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,(R Z1055 u69 69),Z1789,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z567,Z3982,Z567,Z567⟩,Z1269,(R u7 Z1968 7),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1425,(R Z2218 u105 105),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,Z948,(R u96 Z1634 96),Z2398⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,(R u70 Z1093 70),(R u100 Z1848 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z610,Z4004,Z610,Z610⟩,Z1312,(R u71 Z2004 71),(R Z2805 u120 120)⟩,⟨⟨(R Z787 u112 112),Z4113,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),Z2276,(R u128 Z3246 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475485 ok2475485)
