import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419363565) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 3506557) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 120960977551514)) (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 828759099802173604) (lf 15301927012) (lf 828759099802173604) (lf 828759099802173604)) (lf 1613893) (lf 1843297)) (node (node (lf 47830836387863) (lf 3457315) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 1062975421309026468)) (node (node (lf 6241624093) (lf 3277139) (lf 6241624093) (lf 6241624093)) (node (lf 4228276263) (lf 128658162139236) (lf 4228276263) (lf 4228276263)) (lf 51132995625029) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 1851570) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 139103053766869)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 11275477032) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 13745439023113) (lf 3309867) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 138550545711156) (lf 11879702697) (lf 11879702697)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 139654083887216) (lf 16711622837) (lf 16711622837)) (lf 118761551593620) (lf 9298226494919463764140))) (node (node (node (lf 1368199) (lf 140754468831452) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 15301910628) (lf 6912548903) (lf 6912548903)) (lf 12819243169) (lf 9298167940976408625308)) (node (node (lf 12013756563) (lf 3260685) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 7181492323)) (node (node (lf 6789122479188201341064) (lf 3522871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 130307900137643)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 122060287959238) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 140754603065566) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 10201653272) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 123710025162911)) (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 14630977560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 1876069)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 15034171488) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709085573325) (lf 59930565189709)) (node (node (lf 2617548835) (lf 3506545) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 123709622493337) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 16980091053) (lf 68725987057749)) (node (node (lf 1695879) (lf 17249050849) (lf 1695879) (lf 1695879)) (node (lf 828759099802157192) (lf 15704580202) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042086981) (lf 53332555735073)) (node (node (lf 5838725143) (lf 3309861) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 6241787981) (lf 56631493189671)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 1396149973103820822) (lf 139653278580836) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1531274456545771588) (lf 139104127639725))) (node (node (node (lf 303109) (lf 140754200232120) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 123709890928845)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 12483436602) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 123709890896033)) (node (node (lf 10330428900450345598984) (lf 3309873) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 14631256122) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 61030211084331)) (node (node (lf 4228112407) (lf 3473761) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 52232641470535) (lf 69826572574827))) (node (node (node (lf 9740061023700435124228) (lf 139104060407996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196643) (lf 15704563818) (lf 96218610196643) (lf 96218610196643)) (lf 12685090977) (lf 53332690001951)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 14564335815) (lf 7181459491)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 16644735060) (lf 12550824099) (lf 12550824099)) (lf 14966972619) (lf 129207851638955)) (node (node (lf 53328528777241) (lf 3391851) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 122060220711062) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 12080701492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644342851) (lf 140202699612375)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 128653061865496) (lf 4228259887) (lf 4228259887)) (lf 129206509478091) (lf 59930162274341)) (node (node (lf 120409073868947) (lf 3162443) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740181) (lf 16107913328) (lf 101716973740181) (lf 101716973740181)) (lf 15101206733) (lf 68727060930661)) (node (node (lf 6644097059) (lf 3473779) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 16711950553) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 68725718556749)) (node (node (lf 927837191354318982) (lf 17248952545) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827026554915) (lf 2031751) (lf 58827026554915) (lf 58827026554915)) (lf 14295802051) (lf 1585320401457250336)) (node (node (lf 118208171548823) (lf 3309863) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 117659824472116) (lf 62125695688745) (lf 62125695688745)) (lf 7315628109) (lf 1612345298024710182)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (lf 1531274456545656852) (lf 139104396091597))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 14228168788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866527) (lf 139103322218653)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430036163) (lf 9445746397716005126304)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 128655343566906) (lf 1466419) (lf 1466419)) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 1540282755446358086) (lf 62129856897103))) (node (node (node (lf 368657) (lf 210015244632158) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 2031749) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248526497) (lf 69825364418591)) (node (node (lf 46731190542357) (lf 3326223) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 14564237449) (lf 15369789635)) (node (node (lf 32437539397651) (lf 3277119) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (lf 16040845519) (lf 1062978719843958954)) (node (node (lf 10805829785) (lf 3342701) (lf 10805829785) (lf 10805829785)) (lf 7010609527555859234970) (lf 15101272279) (lf 132507192058031))) (node (node (node (lf 385041) (lf 17249067261) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 14228185172) (lf 97318121824421) (lf 97318121824421)) (lf 5570650179) (lf 140202699579599)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 139648178307096) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 2214830107) (lf 3293515) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (lf 8855446076609906966672) (lf 68727060930605)) (node (node (lf 11208532131) (lf 3449251) (lf 11208532131) (lf 11208532131)) (lf 12685107381) (lf 9150593986187843240088) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 1187845) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 123709890977997)) (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 17046757502) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 141302345490649)) (node (node (lf 963857191877664902) (lf 3162411) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11216124826914660876304) (lf 126455917625396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 138554169589866) (lf 31339638497305) (lf 31339638497305)) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 1785989) (lf 2751782947) (lf 2751782947)) (lf 17248542909) (lf 8265136760400524181660)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 15033573472) (lf 3288703019) (lf 3288703019)) (lf 15503909063) (lf 6913040483)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 13355938164155175485482)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 12617996332616565440534) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 17046741118) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970829459616) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 114362498449544) (lf 15504007331)) (node (node (lf 102815008792731) (lf 3195205) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286613) (lf 131955757547606) (lf 33538930286613) (lf 33538930286613)) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 15100813469) (lf 3408241) (lf 15100813469) (lf 15100813469)) (lf 846779546229620890) (lf 14564384921) (lf 131407411994831))) (node (node (node (lf 647199) (lf 141304358904033) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 1785991) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 9371954918371161194654)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3342673) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 16644833376) (lf 828761849185206420) (lf 828761849185206420)) (lf 5839151171) (lf 132507057873125)) (node (node (lf 11476983971) (lf 3391869) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 122610245001371) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 155655) (lf 132507192107217) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 12685058221) (lf 122060489179290)) (node (node (lf 1695889) (lf 17249050873) (lf 1695889) (lf 1695889)) (node (lf 792726454291169416) (lf 15435874311) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734412128323) (lf 53332690051153)) (node (node (lf 5838675991) (lf 3178789) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 6241755211) (lf 129757741613220)) (node (node (lf 10805813403) (lf 3342675) (lf 10805813403) (lf 10805813403)) (node (lf 4228276247) (lf 131956697071716) (lf 4228276247) (lf 4228276247)) (lf 51132995624981) (lf 130307900350669))) (node (node (node (lf 1089541) (lf 141303956054201) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 11732696719070832476190) (lf 121510733455517)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 12080021521) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 123709890961617)) (node (node (lf 10330320810210796666888) (lf 3178801) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849705) (lf 139650057355316) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 1071983720075411622)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 16913465468) (lf 101716973658265) (lf 101716973658265)) (lf 120960574849172) (lf 9298240007367613317292))) (node (node (node (lf 1630343) (lf 140754468831420) (lf 1630343) (lf 1630343)) (node (lf 6912532515) (lf 15435874309) (lf 6912532515) (lf 6912532515)) (lf 17248542897) (lf 1826911)) (node (node (lf 801725406134829203) (lf 3293453) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3309881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 131407411962059)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 110620845065368920025317422))) (node (node (node (lf 1417349) (lf 140754603065534) (lf 1417349) (lf 1417349)) (node (lf 31339370061861) (lf 11274616839) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 15302606948) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15101206735) (lf 59930565189677)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 16711885013) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 1153054011731837136) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 16980091037) (lf 53332555767837)) (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 11953868503918561476612) (lf 1585320401457348688)) (node (node (lf 84023517438318590189256710) (lf 3162407) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (node (lf 1396146674166186006) (lf 128658296356966) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1531274456545771540) (lf 139104396091621))) (node (node (node (lf 565253) (lf 16711876792) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 12482723845) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 139103322218709)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 12027664488512300269574) (lf 9445746397716005191888)) (node (node (lf 10330428900450345582600) (lf 3375413) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16174686381) (lf 123157785346106) (lf 16174686381) (lf 16174686381)) (lf 5436465227) (lf 59930565173291)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 52232641470487) (lf 62129856929871))) (node (node (node (lf 11342651529) (lf 1153060608667254972) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 16107044869) (lf 127004935774371) (lf 127004935774371)) (lf 17248526521) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 2031633) (lf 7315365933) (lf 7315365933)) (lf 14027382921) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 138552693194836) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 1071986469458690250)) (node (node (lf 10625473221738958618640) (lf 3441003) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276699) (lf 14564384981) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 141304359002361) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 131951596797976) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 1603340847750594628)) (node (node (lf 837756402579759250) (lf 3195211) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995749) (lf 2031834) (lf 103915996995749) (lf 103915996995749)) (lf 16174948557) (lf 62129722662989)) (node (node (lf 3422904355) (lf 3506547) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 15101272217) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597573) (lf 1153054011731607728) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 68725718556701)) (node (node (lf 1187857) (lf 9482770506747171700960) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 16912449543) (lf 58827831894059) (lf 58827831894059)) (lf 15369543875) (lf 1585320401323032608)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 14631206964) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 1612349146650951718)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 139653412798566) (lf 3825639465) (lf 3825639465)) (lf 121510599237829) (lf 139104396091565))) (node (node (node (lf 1613957) (lf 208915598770268) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 14362001413) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 139103053717709)) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 1785873) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15503777987) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 434227) (lf 131953878499386) (lf 434227) (lf 434227)) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1540282755446358038) (lf 62129856897071))) (node (node (node (lf 630801) (lf 210015244632126) (lf 630801) (lf 630801)) (node (lf 1035923583082487942) (lf 16912449541) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17248428193) (lf 12913153249393488019486)) (node (node (lf 46732801155093) (lf 3358995) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 14564335753) (lf 15369789603)) (node (node (lf 32437673615379) (lf 3350935) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661834773) (lf 125358687682646) (lf 33538661834773) (lf 33538661834773)) (lf 8781650092566125297862) (lf 1071985919098699946)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 136904298930391) (lf 140203907735759))) (node (node (node (lf 647185) (lf 141304358969585) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 14362001415) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 140202699579551)) (node (node (lf 7822230218758660702340) (lf 3244315) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 98967321215016) (lf 4228243495) (lf 4228243495)) (lf 129206509461699) (lf 1603340847750348836)) (node (node (lf 1946378261) (lf 3342667) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 5839167571) (lf 68726792429645)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 122610379350219) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 139103322218715)) (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 10994736881380318609451) (lf 10200743953) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14295867589) (lf 123710025179297)) (node (node (lf 963857191810515078) (lf 3195179) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97318524526761) (lf 128654940913716) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 130857387704518)) (node (node (lf 2214846491) (lf 3539287) (lf 2214846491) (lf 2214846491)) (node (lf 1405154423310975000) (lf 139653681234026) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 120960776315076) (lf 9298240007368016167084))) (node (node (node (lf 581639) (lf 141304224653533) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 15033171973) (lf 56627600613411) (lf 56627600613411)) (lf 12819308721) (lf 9298167940976811344028)) (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 119307817394325) (lf 3424567) (lf 119307817394325) (lf 119307817394325)) (node (lf 483379) (lf 117661971955796) (lf 483379) (lf 483379)) (lf 7449731143) (lf 131407546245347)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 122610110881991) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 141304358887647) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 1187847) (lf 31338833174565) (lf 31338833174565)) (lf 1153025970829394080) (lf 123710025195679)) (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 118760544960648) (lf 15772442819)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 16644751446) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12396644407632502292496) (lf 62129722712141)) (node (node (lf 15100813465) (lf 3441009) (lf 15100813465) (lf 15100813465)) (lf 855786745484361882) (lf 136903762043033) (lf 131407411994799))) (node (node (node (lf 647215) (lf 17249067249) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 15033171975) (lf 97318121808009) (lf 97318121808009)) (lf 15235342531) (lf 9371954918371161129118)) (node (node (lf 1677910035) (lf 3277089) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 14631108648) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 129757741859012)) (node (node (lf 4093911069) (lf 3162451) (lf 4093911069) (lf 4093911069)) (node (lf 846776247694688404) (lf 138553498501216) (lf 846776247694688404) (lf 846776247694688404)) (lf 5839151123) (lf 139104396091627)) (node (node (lf 12013854883) (lf 3416479) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 122060556427466) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548871) (lf 132507192107185) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 12685058205) (lf 1810525)) (node (node (lf 1302663) (lf 141304224686305) (lf 1302663) (lf 1302663)) (node (lf 828755251310133384) (lf 15436144742) (lf 828755251310133384) (lf 828755251310133384)) (lf 55530505150531) (lf 53332690051105)) (node (node (lf 47830836371475) (lf 3195173) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 1892455)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 4228177943) (lf 16644866148) (lf 4228177943) (lf 4228177943)) (lf 46734814781461) (lf 130307900350637))) (node (node (node (lf 73733) (lf 17181909208) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 141302345474265)) (node (node (lf 10330428900450345598996) (lf 3211569) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16174686383) (lf 116560715481146) (lf 16174686383) (lf 16174686383)) (lf 15906611405) (lf 1925227)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 17047683198) (lf 136901614280873) (lf 136901614280873)) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 1122313) (lf 140754468700348) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 15436128358) (lf 6912598055) (lf 6912598055)) (lf 17248542881) (lf 53332690001999)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 14027382981) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (lf 16040730831) (lf 131407411962027)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 122060287959190) (lf 132507192090855))) (node (node (node (lf 1679493) (lf 140754602934462) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 11275395112) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 125354526933016) (lf 3288719403) (lf 3288719403)) (lf 113813212455107) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 3227975) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447603) (lf 15436824678) (lf 103916265447603) (lf 103916265447603)) (lf 16174948559) (lf 68726792478797)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 14564368537) (lf 9372026984762366017742)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153054011731837104) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 68725987057741)) (node (node (lf 1695903) (lf 17249018097) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 16107233392) (lf 32438613270563) (lf 32438613270563)) (lf 11953940561512599404548) (lf 1585320401457348640)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241755205) (lf 1612349146651181126)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 1396149973103722518) (lf 131956831289446) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1531270608053633044) (lf 132507057823949))) (node (node (node (lf 1122437) (lf 140754200232120) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 12483338298) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 123709890928797)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106338197510) (lf 8302034753247350751392)) (node (node (lf 88520954929301) (lf 3391797) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686377) (lf 125356808634426) (lf 16174686377) (lf 16174686377)) (lf 5436465223) (lf 61030076801099)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 47834326425623) (lf 62129856929839))) (node (node (node (lf 6198790635083801870468) (lf 2089087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 16107217008) (lf 127005338443943) (lf 127005338443943)) (lf 12685025441) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 2031761) (lf 11879686315) (lf 11879686315)) (lf 14564253833) (lf 15504023779)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 837768498751226002) (lf 139652204838996) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966972615) (lf 1071986469458690218)) (node (node (lf 10625756950164884652048) (lf 3457387) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911211163) (lf 136903762043093) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 141304359002353) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 16644243480) (lf 3154468903) (lf 3154468903)) (lf 129206375243971) (lf 1603340847750594596)) (node (node (lf 981871590655615122) (lf 3244363) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995733) (lf 16913219708) (lf 103915996995733) (lf 103915996995733)) (lf 132506252353741) (lf 62129722662957)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 136904298930329) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204359) (lf 1153054011597390000) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1089543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 12839366271999003951132)) (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 16912539772) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 123710025212121)) (node (node (lf 711652314142883974) (lf 3424553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (node (lf 3825639449) (lf 131957099724906) (lf 3825639449) (lf 3825639449)) (lf 121510599237781) (lf 139104127590605))) (node (node (node (lf 73735) (lf 208915598770236) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 14362386518) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 139103053717661)) (node (node (lf 82814444134824463330082835) (lf 3178761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 1786001) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430101703) (lf 9445746396616225063072)) (node (node (lf 119307817394327) (lf 3522869) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 16644522042) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 1540278906820018198) (lf 69826572574799))) (node (node (node (lf 368669) (lf 210015244501054) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 16912523388) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 855787295642878112) (lf 123710025195735)) (node (node (lf 46732801187861) (lf 3490067) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 118761216065732) (lf 15772475619)) (node (node (lf 1270031589472165906) (lf 3547567) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 29140480991253) (lf 126458199326806) (lf 29140480991253) (lf 29140480991253)) (lf 1712209) (lf 1941613)) (node (node (lf 15100813471) (lf 3309935) (lf 15100813471) (lf 15100813471)) (lf 855787295844221082) (lf 123709622509721) (lf 140203907735727))) (node (node (node (lf 253959) (lf 141304358969569) (lf 253959) (lf 253959)) (node (lf 92919941079177) (lf 14362402902) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 9371954918371161194702)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 129207314800843) (lf 130307497681093)) (node (node (lf 4093878299) (lf 3178833) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 128657893703776) (lf 846777897163571364) (lf 846777897163571364)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 12013838499) (lf 3219847) (lf 12013838499) (lf 12013838499)) (lf 12685107357) (lf 122610379350171) (lf 1657386792662171728)))) (node (node (node (node (lf 1597587) (lf 203416228479026) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 123709890977949)) (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 10201735192) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 141302345490641)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 131953475846196) (lf 11879702701) (lf 11879702701)) (lf 14832771277) (lf 130857387704486)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 12416622761) (lf 16644964464) (lf 12416622761) (lf 12416622761)) (lf 990910679573102740) (lf 8855504637150434525356))) (node (node (node (lf 1122439) (lf 141304224522429) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 15033475168) (lf 3154452519) (lf 3154452519)) (lf 12819308705) (lf 9298167940976811278492)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 15302008932) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3473719) (lf 101715094446217) (lf 101715094446217)) (node (lf 417827) (lf 14631469140) (lf 417827) (lf 417827)) (lf 7449862223) (lf 131407546245323)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 122610110881943) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 1187975) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970560958624) (lf 123710025162959)) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 118761216065672) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3293509) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12396716465226540220432) (lf 62129722712109)) (node (node (lf 8264866511433774596240) (lf 3457393) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 15101272277) (lf 140203773485263))) (node (node (node (lf 9961593105864873607174) (lf 17249067233) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168319113) (lf 15033491552) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 9371954918370892693662)) (node (node (lf 47830433718291) (lf 3326241) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 1053962173398221003) (lf 129757741858980)) (node (node (lf 4093878293) (lf 3195219) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 12470386349580669698066) (lf 132507057873101)) (node (node (lf 12013887651) (lf 3441021) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 122060556427418) (lf 1657386792661942320))))) (node (node (node (node (node (lf 286739) (lf 141303419363537) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 16980091061) (lf 53332555767885)) (node (node (lf 1433735) (lf 17249050865) (lf 1433735) (lf 1433735)) (node (lf 828759099802173576) (lf 15704342535) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042021443) (lf 53332689952801)) (node (node (lf 5838659603) (lf 3227941) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 16644374568) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 1396149973103820838) (lf 138553766936676) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 51132995510293) (lf 139104127639757))) (node (node (node (lf 172037) (lf 17181909176) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 141302345474257)) (node (node (lf 10330428896601853558792) (lf 3244337) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879686313) (lf 117660227125306) (lf 11879686313) (lf 11879686313)) (lf 8707854109071898132676) (lf 61030211084387)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 139654889193596) (lf 136901614280857) (lf 136901614280857)) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 9739988966106397196292) (lf 1153060608667254972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 15704342533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12685090993) (lf 69825498701911)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 14564253893) (lf 7181459523)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 131955623329876) (lf 12148170899) (lf 12148170899)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 53328528793625) (lf 3359083) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559979) (lf 118761685827734) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 12080021511) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5570601027) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 3342663) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 15705260138) (lf 101716973740197) (lf 101716973740197)) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 136903762026649) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204357) (lf 1085498367919390896) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 68725987057693)) (node (node (lf 1695919) (lf 17249018081) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 2031623) (lf 58827831877675) (lf 58827831877675)) (lf 13758931139) (lf 12986944728738600452128)) (node (node (lf 118207768879251) (lf 3227943) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 7315497029) (lf 1612349146651181094)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (node (lf 1396149972701069334) (lf 16644882534) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 12544200348022960848916) (lf 132507057823917))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 14227767301) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866543) (lf 139103322218701)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 9445746397716005191840)) (node (node (lf 84122774184073) (lf 3424565) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855234388183685070992) (lf 126456320278586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 10805829787) (lf 3195235) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 52232641372183) (lf 69826572574823))) (node (node (node (lf 237585) (lf 69826438225983) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 2031621) (lf 127005338427555) (lf 127005338427555)) (lf 17248526513) (lf 69825364418639)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 14564335813) (lf 15772459235)) (node (node (lf 32437673631771) (lf 3309885) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 14631485526) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 10805829789) (lf 3309933) (lf 10805829789) (lf 10805829789)) (lf 102816351084699) (lf 119311441764505) (lf 132507192058063))) (node (node (node (lf 253969) (lf 141304359002337) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 14227767303) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6644359235) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 129207314784459) (lf 1603336999258325028)) (node (node (lf 1286173) (lf 3260747) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 17047437438) (lf 99517816152213) (lf 99517816152213)) (lf 16175079633) (lf 68727060930637)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658900734477227884572) (lf 16711884953) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1106053) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228341791) (lf 123709890978005)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 17046683655) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 963853893275631750) (lf 3522857) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11216124826914795126800) (lf 125356405981236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832738507) (lf 127008828350631)) (node (node (lf 8117414157133615939732) (lf 3473751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825541145) (lf 16644915306) (lf 3825541145) (lf 3825541145)) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 188423) (lf 208915598639164) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1785861) (lf 1368103) (lf 1368103)) (lf 12819341473) (lf 9298167940976811344076)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 15033171985) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 1859683)) (node (node (lf 119309428007063) (lf 3359031) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 13355929156955920744490)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 1540282755446259734) (lf 69826572574767))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 17046683653) (lf 1384489) (lf 1384489)) (lf 1153025970829459632) (lf 123710025195727)) (node (node (lf 83417800140907063963435012) (lf 3522835) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 972891882010476680) (lf 15504007363)) (node (node (lf 1270046982769180699) (lf 3178821) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 33538930286629) (lf 128657222615126) (lf 33538930286629) (lf 33538930286629)) (lf 62128917192783) (lf 62129722712165)) (node (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 855787295844155546) (lf 16711885015) (lf 140203773485287))) (node (node (node (lf 385055) (lf 17249067257) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 1785863) (lf 101716168335497) (lf 101716168335497)) (lf 15235326147) (lf 8265145767599913156766)) (node (node (lf 7822230220957885309060) (lf 3178785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 129207314768067) (lf 125909316706469)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571348) (lf 131956428636256) (lf 846777897163571348) (lf 846777897163571348)) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 15235063971) (lf 3375485) (lf 15235063971) (lf 15235063971)) (lf 16980091067) (lf 121510733373595) (lf 1657386792662171696)))) (node (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 121510733455565)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 11274616849) (lf 129204361732267) (lf 129204361732267)) (lf 15369674949) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 16644472884) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 127008761233574)) (node (node (lf 4228128799) (lf 3277151) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 138554572243056) (lf 12416622745) (lf 12416622745)) (lf 120960776315028) (lf 9298240007368015970476))) (node (node (node (lf 1237127) (lf 139104127525053) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 17248542905) (lf 9298154428528259072156)) (node (node (lf 12013723795) (lf 3244301) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3506487) (lf 119309428007061) (lf 119309428007061)) (node (lf 417811) (lf 123159530176596) (lf 417811) (lf 417811)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 122609976533143) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 31339370061863) (lf 10200743943) (lf 31339370061863) (lf 31339370061863)) (lf 1153024871049330848) (lf 140202833862871)) (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 118761216049288) (lf 8634112179769926238370)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448525) (lf 68726792478821)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 136904298930389) (lf 140203773485231))) (node (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 15301640199) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017924579749298371) (lf 9371950412022486253726)) (node (node (lf 2080579607) (lf 3391779) (lf 2080579607) (lf 2080579607)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 125909249589412)) (node (node (lf 6241361941) (lf 3227987) (lf 6241361941) (lf 6241361941)) (node (lf 4228325399) (lf 126459138850916) (lf 4228325399) (lf 4228325399)) (lf 1744981) (lf 132507057873069)) (node (node (lf 15235113123) (lf 3473789) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 999920078253801626) (lf 1657386792527724592))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362629084a29b0f1f444094d8580ba017c05187a1102935fe6bd87950f2e35fa6c1c6cd0dfd36066bd87930f2235fe5f4806d1afb102c4224d7b9082210c2048be89af3171426485c89aef06c40de845a97d3189c5f44d758a9614fc4094d738752076c0a44d718bd61aca6b7c40706ed35b625b871a975b17945d64d6b8972171a6b4c32d08ad359e24986fe9acb086c6b1c249050935863e7871a9abf1d5437d4d5d846e1c8a6adc49f0b49356620c8d049aaf0b6c0364d558d6e08dc38e4d53893e16826a8c3a71051353e36a871a9a9b0e444144d4b9066352663c89f69a8f0eb469b4d3f949e34fc1c18a1f1a8b17bc4154d4398f60d8a6a0ca07136134fe1c183ad143d34f663085b09a7727c44ca4d3984520a1269bc5ef105934d65fa85b09a67281c4c84d31988626c24a8c8cd13a62542697c6cf104134b631088489a571b3c694c7790df914c6297853087070e0c5274c9d873a327265cc34317d9267e0158027197123461a183f106e9229e1ce832d08a9228603e88a711a1194e46688a1133e194a1c1c1030705349e1f183be9a4b34644284ced903e1d321c1ca330706175c6764d23930e27ec4d24ced872220aa1c1ca330bae0e0a672c92f077e22ac4a44383904a28cc2eb8ce5146603e40158027111e220c51d8a5319da28bc3048591131a22bc499882b0052009c1d08a2707060d7a676c88d149621dc52b8c3d0b8e129432184b919da290a672ca3301f2223c4418877111a28ec5298a571496175c0158029004e339451786090b222634457893310560e84513833306bd339661e8c570c8612e452187af10aa282c455893b13823392690c3fd1091347e0b483da9a3b1e340364917880e2112458c8b1122d33b63d78851141622ac4e08ced0e25339662b84a519da339268dc7bf10a124564f889149a3331e44d84d179a2220da63ac02b005231d268ac49f0df5344e3c6881499df1e446774d11976224ba687cbb1131134363d78d0b8d721c32684c6b90e21341e35c87af0e1d341632388549a071f844304d0189721c6a67fc85119fb31e44d14cfb860e02425f5cbeb140933e6252870c8a6314c44284cf7874220a267ac9fb125933ce32a85c499e327ec4d94cef8f2601b2676cc570972290c1208a2319d70eac4154ce9935a23aa62fcc5f10a5197e32f886499cf1ee438a4ce5870e206438a4ce38936166a477c9f311dd338642a853d10a5337e30283dd108933761a183d491e327d44784cdb8ed2310266accd5125533662d8853b10a1335e3da885099ab22cc502885499a70cb422e4cd187fa0f52667c3730e0133360158027198d332e11486fc999312840364cc78ae61632662c81d1256281c4f14cc38cce330627a8602997f12542cd4cbd8f2e01b265dc3ab104d32e6304859091bf23c44fa88de996f18cc4204cb593f627e2659c5d31963223c4124caf8b9a20aa656c64310a932ae1d088269953175c4124ca7979a24aa652c3ab18fd328e2148bc0994322a44df4c9f8c86171264ec32d08bd326e27b86029933185c2fe4c97916224d264ac3ab19270cb41434c91881201b2647c8af13193236441882899171634644c9b713be262a643c35f190b2634641c9ad126532064fd898698ff175c4154c7d874a20aa63dcbfb126131e65038a0498ef19a42e44c758d721bba487c9ef121d31ce1de894591662512638c871108131be014802706bd31b625c8c5698d7127c26f489b80fa226c4644c698f02210a633c5e31049319625485b10a7a1c3244dc89b11e20552631c85918c3265462fc9f1141531761d08c5b911a209a62cc4b90e3d25964f7896498af172c2e34c558f9a204a629c40708bd31464458824989f21c42038842989b12e42eb85c6923f274c48f4c4b866a0f8c1ad4c498d8615e440e4c4786660e4c120835f0e2231164958c43940e26f2620c6b90dd930fe3b7877100b1165e250859706f61014201806c9833145c60c4c3d8b9a171261dc2e5052d30e6232850109c6123461bc96913e6255a61ac6ff0dfa148c3c7806c984b153c6124c338fc6153c0484c31855a1d4a617c6bb0eae1cca616c7c50ea530ae35d875f0e6130a64fb89c7940e271a613c54b184b0c2c0484c2390e62182610c6d9004130563688c14983f1e9c5b94c1d8a32180260dc5b302062b8a60cc5191081305e1e485fc982b1b4c0104c13853a0f5a608c6d91041303e3e9886d10c1303608481071809302e57180d3162930261c3870f180f24f44e1c9df13853016121824517732ee40064c03818a162a600c0bf10412ffe1ea81c10bf92ff60b485fc97f722b44db4bf982060e225fbc241070d2fd65f5899097e715442fd4bf18a4a1d2a5f7c8a9125a0d725f6c6d510412fae4598984979f00341088bce97d318940364be786920d2c0104be58e9a1d4c16f851900d92f8e2ec85c697c323245efc05917bb226c45e4bdb8f4e1c3a5ecc897019a2f5e44a800c97ab1b6c27b875097a71b6c36e802097a300345e7c059112a27cc45d4bcd940e24da5e5c86b10c12f264358862978f1e243c3806c978b13d45e1c66d0bf52f061a183f107a92efe20c8852977b12e42e04bbb89e211fa5dcc07d113227d44644bb791362ed6464807c976720cc5d8c8ab13f92ebe10d8378975b03ac2d04bab84521bfa5d4c02f017206140b5807f00d9) (q (ReplayFast.packedGroup 6 0x18fa34ac08300fe38fc34a867c9c7f017c02d8e3f0c82196431f4e3f9c7e190c56686051c9e38961d68e249ca3017450e81f5045938965568ab1153a38f42b98e251b7124fe4cc89ad127d393e43888269c9b37941c389e513f624e24f1c8b313c62072725c01b003a1b7a724c99313f62792723c47b08ee1362722c0a3013a020c52e805f143a130c25184d89843297450e86d718411a5634a8e3e9c8738bc54e4e3f959a020c03f805f00b638fc34b867d10d6190271fce3f105139061ee88369c7f2ac455686430c0a38fc1d68a9c915f22bc4c68e269a6b34d47134e3f874238ec5524e3d87422a9271dc5731c73034c7128e269c63031406983771549389671889849b6336c41ae43c78102017443188611086210471283c7055e07f4716c1ff10413896041805f0e9e1d342f9847d09f1385605180a10f8e1dec4084de3958a1aec44b8daf0dda26c445989e3137a286437080a30142027402f8a1d10e637144098ac10f4a1c3425285e309b22ab4251857308ee378c4104daf8eae38b45644a199c2a2b5456288970d761b8405180a10c8e38cc5648e2d0dda26c44598a051432204c3d28e029433028c050805f00ba21fc42887a10f4a203a4dbc5730b1122b65628daf115a21ac568875f1c4922b66d785e3155a15cc2f48ab9112e2b1435d86e10146028404e805f00ba286437689b1136e22cc45689bd1316389c2c686050c12120456884d9094a21043ce8dc510262b043d2870c9c6f329c1c44db19a6624aa6d7c5e91572178c5568ac515aa191c6d88daf159238d63d488509b5f17a455c8ad50c8e178c5568573112e2b1435d80a3013a38b471a8985131622cc4568991136e16c46d786f09c6b178c5568ad50bd22ae43238db101460284713860915a221fc40987a510a136c62b980a3013a281450588b3115626144ca8db09c671aec3ab8d258f5234943764e3191662644717c1030b6538b63af8a1910fe2b421b8c3711c132a742f78acc86e338241b88e25159938ae1d288269c53191c56a4e278ae6162a712cac50d76225c2f48ab915a21bb44da88ab13fa20cc30485e31559388643b8ad486e31b8408e83711c422b3402f805d00b628744358843108a1e742ca80f701e2006c00e83471042371436f4e21956a04741b88e211c4a020c03f805f00b62874422859501e2007405c84fb0c0619f42eb8acc9c4b2ad4711c61b108938864418acc9c3f1aec3764e09958a1d7c3ab8ad11592221c7044e1d89f6180a704c3710eaa2b143af884315a137ee436884086e32b346fd83dd158a028c0508e0906e21d543ab8ac91c3721fc40a4e198036007470bc6df10410dc61b88e158bd22ae2706c4fb0c010dc61ee8e09023a225c56286bb06e23834709ca05116638464d886ec86e3016c50e85e301ee0dc44134e0f8f721c32706c87f10d62b2456a8e0b8f52380a704c897158a1aec568875f1176381e4fe88ab136a1bb2702cad51c07191c4284e018ae618242c58d0f107137fe45989e31bc937f65d888ba912f2b3444b83ab07422a841078aa4912f2b1444b88a9159a2824413888f10ee2ae456a8dfd111a2b226fec7a910a2191c6fdc5d7156137e60818a9c9bef098c3fb4df58f4a37ce120870e9be309643fb4bb1976226d26f5c4130832116c1fb8aa89bd31ee43874de78af22f5a442c8851081377e3048832912f225c5664dcb81f6049a6d6c5750aee2f424d9c8451092221c3ce4987868a0d1c01047618d761d8424486ea912f377c550820f154a081c10689e51366261c1018ac50d76225c6d68dcb1562176c2e68a9d155a1bac3aa875f0ec21d5c5688ac91bce18142c885890aea37a26e5cac51bd6372c5564def825237b649b8a0711c9372e56286bb0dd61d543af875715a22b246e58de69bd71aec2b98de30b1a03141bc4dad958a1aec41186eb1433028c05087550eae36b245dc75f1069225e6ef8aa1040e08344f28987158a1aec52d8a190126175c55885e30bd217bc5568ab9153a122424385731bd2162c30580591176225c44a800d067e20726f4ca5b1432024c06480d117a1379e43f88409bcb0cec40e4de3866220726f0c86b1081377e10180a1013a2b341d582889bbb129426c4ddb870e317e62f893a9bb31aec3ab86ea913327d444c4dd7839204925f0cbe100f9375608185b49b8b028c050805f00ba1f346e28dd38f42203a6e8c1030715141639c87330a0a138a6e7c3a5051137363aa88149b97188455a4dc9819e0d72663c0d3198d371e2ca837a9b8b028c050886d18a9370e3348ab49b83190c2fe4dbf917601626d9c6431b6536f64078ac89b7710a422d4db98bae17bc5588a9d1b6f15cc6dac0d30b152ede5db88bc9b6717ec55a4c8b99161baa6d8c5b10b1a36be252848109b12f5e44b8bd697672ecc4c44dad902a2b226d5c0d306b936a637589d5976626d23e1c07d0f86233c4d089d49b4f31ec376496993e625a26d2c4750a2a128a65bc8871b4a32443c88cb69b4b2114421863519dd368e41b8da193ee22cc5028bbe9a2715b46894d9f817e0452648c40b1921367628f851b0df5366e3e88d99849e1c726cacd951b2f18bc3ca88409b2b32f442088430c6232426c9cc1909f136464308865085a30926b0c4c11ac1363e292806d0c621e826c6c01f097e1c6c38f87d104a1362e2eb85e916a1) (ReplayFast.packedGroup 6 0x20cc4fe89f11312162c0698e3c9d071d0c56886050c8e3a0a1b3c74306ce386c6e2898d94322af21b3c743156a188455685730c362ae4562808101062b241b3886b15aa1fac32387a90e3621442528d3c86cf1d0c55a8621155a3b9455e8827131a3abc1b386fe9d5f124c76a498d8c0a18fc3a18ab50c422ab47728abd104e0e440408083154a0eb454e80d31b7226344d689331dce1bfc263871b0fd621942098eae9dcf080c1af833110413b964568c53154a034c75ec5ef153923a6041805f18421b54773474395622b342eb8742915727c447447438c7e2ad45588acd0e86170425285c50c4222ac5564dbd9dd22832455c07f14ba020c02f888318a620a455283ad07562a7408a8d9f1542034c77388210d6e1b3c36a8abd15821d261078c468e871d0c5668ab100b6017c2e685d30c811d0e5688ab1159a18fc02e805b0c0a171407c8efd1dfe2a943a187491552104475189fd13e224ec4558ad51b7a104c73cc87710c936f6199838907222f4e43b882891572aa475189fd13e224ec19980a1013e020403f884d083210cc1c4839108a91d2655a863f156217142e080a1013e287452e8be708f211cc30185a107920f2c73c84548e87181455a8acd15a218fc55885c51dfa3bfc2e080a30142020403f805d00b6287452e808300be1d0c08788210e9230845e9816b18d61e8475e87ef115636f275ecacd1d3220923a4cef910411d0e55283330b8a03e4040807f00ba287452e808300be2a7408a8395017a1d0c56a8749071224e44a089fb12aa27e45088ea3106620dc4298aa90eaa0f743d288b31dca3af23a4c08300be1d223a1c5c5017a208477386030e863c0e43b88609dff3bfc5664f019d3221823a4c41308322aa445983db10421d243014eff874220aa77ec63f159a028c04f805b00be190477dc88f0d653be65e9847b1c393bde3b48e9d1a193bd62e58bbc9b9b028c0508dcc9de71b5475e417b82f61a32778c6c10f7237ca777ce5507113bb607283769dd725544a04ebd90421d2c3a684f703fa3af2774c9c30e193b9e00e80bd1c390d9e1b388209dcb180c3a483d89dc71ebc3d48ac10daa2b12770c63f1d32219276fc22904fd3b7603f805b1db703040b54ed9803a12fc08a85c89daf1e943a64ed5943a29744c388209da70ea422a4ed1817a0f52767c20f06bd3b362d8870d1d97270c4cb4e698146027452e808309ba137c24884c29c7f028c0508081010639a471f88149d931e947304deb8142027c6f54ec79a1a394c42a4ec59ca62142761c0a301421d543af880f0f8a2b12760c3431a5d31ae051809d18d53afe4ef89dc9d7b2f9c1574ebb868e208270dc78b0146028470d4eb98d9a2eaa641c98d19060d7275bc7cd0fae2b2456288971d6b1d5c70f4eb3927e0e22758c3951d5d314e050809f0742314a757c10301a60ccc71383891d5b2f344c24eab871230341c348cb919601f2753ccfd0d1939b634989ab935a26aa60ac759106522ae31f86050106017c45588b3803a05a470e48ab8d6e297450e8c21158222ac60a8abc91572b143d387590146027441989f713fa22cc45589bd136a1c342f186eb094a39b274cc87715993a5e24086ea9bf31d5c3764dc398521cca68bc4f717aa0f3c301485f9a2e0d6a31fce97159a21dc74c8ad11b862ac431f860510be104c2148aa9067637e47518837154a0f7442ec3a110b937e64fb88b3126e22a42f1882891530e441d68df90711217e6e18ab11d2e2b3443b885f1592028404f845d08b60e441d083ab075a0f745528aa1153a218c19981030f4a3a9c4fb89f913fa22cc45488ab126e2764497838b06b60904101820f04b22b0455e87f70d9a3aa63aa86fc9d4f0f7474c8ad11d4b181441b485d8142027c22a885d08bd3a8e1f1883690bf3a5c43d86051b862ac474b8e9910bd3a8645489f910653a7e69989a29d3b26f445989f71065217e05180a1013e3a7474f885f08b93a7e1d08acc9d3b028c0508e9d10bf217c4094e9d954a0ccc56880a1013e117422d839107ba20dc4fb88b3159a24dc1d583ad10c62a8454e87cd02062b04120838a9d372b143e388109d33370c31f808300fe188431586769d2f370c31f808300fe19f430b867e9b87370c31f8e9315993a563d788509d07028c0508e829d2717344124e91988627da744c8190e1d39e603f8a5d026202dc08a4dc39b8639e431f86430c0a020c03f86970cf617cc2fa8acd0b9a3a22747c7f51d1b2814745ca0713ad3a2656a8ad1111a2b2441583ab074210fc2258aa51d12281445989f7106e20cc1f187550ed21d645548abd158a0f543678e510df93a260408a5d10a2215471a87a50f5e10645628ac115521b5438e8c3104a13a1e3f6874a9d0b352441b4e83902a204c3aa87a51d0320cc73fcd4910a139f634688371cf732d44d24e798c7e020c03f86210c5619ea73bc7a70d821c3273ac0c51ce139ce072837a9ce312042d04e6f841e31026a0cd41126d39b624084d69cd71d141ed4e6981460284409883b101d398605180a110fe204a34ac87f195118fe34a8e610c7d399e5f388209ccb028c04e8e638972175c26e4e61959a175c72fc883104939761018e5b81a60d7a650c241103a1c3c65089e49cb30e1c72bca0b1cab27c449d4e539416393e4f889c09c7f1dec3f7463f8d2a017c02d86410caa))) (q (q (ReplayFast.packedGroup 6 0x17bc56e8103072a22d41c58237050e0114266812911d626b45078e030f4a1ebc49bc721168522d60818647126e250450389551346239450886910252380c789855700921edc45a47479e6e1d1c1ee83f107ee2c3c5a58f4716913d5e0818adc9e8f0ccc5a0888d1a8a2d1c56e876902060e5441a89fd13e224bc49d835b0716080c11b82808e8f2d2422a8b411e6e095c5388aad146221dc446888f1a8a2d345a38b3f1e663cd43238b430e8e3d5a5f3cc611c5d1d1e22a8f331e8e0f5c40f8be7105612cc268871f0e3611fc126854b0e8e1faa7abcb4114620a24143820303e238cc5a283d717820a941194ed19e6e169c5388f57089e3b427abcf571e6e2d2453885a71eb22d2c43b888d111e20ac5a68b47167e17bc323811702320d2c0d88d2f08aa2d141ee87591c6a3d766a488349eaf3d5c2278a711e6e169c768ced1022e35145a44f579e6e169c7ab8b489eb727ec4fc88349eb30fdc22a8ed10362046a7abcb4101f229c4518888d11062d1c5a587691a8a2b7408b8119003602f40d88bc108aa2c3c1ee83f306660e5441a823313fa0a044f8823712760e2a79ac7af155628bc441888f16962cfc3b48e03141628245068f3513e227ec4ef895b136a27044fc89dd13de310468388350fee249c12282c706293d563eb88689a9f1e943d48d4e9ea71b545a24d4f9a9e2d127a8c2430d8a1c3a4a8c5690d59108e3d887b300fa25442114f4f8a321e7a7a6c20305113d2e3dc88509e930ab41e94f4787aa3ccc22a4f458962171a7a1c34307a53d0624986fa9e7f08a44684f379e6e2d22768c34b1da13cf632185c09e7712c42e04f398cd221a279bcc7f16753cd63d786b9141628344f889df136a27044ee86eb1a1a1fd4283846309153cce0d7818303b93cc60ea816703853cbe3028c149d171fd44dece8b13793cb6279847e9e572244794c56f10253c9e50588509e4b1fdc791c835196a2762790c49d0df534761ed83d3030e2f9245ac07d118e22d23cdc78f1a391e663cc806b0f3525864f989609e3f1bb437986bd09153c7619d8419077d3c6e03480670f393c6631088451e2f17f42fd82df030e30640364f15837a070461e417b93fa269c307817b106d3c4e210865110a93a3e7478bbe9b7b20646de88529e2318d4319806c9e1f18bc318806c84fb09f426f4f0d8c8a1a4429685b09e170de41ba819101e13c2601986fe9e0f21cc65449e593ca2072782c24118131b046044f01843a1bf267dc04119f53bfe3ea842f10c53bf619187d510253bee01780330b413be653c80909de717342cf4ee987263b961078ee51cdd3b9e54880909c931ae435d8b8a9bcb37947248e2e918f27cc4634ee598f60d6a75ec47509f53ac62f18b6a9a631c3469886ea9c4b207472485b09bab00bc01985a2940b10a44344989894a3752474c367159920f619a835a8e87162464486ee86cf23a456483671582281455e86b913121d0c55a8e250c422ab42b9861b1572390c41e8ad49c8721ac412483d8146027432387af107a3b3271fcecb0b6128164c4874306ce169c051809d14ba020c50249898e862ad47128621155a18fc302898910d621942098c53154a3ac475e4e1b980e0e1a6dcc5ef1c852626712888306ce2b044748ac915aa1ebc55a8e250c362ae43a186470c0a18845568c5310a22a9450589f1131236e26f1c11f1c4d23a671287431c3621fc55e8e3f1c2a378c4744e3f9c4a21fc1b38e3e91d32b144748e249dc321cc4124ed59a96380a74cc75f106538a674c8ad49c4b1d0c1b38e251c52169c7344eb79d3a1c32757c2410e2538a62f18e258c7e028c04f805b00be3abc32048af81a622bc5004a0589be137424984c286cf2ad476a8621140a3adc55c83670daa1d0c2d3863f0c0a208477284f70c063b7468b83cb10763b8441288271c523892772caad143a017c2518987154a15cc051809d09be13642f78db9094a2a744c281031323281c4c885b4930f287452e89869dab281475b8ab906ce1b5455a87430c7e016c50e8a5d00be190441083311dca2f9c55485e310563b5456a8d590832282c72a88a89dcb1b5402e805f09ee180c76e83cf1a2e30b43d14a0586ce3adc55c86d5156a1d0c040805d143a29743028ee515a218843c08aad0df615cc2408589130a281c5028ef30f4a1f5c7024ee59d6e016c02f882f18d6190276ac3670c7e1f5c7804c6b8bc631aa75bc63f0146027c757c5e91df53a0e4f889889c632ecc2c44e078fea3a844ec4dcd8fae21821b3c367104a2234562836711d21d0c55a86051b9a2ab430b887715722b44564875915aa191c6a58e349b9b2b141b388e900be016c2bf888f0c8123a63a18ab50146027430d862115722ab4412857310d621fc56a8ac90f52191c4288a0b13e226542d8883d894a13721b3c743156a18fc1b3881f11d21b3455e83711b9a188455688ad1dca2ad43108aad013e027441e8823028238c454e4dcd86ce18143668abd15a22b146d788970d6e2636703883286cf0d9c446836710ee26321b3c367158a18fc02e805f1b9a2b243cf898d10c22b4402d805f1d0617a43204e838c0a164c37d8abd182a2ec475b4e3d93e226d24c6c05f00ba0d9c3cf874300b617a432085930df626326e6c82715a21d0c55a80a3014218146e688130f9a2b547418ab90c2e17b45568a9d0ae6) (ReplayFast.packedGroup 6 0x27d448248d793e6235a48cc9f31231242e4f9890a92f727c44bd495593f62792467c9fb119d251e4fd8946918b281c46240b592aa02d24a5c955129523b64aa88ec919b26b4466497f935a26620f7c9df03dd20764f6881c92fb27ac40e497b93ce2072480c9e910391b2e4d786ca8afb26042be48ff92fa15f246bc97b0af923564c1857c91a725fc2be41ef920207ba467c8ff03dd02d646b80b4919b235405a48c591a602d203ec8cf00f92306466807c80b3231402c48bf917e0162452c8c100b10036452800c9147228c006489f913e003244ec89d001930c636e8c308b2f00cc2cb44238f5e108a4c6c769131934c635c8d309b1b00646c64c0d806e3032602c039180903060608e189db3006476c4d91808636426c0c8871b01225601488949eff1b3c7bf4e698bc639a26c2c0a11b090f1e43583c699cf1b046734f67875e34da3a3c3af0e8d33461a18cd09b371b646cd4c33808630ca085c03702150c5e04c8316985b1b54616431981320c620e5c0970395073604b81cc81b3009c06c431581320c5210bc029042d084e0148212842b00a410a42478072091a255c03b095512b601d84ac891b00ac2464c39805630e2245c02b0915156e04d855a808f0094023455d81361572024c0250091035e01380d6925b0b3c4964f3f91063122799c3a111a138561ce8f3e98a7220c629486d90da38526c4c0331b11367e01f8d9e8987010c2614571814615c2077c02f01dd03ce01780f281e300bc07840f5805e03d2197c0a1065d013601e804c98770ae461d41dd813e0772612c0431849045601f8114823300fc08c4117807e045a129c04104a509460208250823700fc08d40f7805e03da11ac031046909560208254894700cc2514233806208ca117c031045d08c60188230845b00c41164ebd813e3cca49bc02f126d399e28a8ebc9b4b00cc6d24d4f8436089415848958d721b0c362800d042a22544f98902984f1b3c3c186fc97e7012c0a449f987ee388a4eec4c10e45270627a874a936b15442a18812932b20342a288148d132d2465d86891691257627a85fa927713d436a87d90e951a264ae868908522d345388aad084a109c0488413146222344418b47169624ec36689b510a628244fd89f9132a29c4556871b184e15443ec8b45182a18147b349b58d1229c45568425084e02442148b4d12ba22345a3893b0d9a28c46a78995897a399a49dc88f167e1a242148b4d111a2d1c21f8883169625745388aad084a109c0488b410ed2104c63f8b3b0c8e34145058a0913e227ec49d899513f220cc3028b3d105612dc2098a71155a17bc56e81031c5e206c1c782370e42309c5f9495d96922d0c344843f08522d342098257155628bc4468883168e2d2c3d788531416282450689f113f6277c4da893b138227e44ee895d16823cfc4158b0f066631fc2f78b3b15ba3e361ca8bf892bb1ebc68386b90ed2310468682450dd620d4163895c9f1733f434849cd93be27327c4c27509b13e1e20f88529f0b012c0a54f83893a360a7b9c7410c0124be4f8892e9393089c37e48c993f6272245ecf750f7601f446489f5117a3dcc3b3876500b13e0624e87029eff1e0c3a585150df53df60dd83d49ef71df43bf806c9ef32f1c4214c3f854a0f4a5dbc7b50f6e30fc7b78bb71ee5231e463807c987f3dbc7ba8c3e9eef0b4c1584f758c1e0fac41b4f73906a20cc1f583e90c1a01627b8c2f705ea0e1a7b7c4211edb193442a4c3f976e30fa7b5c0cf07d60d727b4c17f06b9194e329807c9ecf17ec59e4f658a9e151c3a548c380b226844614f638eb220d27b0c80d0a3e204a7afc1b508b93d6e1998103072a0e2c49f85b69eb332d44c94f53868620821c2c38502493c8e79187f49e8f38d479bcd4918293cd635b88208d131a241d58b4892bb118c4ae4899913200324aec7f70fea0c542838929091626844ae4bdd862a01645ee892499db33b41e94ed180b2122c45f895b93de256a653c2e905ce0e1a4acc9f512b131261fb88428d131a244138b4892830d2c41049378172061407a492d83e608ca385c04b02811a267688f370e160c84193844f125a2d0449b8689169124d60fd81f907a51a2679f8b0f065a2d1c229830f10ee220c447874710562d345a58b3f15ba1a2449a827b09a21bfa49bc81f0d9e1b4c15883d28d130cb45a382710d121d543ac86fd0d9e2d1249acaab145e29bc1428203126a2d0c366871d0e3e1e942638d5f11d524d61ca81030c8e0ccc3d78e03141627c4497893b132a279c1af838b071216dc62480c7084212a4602492d8e163b4479b8b49065a2d1c229830f04ae21dc441888f169a2d2c59f8f350ed22d0c3a38add0d1223ac3d287a91ea61c72475ce03116b3a343fb468982060cb45a3830f04ae2aac5178a6f046e09c44688b0f06660e541c58939127a22d44fd89df13f2277441986890ffd1d1e02585ef02911c2e79b8aad14621d1c79f8b0f11d60f741fb83f507e62d2c036849d16920ccc43b888f10562d3459f85ef15ba040c1ca8941099a1c2c11b827507161c0c49c87551eb51c2e32383330502080c1ad8935125a25544fd899b142224e42db8e0307161c2c3d2893692830ccc1448287040608dc1ad8ca7071523ae3a38f3f161e3cdc22a81c516920ccc12b8aab145e29bc43b888d111e20ac5a68b47167e)) (q (ReplayFast.packedGroup 6 0x4114571505987220e6441485db15c541261078fea8ceb412433a50578c16181c5ef5035866a40d282ac35f20a7205c2c286eea0a31ebc5df504f840a082c6d6504d894a343263dcc7b06bd32166428590a0970e64643c0d3190e36d2824cca916d5411e2ba857717ad41162ed9006a0871bbc5da850f17bd410655f8a8317c139d61078cf119ea1bbc73a835ea07f08fc11d8bb8a07b1554345503b9dea31b46808551037e19ea81cc6ff0df640de16e822ca06b0f7c105835a9b2b270c5068bbe9b271e046c98f111081364e3cb86cf10860b6c16887010e9a1d4424c854b1b2519d633a8d95206a2db2807c5731416283c7418d3b201e25ea81acb6b16de2d3c58990311fc20cd459e8b670ae640a45b2882707220eb457080d31f56282c741892f206716341af84810406360a818c6cf0f02210442186fb0a42065431c4d959b2a2daa817cfab08320e4c120902e9b2b2dbc6ca8b12a05f395c7ef4d959fc236545a7502d87262fda6cac3351f56282c72a8827202e0e446ca902b88320e22814c6c10f722554813ca0910a14096366871aa04724645eb86c70531408624c847e9fdf31e47d54a378d9a1bea33acb630cea0ecc51b8feea03f107420d8be0a03b29445669011172d28de7f08b4f0afe2dbc51b8a7714722bec55a8b1316da083c19a901116ce1aec7d58a0b125e39544bd85790af610641c98387071220f41af823902060f8406c889f11b9406e19d8ffca0330e441ae50178bce401a80ac8db117d404e04d80970d21404680186350c6640165e38ffb9922210a7f7cfef082640147fd8b289df32ad477c4ffb9ff62daa807c9ab0b6240043454ffb9ff62d8a806c48d201700344af500188de14b42c58589019a141c8004ffb967a2d3c2098573146e29dc5598afb16262db41078335179640344f1881d13622614495900b0b12121c1c98ffb04723bac1c3500d8d721aec5b287d716cd402e3028841108a1d541ee86f10b0e0d82802d0051651402619a8954a00b2cf47f09005169d401e1d68828a00b15cc5b78b6116c628dc53b8ab315f62c4c42a820f14120e4c7f54fef90ca2ca45898fef1679400e420884508162f1a7f7cfef16c54006246895712c22f5c36284ac9fff23844654ffd92aa28227fdc33506be20f406a80cd07ba0f7c44e8845117e18147f34ff38d7e1af435c803b1c4e03347f94ff983963fde45288fa9feb00ec2998ff3895a3fc600689669fdf3f845b78b6115f62d3c1c98573041e2acc53b8a371fd63fb65048faa9fd70cd46408cf512aa0d7c41e86bd0d7e035406683df17ae36fc7f4c6071fcf12242c44fe5913a25b27f1c8f703953f865b78b610c8e2d3a7efc33b070d3f7614f874e8a87150c2a684dc9a3b0ab468e4fdb8ab2155c5f04fd98b66040c5744fd796ae2d645aa87a70e653f56076840506ed3f4e08185b69fa306d40ee4fcf8f3601b425087009f9b093c3914fcb966a3eac5d24fc9855a3dec3a64fc7811e15247e2c753140e0aba7e1c085011219da7e0c043007e171a7dfc1bf02313ef67d58ada9f7715342614de98d8237a27d9cfb31f732e6c3af8b889f6f1e9c3984fb5837605aa7d9cb9b1f5a2e227d8c08300fe19f21b8c37115793ebe724875f0dd53eb635d86ea9f233e445ca875f17053c260188f089f57106442a4fa988320ef27d3c5510fda3e96045867c9f471b7433cc345104119d633c808d0ce93e8604480850cf93e7e36d88209f3b24fc1c54f9b837e046a7ccc6d70e35307e60f8b749f2f0d1441081f706e93e561bb837d068a08ba7c9c33b0d7608e41038295071607bc49e4f918eb21da45c04f8f801e00441a64e198ed22d8a6cac10315c12a6654c8b289b1b16840c9859a94cb18fc30f8a64953320d41f18b12952b0cbc16c8a91859a1d32546c475092a29c2530c01b068e2982544cea310661da458b4a8587c61da45348a819a2220d253ec031005e0df253cc04300821c8a53ac5ad071529c63a58a070f4527ee0f989fa94db1b3c3a686fd03fa27ea534c20f189529962f98623140e01b2530c0e514bb0de41bb82db045d295627b847e942f178c4154a078e960b4c3a949fb859e08b24fac20d188127ce36b8d8c93e322246ca4021949a00824f7ca3513dd27b651889ec93d729544f549e9947a27a24f3ca5113cd279652c89e493bf29244ef49d39452274a4d7ca21135d26b652289ac934329044d04999944a26624c1ca2d1305260651c8980812328740484953943a254a01ec02d007924b6018892c809b00b40264047812a011a024c0950091011e01a8046809300d40244091942e024200cc0190121005e00b8090802b00540484021951a00824f7ca75004127b6538802093d72a5401049e994fa00824f3ca910041279654c802093bf2a2401049d394d200824d7ca61004126b6542802093432a04010499994ca00824c1ca6d0041260653c802092a729740104087810e0082042c0850041010e021802080830104010403d807a0082044c089004100fe01f802080b3254c02c400d92a6003247ec95311f901f64d0807c914726844514971934225c2460c9d3118122964e988a4913f274c44f496f93a625ba469c9ef11a522764f7889c920f27bc48348e193de238246dc9ef11b522e64f788b88d9727d436548ff93ea23fa4b5c9f512d5246e4fa891a920b) (ReplayFast.packedGroup 6 0x411c2448dbe9fd7231c5da8dbf20ae12242c844838aea120c2c44ec9866a2a3c5658ec912562f344a283891dc602bc1df4ec9866a41cc1ae80cd151e2b2c7718ec912713b8e1c48f711ffe042a764c947077e419c1de4e338a621a2a471ce33072638cc1d99023211a3fac321864d0c96191c42788e320f20d9c7648ac91dc617f476e8820a0f30cd41d99079108a0f7441e892b128a424283cd0870eaa181483c8a35208a421451050798c0a421c3aa90891b0241e4842c0d320960d7c40b8da6a0f32f1c5f486250f4a422c3d48b570c4a2fa45e3907915d1238e19a8843108242141ee84090c0a0d9c4958be9179a25140118a1514360efc1de82f11182232c4718389070e02bc0858239113a15d48254feba126421c7f583671bd6211442a83dd141624bc41e4feba1263eac3aa9089066a282c5048a0f1c7a24bc4d58c6f0dda205c35d90131fd628545e38a86a127210c1ee883d1fde24aa848c3bf029a17f2847c6d50e994236101820f210e210c420840906ce2fa401987031481422e0318aeb20f22d62843d08b210e2af4764878115921ea4562508b94821e043c58a490f522932843d0891afe36045e3908197061ea45c050239c66408c326908b21022efa841c6bb16ad420619a8a0b141a24bc75f8c6f20e640d441e83dd108a210c1b386272106421c8405083941624bc41e83dd10861d5442283671c7a189c19a903520e631bc5068ebf14121bb435d908d142a286c841508d8eaa36045e38b95150e2b0c83f508b977e38cc105820f0052408c323864d0c860cd45058a09141a24bc4a38ebf20e64214843908921020d9c42283dd0bfa05346f583bea113189c6be50878eaa285450d8a410f1641fc5265085908621041ee840906ce0d745f480d32111408e719833510a2282c5048e3d125e31bc81a908500de01d4811883d06be0f740698845108618141b387552106403c8438d7f211328d48228a20a10f2b948228b52a1071bb440b8feaa0471074428807700ea01bc505892f206a41cc19a8c6f141e26ac5048947040a421c841884507ba0d741df83bd019a066c34686070b0636fc811897aa107083c19a8851141624bc6378a0d1d7e18141b3900f0eaa42246bf878b005a00cc841508999522d4a843c41d1412251c5058e55066a210c1ee83bf03460e22842c4191c6621445058a09128e24bc839833518de42141ee883d06ba0efc1078205019a055447988f50812102c8438a5b06ce2af444e88411ff61e045625087841e282c4979073066a31bc5068ebf211208141078203141624bc839833518de00cc50a8a1b1482227445285750c0e25ec84386b70e0142268408be9108142167198851141624bc839833518de2114421860506ce189c843835f01a61d5450789ab141638f484286f30912404c7fc868ca10f282c4979073066a31bc10790858eaa283475f9081005a00cc50a8a41201e1e2c841ca35149a1fd42aa85d709bd42063aa8cef1afe29fc55d8b8320ff1fdc3fa83111fb541f612c8fde9ff715d4363897a9c6738cc3238af91ff60e4483ac5d710513fee83a8ffaa0f3176c2e285c10222043c0b586030a8e11e427d8fc1178e41de36e82a30e993fee5df8a25154238cc3218f1717d20adc6bf8aff0c4a3244421878916061aec3aa8a0b1c7a24bc37690731ff538ce7199075944a2a846c08b050f5241e27d4c5730b6538ce4288a0d1d7e28244a38a2515420cd471982b707be2fa44208fa90eaa0ae414787f716061dec5824e3390a2282c7419075072238cc30580d520ee20a283dc57312f541de2eb8e2715f138ce5128aa120ee35fc6c08aff160a38cc83cccd5160541de7fd8850a0eb2144505892f144a2a848398ffb107a0f7442288430c4e2f1c6778d7f16062c147198afea0e70cd41f080d506b93fee5068ebf14160cd47418a63144a288c5508a9f1afe360457f8b050412410c6df88bf208e25ec35e86bb0dce227458180cd200618142c74ba98cea2ea47fd8ba2a0e306d422d506f80320054020506d86ba05cc1df506b9dea2e4281bc6ff0df607c481b506981520552694c6cd1a51418e36686fc9ff72e947fd8b48a0871dac2ac87f4a00b083c35c8e6f0f82410a7fdc6211baa2c1c566901d1e2e35fc6c08643170a2e741078e329f6b083c3794dc18816324460c85230c023ed42d14ba98cea2ea45a58ba71b82191c7498b5c9b832c241c98fab16960cd45058e551d262d7420c8389202e040c5774ba987662ea456a8f1916992ea65d48aad14622bdc6e086471676418c7fd9004a0cf0bc444d506387220e6441485db15b93fee5568a311b82190c78b86270c4a418c5058ffb178e33bc5a2905d168d3fee5188aad1ff53c5e4228f171081418e1078a31155a38f4497883d07ba210c42287550c4e2f1c70f8b449b8328c45568dc1200b35fc5a04dc194622ab41078d81168e38cc5a28cd5a0061894313900497530cd41d98621108a210416f8f1900be418c7798cd517523702832c5491ccd418e310884507ba2ac47d885fd1bd605346828a1194220efa78cc621108a210416f8dd51e3241840c8806d183218047dac0b91f69418631085e30b3d335616f83dd1baa1734779859b105203140c88523072201b41ae8deb19a9417e3e2871aa0bb1ea45df4a119296284282cc20f20b20cd41af905b81a6)))) (q (q (ReplayFast.packedGroup 6 0x66a865ca4f2195433642a8a0b1412283c4978947135631bc41e83bf077a2f7c6df8205215625dc48c819b80ee01e40cd82990eb2157434850cb951e273a864cb4920f30e4c19a83e320f241b67ba89fd13ee24bc4a2906ca0f32aac517833507c641e442a8a0b141224bc72a8cb5128e0e2475183bf03461834855507994de2aac51783350c8e273c8338b3b196a41e456e50c79eea34447b550678c96193419a83e3139e27f44fb892f128a31e41ae83bf077a214c0639066939f192c326833507c63a8c41a860d18e62f7c4618bb5139e431c4298a0b141224bc4a390ab077d431e19a83e30f7a0bc43db83bd0eee25244978a6898e70cd46395015a02a0362862ca0113561a32861c0c506c143065d88834a1772f7c85d8bb4a17f0cac40a50bd8f722e3a85dc64b0d0e14c43068ff90d2142e63958298a16f127c38150b5893e168a859c93319d2049a858c49f0b3542be24c859aa1570cd481a835d114a02a447a8154908f19d44238b7d16160e4c85550ad833e1a32786c1cb1e1942ae3048ea313fa24bc741833507c620f41ae8a69174a080c0698b8915e241145af8573136e42964bd848120b71adc37f4847866a19d41f18419108e28ec55b8afd16f2429403b905b07322b8c8228b510ae619448568854a0b70cd41f1905b10aa282c504892f1a7632d44a3835d1d460efc069858303462b8c2d9904516a1416e19a83e3034e19441df8b51129224bc82d835ca14b2bf48558393156e28ec19a83e31d5242944294ea9866a0f8c3de87c105e22dd45b983bd0daa25244a5892f140620f4534883504063aa45b850aba1562bf2856ca0b141225ec65a89471d4620d41de86110c261cac0f682bf1186248414c50ab94f628ec55b83932151015619a89fd13ee24bc4bd8945077e0ef40f6872f053201541058155019a0d82854c33507c6429c67090a5941628244978cb5128e41cc81a8ea3077e184485288ef1b7d429e19a83e31182231c47a90a71d4620d430886131b7e31ce81a82bf18e624aa853c33513fa27dc4978945214a0efa423c33507c6182475189f7128a31e41df83bd10a62154178907d0c123a8c4fb8c7910aa192c326885307c60cd44a283bd05e20efc50089ab13fa24bc7418cb5133e41644238a9f14c623045da88f502aa03541b0858b03c6425a423c393108d37de06a8360908f3a0c82c88550c9a214c1788d05125e0cd441e9073206a0d7410280d31bee41e4423507d8c96193483e8b06a14b0cd4839835d214703340aa507d8c123a8c4fe892f1d060cd41f1899f151e2b2c5da88f120b2055406a83610b16081484b50598aee03342c54e339386240266cc64f19b134f63278d3d1a35211e5398aaf108d37de54d8a5f108f120c343c64b1c65120e4638483176919d61d98675108e2c8c5148aa516421a1c5878dc18c4221044228dc11e2d1a1e5908b1515e62c7c20c8687154a28a46bd8d8119aa1d5458e8b1b0f52214c5058a0d1c7a3afc6fb90588d0f1a1c42a8a0b141a38f472a8ebf20f9428635d8b1aa0fb2a945148d7b1b02335482c8755163a2c6c3d4907d0fed427e58e87af1631427658d87a916391a1e5528a290c86191c5888f1717d20adc3268aa314ce289c6bd8d8119aa41143aa8b1d16362b643d488531416283471e88ab1d7e41643fa907f0fee099434380d10255120e6df84831131426e271896b1769425635f86bd113141665528a291afe2c5c6bd8cd50eaa387c58d4dd78c8e3ea2423c6750766211c5bd8ab91bae2cfc78c8b789baf2bf455c8a3d066a35fc5b8820f16f235ec66a875516ea1aec37689b11376278c64b857320b22d425d4cb770f522dd2423cba9108e2e9c6eb909515dd426682b8db5212f15d42bb8898a12b42545d14685834e072434281550aee412a84ac41919522d74323857321272f9c682509189021bfa846c6cf0df9422e4638bb5119622746df90570905421e0fc82aea0f3176c64f4dd79a8e2e8a64fc93914120e2442a80f9193d211e5d488470ce9238e023826a908f0cd44238b0b174a238c1cc8af1208a375c811c57316bd238e5858ba511c62d7c2b983351bad38466418e269baf2c2c56a8a591afe42246bd8b890eaa2f1c1078b9b0d76369e4f18e1091c70cd456a8a591afe42248228d7b17122bc43aa8bc7041e034c5cd835f0d76369a423c8e3160e0e4c4234d6b8bb235aa423c8e3108e2c1a44fc095013209ba423c419108d0a3614683c0908f408c843885510a63414321864b0c9a2b345288335108e41e44958945113e0adc1ef8be92121227e842907912622fec4998c8f19d224ac4a28bcd16b62b2c5478a4f066a42343aa8e6f171e12e484585c10b92162c2ec80f9102e15d42bb8aed1bae227a846cacd14a235ea44fcfeb05e20bd40f7889ea1172b2c54780cd01a63b8a83ccacb151e0cd41af80cd01a641e449c8ee285d70bac17a8266a0f342145658a8f159a29445278cf120f24122423cacb151e293c19a86050c16181c2fe814d108e24ac4a283bf07860f7c1788be0908f18145658a8f149e40d441e905707ba2ed442387bd0f6e2e5c3bd8b9ca10f42145658a8f159a294452783351416282471e892f209241e41af5023841e421244fc89f113a23d44658155204542165288acd1afe2e1283cc8170b0a1bc43aa8d7aa0470bc41e14fff8b22) (q (ReplayFast.packedGroup 6 0x293c241c64b0c9a24bc83990351caa3a0c19a8419070e08e411e8bb520ae41642414079960e01e48178b8e9d9f413c2c085590d1501e65838b49141624bc83983351d9e2d2403c8b0691f306741c4407995da1c14505892f20e640d45658a8f149e395450483351fd62d6c2b99049141634ec50485730b62403c4aa905708de23e44b1807909593b3e5658a8f149e282c4978e8301a60d7c101820f170a1b3484886cb8b221634303904e8a2b0024505892f066a0ecc76786430c8e2c1c5d18b6b16b6106428a83990d953b3e7678b6a9fd73fac6b54f0d972e1aec5c24079941e26ac5058d3b00f23c327fbc68d0d1606740e585591fed3fae07c902a9d9f2e8c0048a0b125e0cd43108b071fd62bb41c985e50b3e42c40628ecf17093fae0048b071416395419a83991fd610648178389171e426607c8c6c9fd7002458383991416395419a8b5b08322fe2004c00916f13da636e8820801300247d54ee383761802764c1cb118223ea6e4c185017203ba004c009000a190c3238ba316b610644298887173a1ebc77a8b8e8a2b2dac3238b5b0c862bb41c985cf0a2a33d464f46cb8b961452162c7f50ffa0b1418a45158c4237542cd859f0bfa17ec0628185017205ac23a851506ba023403f83dd09f62f1c424411f866a1b2a004cb7916d60014004811f1f5533963c088488d970f847b4411f960e1b2c5a48acb0732192c32686430c0a0cd45d18a4f151e17f40a6811f10a6221c5ce87b7176a415c1ef8ce520691b2e5a48acb0c8e192c3268ba3149e2a3c20c8393177e3b241ef9057110e2ed43db8b9c801300147d58b070d962d241cc864b0c9a0cd4069828d1746293c547841900122efa365cb491596191c325864d066a2e8c5278a8f08320e4c5df8ec907c20f7c4438b9d0f6e231c7ed88f703961a4c4d38e831caa41647714685806e00e41c746758f021c02105c33507c23722004c887173a1edc0048e83125e416481a907306be081424140098c860e64069828d149e29445668a8f129219343258bb504161e9419a87af0f522e3c5cb86d5001205bc1f08bc70cea0ef2004cb8f172e1b54547839901a60a345da88f1134e252452783351fb61a4c004835f0d0a24cc1e18c8f05163fac3a687811709002648d88f1066a083c1028299212e42641e1898502aa278c00486ca851b026c04b80950d2604ac45589a684170cd415b83df04162fa482585fd212e0534146467585161d3208fc84f177d001600286751646047c5878af321b2437c5058e5521c1439e1f28835057e0ef2872c7bf1ea1438e20e841b176943868708e931622106419d839717f1438680b8ad8a1bf001433a8b23023e2c3c86c8b151f56191c7498b1093eb1dd44fa50dd867640aa86cc005163d435642a841b083a20dc419868b0d0e0f942858be0a1a71794858411f95e6047c1cb8b1f162a18245518a2715b243545058a09141e3a0c69d8cb5135620dc41983e507ce411458886470ae6434a86acb1508322b6458f8d05208a2c4208fcb15163e106408f89f7196a31e46828b110676175c64f411f962a2bcc58f84190c122a8c5338a27106e20cc1f283e721aa436442a8a0b141e3a0c72a89ab0d1a1a2c2858dbf06760e247ef811f0472411c2c550db954a005400c801713a5436658a8af3163e4354304883707ce0f9441984191546299c513864d0c960cec86c885314163a0c72a83891fbe03ec11c823d0905436658a86471622192c32687551546299c51387a521b22ed45ef87730eca2c5c58d86cf14db29b441050d98f4a1f043de8b191636435e36a8d00a1ab2b64304883707ce0f9441984191546289c8228b110c8e15cc6828a0b141e3a0c69d89ab21a726dc2d9868d0a1e229447d819d0395433e08f868c9fc732d47514ea98c122cf2639c6cd1a29211e80986870d1a068e46381791fc502be0d180af02a90016423800518e538de2f18d5298e72e946338b4c800b211c33a800515fa10641c9889b956e28ec53d833507c626744fe89f7125e251463c835d077e214c42a8ce102e602a475481a71135267619a83e31d4620d42888c730c2a05dc0bf83bf06ba24bc4a446158c2a22944ce4005908e19d420c800515ee38dc1c88b07219e43461ca8ad6a19f179c41450cd802e266271bca23153e0cd41f1906d1c6e21545058a09125e32d44a3883d06ba3a8c1df83bd0576078c054860d117e230c4528907124223d410a81551176432603b82989c6f191c57c8e93160d00161c98004939f0d8405480d891a7005c4f34005a1920cd41f1906d2196066c4fe89f7125e251463c8c6f107a40d41ae83bf077a34144298855040a02a4178864d02aa23cc47a88db123e036414c872f12f6234c00290671d262aba0cdd06d066a0f8c75188350c1a31cc001885514162824507892f128e26ac637883d077e0ef4102901317be230c0cd40039d46181419a83e30c8e273c0018aaf0b9a3bcc64f80c517dd273e69f8e3718dd000e32683e3106a31cc751860d20da0cd44e788a5000600dc47a838902aa24e44a383bea0db0cd41f1906ca1970cd41f190cb13fa27dc497894518f231bc41e903506ba0efc1de8d0510a6215410280a905e219340aa88f311ea236c48f80d905321cbc4bd88d3000a2b2c83350cb866a0f8c75188350c1a31cc56590cb2199066e85589771242) (ReplayFast.packedGroup 6 0x37045b551038d9a3402757ceaf042d44062e890ff8c5642c286bc5dd0c2e42c25dec5d117793abe4448ba2842f001486b888d21ae273c5918b1515e62c7410b86430c8e3abc58850fd944e43ec6df860d0ede20ca87dc60f21e70f9c41b4eaf8bae170425284b916321ebc20c8eae842f43cc4e78b1d21ae2c8c58a821715e5289e1f2846f8ee220d210bcaa314ce289c20c8855141628245068e3d1d06245472a8d3b1c9e32d475f90fd21e20cec87f8b19217209046f887130e1e43ec7ef838f08de0e5c63f8b110212041c25488a31132242445b8bb5042e011c1888268a1ff0cec87f8391075a0e2456c80f9020631345884de39a763a0c6f18fa89be3341c3b48df1188143fe50b8b0f0c1220cc54487550d9a31fc37d8b11090226da87ec7a50f521ebc58d8b190daa340438e871b162208dc25290fb142e3b3c58750fb87223f7a867ce831a7626ac71390cf1f5143e673d8832a1ef0f9441a50f58ece20d2879c9cf000a2c8444190d69d5f214c5058e4f1d5d435e4e78b1ea18f09047ef50b98d8a08ec38750a58bfa37242d149cf800a000c58590b90726273a833ce7b0d1d273e5858ba5139e2e2454290d6939f2e944e78c9714063a8c3028b7d0c1240ac5a649cf974a2df48638b4d0c123a8c50089ab13fa0cd41f18b0b20da41cc625820315a62a5c52b89cf214a419c86bc88d174142967418335214a16224e7cb0b0c123a8c4fe9073206a0f8c19a8a0113563954836888d139e2e82862d0c51d45431e5d283e3066a0d740628e36a173000c0028ba7110642e2861c8b9117d42e60018ba4a14f1a2c0d08692a0f3156428787f4a0cf081482790470ab223dc34981a10395273e5698a571fee1a343458559114a23ec0e5819f0711226e363889c80ab127c004c5cb0b35000e0028009111a000c002800911062dec1f18afd156e29ec19a8b770832226c59f89cf10aa3384429906713ee25141df81a700a9419e3d48b750f5e2dcc36a87a507c620d43aa876914da2dc25dbc1a7214d273e59f83e3156e28ec19a8a0b141224bc65a89471d4620d41df83bd21ce184430987550eb21da445288c316ea2dc446fc8f512421b3c37e820306c203342c1815512f601dc0f6c1ed2171226e1c9857f1135120e19a885514120a3665a89471d4620d487383bf0ede05dc30a4003866a120c41783e300062a7c531828d15ee182475189fd13ee3a0c4a28c7908320efc1de885519c2214c0d382f10c862ed44788afb029a2bdc2fe86030a2e19040b7905902a90a3600184830012001420c828d111a2c12146ca6314462a7c19a828d10aa341467088530c86193457c87b70f521ebc2e685c1187a232c5818b01097e03e448786d5104202fc4cc81df048e0e3c5db8685996a24e2146cafb14462a7c1f18335141628244978cb5128e3a8c7ba8835077e0ef487386050c1a1d543ac8769029a0a2c45f88a511862c0c57f890711ea2484367874d0bfa18042a5828d02aa001c054821506c10a360cc80770cfa0a6477981e32185000e2418009000a000c20c888d07c60cd414688df0c9a192c32390790c123a8c4fe89f7196a395463c88530d0a015454d8aaf0bb60e4c64f4055866a27dc4a283bd05e20efc4fe892f21de01f44608bb5124223d402a8577212e05541028df691bf0f8c19a885514162824507892f196a251c4d590ef1d463dd441a83bf21ce237c30686090eaa22fc5a388db0eb21da45a28b410d9e1bf410189ce851b0f8c19a90d710aa0a34304906d1a233444751428d87320a3419a90c7145e29bc83350d787320a3419a90c707c6282c504892f196a251c877906d189640d47518835077e0ef45a382050c1a1d64864c8c321562484864506d873236aa48fcd1106b90a36555860901a60a3246fcaab0c12435a0cdc5790b61000e0048483000a066c323864d07c60cd448f84190726000c83689fd13ee24bc72a894506ba0e241df80a90216237c05750f186261dc43fb50ef804e00a41b050eb8ede1fd248fc64d111a0f8c19a8399218e43ac20c800313fa27dc497894506ba312c81a83bf077a031c102815511ea247c63c88530f6e1ea414c50ed81321ff2875c3350732431c5458a4b158e106483350d78136025c347502f9d4639ec345419b8012120c7d58a09196a10641c9819a9fb7026c7ed44838012001424188831611120e0048005205e220c2418b4a8d97176c4154483911a2e7c5298acf1526435c50586cb0726120a365c6cb15de43a61d68d44a1c303e47d4505b894a3b3e2b985b08d97283c4d58a0b125e3a0c5298acf15260cd41cc80d304160d7c101820f0d962e1c2408ecf20b625ea86bcfab0c8e2d744468b9f0832214c3d287a90f5e2e6486b8b90a1bf258c25550d988de12b2865c5d7177941ae35b8cf8a09315042b8502f8012001420c902f2092282c72a906b15de41f61d68a16a0d70cd41cc8389070e03e4081824116ba31b45c850499a0a2d7442a864310a641244468b9ea0931ebc835502f8012220c002502b8bc642c27f5cdc90bf93b8e2a384fa80f33b8c2fd400980122c1c1c980788a2b1de437d407996f20f8c19a807908322d243048ea313ee251463c83bf077a214c28a885480f32de403c8b068a2b0bc483e4079883241b42bf8419219500265bc8b070726002428a8b071692282c03c8acb151e))) (q (q (ReplayFast.packedGroup 6 0x5040e880910cee1f7c70651818c1228d4017802d00260044007918313a60d348c08a590852219443186431f36154471d8a21075a050422b81d105fe02428c1c3a114f9460651a917f8c8e182471d8d47144145ce4419172a2fb17f44c0517b8fb23f128bcc5490c0145ce8bc884486cb3e3c1b29172a2f300440079177880e0fdc1a651758b9a3bea8b9cf8f080e29f28b8c6691301387e1088e1e895b258c256516f8f0a1e0c036516d84821b0c1c58107113945ae0758376a2d301a403387a0a2cf129c2548bb8a2cb1034207806c9aaf210c42086fd032a355a8b1cf190c42211442083ff0802148c036516182c218027f5d12b0c2e3faa8afc9fd106945762b980d3190616328adc473098545664fe8e3d0dd5455e3228fd2a2ab26fc387515385a60f628a8c38917df2fbc49c514f87aa0b441ed442386661ae473782411362310c5e6870f07160e1c0d48422a29b0bb40f38296a29733741ec83031eed445e35d91171d69452671e892f0dda20641ad505f8a02122a77bd1170dd537c611487850f060dd41bc819100d92f3e55c8017002a27a24dec209179d256636a905e929f0fa43ba88348d071afc19b895487031da435c87af1be2214c4de83810e1a34c477b89bf1c9e00ac2868cf1196a276c620883521da1fdc0c082c7118624a44a783151cde10641f643818f5e37c442988510d721da401d85390d06276c4ec8e3d1c9e32d462086eb18ea341c419846312b2258c25585a90701256628681e112b22264245857707030e044bd513f807644fa341c7af1be2214429c803b10a626f40d686b90ed243b43fa88c7114225d44b391490dd62fec4ff88330a121a0c2ad51498a72118c28384ab0c8e156a6f8c7af0d721da45058a09141a38f47278cb51d7e31043758c751a0e37c4419883521da1fdc163850d05ce06045ee51478b9a170289fcbdf227d26f63d7876905e60ba468389bd0fed45161cf88d0a28706dc08a51418dae1b644ef513f8a7244f60d68bb4a2770e24179838aa273031c19c835c9993167c2d08195199144ce02584da97b71b045ed4fc5903e3f12851c49b00113c3e00b8019007d2f660ed814a956b1f1438e4a6d89421bea51cc61b156a28e47874a238ada1ad246fc32b08b5120e1958810851b085c5ec899d160a106414685e9160d0a365318a9f07c60cd414688df10aa444c4298ce10f4a1ea43d78b03160229b44fe89f7125e25141de83bf034e120a46fca23153e0f8c19a8a0b141224bc65a89471d4620d451383bd077e184430987550ed21d6445288c315fe237c5814483976a23c448d911506c237dc851428d94c6288c54f83e3066a1a045838483051a2824889885319c21e943d487af16062c0453689fd13ee24bc4a283bd077e069c03e8921222a312c1c8888f105144560f182bb053129b636a83e3106a1d543b48a6d15fd120e5118a9f07c6120a877c2bb042943261b090a3078142ce88a89fe83cb079410a499d842e447c4ce428d87c60cd414650ab81a6049a854c88f202d3bbe4a48a0b21dd287e01380251a7e31bc8598a1e976f1a0430a4a1183ce099a4cecbd9042e43245ce8eef226642ac5658a8f149e26744fb8bb7215126768558acb151e293c1f183350d023a8c4ce86130c222edc495906d14222bb432885d516b544ce1cc9132a1570f8c19a90ab13fa24bc2ee8b4920da44ce2f58aeca1572b2c5478a4f215244cc32785d116b542a62ee8b489ddf0e4c20c8b9d15962a3c52783e3066a2dac77789fd13ee24bc5db835d169203148954eef973a2b2c5478a4f07c60cd43408ea3106a26743b78613176e24ac50881a703560efc777894894230f8c19a90a9215628448894bb787c60cd44a28c79077e444c6708bb6a26f1da43fa50ef877a1ca442950c997b20f8c19a8b9d083221545058a09125e32d44a38ea3106a289c1de83bf0ede1d641c98177066a0f8c8778c4b040a2b2c86451358c0a3a8a899cea3144e184c308901ea263252c501512f991e25f2896c1db0d5d44ae30b859ea2533ff442946318c6221125eccbd9224f447c10b51258ae638ba891c6c911393ad61078eb4a243177c414511f911e44762f4882497b32f645835111a00618c4888511b9bb2346471a5119818a163288bcbfb1201445675f87f4a1db026c87651138836443e3db8852997b1e5465e510d913e083c55d51019d5e2d9c5248d7e9d5f44043678781006200cc380463f8c7e44322d2c02f006628c431585a48c7f027c051863f0d692f66757821717b2190c5288acd1746443c5b55111a0063de42048f0ea21f186c78b510d813e028c35951058c562112842c03b006e16d280ec7a910a509be137826b05ce0c5a7e5c6c112a92f667578b9d1746085c1d9901d15da076c2f58fcb14122f645ad8b6b0c3619543574bd987660cd48828b490ae633c467a895517b21b84842510b8ab6442602c897897b32b2c5478a4f170a083c35e86bf220e0e4c5ec4df7866a0f846fb4bd9866a40d4839835f17b236fa883c4890ed63ed2880cc69081627c280ec335042e0ecc1cc841910aa282c5048e3d1d0624bc69d90350416441c5ad901d1692034c1af820f210b42145b5501d8c564404004901d170a12046ec510795962a3c5278399220a2d240698db70ae63ea41af858d12aa03f410284690a1a2f42882cacd14a2) (ReplayFast.packedGroup 6 0x266401187550ed21d7c52689df0f8a1b54518874c80470ccc1ca80d3041e0d7c4958bcd01fe24bc4fe893319d231e450d8a150046311c4a78a81106608f41f586090c2222945ef88fb176a07341c28ce09bab034c1ca83331436285401680130022008c007803107560a1453e823700421da454083eb07d2311c1af82091baa20cc4fe8e831ffe162a6eac609147a35a64478cf38bd220b2623c0130022003c495892f179a27f41c5883301f2040c30489ef147a26042e98cf2944b0e045268c47144a0eac53e4c478d72034c1ca8333006600b410782411cde311c1af87750ee61294498892b126624bc4e18bcd13c626ac26d870f070e465c2b98d8b0f7e45f251ac7a9185d28c615587c5145b094438e4a298f76231a50ec8871085273e210838903562152237c3e908dd03fe21080ff07110d96024812a81230fbc452894c80c7221c6b44005800a003c008801313cd001600780110026018c4f591bb13a6220c0028395072628847b38a24800b003c008801300c627ac4418061143a260478c8a312376274c516800506ca034c2d240058022003c009806313d646ec441806114b202445168829075600121b2ca5906ca16962f78a2086cb220c008800f002646ec4e9833b06ca16941ae83dd108a18144e78db5130a3cd44f149cf80260044007857305e11696008800f0026106419d892b179a0e2408182f18bae27ba048c011001e004c8dd89d3110628b420c833b05e2024472f85d30bda28d44d789810206034c711838907ba2fba017c3ad005d02460098011001e27b42ef85a480c728b40308091139e018c5144bd98c2220ca4e7c0130022003c4f382f107c6296420c833b002600440078cb10ba6177c2f68a35146226bc08180d322a100be017802d17b10bc6017802d07220e54510918d14a102460308a59145a106419d8a1b142a004c008800f147a018c4e983e3139e37547518da313fa27dc4978e5518f225147b78d0519c20efc1de89ef05e22ed44788a51075602441ca86cb144102461ae838902e602ba031c0130022003c03189e680c3004c008800f1c6e0244030518186f210d41bd45378a6e3e3e23284e280c3003c008801300c23e3c4f351719dd60e2a7c7c87710c50246215842d1f1e024271bc0611c6d42b621e86ae9c6f2184008800f002621dc4f34a498c9242b21f6c1090b650196452894d07d901860098011001e01844f3842d0026004400788772301018e1b2802f00621d22030c0610faa0c1421587df0fc629240318013001e00444f3802f00260044007887710ca019471b89ec949301843f180130fbe004436f8365104101960098011001e15cc8b84063802600440078021135a29240318065236946f61fb83d2a3770d940178031080e0dea8dac0130022003c5288cbb23691d261d0837880cb004c008800f067646ec214898280c7018c0198065006221c43cf870280c30244007854b0aa20184528887710ca1d24214816aa3770d940098011001e0cec1998983145246e61f883d2a36f17ec4c04749802600440078748a36b26648d9c7a70d8232828d8c2ff065d3db620e8f6ca35f12e42e445098a0e14244db51ad830205f47135171a2e227ba8d5d13f0b6946a62e885c4a34f0934190830ca34b17ac35751a3885221f48d0c65910c9467e4448844a33b17642e2517d94362854011884f05ee05ec8be868ca3370aac3a64dd58026004400786050c1237544f6519999c2194a8c0d18110c91b8e65a86e31065465e40b8a1b142a008c30886130b021bac3778775040e36b22c3c58706bd464e3e28d008dc732044aa86e30b1145f60cf8be0a0eb27b4019802f20e929f6016803114f945d60e081bb07ad41d68c185a294fb0cb414447498c0626021b2c0130022003c4f3919306ca1d2452c887720e91d263a48a29068628b400780110026464c53e840713d60f741b291751462465c51e8609106e27dc4a28c7900ca01843208fab1e3a190c0a6917ca32f174c8cac88f19ed464e3a483a1145145fe8bf8844a30b1af435f8bd69e131ebc7924749903e3c24520836522ea28c4019802d0026004400785d709b620ac25284b9135a1d2406991848e931ae40098011001e0eac3a48998a323222c88e4a8195020d721b2d11f06c9463e44785e919ed46362f68bd8a31717f40a68f1c9b6315cc0698db11c5d45fe30d898086cb0d940078011002645fc4f583c59106209a1b2ca35001e0044009917f13d60f148c18364a30f00cc01680652093136c82484de86cb28f451883650c0a004c008800f075a26bc8c383a1069946264c98e2ea30f004c008800f068638ec4e95185875a28820a1c5ef0285460e3108980a30319bc4c04f8f8cda26021b2c6430c8e2964435886508523e3c1b29182a2ff0f140308065105e190477dc5e31df539e62148e78a2e71da401048478912121c5e843c59baa28c40078011002645cc4f58a3d0c1228d440f8a15006600c41e28877111a2964010884710661d543b487011481211e32386090ae627f44fb8a011d0634ec63c89ab1c4e38bc7898e030f6e211a1e2c3c5195628a2706c9e313ed0f1651e8dd51462003c008801322e627ac8c08609146a0d3c1a683c9078a45fc52c88651c1a190c1d68e3b135d38366ea8a31146a00bc016801300ca003c43288630c863e6c2a88e3b1442)) (q (ReplayFast.packedGroup 6 0x28c050809d0102020c72f8ac910e61fbc40786f509bd397e4128e5f244141ae0b486009cbf1b3c5628e5f15a21b3456087a7014602743048c1513fa1374727906aa44b220c56852239c9e37ca910c88f15713a6e05180a10eaa1d7c74d4dbb9552028404f8dbaa43f33c44c9521d92aa24e45fc521b88ba10a420852198142027411b824115420eac14349b380ba1b6436686d501020ac44748c2107ba017c90c89b315a1486640f83dd010201fc04183e315520f640b48ef8a42f24d41285215894a2562909c41f0f6e215a908c4810df5483e11b871ea41b12046af8832a41705240a580b7023548262fd8ef8a40f03ac2cf520589ba456c26f52038f06125c3a5854f08fd4806196880ca3ff102c5e34f4387fa3d0a8fec7570e6129d640d8a74a3f72ce47788b30a3f3007407851f7855a1d428f8c37906ea06448f851f586860dd41fdc3f907f601b28f9c3450da60de41ba86fd0dfe064429191f185be01b2887c2e9221d47be41988370ede0f9c6df51ed874a0e9c02651eb809a13628f4c525032a01b28f3c18302d947961ff8842a3c72114420840119dd47865e3840f1089477e2b785dd0d554776126871ca3b722348ed8459039e01b28edc88d0656115a8ecc4b30e3d475e33991d5885a21928e9c87123a31f8c2158862a39f289c5ee51cd90ee32ea8e5c887065a20528e4c3470daa0d1453c83431f8a11e438d51c78ade224435a51c5805600a437949d18966010a3bbc05913a21dda6aec419177e0e1c3d28d5ca2f345e42fe51c1953a005c00c8015135d46de2ac86071e3146360c880eea307431c1c383890482040c57350c796aa431c59351778c023be28b1c23704fe2a820cdc463033500160029162a2cb00148b24f0f800a3c3a65ec005197945be002916e9ef300147bc5011800a40426f8c0051be1355e0028d56999300146644f17800a3c5a66ac00519a935ee0028d7aa0df00148374dc1800a37027e7c0051f9d400e00290029b2700146c94fc9800a3f2268ec0051a39021e00280869f4300147d04a65800a2992042c005010900fe002803e811300140444041800a01027e0c0051f81010e002804294f3001453c4f11800a3c423cdc0050f353dee0028f7a9e1700147854d8f800a363a677c00519dd32de0028cb69aff00146bf49f1800a27c2648c005192136060028d8097d300145f44c35800a30d2036c00500d92f960028be4978f00145e34fc38d72278a768c19503120f5a211c3930845119e65a895510663dd4233860d0c123b4233fc67f0bc6279a33fc0050cfe460c8bb8953231a33bc5e391c11f8546368c1859f03223f0e8c688448cff001404491770f021e5427d8953197a460c01f8043236e19fc62b849f0bba168c7e181850c0119fe002808922ee1e043ca84fb12a632f48c180851f82167c0c281910c0221147e1886f0cfd46de002918322ee1e54044878109f646da8e1c5e501dd470616f879d1e36126c2cd85a30bca0db407751bf800a46fa8bbd18322ee21228dfc5cd1f8146ee0c3816a910b18ac44251b5832618e42cc859509ad466616782aea2a345448c6c88313cd45460029151080e021c8c69199073a0cbc16c8842a33300148c69151080e021c4a989171086444416c8525065e01b43ce819304520df28c6c407108a0014203919908be254c8c68f7922a202144218cbd0a4a1e7416e837d236a04ec67b89e6a36b077431580f0a3330e844f35197880e063c422518da11226028c3c18f03b945fe0c4816ca2a300144a98d8113013b7e1ce8edea27b14bc89e5111800a254c5e3840f22a221144389110a2a300144a9878922a145f61bb837b074a08ba8a8cbe913014446002840f010a021c4f383a1110621140c7819308b20ddc1a18432a0eb1b543914efb800a3bea7ffc1e7048d3c66323868a937b122424389bc85d716d429c85b2834308fc175870e824b04042d981a102493bee44491109c6f08341038bd09c47082419b835e9bdb17a407f4d119a22312a6eac6d50fb6466a641c7d710c5311e40186b094fb193c68d4a5987020082528c9fd149b34ec6eb4a458f72214a520c4b509b128f62b3880a946321dc4134a258c1226da510c5730b69286e2fd8a158aa21d2a4e9c7dd0cda21a24ccc19f0342215233ac6cf0ce924ce19f857712a91696349852f0ab90e161fe837a85e3033405a40618c123a8a019c5cf0b4100c629c870c805f243c1234023855610bc1ed4013890e2272008d19910a9003e0698c831b6d00160098011001e0014528802313d60fdc441917f000a003c0088013004627ac528888300c229644128a3d0022003c00982f107ee220c42286050022003c00980311e66274c2d280130022003c1c2907480470044007801314a2008c77d89ec80472944011911f147900b60938ded0715008e008800f002600c40028a511e66274c01789af004629040308a59006600b43408609070a27bc2eb870309be20944049186870b191c71d402f870a2942011c011001e004c018800514a23ccc4e98333004626ec5fd8c9713fe00bc4cc8393041e0d7c0698932805f004c008800f075629f40108769106618246ea8a3d005e2882011ca51004624ce1c28a20805f17b40174385875a17bc017918701ff223441640238022003c0098031000a294479989d300c229645128a451baa) (ReplayFast.packedGroup 6 0x1d5402f8ac1010201fc041840721b60ccc7728cbb154131563e3887b112f10a4431486d91d23154564809315aa361402f8ac10d7221b4051809d1bf631043758897248937ee0498ad50eaa37ea6c2cc551592024c56a8acd10e6024c56a86e10146028440987c71b09315662a8d43812638a262acacd00be2b046a18ad10ed2336c101808100fe020c73290db1cde31545504e6580be2b046a18ad10ed2336c10180a1013e02741d08f3319ee117422f8aa90bae104c19d83dd156220d408189fd1caa0e241c7825b22c5350e0498ad511d22b344358841130e1d5402f8ac1010201fc04190db1cde3104550820318ab3154050809d0505315602f837101020954562c1fb104122b600d88ac954b020403f8083080e0e5486d498790e2245a02fc05f159924fe3b48832915b07c4785405f81262b54456924300bd22b619883c786e2208202fc09315aa261c3eb8ac50d76315456483c71cca2ac44568aa51a86028c04e805f18fa24fc44b84d9020612041c58d410de1017e4c38e651562487c37080a3013a020402f8103247a1c6412884d9003e128a4c3d21f115a2a946a1809315aa1b841b880a3013a017c38d84b30946137c49f924306e21c6c25989870e3a2ab47328ab10ae6047404082510206006c0f88f8d1e16266c4118eeb10c6104c1c6493f81262b5462a8ac9078e487c5568e65156215cc4568aa50c7e2ae41d28827020621ac7c68ad11326182475048ada43e2ab46a1809315aa0dc445687d7159a3994558871b0ae6490c0818333071624fc7c648ada43e2ab40698acd0dc2028c04e805f1cca2ac4456923b09bd3b0e199838a878f024c56a87551d861d5c5688ac50fae0f1a923c92b179a3f7a62ac87318a9490635f81e10dd9350e6a18103156239945664d43846e490440c881b1a862b327c6c4a5097216d45584d4386e2024c56a8f8d1592028c04e8e6515621c7438f87d7094a2b142da8757132633c46a186eb248b120426f5243872e2a848e68acca48308dc90f8acd247b2ab41b8809315aa3994558871d0e3e15cc3eb84a5158a16d435d89551325487e566809315aa48662f18fef90ee20927c6c7cd0e3939a61fb88489bd71f0442982f32471024e0498acc94b73fbc4fb48a986663e320d1c01d01dd024e0498aad03462b0452d8ac907022b4444188a8988b394c42b4a5b911a22a66548e688347024c55685e30c7e2ae4051809d010201fc0418e65142e209455883a107560eb426f84dd1106191c86d8aa1153a12042528ad11d863f4c90f8fb4812718fc55c8a5b0126311456088a915a23b0c304883313fa27dc5008e8318f226ac7328ab10c8e34147018e270d1a1a1c52482f71bc6068a454cc451582020403f80831106314c6f58cbb21b62a84413820f07220eb454e83331cb624ac7328bcd11522ac270dc3c515a13116041808100fe31145688c5321b6220c6f5923d109a028404f8e1b08ba117c1fb84329c370e4490c83331c3648e2622d23d0c7e2ae4040807f01060e043048ac9111a49041c883a107560eb486d8aa1153a0ccc10792191cb6311491c52418142027c22e845f08260f7491fce8510a548f605180a10f4a1ebc564888d102548ee26e847309453d6632385730c1216c47ac8832a4731ae43874ec38ed23b0c56452378ebe1aec45d86ed07ba080c1ba52358c7e085a919c76d1b7d48c65058d3b1f5148be144828703e208ca916c0bb104148ae3238bf9127e3f4a17ac2f517692a3624c8a8ca44b1fb43a6520990aa06a60d485b2a2ef11bc5f051098c2620da72fc09f013a016c0a58149016e03d262ac0a30142315231fcacd1cbe18fa7d8c7b71f0d3b7608086510b6533666998c7919b13986111837a9cbf223c5664e45941628247418cb5241a162229ec3710bfa20841a18edc8a5f14bc29e87f49c6313dc2fd463f8bd218fa710c379016e3c2a6fcc1c70d19378623d84c29ba705a41ec4db38ebe1bb26d4c7731065286609f80f6936744242ae437186e22b3237ac7691b510dc6051809d01060d9c4d98371157a1b3436786d1158a40ac2eb85e9155a2ac42618ab90ae6136424086f514322b246d98fb11bc22b446e2c6091b5d36ce1b88abd0d9e1b44041836700be13ec040807f241136be3ac8e30984327f4727870c9433028c05080810106203c40a88730fdd0dc64d985e306e21b844d980a3013a017c91385d714310dc61b88ac90dc226cc1b386b70106017c36a86d7158a225c6e28c2109f636bc56a87a50dda26c463c8db310a1308605180a100ba017c7308dd286e338841b886e11366028c04e805f0bc6489c50cce4508f613621b8ce211562308455287f10dc226cc1b3881f0d6e017402f86d50db22b143ce837122fa0f7450c8d4317f627fc45d8df89c43175c4d94df99bc22b426a1cac5112e37e2610c6e11366178c55685d70bde2ac454e80d3115a1b5436d8e4493670d9c05180a1013a020403f805d0106397c556859f018a48a45649177157a388436a86d91842285c56280e509ba0e4486d82330e2e26cc1418aa11d6a083c6a14e21958220947109229159245dc55e8825070248928bbc3671cbe2ab42cd84770b3e020403f808300be1b3c36984fb12a602e48bb5229911a2092910c6091829397e02f857f1cbe4884913c47709454886051809d09bd397e36786cd104a))))) (q (q (q (ReplayFast.packedGroup 6 0x49b60de80c2936718243238573141628245078e831a7632d44d589b71c4e16c441988371e3212240be84a90eea26ca935c3af1f0949a65048bbe9d67106419d8eb2a4cf106419d838ea4cb04340424ecb8d723b2a931c217161949861c08b1ca4bf016c34f81d91ef6204292ecde30d19496e1458732a4b3092c14245d38ba6170292bc7a52135495620c925392aa282442c509b9cfe3a62172c6091d3227fc4e68c2f18563afc4fe8e3d0ebe1aec37a87610fea1fdc243855705ca426a765c573075a0eac56c8af3048238bc765870ea4a3016c2b785e901fe1aac1d683ab009a493e26f84dd08e63622926c33b1619492e28b84faa49318243b492458ae6490e7068832a47b2ccc5968af5165e2a9c5358422a4772cb41078af4a46b180c2fd818902d5487e0338640a4372ccc3b48b2ca42302f40b5503f80b6219481f88609c3338645b44f0f80b6005478752038d721baa754cea916c147f608780f5029547de8b886030bf606248ccc51d0c8145c629f85130ae1459e6d286030bf6450e0c485210c81450608885c49c6738cc73b513d8ae6389440e84a9094e3bac75550cf8ce2421e3ee8860a0eb1f7c431506f86161fa25f7cbef17f1417e02d8017003200544f5504f8986410626d84dd0a36128a81fc1bd184940861018cdaa003083c6434ff780960a227fac04b050d3f36184807f80b601fa7d7cea91065357619d8d5c9c3f205c800499d84ae2672146c84d0519000e1a7800289cb1b6c2724db1866636c23f3c7251f5d1d8e3b18e1e8fcb016c0c2806c8c771f9404787e68c6f18dc034863a9f8f404c7fb499d909a267271bc0291c6d26f601489bc9d9300ec8b3428d869e0a3272fc029209d000e42680029c3700e481f44e589ca480a6d8c3951b61383e04b8ec8951b11dc5464d6d9486410267dc6bb23f932163c68a6c98d711ac7fa4ad18aa23f1a566c6c11c1d2af63e891dc9573026c89e4ab18db23f32556c6dd23ed2aa63eb9074953b119482f41ed857e07b24d6c6d1204118fe180908686e307cc8cc4367817a450a051c6d52281028626d854109bd027602d8017002a00644d640939ada020e02d80150032005c53c408180b633ea03fc01720dd017e5a58ba71bae2d7202dc083010201fc05190db00b6017c1ca8a9c80bf016c1c88d451599016e041808100fe028c86d805f157a2b346358aad0c7e2ae41b8805b075a2a7419980d3013a2b4404986090eaa1bf437d82030902321472d409d8106020403f80a321b62b3402d8333075a2a7404e805f157a31ac55683671106017455480a107ba10d470d8865104a190c2eb8db11561386e051923481432b344418367108901761fb884480b702745668e1b0106020403f80a321b60ccc02f8abd18fe2ac46358aad06e201740498e5f0eaa263c37e8c97040608b472d801b00b62a7204ec05f157a2b346358aad075631fc55885730142027414482030106020403f80a321b618fc55c83331976220c6a28ad1153a38163048c869b73190c7d54c5384061204381453d8c8a16c2051c05f157a18fc55c8371159a31ac62983a1155a2b4463f8ab11cbe15cc4c28c791a6614f42d880a3094a1c6c41387a510ee3812051c05f157a2b341d08c7f1562314c5688e5f130a34cc6358aad0a7a0dc404987550df615cc051809d0106456c6dc84dc8a7b2b341b3853c9e1710647ef4e5f81261d5402f8abd06e21bec72f849f1559397e02f8abd0c7e2ae41b880930c121d5490889b69ca3006c1118f0a9b9f18242b98e449b770d244104a1d880e287256ac36f104114f6040807f0106190c29e8ef8959316dc6308d049583006c07749538bb2137a1e3c9fd219e280205fc6091765024e1e380931599027e1f18a8081270cc40498aad0c7e2ae4304808100fe020c4a980bb069602fc1a38aa921b60f8c41c89fd125e027c54e8aa181a60e541ae409f813e02740a149538c7e2ae40498aad0c12254c1a18aa9106627dc63c8dcf01020d14128837118ba2b241d0882710ee2b545df87a50f5e1c7456049539b9e18fc55c8093155a182402f8abd06e2020403f808321b639446dd8a9d01a61bfc2408c8506e2373c728805f157a2a846dd8a9d01262ab4041808100fe436c37f833120da0f8c55483490926254a6ddc093075a016e02d80f5013e027403f8dba9b9f024c556863f15721824050809d010201fc0418dcf21b60eac1448203106627f449791711cbe2a728b8c33122c70e5472d4e5f80b6373c07a809f013a01fc1d78dbb9cbe36ec0a050c18932168a6e7c05f157a028404e8dce9f1b192c68d4dcf8452373a750c3e310693a6e1ce83748127024c5664e6583f60942714ca751c5d38260f882509bf71c4c1999171138923a644690068127017c6358abc80bf23a40498ad5159a017c54e8dfb10ee35426fdc05f1c1136ee2ed811a91d3024c56a8acd00be2a74474886b202e0eb42f78e5e91d32b340498ad510ee2b3402f8a9d01262b541d688e89b0b07cc1174d438bca167a552c2ad0e9923a6050809f00ba016c90d845e90db006c07a485d874617940758f8480bf350c02f8ad1159a024c56a808100fe020c43683dd1df2217486d83e31b7521761b3885d0a7921b66a1805f15a223a4860886c91d3024c56a87691d362b22211c7690845017e5668d4311d221044228aa507ba) (q (ReplayFast.packedGroup 6 0x4e562b991b2a72702f41b3937f02954e467c88834a71f0e045ce53899f224e245c3538d854e08029c5c42f0862005a9c4cb990eae2e7a729ca451ca63bc29c3c85510a64d6c3d7935ea70b0c2c181874ca7072e945838b35133a2c7a408c89110214e069be821716722cb4597838116654dfe0c2816aa6fb085c59b4d27866a349a562cac50e454dee43e86aaa6f3051c0a4818b01e94dde360870e9b8b2e8c6e29349a6922d229bacb470ae62d629b9cb450d822d0a9b8d2b715f94dbe6488848a6db085c9b5cb270ae62c929b4cba717323b145c8534da69a2d028b5c39f22d542f685e8b96a6cf21e43555365874a4b829b1c3a506e94d865d38b5d0c8e2dea9a7d34f16a54d7e5b9864716a94d765698a9716162e245c9842316454d6e5d08b590c8e2dda9accba1171a3b145ca4d199a32382a724ce4917021b045bf425384a608029abd35716bd37166e28b9ca6af2df45128b4c9b8b2e5c5a48dc516f14d563698dbaa6a72d6c3238b78a6a30c9c170534f8c8e2dc29a6c60916e14d2e1ba837b074603c29a4c57316b54d1e36c8dbaa68b0ccc8d9534392722bb44548b5aa68309046e848d3802a234a52cca5913414cfe1a1874d0efa3dec99ec3fb24f54cee0db80bd023549d64489274a673105420b8bb493e308a41ce837c8c63222431889f08357071c34681ab02514c2e00b930a944722445114e338d8238ca1c2c343070938a64c989391c514cde8bc8e670c014cd64db8b4ea667123c26c851308fd4bbe03692ed25dd4cc610d9258a65f14849764d718ade35c2996c5dd26314cae4108345068e010a994c81f06f14c9e08985c8a64b08941be532381d600ca990c6cd0e394c7e1838250a63b369426c531b8d9a024a98cc6cd25054c5e1f18ea122620efa638cc71108a102c65e531587c63d8a93cc5cb24f11a662d08d8d01dd1a5e34c86970b354b2e3f092caa62712fc02153119f9a1c7a987c4bf0e454c3617e8810a617005400c89e4a613241c45f530789ee4a42982d25b07a5130625f84c12607005402153018032005400b89eea5ff064c07852fd8db21b5c01f52fb91da280a97cc22306f14bde3f087e31e1d4bd625a85c28197196c0654cff99fe1a3a979c347068a2792048ce3b1cb636c4304860b0c0e084404852f18a4a220c978845b08ae063c1d6806d05a60f5c1e98ebd035e0d2c30d816ca5e3149416c806d03123b441ea82f906920cbc3bd82b0855f0eac22b8459064e063c03641ff8e9e1d2c0ff82ae94531ef451452ef81ce0dda976c405080601b2975c5fd0bf60584277806c9d5739544bd86c31d5535462f78d50a5d322346544c3f87fe30fa973c5e31dc14b9610e86fe9d8b1ee47628de8a5c7220c80852e184360dd21dbca0b141223244bd83b70e654b7e1548016a5bb19dc43452db8fc6218a96cccbd10914b5e1ec81b902d94b561fa83f300d9100620083ff00d94b4e4228841080232f28ffc7c90f9600526a1c0df1a85016e02d91fea3b7016c8ed51e980b647a28f6c05b23d947d602d91f4a3d7016c8f551e380b6478a8f9c05b23e53bee02d8efa800b016c002516580b6459265ec05b1979440602d9100a2df016c8b74f7980b63de2808c05b20213abe02d8eae9be3016c6f84d5780b6355a664c05b19913c5e02d8f1699ab016c66a4d7b80b635ea6e0c05b1b813f3e02d8fcea007016c8014d9380b6364a7e4c05b1f91347602d8d1c802f016c00b401580b6005200cc05b00313c4602d8f108f37016c3cd4f7b80b63dea6c7c05b1b1d33be02d8cee996f016c65b4d7f80b635fa4f8c05b13e1364602d8d909923016c6484d8180b636025f4c05b17d1165e02d85969867016c6194c3580b630d2026c05b0099309602d8c2480db016c0364be580b62f925e3c05b178d4b461658064a2ff0f641e981b922fd4b3e2ba857718094b363e792cb896e1c82964c05b00fe005400c801700861c82963c05b0c46187c036414f917e053c4654db38d7636ca962c2db04654b0e36c86d713cd4b0636886d313cd4afe02d916510864af616e837a91a7016c00c88d29dcf016c336866f1dcd4aee02d8f110f3d4ae629185250b4547c602d822919961bfc29191f0a56f09045b943fb80b60fea95ac2df05ba0df2959c0e7073e3e52958c6091d314abe02d84d909aa17bc02652ad80b62f1c3a652ab8b8217242ec8114a553016c0368be909d617ea623c801188d433602d8019219942ce3ac90b318294a9e2a592a58c0631dc2fd92a3831248427bec1c11ef94a8640f871f1f324a7e1848250a53b007400d84a300d608ca94dc5dd0b3d4a6602d86290c5a01b294bc857252b394c91c4c458f5e311468352938c3e1802948c7510e960c14157528f822e070a946c05b002e005400c8982a5171d2c3a786dd25130c0c157528780b6189431391651ef1478602d91e110814a1602d888319a9142650589a70c8e380c3048f6f14fa1f04345817b106e20cc5da850905962f7a941c05b093e42c437d86ff1b1a149416e806ca5030eac07f44f38a8e11e427c4151803e13cc15840cb80b613bc036861d02b617f205acbdf1132032c0a880b4a4ff1f8c4345211836e484293ec759163549de0e09276a4f705841ec5279896a170293bc1b90bf93f9614a8fe4a4eb076c35952738fa62182938c42d0856436a937c1130109) (ReplayFast.packedGroup 6 0x466a9f6c61927d954562ea9274aa2713d43e4874aa9b31094a6c55118c2e166a87ac3e921e954261a1801b02d22ff407295090c3e08ac9e5550fa29e4b1a18bc8c712460c5aa86c4f10111487e035921eaa172bf47788b74aa13180c28b83fb2a0f33741ec8303056154161b385c8aa070e8452e55018032059c30154ff8b82175476c54fd95f22d545ab94fb84824dda9cacb3f15fa4e545ba54f98d52116aa7bc24115ed53d61128378a9a74f2c1a182cf29a550f6124943ca9e7010c01f85c2a9e30cac96a82e0a9df2c145c6824126b153b696a83d69a47348c4db54eb910635eaa74c30506021c8aa73c66d0cde4b6c00c4c1387fe304aa72cbb11b65538e333866b003153862a887eaa9bf195c32d8018a96352c45ba54dd86860fc41d094db87a60be422b54d9864a116aa0ed1bb283937466e88adca9af2c3c1078af6a9ab0f2441054d387f60f4aa38c3f3053a51c2a68c6091d01286e03c8a1b28920062a67cb1d16b22d1ca488e3b15d53bfe4398efea99b0f3c3a84f4986923d22a5bc349296d532e2b99028a993502442854c782ce0f6aa62ce350f5222d2a61c3490db24e341278016a9830a8410054bf869252eaa5ed4091cfd370e3ac8dc31ec5504ea098b08a977021c04480852775226e44d88caa92352445a354b991921ccaa5bc2ad07b552d61a183f122d552ce25093caa96318245a24dfd9bfa1f9a9c6d38d002d4d9e32c9366a95f2ab404494ad8e9651243f64fa5811e3e92915c33b245552aea0f859ea953021c044808514b1529e1c08b2ca94b0a3458b54a3a49a528ca50923c9d233a4460a54a3a49a2cdc5c88b9f16122c84a0c82410f5e2efc1c98e58a9430a3458e8b1915e62b6412087af072e527e20c8e59177d52766f98af2a937507c99b8e67293302349bf522b872e48aa743d44914363a1a91ed23d1619525ea468820a92b512c5a15493a8b22d72a48cb9f0c122ddaa25d44b1721523e1bd8375074e03c2a46c60100f23b6a8d0c875234150369e0940d2765522e08190dc9b2b3654778548997322d5c5ba8a251689521e32a85faa90b1d643fb4e9ba5da3a6aa3acfab28ea2cc2a41cb33051a2c72a40cb31051a2c6aa3fc0bd007d49f693e8b1ca8fb4d7ca21547b966e2cac3048b24a8f306fc0db85fea047408c5a65477a88a2142a3ace35166551ce074859e943713d450d5471863a0b82a37cfa3010d51b61a39382942b13d450a42d785ae1042a35c4f50cae17eaa34c3bd034a0552a33cb551c5e2b9a7eccfd916ad519659f8b51162a331c571546387820efc1778298a8c3056c036545f964e5164751545d86763892a2bd4571649516e8098ab6a8b32d443048b3aa8af0f8c5875455a612084aa29c083156229e2a28c4ef26dd513e0838ec8816f02dc01f544d91122102a25c60916e551263a583050ea1511e5df8b2ca88b510c3d78fab1665510e7d58b2e94b3005482f809d002e29649855441a842021aa1fcb5d16962c846638aeea87b0864100543b96663a8c58e54398ed23a82a1bcbb11d4150d6434942d0bf550ce1128374a8633a8458a542f868a3042a16c54b1ccd0b46168837aa8574d4c5d2542983aa471aa13c3e30781509600b89e6a847171c05b8fc0a8431b7496f874ca83f17eca0d8600a83b4dfc1bd524d86664932a0dc1bb26fd506620c8b36a82f0acc18654158a4217eaa09c20f1641504600a816aa81f185c6c4540d868a279aa05c08d1ccd5026a0487af0f522e2aa04cb8d0f722e52a03c6430c0550161d083769bb30c0c17e82e0937326e45c28b971bb22e72a01c2a50ea14f4e0e093d2a80320841a583491f81420e8418b52a7fb19a49fe8c2510c14ffe5ae8b2111522bba9fec6690b814f2e1a193caa7f71d441e68602a7f317cc3a585510fd94fde10b928ca7eb2cd47518b1ea7e70dd41be834701e133061a68edb198200529f8c34713cd4fbe4418d7ea7db187403653ada7ca4eb441953eb8cce005a9f4cb4b0ae62d729f3c345068e3f029f2cea327c72c7460a8b1aa7c3064c0ca837aa7a302349e853df964e040c56d53dda5da27c221ec43d087e1aca9edcb25169a0a3458753d990e235fa8c0c34723014f5e75d8fa301094f569768376a61b0c2c98653d3811a06e47338602a7a3023c21953cf910641124dcc9b9191e2d244db8b5aa79b180c0c481b902d54f2e1fd837aa7934d745d0495d92ba00529c7cb85174a2e8c9c78b8ea78f2ff49d085faa78b00542a4906aa62b2cd45cb8ba3173a4c5458f53c1a5da39ce1a38e72a77f4efc9e053c3906e18245a28f63168d4f0659c8b9b169a2e845858b2317262d7c19a9394a77f4efc9cbd39716214efe199828d277b2cc49b58b2f15ea46cc5995397963a2c3458d8b0f15e64e5c58c5317866a4c5a9dbcb39276e2e9a8fdcb2f23f62bd29ddc7eb0105427684e8b22a15b10fc85653b9966a2e5c5ce8b1f066a1d6498b53b797362e8498a8b22a18f431c57c53b596ee2dcc5ba939b15f94ece976837aa7632cd458f8335077d4ebe59b8ba7051a2c829d6cb310eb22cca9d5cb9b0eb22e829d4d36b164e38bc56d53a78d823ff452253a5842e2ce29d1c7b910b14e867338475011148ee91d8b0ca73f2e645908b5d17222bbc3dc88a91cae21629cecb33013e2c729cdc24117b54dfe05c937ea733252c40e53978676))) (q (q (ReplayFast.packedGroup 6 0x2fe2b34c33b2489599e215842d11a549163049244a0f741ec5ad42218f2e0884380566584561c02b31c54b09f5333e6678848acc301a427d565f96ae2fe4574565d90e22182b2dcec91ced5966046801d09e205ac3015657830e01b2b2ac61b10de3c5aab0d5610b35594e0898f0eaca321c466a55738a1a55cab27cb170d722c62b26d39b15e5592e046808b0fd1592643e91d4ac8b45bc39e861d2c89591e3b78bd093831f744e0564582b617fa953c54f254d590e361848cac8312c4955563f9c62487caa5563d859e2f52b1dd45f1621552e27b8e312a964c1aaa4c39d2a913ede3608fb6ac7313d45035525aa4a20ca7e1c30b085a4a3404e8019002e4c0400a89ed13420cec2b98fc2ac6f06cc0de8148a2e7005400b9173134158d61ce821b06f94f561ce93d4ac672e345bf9495127d2fc62778bf0ac6310ac216905eac5f0c9c22a562da43620ca6ffcb37169637fc5ae562b96962d746db8b20ac531f542158866ac4f10c4ac88084aa271b3ca8956258a2e180a6e8cb4329ee3742b11d0db07c64a32b10c5fd0b4606e49bf51e597d21e4c8f242c799e232d446482c6a7cf13d49f3561f885a10ac93988d2ac3b1f544314ee986760f8c774561b9ef6544aaefc57b2bbd14de00b801913410b1e74c87e711761d7c6d9802b0a1a0f740c082c707a636fc14589690e6614dc39b550f8bea543ab0cd4b11731585e32c95fe9c3b504400c8e1c9bff15cc6ff561583b21ac2b09c3a908b958462178d1d010d583e2fe937f0b45286e36d84f71435569e34595a6aa53019ca94560d885a19bc433560b88624e2c00c801513d95826087803e85cf270c75f87b324720b9c3fb56079f8e3ea2853c7b30fe6429c5da56058486233ab01c621108a21041fe91650a461464b00d41f0b453fc67f884aaabff186c78b55fd8d7231044de86eaabf715cc81355f99b92167aafbcdc9266d57d68b885710a8a1d2aaf9cbe910760c9c22b55f1860207e412a5027a012409aaf7c169011157b67278de8abd717942cd533d978e21227b9c40706ea0df41a2840710921e1c5e387891ee60384a0f84f722a13dce0b08f7326794fce1ce84070c422fa4313822527e557a62b884d6a50f4a1c8f053e7940e5612233ccb5106a0d44233532f86aa1bba991c5d926464cbc24893e6abcf0e045bb532fa646481c997916aabcb24b413f418b831606341bb4f3b9e764f9aaf1cb4707022d2aaf0cb5907022d72aefc24317ad577605680d8abb7221c425845f03ae33ba903c5e5240d57663be959eabaf0d241ec55d582c218042a495d4a0e3070483855d5ab160f52ae9c3330d72083c1c98ef12ba341544df55cf86060f52ae6c33513c5497e19287cb24bd572e6448e6eab930a741e955c7938e26c2aa9c9c72aa52f3e00c8bceab8b4b54212845aa0ab33c467a905512a9570e00d80f0ab830e74112827e9c97392c4a055bf8136025c34955bd92ce559aaddd2d52add56e61049462ab6f0cb41ce889125da115aadac7631762253aad9d51b24d136b62c8858901aa36b2ad8c3f9044a0d0c1ba55af96360f8c59850f78eea43daad6c8331d4251eaad5c94f1b7d4c1e00f86db260d56a64488c9cab4f2cac7518b14ab4b086415182e0ab470ea40ed845eab431b6c27b8a06ab3f13bc556551d93da18244f4526d869654749368014ab3b0584301533d86864cf4036559b937e3bc2accc33312f5565e8a79532ab2b05a41a5951d19860f6c33582ab0029347636e83491a39564e5568f4909de4b52ac8c34b2a39563e3df84a90e1956369118a0aab0f27d43ba9586ab17109421388d2ab131dccab595879762377aac2d2c725d5549e36d84f72a4d560e7d58b2aab030054866557f8a5a1c322aec68d0d16266446389750aba122428586eaaafb4594424557b8e0e16c2abcc9750ab943ce30990f2aaef0fec1a1956f87aa0f4c0b0956e94ab1b6c52a5575847e1f0491c55738a221baa136c24104d955c63bf8482aadf0a94036556d97d24baa884c3eb221136a63068da8aa231774a884d85859e3612ab5c4890ee61baaab4c5351f1d48de6788cb5246d559e29c85a908da12aaab2c8911ae3076c6b8556387ee212a355c56f0ba21aaaab0c5a30bca3722aafd14d0e7140163df9004aabb083c6d9551b919232d474c951f18550ede50483b72a35556e2588042aab303942d15557aaae08ac5f48ce4aaaf0b6c3c086cf044645942779290aaab196c2fe555389c21cc2aa8c9cd1419553e30986111b7d55362e885c2aa97180c0c4916eaa9308a43678df10e01551e361870caa8b14bc29c89db1c9e2b32a94c0ed2a513b5e4a48a0b077a214c1458ed69c37031c70d554387c60cd41de516d8d8a45b2aa0c65110b154fe58d8b191de22bcaa9ec3e31b4554eea048852aa730fcc16983d2aa6f14942fd5535941213844648730aa674b1c2fe53c5a78a2ff2a86d50d178549ce3369272aa630f2c27886029ba70d2c6e9552f89ee11fc3a5854f295954b655682ad040213d43a683090fd954ae6a58852aa534b1c2d15527896211faa92d51f0e61548e2fe85fb02c213ac036552197222e6473b8b9eaa3f181427085faaa3b05a45fe914f07aa180c96393ed032a145c32051c38b46470c2cd551b996a3d8aa60c3f3126a5302977c39f25dd54669f692eaaa2f3b44320519b8f96) (ReplayFast.packedGroup 6 0x2cfc5878b4707c635643d796b9141218144a3918aa77b085c3678b7d169a2c8c3048ea313fa3a0c9ab8db71c4e120457880c50df645bc0eb926b8bde49aa9cbd24d272e52845975397a72e51f45aa5397a72e290c5418b43292a5a345b95397a72e2cfc5a68b0f168e2d14b428e0307c635247b153978ae64574a048bbf141232d47e5961927c945765be93ab17361b0492250cda9462d32603d183249a21dc4328861104e32ec6c88413085610b41c883ad180e1f748664c07875a01341c887a5249a1fa49cb854509b21204603868507c64ef2342c3ad07221a142b9915d15ae2ba457591b315cd1a1659f8dd10d0a4f0a8c1d24d15121b848c1967728762cbc5218a83168652545b98b552d1b2c645c98647201e3562b3bd24d0d9e1de437d86fd0406503cb19821715b62c94a3d936b161a0e546435633911a4a0419694a5899e2052a51cb3f161e5a2456e8d591cae22a2a1dd24d230650eca50cb2b164e4dac59c8b31293b191c814547da9262c445af96872a7950ee92691832701503e2f788e8a70348f410b5251927222a291ec88d1975460e44688652c52209c939842d07220eb4866d623003249c49808017002a4704a8e800f13d942b623791831d4142462b98e831a76393c4bd8e270b6a1b0c36280a7181a226438987b3176940d6a2483710ea137fe1d38d449bef080c8484dab875e3512544ca89196636ac5c88a89215a223c5c386b9166e49442f4882d07220e841d58dff164237dc584892b206936ae5448cb31b55401e1d3882a9b5736ac544900716fe2cb45c1888f0bd242b44168b8907420eaca525007951236ac8038b2f215a529a803d0cd151236ac91e45ed911e17b4803523d911e17a4856882d17260e841d583ad2945433635c8a89111e36ac2f4882d07220e841d583ad249a42b4866949d103a5abc64b8a69160942b644785e9105a0eb41d5804d23423644b24842b215a10f426d85630032503a8c1c8a5118623d44908e5506763c744bd83bd015e07b41229266a19b4dd41c090229dd321d44124ee19b4a135423c8547098536ae544888b24a1316e35c8939127a39544aa89c3141615e42bd958f1a123c4c6024a8998b63b8443b886510c2104c3d28a89166e2e445a58b872d2a1ae441388250bde59dc19d839107420eac5778dff2306504c4958e5a9513316c43b886508263b84866839107420eac1d6923d27022a24a489495269a18243b48b151dd22bf2544d23d249a50ec54489fd125e3954a508fdf04822bcc56b83e31b554e065a08b0f168e2a1457b50cd9462316a7e1c5ef15cd3b8662d88731846219493987d5104e3b841c885d707420eacb18842d24e23f0c00a8019251a005c49590cd14d2268262dcc5b270251f2af3cb7b16e22dccaf38b7ca7030e841d59380a8fb5a3462d8b912c6627dc63c947cad9b2e4c5218b5526be15cc92285b10d0e3fcaa3ecc7f28fa2e4aafdcba716ba4d84afd56c18ed25afe19a8395013d50ee9268b1d15d650ec1f1839501a6247ab46cc5b18fe5a3459b8b4b170e2e9c5ae93612d521ae42b996bda0362142b46cc5b294e578eb469668a48f578c5a04c5b911a317462d839107560eb4b5a96bd16f62dc45958b7d162a2bf49b88a690832491ab5ecca92d7a5afc30496c0a27b0e5489e56cb8172061407856c9875e20aa601c3311036300c1bb56c796e22cfc5be8b1515fa574c5ba56c5ad865b1432056c38a4a5b0ab62c195031e117ab61c51d10295b0692696bd042e4dac586923b190e2b6ab5fcba716ba50649268a5315262b3c5c38b0926c22c8435c839322795af610b8b24ad732d2c5928da316994f369e680c12d7120a6414845f2d7717bc0ee56b9803a598c30156b788be4f440d98080ad6b085c59756b3866a445a6a8d4eb11060e848448407122e2fa46a890c785ba4ad48638374ad63178cb4f54a196fe2c64b568b00a18f02ec0784c07a9fa301c863549da49a2c34a508b22a3074934579949d180e460ab57d6af294d37de59b8a5315262b3c5cf8b8716962c245d38b5d28265aa419a86b90ae6402440e89e3137e282464b89b12aea563c6fb9107203e36fc42c8651118d5abea518b8916162c8cb56c3931509520ea418ba0a94b0e04a5256ab860e0952b54cb9f0f5e2e9ab53cb830f5e2e22b15d62b15dd5a9629287a2ad471b4c33c56a1810a02240438e1ca9eb55641a380e529ea4b1ab4fc3a117a557a602180892bd15a76a0487a717355a6e75e8454ad33185c2ef859aad2f35246ef4e51868a3942a53d4a716715a5643b886510c21f74b18569396b22d1c7008b768a6f005429b566997121ae45d08b4d16be2df43b49668a94f529c599569197062e045b8934d16a63cde79b8e0aad1b5a3451f8b8316822dc49a6934f16a61ebc2b98fab1d02368c5058a0f0ee20f9c69d89ab1c5e581ab46c84d2bc2578c1c08a4b158e2ddc9ad968cad1f07c4020568d93663eaa5d8d2b117623eb2b45c01d02295a2620c8b24ad0f2d7c3dc8b56ad0b2d143dc8b4cad071f74b33568185aa0b6c22d567f86761ae42b98901103a3bdc4e18489090e1c343878f510952091460680b5176959f63108f16acef2184b3b8864acf7592cb06567987262c7ab3bd2a720dd4a8e2fd92a30c0559d60819673872e0e2ab38c22705c159be7278712acdb10ac434566b9caa)) (q (ReplayFast.packedGroup 6 0x74c3575645893a01b243cc77910f21f1caf4c56f10154d9e2b785eb26cd4dbe5448b49166a2e3c5ad834f2bd21adc35c86c1170a2e5caf993d90f025ae410b86fb093a089c5f4936eabe72de45478a4f174618241f186c50d861ae42b9883713fa280474189ab144a4e1c82c8bd711ee255cb678507091957a654487b396921ecc59a538781aa182c2c547b396f22d6c2b98b8f1596293c7068ba32b9a26c44c29387201226fcaf493d9170a415c3d955e9974a50aca5fc7af204d415e7f4876d17be415c06a858a8f6715cc5478acb13265b4463287b317691db63b6821118811ece3d982450e1d4e1e5bc8b5b0ae638345d18d811739119e0148466917b1ef445e43b78eb20eda8f7ca2723dd4e16426938697df0ccc5f7525f869652fa41fc83f1e7d4356202925e85e30ce41784d978fe25a72318c8890c62365c64850138fae21d443086590daa198c43181c101021c8c04183030ea64e1428c84f2933f404c86a4091872a024205ad097016914264cf8508a0ff43b483f4f4f8da23d3aaeac3f52ba93b2e1d08ecaa4db05a49364e1f8076387a78fd1c51e3d558601e95e89a7b12a469e55078c425582a7fd1e92be50c5e04c8316a9b712fca7f54bf903e52faa60c42529b54e4e1a19506a5e30d24a6052bf836e4e4a52cc01914b12b1636c8ac4907f20fc97852b380d64afa92fc0672565452e1a1914a933b0d3c4ce5173803245ca350c6a124bd53c632d9644a9bb1094a6e54d380d653c2a4dc06b29a54e362cc949aa54b0d249c652a1803e4a82818c6692549027e19a809e85e315dc1784d939b2640c2b08c7df2c2159263329648ab830c9cae0569d8e0a5a72a13c335284d4d961a29364a577149495d5197888a465a880c88922013f2636e8fc8ac5321ecb1442218da60882b2ac6592ca95b4e310859aaad31404ab452f9868a4be20a8c08f02a13e3e2808f8e990b1b346424eaf91123aba8f3c1af23cd47a616f91e8ada3264c32481091f51383619a86091c1a3a8a17acc6515962a3c52782030412083c1088b0717be36fc1968bd71fee129c57687110e1a16d408082f49fef0ea47fb56cf8ae636d434586930c92072ab63d07909195ae63c0908cad6f191c7a555138ef2544ab57c0a928c55a56926897aaaaf34eca334d7f8d9e1e04aab86fc95132a249428a89110635fa770c5ef0bf645c47705673962a2b640818dd6a79b4dd45ac8aeb26b638ba5f3cb2b164e4dac5998adb1662191c5f38e0aa77f14643ce4d7f951235fc78b4f579caa0e1a6bfca891aa235fc7ab8a89279a32a49df53cd97d253ac16c82dd0c4a32441d595f32d6e0a02837d6c716e535fe5449285151221ac7ab882710ca2f2c8378d7f29d610d42a59537279a2112931c35d2b9a24aa7abcd81151137ee7ab8b3a95132a246598a892ce60e441d083ab2d2a5ad4b5788250b8a170444680f9094a498ca4193a5042e1ebc57a82411bf55abe2eb8a88ad2b21dc654568d9cae4372b39cc7f15113d3e37d8f4f08fd58c62278288a8fb47cc11493e585120a141908254980f0a542824a89980e0e846b48c07074228c49f28a8917222d745d393612d5221445058d3b169615cc7178d4515dd2a265448c07074228c49f291f328fa2d54a498b5916be577e3d78a73155e28cc5938da3177e0f941f38a0b1412393c65a8c1510662d5c3aa876f0d9e332c37e88bf15f208ac6f990b9260e1b0c4f780a5113951f65448c07074228c49f2949d28fa3514a5154a1966652845c6549d874228c45a6949d1675379e2bd8de6a3e7088c8f954a38ae6528c5978b2b16662b6c32387af17ce2142a51c57329462dcc9af946718c23562a51d4a10f5e2efc19d8a0b1a7639542b9897b0d6e50ec5718419020616d4384838ea94315cc5bb935b28760cec81486cf172952765928b43145e2aac59f8b472d123564323833b1416282472a8d3b196a43f46a28a6f145e2b747e981031c5e129caef838ea8fb2a2460383a114624f945c98b3916fa408c5a68ba106764574367947d1a8a2bc2a3ec33b15a62a5c52b8103288a24e49798b0b048259caa22c609190232d44aa8e2721fa1b0c36280c917ad4bce11491f10dfe124c97953e598ba301a9dec3350ae63a8c72289fd270e380c53e8e8312f628ec53d8ab721c6416436186c511314e7e2218286a72f525457388af915e3a8a9becae3293a2ba28c1cb93277a4572603d11f180d317e5a18b4d161e2d1cb448add0f5e317c4544ead88324e9a679c3ab19e52fbe069839517dd301e9268a890dc2301c59b8b9114a62a4c5678b4b16f62d7459085731d5a2e7c8c18ba726c25aa49be95fb1ab240a4a0c83ab0d8a282c8078b991caa34ec30288a900be16c457780f90212041c76485ef00961d1c171937903a225728c1c8772d2a32ec5cc91b316113ab66038b5d16422a248c18ba726c250649cb86cf0ef21beca07848115de50fc75688a8a72f5064a07939ea307223443292732c61301e54486e12306301c9cb86cf27ca2c945958b2728762ce29f2d183180e4f945aa949316b22c445af87af2a794f9654486e12306301c9cb86cf27ca2d0c5b9943b17254f9654486e12306301c9cb86cf277a4f942b9943b14762adc5bb8b15215b1ebc20c88531412251c65a8a0b07c6368c3098611215950ee2b986090c8e3914a228e02a7cb) (ReplayFast.packedGroup 6 0x2e9432d865711a615cc3218ba314b652fc5ce4a5b87c615cc8048a09137e2a3c5658a4f11220c942b78f2b102a1e943e5875510b22e5c41c87330c22184c147958f203d1ece3428b35171e2d6c5a481230f661adc35c86c1170a2e5c52d8fa52be61e046c08a15295a4fe4a284a5b970a2de42b98b35149e190c1a793d9174618249fa902f14b627f2813c7df10f60c943bc880c8f671ecc342d11f0d09402e30d88810f022102706c3ab10592f9eacc8a0a97671ebc428969514151a1609186851dca2ecc5aa8b43165e0d3c5c88be72d6a35c49cb4be797222d0c5aa88771a8e4e5a5d9c8190c860d3c35c86c117ce3b945d98a6b164e28ac5928b2b16722cb4598947b201e21443d7967716652ece5f390270c862ecc5af8b5916ba1ebc73f945e97672f9c35c9027069e085c5d986c50d86206435b86431ae238348058b7d29462dea805c34f1c1a460c5298a93174e5aa457788511416403c7418d3b0c0e50fc6eb848d01fa402a8c1c34f2306182445793bd0f5e2baa5d9cbb31675409e1a78ff1842e3d7e44683ab065a26d433e81c11ebd38365c3934d115e2b925f3c6c10cda19bc43b8c5f1c1a2f9c772d3ef250a3922706cb3120324a3262fcb5720324c025f3c87717ce1b0462f842b10c61f7c5cc9619115e351c5744c5f802a006400b905f2a3a22bc6a391c097cf4dcc80c8c5294b73a0c69d8e1f0b611a1609186430d0a2a0c5b98b4314862d545978573066a296c5c9900912f625f44d28a0913fa323c9c38be72896267c5c84be7a50a36045c58e0b1719296e336866f013a21dc21588630fbe2e2c7528b8d16aa2d0c2b98b2f16e63b947068a5b17224fbc5bf4a5b866a445c7b38b008d0b048c321834f14b61a145f38b2716be28cc5398b3b16b21ebc42890271416282450685770aea38f47278cb51d7e58ec5ae93ef29d62d4c3aa8d071a1a1fd4920852d1fe12f9e3428a5b0c86317c8d590e916722b6c8dd928517cd46eea3d8e3aa357317c3428a5b0c8646ac1a78d71042d46ae19a857323564a144aa8993279a365c81390cca35715cc8d58e0d16ee52fc5be51abad5257ea62fc68514b60d3c9ed8bb39ae20d3c62f46858cde19b452d868523562c9c599928d227a21dc21588630fbe2b6c5d991a5211207725d9cb31166e51ec3ac8bb31b6d46ae52d866d0cde1a1489e8ee4a03310ac83a4ee590ee19bc33686431dca42247e891a520324c028d2d4eb250a4fbc43b842b10c60bfc22d8c9123d2146430080c12375406666f91c09dcb0cd443b8ee516a22d74a49930115be0f8c21580d31d46431443189fd038a0bfc497901908b93b962b98ee51bca2bba772c573066a25544c98e0d18351a1643b8b2518a60cd421588630f4a0bfc3ef868527de53ac8448b410eaa3b940ee913d875a43262f78bd29dcb117422d839107560f747728af68d0b2d1419a8a6f145e2cfc59d8b4710ee2d2c1f18dc30eb24f0c14a89fd13fe25ec4e68de71f6e255c54e8cbb0d0a28c252dcd810c86296c5938b2528f638eca078ada94b7503c52d4ed78bde4de252dc34f1b02190c76b8a5b219136c66db8af094b736c45af8b5d14b6517a6d8d13d15c62dec1f18db0a27b0cd47068a53159e2a4c5d38aef283244f2706c5731c1943367178af0a193433459d4ed78c8619b43378ea5260247046298db107c6360482f4ea588563a92629c0150032314a752c8732c3935c62f7804b0a8619f40df81b50e8d337e6d88cdf1c75314e00b89ec94fb007400f834c9383147c2b848798af2129c712412395122e3c9b7812310f22e7459a86b9170a1b048808ba3172e1adc5ad8b490ae62b2c52789c1215a2e924e0cb9d166a21f453e81db234a21f430e93ed22de2704b3396810df929f61f1833516b62d242b98acb149e2bb40698aa1115e040c1ca8db117de24ac3088613150210546998771235521e635b86b9170a1b045cb8879174a1de459a910117460f8c19a8a7d125e106476b4a7d8d6e1ae45c286c1172e21e45d2877911222cd48808ba307c60cd45ad8b4914fa314c6b88aec94fb2614741894513fa29f2091d36f1512048c5c286311512048c5c2936f166a0cd45ad8b490ae62e3c5d183e313c620744bd89f71256252c75290c90d9e4d9c5d288350eaa29f29b3cb35066a15cc4f1892b13ee0f8c1a78aa126ce2bb2afec327044e3fda9b3c1db10fa4fd430291a4a1930d3c98a4ea595122d2459a833516b615cc40e894b13c624ac4fb897b02462e149b78b8f1d4a1b3c3bc887914fa2e92629c0d3198e314c1b04a7d94162cd41f18335151e2b2c527834f106a4fd48848a7d1dae184480f90e3083a0b2415f88f121913a965448b49166a0cd45ad857312f6282c4f189f7171e2a3c5658a4f172e3a945d283e3106a44245228a7d0ece1d9480f4ea5a6de2a245a48b35066a2d6c2b989e3125627dc1f18aa115da3a949b34123a6de2a2459a8123111257fa17ac9cd1201048e19a8b5b169215cc5c78a8f1596293c5d183e313c620744808955136227dc775894b1386264c0918b9d0ed255ac3b688390c262f7cafe8c652672041c1c782451a4e054c5da412396922d6c2b98955132624044e189e311ca24ac4c288911ae215bc57680d320da331c6db835d06c22c1c24486050c260e4410182f5065a1ac407e8289038a011409141d38bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c83a53799b0a08bc16d8dd287cb0f945a14c1d8f465a9460e536f8f1a3c829b3c06900ce1e7a99cc067045630d2938c3fb00da05849c9524f8ec22822924cfd927362b5a923c3a723e93a1e367878309de5124a568e8727f213943018169295d48361d291f0a3eb0d0c1fd91f506ee08ac073806ca3cb3bfc439927320ae4c028f1c02313a641d498051db8bee0f5a8ddc337201946ae8a782b0a20f012c89984df0a8236742b84e6d894e551a4f0cbd712ae4034b6385591cda2782234c4a708d21c32853cb1d1dfe21cc93990db20af19bc21888649e4f07c412a4d7f9dfe21cc9398d7f18a619bc43241059e4e191c35c85731d9a129c2548e3d1d0634ec727876d220e415c9c38dd72aea42e445f8bb5020a2272174c2e9214e2f728c1c60b03921a32853c2110eda0b0c4dd8c9706c13b8602585ef249e3b8263acccd191231d284fccf11902415a848cf7f0046417c80dc43120e9008e80d834b02d2008a83ac167296e022c3379627204f13dca80501b8fbe0aacb0886db1f8f13dc3a94f7f8cda274c27a87dd1786180c90f96a5079a1d3a6bfc42f2c1530e661c8fb69af7487cb524c6590fe47948f14c0390aa214420987a51a3915764d98d050c8e15cc69e86b9066625ec4f1841f134e26c42ae4bb389ea5674b0d49f1969a2df48118ba71f72182419992428b5f57845a943e5a48e2d3205ac12307ca2d245ad8b8f163e2de42b980b5174a50ac2d786b70d721b045c28b971afe2e8c3048ee51c8a264cabd88508b5f0f9405a8ba5166a50ac5ad8b490ae61a1205ac3e502462c7c5ad8b3517664f645c789f10d822e5c6328b9d0d8a1b0c40c86b717462d242b98b79151e2b2c52780b50c8619246018b07048235ec57685af1dca24e44c9838f0b6a3dfc1cf91f29eff293c5658b35082a3b24052963f13cd3b963048c81196a483451245af8c92191430485af020e42445eb89fd21f935ee1208573072e040ca2289390715300e1ce8cd4816b206435b86e1151e2b2c5278c0315da02d41cf8cd5160d02d640c8c030d8a1b0c30482411af6264c4cd8d3b196a3bac4d3817b144e20cc3458fc70ede155c1c780b5267135ee36286c30ae616cc2d881070e0e2f5c4ab90fd13fa27fc7418ebf2d8e2892601c5731805357e432968310c1335611486ff23e647c424993f098cb21ec3e395132c1a409c46949f196922de459a8bb327b22e8c3048573171e2a3c5658a4f067625544f18993134a26fc4c289f70b1603145688b9d248a20dc51390fb0ede0f745ef89f1160e31948538df297672e3c5c286b9169215cc5bc8a8f1596293c19d8bb310e236044c38cd51af62e745f48b970eaa0adc3d3967f12aa5b425d9c33b170a1ae45a48bb315a321ec56892731dce599cb0e4bb397462de49248b9c95a321ecb0f88648a2b1b3c28a43e582462a2432183e50d6e205c40c8ee517660e845688b7316862d54a258b9114622e4c7bf8c81196a1b8c5128ddf16fe12046af4f7f9412510a568c12317660e841f28ee5102e1adc54486430d721b048648fa520ea2d745d38b871732406c7d396a910a2282c8f98f7f1a762b44976867d038206d422a8a951c5e35c4577501b8742406a83ac12307ca2ecc83a90c90d821ae435b9183164e2c94595909f1659460e8648a891f4e3b947d286c10d6e190caf1918316be2d64a498b570f5e3a043aa874d06e21bf28c1d49d213e2df46ff94a2a13f2a247d38fa5074247cca1d8b9b25e62a545688f7f0cfa4bb40e081b508a941d60918c5d17653e765858af1219a09041cb81031f39406e3bc95130df619f424e81c125da476a720cb77272a40645e74bb387ca3b9440b86b715122c645868b11161e2c54b278e4116421b043048b1b1c8a296c591909f1c05296e336866f10ee49c483a90da87cb2a2432183e516e62d0c5aa8b2f163215cc6a88b9114b62e4c597901b2885296e5aa866d0cde21dc04e8ea508562e34431833b0fbe49143ac8b8a87cb2ecc1d08d51219231741f28b27164a2cdc6a28b392946529a1f2cd5121923174544864307ca2d745a58b7b14a62b3c5d396a90ae6214469e8a0b1a76393c02f8a5b0b610f968648a8918ba35443219183155e2d7c5198a7316762d64a4995e10f5e368c740833b1f562d4c1f283e70ede282c6df897b208e077caef5183a1922a2462e8d510c8646aca4e8573230652843d796bca30715cc6ff9182a357579cb3492470ae60cec7fe8d58a34b503c57751839bca2bc2880ce830b1543261d08a30a03f27f472794fc9fe317bc5724bb39512190c5868b11161e15cc7208b1d1fe22ecc5914ff195122c345888e41163a2c3c58a85730c8619b4337887724e2436c43187a50fbe2c6c9268ff127de42248d28b1703ba3b2c8644ff1961e2c844f1860913ee3052720cff10cda19bc75290da980738bca22899294b7129c606870e949b293450547b3932626fc7d48c0d17b51d866408cb512aa39046014685a0363eaa091c1230d0a2d245ad8a4f15962e3c59a85730f66196c32b865911a62e943b086b90d822e145cb91011746296c8568b9c94b7224419287790f9620323b0c659174a0cd45ad8573171e2a3c5658643201241ec4f189bf1412272c4fe89b114b618c45c28d81173a1ebc686958f10b2129c871896b0ec23bec5cb476199f61d842714a5b8cb2) (ReplayFast.packedGroup 6 0x157458c8b7f171a0ccc3b486e31bbe264c4d28a0913fa3a0cb66455d8c12307c5c18b1d158e2a2c525855c983f191c30487af0702380c51f8a7f162e3036199900e820b0d4c1f295e7016a0ecc5c88b21170e294c5d39361159e2a4c5cf96a901222bbc08287471611024619985731c5e264c67a80908e8f35c48fb8ee086a70d4c62e8353074228c41a983a1016a0d0c1f883771e6608ac70a93ef1c821d1c69b8b428e8f4fbc05a83531c2a3ccc111822b07420d0c1f883771c824e4c0b48c0d24e203143a38eab147629ec55b8b7716fa307c5ba8afd13d21d6495b939508c21b4427584971d8a0cfc19e889d08fe1944aa288cb094a107c6de4eab8c12389c4c28e8318f227f441993ab1d4b191ca644c0d97222d2c5298ba726c22b3c5cc89eb0ae634f43848461181a3b12720c0c507e20d0c743956f00da1f942098427084a064c383905f26162f3c6298d7f8c12191c42a8beb1c4d1c1e27a860086a74fbc05a83530fe222343838a43885235fc75290a7146249cc4329057075a190c82f8bcf2382182471d470786a64fbc05a8707247a290c5a18b3f161e2d1457b8b4d29ee0cccb5b83930c8e282c8148e551c9e29d46734a438ae6290c5b98b1516fa2dd41998fcb137e542a521c5730dc239043048eab14862a0c55f8b1917262e2c9af8333201e380c78987bb0f7a22f446589fd1d0625ec7fd905922453aae720940f1d562c8c58d8ad90c8e040c3844eab8c1215cc1998eab0d6e278c4c28db726fa2bc2755c3330c1215cc7728e451272264c755864716162bc41c993409d573f64b5b90cc9c8315cc5c88b2126c22e6419986c112fa25fc71791a48e0f4fbc36795130a2a1de4240919b0dfa58cc4fd940f26de124c96a8dd31c823d947558c530e0e27b27b2cbcf0e0e27a2755c5730d9e1de437e89fb0e9a1e941018609144a261463c8e0316462c2c57883332095390682f89eb0e0f109cac943538e0e0d4c43b8cbb1c822d0c5878b47168a2bdc1998393273643a44e28eeb1ba1390605a835310ee10a4432864327de390458c94951c7644f45734e41816a0d4c38388772cf610a4432866d19763aac58a83331c813aae9f7870706a621dc05a842910ca190c755860919763d947d390e9299d3e9e36086090eb2305492289fd0666393cb264f65963643a479bce3b15d13aae2b98cbb16422e7c5cc934516110d4e38393ef016a1d1c1a98e598d1234de59f89af968a2d3432394f71d891d1e5b98b8d17262e2c5c894951e6d0d4e9f7870706a62c5451d8a7b156e2ddc5be8b7516f61d64360857306664e9c814897b2486108420f864f13fa184430991768e1348c47a5435386a62c8c5d3833322b90d4e2b986e12812191c4288a0b14123a0c69d8cb5199a4214384860927864f8c7138353201d1c26323857316422e6419990288e0f4fbc05a870710ee10a4011905713a6219486d907518a6417c00c80150c86547471d90e9135d1c1e05a8707168628bc5558689167e2c3c5a38af7169a53dc3d783930666380c69b8a0b0842107c72a8e4f1d8642e4a2787128e0f4fbc3838b19172652549af8e3b21d22b9a383c0b51d0e4b5436786e10e121d1cab78f4906620d2c3838b2316fa295c54b89e50c12118427b8e910eaa45bc922883302c21b144fe8a010c063a0c4d58643144a4164345850720191c1e05a8e8725aa1d1cab7834b1e921c24367870716ee27a43d784f71d221d548b781610c02180c30286431d011d1e3a387090ae602d42098427084a39645918b7d14ae2a5c5698ba116164c2c30483330726090429483871d5624e44fe8c8112aa20cc884846f20b21b0c36296469cb302d4212842708261d1c2b98707270a2c5451d8a7b156e2bf45e78a0b06660e4c2948eaa9a6f39649c247078e121b3c05a8d3708261c1cac98fa7296d1c1e36787091a6e104c3a380b51d0e4b54ab7833106961c1c3aa8e91211a022404389fb24491c1e3238609248a3d643838e809a6f18242b98e4527091d1e3848573016a1b3c69b834906963d945be89e51dca13dc748899322de05843008603031e190c7cd874721993d9605a8d3706960d2438486cf27de4fe47b289e90c8613dc74886031f4f05848b74d378e1202d49f7927b1d0e4b54ab78427084a09548838b2316fa34dc98586431f4d441e05a927b0e121b3c9f793f9220d49ee36782ad043a4e7c93d952ca20f4fbc05a8f650c863a1c96a956f084e10945e78fa789ea3e9a7b2cb770f5e0eac2b993ef0d9e21445058d3b1c5e2b8c2f7804b1ae2441c9f291f70df213747b2915aa7f315cc3048ee50c8e39144c989a50b66380c34680f90f5e07143a394cea73f1e0cacf527ba2de4b5493d4fa78bf6180c0b086409a6f0eac3048e3b15e234dc025939e8e1315cc9f780b50dc22c845bd8a53174e4d845678a932d520ccc4288a0b201e395469d897b0c0a181c305805f1c5e16c436186c50e12041c0848aef1d92227420f88bf070e0adc97583931ae22c22748c4f71a2e3e9c3a540139d0625ec2c4833f067a004a744cb5504822d649c287af141639547278e89070d2e065b88aff170e2e049cd86091d214fc6b498b9ea72f0cfc44e48578c8e502442b533f86861b741569397267e1f2400b816707b257641fd4d358ae634d29dec0dd021a030a9cbc7cb05564cfa83ac023002e)) (q (ReplayFast.packedGroup 6 0x2d541a9887708524794432882920ae218c5ac866d29262d748f187e918be0bfc60a89fd1c9e4e6c57c83ab1ece117422b818d03b90d4e08280b506a6157444687c316220d0c79983f1074253741bb85091e664cfc3a3937913de3614117877f17a91f0e0828b5116be15746c08b5d29262d541a98b530d722cec5398aaf14661f0c5ab96870ebe4ac484d89fd13fe27dc326864b1d0624bc4e68c79281e1ccc4298adf05de034c1ca8db5176a388c84b47c3820a2d445af855d1b022d743f88b5506a62d4c35c8b3b14e602d4199874715f2083cac383930482415448989bf1412099c91c95751ede1efc18b47479b02223419683ab1ebe5b145fe8e3113de1b743e1455d820a0d4c5a98b5f16aa2cec05a95e111064a14a758d5107ee01745ab8b110c4a2fa416c95d315f20eac1578f6708be109c8c3435386a6317408280b506a638545af93ef16ba524c5aa8b590f5e15745ab901f1829157670a8af916be3a1cabb924708262b7c1cb8e8886a704145a893ef16ba2ceca4980b516220d4c3f8855d247a1d1a48fc91f106d215e8978db48e8f2d5457c824107262d5c360968706662d7c5398aaf29fa3b144df89c50c9a192c65a895511623bac6ef8f75070e1d943b38e5f083e0c5c133455d8d9e544c28a87792c66466c37e930113f64dbc213816729d90d4e5a88b5f27de2d745aa8a73155e28cc5ac835316ae1b043ac8c1513fa27fc4fb8e4f139a31e47eb8e35270a0bbc326864b1196259419989e3259e559c6734353a7de2d741a986cf16be2d545ac87af06920d2c4f784f71d221d548b78e8102c2501a1a9ce870d9e2d445af95bb0826109c21293852602282427a8cb51bbe1d5450a93fa820b0d4c62e81048a1314241ec940f2d9514266a78d848a03104c6824353820a360444687f1016a290c1a981051b021424724850116862dcc58c8b7f17162e443af88568a0314240828d8106a602d41d98e591c9215cc2ae8b1514762adc5b88b7d16ea2dec3dc83331f96240440e89e31272264c4e68c97130a503c615946515c614041ca81031c5e2a845fc8f6b227616d41f4913e8abb15cc724855d0c121d1c591833313c62614a078db08e8f18242b98647281e2e044c587b91e6d14261a981051b021fc439285090e8d1f0e6c0888d065a0eac7af96c517664bac2fe80670efe0fcc0b3919b08be01fc7fa81dc8e8f2a0c55f8b4316e62c645bf8b93172252542b983330dc624e44c989a51412375c3438e031ede34141bf8f710f85142608283531b0202d42848a2f155629bc3448b3f161e2d045a58af7169a1ae41c986470666503c6e88939127a395467889c3141605ec4fa8df31ede4012284c10506a636043f880b50ae6142458a8a7b16e22df45bd86b9066625544f18913127226fc4d8874715fa4dc410783932aea27d413383872b1e108418b47479b02223419683ab1ebe5b145fe8e3113d24bac15682190efe534a284c573020a0d4c6c080b507661574304923d0e8e14243238b231616083c1c98333190e503c57845098c121ae491e8573281e2e044d783331c76278c4bd8a9b14be26144fb850897032a8c5338b232ce6264c69d8c81196a14224d7c3331f39262e5f38e028e8f182458b8b890c8e38eca078ae48abb2c845c38a5326c2503c60f4105820a0e845188105074202d41a183f106ee03141a98d510aba02fe1f295e716fe2e345c894950ed202fc713455d86a604146a883e52bce0e8405a834307e20ddc0628f3304060d3c1d9855d0c12389c4c2898b19023a0c63c8d3317f626944fe874719b620cc3b9935b13fa182441b88331f52516c69f817b25a11d1e5c496a71c0515760828d5106a60f941d080b506860fc41bb8f33170e2e9c9b096a90aba1d1c6c28b0907a6090420992968abb15ccb658aef178238bc2098c62820b0d4c05a83b30aba041443b842910ca59ec43186430cda1fa417f8829170215cc4d78b73162a29ec55b8b7116ee2dd45bd842306662bf47e58f671326306a5c0c3b316862aac5378689161e2d045a38b4b08462bda4d7d38910ee10a443286431c9226bc58c8857172126be43b842910c61e941d989af075a533c1d683ab17023b2c63a8c1f0c123e9c79b4c1f959e024457749af90ee10a45e9845708ba0fd4b5d485786664912414c42910ee0fdc02e862506ab0abc41f410586a6157472488292712579c1f28105248a3aac304883313fa27dc71e8c791d4a2c8c5c483550dd920a62ae8353016a220ca7583f700ba42245f482d9105241bc1d594ff08be109c7b381dc905302d42ae882916861a244d74829816a220c02e94eb17d20b64302855d06a615cc42b8b2317120ccc414839107560eb452dcb0b20022bc2414c88300ba53ac5f482d907ee422422b84271051215e2b9888300ba18143238c1f07560eb441f841310ae296caab8a0a94b70eb41d586470ae6215c52d8a0b1a76393c6f192492799307e441805d0c0a0fdc22b845f0826071452dc6471d4e215a2aec353016a4a142ae8877085221947bf80232122415c3218a5b20ea00645e78c531e1e182400a8e3b007a47041d68ed68abb0d4c94295e707ca04143048573016a0ecc2ae8b2317262e249e48a57152e2b4c5d083330d721da43a38af101a60e5471d8db7191638443228649131612241f583e905ce2f822aec6090ae6) (ReplayFast.packedGroup 6 0x40149dd8e891a3e2742798c2ff05f61c72744c301060a1c726e9c0a31efe27e62a685510e350c7e1588dd28147028c8c880a31efe0c7c36a86cd0db21b5c4478cbb13f222cc04380850fd64b224fccf7f01122ff46c489f89ba32c5c5a988a915c930465af8b2311522bc218fcc11063d36c68428b4693f3158c8f244bd8bda223c2f484dd1c1a013218fc0a31efe0c7c0478fa71fae180c0b48089097a1c6c2a282510bd2137413b882a88932d346d88b5e863f028c7bf844913f20c7c00f8d9b002e31960b389ae863f3dfc051844913f2222c459910722463a2430c92d506560c7c00c84271aee3cc218fc88b063e361c351882493f31f14a8c89f1854a1dfc3a64449982211247bf909b116627424a0d0811711112660880a313f23dfc7ce9519089244bcac88dd1220e1e1427b80190fb629c2224ca8912820212051cf7f089231944f886d90daa028c0b48bfd1166180c90f808f09ce412a051d08d014522ce0b488b317f927c67bf844913e2366c8ed808d0f9e024a7bbc719101d27c67bf844923b61f3c7eb871b0c0612f4af7493596462e6c5c486bb13e111267bf8935011e112436b86d90daa02240b48bfd0c06145c7bb921f2097190415881951ba53dde49a84491efe1b6436b808902d2180c5fe85170daa023c2008dd31eee3cfa813c6bb0f5224ea224cdbb089224d44a088212a62022249acf7f126a476c36a904b204e05a4459d6251165476e2248f7f084e44be8028081184a1c7282bcb8b24d924d67bf89350d9a1b5436c86d7204e18946c49056926b11247bf93471269407e18587ea93cb1ea43ab86bb12771cc4aa88852926b2504883882122460f2c3138603203e44ba224cf7f126a3194ac88449211a35849a3893a889324d463295911efe028c22487cf0e3612f46dd808881471b5c36c86cd014627944f489ed008227bc02189eb1342182432392570e41112663295911efe223449d83491b36005c0b383d5104e0eb4224928e92773194ac88f7f1276441c891921f176612cc802519b832a17f2891c5fb0bfa059c8028479008524eeac88dd10f8a3dec53c8161193524d67bf91772b22412c891919b23b624ec8f18fa7003e362449a824b25aa14748f2c4b7255d478e8258f7f2976459c5ddc4bd1775476e047921f1f4e476c64586fd0df607c429082b12a2d476e3ec8d1d204a12f453c504b9efe1b5c36c86cd2095466e8cd8c11869230447bf519ba3363dfc8bb9591297612cc84d51a5875609341908280a337448c7bf9177233635ec6e8519ba2ee37448b781611da21d043015177907e45764418cbaa2473dfc81391231fae17ea76acb7516ae2e64b0c8ed4a04f3dfc36b86d90daa409a89fcdb51621448e5fe8f7f0bf6448c897925f182252ea897c4792135448e5fe8f7f1c624bac1f98f49220f0104021871ea14f220c02e508d8dae1b64643493b92760d4c6bd504ba2ce47dc8254dd1ab2237446ea8019002e010c846509b8e3e1c6c18487eaa12334743ed8016a11b4c44a29508989664a82842c7a916892ea65d48b7ca0df1c7412781f9298e4b2282bc5711166412e021803d09b1409e5fe85fb278e010c01e917109b10d4e312840117d2189c5e382a506a5305e410956d182e1e24424501f978e345a802c71f1f9a1c6a800c4b3092629527ebc54b0a8e1c6a7d3c71d0a9e1c7a1d7c3af1fe93e76035861925d52b9e5738aee9eff447c0824f6b8d821cca7b4c4eb0a4d3d961208dda9ebb2e2c6e98349010d3cde3d2952a9dc31b4436980869daf347c0434ecb8da21b4c0444d1f8696347a755c7af1bb53a9e2b3865710260cac22093ed0d613a967ae88549d230b741194e89a7da548a743c75929890c7618e95c49cbf1b3c152916f0ea1396672586fb0a3201b22d7c5af16a92a861998aa095cf2b9c575838115c9392e37f82dd0df539060b395549ba32a240b39591296e0212544c08b011a409a4fcc88113f10416082898b0cd239e45444d3f885221924c5c10513162a24333864325d2175c63f90e907420eaca4196b5274a085c02687af28ee2bd45218a0b04821294b374c7596322c8c5909261162d318e03480670f452dce18487529317041469f866b0cce190c63a898b18c64ba45b983e52bce39249c494ef1aa218246de883317262c2c4fe8d97244536f6a5e88329aa32e44584824126d12dce2eb8c7f26aa43a45b98825069605a400a8d4f88962e2a69fc1050bae31d4874855c9a6f5a145a14a19869605a400a80c31716064450c4be1948e2a1c5618be099fb28fc53f8abb17c1322e292879e990f010c01f85c898eb04144c58c8718ea19ac2eb8a1521d22dca643c5d70b82171425a84b1142a53cc05b9595084a49b263ac66b0cce565421280149317318c0828883250a4fbc41f90451c96109c21285d716e64fac4c54c63994a041262fc42505560f5a60fc255050d2ece046808b02ce0214a8082b10a2e53b241fc883107e01725c6c49320712e2eae783d897031d7c58d4b739f8204547a24abf906e20d4b0c875f269928561a48f688abb17042e2855d096a2852521c4dd09b6146c2b846cb875e1b2a50ac367135f180c92585fc931717142ae8367022a1f0e30185fd011a492a23bc4db08ee41023a3c69119fa3d2a2aec5c10b8a11e41b386028a130b6c11a4353a3b6500a082c0b5020a))) (q (q (ReplayFast.packedGroup 6 0x1aec5ad8a8f149e2e3c6fe86ed0f4e41e4234848b1efa255a2ced2190cd22d6c7738643277609342ce872115da12947e942e9a4322e5c5c28b9d0eae3b9c2178c3717464fac17483051dad0ba690c8b85173a1d5c773842f17464fac5bc8dd324322e3c3348b850eae3b9c21793eb05d257548e142e98f4e1d5c9f583b3163e2b2c5478a4f0662166c2d191c31dae1794062816f0516108c7b588c913b24d0c3fb904305d1374e90c8ee7085e19bc3368dd326e14fae35d8d1f20d60d2c0b4828b09c20f5439b83dd139a27fc45d537193ce4eec9578509298530de4389370953b2a7461b8f8e818303040438345104207dca0e83fb255d3b5e2cd85a30bca372476b53718c42580c420884526e20b7c3ce4d99a6fa36629f3c42f23c53df635d8f7d2b994f26abe916525793eee23c8fbaa78b1434283868aa77709342a686d90e394e7e5cc86bb170d4e56259847ea6fb1b5c36c80868b3b037c2f2859ca6f3112c228920a9ba7124425986d70e4611fc1808dd2a6e3126c28c95070c0141de3b493169053406c46942d1a0ee023c27a882901121d3c7e280e506e20b429b4c42d1e714d363678e4aa0971f7427a8c3120954d1637e8615040605fc1b048798d8621e29a0c871202144b62f0912ca623486456852f78652089414452eb9ce65a8296dc8712cf94b36075837ca56f0ca414482dd101d4abe1a48017054e4e2c1e952a1874647c216bc45905ae11726e0c8711b814a3e0b289aea4f71f5c7aa86d5258e58e49308083885a020a939c6cd1fae399c37d93671cb109ce193845504e60b82938c6d70db20212930c42b24fd497e5cf8b9919f62e1a437c86f2cf9495e43d91d0a4972e145d18b07166a5ab458f5249a8622caa91cd3b9174548c6336866f01054896072917697771b5c5dd8018a4470d2433f521787d618528f1d2c70c3e17d414e94eca3b71b3424c935523b620828d0cb97170a2e8c58391d50d763a648d089fca3bb1b349aa86fb1c96208495d952323b70d2c88351d99fae1b64a864ed383a23b4a8eacb97170a1d7c5d151ab849a4c828d0ce3d0dda083c58f434d81760d328c6c24d0e4145de1a193cb07f20b3c1ec515b88f23e62891d15b148542462cd85a10c3e299406f86db2ac14236336866f003141be764906ea10b179cb64506f8206455c6028ec2a09719b43ee84f527ce180c36d95ee9f43005400c803c9f3b1e9c7914f7d8412379a7afc6cf25053bfe06f85a09c5327f465a8d3b1c523f4a23ec5f514ca165440f86db0186021a077c5a3283e03bc23e9660800b0014b694ed7a31a0f5a706c5e31c1936ee3368d029b37178c5214d8990ee19bc8ea4d878fb647726b8cfd708f240126a7c4f7246928b63aa86fb271128663ed875293a3010c0208087220e1c8436a87ea9053180c2fd81892cb1050e05181430cde39e20a1c0a31efe050c4398eff24e61a6e3e692c88287028c7bf8877085220a473c886325b64684a738c830c8619a433692f726022f3c6298017002a008401e89df20be15cc3048c1513fa28047418d3b1356389c717868d018a47040e281428b7b2d5cb0c8d348b771b641a4801727161f8c837454d8fc6021c18fc4b31f3103de217927e81473dfc05180f70dae1b6436a831f02ce070460e431f9efe0c7c07b86d901461534446923d18ba209c41285bb0d36199c2de8a188d3719f47d28251259916ee36c86d725fa31347d0454da3220c7e7bf80f70daa1b6436b881f01460c7c333869b008616ec2608169104a353c415431f93a23dfc07b86d50db21b5c40f80a30cfa3e947d0854d0aa205a49e28721210209441d58cbb078a10e490f831e93a303dc0518657111e19547bf86d50db21b5c2f6869b104e209465581191432010a34dc69b0102407c390469b8d364b2439080870602347a34dd4e1060a3b5a07bc0a30d36196c7bf80f70cd63d7c0e08167011627443e294b7145927467bf80f70d36022c051865b0cd6059c0e08f5f13a236ec60ec08b010a0d2c84049d1803e09448ec469f9b36005a34dcf7f01ee223405189f9200a1a6c25c867c8d3727e434d80171f391a6e3e883251b0e3d8434f95c481ef028c34d81c102ce2744a5b866b0cb63dfc07b8d2f069640047d040f781461a6c33581c102ce2744a5b91771782196c0df8643209602141a580c31efa56ec8a780c503220f742778c1d01ee01e43a58d710c0a362428e87a5255e12948428e85169a34d45af5085969634d45ae4e859d0a2142825c9d109ee028c34d865b1efe07048bb8079243e5a943a587a50c0a059c5e0866b0116190c259871f08fe120429092d5242e43a434494cf20962d7c5918e3b15e1412e4288a0b14123a0c65a89b72c5624fc5a949d181461a6c0e08f7f13a2022c04687eb069241ba34dcf7f01461a6c82589f9200a421433e504b9efe195c89790052122195c8258f9c9ba717e427594ec8d373dfc9a38f7f014627e489793bb1d12347c79890050086374c23c888f211a116c34d8824a11b4b5430c94d50c0142162dd84bf2801374e33e9313200927464e88dd301463dfc84d908501163e94744912f1a3e4c4a842cf7f1ba6028c9dd8167038212cc92f9081a3560f6a4e8cf7f1ba6028c32d9005225e3e744e8904b8fb60aac3a98d1f09ee010a7cec65b29be005488349d19efe374c051865b225e) (ReplayFast.packedGroup 6 0x2e8c5ce85fd2ab258842d18ebd258621a441087a506da0da4a8d845513b2374a33cc49b24c24e342488dc30c46164c33c91710bee50b47338ac50a8e21a496593a109ba460413a82508cf3180c74b816524e219e40424e978c0648d4a088edb00364b2c9ea82509b8717eca1a942d1cce21848ec92ed087e37061a38376930f4e3431085fd0bf6502c4c342e99b8254a4b5182e9258e187c1158e4b0e061b448f492ea85d317f4174960e9b8349cc36696a3272a3aec8834bf38c060594938939510420d14b504a61a4c254a44308869085a10fc21c8bbb1f2e5a84a7a8a60877703bc90c83bb0902127c5cb8b9d170a1aec3ab8bf322b24c525f9c0c125b50eee07780c124320eec07b86050c464b1c30f8621082e392c35b86d30da25a840528b8f149e2b2c5cb8b9d16f22c7c5d18b35262a1e9c3ac83e313fa27fc5008dc31c9e27344d58293052a1cc42708603029a02e49dc85a10b962d6c524965a8b3b089c14044178d9a392a1ddc0ef243215fc2ce86050c424e245cb8b9d170a2c7c5d18b35262a0f8c4ff89cd07762e3c3d38fb71f3a14ac61443bba432030477a8b5b170a2c7c5cb8b9d0b3a1884077931513fa38f475a89f7128a27fc4e68ebf1caa1aec59a8ba316f24e2496382b72b9a15ec2bc8417029a180c2a384e122e2135439b85e5077622a45764417966a2c7c5ce8b9715962a3c52793b9284e104c20a8417052a21a444e87a5124e232c18a85570ff5151e2a38479135d2b1600f84fb2cc6151c562459d818203da174d64b037221a2161c3a917e50a9e03484eb010a05aa07bd5eb214903be06092190b3a03bc24f95092a5203dc17485fa81ef127c1a192c70c3e08ac1fc82a71b823a5c9e592af00321654ab040efa4322e5c5c28b9d0eae2de45658a4f0b3a0d0c79a834f076603042bf92db174603dc5c787a72a3627643fb87f52086155c61486050c1e17ec27080ef058601926e0c42f2b9134c614b87348b3b030490c8d31093e167430292c70c4237045cb8b9d17462e3c3ac8c150d821e9c4ff89cd0e6213843018e4b02d24b02765c0192ac13a5e24f8ecb1c95370624f91dc9a63030490c857f172e2e745bc8b850d761d5c96d8ba301ee2e3c3d3951b13b21fd42ab8c290c0a17ec2fe8bfd09c2058461589cb1c7a3a5c8e14c298d76305437a89ff139a2a74615459d8bfa2ff40b091c281ef48645d18b9d01ee28143d287e111a6059c2fe86030c0a138460a8c2918550a9e2188167229d03be3988c292721030690c80c1093e0a9c077859d258e187c1158e4b27824b022cec49f2a5248642d19559283e0ba69608e5881df48641538b351dce0b8c5bc8b9d151e293c0608643163e03bc30292c70c420adc5d182e915da40bc2ce90c485d3127c2f285a101be4b0472540efa4322e5c5ce849f0cda168ca0f84e101de007427d85191b8231cc5d19315171e0b1e3ac89ff139a3eda077c66d27b203ba153d2191dce030424f82a71dae0d0caac8d30854f4864773842f23c64864773842f173a2e5c060849f2162168c16385e51b920a2c153834b186e2e2c5c783dd0d821e9c9ec8dc317450a9e85885e5093e168c6e4860124323b9c21782c7054e279c23c93d905d13b5e2fa861f258e0d0c8bb922507f22e2c2ca8dfd8cde19b484680172ac134c67708820986f1b344104469973e2c741f18b3281df127c85885e5238603bc9b38d1485d3127c16382a7053a3d3c04342c79a3e3b5a060d219172e2e745c286bb058e120461b82c720ca126c248848105d248645cb8ee70cde19b43348643240e4cdc5768469166a4e34a5584c7130e34c40604dd3861e5212698cba3170a1aec5ad8b79173a2b2c5478a4f0fc61c8411b824d160e040c1cb8de51f2638a46f390fc930f55f478d879d1db64f22163c2e924323b9c1718b8516f22e745cb8a8f149e190c5d68aed058e18149638621056e2e8c74c8a0113561a2c346859d83920bee0e38fda858f19bc1749529175a077490c8669172e2e145ce87571dce0b8c5bc8acb149e19b4aac85a305f62e3c3d382c7166a507c27091711f763edc8f589cd1192095c4ff89d920861fdc6e08ba321f6473a163d219172e2e745c787a72ab254a45c287570d763b9c565842f0686261c5d18799058e27643fa85550b3a0f6c1e985f90a4e0fea2cec29d054e01b47b489e685f71f8c961871d1042020417d836906da1152174d219172e2e145ce86bb05d212042ce8c378c0a188437a8ba28b3b0ba4832849b0922120490c8b85163e2e5c5ce87570d7619a45ad8b79151e293c99b8469166a0cd42ce8b8f0dd63bdc3d38d31136233c42bd85790952271c4ec8fb71ed6410c7f284e28b3b48645cb82e90902124424d9065266e11a459a814d163e2e145ce8ee70fc637045d19315247227f44fb84131c7a251475a9427160e0a2c8d34469970a19bc336906b02c2279c03692af07ba100416d8ba3298637f2174d219170a2c7c5cb8b79173a3b9c33686690c8615fc1748605258e18845d18e9913fa27fc4fb8e3d1a76393c75f8eb5160e167459a84692cce0c6e3f1824d0e42129418d8b5b061a0b3c7fb8fd315d9167690c93e71dcd0ba690c8b85163e2e5c5ce8b791dce19a42bf82e9166a37045d1931513fa27fc4fb8e3d1a76393c75f8eb5160e11a43f1859c88d30f8c5c28b9d0eae)) (q (ReplayFast.packedGroup 6 0x94e366900509664caa105c7a70ae61b0476684a709522b2c52787b283f72584255416b8d7657320b2cbe90bea304a09ccb3f1c4e2d4208cc45b0272115a060d3110181044e9478e1c81ef151c30140ef8bca44ca060c0ef0cb232642ee80c1017244aa060c0c101de196430b85fb09de32642ee80f72536044c0d7887d0d5d044e1b6937e81ef030407786591932435c4378617178a38c407b921902261204a1292771eaa03bc32c886f0182185c5e2901b2432435c0fd4113aa2203ba07bc08b0fbe05ac04386dd077503be06080f7093e126c077811904ee082c1a380e52682298412982e905a202340b285fd277a030c2c981132246261c02642d1802a25743ee82d1258d0ba606081190cf1094e53287a2841703dc08c827701de126c24880c104160ba4042825314a90ba607b80ef0232082c90c80c105d2234a105c0c10922126c96d82e9093e022c01187df010e50841a287a305be0b74a0e837b0b3217f208cc0ef01ee126c06086690cda19bc08c834701ca00543ef820b1a863efc06185f902be01b47ee8a6585be0b74739420ba58e17cc14f8fdc8233486477380c101ee1244a3780efa43203dc240849f041603bc13b80c1023207ec530c0231589082e96d80ef81ee120424f80c10cda04643378015004603bc90c81fb0cda19bc00a87df0daa2fb453280bb0b3e131c38d41198182046410582e9a0962fca105d21901ee127c08c827709020304174820b203607ee5ce8b8517461da40fd4a55a8c254ca105c2e9243203dc24f811904ee124424080c114aa279c36e801725be1f7c105874c94ab008c46942e982324b6a13bc0c124f63d5436a8bc524ee44ba08cd219018203dc240849f0922046407782e90cde19b477387df010e5084105c75503f72c7c59a8b8517462e3ca1b920282331b543eb92311b3229e207bc0c103f603dc963861f0c4249ec08c8bad041600741a380e50b42172c13b829f130e29543ee82d094ab15c426191ea930f03941b4c34727a90a7e8f492bc84ef008c825926c841704640fd80c10416172ca938fa329e5082e08c8bad018207ec07b927b0c42187c96386052432082c5f9934d0ae20a7c46983690f4a261c26a859504ed261e2528b9d170a2e8c5c7847d8ed21ae475b427794aa13648f58085044a1b741a282a306f209dc1004369a58e188cad0808509861b741a2821f054613545f28dc6853f022c6a784c3053e47aa105c621018248640118a60823307ec07b898701824b1c105934d023249e42e596530b89046606081fb01ee49ec105801d08fa0da4602811886d316546e4860309ea45c41b44c05a43203040fd80f724f6082c23e8621130e2b1405286050f4a1f7461080150332293c5658b1f17462e3c5ad8aed27ea129c25489fd072a040c6028dc28233486406081fb01ee49ec105847d0c42261c56280a50c46181492681190332293c5658b9d16f22c7c59a8b8517462e3c5ad8aed27ea0f8c35c876913fa27fc4fb839513c60b9c72a8d3b229215e4104906e82330304562801b2432046466080c3029a21a42098b9d163e2cd45c2907717452b16825901b002911f62f28efe8417030407b92c7269a03dc30f80c103f611f45628bf30ae2486493d8621258e0adc3028c290f4a308425291eb04ae293c5658b9d163e2cd45c28ba3171e2bb49fa83e30d721da44fe89ff072a1bd47038f2505ce24bc105850717b930865c28ba3171e4fd435c8c20985348640fd8987158a03045f98c2911a5370e72a8ec2985310b44344ac5a43203040fd80f7130e1884530d04b105111f60fd80f7130e030493d86210c3e48642f28a611ebe2fcc2b88ac5228211f25f9c08d09ea48d2562c571240a012c9258b9c94c30304825907520363b2a4c3c0c10cf31f7cb36447d8bca168426a84df01be04bc6a785c5098503de0fd80c11c6217ec2fe84ef01ee54a4aac806d02d611f4b079621010a3d54129c6dd068a087c1518e9b04a511f6060836d885255da0b5c08b004605aa07bc1fb01ed0da626184d483f707ec1b492190cda07ec30f85710cd2030477387df14ca1b546f08fbf09aa1f7c23e86dd14c90da630f80c10bca168406f8dfd0fbe299436e909083f70da433480c103f60db490395292ab2168ca0f84f709de45c47dd806d0cde19b406091eb053e01fc00b8fa12b810a7e043829f0dba0d14a1e43bb80d2019c53887a309ee51021b6d2191dce03043ef83690b46507c27b80c50b36179490c80ef0cde19b41dd86cf104202ec04394210eaa0db21ddc3690b4603142cd85e5243203bc5ce8b1f166a2e145d196c115d907ee06086d50fae48c41b481fa86db2c7c59a8ba32d7e2bb20fdc0c10fae1b542d18bed283e02ec27b808703f61c721b4c0c124320ba60118ee681df4d04060c0c10c2e19642ee85fb01de399c2b1937a81df5444060d219018203bc1dd8b97173a0ba4240849f093619e45c28e49130e2e3c3ab8ba30f4e1bd43f386051362554c2fd42e9a4322e745cb8369171e1e9c07780c107762eb42bf92db17460ba49c48b852a3626fc4ec8e7717b64e6c3fa87f70a5a08dc583830f18520e7430282810bfa58842d183732d350da61dd9219018254a40778b97173a4b6c5d182e9271249845c286bb06d2181430f8c1514c227fc3d287e1139a234c39884e117e50da690c8bad25b6) (ReplayFast.packedGroup 6 0x2d600a89af246a005415384fa8107008c0b280c101062de45a480b5166a0eec5d1860904160b9c46982c718ee40c4993811109ee279c576833b08fa5a8c1b6447d8106059406083bb0416008c05a82e711a60b1c63b81bd1e721f1c8fb8b9d036e17f481884ef0c82064c0ca8f55171e2cd419d811115da13dc99389e716f22d245d18609170a459c8f586b90ed258d437a9243163e16141f18395123d0b9e06089d30fba13d46618bc517e6057c90f86412a6e4a2a163c02311a611f456882e7094a2de40608b4907762e8c304808326d21e94163447d816a2cd419d802311a6082c5bc80c116920eec5d186090106059421886cf15da12c4995836d963e0f8c1ca80d3123d0b1e5ce8b8f08fa2e12105cb7901822d241dd8ba3016a020c5cb866f206213841058b8f058e2b445ce42c7858e4882105c20b010602d43378165254e40940608b4907762de45d18b9702ca020c10580b50cde40c4273808d0f662e749108a01135627fc4e689fd1d0638f43ac92a71e7213842e08c77082614a43048b3515962a3c5278b850d7633ec95585d90e6e1eb405280bd15da0a5414785fd0c8205bc84581c70d261a342ac81a71b662ec498b836d28a919be04184b50417020c0b2802311a6082c79c87a501822d241dd80b50d3640c433784e1172e2de45d187b3173a48844ff89cd185649cc5c2469b8106059401188d304163ce4173866f95a21fa21ddd651016a020c0b283bb254e59721ddc1650106008c469820b077502d601181650cde02d434d8828816b2b44337808302ca281405a808d0a96153c3018169255502d60b28a05004602d43f4466f82ca19ba34dc7dd1409192624085908bf3487cb529306886304448ce42e78972020a105c1bd037203dc63b40b58106059401188b304163ce406080b502ce26bc2fe801f243e2eca105c4312716006464340b59e1e30cc63b40838182082c17380b50fae1b5404184f52c7214de3a9863f096e1c8a041c20b05ce059406080b50daa008c0414415944e553c8f7435386763d447368de70a6e2f5c1228415020e0e3a041cf550fae020a0fcc1f904a10b9e105802302ca030417388290fba13d46188bc30c06487c0b0816900da17e44f342e785ce234c544843106a619222fcc6db17e10b9e3ee82e710c10d4e0b394b706a602143a28d1e86a70d4c60b42e789ea2f0cab6883b054a1d3a105c0c102ca17e45bc8b49041602d459a87b31b8a12045d18b5b172e2e743ac833b248a1adc35d8b850df649cc7258c8b0bf5082e2fc80c112ba2e3c5688ba3172e2d6c5a48b79173a37141058759244201ec4ff89cd05ce1a6a4aec5f902ca10a45d18b9716b603045a4857316f218245478a4f00461ecc4348b9d1b8a1e943f087592442234c4fe819902ce3a0c5e08b1f066636d49c39059248a3fec36486bb17ae23dc0e589e090df3c9c7fb43df97ae22746df88f3051e0f7c3efc15507811ece3e6887b10c11a6e3ac8c388cf31b6452e45f9818205942fc80b50cdf21c469f466d859e0ac2334c1611979192621888688bf3059443888651a06599a2fac03b006e2884539454d8eba0c4c3fb4537918e2f5c08382ea82d74c0400a8019002e4a3429b90db0ae605ac4ef453d8db2092c7d340238182008c2a68f7e804705940118b7916b617d45d18ad1173a10ac43487df172e1d6493f8b8f01822d2491089ff139a3edc27087a513fa393c360853d19f240c229ec08b0f4a023c459853c8beb059421583ba8a8f0074b20453d8e1a1294955402385c6059406085a70a8e15345c780b5004658a4105401397462e5c36085730c122b2c5478a4f170a4754958924513fa0cfc19e8d3b00260fb44658ec90a79082e5d18b9716922de45658a8f0b4e2e741058dc524421d64322864913fe22844e689731f1e3eda2ddcc35044e01b21f6c64907d915360b292608a8f03042d391d3016a059421783bb90e2219218dc1f7046509de8b8931c84a71aec71241658182190c334866d0cde0594629908d260201fc00a8bcf002e00f42b9804304ee3dfc34d8aa90042277c18d905f2a3a30546d78a01090226ac129431b8cde19b40b28017211a0054021827701823dfc174853702864a3403f8aa913be1a6c0108c530cd24c042b99151239a436cb59958085d31b34802427782ca3b9a129d03d09b105960b2825301823dfc13b887719050b4636a8d8684ef03047bf86d50cde19b4897425382ca008c33480c1016a0594b28925716f22e745d180c1169218243348b5b0ae62a3c171864304a6264c4d28fa91c5e1a2c34681090aae383c0bd81792201094e0118b35067619a40608b4916b615cc337866d196a1b8c9fa82531709059606081651efe21dc8e841658cd2190c0608277171e02d40b28ad104172e5c5d18b4916b62de45ce9221196a082a0c6c45708ba4b5497682df031a10420b2c87108560fdc0b2884484ef19a45ad80c123a6495c334866f0cda190c1688277151e2b2c5cb8b9d16f237145d187590c1220cc4fe8a011c7a3a0c69d89ab1c4e4f14346817905d2006c052831b160e0db45c286cd20b640121b6c4871c6e36ca18dc7e308560c84126831b282d0ba63f18d990a990b468e992570cde19b43218277172e2e745bc8ba30eb2182441989fd1d0634ec71380c50b7615341a5816921c2030a13bc0c11691)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d9460f46778096150c01f82c303a2012c1d4814701ba35cc1d7895d2ab6012c01f82c303a235cc33b495d8436358c00b46778b8e0eba031c03f0586074402583a9028e0374075885d1ae604348a8806312ba12c425783af8cee008c33e406380960ea401f814701ba03ac42e810d22a2101c16181d1144212cc2578019064211ec1d78ff5060e018a23dd2a9044a4f921d7c03f00960ea40a380dd01d621740869151058607442578019064212c425984a51ae611ec209842b01023f8476f83af16c62e945ce8ec7171d11ee01f804b0752051c06e80eb10ba04348a8847b15aa012c1d4803f028e0374075885d021a45442588d730586074425780190642101c08c888310e23f84259847b08f212949a5827f066208dc18483010ea62e5c9ac8b49023638cc5c74a2180960ea401f814701ba03ac42e810d22a225764ae89e180da274e11283271fed257624784da90cf149431c485d8752039c36fc1d71f09128e7278441973a2e3c5ed8b96826b51d45d2413399022cf4096c11b06d2162a08dc573169d043610d8345080e4d2a01fc10d007e0ea4025811b011a04440e8947d10ba04b400f904e825b00fc1d4811b03a23e1407380c510ba0444086804b28fa023490281b7037a02dc09993e509b60dbc1128373094a378423c806d114e15a428e851f28f20f5481a88491c922dac5188fe107ca16bc2b98d3528ba51ea08dc10d007e0ea4025812d1f0a2784a3e8c7d026a3c3c25a85430a9e046c00d83471ade0954143832d08a611040ffc867271d04d601f89e1021a0ea402583211fee0a1c10d89d3021e12c42df8c86825b043401f83a9009603ac06e80e7025a04d405b813309b612c408d4135803e086c8f98d63002e046c25a9040826702dc24792ed00da0c9c510410d807e0ea402593311512043478784b713c2137426d80eb01ba02dc2a2849308ee340408d410d8752012c998803f021a06f40e880851f0a12cc07384dd09b6146c976962f00d900fe1d4804b03fe4cc401f808d14f22574976403f80960ea40ff8a890dbe04cc09a85d90bca17ac2f78f0f096e00fc97684a306fa09c438f881f27a9128e9768a891e1e12dc4dc811b003a0d1c6b784a308be13642b28892807f07fc025803f14c12a261268321050d2576086808525fa257253cc13303fe0ea40259331026a0df45028f0f021a06f404292fd08aa12cc532c2710e3d298625b80bd8abe136201fc13303fe26e41d4804b266217942f7848f0a4200fc05e8da514ab18045b549b9a7ba127475c47ed80462daa0ffc1ff0dbf008c1b5c5ef16d507fe02583a9026651f42f786df03fe0df4203938e83ff0ea42f781330dbe26e43f6836b03fd26e640f93291ade08a49c746df826a04cc1d4804b065a3fd47fb81f10452288497684050fda15ac723803f0dbe261c7bd91ff101d1fb610d87ed007e04cc025836b26651fb611481330bde0ea402583471ade4e3c2b5836b043608a426c848f0a4600fc1a38d6f271e0cb44078287061209521b4cea916d907fe2ec933b0436089411485ef026604d42f285eb0752012c976806d140a28840cb832d0c0a09dc1b484d90902128c00e811b011a06f43f68459112626e4668883b03fd0da62ec85eb0ae202341b4811a9443307c502c08f01160c84143808108a927861d4804b1f0a137426d81d70a36277e976932500d90dae1d4804b06d6043c25a84b1022200fc6b28f0e86d70ea4025836b050e3fdc0f889d384aa023c04589d286d703e41d4832d06420dac22784532c6a49ac42e8f8513be17ac1a383431f36010c23c84af25461fb47f08fc5172e2e945a48b8f0e122d6a1b5c3a9009638ac4ef8347068a4f9408d836b037a074422c49df865a0ea46b792a1271d16be2d78b5e93a7130c00e811a80272d245c78b5b00262de24c3c10d03a21c2a4aec4b3266523e66788763196a1aec74c88bb2ae6485a055c0ab02fa2f42459c3a11fa920a6a5286fa8fd3101c44188428fc70e9497947d390360cfc19e85b507da3b223d9c14316dd1d167bf8b288cdf008c5944659966a027c58f43bb80461d4c0fe8fc52512023c04592dc85cf58f4983412f825e170a163c2370e41067e81183ed16bd03060cf88f8816b1aec6928ba480470b1c011865910ea03047bf8dbb0776404c0a18d8901690b1e16380230cb2357c173465f8efe2a44406447d85b20b7c22d436d84561bf2173c0230cb20b9c163836d173a1f4c753886686db0b9c163808d004619641b6865f08fa21821b6c0c116922d6c2b982e7058e36ec5cb836d17461d645c787a70d821d1459a833b12f6272c4fe866e8e8b468c01146f592420a5a173c2e711a6592401140b58046196405a469b8eca1d9c45f466f80461964a9245858ede2f6223ecc250a964ff463b86030baa0d9a217c9551aaa0e1a173c0230cb20b1c1dd847d01820b9c2178b49172e2d6c5c78123166a15cc3608b1f0676278c4fb85852c522e722c2c33b23663d8c58383dd06420e74215845688fb197c1858860885f008c32c82c7085e21921ddc7e310c10db6b2a802285cf0b1c5d1961700450b1e43e802282cb1b34995408383a2584a011c0c1010605947bf80230fae3c0a011c0831b12008a153c33b0d76490a105d3e1291d008e10580830182050c7bf802302ca340c05ac019002e02d2105c8770105) (q (ReplayFast.packedGroup 6 0x110e578839506660d3c4978e3d16160ec41078e5b06be2d340629229174220944418ba70ed239c47da44378ed648ca1e8cf7f16dd0dce1a5922286d7080c1b14273841e1da48a442338f662ce20ffc6c912a904d623c81339fae13ea089c63f16e502060df83ae80c757f4b22404180960ea454480630bca17642f5804080c71374b1b84b32605010602583a91512004c031811300fe06e40e080811ece010436b86d5135e2daa020c01300c6012c1d48a89022601fc0de81d1028206e40e080811ece00fc0998041032612cc13b85ff16d504ce91680f482270a1c14283270465018e3668063085a44ba031d5fd01023d9cac58112808301fc0318040822702047b3804b021a1b3401f83a9151210cc0e881bd038206e40a080c5010a036c03680bf093a1b3451b8e5922de14942ff8fe10266282409a4081807e012c1d48a890026110c22282871fee01fcb1b81bd085a17bc2f585e50282224c04082330d9a02fc031968f021b12cc24984d8817f01b465e8f208103019c11380f5253a02ec26c8717104100fe02583a91512004c1968c931fee092c03f81d1007e020403382dd059e0b6c113827308be58dc0de8427085a221c44885e50bb2050407a929d017e1c6426492b6817f007492681c1082613642aa88070e36256435b893502263f8442a8a0b1412283c4bd8cb51356046c5a58ea92b4d02060258013065a0ea46498ff7049600fc0e8806d0466018cb4784b309261364040808308be06f40c881408103202451b40638752036c4c3403f80d201ac2b58233093a1e6c7bb84d880270ea4025803f0b7a004c544933113a601b4031832d19263fdc040807f03a2050406e80bf09665a3a040c56b14c21f3c291880e80c7018c2f285ef010216f44e9806d0bb200fc009804b07522a242f5810d068e03744c3801513721c2c25b8a6104ee120429181ff050e0dac1f8863f06e61d3c6e243738096004c2de89d300da0ea4544810d01ba261c00a8a610902018c2f585ef010217942ec87d91b890dae1d4810d01ba37020ffc44d06ed043604085bd13a601b400983a900964cc454480630bb217ac1b58eb914c2043425981fe86d71274247808903fd043604085bd13a601b400983a900964cc454480630bb217ac75c8a61021a07fe4f4808513de01044f5802113024b24143917300461e9418788eb26150436031804b002617942f58eb904ee02f636b9394810316f44e9806d00260ea40259331151207fc04080dd22a212cc24784d8816b207c23f4013802616f403185e50752012c05a8327064201b404080dd021a45440ff8e4710420dbc9f24081880e00fc1d4804b1ade1c2cb1a834703a202048a840b5802602f420385bd00c617642f585ef007e0ea402582871fee08dc1018229044a086c036836b1ade1c2c23b881f068e074421b808706120c047d292ad08f63f841b98b630eaa4d6405a8b9686e73f8442485170ea64d645cb8b630eae02d21b5cff704360ea402582870026101c031813b140a09520ffc4070a3a147c42440bd880e16f403185e50bd60ea41968d8119de576c8e5851d0c71004e1d48373018a004c1a380bd065a3fd40ff8376817b012c1d4947d00c617bc1e8836a802700fc1d48373018a1c2c0e885bd13be012c03185ef08a6086c00982870642279c040c48f017a0062009c03f07520dcc062870b03a216f44ef804b0082123c0098081017b12bc05e401380c617bc2f5803f07520dcc062870b03a2114c13881ff086e16f44ef804b28fa17942ec845708ee224c17183090ad6203c3be8012886f018c2ec85eb08ee023c1848307075e21a20ffc373018a114c138803f07521c2c0e885bd13be012ca3e80630bde17642f5843708a211dc0478309075e3d840ff4453807e0ea4385837d089a3fda1b9c0630bb217942f585ef0752012c1b984a5099251f4229832d0a3621ec77e84768a372d6c5a48ba316f250ac3048d3486e716f42af8373011e018c2f783a9009651f428d45bd807e0ea407381d70e15157e1d4804b28fa022c03185ef0a3711dc196845288ef0ea4025886f050d0dce03185ef0752012c1b980dd002a51f44ef8321050e3f34229856b101e148c26c445396d60f46011938e86e7012c1d4895d07a20dac01180bf06e601fc69c8a5886e700fc02583a902820c8450283731fed0dae1b58062817f0ea402592f7017e01b21e8c04b0752257403185ef027651f44ef8b6b0bd617641d785e50096008c05f82772952123c2fd851d09b102fe1d4804b065a15ac7fa84d9091e0102031c03f0752012c0a38d7310ba0b0c06e81d10cee114c4ae847700c602fc0318453007e0b0c0e8804b0752051c07582e91512006482040bfa40a136c521851b25ee01b2031c03f0586012c1d4814701ba35cc42e80eb00c619dc22981d112ba11dc02184b308f2157c8f38019064212940e280c5240a4f94143947d0aaa08941b9836f01023f34180806d07a2147c2b5874f16d639245188fe10b5e579c1f28573017e16f43a3945d1671157e2fd9199240911de2e184b129e5114e33b803f25ea278433b804b10ba114c23b832700da157c273941509bd11de01f804b0752051c07580dd10ba0a1c7fb81f1008208a411284af08ee4ccc03649e190ba012c25b84dd0abe2782229c08f007e0b0c0e883a900962dac7b3937908a6) (ReplayFast.packedGroup 6 0x1bf437d822b094201b2661caf10f522ba2660c6cd1929326616e822e992b27e48024c878026321c9b28c99192a13ce36a851909e6330264ac013190e4d9436a8087192a148c6618347272a0212661c78300d601a49b286d522fa3aec0784c958026321c9b282d1039e021c1ce8c9519860dd46f882dd0f45330e1a3808501e2019c3d184931d713266655887705a21b540e7808701463aec4108085198613dc03c852525fe3252643c0130daa073c0438755080a4bb48f483f10a32525c65583f107ba223c43b8a2106d2046c7f08c8715de2e9c5ae8b7b2832424a643c11b106a27f44fb8d3b18f24ea464c84a50e361e946438e85219932662d88fab16bd321e5af8e8516b92eee1558bba94ab109c1e945f18fb21f6c03f4303a5120c0c1b7c42700fd073e00981ce84e31c747d387ea839f334c0e7891727e62daa0e7c88710e2101c1ce85f1039e3e5c138881f068e0224989909b011a27e476c4271880e0e747cb883b110e334c0438d6f06ea30dcb6582dd22964efc64c41cf8daa208441d81cf19a60e741b741cf8daa361c5e38407073a0df41bb963506860d1c888931319861c7c0e78271190d17c641d8cd3080e0e742f886d5178e361c52a83772c6a0d0c1a391111986073c0cb815b16d5295666985f110760e7452a836f86de3dcc5b54cc38daa01fc6b8917a94ab2fb42f8c5f1110e21c42038087073a295466186cd23e1330e75c84930111295678d90c70f3917c60438cd30f0e147c28c8523111217c4438883b110e0e7426a84b3011235bcb658a548113207c1a283472975021e1ce8089089a148c28c85252ab2021c20383750436330a669c883195508063d48b9c810f022422685230a4a556475c839d010e092c10d86d904020a043cc873f0e390a061968280998702f40424c99a83e2daa27ec39d2c6232aa043c4fd010b0214043467f9416356227ec089089a148c28c80bc889b0e747ea92ed0899022640f8345068e441c2488347068a207c8838c99011219fc75c8799065a0d1c1a2881f220e0e7497684b3272a1c6c6b888011985022633f8347068a207c883839d196e124475c84fd0f3a0b7404444fd903e3262044c79d064e0a0412684b3272a1c6c7eb87eb004613f2043c089010e01fa661c45f0366063233fc67f068a039436a9107092212cc9ca8cc18e7a1c6a64cc519272919fe36a8d870cfe4ae464ac39d256a4f749ea87a30f8a472233fc39d256a016c7888d6f2c6a0d1c33f8c938922168a643c1970372115263bc5230b4531a64198ba68a271f1436a877d101e144c3a54c5382b61802626c77d0ada202a61cd2d5084e116a61ac1db0bd60b0a5fac5c316be11245fa90cc98671f443e7807e986315bc3584c29a1c655045da4a99a7122a6255ac6d5156930965af8023169d30865d18e851749307e0118b68982f21f48e84c13859a0cba602c0ed00d92fce2ee90b097e331e45e68fab0b5643720bec209000e388c1ad817d20292f6e1d1804b04524a848f9947d1b060d1c24991068ce7008c339874d0e964a2403584f28ce7008c3c1878509e64a243a946718ce619c403f4bd9a58e58025e8c03700723b0a17bc85105ee21525e7c3a919a521d6b248875203201fc33190868d4f285c24f8c6723da137c353902a978b1b3c3c08bc390821bec2908d569767148c2cd4bad8f5e2da2105c88307fa21145d6820b004618840514bad87fa210c422852513420d0c00d8bad1ef201b48a580b925652eb6033819322f9082e1fe8843108a14944d0834322fe0b4c788806d0416064c0f9917c95ab0d0c1fe8ad496e73a545aa4ad5a5ae3d0a4f6c5cd09723bd44e8c543148526861a183fd108621146348cbd0f2e06249f082232725260e43b9019219e475c56a4981881a210a469c765106514e69e2858882d7346c3df85390e250276366871e80ff006446940439c1e1a3201ec32d1e55008671f87128033006400a8cb1179d006600a85e9179d005656a8017002a006403f80212616274404e87af26161a044c0816b260201fc00b8019002a010c01e85731b3627b24c0c16b2602191c4288a0b1a761a040b5930100fe005c00c8015008600f452185ef1c5e47020b5c5d70032005400b8fc080ff2b5403f8019002e005401e8c9502d6317486d416b82d6123c0518ef8891f178c914416bab020e4c199834f2616223400b8019002a260c20c816b237e405c98091c1115224e467a89811b02417cb11835d018a21bc9fb416b802e006400a89ed2b020e4c199834f111a010c5d6848f12b22684413820f075a47045b98e5b02d624aa5d6cf7f1df12dce7878c4c95ab008c77c4ad18f4a1c82562c5dd21fd2aa62d085211de52546314895095232d343048ba694f316fc0df900494b327e480281bf0b8d28861d28c7e93df12e47318d010a8a426a4f5c6cd204a27a694f871e93cf223c67949e18932168c8f4870093a70e74ad849879566008c569495da292457a437c5df225521a6011851a90bb019c31e4809966e050c5b6476b8db249c49be808925911d1e0a183688e33008c5b0471796a215cc59f46778c8e341431ccc611d9d170e8118023023516f67ef93df0719157e7dc8ba68a372d8c5b6875f16cd13ee26388248237046c59e448fa04a1f3c174447b974e5aa44284453910638321b9c40106e60f52226d43300d9))) (q (q (ReplayFast.packedGroup 6 0x1bc414a87170ae600ac6358add22ae2a7227ec419177e40746d896191c4e2d5a273c9fd141651d45df93611b62377c5d444d188fa008c62e83a501460f7463f82a7a71213445cd8b7d16722e242e18ba715220a9a268d38909ce13449ad44e7a8ea282c5048d3b196a4ea49c8939f15de134e9f48de516b913469b0883513ee31e4268864717522efc59544d196ae2c9ca4987a91b4504e63e18f7f18fa38ac23e8c5d0f324e241d2802301464d8c710837907ba0314b65819100da223c27e91a50872114426684d318fe134452d89af0c864d840e1883500fe27f42738e830a4e154c30287a5027254ac3238419164d26be9c493f10f3226bca3a84e11416282450785271d0632d44d5860502724e443468b4b15de378c5ae4a5b969a2df45af8e01174d26bea3a8a09196a23249c8925f0f522e623e1c3a500d608943e1834725da4d8a3e1c06700d603c44ef4695903e19f61a2869488fb43a433e86250c362fa4302825314b6008c05193ef29d6220c64882d9197631041d0924d08fa1adc4d78ca9249a4db43e149af968e2bac58e885719524dd223ec47d10411f0e607821729022cb457a9117161911f633e861b21d2220c3128c9117d253ac16c8a5b1efe189c01180a314fa1f0c23e93d1225e41c40dc89ae8f873f4475e87c3230d310622f84570366461a33ed0e90cf9308e5ca935b26ea1aec342467d94b63dfc01194eb110632ec4228f17009a324460c85230a3e01e47318cbb23ca447433e4c0f97362c8c5d08b89222e2c2a5d7c88122392d5636b86d9010919de6ee867695af0e945d7476b95ae456c3b5813295cf12fc7cc4ad78a961facb31808b26fa35c252dca5b15ae4e348304ad78bc65b4a52dc621214d25fe3488e9f1c5d21fe435805d1e7e10a42928354900b0f645c582b08fab2b9c5784793851a2b6a3c8cb4715ee2d148d98b428ef7092c62c4695868e4c4c4f4462f915604a22a7c62f1921111eb448b4c885f085c59442db811a022c3f740c381860212129c44719de21fc6be844710fe153c4028253085e218a129c54f065a0b6c223877b0f262fa434a8f110a9e33bc0c491e90eaa21fc1298c5d0c0a1e4441287d516de392408d8955137e54fc4bf8b4110ae3fc24bfc90117f625fca6b8c4092ff25f4647890117f636dc4bf8e6f1f8525fe2f78ad68fab2d7c5888b3b15f22d4c5aa95d316ad1e46198924d07aa10be21d882684a70b6c223877b0f26363c5f486951e22153c402860510fe209c62e83911fc2046c21d83ad107e49343c882531712296c5a64253a49a094c7178993133632044aa8eeb0faa36dcb44842e8fab428458b425395b62b9457484190d76094c6cd82c7894a0b1a3c8cb1116762b7c84188568a9f48f443f82db088e1dec3c98d8f0a9e3c1c3c8897f00fe0ebc3ea8c2292ff33bc0c791e9085a116a3c8c9b5181d07f60c48ed107aa07f4158454f888e3acc62e877b05b6392443f88250f263c44677818f17d2363c8f486050f221d542eb85ef02363f84763804d12fe116cae28c39082601fc2b288130f4a153c92984d90662489c4104ec796462c2c5c48b932b96112275bcb39066a2c8a52dca5b16453ace62e887f104e0e44412844719de063c3c98f1117d20b6c3bd8d8f23d218146a3845b0bae3acc40984c90e361c8436c931e9d67046c20987a50f9a30cc7f08427249a2fd442c9253141639546e886bb2cbd25fe724924d12f625f4505897f281e4ea4a338fd917ea133e20c93a2888f21fc4208843192221fc41384472d850b6e43f878b05b6209c223884285b71e2c43f8815104a210442196c3032a01b426782db0e0533e62eb84b92196154467c4ea790ee225a74dc34307fa0e141ec80b9030a2b524b8c297124225c4ab44e9783b6224422f4e7789321c026afc52523d2357a739c1db0bd61ad2738c7a91d1d27a64f4871a9be30d146f84e5b872e3d9217dc68d05f61a2a726c04d13a1219e4228867108535ce2078d729ba7220c20390030fd23de43c48dd29c8f2c44589864700462c8a6e0c103072e3acc7174a4d949a382a521c481145927464e885c08a8b175c73184b9220615145214165897e0592532cf7f16d920a63669063146e209426388290e3e299416a8dc1045938fe369822c9c730d1471bc3470109199607080848cc7198c3324e1dad960dda70dc3990252049c0e38e1a9c1b2194431964b1bfb15441d74df186860d1c948847501090bf622c845f05fa0cba6e9c193074238ac7ca46658cca01fa6e3cf5d171607f41a5c34b010937162f18f5e9b87476c81c4dc1803e006cb4786fc8f931f243e5807e97eb2fd459147b18f6255fc3fa4dbb8d721afc1234d4187263502242c899090a2f7a6a0c3331cde35045fb4daf86860f626cdc33b1c9936663a6854b0ea127763ec89dc9b13127c6c64c8d875a32326b9cf1b1085359658a8b511c722b8a31bc14316790abe0a186370416181434483ab07ee3cfc4418525055e10a45898d6518fe3f826b2cc7f1ece2d3c71d8ae086ab4b5444183549ac7188c7bf4d5f87aa54e40c4806c9aaf038c0424d558b36167c24d8dc925aa0f526a7cf7f16c9350e199916297fb38c45fe808488f711ec5c84c41968231045a1418b8316077269cc2ad2bad34d644896149a4b127c9724d1f8dae12fc2e0865d19f3171c53c85c099e7) (ReplayFast.packedGroup 6 0x47cc800808481c71d543bc916f0696005c00a8bfd01c6008c5c78b9d174a2cd45bc87af177e282465a8ddf0f262d2231cca9116f9032e36786390195038e5fe8023002a005c1a5916f0f0a1e0c3aa80e3174a2cd45bc93531f56282465a8ddf169218e4a9480ed0df250323c9c49f2a51038e36780e309ee552c25f94e329d22862071c6cf01972084b518e36802b032c00a8785258e40aa065c02306961de49c180150196038c10e8113893e360a071c7850696005431c92c722de021407190b4802b1e041a58755022600545d18b35163e2d243c98aec802b1b3c3aa87790f02008c1a580170226289c00a824e963b18246da424fa75e093c59c8b4d15e22c2c591839901a6027a127c21727b6093ca3d8b0d1bbe034c4fe85bd9d0624bc2c88df71a8500563c08023002e33ac1a587550226289c2eb80150b7a132e11b84ca8b7b2e9c9b0941910aa395c9ff44cb89962ce45488b4d15e22c8c4578b5e8997132c30494930c8e303a265c83313fa39542658e470c8e2c9c56f8419072a16f2265c833140226ac4fb8c7913fa303c60f925d1f790056011878101961b3c3c2834b0996005c3aa8113144e0b4400a916f02b64c843d2873d00f2180c302864317ea21445058a091d0632d4419962a944f2cac58a8b7b15c62cfc3c9c0d32d7d044e3bc834b022614de87480232705132e27a87d90a6d044e06587810226132c6d58ba28997008c2658dab1749132e3aa87810696005cad689f718f21b3c6d58b351f56008c321942b0862060e6c3809282473d6478c8e1f2489044e6d58b1e8197008c3c08779002e0d2c3aa80cb173e2e845ce8b33163a262c750800313ee13f463c935b28ed032e06580230f02005c1a58f7f16922e8c5d28b35171e2de458f87af0c1254f2065c0230f020d2c3c28755258e40ac5d18ba5166a2e3c58f87af1b423a8200bd0d7223e1de45ce81130722032c88f8023002e1e04340834b22de05bc3aa86cf17462a3c5d28a4f15962cd45a48b8f16b6048c3d78b1f19aa2c1c154818310a228245068cb51d7e289c3fa85731a7a3914308910a8553444c18888b48227032c88f8b4916b61d543bc878122de05bc011834b223e005c0898039173a1a042b98ba3174a293c5658b35171e1ebc122818310a228245068cb51d7e16145138bdf12ee1fd469e855a83072b2c5278023174a194432788c71b421052089d11f0ef2044c5ce40cb8f0a4fb48b794870caa032c2fe84f702bf057c0424113802e447c5c780230696447c59a8ba5067610647558ba48197447c3c293ed069645bc3bc86550bfa060c32a85fd00465a8c8d483670baa170435684cb257e0ea49c1401782260aa427a873d0196005a127c79315b1005e127801681970aa43c280ca8553044c3c2834b0d9e0aa45ec87530c7e4c825ecc1130fb253c400b42a985522862089d0d7022518e627b849917b1044e88f878527da0d2c3678be9010a38c427b94df0c86195408987db0e420d2c01184a5174a2cd45a48b5b0c723eaa5f4c78527da51ac8b7815f223e180439e877906961b3c0af93ed0bfa196c5f44c0f964a2c3c5a68447181d307e5888b5f164e1064607c3e31d492fa603f8023104246aca36424f849e4c821a5c34b17d2050a1a5c34b181e196c32b916f02c21e149f6807f0c0213dc3c192d51b8d303e3bc834b0c861e0c3aa8bfd17d22e745bc8b491bbe27dc63c8023174a215442884130f5e56ec5c7900106912fa68b781610f0a2fa25fec78117452fa6963860109ee2d561a48d2e869745bc0b0834b233634e21a5d16f02c2326c1a487850f022ff41a5808523d2064c82b434b97fa13d4301818902d201b4272808486930d241a5436b90921c0c1ee836a95ab076c2f586ac812701fc3ec8092859f064c788862101ca0b3c56a4581902e20cc2c086ea95af149422c8457031e0b640364a7d983e4d6a52dc407039e210a165c2cb1ff128d636681cf199526be07486230b3d099e19986b9072639d20b5c241122624e44df8a0904ce273caba816b062d263660f8ba08087191c4c28c811d0631e466c89a502f63c4c17b8042926b0ccc1078da6821f043c97e47c3838244ba3b5d2c70b36167c99b849b0fc91a662f1928089fb173467544d3811213362f18cea868f207c7768b54854f30cc39041398272180c9d0869881e35a6430b95f6811336ac04440a399f23402044d23d0756022401180a308fa32ec4478c7f126a0a9c078939f09a62cda078c0f12b5d04e600e808d251d03c692682a727125a4435d945701e20f8c58a9245162103c656d8b0d28f64dac42b40899efe008c62e8c7d074a04e45aa808913f2426c26684b326620212044c139011213f430140899efe3174011876b068e01a4078808889fb04e47bf8c5d00465b2c044834700463dfc09c96cb011213445aa847d22ce4e52044cc5d01122b5c04244d18bd231f21a3c02309d61daa09cce2b111e11f462e9389074a008c0518139169a2e6c5be8b3917122e9c35d833b18fe49145af4139868e04e41018c5d0046028c23e84d116622ccc5968b3728f61aec4c644d19efe1f0c00d834709a245f406281390406029423e8c5d27120e943828023014631fc2738e3d1d0634ec9e684fd135e4e7c269caef26c2134a4d7ca09119232d420c93892d2220cca4994b10d761ea451a9027076e)) (q (ReplayFast.packedGroup 6 0x29ae5ab875f16a523b65a2875f1681225e5c08b1690532ba43af8ae48f9b0cac036474590f61f3444b45878b0e06dc00d4587a8fe06dc0b644379b7e10dc10886f28063346c3df8030897b2ad432f863e84bb076c4488bce83df0a6c0f741258dce161a090c121105232aa090c121164a43a456d8ac9164e4f7c9b58745097a1c145538a6b161a493406983951b6e26144c78bcd1a6623b464b8ec322760bac09381251a860784465825d005d20a68748ac927be2c9c4148b3302422c943a284bd110621dc4478b3716722cac5268dd71662264c36a8cb51dca58b2564d0e9105212f44e8c5d7195212e444789d119d601322a2cc7f0a8a0eac0264829a45220a409085d726d61d142f78adb164a31745868db5131e325c91e8ac8905304842eb936b0e8a17bc56d85e9164a12f462e8b0d1b6a3a0c4fe888d04a62cdc41487552b5928862ef8c5082432884266848f097a048451590e9088e013457ac5e3093e136c26f84b70ae128ae2ef8cb0824304842478b3282431334596844715ea48ec92690e915b6111c5868399166e1da43a284bd14562a9c535883310be27f41f483eb1c7a24bc37986ed06be1adc0638121230a08dc6df85071c0e1e9438e4a279f4602123a2c745164a178c513922916652cbe2f381a2944f289c5978af50fe21d1459286050bc6285c815859f0b360e441d08b2d243603142408b0d249a48ec63d8fb4965f1d142668b248e8b15fc3a28681144251ea575ce3910411d1688f8b2a8cdf193c66b44bd897a1d122b8c49f138215c468a870300d638fa25ecb2f099a123c59984bd0cde2ce43d7907d009a178c633849f1b8a220c26f8b3123f62cdc2aa87591d1523a62f388e8905b1b4404244bd8cde12f23e9d03f228d12f657587450fa62cac2ef928115d61f4c59587450bbe2dcc5978b39165a2bd4445882d072215bc1208b2714562a9ca0784bd232a4f7c2528b0d249a316c76147d396e62cb457587450d322bd43e9874516722bac34c8af50bc6094c59b87f1165e2cb453589fd01fe0e441d08b0d249a48ec133894f02d51f4e5978b391caa34ec7279575281e09045938a2b154e2b6c9ef83970fa60e2a5b9c74515d617349144aeb965e529c5134ac9a476350a548c5ef1919289e59b8a2181ca2ca24ccc5e71055262e104898b0d051a7671c837a8ba7175c63e804d1952398c25c89d10d3a174a0e5c999039526ce3268df89317205c40d90548dd724441234485a12a1bb43758209090923f636b86d9016d22ce0d381ad2761226e75091312a851eb62e592828f571cd439b87ad0f56226a43ac22b093a4bba412c5e10b3e42bc06f412d8afe04b23f2c38113651f7640c916c8f6333347f9462d8d721ec2055c0270155176e3238ac88987008ca97448d98ba321a23dc16318390d561aa90a68777345c1a44169a01611f2072d28508f90216072808482bb0574042416382c6021206dc0db0109037e06f808481bb037404240f382d2021205dc0bb010902e605c8084814b0294042401d803a03ca07ac01d01e905b600e816c822f007408b401b803605b208ac01b02290676074862d1ab5038600b916f02de1e043bc875501c2032c6e284c313ce0da437083ab14623f8423d883313ee31e41dd819d0d12303a1ddcb5916e62d7a0cecfe116c228044d589fd1a763a0c1b4811b136e16cc2ed83bb03364f140ce848d039623f44af447b9fc20da45298a9316422d2c5bd8b5d181a11ea2edcfe106d2046c08e87dd106627dc63c85db168e2d3474a8b428fbb58ac5f5847a8bb73f844fe83bb1d06378c89f44c3994a032a21acb13051a2ca2217d0e915d50c0e00b8b6e8197032c181801701c21de45b78b1316ca2eb44298a0b1caa2bec199902c877728044d5868d16c1093e447842e819743a407084130776371418180170f021de43aa86cf049e17a42eb80ca87771e0c36792d50775093e6e284130606038412740cb81964e92127c7810ef21d54367882b104a112c4478217049e0eee7a4834b9a5e2e341a4424f849e2caa065c0cb06950c0e1818fee865f0aac1864303a43221d442680e1002e1e143c187810ef21d5436785ef0bae01342e18877203228c419783910bb61e4c321830307ba10d443187dd13820eec240903909b2007c26143bb86d21f945a58b4316762b74a7b83ba8fcb16244c78e83192e27f441a8b2115422bba3c9c8772032218443287dd085a0062181d01920e201fc6fe83028bb721dc73c8ea725aa41c46fe44af9802045a1ddce2910690c0e2a483bb1041038686480e084d73aec7cf808481c31b3c13583430f06491c1fd878522de22cc1d08f331ca20ddc37c80e10fca02141ec83d50e820c0c257847e84d709ac223c3a1142d09ae3c0801716da1e0c3c983310f02005c3bc87550d9e4bb41d088271056223c1b4883313fa2dbc0658a210bb6111c062837d04062b8457d8b650482048672a8915072e09ac090838a8f271e0400b87850f061de43aa86cf241a0e8441392ed25de223c1bb80c506962dbc223c369106627f47278e83167a162c40b8afb16ca2da43d78df286972e9c59b8b9116122bbca0c833b2d52396a071cba7166e2d745848dc115dd032e1b48fe10236032ca3b8e45088d032e9c283691a95005e3c280230696005c00a80e30f26032c4c5479381c600543678ebb0742) (ReplayFast.packedGroup 6 0x2dbc1d08dff15e21b340518b5f0b862ea423e8307009a04f44fe8d3b1d0635a49ab8481146e392c3cf851f13121362183c3a514ba2dbc50b87e30d9a3dfa09ec307169a28ac1838b4d21d204f4234ca1707420eac0268570827b2e6c5d0830718a22e9c3ac8b7d169a2b4c52b819f17123a645b786050c1e18342698b0b0bc6166c2408fad136233c44e389d9185630bc87894850fea138446180590aae24844b984e3001630ec1d994aa8203127c657813d006503f608080fd1771110e44183a1080e115c22f81b3232e0772183cb6f223e2df45cd8ba124422ea20cfd11f033d0b1e04f819f164e2f220cfc469013e3094163809f0f4a0c1c5ca882f033e4eac38c84690756285c31c8c69169a27f47418b6f1c4e050c26980c5264226e487484ca858f1e940118b95013e2f2a0cfcb95058e067c38c42c7905e0c1c04f87a50eaa4eac9c49025146e21dc27d419f858e2e544178469060e027c3d28c1d00462e6c0cf8a170bc62c1483e83a10f32250484e93a508862bd44fe8f2e833f008c52b8a97130e170c31c814318d22d3409093a513fa27fc19d8dff1d0634ec4e6897b15e2389c0cf86c90e5a1cbc06487aa983b2e5404f87a517972dbc7538877219204846338d4716263aa459e88af15c12e5604f8ba917292f265b78ba9804611f45d34b9588d2027c5ca8b6f0b86178c7218b6c972b1e94183846916da2e545e58bc903820ebc04789f925961b648e68250972b2e54163809f173645744a08b0b0d761d5c49a8cd316452e56183809f0f4a1b3481284b716de2f2c3e18bc8960b178c98c4a5d89a62dba523c6cd1995290e0428376931b207c36c86d7010a19e238cc719175111a64e88307858e027c60f802316ca0b1c04f8c1f00463072163c98d013f027c1638c7b173d0b1e1638db1013e2134183909d172a291c21783950666034c417812108d24e746068419125e3bba183c7a528122974366871d046e027c163884d085e43a48c783a1175247cc5218e3923e22c14128839701163cc4183818b08aa0f741f893c3024227f419d84191ead297604f8a5d058e21344a08a47109a04848c78c2294bb43a42e99408948750243d284b320490b1e5158a43058e0e8462d8d3b013e10bc4268b5926b650243d28fd316d2129438d8f99204a207c36c84d3010a297262dd409058e0e8404f884d1456290c9ad8a0b28ea0fc41a18b03868e2082163c09f085e2134a048a2b1752290c5ac935b172a2b1c5258a8b213a1e9453583950206395469d8ec3058e16da521d40913a343a44e8409f813e290c83e8db094871ea42bf8b03013e290c62d834f148e520262dc84d200e4272581c09f2d92290e2f7809f8f52027c5ba918f1485291e0a18c5a9487290c3d4809f16ea2d9c0a1888f19765202521c7a9013e28ac5ba47618dae1b64042409f909a1ea463d8b990f6a1edc3408761213a027c4d289a3196a31e47ba846f1486291c419860d1ede2f82523c7a918f62e64a04875518e60222521cb992c322d9c0a193ac813f1ea463d8b99109a1d8484e8cc30d021ed43db8a431b62586406989b306660e5448f809f07d60fa43b78be0813f027c5c68b66948721343b0909d19861a043d48c7b1732291c54387b728121e942668b03009a0e645218799271225041078a8512ba04841f583e913da2d5c32382fb0c0a2d9c57acc67142e10fc2f1934704621daca3882510e3a207c6aa4a438d022bd4a044761909a330c1d0882b0d021ea463d8b990bae178c5ab8db12c3215cc64389a7134a3a0c65a87612912377c35b8a42990f191c78c868d0fe6378c4fe8dde98f711f462dcb690f522d9a628c47d16dd310606283432a05307e6cb8b92983b1e9c5b34c0fad522e42606c3e3154119f636a867d104130063e2874c97ff2ffc5c585fd0c02152403f4bff82ce2ffa5fec08f04924a925fac7a919f5103e1bc822b199216841bb84991c710de61bc840f06f92fae06c80072d5d15c624f85e309be136c2a0857097d355dc99f84ef0efa187c3008a1b01e527861a48c36881f207c4f08e38881b103c110cf11081a0882207cbe9197a03b420785a30df2126434e4be997d62fa4667882d8da620b25f5c5a317d31284abe42218c6a3c4465e822b04420dec5ecc81f1cee38e2110cf11045618d465e85990e0208844164bcf9ad617640888cc10b812eb610b8b8d82860482402c6ff0e061b4c368879b0f1e0fd40ae880497031b54a004b73894a38ca5a2c1d500fd2cce1c9839715b12c9e2f48ee895d3213410b4a6b93fa282c7b788bc91db33c4aae488b9116448244bd55f19cd05ae199820f04ce05aa077c4b1092203ba434c891065a20a62b788148abf4a64896451b8666331455040899f2220bc8ea888d105e21a47c891d5164e022480b851a811320bc2af8f9123aa225c414882f23aa3e446548c6714d623b4044836915d238ea593c82f164e475244bcc5d112d19860b38bc08cbb1974330807e966319ac333807e8fdf20344ca87ee90d320bc4344b2da9162cae72b8d588a37146c044c02318ba050c0448b25842e048251ec891186628f45924b27a3223e42592cc3300fe0c9440641ff867a07fa140c21b0501043e2e385c10222043c64a4b179866203a148c2910a092c363b3875f19f92ba62d38647269e1d7c5ba4adb8bd6471a564c6512411)))) (q (q (q (ReplayFast.packedGroup 6 0x342064c02304ce2e8406884691712181452b8a97169a3dfc0a18705167233ac19d89ef15e203945d3876912822df441989fd0bae3a0c69d8b5f0b864d5c71390cd0206491424380c90c8a16d484a84ac93df008c6d580d084cf008c068860513de317467585ef00462c8c1298ba702863adc5a68af101a60e5413349ef804627ae34c80d0937312440d185a0931337bc76144699372008c23486cf131203446b18f7f08921e6c96389d5844e42da4dcc6cd08d3008c23489890fc603424c4c02317491a9625c89e888d3008c2348ba50b2b48f4068446980461a944c4859508d22e922cac02316460ccc3528af10b2a18145a680d3137203945d249b980462e9c5d2814304cd26260118ba51283279c06848ad9baa01fa352c02321d22e922cac0230b2a2c8c1ca8ba521d22bc22cac39100461654352822911591a96994837d23d21bf22cac39100462e94068882718fa1a942ca810518ba1b34665848d089122b60688ba48f674f1c832860089871b6c27b93950985045677a8c6d037e045238cccb5221119de03c83af0bf5199637d8e4b0f3d174e36785af802e1bf21a0c6bf0682278a29bc1950322314c27b80c289f7185c72044f981be1682273c01f0dba13e2263c21d044e01b40af953286971dcc4ea956a813f463c04f4303880e220c6e9812d9ae6219a04fc16919a60e8463f809f105617bc1818f7f07ca1f5408d8fe10b5e034471789931a763204505812d28ee300c6204303874231fc04f87ab17d9027e068809f02d2334c18190e90f560d2c0a18121098e4d842739268898f03449c4809f098e282c5048a0d141e34ec75f89ab09ce294c5498b09173e2d2c5cc8b5d27d22dec5778edd2306153483f44e7996a4e241d09691106648dcb0c44c790a203421a5c0d102d24e2404f8fe106d23a045b643039efe3f849c483691b7a2db20b4c0d102d20d2c8748303074231fc27384c7231e3f841b4811b16da53245058a091a7632d49e68c151fb1131e18183a118fe139c08d91f302d20d2c068809f0d9a447c41583691fc227ac42884a5098e282c5048a2d1a7632d42d8883316b9139e18183a123e631fc0b4834b21d2034404f8f7f02861b3488f882b024227ac25284c7145a3b542738b9f16962bbc5ae8b7b02062932273c4fb09ce3d6457b8add2d1248aa273cafd15c60cec20c84e7072e59aa27dd459083254aa181c4fb02d20d2c874804d01a214dc1818b6d223e0da404f8fe10cca214229bc16916da05a429b888f06d20d2c87480d10ba631fc1c88b3d1626027c332885110a62b840d6841f06662da45b080d3123e0fac1f48a1f14ee2d9c7ed90b28ccb282465a8b67182a2da22e9cfe12992282c5048e83196a2d9c9f18c15085e2d1c6db8b588a6f0d2c6548b1316d2046c1998d4f15f646cc5b344fb8286449c090434b8696032e36783a123e613ec06586fd0df608ac24e84931be24bb429b806c89f70e848f987ab105627ac25984c70cca28da1a5c6cf224e04849aa834a86071b344f7419b941e26ac5058d3b1d0626dc66691b7033641648dd900e82d30c0c5d7816919a603444418f3f107e0fdc8538bc519521e5c65e8413084a109c302818f013e046c7f0885900fe0bf45058a0f075a3a0c72a8e4f135613ec34585550ba62c3c59d88a915b9174e02693350902479433b94fc89f7359459f430399a604845d7821682d3334c0b48bac81a3174c06884490606220c5e2430381a2174c22486cf06061bf410186fb0926127488f84cb16162e9c31c8719164627ec27d8af107323444090814309f113ee26584fb16dd1c6606885d308921b3c18186fb09262baa181c0d10ba60c0c22445d38ba6317459145d384a62e9c88f8b0b2452503c97485e307262bc45af8b4d0c720ccc0698e3b1c223f841f18b8c81a31c642f19229089203449718ba681a3034459187190bc648a45d085d317262c2c5c4820f0ed2336c5fd89ff1d424d72396c34910411c6688f80d10e31174e88f85d3195212e42eb888d21d239322e9c0d1223e174c83e87198f664e922e9cb0b17120344591820f223e2df457883990ba6094c2478ba7169a170c70287b31d6d174e578871908922e8458580d116460e645c48ba7150a04843d98a1718ce10fc2258f4908921b540efc9e9104212cc1a440d19712447c5858ad314ae2a5c3968dff15e21eac2e98b5f19a60e8462e8ba7142e2e842248769169a18e436a883313fa27fc7418ebf1c4e4d5c06280d10192540c0ef88ad108e1c743d290f08ba737fc62e85d28f57422471c472d888e0f42207c0eb081d1c660728b6e84cf099c09046658f0645bc97685378cca5012133c3e3123d06e613389be803706e400d44f98e9a1d442a584f8800b00147bf44fb8bde050c6ff8ceb0a6d1126628911f027b13ec585813d0996297209ec4fb16160c1c591813d13fa3a0c31c8dab194a112227dc30716462e6c5d0813d13fa393c7418e3d1d6a2e242658639174243a4224939b0a8a2e4a265d0e908d10c1e09e8a01135627fc4e68ebf13fa22ac71e8b9b1742067c1838b0b09962e243ab8cfb18a22e9c6d98fb30742463c5be94850fea0994131855709f615fc54e44fb96fa2e9c5698a97169a18e4172882b0bde06ac57844cb9bfe132c2f186a708d1132e1838b0b027a27f47278b9b1742132c9cd8b928997) (ReplayFast.packedGroup 6 0xf0405680290dca251c65a83e31d4220dc1648511034a1064aa181e302aa095c10787770e5602b40148cb51d420f8c41b851105921b946df80e1066a0d3c4aa8217208e2eda0aaccb51d420f8c41b8511015a00a4372833503ca05544aa41a580c207b45ce894719ea0f8c4178335069e0ecc0b7860f02ee047c5bc83bf072222440ed841305ad05560568cb51d420b241f188370a221b9401488c3124222fc48388a511ea251c19a82151176518c059815500ee069433143c183da01845ce8cb500c20f0475083e3106e1444056802901c21b9419a8aed16f23dd421781e512aa02b40148cb51d420f8c41b851105921b9445288f500c2251c1a783b31e3a02cc0aa80af1166209a217c34f04ae085a1e0c06115da0f0403083e3015a083c5c28cf5066a41b45a4839906ba031432243c180c22bb41ca8cb507c60cd40308cf515da0d740698b49078220e430280c525350f0658382bf8eaa21a20bfc1db1d2e159c4ca8813136a47a462340ad99ea0cd41f18361004e07b43728947196a3a8441b851102fe16bc37080ad057e22943bb88f512aa1cac21742bf866a32d40708061128e439c20c8ba4815b33d419a83e306c232d441b817f1d4220f437289470b0602b434182bf21ce0f040d2815511e6236c52b4683815a160c0bf8511004e229446e8a568b5f33d419a83e306c232d441b817f004e20f42d78583015a295c65a83e3106e3a8428880e10dca251c19a88d911ba23bc452894f057e439c5c483c1083a05522d7ccf5066a0f8c1b08cb5106e05fc7508511004e018437289550b5e031c5478b85230a56aa2d7c335196a3a84044872519ea0f8c1b08061170a32d41f1883702fe3a8428880270dca251c19a894f0d06229446188f511ba24845f587df28c507b61d9834f105e32d403087f11d421d543b483e3106e07b42bf851108de3d8c372894719ea0cd45279315170a1b3c37e8203107a0d840bf88a5118623744908a1a83db32d43728061149e03843f88b49082a24644779109174a0f8c41b8ea1128e33d419a899d0b5e0d842c180cd0fbe25540f683be8b5f00a465a8ea10ed20f8c41b851108de3d8c3728947066a229446181e511ea24244908955042a16bc05981e328d11f7e65a910907c620dc7508947066a160c066895502aa069443041ed883610740f687de90c3550c693894103d9198e88a95428b5f0f8c19a83bf284e0bbc88a442b951e293c5dc413d90c62184215866281c3008c5b5806180c2038465a8ea1027a12f49738e1883cb0b2498481e480c304f40308b6e897b287c09ec06119ea0f8c01180d1027a33ac5a68023154217bc578413d804603840308b89196a27aca1c8ba081c3018467a882f147627e401180d10b5e3dfc2ef80e10d3204f2070c0231efe179c57883e301c21b3c37e8203097916be4fc802300c228ec7f180d119ea32d4417834f07661b3451f85e715e20e54625923d040616bc9db4a3f81a2279c31c49f9996a3a8c0308a3b16de2c9c4178eb106d11f0e4fc87c2947733d41f1833500c233ac0688bd307220d740628b27004632d441788370c0a167c1b4442f877a0f040d2906880c333d465a83e3066a018421785df14760d7406291350b3d28ee217888f00c2177c6a64999869e2ccc868442f885e018434c8002904f0e54b468faa885f1b944a38cf5196a0f8c75088370a22209ca1c894f11762ddc2178a4b0c1e230c452892111ea3c7420c83952a86312c89c8998904f32d41f188371d4214443aa80610afe1b9467a8335104e28ec5b88b771ec611bc5ba86cf2689209e4138061099632d41f1884d106e183c372894716fe28fc5c196a71ec611bc87e88ef12320f8c1d994471e3a106450580af2a8639549338243048a0a62413c061069e209c52e8419000641f427e8dd116562d4a52ec3e3196a3a843aa8cf50d9a1bf4101883d14ba0e542174a5d80c20f8c67a86cd196a3a843aa86fd040620f419a8361004e20dc30785110afe1b944a38f6308de43f4452891911ba286e1ca8bea904f32d4750875519ea0f8c5b886cd0dfa41f41018ae3097b0e5441e406199ea32d41f18335069e287c7bf911f104e12f40308b710d9a3a843aa86fd04060d848748c0a897b447c65a94391436223465a911f2872286c3708a1f1efe0f8c41784bd0daa2afa50dc82f29223a8a25eca1f1efe32d4370911f07c620bc1d98ea1157e1d543e284bc904f447c50f8f7f109a32d41f1882f07662cfc7508755104e1b84a1c8abf168e1b543e2888d097b12f43a64827996a0f8c41b86051d421d547ba860d145e3dfc3728cf5066a0d3c1d98b410d9a1bf4101883d06c20e44413888d168e4f0c2378a1b27b6229410e88dd014a295e1ca80d8943f33d465a8b3d143e17b4516cc0d15c1287e41783691d4527be36a8c00933344544a0c07702a91b963728aab1596025404b8999111a250474988e9155e2a6c4c381031bde522a4ccc999018a2b1c3728aab159633d465a83e31d4220dc7b187550ed218145618abb0d9e27bc62582030df927be1ca8a9b0bce167a4ccc6e515562b2c67a83e3066a0d741c8839513322a6a4a0d40f072a2a6a372ccb51d4633d43048ab7159630342f68a9a83cb1b940f24645893e17742d044ad804629da234c8892021099e192889103b63a5c22e91e92619032601180c9099a)) (q (ReplayFast.packedGroup 6 0x2b2c00c9281153d025667e8381158d01864c3884d00322a7c565855f155e01845518c7d18ba2b1c04a8ab70462026404d89a318f238d456184190daa3d4c55340959596006454f806109a22a8a030c55f155e261c4268019153e2b2c04a8097075601848428a2b10562a6c1188103072a18bc4d340618abe2abc2d28acf130e2b2c5558ab302862a9c03083e3083228245f78d59153617b455b455f9596175c565801919d62a7a04dc097013602647c58d0484d3224422d881303aa09a2146c4b9179d09b62e58d8884d3159c03f42358c52288a094c2210b46128424c91650d3903fe19680fe822708a41ba881f1ace38e2041c04b0752076c61a920b037e06f42af8327010503fe1d48ff481cb057403640998c8e261a00ccacb00320394567401980de01c40288073009e014c00c8d6d04ae03fc56380991546044c59385e915a6027c1c086a71575044e563806f00e20144039804f00a635b455989871efe0e042658aba813303fc563806f00e20144039804f00a600646b680990136044c4ed87fd0f5e261a089c915025103fe07f8113154504a6037807100a201cc0278053003235b404c8095072609b2089c06f00e20144039804f00a600646b68095012e503c9748a9b07262abc0818241131103fe00c83a1012e026c8c7940f25d203fc8648ab715362abc2f18ad30c8e3dfc08d897e80332b2c11a8129103e0144039805300e2013c037801917c243a454d8113158e067c13480a3155d09a604c826910ee220c4478ad3159e2adc3ac88ea84d3026404a8097013609a43fc89db020618ba089c2350b862a8c1298acf051a2adc44690e9153604a41988ca9091e2abc0898aab0ae6080c70245c382520d0c553805100e6014c038804f00de00645f085c30c722b3c438888715a62b1c3d48419203a3a3487646398b8604a41a18aa700a201cc0298071009e01bc00c8be10132026c5658c5d158e067c3ac87fb13ae31e45df887715a5170e6558aca8a1312442cd42698eaa1d5c3ac8abb17862b3a11ac23515960e446a2412995960064028805300de01c4039804f186e33f4094820304d20144039805300e2013c0378be10132026c44f8913122a33c44ed8db3159e094c563819f0eae1fe2134c3911a8a08d61cb8a9a82532b2c0948acf003211f45594129803208d4551805100e6014c038804f00de2f8404a809704d20e4c2e18ab7022604a444690451d262a6c55580d30c1204ac97d883282530064028807300a601c4027806f17c2026404d8ac7033e1fec4ed8e3d1d6a30dc55d411380322a8c028807300a601c4027806f17c209a42e18ab7155e1424555839320fa2a6c089805100a601bc0388073009e33f45f08095012e040c09488ed11cd044e55185c3156e0064028807300a601c4027806f17c209a428481131555170e028807300a601c4027806f00322f8413483930132026c1468ac7033e1fec4ed8e3d1d063ad455d8d830bda28ac659848115362aac6638aae8a13182487c95be851b025404b85ed14422a6c55580d30256239c3728aa702862aca134c07300e201bc029804f0eaa418c586423595961d245658019046a09a462e8ac684d31fc40cf90ec846b08d454d80c5012a025c4ed88ab072e04aa11acdff1595032e36680be8033095c2d28acf00322b2c04c809b0742432462e918f10562b1c11889a91d7e1ffc3b480cb157508c655b8ad328b6191c2eb8aae80331694567809900e601c40378053009e026c0288231158e006467e87690ffe2a8c00c89db122a0e4c886401980321b5437e8017156508c611886d504ae2ad474481f884631f1455185a5159e1b54039807100de014c02780510b5e33f41348235051a08c411b8ab4851b244c3728aa707ea2f92134c05100a601bc0388073009e16bc67e85a5159e256455a8c2d08f208dc1a48231154e0554489423580a2014c037807100e6013c2d78cfd0f8a2a8c2d28acf0daa2ad411b823112261b9455383d90e9a3dec0b08ab28463083c04c809504d1006655186d504ae01cc038806f00a6013c02889fb051a33f411882350a1207d40f882dd0032300456340198b4a2b3c36a809901361da4565871d1f4e1e943ed87f9003227640308a55154d16be3bc89ee851b095c4fd8aa3051a16bc28a8ac68b5f2a8c12b89fb051a169456786d50132026c5659039146e40dc0fa87550e3a3e9c3d287db00321fec4ec8cb500c220d455383dd14a90a3637c89ef0daa095c559802309862f54396828d154d169656580e581ca2aca2cac4910b41160e88783148987024c5d2436d8d9e0db2246c5cb0b3d112671c844c885f42e411d8d090a7612aa1e8c6d523250f062d2868c860f075435487c910210b5e15283d885930e7446842338d9e005c68a41e5a58e19da068c06d2532338a049c0d113ce034467585e301a2457431c8ba70bde2bc42eb85c3169a2df40f28b8901262c8c58e8e8313fa165449f8ba08127165406883ab22ba18e45d385c316be2d345d084490ed220cc4fe8e3d1d0634ec2c4858b0902031411983d1091a0b4486680931fc2130c9eb42338daa4ca48108b9283cb03448ae8ba703ca2c8c62e83070d9e1f8a0f6cbff09ee0d220f2c82f0bc6175c2f78b4d0c722d7c57888af046506962ee91c682ab03840148061174902b62f085d5269100a603081ed151e) (ReplayFast.packedGroup 6 0x28044d58b790fda1a32098c4270cc2059c03c85fd0c3e53b4a9982cd13ae02343018e6707e611ec00f808b2102207c0e18455026204e42e584ae826304dc09885a080f3275c213866108f6007c0b381b502d601e43d984eb0b46166c15892d529da019c16681a3027e11520b5c02308f6007c4eb81b5084e059c0459081103e19844de84fb0c0a188496386230c3e17cc15b83f329da0b4c1668c3908aa0b6c0b58e651da626e216dc593104611fc449939509920b6c407416b836a115401181bf011605ac1d6871f08e616840d183a923410eb6446827082d70e440b583ad137105ae01188930fe226e41618ba5170a2e3c58f816b160d275e213847b02ce13dc03c9293258e0a94a764537811220ca23dc16708f60d24a998427229d11ee23d8349038206fca87853700f111ee1a48167011a31940e083db1c5a11ea100c201172d22ee5d188bb170914de0b383d5229e13bca5b853700d90ac600f808b258e0ac403c917509d64b524dec16701164d544de92c72a6601e40e089d70b4627ac27584f700da0ac40c8917493d74d545aa847a93af12645aa9336937b059c4de849906922d549e9914e937b059c4de914f103e392a4dec1c1011a392c9a686d118c926d607986009353191442a499f8b4a278a4cdc7670eca198a3f6c7ed2855265e4878748932359e45834989844645124c3c2a300d92606265816892ff0e844f38ded013d25663f1866288571b94331438d96020e0457f409782060e5c1c64005800a025a00cc01908551dde00c8776833700140cd40fd800a006407e4437803210da008c005003200420b5c00502d52506002801914d5121600c80050909010e0028042925b006470d417d803205f217dc00505f5245600c8005185102ae00280190155211e0028019108d23e600c88f887bf006400283de9213006484f4353800a00641a948ed800a006484544158032105234dc0190d35024600c809091d300146f348e5800a403246ec01917b9232e00c90ac80cb006403244678032119a18bc005062d194e00c80050ca5231e00c80051b59230e00291849183001400c8a28829f0064002814e8fcb00643f242e58032001417248bf80324b4245ec019259d22ce0028019137922960028ab88fbb00143ee48a380323b22211c0050032108a450c005212d227e0029046913b001484a4899800a41fa44ac0050032438a30ac0190c29222e0028019217522060028e0e90c300147ed4811800a267a3fdc00511450036002800c8ff3001444c47f3800a22723f1c00517ad1f7e002801917691d26002801911951b9600c8005118d1aa6002801911411a9e0028019118101f6002801900f91a7600c88a48d330064461405980320162341c019117d19de00c8bde8cc700646df4645800a403a31cc005112918be00c8005117918a61f88a548beb17ac8f545c3837637f22d2c33b166916565d28b35171e2e1435c86848b0f2e745c78b85160e2e943d7824108324a5a096c023080e21c409641838daa060a283c6d70db249ba256d1f9016d0f161ce81128077076c2ec803b238d0bf60e8811102910b2e71c82ca85f3161c2e341f783ee0374368822e821f101c17e810f13010b2e06e837684630be46094159880e4cf467290d48137179404d40af877a0f0c0ba80ae8137026c8b540759c72179403a410f88be0b6417e409b9c7201d60758594807715bc93a82670cb900e60ed8ada800b00145474037a0e21aca01ac4b90bb2043a002c03714f600d46998005013629ca01bca2b000a00d469985f514dd00d601a803711ca00e44f3918f145617b45318a6714de297c1c990aa807312b453d8a970072299c1d08cab142e05645374039800a29cc53d8a970c8e00ec01c8a6f1d9e266c77580750b4a0f1203ac01914de26140028a730ae64e1c54b8647134627dc03a8a1300762a4c3048a251eb22c7478c88370d1a141c1654159800a29cc323803b1d9e34ec50589a3111a220c5458a930c123d6470187f31e3100e60028a7314f62a5c3238039007641f47ad8a5e813700dc01d85b70c8e08c2002cca902b21fc400289d1150500160028a73151e026c65445a587222f422afc3f1068634fca60867089f30e7408984d184524bb43c68f80850f172c6a9409b951e026c0acc88d1515026e2568a9702b229fc1c0809a846312b454b41598e0a22344478a7709963dfa04dc883152500160028a76805b42dc1138f10800b2a3c0118a970e0a3dfc04d85df0c2e00b4545800515260e048588a7e800b3dfc2ef8881000900b62f68f7f11160e4443780c5007200d401b803b14be00b4093881b1322239204dc7051efe008c54b8039007629ec323809b132e266c69d89c31dd6282c6738a871d2a2a2c4748a5f1a0a104c0118a97007200dc01d8f5b24ce299c5f481208137008c54b8a7b0c8e00dc01d85b681331b4c36884f8812f0cf49cb40959c8e2c52039c2ad054a058c0ac84ed00d901c63f88d8100df2da41298b6a80c3074493282c280a7113c143828904964b12028c92d1d221d32027c6111fcd009600c80252186012200cc051009e014c037807100e62b2c0308d6d0b4a2b3c55989871efe00642ef90d7012e025200ccacb00c22acc7bf89870abe2abc037807100a201cc02780531ada006454f8ab70132516c4d18c791c061ebc34c8ac6812f))) (q (q (ReplayFast.packedGroup 6 0x12ec796414787660b1c23482e50752012c0748bc706b606dc18186db01be58240a3435ba67a428c64843038c6606dcafa83030066051c24896088607037c25891b485cb4d04234821681d303a40d542c78c4226bca55933d09de3242151cef5097219ac64a4251880e073c424424f893e026468a41b78c663c4431082a309cd06d62b584de83570ea436f414984aa57c43e5874c825b12dc2b284dc821f06bc0db814881c3150425540818a8602041d781b5029101be0ef81ab16da21ac070824f00de043c589812d2682400c4c18793167a18145a786431c762a44570412d849e2bec0378b6303be03840d58b6d021e2c4c1078b2704a204844358b6916ce0b1c75a89b11376310c4e38bcd192e30bc096859315c20e6441e83b5273622a45b28b4f23a219c428e412d83be06ac5b6886b01c22c9c037812d07ba098e4218f1b10cd04b60378b6301c22da412781df03562db40878b1315f62d9c75a89bb192e2c9c1288121066a083c1c9835a821f2c9c3f48443021e04b20d5c0e116d2077c593806f16c620bc3b481ab13061e4c5a7864305ca2cf41b4826316265a7c41989fd0bde0f1c570426383be2c9c41782e506d22cf40d58983169e098c09088af227a2b82131c1ab03be03845b4824f15f601bc5b183b304c50b960d581df10ee03845b4824f15f601bc5b1901715c25ac45898399150a0484131cea70fae108c5b241ab86062c4c070819f16ce2da40378b630ed2077c593882f16c2093c57d969f086a2cf41b48faf05ca27f44ff8a011c7a22ac75f89ab0bde36cca428ae104c609940d5443583be0c0c5898eb12d3d0d561d08877164e328c69f855f0b863a9a181c0e1033e2d9c5b4806f16c61da40ef8b27105e2d841278afb069e3ad44d88bfb10ee271c4ff8c2f15323d8c7d78537051610a41ee85e3202e1814afc83d681c33174589825316da077c439940f15c20c0c5a7835516ce31543e3812110c60384209925086ab3174589824f15f6503c570839900de2d8c107825316da077c35d955d136226ec6218c97189604843a28ea71bea2d92181cf0703bd0aa63db82a883bf077c88f8b6083bf077c5b48303091e2cf20efc093049e1fc42238435088e2c4c049806f16c60d545b6838116ca093c3f88303167a2bec6338a1713a210fc2258b4f03be2d9c68c955c83bf1b547a481de888f0c0c2238b3c885b1ed43ef435586062cf4340888304a204841aa8eb119ed0d56340824f042d0c0e1aa83030859043e12988830742101c08791e1031e219a181c2530afe1a040378302885b024c1aa824f04a61a0421a8251910609421aac09300de2d8c2bf8681049e2bec5b6836906aa2d3c08d8fe10bd22da4216876916263d6449a8e811c7614ec02187b08bd30d545a786811fc215fc1b48c5d162638eca078ae0885b15fc127809e86ab024c5b6806f16c64ba45b4838113a22d92127d15d06aa093c4f38368849f093c59e835587563ac4415424f849e36ac570424f849e2c4c1aa8b6d110638aa1e3cd3b22490d561278b13074a28c41278b1318fa175c5a785e916c201bc5b18fe118ba2da43b483c710650ba694a8852849f093c8ae8b6c849f093c6db8ca5169d093e74189fd247a01bc5b1893f16d101be370806f10ee220c446888f01262db45b48b6105d22cf41b4824f06aa0eac70a8b1321d231fc5708b4f1fc236dc0cd885119022694643435580de0ba4446887702d1093e12783a118fe01bc441888f05d20da45b68877012622347f0809f078a08a41ee92ed1d0a309c0cf424f824201bc441888f05d22d845b6887701262c4c50f8a09049e35645a7424f962604841aa806f10ee093a1aac06f11062db444782e906d23a8c4fe892f167a1b2c51642e980de223c44684ca855f37343e18c8280df0abc65d8afb18ce351c6548b3d02362b845a790c916262664199835500de2f145b38cdf2366190c5b28d0310ca364421682e886ab0ccc59e8b2716da0da40078e3b07c6190c69f8120855f0d545b4806f18ba2c4c88e82ae86ab32ec3f88c6702d10abe6338d4719522cf41b48ae1169e3f8471d425196d601bc105887f1e7e429c58980930a4a0d54209825116ce40745058e5516d62a4457088a919522d3a128d0a71e7e14941aa8425084e01fc209875504162c4c1fb8d9325c63de45b182af03122bec69c8d4104a22d9436a87d90e3902d605a83488e1b0d0c8dc467baa9212842264661872e2fda31ac3972916395c82e45f399224d422f3cd011dea31b43e78a788b27220c80b454192ca1d2226dc49f09b6137c2a08de1250515c6307868c874f179c1d3840e8a6725a433144439106405c2214453a2ea19ea080c45304a62ebc2b88101009914763e98c3c805b18d4016405580aa09b4016ccbd005913ee035885c8887110c48b82d91e211326042859e895f1f643a9447f907651cc5e3447b880e467a1fdcdd92b910406080857084fb127c292851d04fa42da1d6c0ed105a599403642db845242da166c0e9032d0ac60df8d9e84031b043d7954510a2282c5048e4f11921c342998fb6836303cc3d941818f4a423c0b5c19f040104fe36886d301b904e610d82c8826f0fec5c541318302185207bc81f09661c6a03cc47b003e26f427d8167084e19844eb80790bfa03dc3028621026207140e881b1027217242f18ba30a6e) (ReplayFast.packedGroup 6 0x15fc04980a306d2027c1e384ae86d3028c2bf8c5d042e0f1c09040a3870a15fc04983691b5601bc7bf814309a61b5409080a3002e48f430484350ae60e947de8ae50676110e3718a08886b2d645a98fab0ed25a5a1d2cfab18c244921c2d23d1b560da4049857f0c1207e41d585d7002e10d47bf811b070a110c72283a51c2a51da221c6090d6e1b3c6de94c9249e49f21c2c57f1efe1b84049860916d20e143678dbd29921d640cd8b56886b15fc41786cd0226533c1c283a48227044c75c849d25d90e9656c8b111dca264c89243858dc218241c280d301aa2b7c0cd8ee51c063dbc17b89a50f6a220434643858c120e1456f85730086389a1c2c3330c1238ec1ca85bd1466247c4d38a0b02f60fa417b82fa86d315fc1c28435074a2c540a381691b562b8c6058333072a07e41b485451b16005c38b82d11a6644921d2c147086a0e142bf809f04520e9408992ed1f060da221ac57f05ca01bc1c289d1070a008c049857f02862ddc5b8876916a2005cac18a0b141234ec65a9125249237fc5714385a5d201bc2bf8717002e2d440a18c5d02422c5425e8993281e306a1b4c57f05c90b464c2892b2065077e5d7805e81c71fcc48e405f828e038c0ef82d118ba2c845a5805f170e503c4468aef1952034c5ae93e923224d841b48b0928260e641c2833510110f1e0a1806e870b0d7c4958d3313c616c490a939e812337040484369a47a038e0ef80e313a22992071c0e303be01bc0a1814713ce027c9d740e383be01bc0a18f7f028e2d749f48b7b26c243a457780e302060da20b1c16307a908f63db823d1bb50b460a382d103bf123c0ef43018a621b94abc41df860213f418081df20fa013488f89ec8603447c18084cd16110da602f8147174e0484a0c8d590bb6282c5b684a51caa134c93386d5241d0c060a3936116f62d740ef907d15de2e9c18087a502d61b54037839702060d1459b80790e5a13dc5468bbb0ea50d1659590dc860341f45778103072e2e7c02f8b8704ae2dec0a38ba703be15fc52983011416283471e8e551a763afca4585b70b66410c59b8a75102e15ec2bc82390fc611144ab941309161bba180c14710a22e9a0efc1470602077a181c55b00b225e2180c5e319d6051c02f85e3170e2e446078b0906022c840dcc6b9037237ca180cb09028e2e9c02f8b8717221ae4607907d15de0c047d18397048237cc4e28eeb1e162cdc1a18f9f010a540a180ca2b028e178c83e8d510c8615749b042e791021a42172c14705a33dfc0ef42cf893e0264941405f828e017c2eb81f880bf017c8c8805f18ba2c8416793e916962d740a3936105a2503c57780e30e8e38ea168d23d00bf051c1678b5d174e05a46d58aef0206447c5bd805f132634ec6408a0b1a0a506470a814306d258aa167cb05028e07e42f18a6483f3447c9148ceb130107b64df89d91a163d4431687f921bd060618081f8812b1b4423a86fa80530d147304017905e00540c082d1002e051c7f08029012a05a408292730d9a050c523920d1d724d9c71c84970c825232014c181028e3f840a18121002a0b440498a7d059e00a4504905c802f0b4400b81ec85a306040f6884d1fc2050c62e9381024106060c08c5d028e024c2658016858f0d0c1f88f53105a501200bc015002d060603784cd0046024c04a8015059e190c1638217024206049a381b7269e110c44690172aba2fec4ff85370c0a4f1c85241b7a68e1b346e14181858e0254011821702420e4c199801501260b3c321935f0f7209046ed841303024d3c9aa81b710420d2424c9038836f207c1c241818d82546c8aa401788864d3a00ac6430f263f840498015088e005c2e986cf036e0b9c81a8821024213bc71c84c7042d005632187931fc2050c09084530c861e4c7f081430242041436a8093078e02540148a0905ca005437e816905a20dc40c08bbe85cb190c3c980931fc2050c09083c7012a00a45048a7d020a1b54417934f287227dc4a28bbf06061e94172871c8607190c3c98fe10126050c09083e306050f1e32187931fc220bc1e38e391a5e10d21e3c1050daa050c1e38c9b1c62005c8a186fa888f4d3c2238121109a3f84417864308fe1b54410848f14fa1da425d8e3909ee38c4302861f08323cdc53844bba69e111c26684af95d2048223fc121109a4d7c1c0935b08a731749c04447909a3f8432181432b0a0a94223935f0702123c9ad44478daa1cb427b84af14325402221ca7d07024d7c3b4884d1fc2190c16784d3058e110c0908143088a025475a89b117f6271c4ff8bf52a3e20ca222c3a1131a3d4a221c84d1fc20b3c0cf86432b6510d64178643086a008c269809e886b041462e81430daa2bac1e3c5f91c610eee48d87de876b033406a8958870b1b440799596858f2bf41638af886b71fec3754303909a3f84321918a85cb35ec90f863f03010b3e5ba8b57058f191c0f6c147012506de1dd8d2e828f008c0374145873e4b32097c5871669037e20390110686037c0978e691e220a9461f8e9b087e0b3c6b7412f868640443c08bc70f0e3f54076844d087e0e146c28f4281bf188499e816103da4582019d0110b9e11fc9a08469028e39a41fb8f110c6618840db82a500660d2406f960907a6111421f81448067173c24884b10db60b9401995f508a604bc26b41478b9e051c1638b2885cb)) (q (ReplayFast.packedGroup 6 0x2c6c58c8b0f0bbe33ac57982411d8a190c7f5806e81e703cc129805f013e31742478b0e81e70054079818503460e84415805f013e06140b681af0bc60f920d7c2c7078d062e0f9866c827704ec0c541a380be027c0b68c7509962c3a0c2c01b02da005443b84291c1901e61dd829680471254261401ba5d2175c0c2802302da005403c882f08fa082c9e783f71106429c41f8f3f03be098c7888f151e360b4c0d189b90036385a03cc185004605b41d9805f013e01e45a383e516862bdc5a0835508462c3a03cc06f21d201e400a81a30aba1dac3338b3107e60a741b783d283470d246cf8f44830b008c00a84d300dd008e01183c68203027c31b40238046007c368849902020e9c84290388203173401184990b4236343688f530345008e9aa80228187188c0374023804602dc1434023830a0d242e68c3d018602146ab8c67142e127c0808697035e008c0fc41afa16213ec31e827d0e1e12ea0c2d35501720a1a0b6c18502da05740db83c6830b061424783c6830b005407989d1030a05b40ae83c7002a017c00b85e300de008c3b5809321d24d1c03580670146013482489b90c0a06c20c2c06f078e288459380150c2e5a649a393c70362195c36b8473213506064908c3a82db0f1c1a183f107422c0a0aec4cd078d054600a80f388fa01ba064cca9111a274200ac015078d02d60c0931f07ad005650a80150e0e0be200ac015142a057200ac2f91f3e0f241e780b501e61e940a88755030a3b442928bc700da0b64064801510de223c0d7816c8193054417c8f9f079e06147688bc70a4a1d5405a80f30f4a166400a969900dd005602f8605002a18f474080c8830b3e7c1a182f90922168c2cd8185165d1256011806e8797458403742f981e6054438e8f9f06860be439f83d723d20f2c24a94ec8797168c2cd8191165d0be650a815101e61c740aec06f07962f5205ac0f302a2285405a82f902ba1c7217cc5cd0922363205ac0b5142a03cc0a882f900da1bbc38b84ed0e3b0d24735872c89db285405a82f900da1bbc38b84ed252601ba38bc0b91f3e1b6c27694cc85f305442e680b507e60a941e983d7103e0d24a018bd508f20be205ac0f30e761cf4410872d092212c405a40f382a2347407983cb00dd1c3e2928bb287970aac15280792b0a4b1c03f854922f226d41e78f9e81e7054468e806f01e6207c7e3834881e73e7c07983da82a305441e58a151f3e1c1e079806e82a3054403746ef8b9a2aa20a8c36f0e0e13d430f92c70c064b54152815107b2207cb1c46eb953a1bc200dc01b07a5036606c83608cd301bc32183f7109219a42fe44fd82422cd2094c82d02510ca678884fc85c30ca417046dfa086198a094c5a30252128437c957c8b7b1de42de46cb8dba2a9235dc82d0dee52ca339c00d11a919c63688e768c5b0e9427145f986721fca2f7c1551fd917a63d291028bb73ffc05745d38e1e1c4c36184aa8a831504ab345c38a8e58222dec6cf1a29164e0f082148b0f3d4444f455f8ab243aa2a8c4930e0108be1f8834306f60ddc1ce822e8a7723045df41af835e116a29ac87118e11426062949a89fb142427e44e98a1213220e0c8c90e7101be0378b6a82a30c2c0e0855100fd03961968d1280e70aac152807300fe13a40a880e48a671ccc39a86c70a0614d429984e286df10941b744f38ede10aa25bc32d073a115a21dc15d07a907363b98676818303040e6413d90fa305cb24813d0fc201fa20bc39d02250d3665f84c88507076c2f0823525da026a13cd1130dca1052119c6ed06ae20d209fc229027e2f6a0f2c107114500be0178748831f490419e83868283490412341358752036c0a0410d84960874289843b050502763668d15093e1d543d6932d2506178c2f2853b1d72147404e878122de063c6ab90b5021a104c0f287d713c219cc38d410d831e1b3468a853b013a45bc2af87790f02127c94185e3265a360c08688930269063e3668d15013a1de424f93950e7a12da09ac51d1aae42d40c78278821b1b3468a809d0ef208cc29d851d17da1f5c27991ab263612dc4f58fc4813b1b3494185e3093e14ec20b8d15026a4aec85a851d013a355c1a68e59136a2daa04ec49f0a7604d46c184b3021a09d404e44b78a76127c6c184b3021a09d4390434d8a76127c75c851d0d9a345420b8135257642d41a68c3684f3116413c845a83cb18143118fe1174620cc4fe89f71caa31e442a8c10826b1b3494185e3093e321499687ad082e161c25b813503ca2daa2c3c53b093e360c3668d15204a02744018f888abf06448f490b48a7714ec2a2c7ab186d0436996849f0d9a345408693950a7e270229dc6cd093e360c81c81f5186d14763698d248a27087492c44fd8b36167c24d8d5700d9139e19687c50a26113407b844883670cb422b8c9d240206cc619426b9c7209aa157c6d5055d07e62f181f8898f08c41eb417b934e27f4505817b0d1620cc41b88110a1622fa127c5e5049d12f63cd8482827f04fc99444bb845a42da257c32b187111fe199913a86d7168c062836a88eb127c2ee856f08a6137c113804c88a7177494c90b0888f502412990bc888b0cb4ad144358c1a234a1d2c7f312d90e1636c86d701ba19e207ac0f52c110da611b8f0a813f447c04f4147841e350a04fc147013d006e00d83d88147067c73f8536813f) (ReplayFast.packedGroup 6 0x8ac1cf83f106620ddc70a81f70eaa262416591f5092e1bea04fc333028502562fb81130eaa0b1c1998143013e02541108163056a02ae2d080c300da08aca6982a1279619c40424095813e17dc08982c70666050c1f8833f067a048419881af033e068c3aa8d2102c60ad424a84c3012a02ac307899b0fc611840e483d500de16942a4836e8393058438386d304463f3c15094d2812b190c2d283bb02c2025467986d30e0d02ae0cf87650bee0ccc19d8331022606bc0d18c37023600547a58e85141e22fc4d581c90ae1027e1998143058e027c2fb81131c2a06c41f88151035e0ccc0a187551a42058c304819f0eca1d9c2fb833f067a0cec09083310226068c24a84c3186e046c00a82410c3602ac321864d0c9629142d2841f08c500a6ae18028813f05442fb8113058e0ccc0a18e1503620fc419887550b12058c6278a1d098630dc0b686050666050c40d819f023609049cd809f137e282c640953b0aba16642c584130a1201b22c4c60502a217dc1998143067e0cf419d81210662044c0d7819f03461d9c3b28495098630dc08d80150482186c326864b01562914209841f19ba118e00c96cb08c200a438340ab9036282c5048e831c9e32d42c5858919ce20dc23180aa8c371d947a58e85141e22fc4d591828c3313841dd46178e0e1b4441046038c8646ba300c55d00d917fe6d78b8b031517f6045818b14a917ee44395628bef1b842fac45304a61d542f9c8870bdb210c420855d19210f861f086628bc70eeca0d806e8bbf419473394990b4911d62f28ce288a7067c0b6875702250ad60cf875902d9093e18282b4833b114c0ce879b049d114e23a84530f1e42da2ebc19f0236111c36092528b9b0cd493140a38d9a028a2c1c7f70a161ff2153c24d054d02462b980908633160c18c4001866e0002092c819024901d62e58074832b019c0ca40738d9601ca265c81f0995171e0338e5e80df180403745a58bfa01ba0afc15f00dd13c6278806e8b43187c03745998c4e01ba2cac5f700dd056e0ad806e82c30584037416782ce01ba275c4eb00dd1576312806e8a5b19ac03745258cb601ba27dc65700dd13de32a806e89eb187403744ef8c3601ba276c61900dd136e30b806e89ab13d403744d38cce01ba242c4f700dd112e277806e885f1b5c00f84bf13d10f7e19a83de8123191c048417d801610ba000c00102f906ce1ce81b2847b107c11e40838bca020a029c44b00a50a8e28a880482034714242407580ea04020f2c10903c907f6151903a82ff22440bf4195832a07f2266c75f176103462ee80d0876b01ac2f94027804e0ed21c1c5f509a903f61c180fc805700ac42344cb8d9a19e225dc06b22ed12c601588e481d3179407444a38dae4c3a247c3430c5111f60458bfc88e747a456b419d8bca0672220c6d513b910a62ee895088470e744ef43e58da64b9218ec06b06390e8e36a8a18827f0e8c09f43cf8c66428a1b6c78506d90f2636c877a878f124c89943bb8bf601ba1d8c5ff00dd0eae598806e874f180c03743a1849e127c2f28d8d0f350e4ea04816d0236067c0898f4b2aa230ba162c4c302361ebc0d18151056215d4450892512c612ac29682c4871b58245f14015802a42f21c2c01513210d5600a87ec85f3005445d42e5802a267a097c015025d0b1e00a85a48033005400c40ad802a02b2158c0150b290a7600a8f0c852f0054610427d802a1102131c0150cb1094e00a91d48473005483d420b802a4e3a0fcc015276107ce00a931483bf00549fa41b7802a4e0a0d8c015160d06be00a8b7883470054527419f802a2e5a0c2c015076105b600a8b9c82d300544494163802a2e8a0aec01516b5054600a8b488287005458f4121802a2bb208dc015171d044e00a8b84820b55bc03740c9996a14da04fc0150945024e1a4816280e71d34039874a80bf179426d40179a5a01ba00ac4950236005409080930192447c00b816918ba085a00bc0150242447c87483ab22ba31fc02f809f002e2b746fd882700de2c3c08981048193046c06480150286017c04f8b4102a2279c8c8897f27b5054608d809f145e2cec04980150242106419d8017167e35645058a091c7a395469d8cb5128e055487d90e71b522c3c341866321d231744ad8add1bf62d1c2db8e2f24ce1da4236881711d2122c0f086f0828700540908baf22ba334c10b40c981920b9208dc015223e319c50b887707560e8459241019c723cec25882b118ad03ce310806e81e3170415885c68147207c1c2401ba50e01ba00ac3c7091e006c078815100be005c0ae816d002a067c0c280932992282c72780f329fa028c9da40f381e2054402f8015003605b40c2801702ba53ba051c0f102a2017c0c28015003605b404980172992282465a80f31eea0404051860d0996054402f8015003605b407881850126005ca648a09196a03cc237810114163954497815d066639241c6897b20fa0e4c2bd85790faa31bc0818683071608e43f940a381e2054402f80150036061404980170202132c05140f183be027c44780f10d120eac89040f1834603cc1a780150236177c03780f12255046e0ef809f02da03cc199801b002a050c08d91910f21068e07981df013e05b459383330036005485481430d12046c9b98d371686328457b40f381e6077c04f8b27012605b400a85ed231e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a884c30216058c12980ab058e1d541df857302ba13dc44881f7074e169427684f500da088419585c90b8235dc2ea86a32d16598c24141f78ae6057427b8891058e07dc03481d909ea1abc1dd85d5044254120fbc4fd0832067c0fb9211028617242e2816509f2175408d8015036204841cb8438877f05442b9815d09ee13f420c816307ba10ec0a6818724220efc4a48e550b9207dc2e281430baa05942688121023619840d8443b89ee13f420c8163074e169427692ed0442050c0aa89390b9217042ea80f902420e541c4422188f23b8a0fbc4fd029a484469385c5129217544978c0d0241042e00180ab11221d542f640ab8006114c15a863102c502563648026800f000c3aa800704a62214229400780061d540ce82b502c618aca264003804610ec2fb8095033e001c0a8810b0006050c1108113015607dc34a835483ef1a540fb443b8bee042c61b811283ef1d540fb8481146d07de0ae8573136e07dc4c24221835e1d54302860902c6101c42440038156042c0038151033e21342fb81130eaa000c27e8221056a05b40b181c9066330dc21783488443042c2fb819f012a001c0558003044213f2099c3a70b4a145c0994271869201fc34f8e890661088608986cd044227cc39642218fe205440d781a302ba0d542b9822103ee268c13882a10c8a1a2c52482f7060109c63aa86050c1217ec0b141f798f2278c39388508007000c055c19f015605b43aa85f7000e042c15a816303ee4074505892f02261b3437e82030df611840058a470286054404a82711a8604841d4832380962a22138c1510406067c0b6901d141624bc42681130d9a350c0908e5504e208dc13a838f01f2124c05f813583ae04d20fbc11308c21b3437d800b0383104c3668493017e102c20c84fd069210ea055c5f70226042c3aa8007012a067c0e084130d9a106427e86fb26de124c96a80aa83831d540898171148e050c0a881af038218240fb82a1835e068c0ae8355135107de0d78609065a044c3aa8a4702861b346b0807f0bd21d9c12b81a310a648fc50583dd07c60fac49784fd0d36109c4838ed302420e546a185931bb507062f9816282e31b343e8824d06461c8440784c50df5053e40a87ef101a0c2c18283d707a6058440f8d9d0b75042e3aa85f702260254003810b029e067c08d86c1002a0544231817107ee21242cc855d00da089ca3883b507560a2c15081e308260f3452283a7141213840e041e38dfa207c30b83d482e317dc0898095000e042c0cf81510236053c70a8143002a06bc0b186c1034605c45048a451f1a3dbc20f86a90dca1f7c4b9899b22120fac06a89fd13fe24bc7fd897b139a0d8445081e30a0905c63b28767034632d47e59109133619dc44f8171148a3e347b7841f0fbd05c65058e4f1ea1053e2fb8113012a001c0858015023605440d7819f09fa2efc5048cb5029e058c15a860909f2077a0a7c6c10eaa2efc5048933128e282c4bd8ffb1caa10640d781a30bda221c0b6875d0eb6144478e83bd05260a5444f87f303ee053c30581710a1d144620c875507ba21242cc855d00da089c1da828b078605d40fb88ef113e02bc12192668a1f192c2ab8cfe8a131aa400c8973180d088e11192d288c705741aa94ca8217118c27e81b1033e046c3608015000e054404a81af0482125c2098421083e32847628de90aee15d42b9864b137e27143ef8749003233d44648eeb12d62384282828b03c61c340a183851d86350c08544978362046c729819e88c706c40cf811b002f00546ca40078bee044c0cf801702c60ad400384fd013a005408d816308c613e40a1846d82aa49a2231cd95036110e620c8f04800f17dc089809d000d02ae1a486cd0b76002c21d4007802e058c15a85f7022602540d7819f02360054003815d06aa5adc5058e55015652d470a812103620a46120967481575adc5048cb51416393c0d181431eea40a44cd8f5111d1001e08d81630eca1d9c3aa85a7000e0a440d8400782361b041d9857f03461d5427c814305660d24003800b014a1c1c21c8a0b141202ac4bd443990a2291432184130b4a0f542d092d481571b043b28767196a23247ba899b0d3a24642be847108da225a005c6d31e01001e0a187650ece15fc0d18755137e32d47e58f750156266c003800b11ad0a462d386c102c653ec4e1829112011026145870c852315fc0d180ab000e002c14840ab93862834428864d1f1a29144df88c90d820ecc055807908e21ce2055c6c10766068c4df89c3196a23245068851148a3e34321864d00f21ce428284e112e60eec02c80ab1eea050a03cc2ef00f10a46360857d0ce623fc4b7823b21723b144df864d0c96232414887de85671b4424c86fa802f1d5415983f7002d0c3608d816d033e4e6c0d842b38bee044c3aa80f30566046c366884914da3242159c0f30bee044c42680950eaa1c142f68887109218ec20384091922102c21c844f0942168c159847502410ace0a1819f0f7213f408e8dc91582169415986431e96282c72a8419072a376c5fc823702ba0c341d544618d9a2722218c09d02350f6e2cc8600867f5b2c2ff433d8b8a10c42e143318e0e0f6a111c8430aba1002110c50b0a22143c6918f1883ef1d743ad866283930d540ae81af098639a471a8605033502561638333028617dc0898095228a) (q (ReplayFast.packedGroup 6 0x1b841c28391098610e4340816d02860ccc1ca8121059e054416d8781197a067c0eb8433107612d40ae83551c1615cc526819b141628240ff80f9020e181c7418ffb0e1612c488c44b5809612d42ec8f8509ba150c49b853f076110ce0eb840b011e02343708459082610cc969860503260a842ec8f8485b7012cafe86810eaa058c0b486091bbe27dc63c85110f3e0b6c28f8523148114468b781d70a2221547d5841309fa0fd422c45118d02190c1aa85d909aa3e140c983ba898b104c23983ba85cf05741f682e68873130c0bf8385072205b40a181af06660e5409081db098a32f48b78163033e05ac21c863b023613ec288806d1916158428c86ad0aa602b45b945118d821d54035832709a254ac49d850f8c0a186221cc4c302fe45bc0b5819f197a058c0a183950242076c199816d011e02343aa83850722144403583270b3a0b7c268823704961154429952b0866282c50486051caa32d41c78f6307d620943028143072a04840d184c302a213ec308850f02ba10e417f4511a2de32f40bf806d1916146421d450f8ae60ccc083837f10a6282c5048ffb196a07fc3f1850588de198a26bc573066638d47a38a0b1412184c69d8ffb196a07fc7d4846f020e2562262c1af02fe01a403386310f3e13ec27a82cd89aa0eea0bfc755070a0e44196878b0f361e343bc8495059a050c0d7839502fe0482166c4c3033e0e1419683910286058c1ca812103ae134416684d3098a046c00a8a450d8254ac504893b0c0a055427083b102c213f2268c4130832115496a84fc859b1a041aa815d10aa3a9450483dd06b20f8c65a8d7f09fa20cc0a881610c0a0b32262c6cd1ac1124e036848382c2169223cc10b08a7135421dc4fb077510e62ea8d1e8733112c1dd42cf8bca0b3a07ac86d01e90dae2ec814b126e01bc6d2917109ad0a7e26a874a84c303fc196830908ee1f3c01f423f865a023c2b28b1708ed08ee4448a390d6904d62c88481092a135c82684c28253012c249813500c503f626d8bf281730274016849f0346067c001811b02da04840ae81b109861e9c1cc80b9025218c40d7835504025adc76294c5141608ec11f82611156393c73680fd125904a621c85a2817300b40d8809d0236000c0cf80c5017218c421c8bf2817305b43d384c302ba04840d7835504025adc76294c5141608ec11f82611156393c0938e6d01f900b604e849f0a3a02e414f8ac5005a42d406281291a2a2eac37f8755197a080c6ab836b033e046c0b6814302ba0d5436087a70a6a130ca648a0b141224bc69d88c90e6213844d6835f094a206c2d8436b813a02e402f849f02522eac2304129853e00b404e80b900be04a4230829f005a147485a86d11aae32f4094809d01722b1424f819f02da050c1aa836b125631e471a8022853f027405c805f053e125421d8bf3216a130c6e4940908a61adc0cf8003023605740d796b72a6a01ba230c143072a0482229c09d0172017c14f843b216a372424f8d150cca1464037443b813a02e424a84398c0a130c26d82db833e05b40b183551e8d0a7e24f82db1756207c41685a3053e322a02fc09d0096017a05cc055093e002430287ad103e0a1c416851d0da202e42e59423094a12d405b85c50c86008ca048851141628247278cb52a423a149d683dd077f0dbc1ea43bd89de0eea17fc7070b49094e32183ba83c30cac085c4ed09ea01b2072c1d5186502a629284fb00fd001e44880e48007000c3aa80a90bea18c40b182b5000e0fc4085809589da13d404a410b912203ec2b795e9102a0bfc03f84fb0a960eea071c36f08b1001e00180a90bea18c40b182b50eaa001c27684f525aa0256036832b1122265440a836f29f1001e0a184950986000c05485f50c62058c085819f0ece0ad41d9800702a2068c3aa80950072048455089311386273407d8a3d02361b0428d857302ba13dc2d280e306ce339c252954c8157159c27d86b0812b125426180950842107c2098143000602a42fa863102c60ad4448819f03461d541ee83eb13361b9429480ab03b6536403f80fb82ce14942d240ab912203ec03f80ab03aa061422c40fb892a0c9422b818502e2053a04ac755000602a42fa863102c60ad41df814306661254261810b033e1d9c003815103460ef404a83dd07d6214c6ed899b141639547fd838901f2094c0908d4301f607843f142539122125426181db088a125c51e81670a4a094a1dfc14311220e141ca832d024226541b7825c812b0ccc448863102c61d943b3849509861d541de8aa106ba04840ed8095077e15cc056815d09ee1aba1dfc333225102563638094877b125426183b3034624c449589cd18f22f3442c83870712190c07c80e313c61b0408d8a3d02ce0754129c4270385038e40b85770aea0eec2708739229a079c0714221a9b201fa0fbc41f0dc9042e15a80031122067c0d187550f4a005451e880d10160664195856d118201b40b7899a8157224419681d51a2630e2054c4950986042c0b1825301560b1c27e80070006067c3aa81f7044228f41df86c70d921c9c39586cd08322efc0a881a30eaa282c5048e83128e0f0c1de817510621bec4cd84810fc602a42c743bf8332068c40e897b1296282c1df841907860ef40ba853b13350efe4bd8a0b0e522efa110c1f709fa130c20c819f058e4e9c08d41f78006) (ReplayFast.packedGroup 6 0x21444528852872b54f41bfc32309f90dae19383f3054a59c2191c6cf03b60c7c1b7832307e658ba191c1db02160c8422592d501b601b2190d44900fe14941dd431f89aa171c23c42f19baa1b54365874b09aa1214225836f00fe4b5404942dd8f6e10b216dcfb11ede10b442842c385861a3c67f89a513461edc3da8cb518f211bc4198f6f09e50b0e7ba860f20cd0a7e7d88f6f10a21ed444042898daa1f6414f423384661d2a06cc1db0bd6036212ec03f011a08fa129c8892b46212c1938a3884771d2c4f88233889601b2041d20b037e06f4214806d0106014cb17421584c248020d3c55d1cd102b620f8421111501461c8838508c202b4028832d030f012c0c3922e833301fc96f83a281eb0424083801880a3125402840e385e21fe2028c385015a0e4402885eb00b63bec07a820a80b7076c071879880a3130c0b68143015a044c3aa83850722014402d819f02d63c6c14e816f031b012c3aa817f02a203cc23a806d064e061e16e828882ff068c2b985770aea057401a811b040207b467888c924061bb45fa8209074a3e3a0b7c33312aa278c4808ef713b228244d889cd0fee38d45df86ed0ec61ccc5fa910f02b708244b8405b870a02b408984c300a21d541c88bc700b61e2407481510b3203a40eb804b02da036c0ad85d90a220dac95f85bf0b49056e27e81af034605741aa85731ab21a145058a0d1a763afc9178dd707da0c3c08387ff0fee22742ab87b70fbd052e0eb859901b501460d78799041600d436a815d06aa0142086d24519e232d44aa894f106a36a47ba857900b20d5c4af848b0de101460b681630702050c0d1875500a204346788cb5129e20d46ef8da91eea01641ab895f1e3d043640b8993141219bc7b78d0524261d241bf896521b216e2028c79902c6012c0a1833302da1d541c8924502a2179408689d9141221446ac8d050f4a13f42098d1d00a20a2418783270ffe1e8c2aa852309bd04366788cb5046503d601a804b03b617ac61a920b2c6e06fc07a91e92c5e5a9207ac6af0d5a014c2b4962f0f45038e44482db0f3a147c11d40db82c234e40cb80db090a01ba06cc04b1f0a0b0c28980b709660f1a059c5d900961444088814b00fe03d40c88a04815b05fc37083850722050c19983950242125426180ad065a1e2c3cd878d0ef2058c0eb84d1033e05bc09081a30eaa095c071836f09fa05541f18ea1262e226c5048ea513fa069c14782950526214c670892f0dca1f7c39788d9120625ec10a88a101660362071c1d7065a1d5422a845d04ba0f741fa8801106a3a9427e89f70c860d5444d8c7908720a2c429807f234e0052056c4950986050c1ca8121066605fc3aa8385072205b40868163015a06bc0b480e303a2075c03f916f0642067c0ad89f718f23dbc71a81990c86063423985190775056e0b1883503e60f741b7845681c7043424a80ad02d2058c0a1817f0eaa0e440ad8a09196a055441a84fd07ba038a0adc10d092a02b40b481af02c605b42618143066605fc1c283911ede061c190807f033211cc22c815b083213f41fa92d522de14640cf8e350c8613120add01d10aa067c321815b22dd06663aa841306de40744298ce109fa067c3db86a70fbe0f8c7509317113645bc47a891b13fa44540b7892f0a39061e22f845d23d20b7c209836f10aa104432181870b4902b60868163092a05b42618143072a04840bf8755070a0e440ed819900fe0c8418f8a09015a11542098252815b0e443aa8143021a12540b183950242076c0bf819900fe0e14190831f141205b426180ad09fa106412940ad892a0434261875502c60f7441a8a0113ee27f48f4839102860e5409081db02fe066403f838506420c7c50482e302da0ccc1fa92d522de147c28c819f203a38d41bf84210c861ab42f085d5015a05440ae8cd912f63fec36483b10032053406688cc863f32d40aa883509fa0f74212845484a7214c3d78323023506660a183950242076c0868163092a05b4261833302fe1d541c28257033214d418f83dd106a27f44fb8e5518f2094c3c1916f25aa061c27e841911362154889905119c2190c3a481c3121e03e47ff838e84a7125408684c30eaa058c18f83dd106a27dc63c82df23d205b40cf879f1c6a1464129431f870a05fc0a1839502421254261816d021a058c29a81db072258bc18f916f033e322c2a18a09196a03ec0f94543a0ba14fe07d84fc863f050c0bf8495098605b408681630a6a1d549b3853b14120c7c5df84fd09ea03ea29dc53b02850c7e3d7811b063e282429dccb502aa20cc27e860501f50c7e3d2853b0832213c27e8c03063e024a29dc8550c8613d40adc15b0b4914d60cc83330eaa104c1b784fd02aa0f8c7509317113628244fe901d19c2444c497819f0d4e1f7c8b788f5123605bc88a851da0d20d82086c143072a04840bf8385197a102c28e810d1112568c190807f037a30d2086c781092a05fc28e84c302860e540908cbd03ae102c4e0841302860e540908333070a0e44025802d140a054403f811102ba0d542b985d7021a010228ec49509861e040cf8143072a048465e81d702d6102c0b687550722116422a883b061e22d428d41118222144228dd05d10a219a427e45118bb20b0a21cc1d11da6044416f9657038510ce025895282ff12540bf42db864e0b7cad1417f82fe))) (q (q (ReplayFast.packedGroup 6 0x74e36684b90e3e0a3409091030612074a0f9c6cd09721c7c146812122060c240d78ddf13fa074e49782031c12350c114814283a329642e040e18006067c261811b002a3d2c3609377159a00c43988f6b0c9a0bb423580e0837f02240d78113033e53946ef41bd89da042c976832b0efe0c1c22f41759c724b840424135903e1b7436d8a42822308a45ec867a821b0ddc8608e3881df0dd440f85511c71032e04381b1072e50bc0908c99028902ce80f87eb060a1c32050c3f1051237541b7807f02ce3372034c16101063f2438340518f4a05b40b587af05e2046a020c06901420d540d7849509860e14020832d0286014423083910096097413080ff08ee3fdc10a880f2be20924b5588870aaa15ac0b180b3002a0524367831b258a58bc67681c509fa1a440aa89a4816721442368a0f09fa26ac96a8691038a2812050c04100a221a41c24083890a1b6c3a54081883e1f0412282e880d30e14020832d0286014423083910076097413080ff240201a40d784771fee203caf882492d5621ec443823f0ad6130c0b18081258a020c001801508da13f41eb870701de151c0a8864329a1020e3a78ced09fa12140aa9609141236e46bc4081abfa0e8403681d701650106020802280d3074408840639ebe00b2020c04102c6050c19981a308c20e141c8884d00c6000c0b580810226082c14e803502ba01a40a88083035e380c0868a088107179407480350096076c0418c3480d311841c28041109a0204105803502ba018c14e811302d6000c0cf81630096050c199839100d249144bd9243035e27f430281db0bd607cc07d920a8103018c0b58003033e01040b1816d08c20e1402583912bfa00b40a880a11e8e38d43048a09035e076c2f580810a76482a050d5fd0096050c0d180a102ba0d542b981db0bd60364085920b0236232c29f40a182860ccc0d180350bb2046c05081af03b63e1403d81930851028636092210c12193432589fd2a56490c45e8e4f083e1504673408183b6042c03dc4b50165018e020816308c20e140258051072201ec32180630c0a02043678d1502a218240d7832303b617ac61a92bf0b490206031860500f6190c020884d08c20e14105803506aa30d499d85a480c701ec321804102c605b44268143034611841c282570722018c089820b0ed200d4419815d06aa27dc327865103b617ac61a8c791f0a03e499d8fb1018a1f7c3a4890f0102054426d85a4810323c441989fd1caa24bc74189f7066615cc921858f113a36ec37388c524ce0d840ba815680c701ec020805108c20e141c886cf1a2a0544031803501b20d52031c6cf1a2a57f4370816302da2134025814303460e4408d87af2a7a13f4040885308260c8c0b483550bb2032c0eb806300da0284087c44b2959032e22c83f5085102061998a0b1412393c65a846f2212161441b86630d060d644b0895b011e559c40b889f04861c5203dc7250082058c0b6884d02860ccc0d1805108c20e141c880810b4e00d42ec820b02361b847af87af02a221445058a091c9e32d40aa846f221216143318683123225844ad837f035e182414b835906ae023c40b8575113e090c4678715053601ec255408f9d0625ecb21858e810301040b1816d109a11841c2804b0722057404081db0bd630d490581bd037e023c30281d30d5a15a4065811304161da4029962f00da14ec5048fab01b613f2065c4610bd601040b1816d0286068c0288385072203647af811b02a215cc465837e811f11840408385072201040b1816d0286014404787690226036408d87af0729023e020816302da01444198e8113ee1e943d78c79021e046a040c04102c605b44268461070a012c0288391011e179402f811304161da45448081019620cc74089f70f4a31e4087c2f11f5613f2065c60505121694087807e811f06bc0ae804102c605b40a18461023a05442b986090086162c9c383591cfa20dc6a4829e80d305fc0b6404180a201a4648884901e612542618151019601a41c2846100a2012c1c8859900da0c9c02080350bb210a421681c5076a086404786430679023e1c280690b3201b4028839108c2012c19380cb008200d421683b50406044c08d816d0f5e176417e8605037606bc047885119fe282c2aa8e3d1d06393c8298134811f0e142cc806d00a20ed410c884d1922113c158808f04a6366403f4041870a01a42cc806d064e21340658c9108c201440dd804b02da0e440ae83550ae6113cad28041056210b41d8c2531b320fba129c81f0db61c1c1ec408f8b3201b4047842507de207c61f404180962a2436a82892bea01fc0208ed2819701a4648838508c20144afe806d0b322122034c06b00d2104406584610aba0e14208803502ba10e402881bb06aa0ec443884c3009605b41c88253089f050c199819f053a3ff471a425380d639a42258252887315cc23a8150885b57c4af244298bb2012c8fe85108823046c2ae83b110e2130c0358069070a118402881bb02860ccc1c88411059e02fc42481510d9e113c228819f08ee118c04780b288230ec42ae806b070a1184028804b072248bc227884884a71b5481a87510c7e0a120ddc88904a6153c739856919210666144844b252201bc1dd81bb03310fbe152940306de1654a7643ed89aa0dba1e3c60b0c0e0fbc34e894c876301442f643a59f62) (ReplayFast.packedGroup 6 0x46c360815106661b8412b84c302da068c090816f09fa106482e8ddb14162824121892f12f6232444f8d431ed6240c877416f835e130c08d8151024205b40d1882f0766078c32183ab1c6a0b8c5058a09141e24bc46489ab1a862a847b5918305760f1a05fc1510666130c0b586cd0792316411b80bf1bb61bfc37e8797038102961fb804582da044c261803302d6067c0d7818d02a20a7400185a70286068c0208333008a046c040820102de05fc2bb8575024207b40c8898b0c9a0062022c33302a2044c12b84c302da068c3828035079212e409080d3008a190c1d5852d192a38d4171918d060a207c36b8a0b036a02944978e551ff613f4711835b1e1506d621291bc808b12e48d780f906ce0e9c270827717ea01144e588ab024d064671a911b1412283c82a89ab230622ca0c6c11300660a74261819f02d6000c0a1816d0322046c0b785cb079e324407981b5055e212403383a90319064601a803301e6172c2cf819105f900ce019833d01e3113c0db403382860cf40d88113041e130c0b68041036e0ccc019815101e2046c12086b92ba2341a078c33d04aa06da019c1130362050c0b680330b9603c408d87af03710cf621481510986050c0b6804108a2046c22e8781089e13f48288a0b1d0624bc19e840b2bfa0f6a19ec151067a048222ec16d0986046c3d78333035e068c08986b9076213f420c90511bb6282c50682431c7a24bc4bd8ebf0eda41cc44f86de88a300d419f44298986089c01981fd023603cc157c3cf1922172c089816d0012167c424848103221d5490184fd136231e482841f590e20aba0a2c14522d607d464c43f7844e00b2111c22307ee32f441d81d702c2065a205c3a90bda2124205845108510cfe36a833f097214b464a41a7873e47d43ca81a688ab1a1c345868d0602015c440444f8f020ef41ed855d08710cf60698aa11a860f7419e4447880e26841198343087e0f54b658161293632f41ed8e68887733941ed822b2d7110e636783ef09aa171a19ecce504061814324867484ab0ef42cc8400844f1b3c3c08d1483c70cf40f1822707b5078e1fb8223067a20ec1ed800b064e51c412a81e3087e167219ec3f7067a169221bc4a515a103766c280dd0db612143a84411880e03b4079933c84f709ec648933c88032f1c36a8e69051215741f7806c82970fdc0a542cd87560b321ffd01d0f52104c2048c2e87fb0fdc1a1801b077a16642ae806d054a30fc6d7843f1c390f9612883c9235e16642ae84ad08450cee8288f0b21ba0cec20c85da839f073c19f87db07550f1e1e382fa867f0f248d7818306ce49bc24283a6859b0b342d2816700fd08ce203834311a20cfc6b741cf873a101c36a81cf04a2020c2cc8e39286608ca1f0c367074d0ec61de83f70b3215745e3806d054a0c9cad283b0877b0fdc424933d0796121426a874106920dbc8de40f18daa2e0441084bf01e104d6203839d026a4cf40768fa3192609aa1dac3cf00eb01d422641fd8daa07f20f9c57b0ff106ee1fb80f303e6120c99e405b83763bec02d40d9875203621d0c3a10b1907a64ce81e91e150e8621b80cd11850a5e14b8e34872b38d480e864308260eeca9c93be870713bc23d405d911218ac02e84690bda18c488282df277e32442f18c7685eb0bd43994371894a0e0a05bc367016e12ec9c941718b5e05c41b8438d842e13f20f5c6070a7102c60d781a302ba0d5423187092d6e34f40588a0b14123a0c69d88c91fd23b3c7b58731094e07ac3164385853e1a321bfc3fd1085088e96982230b3232f20e9c4ef09ee074a1b9c5d10972091a1b0c569093a0d82123c4f70b8107a60f48246865305440ae857306510c0e2c1830286c3112c29343598a4a01fa0afc15f0b490c0e18187fc84672f1c11942ad855a024a1abc4f707790cf60b092d886533b74090431bab865b2c8a5430f866e17e2184c48504290c1e225806f00d301a40b387c88323166c248849b032237242008349036a454c42441919b920c1c0c883ff15820ca2183d33d1a72019c194427b8c660bf413d859e85fb167c2f185df0b350ba6278843a852f2fd4321861884f7112c2f1426d9f3e289c1bd423589d60212065c041080e032c42441ad83b6178411a41a9835a06a20dac79d00da3c442cf8191109101562e590b1093e0a1c02a80631ebe09b41f2860500061eb40b1879b0da242dc4ea80b700da17142b581b50c8609ecb61880f0f4a216c74084c284ff42e400c425989fa0b1c92a4245897217443e8856f15ce463455884dd071a01320a6c16d02361c9400184950986091450488c91f6e13845058e4f1c7a157436083bb0c8605340a1840710921e5408986ed1a0e531412c8013036105362ae816d02361c9400184950986091450488c91f6e1384037814d0776190c2238f6b1416393c71e823f02a21b0427f829709fa39a43ca81131cde1bb468394c50362080c11b830f00960ea413f4297928e068c14782952012227c1f08f1c848b12540b684c30aba38d432183bb0a3239a482e84fc847f18cc23a421982da130c5f38e0a842b124405e41f381e6212499e878702c20f2c2a4848506de0dca0e9c841108a0b7c1dd85a51832595a0c5c6cd0d4902fe26186cd09721c7c88183090f4a000c0c581f302c6074c5058e09177e214c11384fd082602fc1fb816107ad)) (q (ReplayFast.packedGroup 6 0x1e44aa921d109e4622010c8910f8a1b542b78f2b189a197c192806d0216076469a80ab06b1006e0b380fb229e042a002c01b0c62006c1c1801b000a32dc02e4005800a3bec00d400580e2044c0a88143053a008c0b680050362067c75a89b1138e000c00d8bf509c200842b9835702b9008600289350361006e010801b008a016c090805306aa1044079848c80b7101c04d40538042006c24a8045196e130c06f84fd1f56282c72a840d000a04bc20c81b1058e0e5c5fc90dd21320572022c02100361034010801b092a101c002807101e605b448b88490006067c089829d098605140908045033e00140d880f309fa0bf431a85cb02b901163d4834300660e541018a0911a2232421f84090e65006e0108407003610ec010801b092a130c00281b1033e011427e807102da41745058e4f2736151408d4045803600840d384468037054400281b10042044c022807102da1254261801b058e13f402d807b0236014c1aa806080f71ebc35c8ca080c300840a8804500e2125400d84fd034600140d7816d0986016c0978fab1416283c7418d3b1356018408e81590c0a0f6c2c5868d056e05e4b03805302b901860d881210cfa37040ae405b80e21254261800502da06c440b857302ba014c08d87af2b1a4142029c0050cf9006e0228021000a0d0c00d83bd07fa20ec1ed839f228a087c06e8d6e808b125414e819f0006044c0a881af000a06c40d18021098601c40b68045058e13f420c8e7120ba27942ab8559141628247098ffb1266081c3164045880e0d0c0198203228a0dd41bd96cb19a210fc6b9831b06fd00ce70986ed2b8e0ffa010c495004200cc11380330986008400281b1033e32dc0b6816b008a03cc28d40459416393c9cd843080670084002803300e206ec0db4033828600140d88113041e130c01081af0006067c14e8cb702da3ad470989b11c1638d462189c702ba190c77a80e080431254010803300e20112019c005071a067c261802102a2050c19980410066014c231807b0235014e0a180210986067c019816d066600140d8804100b6046c02991b280b70084002833080a705442ba8577066600140d8819f006605b411e800302360c3424b8241040226fc4e2842100321d2467a88b1040a22e46a188e28067221c3c58c48804312540898151028606bc00281b10346130c0298071006605b40ae8355036e15cc048812102962f1c2008051023609046228d070042107c21089bf095224243ef405382a2050c002804100e2130c0cf829d000606c4089820f066606bc0d1816d02d608f488b8eb51c2641547b788510aee15d44dd89d90c96006464b854d1c46035444c404581e200160388023000a01140ae805302a215cc02d819f02d6018408d8a3502860104318807b866605740a88573109a1b840d1816d035e0d547058a4d1416282463c86450212041c0818ffb128e07fc16886070c16048406283df09fa088c0e44061808a18c4360835504b240a470a809e80b70014757804506aa06bc367878100a605440ae80bf1bae449407c8121001604a437d405387ee0016011816d00a6046c030819f0f4e000c089804502ba068c12b805b00ba06bc1aa8e0b1d8a0204a6283931416090c15c8e4f062a39b4491892711d20014814405b82da014c08d8061033e1e9c00181130d7201140ae81510ae602c4030811302da014c08d819f0f4e1ae402d819f000601141c18143008201e2030c02300c201ec2f280e901e606ec13d407b808a11a41aa815d0242040c07981bb026a13f4413814280c32134029804502ba05442b98efb06aa0ec415840538046044c03d80530006067c14e8061035e01140ae816d02d6382c5058a091c7a395469d88c917ea1ccc05783a9009608fc2f280e9209201b424083271e9a1bc2057c04506aa1c140ae81a30242040c7178fd30af603cc63582510196079c761814280c301140ae802302a215cc0d7816d109a293410c81030286004c090405380f607d426180af202204f4009804b047e1794074805320922f1c0368491064e56940308182827b06bc022815d0242040c07981bb01960d1427e40af80f607d4261804506aa06bc382811302ba068c0a88573017e375c89281070242004c0a1804106660ec427e8d5908321a145058a090d7e1af444e8e55128e1fcc4868f0b11e607a417680ae817f01140d7815d076234ec33f84fc80f701ec02dc5eb00b501ee03d8041027a130c0a18113008a3bec001819f053a05ac02e807982ba0484081833302a2034c2b98955103a487417a8993192e06a420c82eb1c460d7415e8078804b034c199897d103a215c6478ce9192e181c305858d1a86084445980251b9501160388044814b0dbc22d4045808a101c1e28045076a02fc0228495073a05b42d38257002608cc0a68045073a02fc24a80a5035e05b408984c302d60544009823309fa04840cf81a320ba282450788c9135630bc1f28293051e0944321860523060bea05fc045076a12540b685a704ae02fc1d8814d898613f4089811b0d721ebc0a881a3058e2efc0408a0b14122834727897b12663afc6868f510aea0034ade82c4817f011400981ce814b0e0c022407b9112296a022c0451112074a022c495008a130c019816b033e000c0a18041014a02fc0b783a9029a1764afe806d03ae06ac0c9807a82df) (ReplayFast.packedGroup 6 0x36ca06fc12f022636a40a1802302d203cc0cf95b503463dd406f866282d3017409741018986033c0a14031828604bc0d1857f023600c41d9816901e6067c00a96b7141232d408040f381e620cc30280fe82d3000c0b480f393ee31e40794169825e1dcc3ba875f07661ae40d18f750cc624641998081053605a45058a0912f623a4104960482d33e3478986e48063050c09784fd00621ee423640898112050c0b4802282df0aac1d184850e5905a608981af028a04bc0b684c303fa067c14e81691c6a190c77a4169ab6a1da45058a091c2638f42338fac82c723047c386e481bf3dbc317885110a6192c0fb40cf8bde04ba044c4c3035e044c01180df0236033c0cf829d0286044c097802302c627f471e955d0111058e0898143025e56d40d180231b523dd402c897302c636cc4d88e3d18f2271c199894113c62144615864b08e2138a0b1c20f011302240d840cf8046033c0b140938daa02d43918441094613041b7809282c7008c08980df0236130c0a1812f09fa055449c8369156900160028c6282b7001417c4159800a35ea0a6c00526cd052e00296a4828f001490f4145800a082a09ec00522d104d60028168825f00140b1412d800a1902095c0050f410496002879881bf001426181af0286058c0d187050d72037c001819f002a56d4236810113fa27fc4fb8e3d1c9e273463c87e70dda30ac7b58deb02b62142080d5b50d7236a474c8f750c0a1a6433b892101e2190c325864d07761f7c270893b18560bccaf689ca81e33d2c7628a09229a52e206fc4c3035e15fc3928031019f03c402d836f09a6037a018c0050d72050c0b181a309fa0cd40aa83e3137e28240188deb1eda1d2403e87df11b624840678101106a098c4ae89fd13ee44544bd8945284e05ccaee410187c60cd43ba81251eea183c4fb891f10be25140b995b8819f00140b1814309fa0f8c0d180cf024a20d4131895d13fa031c1088e3d020104963ba81cc819f0f8c19a860f019e247a07fc05b01e20fb403740bf912202fa079c855082603c6074805b25aa53b41ea82a5069201b424280c300dd01ee104807a81d316843be830681c3016c1ea8b8b06de0eac06fc4d5074d03761d583a681ab181401c40cb912211140d692d4817f136c27b91de808f22443e4880b101a159c02340b19122136c07d91df034a13ec350807e80d3190c8ef40498af215ec26d87f923be225465640378bba15bc024806925320b7c16c88131866075401b40ad841e3c7a048c289115900be20c8f0b19c2063c01740898bce3bd425c8c6d0a0e0a9c1d5407b86a223a44aa4071812601fa034c891009215bc85f929880c32efc39982bd00c901763aa8061011101262ee803928520134619812d1e56011e192807e805700140b18151035e18241aa809f0709008e020849502260544011816d005624e44ec8a09000a130c0b187690286068c19989cf1f620294023804913fa38f474180570cee04042bb804e80af0fa410891488093253c2c28676808f1f7c16e8531226d00ae002811302c6008c0b681510286068c65a85850ed220cc8848cf10b0233d4640805d024a0e82012c2dd0fed008e020802302a2125400280690236058c0d786090286044c0d187f1098600ac0d8832d004a04841308049009603fc1d484771fee203c917842d04925aac10192c50aaa58bc68881c509fa1a4c67680c91349009608986b9035e034c012800502c606bc3048333123e0fa41f180a50986044c35c81a32b120204038807b0cc61c941048e23048624640f7893080571ae43049587041e562401580a520aa1a0c33b8913134a26fc50488b9124a25dc0d0868704de0f043ef81c7008d00ae40d83370672015c015874280d312540028163028601a40d88333014a0244090809f07a201c204fc00502c606bc30483551c760572048c04904b901c60028163035e18240898003033e0a740df84cd248615dc4594069800a058c0d786090226083c19980a510be0fa403483d10a6e27f44978035028e0482034c0050666130c0b181af0c12068c1aa815d0ae6024402186e31fd2269450480ad10a901863e282f080471254020802280930cb41d481868047008c024815080af0cdc40d80572212184c06a806900e10126261811b0286044c030809f009101ee2bb889f0056198c2c88c892ad50126002814302c601ec00281630286029402440af8c220d2a052c3eb0c26035448f4049800a22442e885a70ade1ae40b181a3014a15dc2ba84f70d5655943598605024207141a580d30cee1a0c45b89630fe6262c47389bf025605f402440a5800a1ae40b181a312aa278c49c89bf141226c40188deb2ad619dc4e787de80d30fac30980690b1501ee3ba807987d208444ae40719a1e231a034c98f1d06325c4fe83630dd220e2030c00502ba15cc261811b0d72058c0d18d3d00ba264c4df8a09159237ac37283330472278c4fe89b1129e4424ab5866280bb33c46408cb5131625544a79109067200ac997858c80b705847bd8068807f17442b786ab0d6a1a8432e4023804600d4010829d000605440a18113004617ac02d804b025a00fa02dc56f02ba15cc0d8820f066624045fd95650de2190c24083711c49014e27b85c4804712541b980410286130c0108022808b0fd40524023866605440ae85730242044c001819f053a)))) (q (q (q (ReplayFast.packedGroup 6 0x1262b788912aca00e429284f5021630cc25e40078092046c261814300e2002c0178057002a001c0a881b10112057402b819f00061b840568121019e24e41998290819f15cc3608c8111923f2c6638db70e620cdc19c850d08ca12c2044c0570006067c0a884f701120484acd80d30d82320467a88c91ed61cc414584e10776181427a810b0b161e6ca69881b1cb9032e36080c7ab3602c665a88c91066143c39840ad912255940ed803909f61494085831d00fd015e3678779063e0dbc02b87c901f613b4022c4390215001e003804525aa13d43cd8094811313dc44881db2a2a1754357856d0ace042c96a836f11bd01c6024800b005e050c0a8807109f900460aa8a0912720cd420c846d139e3dc40084071825e0f8c19a811b00e2011c0ae819f000615cc36082390b9a27f4069883901aa0482023c8910ade1de4023882903aa1494195810b0d6101c644884f70d5601c427a879a80e3224427b86ab03c220a2024c00b033a00ba022c32d000e224496a814f0f3607640558044808f1de4023400b825e06bc02481510c12130c0a1802f00161b343f88071042e13f4044808b000605741aa8ddf0ae627f44fb8a011d0634ec63c89ab1b6e2b2417b845480e304bc0d781510c12050c0d1802f0d9a1b8403880031bbe27f45008e83135602b403c815d0666048a056c32d028604bc27e82631a22034c1018ff7024101e655e83ab00f1022e6b0842f06de09c4045852d00f102263e2877905e101e66b0836f00fe059c1d385a5032a145c09640718f8a1de417881711a510126005809d005d002e017800b00f2085c0a184c302a206bc09786090362046c024819f000600546ef952b13fa27fc4fb8e831c9e273463c90591ed63e347a582ef0c9a09fc1998ffa809306bc097860909fa068c37080491412283c65a87191356377c41b83dd07d201c2024c4fd0ef21b3c0d7812f0c121b84199804902ba0a840588e028093016c02483f525aa08ec22587cb01b901260448049064a0eaa03cc00b098605440d7812f0c12046c0a1802f00f202b40cf8003002a1b046ef952b13fa27fc4fb89cd18f21ccc3988f8d1e960bbc27086430c9a1f7c1d383bb066625ac0b081471ff601b427f84e2815b0cb40d7812f0c12068c37086cf0ef20ccc056815d06aa0a8432288510163104c3d28056815b1de4367808907ba4b5442f830704061484381408980b6012469c84d3075605241b787cb065d01e60d7812f0c12046c0a1802f09fa077c19a83e302aa34444fe89ff123e282410189cd019a3db47c68d2b033e00543608a451ff6106c28440718fe21c943bb850b0d16190c024405780b652dc3a6874b0476020c15584d507ea01c2024c05b074e121426a8349077d002e01781430016085c03c84fc8017046c0d784c3034604bc00583b300aa05741aa8057033e000c00a96b70d82282465a90f50092246407840499eea10d4024400b89fa04bc005801508d9002e36787790a2a002c15984a1019e16ec32180c302bd01e624f93552072207c36882a30e0e27ec11683f307b1015e3bc8d2f05660d22018c0c30061012687a866280631684036402f892a008e26180310d02050c089812f0346008c2bf805702ba00bc001819f00f223e44ec8a09009205b40b58e350cde1fdc26d8651221e1b9449183191d6a26c44e38296809300c444887f1004615fc0a181a30d02044c097819f11f2282449c8913000601e414e84db0092022427e80fb186602b40d8820f2aba25744d88bfb138e27fc74c81310a061cc439b87bd0f7624d478985790af60c5c5088018815b00c444881430046032c196920102423d8409588a925aa0b4c20991a704d102260a1812f066a3a844fe89f717e225ea024c19f023601a47a5402f80ae130c018802300920514017807b8daa136c07d845302de01fa017c12f0226050c2618057009205b43b4838109fa0cd4a1c8155133a27f449c8a091c7a444c4e7802e809301240108030809300c4448815d0286044c011811b00f6012405884fc809304bc35c81a3066a05541f18ea1137e28244ae89fd2b1e0824024897a80f7046c0ae812f02261dcc3ba86b900621a040a180230afe136c07f84fd066a05544df8a092b1e37ac04481b1041e29a420c8d111256215403d89e30b521c42044c2bf006101ee097814309fa0f8c19a81a30c2a047c0bb892b128a278ca1381f90af215ec0f3841d0031015e018805706e6051202bc023017e00c624a80018112050c0898023006204bc0b6876902ba0d5426181af034615fc03d89fd13fe27dc5008e3d125e395469d80571d7e31e44d582f70cde0ccc16d8f130002083c13986ed06be0fac40b889d10c2031c17340018cde3c4c3a4890f0dca248c19983810ed20c640a087ff071615644308103020e183c000889d0fe615e4921407b825e05b41c08769034615fc4a78da91eea198c33b80591216257c03d8a0b141a38f472a8ebf066602b449280df0fee329c18a40df8f6e0b740a08421070d01ee097816d129e068c6d48f750cee0b6a018c08902ba0d5426181af0286044c09781a3004600c408084fd02d203cc0cf829d00f627f44fb8e3d18f236cc17b885104121eec1998f1313c61f7c2bc81f280f7044c0a1812f004605740b480f3033e56d414e81a302b636a47ba866301be282c5048e3d00f6) (ReplayFast.packedGroup 6 0x135a00cc001001e008c00384c3002205ac00583b3033e04bc15a868102da050c0d185a709ee00640d88333047a03fc0a880a5003a009c5048a0d196a23240588ebf08de161460a85330d921fdc34c8180804f407421086530a6214bc7918e0713b20fa430888c901621a6429986c90de9007671a8f471d0e282430286110626232405883bb0d321b2427089211a61006627b86cd0032023429e8fd729b61c1c1d340198d9a426c25f813302ce1c1c03f821d08f9002e00584c28023008c0078001002201ec00c801d0122011407d401d80324b543c2916f021607640b0819701b60072008c01102ba003c3828007098605b40a1812f036e13f412b833502aa24e45048049222619bc03e86a7122223d42f790dd03d20cec2d593988023008c00086810986050c09785a7006a004427e401989da1b3c3c1844b063e0c82007c143000e05b4261802b02a2003c0978019056a067c08d86c102ba15cc0d1812f066602947e58239248640a450489fd0c22194432781630a0900660a1800702da130c0158151001e006427e815d0ae6046c3d7814500021a040d1812f004e06c41998241047a02946508ddb0d8a108402a89db13fa282c87880c10cde037202ace551c9e3b0c0f2871280a313b4028402780c6009c085805125aa01b40ec8161032e007669c801d01762e2c04440518f060d8200cc15d0236068c097833502aa0f8c5048049222619bc13c89fd125e08e41ae86c30d8a033400c400f8986001c08d81450002003c02881b1000e05b43d7812f09ee00d415a80cb033d00d627b86cf006a01ac2e38785090a13541b780d480a3003c2d384c3000e05b408d87af028a0004340812f00a20ad40cf86c1040213dc0588a0910a2214c7d884210ca501460138034809701f43ef892901820c544ff8ebf060500d627b810b0732124a015c007028a03f400040278f0a0daa007c007098605b408d87af0017050c080812e800300043708007035e130c0b68143034604bc013815100160d54007833305b602940608e7b0055003e0ae812f000e130c0b680550285002e0038035036e06c40d7812f004e0544304800f0002130c0b6814303460ccc11e80a500a20a3409080d300960f741f4805f056a377c74089fd0c9a192c741800b20b20814476405fa206062c2f884271e91014600387a502d601448b783f502c234e462f80928097034c3048837123e27f440d8e83163900d60d7812f004e054430480010dc2001c261816d0286068c01a815d06aa0ccc04f82a1014a191420f8421053e0b0c73e83e910c100d60078001006a001c366910307923164126833f0fd653840468fd7235e151ca3f83a6804f003c04e8000801f06bc00384c302da050c0d1812f02361ebc00781b1004e05747018a0b1412283472a8e4f196a3afc85c8e6d1eea11bc2af86630d0623a418787dd12f5009e003800f036e06c4261816d02361ebc09a81af028604bc01381210096054430480d3066609040c2891f1bb60f74209845908ae3af4263404b804e001c00781b70362130c0b6811b0f5e04d40008143030a0ccc1208ddb0826050c0978007050e127c0628dc90012181448f83dd07ae08c422b40278b4e001c00781b702da046c0d884c30f5e00043708135035e050c0d1812f0666090411e8ddb0826108402f8151014a09043d7804b141628247278cb5217237cc23785850d86009c047404b8f5e3e340258749018225944fe8e4f0ba5017e2e781430666001c0b681a3025e0a1c24f90d3018a0264302891f07ba0fac1f4811910c208c470383d70eaa0ad4039870105aa46c2007c4c3000e05b408d87af00021b840d78143025e003c0ae83551c0628240aa84fd00aa054402f80b90d9e34548b783f502c2030c1e585a509aa1d048ba83ae80ab18240cd400f84ae01540a8800f024204bc0a181af0c12001c0698333123e0fa405284c302da046c3d780010dc2068c03b876f0b0a3a04a9589fd0c9a192c20f8e831c9e002c3548b1d20b218e44b39567117a1c52047c6090f5e01dc3b785591c0d01de3d786630cee1a0c025895b1416393c2c3808e801f04bc0d18143000e05b426181af0002046c02a81510666003a025cf6f00ed003e052860904ae1ebc02589d91412157c7d8800f0ee20fa478482c110bd012e05286090f5e1b8465a846f01821614331868312b6012c03b8a0b1c9e3d4444f8955011e1b0c01340779f623e343ef404b80960ea412b80771ede108446e8a0b141a376c72a8ebf046e0e243fe828501f2155410e81290865015602a8000820311b427e40ff89ee3bd206fc0f90c0503763ef8311060503561f983ef1e920bfa060c46f0b0a442433b408981f6114c03f40718d4e1d2447d88b901820d92031c3a903b60c8c3c2916f02160fd406d40498ca2107442a402f8b96018a007c67711ba0e943fe400780821254003400b925e0d7c0a14007801600bc0038071028600bc003800b011204bc27e83e3066a0dcc04e815d02a2033c302800f0091033e292889103aa30c2044c143005e001c0058c33025e13f40aa89390986440c0ae948b00930124090407186e6033c03881d50a4a109c0b3801b0386045c1a44071912230cc04481d900e1033e44881db011203ec27684af021502264488c3300ae01c63cd880b101a15b43e64057912213d41fa80ab0441)) (q (ReplayFast.packedGroup 6 0x3e00384db02320062003c1a3025e044c261811b035e003c00381510c12016c50487e5196a057404c853680b70364030805b013203fc280815c80c304bc06e811b033e000c00a8537148a27fc20989cd07a60a2c7b54007801e06bc261811b010206c4030819f1de2393c50581a3025e044c4fe8da91396046c35c819f0006005429b815b0c1e001a040c00f0afe036406e811b02261ae426180b9027205cc0ab80e104061684074819502ea067c00180150bfa04ec05b81010c86104c1b78855127614a45058e3d0dd5003e09781a3035e046c08986b9098613f4163800f02a202040d882410282282c50487e51c9e25ec65a8df30e2215d40b487bf03f502060d78151002602040904169825e044c6d480f6810304bc0d1860902261ae404080af0282282c5048a0f1c9e25ec65a89ab01ee26cc44f90e50dc9050609781a302261ae4057808108323db47c688550dca1aa44b380f713fa393c4bd88bd2ace342207bc12f0346044c87990f70cc5003e16384fd035e044c261811b001e06c412080f7024205040ae83551ab20ac45058e551c9e499c2d68d0881ef04bc0d181130102090420c83970cc2376c49c8e550f7e33c465a8a0b13ea36a487d8f6d0855003e09781a3058e13f40d781130986046c12b800f02ba0d546ac88790562282c504857b1caa32d46d490f721f6198c34c87e31286090c7859267020603da087c0c501c9015e0ec8056821b1b447a041058d9e112c3c1810f155a0e9c272870681b74b5406e8104816f168427583ba813f051c0cb8169016e168a049c09f01b6066a03cc0d901ba02e403c80930dae043438381a481131b5409980dd014202246af810b010e0dba0cdc0dd00b60b5c04f417181b2136c0b8813903261c1c174836e8037109c00d417181ba2e2c05485a48187037406c80b90272055c061817509d60852030c0dd01b2051c0cd8d8500c1055606c8171084e0ab2099c4250556060a061c155031d02de2d080c30266034c03640618dba094a000c0b70001001e0038060806700cc00041a987fe0002059c0b30001069e18d8000834b17fc00040a1814200020d0c1bd000106761d68000833709b4000417582ea0002051c0a3000106661358000827704ec00041978d7600020cac34d0001064e25b8000827f04fc000419189d200020c7c22f000105ee003817a831b32e4000418b8506000209cc1390001061e3b08000830b50bc00041838e1a00020c0c3c5000105fe8fa800082fb13e400041778596000204dc09b000105ce164800082e3123c000416f86da00020b4c82d0001059e3d5800082cb1a5400041639c7200020afca470001055e226800082ab274c000414f884600020a4c4cb0001051e7a9800082873cec0004141a6460002032c00700c904f6ad48000826f526c0004133a7960002098d2f9000104b6994800082574bb40004129a5de0002091ce210001047e8f9800082333e8c00041179c2a0002088ccdd0001043646880008203229c00040ed81da0002075c0eb0001039e073800081ff2f0400040f986ea000207bc007073503be003821281cb0dec00040e386fa0002070c377000103761a1800081af001c06b40db87f2000206cc3f100010356201800081a708ac00040cd844a0002060c229000102ee10d800081730e7400040b1873e0002055cec10001027e08580010686016c04f40a5a96a000204fc06f0112112c09b409980020fc41a180e08093012413c40878fb21354503406b8002021c184806b089101160008093010e139c02292ed089a11241a381b3096603dc24888070e3e1364127827505c230141be4045800215ac24d85a10089024e000824b0501004e009800080ab000497695b72b524f441858b44803f136c00085dd10d20064387801f089100c600080eb06f208ac0188001021a101402a409180024bbc0338026801f003c0004037912200da047c00109ee30dc0b2808f1c72172424283e0811f00040b285d5048d021620b80008107000436a806b0e9a020c6c28e39276603b44c38084811b000461b84510d2900a6014800080d71b5403585a1033101f60008a3710ea1bf203ac0010d9a4ce49b7806d09ea0004366933926de01b40ec8891019e02ac619807f064a3ca2039cc33147a3cac09e8325065601b403f852314c101c6000803d01ca56a2031cbbd048a197201bc001006e021c434405f99960002025c04b00010156000879b19e60acc40f86d3105a13242d186f70b2d012e367877901062baa022c527046a168a020c00106da01b2015c4852521009e00092ed00da08ac0778000804700041ce822906f203b48b78110803b00041cf85cf081d006600085dd09d1004600084f71122076c1cf85d5037a1aba007c075001716848514007869e00060208495001e054400081b10032057400384c3002205ac00583b3033e05b40a1812f003a19443278333047a0294015401d803205740078151000e130c008819f02da050c0d1801d025d003e007809d0045000600c8001001e008c00384c3002205ac0cf812f056a05b40a1809d004d00ae2b98333034604bc3ef88f10182055c4fe8a031ff625ec36480f501c5009e097833302a2029412b815d0d02068c06c812101a6040c54083e9003a19443278027141622ac72a847f00e1009e0d1812f1f62012a00ecf470c22) (ReplayFast.packedGroup 6 0x34ec8d6877113564494b03400f8022001c09787af056a067c360801d09fa036400b400b802204bc00381af00120544304811b09861ebc0a2800b1d0254ac3218413083213f408280da801704bc0088007028a1b3c0048151035e046c26187af0eaa1dc43b7805f036209040058121072e006c09983ab059a04140208189001e0fb41d3401b89fa0b1ca4f400b800e0514261811b023a02c4005813302fe0eac082400b825e00440d186090f5e0e0427e82c720a2368c1f3807714161a0c72a88db24ce029c06b40098022001c0d7811b09861ebc0a282cf024200240ae83551c06040c5058e551a7616cc40d82910362008c0164009800e04bc0a2849f023600bc00585cb00120a1c0d8819d1b1a1814120875522de3a7413e401182da001e008801b00ea001a008c495034604bc0088151035e1824003801b0d9a1fc4261801f02ba0d542b98ee502f639144c989a51d060bdc5648f1903d60c0200fc007003602140b28c36803700ac090801102a200a40ae8573003e1254261800700420a7401881b1009a059c1cb8073003613f41638419243900c600f8007004201c401e886901aa30cc6c780ce8057007c058856f2aca00e413380a88053007c0318006803f04bc0d1801102a206bc30484950986044c00f8121005205741aa91251a7605ea014c12f0226007c0908007002205440d78609092a130c25c83d1033e000c14e853713fa27dc72a8c79005206c42178397005613f406c808b002e1b643d28707016a1c82015c0071f56037c86e4029825e1254261801102a206bc304800707a214dc4fb8c79097202e403c84fd037e3eac5df82030c861e948d7871b11fa04b200fc1a3025e001c0088151035e182424a84c3023a02c400980a3003e05741aa857302f6010c69d8e270b620314252802701b2038c38f81f113d1009e09785730c1213f416384431ab1007e2ec84b903a10046003809d092a007c0084015825e38f44558db3024e080c0874011802204840038015004e030c0d8839702ba040c1aa81af098600a44fe89f71c5234ec63c82370b6e10dc7014029825e068c0038015004e0d540d784c300ba03cc0cf83b3022636a4419815b0c1e019415b8147030a061c0c74027802a03640088007000306340a3818518da1b5c0004015802a007e01b8006802b00540d881af09fa130c0088121072e007c596815c803f004409081b1072e13f420c82c7000e0f4409785cb022a064464f86050191005600380b90089004624a812f0022029427e84c30832062c00a801f06aa3a941ee809a803f03ac00380b10292179a00ac0070eaa17d43e280828023001c05880a50089001e24a8006801f4b5408881612d9604dc0364007801e007c00880070986046c00a8027033e000c36080d9002e06bc06c815101ba057405681210036040c02b87090f3600a4321810d012a0bfa013c0110156001a00ac011000e130c0558014803f001c04f8011801e057400f81510ae6046c008819f098613f41638eac803f130c0088015000e05f40d884fd02360b1c20c82411bb60e441cb80310241004600f87a50022001c367800f0986011c097815d02a215cc0d786091c8a380a00fc04b000d004600387790d9e04640cc8499090a4d34948400f825e003c003817d0362130c08d801101b202640cf8003002a1b0400b81af09ee032a00bc12f01ba05443048ddf2a5627fc20989cd26090046003817d0362130c08d84fd0022005c0cf401d834604bc36081510c12377ca9589ff13ee273463c87331f1a0a541dc88951142490a008c12f034613f40078151000e05f40d886e10986046c3f887250d9e1de416382410832007c5df8ddb14120e441cb8cb5128e048487990e7002206bc6ef877709fe009c00e806701ce058c098802a803f001c3d2804a803b02c4048400f800e02fc00e81af024204bc003817d0362130c08d800f0156067c00180150d82007ca958833082627fc0c189cd24b5007e09781a30d820ecc307860d003e282465a88c9106a1ccc15e8064803f04bc7a586430195003e003817d03620e5c08d8241098613f416384191bb616f400a400d825e068c309800f0d32248400680f0801f04bc0d186110c2619da006c6510c9e1f7a003c12f0346046c08986b90986001c0078151003e024c0cf8003002a00ec0d88ef1137e270c67888c9126628346d987e70e621ccc1038487051600340c18973082655a442c403b8126036406e889101720cb409e8445032653040ec836f015221a46ba81a7077613b40a7401f801e054400388910236044c35c84c309fa0b1c20c801f0362090401d815d0ae632846cd801507220e5c0d08039024100ee08d8241083200fc0cf801518120e441cb803b024100fe08984190d7200440908661127a270c6f987a5112215bc01f95710215007e26184fd08320b1c00781510236044c35c8257003e067c001801500aa057411c85731396282c17282f524a61cc44d8828f052a0a4c3278915120a25ac0778f8f0de1015600384f7112200f435584ed00a9007e05c80071122068406787c90079003e00388910986046c0c580bf02420574007809302e2067c00180150362090477889bf138a23247758f6b012e0a2c2098182801f001c05f815d0316048426d88910986046c27e82c7001e067c03484cf14163954148801f0361))) (q (q (ReplayFast.packedGroup 5 0x43dc1f3805912e6138c2958e8e801700140cf400380060016004818d092a002400684c309fa0014047815d0012001400581b1013a01440b7816702a204a42b98121072e3704a45864f1caa003a006c1af098613f4004812f000a1b5404e808d02a205746e78d58800b12540028009000e00440978151001a130c0898769011204cc05081af02b218246ef82cd13fa27dc500815d06aa3a0c69d8c79135615cc56482f710a2162c343868d0dca321c0bc88f703950016004800d061202940048007001a002c36a807b01b204cc0508155026a00142f8807f03ba2a5404384d508b6052c3a983cd00dd003609781a3002200340a884fd0986044c3b4800b03621c94009815d0ae60aa4163841900361a0400e8a0b1412283472a897b196a251c75f86bd0d7e161407b90f321ee24643f186770532041c1e192670712054c12f8024803b04bc0d180110832002c089876903620aa42b98f130cde1b9413c800f12ea27fc4fb8e3d1caa25ec75f83410d7a03d4933838904be096c3ff86f30912156a00dc15d02a2009c0d74013802204bc004815102261da400581b10daa0dcc25c81af1bbe27f44fb8e5518f23eac6ae8f3d072e1764090400d80120c240b18bec80171254004808509860024097845102ba003400981210206002c04480c3035e05445288dde80170024005812f08a2057400981210206044c12b84fd00d60b1c0a8857300362efc5058a091d0634ec4bd8cb505d616d486c8961009e03da00dc01102ba05442b981210206044c3db87b5001e395469d897b24ce0ca44cb8dba801f004409781a313fa282c024400d802204bc00487550ed2057c089400b8e0a002624a8007002204bc004811b09861ebc0a280fd02a2002c0ae85730036003c0cf86c1003a13f408b81b11de226fc4e18e4f196a28344ed858510663ec4878800c803b04bc00886c10f5e0edc828400f800e046c0a280090016057407e8151098601440958181001d006e003812f02360514004800b02ba03f40a884c30eaa0ad4367805f001f06c412080ab002204bc0d187af09fa0b1c82884191416282472a8d3b1c9e32d41c7841502120d4a005c0fd0ba213dc0a1800b001e067c00d80c1027e02e409180528037004409786c109861ebc06381b0801f04bc008800b09ee130c3d7803500a213f4163812b20a210640c08a0b141a54ac0d88e551d7e18143fa86610aaa2b54090400b8022001c09784f70ba2050c26187af0eaa0ad4367803500a2017c09581b10482006c1c8839701f204840698128801304bc0d18011035e046c26187af00120544304800f001605741aa8e0302f63a147408a0f1d06) (ReplayFast.packedGroup 3 0x4c4ff89f7139a31e40d4401380160014003812f0346044c74c93910c260192007c0050006001c005800d09fa0364261816b053a000400b81af0012001c00280d901ba05cc06680bb034a042c38386d705d212cc059871a80030024003801100060014005800d09fa036406e829d024a044c26180a5024200040ae80c3020606c41cb80330406003c00484db01f6037406c80e501da061c07c85dd01a200641fd94c325e202a42b1843c801f001c00280110006002c0ae812102d606bc70588eb1416099400a400d800a04bc0d180030022002c003829d0226130c0b5905d083228241db952b13ca32d423885032722)) (q (ReplayFast.packedGroup 2 0xe097800300160044002800700120004261816b09fa1064a95905d141232d47b183dd001a003c0d881510c1206bc366837302ce057431a8121016201f407c811f029a1be40bb8e590179003e0428008801b002404e8001800a04bc001800b0022003427e829d0226130c0008151001e06c40578033041a) (ReplayFast.packedGroup 0 0x4950012000400180dd186d)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h100 h105 h116 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2887,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3878,Z840,Z840⟩,Z1517,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z999 u116 116),Z3966,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1693,Z2435⟩,⟨⟨Z481,Z3483,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3703,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1333 27),Z4148,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2122,Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3904,Z878,Z878⟩,(R u27 Z1553 27),Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3982,Z1035,Z1035⟩,Z1736,Z2471⟩,⟨⟨Z529,Z3524,Z529,Z529⟩,⟨(R u96 Z1194 96),Z4061,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1949 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 Z1414 96),Z4164,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R Z2167 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z3926,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1621 96),Z2381⟩,⟨⟨(R u65 Z411 65),Z3376,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,(R u57 Z2499 57)⟩,⟨⟨Z574,Z3579,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),Z2736⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R (R Z2217 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3258 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z3944,Z957,Z957⟩,Z1640,Z2415⟩,⟨⟨Z453,Z3425,Z453,Z453⟩,⟨Z1105,(R Z4023 u45 45),Z1105,Z1105⟩,Z1852,Z2541⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨(R Z1294 u58 58),(R Z4132 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2039,Z2759⟩,⟨⟨(R u1 Z795 1),Z3831,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2262,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z3882,Z854,Z854⟩,(R u96 Z1522 96),Z2341⟩,⟨⟨(R u71 Z310 71),(R u96 Z3306 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1003 u116 116),Z3970,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1710,Z2450⟩,⟨⟨(R u27 Z493 27),Z3495,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1920 6),Z2610⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4152,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R (R Z2138 u44 44) u58 58),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3101 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3908,Z886,Z886⟩,(R u96 Z1564 96),Z2366⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3988,Z1043,Z1043⟩,Z1763,Z2476⟩,⟨⟨(R Z552 u44 44),Z3550,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1202,(R Z4081 u45 45),Z1202,Z1202⟩,Z1958,Z2704⟩,⟨⟨(R u7 Z703 7),Z3761,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),Z2181,Z2808⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3209 u122 122) u125 125),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z925,Z3930,Z925,Z925⟩,(R u96 Z1625 96),Z2389⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1830 100),(R u57 Z2506 57)⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨(R u121 Z1260 121),(R Z4120 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1999 71),Z2745⟩,⟨⟨Z752,Z3803,Z752,Z752⟩,Z1460,(R (R Z2222 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3263 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3948,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1650 1),Z2420⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4027,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1881,Z2560⟩,⟨⟨Z625,Z3661,Z625,Z625⟩,⟨Z1298,(R Z4136 u45 45),Z1298,Z1298⟩,(R u100 Z2048 100),Z2764⟩,⟨⟨(R u1 Z808 1),Z3839,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R u100 Z2266 100),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3886,Z863,Z863⟩,Z1532,Z2346⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3310 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1017,(R Z3974 u60 60),Z1017,Z1017⟩,(R u100 Z1721 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z507,Z3505,Z507,Z507⟩,⟨Z1170,Z4053,Z1170,Z1170⟩,(R u6 Z1925 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4156,Z1375,Z1375⟩,(R (R Z2143 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3918,Z895,Z895⟩,Z1576,Z2371⟩,⟨⟨(R u1 Z382 1),Z3339,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1774 100),Z2485⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨Z1216,Z4085,Z1216,Z1216⟩,(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),(R (R Z2191 u44 44) u59 59),Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u91 91),(R Z3934 u60 60),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1629 96),Z2401⟩,⟨⟨Z434,Z3390,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1840 100),(R u121 Z2522 121)⟩,⟨⟨Z586,Z3610,Z586,Z586⟩,⟨Z1274,Z4124,Z1274,Z1274⟩,(R u71 Z2004 71),(R Z2751 u125 125)⟩,⟨⟨(R u96 Z771 96),Z3817,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1475,(R u100 Z2254 100),Z2839⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3294 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3958,Z978,Z978⟩,(R u1 Z1658 1),Z2425⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,⟨(R u7 Z1126 7),Z4031,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3668,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z4140,Z1307,Z1307⟩,Z2061,Z2768⟩,⟨⟨(R u65 Z821 65),Z3861,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1508 96),Z2272,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3900,Z872,Z872⟩,(R u27 Z1547 27),Z2357⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z3978,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,Z2467⟩,⟨⟨(R Z525 u91 91),Z3517,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1189 u32 32),Z4057,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,⟨Z1389,Z4160,Z1389,Z1389⟩,Z2161,Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),(R Z3922 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1617 96),Z2377⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4000,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1780 100),(R u57 Z2490 57)⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R Z2196 u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3938,Z952,Z952⟩,(R u96 Z1636 96),Z2411⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R u100 Z1848 100) u116 116),(R u121 Z2529 121)⟩,⟨⟨Z609,Z3633,Z609,Z609⟩,⟨Z1281,Z4128,Z1281,Z1281⟩,Z2025,Z2755⟩,⟨⟨(R u96 Z781 96),Z3827,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1479 u125 125),(R u100 Z2258 100),Z2844⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3298,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,(R Z3962 u45 45),Z988,Z988⟩,(R u65 Z1679 65),Z2431⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u6 Z644 6),Z3696,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),(R Z4144 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2078 57),Z2780⟩,⟨⟨(R u65 Z830 65),Z3874,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,Z2317,(R Z2882 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2888,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3879,Z845,Z845⟩,(R u96 Z1518 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),(R u96 Z3303 96),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1000 u116 116),Z3967,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1698,Z2437⟩,⟨⟨(R u27 Z484 27),Z3488,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1914 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3706,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1334 27),Z4149,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2124,Z2785⟩⟩,⟨⟨⟨Z35,Z3097,Z35,Z35⟩,⟨Z880,Z3905,Z880,Z880⟩,(R Z1558 u32 32),Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3983,Z1037,Z1037⟩,Z1744,Z2472⟩,⟨⟨(R Z549 u44 44),Z3545,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1196,Z4062,Z1196,Z1196⟩,(R u70 Z1950 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,(R Z4165 u60 60),Z1415,Z1415⟩,(R (R Z2168 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z913 27),Z3927,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1622 96),Z2382⟩,⟨⟨(R Z417 u105 105),Z3378,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3586,Z575,Z575⟩,⟨(R u121 Z1249 121),Z4117,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),Z2738⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,(R Z1454 u61 61),(R Z2218 u105 105),Z2829⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3259 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z962,Z3945,Z962,Z962⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨Z454,Z3427,Z454,Z454⟩,⟨Z1110,Z4024,Z1110,Z1110⟩,(R (R Z1874 u5 5) u45 45),Z2547⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨(R Z1295 u58 58),(R Z4133 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z2042 100),Z2760⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,(R u100 Z2263 100),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2906 u116 116),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z3883,Z856,Z856⟩,(R u96 Z1523 96),Z2342⟩,⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,(R Z1715 u36 36),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z496,Z3498,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4153,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R (R Z2140 u44 44) u58 58),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3911,Z889,Z889⟩,(R u96 Z1569 96),Z2367⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,(R Z1768 u36 36),Z2482⟩,⟨⟨(R Z553 u44 44),Z3563,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1204 96),Z4082,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1962 7),Z2707⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),Z2183,Z2809⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3210 u122 122),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z928,Z3931,Z928,Z928⟩,(R u96 Z1626 96),Z2390⟩,⟨⟨Z428,Z3385,Z428,Z428⟩,⟨(R u6 Z1077 6),(R Z4009 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1832 100),Z2511⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4121,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),(R Z2747 u125 125)⟩,⟨⟨(R Z760 u32 32),Z3805,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1466,(R u100 Z2251 100),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3291,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),Z2421⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4028,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3663,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1300,(R (R Z4137 u45 45) u60 60),Z1300,Z1300⟩,(R u100 Z2049 100),Z2765⟩,⟨⟨(R u1 Z809 1),Z3840,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,(R u100 Z2267 100),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2910 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3895,Z866,Z866⟩,Z1534,Z2348⟩,⟨⟨Z315,Z3311,Z315,Z315⟩,⟨Z1019,Z3975,Z1019,Z1019⟩,(R u100 Z1722 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨Z1176,(R Z4054 u45 45),Z1176,Z1176⟩,(R u70 Z1935 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1377 27),Z4157,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2154,Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3919,Z896,Z896⟩,(R Z1586 u91 91),Z2372⟩,⟨⟨(R u1 Z386 1),Z3341,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),(R Z3997 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1775 100),Z2486⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4086,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u91 91),Z3935,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1633 96),(R Z2404 u45 45)⟩,⟨⟨Z437,Z3401,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1843 100),(R u121 Z2523 121)⟩,⟨⟨Z592,Z3613,Z592,Z592⟩,⟨Z1275,Z4125,Z1275,Z1275⟩,Z2005,(R Z2752 u125 125)⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,(R Z1476 u125 125),Z2255,Z2840⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3295,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3959,Z979,Z979⟩,(R u65 Z1670 65),Z2427⟩,⟨⟨Z471,Z3445,Z471,Z471⟩,⟨(R u7 Z1127 7),Z4032,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1890,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3670,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u57 Z2067 57),Z2770⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1509 96),Z2304,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3901,Z873,Z873⟩,Z1549,Z2358⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1028 u5 5),Z3979,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1730 100),Z2468⟩,⟨⟨(R Z526 u91 91),Z3519,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1190,Z4058,Z1190,Z1190⟩,(R u70 Z1944 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3724,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1401 u32 32) u60 60),Z4161,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R (R Z2164 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3198,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3923,Z902,Z902⟩,(R u96 Z1618 96),Z2378⟩,⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z566,Z3575,Z566,Z566⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4113,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1977 7),Z2727⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,Z2201,Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3245,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z3940,Z953,Z953⟩,(R u96 Z1637 96),Z2412⟩,⟨⟨Z448,Z3415,Z448,Z448⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1849 100) u116 116),(R u121 Z2531 121)⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,⟨(R Z1291 u58 58),(R Z4129 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z2033 u36 36),Z2756⟩,⟨⟨(R u96 Z784 96),Z3828,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1480 u125 125),Z2259,Z2845⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u96 Z3299 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z989,Z3963,Z989,Z989⟩,(R u65 Z1682 65),Z2432⟩,⟨⟨(R u27 Z477 27),Z3472,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1142 71),(R Z4039 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3697,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1320 u122 122),Z4145,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2080 57),Z2781⟩,⟨⟨(R u65 Z832 65),Z3875,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,(R (R Z2323 u105 105) u125 125),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2889,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z3880,Z847,Z847⟩,(R u96 Z1519 96),Z2329⟩,⟨⟨(R u71 Z308 71),Z3304,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1001 u116 116),Z3968,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1699,Z2439⟩,⟨⟨Z487,Z3489,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1339 27),(R Z4150 u60 60),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2126,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3906,Z882,Z882⟩,(R u96 Z1562 96),Z2363⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨Z1039,Z3984,Z1039,Z1039⟩,Z1746,Z2473⟩,⟨⟨(R Z550 u44 44),Z3546,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1198 96),Z4079,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,(R Z4166 u60 60),Z1416,Z1416⟩,(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨Z141,(R (R Z3207 u122 122) u125 125),Z141,Z141⟩,⟨(R u27 Z916 27),Z3928,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1623 96),Z2387⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1826 100),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨(R u121 Z1251 121),Z4118,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1994 71),Z2739⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,Z1455,(R (R Z2219 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3260 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3946,Z963,Z963⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨Z457,Z3432,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4025,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1879,Z2548⟩,⟨⟨Z619,Z3645,Z619,Z619⟩,⟨Z1296,(R Z4134 u45 45),Z1296,Z1296⟩,(R u100 Z2043 100),Z2761⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u100 Z2264 100),Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2907 u116 116),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3884,Z858,Z858⟩,Z1525,Z2343⟩,⟨⟨(R u71 Z312 71),(R u96 Z3308 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3972,Z1009,Z1009⟩,(R Z1716 u36 36),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨Z1158,Z4049,Z1158,Z1158⟩,(R u6 Z1923 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4154,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R (R Z2141 u44 44) u58 58),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3104 u116 116) u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3912,Z892,Z892⟩,(R u96 Z1570 96),Z2368⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,(R Z1769 u36 36),Z2483⟩,⟨⟨Z554,Z3564,Z554,Z554⟩,⟨(R u96 Z1207 96),Z4083,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u7 Z1965 7),Z2712⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),Z2185,Z2810⟩⟩,⟨⟨⟨Z188,Z3211,Z188,Z188⟩,⟨Z931,Z3932,Z931,Z931⟩,(R u96 Z1627 96),Z2392⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1086 70),(R Z4010 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1834 100),(R u121 Z2516 121)⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨(R Z1263 u91 91),Z4122,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z2002 71),(R Z2748 u125 125)⟩,⟨⟨(R Z763 u32 32),Z3806,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1468,Z2252,Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3292,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2422⟩,⟨⟨Z466,Z3439,Z466,Z466⟩,⟨(R u7 Z1122 7),(R Z4029 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1884,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3665,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1301,(R Z4138 u45 45),Z1301,Z1301⟩,Z2051,Z2766⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),Z2268,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2911 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3897,Z868,Z868⟩,(R u27 Z1545 27),(R Z2351 u45 45)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z3976,Z1022,Z1022⟩,Z1724,Z2462⟩,⟨⟨(R Z521 u91 91),Z3510,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1184 u32 32),Z4055,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1378 27),Z4158,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2156,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3920,Z897,Z897⟩,(R u96 Z1614 96),Z2374⟩,⟨⟨Z391,Z3351,Z391,Z391⟩,⟨(R Z1056 u69 69),(R Z3998 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1777 100),Z2487⟩,⟨⟨Z560,Z3570,Z560,Z560⟩,⟨(R u57 Z1223 57),(R Z4087 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R (R Z2194 u44 44) u59 59),Z2814⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u91 91),Z3936,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1634 96),Z2409⟩,⟨⟨Z440,Z3408,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1846 100) u116 116),(R u121 Z2525 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3620,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1277,Z4126,Z1277,Z1277⟩,Z2011,Z2753⟩,⟨⟨(R u96 Z775 96),Z3824,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1477 u125 125),Z2256,Z2841⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3296,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z980,Z3960,Z980,Z980⟩,(R u65 Z1673 65),Z2429⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1892,Z2573⟩,⟨⟨(R u6 Z641 6),Z3689,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),Z4142,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R u65 Z826 65),Z3868,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1510 96),Z2306,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3902,Z875,Z875⟩,Z1550,Z2359⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3980,Z1032,Z1032⟩,(R u100 Z1731 100),Z2469⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,⟨(R u96 Z1191 96),Z4059,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u70 Z1946 70),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u96 Z1412 96),(R Z4162 u60 60),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R Z2165 u105 105),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),Z3924,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1619 96),Z2379⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4002,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z567,Z3577,Z567,Z567⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4114 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1978 7),Z2729⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),Z2203,Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3942,Z954,Z954⟩,(R u96 Z1638 96),Z2413⟩,⟨⟨Z450,Z3417,Z450,Z450⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1850 100) u116 116),(R u121 Z2532 121)⟩,⟨⟨Z612,Z3639,Z612,Z612⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z2034 u36 36),Z2757⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,Z1481,(R u100 Z2260 100),Z2846⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z3300 96),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z991,Z3964,Z991,Z991⟩,(R u65 Z1685 65),Z2433⟩,⟨⟨Z478,Z3475,Z478,Z478⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1902 u69 69),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3699,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4146,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2086 u45 45),Z2782⟩,⟨⟨(R u65 Z835 65),Z3876,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R (R Z2325 u105 105) u125 125),(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2893,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3881,Z849,Z849⟩,(R u96 Z1520 96),Z2340⟩,⟨⟨(R u71 Z309 71),(R u96 Z3305 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1002 u116 116),Z3969,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1701,Z2444⟩,⟨⟨(R u27 Z490 27),Z3491,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),(R Z4045 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4151,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z2135,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3907,Z884,Z884⟩,(R u96 Z1563 96),Z2365⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3987,Z1041,Z1041⟩,Z1760,Z2475⟩,⟨⟨(R Z551 u44 44),Z3547,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1200 96),Z4080,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1952,Z2701⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4167,Z1417,Z1417⟩,Z2170,Z2807⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3208 u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z921,Z3929,Z921,Z921⟩,(R u96 Z1624 96),Z2388⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1827 100),(R u57 Z2505 57)⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨(R u121 Z1252 121),Z4119,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨Z746,Z3801,Z746,Z746⟩,Z1456,(R (R Z2220 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3947,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1649 1),Z2419⟩,⟨⟨Z459,Z3433,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1880,Z2551⟩,⟨⟨Z622,Z3651,Z622,Z622⟩,⟨Z1297,(R Z4135 u45 45),Z1297,Z1297⟩,Z2045,Z2762⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2265,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2908 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3885,Z860,Z860⟩,Z1526,Z2345⟩,⟨⟨(R u71 Z313 71),(R u96 Z3309 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,(R Z3973 u60 60),Z1013,Z1013⟩,(R u100 Z1720 100),(R Z2459 u64 64)⟩,⟨⟨Z504,Z3501,Z504,Z504⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R u6 Z1924 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4155 u60 60),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R Z2142 u58 58),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3917,Z894,Z894⟩,Z1575,Z2369⟩,⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1773 100),Z2484⟩,⟨⟨Z555,Z3566,Z555,Z555⟩,⟨Z1212,Z4084,Z1212,Z1212⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u71 Z714 71),Z3767,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2188,Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3231,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,(R Z3933 u60 60),Z937,Z937⟩,(R u96 Z1628 96),Z2399⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1836 100),(R u121 Z2519 121)⟩,⟨⟨Z583,Z3603,Z583,Z583⟩,⟨Z1269,(R Z4123 u45 45),Z1269,Z1269⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z768 96),Z3816,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1471,Z2253,Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3293,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3957,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1656 1),Z2424⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1886,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z633,Z3666,Z633,Z633⟩,⟨Z1303,(R Z4139 u45 45),Z1303,Z1303⟩,(R u100 Z2054 100),Z2767⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,(R Z1505 u32 32),(R u100 Z2269 100),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3898,Z870,Z870⟩,(R u27 Z1546 27),Z2356⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z3977,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,Z2464⟩,⟨⟨(R Z524 u91 91),Z3515,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1187 u32 32),Z4056,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1940 70),Z2636⟩,⟨⟨Z682,Z3721,Z682,Z682⟩,⟨(R u27 Z1383 27),(R Z4159 u60 60),(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2158,Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,(R Z3921 u45 45),Z898,Z898⟩,(R u96 Z1616 96),Z2376⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3999,Z1057,Z1057⟩,(R u100 Z1778 100),Z2488⟩,⟨⟨Z563,Z3572,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R (R Z2195 u44 44) u59 59),Z2815⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3236 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3937,Z951,Z951⟩,(R u96 Z1635 96),Z2410⟩,⟨⟨Z442,Z3410,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1847 100),(R u121 Z2528 121)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3632,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1280,Z4127,Z1280,Z1280⟩,Z2019,Z2754⟩,⟨⟨(R u96 Z777 96),Z3826,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1478 u125 125),(R u100 Z2257 100),Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u96 Z3297 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,(R Z3961 u45 45),Z985,Z985⟩,(R u65 Z1676 65),Z2430⟩,⟨⟨Z473,Z3469,Z473,Z473⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1895,Z2577⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1318 u122 122),Z4143,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2074 57),Z2776⟩,⟨⟨(R u65 Z828 65),Z3873,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1511 96),Z2311,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3903,Z876,Z876⟩,(R u27 Z1552 27),Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3981,Z1034,Z1034⟩,(R u100 Z1733 100),Z2470⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,⟨Z1193,(R Z4060 u60 60),Z1193,Z1193⟩,(R u70 Z1947 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3754,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1413 96),Z4163,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R (R Z2166 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3204,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3925,Z905,Z905⟩,(R u96 Z1620 96),Z2380⟩,⟨⟨(R u65 Z408 65),Z3375,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨Z569,Z3578,Z569,Z569⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4115,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),Z2214,Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z956,Z3943,Z956,Z956⟩,(R u96 Z1639 96),Z2414⟩,⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1851 100) u116 116),Z2537⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z2038 100),Z2758⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,Z1486,Z2261,Z2847⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3965,Z998,Z998⟩,(R Z1687 u105 105),Z2434⟩,⟨⟨(R u27 Z480 27),Z3479,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3701,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1328 27),Z4147,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2117,Z2783⟩,⟨⟨(R u65 Z837 65),Z3877,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R Z2326 u125 125),(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
