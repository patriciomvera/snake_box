import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2461922 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (lf 12416589985) (lf 8523604059)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 17046683688) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154308) (lf 130307497435301)) (node (node (lf 1677910035) (lf 3424597) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782356) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 14832345237) (lf 3539321) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 188022797156374) (lf 132507057660081))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 10200743953) (lf 26940786663433) (lf 26940786663433)) (lf 14161584323) (lf 14967087313)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 91277957943850287122169894) (lf 131953878499386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769480) (lf 136904835899593)) (node (node (lf 119307280507029) (lf 3244381) (lf 119307280507029) (lf 119307280507029)) (lf 12819308723) (lf 14966972615) (lf 139104127590605)) (node (node (lf 12819112095) (lf 57349) (lf 12819112095) (lf 12819112095)) (lf 11658900734477227884572) (lf 1558297154291458074) (lf 135255098540210))) (node (node (node (lf 1368199) (lf 3195157) (lf 1368199) (lf 1368199)) (node (lf 10994736881380184383522) (lf 15704342545) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 97926090784102505085681668) (lf 827491)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 136353669906516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314784459) (lf 13355938164705535475786)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 132505178579145) (lf 69826438324303)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 990912328639266970) (lf 1121531562716496056))) (node (node (node (lf 1417361) (lf 3490079) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 125354526933016) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 59930162520133)) (node (node (lf 86321931657363) (lf 3490121) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 138554169589866) (lf 12148170915) (lf 12148170915)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 1946378261) (lf 3457393) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 1531274456545656852) (lf 1144045712696787118)) (node (node (lf 15235080355) (lf 17046683653) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 14832853149) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 15301640199) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 104466222547104) (lf 8523604047)) (node (node (lf 1302663) (lf 3506477) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154248) (lf 1062975421309026468)) (node (node (lf 10671562903) (lf 3359063) (lf 10671562903) (lf 10671562903)) (lf 103916265447603) (lf 6375989323) (lf 132507057873101)) (node (node (lf 2214846487) (lf 3391869) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 136903762026697) (lf 8892402629997261095088))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 12080021521) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14161633475) (lf 14966988961)) (node (node (lf 1204243) (lf 3211577) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 131957033566408)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259543) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 14966579355) (lf 139269) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 122610379350219) (lf 2039929))) (node (node (node (lf 79791760605864921497911300) (lf 3211543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 16643981329) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 876643)) (node (node (lf 1220629) (lf 3457347) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 128657491050586) (lf 16174686383) (lf 16174686383)) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (lf 1515701) (lf 14698586323) (lf 110621361578709332567638062)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 68725718605909) (lf 208915598770268))) (node (node (node (lf 1679493) (lf 3522851) (lf 1679493) (lf 1679493)) (node (lf 4094042157) (lf 138548666662936) (lf 4094042157) (lf 4094042157)) (lf 4899528771) (lf 1603340847750594628)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 139654083887216) (lf 1466515) (lf 1466515)) (lf 13758980293) (lf 68726792478821)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 34638576115739) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 1351717) (lf 1105937) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 139103053766861) (lf 210015244501054)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 16107044871) (lf 3154452519) (lf 3154452519)) (lf 4765294659) (lf 17114587355)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 119311039013061) (lf 7449665575)) (node (node (lf 13745439023113) (lf 3490135) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447573) (lf 7449862223) (lf 130307900350637)) (node (node (lf 4228112411) (lf 3506557) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 14564270233) (lf 811059))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 13422362641) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 14564335777)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 7969822190145161576584) (lf 3391845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096216887446) (lf 12396716465226540220432) (lf 8523751535)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 121510733373595) (lf 25233924152))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 17046683665) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 7181459491)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 131407411962059)) (node (node (lf 102815008776339) (lf 3195245) (lf 102815008776339) (lf 102815008776339)) (lf 2039993) (lf 14698569875) (lf 140203907735759)) (node (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 12819325103) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 13422362664) (lf 7315365933) (lf 7315365933)) (lf 598087) (lf 1603340847750348836)) (node (node (lf 117110136316053) (lf 3359055) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286643) (lf 14832771277) (lf 68726792478765)) (node (node (lf 10805813403) (lf 3539315) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 29140078370853) (lf 327687) (lf 29140078370853) (lf 29140078370853)) (lf 12819341489) (lf 14832803997) (lf 140204310388927)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 16912449543) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 139273) (lf 3277107) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 128107668971721) (lf 196819963920422)) (node (node (lf 10330428900450345598984) (lf 3440987) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571348) (lf 16040730831) (lf 132507057823949)) (node (node (lf 6375858207) (lf 3408255) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 1794139) (lf 2023603))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 14630469649) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 122060556337312)) (node (node (lf 10134659219) (lf 3211583) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 59930564976683)) (node (node (lf 50031738724379) (lf 3539301) (lf 50031738724379) (lf 50031738724379)) (lf 1107989974287171734) (lf 14027448521) (lf 69826572574767)) (node (node (lf 1319071) (lf 12080021509) (lf 1319071) (lf 1319071)) (lf 16980091061) (lf 120410684874907) (lf 136904835801273))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 102264782405656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377247941) (lf 15772442819)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622809) (lf 186923151433796) (lf 1144046262788374734)) (node (node (lf 12013838499) (lf 16643981317) (lf 12013838499) (lf 12013838499)) (lf 1564831) (lf 12839492372788972978204) (lf 16980345020))) (node (node (node (lf 385031) (lf 3457321) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 15704342568) (lf 12684992683) (lf 12684992683)) (lf 109964519030918) (lf 130307497681093)) (node (node (lf 7822230218758660702340) (lf 3293521) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 29140480991253) (lf 15906611405) (lf 68727060930637)) (node (node (lf 10805813397) (lf 3424633) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 22952001606) (lf 132507192074417)) (node (node (lf 88255274378863047984037892) (lf 12482723847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819243169) (lf 139103053717661) (lf 140204243271870))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 14228185172) (lf 125906229502117) (lf 125906229502117)) (lf 855787295642878112) (lf 6376087583)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 102266661453876) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 1062977070778040516)) (node (node (lf 2080579607) (lf 3473749) (lf 2080579607) (lf 2080579607)) (lf 11363446580124630417428) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 14564368585) (lf 132506789224625))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 10201735192) (lf 31338833174537) (lf 31338833174537)) (lf 15235326147) (lf 14967087265)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (lf 16577454265) (lf 16040714439) (lf 139104127590573)) (node (node (lf 14966595743) (lf 1105925) (lf 14966595743) (lf 14966595743)) (lf 12685107381) (lf 1558296054712582170) (lf 17114800375))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 15704662122) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914660876304) (lf 138552693194836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410416439491) (lf 13355938164705535475754)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 16174948557) (lf 69826438324271)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 999919527894007962) (lf 136904768684216))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 128653061865496) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 59930162520101)) (node (node (lf 99516071190675) (lf 3539273) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 139653681234026) (lf 12148170899) (lf 12148170899)) (lf 7315628109) (lf 68727060930667)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (lf 33539064487979) (lf 121510599237829) (lf 1974385)) (node (node (lf 12013887651) (lf 17046741118) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 121510733455565) (lf 69826438225983)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682631049348) (lf 15301927012) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 104465954111648) (lf 8523603999)) (node (node (lf 1433735) (lf 3522861) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 1477224663142137864) (lf 1062977070777794724)) (node (node (lf 10671546515) (lf 3408215) (lf 10671546515) (lf 10671546515)) (lf 101716973740197) (lf 7449731147) (lf 132507057873069)) (node (node (lf 4228128799) (lf 3416479) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 119311307448473) (lf 1085498367919390896))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 10920688686960707141640) (lf 12080783412) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8338874188302428700867) (lf 14832836817)) (node (node (lf 1543675923) (lf 3227961) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 136355080077512)) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819161239) (lf 62127843434569) (lf 1957999)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 122610379350171) (lf 3080313))) (node (node (node (lf 684626317392527492) (lf 3277079) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167038635) (lf 16644186232) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 811075)) (node (node (lf 29138736029715) (lf 3490115) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 131956025983066) (lf 16174686381) (lf 16174686381)) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (lf 12416622745) (lf 14295916739) (lf 140203907735787)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 1432179320012783646) (lf 51133398294557) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (lf 4899528771) (lf 1603340847750594596)) (node (node (lf 117110136283283) (lf 3293515) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 138555109113976) (lf 12550824099) (lf 12550824099)) (lf 14832738507) (lf 59930565189709)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 32439015923739) (lf 990910679573217476) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 1187975) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 139103053766813) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 16107233392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033730115) (lf 14967070879)) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 196819964149830)) (node (node (lf 31337759301653) (lf 3539287) (lf 31337759301653) (lf 31337759301653)) (lf 103915996881045) (lf 100949364644900102929465414) (lf 139104127639757)) (node (node (lf 6375596059) (lf 3539325) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 16711884953) (lf 24831082546))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 122060556402896)) (node (node (lf 3422740499) (lf 3522875) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063703115) (lf 61030211084331)) (node (node (lf 7969822190145161560200) (lf 3424613) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1107989974287270054) (lf 114912858317001) (lf 7584211023)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 122610245066955) (lf 25233924152))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 17046839422) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 15772459235)) (node (node (lf 29139004497941) (lf 3260741) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 129207851638955)) (node (node (lf 120407194820755) (lf 3309933) (lf 120407194820755) (lf 120407194820755)) (lf 16711622809) (lf 981901281160872082) (lf 140203907735727)) (node (node (lf 87650737709102135901454371) (lf 15704563818) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325087) (lf 68725718556701) (lf 139104127525053))) (node (node (node (lf 253969) (lf 3309863) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 14227767336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 581699) (lf 130307766132963)) (node (node (lf 117110136348821) (lf 3457359) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 15906513101) (lf 68727060930661)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 1105960) (lf 55528357437477) (lf 55528357437477)) (lf 12819341473) (lf 16980353229) (lf 140204310257855)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 16912539772) (lf 31338833174565) (lf 31338833174565)) (lf 11880144576919061954627) (lf 140202699612319)) (node (node (lf 270353) (lf 3309875) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 1612349146315407398)) (node (node (lf 10330428900450345582600) (lf 3490139) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 828761849185206420) (lf 13893198023) (lf 132507057823917)) (node (node (lf 86441664369572614550798358) (lf 3441023) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 52233044189259) (lf 1859795))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 14630920282) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 122060287901856)) (node (node (lf 10403094675) (lf 3244351) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 125358553464916) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 61030076801099)) (node (node (lf 50029859659795) (lf 3359079) (lf 50029859659795) (lf 50029859659795)) (lf 1107989973884518550) (lf 132505178595529) (lf 8523735147)) (node (node (lf 10805813401) (lf 12080685108) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 999920078253867210) (lf 136905708339416))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7822338331541218279556) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11289668610479358230546) (lf 139653278580836) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241787981) (lf 1062978719843958954)) (node (node (lf 981871590655615122) (lf 3375473) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 186923151433748) (lf 1144046262788374702)) (node (node (lf 15235063971) (lf 16644087928) (lf 15235063971) (lf 15235063971)) (lf 2089151) (lf 14832853205) (lf 139104060407996))) (node (node (node (lf 385055) (lf 3506473) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 16107044904) (lf 15906218155) (lf 15906218155)) (lf 113263053914246) (lf 130307766132933)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286629) (lf 8707854109071898132676) (lf 68727060930605)) (node (node (lf 12684894365) (lf 3449251) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 22952001558) (lf 132507191877809)) (node (node (lf 88255274414894044026257412) (lf 12483354682) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12685090993) (lf 9298154428528259072156) (lf 140204243140798))))) (node (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (node (lf 810742502000967812) (lf 14630469639) (lf 810742502000967812) (lf 810742502000967812)) (lf 104466222612656) (lf 69825364451407)) (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 1062977070778040484)) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464594523139899412) (lf 7449747535) (lf 132507057873125)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 16711885013) (lf 1085498367919587536))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 327697) (lf 31339370061861) (lf 31339370061861)) (lf 14161600707) (lf 14967054545)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 1117024664621449416)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (lf 16577405095) (lf 16040845519) (lf 8855504637150434525356)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 1558297154224209946) (lf 2040055))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 16107044881) (lf 129204361732267) (lf 129204361732267)) (lf 97926681115943859833552900) (lf 6778806339)) (node (node (lf 12013756563) (lf 3391811) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 139652204838996) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 13355929156955920744490)) (node (node (lf 10404369013426501156891) (lf 3539303) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279021593) (lf 16174948553) (lf 8523735119)) (node (node (lf 3422855203) (lf 14227767301) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 1810525) (lf 2072701))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (node (lf 7315234859) (lf 131951596797976) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 55531981545509)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (node (lf 1532083) (lf 136355548954736) (lf 1532083) (lf 1532083)) (lf 100344827939109294114947140) (lf 62129722712141)) (node (node (lf 6241361947) (lf 3506545) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 121510599237781) (lf 62129856946257)) (node (node (lf 15235113123) (lf 139271) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 139103053766869) (lf 210015244632158)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15704342535) (lf 1368103) (lf 1368103)) (lf 103366442483872) (lf 12913288357382577569822)) (node (node (lf 1695879) (lf 3457327) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 7449894983)) (node (node (lf 711652314142883974) (lf 3424599) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996995733) (lf 6375989319) (lf 139104127639781)) (node (node (lf 6375612447) (lf 3441021) (lf 6375612447) (lf 6375612447)) (lf 855786745484361882) (lf 136903762026649) (lf 1085498367650955440))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 10920724715757726105608) (lf 12482723857) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1613893) (lf 14832836769)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 136355549880520)) (node (node (lf 7969822190145161576596) (lf 3514795) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16577454247) (lf 62127843418185) (lf 7584211051)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 121510733439179) (lf 25233924152))) (node (node (node (lf 900799099506311300) (lf 3375385) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082649251) (lf 16912449553) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 811043)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (node (lf 1080961229026328720) (lf 136354072559706) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 120407060603027) (lf 3457387) (lf 120407060603027) (lf 120407060603027)) (lf 16711622837) (lf 14295916691) (lf 132507192090831)) (node (node (lf 6644097059) (lf 15301640197) (lf 6644097059) (lf 6644097059)) (lf 1432213954964701214) (lf 68725718605901) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 12080021544) (lf 4094009381) (lf 4094009381)) (lf 5302198343) (lf 1603336999258325028)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (lf 15906480331) (lf 59930565189677)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 8117540287063797563540) (lf 1657386792661942320)) (node (node (lf 55528088969251) (lf 10200743943) (lf 55528088969251) (lf 55528088969251)) (lf 17114325151) (lf 14832804045) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 16643981319) (lf 11745419427) (lf 11745419427)) (lf 6644342851) (lf 17114587343)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 196819964149798)) (node (node (lf 10330428900450345598996) (lf 3359067) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 6936804533563976614036) (lf 14027448523) (lf 139104127639725)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 136903761928345) (lf 2023651))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 14227767313) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 999920078052524192)) (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 138551887888456) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063694914) (lf 59930565173323)) (node (node (lf 1269787) (lf 3457381) (lf 1269787) (lf 1269787)) (lf 1107989974287270038) (lf 14027448525) (lf 7584210991)) (node (node (lf 1297054836638056464) (lf 327685) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12685058221) (lf 122610245066907) (lf 136905775456473))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 837765199746654370) (lf 10200875032) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 15369789635)) (node (node (lf 46731190542357) (lf 3293509) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 6241755211) (lf 1071986469458690250)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (lf 12416622745) (lf 1744981) (lf 140203773485263)) (node (node (lf 11208532131) (lf 16107044869) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 12839352759550854397980) (lf 16980476124))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 14630469672) (lf 11879686315) (lf 11879686315)) (lf 647239) (lf 128108474425541)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834789) (lf 14832738501) (lf 62129722662989)) (node (node (lf 12684861595) (lf 3375481) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 55528894308389) (lf 12080021511) (lf 55528894308389) (lf 55528894308389)) (lf 12819308721) (lf 16980353181) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 17046683655) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 136905372803301)) (node (node (lf 88520954929301) (lf 3178845) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 14966972619) (lf 139104396091597)) (node (node (lf 10805829787) (lf 3473791) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 52233044189211) (lf 1859763))) (node (node (node (lf 1122439) (lf 3490067) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 15301640209) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 120960776274080)) (node (node (lf 12013707411) (lf 3277119) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 128657088397396) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 16174948559) (lf 7449960527)) (node (node (lf 1319069) (lf 12482723845) (lf 1319069) (lf 1319069)) (lf 16980091037) (lf 999920078253867162) (lf 136905708339384))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 1053967672365564066)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 131957099724906) (lf 1482931) (lf 1482931)) (lf 7315529805) (lf 1071985919098699946)) (node (node (lf 981886983952629915) (lf 3408241) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399027) (lf 186922681532436) (lf 1080995317913600174)) (node (node (lf 11476983971) (lf 16912449541) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 14832853197) (lf 139104060407996))) (node (node (node (lf 647199) (lf 3522857) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 16643981352) (lf 11879686309) (lf 11879686309)) (lf 1646665) (lf 130307766132901)) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 33538661720085) (lf 1695823) (lf 68726792429645)) (node (node (lf 14832378013) (lf 3473785) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 22951804950) (lf 132507057856721)) (node (node (lf 99517413499043) (lf 13422362631) (lf 99517413499043) (lf 99517413499043)) (lf 12685090977) (lf 1826911) (lf 140203706269886))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 14630838362) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 104466222612640) (lf 69825364451359)) (node (node (lf 1695889) (lf 3326251) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 1477220814650114056) (lf 1044961022799544484)) (node (node (lf 10268893331) (lf 3539285) (lf 10268893331) (lf 10268893331)) (lf 11363464596172608667668) (lf 5302214727) (lf 139104396091627)) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 14564368537) (lf 1085498367919587504))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 1187880) (lf 31338833158153) (lf 31338833158153)) (lf 15235342531) (lf 14967054497)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 136355549880548)) (node (node (lf 119309428007063) (lf 3162463) (lf 119309428007063) (lf 119309428007063)) (lf 16577405079) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 122610379350227) (lf 2089207))) (node (node (node (lf 79791760533807327459983364) (lf 3162391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 16107315312) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 6778806307)) (node (node (lf 7748434236364146507923) (lf 3424579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 125358956118106) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 13355938164155175485482)) (node (node (lf 102815008792731) (lf 3359083) (lf 102815008792731) (lf 102815008792731)) (lf 1405189058262794264) (lf 8855378520966094717072) (lf 8523735087)) (node (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 51133398294605) (lf 68726792364093))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 136349643374616) (lf 3288703013) (lf 3288703013)) (lf 43435608825923) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 138554572243056) (lf 1466531) (lf 1466531)) (lf 14027432139) (lf 62129722712109)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 34638576115755) (lf 119311307415701) (lf 1657386792662171728)) (node (node (lf 8338730055520019054755) (lf 1187847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 121510733455517) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 15704580202) (lf 2751782947) (lf 2751782947)) (lf 1597507) (lf 14967070927)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 6644359207)) (node (node (lf 1253401) (lf 3473751) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 7449731143) (lf 130307900350669)) (node (node (lf 2080595991) (lf 3473789) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 16711885001) (lf 1085497268139327664))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 12483436602) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 42336097181763) (lf 14832771233)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 128656283091016) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 3375461) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16577454231) (lf 12396576851988690042896) (lf 69826572574827)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 121510733439131) (lf 25233924152))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 16912621692) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 7181459523)) (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 1679437) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (lf 1515673) (lf 14698569923) (lf 132507192090799)) (node (node (lf 3422904355) (lf 15301910628) (lf 3422904355) (lf 3422904355)) (lf 1564859) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3309861) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 12482723880) (lf 7315234853) (lf 7315234853)) (lf 5302198343) (lf 13134568224772871192612)) (node (node (lf 117108525703317) (lf 3457357) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 68726792478797)) (node (node (lf 6241624093) (lf 3506547) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 990910679573217428) (lf 1657386792527724592)) (node (node (lf 55528894275619) (lf 10201653272) (lf 55528894275619) (lf 55528894275619)) (lf 12819341497) (lf 16980353237) (lf 140204310388959)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 16644104312) (lf 95668720124038) (lf 95668720124038)) (lf 5033746499) (lf 17114587295)) (node (node (lf 1187857) (lf 3326257) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (lf 128106595131529) (lf 196819158614054)) (node (node (lf 10330428896601853558792) (lf 3391835) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163571364) (lf 14966989007) (lf 139104396091621)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 1117012018828214424) (lf 2023635))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 14228267092) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 122060556402848)) (node (node (lf 10109040946669330530323) (lf 3162431) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 32437539397651) (lf 3506533) (lf 32437539397651) (lf 32437539397651)) (lf 1107986675349635222) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 10805829785) (lf 1089576) (lf 10805829785) (lf 10805829785)) (lf 12685058205) (lf 122610245001371) (lf 136905775456441))) (node (node (node (lf 368669) (lf 3522841) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 98966247473176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 15369789603)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 1071986469458690218)) (node (node (lf 120409073868947) (lf 3162479) (lf 120409073868947) (lf 120409073868947)) (lf 16711622837) (lf 51132995510293) (lf 140203773485231)) (node (node (lf 11476967587) (lf 16107217008) (lf 11476967587) (lf 11476967587)) (lf 1564847) (lf 12839492372788973043740) (lf 16980476092))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 15301640232) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 128108474425509)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661834773) (lf 15906480325) (lf 62129722662957)) (node (node (lf 14832345243) (lf 3408249) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 6375923735) (lf 132507192074449)) (node (node (lf 55528894341157) (lf 12080701492) (lf 55528894341157) (lf 55528894341157)) (lf 12819308705) (lf 139103053717709) (lf 140204243271902)))) (node (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061863) (lf 17046757502) (lf 31339370061863) (lf 31339370061863)) (lf 13624713411) (lf 14967087321)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 101715094462613) (lf 3195229) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 16040714443) (lf 139104396091565)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 11658617006051033448476) (lf 1558297154291458122) (lf 1728691))) (node (node (node (lf 1237127) (lf 3522835) (lf 1237127) (lf 1237127)) (node (lf 10994736881380318609451) (lf 15302008932) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 1859683)) (node (node (lf 14161191059) (lf 3309887) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 131955623329876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206375243971) (lf 58830516477995)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 31339638497305) (lf 14027432137) (lf 7449960495)) (node (node (lf 1319065) (lf 12483338298) (lf 1319065) (lf 1319065)) (lf 139100905971885) (lf 999920078253801626) (lf 136905708208312))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 83418980840616371454885892) (lf 3457353) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (lf 6241755205) (lf 1941613)) (node (node (lf 1286173) (lf 3441009) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 1531274456545656852) (lf 1144046262788145326)) (node (node (lf 12013854883) (lf 16912523388) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 16980353243) (lf 139104060407996))) (node (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 16912449576) (lf 12685025453) (lf 12685025453)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 5436465227) (lf 68726792429613)) (node (node (lf 12684861589) (lf 3506553) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 188022797156374) (lf 132507057856689)) (node (node (lf 125905692565667) (lf 13422878792) (lf 125905692565667) (lf 125905692565667)) (lf 12685025441) (lf 6376087631) (lf 1148553160883421374))))))
set_option maxRecDepth 524288 in
private def p2461922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276443c89b902062fa43d389e100aa26a4013802500461ebc4ba897712fe207440988191276265444f885506062e6c08d8791036a218c4018831116e2f6c1e5829b053e1a6c2bb87e4981f02041e5883712b222f243cc8e102062fa43d389e113b203fc01280230f5e25fc40c885502361ebc4be881710f201544d481b510c6200c4188bdb078a31c44da4beb8a5218e25f4c8e113b2040c07f8be913c21ebc1ed8beb1372009c012802312ee25f44098817113e21e418182cf067608346074b1d963a247a5f4c027004a008c3d7897712fe204c40c889f10aa046c62f8be91371317e02a89a9036a218c401883118bd326e3248c9988e21a4a64bc6530f412fa65cd8303137a0b3c1e78be8992b080410b4c938ca61c143424c4d8a06313262fc2dd17b60f145f4c33b041a2fa2493c983124d2dfe16f83a3062d20ee0408811107523864708c5f01fe238419e8c91021e16144e28c0707ae0b745ba8bf111fe204c46d8b7e99231e943df4c8f872a0dba646cc810fc9308e49d899711b1238607f88e113720d443d28c11137a0b4401380250606227c45288131032236c4828c2291c303fc5cb83510f4a008c087802717d62dd416e83d7041a26d4116887b103223845bf4c8b8f3a1b5a644cc791399321e1a687c0990b17f43f44c838e3201c243ec3b90fb1206e40d887c90ef25ec43b4c81976624ba63fc7450fc931f663587cc98f72f345b54c798052009c5d44c71804e008c16e834918e20cc263bc4570d0531d638e878e98e71c643c74c71841a08b2637c1bd187f1c7461f4c6d8f4e0f6c5f54c6b95f222825c7cb8f128531a657c890098cf1cc4632c6410d25318e2388c618c821a5a62fc9b9067e26d25bfc9a30052008c01082170032075418b831b076e2dfc07b4c5d97e2271262dc6410e621a52608c3cf1821316617283e5070d2e5e3d28b9698af1f9c583cb0713293156624884e98a70ac404a4c5190aa313e40c897f0f5d313628287e498970d5c3df4c499316227a623c5fd188b2f4c3f24c4391b631064c58930987f1c7c0384c3d8f5e046c61dc97f187324b442a4c378e761a6a61ac5ed1867114c2b54c31902a25e242cc98310b130be39887e6985b20544bc87ac98570e3c3ec4c2985be0e1a613c081028620cc612c98510b5307e1728c1e984700a40118bf10f7e27145bfc58916fd30863798b68983f0ea41c34c1d903a265460dc7310fc930665da87e8982f15e428787e4982b1cdc3f24c1387720d242034c1185ca0cd2607c22d136930364ca881d12b61da2605c7510a7a1e2a604c45900e1301e3d282dd069a0cd2602c81710f1300e3c9889d132e259a600c44d0ad52ffe391807097fb227440e89950fc92fee2fb87d497f31ec43e68bf792ee2fd64c5898897e7204c4c487cc97e300a4012855c97df0f545804bed902624f25f5c2dd06920cd25f4c9b5004e008c5f3cb9304592e965d2887897b726a44d087af12ea20744ca87e90fce14445ed4bdd8a922f725f2cb7905fd2f8e40e89950fcd2f8626485c297bf17d40384bdd8bb616f25edc7470101229e40d88a697b323fc4098bd792ee1eba5eac3bb00e12f4e5da87ae97a3009c01287b112ee262c44f8302979f20644824bcd8aba2f2e49a896312052f262ae8303120a2f1e49688a4978b262c47f4bc3976623625e0cb2d11452efe3a287e6977b1c5c3eb4bbb8e622ee63d98bb78fce2ed64ba8bb3932e26525d8c693175f2dbc4ba4bad967e1ec25d5c97912f6257a5d4c6410cd92e9e46f8ba592c625f2438c97310e12e8e1a887bc97430db4456c81d11592e7e40e8b9d92ea1ec25cdc2d11733009c0128302972f0d443df4b9390f2205c5c94b958d3e115c2514b9392fa1ec25c8c97f171f121c5c6c81911c12e2e38687d6971311d42bc85110d252e1e4868b8592f6266a5c1c3570f792e06324879296ff2704238848696fb17fc23a857896f70d245bb4b798f622cf659e889e96ef0ee42064b7585ba1e941a6833696e70ee43eb4b7185a20e5417f4b6f932e24ea5b6c4f500e12dae21e866c96d319043354b678f462d962c987be96c71be437d805c96c303ac2b74b5f876a01c25a2c4eb16892d76146823a96b7104c26984af088623944c188cc96b31a1c34284f70e3601c25abc6870d0a13dc22d4b4d8a462d325aac2530db92d4e32186e10d852d4632186e90d812d3e4c38947932e251a5a6c2b501292d2e3d187f69693190c3634b47849a0e325a2c4ed0fa92d0e3cf837b0b792d063a887f6967f24c459ec98b12ed2cee4b18940967303242ad4b3785fe2cd60f486889667055c2de4b31886e19a2597c669165b205c49a4b2b81ae2ca62bd855b164b2c944844b27870e1e643fc4807900e0344402800a964b207447e4b0b801607dc5854b238aa2153c00f4b218bd201c258fc6d70dba0a1c2768070963b26144324b1b90662c6602e8b17900e209a58ac72d0d292c4e40180d1162320040054b0f8cb2132436d4b0d80162c2e02e88011306209238ac71510612c264848b07903a2c164ba87aa8e2b260c47a47138e2a1c4c0384b03898e18642dd4b0185be0e8c1c344c388ee130c2154aff80160204402898510652bf6419808095f71f2457cc81513192bde3c987ad12ce265c4ba4af58846107c36a4af381e215c2578c02d017605cc0ac808300e1) (q (ReplayFast.packedGroup 6 0x26544c487e50f921cac36f878a9b8b1eb43798afa9b870e3c5fc4dc196de261a6dfc8a705fd36f64ca895b932e256a6ddc0f1026536e663887cc9b6f31c43f24db595f61eb26d9cc1d130d36c63988da6926324c45b44daf8e5a19243494b558cb62d526d6c2e5070936ae1e287f89b5307d45b44da7960e1f926d2c72b0fc9368e49f881513361f926d0c75f0da9367e36f86689b3b035c1814bed97da25a26cdc99b1b3325ec49f4d9783ea0bfc5e08b6a9b2b0d3c0984b7b814a028c5bd4d939216262c4b44d6188e210f4592c579164a1562648c0a70142021c4f58063135e358240bc61f102d2ca62388a32902f28dc40b8a4b165217146488a230f56364605280a312ee204c47f89890ab6035c5158349081a0e3c1dc87cd149d363e6368a2a9b1b0294051833d19f9324605180a1026204ac19e80c91b05205e40b8c909b130f143f44d1d871e1f3240bca370bfa171440b8359144524d6238887990f2156a40bc3571456035c2ad88fd1206207440b8909126a1e9451387bb1a3a15e26c3c1f5060d347623280a7014211c451986a1093a28fc2168b2b83ea2ea2594c0ff146e17f42e280a30142361c5158b2b149615ec59489090192035c40e8a2312ea3472595ca370b8a17f46c38a2b01fe36245958a229b13028c050805f135e041c1a980fb0265361e6c38d8911c2292a6c4c0ff0af6242440e89751b11347668e81329b1336240838a23144e362e1a287b09b13028c050808313d604341a581329b0f03fc0648b289b0b21544ba4d8397b2156a6c0c0c901ae0c645154d7f8af6313e62789109afb029c052874b0e0e1e2a6bdc43d0ab135e61c782fe9aef17142e48a3b1aeb184431c4d71948e359639787e48cdf190c3708d64817f290c39480bf1446161c51b80c90c861644519843d18f502fe0648729017e35c43378a4a9ae71cac64c4d719486190c6b7ccb90cd535b63d98b3f0cd535ae2ef87d89acb1cbc6b287e49ad31ebc4ba881d132a359e39d87e49abb190c3354ceb899a170a05fc0bf0dbe290c37487d7149d02fe5218ceb0dd2293c1dc80bf14960e3c064872914560d0c69ecb79060d33ae05f8a4b071e03243948a430c8634f4515834319d60c1a69ec38f1486190c3358933102a263469e430d9a2210f45e640bf871e043c32f8a43014e029402f89af1aba359c36f86e1148e1e3c3ea87b50aca03f407b830d0032006c05f865d0f41359e064866f8e52290c321866e9acb265440e8d63925e19aa6b0c46108f6127a6afc73b0d2535763948a430c86293c3748d3b131a2054499866a8cdf163c2c28a33146e10f45e6866e9a9731a43e74cb195f234ea394ccb114961ca41ab8a2703ea28aa394ca2703ea28ac32f80a50146018c030840d08160ee452787291a96204c4ae893d1486029c0528087010a3574523878b07b61d826aec6e9144e190c3968695043308643b44af995f224ca6a7c34d1a9d32c66588d4a9ab70ea45174d598e761a526abc3490819352e5138d4b03ea0d245154d55887619a26a9c469090d35462c18a329a97289c0fa8a2b03d2352c6a7c2dd062d35361dc8a2a9a970e3c51381f51456262469ec3b91a79352616e831a9a7b34f45214d47885a15ca6a2c6df0fb9350e1dc831c9a83190c375843f0cd134fe238857c9a7b293c69dc6e90f9534e62c78a329a6f279c4d58097019a03545864d358f461e82699c7d5149d34c63218b1b8dc219a2402c9851009221e58d80809023221c257881111d934be36386c309ae12ba696c975103a24ec64c4d2b81a60c02694c0d70ab9349e3d38d2587b61fe2691c4710d2d348636f8b689a3f209402e4d1d867a1ec268dc5fd0c7134661c78cf10f99345e5fb87ae95f72bec4bc4d158f56292a689c0d70ab5344621e86689a1f32e43344d0d86861eba588cbcd0cd1200e4018b109a170f141c784089a131eac683c9751a0b20744848d0388e215e2680c6e90f9133fe3d580d712fe2f3c2ad4cfd87b6102a67dc0d7060133e632186e919ef10f467ac66915f624ca679c7c919e332c44c44cef887a19a45e5855899db08d411c85a10b3e04e409f84ad094e2c32675cbc10cd533a606b81f5067e0c0a673c98311c9339620f84e908c1338e2a485bc97f7338c5ea871d17f5338e3ec87d70bf230fa670c33d071e1032639c54318e52f561de8bd499bf13cc277868299b7336c66ec5f30e421f5266dcbff19ad33660de85f50c6d335e3ea87d70bea2f5266ac4f900e217d43944cd389ea116a668c4f508c1333666487210e463332667ccc90e3e1c74666cb2100e2332e1de87d899931f543eb83bb1641331e19f8cc5808a046a590c5eb1641330e3e78cc1930e259e40e89670f2532fe1ed87fa997b164431d489f87720c6243ac875113d32ee16e833499732cfc3d54cb78f1e0aa43c24cb3938a32cc5f84cb58aba32ce47f8cb1902632be4bb87aa995b30c43d548df92c6237a655c6df0d0532a622b8574994f274437489cc994b1ebc5f88ca3978a25da650c28300e12e3e5c78692993f20744848578993b1f24638cbb3130d2d965b289d898bf207449d869696cb1e9402a89b106a62d925f4c74b169521d64c5887497b72e1c2bc490d92f62432470c7a5189521e6592857890ab265c484481996de24ba34dc69d1911015647089d900aa0d144da405591c2) (ReplayFast.packedGroup 6 0x18d2450c97b11413a063008ab89293262c4a44e7f82e2101a73ec7a30ff139ee4c489769cf306a41c34e778a8618e273ac7090e1601c2739c7130fad39c612583849cdf05b43e6483190620202736c7310ed939ae244848b08221112734c39d0f99399e069839d060139960b68300905b0174494882c9cc718042bc4e618dbe1a2272fc6e30f9538fe71f87669cbb359472dcc711bbd39660de84089caf190455d4805900a002a46ac92911a92c5e15f805d162e2242645cc8b070923464b988d09cab0e3c0648300919f26144674e5387521f5a728c0bb02e603ea0efc1df03ba0e12727c79d0ca6195c12b83849c9b0e3c4c4c98b13121f2a725c27707091c5638a80809c93094c1c24e478bfa1f92722c44b0d05256e1c784049277256c49d4e438a8a1e32720c7691c7f1f2c5fa895c9c7b11543414c83841a03fc1984b1f871a0e140ba8b1e8e371c6c6414e3b8a9217943ec8ce3067316ec1438175168a01c2198c3390f320cc271cc4710f5636142bf4e378c161fa26f7c7911bde1f9a71ac2af04ad2f7e2f98bde9c6714042bc4e318dc61d9a717c7ad175e1a5a716c31b062e05fc07b4e2b87b2042419a4b5796ae38a6018868699df19046774e27931625a43c94b8f808a2e3a621cc43090d314e0208c529c4b1d4c1f387f89c4700b401885709c4307d421e8c949c3f1a743454e1d887a2cbe59787929c370ea43ec4bc183ea2f046d44e19942e0252214c5bd0b7e10a42664e1782ea17025f6c4710f262fb43494831930620c2597cb2f12d92f065e082fe9c2b107c26648198d2620643344d938f26364c2bc4e13805a00c42b949579306255a702c081020a20dc4ac884a9263262c4984ddb85a20bfa64ac55917972f2c3364b4b81fe15f24cac3e506750c2e591830a9283340452149098dbe1f2247fc5db0d75205e3208dda86171aec2ed8a4f0d76204c05380a30b8a28dc31d85930b1e288c5198471121228fc4ca8a4712822d2c34c86930c7e192c32687a50616205c529430b841a2d2c05380a30c76164c511858f146611c44848a3f06161ee447f898b121626642be87e701fe0f1419c48ff91fe26242ac855b0f9210e437d8d3696971cac3988b4b14a5250604289eb127a25044c5896311fe243c2ad857d0192035c07f8a2b16ea0b741a68c95063526562388909147e029c052869d0f1e1e3436f87050e56290c3248995131624f4349499591fe26244a489690ab2156c3e786c30f2610e421881cf04c634da484c43d0ab223fc4c588db090e01145134901932e24242be430b814e0294051863b0b26288c3de830b11fa24044cb897b132a2634702430b935e27ac2ad855901ae10b41858a2a9c231bcc21e8e0f8f9231a42ac4e0d92f62402705c57709112c8e2ef86ba926725ec499430b8d0e0c2c1008b230f4121464bd88509bdf37bc4ce493f8de624fa5bbc98d11bb25ec46e4979814e0294051897712f2262c4bd898913361f243e686df071e1e2c3958b769c130c745154e078c7e1a4a702c7cd1a161f9a701c6d30719380606281589bff1cb43494dfd85ca1e826fdc72b0dad37e61e287e69bef1a4c3968a429beb2cec4874b9f973e24ea5dacbb50fc9379605280a3078a20526f0c73b14852e163c987e5170a25aa49fc7c9131a25ec49f8c669baf1cc43494d918e561f9a35dc813014e1aec6c84dd3814e3646051863a98cb11942bc4c59933a1db44b0c96312c12f1e3d58ca30ab12ec634f8c7696f71c5c05380a50d3a1e3a482c905178e0c025bbcdd70fcd2d8e2388c6496531b846ae49358e62216e238883597b61f9235dc6bb1496018c02f85850bf6163c5198593144628dc51d85c5106a294c300885b106720cc515485b81ae24d241ac6bb1ba520ce05280a306ae2dda2a9c019003a154a35dca3b10261aec3008de314a5209e34f878e903b20d404048018e5637342388bb10f551aee51d89e7012e26ac2e2880114a62ca43d7897712f225d44c5897b132e23fc4c4891712d2266c484859f0b421f943f485790af60a7c2878195082e02c40408833130a216c41388e70d7628dc2f78a4f103a1f243e68a4702c62d8a35dc55b0ab20584269814109620da435d879296532004529833d014a028c6f2897b133637843f448e586862dec51548019b1a2002412c0ff025120062e287af12ea265c4848579100217bc41285911651209651b8d911445200651d8975132e24242bd857912ee262c4b489171312279c04b89ab0b8a293c3e487cd0b3e168426b838f02c609c42838417026a02c402e882518b2260c517880111ca0d9400584b10ca21e4a683cd070f6137ce2388df18af2243c6f7c96312821a4a6f6cd8d0f6537ae395878a9bd30b743d04de78e76369a6f2c9790f55378e3d38cbe9bc30f142054ddf8dc61f226eec01b02ae33aa5a7cb4f0d85376e37986689bb303fc2bf4dc78f921bcc51f48139b8e204c6e9ca4b102f029405183db102b0d442054813902e293c6e385c510261eac4bc8815131a374a6ebc3c50811374e05280a307b60d246e948139456371c2e28817149e1eac4bb88131312375451783d5014a028c68e84089bab0e543e64dd39a3a100a6e8ca431b9f1d2c3c54dcd8e96372e3248a429b931a7c3208a3e902f17bc40b4dc7902e021c04185db0c39207605380a50f5a25d44bb881d1026))) (q (q (ReplayFast.packedGroup 6 0xb4478a4f31822e215c4a2485391be214a797c33f01ae3ba41814f2d8e761f9a795c1f50c8236a463f8f298cda2bf42708b189e4f1c0c02e89549e4b17dc5644f238f5a3c7c4bb4f218c9e389a78fc2d112d13c76108820f15fd3c6e0f486849e3310b478bc6870d060a141024f15872207c417f4f1399ce347a788cc9f12e93c3e2bc868d0fc93c3655e8d65157d3c2e5c387e49e131a743508ae7126a2ad2783c6491be53c161ac87c297471e945d14f0394f22e16324873b17093c064cc87e49dff3bb45664efd8d1a15e277dce27195d3be63248ad29def1cec5694ef587263bce1e48ef1878e221a777c79d06693bb61a087ac9dd7276c52585f715bd3b463d28ed09dd33b5444e4ee78dbe19aa772c7a51db93b8e1678ee181fe0cd276fc13f16193b762c68ed09db7210c41445f993c6294c57185f79d9217e42fb8cd78e26335a76cca3b002e004c00a88f29daf110c00588d69dab19044b34ed385a2389a768c3590f7d3b3e3d187fa9d9b230c4a38ced0d853b2e376896c9d931f543ec83bd0e253b1e1e38e049d8b389c4cc4ec38dbe1f52760c90b1a053afe2e287d49d7b20244744eb99d721eba75dc7ab1d7325dc75bc6411c4d3ad62d0855b1c1a2462759c2450db13ac628b852109413abe1298b1e9d5b03cc755c3b706313aa61a2804504613a9e38d807108b21a22752c2af0566079a751c2531cea1b5a750ce750da925c6049851d0dba25c412a4e9f8a4211ea6acc6491ab13a5674a8e9d95c61ba456d4e9b95c62ba474cc72d0d813a5e0d481589d2b2b8c7148ada9d2702fc51f4e918c821ba43344e298c8619a24ffc9ff15ba1ba456a4c1f805e38a2578c02f005a0c6a50fc65b14370b843d04a178a9619643d04a13835a0432507c4530939282e224849c940f0c6418f82e1040d280e050804c93ff1b8c3798ad293f7276c525807093ef15243298451099215cc36a89710b821c3c57849f394fa2a8c54889af15ad27be2b881810ad527ae171854d0f4127a613a86d692f70064171897a935f0e543798983134f31ac3e549a380da05624cbc02f005a0c7a4c5c6d7130b1a244b7c1d712dd260e0fa8b7092f703ac4b9c31b06320a0c10347c18d421f024b8c6d504f61b724b7c277040925b60f98b68803f275c00f4963938e258a4acc9df12b125464ed8950925b278c496492993a624a248fc9c3123d246e4dd891a922f26cc48b4915939e2452488c9b7122123e64df88f891e7272c479496b879e307a04ac9af012923c64d788f091df26b4477403d805600f2019c9a50065230601088c0809b00ac026404b8056012a023c099008d012604c8048808f00d40234049806a012204ac9a70129005e00b8094802b005404a40138026025200fca13003d258e501801e92b3286c00f4951942e007a496ca1f003d24a6507801e923f27fc00f491b93ee007a48bc9ef003d2456505801e922327cc00f48f993f6007a479ca07003d23c64f5801e91df27a400f408b8116007a044c089003d010e021801e8083010400f403d807a007a019c033003d23064d1801e811b023400f403f807e007a02ec8c100b9002e460800a912f230444b408192520202406c929101923ae49488f891cf24a4475482b92b220aa407c959101d202e4ac880a91a72564469480992e62022455c973115521b64b9886c908725cc421482392e6208a465c98512a123264c2891e918f26144734881930a2202420c985108122de4c188b690ff260c43f48479306211a445c97b111520fe4bd883e90c3262c43048c59316245a457c98b115d21a64cb88689187265c48a4273918609ca0e9c8c303a502de46180b69167230c45948579186215a41ec92d1079066e496819a905f24b4417489b925a246a44cc92d1221144e4b1851289cb258c272441b92c6106a150c96305411e4e4b88792911b25bc3c9488b92d61e4a444c96d0f25144e479851290d323c428944e591de139220dc8c908352186462841a907f231c20d483d9196106a16dc89905b520e644d82da854322341504273911609ca41bc88904e5074e43481d2833721840cd40b7907e02da417c83d016d020641c8080905720dc040405d905e0172414c82900b9203e415805c8017203c005480d901a002a405c80b00152026404800a9d1f13e40384e1d8c86387240cc641103137762a88ddc9c5f19047174e8d8e5a326a61bc649186d38ae1a78e2a8583027416042c3813a0b0a0dac09b0369037601280dc81bf009406f42bf813a0afa0fdc02703f507e601381f8820b00dc08242138072084a221c02908852d6e0148b5a888300a4220444580521112297c09f0a5d011e01180468a63027c29840498046012206dc02501b5334e1ab8b7e99a300c46694b5d8062334223dc04308f511e6021847888bf00c422f404d807a01322a3c0a70a8d03d601680f481f300b407c40f7805a03da07dc02d01f50b3605282cc809700f4025425f84be2d725a6c0431699043601f810c88b700c422d40fd805a03f2105c02f0415085e020821688c300c4230445d80621172231c03108c5081e0178206841300bc1044205805e0812728c02d1ca138562748e1499cb00c46724e8b898e16ea744c3c518ad3a1e31c8633037e165a5c0cdbd0fcd25a64c5896917013a163c385190f1d25364b1894c9cf739ec3d74e838bfa) (ReplayFast.packedGroup 6 0x1ebc837cc1d12e941b620f906b89d211727b4c1e91ed141a659e8eeca0cf200c816c4690af1351e2a485e51a8e40b2832c8d10881418e42f88850ca62c3c36d84c1209207a418280d10286222c03d8fdb83a23f6a830c0d908723bca82fc5d10ba64144779505d8c123bca7ddc1f51f763e527f9c82d110a0e541688ff2a0b70e5444e88a71766264c3f28dd50f961cdc2e885d30df63bca82cc3c70792402c77986e51e9d12a61e383c9072a0b4419f90451cce2dc4180900b1fd620a40f580cb0a56202423384a8a02f2bf43979016a0af13a42e046bd85a2261c456836d05320204415888510be1af2824c6850d121a8422d4c6b98d6375267dc33f19f53fce5b88ff32091415622b8570a0a708943b65051857a1bec3b4504f804a009c182504d813a1db2825c90d0b0141261b981eb0479411e60d8ae6a08b0cfc6958f151631410e74b85c0a08316247e45023a04616ea81fc7050d0540f6402900aa0771a2481cc96f0db540de2a882e90f4112a658c8d1f15fa200c39b84a90a2540d656f864315ad40ce7768aeaa06315ac7e4842d16562b5a372c52d0dca1d9a817c2e70cb61e82816c3411e8e3cf41c78d44a057168426a85a4a05312c42d250278e762b82812c045090d408e0d485c0a013011480450218202201471384190af1407e10a8332a03b05cc05d80f4a03715242f28e130ad615bc67185bb019205cc05d8159083e13a4180809101060e3c26687130fb939961688e64984f0b44180836f06da03440c98c26a033402c80c84db16313d4e1e383c9178a3d4c21a4e658726399280cc7e320161d9c2718b18a02f220411e5015847a0dd2809c1eb060534ae16883931a5540461b982330dad403e1a087af167a3d5a7dec3411f7940361cb87cb04ca0db2805c3c9078e2bf2804cc4d0a1e1222803c0e9030940162c58fc8a00728ac0098017002a246a800c1f30dfe2da2763c50f1d8d3ffe32588089ffb25dc4ba88af17660dbc2ce87e89ff722bc7f840b1831e02c40a14ff99a2e37527fbc47109113fd614d8291045d3fce0c88fbe9fe302b41b98e27052e3f6a7f7c2d1072a37543e584e317423fac0b2816d06de0c0445088b09fdb0b441ca8dd50f96138c43a8feb02d205b47338c5502353fae2ea880f124521d60f88f1504d621d41184fe982da3f9e5bc83009fcb138c2ea89251f7a01727f1c01512213f8600a895097430b445d04fdf8d3a2e8a7eec6530d1127de39d8ade84932b042a48a4b13b62b5c7e9865313ee03bc072856b0dae254422c824900e13f6e35b823c9fb300940118055022d3f5e5008ee513d93f563d68a489fa72b042a4856e9fa302ac2bd4fcf8132027c3d7897712fa312446f8301019215cc21684571f9b122c5184fcb914a30e408b4fc988ae15aa7e3cddb1e2a3f160f58b0c9f8702c42bd4fc188a215aa7dfc2d11e2a0c0440780ad10be050a7decb791e651af6168898d130e228444588ad06de0db40e886bd047a015c0f881431f7703441824fb585a20e547dc8bbf133626644508bf5115e3d5c78a8dd506de17447da88591a3d3ee61688395105620c442f8fb91baa1f2c2e885d31a3e2e8678a8265174222727dcc2d1131a261c45088ad1f6a0dba7dbc0d906093ed61688f5706023ece06881429f6303642ad4faf81a2156a7d6cb3b11113eae2368bda9f5319046cb4fa78c12305a7d2c50f0af12f6e3048bdb18fd3e8e6788dd49f430d04168839512ee25d45fa8c49115e37543e58f331bb63d5c18084e303d6034468f88291012259c42c887f0c9e050c7cfc23d06e510d6418843515f90ce62f287d50fb2152419c4f9d8c862a327cdc731151d3e663ec87d70e462c8221acd1f086a20127cbc26506e53e56323864510093e4e2ad8f9189be15727b6c5110c16259c32386451ed93e3e32986849f1b077412a4ec787923b1a411c0d901a2347c41488031046083c023822c9f170c0c3218c029f1324142ad4f879c4e236c49e8489043a1a5a7c2c6431ac7259c6b14f8385ce0ba44964f81960e1fa27bfc64116d53df621e855c9ef7208c0234f79813202741184f7785260a741144f75934a279c6668a089ee726b404b8ccd14793dc620a8e269edb202c404885f103a050c7b64f6f93b6292c6668ad69edb0a641ba4f6b81a2360a21ac4350ab13da621686889ecf3d6c11e4f658b2a2e5a7b1c2d117813d8621e86709ebf08346ac4f5d8bd6332a7adc64f11153d6632d82490dad3d5e168839301b20c027aac017002601027a9c64d1c4d3d4636184d70d8d3d3e6128881047a0dcc05681429e9b194c38886889e9701142454f498c861bac3614f2983ea19046d487471e5135c638687171ae2290a7a3c1f51e8b2de46ed4f3d83ea19c219cc339077a2f545a284f70b823cf42b94f438e622b9a613c299184d0ce63ec87d5067216f271dcd5d1579335e76485e90bd6335a70bc5e50fb21f5414385491c2638ec70b870d0e4201c40ba817f0b8215cc7a0c51d1c293cfe79b836e9c2f17943ec87d5050e15247098e3b1c2e05fc0388b450b823cf605d8e969c2f0a1c2a485e51c2615bc2b9858909ee1174038841f1c2d3cee32888051e762bf2778c7af12ee25d45e288c5176615642d0859f0fd21f9409e84d30a163bc279dc3c70e861f9a79cc7e71e6f22cc4cf4f35885a1572799c3411e2b)) (q (ReplayFast.packedGroup 6 0x2bf44648f9501a23ebc2ae843f0cca3edc2ec49239d9217d484b47db9a6232046b2468d936e289c1688ebb14ee424478143758d1a280c3ed83751f262baa1bac2d106b60dd44918f529edf0d7c3f34f6d965a22227a9ca4b13b617f43008acd0bbe3dbc19c8e870a523b2456f872f0c861b8444489610ecd3bd601a8039141207d41164d47813e41326a2c0c90b0e15ba5ffc3c716271ce43f347218e422ffa491c3410f5a25dc6248f3305a22e644ba8bb312fa30144b08c410bfa0d6c304860114762c4c8528d471246351439787e70dca3bd419c908121463c9621e8d309deb0d045638a051dea3d1a6a3c3410f5a25f460290a50c0225dc6248f3305a22e644ba8bb312c222bc620802d134a273c4e581f51e8e351c1818393138e3d4c0688f6d0fcd35161a087ad12fa301458990a50bfa180451d835b12463c946a250a59ef207d451e4d458c120d043d6897718923ccc4ba8bb312fa25845e28c410e621f9c8408d45214731241688b9914123d4a840c3410f5a25d45d987e7078a25f460289771892310455d8f4721020e3c84aca5d1eeb06fc1a784069a8b3d1c21e8d7b071e3cf42e28d449e4b0ce479249238c020d043d6897718920b441ad89fd14622aac556833903ea2aa418180d712452c4e2fe860114760d0416887ad12ee31245cc897f187225d45d9897d11be258432f8f730d7e1cbc58985df1eea33343ea89c30dbe1d9c7058529136606fc31c4b1386821eb44ba8bb30c0217f451d86bf0e5e1f9c32f8f730c1225dc6248f3305a22e644bf8c3912fa237c4b08aab140a1b947798e0b201e297c55c81bf0b0e17bc31b4a3b8146029c51d85df0c711afe8198ac913a63332337c1890369144e0bc863c86eb424c559837515ae07d4337909315660dd456b81f5149228544ec82d11dd62b0421e8c1b133624cc70688a11116425479e855d1f6e191432386f716250dd65248a151496276c4ec82d12122333456f8acd1aca1cbc4cd8999133a267c44588af118a3c844b082730ca21b9428990a31de6347c401813f0d7e0dd2851c2d1072604e41b986bf8d7e1692289c52b08da12ac289509d88721202819d0911ba7194c386802f00621a22469c8d31ba53cbe0168031138e17bc2ba48d38146029c409863c8fb72b94573903315ca0d043d6897510aa340c558468d85a20d6c346909d11a62bac52589db0bfa180456685df06723dbc56081f50fb616447978a668fb707d452589db19b218dc31981bf0a7e299c5ea833f01ae1f6c1818713113a2b7c843c64312cd234e1a087ad12ee25f44ba8bb311a6421a84bcec91ce60eec5ef501b8bde1f62469c34105a21eb44bb8c49173225d442a897d180a31042fe847d0c02406c71388d303ea425432286471ef2425c84fc03b006e15f2469c3410f5a25dc1688e2718923d5c3008bc511a63dcc4918f751409248e1a087ad12ee312479982d1173225d45d9897d12c23d4c4918f7b8e5e1f9a7b9cf731471248e30086090c160d043d6897718923ccc1688b9912ea2ecc4be8c0512c222bc5e28f530fce1ce47bd48d381ae344c2ae841509be110c2ec88d31245406e1a087ad12ee3124168835b213e406c55c8abb0bbe30ac7a350a189b23bca80dc5830bde406c31989cb147614fc5ea87d8a13f427c51b89c7199a2ae284fc583203633644e58a3b19b54276572903315cd4266118822d051e0b02819c34113ae291c52289d514220b441ad86011596177c19c8ccd157e2b540fa8f471dda0e3c4bb87db1882312471386df0c8a191c79e843f212d1a36346909920de40ca84ccc1b1332424c1688a4b13b6389c84c9091170a2b7a84dc52f00ba23ea373c5a50b3e04fc09c85c7161909ce1c881f1057a08d43738272a133190456b4fb785a20e4c7db509785a23c547ab830316272c4c68f5095887e1bd479e5093868241c2848cb8b211f0ef466d5081867e34ac1688b991e2a07d47bc830301ae280480590811de51a36572868d21130d045eb468d85a23bb44ba885517661f942bc868d1c4d411e2e385589f2740cc55a897712fa25d4624896111be2ecc7c990470682312478a8ae721122eea846c5870a92176c2dd8635098e13042a350898c022b3c53481bf0bfa31244ee8a4d14320b441e287e31ea62b0c1a785870bb604cc31a80c90a524224180504786823c544ee8a4d14320114695908b208e2eea845cc4d0a1a1222705cd2b008a3c543058609208e1f9c39c882b15fa219c82281b50a5a382c08c50478fc63bcc296876709c23d2a7c9d03312ea2ecc8234f7b903a3dec7c9501b8b06406a843d087185d40560e4823c9f272bf44408c251e660d041688f57184e259c58c8f9305a20bf4068822d0286073480a508792c2421c534834f0b2206fc3f183c518923ccc1a089dd149a28642fe8601159e3d4c56185db210618d456c85291e8e42263b6838f0572100a7a9c60918922f141688f5720323ebc7a9508798923ccc4b08bc518820d044ee8a4d14320b44695860920164064779908115b218045678d13158642162c190838bb615247e4508183ea1bd4181866b01963e5262cc7390576316283fc3990f99407e173901ea0fb0e5c83dc6fb0f95086662d86f304322da2149c293053a08ba83cc26f0f9541de160826b072e1f2a62ccc590fcd41d6082857aa0e719341078694a0e3) (ReplayFast.packedGroup 6 0x403c7d085c91de131660b282d1072a413c5b883010f5a07ac5248b191a3e203c47b887f108a08f403d807f0576316414a8fbf0a5e08bc2e4804520d112a62e28dd4849309cc763839505a212a41a089d9149209243f4899b13322fd44578dd50f9641f41b6836f0dbe1be437986e30466059468f8ad715be21fc32986d70db6147c44581d1047a0a2c3af4ff1921a04f409f888b020a07442c08419100509262548341067e299c5248a1513b20e541ad8ff1113a229c82d8bb313261f946b28dd50f9641f4395873715be171436f86f3215a09245664ff1878e0f242548341067e292450a89d9072a0b447f88ac11836266c4cc899d121a2fd445789611baa1f2c83e90af0ba617443718737101e20b442f884b110a41d42e490b1060941d60689074a1630b440f58225047a1db41b9850101621602857cdd520fa42ae2e985d11de53fc62548341067e292450a89d9072a0b441ad855521562b3460d899b133226744458bf5115e258431f8dd50f9641f42e685cf0dbe1bcc8568d1f101e2b5c39b887f108a42bc18280dd000e3fc2857c1e9044a1a243b684570a562aca856c5cd0b9e3bca855c55506820cfc5338a3b0a92176c06480ef01ca15ac18281e903ea2b5c841845108b225444fd8657215626645fa87cb0dbe1ab434250ab95ae1f946b2872b15be1c4412444a9872a0b447fd8b991e2a12a480887e9133626644868c3117ea22bc3d68dd506de292456090a98ba617442e48d1f0af621640585011a022306c4cd899918622fd43d68dd50b922b02851c9871186167a808c3c71e2a0b445cc83951836266c4cc8c3117ea22bc3d68dd50f96292456085d30ba21b8c7f94f119e221eb27fdc39505a20d6c44e88a7115a2ecc4c989810fd21f946b28dd50f9641f43d6872b0e6e2b7c36f86f913b2285452489f30ca63bcc0b2901089530e541688b990602032451d84a90fd2266c4cc8c3117ea22bc3d68dd506de28545248acd1cca173409f8fc70c96222a254c2d1072a0c040648b7103d63c545cc855506b6306c4cd8999133a30c45fa87ad1baa1f2c50a8a4913e62b342e28e650b9a15d468f880f08ae21fc4228ab31ff612a406e5069827e04e406e4ec795ca0d045228a11072a0b448348abf1dda25dc4ba8c4910aa2ecc1808cfb0af63f442bc87e91d8e1f92834d06906820e547a38ad505a20c0406483751562115c372c5750b8a3fe21bac3411a0d09ce168837504e629fc51389b70dca2e5c2c985850b1e29545398a7101ae180453a85df199a3b2453b8a79087a190c2ae8f87979e22327b9c64311153bd60df86369b2f17bc2ba856f0c7a18dc3cb851709de1eec24985468dcb0b444db8a2712463c0a139c3750dca09ca429c64b1c4d1b96372885315cd3486246841d08b9332657e900b18b1214e4298b96947715242ed856e90a727745268a190b2616142c78a6915862ad467480d70c1618244cd8bff15fa20ac4338853114a2f3c61c8d13198e05a40da485381ae0cfc7ab9045036a14b421c8cc710a63d2a372cd971ee62e5c2c785850b2617f4168860b0c12180451d86e5067e29844d98a5f03ea248c6648a631a42190c7b646e59f0e1cbc85188a3113a22945968961180a2ecc5e78c391652351c77a8bff14c22aec5568afd01ae344c37288c9198e05a42ec50a385a22e64851899b126621dc5948ef5214a298455d8ce91559428e1688b990e5e2ffc3f390a303ea2ca46ed892f06be251c5a950a3941228f45308abb155a2bf48228ce912be1b927c3cf0d214622945e78f8714c626cc4914f87a152248c4e38f87138542a655e8aaf1f0f035c7be4f73972e164c7c3833f1ee53e1e51189b30c02333452f4f73972e163c2c285930bfa18243008a3b0d7e1cbc7c3893d167631244ce8f730fcd3e1e7c38ccd1936270a7c3cc9b15553dce32f8f730d7e0b447c385df199a1f644d989c7071e33ea7c3c2d117323c5452f8aab1572281469580d70c9211c477983030a5a3e1a853c6431eda2ca2851cf0d210207d4848c38f1bb542068408d6b1591420649187d90bbe272a786c9cf12462b4a6cbc2d1148e275c4918add172e164c2c2858f14ca2afc558833f0c022b2c2ef8ccd0fb22b541c786431b2d3c2639d8ec50fcd33a602280d7067e0b4470688511142222c2ae8117060634ac78a8439082a04047e2468d8bea1f62139c37505a21a341398ce915b207d45cb85930b0a163c5348ac3212e2ad2674cf09174509ce1688ebb21024244786899b133a267c49988a112c22e5c2c9858519d21cbc1398b291a8e27345568a0914c21b9419f8d2b10523d6c486857b11160404328880899d32b4c5318ce915792ca60fa8b289e1b0b446b28ad3155e2e5c0fa85930b0a298c84b8f0ca1233aec16890a31336228485390911245429e45082d1139e07d45cb85930b0a26cc4e3833f1b39428e16887e91bca248c4e189cf03ea2e5c2c985851366271c84bc33f01ae2f2621e8bc8a103420460d50918616234c2c98585144628dc6158cfaa103266c4868f931d760b445c2904d9a062aba7c9d0330e1a0c2c3ea4ebb8b1e2e5a346cae713ae291c4918add05a22e121bac37514fe29ec53e8ebb0d193d4e47a852e9d7727c44db89b5144e289453f82d106b6182c304860114ea333419c8a7714e61eac4bb8975178a31247138bb317fe)))) (q (q (ReplayFast.packedGroup 6 0x42ac8578c690869214616883950a5629745008aa90c0201147f6898d131e261c42888a111ba25845d98e0a900f0b441ca88a1209e38343f18767189a402c82f88071c8241441128fb71631201e26c85588a5b14a431944e58a5a1392217cfeb0c0a3bca14cc07914222754522842f172e164c2c28a65157e0cfc1ca82d1053226344c388a1115a2ecc5b883011e2a0db41b787e7177e07ac068880685330e541688dd50f9617442e98ba1105a2c644a989af0e02260c44e88ad17660db41b787e7177e064c14c8afc935f0b444cf88a11eb60c040688fc6933f22c44cd8fe4900f064c14c881d010220244428f66885f29144ea8a1100f20e5416883c9078e2e5c2c985850b1e299455f8ab119f6035c3048ce9114a20c44c68c3910c6375466385d3036901e61ca82d1172e164c2c2858f133e14ac21787e913362664450890d17ea22bc8278dd50f9641f41b6836f0df21b8c0b2880f10be01e419f8a5d0b9242d203cc2d1072a413c0b2882d110a20a45b8830103d602b411e807b00f23efc40485c9205a2aa2217c2d1072a14ac217833f13da26c452e90b314b510be16883950a561ea40118db3085d14ae04d8a21146a3154518442f872a1f2c37c907d1baa26bc21788070a55008e012802316ca2e647e589b0900f37542e483950f9641f421786f90792203c4038867006e00d44f681b50af6307608c8bc390ae244a295ca5d1402271455488291de6011446887370a561f945e18e6a933f0e541688a1113aa29145328abf156233ec674889d12ce266c42a8f0e900f0e546ea87cb20fa1b8c21786f9078e42ac82d87371fe63cdc3f2442f9cca307444e424984e60e541248ff11f3e276450a8a49100e267c300842f067e299c2c8858715662b04305860917c73cfc4c386bd17c53cfe1ca82d11baa41f42e985d1101e2c6442f8afd17fe266c4cc890d115e0dbc0588d3e885f3e7c4cf8a49142a27641ca82d11e7e26344c388a1115a2ecc4f98b7106020dbc5ff8bbf158207ac0c9842f15f93cfe7cf8f3f133f292450a89d90fc618044cf833f14ce16442c38ab315821824857898d131e38344b0905120be1564830855a96ef0364779499f8fc6292450a89d9072a0b444cf898d131e261c4508961115a2dc41808f1503d62ddc5608cfb1eae299c2c88ab30c1241625bbc60916ed267e5248a1513b2267c664c609215d315606b8cfb18aa331a4cfca4913b22b042c185871566299c0228fec900f201c4cf86011fe23e7c5248a150bfa0e541688acd0c1618246648987115a2ecc1b787e7026a1af45ee8ac099932b3419f8a67037e292450a89d9072a37543e5907d0b8a1be437986e30c6a2b5c56f85291fa6174c58c8cc8933f201c7f88f9f149228544ec839505a23ed430286070b3a26344c388a1115a2ecc5b88f1506da2ffc3f381eb202d16763038605072a0b446ea907d0b3a17342e7836f163222cc57e899f17fd3ed67f88f9f149228544ec839505a22b347da898d130e22844f983011582032451d4fb59fe23e7c79fca49142a27641ca8dd50f963fbc37c85d313e62274718c60b072a0b447da8fbf1e7e2ffa4f9c39505a222b45d9836f17fe2efc0c98fb8900f3fc47cf89f31ff6263445086011fe23e7c19f8a671ff6261c456898f12c226340df87e3149228544ec85fd072a0b44566860920ba38c44b388070ece1be437d8ef320a63eda403ca151492402c5668e0d078e0f244ec82d10a5218d42f085dd13f6097485b84d92162157c7ad8651100d42de7d88ef2a1633094168805909b2157c0688f4f028607441b94e319582176c718505d949228544ec85c520be38c631a85291c622b5c37987669c633f4c7188ade9ff7292450a89d9072a37543e5907d0de61b8c56f90b720ba2b5a4f9cff11f3e292450a89d9072a0d6c4f98ffb114e264c6ea87cb20fa1b8c85890b7959a181485650b195be41762e28a49142a27642fe8fd30c1242aa7e9cac11fa6338c841901d037e42327fdcf9f072a2dc40f58ffb130e180445682d10602032478a83c70792292450a89d9159a28ec5608f5701a2182480589671e9e193c4024ffb9e2a292450a89d9072a37543e58e650df241727cfc39505a20d043d6897712fa25d45fa8c49115e25845d98dd50f9641f417f8bff0df21b8c0f58c2f1cca0b441ca904f0fc6351c68f8ff310fe16747cf4ff1872a0b445728a1113aa29141a08f471dda3ef44bb897517ea31244578bb31baa1f2c73284e3105a254c3808c591fcb0db435987e698b325dc5fa8dd5072a1f2c2718c49068239941e483c71de618147d08fe490ef30c4776424984e60e5416882492162424c4ec8a1514923fec3f4899b133221dc450890d18622fd44578dd50f9641f41b6836f0df21b8c0b28b191a3e212442c8c59067e3fc485ac0b10af53fee8498a49142a27647fd833f14ce16442c38ab3158242ce60d899b133224345fa90118af211b48574ffba1260e541688ffb16e20c040f590110b06161c5598a67008a2ddc39b852b08da1f945e1848896ef0f1c1e48a49142a402c217c81d149228544ec83950b06161c5598a670196411440486f90a5a10bc3e58b771e9542c61ca8ae51422275452283411e8e3bb47de897712ea2fd46248bb31baa1f2c3f487e51cca138c779882d0e82254c3804ec7878e0f241a08fbd1dda) (q (ReplayFast.packedGroup 6 0x29825e8c96917ad21de1e28393072221dc50c8a4d13ba2e8406b8eed12ee25d44bf8bc5176630e468985c5182e2f4463f4c179f223bca5e8c5fd0c6618dc2a281b3198e2ad214cc2990e3521de5e88876853306f414c4bd186820b4475c487791a60d841c8839317a217f45de89cd1412273c51e8f0d199e336461f8ac70fbe18142e28ef3094e168c43b891897c70b2c2044bd186821eb41b083c512ee23143ec85c50bbe1684563871713962f42139c02304e6276c5258aeb17f62b02403c0b901e909ce011834104e6201c5618c171e8e2f8c55d4c1795860d041c9839106be2f8c55d87ad12ee25244e38a37138a280451a87e3199e248c55c8abd0c0a3d247794be3946e0d048198f231579201e1a08807172a1eb41a082d112ee31245f18300900f0d041e383c9078a0e3c1c98391100e07d43d6897720360b44624830317c7032451d88358c022b3a403c38f100e0d043b1901b149a293c56c8ba1021e012c4288ab5008a1eb44be897512fe301446f8bb31872422c415808110ce22540da82c102360bf47544273804609cc4d68097149a2fec51a427386820f1401182731e8e20d45618a37138e2aec38b908f17a31f7c5ef82cb081218bc3c58b818e56311241ac3c500460d6c41a8b95170229a40df834f081609fc1e185f101de18f431b8a3b025a14f4084861c97030d044ee8a1917012e5679788d317f520d61e282d1100e20d45ca901b17433dd45344b9586822e063d6834105a225dc4ba8c4910aa2ecc17f8b778fca07ac2874b6585961e2a428c5451729143e2bd85792042143c805427386820b441c78807106a30b4139483586822f42403ca192036280214cc4090f0218f2139c3410f5a266c3f2891906c20e441c982730e8a2142139c3c5071e09cc84a8391078e0f241c9899b071e0a644cd8d66853325d442a897718820a647958d03100d09ce1a087ad133624641b08391072609cc41a8851a0563bca41ac99b18fd201e5678ad921062ad214cc8d3210109ce1c9838f06820f1c1e482d104e6402c4158867036a0a640648807158628dc4e38ccf1571201e0e88a3b0fb22b3a14cc97f187225d442a897718920c0c08a81eb204109ce4ba8855182d07462f785db159d008e139800514f6008c0e8829914fa30bc2aa89b5144a0e54168899b133222845fa88af1baa1f2c83e836d06de17242e885d30dbe1bcc371823314ea203c4168a7720c629e214cc1d113e228941ca82d10532201c4c68987114222b45d9836d06de2ffc3f38bbf03261cbc57e8c251102099c1828fb701a218040a1480793e226d4512839505a2375483e85d10ba62c6465688b113360dbc5ff8bbf03262bf22cec0d71a1a2cf4180429983a226d4512839505a21fa44cd8999121a2fd44578dd520fa42a41b741d193e226d4512859d03a1099e0e18261047907464f889b5144a0e5416887e913362664450890d17ea22bc6ea87cb20fa0db41b781650df21bcc7f5880f105a20a409f884510de222c0e881f910122dc4182841920d2044c2bf402394f627c44da8a25072a0b440118b970b2616142c78a5514e629c406b90b30fc61824857898d1c1a2284689830521561bec1338e4080f31cdc2368834804729ec4f889b5144a29f403c8023053229cc3d5897717ea332214cc9f1136a2894168858714aa18241a18d0d12ee25f45fa8c4912c2375483e8e672031008e3f185fd14f627c44da8a25072a008c1a18a550c12180453a829914e633c4857452b860a3ecc1b94299837e29ec2ed86350a5238fc53d86f30dc629dc53c90832119008e0118d1713e226d45128cc88047345c4f889b5144a0e546ea87cb20fa1be4011842e80f329f453d89f1136a2894295829914e601e41a18a550b2229c43d5897712ea2fd442a901080f30e543d7897712ea2fd45d98dd50f9641f403c87e48533161c14c834314a914ae53e8a7b05320d0c2958db313e228944da905b07920e541688dd50f9641f485785d10ba61bcc39b8b19105a1f94424886f1336243483a888b060a1af60e381f88a5729ec6d98a7d14f60a641a1839505a237543e5907d0dbe1be437986e314ee29e439887e513361af4450852a8d7b1f944ce8961133223144cd890d078e0f244f889b5144a173c58c884911220afc856876d0a0213fc2c085a5027e0412295c65314e626d45128a751fd6420c0b686ad1e360c1214ccd1713e226d451283951baa1f2c83e8c4500f31be439b8ef300471eb459e8e64800b09cc16882490f5201e414c8807172e164c2c2858f000a26c419f8022800b0b441ca852b000a0cfc4f68a5d14b61824305860117c5001616883950a5621443048005131a261c45088ad176633ec1b787e713da064c30086bc800b0e541688dd5000a17242e885d3113a33ec4f68e3093e73eec57e459d8b3a2664617459d872a0b445fa88af1baa1f2c83e859d06de1be40b28fea800b37542e9907d0ba220b444283950f961b8c2e482d1115a2ecc4f9836d17fe001411e49af8e622e046a34807853201e41ca82d10fc62e5c2c985850b1e14ac4d7833f14ba27b44d88609215e26344c789871c1a25845d9905f20a2201c2ad86f916ed26be16883950a561ea401188510c1226bc45288a71872264c8578037006a27b406b8116935f0f1c1e4839505a233ec7ab8b7106023c544f681eb01a2) (ReplayFast.packedGroup 6 0xe543b182d11dda3ef44bb897d12ea2fd462488df176637543e5904f1a562dc418084e303d6032c617804511aa1f9484588eb0a922ef2475c2d1072a3bb44bb8c49060203245fa8dd50f96138c2e2904f12fa237c7de85731f9e10b4779803b090d235602290090e761c044a988d511d614c47354c2f946227f4779842f18fd0a6619c8395078a0a643728891985e3bc47a38f0c8dcb008c4698339072a0f1c3b1810f067e012c60b86e51bca08b619f839505a2228c44e88a7180a22b44c989811baa1f2c27187ad13b229245598ad7008a07d469d86ff045a08c483b888f112221fc58c8165202a0dca6f2c395067e0b444c1904f1e2a2b5c5048a3d155a1eb44e5cc5906e91b9637289cb0b8a26346ea4c1795823d1c55d49cb867e228461889830f5a2b5a372c545067e234c1ca8c170c6618f42fe81bd03721b94451889d114e2cb45d9899313021f943e5872b0dbe1e2c16587ad00e240c4507854b1d3d1b962fe8c17067e0e5416889830602032451d856f0f361874292851d1d422e14569429980460ce41e286e5212a272c6f28ef11e1a1eb44bb8bf5189237542e282989e1b3dd45334ef1867a0d0420381bf14cd0a661688395078a305c14c8b71060207a40648a3b0ade1e6c3428e0b037e10243c1863c9c17299c52f860106e937967ba8a5a982f00b4018857493971a7c2a288d310a200ac0258299037e1e3c31e82cb0be217b403846e586720cfc4e5802d0062276c37289c69397008c469810f00960ce44e588a7132637542e283950f961b7c2878981067e305c0228395114e264c3e58dd51302229461c889d10aa0cfc7ec8eed142a292443a8db39fda2df48564ce9914e26047768a49067e229461c8fd9008a138c6638169036a219443a8b18982f1eb4559450f91a6151434f84a10c7a1e3c3c2850f0a4606e416482cb002a08124e5c02311a6043c025833f06720e541688e6716e2413c78a830103d207ac06480cb13962e8451d8bbd867e0e545de898712ea37543e587ad09c628545248ab31f563bca5dec2d110aa259c5de8045182e31563008d02982f0cfc5668a391a2e3fb25decaab146227f43258b7d20790a66469871b0be20a625d0c33f158228d45008aa913bf01143d7897712fa25d462c8bf511be2ecc3f28dd51fda402485649cb91a60f241e285450d3e21442508a351402143c36f87050e360a643e58abd0bc206f42e2898d130e2ae431d888b11862ecc2fe864f0b3e1f942858f3a8a1f1e3c3c286850592148c32987608673008c168827306720ef4561850f071e2e5c2c9858f14d22ad406b8cfb114a2f3c2ae843d1fbe2b62287c339077a2b0c1a88a4f13ba277c5268a19078a2e842038405036606f41658071099e035c5cb858f156a33a4663899b109e31248228f0f20150ef62c28b9686730b442878339172e164c1c78de5077a26cc5d18cfb0d3a22744b38641139d0ef61de83bb17be30fc3ea43398a1e0b446d98b970b0a28dc4e38ccf1d920ce2287c2d10a1e2e5c2c78593078a37945de89cb139e26cc4e181f5212d272e4e58e0b0fbd272e61f81bd06a2101a287cb970b0a28dc4e38ccf12460ce655c89cb157909ce01182d104e6305c1c78339143229344ee8aeb06823bb44bb89751892215417f830103d603242878ac30b3a03445348591037e0d3c5018ab5025203fc2bd857d0c1211a481e450f9dda25d45d9897d11be25dc6248fbd0682161c5348d2b1e190ce61c782d10a1e0ce45608c551de22b5a774cee919f53bc60fa8a4b13b6248c56f864312ce24bc44e8cfb14ce16445b58ab298ab292c4ed8ccd20662b344e58ade8673292c4ed82d106b63bac19c8acd139718045c2450f871e0b441a08eed1f7a3d1c4bb8975189221545cc82ff060207ac287900f01ae03444e58a09139e28f451f8a6107762f542c881bf17be133c2a18aad0c72347c2fe90669397143c38b834105a20e3c776897718920c04068900f05fe07ac5cc8bc51f7a0f1c1e483bb0faa17142ef86bb17be26944d689cb1de2181421a4877813e02647e6450f871e0d041688eed12ee312417f81eb173225d45d988551e8e0d6c62a8abb1412273c51e8a3f0b0e0ce453088770a1e1f9262acdb318a93c6e30287e49b6717bc2f985df0d76271c5ea4c17878a36cc50c8a4d13ba2bac5d083411dda3ef44bb897d12ea2f1462488df176634ac7868ac301ae344c60b8f0f8c1231fa786c9dd149a28642c18ab5008a38fe2388489090e31348504db3878a0b4471f8f0d1b662b02786c5ef1dd61f7c36f871715ae07d47c24e3f9c7e0f143ec862d0bbe1aec2e2840905962f7c7ba8cff1365382e3168e0a9c771b7c3838e3a9c7f0f143ec85ef0c5a177c35d89c71c1710245fec2cb17bd21de3008ac684e70f1401182d104e621dc4ed8a4b15d636cc1c78bd50be6150c38e86330c7a17f41ff81bf0f16299c3958bfd19f536ce7ba8a6701ae0cfc52589db12462b7c5de8ad703ea3e2a43bc3c505a20d6c1a08877071e16746d98a4f14d201360df834f081609fc1e1818302fe18f40998545009936ce1688341071e16747a38e0b11a6273c53083bb1b6606fc5ef8e318a8618f2705c8d305a20d041c7859d18aa17cc6d9cbd5005600b44d98cc9837e0d3c0994c558e2e1f5243bc341078a0b4443b8f470b3a2e845de8c2f9eea))) (q (q (ReplayFast.packedGroup 6 0x15bc2b8818318110a667568b5e845b192458a41d1867e0b442a2822d03a2035c14c81f5060622744528bb3179e1fa42fe8633067317142ad429991a62b5c56c89cf1dda25d45d987e90fce17f4395863319b22f7c61f8b6483a31514469833f03a22b0c56089c7157607d43d6897712ea31045d98e3b0fd21f9c2fe872b0c662ff43c541d18a8a0cfc16882991e2a34ac19c837503a2406c50c437591a62b644e785ef0fbe31bc31e4339871e376c0fa8b9515b10a6644e88a7176626043f48eed0bfa2bac2f7863283a315145cc901b149a2bac776897712ea31045d987e90fce2efc2fe863303a2181c794422d8a8a234c34f8851094610b40188455045a2bac56180d71dda25dc4ba8bc5176615843f485c50bfa18ca116c71717aa1f7c5fe878e809b0ce41ca87c5078e0f241e280230ec60b441ad8299009a08b41ba89d913b6292c50a8a4915ae07d42178db30b22161c0df834f14062acc560840b087a09fc16483c302fe04a407f8109020e11b4241892f113a13f44f9866c885f1d8c1ba8ad7072a0b4477489de86eb0e545bb8eed1f7a27345048a3d18b23b1c4ef8374845b0d6c3e283c5045a276c525842f14ce16442c381bf069e280c560840b04fe0b241e1818302fe04a407f8109020e11b44c38dd50b922b34241853d0c1e3a1a241c015002e00fa236cab310aa34fa217ca4913b20e541e482d1067e10bc06b8cfb113a229445388ad179e30e44c98dd50f9617242e885d30dbe305c5598045198e045c0da886310ca216458c80b11f2d10be19f8a49142a27641ca83c707920b44560858315660114217898d130e228446e890d115a2ecc5b88f15060234ac0f580c90196315456685490bb615cc216846d090631348058ef31e9e2014268864f107d11b6234846d207910be022833f149228544ec8395078e0f241688dd50f9610bc44e88a5115a215461c850f198e04640698c5509c617547f5891d04ca216405883728a1f05a40da88631062119e3048890885f0e543e58dd5067e0b441808d2b0196119a116c3c707923bb41168e3f06eb3bb44bb8c4905a20e548278fbd0a1e0dd42c38a351402272c55443758a1e3bb44bb8bf51baa0e543e584e318920d0473282d1209e3ef44f68a2114b610bc1ba450f8b22160c52e422d872a3bb44bb8bf50f961b7c1688c49209e25d45d98fbd0682167446a85450b061a7c3c28a3514021cac62c87e4809b143c011835b06721f1414c88d3072a0f14116804d1b6508b62878339004608b4372450f80460d6c19c87c50532234c1e2850f10ea01345334875867237941a0850f06b60ce43e28299078a21d450189531a2e23aa5d0c1bf0265254e52e834f037e102c099827f12a523ae1a08b7911d5254e0bf83c291d737541ca87cb09c60d04168904f1e2a0c0473280c914761eb44ba8bb3185e3324705487580460d6c3e288d3072a0b442a28ce9131a22845b8830103d2032443a8a5d069e06fc205863d04fe060c1e148758d3e214422b802b0aea1a2c2f8871a8a1f0ce44698395078e0f24168810f067e012c43a859d01ae33ec50a8a49113a229445388551872264c6ea850f0b8a174c5598cc7036606d431b88630bfa20c4448c46d0af121d6011833911a6043c025833f072a0b444488ac110a22acc43a898d1142243418080c914763154566487591a6043c0258ac110a229244ec88eb113a21541ca87cb11a6043c0258ac110a22acc0228a49142a276419f887512a523ae6ea83950f96138c19f82d11a562dc478a830103d63fac06585991779224601183391122235646a8fbd138a2e82448c8d3021e012c19f8d170a1f0e540118dd50f96171436f850e85330ce41ca802305a20a644488e6b067e16744758ee915ad39ae1e28f0d078e0f247768e3f9cd6164471f4e6b92ee2fd46ea85c905a20e54624904f13da28847d048eb872a0f24168833f0b3a035c67d889d114a229c5e789931baa1f2c2e886df11d6305e5d98a49142a197c23e85450d3e1e14395855d12ce1f9420a84430c12233c805489185320ce41ca83c50046305c448822d872a0f1c3b182d1067e167467d89d9142a292456b889d114e08b45d989930a8a37543e585c50ba2174c37f86331de617f463f4c1785320f1460b8f0d067237966f28e3f86820e541e383c905a21eb44bb897d1f7a403c5fa8c49115e237c6ea87cb209e0c042e485d10aae389c43b8fbf1fe61adc1b94de586820ce468b8ce98046234c2a283951baa1f2c2e286df0c7a06fc025850e982f0a6419c83950792008c168810f067e167406b8cfb1496229c02589931baa1f2c2e286df0a1e23ae6748ab285330ce41ca80230ec60a6447589df1b66161c5608341182d36ce5338a6116ef0d047a349df872a0f1c168833f182e160c1168983209e3c5456b8a09147a277c55648eb878a23ac84a8f0d0b0e160c7768fbd13da26c451089cb14b523ae168833f11d62b0451a8a01138a3bb47de8c5912ee25d4624885517662ddc5b848eb867e0e542c188d51566011447588a713261f2c43a88a71326227442a8a49142a27644a9cdd5008a0cfc6d948eb808a292450a89d9067e0e541688d2b1e2a0c04065895311d637524a9c3951e2a292450a89d908ce1f2c475c98d130e23745d98e3e88cf3c545248a1513b2138c7e38ef308ce2f6a46ac33f0cbe) (ReplayFast.packedGroup 6 0x388c4bb897517ea08c44e38f95139e0c244ac8fa18f922f1471386610ab10c26008800f001a32fc4a881a3067a388c4ba8231138e0b3c7de87d7071e0c2448d834f1f413ef62e28707067a388c4ba82cf12ee2fd47ca89cf210e274a7cac79d00620044007800d005e1a2436f87170f922562711c011001e003465f87af12a108c6008800f001a08c42f7895884632ecc2e28011001e003465f895103460cf43ce8031005e1ebc4bb8bf50f921b7c34489cf0dd224a47118f9504621f927cac8c30f3a1cac3f186d5094a1714008800f001a176c2cf88f29c470044007800d0fd208c62ed860111e5068e008800f001a32fc4a8879f0f3a00c4016802f05ba246c11889631c4615cc2e281a313c63e544ac87ab12ee25d45fa8bb30f921f346ea86df071e23e434489cf0dd224a47de83c506fe37ec3f34fbd8c5a101a7cac00f002200341188f9712c5068e1ed802d001a00440078cbf12a20b7448d8799059e00ac3fc87fb0ea61d443a5809513a619240d181ad0252245c4b38343173935b61a081f50c8635b2118c011001e003465f895105ba246c1188c1f868226da118c00f001a004416e891b1f7225dc6248bf5059e1e74018802f122208c41c782ff03ea273c34486df0e2e1f2c4ac4231801e003400882dd12363ee44bb897d180a307c488823112fe30e462482cf081a06cc7ca891701ae331c181891f03ea1a7c4e74f95801e003400882dd12363ee44bb897d180a307c4888fbb046331245fa8bc50022003c00682cf0f3a26b44d28031004200bc15c877f0d12273c0fa82ff060608c41c780d701a203643eb895910a2389c06f86451f2a200c4108d1f008e17446bd4c1f801e003400882dd12363ee44bb8c49059e1e74016802b183e273c48881f505fe0c0c1c780d7136606fc203832902513eee0df840c9f730044007800d197e3ede3d589509f6b07d46b64fab835e06a41c44fa18b3a245a7cbc79f006200b42f785729f231c143444f858c8a191c4014bc983ea2f227bac011001e00345958910997f1e641678011001e00347c28f91138e0b7448d8f97122e035c65f89cf1f56275c7d087bb0b1e270c21e855d120e229c7ba83029f43035c008800f001a1a8c4e1891103ea3ecc1814cbf801e003400882dd12363e444e38f97122e32fc4ac82cf0f3a00c401786870d42270c4888fb31f4233ea5e1cbc3022d3ece238804501ae228c44e88a511be21545e78c390912340c2ad8cc70a5217f42e281b30c713eae007800d00220b7448d8f91138e3e5c48b80d7197e25647c282cf0de63eac4d3c9a706013eae0068011001e32fc4ac82dd12363e861ca8f9f85ca23e27cbc3590b261e643df4f918f3e16147114f8b8ff6278a7c2cf5b067a00b40158f8513663d9e2c98ba0997f1e64167879f0022003c0068cbf1c261f543ec89c7071e0d443de87bf0b26163c48b89c305ba246c7b38f85867e26da7b3c0d70022003c0068c17060210f445189cf16761a74386801f1d1a274a65fc011001e00342e285ef0bbe271c4798cbf1f0a273c3208011001e00341a98f67122d3e163cc879d006200440078069001a00bc82486870d421a7438689c3003e274c23886490e5a37c42fe860113c60c843fd4cbf8bde271c0068011001e177c47985c50f320b3c3ce8069005e1efc2c9858f0c3e245c4e18cbf139e41243e9870d132e274c48d86491f0e344a65fc7991ac2180465f89e29eeb07d44884f67859e22345e78d131eb70b744dd4f4f8f323d261ea87fa9e7f17f43fd4f3b8c82325279bc003003d3cbe06c8f2b887e3c3621b8b0c9de31b7c3798689139d3ba63248df09d8f14742e04e8f8f320c6418b87d70fb203b41428e8e9cd707dc6ae4e3f8e221c3c0384e3b81e20c62705c57d1bea1a5a6f2c471008a1a5c611cc23091136ce35184a29b2f11cc23a8afe99d30efc1e0807096db1f5c3ea83bf07822db2650c7d70faa1a140c18ca099b3385c2f287d90faa0ec41d984f700e131be2be8c599c4e242a617c98d0f95305e06b89050ab930262a284a097fb107423d4bbd8a8a18f25cac9330cd12d7e1c3827907192c5e3b38b1597561eb2585c19d0c69280614a81c9047527ce49988a113bf19ac4e5c79105fd254e2f787d50fb20a1c4a9807109e6264e1fe863c92a705ec0bf8d96927f0f941c2493b89a61102475c64705a6222a448c1ef161521461cd82198dfe1f2a06fc64705a6389a001c6f30c821cc410c87e70fca066442888910d26206449f893d1286366401484df18822fd461c895f16d21f2c6a387670ed205bc136882d1052017468f8c4d112a210c47d8831057e14bc0018037006a00e46d48225087a037c71781171fae2852448c73104321f9c42883c50fca1904379889112be25744998d9918622fd45b4866918f2316c3e487cb041a137c0b7826d10ea1eac4458a49059e0bd451487a511ab0d341994875807621d2448c73104321f94286847100761f9c42881990c821bcc6a38767106223d44488669165a263c3e484db0a5d224628684d90a5d086639886410de6266c4cc899d126636645fa896116d219a463c8c5b04321f243e58d470ed209b426f828f02de2c5a43acb190ac1214639886f305360a4462d893b0ed120fe1ca85c91f111b961aa8b7e8ac31434287c19915f911b6234857c885f032c16a830086eb)) (q (ReplayFast.packedGroup 6 0x1a603289db06a2003c03289db00d2049435089c300ce374c4e987a503460cdc07f864908e237fc6fa857c824b0ac410b406980ca276c3d281a3001e00341a88333066a1efc10b808f054a102c092810c80cf003c006801100ca276c65f891b0f4a068c033803100d200bc4ac8e0713c63d6c00f832112221cc400288f906a20f3c199820d042e024c15982ab1c9a1a243938c970dba0e342dc84ca9c9b18fc34a83851c9a24f27adc0651fbe276a703c3db001e01944ed87a503460d4419987f90566085a110c34f037e100a032c011001e00344888f5b006200bc857891b00ca1eb44eb897712fa2cec11090731f2218fc329869313a6381c345869f1f9d381e4a48bf50022003c00686df0e2e25643e48e7b0d820e6c1ce84171c0d3e46008800f001a24447ad90af12361eb44be8b3b044241cc03289d712ee25245fa8031005e1a243438f910dbe1c5c34f89d312b2270c32487c91cf61a4c360839b073a11ac703c4d52105088603289d70e5608847c889d30e76349c4f142218e561e5432989d30e76422a032d0a9211a381c1ed8011001e00344888f5b0f5a25f459d90a90346019431f8695041a0ccc19d834f1426378a032c0651c0e0044007800d12223d6c857891b0f5a25f459d907307b625844bb90a9006200bc34486df0ed20aec7df89591ba6274c32490b080cb381c008800f001a24447ad90af12361eb44be8b3b20e60f6c4bf8c3912c225dc4a490a90346019447c90970ed20ae415e82bb04421e8485886491252374c4ac8e7b071e10241c387fb037216d40ad50b1834626b44d28021001a1a4c34a8e27041a0b54199833b069e04340c38d96844341cc0d189a50022003c010800d0c7e194c349869513a6083411086c30d820ccc19d8a01082e0d3c07f88831012245c0658116a12f0044007800d0dbe0c8472989589cc30e3c1d48ddb137d381e008800f001a24447ad90af12361eb44ba8bb312fa2cec4b08763135a2694018802f13c61cc40028bbb0fca0664730909707962c5c45f86df01021a242868e069cc30044007800d122200c4017829b05761a543b4863f1cc142a63b1800f001a0044857891b12223d6c018802f0f2a1e9c34489e30dbe1cc43d9897517662c5c00290a8a15f068c016802f06920c6a7adc1a3067a0d047ad50a98e62425c15d8769214332b44af5097935a26943f38c4d0fca42560cc8c0e904b270c016802b0b2e11c40df88250af9423e0dc8634a11b1cac398908b9a4a278a843c72d0ed1420e4d689a5004220a4404908185aa389a83dc6410cd141de28085309f2300c40178f9086430044007800d064141d60d98d1a86431b8c37983211252194c4e750698b921f3276dcedb01b5419e2e4855aa0c71a442bc50618bfa340a82fc0d1016d4176128838ca0b721b40fc50598a1a1a4a829c2ab0dad413e12883e707193f160f88fc48a5b25d442a897d11be11c468184810bfa14b2822c8050ac1241606b89051a253b0e7618668a07b1a8c79b49b393663fee2c98ffaa0631a8c3e1502b989a14ba810c6fd1e7a406626f87c8a02f0e6c83d50158876136c24050118f5e36166c2857c86730ce44e3500f806200b42f288b58a9215ca1d0c3a1101e22d2804c6651c4d3fee1ac8ba09fe71bf47f8c5d10f913fbe6138fea974300b40158ba087df0c6c1f7831c9fdb104c2574fe59a3a0e1a7ebc64315ed1f4636f87d09c271524709439f901e22d41cf4fd38c2e1fea7e7c47113853f3606b883e997f068c016802f197d3ee61c78e7a9f2f0f547c5c3a90709350e0d1802d005e350a7adcaf1137532fe1ab831a99470e8c1c2459d85520b32184c731003d068e008800f001a32fc4a882dd12360c241678f97138e328c3ec838f0346245c194c3430b39068e0068011001e0c2465187d50dbe3ee44ba885512fa25840d1801f005a00ac1a781bf025203fc194857b081617f47ad4ca3994626cc016802b1f1603fc1a781bf02513e2e7dc8ca3136625d442a800d0022003c18485df11e61e64016802b069e06fc09481330af60ca430f86011f15328e7cb89c70022003c0068cbf12a20b7448d83398686035c3d98ca306713e5e7cb83089f97136426d85589f3f05bc0b5855a86130034008800f12b20c247cf40798c1201e27adc639057214a43b74e238f320f544cbc6110ff50c261848997131a30c47114997932e1f2c1ca8f5a8613265c19e8fb912ee2fd43e5838f072a0c227dfc3951cf53ef667887ca9f2b06fc0954ef19632065c57e49978022003c00681a3003e1e74190c031005e3bc2184c997137508c612886d68347068c19e8011001e003465f8951059e08c44f183090e962f444e943098f320c843fc423183460044007800d0f3e1e74018802f0462384c4e3830912b23ef434489b7139e0044007800d197e254419e87af12ea25dc6248bc518820b3c4b38fa11f2a174c2e886470c8a0cf416789ad134a00843e386ff0cc6198468f82ff0aba200c4dd80cd06aa26ca7d0cbf51f413ef6008800f001a32fc4a8833d0f5e25dc1678fbd139e1c144b489d29f7b0044007800d197e25444ac833d0dbe1ebc4bb8bf50f92312462089111f2b0b3c7ad8f3d03ea35b62ab8302861308c4008800f001a32fc4a8887d0faa246c36f87170e0e273c4e98d6d122108c62e28011001e00340d1833d059e) (ReplayFast.packedGroup 6 0x20960068041007e0b3c16888f90f4e265219cc1ef05a60c0a032c6a300c90cae09283348347035c0d1431598d62dc2139c1a5021907463008d64834710f45e68bc880cb163c3dd402d8206180c2bd402b88e210f48124021808a354a008c5cf0f99003e30387e8801b0044007800d00560d444a8834912361eac4bb897510aa0d3c48b802d13c60f6c3d38065139e190406f8e2705aa067c2bd81030041067e1ed87a71e7d00860d189ad134a003c010857b0af203fc6cb833b0516085a016c065139e0044007800d00560d444a887ab12ea21545d989770692246c1a78917135a2694010819f0fd21f9414f802d11e6420c06f8579020604046cb402d8022003c006802b06a225443d5897517660d241a78917136625dc787819f188221544be8b3b18922fd401681030af5067e008800f001a00ac1a889510f5625d45d9897d167625dc6248bf518820d244d9834f122e1824300860b11e600b603289cf0022003c00689510c82246c4888fb503ea26b44d2802d03a2067c34a87e704930844607419f8e62067a0e8c065139e0044007800d04e22144183895901ae20920cfc9ad134a1d1c57e88cb0e7601944e781f5175213840108f290e06019e1ce80d3060d00b63f08011001e00344a88065139e244448d89ad134a00840268d2b1e663ca43f3402b80ca273c0d18011001e003401587a515e2254448d87ab0c8225d401683cf137e00c61688966805b0044006800f00561e944a887ab12ee312462081a315e2246c4d9802d12b226dc03289cf03ea36a436f8e610fad00b60188011001a003c0158065139e1e944a887ab12fa2cec4bb8c4103462bc448d87a713c61e544888da900ce1b7c07f802d0661019e01587a713c60044006800f00ca273c3d289510f5625d45d98f0f12ee31044be81a315e2246c4d98da9033e1aac36f8065139e07d400189d716763014320869504521cac15c8066833f003c0068011034600ac578891b00ca273c3d289510f5625dc62489b3130625d45d987a713c626b44d28211033e1a443f390951769067e008800d001e1e944a889b3202100c6008800d001e00ac03289cf0f4a25443d5897510aa25f459d89771882068c578891b0f4e278c3ca89b3122236a436f802d066203fc84188f32116256401889c308e24042018c6df00ca273c3d389e3000600c44eb402d801e08340178d5913a500ae0d1802b1b12278a015c02b00ca273c008800f001a3cdc008800f001a00b448840678a8a1e2a017cba1042d00b6016897d06561eac0e8402d865637fc60289b300ca273c0d18011001e003403388f9079e3044199820d005a246c0fa82290572067a016c1a3005a00bc1d1831480cf0cac03381d193b602562c7903080cf00ac03289cf13661ebc4bb8c49130626ea015c32b136601944e7802b0022003c00689591a86246c70389e300ce1ef44a887af12ee31247098917012a26fc1688911049207d413981d10606160c06b89c6812b0044007800d00ce1ef44a889b31c0e278c3d789751766384c4bb8c1112d6069404a40679c0e278c007800d0022350c48d832b0672276c35189110f7e1654002908d11f2019c60843399c0e0ce44f14e07834636261ed8de31c0e06b419a433993661ecc4ba8bb31c2625dc03289cf001e00340088d43123602541ec81b9080e0e3c1d489bf1e8e244204ac011001a003c48b8c49178a01944e78d4312360cac4d980950b06271c08680d7182215744df82d120120c0a04ac011001a003c48b832b034636247ad800f001a00446a1891b07ae025429c86330bde0ce26c4c5fd1b12068c0068f5b821a0cd270fc2a50815384e6ff832a9c0f068c1ed8de306661fe41598e06904b403c4b1432b86560044007800d1eea25444d987b312ea2154412832b138e01944e789c3087a0044007800d1eea25444d987b312ee2f142ac85c50b2e14b25d0c2b320a512a62e48bc686570cac2c38ba086570044007800d1eea25444d987b312ea21544bb8bf50346245c8468f5b01fe0434509832b034a12a44b589590ff6278c84188f31c2617147f244a9801e00340088e1f123626fc2548de313c512a6008800f001a420c479900f1c2612a44ac4f5b8022003c0068f7512a2387c48d855513661ecc4ba8bb312ee31245fa8065139e068c4d6802118220cd44df83c507b634ac4f18c1f11e6403c4ac8851072a1f347ad8fbe80cf003c0068066a11b068c0068ffb86660cdc1ec810c9eeb01944e7800f001a004470f891b13863fec48b83bd138e10f406b8bcd002200340078e1f12360ef44e38065139e10f47ba4bc983ea2f243c88b6a9377387c4dd4645886619143364031806200ac0088545093e1e14291847aa117177c3ea50838c0215ea7e7cbf51a39313662685309d8717147614f9187ca1fe27adc6fd1fd539363208694983f18043f449b3801a004400789b312c60ef44a8833d1c3e307c48d419f8816067c0864e078a4a02524d9c00f001a004419e8e0713b6387c48d8911067e26ca70fc1a315e1381e3d5897510aa1ea42aa833d034600b4008800f001a00bc412891706860c6c4dd4825974216444124dff8b222e826e9c64b0c9a202265fc5bb0643149436a4069869e0432033c217011e0432032c031005e01944ed806700d2275c38b8e1e80d301944ed87a500d21ef4032835113b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3651f805f149618fc52187290dd235ba254c05f149612a45298c91147e17f405380a500061eac523897712ea31045fa8bb30fca1fa463f872b0e76290c3c583c50f3a18fc4f3809713561b7c36687c90f9619a4335838f02de09b426f83851de628ba648c05f1496294c2fe8da70ca6378257dc0a7014a018c86c86750cf21e22254c8d309522bec519805f14961b7c3d5897717ea1f247078583146d12a62548afb8bfa017c6848a4a895312a469c8a4719221e6c05380a514661a7c57d8e0f1b8d2bee2548d39148e32445198a270d3e2bec51f4dc7946e15ac2b98dcf1d252bee02f8a4b11a616446e88a2315f6362a69cc05f14961e6c69c856b146e371c707c0850106021c2e486111db134e62fe805f149634e46848a329b8f33c46ef8a430ca6371a69cc05f1496021404180871a7228fc3298a430f5618442c189771db228dc5fa85c91bbd34e602f8a4b010a020c04386f30f5625dc5fa87c90c22160c8688ed899eb1bcc67a44a9884610b402f8a4b0f3618fc03184a9147e438422e8d39148e324424a8a270ade1eac4bb8c410cd219b437481f5148628ac32d80eb11e134e602f8a4b085a18fc3798d0e8953017c525842d0bfa18fc0428083010e194c33a8a431922291c39686111db237cc5198457095228da02fc8d300be34e267bc6e31c1d017e02f8a3f0ca6290c8748a470e5a18fc67b50e980be28fc32988d30616029c05280a3010a020c0438b7b0d3a293c64886df0b0a18e451b878d0bfa1d846818c2b12163b64873cbf521cb17243e44c91814e02943c7405f91a6161402f8a470cbe029c0508063146e43848728a330d463242872c05f148e289c469843d0c7e029c05290e50f161b7c3348937171a164c0158a22a1cb18fc3958cf78616029c05188338c7216262fe8df280bf197c469830b0f36018c02f8a2b106643642c48a370ae63a4c075865b0cb223c22c4c589149e1bcc0018a53106628cc185863f010a020c0438cf70b9230ac76c4c919922109c24f48338b1e234a2c4c83300bf017c2c450e39b52289a2c4c30b144e36a436f86f31a65017e4698d3911a6017c2c98a2280bf018c18588d30cbe017c2c48a37087a24dc5e78d288b131e6c2c490d90ae5017e49b8bcf11a6161402f82ef21c628cc0648f7d146d438e2ca858901f943862118460a1bf055c2e050dd88e2206286dc5fd1a09374605380a50dbe1ba46e850d98846117286bc5850b1e28dc86aca3308e210f42bc866921a731044854bc185a20cfc5e04ec59d8a307a868c5c9146d433e2de8ed8a0270b4c80950cd9766305216dc80b05b5432e078856ea19319b43c88302a18f12845fe84a290e702044398212a18b1c3c22786d50a4610aa861c3cf218205cc58050c186920c6285fc6e10d8141ae57a906aa17b1f344c68e0d1862222c2ad82f30f5d0cae1958336a177006c07b50b984a61b6a859c31b062e05fc85950b785be0c5c1d5c3ab075a01c285ac2e10cae0c6c18b86850d0e05fc27b90b3850e01c2858c7950dad42be1288385056a1b5a589c291162542a63e487cd0df20e6468f50978f320e1c1c6818304f201c2846c26f05f2017468f8e2712aa198c0e387010c9e200a83ac6570d11414e27c818300e1411682285f517be30fc1d887d6a08b1f643ea83b3187d0f0638983c10fb1403e2b986810639402649988a1139619b27fdc5450b0618ca6aac6fd1aa93f961658404916f0e541cd83cb116e347a338c029004e19c27dbc05d12aa1c027ccc66313953b1e2a48ec719c5030e0618a129eef288c00a80170026245a7bac79f0f2e3fea7adc17f01e93d563968a8c9d9312546684b6d882215e2006c00d16d933660068cd88533003414c4ce9801a33a2241c00d09051c8600687209c7f003471f4e73801a39ca2fbc00d0bed32860068ca086eb00341ba4953801a254a757c00d1f31335e0068cd69d4f00347aa4ea3801a3a9a750c00d1d9139d60068ea29c5b0034757408b801a022a6c6c00d1d4102260068088807f003401f408d801a0232020c00d0081010e00680428e37003438d4bdf801a2f7a58fc00d163d35d60068e7499b700347164cd5801a335261fc00d187d2fee0068bfa999b00346664ccf801a336a5eac00d17a9313e0068cce964300345904b59801a2d62038c00d00e11c4e00687129857029c0518d7493f71554031806100be27ec0438083010a3b6440985fd1b1a165c5118c4f0af215ec08080d708fa36343d88cff12ee171c2e58bc5189215742088c2b13ce025c4d58301060e0b4c4488ed69e8f060c0bb83889e7f1cb47834f298f5625f459d8e8c9d1f18043f24e618c863bea72ac58b01e9384e746891e9c0f13a42654dff82ea05626c4c4590ae5354e2f787d49a87266c6188fb698d709dc12a4bcd87721f640068bcd0772010401f88f106920b7419b83191d1e17bc07b4bcd801a23c40358bdf10f92bc63008bb493c71c7c3eb49db82f21022287c5030a1d275e19e833093a7081c18e4923801a248a448c43f086e22424e7c5e50a921f7472a8572938f1e4405787e50fce1a4c34a841103960a6c82249c3971211cc259883c937f19044d689a5137626fa4d2cb6912da26924dfcf1d15fa08a41358b18937708447bb8694936f040c2bd818d022926ce2bd9075022926b60f989a583da2c32465c6011835) (q (ReplayFast.packedGroup 6 0x15741838339086e22440fa880502d22084024811a8da32c8c3ec86bb010602140438b2318563b643658a4b0dbe029c05186390bfa234c4f3809713561b4451f87170e1a291c52186490e5a37c46f98a330b06164451b8a2313f6239451587b1075e25dc4be8975145e2524713896110aa1b0c16c82d70ed200b41468d968da31b2c5258b23014e028c31c85fd11a61b442c38583144628cc4728d068da3190459186bb0dbe029c05186390bfa234c51b86d10b224352368c6410d96292c32f8b23014e028c31c86bb0dbe17f446980a11446165c47287b112ee25d462088550cd22da42bc842d0e5211946be86a7093d1b2e35d86df014e028c59186390bfa234c2c78a330d96340c4878b3b0da2435c51f46d188e22dec3868df7148d1b2e3208a3f0e1a372a35dcb230fa919ce6818a32884f1d7c36b40e3846602fe32486c280c71cc462b4061863602e466d405f81c628fc02f8a4b017e28dc31f89e7012e26ac3d5897712fa25d46208bc511be2cec42a8b8900c228cc5b58d11087a11c4681826f0ab2157434986970afa40540b6829d1de10186043842701c6017c52580bf0f5625d442a806321c2029c050849f093a19cc07f80608cf303042de40618af617f40308a4f1646029c0518638884f109c23d46738f3a1e54339833d024b0cdc19a81e1024919ce0308a4f164619cc36f87dd1a9a01845278b230dbe1f741c7805f14961eac4bb8c490cf2376c6ad467981c628fc02f8a4b017e28dc3d58977178a199c2ae80d70b22288a339c0e3147e017c52587ab12ee31045b480e3147e1ca402f8061149e2c8c35387070fa902fe05f842d00be292c0718a3f00c2293c591863f0faa1b7c68741d38f562cfc33640bf8106021404381d31db2038c51f805f14961e6c0308a4f164615ac2b980bf0f5625d442a897d1676196c32c88f101721e743ca863f0b0628cc23886970af20834300833b07b6294a0e9c061149e038c591879b0ae628fc2b580bf0cb6196447880e51446017c5258087010a020c075900306861eac4bb8c490176170436589cf0fba0b446ad40e3810e194c32a8a4300c2293c02f8a4b014e028433985c501c6074c523847b1e5228cc24f86790fa919ce32a808708f60184527865301c6074c523805f1496290c05380a10f5625dc4be8bc516763a34519849f085a115c2ac8a3683a7029c05287170f1d038e0308a4f164619cc699806180be292c67880610cae195447880e310261aec3cd8063010e194c26685c3017637745178a430b8a1e7405380a51bbe1f343e48dd5148e0e3c36f8a2b063a19dc3c7406180be292c07186d1146e171451f8063178e10f451990e1014e028404387ab12ee2fd46808a430cb211ec24e8591144633fc5158bc50ab603240e9879d00c21f341c789d28da323fc07144a982ae0e2a071c4a90146029c07186348d9b1ba433541d38cae196c4a08a3e81c712a402f8a4b0f360214041808700c6074c32986550cae133447885bb1db21b3451180e3146e03942b98789173e1b42071ca230caa195c47880a90ca6290c02f8a4b012e26ac2e480e30f121ebc6c18977178a2fd44b4855920d21f242708f9f05ee1bc476d47898146028419e81070251038e2e4805f149618fc0428083010e032407190671b06400c47e90bd05e2259a366c05f14961b341a28a268d9b020c04280870f3612a403181d30ca6195426685bb1db2017c525865711e2018412b8a430f3a1ebc366897712fa28dc4b48b3b0da215cc05d80eb20060b4451783cf07191b463298a430c7e115c51984711d1a1a4c523872b15f51b362e486531486017c525879d0c7e029c05287af1b0625dc4be80c901ae2f145fa8b3b1456156483487c91bbe13841c782710dbe291c18e86770f12289c39590730d26104469b41d380be292c0428083010e28fc366865b0cb223c43d580a912ee2fd40e9833d0da2400c4bd8a371fe6017c52587ab12ee2fd44288c49178a324406b805f14961eac4bb8bc518922fd44288c9101b225f460289e7012e26ac69c843d086e22444118a269a730364620863f13ce025c4d586690cda1bcc8464c9193ce025c4d583390ab615742e985d11e1925ee043808501061b4480186cd0cb625ec02f8a4b0f5625dc4ba885512fa2cec32c88f109521e6c31f8573017602e46718ed91c4e0b44517879d0f2a18fc64886970af20834300833b07ca294a648c4711aa125ee51f805f14961eac4bb8c410c7e10b433681f5144d1b4602f8a4b0d9a1eac4bb8bc50cb2196c478879b00c6324436885730b064362368c6590cb623c451f805f14961eac4bb8bc519222fd4254879d0f36029c0528085010601840438a37040e0c741c790691db216ec36586d10f961e2c3798a4683a7017c52587ab12ee2f1432c865b11e225ec0e94c9189521e6c0428083010e032405d80eb0b7a28dc8338ed892f712a43ce879b010a020c043897b12e628dc06480bb20ce433a0e9ca3f00be292c3d5897d167630144bb8c491882260432c865b11e202a4357879d0f361e5431f80850106021c8018c910dfa1bfc51382170682260c0fa866d137610b411f81d3086e28dc2b980b9066d074e4d580971052279c0e9820f101108fe6248bf5073a39bc18341d393ce025c4d588291a3e202443f82d3047e074a648c05f14961eac4bb8c4121c5) (ReplayFast.packedGroup 6 0x12dc8624d8f85a23f326c0c3411f6935f632190be92e314944b84d5f8c92357a287c09f0a1d158601d85609aef196c85c493b882624ea49fc2e5127d35c61328fda9ab70aac7c64c6b83ae31aa139c0c104e5314e0248c529aa300547534d4d90ae241a69cc1e9085a1a2a69bc64b08e61a4a699c3db0f4e0cca523c349148d34561c78d0f81920c62685c0190402336a683c2eb0f4133863248de49957032c1814c91a1421d9a634c96f070930ae3d382e507ca0cca5cec1d506552dee00c80f496670b7466d806100320caa591c01b02b12bee34e8b8294a72c6428749a7872a269a527c98d18623432525c3950f95291e1ed83329487075c1034a3f875e1f7251bc0c9063d28ce12986d6945f0e3c7de49df988231244ef4a2b8032075466d4a278c861b846b74a2387521f724fdc7470fce0a6c7264219872e0862498c7ab126225da4f3cedd189603d24e9c01b01e9271e6cd87ea935736e43f34979887e2f1a484c207062d23fe16e88d491a71ba43218d3b0cd60e3c0f48316907307541034801933624342bd46738dbe2cd2053c5871b75028e2e785cd1631020e00c81588093012451b88d3014e028c04186390b0a292c2c18a33012f17f46844083809223fc51b40498106234c2c98a4b0f5625dc5e280490b8a025a21cc7e9014b06542bd40978106234c2c98a4b0b2228cc3d5897510aa1554053805fa0c23a1a024c05f14a6020c46985931496012452786730c12182c04b8a4712f21eaa04bc05f14a6020c2c98a4b0872012452789e7014a025c4d587ab12ee25d45fa8bb30f921f34138838f1f3e347c4188bff145e0f3c110467391a6017c52980830b26292c0248a4f0f560294051897712ea2fd45d987cd1a161fa221cc049149e174421c87c9131a38340418049149e0214519859111a510e60248a4f0ba2020c27088d30b262f1c52540a18ba61f32042c5d10872156202fc0830092293c46985930b22292c5198673010a2f1c3d5842d087a25dc51f8bf500be24243568682810f167c3e484a50dbe1b52042c0850ce6020c4698591146601245278087014119ce0248a4f014e028c6bb40a1814a029c3c586df19de28fc382867d148602844858d030bfa0c2e1ed87fc81432f145fa89690ab61f3c16780c905ee0e3c70440878106234c2c88a3308e2164c52580a7014602843958dcd1be21a4c2fe893d12862cec31c8bc5113225f42e2857d0f62156c07f833d019204a2042c08311a6164c52585911466029c05288010f19020e3398a531072020c6f68a4a810719cc52988d31446012452780a70146021404180870616163c31c8c2b146617f47078ed91d82017c5e28bf50ab6156483487c9085a10f421c8431071e1b7c1388a3f1a6e1a0c3dc8d8108e219341678d92907319cc529819f107123967d08442907325d442a8977178a19cc5298a23014e028c2bd80ff11ca18e42e2883891cb2f143398a53144601245278e0f1073344c6c7467391a6288c0248a4f0aaa279c05380a50146025c4d588e5148e271c31c85fd0ce61fa43f2872b053e1e2c3c686df13a6292c2cb8d151b921a7c4bb8975144e28fc6208bf51c4e21544118d6f200236a43e489210af607b48558081020220e24e9ca230b1e1a745198a3f144e00ac2388c9f11b119ce05380a3138e18e42fe88d3133624346188d150b1e19ca4e3c049149e029405185c50616292c4e3899b133230c45fa87af19c21f324e3c55511a60c2c2cb88e5148e012452789c71a29273e1e28d90938f17144f380a7014a025c4d5897712fa2f145fa8b3b0ab615643e486df0f1e1e2c6e4872b138e389a472c9cf11ca28aa4e7ca230092293c4e78a4b0f5625d442a892110462ecc4bb8bf5178a279c05380a3012e26ac68990170b8a174c2e88b190c722bf42fe87390fc923965118049149e273c52587ab12ea2154490882312ee2fd45e2855511a6165c23e80a70146274c2fe86390b8a1f243e686f904e23e7c39888e493a72ecc05280a30fd20f141a4840a939f234c05380a30616163c31c8a330bfa24d24bdc54f0f4124ae41d892b0c19250606b83069243040c305857a91e31bec3e582690ed123964ba8bb312fa25844f380971356017458c88fb15fa40ac589876c8a2314447d2482390aa2ecc7d348218aa22cca409c20106391e263d587298c0241ba368c42d0d051b2e4cd89991c1a2fd42ac87c90d7710b465545d798d2419a272d0e712ed12d628185110ecd0ce626485ba80932c8c05380a311a618e42fe86bb0d96292c3688a5300920cf44728a230b22161c5198a370f56028c050897712ea2f145d988550af603fc09480c91efa35c451f404980921b2c52586d114a61aec05380a3164618e42fe87170e1a291c5218bd31ac9012659187d91a9a1b2c5258a3f014e028c59186390da2021c041861d0fb20e3c2cc8a530d761b7c2fe88d3173a012451b85870b0615245118a330f6225dc4be897f1882312461c89df085e21548168bb30dbe1f144f3809713561ca40f781f70d5e1c1c4028809148e23a486684b506721f944db873915f90ce64908a37012e26ac06480d30ae620a42eb842d09c901263658a4b0f62029c0518b230c7217f446988550af61f641c786bb0dbe25dc62080490c823442024c97f187225dc6248bc513ce025c4d58a330b22288c08080d71a26))) (q (q (ReplayFast.packedGroup 6 0x12542b74c8f85a2323a8d0ce8d1509467e3d387a0a32700748c984b90a2a14748cec45b092a18ca8cdc6e31c8146663248694a3270f3c3079192a32f44548cac349062d464e048801d003246462df815900da05c422d8495092618d28c7c99b0fd1463677c9186a3172b4c556918988e2357a8c3c66d1d22461654681f514f1460e1aa8e3a99032b7c56b8aeb1e5a3204748518195da2bbc3d58b3f1d2945fe77b87e6a2fb3be48be8ef703a627da8bec7e7133624cc618866d0f562b5a8bcd17915dd45ee0fa81d2a2f32bb45408adb1d3a360454a46e5863a1b9407b51778d3211c45574ee995d22b748ba873b1dd145d62388ab0a2e71e943d04ef98c823be2196c1e7065a1e828b8c49522df124c319516d8fd23204334516b8c1e16ea8b4c64303a5459e5738aef15c21f6c56c516595762b1455e87db157d068630981a10c69124624884ef08b5458e19e8336a2c3136c7f5515f8bb63fea79bcf371229457603884c11b19456e0d581a5071945663708643165d455e2388481171a22328aac06d00de0f0a667cb9f1c990ce62a783388d1b1a34667473f84221cfc34a5137802a44da8a9c4ef09ea18f26d7c6491b5d278e1eb840a877f0efc4f151518a923b1c70a85c0a29f1d343a78482a23301c488a9118a29b023c048875c997b151465e514b85b2259a35dc96111be1d9c35d84809dbf04e476f514980820cea8a3c34f066145161ca8e5ea27344d489c5143879e0e1a8a0c5470c7944fe5ea87dea27b0a9c3c5513b894a167a89cc1af0a4a0ad489bc013002e24b289ac525035e0ad400a513387b2314c16e834907ae120c19b507790da20a2245c48720ee122a250c04b094144c603884590ad544be66d80f700d6081a61dc345008a1ecc61d811697cf0d140228be6a25b09f4166512b84020c6a894ca030261449e1f287fe819f184c067512585c60b844965123854a0b32890c4f9224210240be807104f60e241c2819d05da177c0ad512189f20a0403881771e8e0e1c15182eb059a1c1c12b511f8db21b540f28254a13b3f2c84e511d869e304288dc3df0ff13c1e39d8f069b0b36143d5511981da0c6288bc5c90b4544561db83b500e1444688885bca227152467191118b76053c26080709ce30ec47384da38e76368c6ac510f8fb21f5438e8ce8a15b08043444ffd92ee2fd41ca82d11ffa375278dc99b1332252444583630d85028e4bb897517ea2ecc5ff80a3215a1cdc78d50ad879241f485688312151028e4ba8bb317fe25dc5fa907d0fd22efc303883115fa028c8544fd387be3f4a886c04b0939442e1278014a2130f7400a510787a20052882c5fd1acd440e1d39101874a01c287fc3b3076201c287ec4a7110d43ee1e78332a1f318046f950f788e2364a87ac247070943ce3a6874f0025414e82986590cb62442829c6d50db60abc3a68fe28093012482950978092425a859c049216542de02490b6a08b012482250b5809242d2491c04912450036024800c99b3012466c429980920a62674c04919d11c8602487208d7f012435f4e3f809238fa739c0491ce517de02485f6a06701248194ca1809232821bac04906e9254e02489529d5f01247574e178092385a751c0491d453a860248ea09ceb012473a4e2d809238b26c6c0491b19005602480148027012400940178092005a38dc0490e352f7e0248bde963f012458f4d75809235d266ac04919a930fe0248c3e97f701245fd4ccd80923332667c049199d2f560248bd4989f01246274b2180922c825acc04916b1012e024804a969b01245a64071809201c2389c0490e2543c6138839ea1df07dc5b4827105fd43b602485e70bc601c2366c6430d9943ae32a865712a13f8602480171fc1386602486190c363862874c7f91b9a0cea343c7950f2e1a1a278c6370c7613c42a350e797a6307a1d5c0490755438e1438285063d281e0768355140d3f8e02480171fc539e60d78e78a1af15bc2b9858308b9435602485ed0be201c23f5c7eb1b363932868c6db0daa0abc12a50cf80920054009801711f1431636a86d90cb6335e1568254878301241e087d493df012466b46878092115c7e486830d0e27bc27c828500e142fe3d187bea17b37d42bf4137803a131412b40cf8092130403885e1029216f205bcb19100a033c09b80b6a173006c0864e09834a3822642c3c5190942360b88638a0df092c36b502d951e2a2c0018a929d2706bc7495015837e18ea7f9ca0110fe347a7edc2cb08193f3602487870f0a0b2c2a18bdf17aa1f7a7d3c1ab018d3e9636f8fa18a521e127c6c0490c5206f46ba878a9efb11946af4f559c4e26643f64db79b6e340278ec28307093bc60e7823c9db73a9c54a4ec18c161fa40ca85809d4f1cec5464e938c1e400a6d9c0490d4615142c790310c660d640258db3094210745ae4e6f887a4372735ccc10f91383e55086f31539382606081588907012400984829bef3d545474ded849a0e126d7cfad1b5d37961c681dd042d37860d68dcc9ba30fac6e847558eaa1fda6e8c7570ff1373e0248015002e004c4ac4dcd856635460248d50809b0bbc02640238fc2008a6e3c6591b8d372e3768e6a8eb701240b980708eb31d64049875a916f0e7445b40058fc200124d6c0271359224601388909b2f00ec6cb483f85a220fa011c2ef0045372601c8f1c9b8f) (ReplayFast.packedGroup 6 0x46a42a482b5055a0a9c7598af520d613040458495092615bc07580e900e208248dc8288a3632b5c57691b115d546a667291a91d66268c8dd85bb12e2149487090c580de43124d1cce51346005c2e084610f36472e03790d09d670ad475990c49a8724b42fe8d42818b0f3c06251919b363cb28b6c9511f0224b26a1cd430fd1437e41087db0b75384e009851d0563154486f40c58faa45b4062854923960ac406291910342478c709514595462b7c5758ae5228a2a42709c45708a245b41e283d723aa17f47ec91eb0fd2183c4cd80131b32007c7098928a3ab19fc22c829908ae0f147ec91eb23aa161c8f387ab12ea47845d98f2d0e622b728f5cae3156e3ca457451e3a3220ac4062845722da0f141eb91e30bfa47ac3f4899b18620f143d58fd8a3d7183c89b429985ba0d2414c8316a3c7068415880c508b215242dd91511c2a147c28a87db029a47765b28070971f2b7c5598a7d14ce192439d8471171d2e465768ab715022a5453584711a1a01145c8519d9fb21eac4bb897d12ea2fd445788df16762ecc8ce8f2d23af2abc53c91d714c546765538ae315de2adc54a82d1072a1f2c32484710d261acc1b64e9392ee25d45fa8bb30fd22a9c8ee8aee818b46448b682b10cfe0f141eb80c50f2e1e643d28323233a478c22a869f232e3a4a8f1d1e90b8204d41968d490bfa3f643d5897712ea22bc5d987e9154e2bbc6478a94818b0f5c8c8916d056219fc0d091e30d3a1a8410b91e9018a3a4c1a8812196ea2ccc6a481211da1031610b83510cea16fc5cb859307ce0cdc3cf80c4a3c70f5c8c8916d23c647ac8f68e938c1e3a4c89b8023219d45f65518aed22fa29f28f6c2b12322478c0d085fd0cea1a7c8f6854f0aa247be49689291e0e247a8f6d1e907ae45b43d082e90b82056403691c508b547ae3079132a3c745b4158867f034247ac3cf854f0aa2478c47c895112c62564020803f12360e54168833706520d3c48b51eb856219d40d080c4a3d313a420f845aa3cf2bbc5758ae7152629a41a18bbaa3cb1cc455051e3a32e0d242748d49065a16fa8f0c97712ea2fd45d987e723bf2a9c8eecae315d2451454a5191856206848c8854908ae11648a891dd0fe21e8c3f985bb1c2a14543ed814d00e22d9435651dd856219d40d091dca32345b433a919123ba1fcc8cec5bb1c2a13a420f8515233946462a785510fb618448c851dd8c2203128edcf870ab147665528aef00462a4a8ebc47120493f665768adf15663cb42388d9b1abd26c67ec89b0a3a72b8c3718ae8a2db024470a91a89e132a8c56f8a9105a219247844b9b973626f2062c7a10b7a16ec06287da856306841e2842d07ee15248d782b122a2055c1bb87dd0fb616ec2fe83d107aa45b28e4c73b0fd945b63079137002e45b23edce15083e0232158c7d507ee068415891d3235e10b41eb91c90bfa183c3ed51c9877a47248ead1af23aa385428a8632a3ab15242df832d0add474e15883f7235e06841e2842d07ae474c2fe860f226e005c009916d9b9e245449486430dd245b28e9c3f7077a3fec35551d1869225ca8e5c585239615ba8e7d151065a28ea8e6c6250f15472e1969150a393125435243e781820432158c3f70a9245440d3832d056218641ee801700260f9c0ac42b187ee45440d3832d0a9216ec274841f0561471e1048288a38b183c00b51c38026007a6fec7a51bf947064ac8f3712590fde1e783f68fb744dc00b8013125224543ed801ea37f24a448a87ab167e3a421fbc1a107ae0fda8dec2dd113d0fde67291a907ee268c8dd916a87ef314c67285c10f2e1e7c2a7855108be00fc020849507ee0cda8ddc54f0aa202324d1c0170026268c23050f785a243da8dcc3f30c7946de5768cb915b62b8c6988ae8865b02ec19651b58a9e154404543f787ee18f258dcad915c22c6c57351b393fe1f2a8d8c00315c946b674a8aeea20f117c231801b1345314e24984ef08c50966246841d08bd06866298259034246bc8834c818d461e2c277845c98a709640d091af002a320433f8c53002a0ab432b91aca35f06bc0d38ce2a35706f4038510993fe442456c4c819902196c8c94c81811e06842a4801d003245440ac832d07cf01b4158d1a308b9068612c801d0342320432b867f07ce0ac400a8155035e16fc70a84c104a6116c36b869f0ebd0ac617582b1208709340f343e787ce0fa400a4c818342096467290431901442657086e115cd410e0d79106990316fc0aa91068343007400c81a10f3619d42308ce500da410c2dd41a184b246ac2498495190219fc8848e152326068400a5193856a0ab436b5109a32644240d7801518a60ab48d6c2e703cd45f60028a90a21316fc0a4801518a60ab40f3879f0b75320612c91ab092a0074216846119ca46a4036919300de006400a8159056a1b5488485c10f2e3204625820a99031f540f483c51df232040e9917c99033204576517da2fa2b6a8d5c01d08be116c32b867f00da13a48c9d193235306bc0d385bea327006400a8c5302b20ab42e0879f03cd09661e7919304b21254048854900323b1c196856ea34b0b9c8cb80f303fa01c2196c17302b109661e79193234a19fc30785491d16152404880930cae0b9c00c8ec702b201ac12c832ca34f147c3c551a581220f3c8c9801d0032117403681591d8d348e6918ab6a347)) (q (ReplayFast.packedGroup 6 0xcea6f5c33d188a2ef48d68dea9c130cd4199803f042a120a585c5bf161605624adcc4f12b532360d4832c92b747ec06292050d561254249842d0c26183c4ad85fd1c122b5c56f8aeb1d221cec6464e09a3a2184c8e7842d23a2184c307895b1c2a11842e0806d0bfa38248fb82c90f161cac6e68c2d8fca0cc44cd833d185946b620082c909060cd24adcef9226e46b4596898f15de2b8c56d91791a760d24164895aa40f2ecc6d25205a3fe47448b8520395b62b8c57791ad15f23402900cb3b1ab147fe836845d09ea16ea8fec1f5152547ee3558495092647d28fcc2c90f15386630c861b1c3147de0098158a3eb18448e88632a3e716ec8ea80911c2947b639891eca3e32ac464d8adca3db1cec56e51e786ae0c628f2c54f1bf9478e3078526a3a313d42ed84609d270b7c74951cb8d3a1a8c22e47b595ae2b7c32187b4a0af19a45968c41131e25743b48ae71a022b72764c24b0db53abe5ec8ac49d270bac1044dc19b823a321fbc2df07ed03161e780c49643464c12589718dae1b6c263875e870306ac24141a196420ec475740fd978e258a062c0c509ea0e0433a867f01fa464c0d08e930bb641220d0c01d034225c40d780169d2703142ed80c507b60e0433f84f50b8a10b4668869f0fe646a45e3917c99ef158c76443779546375454841a18a9e006c26481a081fb0e0433f80c509ea17141e2842d01fa06bc749845106ee415c34e860f0bc2177c00b8071055a0a9c144911519ed47165408a9519f629aa82bc3811d26112c07e80c50d5a06bc307862120ae005a8d7c5e100e10dde749837701f93a4e06285db01fa03141c0867f0cea13d466890490d3e18442ef85fd078a1fcc7498e8b8f5645f207ec0c501fa006c2a78e8a99ef47648d48cf70ab223f47068bb3131a46bc7968a9e99ef2b8c67b8ae8a37f2af47968ac4a35f37545478ddf1519468e18e8317069603da8cbcac115462b7c54885590c920b447c3513da27a1f345528ac315d62a4c53482d1065144f64c6898718622ecc3d587e715d943660c08183063903f606285db01f90c8e5708ab51d1a2b9a07ec3810cfe19d406284f519a23b248248497091a124c34f83db0bbe13d419181810fe603ec07e80b9037e36523f9c2dd232d1fc60f3808a86471d641eb83d906461e7c2d6913c86470f5c2e283c50fe243643f98323065e0fbc09791a322f946a654c8ac500462a1a8d1d1e70f5625dc8f08bf51bee1f246ea91e523a544f61f78527219e400c011913697b32f642ac51398696352286cc7f10fe61e82862c2dd23a13ace27a8eb308c50e0606285db070141ae88a8318a0af0ad489e503da22a4302759c54920da117400d81a09c33373c70c8017002a004c8df4e8b883e06823f9c2e705d2023214cd10905311fc63f88e15002606860d085c28fe302440d38e150b851ed656b8aeb19ea2b92289cabb178e2b5a1c1c937165a2f3c4be87ab0ab22b021c0c0c516ba0e040d783d723890e060628ce516ba006c0d0854f0b850dfe5618bc715d50dde0d7861907ba005a14ccc4117ea1f2458d41a182ee069c0ac40c5878a06840628299070619d433f91931d1611442a491af08ae11641c083771c26023479c869d0a8e1d7c36b824b06fe01c464b87b50a2615ba1bbc381232620848898ce3011a092c1bb86d705121de43af43818a920e043fa87f30dae0dfc3d043818a92444c671824b07021b5c3f88c969d1703141c1867523260a640d083c523463a2c0d78e131d661a842258d429d673a2c0d78299018a0e0c33a9193234606841e291e91d66149400b91a91e713a2e8d180c5070619d48c9867f053206841e2833910423a2c835808d125a13048f490490d3e3f84031801e87ef0eac18e438385320fdc2a483830fba0ec41d9837720ae01c21c1d1a307ee46bc14c90c521b2384c06281a1078a0e0c2248915125a256481e892d011a17f48f64383a35e384c2fe8549078a41b475985c10e56149489c8383002e1b6c48f863f0fda266c6cc8c98a1b30f4414c50c587ee46bc2a48299018a068421683391042444c67185bb01162454046806f04960ddc83687dd092a124c6e791a3125a436436b863f0ade000c00f86a3218a3f8286cc92d011602341e2872b21b2315c7f051a387aa0a6286cc6a30ebd3ace36a86d90f360e0c2e04e8b8b7616fc3cd83830db50a6675990d908a2068422b91af018a19d48c9867f08b20a644b883c51d160ef479cc0131a853a2e86c91af018a3acc33a81a10cfe114422b84590c220a6266bc18f110d0a662a49193078a338c2dd8e8b026a056426388f900d605d40b88cd70fba1b5c4ac872b234624b414c90031e72323a8d4c69d0ebd468e2dd84c70e96151c31c50d9818a3acc33a9193034243640d78971002e3b1c35081af0026005c2fe83c50c2245b286cc0c51d6619d40d0833922e23b1a745c5511d16004a835c1a7011215442de4ec7a3d2472c22d4eb39d66068406291a9235e15248ea90d90036004c7638525065a468c83550d98bfa3acc0d080c5235246bc8f18549078a4364224808d125a0ef48f6cf811fc1436683685c102b201b403590d921a1478e0d080c5235246bc30891d4a18b005c00981d30f5625dc62086690de6007c48881f5200603cc8ee506ba0d6431422e51d58a9216ec2de906d065a468a759c1a1018a) (ReplayFast.packedGroup 6 0x1a7c22d806d0dc948063d5920112f91b9616f83a30dc948f63088632a4771d2c8ae52398226031491882b124661ab291bcd77011a48d636a920b0ebd48ce33f82df08aa0eac614814f234548c616f84e919ca0eac33f838518520fdc0ab875b0496091c3ed522f8a9246042b74f83a0da4602089c113077a3e0a906d21106553e0e0898b0b1c03117c24a8b9696172c2c089869d0cea380490685490f4a3e0c3d0520d96161164089867f06ae445418f83170ace1e646254da1a4162e846d04b0b82261a8434e867f0cea3804062904919a24834585520f9f660e5467d4b0b89de01b435091e919a219d44cb8b0aa2e7164c6254b0ba2e6265c34e87590d421e5c2a8847923c648c4585920f245d48c63dc8cbf1c1148be3cb8e0916060d4c06141db85ba0d346a487a103b625ca913c0c512b53806062895b0225265e3cf85c1204638024adc7a3132d044e089895b244e1a7c91752279c2a044c27a895b244e19fc3f9917ca44f3854089895b244e48be2ed8cd0a44f13d42e2867f085a115c913522d86823112913c7f3178e46a28cec2e901153856062861117231e9c3fd41138faa044a4d1cdc90d2d054e04982168227268c4ad8e150226054c216867f0d3e152422c87f3172248a4216869f0a92166433f84590fe62e442aa87ab12fa25d446f8b3b176621dc91388bd233a1fa4915c587037e17f431b48bd8e7619246af8d590fca00ec14d850d033220ac45e83cb193229c40268a84a44f1eac4be88df10ee25dc6248bf513a22a7c5708a79155e2a34799834108e23efc6ea848109ba487a6a2c60f0c65047e199811f06752e465538aed15de2a0454a839505a20d047f38d45172134b639d8d2ca35b161c8654f078b7e489c0ac499395be3c1c559415392b6385434f845b09de47a44d18153022619fc33a80c51326455474385fd0c1e48948d69229954629f47ec91ef809a2a428d6d1ef05921e2c202872b235947be00a801323dd489e2a885baa44b2a9c5768ae315022a54168834117a1264e4c9832d0b7e183c16e834923d60b243c58dcd1d4a484419851eb9aa2120c198499385ba44e42cb8992974f2e9c7a551df8dc61da28e6cd59153d46b619e8c44a29f2a840118a8ea2172a7c0118a8c9c2b3854356508f818200fa4b2cb8d12c938564d1811312b619fc22a87f323b23a2c4bb897517ea2ecc8ef91ed0fca17f48b841538226256c0488e1502a61a7c847910a9a472bb457187ab0c9225f459d8d22a217024470a845b09de32fa879c6130b7d423e2a490229d8f2a7c54b8e8d15412ee64be8a6b11be3d2a122d1eb15d9054e8a786ac8227256c33a8ec708b2268c089867f018a054c2a48ba10fe62ee436b91cf048a338c8478b6504f20b2c3148408a11f09548d682c9239a15ba5dcc72b0e9e43cc00a90cf226e3f8c8018951068201345dc4245a42e3a8c12291f682a7256c76384590226184c6718153033a1ddc31c4ec792b6044c34f867523d2116c76386d50db613bc3a6910b197f184c2df819d0c712e862638cbe8fe30b141444321a2161fc2089c1130d590c2626383208227268c4ad867f08aa1fcc8ec917d08aa19fc3f98f8308ae46a42498497092a19d4062842d211e45c42fe860f0f562f1c4bb8975196a484c2e88c4910aa00940648fd1213e15e42bd80ff06120cf4089812f06622e847bb430986122a9c54a839524490c262fe8c450e561b548e785b30b6e031c184522594a22a9c54a8a8108e63f1a911c27f0785487e7328feaa41b47a422d8ec70daa1b6c905806d00324834048875e9f073e0c17382e911f2008c48d516b898e45aa90ec5bd018e17f407f857a8fe31b5c6e687f10ebd01a63cf87971c1201a4581508f8c26423a90dc5bd0b82186470a51fb86da06440a14b038f3e1e5c19d8d51243601024d1c0c51346186c90f8b02847b0dcc1b7829704792c0e4ad867516061e648cf508d88e21a62581c9a30c3603143fd49a392b619d4062921d0a92116422b861119c616ec91189a31606151c8fd908d02b147ee009814d23f601c24d1c611134616ea911c611134648863a587fc9cff05d473f521d818a184490e921f8f2e1fea90ec6110b7645c48f4521b8f3e1e5c10a833aa433466457049db82fe276a90bc06b029a022c12a521581ae32d24d1ce15134618643fe5213996a05b45e35211817200fa907c613161548360ac910b0a4a16fa8e8cabb23a22b0a905c6d5055e1b6a79bc0131b9e005479b9136997332e440bc0131b9e005448a8817003d48265618a931a5229a2902c33d081547ee3ab82450dad2be657c8a4aa3e71ffc4d185baa3a3000c55f51ab99ca18442dd5151a3e64544646856e9347147c70a49938636264c18e495b8d4e256c4d1879b0a922d74230845f19ca01bc36a86db21a21d34885914f8c2645c24d1d1d11346408c83684951bd706e45de4c2d872a0dca4d1d1fb12b603146f5872b0e9e43cc3a68dcd229e005489b8951134647542fe8c2c9bd7256c3558493092a37ac2298bbd16ca46aa8e7c65b22161b5a6f5c46119ca01bc36a86d90cb647e412a41538292054c6f58070a35b01c412a80e9011546062dd8c8d0b8137ae7ac808892b7031421691fb12b61e5c3cf85490aa22d74230845f18a6339424a8c4f00da2c2c2fe91810c26183c7048deb12a23f841a78215021a)))) (q (q (ReplayFast.packedGroup 6 0x408c8e5806f00da03146d287950f3a0cea0f2c1e504b2044c062842d1a8a16d472486d31c4632e470182b120462544045808d13ae1eb44bb8c410faa205a65cc42d1d2613a487f8e49084e35a465c4e238b6a1b4c062811303ca3514724842d1c460ac43ef8cb89c4707942da86d3018a044c6a28e49085a16dc3ee838705da32e2369c6d3018a044c0f28d451c9209647114e499aee16dc3db4e239c961e543ce8e030562125a701c79d0b6e380a369c1e50226031459386d29b4b48ec8ae8da5226d2c9e1758e488da716d46a281e502261174062842d164e18fc3ce8385070e39e4369815720a6254448d917b12292c9e2da86ab092a35140f28259022611740628e230e961b542db8b269c4717f482184e90b6e0e241258071037a2ef2213ce930b6e1edc5d085fd06f20e34125825100e205fc30d8e231c250de617683790116109a7cac5fd246a16dc1c382ed0c37254400f892d13ae41c22dac67f0cea35140f28259022611740628f950b6a1a7c30d82eb04a6077c0f3461b9742186c2fe90430b6e0b941c350438562408c36a905312a2246c496872b2459186e2fe874b0c3635a48e789511a12247a2dac1e51f2a096433a8ba11a8a17f4089845d018a184491a85b7070e1edc3cc85b49f2b19d46a281e504b2044c0628e4b9d2613a41728e930b6e392a749c5c106fa1b6a3dbc2eb0f6d392e1c6824b1c95388e0d680c69ad3186c1768157209e384a6a2cd4503ca044c12c91110496031435383a5070a322c74987790511351608981e504b2444412586750dae19fc2dd84c7018a35141c282890ef20aa4711875e9a8b07940898259074a4442658c73b14f11a9656d8ae319622bba0f2d16f08ba044c12c8d691e82408c3528d4505d60314355849520860e140ef896f03ca3e52821cf410b82053c81182eb074a082c03890430f2a458a821c0190c1e38c41fe8e089ad3044c6a282eb04b203146b446a5a2de1a940898d4504b203148798f412046410c8b387dc976b47b45da516782260964062916f1a8a1a948798f4120460ea4821c5fd05d610b48b3904323660e3c8cfc385049a183c00a5043931a261c4998bb31d2a38668f687e48d4b1a946a2916f0d56124c82187d5085a3864880c75323f1410e12c80c523e61e5482146a5822609646a2916f018a1a94175921b02aa43cc30c8015049a0e140a791ab08a644028b7c6750cfe35140898259018a43cc7a0902322c70bac3079248a1e70bac6b4cd691e6d424e3f18698a087044c12c82eb233d3e5630790429e6f16ec2de84e91d4b053c0384d4584b2044c06290df0bfa3d041588951125248c44ebc03f0082275a2dac7a105da16d21d8c259022644441d887dc8b6b254448d801f125a424c48844919aca1cbc6064259822603143cb879f0a9215446a28ce504b235dc24b42598226394c75285511a8a1524248845f0d4647043ac825919ca314c3cf8113018a43cc8f18f37049a0e342da91709d4b489c2484d458a9212442a8879b0226031434e86a123d235144ad92369a8b1e6c24885490cfe412427786a108f247a434e8113018a351475287590f3e1e6c87991e324913a9634e867f0f3e1e5c3cd8ea4969f1b8c5a78e5e9d4b1fec73e86191d4a1d726a2c5510f3e1e5c24b44918a92124422f849519ca314c2a8879f0f2e1e6c089916f1a8a35dc36a8951008200fc496872b0c66458c6234d45822612447ca854908c201bc22e845f041612546728c531df247d48798d44a3fb47f453f4d458f3e1e6c6a2924aa3eb15442168951123624548bd8910a2df152422f849518a647d27cac4910d4d334665289c4892315443cf8797018a124424bc041007e0cea248c1130cfe125c24a8549092247a48798f94892f19fc2a885490f3e1e5c22e842d092e116c03680fb22de254401e89631236010401f91630f6225dc5e28d2919a145be089854923d243cc22d84ef1f2b1e7c3cd86ad248e3a1a5a3c9490d85125e2a48551085a2d1c24b89512482258a725c3a700e135a61d290f4892f125c2a8845d085a2d1c4a88963123600fc65a80d719a33e5448b4b478f3e044c062916f0c1e184c2da8b47002928fe12380708f6f094c1c6445d8226031416f8cd108ba13d42b490ed0756392c1fb445d99a235a42c28a3b01d603cc062895b0a92044c3db8a3f247a41b422e91ff204601bc307924d040e334a926c2df249948f616f84530d460eac03890f523811ede16f86750cfe11643d087b7216d35a666881131ad212542b386ab0cfe11641fb52338e5a1b8c58b4d6999a2044c06285490ade48cc35585490ade03ac07990cb05be124c229923d075601c41c2824b048e254449490df122e244449685fd068a35a2919c0eb01e6152416f867f08b242dc1d58071067a0e14125824712a224a486f85fd246318446b4892c99a3044c062923109ea2d7466883ab1852055c9194d2d95d62bbc5708ab50f56192469652478c1e492a91ccbf5236548c691c8113018a48c4923524d802a09346514cb199623a42923c2b108c201bc03692470dc9492e00a90431d4a0a943c55249802a08548214cb992a2022c04680891971491e16f820703ae328a922c9fb110d43ce0aa90f2a4872b5c65a8abaa483032465a5239822619fc6699238a47f46d412b5043a086005291cc67f0226031491882b12472) (q (ReplayFast.packedGroup 6 0x13d4038801d0cfe031412c8af5161e1de413c840884b3170c0bb8159033a023c27a80710b8a10b412d82cb08160a2419e9115232e0d3c3d88977178a2fd468e920883c31e7c2d78b5e81fb385433f867511fe047c27a80fd23ca412207ec8ff0226047c27a85c5018a10b40f08071029e060c7a383870f3e0bac17685c30fb613242638251011203f20f0c5170cea044c08f80c5171e1234249844b06f21d640f085270b5a16c412c41e1818a047c33a8517171e112c1bc806b11fe19fc08984f50b8a10b46ee8c8101fa05540f0808881fb3f8400a80fc971f145c3564b1b8c5e102228bc113018a1a745c888ff0226047c27a869f23d2116c00d854f0b8605dc28b867f07560b7c8d1451791fe19d434f91e9023e13d4089845b0a9e170c0bb80711d920554062851693af2b7c5e38abc8f6b46648bb451789ea01c434f845b083a47a42e2842d0596440c65c8409080a005c31781bf067a149c2d3872b171e1ecc4be897511be2cec5d991d710ee22f43f343f787ee0b7c13b851686f33b2412585b1098e07845af837907111976881838484b3170c0f08b5f05da1f6a104d10304962c9c10482cb04b1187e34e86a308c50ec61d88ad28c37326c23890bc8763461464a41138226047c30f8b968227047c2ef8112858f0aac32e411391fe186c2fe811f0b8a10b430882c7022645945e387b482270b1c1d88112858f047c27a85e100e2188c31081130d4a23fc30d85c5018a10b4163878b0e562c6c30886130bfa0dfc90187e513322fd43e6838f13ad2c6e089811f09ea186c3088623018a112c58d811f0bc2044c65c86a493cf36dc546491ba2060e2247fc5db023d186e0898423023e16a490586a48b4f3abc5764113823e031408984f50b56425c2d385fd0bb6118422d891b0d3e0bb417586110c35078617582470719047e08f854f083e1f540f085ba888f39fc3dc863683cb161431b41e1888e279c08f841f084607840f280c511fe107c2a7801b1a8a314c69a4d458d4a107c2a7801b0896113c04985471a6b170474b8bb502e21ee431e48ff88a2153c2c291508dcb1e9447f46a58c1e184c00b4447823e153c20f90230c1e005c21181e1018a07944ad85c1029e279c223444d8d4a38a45464447889a111a352ce291e7a29e222ec38505461012223ccb9003a006c22382df07461b941c28277040d111e65c85fd003a082465c842d0d521a94223838f08b932e633f844f1903440c22ec45d00e1113600d858508992ed673f8e9697430b2c1bd49e7823e07944f3841f0a9e184c351869d1742441c2e04ba18b0a48ba4f3c11f17420792226c44d0ade01c4121910313ce1e641c24ba18a9e108c6fe41e5823e107c2a781e50b75294e589826914a52d0e0f487f29637183c3098017059217f44eb840b222a0cf49128b1b15463c248f78a7c963748943d58c4512ea215439d904c83cb047c0f280c516861a9c062811f03ca2c6a5a1c44b0d5a2c6e00d841f0a9e170474b8171204637fc4ebc60f002e205e16484088fe32a1c0fa8a728da72ed43d541e583ca0ea43ee81e58c22079232ec2a50511145e1d5838488bb090c3f841e583ca047c20f842303c217f4216845d236232b44cd8e19236d117608f81e50763112c35643219bce342455741e5823e107c2a785c1204607940a780c506420b7c355844700e20eac1c2824304ea005c1bdc5170a4a1e2a190c11f083e153c2e0902303ca053c00e860f002e1aac22380710412090c1638259a2060a220f2c14f0cfe113c038860f002e090c16383a5051107862a790231742482c00b411f83ca0964089845d018a0c8432e837b104216ec86f8b43102e47fc67284950ade37f47ad879503c2047a1bdc1131ca6044c32e825906423d042e0837b20460ac40f2845d018a0ec436987a30c32005448d8d3503c2206470087a30d5212542b7811f1eb5246e33a87a090331e8c71246d3822609640f2865d06420e3c2fe842d0da6205c352cef90d4a47b43f2899b133224cc5fa91b316351b4e19080c50226117412c81e50cba0ec47a085c106f6053c81182b10d3a1a8c8e5845f00de13bc10586d30a4a32041fd8dfd0f2a078419946d3a4961e5476e80f50b0a15ba1d8cf41056210b4494808d12b21b4c1d8891a8cbb0c840f28259022603143ee865d21be3cdc17590f48cbb10b47a082b12046197430c881905d637b400a481992522564369c6d301161d7473e46d38d3a1a8c48a891f1cfa1ba4238872b103119767a090230da6197448dcf410562470440bc6751bf91b4e7a0902307621976175919e8b6b359c53c43b18d3a19746fe432183ca096408980c50da616d441085bb0b7a44441d88b4302aa0df41418ecf09d2472c26388170cb60c8240bc4e92396131c045875f0dae19d48e045b58faa03140898e490b6a1b4c0f2895b018a044c724891b13ae205c089491b8226096433a8e93102f13a488146d384b2044c0628b270da61f7440b88212222022c046824b070a322c7a7875e902f03140f2895b0da603140898b27102e246c4ebc2b12381246e2db838705da470240bc6d3018a044c0f282590cea1a846d091e909d216dc1c4824b04a201c4166858513b628ea369c0c502262c9c2dac1e50d3a044c351906d05622454488842d08ba246c0fa8ba9125e2ecc046808b007e010412c91ff0bfa) (ReplayFast.packedGroup 6 0x29444bb897d17ea25244b08b3b1bbe397c74d86c320a21a540b784d51fe50c3e5718ae90e5a19248e989e114a232bc5fa89491bbe397c80b8e9b0d8605bc26a882d110a2254500822d167636644be895f0f5a1da41a0828d057d097e12c859923da126412f863f061e17f470c899b133226746cc894912c21b4c4ec8a1515ca2bac56f90eb023e368c37180a90d821b0c3b384ff09a2105c25781c91d790c3e16f91ed061e264a1bccc9d0fcd0c3e33b82df061e0cf45bf430fa3da1eb44ba8bb30fce0f142d5853284bf09648f6835b0b320c3c2fe8e19133626644ce8d99186225244b087ab14fa2b945758adf023e41cc371864909221b04361876704be13fc268841710210c3e24c80c50d12080410182df04b20c3c5728aeb15be1b8c1bc87970aa20dfa1bccaeb092e25444ad849712a20b7c2e283790b621f24215898d08ca366408f430fa3da3a2418744c3a1da15ca24bc2df02ae0de4410430f84020b7c18787970a9e154424b430f8d5a080416f85ab0986080c28b85bd0b76053c0aa8071097a022c12b8385061e47aa4c9cae515d62b7c87585ab10420f142e28e5b0fcd1b4e2fe86d292b716f42dd814f097a01c23dcc5c5094a16ea24cc25923da0f3c24c863f0f2a1e7432b853302ae16ac1c68b5f070e17f41198257071e0aac3dc8ae515d62d3c56f47b9988a0cf419945ab82ae20845af85168a67195c32a879d0f2a09e613c91488933096435680c509321a244b783cf0f720814175838d070a16ac2db91030a7e13ea24cc3cf018a12640aa868912de0a64175838c893314cc12c87b9040a0bac4b78385071a05d4038820503aa25bc35687590932005415b83ff117923fe2a490ed0ae639542b548bd8a2e125224cc0c509311ee64b782830ceb0f3c6d644c389860232299c0c50d11126629984b90a2e13ea24ac639093218da12cc0c504b2194c2788231092a44dc309865309e208c489b86750ca613c4118913702aa0f8c3db8816892b0964329823109e2031424a87b90b5a05540d781ad0f6e085c47f8c29117a1a2247fc1af102f1a2414cc96f053208123dcc49504b2194c11880c50f720b7c34482030402085c40b81af035a39e445ec30f0661205e2fe8653046213c400b80131a860f143d58975176636940a783ad18511f6e1aa91188f73194c11884f1130a2c3c36b86db0e5616dc3dc81af05ca0e323dcc5fd002a004c801922d1221125612c8653046213c406284950b5a1ee433ac2df0d12080c10086748b5f06ac2d747b98ca613c411885ad0d1205544b78b0f0f7208141e987b68f730a0c0ff838b0e2b0bb44a845ad80263f8224ac2590ca61a7c06284950d12080c10082df0b5a19d633a854f0aa2022233ac155192e44442e184c107c6425a2d6c6530462085c16f84f10ec6005c241801311de244448f803308e21eac4bb897d12ea2f1446f8bb310aa3c3c30f87970a923b042d689630e561d1c84e86d522ba20ec28b85b9075a23ec6268489008a3ddc0dd80ed0309187e28b91108b5f0604063449584b2194c11884f1018a194c3d584950d1116b65db83c5067512564b786d70db61cac5db83c50b5a12540aa879f071912564b784950b5b25bc00a8205050636b2118c74f0461145e2ee91ae8a0b3c7410244f1898e1d3436a449582aa0a640674463a03a0e3212cc4630d3e2adc576809704b1124e1e79146891b0f4440b446384b217f434f89930bfa0c82188c5db0ad5096612c85490aaa1a7c3b180c50bb62f7441085bb0ad615cc0aa84a50b0e0324086901d088a0c445288a1d15c62a0455b8a6b0c9211c41a280450f6225f44bf88df167630e424484870d261cfc08b850509b2040c38a8530888b43ac344820304021d6c25e895086231a7c32f87630f5625fc61c8975176625f459d88df01920c445208a0d155e29e48eb8a631e1e11c40228c9f0912136462688f511ee233c2228345022e065c41884150e8e1a4a188c975176625f459d897712920b7c324873b1ab23cb4363820d078a08cc198831107091186155833088531cec6f843798b8613ac1d582c798520e2c156825684b30de434f80c51d0e150c29e82c70852053c12c8070858f440c3cb82c71d4a16f21f3cb3b17660e0e45e8f2c86ff43ac3d086890a9e08044a843798bba178403880c522060b1c12cc3cf0596440c20482e5044206e45af838507ce091c13b825906750b1e3ca87990d120f3c1018c6885330a0c1c442798caa195c01f411f9abe2b7a089c54f002e05542e140c5823e177c06240fd94fa2b5c5958a90818b031413c895b053223fc08f84f501fa118c230854f003612546298ce50226170c2f082c6853323fc08f84f501fa09e430f84610a9e314c8708ce51a42044c2e280c5085a170c2f0815500e23b243ac8527002e090c3ac91091df2480c14c91ed127a257434a820d056e0ae482b876915a909e608f84f511fe03f4230854f0226178467285c30036118c24a8c5304f20b1e0ac819d0c7509e608f84f511fe03f48708ce50bc201c476485c5085a0dfc1c185131d22275a12cc2c7042d03f608f84f5022623fc07e8b0b0a9e107c22582590c3e006c06285c302ee05640388091033a13c43dc840704fe102a12ccccd04b1096e5f1807084b303f4585844b0d5a03f4585841f0a9e044c2e1801b023e05dc0ac819d11fe))) (q (q (ReplayFast.packedGroup 6 0x29c436989109163080432982030e0a434426084c905ba23fc19e8345122e1544329870521a2130403880e7029a0b746f480c7065e22c248bd119122d23fe32982dd04061c1410090d1098201c426487ad12ea2ecc47f8bb70fd21cac2fe86d718d6485c8da808b12b716f46f480e70306031c193831891ff0b74329870521a2130403884c909e20f14408814d01ce15440638de9064e41aa458c6530e0a4344260807109e21324408887381ce053416e88731bd12046044881090e7031c1938eaa9023022c1a491ea8da715440a680e708e21b4c06344c38a9203cc26145b3829a16f2124c06906421c1434f87630952092457585b31565111641d88fb088916ce5488aa305a20e5453e86530d5e197c02686771142366423888110b662a4455182d1072a29244ec87e70d32266410d8bf5115e0c141bb900d0f9605b42718fb69023228459a8b708cef22c44cd836d0fce08cc6fd424980d20c84382869f095209220c6c1970319092612487ab12ea2ecc4bb88af17ea194c2cc867713e2289453f8a7114da0e546ea82d11e1e204439586d7046619ec1b987e32016059471c8c2501612046238897d16762edc64c8699078e0f2432688728cef1eac32985b30ced1b4e07f8d848d670774017467b872a0b441b6467792fa25d45db8b3b176621541e283c9009a28a44dc8a8508e232647878d3f0d32192c07f820d1b920cc40808619869e295a124c65313f228b454b8a6f150616cc1a087ad12ea2ecc787885512fa2cec2388d3f0fce311434c8197049116de1a0834514ad16ce395898a831b063408c4445890e122426c85308707182c3f64321870601a434f8763064229444f08a1d15da2a9c5778ae315022adc69182110f5625dc4be897512fe2fd44578c051676215461c8c9b0e7a11142d987cd0f96138c37886b306e2059466b8d3e8b6711c416e838f072e0e641a4831703d2080c2d98d85032e340a2d9ca1d13c2294457e80811632225426782c122323aa4535444597ea08441068aa7143a278452883c5088a1f343e584e30de234fc07f819506622bf419e834b163229ac0b68169198911161ae896886431a7c696838300d21a7c254832113b228545248adf15662a8c39d86491fb2326c49e8b3b17ea25244ce87e51e1e17f42d48aa3149228544ec87cd0f96171436f84e30de23bcc2e98ac10a922f742b985bb01d611122d4c39707320d7c7a88ef286431eac34f897d16760c84248ca79231229c2190c69f0ec612444ba8bb312fa2cec46f8977115e2fd432f85990b52290450689d1155e11c478783210c1616dc3e687cb09c616cc3a387e3107623ec4928955189a1c042408057201a17543c882d90862268a2d9caaf069216ca2dbcaaf13a22834520897d180a0b741c7839707320d2418b81e9040616cc3a3808115fa225458c82c1099e3aa488c8a628b6725d442a8bb312fa2cec3f387b51a7e16be1e28c828b531cec6af8d591e5a1f9428683c9193611cc4e08a3112d20b646e444a98cf603121c1c0690d3e0e0c91243e789c63faa1c1c383149a2bac5708a7f15260d041f387ac870748a41c18a29151a1eac1f3c97d07ce25d21c1c7ab0b3225dc4be897517ea31244578b3b176612446ea8a4b09c612a4512838314f112a61ca82d1009a3ccc1a08f2d0fce1fa45df8b991cca29045068fee892325f40d0cb3b152e462454f4069834201a471f87110e1e053c8818517092217f425486cf098e132448d838b1f560f141e882eb1e7112a615885c10f3e153c1c5838704a616ca248d1110b7e1e7c367838a80d3068433e806906922dfa187d1ed0fcd01a62548759034219ec36f85a905ca0f3c13d872700da133c27684f909e60ac447f830f13b228545248ae515da2bac56f8a7d15222b0403485fd183612446d18b851336266415e820f05aa36645fa811f1bbe11cc2e98b0c861f06842d484a905ca0f3c13d872709f213b4279875906b60c3c034c2b1079e16fc2dd81550a9e01a4293848f0c6509ee1d2827b070916a625486ac861f1b4c577830f152912a60d087190e36053c24cd103092f0b948a14427975e326a1bfc61916810c262388ab484b30f3c1c241a184b20684511425f85da12a212cc0c504b2097c329837f0b52125c215892d0aa212641848427232606bc89b442b8a9e10aa2d4c5a90612109c8c981af0b590dfe32982eb1aee094c1bf84c1098e1b5c0ff80710ebe053c8c987b68b5316a42a7855112a116a6215849912a1125e12f865304b2031424b82df0d12080c10085af0856187c2fe8309246a13042d485b7075642bc73c8c291c2616ce1e2916c8b5f153c2a89237003e1eac26085b90e6225d41d58bb31bf230a224bc25f0ca6096424b8309246a132421383c5232606bc00a8f38884f0c2491a84c90b6e16cc2d484c10f6e109c7ca449784be194c12c80c51fba125c2a78551246e131c2dc85af04a61edc36b91930ebd16be2a78551246e131c045875f0a6725bc36b4497818a096412f8fdd0ca610ac24c9237092e1304263825303fe1b5c88880710ebe464c7a3449985da055c2d588210b862c848c984c1098e01c42d78012892f0314215808d01161d7c36b824b0c3d10ae264842b0daa148c91a437f9aee094c0f384c70dae0acc3af425f84b2097c577835b15da2a043d58ae315d21cb432491d313c2) (ReplayFast.packedGroup 6 0x372420b8b488b67313c0348a770e7603d435589bf16560d1453082dd230616cc88a84f701892cae5908c44937f1cec23e89bf068a29843d5897517661f94587c5fd15e706fc65e49bf947a273439d8ef90f5a31144bb897d12ea2f1459d8bb31abe1cfc8398f2d0ac206644678e271b2e2aec56c8009015e156c92187038ba2110a02bc3411062253c381805721de0b544df48cd83ea0d043d68977188219b421b856d86821eb44be8b3b0d261a544ba8bb312ee31143f3850d033242046e440f5989e01a407a8a19149a2b645708a7f204e2a4c1a087ad188a333c4be897504222cec5d98b0f1abd03d60348ef90d5611f45798555119a29045698a8d14f236040fa83410dbe1bf43d680c512ee25f46208c49180a2cec8c3898313762a7c49d872b01e9110646b844081eb15242a285830bb637ac5de878b1ff615b40de81bf0592384c07a4b218bfa457a49dc7ad12ea2ecc4be8b3b188a1a4c3f385610822233c22048cd8aaa3be423e85990e762c846578c4117ea25248c386cd18f2340469d8b5109be09b40b7893b119a235c673805d00ee3fb2590c73b147a282453b8a8b06821eb4622897d12ea2cec5d98d5f0e7e2c3e796850d161706640268c0e95e73be45798a41141a27445698a8d14f22af41a08d8103ea1eb437f86fd12ee31048c3843715ee0b4c16a823f16192bce39d8ef915e632bc12cc6e918822fd44a486cd1a760e3c36182331c4e0b3c17a836304b22a0a579c73b139a28f453b8a8b06821eac57b8c4512fa25d416a88230c162cec6ac8d5f08e637224ebc1f50d991ee64a48bf51a021ee45a849a38aae0c1a4d0d1330669264e39d8a9e8fbb33c45254069999a01a2190c3b90fb9092638b908a80d30c84034824915da1ab44c989a10692194c16e84a9122210ac48b82030402434449684c10aa201c4073814d06321eac0c1897510aa48724d0ca8115de2a9c5748aed143a27845288a9505a20d041ca8fe7210a1eb48d4897701b203445fa8c490f961be44298fc693272a045778aa715d22b8c8e9872d13262fd44d08e5e93271cb449e89932331268632489490d860d8c4b4499392ba25dc8ef821f0f592546656894a91ff174c2e88d1e864301a41908aa30492008c5488349064209240348aa300462a4416e88ff0ca612a4488842b122e080c10090d112a2130403880e71d5523fe124832115d601a447f498b8202365a47fcaa314fa1ab45728adf0dc6192439888ff12e326645fa8f1b1cbd23fe23e8ae515be1b8c3248731149228544ec8e190fce2ffc787860b210a20ec56088fb0cf224f44ae9073023e1d9c6cb902b05b21744735467997ea25242d48e5e8b67162c47f43218b660c8403482490d5a19e43d5495b820e00fa48bc2dd0d120c6c3ca86550cae483233cc47d05ba12a44ba8bb310aa245c33c8ae70e621f9c1e283491222194c16e842b0d661a241998331040608043cb9211007e030428b921c8cf3194c16e84a90cf21cac4b8842b0d121b5c36a8203040231ac26080710116039c81e46798ca625d45d982dd09521f9c3f283c5078e0f242fe867913421b7c21586890406080486884c1098e01c4408814d0aa2256a33cc5fd05ba12a41a489110ca60b7421586b30d120ccc198820304021e5c28b8679003d245e4ba8bb312fa2cec4bb91ed061e0f1c1e4898b13ba293453f891715c1262e4ba8bb31c320f241e391ed12fa258423e898b1a8e264c4d0c97717ea41f44be89611a8e25d45d987cb0f921d9c25a839909b640ac47a88f71062268458c499392ee2fd483e83c9078e25d45d986f90dc628344e88f0f10623bcc84290a90ba62af24c5d1ed12fa2cec4bb8a4513aa29ec56e8917a0e6357c6cb82d912d116ce0348aa50642092453787ab15421cc4254859912ee25f44ba8bf512922cec5d987e70fca17f448b85b312e319f438787f28b67194c215868904060804868851711f213042a885b300e1245e3988a2d239a2a7c10886490dc6357c6ef86c10ac221cc20b84d5118e12ba488c67d0e1e42ca47fc54915e521ce25a850d12be36646af432180d20924190865311fe476448890852352008c4fa89b9145247648a78e8b12ee25d44398bf5078e0f24411907d106242ac8544911a29e12a45378a830e620d0462287ad12ea2ecc3f3819912211ace01786b3042a25c2488d14f0e6229bc54183410f5a25d45d987e712fa25844bb8bf5145a27e44de8f0f210a46a448886df0f961f243b485d1057622da488c6530d1225bc36b86db098e1d7c1458c0e91ff0924356487392ea2ecc3f3887305a23e6a339cc4917ea292c3398b7090e725d45d987e71f363d0c369c97717ea30c41ca8a4b0dbe19da190c06904920c821aeca9715423ca454f4321a3da453c8ec910b06424764745897723c225a45fa835d1cbd0c86885914f0dc647b44de8a2d14de2a0c32483410f5a2c5c622897712fa47845fa8b3b0332397c6ef873f09b622da124c06909521a7c19086530e0a09245768ab710e61a24101820121a213042648071224a1b4c49648b188e23612439caef154e1c1432984a9152a0b441ca868915da2a0454a834103d22f92124c3210e0a194c03484a904921a24101820121a213042648071116225442a88872916312a412483210e0a194c344820300d2080486884c100e2132434f82dd1162)) (q (ReplayFast.packedGroup 6 0x3f416a80a11e19015e2a2805722061f943f4872b078a1e2c40f8e4900b60b243528714927735dc59384c122051c0e17685aa841317f45488aeb14fa151402b881f0e061cac3a6874f041216b455181b9072a013424a8cbd0b8a44f2104c93b04112c163a284750d25260610b83308efb011c034877d0d5524ee1e883d30b591df62a2877d0c26183c2d6874f23f11df62a28057222a1c0c40f82cb0e9a1d3c49d85ac832731044579001105a2c644428afd03260dc4778836e81eb43b4889404780d21aac07a804713021c2c3be8d7521da2c12585c14f074e125a582c5830c7a05e451d4981808e031403483110d5515b60098fe2886b14043494047808e01a407a86ab086a2c145048a3d139a2ecc42a87e518fe1fa44c087471dfa2eda21ac04700d203d435584350c8215b45838981867a151402b87e50fd21cac1e28981103e06f4309860f08160b248f5456d944a27c44da87ad188a25d43a28747176621542b649a398fe3bcc3f448bd87323bca2d9c5d320fd10d6023806901ea1aac2a28057086a0cf41a285b30c26183c58385450fca1fa439583c5130217840de8bbd081616441648f768b67151402b87ab12ea2ecc45e87e4886b011c21a85b2930335d48ee45b38f5a25f459d88cf0c821b4c4bb8c4118f225d442a8bb318fe15b65db87e8886b1eb44ba885512fa301404c809d045e418c622405b870e0e140a785b2808f313c02340578e1203142894047808e01a407a86ab00ae29fc53987ab0a8a289432085fd12ee25d46208bb317ca144c40f87030e56097421a87e680af1eac03486ab0a8a011c32085fd01ea25dc4be8c41180a2f9402b85130ada016c88a881f0ef21d343a78dcf127706e46ab48cf84221d1c72648cd89c619a202dc5450a26233402d456d8a8a233c1a2856d1441233e5a18f78919b25dc4ba8bb3188240042fe84350fce22f6395881f8a8a1c0c3858b648e0701c40de88bc8b67092c03845138e1213042ee84fa80b725dc02c8975176625f459d89fb1882400463c864100b625d45d987e70e562efc51a897d16761b4c2a2860b15fa2c640af8d7516ca145c289405b946a19044be8b3b0da625dc6208c790fc6066483986930a1a02046cb88bf1c4e0b641e5405997ea310437e901920f5015e320897d16761b4c4bb8c4118f2301462486af0ec6016c02c8a93158647f41a088cd1b0226ec336874509c210dc305805680b319044be8b3b0da616cc02c46d3807600e434b45b392ea2ecc4bb8c41200210d45df8641165625f459d89fb18f22fd45e28b84886b19044bb8c41165625d45d9897d167627ec63c8bf5178a1f8c726869300722eba02dca290682429202cc975176625f459d89fb12ee31046028c4917ea151432085fd08fa2a1c3f88a35068236044c190210cda1b7c54c893b0e561e2c5b282b90a2e22f41149111104206fc200820d1ee9011e03480f50d5629dc62787ab12ea2ecc56c804712ee016431f84350c9a192c3058f0f00b510d614587470fce0f141e38a9d05be0e8c58090c3069205546ba84f123d5016e2a28abb141228f44e685fd08fa207421a88d11012016c2218cb5019a29842b6c5912029016623e89cd147a2aec02c87e70e8e2efc2a289770bfa10d412e8517117a45c40de8d750a2701c426084fa886b2fd45e28abb141228f44e68b850ba2144c0a2c4e10f9101664be8b3b12ee2f143f1819920e61a5434982110ac2233c6cb84731c4e02bc2ad87031969011e56c8abb151601643d5897717ea0284326864b0f2218fc4be8b3b180a2f144c08341141228f44e685fd08fa166421a87e3009a06647878b0b04220a447fa8699045207c42bb8145103e347c02385d11a25051642c8803028a417a050c39d014110d63f386d30e562a7417283cf163e092c45e81bd22b9016655d87ab12ea21544be8b3b12ee31245fa897f0682282451e89cd0d5e16642b687e7177e1d1c3058af7103a20ec16982d511da0164404805b073607c44e189a30f9901663058bf5178a2e1402c85d1086915b63f1869308e615b207ac0690d5603d42d98b8f17c5306e4bb8c4117ca0c462a4858306212f962168d9f01892f8e53c8ef917c5290e13b8a4297c71eac4ba8bb30fd20f144ba885517c60cf41a28a630b2206fc5de84070bba44525f1ca41141a274463f87e90fca1d1c5dbc57b15ee065405985790102365c45f82d707952e3e2d9806915a63be43558c4f0f5625dc4ba8bb315c217f453c915f12fa2cec4fd8c4120022fd45e289d1141a290455e8b2b171e27445068a410fc61a4c5d7c50d17092e3e5df8b858c162bf458c8b4f8ba63e7c3e64b2b887e1bf433449bf8a123fb22d9c0f500d21cec2d989bf1656369a5a0c7e5133225245fa899b126636dc3668e911a762d4426f826d02de141c7898fec9657313c51289b514fe2cac3d54b3591a61e7c3dc4b2b92ee25f44ba8c4117ea2cec5d986cd1d22340469d8d5f13f63cb413684df02de21d24dfcef91656313c19e8de7137e2cd452649bf995e3be43d58c4118f225f44ba8b3b176635644df8d5e966b0b7465788d398822fd44694b2b989e2caa4dfcf2d0e7626fa595c7ad12ea2ecc796897d1676357c4bb8c4118f22fd439d8ccf188a2cac4dfc1990a1a25241088039010222fc1e589bf1c4d2cae52682dd0692234a4dfc2d906ce) (ReplayFast.packedGroup 6 0x348212cc37f0ee2367c34e83bd1df21a8c12c8aa515de2b845618ab515b2409c64d893d1da631045498b4316d509663b88d9f06a20ef41e2869d1df21a8c1d88b41173a2abc55b87e713322cd412c4b9d9df2326449e8b3b188226743f391bf087a3a525a0c3510f4a3be456d8aad15a62a748c58471127a250c4b48ed311320b3c545857d0fe603fc5ce8b7486231ba454b8a31138218cc31c8593037a296c7838baf094a0c421d8cd9f077a14f4048869d1df21a8c3be8c831a8610f41d885c50c7206f41fc80710f162d0436f918d165e2c44596898f1db60bdc3e543b1887a33e464a8b430761350e557873b156d320e77b8ada8efb2af439d8ac48ee3024403685dd09723c1a1bfcd9f0f463b3c1bf87f70ea61dc4062877d0a9222d42f185e707be320a3becd9f0f461fdc3a9872b06fe3b3c34e86a307be350c00a8013002e247c48a89290efa258a6dbc27d050610226d6c16d0b4d309e06c8c269b4f1e543fb4da58a3e1332466c4df119936863208a8a9b3f378c0234d9b8a2e033c2dd4d698c923a62679d10919e5351688d83eb1b9d350e1ee83df1b9d34d65618d1315250fb61f687a706fd34b63a983dd0ff90fb63d38d2d0ff60fb42d64d2d8f4e0fac3fd4cb98ea232e2278c65309e106760ce832c99c7400c1ca90ce916b338c45a81a70659348e32991930dae31ac3444d219d66475268cc0471a0318446f14ceb8682260a674c7b91461339600a801712292e461f28b9099af340c5564cc5916a25cc18d81fd21d932e63d39126995f00c45424c9d9a062a5a641d1f7002e33aa640c3eb0ff131e62ab866c98d306f431c4c538f4e3742626c5490b7a0cb42b944c380d6130a614c7990631309e0688890983717942a487d90faa0ebc67484f709da2f968c088b497c719045b488910cd12ede541834314b124b67698f008d9f1fa45df8c268d4f03bc51d40698d9e079a023c04700d21a9a2d3c05d124a176224ac25303cd03f60bc817b0631011e627804715de03f40348aed0d562a0424a8aa715b6190430786130a8a44dc16485a7176e24b460d87b0925b28744f08a510b322b1449687b0976f0d1453581bf07ae4812496c64112ee25f44ba897f18822fd47138b3b10aa4004595907b05b224b421b87cf0732269224ac04700d21aac57780fd15da183c3098545226e169c5408adb092a2a541a089c3975a36a22d3c2c90dbe3a743a7878a892b183c309913707a20b7c1d1834908b903f662780fc8413162c86540fd81fa01a461440fd8412011c07e8aa715de01a42cc8ac515b619045768a1d13c229443558a81092a06fc53583450f6225dc4be897512fe31045e28e2716762154595900105ae24b42d3855b086e03542b08d1e925b190471382d705b2310459585d31a3e339c5f188031d22270a104c04701fa2a9c5778aed0b8a08247d18a948ac3452c40142098a2e0b2c2ee91150b8a011c562806915b6190457686ab150215146ab81bf0c5a29ac02583450f6225dc4be8c41178a2cec5f2849d08ca1a4c1a4872b0f16156c06490e281fb011c0348adb0c822edc07e91791042158419c9103125a1c2410440fd8b8a011c5778aed1a32011c07e4bb780d22edc614d15f0d552ede1d182ef06b6011c577806915b6190457689e114a22b145db85611d3a2b8c6578c4117ea2cac3358d011a7609b42e9839e976f011c1d180fd80d22bb42e28aef01fa2eda5f1c4371c4e0b6416b88028ac3208419c892d04a60bac593838b034e053c6ba8560976f3a7467940fd8bc2145c6ba8bb7049603f43a6874f04be44dc496815517830bac1c54bb7849603f47ac825f12590ab61568386975f1904499890d1b32222c7148b891242356416c84371b912e3e47e8d12970b0b243a78f8c96830d2416e806f1e0e147c3c5828521652c862c38ef49617189c0df910c95f3440c1e88408946f006407b48eb9ace2aba430c2f91969207e13687ca8f73027c04c8ff683df10f43208c4117ea2dac5958851014207bc68f882919ce12cc71382d5101211ac430477f85f2157202bc709018a015a3bec6e91cdd1c562a4856a8d4b2a341ca8a9e8b57214468f45618cb613c4118c2310029144e0f48a3684631d3c8e74209898235da08fc18100e1044e17685ab1f4e004a07ec659099213c4118811280af150c2894047989e011c0348ad70d5616645758561008e03f4575806900ae1dfc36f8ad70d561c2c6ba8aa314fa145c0de8bbd0b22299c08f8a91072a2f0208fc3b71aad03f60238aeb00d229f456b85990d4a047c104854901f91a9602b8b0b1ae9015e627804700d22b5c355859915d6015c2b0c11f1642082207ec599023e17f456f873b0c820d6c3dc80fc823f2b7c39d8a4913b22d043f28d9b023d0826560806915ae2bac56f86e914fa0824551856115222be46d445618bfa27645248adf0dd21cec320859906922cd449e8999023e1cfc8398f2d0ac206644638d970a1b0b64597888b087e26fc188c94b16a108262fe8a7d15be1cec320835b01fa09641a48b3481fb2b7c5248a15127a266408f873f1e5a143484a405780d21aac02b80c50621016e32d82eb1c59015e3be80690d56011c1048ac115222bac56b864114fa015c4cd893320022cac02d40578fd2015c0268aa280b72a4456b8641149228544ec899b133224cc475888b17ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f26eec2e1225504de04981369b5f134c7f64dad883e381a024c2870091367e3998afc9b3702b411e4d6b9df2389a392c4ed0e49348618080311139342e68e89f897fb080485a44f189ea1a0a250ccaf0ca61c1467c84f10d06163c2a28bfd094133e632987050d061a148f4903898d7482c63586da99cb00c44c34cdb8b1e32fe1a887c2980f19046034caf8b263c1264ac7a51705068e19f81a298f702dc5d14c7981ae0e54168896711fa261c44e8d291496199c1824c079f5a301a1d8c2dd0aa2153c7ba83b119b5301e3208889165a10f45b191570cd21cac7d240f7817605cc07b49f9859e2ce418c496595161b8454640b7816e24462ef87d51ad6177c7ae8bd5168a13cc65f8f068d67008c56d442b952a2adc7108a8083df257c3b640b79bc6367c48884a9117a02dc02b91d900ae02dc4888d9f0d661a844fa81ef06a21e9425491a912ca301c5378a9714b211c406b8fb3067e27e46d78303071e2a7c0f4842b1e9a38fc0de8c23880e10341eb82cc980f0e5401191c5156e2a047d98a6a92cb0b445538a970e6211c460341ef95422afc53d8ab103de2992359cd9f13ea0d443d286a109522a545478f9b14da2a1452b8471008a301c6d7910b08561b7c3888e3f0a2e06f431c85290ece2594244442b8ca61a2421586b312de1b6c36b84c70ebe0f5c80f919d0665301e16787911bde0f14188cee106212ebe4c387ce9683453c5744a1f95ce1cc45774a1b95aa1cc456d49119b3e0d4402b86a91b3e1e942c787be816f2d0405b84a91221245e32b8a1a922747b43968ae2922322f46cf48d585ba1e9404783d9042e235245ec5490bb616142b54323802a470a05bcde3016d07966118692816f24446cf8b410d42015c05b8ae7156a2bbc570832308e2250c44c857d01fe2eba05bc9111b3e2d0435084a900ae1e941a682dd016e2ba455b8ae308e23a344a1889922e615f468580ff065502de16e87a523da079405b89c113fa28c454b8aaf0c921b8c4b887e71e1e0f1433c88d5127a3d7a05bc1e523da0d343d280b7069a11c445e8a9f0c9236bc50f83c51bdd22f6238891301fe22f43248e8d127a2cec5fa8949133a397c7b786c2917b27445068a41157a01e42be890b121e24345e28bf511be266c84e907d0f9622f43f3491385ba0d343d2832b22e6342a05bd1ed05ba1b7c37d86e30df2245c54f89d1141a290453c8abd040211c403c832b01fe15f44878913121a2cec4cd907319321f9c3c8864b016e402a0f2d1ed069a2b7455891751936192450f893d078a07925d7cb75180e08341e291910459244602b891116812e761708d0a9223367c32984a90f4a0d3416e8de9122215442a786890d66080401f8b748deb10f455b4259887a2d8c86e893d0dee1bd412c4b419b3e015c3548b358b1e238250fc7a5180e03fc18841db80da01bc26085dd1b363c1a0cec01319c904860f480c91a91015e6cf819d1b3e1a740908be903b62b6c3208aa70d462adc5408ac500ae287c5ce8a94943f2b1456d8641175d076e6cf819d03b62b0c6cf869d15b219043518ab5154a048402b8b35152647f41688b4283b7367c0ce81da83df0b4490741db9b3e1a8c090869d03de2ab455d8a9d14ee076c54582d1072a27e45a08a6093f33ecc67d41db8d3a076a0f7c1ef024127d62c98ed083b71e94470834d03b6164c2a8854f143e2cca0f7c6411b3e1a8c02b86af140616644fa89bd145a29bc54c89f9152e11c45ed8baf150607bc46d890b005615f452c80ff06a206fc2c98130975f0d5c88a851293eb19046cf86a300ae1abc34e8b3513ea29c45548caf150a24bc4c3889d05a20e540fa8dd518f20c124facb410327190423887f1087a2f6c5d7819314da1a6e1688f871a51064e21e86410056236c46c8c41178a3b4c5b788550d363554334855913ea28a45b188cf1a06174c3e387e303252ebe52b8a55173b0b440fa8b4392ce24bc5b547f18c8229cc54387f114ba0b441ca833f1806376a5a0c3510d46280c0df8593026204cc31b81070bc203ea289c43d16820b3c4b3892f11fa2dac289855c968310f418c8317019207a463d4b3586ae1e940ed87f322e615442a78a1f9eea0ec60ea804086ff0b748998e0883b70d3450f82dd03b61e841958659242109665e28b3483cb37bc713412186fe367c34e86a304b204840cec5490bb62f742c281e5033a15ba090cef90f4a0d440908aa515de2b8455a9027193611c449e83111da603fc6038a9282430d443d28ef9076229c45578ab7152e2ab409082cf05a20cd41998a8522e6018441c88b5876a3f92090c6e906a21e944b38969125e24f43668da91ab207a4542820d02410ec61a887a51df211c41d88c99127a250c44c8e271dc615f23b8d17316650ec623887a51df21df4641843d062203fc6038335231a0b3c7b643119c1615f4106890b06660b3c71342599b3e1a8c34e837f076222d412c872b0ee214f404883c50b320c4457089dd149a2b0c55a8ad9193610f449e90dd178a1bac3768b358ab236b42ae43119b3e1a8c34e8ef916822e745388aaf156e2aa454b86e90622171459a892f165a251c4b3898f0d860d8c3e74b358dd21b346d481e90fe62a1245acef90f4a0f5c1ec9133219e373c00a8013002e400c4b1891f122a24a4168843d0dd22cba1d8c69d0d46176c5ee88b5034e) (q (ReplayFast.packedGroup 6 0x153c04481dd22b5145649d81fe88f329940018a6083ff1aa45d141238a9e11e43cf88210246053c2dc851513de478c29a807108b6091c0ff8385050e41d24f7c79f1c122c0c1a982728a2b153c8dd8d3882471e7c41085bf16be0e3491f824d03ba00544f78bb50a2a0434091863884f3335c1728dfd0caa09e269cc03f1605342e8168a949a0f035c182488793a22834520888699f327345048a3d110d1f4e3e98e1a99b73dfc56c4cd78cae341a156c2ad071533363748a8c98f346446af497b92ca2a3a020c03f00820cda3f5c3c50fd524ee32987a5079e0b941a8897b206e3044199803f03be24ec1d38e3e98cf1c6471e472780da01ac3934c4f80d6080c5ac40c58d12031434249959aa2120c172899497c72d7c12b4bb58f4a0b9419943e987d21fea4f7c7a505ca379419d49a38fd21f941e2872b00b525ee32c897a932f474456248eb86ae1e945cb82dd22660ccc3138e1f23d51ace88a840c84b335d43c5419398f618442fe8a9503263f7c7cd87e51336243468186b2832731ec3088a95150e28a44dc860f0c2617f42cc8a8b03262a3c7cd800304b21ace75d8a84832736845458c4f020e1acc5498a851be61cec0c98ba28f83163c3e048ad8ca640fa3f8c90b0cef2f145fa8d0b1c4d128619982e9021902de05b831115822a8c309860f0c2216b45768047094219043248ad715be008c16487050e9e1e1a250c61115da011c1688a15149217f42cc8ed31116259c49e89991296263449784a10d1a2b5c6278ae50e62319c58287ed08e6402c463867712462b7a33bcd7d1a8212ba250c61115da184c30785ad0bfa2bac2508ded15c912861ca8ed31216340c5598999127a285452489d905921514721878f0e561d3c36f87ed15be1f3c36185d10ba608d45828ef2862302dc2fe82ef0c220c4433b8aa70c82192454e8a9f09422a8439887e51336243468186bf9d762a5a250c69d094119de308860f0c2617f45f1879105de19043f886770d7e008c17781071fbe2b645568a61072a340c4858c4919f629da35fc2ef0d66008a33bc2ef17c61fc43208aef15b60e5430d8ab71a06242c624879105de27d48e2461b8b1e1a8465f4311816e183c30985fd0c36433c75d8a9708e2364c16787a506a20f5c188461b816e184430786130bfa0b4433b85df0faa1f641438ccd13de313c7ae8bd50e4a13dc27989970c3622b435f888d1132340c5578aad214e29c2456c60f0b1e18f48dc83fd0f7e1e5c58585c108f6006c5da461b915a1df455e8b970b1e2aa430d87a506a20f5c770467785a202dc2fe8677111a22646818ebb15691ace08386a318f119de17786130c1e18442fe87f10cee23ac4d18cd70d421aca4d1ccaf1345335e1688d9308e245d46f68ab693470e5416882ef0046300c8e248eb85a2259c7138987133237540508a4b10a217443798a1113aa29144d18ae88cef0bbc3f882d1020e19dc44688991a0623ac34e86a3155923ae63c888d1c4e364c44c899908e2335c55b84a111d531e62c785450096431a083c1bf06b2164c2ca8a03026604c4083848301f60b241eb89da8cef19dc35182d11b2631e42388a5a8cef0b4460389671c4e261c4cc8dd50142292c42885c50ba21b7c33b8ab7146227044fe89a28cef163c2a28bbd0cee40c23f8c8ad158646a43f88fdf15751fc616487f1037e0d644f14cb78d46336a63ac6a30a8a32da5f1cccd13de3be22cac3590b2a40c248fcd1314d522b60098017115924460098017002a247a35fcad5156210f46818d610d7e242a456c01512c51afe6208ec28a573ebc5f143ed88e6364a05bcc7b016e0fb429582ef1bc645f233bc4010f1d14ae31f864115ae192456f8c7515da1c1455185990d7e2bac1ca82d10a56228433b804d14f914ae31f864115ae192456f8c7515da1c1455185990d7e2bac1ca82d115820bbc2958d3914ce2bcc67c452b91fa3834456898d0a550fb663d891115ae1a3463d891115ae2a8c1688ac115d60e544b387931116261c44e88b307da380c3298de315da1f2c36f852a9c070bbc8a243ed98f62b0455182d10f2622cc4b3889d130e222c4888ad7016e0fb4329870518ea14ac5764d3981ae34a469c83048a57266c551839505a2285452489d905de16643e5837701423c3c33b85d11de6402c1e4826f04ca309429543ed98f62b0455182d11116266c4b38987142a29244ec8adf07da2bb41ca87cb01423cb478786f10dde3bca1f6cc7b07d9244663d8aa3016e24447014e07929a2222701c65f05a22bac1ca8e031bc646c2701cac112ce22746038ab315e6299c67d8a7c9a4716440db863698eb1c143a587fd0f0a1b54691854523d115062a08c749bdb1cc44964cdd8dee07dc5b449718dc625c2503d07d2151111e0bb84468fa71f4c72949a5876e281a489c76312250eb61d68dec877f0efc5ef910e8d1b1a3466e8bd48ce319c44d2411382ae044a6a2c7a71a89111e0de84469c03197c8c64dff8f4e43a26fdc609219901363f0804c92a716144a94bdb88ea2f6a585c62916150dfe1a4837e88bb0f4422e42c785be0b1a3e9c7d32241281e0358a06800b0bbc0024811811a20421fbc06f07ed1cfe324873e934f0b444d346a78b0e1a9a6fcc71f16c930b61688c2c9bdf0d048094ded85ba430a6f4c65b1ce91c562f28714937f134c4df4de78692) (ReplayFast.packedGroup 6 0x2600f85ad0ada209489b87ab12ea21545d9897d1676237c4bb8017002a004c47788c10066120c6a8800900861e54787803d079e124c4088f770b6e400c49080f51c4e19040ce868712223154238804511e6121c0238f1881eb1e4416982d51012372440e87470d2900f600b8013002a010c3cc8555003e16b441291370f5625d45d988f901ea400c168803c81eb005c00a80130692204475683c502b21fa460f85fd17ba23ca01ec0170026005447c801f0b5a15b441291370f5625dc4578c4917ea23bc460900319c60d0401e4043802e004c00a8555003e16b42b68825226e1eac4bb88af18922fd447788c1090635441bf900306823d743c8802111f2338c01ec04d1ffa323c78a8dd51f7e3f9c0b083e680430f3c172833a8013005c0098015003e16b43d5897510aa2ecc4be8b3b11be25dc2418d510c96389c167800906fe0cec80183cf1da623e2004c64b0012005c0098015104a44dc2b6801f008623bc01e80330f2a2e242398d371abe15f476085790e561cc43a389291c0a17f4300832311e6011c07a85db132a3134488842d004126562c18c08904b007c2d689410f6220944bb4941890635444a04825932a005c00a8013104a24543208b43002e00540098bcc9eb71c34329903a904b005400b8013104a1a344ac49959b9e20964ca8d011db23d6c2e785cd002e004c00a88f9003e16b43d58977189215b447788c10066120c6a8894118da3d648018ce3069e209478a8b711fce3ddc713882903d6032c7ff4f5b802e004c00a88f9003e16b43d5897717ea120c6ea8c6d20053c2e1ed8dfe92830cf47ac491d923a138c68f85d504de250262bc01f18ae16b2584cb0918a9007e00f8b968083420c3008f0a803f120c6a88f5b226e005400b80130b0a163c4888041003e041c6178ed89ebb3b4c71388f9059e0f3c19d4f5b86a23d661ed83309687389c41290028083120c00b80151aa2004c5ba87a520060d447ef8041122a0b3c5d186a30ada24440fa8641077a2d0c4b1412b81de06ec0954f518a7e283a7a7c54509391a1e343801f0e621ecc4ba8bb30fca180484288f28d0f1a7c2c186869e8f1e54388906e96c306b408680c316c135163d387f70ff218546a24f43830617ea7a0c4ef09ea18e279cc5871f813cde06a855a9e530e3c8344f1d8096128a78dc7990f2e03cc8074c878f4a321a789c34514d63b8e16e87da8e7b12ac39e86c0967f152c228857300921a224aac7b1167e1b32472c74b1a4d1ad651c8d0114a1193e5fa8bc520d21f242ac827102d6138468f880f00ba211446b89550d6a239406d82f71dc6193c71348e5801202bc47246b5978a156427088c5087a10c43808ee301b602bc0568e270d6a445a771cbc50ab213847d78ee310053c365ea87d6985f180449a44a9895222f24f9c9f3185d25ce2c28a3a817325cc05c8b5e9d3b3a745774f09958e2b3c3748ac89e0f419c2ae8f05956a10f456c4f01958e2ae45648aab0c860c326a6cd4d02353bf60838ad09deb080c0384ef183d20c1a235c46b08de2bfa327cf850c9e1c02771c0df05a61c043288e26824304842ae4ee18aba2b125a6c3d916993b46572822d15bd3b0e23b849c9d7b1eac5754cab86860b546554eb398821b345fa86431a760bd47134eaf95b62b1437a8b109d5707a4635863f0cd93a9628c85250c753a6e448855c9d3315540834e979536292c5444e958ca638fc34482030402434427580708deb2b1437a8ada93d31c2c4f487869d270a0414384089d17080c3424323802e0c8a744cfcb162e13842718bd89ceb1bbc37888289253005c00980151251396e29787669cab0aec4184e4b896a38cc3b34e498df23fc2503c753190123fe83e88ff140d343e1a482dd1a1d390e0a1837284ef09dc12b4e3d807600dc6c24e2d806e3812711c4050816440c88a828702f60f0a640c7a71901387e55f8e8d155138560a6900687d71e9c1f5821505ce0cea3ffca29214a28920d3d14d034e1ffa709c20120e91fee3ca87fa9c132b9c54783951541380e570864315b137b6025849e81eb23ac07a4c63956a318c56c4de584063d321f6c64b07d926563d389949b731e9c19d4d39880e488c2054cd9a47225da63dcad91526360453f4c1b95be2b5c3748aea97c709cc19d471599b21c525abc5490bca306c3ec8cd91eb615ca22dcb571e2e0814037845a96bf44bc4b94b458dbe1a0c88442b1968a0ac257ccdb90fc927be13a825693572f8c1c6493b9a26296a48fc91f158923ae125870b0dad044e15681128c232b1455b8a95150229ac0d18ada820f041c3088c7b0f463d223acd103080d1c0e39589aa820f3aec083425f85460e120c9c47914d1048e156825f05d6022a083c7a90326041c16f83a306ae0c641e7812283ff03dc521838a82470e8c5808407037e03da083c3cf02461d64049808f020e1e941a881ff18221c0c08647598f4a0b941a889f518220ccc1398de48b731e643ca8251163d1456139838c86232b0c56c8ab5152629fc0d18a6882471ea40918193862231ec307861311d6064a162ca9d154e2a840018aa48327064c54141238246183c30981fe84f30b1457c41ff972e0f3c1a8862708162ed415291ea83c3194c1258e3f0db5048e0ff87a5079e048c28b870303c209e2091c3cf0a2a1d6441082e506a209e40918bb51822))) (q (q (ReplayFast.packedGroup 6 0x29b41a1833d03b5097e172840304be09d41c2425f85ca097c16641db94aa06fc53683af0d0e102c20382b90d0e09fc166859d22461c0c0ed8a808e070e3c3438a7b004629bc17283a9066629fc2dc8731233629e2343c3db079e2a040118a6e875f29540df89e30d0e0ebc2c390d505961034205804907b2002429e837b0c750ebe52a81bf0d0e27c453f85c513c629cc45b80090a7a0ebc07f8cad00de01ac16585fb081a102c680838f00920f14540870316c932b64f88a7f0a2e29d46568407071e060c83483c3131a2434841857b150217f465c4cad878a0f6c2418a8093e339cc5ef43af94aa06fc34385c514da29fc1d78407081a0f141ed83cf05962a0453785171baa29d44c38bb3183d0ebe53f8a55037e278c45b80090a7a1a1c2e2838f00920ebc1e283db07e22a04381878a875f060c1c78a7f14aa06fc5368a2513e2102c13f8517078629d488e90690f4e261c5408bb3195a18041d78c1e916f295434381bf14da28944f8818707b204246bf8407081629fc1c7818304fe0f0c28b911d14ea1e9c6568a808d0f06fc4f18a6d0d0e22dc00483d90212101c1988dd10b22161c501812901f705fc07d8e958032085a6e8c1bf177a44a2656c6010b9241a44c689871c1a24345d988231f5e15ec14f8e04916f29fc0df89b5144a14f431e86390b0e17f4307861514e629d454085c9195a24644c6899b0b42167c3e687c9183e0a7c26b8191116d1a1e0df89e31afe39cc004853d0c7217f430a851d0a4a2a046e884070d0e0ea438e8a6f223e0b447814dd18bfa0f141e78dd10fd229bc38b870713360b4453b8f7314f139ce1dd8fda9ba31f7c1f8837a9aff06fc1ec86870be61c743ea49e38592278a66bc7a71bc63f4c66b4d518f4e0f6c6f18fd30ff2185415480089a9706fc2c8863c8397193471381cb0d2d02960528a5c99c717bc3ef4cd78c2a00225c5c4c901110f0617082e3011100ce076834b06310036019870d07822e2c00681831d29315e073808883c718540f145538aa6335a626c0f70631078e30b80088247048c15681e305db0bb4044474f8e9a1d3c00440cf819e408a604c4a51eb51cce85187c8886b1ccc21a876697cb0f640044be18f362f3636b851f0db52f0e1f0905c97832ba456d8ae30dc23aba5dfcab1156a000c5564b8791fa156a5afcab11af62b525a1cf9b1d1d14ae6208bc50a552c0e6818a8484f70e1c13d817700e127a62c289150ade3f044cac0e90111208619c8821011126465e1857a8baf175c872454f8a9e2f824c5c2531781258e3a383c70fcd25661ef83dd00110d761ae8aa2922b435489849118d0a1a0c10188f988b201c2479c285040d23be83385c91a9523061e9838491770f4c004408d8aa2153c044408b8e5e2b92044c089011a022c00444f789ee15ca412c5c90ab1204688183d308111d5656285c915a11c8e56085c915991b3e31c86370a8a165a1c1d00b07062bf2343cbd5080d187e5758af915d916b613a82cc8847108c00e806f09ee43422b6c5831f91120e60f8b87210510a68768be4853f1f9414f87e8875f17241e28191080e16841c7889b132241a21d0c7a306ff3f4c6e880090c2a1d52191c601085107fe3ea868309ea32820edc7a70ff106763ec85f51ce5056627b856a814b10f452d404783fe0c62021c5e5020d00f6521831680670b7c1d787d70fb22e2c390872302ee436410082c6803f2ab43708aae802f0c0c17f816b04e20e8200ac1011009004e02284448013007c00a8017002600244918958803f005c0098015007a23e400f85ad0ada00244ac8bcd20060d043d88975176625f459d8825226e24a439d873f188a00cc796403d803e16b42b68013002e00540048959179a400c1a087b112ea2ecc4bb8825226e0b4401e8929009a20947969136807b40cc75b89148013209489b801f0b5a005c00a80130f5625d45d9800912c600f40ac82dd10220dfc1a483c50f2a1e5c62b87e91e5a1cac39885fd1252307c19188f3008e076c4f487db04aa2d7c38286d6807b007c2d68825226e1eac4ba8bb3007a315c796872b0e6224a419187e90bfa120c00b8d5100260f3c0108b030f2a23ac30f8c1f1db100f600a8017002600244b1801f0b5a15b441291370f5625fc61c897510aa2ecc4bb8c4911de23042418d51078a00f43f287471022124c8018f770b6e035c6f78d7f136e262c2bc403d904a44dc3f1803d006706641ad8017002a004c4778033079622fc3048080807b007c2d6856d104a44dc3d5897d167641cc1e2803d11a2005400b80130012258c6028977178a230401984831aa2233c10886950c962044249880920063ddc2db80d11ed63fd42ae85d1008a110a01ec015002e004c0048963003e16b42b68825226e1eac4ba8bb312fa30144bb8bf511de23042418d51007a400c1a080a102b20d6c02180a50fca06640ce8211052208a424981f11eee20a42e88cfe833b22ec1e540a5803e16b441291370f5625d45d98015002e004c021885511de00cc3a287470fc6029440e4159803e16b44bb8bf5200602842b6834112ea2ecc4578c49002e005400988ef006623e4671804d1ffa1b3c62b403d803e16b441291370f5625d45d98015002e004c4778033007a005c00a8013078a2042021c825226e005c00a801311de00cc01ecc570fd22efc3a3860b1039) (ReplayFast.packedGroup 6 0x1b2c2e8909a87632ffc15d8c0c857b3404576833912690856073870d022638fc388870f0b321b7c15e8e3d04290af66808aa715de1eac4bb8bf514962a547898a80842b0cf40af86df0e6233c415e8a4d154a2b0c3d58bdb1b6225dc4be8975042a182c5e289611766215446487670ed21f9c5ff8fcb05720f140de883b0bb2100c47d855b1a6a2a4c29780d11c0a34fa15ec73102be1b7c3e582bd137a28b454c87ab1c9225f44ba8db112c22ecc3b3876914a61f9a15ec6df0f921cc483e82bd09b6324215ec73102be1b7c65982bd2142351a15ecb190f5608564be897512c22ecc3b38bff0fca143c3f340e781f2340438687050226166471f815f0dbe039c01c83b1042a1b7c382870d1c7e057c680811301f2039c01c83b11a321c4428b85990e1e0af45758aed13b2292455180b70e622a4488a83390fca266c4cc899d121a2fd44b08d031c9241f458c88f70ece2f6c29743398bfa0ce416e83490a9d0af63d7897712fa25d45e28bf512c221545f882bd154e2bbc35a8e4920fa23fc58c892711ee154425a860d032e15f469f84288aa315e4681847508531a4472d42bd8f5e25d44118977178a2fc44be8b3b12c200e43988bbb1b62351c74487670ed2066414d8831103a23d468f88710a5e0af423881cb04250ec64ea83b081cf03e4680870d0e0a044c71f815f0dbe039c4ea8a11076329145738ae9157e2b945508d170f961f241cb85d11a3e1eb44ba8bb312c6208c7798e371061093e0a6808881cf1c3468080f90226166471f815f0dbe039c10acac115322b0c56289c5146a1eb43988977162e2fd43e4907d22c1039e07c8d010e1a044c71f815f0dbe039c4de8a2d15462a9455387ad0e6225dc4be8975188a2fd44b08b3b17661f2c72487690d321f9c1348b1310e9039e36f87050e1a38fc680811301f2346438885170e1e08541278aed0f5a25dc5fa87cb14960e3c0738a94849f1b7c382870d1a02044c07c82151c7e346438885170e1e1cc412787e7133626646188bf50f5a1f2c525838f1522039e16e83490fb62ff418c83b101ce2e2c8c0424f81f2340436f87050e1a044c10a87311c7e057c68c87110a2e1c3c1278429130e2ecc3f285fd067202dc54882dd069244542a7cbfd18ae0c62214ca4913b228540af8e4920fa2f6c779424f878e1cc43d6897712fa311458b8bf51676027c724907d0d32329443a421595de28645268aeb143e1eb458b897712fa25d46228bc512c22cec5d984b50d321f9c5ff83c910623f2c2388f5282ef093c00c80f91a021c3438287110a2e044c71f86df0ca61e5c10a81e70d0208048ec917d02ee1b2415a82a90b8205d40b8840882ef34040bb8b4107ae0d3c15b8331057203fc3d5897d12ea36144b0885508e21dbc3b4857b0a521cc42fe8ea1156d05de047810d07ae0adc19882b9067a1ecc73d897712fa38244b087690e622a9c3398a94824715242648451085103e6388851701f200642a889e9020d03e671f80f9020e03cc4b940f981f2152408340f99c7e041c35389731c7e05e4388851722d61c3c38280f9208216148a041138226184c3078e3f029e1c4428b800902ee13243879103024505de0bb91b50b8105de3db913516a9044e71f814f0e1e044c881898a822738fc0a7854f05da1c444108177011201240c08551022505de41091bb098e170c0bb815700e2371c04442ed85d60bb2750c1bf0b2218d25afc2cf1d422a3c44f83b916be0c5a750c2d1154230261e783a91c3605f43eb4b5f877221f43eb81810e420a143898cd4854b1e9c19982a519ad05f627c8407080a05f41408070824b1e543ce812490f30a9c896400d8b263b940838acb18562ba443c8abf1eca2ac462a86011dd2242c5e288c51d4217142ac8b5f0b3e10b40068c089d5f1e44238890b127a340c5be857d19321a5c30180b3053a381243ccc2b10f13a565018f6690f33b940838acb157e2b9c7b28ab1021e2ba42e48a451422275423886011cc621e4327890a9ce711c4191c6490645385e07891389ba3412c4cd4c7d877a041a615c359217d2d5e61583e51d9e39f430b86151b992c362d0859f02c2104c586475d81fe420a2c6c58d0f7d179663e82fe88070edc20143b38b0a1f0a158c1071c2e179470d40438086041c38a87d90b1a43fc1588b5681830b941f28b910ff214948a6875d1bfe0abc49f838d076603040ad4193832629aa473ca8f11ce2a2a6bfc4ab21f9254e0ff858512a61efa509c33506663a545094cb98c5a27c2656c7d514e317cc5ea47179a0629c20ffc717187e07fc6654ca18122023c3b04c6794de0b445364b619f3a2a2a503c3df081122ee54b8cef1531042e55382d1152900fe085803e8f7b0ad420441ff8e2e1c7c0ff870719a90ab61c382ad11751c5e3ea862b8be63c320ffc69d0e2e18ac0ff87950f7a0fec3eb41ff8e2e1a740ff462b8e2e1a743c78a070e2e1a743c787950f7618ac3ea4a0799be32824dfc7a31f21239e5428f25150d1426284823b110a239c0408607137d22de34f8c6682f70b741ed87a7066605ec0f187fd0ea2373410b81b903aa102c3f98b330ef617b431c417b8f4e0f6c63682dd059234b44f1901f080a18a4313817b0c4644045b0871b11e60182381ca0719ad1a1e1408bde875f0b241ee840a84f729e43748a7684eb13e4024827a83b7)) (q (ReplayFast.packedGroup 6 0x2e346318c9904461cac7d08488844f2ad42388ad91e0a089c631821b0446310c66d4227927a250c6208b8d1752089c24343ef8f4a45ca103c3ef0dee09ec19f8537068a306c19e91090dbe081c39e86ca8a6f3334545420787ae0f640048b970f4a0b7410343ef867a442436f8a7f14d20cfc1a28a9318360b743d288e10e1a44cc1ec82078e7a081c6a783ef0fe62ccc1f885370aca159c8d384fa840f081c41c810d16e91cf63d282dd00de1fcc0fe832b077a02e2386ca6914fe442419f8a93067a22d453f8a69068a306c19f8a93067a1b2e3d283bd0dca20e459946c9867a101c0df86cb04f61b2437bca630dd22982365ca7f14d21b261a28c1b0dca20e46a746bfa22a101c20281bd059601c235cc1e30ff90dc616c82d7118a22bc76f88050b4a1ae4255900b06e11ad61d182df075a0d241e78c11066606941c482ab03ba09dc5bf41a58d6a069400c46b5a11e069400d46a78f2a3bba340c1b9140d19f680a8679a202078a33bcc7f0e8a4162332c7ab17ee0282327c34f1f7517663328d6c8baf156c2ac8faf1e5d15362c287ba835706ac08644218c1230520cfcebb033d0e8639f854c833f10840cf8fdf1541067e54b8471077a041c54d83a11cc6340c0cf8aa687431d8c1de81071536243c4868b3b13363b1c1d088cb154d154e34e87ba8aa31954044454d88e2236c485857d16fa040c2224421877a15340838a9b1d762a9c54c84211539153675d8107153615342a88aa5124612822a8ca99153a383c2e488ba8a9b2a740838a9b153207fc55285c9152e10f467785590dd223f454f885517d217f464e4421952e18043208d611be6172439884211549128654f87031542335c1ee84a115463b3c2fe8f3f0d7d12863818aa10d1a2a7466b83dd011e024c54f86e11bc635443d38c811b9a14e42a686230fb20ff42508f588a9b304c5378a83176e270a29cc1bf069e102a268c8cd12f107ce37b81f31ec1130e77c8af688b7174c06a8d82828b1ebc4bb8bf50ba205145ec444780b2491221acbc50c9e419a214c2d501a20c0a210c1ff15410de639680be867335342ad4327804a2c32192c72f0cf1030668080c085d3190421a42e38f5201320d3c1a9034d0af6324873c80670b7401941cd85ca2f0a0ddc54b1f81056e2a581ba81d70b9c0ad408981d602220a5c14b011105460a8808881c3038404440e581ca02220abc157011102f605e80888377153404440bb817602220adc2e9011102a605480888037006c0ad40198032056a086c019021905de33b8976824738fc5f041138e1a01a475e897510aa1c343828ae7002a2b3c0348ebd12ea2ecc4658aef0226067c2bd41138e1a01a457587ab0e1a044c5348101020600545678b7d0e0a2b9c5268a1913ba1b7c4bb897d12ea23144b08b3b1766232c57781770ece34dc0dd8afd100a193464c86930aee048a0ddc28b19ad048e41d88fb024505de3958d44824714bc26884db0b3d044e3868015159e01a4575870515ce38fc36f81130246164455a8c2f029a2bba091c0ff0376048c0bb8179869e04b20bbca7f15ce03b454983410f6225f44ba8961176606044658aef1a9614a429c876f12b20ae44ed41238376280c6ca41138e1a2bac0918591022505366298cd6824738fc0dd870d0e0a2b9c5758015159e048c1a787ab12ea2ecc42a88cb0af62bbc2fe90150c6e14e40248959080d04be07785f11951048e575811391622ad2074ca89016f008c54d4069877a1c341d080690e2238fc3878705016e044c8ec40b781d21c3400a80690e1e1c1436f80b7151e2a247cd8a870b9243941bc898f078a25843b482b906a2388a05bc61b074201a43888e3f0e1e1c1405b91a902270d440de9103184502de38280e9002a1b7c05b80e721ca261c5d988cb001b003453240e793ea297a05bc6df0e0a38fc00a80e90f4a01a4387865301ae175c5658a7515560cfc49a80b70bfa37f42a980e7079e111c24c40f98192419a074c70d002a0e8403486df15de2a5456883bd158a17245cb87c9131a383483380d70b2629aa073c45b08423c5a067c0c901fe04ba063cd03155502de54489a7153501a6387911506ae01a43888e3f0e0a2e0c33e831f02f2308a034c7991c7e1c3c382835721661e6407e9115081a21e420340158e1a340408987111c7e1c1436f851701f202dc2a490850d4e048c8b580e700d2031c004828b019e2a445758a1515da27645248aa31566299c525873108e226344c3890d1b322ecc6fd8d370d32326469f8383039a0052067c7110a2e02dc07c870d00d21c1471f811302461a9c0738d010dbe033c044814d01d22f7451d85fd0c4e38541c78177042b16dc0ed41779cf636c457740cf85ce1c4428b80b70a9245ac06380090ca605dc3d040c78a2e033a034c711022602dc091854901f2346428b8e3f0e1e194c26180f30d02031c04482e117fa245c18e8175064a01a42e040c781e615240a682e313d642cc19380c681cf152436f8ae715ca2a843d5897717ea292c3e58a8f071e06f478d8e15122e022205bc0f90e1a1c1408987110e1e1b7c07380b715ce2b9455082150fba2a3a10aca7b068a3b8c53240b781f2340468c870d0e22145c0898e3f02be1c3c36f8653042a2bac57689d914922a8c56080b70e622a4488a82bd06721f944cc899d17ea258483e876717b6) (ReplayFast.packedGroup 6 0x2634834838f0d4a0d5c28940d38d561e12057c7ab12ea2ecc3f481951c71025e4ff86df01a6025c2a286790dbe27fc04b85450f8a04743d68975176602bc02580d30bfa1ea474e87e50e561e2c3c28b6505923464784873d075e43542c1863d1bd606f400480710a42283a04bc0d3012e0bca069c9ff0e0627fc3d48ef90dbe1f1474e827b023a1eb44bb897d12ea2fd459d8bb30da619dc06982f30a8a116c1658b650f1e1cac68c8c450fce1a5478487bb042205dc02785cf20fe303a22dc9ff01a60bcc2a287c5023a1eb44be8b3b1df23a744ba8bb30cee25dc13d80af0dee1ea436f853b075e116c0bb87bb188a1cf436547bb8f521b7c0cc86070fce1b2e784872b1a321e122c6c6f11ace3cb443a8d5e82ef3be43698ca70b1a05dc365873f15a5116e4ff853b08b60eba29dd0d51ff5034e3e2811d0f5a25f459d8ef91d3a25d45d9867711be301413d80af0dee27fc3d4858d0dbe11f402286ab01a60ae416582c91d5208bc108853b1ae61e1229dc26f0a52150c29e8f4b00e20024333815f030e33e2069c0af0dee1eb44be8b3b1df21f1474e8975176619dc4bf8c3913fe163436f878f0f0e15942a1872b05160ad462287e7033205dc069853706921afa095c5cf1cd102be4ff81bf015e0ebc0958af30fba2c8416585c50a761ea44ff86df0f8a04743558bf90f0e15941c787bc8a771f1405783af13fe04ac5908587202a14f42e287dd059634b40048681071e14ea095c9ff0f521b7c09581e30a2f0b243dd412b8dbe27fc0df85fd015e0ebc2c387a90f8a3a7408e8c450e5604ac31e8b6521a904ae2c385430a8a14f43558a030f0e0b2c1648071001206b409540af8a2e17f408789ff0dbe1f144008f09015e15142c8867d1d3a1cf44ba811d0f591cf62e4858d0f8a2ecc46187e50fd20a7c2d0859f0322142c0bb811d0e7920062fe89ff0f521b7c3e28d011a32184c3078e9d00120b243d58787240e25d228bc1bf021e27fc3d486df15e602bc6808d190a2e0b2c2b28787056a14e228bc10f015e34043e28e9d0f5625d442a8bb312fa2cec4bb8ca713fe145c31c854300e238f48c5815f104610e436540af85e61f143d5897717ea2f1477c8ca71e1241a42e490671df62f1c0b580af05ee10f406d8ad3147a210c73a47dda1aa2c823ddd1010ea6151435587868f43302c0044359887a16541ac859314063d9c064855f12062cb44708e008ebb06e43bd854310211cf62e78bf902c61682069c39d01a62fe40b48cc68b5305a408d458d8dfa1bbc569456795e21eca2b2c7871d0a1d8229dc11d17f108261de87c5020e3c2429d8ef913fe0d4404a82f304123a7464190f884130d441d786f713fe15945ab85370412067a2b2c34902f50ce602283388a771ea43e28c1b06b214ea21ac5c9086914ee3e28c1b0a762d9c74e453b8f8a306c29d81071e123be44ff8ef70b2a43e4179453b8f4a16321f7c2cb21a9089e1a88c10841309ec3e2811d15a61bbc3788a3d139a28246c7839505a23c2467d89051a02227445085d31d3a2c64411900b133d05de0bb8ad30dfe221a0bbc6f10dd233e208ec207044e14ec60d83ef05ba0cf40bb8e2b221208241ed8c6d066615941da8839023a278c2b38940823b31b408e91388acb101c202811d05961592104c2270a76306c77c83ef05de081c74e87ab12ee25f44ba8bc512922cec5d9885504120ebc6598e3d104610e439e87c71f3e2f1c36584e115a628f464190f10b523cb239ec3af1c7a32cc5fa91090f9a17142e981bf0e790826113853b18363a743d5897510aa0cf410383ef02ee0b7470b8e3b03d20e3c1da82091072152419b875d1e1105de16e87970f4e3a740bb8e171c7607a41c7820981e23be43d5897712fa2fd459d87cd0b8a08242b9918b085a074a0bbcef922120ebc71e8cb30f5605dc4bb897d12ea17142e98b3b1766215441181bf08721cf6365918b0e1b16445de46cb8dd21bfc52084468873182c21c417782ee1eaa29dc9f5040d0fbe1138207221209ec29b834118360cf43d2858d075e16541798ef9020e3c242e48e2115a611c4191859318563a721d7cabd0dd22aea179caaf0dd22ab2113c207067a44247018ad914fe089c54991fd0682306c2ca87a5156a16345618f0516d624dc5968bcf158615741798888844f442419e820707de306c57083af1d3a089c29d81091b9e1b260df89e28a770dc4198820d24010dc61eb8be4865f0b744d04227875e089c103832f22121c3439e432fa212089c29d83af1d3a081c1f786df01fe1c343658b650f0a0cbc68c89a51e1206945808aa50c022b6457086ed0dd6380c4ee8a4d1432420c191890b08e6389c364838f06e11cf6884853b1d3a0cf41f782dd1c062b8436f87850f16409c68c8f090c02368c1068331078a0fc47aa87ed1c76266c5618e0d13f217146a546cba21214ec74e833d07de0b7436f870d0f0a1b2c8138d19041a3c241998601078a20043f6470d8a4a2bca365d1090a762b8436f87851a323c243008da2875f442419e820705ba1b7c3d383db1c560ccc1d780930acf1d4435c43af9b9a373c3fe83af0c5244022b2c839063d089e884833d040e2b641f786ab156a0b7453f8e0315c21b7c23882271586385c71d80f103d20ed441c8565175210b46628f09064634cc5774565956a11c4497893716de)))) (q (q (ReplayFast.packedGroup 6 0x1894328830101922dc40f48b991a02198c457828b18a62b745648a0d2366292c3e6901720d2138c7328735101e20b43e88845110a2abc13387a31c4e0dcc0e38b0d0f663b7c022897d08323dc424346259a020db41ca8bf51cbe2b2c50889d517ea0e5452586250f991946177841c8c4b138c331839505a214cc713436d97ea292c36f8f1f06d9158e4b48fb68a6719443788b328a2f2aec2e48ac687bb28544ec8afe86db0b441b68d6b0ce622bc3a583dd0a2e1ae21eec3c507ba19ec0f1823321621fda1b6c67318920e54177836d03d2376c29982ef15be10761a081da86db0db41ef83dd0012078c605853d0ea20b2c1fc87850c7218ec86a869f083a369c344441d99ee47a420e852686db1f141b68d2d24421ff43a889290c4a158c3fd86848ac706e47a08d010ef21ddc34086390c76158c7a146258ff61a221b6c2d10c2a078c3a991010592151431086250c52102c19e836d0d1214b631f8e2686db340433988af072a0b442168dad06da2b7c557852d0f6114ce329874b0a652cce4578f210d6e2cca1b6c6d90daa08cc3ca8dab06d92cce76f8372961b09bc83b86bc94a7161408346738ce621de1d7842a8ce70ef4339407b80f6050a339c10718920e541688673157227d452f8cfb14e919ce33982ef06b621dc55d8fdf0fc246a243bcbf5072a41a2339c2d11d6d198e3318a350ce60ef452446739892014c027807500ee0144039867319f233ac51241e588e21cec0f2467385a2389c31f8a530cc628d4339842d08ae1eb44be88df10ed294e1a08a24890f237c243466397ea37542aa85c91472198c0838a488cc70b441ca85c917ea292c36f87a9147231245e28e2714a6034418281e90cc628f468c8f350d15294e1688e2717ea292c03a8073009e22bc529885d1106050c6b88c2c94a70b4471389e51352374a35ec6630d791f4622b85830ae215d43cd85c50fa21a2250cc4e109be1f3a507c0451e96122c26e84db0f9d281e2158aed068a3c8a4ffc5cf17f127ae2158a8106822bb24f4c42b15d9276e16e919493971eac3b7cbab0edd191e32389c385ae259a0b5c79d059e2cda0b3c16702d6046a4d3c0e50ae108861b882209343007432d84ca8b1b1bbc2c6417f850605fc0384979957e397455e495998e2439239acac90b922af2251c53f08aa128a1bac0f106e91b2e064873488570ef43658ac50c222ba40ff8aef1d76041c56885c912b210ac56d869d197d10ae56286410855256647086cb958a184457481ff15de3aec55b8a810b2629ac0838ad10f4a17243658a95192a0d3434e8b3315b61bd40f48f3a8d972ba40ff8aef08e22562308c3bd1d762adc56289f514d62a043b186110d962b6c7c98aef0f4a0d44083847115a217244ac8a9505ba2e7446a832b217203fc908857d0e6a3f3c48549598b920d443d2833f1b1e344c0cf88fd182221545a546cb8ec61844365892315dd1b2e32f87c51d761d8c35486cb0b0a32fa365cac5020e1b2a4a0c1b91021132e36b86db0a3e132a48bc5c90c022be214ec29d0ed91c5638a810687c70e141f0c3e307c20022464c58f1d62163c86348bb8126023c30e46a18b92377c4c38bb303a11846308898d1b322b8c5748e8d0d422a54308898d12662b8c5748ab71502186c5948ada8d432b8c3508adb15d21e94308898d12662cd455b8f2511751a864108ae30c2226346cc86a119362ada350c6a10b1e321a45dc839158922d649e8c988c2318441de8ac490f3040c0808afe8c2321e457785550d1a2b8c56d864313ea2e5c2c78bc10c2222c60648de690f32b8c57486e30aaa1f242e48efc90eb23f442a908285e73074841412198822f14090866c83e710f470885d10ba621d44c6893305e607cc68f487591fe41f441882f31de6182c8c748398b0a312a410d1ed10420ebc5744821a3da1cb41d78ae290332b9c3968ae09003244c57447f1a34a02223dec4370cd91eee3978d7c8def0e6c83c89ca859b1e7c2b5427f87b60d3c0df8539080e09fc166859d19010dd637b820306ea15c418c845107811bde18d86f7063d1e8e06e80071b351d96234841508da0444243473d8bfe180c40e473585ba479a37bc79d167e0f022a8c6570aa11b4e228868887d3078c1f480088247048c3af46cb95de2b6c37a8ad10c82172467a46a58e6a367a1c0c2b50701079e3cd81e702b50ebe1d78b968cf3337c2a343af87b60eba29bc43d08e22d8c24087650cd1145670f8abc88b70b9428a8dfe875f39f476781e30c4e0aa440a43a194be035c55c435980622e3a179c9331c1a19a42ae80cd1f090a766de8e8e84f7011449e83a08413148c3b041778d2e0a7434940978f8a025c60d81770b0a1f1404b8b97183505de13d82f3075e1f1404b8c1b04120d5c0838f090b9205dc77c87f11a0509ee3e28097183608244ff86a3192908261d787c5012e306c0838f090b923be44ff853704123a7413d819f19ca375213dc7a31032078c7a442098fc214dc13d87c5012e306c10483af020e3c242e489ff0b2a0d64179427b84f61f1404b8c1b04120ebc4ff86df0dee012c0d182f30d46151463a858f1b661e14758876082ef1f1404b8c1b02ee3a7422d81070c023c220bbc17708b71f1404b83bd183505de4ff87c5012e306c2fe87a31e9234047848ef9075e17241048db30dd20bcc21e85591c1a) (q (ReplayFast.packedGroup 6 0xbec57b407b872a0b445fa8c490ce6121c03d81e902862bb454089eb19d60c0456d80c9018a34ac7ab8a6b158a161c3e88a0319910316624839505a2121c0a189eb060203243398aed150233ac56d807b03d63ccc0038a1d004e07a433188af17ea2f140628329105a20a444288431c4e0d1c3e785c50b922b143e88ab70f6225f44ba88df10aa0f9c11e87a30eca3b7a1f3ca1d004e0b447908fc5140e3f449158a6a868f14cc7db432993d60c040648a190b9a1f3c26e83290ab22b12194ca810fa22adc501832914d6161c6644329974e362a062cc49072a0b44243814313d60c04064867315da2a046758adb000e2ba403d81e917ea2b441948a19018a1f3c2e884db158a1f4451d8ab70b0e2ee43d840c58dde03145714329890e050c624867315da2a046758adb15a234641ca82d100f607a45fa83290f9e1b7c2968684865301ec0138c49090e19cc0a18aed15023ccc331839505a227ac1808a1d1fd603441a341f18b062ef20a1c007028601ec0138663115e2fd41ca8a4b0f9a09bc27181f1065219ec23781f51f6e1adc769432980f6009c5fa8a4b072a1f342718663028607c433982d1009a18920f8c8af18920e543e282d105de0d6c0af81651cca0dbc19e81bf078a34e20a1c07b004e001c339866318922fd41ca82d102862b94532800514961f342b183430652399c13783e6828701ec3398663072a0b440f881430c0a299c5fa81e903ea2b5c6248cfb15820cfc18080c90fa22acc022842f1cce10742d587cf0b9a136c56680c515be079632481e4818b1c1406245ab8dbe1bbc2d546058ce6050c53e45ab9f1e2b7a0a1cc4917ea0e543e681430b56399423745ab85de076a237c2d10cc601ec0138bf5072a1f3452584e30c49050e03d8bf5149609bc1ca87cd09c6009c0038663189233ac1a08e6502863eda0f8c07b004e001c3318c4917ea0e5416881f114961f34271826f08de33ac17183411cca1eb47db8c31133d11be339846f0ac6346452f456380f6009c3fd446f80f62fd4525826f072a1f3427180270cc6312416883430652399c3fd8fea83e319cc5338a7d0ce601ec68c8acd0cc631245fa839505a207d419f8ad71cce10bc34f841d156628642e680450f9e137426b81f108de18143a2886911b212120f8c67300f6346462482d1072a07d456b8bf5159a198c19f8e67085e10742e687cf0dde07c40138a1503d6214c4048883115e08f409e880311ea201434f8ab3008a2864003900b1b920f7433d828d045e21ec5c68a0e883b2854013834790a63f1206ec129025a1644501407b85a2198c0038bf5072a1f3452584e318920c14012807b0cbe05b406e856282872fd45258673115e0b44713804d0d6e19ea06ecc4905a20e541828bf50f9a05b45258ddb090e19cc4578265201a0dcc0c880ad01ba1724683814310ba22ac20e834715d9107662483950ca2376a06ecc49072a376c177841d18920b441ca8305115e2fd4525826506e602b480687cd02da376c243867315da16ac06e884111520d1e02683468b5719cc62483950d7a376a133c74f0dad01ee62482d1072a0c145fa87cd02da292c27180251bb619cc3318e2700f60d0c0658a1515ae3e142d5407b85a2389c5fa8a4b012e1abc6248395060a1f340b684e3004a001c2438663115e01ec5048adb1f6e09948068373015a1934325880b101a217c4228885125241a406e407b97ea0e543e6816d1496138c0128663115e0b4442880df101e20b442f8845110a1e8c11e85c900f5001e3398663115e31245fa839505a2292c3e68e5f202e138c00385550e46173c1338ddb060a0094407882d108a22143d183430d7b0cfc53e42678e4622bc5fa83950ce6121c3b18e5f202e1f3452584e30cc6173c013882d110a099c09f886f101e21140f480070aaa1bcc62482d105de0d6c71386bd000a45f450e89eb15b63f1c18087ad08323dc406487a312fa1f4446f9025156d1c8e003855517ea0e543e68a4b09c6405c3318c490e462bfc01387f70682487a3fbc72315fe2fd452586f3072a1f3480b8e5f115e2cca062c65301891c8e1ad82ef0f8a2fd4339876314961b7c37983950f9a001c2aa84e3202e198c62482d113b22b348a28ad70ca6346434281e9060a05b47f5400797ea198c339800713b2121c3b18ac111fe21fc42c80a115da1c8c1ca8a4b115e312416880050fee0c14068807b1c4e24a41b740078e462fd4243876314961bcc80b83951cbe1f344578aff000e2b140028b338fee059461682670386416c44147f7804e2fd452583950fee1f32003caff004e2fd452586f3072a1f3427190171cbe198c4578c4905a2028447f882d10b221fc437826700f60c041a081f9000e070c8fd407b97ea028452588af05a203447138143032201ea57fcbf5072a121c3e68a4b09c6405c72f8663115e31241688ddb060a0d0c012816d101e20b4414885f108a22143d180d11c4e01ec4948a1d1ba524a61e383c91ae2390a03dc67b191e01ec6b8472397ea0e5433984870ec61f3452584e3202e397c33188af18920b442cc90690b9e1c8c56289c5101e20b44228885000a1fec6ed830506861e8a3fdcbf5072a1f342e78a4b0fef138c33182d10c49099e1ca82d106de30b414b82668c4b2c34713448785a225a41b68673029a2b7a1b6ccd718920e541688bf506da) (ReplayFast.packedGroup 6 0x566348858e806b1e5c86a815900e1005601a801509c50f7600a83dc90830054586483b802a3eda39ec035002a1cf221ac035002a10d2418c035002a21e22c6c0150b1907ce00a803503e509ee01a801504f5175e00a80350bad1a9601a80150d4920b600a80351afd20ae01a80151d5d20a601a8015181d111e00a8035088d0c9e01a8015064d142601a80150a1114ae01a80150a550e0e00a80350705207600a80351f8911ae01a801508d503d600a803501e9203e01a80151e55203600a80351d35202e00a891c802f005400b4013806a00540094809806a00544954805802a23fa401c0151c591ffe01a8ed68ff700547934561806a15823fbc015006a309a2d3c0150b4d0e7e00a839e888b005401a8444864b005401a83248fc700d400a8ede8147005401a80a28f8700d400a8ecc8f7300d400a89ac8f4700d400a88908a1f00d42874671802a00d433846e7806a00543734777802a365a3b7c035002a402a3b2c015006a3bca391c0151fd5002e01a800a8e2b00d4405470d806a2012380c03510111b2601a88028d7b00d400a8afc8d6f00d400a881c8d23005401a88308d1f00d400a883a8cc700d400a882a810300d400a80808c4b00544074611802a20b202ec01500b916b600a88288b57005458c458f802a347a2c0c0151b9115de01a801519d915c653b800314f5153e292861c890b06dc2c981310f861ddc0d6863a87d30e8c46042db806a0b6a1d9c5911bd906ae19b81ab06650bf65ba86e513ea06aa151c2a30b5907be2c581ee850300545f88280859b360c56142819f3e43c20f7c1ef230509d629f8d4a83f710341408c2283df0f043cf80f10ae107962e2817b837e1c32034c3c10a9d00ee0bd827e8073035c5e440378e9a016a01ac1ef140a079401c8035006e00ec71e8a1503f6160448788df1676318434b8699141218fc324872b141a01a4341842d075e28743988a110f0a14a42a2848513f908be6e888ca83df07bc71e8a1483df0794657810707660cf44b980c9006a00dc01d89ed022e240442641e5807200ec0f78a0903ca31820fdc60110ed07be71e8a150d3a284401c803b075e1844398869903cb250c44c909e82971e6c32b8655134d03ae46285a0813f094c1258151028e12fc038409d959607fc566409b8bda38c204ccf911c4a1d441f440778aa215ca03ac38700e7052c03840578f320ea472982750fb1014e36f8347012d014603d8bd6802b0054512404f81d61124166401580e601d40288077009e014c04f8057149202640f7809b110e079451887ab00ae292400a8345144207bc4be897512c22ecc04e8d67161e291204dc057149200541a28a21124629343d5897d11be33a42c881bf12c202745228bbd0b8a25dc5fa833d01360f1468e8406813b07bc04e809f1cd9026e0f7809b135e291204dc057149200541a28a2103de1eac4be897511be2ecc6748b0f0fd100560fd8a2100ae29242d581e90cc6032400a83491a9100560f7805714921eb44ba8855013a02644be8c05045e026c34881fb1442398c51c866311be33a439d8a4114521ffc06b80151469092617290fa83f707bc02b8a490b1e1eb44ba8bb304921fa42fe897d11be07ea124c09d0132015c52481ef0f5a25f4602822f01361a44106897510aa0f143f1834f1bb20cc204dc057149207bc2c787ad12fa237c62285fd013628840fdcaf319d1026e028805300ae29240f7858f049229343d6897d167634dc622809d01323014117820f12fe30e42d5876313ca026c4d48663023202ac2bb88030d26357c435894f0c821c040fd82fd1cf5163e0f78057149229143988b151a8d092602b8a491726092451483b90132015c52482dd1ef207a404d8317063a0d2c0648c3d144115fe16e83b92329092604e809905de15fc4bb897d12ea301442a822f0ffe07bc1249045147228b4731868f1da515fe02b8fd483df07bc522870314a105ee1a4817b1bc61b240f1429d8f4e0b7452341ef83de2934528876300ae292414e834504fe288214ec057149218940a68a4083df07bc115c87d07722f7c2f987d7050a1fca0f7ca2900ae29241a085ab03ea1a3451e405780ae29340ff8a45075e29443988057149a0a740ff8a45013a027c11581ee853b163c1d78a5100ae293438a8a3903fe2914398809d013e0a7202bcebb00ae29145188471013a026404f83af14a21cc46a3829d12be28e446e8107117a10b4242422b91ba33a202bccb719d201cc03a805100ee013c02980571452236c471807b103628b41a88fdf079e2ed467c820d0455015e3e2807300ea014403b804f00a62e8c7ef86a319f228c432086bd079e0f6c52887b90d6e11c446c820d10aa2dd473180ff147215fc2fe80568d7b01cc03a805100ee013c0298fdf19f219045d186a314621b9410686b78f7211c462f88d88cf711242b546739b6e0812312c09d013e1b8c3124663868a314404c809b068a046a2d5c5ab0f5918963b787ac8c0b39fc0d2422b83ea027404c822a8b572e947bc4571889215c22b1c7e70fca0664304856315fa3a3c51c45639d1e2812299cb13057d14b62b9842d1d55138e3b48e4b1ca9121e3298e8a88df01ec844441d85ba43021f3c1b90c5e0d1e3a7878a86530d547dd40158ca6005468c8c7685f7160c3cb8c3483d701c486a8c32828733fc53540c585ea))) (q (q (ReplayFast.packedGroup 6 0xebc2158919131a266c13887c8801b3a640238ebb075e10ac5d1869d001a2a146178a8e801b0ebc5d1869d1d32011c75d842b069a067c1a8800d13ea30bc52d4351808e17241d7842b0f4a035c1a88c1101fe21d42ad41cd8f4a0d441e78605066a0ccc1d381a50f6e073410b430d8272036c38a884485b71f8c16d41919766230c3f487e5053e167c2d081910a1620a20b0c135092d02b60568161028109c613885a102c61b7c2cf84d7094a1fa43f2829f03221cac358850b0a0e221a158c0d7086907fe4df87a506a22e441248c110a4a3782052cc2f008d010e1cc8764803f033c00f802b80860ea4302401f819e3aec00f868d019e3aec1d782b10056248c2158aad1ce62b4a00fc01f0f4a2e0c32f81ff0d51007e3d28953033e007c54382d112462af432181ff1c4e24f428a401f924627d40ff801f14ae298c53280a505a2456200fc3af056200ac32f81ff12462084215830d15622a14557801f05a2190c4e08969111226644a68606861b0ebc158802b0cbe07fc4918821087a3be434d865f13722a345b0897b11ce3874186892f05b2035427846078d821b0c25584ad094e08dc11c82350b26259c47e86070b56172c79b46078ede1af43038f548b270b641b3870d0fda181c35e44f1928e259c36086c305ae0d4e25684a7046a138a1a6c02308550c46386876f0fd9033e75d80ce82a305441c34121933223144cd8e0d0b96156c0b085a0819f1e94090917309e22b6450191fd156a0ef4561812106a60ebc63e802b09e23c14577859319b624bc067893682430ef42788311075e31f40158aef156a0ef456184f115b20d34782864102421a8e4858c54819f21545e79083019e15722cac52f0a27017447d44f189e20ef456144f1875e2e8c34e8a1f0c362ad453f830909e22bbc41a8d03121e243459d899b0fda1a641e2820d06a227d4372833114d22a4c02280d7067e03fc4c844f1820e12a63d284a90a9912160ea8216883f195420f868285c30b8440944418e3213c21d8c8810d790c160ba81a485cf034406c84e280171e4416982d50cda002c220414b88ae052c5d841f38c222252073c0ff0b2a2b343d5897510aa2c3c2bd409d808e1eac5664047875e00ae01587c1158e0ef455c804715120d5c75d8aab012b19042894047808e067c3d481f3013a2b3c1ca82d114ea1f0456383bd15722b2c1a8809515563ea419f80e683e71d8c3d282e7060a20e40f9430580561f0456386f30dc22b3c0cec19d15910b9e02388bc83e71d8c023842b0f4a03a40f9917314bd07ce023842b0ec603a475d819f14ea00e43e08ac715722aac0158047033e10ac53a89c900f207cc567819d11623c0201cc739076100ae3e08ac70f4a00e441c8ab91d762aac21e917314be0d5c53a86410056048446d403994ea1f045638a8903ea121456582e711462cb41828a5f00960cfc1de8ab900722aac3518545119236ca182c7c1158e1e9476e859515723dfc55542e785ce2b3c2428acb008e067c1688a750f822b1c0fa838f16e20c1419e833f0192025474a8a5e890b011c0cf842b0ec6008a173c38f008e067c53a87c1158e1e943d4809d0772248c5448ac903ea2ca449c88a71bb60cf419f87bf0b26297a0d1c34d0f4a0b9c3b840478c0a0e3c53a87c1158e011c54481f50fa62b3c3d283a503462b2c37989f3067a0cfc52f8249079e448c29c41a38c0a0e9c88180471512227c3d288d9102a0fec0d18de90592085c12441a3812a280c5558a750f822b1c3d2874f0ef212142a68a5f03462ae240ac7090a861e2c3a781b910292366881870907a60f441f8874f11ab1e2c29e854312820022460c06f0596092c4d091c68c0b1e941a88c11079e181424b40478f820b7c3d283570746334c8b98839008d227e3e987c10f4a3c2444f8a8905be0d5c1d1883906323aec0648f00913f2b243e08ac70fa62b3c53a89d7125e2dbc21587a51ab208341a882488fa70f3c3e948918cae2242282c96f0a091f061d787a50f520d441de87c115562b344fa88c108561e9457d8acb0e620d5c5ce8ab9139211c416e88d5065642e407f92110afa0c6444f890b121a0e8c88a8acf178a2fd44cd819f099e2d3c83e8bff0b56158a460ca8915562b343d28a750856297c1d0833f008a11c47ef835115961cc445e82491822083407f8f310d3122f6074842a90e30b7c65142138d6e21c410945a982da16a2455c237046a20b22c2d0b901110b9e2c288e083570b9c0d546dd94861b72454c15b0ae5224632a895b02492216044856e86eb03c41ba8ddd02b521ce22882ec8aa71e942c285528a0f194c36a44ff8a0e13fc244485d9dea1fca39ec1010b01166e380873c89ab1e6c856815a895f116427d42638b1615d20e4c65b0db5000600080638c921cc443987e5133626646cc89490d26141c6b44001960e35944a8885d00c6066435b88710d1e23b435e87311ad202fc000898d131e366461889611ab21eb43b481c9043e084a000c7cb0f9205bc13184d50b3616ac00084ae90bb19243988885133a3dec589829710ba477a442c73112c22cec3b4828f1ab1220e398897d12ea25845d9887b96261da2045c821011521e6136887782de1c8a435c0970f91022e0458ade8fd70cdc19a820d0fd521a637886ef0b1d21765a3895c90a71c0435b484d8e2a217a271c6c90b1d) (ReplayFast.packedGroup 6 0x59c08b8aab089215ac2e28dc515960d443c58f4f169a1afa08bc047159a0d24073804517ce362c4aa820d12fe2b2461c8659022d059e0238acd0692039c2c187b112aa2aac4bf8ac9008a2f9c61c8659041a045e08b80ff06620dc426286da806b07a452f80e7008e2b344e484cf006a160c2d48aab008a362c4be897f180a30e4754811702ce046c1348189036a189443340358bda0d2416e8ead01ce011c566875503aa075c1008ac70f5a25dc4698ac9035617b40378797006a15ac27481c884d70d2453a8275009644541da90d5071e133c52f826b019216a43aa801d07462a6c3cc8aab0a7e3d443d0ce9f0c651e6626785a90aaa039c0238acd1392362c022897712fe2fd461c811b0366026c565907d17f205a439145a98aaa039c0238acd0b062aac6c5804512fe30e408d811702062fe40b485d5163a06d2135ca5f099e43542aa834901ce011c56689c91a9207a43cc85831556362c022897712fa25fc5fa8c0518723aa43e58bf904d616a439147999a921d542b781d50f2e06aa13ac3b521aa44540df80f10b0e36ec2ba84531405039e0238acd067a19840738ab914ea0d1452f81bf01e2161c70b8dbb083a0a0c501911521aa09d23aac15b18021aca39cc1bf0b0e026c6dd911503de280a073c047159a1d5452f80e7155606fc33087391536272401d809d15a225dc4ba8bc517ea2ecc42a8823010a2d3c21c877115960d444b186910b1e0e5c3e685c520c218e2073c6610e722a6c19e89c900760274568897712ea2f145fa8bb310aa208c21c80e715961dc65ff86911009039e0df817b01ce171459c80dc8eab0d1453a47398cc2011c5668a75068a18c452f47358c8219dc22346619512011c5668527868229d226dca9b00f625dc04e442f85de081220cc047159a1eb44bb8bf513921cc43e48b1709b621da137c3ff08020c7a0e3cab90ba607a40238acd038e0e8452f871912ee2f1462481c50aba10bc565842d101a149c5638e7b15561b7c34f868a838f011c566810f0f5e2ae42e985d1008e2b344e4897712ea2f1442a8e7b0e7209bc2ae866105f2034442481c715ee207420c87350af11ce62e985d112ea21544bb8c490aaa155c18082d305aa39ec13786610b1e2124364841116da1cd6808819702091c6602387ad159918560238fbd159914464ba885512fa258428884b51c662c5a22dc7631a022a6c1ea8f491fa61fe430a81e3055e09fc22d4495892a3404372c68d159d12563468aee81b7157490980da87171ebc4ba88230d2205142c742eb85d612520bfd01d02fe0e2a365c15b0ad615bc229899500e11ace0ad88848d630a5c05f44f19c4e0b64278416b90e605aa34dc64118c205dc109466f801a007a043cbf5118a021a0a5c58b0295198633085cd0b9227142d5466193922ae42e885aa882b2fac3b341c79572174c2e88bf51392389c42087ca838b011c5668ab901ae2f142ae83431892156c2e985d112922724686897d167607146ce83070c7a1e443e3841108261a4c6b487310e6a05343aa41c5808e2b3455c8d0d12fa2cec06b8bc50ab627245fa855d038a10447b8841505ea397c39a814d1bae2b420e2c0d7178a156c2e985d117ea0d0c62490170b5a234443685ab10ca163c0e38301085e071436441c79a1a25fc61c80d7068631245e2855b0ba617442ae82f51c4e17640e384430cc207e231ec34301ae3674655830705a61b241cd858e8a4f2ae406b8047159a0d0c6248bc50ab6157421885d3010a2724293863d0f22071c180839b0b5616b4686886510da25fc0fc8c390cc3331c3378c3a8c7b2ae42e98c4917ea011c56683431392389c0e282f505aa1b2440587ca8a4f0d0c21e87b112ee2f142ae448f9aea1d3c3c28b65091e01c425d85268c6306fc1a583a3079e101a303c977000e028c544460585921dd435c453b8f323492040c0811129142e2a285832202078c29d863b059606e43d045078d3e115c2c185451e39135e25385c70b3d0d461a485430a7a0dc435f432f9bf22f7a138c64501e9068e1d78c550855029654680d714c5025638088e8801b00341d7842b0aaa1e941ab8107008e02544c68987121a2ecc8418c1f01fe0f1465d40958aaa041c0239069071e15540068095020e011c1d7842b0c0209c470686cb20cd02562aa8095020e068c56a8ebb155a0ebc052842a812b003475d835703460ebc2158e99008e172404a898d1c1a0cba04ad06921ca0e3c379809515610cbe3e28d7b177d068e00687a515f61554006832f06ae1e948b981a305ba12145ba82fd01710cbe2aa8107008e17241d7842b011e0cbc395874f10d6261c5d98e8e865f023c049800d0f4a45cc1ab8c4b05920d443c581a3065e043447943518c62150c35941b7830218f2098c1b7021204c21a6c303113a22944b38bcf0cc2157a006cebb0f4a1f1400689f51d32011c1a8834d155a298453b804501ae0cfc41f8f07033e241c42b8117044f03fc113434d86a23a6402385c913ea3aec1a6898d1c1a35ec49d434d808e17241a643519d32011c2e483510ec627d40068ebb13722a2c5428a5714da10f402285591206383446f898d1e96439483484dd0dfe0e3c24588f70b560e64302819e86a33aec4fa800d075e10ac2aa87c5020e011c23c8d0b0b92035c7838e0d131a0d366ea9069033e0e3c30242718b92)) (q (ReplayFast.packedGroup 6 0x125c03986d50f2a1964847833a833b000c5658545022206f40dc8d7500121e2c5b2840100e2085c25d8d8d0f2a1e741994189859212340ea878a82d700d454480471dfd031e09b8acf00062b2c01a8a89018e150c88184da818f0e3c06386df026e18545674167837e297a063c38f00062b2c09b8acf01ce011c5668035151227243c2878b07fe29d43d68bf908de25dc4ba85c515362fd462488550c72440c3e585fd099e031c56381f510a23e6469e823f03a6155c39140c78d3e031a09bc1370d1a2b1a09bc11100062b2c08d816702d604dc3148781081105ae0b38003159604440238acd006a2a2419787df0dbe1c1c61f8ac9037a190c203833d1f6a29d20b3c047159a00d4544838f07522a6c5bb8a748237046c5ea85f30a861c7431c83ff0f15046e08d8137187e1e0472c41378a863f3489f87831635046e19787df18d230fa001c003016f00d43304003816e2b240018acf008e2b3401a8a8914ea1eb44bb868d18822ca456340b78006248c5674003822200d454489c9016e046c56880e912ee181c5fa8c491536016c09b9017000504de073815f073a1f343e580a102da1b7c3798ab9060e2b1c0ad816b03d2194c64b86891e8e23e208dc0b70222011c566803515121ae41bf80e90b7225dc1b68a9a800702dc0018111006a2724074897712fa25d43038bf512c22ecc42a8a9b00b6046c36f86f3158e194c36a86d702ce06243e6838f013f01cc1c382ed15ea205a039c2510496027c00484bb026e01ca0c4c9c90df2163c42385ab1892039c01a8a890b8a1f1c391855503120a7c2fe81c5038e297c17f84291d420b4c364810508da2aaa0c4c6bd0e6e158a0b3c2510496061c00484bb026e01cc24c411b97ea1f2c3e487310233011c56680e713921f943f3811910f6046a08cc0e70ba2106205bc0b70231046e2d5850f162d046656486e3022200d4568853b01d225dc5fa89491cbe3a5c1c7838504660de205bcac90dc6011c0008acc800702dc56780e902322b4405b8acf006a27243038a9b12fa2584294811100061cc456387670eda1b7c37182b91592194c36a86d709ce092c8818e5900e104660238acd016e2b3c0738529022200d454486b901d225dc1b68a9b1f2216e49198ac881d3039c38c40b78a521d8c0888047159a00d454480b714be0d0c53a8d2715a21eb4074897707520b94620868d03122b1c08c8b2908122b240de8e7100e102de3b18111006a2a241a781bf0a72101c6a883a9016e2b42088c047159a00d45448527006a2a240238acd02362b3c088819d159614f41f08051153504461ed8ad1078a011c566811117762b2a088c047159a046c5678111006a1e2c36f816682370f6c5688111078a011c566811b033a2b2c3c5832f0e0e30fc5648c690bfa1ec44ba8bb3239106761ed8ad1024b0f14092411b87b62b441e2811b06e106262f984f30fbd04960238bbb1599046e0238acd0a7a14d45658bd5023504460238acd006a2a2415383f1022206241ea83df1536002429e8acb024a001c567418995a2044429482a7008e2b3401a8a89023214f43c1878114ea00247e683d3159e11bc54d41198572011c5668acb0f5a25f44b08e6c82230fc40238acd006a04445658119158e049456786f302cf1eb44bb8bf5079e3a5a092c7d90d0e1f5a08dc7ad12ea2ecc7bd819c82331b940888acb006a2a240238acd02320f5454d8007800e2f5a08cc047159a044456583c517762b42088c111054e078c56885fd14ea0f1401a8a89008e2b3460c8eec822329d41fc83f5008e2b3401a8a890c7618e465c8acf1dda25dc03d83cf153500d60c48acb006a1c0c568405f808e2b3407387ad12ee31045638d5517ea2724564809710d634ec13486cc806b011c566816701ce1eb44bf8c3912ea21545d9897d1676237c602897717ea2f140c48acb06a229d401a805f1572297c025826b158e24844118b4f050a2aac34f8119022232d4216849f115a3df456441118192044420e8d85222a11942518455076504661a482750d22218c0da8119023603fc0648125083a22dc88a4285808a11c413ec01304eb1d1c7fa87e684d7059c01a805f14be29d40238acd01ce1eb44ba885512fa2cec4bb8bf5178a310480088cf1572039c0238acd139224845a7838a84d3344443c41d5837a35d20c4c16703122b440238acd01ce27243d68bbb0e6225dc4ba8c4517ea2ecc0cc81d5153618243b88035157107560b383a3083a18c401a81c981ee125a0c4c167029a2b243718047159a039c16e834907b60a947dc840482cf2b3c2bf8acf0d1a045e4918b7310fa0a1466a405f808e2b34073803515721ebc4bb8bc500be059c02f8117008e2b34073803515721ebc4ba8855176625dc5fa8349139217140df803b0c622b4454d882308721dc456583511d0e3214203405f808e2b34073803515721ebc4bb8117155625d442a8bb317ea27241c783a315361f342e2803b15a2208c21c877115960d4402f4117808e2b3407387af12ee2fd408b8d1d008e2b34073803515721ebc4bb8bc5022e059e687855a822f011c56680e7006a2ae43d7897510aa2ecc4bb8bf51392171401d863102f62b4454d8acb104610e43b8403586920b747568a7501ce011c566826b1c76107418b8a5f009603240f48035234a2174038815b011223cc5638a4304fa) (ReplayFast.packedGroup 6 0x2aa452e8045067e06d4179804109061d0c3a0818b105106d63d282268323003421589790322261c7ef886a833b067c5514175895a129c271416785ba0cdc515832a826f196c5194127a1021dda092c6570f2a256c1a5832a81b716b4407884301b5046632a86d282230b5438040e9853620a2073c6f1072e39ea069c175003102f616c8700816f06540cc857a813f25d45d9897d16761cc4210847119321a643268212813b161c1a583748103056c33d86ca80eb056c33d86b280bf09443298b1e808f0b941f18035860a0e32001c05f006a000c03a852511761d7a01ac0750bfa017c56580030e56011c566803515121f843fa81e30fde0a2c1548757159202743d8897712fa25d46208bf5193e11d404084090c461f64567807b08b502061c78e5f092a2b1c5948080813b000c03a81e305521fd401a8a89008e2b3419e834302ce102a03ac0751bc62b42040c6e1165a25844a68cdd1a6235a46d784d311da339c44b88f5057e1dac23f852e80eb00d4544800300be2b2c04f8acf01ce02743718ac90de62b1c32980b7024a020403a85c5017a297c06980e921aa17c42f6824b1d920e24265851f1b5a006c7a6808f037244b440840e981ce011c5668ab90742360a069c5c5008e2b3401a8a89071e293c3e640bd80ea17140238acd006a000c02f8acb013e2b3c073809d0dc62b243798ac7016e049404081bf1b86194c20482a90b3a44b4764851f1b5a3d3203ac00300be2b2c04f8acf01ce0274092808101a601d40df86370c7210242c885190a8e01bc2ce4075808e2b3401a8a8900be2b2c07386e315921bcc56380b7024a297c03a8d0d038a25da03ac047159a00d45448b790ca62c9c0ad80bd01d2114426582ed049601d2074c6890ae607a4064901d06060b3c1c340bd82b601b422c857313a6407405e838681a700d4001872b00be027c5678acb013a1bcc56386e31592194c05b80811512440c1d380d312ee25f44ba896117661f9c1e280e90a52146427384ef0eda35dc36d920b05720df400481b90c6e102c0d88127100e297c45481c481d3027c567803500be2b2c04e86f3158e1b8c5648653016e440c069897715120e3c5fa87cd0df21bec0738081139218e40df8a5f038a155422c87230d1207a411f40d3813e03a456740b781ce2b2c0238acd13922a6c30387ac813f02043ea862b0103011c56687ab0dbe0274567805f1596000c3958035151225dc4be8975013e31044b08bb3037a1c4c3908ac9158e2ca46b28f7b1b961da425a819905220204299409f8dbe0274567805f1596000c395897d12ea25845d9841500be2b2c2fa8bdf0e263a4c56483c51ef5027602f8acb00061cac01a8a8901ce011c5668db50f5a25dc4be897517ea25845d990170f960e7408c405f8006011c56680351512017c36f8773013e2b3c073809d0b8a02dc6348d750e362b1c062cef91cf603146b740b7800617f405b8ad10ea6078a05bc00300be027c56780e70e56011c6228acc813f1dcc3ba871d187e2f542fa81bd081218e415a81af0a4a002204ec0e700be1b7c0238db51599017e05b85c5013e2b3c02f8aab0a8a00d4544809d12ee2fd403d8a9b0222034c86a82cb074a1f243c7869f1182025a088c047159a00d4544805f155629d41a0854500061cac57985910cfa17f46228ad081a72ae40238acd19fe297a05bc047159a00d45448a7506821eb402f8aab0a8a352c04f8acf14ea000c05b850b03e23fec0dc854e816f297c01a8a890742011c5668ab912fe30e44ba885512fa2cec4bb8c49006a2a241a080030e56272469b8d83136617442e98101103a18f204fc047159a00d4544805f155629d41a08545013e1f7c6a5838f0752297c5fd8a9b15720b445bc8cfa813f17142f78bdf15720eec16580351512011c5668cff0c9e297a02fc0351512011c566805f158e027c5678641016e29d40fa80d30bde2ae45d68b6a81a700d4544805f158e29d40fa8047013e2b3c05b8acd0fbe0e3c1d48f451535031e73b913e813f011c5668ac700061cac07387ad12fa2cec5b1405f8dca017c56480e7008e2b343d680030e56109a02fc0030e56011c5668035151240cc3a586530e9e2b3c56881b901ce1eb462289770bfa2fd403d8a9b07a61d7431c85c50f9a0e3c2048b270ef20b2c2178684800700d4544811100062b2c09b8acf018e017c0698ac90e0a194c074897700f62a6c5938c8b013e1b52069c137159e034c07441898a8a1a7c3c240d381a604440018acb018e29d409b8acf006a2a244bb897d12ea01ec59d8bb3153605ac56887fd0d724404314848c82d71cfc32486771e5a359c0a3c1991051034e0238acd026e2b3c08880031596031c02f871b037a10243028ad10f021b7c07387ad1b6a25d42e28bb3220a18e202fc137159e2b1c0b58aab01a62b24321805e81a700d45448137159e04440018acb158e05ac074897700f62a6c06381891916034c128824b0a7a150c0048071028e125a069c04701a5062601a8a89026e2b3c0b58aab01d225dc5fa88511882272436f87cb0f9229d40fa90211ec221da0b5c0c700062b2c09b8acf01ce044401a8a891392151453a81f502d625dc4be8c4117ea312403d8c0513ae2a6c5648b27204221440c4819d08120ae411481b50dbe277c3358f3d0f921e442ec8876836b08345938c8b05ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7768818543006a27a413481dd0c7206e41ff84f083bb440c1e782e503560fec50941ab8a861e2c1bd8760821b440c2a183a5079e0b9426d825703ba06ac19d83fd021a06b431c44db85920abc3c543898dbe288c15384e9006a27a400683cf05ca082c1348497070a0e2416582c912de393c26d4389879e10240de81b9003225bc1c4879509b71a1434f864909b50e261e78275081206e40de84f107121e2c2a1807104860adc10687870a521a7c670823a8713024c1728dcd055e0cec1c4801b211d13c60048e850d3e12f2277c6491be608ea274c3cf06920e8c5bf840504060804164825710e10b1e07b8a37058d139e20a81b905b5139629e84010c71138e0aa8415070e1e7c22444dd875e136e87c823a8997151441343398416089c19c823a8993344c10944c78bfa11221d9c4c7076501de26a8076898f0dac346823e898b22dc6279118836b0a5c0da44298caa1144341441988521062260c035033912f6739823a88bb12941834249879e0e14124845d080a077c4f74419883201c225cc7d70faa10645ea44a9867e082a253c307191a000a0acc00d13d104e609c81588947160434a4495918a0fac256859e891f11cc21b8b2487d7231471385a105ae1f8a1d9c269049a1b840ea436b84d21b8c12641e38b960e820e7c949118a1e44362836b0b45052e283812f0e36052a043c5c9010d066e27287aa816b00b452b40479bc6078c0238a830e0607340a68a8d0c9237dc547821313721eac4bb8975016a066c549896509e2173c1d9419b8ec602d4549897717ea07346ef85c50b922a1c0cd897d167646820cdc7a70ada056c13f8cd71fa604341f540b58d1a123c05a814d151902d66f183db0f4e1fe4292872b0bfa1e441678a8b12ee25244628c4112fe25d44dc81cd0dc21b0c6be866b0466073c13084ab095a02d47cb85a115060b642788367046e1c040b486b70336061c07f8f0a891f25d476a8a8a890f1d441854483998241a223fc2d11a410b0e3b484dd0ed90a9629982c284bf0d2415240c18f4e030209bc3cf04bd01ce09b807280031b8c00041258caa04920f0c06b03c111b62cc861c88b716642fd40198b32006200dc599003505762cc815c8007170400144498b7a000a0abc1570005093e1278002885f178c001442b8bce000a214c5eb0005109e2d8800282930524001414f829e000a0aac1550005108e25e8002883317a400144158c26000a200c60f00050fc62f0800287d3177c00143e58bba000a1f1c5db00050f7e263800287bb12e400143c18992000a1dec4c10005023604680028777152400142a585ba0a921d9c7c519e5097e1a7825e80870e5c02142cd859a08fa1d8cc7b047d06960d2826a83d7160c0f542e7804a0b9a1d7c3b30935015602a8830874300a4407437f80521ffa1bec7ab047d04961e0812486f30d5439c437785be0fa21bac2e507c505f6024817c825f162c097436d89d2108a1aec5831ea10d5e2a58f3884f301bc13c434b8e22121a19bccb304d50cce668826a83b7076c13a432b976611d43248d671e5a182c0188828860f16ec00143058b7e000a17fc5c300050bf65738db1047d003600689f685e700341ee42eb801a40d216dc00d0d9d0afe006861e855700341ae42a9801a3b42153c00d18350a7e0068e86852300348d84285801a0dda13dc00d22f909160068244809b00340264277801a3baa13ac00d14f909ae00689d884d3003456f424d801a2b9211fc00d15d508ee0068ab2845300342cb4227801a2b02109c00d1521082e0068a6683ff003435641d5801a2b5a0d3c00d0d5506960148bc7138902ce2bd80b31f86223444d85a083471c54425419f8a7a18cc634848e827f00346cc8c310f5a3b42023c08f01260f941728d01027e37fc157804682a73be43d6897712921b0c53c8ad31b022a32069c53f093d00d61f282e50f4e00d419d80d303be24fc155821681a70b941f287a7006a0cec06981dd05560df44d540d381320b941f2838d0f4e00d419d8d010346034c0a9819e83471e9c0d3419f85ca0f946ff40998f4e026201ac3e505ca34040cf80350709067e0cf8d0105ca0f940d182af027d068e4d5825700d606920cfc3e505ca34040cf824d19ad067e8ad80d3870a034c1c6416785aa05d20a8c2ed02a101ce36b80730da904fe3d38f90820f35d43c240b98ab2156c06a880e816b02d425684a705b500ae00689d915462b7c09f813902e9007e1c781e913b500363d2802b1072067c01582dd003e00341d7842b0f4a45cc5c1835703aa041c0b38003034624344cd80b90d3a232c55f419f80560b743d2917306ae28ac17e402b833e041c0ff8553033e041c10585db0055082e529819e8057067c083854903aa11f4015856f1f0615aa0ffc19f020e075423e87a509521aa42a641d780f609ea0cfc66f033e0ef4543419f80060ebc215802b033e007c03d890b18aa07561de8ebb0cde2aa20e6cd010005071e36188ab0d8107160eb8276836b0ec411d419198b215ea0c5d1031915033e27c84eb0db1019632d820b05d501064d18e1880570ef4083802b05ca0732015c1ff020e00ac067800d0f4a010435a8a8680830d6c08380030056033c215800d1d02064455e8a7300822afc0e8899b1266366459485170c361452020c107000600ac067800d14e60d6c3d2806513ea) (q (ReplayFast.packedGroup 6 0x9ea0c1c5c504d2093411f89e91cba18041f1400795ba001c54f4159806a2a920a4c33f0642084a0a0c0210765046e0ab8448821b270c2b040cb80de01ac22d402180421c0c0ac4021821a008411380cb21aa0b2c2f782a70be20f8c13486df0e0627a430084ef031a0a0c0eb863f16b104360108227019617bc153814b04760f8c0a48269090e091a065c021044e052436f8b210416043408d814107ae0dc41f983f90a7a338c3c582a70e56147c25780ca8283008411386df1aa60504134811b03721924010822702922c84086819d0306002438182c913d210140ee83490425060e0a08269054e046c0dc86490042089c0a48b21021a0674049848713d20774109834913b6107424282010b0a0cc20a0c2690dbe046c3248021044e05247fd823b07fe05043c581d7090e147c4f48e7307760c1a0a0c2690c9214f40eb411b8042089c0a48b21021a09a436f8639018e14f4153870313d200340f986390a7a0dc42a18b210416102416480ca804305242aa811b0042050431c853d06e2101c1a782da8283046c36f80210fbe0a9c2aa8149037e04340ce814107b60f5c1b883f90aca14f434f82290c6505060df81bd0aaa0504109834905ba0d4418b885d0402107485d829f24221a9c45b414184d219240df820b0fbe08fc1ca818304e9008608d855504d21b7c2e2814107d22f7c2fa82cb031a077c0d981b9037e082c12b8405067a0d2413a821301ae0ce434f81d503ea0d3416782d1033a25ac7c580570032006c1218217211e008212bc649037e082c1e7819d06b20efc10941df82822f7c16585c5023609a42048d57081a0f3c109834f033a082c06b864900622e1a0c6c78f1d0a18bc0c64141847e0a9c08d81490dbe050411d82690c92171412b81df06161cac3bc8c99127a2f1419683db079e27a40ce8e7300f60f941f8885d04250cb629c840504160d24264430b86162d944f48e7304b70f941f8807084af150c29e862f06e21024165877b00e20c2c1f882479ce627a20efc47104d219242e2878f0f0a0b243958c9917da24f44a182cf178a22642ac857d085a03fc345848503be121c4f4832d1ce60fc20efc3711b721d820a0c2a7029209a436f85450d3e06243c782c902821c0c3b0414195e6082c39586df0a8a192411f86ef0de2171413584fd090e148c4f483af065a10b40af83f10ab221a42d5860111fa21645d9885511861fb401680b30b421dbc0a0418381ae0cfc23f411b8aaa052436f82470a7a060c0ef829f0c720a9c1f983ff17aa150408d91710a3e13ea0c1c6df0292091c12b848713d2060c006832d04b629c4153432d8a7a3a143c282cb0a4601c41f284f509b9096e34f823b193243e449e83e5220644540ce8ed30425095e3248268848f09a40f9c64903af075c0a482690dbe089c38189e903e6091c1dc835106f2445415385070bda116411d863909aa06e42b98e73065a1122123c22703e6067438189e90426091c2f781dc848f084c11381f3033a1b7c38189e9048e44fc0ee42479aa645520f9c14922060e942f687dd0219077600682a7047e052c03d88b50475075e381855502921b7c4f481d704260ee41a89115054e00340ee81df8c720a7c1ff882683bb27a413483e50c0213bc639878505921d820ebc9e9071e052413486df03ae067488183a9054e003413a81dd0416043406b833f0b8a0f9427a8d130c02241c27788a71de21a2a0eec543037e32f431c823b21f20f920ebc2ef071e0dc40a4835b05a200c444e81dd03ae082c0df834f0a72278c16580090786042473f81b083bb0e3c5ea85430be618e40df820b03af33ec13a41498dbe05241538cad0fbe2f7c3118621065e0b2c292818d86e210220a4c68d0e06052434f89e9001a08ec13486490b11052613486df02ba0dc40a4872b0e761e1c4f482c90d71052636f815d06e209a411f86490292002416485390f1e15141a886210476084c086819d00f622d20aec53d0a4a1e120a4c2690c2e105465089e9031212f2065c7df047e0674134826b02920f141ed837113d214f4634863910ba06cc1fc82131d0a01ec34f884f127a26648cc8d5f04ea08ec3f6907304220cfc0228cc7031a032c2354149833a09a40a4815d060a06ac00484cd0372102431c8783083d06ae29e851f18d247720aec7df047e0574004853d18d221740388213059601ec742893d0d3e326c11d415d8ec606e4203863904ea0d242a2821303ae08ea0a4c19d029205740dc81ab081218e44f4877b0d710576004815d0a7a31a20d5c7df047e06e4203863906921514109823b00f61a8a0a4c1ab0372052412d41ab801214f4634807101062c8c5b2808d1b4a0c1a086c2690dbe0b941e78a23054e08fc01a86f10dde27a400681dd021a138c24b8385029e06ac03882cb0486091c46a8009011a149428f830683570f3c172810d070a125c2748213144608fc134806f0a86136c13a825703e6077c5f1410d89d2084c5118035047e0f3c1728269220609d40f9810d071a09cc2a1833506760fec1fe84f1035618e20f9c20b067e1d8c1358795116e08ec3248471008a326449e8943128a31245c6881b204a10b434481e900ce07cc84c41dd8dbe288c01a89e9001a0a9c1348389220607743ca88b7097913c616482b30f150776881803513d209a430081dd059231cc277c69f09dd) (ReplayFast.packedGroup 6 0xf64205428789721c7c61f8419199508b61f08408845708ac0274117822e15fa027c68d009e011c11680c109420b4477c865115ed08b60a6804e83c7114412741e18ca60a9c1ef81e083870f3c7c541b5805a20a202bc33b08920554004404f8d1a248c77c805715b62004571804f152a06d44f587b0836b2ba44bb8c4116522a02027c04f158a2ba437083b9050e379c2bf8349019207a46048b1116d22a9c49789370c8e251c4b38bcf16a627e416c823503c5015e02791ed05f608b43d5897712fa25d44a4896116762ecc42a805715162a344bd8a271cc23dec5a982e90369015e4ba8bb312ee3be402b84dd1da60fa470d8a9c80af25f459d89771da6070c54f8c5b079e25ac1728c09041a015c1a78be2845b2b54547865104590bee8f684f7050d0be68f68566850f0fa443e422d957e2a3c56e822d0b8a3f5c5af834f19fe2992130cd650f7617f422e41c38dc20d320dac43903860d9c13081b4845b190c7eb82d115421ec453d83a912ee07d43ef8c411dcd079e36f86671af21f7a027c68d050e17dc2f78e1b05f23be417d83110b06013c27c85f902162b6c40086e111122cbc0d18b2d167610b41198d5d045a15ac0f4820d03cd13e68f684f795e21eaa188cef90622042c4008bed156d0c4677c836905560b4477d42fb8bee3be414385ef1c362ba44ea8ad515ba2a8427b8583009e0c4417d8bd5203513de5748add1ce62ac217cc5ef10f90a1e2f78e1b0bee0eec25c868d20360a1c3928bd5094e13da0d1ce070d85009e5e280271f5e2132082c141210e09a2014cbc5099a00a2056c1a30209009e5e28026805331046e58bc50c86037c71382d50742157417c9168804f23142ad80ad0b4100960148025004e43244dc44f38f7a03d2277c2d507421dfc33644e98dbe30fc334815f0741138e0fa86430f623f5c4bb82d305aa31045e28dcb0cda13341d043218f622f644bb85c5189242443ef43118e761804191847508e60c843d8833d0fd603fc8418191121a0b5c16c899b06210c864bb89751292389c5d986470fda0f1c1e48320877f1cec3d8897712fa31045e289491c4e037c59d8dcb099a0efc16a8d5902ea21fc5008b4889bb320c74743bf899a0efc6e5858e899b172c7d844c98c024132257c6df187e19ac334815f0f45035606a851284cf105413344ad8e5606246a144ab957a190c55d449d82aa105422444879f961652235c3671a5d107e29f8455083d11a60cc80e887df14042818f1085870b0c1f744278fce10e4074441f877a13ea20bc43710a50d364bb897d12ea31044a480df12c22ecc6e5834c881b17f463243fd8c8214da1fdc14f00e10fce20a800887df16543b643bf887e411a1d9c25302a10e3621884ad08d220f21a6cd651ef61cbc25a81990699046e046811a82230b4c08841c784d60504134872d038d0e2609a87b6870b0ef40018317862e05543a74369951a39cc542435998ce2bda020c6010082056a1a9cb4315290d360da8b52865f0b64386432185b20d9c5a484ad0956214a131c0f108a6098a15ec42301110ad60068b62813706fc2c3809a855f0f3c0df85390b0e332404d82cb0eb61262144c17b07de14e2110c70315c5073e1b485a082931abc0a0826b0d820d4c3614121844e1abc0a0826b1112222c7aa894d12320f2436181c70b9615da063c0c70d1a08ec0ea873b0d5e05045fd8e6f044d031e09086af0282031c1058149199630fa0a4c27506421f7c511868d0292084c1c7819d1ec60752090c0c7009609d42a2873b0fc21abc0a0864904d617141f485ef17be29c419785f504ba0b2c38f8ca10d1a0754090862d039e1d8414582b5055e0a240f48b69125e2ecc5b7894712ce357c83986c1017e0af416784170b263e2c0ce41cf83aa1cec35781410c9209ac27e8523093a10b45ae8e29165e103c00d892f17662dbc4a388cf20e602fc2c9896b0339048611386af028209ac20483c5079e18040ce87ed1eaa0b6416b8999024205d40e740c7818e08ec1a6817a818f19240638bd5037e1cec1a687df10661e0429e8220869b06fc1a789f0818f06fc38e85430be6031c1908d4b144617f4109823b21ee067219dc3df060d0c66329865b121106de03887db063208a40db433987ca096c88a82cb0e160f9c2064335877a1b6a196c5c91cd50cae0398b00862f053c1858de902ad0c2e1e086590da90a9e1258ec907c2109c48d428387be0f82070c1bf04b6095c1de910301c201c212bd20b1aee00240468415060d091e1ef81e11aee075a117d10302a107ce36a88eb077a01c20efc5c909c9025604a8dae81c3053c4c58185011a03841e0800283bb023422441d98c0211c411741d784b602340d9c3df08020c1a0c6c3a5074e24520bfc72b223d008e0c6817f0ca2115c2c1868d0f5a25d45d9802315c647b4747818387c60eec2b640238ca21eb44ba8bb312fa2cec025864903061a4c232849d0a52008c32887ad12fa2cec324869312c225d4371876d14fe2bbc15d832a831b05fc02584570b06063432887ad12ea2ecc4be8b3b12c219240c1869308ca1274294876700472ba453d802302d5063632887ad12ea2ecc5718add1c320c3c01186091106051a0c1c73b100105fe177845702fe1a340c185830ae905fe22b868d030615b43cd815b16f61c9c344896f00da01ac10281d902fe))) (q (q (ReplayFast.packedGroup 6 0x19dc4fd9027188a1f9c0cc82e31051056601289750062056217dc39316ed0b0637c85cd1b690ac60a88008809f06f402741d3869e06fc2c389e309ca04c4004411782de19ac466826d0e45037e16480088053009406f802903aa0a441268025047e089c0e685c90c821bcc1098cf50f9226344998e0d18421fdc012823f039a419c1134065856225da014c02501be00a45438abb15862afc3798e57022d00a601280df00ca07340148ad9029a0a1c77c9109065900a603280470ca2019402380290c82074c0234029829a00940148ae080cb009406f82fb00ca0b044e68ad9155a2b5456d87ab143636c4332897712fa25d45fa807b16762ecc80b8e490fce18440cc88bf07961f9c14d908c80ff01fc58982c285f7009406f8d0a82ef10e441440df804a05dc0ea8641044e084c11f80df039a23942e4814105d600d40ce839519850bae16884c085d3082c19f827481bf05dc113821301be0752167c39b03ee27ca06cc39d0ba603647c440df804a27a4320823f04d62f6c06f890b127a266421c89fb0d220b3c4458967131a24bc42880a11656163a167c64104d60b4c16a877705e615f434d8437100607d45e58d288387357c6ac8f2d05361dda06fcc41178a2fd406f8e2710a2028427740af8c1602ba0bbc1771576395c54382cf158a23940e142cf804a2b0c4e2806684430e747f48bf880cf1eac4be8b3b12ea2ecc4fd867712ee2fd4428885518923bec06f843905aa1ddc223857d0d36200c0fa834100cd05de0128177039a239477c822115b2025c1968287808e0b4401a8a9c844305dc4728221012e011c0e685c90ca21ec44bb8bc5099a14aa0d2c5c9034a08aa110c02502ee0a1c4728ae11df208840234029839a1eb40148976850f19440234177850e0b0456d806502ed077e0a78d75062d05de55687ab12fa2cec8c586af004a273456c8bdb0f5625dc4be8b3b08e2072c0938a61037e25d442a8bb30872046c5e2808500f62a746248bf50cca1d8c32886f7107608b46da8e7b05160d3c0ef838f01a9046e0bb811a824f1eac4bb8bc5010a25d442a8d3f08e225f459d8c4917ea19941a19215020210c436480550b1e1bdc0bb406585822b6c143802508fa2b644e687ab0cca25dc5e28bf518920194325864d0ca2051437b805d05ce235c221855c80cb009456c87ab12ea21545d9843912fa2cec4bb807b17b62734032811b0e8e109c34a411b9df60b5416987ab12ee049c4018d8480cb009456c8efb05aa0b4c3d5897510aa2ecc21c897700f62a744be8b3b178a19945ed834301ae33fc90a814520ce17141bf840f08222db469b81770d2e17f477b8cf9041a046c12e806485830a1c16082ce83a71ec44bb80df03a50b3e1438651004a190457782870f6225dc4be89751882389c59d8bb310aa2c1421c80250c82277453f91fd09e50b063d5897701be19040e9c7ab12ee2fd442886651df60b541d0886103a50a1e5458287152908ae11587aa851f0a9c3a74287804a2a4c4dc87ab17b625dc4be8975178a2fd459d8bb310aa2d3c21c84470dfe207c49841df8b8a077a13bc031175d08b63d7897510aa2ecc21c838a845710d44bb4221804a2b644ee8a7f23fa1ec42718fb51fae25dc37586ed05a631045e28c490bae19b42d3855702de361a0e1c0251586025c55d84ab022f360453940c1860e0f0408d404f874e08b2012c68d022e00942f78e1b009e09d410981d504ee06741688bfb214e0932027c02517f6013a012c923004a08ac0ea821304ea093413482eb165224bc0e189e9006203040ce41c38456093413a8269165224bc4a3808b16a608cc13a8b29125e429c01882cf03860672012c9230049031e1f38408804b009438180c713d100961438025051e19441608221208a319c26142c1804a1c0c56d4221804a0a3c32882e905820882174c70315890b06271828f808e2a5206ac3e1001206e42034025804a06fc06a8a7714f2076c5368a730c860d3c4f887af15ee0d644bb82d51446310425740d5804a06fc06a8a8b0ca20d3c4f8817b155a079e3d789750c02341206ad045004a06fc06a8abd151a2a7c32881f5069e27c40bd8aaf087a1ebc19089770dbe310422640d5804a06fc06a833d0ca227c40bd836881ab190c0df87b112ee310462480d503ea138c336866b15320d3c16889f103cd03563d88977178a31044bf8643037e2a1c541834f1a8227c47eb817b05b22a1421e8b6b0ab20e342e587b8804b08540128a7714f226d45368a730c860ba2012c215208a00945698abd151a2a7c53181f505a21ec459e8d9c804b08540128a5d14ae138c5304025a08a08540128a8b153a0b442614025842a1d8c06a847d0c861ec44bb897518822f146248ecb004a0a3c5438a831fae191c16c84e91d7e02e2147c7b112ee31047658c490c8607d4271866d0cd62a6437582d11a563c8483285ac81ab08543d8897712fa31045e28c4911be3b2c012828f150e2a146a0843d008a122c06a855c851f1ec44bb8c411d9625f46028c490c8607d4271828f0cda2aa4695843b05f50a3e3d8897718823b2c4be8c051892190c3e284e303ea19b4554866b17ce3aa421d8433051e0b0400b811111250486134800d0c9204820bac64920e605d436042fb8c22011444a9098832318040c842e98f6225d401883be818f031c13442a78372) (ReplayFast.packedGroup 6 0x52c1dd876300061c140d9827d01cb161c59083570ade105411880e484fb1ebc4bb897d12ea01ec60288df17662a5c5378a591e1e11c4057804504f906864bb897d00f60682152c70502a501962e487af00ca360a052c975176625f459d80d7014a05ac52a428585ea01ec54c4261978a1724689843483e7077c3db86d70daa07cc185825107be0e9c158421d83be0bfc1e083df05da0ab208cc7050ca61f9408c87e883eb1eb44be897516762ecc0b5411993460f1439588eb00e6081408c8ea305da0e9c1c341f19e5a359c2348d5881171c0c04541d1879e06fc04d834f0eb1032e2c1854503e237ac0bd8ffb037a012c23685211aea282c1df408b800a27a410981d5047e00a4065814104d20b3c759895d133207d4126808b03a23594210876907760f8c3058b130d22223c1528b29125e251c13041f5800a084c0ea823f04d23acc4cc81f5001a3a3a0fac029000a084c0ea823f04d23acc4cc893d07c609a415a8d67043a08ea065c00513d20a44002821303aa08fc014864101960a140ce80030c0207d42e687c90e6626342698b9483eb001401481d50426032c142819d000608fc167864104d609d40fa8da913e624bc1ce8bb316de21544b385ad183e3c3c4fd8111105211cc760400387c6000a142c23f0c820b446608a4a819700140ea8641042608fc01486df0dfe1bf4142860101960fa413a81f5078622342f2889b071e05860b085a0878709d40fa8601047e09ac16982d5079e031c1e181110b5a0e74095898d130e228480488c3064e361a063d0d505960e9406343e98c0208fc37e86ff0dbe190413585c50f8e173c2d6827503ea0f0c0888dbf0f250f0e2078473077e08ec3228c9f125d0efe2c18ffb0a8a07c46f5817b1d3e06f43a7804b06ba4772065c6010c82084c11f826b033a032c168892d0b9e3b143a28764850b001411f81d50c82084c01483e30006067416882751806260a065c213047e06746728284804b009406543b9804a116a17ec02505f90b1601282c48613009418442cd804a0b3208ec0250239081e01282068763009440c4193804a064a15fc025057d0ea60129218871b00946314385804a336a1bec0251a150da60128b4486cf009450f4359804a265a1a6c025204d0d06012837c85230094148433f804a4822196c02523b10c8601289dc862f0094570423f804a08fa188c02515250bee0128a6885eb009456142e3804a2b9a157c02515dd0a1e0128ab4850700941e1426d804a2b620bbc02514fd03160128aa4800b0094062800515b22a2c3d6897700f6062c54e40c5800a2a2c0bb8029004a2b5456d8a1b15b21eb44ba8bb30fca17f40008ad317760f144bb807b153a232c1dd805787c607b402b83c1077a09440624177800a05dc4728ef9050e2bda0f6c3bb07c60c1a0bbc7ad12ee00940028ad9151601ec0f68adb0c021eb462289750e8a1d1c5d9885502ee307a0f6c005151600a401283e315b22b6c3d6897712fa01ec59d8a9d0006320c8c58099843a3112001c3bb03be02641418002813302640ef910312360e1c12582ed00e20f042158002813310bc3848384800b2f5c0f68005013205340128c410c824424335804717ea389c17a91b283db00140238eb9004a0b44552818b829a00d204cc005008e062c472809717ae310403d8da9013229ba0c5c005008e19043d888e502b10316176865c816b1e2c46a854304a2062a033c6ff0f9609b4335400f8f5a25d45d9897d167625dc005839913fd002e5fa82190c8219dc02c84470eca003a002c0b5018a001401480670f5a25dc6208a8103ea30845748da90dbe01ec5538c8912ea21544be8b3b180a1abc2aa800b07760f8c0f6849d034e054a005cc4103ea308432089bb17ea4084428812b1c4e163c005895716fa1d22033c00500ce02d20a9c74f0f0a1e1c29e80de80cf1eb44bb8c411912190403340b5804a03140148d0b1b42054c54a87ad12fa2cec4ba8bb313f62a0c4be8b3b12ea2ecc33b885511be1d8c53680b514062a1423880af055e004c52b40b5950607b460f83c5051202d441441ed87760f8c24e8ffb03e210045c28008836b06d460f4153804a001454a8da11a160314357802914da1eb44ba897d16762ecc33b89fb10aa237c4bb8c410ec607b45d4842d02a6280c542847118aa02bc1f182718026074c52b415390aa2ecc2c1815300963d3c2328e63193e0f8c10ec5fd1ff507b63d6897512fa2cec5d9867713f625dc620900110aa237c3b181ed04e22a142388e2f015e08742224271967627ec02c8bf51372389c0a98a571242051c223866707321f2a0a9caf3190a0a220a3c2d908721ddc34786bd1cc623b438684b3083503160028147012e03120a3c097152a2a345368ea70f5a333c622815312ee25d4108820f18822fd44a48bb320f625b43e58b510fce0d7c284401795e605ec14490d506e21c2c5d0400b8c82326469b800a800b00943208aef14fe2a4c01487ad076225dc4be89751882312459d8bb310aa27ec33b82e3002e2b9c0028a1f1776051c6224017804a2a4c53f91fd17521384357876305f62a944ee8017079e0094320867714fe2ea44ee831106122ad476082708623009421689dd0aaa11f42c182890016012c20784111e9e398c23d8e9f07760f8c19d42fb804a277417d8f330ff50b8e012864115de)) (q (ReplayFast.packedGroup 6 0x8fc109839505a2022c0a582270b922414105817b15e600940d681af069e0374203818105050086010811b055d0086001802113720c44541805100862a1a032c397073220ea021c5c9028a1ebc8738bdb12ee010c5f940518116052c0854021814a000c045806500a207d406c805105ea06e430080210b8a360c67f80c905f604240abc34f01b90086168815707220e4c1f682f5064205ec01082fb0d5e035c0bb8d830f62171c4bb89750b1e3124462885519ce37bc3738b7d0961055e0dc82f502ae17147c4890501920bec2c88af3035a05e20abc69f05ea05ec01082fb0ca61c143688c1681b3052c02881f480cb1d8c06280650116052c0a740a5814a067404580030426036411d823f00f6242c62a89e881b308fc1ca82d10d3e052c11385c9054a09a40a086491985029600180d9014a07d415740a581b2000c0528a950217079c54240a5814a17140858ff9154d042e05280030b8a3fe42e2808b0ec601942f890d50f5a2fe438d82cb071e074c3a783e70f16102429e837081b3022c0a580a50b8a000c06c82af152a2a9c0858ac5072a0c5424181e90c92055c57140d98116036418880c505a21a7c1528bd1062d036605280d901162a0c4dc869f0b8a0a9454682338f5a36d45fc897d12ea0e6459d8bb312c616320abc69f19250366045869f054a074c3d640a58006029406c8a9516122a1206cc0d902ae07d60f3828682af01440a7cb09152d01964de80651531036612182ae814b022c0a5869f00060a940bd8021152a3b6c2b3402180420abc5538a6b1b1e2b12010c02105a2014419082fb05ea0d3418b860101ae19246c9847f11163d5423a83930722246426b87648043264c2b34003800602944f4821301b2022c0d0826900420034324814f0476280c2388c991be224f44a185fd1292226405f857d046603fc33a80fb074a440c114825b0a8618ca0a7c227034209a4010865f08fa151434f81e50416012c0fa893d029e3df424f414f88aa112c88184990cea053c51f815683eb19245e2894912d234a468986c105a60b5426f841306fd07ce5fa89490f921b042e2845c814b0364001808b014a2a5432f81a115c6192454087b112ee25f44ba897f178a25a459d885518720b4c16a873f171207cc55b8d031012065c69f41f3855e2b1423e81e514d6247c06b8d290ba226dc1bf880916d904a61ad81a1151a05ac53640a5814a03641ad808b03422a340fa8a6c814b022c06c81a1000602940938b9f01c9049e501835b03c21eb44bb897d12ea2f1459d8bb310aa2fc4248816b155e11c469f8823039603fc07d812714c503ee1e781bf069e124c4f1812901f6101a052c00301b20d6c04581a103c2197c23e81e5014a0bec0bb834d062e035c32482cd0f6225dc4be8bc51892389c59d833f1bde0b5469b84df06fd029604580d90342079402580030d3e151423e835b03c2197c5eb8bc5189225243d7897d12ea25fc0528b3b1766215461c81f31bde05ac53181450ab634a42e2842d1366127c080846506fe3c4469b85fd095a31a438d41f38f5e25d45d981e10b6a32c453c860b0c121f9c2ae864910522d6c14b86c683cb2bcc0df817b0802105412d82790011078653981f515790686329870503be091c1f081f30f6e1d3c046849d07ca078412d40d981b20abc4f4811b84862a5206cc0030116046c11f826b0426089c0ce82d100f6242c49e8999034208ec238846701b207941348021001a192461b81a312ce0a5411a88fd070602142d541e581161c143298213044e068411f807b133207943f3872b0dae1b544b791e90d1107960268274834308fc1ca82d1046209a40108649111611fc4c680d70f9e0794105411b8006099c08d831105ea0a1c06283090f6225dc4be8975178a312446f8bb310aa42747ab8d0308ce182c062832112c61af40bb8f330b55046e04587630f5e25dc4be8975178a2fd445788df16762ecc42a811b13722a1c5418a85169e258c0a2847117b610e469f86630d7a1a3c11681cb10be23ec1cb80b10a6239ec240826508620cbc1b9411b8f5e25d442a897d167625dc6248bc50ec6068403d82851736194c3828c9d152e119c69f860b08e203fc0e5827d069e049c0df80dd023603243c883031ed21572133c0030116099c18880c504623c8c18b426781161a7c2a28bd7178a2fd413389b9150e2a0c3d78b4f12ea2ecc42a843912c60e2c12e80e704b62a3415281b9082a18e2133c7af03a608c634f85450ca61c141528685037210541ec8db704b618e20e9c97712fa25d403d8b3b176629bc0b58a9e81cb0a1c1a68c9b062d000e1f1808b02960eec1188003033a08fc10989e9047601ec23888db127a357c134870503660394382865304ea052c11d83e30776082c812842d0ae61a2480e896f04ce1122001c08b04620f8c0a5876300060c841578311050e031418487b112ee25f44ba8c4911be05dc5018f3303a60bec0228c9f1a564094244860909b2144c298424380a22a9a001c3e30116052c3b18a030f5a25f44ba88df176608c40018a9515062a1453689631e1e11c405782708007052c3d6897700f62a9c00181a08463052c501823107c60eec24e80090592013c0e983cf05ca1c6c121854308b2136c23185728487440c038824306e908c61f183bb0a7a100463483070e360f740d5400387c6) (ReplayFast.packedGroup 6 0xa6c04f404da02e392405085aa800f00140208003000e26e40238a9515061eb47cd8bbb014625dc4be8975188a0f141e483c717ea2cec5d988550c1234dc3b88a8707760f8c2b68a8508e2326469f86990c9a03fc02a820d0c320cc2003c0410f5a25dc4be897517ea312403d896110aa2e6c5379017000601340e6827f029a04ac1608a59000e163c371872d005a0052026c7ad12ee25f44ba8bf5189201ec4b08b3b1766405c5cd8aa708421cc45dd8c450c1620a4589829b0d2a1a643c8847104420b0a020c003151e19443d68a7b009a00144bb897d12ea0d6c5e28b3b176621540208a6503162ba40b58f0f15ba01cc0da87471d1d01ce001818b15d23c3c1e782e506b62a3c0398abf1a2624842e2808b01360234593805b04a60e9c091409b893a06cc004408b86b60a2c02f88291b2101060018a8f0ca21eb44ba8bb312fa2cec026835b12ee001453d89d5037e010455f8261039a2ba40b58add0ca604dc1d383a51c7e091c070404180062a3c32887ad12ea2ecc00280850b0e06fc09b818b031a010457440858b0e06fc1dd818d026d01ce0018aa107760f8c2b6849d156245d40578d5f15ba06cc1f0800900ae0a2c2fe88291f01014630583c90fd10136550846f14f500de1fd8498802f16dc254821280071c0c001803704260ba401b8003067a005c0288a0300e608ec23889e9042608fc0268269028200343248d5f17da24f41788988809b089c2388003067a22440df89e303b6084c3828085121626642bc857d18aa17f407f81a101ba0674728804d0fce1cac36a83df00120dc40d8408584d608fc3b1807b04c206840ce4073837e278c2c3809b026204cc00480ef0a7a3a9438d91dc80a3000c19e8017112200dc109823f02f61714028819d072a01cc13481410c9209da039c69f0b2205ec0a581bf054a08c40848025025a22dc08f4051802e052c01b807303c9005e0df803713d2084c11f8003067a00a40ea858703a2067403d893d1332005c11d8a03034e0ad4098813302a603bc6ba401785122bcc00b83c50bfa00343f64037800608540878037152a0c444dc80030ec6076c028808b150e1eac1158bdb12ee25f44ba8bc517ea22bc46f8b3b176621545a7812908722a0c4b186bd184a02d42fe8af3150a11c40428d3f088a16ac40180b104460e5c16c909306dd02d601b8a950fca2c0c1188ea68117052c542808b1a11014601b8a9500520144045c5fd0c020f8c5904051806e2a2c0148a9506223424542817b002e171476d89e6806f1944001401180160e640084027862e19240ac402188e2004a001c70300a227a4109826b047e00841ad80030116180401b82270b9201cc11d84711a062c94485890f0862231459d859f094a39cc0e58269004e194c38281870e9e1b52039c23f044e17244f4860104261a7c05a820b01ae344c03988fd054a230c0dc85a1026a031a05ac69f0a8a084c0bd8af3037e02d41e981a9018e328405b8784818f0f4c34f87050f6e19cc3458455089608ba05acaf302f6164434f854513d21804152846d04d20504006815d0a42126c21680b513321fb41e280b7869e05f205ac23f044e17245e28bf512d2157c17b87ce814b25643f24037800601444f486010042022c3b1814b047611c40e8820b18aa242c48788c5180a237c59d8037030e0f4c13a80451ce640940098269085a13fc17286530e0a1a242d283890a0900de0a5823b13d2074462a890f11be082c23882751ce64094134842d05ca0f3c3298705016a1a2401b850480e708fc83388fd128e09ac1348141001a192447789670d820e6c1ce82d302cd0146010800301161d8c0288a9500e6061c54080a5156e280c23887b112fa25d460288df167621545be8d3f01fe004c53581d101f5029615785450d3e052c56285c917b233fc3d8842d14d625d41d78af310aa1032039c2af00e62adc3d8897712fa25d45e28c0511be2cec42a8b7d1a7e340c07f8603014a2b142e48d83123e03240df8156814b2adc238876303a229ac54080138026011410882930d3101ce157814b158a17240a182af02962b142e4869f0a8a2bcc2368521075e10b45ec40518042000c04580730622079c0288a8480e700840018763014a07d405b87ad12ee25d442a807318aa27041308aa880e7022c3d6897510aa2ecc4be8b3b06b603d41e981b90ca61c1408c80c700e6346a05bc003014a008406c81f5011602dc09340d980060294010808b06b61ebc4be897516762ecc42a80d901eb12440b584c881b3194c382874f023202d447586d50bfa435425d81aa80e7150c3ae8073093102de329874f016a1c1436a80730976126205ac74f00120f84164804f0e3602d2052c02106b6000c04585450d3e052c052832105ea180405b8705054a06240c381770e561ec44bb897d12ea2f1459d8c9f20e634dc2328027075e1714216817b067d02de3008321069a0c5c0bb8bd10f620c8c4be897508ea11cc59d8bb310aa03d405b87ec814b022c010800300a301441e9808b03721a7c1ad80a50f5a25dc5fa906921ca0e3c36f840903120b2c6508b2702a20814225868a814b052c0f086010e0a2e040c440518d3e0a940a5847d00a21eb44bb897517ea2ecc87286df095a3a3a028c35b03c10086010819d047e084c03d890b13d20294001805118aa08ea028c1b9033a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9c32087ad12ee25f44ba8c41178a2fd44698b3b176621540338a9f13f62c140148007153100a6001835106920b747568d7506f229640da83bb07c606cc1b886bf077a13ec253842d1d560c6a013c5c920ce191c06680b88047000c1a88349054e014a00bc7ad12ee31043208bf500ce25d46da87cb20f60e6443b8437021a163a00ac00305ba40bc50b8089218900161778003800600141268213047e008c00a81cd029a062c1b5826905d60674324872d00f60e5449e8e8d00621e4c445888d034608ec4c388b3129608d411c87cf1ad200ac2e285c90b9e323c11381c70292160c22b8575032a03244174015800a005400b8003000a27a4011824d047e06fc013823b04f6011c09b838f2206017c1b582691b821f2a013c1bf000a000c12689e90e62008c11f859104ea09ec09b8041071e440c11389170a7e0014001824d13d21cc40118015047e0f9402b863506d609a42fe8e41043e368a011c015000a008c00bc01704e9008e002823f0426000c148818b033a0e54126814d04d21cb41ed81d50de614e415c8e40802b00540c58015039a00140118003049a084c11f819d00f60e5449e802706d609a4324847f00623a340648987113a08ec3e78b710b9207a43e88226804f053400a4023800a00a40ea8003000a093400a82130046062c0ce4023847e1bcc32081cd04d60b4403d8395121624f46b1888b165e1e4c0fb898d085a286445387cf0602171473280c90b5615d42c185870476008c3528b62804700b41054015800600144f4824d04261cc400a8227004e067402d86010045016e0028213000609344f48015044e009c0ce8731052208fc02d823b08e201e449a860b00e60dac1348e8d18f224f441489490d6101ce01b805f87ca194c38783bd048e095a02dc0050426000c12689e9002a089c013873108fa017c134805b04ea10843f287e703e2182c4148d990576257c082405f800a084c001824d13d200541138027033a0a4402b8037a20600dc125867480af0f9402b405b800600141268275042627a400a8227004e067439882910cbe09ac11f899b133238344508d9917ea41cc69b90170142392417385ad11a2044422183011a520e3c10581bf026d015e387841e804f09ac11f82d100f60e544cc805117fe10843b8898d1142222c180864b0c9a03441794023847e17244f487e5057e26641c788c502c1005600289e9000609343988291042608fc0138041002a0dac13480230c9208ec64c8c2f10b624f41dd85fd03e50056002802713d2000c1268731002a08ec617885b077617f41e78056802b00140138003052227a41268183119618044cc8bf5000a000c14884570b06194c4f4824d0e620f3c00a85c50ada15d40ad901d0f6d01060018005049a09d4398821304d608fc04288cb0c02266c4cc8d9917ea23144a490170256011c11d804106d609a44b482d502e9011e465899b1b321cc423881d90d3203fc10684928083194c09784571c7e261436d8bcd0d1212941f085a5026a1edc14c4027800609ea00ac005047e0afc3e4838f0dbe261433a4007969e08b2002c00703160014003c00700060c4400a82fb06861eb4196814d004d0056020818b008200161ad8003000e0b8c18886510f5a25d45d9897d167600141b382af188a1f9c0cc8601084207c400a40418006001c13f832c802b016c18b4007802a0104023800306fa2a540008a8d000e3e6c3d58db10f1225d430586091766016c3f34007802a011c0208a9500022a340038a83042a06fc02f87890b0e011c001837d0ca60eec1f1807303662a140ff86791d06342202fc9b900be2a1a039c3bb07c6401202fc7ab17b636c44bb89750c162fd45d9877080bb1eac4ba80af1766258c04f40158ca2001e0018015008e1eb44ba8bb306a600540208047152a2eec0018f9b188a06643d68001151a001c002860900b7194c4ba8bb3078a0d6c172808b1052220c36f8247246a00241de8155093100560038041002a00141ad804d0f5a25dc5fa812b0582405c4ba885512fa2cec4b088c505ca0f3c0c589e10b56163c2d688b910fe339c540805b1a6e41cc088870117a2090402e83cd00be17fc35e82bb04220a8202fc9e11a122df435e82bb0585017603e8603027640a202dc72b12261a9402d86530c062c7c684808704962adc56290d50b060202026c7290f5900560e6807313c22a0402087ad12ee2fd480b897510aa25f459d8961178a001c002865f05ca0f3c04d8ac501423924026858f00ba16b446b805f20e634dc088870105ce3dac7708fe708861f1c6818d3f032e005202fc1cd0e56244c352805b00be194c0c38b1f0012092c0eb407380821eb4003800500062eec398800112fa2cec4bb8c4917ea0d6c32f807301620ccc4ba8bb30e621f940cc897d167602d4110879105aa3c3c69b84a2816b25d45d987310fca06644bb8bf5202e25f459d896100fe16ac37c8f0f110620a203fc7310fca066445c83cb0536423403f40b1a02e29cc4da80a11c9234dc058407392ea2ecc39887e5033217f41e2885512fa2cec04283bb07c601cc02b856d13a22abc53187b51e1e34dc39e8d3e816318442d6886f02222bdc32682e703f20c0a04dc3cf039a000c1dd83e30ada091455b90db00ad01ce4ba8bb30e621f940cc85fd078a25f459d83bb07c6015c2b68aaf0f6a) (ReplayFast.packedGroup 6 0xa2018c00300820084003834900fe00c4036806b076e0fc4019841d173a1d6c62b87ad011a25d45d9808381060f042534083898e3862018c003000e0084020807f10ba133c1f280310f5a25dc4be8975178a2fd459d8c5d010200a63298029077a020c71f9234810702442008083060902065d991ed23e21454187907d0b66208c3b2403187ca01fc02b853f23da00c436f84ed188e000c1828ea101ee3ee420e4031800614fc22a805707ca01fc70984fb08462f4c00180a923da386418785fd07923a843d7897712fa2f145fa8b3b18ba00c420e838f0c12020453d8add20e6070a040ce5f0ee22af2018c08d006101fe0018555030602741dd83e300f221743d684cf08b225dc4bf857317ea30e42a889b100ea1b7c3e487cb072e21da03ac00303fe2442020c021000e01d403e800305ba0d241a8806900820196001806d00d606f41db81b68083000c3d68975176625dc5e2806906a20d2438d885d008213d414f85fd0fca1cac3c2867f1a9203248338d0915510106001885d0e361eb44bb8bc518ba25d442a806906a2197c7098065099201044ba8bb312ee231414f84fb0bfa12943f2859f0b921df2032c4cf0ec61abc01f85c517f201946da403f80060d441a4829f09f612fc28e837108da023c01f898080d3000c1a883490d3e014c025807f00da0edc03486bf08960dc423b849e80ff000c029804b0d3e0d4438d885d0312132c22a82c9093e22b4104407d800e01ee00182dd06920d44756871b10ba11642f684d51c2615cc27d8551011212dc34483710626101c20281b901bd017e039805e80f3000c1f183bb037a0edc07981850ae60b840f1407580061eb44ba8bb3000e0d4402d80730e36217402f83e5053e17f420084150fca0dc4004872b059213c426d82b680e7000c1a4806d037a0fc435f84e506e1017e0018053009608c434f83510e362174265818907ca115416480d309f6146c3b0405b80060d441a482dd07763ab41f1871b10ba116470984fb057a15ca02cc00300522172029c00306921a7c16e81250989011e1e0824e80831714119403181ee1122017c00306920b7403583b701fa308a014c06f0ca638fc1de90d08043001400387ad12ee2f145fa802f15320514010819b050241a2010c7ad12ea2ecc0178a9912ee2fd45e28b4f028a25f459d8961137a00845508bbb005216ac03f402180062a644bb8bf5178a2d3c4ba8855176625f459d802114de09740b5825b153e08c464e85fd06a20a7a017c97517663c3c4be8b3b11be301401788cb029e052c550402f80060eec0c183e3152e46b423880af14b200bc5508731177603a434c402f8ec6004c537402b800603e420e40298e6223c2010c00512ee2fd44de839f0f9625d45d9897d1676197c3b1883b02d629ba003c00704da190415780c50642008417a87b112ee25f44ba8c411c4e2ecc42a80278c8e190459d8b0505b210e426889630386105c0a34021800e09b432082af018a1eb44bb8975118a2ecc01081f50c02307c7478e27069a0d9c0e785c501950086003826d0f5a25d41578bb30c8225f459d8677018a258c02886b7064200841b38d371df6191c05e402187c61eb44be8b3b12ee310400b834d0132039200fc5fd053d003e001858300e9001e0018349000e2b6c54e89cd001e2aec3d7804312ee25d45ed8bf5176616cc4b18051045a1dc412e839701ce2b5412d87cb15a60d4436f80230592007c35f807106e21004634401f84b60ef488f84fb0e9e0db422f84150372348c16d400f800e003c0018adb03ce2ab4300834905ba3ab4622872b1dee286c6ba835116ca4354065400f800e2a7456d83bb07c61ecc4bb897517ea2ecc4b18f0f00a21a3c492801f0042003c56a402180060f8c1dd80011b622b4c2fe81ed07820ef43f890d6803f0f14015917e801f000c2aa8349005e1afc6da87cb099e0e642ea4007800a001c32087ad12ee25f44ba8c41178a2fd459d88551912019c007801f158a191c4b38b2b0b660b642c783a11712036c673810d1d22009c25984730835007e001800f0f5a25dc6208c8912ea21544be8b3b11be30145fa864106920b744698ae30052008457486f31842007c3e5402180060d2416e8ead06a20de46ba8a6b005a2df401082a7068d0086001837914d61d8c1658a8121aa032c0108ab68053000c16e87ad12ee0d244698ae30aaa31045fa8067002e2ba46e286f3119a21dc3e5401780060eec1f181b306e20d2416e8ead1aea1afc00183bb085e0ef4253852d0635003e3d68977188219045fa8067191225d45d9897d1676001c4fd8029001e0d642d9822c801f000c3d6897717ea3104320806712fa2cec4ba8bb300b2003c00b80970692008c1a882c905960ce401885b300a21cd2018c00f0f5a25dc02c8975176631043208bf500ce25f459d80170dd21b7c33b89fb10aa22bc5398051088e1af40af8399110201c45fc83bd02ca13ec88f842d0e5641cc0a3823c8053000c3d6897718823224007805912ea2ecc3208bf500ce25f459d8017012e1b7c33b89fb12fe30e41a483bb07c646b4015802f03260144223839917f205b40b4811501fe040419886a7005100be001809707760f8c0d9834900461afc16483bd001210540f6402b878a0dc43f485fd067500a6106802f1c5e07043bb400780060d2416e82c5137a)) (q (ReplayFast.packedGroup 6 0x200c06e818f01923ad2008c005178a2314713855b0b420b6416b830c8017005c3b180070016025c00887ab12ea215400e8031068a180438b401d801600440038097002e01ec04c808e8023001c00580970096005c3b1833d00d2003c3d5897712fa25d46208bf516762ecc6448041068a29dc0088a6e801f000c1a88583001e43542f683b50d7e1fcc20e837103fa15a47618088801f000c7fd800f003a3a7c1ae9115234a1072005c00306a20b7400b8763000e0cf40878379037e278c005803d1122019438d885d00de133c01889e1154e2a0455b8ac50b9201e427a84411c261a2412a81e901220ae43bc80cf15c61924054802b071e0c4c06e80ff014234fc3788235113220da054c8fd178a20ac4b340a18c9211c407f895b1a7e382c637840f1216084410782d90b361252048c003037e0d441538fbb0f160c4c395874f01ba2b8c07f8c9b1bea34fa03cc4710c7217f46818b25121610b4462913b09f500f63b181a700622b6c55b8ac500f2301c5e2882a806306945848aa88017000c00b8379037e001c19e8cbd00a605ec2fe85c5001627845538a8115b62b14320848f006200f4267809107320e5c1f5858f12160434059892f0ce1024632087cf11de26344c38933121a230c323900120f602cc193403d800606fc88a83b901da037418f80ff03d215ec869866a8063000c003833d00120de40bd80250b8a06fc65e85fd0b22014c4f183510dbe047437f86fd00460fac8a984eb121615e423283af0ef2447a004c17b037e32f44f182a71f760024024837a8017000c1bc817b00a606fc65e85fd000e002c0018379004a171419e81bf13c60b7436f811d004613ac018840707b21d3c01e86d880630e3c0bf8af88047000c1bc802505ba445435f83b906320dc40768bcd14860c7a00bc003000e0cf41a88073013a025c01887ab12ee25d46208bf51766005c03380230e3621743c583e50e56391c14f402380060d440d380230121005e003833d013a01ec047807b1912155419e809d002e081c77c886b022e1f2a018c007067a027404b8069013e019c018808f94ee0d1453040678006027403982dd05920b2c04d825b00e20b6c27383ff00120f7462683048063000c002809f0f5625dc6208c8912ea2ecc5fa8bc505ba001c19e8023054e1f243e585c502de0e3c04784050ba20f141eb83710fce026c0cf8ef9006232c40338e270c8e0d1416c80da813f000c1f183bb0b06003c2b5856f08a6469204ec00306a206fc4f1809b0c720f9412d911505960ca204dc40107e502660a787ab12ee25f44ba8c4117ea2cec5d98c89002102464bb897517ea2ecc3e5838f0121025e540834514d502463c689cf0809023e6448e57022d002e3d5897712fa25d46208bf516762ecc64487c921ca173c54c800b1575022e0018d75077a31ac2538d48810f086439a40858d3e391202ec97717ea2f1403f805c8043173c010405d938a017203ccac50dea209202ecac51532028c55f4033800643541318070800f0174003803300060a740a6820d07622e7c1d4407580062a642e490691a2a156a02ec0750066001c02e87b112ee25f45fa8b3b000607341a483db029a097c28a8f290809017603c805d00ea00cc003806180060b741a483db053a31b4017825f00c2217467e82a7090a115485c8093056611ec58587fc80f3001c01dc03b000501de001804318da00bc42e806f00f101d602e8033000e000c1a483db053a31b404e802f029a097c106885d080a01bc22c85ed071e01e409f898d0f961b7c03b807480bb001c019800306920f6c0a6825f080a0e3c02e40798bda14fc2c181eb018618ca02eccd90f59013600189db083a07fc10084290111010e001845701e2162c82a857502b6135402482e0802711c45be802d002501061158a5c80671c0c003403180062a744698a9e80430e643e7400780420abc0188007009a0b8a003c0210062001c157806903e900c60018021055e0314003803106ce0b8c3d68c45177625f44ba85fd078a0f1c6028b3b17660d2441183831a6e231c02183170052010488a885d0fe60a1c0de8033080607a402e82fb05723aa2021c7ad12ee2524324846b17a101060018057222a21743f9841d07e205cc10081dc8063000c003802100b60d44034807300620a1a010c00700422a9c02080430f5a25dc5e28bf500f22b1403fd069071e00aa03cc07900fb000c16e83491d5a01b442e40798f5a25dc4a48bf523a62b8c40087cb017e19241b18af680870104010807d158a17240038a810ec627840348ab717b2360c3d78471086225dc4be8975180a237c59d885503962df42bc8d3f0c0602ac00980ac808301040108ae9154e1eb44bb8bf520fa25d442a897d13c2001c0218ac50b66392440285ab124e01e423e84711a0634fc12281970ca61a9430683ef03fe1aea03cc021000e01040218ac515d22a9c3d6897717ea16cc4f0907d1c9216b4468897d12c22f1403c802923a620043b38511090d01e6001865f222a21743f9841d0402032462b8ee1081e110a021c003030601e4122802910b901060018021000e016c02f835100e62adc018c85d0f5e0f944ba90db053d008601880410042001c03f87ad12ee2f1462e80a300862afa03fc00306920b74756885d05f201b6001845900de194c387807509aa07aa014c3e500da) (ReplayFast.packedGroup 6 0x4e03b806100261d3c3a687751c5604241ec80270f2a0cc42758d5b0db5004e03b8061002635d40be804900ea0dc4067803f0a3a1b72009c077037e278c01184eb223d003e000801113d2180400081d5017a012c320806100ee031403f800f0476069c6f9872b020e0032008c013002e004401d803d00ee125c04e824901ee026200bc00b0002001c0ce8013044e075432089e900ee00541348141001a09d400e860b0c12005c49e8999119e356469b83830b02231c286401580ee027406280730196139c033802a8027035c00089e90002001c0ce80bd0416075404f82750476011400982690282003415a90dd127a250c59d8949171a02fc5a8823709fe36bc463899d0705004e03b807307c60eec00a81b30f2a0dc405383bb085e022a005c00104d5001e11f800180da0364003800107aa02d400582a3014600ec0e68681081205c400c801b02b6022404b90d51b1201c2005c00700020f5405a80a300760364005803d11ca004c07b80b100ba025c71a81c50ffa024c164848d0c52013c38d9100800301b406c8001055e004c0058007005a012c043807d016e0c5c0298e73050d00b600980d90776001c01d8077010e027c0188033122a013431381fa802701ec06c40018002001c19e800b007601e41e784970cea026c13984610389000606d80130f5a25d442a897d12c225dc4a48bf501b2002c04d800101062784535824523a62b8c57488011b6a02fc3b48d69030623c42e7828d005a20b2041c013013600043d68975176603640038e1923da17f47478031877600ec04380b3015a02dc24b8031017610bc21183068003000455f403380de00cc04140138026036e2aa806d800e00ec00581c90165004e06c87630f5a25d442a897d1676237c602809b00da016c0a5801312ea21545d9897d1676001c1ad80f48137001c069803b001602b403b83cf092e1214139833080db002c003835b00da078456240118022023401d80d301360872009c00b150229ac0098ab681b3035c00340ab807602ac1e983b281af00ec33a8a430159034e1e882510169000656280011579000e163800281a306dc00140cf8632000a066ce130005032e19c800281930cac00140c784de000a062c3510005030e3188002817b0de400140b99bca000a05bc85d000502d643880028167107400140b185c2000a057c29d000502b64ed800281570ddc00140a98696000a053c6bf0005028e5f780028143315c00140898112000a002c005073d02666148002812f0fdc00140958fe6000a048d1150005023e5ce8002810f0eb40014083a16e000a040cbfd000501fe756800280f32dfc00140778692000a03ac0ed0005018616e800280bb0c74001403f863e000a01ec2df000500ee1d180028067080c00140318402000a014c3550005004600181df04a6262c32d83ab0e120cd2005c0030c62001e001800b000e0cf4008829d00521c0c01881ff17fa085c1598c80806301dc03040298006002c003801107b600c419e814d04be04745178404802300ec005c003007e00cc003806d00ba0cf40088b9d001600f401880970f5625dc4ba8bc517ea2ecc62e907d0b663924051806b00520c3c210876480db29cc1a28a5c80d7000c046885d222a01ac1f8841d0eb6020c62b405d800e29641a28a6e807f002c01f82af002201041a082fd12fa25d43008b3b176600a403280e4807f00440208033001600fc4f08aa715022b1457487ab12ee25f44ba8bc517ea2cec402805d00fe00a202ec9e112262b8c8398d370c92158201fc00300220104019803f05ba002c003833d00ba1eac4bb8975178a2fd45d98c5d00ca028c03a40658a7e00a41f28e190bfa3a8202ec011008200cc01f853f021e002c4ea8abf04561eac01483e512ea47b47508bb31c8d010600182dd10ba01ac3ed403d94ca0d1453d40118066002c00382c506b21eac19b897712fa25d46208bc517ea237c59d885500220abc5408adb15d216cc1fe8c210c82400437982251712121c4e540118f5625d442a8bb312fa2cec4bb8c4100222fd42d9803c8067000c003833d0066025c025803105ba3ab4020885d00a61eac4bb897d12ea2fd44a4896116762ecc001800b0bda11642678007067a07fc0368bfd055647b41878e1902b647c41e483c70ae641f42a883691f7a12d41cc835f017e221a029c5ed0b0614fc1ae81bb0f4101060038033012e002c0188479068a15c2019c007067a00cc5018003037e029a019c003008607bc4d283b5006500fe267800b0f5625dc4be897500ba2f145fa8b3b005231741228081055500461368641002100f66208c8917662fd441180510ee2021c56a4027800606fc35f8071070203b406e4011804e3bea005c00700160044018c2fb068a05da015c74f04b1005e6208b31002d00763208df108ea11cc00b890b127a26642bd8e4d0b5e1fb200bcc411292389c33486c105b20b5c04a40118006002c003833d018a004414382af05ba0de40df8351013a0bd44f18c551ce6242c487831718822f1459d8177002e044c032885d00de00ac4568e13003a09540678779051d00ae001842d089e157406480dd1bba256a00ec0031c2600fa00bc287070a086c1c640118006043c157832100a605dc136864106f206fc579817b013a0bd42fe85c5091e0044485893d16fa02cc84188cf01fe))) (q (q (ReplayFast.packedGroup 4 0x1dc05980b70082025401b808f18d60f040504005801a002c39885a102c600141b087e306ca192c7aa400d8012000412640098e06000400689e9001209a400884bc8013004c01d800f007a0024329870501a600543a7874d015606e43ae8e7901aa021431d80290451005606987050ca600ec01e86d511d6032446a818907c20fe41fa853d09760342009c001001a00244f4801304d201a425e4013800e000400689e90c02002400782270b92194c382801104763154238890b164a2314216859f0172033425290d0802301a4004400f80f60022006c001001e0044134864913d20034000800900e6017c06280b704760f9400f8df280230054007c05b00130024007803b00ee0f3c0618675092e10142038a4301ee031a004c001000e00440ea89e9033a003c11385c904ea18046b0823b002e0024003800113d218040ea82270b921904105848f003237c423a801b002622240c88b3b20e6015200dc3c7138e233a00cc001000e002c4f4860103aa172424786410e8a1d1c009888b12ce06448ed8919125e040c21f85a1200204e2009c007000218042e482d905ae01541799083027a03ac485400980ee15146a5800915e6009400940178002002c00381d5044e172432089e904d20504090800d0f860b6416b892f130e400474880210741) (ReplayFast.packedGroup 3 0x27a4148800504d2003c3508226801f01dc03080430b0601fc02580b700de14fc1ae85ed03d610943d0400580120004003800d000627a4398829100fa089c13a85c90c023a3c0528af91336266437d86f91b32231483980048007000400480110522060c03b8013001e00ec0438033000602ca007c0010012001c005800d0522060c03b8013011e27a4007801104d2018c13a864908fa1cc40ce897100720c3c03580510d1e0c9426788fb12ba396a009c0010012001c0068291002209a432489e90e62030c020819d12e20192008c00900020a440048057005e02da007c009000e000414881830dbe0dac02b80910ca6)) (q (ReplayFast.packedGroup 2 0x30bc4f44005800e00240068001000a09a41b58003047627a43988e8d001624f40ce89490076038c33a400b80120004003800d00160dac13480630c9211c47468c79064a24f2002c00900020034148800303fe02a411d89e900ee0204046825b126a17f40608449060e011c02c4003801a001c00480010006) (ReplayFast.packedGroup 1 0x3400480070002000c0e6800504d21cb4324836b006a02bc0ce820d055224f45fa894912d2008416c82d7029100160a680038002003400280030476)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461922 : (runProg 6 (evenMask 217) (s2461922,get4 s2461922 0) p2461922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h41 h43 h44 h51 h52 h58 h59 h61 h64 h84 h91 h96 h107 h112 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461922 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z880,Z3957,Z880,Z880⟩,(R u96 Z1630 96),(R u43 Z2394 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),(R Z4047 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1820 u44 44) u52 52),Z2586⟩,⟨⟨(R u43 Z478 43),Z3710,(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1292 u58 58),(R u7 Z1965 7),Z2776⟩,⟨⟨(R u70 Z677 70),Z3864,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z2901⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z957,Z3979,Z957,Z957⟩,(R u65 Z1675 65),(R u112 Z2463 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1132,Z4086,Z1132,Z1132⟩,Z1850,Z2687⟩,⟨⟨Z557,Z3745,Z557,Z557⟩,(R u91 Z1349 91),(R u71 Z2002 71),Z2796⟩,⟨⟨(R u71 Z720 71),Z3895,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1505 u32 32),(R (R Z2299 u41 41) u61 61),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3413,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1029 u5 5),Z4005,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1715,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1187 u32 32),Z4120,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1886,(R Z2721 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,Z2049,Z2820⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,Z1526,(R Z2327 u125 125),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3465,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4025,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,Z2547⟩,⟨⟨Z448,Z3658,Z448,Z448⟩,⟨(R u121 Z1251 121),Z4160,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1924 6),Z2754⟩,⟨⟨(R u6 Z638 6),Z3829,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R (R Z2143 u44 44) u58 58),(R Z2858 u115 115)⟩,⟨⟨(R u65 Z834 65),Z3937,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1571 91),(R u112 Z2359 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z895 u84 84),Z3965,(R Z895 u84 84),(R Z895 u84 84)⟩,(R (R u96 Z1637 96) u128 128),(R u43 Z2399 43)⟩,⟨⟨(R u71 Z308 71),Z3533,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,(R (R Z1824 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3716,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1296,(R u7 Z1973 7),Z2782⟩,⟨⟨(R u7 Z691 7),Z3874,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2263,Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z3983,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1684 65),(R u112 Z2470 112)⟩,⟨⟨Z368,Z3582,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,(R u91 Z1360 91),Z2011,Z2804⟩,⟨⟨(R u71 Z727 71),Z3899,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),Z2304,Z3052⟩⟩,⟨⟨⟨Z164,Z3424,Z164,Z164⟩,⟨Z1037,Z4009,Z1037,Z1037⟩,Z1721,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z421,Z3627,Z421,Z421⟩,⟨(R u96 Z1198 96),Z4135,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1895,Z2729⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,(R u96 (R u91 Z1402 91) 96),(R u121 Z2096 121),Z2830⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3486,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1071 6),Z4030,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u43 Z1748 43),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4164,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1938 70),Z2758⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1440,Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z845,Z3941,Z845,Z845⟩,Z1576,Z2363,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z905 51),Z3971,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1644 1),(R u112 Z2411 112)⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1836,(R u51 Z2613 51)⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,Z1307,(R u7 Z1978 7),Z2786⟩,⟨⟨(R u7 Z700 7),Z3878,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R u112 Z2267 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u52 52),Z3991,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,(R u112 Z2479 112)⟩,⟨⟨(R u1 Z379 1),Z3593,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4109,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),Z2703⟩,⟨⟨Z578,Z3776,Z578,Z578⟩,(R u91 Z1369 91),(R Z2035 u48 48),(R u51 Z2811 51)⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,Z1516,Z2311,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4013,Z1045,Z1045⟩,Z1727,(R u57 Z2506 57)⟩,⟨⟨Z431,Z3635,Z431,Z431⟩,⟨(R u57 Z1223 57),Z4139,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2738⟩,⟨⟨Z618,Z3811,Z618,Z618⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2109 121),Z2840⟩,⟨⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1562 96),Z2346,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),(R Z4036 u84 84),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 (R u43 Z1754 43) 51),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z463,Z3680,Z463,Z463⟩,Z1270,(R u70 Z1946 70),Z2762⟩,⟨⟨(R u70 Z661 70),Z3841,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R Z2167 u122 122),Z2886⟩,⟨⟨Z856,(R Z3945 u84 84),Z856,Z856⟩,(R u96 Z1615 96),(R u112 Z2368 112),Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z3975,Z952,Z952⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3559,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1842,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3737,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2791⟩,⟨⟨(R u7 Z706 7),Z3882,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1491,Z2276,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z3997,Z1022,Z1022⟩,Z1704,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u65 Z396 65),Z3608,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z1880,Z2710⟩,⟨⟨Z590,Z3783,Z590,Z590⟩,(R u91 Z1373 91),(R u112 Z2042 112),Z2815⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3907,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,(R u96 Z1520 96),Z2320,Z3098⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z4018,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1736,(R u121 Z2531 121)⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1420 96),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2853 u115 115)⟩,⟨⟨(R u65 Z826 65),Z3933,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 (R u91 Z1566 91) 96),(R Z2353 u48 48),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3512,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),(R Z4043 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1796 u107 107) u115 115),Z2573⟩,⟨⟨Z471,Z3694,Z471,Z471⟩,Z1277,(R u70 Z1951 70),Z2767⟩,⟨⟨(R u70 Z670 70),Z3860,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2892⟩,⟨⟨Z868,Z3951,Z868,Z868⟩,(R u96 Z1621 96),Z2374,(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z3958,Z889,Z889⟩,(R u96 Z1634 96),(R u43 Z2395 43)⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4049,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1821 u44 44),(R Z2588 u122 122)⟩,⟨⟨(R u43 Z481 43),Z3712,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1293 u58 58),(R u7 Z1967 7),Z2777⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R u112 Z2260 112),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z959,Z3980,Z959,Z959⟩,(R u65 Z1676 65),(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2690⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,(R u91 Z1355 91),(R u71 Z2003 71),Z2797⟩,⟨⟨(R u71 Z721 71),Z3896,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1508 96),(R (R Z2301 u41 41) u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4006,Z1032,Z1032⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z409 65),Z3620,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1189 u32 32),Z4121,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1889,(R Z2722 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,(R u112 Z2051 112),Z2821⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,(R Z2328 u125 125),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4027,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,Z2548⟩,⟨⟨Z450,Z3660,Z450,Z450⟩,⟨(R u121 Z1252 121),Z4161,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1925 6),Z2755⟩,⟨⟨(R u6 Z641 6),Z3830,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1433,Z2154,Z2859⟩,⟨⟨(R u65 Z835 65),Z3938,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1572 91),Z2360,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u84 84),Z3966,(R Z897 u84 84),(R Z897 u84 84)⟩,(R (R u96 Z1638 96) u128 128),(R u43 Z2401 43)⟩,⟨⟨(R u71 Z309 71),Z3534,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,(R (R Z1825 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3718,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1297,(R u7 Z1974 7),Z2783⟩,⟨⟨(R u7 Z694 7),Z3875,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2264,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z974 u52 52),Z3984,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1687,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z370 1),Z3583,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z575,Z3757,Z575,Z575⟩,(R u91 Z1365 91),Z2017,Z2806⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2306,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3427,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1039,Z4010,Z1039,Z1039⟩,Z1722,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z424,Z3629,Z424,Z424⟩,⟨(R u96 Z1204 96),Z4136,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1900 u69 69),Z2732⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,(R u91 Z1404 91),(R u121 Z2098 121),Z2834⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1555 u27 27) u32 32),Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4031,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u51 Z1749 51),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z457,Z3668,Z457,Z457⟩,⟨(R u121 Z1260 121),Z4165,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1940 70),Z2759⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1445,(R Z2164 u122 122),(R Z2882 u52 52)⟩,⟨⟨Z847,Z3942,Z847,Z847⟩,(R u91 Z1578 91),Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u27 27),Z3972,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1647 1),(R u112 Z2412 112)⟩,⟨⟨(R u71 Z313 71),Z3547,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z530,Z3724,Z530,Z530⟩,Z1312,Z1979,Z2787⟩,⟨⟨(R u7 Z701 7),Z3879,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,(R u112 Z2268 112),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1696,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u1 Z382 1),Z3596,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),Z4110,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1876 u5 5),Z2704⟩,⟨⟨Z579,Z3778,Z579,Z579⟩,(R u91 Z1370 91),Z2038,(R u51 Z2812 51)⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,Z1517,Z2313,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,Z4014,Z1048,Z1048⟩,Z1730,(R u121 Z2519 121)⟩,⟨⟨Z433,Z3637,Z433,Z433⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2745⟩,⟨⟨Z619,Z3816,Z619,Z619⟩,(R u91 Z1411 91),(R Z2112 u107 107),Z2841⟩,⟨⟨Z814,Z3930,Z814,Z814⟩,(R u96 Z1563 96),Z2348,Z3204⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3505,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1079,(R Z4037 u84 84),Z1079,Z1079⟩,(R u51 (R u43 Z1760 43) 51),Z2568⟩,⟨⟨Z466,Z3684,Z466,Z466⟩,Z1272,(R u70 Z1947 70),Z2764⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R Z2168 u122 122),Z2888⟩,⟨⟨Z858,(R Z3946 u84 84),Z858,Z858⟩,(R u96 Z1616 96),(R u112 Z2369 112),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,Z3976,Z953,Z953⟩,(R Z1661 u41 41),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3560,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3739,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2792⟩,⟨⟨Z709,Z3883,Z709,Z709⟩,Z1499,Z2278,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z3998,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u65 Z399 65),Z3609,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4116,Z1170,Z1170⟩,Z1881,Z2712⟩,⟨⟨Z593,Z3784,Z593,Z593⟩,(R u91 Z1374 91),Z2043,(R u51 Z2817 51)⟩,⟨⟨(R u112 Z778 112),Z3908,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u96 Z1522 96),(R Z2323 u125 125),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1741,(R u121 Z2532 121)⟩,⟨⟨Z442,Z3653,Z442,Z442⟩,⟨(R Z1237 u27 27),Z4152,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1920 6),(R Z2751 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3826,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z828 65),Z3934,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 (R u91 Z1567 91) 96),(R u112 Z2356 112),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3514,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),(R Z4044 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1798 u107 107) u115 115),Z2579⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,Z1280,Z1952,Z2768⟩,⟨⟨(R u70 Z673 70),Z3861,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z2895⟩,⟨⟨Z870,Z3952,Z870,Z870⟩,(R u96 Z1624 96),Z2380,(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z892 u84 84),Z3961,(R Z892 u84 84),(R Z892 u84 84)⟩,(R (R u96 Z1635 96) u128 128),Z2396⟩,⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1822 u52 52),(R Z2589 u122 122)⟩,⟨⟨(R Z495 u27 27),Z3713,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1294 u58 58),(R u7 Z1968 7),Z2780⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,(R Z1476 u125 125),(R u112 Z2261 112),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,(R Z3981 u84 84),Z962,Z962⟩,(R u65 Z1681 65),(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R Z2694 u115 115)⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,(R u91 Z1357 91),(R u71 Z2004 71),Z2802⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),(R (R Z2302 u41 41) u61 61),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨Z161,Z3417,Z161,Z161⟩,⟨Z1034,Z4007,Z1034,Z1034⟩,Z1718,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3623,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u96 Z1191 96),Z4122,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1890,(R Z2725 u61 61)⟩,⟨⟨(R Z604 u5 5),Z3792,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1395,(R u112 Z2054 112),(R u51 Z2823 51)⟩,⟨⟨(R u1 Z800 1),Z3917,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2329,Z3158⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1067 6),Z4028,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2551⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4162,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1926,Z2756⟩,⟨⟨(R u6 Z642 6),Z3831,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,Z2156,Z2862⟩,⟨⟨(R u65 Z837 65),Z3939,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u91 Z1573 91),Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3969,Z898,Z898⟩,(R (R u96 Z1639 96) u128 128),(R Z2406 u48 48)⟩,⟨⟨(R u71 Z310 71),Z3540,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,(R u51 Z2606 51)⟩,⟨⟨(R Z522 u107 107),Z3719,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1301,(R u7 Z1976 7),Z2784⟩,⟨⟨(R u7 Z695 7),Z3876,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1480 u125 125),Z2265,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u52 52),Z3987,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1693,(R u112 Z2474 112)⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R (R Z2698 u84 84) u115 115)⟩,⟨⟨Z576,Z3763,Z576,Z576⟩,(R u91 Z1366 91),Z2023,(R u51 Z2807 51)⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2307,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3432,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1041,Z4011,Z1041,Z1041⟩,Z1724,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,⟨(R Z1212 u84 84),Z4137,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R Z1901 u69 69),Z2733⟩,⟨⟨Z613,Z3806,Z613,Z613⟩,(R u91 Z1405 91),(R u121 Z2100 121),Z2835⟩,⟨⟨(R u1 Z808 1),Z3925,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1557 u27 27) u32 32),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R Z4032 u84 84),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1751 43),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨(R u121 Z1261 121),Z4166,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1941 70),Z2760⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),Z2165,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z849,Z3943,Z849,Z849⟩,(R u91 Z1579 91),(R u112 Z2366 112),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),Z3973,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1650 1),(R u112 Z2416 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4062,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3733,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1316,(R u71 Z1988 71),Z2788⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2269,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z3993,Z1013,Z1013⟩,Z1698,(R u112 Z2483 112)⟩,⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),Z4111,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1878 u5 5),Z2706⟩,⟨⟨Z580,Z3780,Z580,Z580⟩,(R u91 Z1371 91),(R u112 Z2039 112),(R u51 Z2813 51)⟩,⟨⟨(R (R Z763 u32 32) u48 48),(R Z3905 u84 84),(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1518 96),Z2315,Z3086⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1051 u69 69),(R Z4015 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,(R u121 Z2522 121)⟩,⟨⟨Z434,Z3639,Z434,Z434⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1914 6),(R Z2747 u125 125)⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,(R u96 Z1413 96),Z2117,Z2846⟩,⟨⟨(R u65 Z821 65),Z3931,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1564 96),(R Z2351 u48 48),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1086 70),(R Z4039 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u51 (R u43 Z1763 43) 51),Z2570⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,Z1274,(R u70 Z1949 70),Z2765⟩,⟨⟨(R u70 Z667 70),Z3858,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R Z2169 u122 122),Z2889⟩,⟨⟨Z860,Z3947,Z860,Z860⟩,(R u96 Z1618 96),(R u112 Z2371 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z3977,Z954,Z954⟩,(R u65 Z1670 65),(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,Z2684⟩,⟨⟨Z554,Z3742,Z554,Z554⟩,(R Z1320 u122 122),(R u71 Z1999 71),Z2793⟩,⟨⟨(R u71 Z714 71),Z3884,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2280,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4001,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u65 Z402 65),Z3610,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1176,Z4118,Z1176,Z1176⟩,Z1883,Z2713⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1375,(R u112 Z2045 112),(R u51 Z2818 51)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3911,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R u96 Z1523 96),(R Z2325 u125 125),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,Z1742,(R Z2537 u115 115)⟩,⟨⟨Z443,Z3654,Z443,Z443⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4158,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1921 6),(R Z2752 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3827,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1429,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z830 65),Z3935,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1569 96),(R u112 Z2357 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3515,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),(R Z4045 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1799,Z2580⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,Z1286,Z1958,Z2770⟩,⟨⟨(R u70 Z674 70),Z3862,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z2897⟩,⟨⟨Z876,Z3955,Z876,Z876⟩,(R u96 Z1625 96),Z2382,(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z894 u84 84),Z3962,(R Z894 u84 84),(R Z894 u84 84)⟩,(R (R u96 Z1636 96) u128 128),Z2398⟩,⟨⟨(R u71 Z303 71),Z3525,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1823 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨(R u91 Z503 91),Z3715,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2781⟩,⟨⟨Z686,Z3873,Z686,Z686⟩,(R Z1477 u125 125),(R u112 Z2262 112),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z965,(R Z3982 u84 84),Z965,Z965⟩,(R u65 Z1682 65),(R u112 Z2468 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R (R Z2695 u84 84) u115 115)⟩,⟨⟨Z563,Z3750,Z563,Z563⟩,(R u91 Z1358 91),Z2005,Z2803⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2303,(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨⟨Z163,Z3422,Z163,Z163⟩,⟨Z1035,Z4008,Z1035,Z1035⟩,Z1720,(R u57 Z2497 57)⟩,⟨⟨Z417,Z3625,Z417,Z417⟩,⟨Z1193,Z4133,Z1193,Z1193⟩,Z1892,(R Z2726 u61 61)⟩,⟨⟨Z609,Z3801,Z609,Z609⟩,(R (R Z1400 u27 27) u32 32),Z2060,(R u51 Z2824 51)⟩,⟨⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2334,Z3178⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4029,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1747,Z2560⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4163,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1935 70),Z2757⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1439,Z2158,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z840,Z3940,Z840,Z840⟩,Z1575,Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z902 51),Z3970,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1640,(R u112 Z2410 112)⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,(R u51 Z2610 51)⟩,⟨⟨Z527,Z3721,Z527,Z527⟩,Z1306,(R u7 Z1977 7),Z2785⟩,⟨⟨(R u7 Z697 7),Z3877,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R u112 Z2266 112),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u52 52),Z3988,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1694,(R u112 Z2476 112)⟩,⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4108,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨Z577,Z3775,Z577,Z577⟩,(R u91 Z1367 91),(R Z2033 u48 48),Z2808⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2309,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,Z4012,Z1043,Z1043⟩,Z1725,(R u57 Z2505 57)⟩,⟨⟨Z428,Z3633,Z428,Z428⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,Z1905,Z2736⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,(R u96 (R u91 Z1407 91) 96),(R u121 Z2107 121),Z2836⟩,⟨⟨(R u1 Z809 1),Z3926,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 (R u91 Z1561 91) 96),Z2339,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3495,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R Z4034 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 Z1752 51),(R Z2566 u58 58)⟩,⟨⟨Z460,Z3675,Z460,Z460⟩,⟨Z1269,Z4167,Z1269,Z1269⟩,(R u70 Z1944 70),Z2761⟩,⟨⟨(R u6 Z653 6),Z3840,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R Z2166 u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z854,Z3944,Z854,Z854⟩,(R u96 Z1614 96),(R u112 Z2367 112),Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z947 u84 84) u115 115),Z3974,(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,(R u1 Z1653 1),(R u112 Z2418 112)⟩,⟨⟨Z315,Z3551,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4078,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1841,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3735,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1317 u122 122),(R u71 Z1993 71),Z2790⟩,⟨⟨(R u7 Z704 7),Z3881,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R Z2273 u107 107),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z3994,Z1019,Z1019⟩,Z1701,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z391 u41 41),Z3606,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z1879,Z2707⟩,⟨⟨Z586,Z3782,Z586,Z586⟩,(R u91 Z1372 91),Z2040,Z2814⟩,⟨⟨(R u112 Z772 112),(R Z3906 u84 84),(R u112 Z772 112),(R u112 Z772 112)⟩,(R u96 Z1519 96),Z2317,Z3087⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3439,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z4016,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,(R u121 Z2523 121)⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),(R Z2748 u125 125)⟩,⟨⟨Z625,Z3818,Z625,Z625⟩,(R u96 Z1414 96),Z2135,Z2847⟩,⟨⟨(R u65 Z824 65),Z3932,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 (R u91 Z1565 91) 96),(R Z2352 u48 48),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1089 70),(R Z4041 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2571⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,Z1275,(R u70 Z1950 70),Z2766⟩,⟨⟨(R u70 Z668 70),Z3859,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R u43 Z2188 43),Z2891⟩,⟨⟨Z863,Z3948,Z863,Z863⟩,(R u96 Z1619 96),Z2372,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z956,Z3978,Z956,Z956⟩,(R u65 Z1673 65),(R u112 Z2462 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4085,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,Z2685⟩,⟨⟨Z556,Z3743,Z556,Z556⟩,(R Z1321 u122 122),(R u71 Z2000 71),Z2794⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1502 u32 32),(R (R Z2297 u41 41) u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3410,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1028 u5 5),Z4002,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,Z2488⟩,⟨⟨(R u65 Z403 65),Z3611,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1184 u32 32),Z4119,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1884,Z2719⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,Z1389,(R u112 Z2048 112),(R u51 Z2819 51)⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3912,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,Z1525,(R Z2326 u125 125),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1743,Z2541⟩,⟨⟨Z446,Z3656,Z446,Z446⟩,⟨(R u121 Z1249 121),Z4159,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1923 6),Z2753⟩,⟨⟨Z633,Z3828,Z633,Z633⟩,Z1430,(R (R Z2142 u41 41) u58 58),(R Z2857 u115 115)⟩,⟨⟨(R u65 Z832 65),Z3936,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1570 96),(R u112 Z2358 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),(R Z4046 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1800,Z2583⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,(R Z1291 u58 58),(R u7 Z1962 7),Z2771⟩,⟨⟨(R u70 Z676 70),Z3863,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2898⟩,⟨⟨Z878,Z3956,Z878,Z878⟩,(R u96 Z1627 96),(R u43 Z2393 43),(R Z3263 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461922 ok2461922)
