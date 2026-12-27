import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2464316 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436128358) (lf 286725) (lf 286725)) (lf 12550774955) (lf 7583965261) (lf 132507192107241)) (node (node (lf 1695919) (lf 16912449553) (lf 1695919) (lf 1695919)) (lf 103916265447603) (lf 122610245001371) (lf 3219847)) (node (node (lf 101715094462613) (lf 17047388244) (lf 101715094462613) (lf 101715094462613)) (lf 5570617411) (lf 1603340847750594628) (lf 3522869)) (node (lf 8338730055520019054755) (lf 119310502125765) (lf 16040878251) (lf 3359079))) (node (node (node (lf 303109) (lf 12080021511) (lf 303109) (lf 303109)) (lf 12684992683) (lf 102157552558725185994768402) (lf 9445818463007429755056)) (node (node (lf 82814444134824463330082835) (lf 98967321215016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 170427658059798) (lf 1024077) (lf 3178765)) (node (node (lf 120407060603027) (lf 136354743648356) (lf 120407060603027) (lf 120407060603027)) (lf 55531042086981) (lf 56631493189671) (lf 3490115)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 16175177957) (lf 3506545))) (node (node (node (lf 40134926082057) (lf 16107044871) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 12617996332616565440534) (lf 136904835801273)) (node (node (lf 83418980732527781374738436) (lf 125356405981236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846779546229620890) (lf 140202699579599) (lf 3375385)) (node (lf 10537361557) (lf 1630279) (lf 136904835916005) (lf 3342667)) (node (lf 127004935774371) (lf 893005) (lf 9298240007367613317292) (lf 3375485))) (node (node (node (lf 1417349) (lf 13422362641) (lf 1417349) (lf 1417349)) (lf 417827) (lf 119311441666201) (lf 141304358887647)) (node (node (lf 1677910035) (lf 116561655005256) (lf 1677910035) (lf 1677910035)) (lf 139100905971885) (lf 6913024067) (lf 3408169)) (node (lf 270361) (lf 118211393151171) (lf 136905372803241) (lf 3391835)) (node (lf 92919941079177) (lf 100949364644900102929465414) (lf 16040911055) (lf 11275378728)))) (node (node (node (node (lf 1335429) (lf 16644087928) (lf 1335429) (lf 1335429)) (lf 12550758563) (lf 941365585509941392) (lf 141303419363561)) (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 103915996995733) (lf 122060489179290) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 131955757547606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13624713411) (lf 128108474425541) (lf 3473719)) (node (lf 55528357404707) (lf 119310502125705) (lf 130857723248810) (lf 3506535))) (node (node (node (lf 1351813) (lf 13422362631) (lf 1351813) (lf 1351813)) (lf 15906250925) (lf 5704818709) (lf 203416228479026)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 136901614182553) (lf 12839492371139302883356) (lf 3293453)) (node (node (lf 120409073901723) (lf 136354877866086) (lf 120409073901723) (lf 120409073901723)) (lf 125907571876035) (lf 1612345298024710182) (lf 3342661)) (node (lf 125906229469349) (lf 13758980291) (lf 16980484325) (lf 3424627))) (node (node (node (lf 110512261243017) (lf 16912449543) (lf 110512261243017) (lf 110512261243017)) (lf 7583703081) (lf 122610110881991) (lf 136904768684216)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 4094074909) (lf 1144036915530088606) (lf 3490073)) (node (lf 12684861589) (lf 56630151028807) (lf 132506789404873) (lf 3375445)) (node (lf 1035923583082487942) (lf 14027432133) (lf 201218144985166) (lf 3473789))) (node (node (node (lf 1679533) (lf 14362001425) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 136903762026649) (lf 17114710238)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 1135011022429913244) (lf 15369789635) (lf 3522857)) (node (lf 3422855203) (lf 7896134315035445444742) (lf 9150666052579048063144) (lf 3375457)) (node (lf 101716168319113) (lf 16040730831) (lf 140203773452495) (lf 1523845)))) (node (node (node (node (lf 1597575) (lf 2080901) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 6107603027) (lf 141303419347121)) (node (node (lf 1319057) (lf 117657945423896) (lf 1319057) (lf 1319057)) (lf 103915996881045) (lf 745501) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 125358956118106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 15235375299) (lf 128108474179749) (lf 3350935)) (node (lf 55528894308389) (lf 128107668906181) (lf 1941613) (lf 3285391))) (node (node (node (lf 188423) (lf 14362001415) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 118761551593620) (lf 3080313)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 136351858360472) (lf 6376054863) (lf 3244303)) (node (node (lf 981886983952621714) (lf 138554572243056) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747322053) (lf 131407277777063) (lf 3342663)) (node (lf 8412526037914533249156) (lf 14698537163) (lf 16980484269) (lf 3408249))) (node (node (node (lf 237585) (lf 10200743953) (lf 237585) (lf 237585)) (lf 132503030849705) (lf 122060287959190) (lf 8389500989)) (node (node (lf 117108525703317) (lf 14362820694) (lf 117108525703317) (lf 117108525703317)) (lf 68723570810925) (lf 778273) (lf 3391779)) (node (lf 14966595743) (lf 56630687948871) (lf 128108608430249) (lf 3490133)) (node (lf 22542605918217) (lf 5436465223) (lf 16175194319) (lf 1089543))) (node (node (node (lf 1302673) (lf 15301640209) (lf 1302673) (lf 1302673)) (lf 1482805) (lf 1117012018962530456) (lf 141304224751857)) (node (node (lf 711652314142883974) (lf 17047289928) (lf 711652314142883974) (lf 711652314142883974)) (lf 499745) (lf 15504007331) (lf 3391789)) (node (lf 11208532131) (lf 1646665) (lf 9150666052578913616040) (lf 3490145)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 62129856946257) (lf 14228168788)))) (node (node (node (node (lf 873787397950718084) (lf 10200743943) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 5839151171) (lf 9445818464107210014896)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 8389353501) (lf 3211529)) (node (node (lf 87421711769747) (lf 138553095848026) (lf 87421711769747) (lf 87421711769747)) (lf 55531042021443) (lf 1044961022799544484) (lf 3473729)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 118761551593620) (lf 3080313)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 102816351084699) (lf 140202699612375) (lf 3490067)) (node (node (lf 4093878293) (lf 17047715964) (lf 4093878293) (lf 4093878293)) (lf 7822338331541218279556) (lf 1044962122311188646) (lf 3457353)) (node (lf 56627600613411) (lf 5436448837) (lf 139104396091597) (lf 3506553))) (node (node (node (lf 1286289) (lf 12080021521) (lf 1286289) (lf 1286289)) (lf 1466419) (lf 119311441764553) (lf 140754468831420)) (node (node (lf 7822122132367603810436) (lf 16107651184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916399665309) (lf 1859683) (lf 3227941)) (node (lf 999887088878043286) (lf 127007083520195) (lf 136904835899593) (lf 3424599)) (node (lf 1333088032240467976) (lf 7449731147) (lf 132507192058031) (lf 1187973))) (node (node (node (lf 1433735) (lf 16107044881) (lf 1433735) (lf 1433735)) (lf 1387141674136125476) (lf 6376087635) (lf 141304157634800)) (node (node (lf 1261025489527685140) (lf 126458065109076) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1597507) (lf 59930162520133) (lf 3391797)) (node (lf 11476983971) (lf 12101424440460528091144) (lf 15906660555) (lf 3424613)) (node (lf 19998801963) (lf 1712209) (lf 1657386792662171728) (lf 14630821978))))) (node (node (node (node (node (lf 286739) (lf 16107044869) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 7583965257) (lf 141303419363565)) (node (node (lf 927837191354318982) (lf 16912621692) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716973740197) (lf 14899962058) (lf 3227907)) (node (node (lf 119309428007063) (lf 119861129461846) (lf 119309428007063) (lf 119309428007063)) (lf 6644392003) (lf 1603340847750594596) (lf 3359031)) (node (lf 1351717) (lf 128106595147973) (lf 16040681643) (lf 3408231))) (node (node (node (lf 565253) (lf 12080701492) (lf 565253) (lf 565253)) (lf 15906218155) (lf 1744981) (lf 811091)) (node (node (lf 10134659219) (lf 12483625000) (lf 10134659219) (lf 10134659219)) (lf 101716973658265) (lf 1024029) (lf 3195149)) (node (node (lf 120409073885339) (lf 138553766936676) (lf 120409073885339) (lf 120409073885339)) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3178821)) (node (lf 125906229436579) (lf 1663051) (lf 16980517101) (lf 3539313))) (node (node (node (lf 79790579942186610048679940) (lf 16107233392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703017) (lf 1540282755446358038) (lf 140754200363224)) (node (node (lf 83418980840616371454885892) (lf 126455917625396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 102816283967642) (lf 140202699579551) (lf 3408153)) (node (lf 12684861595) (lf 47833655337027) (lf 128108608659657) (lf 3440975)) (node (lf 127005338443943) (lf 14027432139) (lf 1957999) (lf 3391869))) (node (node (node (lf 1679493) (lf 13422960712) (lf 1679493) (lf 1679493)) (lf 417811) (lf 136903762043033) (lf 140754603065566)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 139100905971869) (lf 6913024035) (lf 3424553)) (node (lf 88521290514576) (lf 127007486173379) (lf 132506789159081) (lf 3342685)) (node (lf 128104447402149) (lf 14027448523) (lf 16040911023) (lf 12080021509)))) (node (node (node (node (lf 1597573) (lf 16912449541) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 1080978823360118928) (lf 132507192074417)) (node (node (lf 401425) (lf 12483493912) (lf 401425) (lf 401425)) (lf 99517816152213) (lf 745557) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 15235326147) (lf 130307497681093) (lf 3506487)) (node (lf 55528894275619) (lf 119311039013061) (lf 130857723052202) (lf 3539303))) (node (node (node (lf 1613957) (lf 13422878792) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 12013723795) (lf 119858042454056) (lf 12013723795) (lf 12013723795)) (lf 101716906541208) (lf 1826911) (lf 3326221)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 117111747289283) (lf 1612349146650951718) (lf 3162439)) (node (lf 125906229502117) (lf 14698520779) (lf 15906676941) (lf 3539315))) (node (node (node (lf 6198790635083801870468) (lf 16912539772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11216124826914660876304) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 117108525670547) (lf 17047126068) (lf 117108525670547) (lf 117108525670547)) (lf 8389107765) (lf 1144036915530023070) (lf 3522841)) (node (lf 846764701413228692) (lf 56630687899719) (lf 132506789404841) (lf 3391829)) (node (lf 1035923583015338118) (lf 15906513101) (lf 201218077802574) (lf 3539325))) (node (node (node (lf 918828892453732484) (lf 14362484822) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550824099) (lf 136903761928345) (lf 141304359002361)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 1135011022429847708) (lf 15369789603) (lf 3162411)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3408225)) (node (lf 6789194545579406164104) (lf 13893198023) (lf 140203773452463) (lf 13422362629)))) (node (node (node (node (lf 1335443) (lf 1187847) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 5704933443) (lf 141303419314385)) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (lf 846777897163571364) (lf 8389353557) (lf 3547567)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 1017924579749298371) (lf 130307497435301) (lf 3375425)) (node (lf 55528894341157) (lf 119310502109321) (lf 68727060930661) (lf 3309935))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (lf 11879702699) (lf 14497259668) (lf 3080313)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 103916399648939) (lf 52232909938767) (lf 3260687)) (node (node (lf 1286173) (lf 17047617648) (lf 1286173) (lf 1286173)) (lf 125907840344261) (lf 127008828350631) (lf 3375433)) (node (lf 8412526040113556504708) (lf 14698504387) (lf 139104396091621) (lf 3424633))) (node (node (node (lf 368657) (lf 10201735192) (lf 368657) (lf 368657)) (lf 132503030833321) (lf 118761685827734) (lf 208915598770236)) (node (node (lf 117110136316053) (lf 14631256154) (lf 117110136316053) (lf 117110136316053)) (lf 68723570810909) (lf 6376005665) (lf 3522851)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 136905372803301) (lf 3539285)) (node (lf 26940786663433) (lf 6376005711) (lf 16175194287) (lf 1106053))) (node (node (node (lf 1433745) (lf 15302008932) (lf 1433745) (lf 1433745)) (lf 33538661834789) (lf 1117012018962432152) (lf 141304291885304)) (node (node (lf 963857191877664902) (lf 117661971955796) (lf 963857191877664902) (lf 963857191877664902)) (lf 401441) (lf 1859779) (lf 3211569)) (node (lf 11476967587) (lf 40136939708425) (lf 16040960227) (lf 3514795)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 62129856946225) (lf 14362001413)))) (node (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (lf 90673421238059478307651620) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (lf 417815) (lf 696397) (lf 3227913)) (node (node (lf 102815008792731) (lf 17047437402) (lf 102815008792731) (lf 102815008792731)) (lf 46734412161093) (lf 1062975421309026468) (lf 3522881)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 1761367) (lf 141303956185305)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 103366643826858) (lf 122610245099679) (lf 3178773)) (node (lf 237589) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3490121)) (node (lf 6912548903) (lf 663629) (lf 139104396091565) (lf 3539321))) (node (node (node (lf 1417361) (lf 12080783412) (lf 1417361) (lf 1417361)) (lf 434227) (lf 136903762043093) (lf 17181941948)) (node (node (lf 7822230220957683957892) (lf 16644522104) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021045) (lf 6913040483) (lf 3309861)) (node (lf 1318945) (lf 118211393167559) (lf 136904835899561) (lf 3473751)) (node (lf 1333091880732508168) (lf 6375989319) (lf 140203907735759) (lf 10200743941))) (node (node (node (lf 1695879) (lf 16107315312) (lf 1695879) (lf 1695879)) (lf 1387141674136125460) (lf 6107586635) (lf 3162371)) (node (node (lf 1261021641035644936) (lf 131955623329876) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4765294659) (lf 59930162520101) (lf 3424565)) (node (lf 12013854883) (lf 1477220814650114056) (lf 15906660523) (lf 3457381)) (node (lf 11745468587) (lf 5436465225) (lf 1657386792662171696) (lf 15301640197))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107217008) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452195) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 1187857) (lf 2080785) (lf 1187857) (lf 1187857)) (lf 101716973740181) (lf 14899962010) (lf 3260675)) (node (node (lf 119309428007061) (lf 125358687682646) (lf 119309428007061) (lf 119309428007061)) (lf 97322144410151951708749891) (lf 1603336999258325028) (lf 3408183)) (node (lf 29139809902627) (lf 110514274869385) (lf 15235375275) (lf 3424615))) (node (node (node (lf 1122437) (lf 1523719) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 5704933445) (lf 811059)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 136901614280873) (lf 8389304397) (lf 3244301)) (node (node (lf 102815008776339) (lf 17047519332) (lf 102815008776339) (lf 102815008776339)) (lf 97926681079912863791333380) (lf 1612349146651181126) (lf 3195205)) (node (lf 99517413531813) (lf 1486237360290627659) (lf 16175177933) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 16643981319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695672361) (lf 1540278906820018198) (lf 140754200363192)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 1144036915530088654) (lf 3424537)) (node (lf 10805813397) (lf 56629748359235) (lf 128108608659625) (lf 3211601)) (node (lf 127005338427555) (lf 13758980293) (lf 62129856897103) (lf 3416479))) (node (node (node (lf 1417373) (lf 14227767313) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 136903762026697) (lf 17181958382)) (node (node (lf 5838675991) (lf 119860189937736) (lf 5838675991) (lf 5838675991)) (lf 851282596235411612) (lf 15504023779) (lf 3457321)) (node (lf 88521290481808) (lf 127008023044291) (lf 136904835670185) (lf 3277151)) (node (lf 101716168335497) (lf 14027448519) (lf 17114718415) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 16912523388) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1080978823360086160) (lf 141303419347177)) (node (node (lf 663569) (lf 109961363914776) (lf 663569) (lf 663569)) (lf 103916265447589) (lf 745549) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 138552827412566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 13624729795) (lf 130307766132933) (lf 3522871)) (node (lf 29140078370853) (lf 128107132035269) (lf 129757540335786) (lf 3342701))) (node (node (node (lf 1105927) (lf 14227767303) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 119311307415701) (lf 1851570)) (node (node (lf 12013756563) (lf 125355600674856) (lf 12013756563) (lf 12013756563)) (lf 136351858458792) (lf 6376087639) (lf 3162383)) (node (node (lf 837756402579759250) (lf 17047535718) (lf 837756402579759250) (lf 837756402579759250)) (lf 125907840311491) (lf 131407277777123) (lf 3211591)) (node (lf 6641602578041397330052) (lf 120410416439491) (lf 15906676909) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 2080775) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318524526761) (lf 122609976533143) (lf 1153058409375531192)) (node (node (lf 117110136283283) (lf 13423296584) (lf 117110136283283) (lf 117110136283283)) (lf 8389107757) (lf 1144036915261587614) (lf 3162395)) (node (lf 10805829787) (lf 56630151012419) (lf 136904835915977) (lf 3424597)) (node (lf 1384489) (lf 15906480325) (lf 16175194343) (lf 3383707))) (node (node (node (lf 647185) (lf 14630469649) (lf 647185) (lf 647185)) (lf 12550824083) (lf 1117012018962530504) (lf 141304359002353)) (node (node (lf 118208171548823) (lf 136352864600136) (lf 118208171548823) (lf 118208171548823)) (lf 1135011022027194524) (lf 1892579) (lf 3195179)) (node (lf 3422871587) (lf 8486466157489772093574) (lf 9150634525732254580904) (lf 3440993)) (node (lf 8560118009301034123428) (lf 14966972619) (lf 9372026984762097385646) (lf 13422862408)))) (node (node (node (node (lf 1597587) (lf 1105937) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 5704933395) (lf 141303419314353)) (node (node (lf 1712273) (lf 125354526933016) (lf 1712273) (lf 1712273)) (lf 846777897163571348) (lf 6107602973) (lf 3383707)) (node (node (lf 155033018785810) (lf 131956025983066) (lf 155033018785810) (lf 155033018785810)) (lf 1613893) (lf 1062977070778040516) (lf 3408193)) (node (lf 88253503491431971867082756) (lf 128106595131529) (lf 62129722662989) (lf 3342703))) (node (node (node (lf 581639) (lf 14630469639) (lf 581639) (lf 581639)) (lf 11879702695) (lf 118761551593620) (lf 3080313)) (node (node (lf 29139004465171) (lf 17047027752) (lf 29139004465171) (lf 29139004465171)) (lf 103916399648923) (lf 1576312102422495310) (lf 3326223)) (node (node (lf 1946378261) (lf 138555109113976) (lf 1946378261) (lf 1946378261)) (lf 125908377215173) (lf 1071984270166999238) (lf 3408201)) (node (lf 1368103) (lf 981897982156300482) (lf 132507057823949) (lf 3449251))) (node (node (node (lf 630801) (lf 11274616849) (lf 630801) (lf 630801)) (lf 797232803100295312) (lf 999917878962077846) (lf 141304224653501)) (node (node (lf 117110136348821) (lf 15302344804) (lf 117110136348821) (lf 117110136348821)) (lf 11658900734476825231388) (lf 663585) (lf 3178789)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 132506789388489) (lf 3359063)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 140203907735783) (lf 1187845))) (node (node (node (lf 1695889) (lf 15435874321) (lf 1695889) (lf 1695889)) (lf 29140480991253) (lf 1117012018828214424) (lf 141304291885296)) (node (node (lf 963857191810515078) (lf 119860995244116) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094042145) (lf 1859747) (lf 3309873)) (node (lf 12013838499) (lf 44535120437257) (lf 16040960203) (lf 3375461)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 62129856716849) (lf 14362386518)))) (node (node (node (node (lf 73733) (lf 11274616839) (lf 73733) (lf 73733)) (lf 11879686315) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 3422871575) (lf 1024085) (lf 3260681)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 55530505183301) (lf 1062977070777794724) (lf 3547567)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 47834326425623) (lf 141303956185273)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 103366643826842) (lf 140202699612367) (lf 3227925)) (node (lf 499741) (lf 8412670170696942895236) (lf 1071983720075411622) (lf 3539273)) (node (lf 6912532515) (lf 630853) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 1679505) (lf 1523729) (lf 1679505) (lf 1679505)) (lf 3557187619) (lf 119311441764505) (lf 16980476092)) (node (node (lf 7822230220957885309060) (lf 16912957564) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100906021037) (lf 6778806339) (lf 3326245)) (node (lf 2214830105) (lf 127007486189767) (lf 128108474212521) (lf 3490135)) (node (lf 1333091880732491784) (lf 7449731143) (lf 140203907735727) (lf 10201636888))) (node (node (node (lf 1433759) (lf 16643981329) (lf 1433759) (lf 1433759)) (lf 1387137825643986964) (lf 6107586587) (lf 3187075)) (node (node (lf 1261025489527685128) (lf 136353669906516) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 5570601027) (lf 55531981545509) (lf 3473717)) (node (lf 15235080355) (lf 1477224663142154248) (lf 15906463915) (lf 3506533)) (node (lf 102815948431523) (lf 7583965263) (lf 1657386792661942320) (lf 15301910628))))) (node (node (node (node (node (lf 1204357) (lf 16643981317) (lf 1204357) (lf 1204357)) (lf 12550791339) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 139273) (lf 2080913) (lf 139273) (lf 139273)) (lf 103915996995749) (lf 14698496154) (lf 3326211)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 13356277955) (lf 1603340847750348836) (lf 3424567)) (node (lf 55528088969251) (lf 128107668906183) (lf 130857723248842) (lf 3457383))) (node (node (node (lf 1220741) (lf 1523847) (lf 1220741) (lf 1220741)) (lf 12685025453) (lf 46734814781461) (lf 679987)) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 8389304349) (lf 3260685)) (node (node (lf 120407194820755) (lf 131956831289446) (lf 120407194820755) (lf 120407194820755)) (lf 117111478853827) (lf 1612349146651181094) (lf 3227973)) (node (lf 125905692598437) (lf 13893214411) (lf 16175177901) (lf 3391859))) (node (node (node (lf 79791760605864921497911300) (lf 16644104312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703085) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 117108257235091) (lf 136351522422836) (lf 117108257235091) (lf 117108257235091)) (lf 4094074925) (lf 1004422578034032798) (lf 3473689)) (node (lf 12684894365) (lf 47834058006599) (lf 136905372803303) (lf 3195219)) (node (lf 783718705347707014) (lf 15906480331) (lf 201218144985190) (lf 3441021))) (node (node (node (lf 1679517) (lf 14228267092) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 119311307448473) (lf 17181958366)) (node (node (lf 5838659603) (lf 125357748158536) (lf 5838659603) (lf 5838659603)) (lf 1135011022429913260) (lf 1876195) (lf 3506473)) (node (lf 2617548835) (lf 127008023109831) (lf 9150666052579048063176) (lf 3318163)) (node (lf 128105521160359) (lf 14966989007) (lf 17114718383) (lf 1523717)))) (node (node (node (node (lf 1335431) (lf 2080773) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 5839167571) (lf 141303419347153)) (node (node (lf 1187977) (lf 116558433779736) (lf 1187977) (lf 1187977)) (lf 103916265447573) (lf 1024091) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 17047404630) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 15235342531) (lf 130307766132901) (lf 3277117)) (node (lf 55528357437477) (lf 114912455598217) (lf 130857051963562) (lf 3244399))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 15906349229) (lf 14497259716) (lf 2039929)) (node (node (lf 801725406134829203) (lf 131952670539816) (lf 801725406134829203) (lf 801725406134829203)) (lf 136351858458776) (lf 6376087631) (lf 3211535)) (node (node (lf 981871590655615122) (lf 136355548954736) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377182403) (lf 131407277777095) (lf 3227975)) (node (lf 8412490009117514285188) (lf 13893198019) (lf 16980484301) (lf 3375481))) (node (node (node (lf 7379454313395251101828) (lf 2080903) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849709) (lf 122060287959238) (lf 2072701)) (node (node (lf 99516339658901) (lf 14228602964) (lf 99516339658901) (lf 99516339658901)) (lf 8389107741) (lf 778321) (lf 3277083)) (node (lf 10805829783) (lf 56630687883331) (lf 136904835915945) (lf 3473749)) (node (lf 26940786663461) (lf 1062963875027697860) (lf 17114734831) (lf 1105925))) (node (node (node (lf 148439304372230) (lf 14630920282) (lf 148439304372230) (lf 148439304372230)) (lf 837768498751226002) (lf 977398781112287384) (lf 141304358969585)) (node (node (lf 118208171532435) (lf 138551887888456) (lf 118208171532435) (lf 118208171532435)) (lf 499761) (lf 15504007363) (lf 3309867)) (node (lf 87650737709102135901454371) (lf 8486466157489704943750) (lf 9150666052579047833768) (lf 3473761)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 1974385) (lf 14227767301)))) (node (node (node (node (lf 1597603) (lf 1187975) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 8389353549) (lf 3178761)) (node (node (lf 155037179543579) (lf 136354072559706) (lf 155037179543579) (lf 155037179543579)) (lf 55530236715075) (lf 1062977070778040484) (lf 3440961)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 62129722662957) (lf 3375473))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 14295793812) (lf 3080313)) (node (node (lf 46732801122323) (lf 12483723316) (lf 46732801122323) (lf 46732801122323)) (lf 103916399583387) (lf 122610245099727) (lf 3424531)) (node (node (lf 270365) (lf 17047683192) (lf 270365) (lf 270365)) (lf 125908377247941) (lf 1071984270166999206) (lf 3424585)) (node (lf 2751782947) (lf 1679437) (lf 132507057823917) (lf 3473785))) (node (node (node (lf 9887797121271134814212) (lf 11275477032) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961229026328720) (lf 122060220711062) (lf 17181941996)) (node (node (lf 6641530511650192507012) (lf 15436562534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916399665325) (lf 193520355377184) (lf 3195173)) (node (lf 14966579351) (lf 118210990497987) (lf 132506789388457) (lf 3408215)) (node (lf 1333091880732508196) (lf 5302214727) (lf 132507192058063) (lf 1089553))) (node (node (node (lf 1302663) (lf 15436226662) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 1794139) (lf 141304291852528)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 175925887369248) (lf 1876069) (lf 3375413)) (node (lf 15235063971) (lf 1477224663142154308) (lf 16040960171) (lf 3391845)) (node (lf 1400875) (lf 8781650092566125297862) (lf 62129722499121) (lf 14630469637)))) (node (node (node (node (lf 172037) (lf 11275395112) (lf 172037) (lf 172037)) (lf 11611234469) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 5570224147) (lf 17046896664) (lf 5570224147) (lf 5570224147)) (lf 319511) (lf 696349) (lf 3326217)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (lf 55531042054213) (lf 1892455) (lf 3359043)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 13429788191944442740780) (lf 3482023))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (lf 1071953480082866342) (lf 1540282755446358086) (lf 141303956054201)) (node (node (lf 83417800140907063963435012) (lf 119858847760436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366643761306) (lf 140202699612319) (lf 3277077)) (node (lf 10805813403) (lf 8412670172895966150788) (lf 132506789404901) (lf 3162443)) (node (lf 96218610196643) (lf 7315497029) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 1286277) (lf 1523857) (lf 1286277) (lf 1286277)) (lf 3557187603) (lf 136903762043081) (lf 140754468831420)) (node (node (lf 1237015) (lf 2080954) (lf 1237015) (lf 1237015)) (lf 139100906021021) (lf 6778806307) (lf 3375401)) (node (lf 270365) (lf 127008023060679) (lf 136905372803273) (lf 3539287)) (node (lf 101716168335525) (lf 7449862223) (lf 17114718439) (lf 11274616837))) (node (node (node (lf 1695903) (lf 16644186232) (lf 1695903) (lf 1695903)) (lf 1387141674136010772) (lf 12765570287405265141786) (lf 3195139)) (node (node (lf 1261025489527668744) (lf 138552693194836) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 6644342851) (lf 59930162274341) (lf 3506485)) (node (lf 12013887651) (lf 1477224663142137864) (lf 16040878283) (lf 3539301)) (node (lf 11611234467) (lf 5436448841) (lf 1657386792527724592) (lf 15435874309))))))
set_option maxRecDepth 524288 in
private def p2464316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149a53bc5510a691a86350805694eb07bc42b4961863e140233ec67d12c129ce1a5843e94e302ec13d473f8f7a1cfa174c309078a0cfa173c2e900ca0b9a537c0ab01e129b61e583c90a2929ae2ec8a69838a14da2ebc3670bad299e00b83650a6a14e42ec81c694c7139428c4a55808203fa520c90f08b6240251cc35d0a691be652a86f893d7117422949df837627aa4d0c1bf03e1200e4ef842a8fd71ecc31847398f3e1ce22ebc5d70a691f7e2c885148ea306d429e474b804600744d04691866a10d2346c2a70c8d1a2e153864483ab201c0ea868f0fb61fac3f188030fe61d2c010801f05521f7c12d827d0df21bfc34586910dc21d44346864308d228e2508c5cf1309200e34787db08c6191c34787db08c61fac3f18021003e0aa43ef825b04fa1be434586e10c861a36010801d14210756403868f0fb6075423487ef093a202c335880e83ab29043f587e30042007c12d827d0df21bec345868d0dc21f1c407866b0cde075440588030c921f7c4a8855b0ff529563e286e094831fac3f1868f0fb6008400f82a90fbe096c13e86f90d161b8440781d580420074337880304920a7c0ea4a19939a09fa4fbc7b50eb127863e687548fd7298c34787db054e27dc3a5c6450c8e11a423587ef0fd628243a5868b13c127de5318a550c76203c33788030d1e1f6c15380df0faa1f3c010801d003629043ef824903ba1b84345874b14121fbc069810d009e153450c89f69483156c2a78a170ff61ffc3f58a410eee278252ac68f0fb60a9c407866b101619242348a54942328440ec4a638fe61a3c3ed82a708c6191c407866b14c629544054a6584920772524c9990ee927de2ac854d149227da531c46314c3034c2194a498ffe29243fd4a5f8ac219d252ec34b0a49296e273862c94b3033409580ae8d93008400f86b584b62762347c68f100e007c00e86350f721a443648a4c8d1301bc34486b48d1f03943474a538806135a512c62b0b111b963ff8a410ff51a3e3f98a530d1e116c37287ee9437189c21549e18e6a1b840118021003a286c0ec8a24933b13541bf46e5901e122c4f087f68d1f037c3f98a53003e0074372868f0d8e2932372c64308a60d04011801d0dca1ce41bd87eb133a27da52bc30706d5294e3f980df101e19ac4058a531326295624e87ee94a712e424787f68a6714cc3164a5184b609f2527c4ab09ad29360b080fe94970b6c32e4a49946e2902523c12b058529162da806a8dd31a4c3744a438b42186a371c7b50dc529060118021137528fe19a85148b7716e42dd4a3d89b6149251dc4db0a5128e650487ee946f1ddc3704a35898217a43314a3386be14d2518c021003e007407f827f144e1b0a517c5470c8528b6513871494571b24514c6910f7218d2512c7df06fe158451249f7804200742b289f6944f1f1437c4a1b8046007450d837f144b100c401499d88be26723bbc7c50eed16ee2dd806a9447256436f4a218ee61b2250ec331085d2676321899d14391ece34687b28d9b1ef43664a1f8f661ed438b4a1b8a8e158450d87fe943b1ffc2b28a1b83761f7a50cc1bb0ffd285e2b289ce942b0b1432d4a1384ca0af2508c021003a06ec0ee87ff0492151c4014a0f8b262652506c3b3090d282e16d82bc9413008c00f8a04940f1edc4b98526940b103c2154a038d1e1b92500c6290dee1f343d249ff896e27f61d8848893f70cac21749f98b7e01aa4fbc1d90fbd27d63e287c293e7116c32449f188b6191a4f7c5410c9127a6381869513d127b625c848493d726a40ec49e98dbe07624f3c4bb08ad27964db870293c725dc13c47018d261c024f0c4b90ccd277e3a589dd8d16276e3d8863493b318dc3d887c50df209f24ebc6910ea127561a084528ef710ac3bd879f0e9d274e3a887730dfd27463e2874a939f0a9432449cd92d21bf24e5c40306fd272629289c793321eba4e2c505138725e431b49c18f661ed43cd49bf8972115a4dec3490a4926ee26d850493731ce43cf87b6936f1a543d78636936b008400f827c93670d7c4cf49a993521b924d8c341133d26be19a83a0935b1cec37349ab8a82190a39dc6910e7526a634787b70c6d269e2328642934b0d4421f83df0a49268e1af85388e5f1eb439749a186960dea259c41709660d4421f499f88b2114a4bbc63712ee1be24cec35f08be114a4cdc25b037609f429486f713331f343c04997863e14124cac4db0a05264e22d84509323146428b83cd0b6e01aa4c7c5190a2e0f3419c498d8bd60fcc041498b8412163a4c4c1c10a9e14e24c3c5cd0b1d26163378662930713c400c4981878e121a4bfc52703ae1e043e686de92fb0f1c32b497b856a12124bcc77712ef1f143d8497581ce25224b9c79f0f0d25c613c81830a3525be261866892db02c413e496b825612124b4c68f0ef5259e276862c92cb146c28a855b0359256e002819312b5258e16f89548d5f16242c7822f078e01aa351c6af0d03015c34086a292c319ec002495f89e60ecc2c6495d800a256e02b867b0f7a1a824acc7cd0e05255e3c0852492ab16c42d7806a92a70ec425e848292a3164c4a7c2cb0ca525361af844e92970eb41894949837a251e002806f0cfe1efc35749458d5e01ba4a1c68d0f8d250631486330f4a1f343d7493f86160c242c3493d81a610d249dc027014a0504096807100d5) (ReplayFast.packedGroup 6 0xdaa19ec02b0679013e01b804e88130254204440b812a102a06bc02701ad036601380d881b7009c06d4255812609520b2c09102c9012e01b804a809b00dc02640f1807203c2079c03901e5072601d81c8838f00ec0e340f5807203d219cc02b0671037601380dc84af024c12b41638122058a0e5c03b03950cfe015833e867700ac19d41b3805206ca0d7c029035d06c601481b0835b00a40d64bbd804e2ef2174c02b05d119ee26d84e109c600140cb867b0f7a1b525fac62504c206542814bf3843a095a5f8c06905d92fbe1d8848297db168c32c4beb8762161a1f4c61907d218825f4c3b109da17842c343f787620fda5f3c3070a711f0e3e1863497cb07841cd4be3836a0d0429c4be18afa121a37dc7b50df52f7e2d58587078a14523e1c7c30f612f760aa82bc97b716942d3806a97b3080415d46ad8d5a01ba5ebc34b17352f56276853c97a704ec13d4bd1958e189c1504767953a17fa354c0570ece1aa25e7c417087d2f363f5879a97970c541bb47818f021f343cb8aaa9793096c07282a115aa111a39bc7b50e6e0df25e3c1b501be0a825e2c4db11ed2f0e34c867f8cfe0012512ca2505751c9e3d687269783081c15d4bbf858a0aea392c7bf0e49192e2b2846b0c952ef6052814101b52eee0b981b2977305ec0bc82ba8f871f143e18652976f12ac5dac5df0cd12ece2e18668976306f42718526975f082415d4bad86ae114a5d5c26505752cee1368b3a975312e43344ba7825205625cdcb9b0a492e962ad8644974717e4585cb0b0f012e862b28ae6973f1594324479f875e0c4a3c3c79f0b861e1c2954b9d882e23d25cdc62308892e662fd865313ea1e625cbc2c30576050c3574b9580de1ab434b4b938b2217fa522c5910b1116de2db8a448e571ef43954b918a06141c26e8322971f196c2428483045e050c4be806a971b0d2c3188ac9088d0f961b483e507e6186a5c5c4b109ae0f4421f4b8980ce01a417249c78c66271c2944b87852e0a4c0a480d8931f263c5c2c02b0a312ace2d18ab2970709643164b818ac22ae25bfc2e30cb51e9e3d3862896fb16cc32b4b7b8cde2de62e7866496ef17743324b7584a2177430f4b73804e00ac21a4b7188b610ca5b5c19116d62bca5b7c84701052db60a184868d5b1ef43564b6b939a09e25b4c91708ca2392524c525149214025b3c027029216ea569c62915a610fa5b2c027005610da5b1c6790cc52d86337864296bf157c5714b5d849217fa5adc4db162d2d662d086208ef31ed418a87790a012a563ec88171529290e04a80930b9a290a4d7c465135d1d363da874c96af0ae43164b558f6a1de2362c7b50d89266e0c8899a96a716142444b518f6a1cda5a7c45912991c3638e870c9393136c4e44b4d850618b25a5c58505852d262768876968f01c402c8b45815a04b24dcc9b906ed2d0e00a836501e2115a5a0c4db0b26258259fc5c30bf12cf63ec8817152a18b259dc0a905792ce633685d50cc52cde21f8525166b25cc3ad4ae3812a023c40b8075073e0e84193836e936f26dc3c047858f0a1ed43cd8ac08f0b1e145714b33812a024c2c885cd0c352cc61328a5a935f156404a808f135d1e763cf879c965f0d2c596c40306ed2cae132862c965309a43164b278aaa28fa592c4e50352151428c4b23869628f2590c5450a291ac6358806e963f0d2c2224b1d8a7e14523acc76d0f6a1d6456347558f9a1d5458dc417095a2b1a3b8c7730ee12c662e78668962f164c2804b078122023c1538469160d2c564f087689627158c42b4b118b22173c30e49dd93ba1f0a587c4db15352c363e5870104f12c2e3e68796961317b42c34b0781a60442582c96710ed2c0e2a78856931713d44c54b0184b609e255fc341157d2bfe0588af495fb17ec57dc5c30cc92be60668298958719b45614af7855a034c1584af5862a10d2579c19113292bc62c082c295df118c3464aed8a8e187a575c5910a012ba604a808f06be153422f839e95cf117c3244ae5817609f2571c5590aca21cc42b8ae189b62b7e0dd85268e0f1ed43834add8f6a1e1256dc19104f227344cb4ad989da161a56bc05b0fb205d40d64ad58eba1dcc3854ad38eae1f143d34ad1812a023c03a881700ba1f641b7833f0735260e40b87d909de260a567c6950c692b362a0855310ee21ec0dd8acb8492076a564c9e10f5d1a5634a87ae958f03942214ac584b609ea514ca290eb91a5607286950eaa110a188c31107692b0e04a80930b9e168c30e4ac1849217ea55fc5c30a492af625585c30cc52aee162865c95730a943224ab79386140a55ac16114a52ace33686588e3719b432b46938d261c6a558c2c501620a3c13f885a955f058407c4aad863e272a4a1c9430ef12aae20185f89553100c2ff4aa7869614a2552c31d0a012a8e20c867c954302440478071102e034c14b810904d203d254fc315086d2a762c8865c953706ec2944a998856127c54bc413082a257254ac26704d20062549c5470ce21912381c7030f9a1b02548c66b0cad2a3e22f845b10c60c7c4334a8d82ba02e407c467f8f7e19fa545c16105ed2a260af86a38d4601ba543c0e508892a1610a820f05ed2a0e07282a092af0d2c20185f90f2e1f344ab4a81854a07d253fc40f10d5281605d8a0494fb058426b4a7b90261f5404280e1129129e60f785c3036a)) (q (ReplayFast.packedGroup 6 0x1bf439c80bb00820c7c4ce8a549987139c28b4cc182f2082a65fc6e103ad32b62358cac997b103c4874cbb88c20d7c2294cb9810e022c0ee4cb785fe1bc265acc93128932ce18a851a99630c7c2834caf88be313a656c5590c8532ae2d487fc995311ac6274ca789ea07fc2c44ca5881e110a651c0bd04f53286008800d007531de28c851502e231da64dc4e50b42326a64fc4e70b5a146a64ec04106fd326e29f8516993316a44924b8f8b2a10042fc4b6d8322141a4bec6570b52196c32b822f16ca2e3c5b6814900d625f424380a518192db61178b65086610dc23283cd067601ac1848b6c992f138c4a34c958b9a14d2649c49f09361a02213c27d0c46109c2824a97830a063454b4c91880631c2647c413082a19f2646c2c50cb216445544c8b883e1a0a644c45b0c85321e43a883d0d4532160c88afe9907058407e4aff8eee289c2828aff04f9320620e86f098ff06e44a34c7d8d5a1c8a63dc45d085d31e628c851518ef08b40d64c75831a09e2639c249151531c612485fc98df23fc636c48b123131ae18a818314c531a600b8171131d319e2d4865698cb154c28b46bb8d760302631c3f306d1318627285410a69317e1248aa898bb18d448b4c5b81a210e262cc4e50a29315e06086850d7d31562a3864498a71af43524c5188060df2627c54d0c853136046808909ad312e12d86f098932414256891090df21bc008800d001e1c82002c325000a1ca2623c4db0bbe244a1ebc4db09be00d41eb8355000a1cc2622c5910cad310e26d86f0988322fc25688bc987f233c24588d2987b240461dc48b123530e645d848b117d30de20b8442986b243c256891a986707ec2c54c31891e245a617c4c1098600421f3c3e707e20e7a616c209172d30ae2008c2987fa1a8a1c5c38b0722186a613c0e5088d04be0aa812e984b123c48d4c2380ea01c42654c218b6e01ac19b851a983f08ec11e8180983b071429e4c1b84122f6c2c44c1997b6161a60bc58f0446082a60ac5490a69304e01e803908a503ce0ab80f298230f9c2064c0f87e20dba606c15502592e160148b849817100c020837c961f249445a8b0f1259302626283f5099601f40ab85ed0a5e114a603c3f50bda301603e84cc980713d4264c2670c591316264807f0989300603d807709992ffe304860d0b0d2ff6279862c97f72b541504bf982ae03d25fbc4ef0a69013e047804e9013202443f806a9277139c19783b3086e161c11184870b5624ea5fac48f12212fce07288929777123c4814a67802e05fc1da858e909f13cc27a8018909708742c44847891e1c82421c309065620ea419c01304d220ca41fc03d007614f221ec43d054120ee2c382230b8120de28d87f982e61fe2419c0cd105f0a5c14a822b035d20ae1d983ab104f0cec217482388ca207e2a686489037064413c481789ce0cbc40ac3b30625203623288018ab21922111c5870446163a3fcc21f03591f6624788d28fa706ec0ed8ac700891f3e0c789948f9b096c5fa47c589de299a00cc80500311ed63fa87b48f5b1fc43d647ab901a1eaa3d4c8090f511e9e40887a68f4b1fb43d247918fca1e423b9c7dd0ee51d8640087608ebb1ff43ae47478fc21d1a3a1c7e90e851c863fc872081071f64041471f8fb21c7a38ec7d70e3900de0128036805b1f44016471180361c423dfc02917751ef61198bf2809f0094027404b804a012a026c0250099011604380448087021c0214047810e011a022c02f0089010e0178042808f00bc02340838fa6020a008c0110105003e0078082801b00340414019908600623dac83300311eb641780188f57212c00c47a9908e00623d3c84f00311e9641580188f23208c00c4773903600623b0c83f00311d7641d80188e8f207c00c4743904e0062390c83700311c7e40b80188e3b205400c407980f2006203bc077003100f601e8018807700ec00c4037806e0062016c02d00311c463e7801880f701ec00c40398072006202bc71100ad001638880048dbb1c4436e469f8e221a7a037c79100dd1a1e3c886868d0b1e44342469d8f221a72341c7ad0d051b663d686d88d7b1eb435e469b8f5a1a6a210c7bf08411bb63df86ec8daf1efc36b46eb8f7a1baa35cc7b50d7102863da80a08de31f143d3421b8f8a086a0b7c7c502dd1b4e3e287608d6f1f3435b46b38f9a1aca355c71d0d551b2e38e86ca860b1dcc18246a78ee61a9a368c7730eb918a63d586288d731ea431446b78f4a18a2210c74708410f863a183e0860b1c8418246b38e3e0c1210dc6f1043505be368816e8d571b4c0b740a18d6e0282353c6b9014101be359806e80af1aac02b46a58d4a015a343c6a700ad001634380048d0b1a1400246838d060012524c4db1491299e0088a6692eb00c44ba4949806625221f2c03d07c92d0e0088b428cf7008433d49c789b6271a5efc4e717bd2d7e2328b5e8c970aa43254a0b84ca282a535c4f114d5263601e898c930f13b44c3424b8116092a060c01f0181030e00f80c2832b00840ca41978042065a1a9c03506a50d5601a8354864b008c192432380460c8a4c4c4f11311011600e8044808700740214405811a1012023c01d008d02fe00f80be9777087c5dd4bf381262fca521c53f1485295e01e8a5694df00e4537440d812a10321b7c03d06dd0da601e836886db00f41b6436b807a) (ReplayFast.packedGroup 6 0x1c843d584b908a211843f6831f1a061ff2089cb650fe2105412c800b0012001c6fa87af13c21ee44088e0308861ed424587210972121408986a70e8602dc6974e0396ca1fc44088e01895619a42e1800b0012001c32c87a917da0064245849d099e1c843d58dad0b2219744bd874297db2fb44084dff83260b1c13c4bed97da001c004800b0cda32ae65587aa9bfb081c2c44dfb96ca1eb25f6cbed0b9e20426fccc8f0d6e13f42154df7885209f26fac00b0012001c32c86350f5137ae0c88ab69bd305443334dc981be056c0844cab96ca37a232cc6590fca09943f44c8d8a6a311629c85d9038d2e1602f8027004a044408680ed02c52b6e26e84df0cf929560c88a5504f9274e0f881f5046a095a32cc0070012002c6f587ab0cb219ac4084659970a1964321800b000e002423187731b921fc422f80bb1bd61eac3f68adb0032274c2e18bed8cca204256dcb7b1021274e12c84030cae196c2c882c50bf209ec38087a2900b06444024659800e00240058deb0f562e146e4862b00c600a432c8caa900b0c7c4cb827d0c46274a32ccb851b921fc40038009001637ac3d582590cb2201456d82c517d9196632c87ed170a37243f8831f000e00240058deb0f5632342a7876109b637d43b980bb1bee31142804df784b21dfc3808a15942a09ea6fac4631be30aa43234c8d8cb21fb45c28dc90fe2001c004800b1bd61eac12c8747032209246f8877f0eee1c043cc8c8d04f137c618f8c4516d919660038009001637ac3d582590ab215942a6855f0ffa1d1c3b08019032237c43bf8af30b22196416282790dfa06ec5018df38492075a6f8c6e9049237be0dd81d69bdb29bc03f836a9bd72e146e48de9893a1fc26f3c6230855379626e84df12b9378e165827a95b7154c56d87fc995732ac3fe4de1822204340a781629bbf06d45e44d2f84ca1f92655c4f7195634ba6eec5df0cc9376e2f380829bb3164c00c4b8596ca1fc4003800900162e1424e87aa95b7002c00480070a8e15842af87610e8e2b6c3f64dd786420c644ae4b85970a20426eac48b0e41374e0b1814d02a212126e8c5e1182d373e1f68486970b19ac32d82c50cae16443fa8b650fe2103c02f800b0012001c6e887e904ca1e443338bf902a22e143b980e502c22b1c6e7875e970b09643158027004a002c004800702160424320846b05522e143f687470ffa064418f8279139a141a6e8c66b0956199a6e7c00b0012001c36580f9017637363f28dcb84ca1d0a6e4c45b16e505460a881628b5b16b42d5806a9b8f06ec27082a101ce1a0a6e2c0d30529370e2228b35966a14a26e0c1bb01ca0d2c0208a870eb61d7c50186cb03b60bcc07e4dbf869e0d444a34dbd85c20b8c0354dbb8246121a6dcc4ab087d36de183836e9b6b12c46134db381ca227a6d8c2bd04420b0a6d7c25b05962daa6d6cbcd0bf136ae0d485169b5313646c085009b4f18b4053826b0079369656087770f310576167815d05ed368e5aa86fb1b43140c6cfc62504f1367626f825d0d71256e0c5895a992b13b464a4d9b85a216743294d9989be09743784d93806a364a6cbc45b089d364e3408d929b2b054c0784d9387b625126c8c419068611126c7c0b304be09ea6c6c0490739305e3158c169b170cc469d4d89801e004401c4d878b9a14da6c2c45307e2295a6c1c3f314ad360618a842e963b0cdc58e4cd7811a021c66b4d7f862a34f26bec0bb19d535ee0b581969af303f46bbc6cb0ebd35d62c985fe9ae7164c2fc4d7187060c1c19d4d6f861a0fac1b44d5d95ba27dc6ae49d393a610aa6b6c34b11c135ae3ce85f89ad3023404585fc93f316f44fc4d6799720644438431b86360dda6b2c7990bf1358e01a80310889358635686970089357e190859516d9341e2728d069abb0d2c6adc5250c4610fa6acc4a109461a8a6abc4a309421a826aac5990ca506e627181b90a4d354e2178d518612353e1e2833a9a9b1214686843699eb150c67a4d4b893a24026a4c27b1a8f02c42194d458b2a165c6a1c69b0d4935066938376877f10041df85f89967060c6594d3f868634b269ec0b1086d34ee22c842e9a73136c496496d830625b269bc45d086534d61de8b6c900311ac4004d33878217e2698c06b078a121a697c5170a36156419c4d2d883210fa695c3ff06ed34a60468c2a9a4f27843994d25881e10fa40fc46b103d348e20185fc929b117c4a64d21981a121a68fc46519a9344668884829a3b168428a4d1b8a3634663fc858c9a2f100c09bc13709ad345627a862c9a2734342434d1182aa121a687c3bb09ad34360a080a501ad342e1ee83769a13050421b4c51806a00bc62888289a0f150c5194d058b521972681c5a90a3534060e9852a99ff010c1be4cfd8b3a1f3a67dc0cb029533e61e1840899ef216c0068011001e1e4267ac4e5147d33ce2478cf1893a23d2677c3fb068e0df2676c4b1128933ae4bb827a99d311a43234ce7801e1d1a672c6fd0e720dda671c00f0f51338631a884498a7314c06049439286194a66fc0990836110a66ec4e70a35336e1fd84d699b302c45b8468f803e007434780fa99af0dfc4304cd5866a10ba669c18512b93346197842e95b7136c56d4ccf87ba10fa666c5a30cad332e18f837a9993063c65a4cc789be137433f44138826105433f4cc588be114252ac6ff1442))) (q (q (ReplayFast.packedGroup 6 0x2d943e74811888a0f6c22147cf932a1f3c4084b6598fe25140eb82130d012ce60c78811830e2572402c40f085606443fa831904fa09fc312825f027a140c34182190d491fd60c5825d04f91fc607280f88ef702ec3bd47d789da178c6fe477b863e1dec3eb47ed858e064c13f47e586961f8620b84ad087d1f761b584568487090c0c781d68faf06444028625132d1f4618b84dd0a091c5633686668d4f105c25684428cf7103c37845f7881e11120b6c48302a30fd42c341138cd218243334083961617f2030c24905962e6202fc653005727d438a402982da059c13c402789ce340a00dc263082a1bc2005c31f1bce2582004c5f705ed001e00d87e50016002400387431956044c0138029004b0b6c14c401b902209c4003800b00121d0c00d802b1bf61f740898027004a020c08581090c7e017c3328667057a0aec1fa81551c3d017e1388007001600243a1801b0056009c6fd87dd004a020c084810b0c7e018402f82ed0cca199c1fa8ddb0226055470682c28107006c00381510fea09c4030805f17f2386470d86668057044c030805f02c605347118de88037001c0058009005619ec003800b00121ea45c281510fea103c003800b00121d0c3d486350f5e1eec349802b0f721dc44f087b1144e37ec3ee825b02261f5c3e8805f004e009400d80df0216056c0b1814d17160af44a282c50fda324a015c1510fea002c00480070f5218d43dc87710f5e27846fd87dd04e22d943f8802b039a0ab4041825b0c6a1ec451380630fae1f4400d8cb48107103c013802509622e2c6e48ca480c70b1c63a402b8fc205445b2846d04b61fd40058009000e1ea431a87b10fe2103c3d789e10fae1f4400d8b8501ce2dcc21f8341005638043b0402b80560094005800900c6001c2a8839b093a122c3d58721167212fc25e86a701062f4e0e1853a967319a459c85e908152dce31a87bb0d261ec451387d70fa22dca5c2c25b02a21fd431a87b1144e1ebc3dd869313c21f5c3e88ca516e733b43eb801b09a2324c16387ed950a09e23f4c2c917a519ee5b987ac82a31fa40058009000e37ec3ee8b851a5e1fc40a881291ba905662e7867882a32e14138811300c2017c15e82c505da204426186671bf61f745c280ed1a5e1fc412d800b0012001c0a884630f5218d43d88a2704f602dc13c8ca30f761a4c3db879d08c21fb426186690cda05642e185df0032056c3b0840305ee31c433d41519bf61f745c280ed00be0094013810b02a21142712c45d08692e165c288109c470af470dc66b05d92e16003800b00122e1425c84c10106017c09781131c3a1d0a5c2cb85058a386a710cd430085384636c8196970b38846fd87dd04b609c43e8800b0012006c0038e110cce19a43d4866d0b861a9c00c87610c661ec43db8a270f3a09e413d8e23170a2dcc15687f1039a328c05b867b0bf617f410b8d288cf718cc3dc87710f6e25cc3eb87d100360bcc1238c2b196a19ec26b83db0a49388e31987b70e721e743eb87d10036118422e87ed0fe2100c2fe8429048e0ddc1a48cb49c43017c138806105da386a353c5e90d4d386e089800b0012001c3a182bb1c3619a270fc23b0105387610382c299a706346694ca38592328a564cac914e5386e11d85e50105386621d81130016002400380f502a60af43a14e178956198a70ac14f01e9384e26d87609c17153c3244dfb800e00240058743102237ec3d4825b02262d943f88e0b1afa122c3da82c50e4212e415d84830b0619a26fdc0070012002c6fd8caa99b712c466d4dfb800e002c0048dfb0f6a3846089805f001600240038743102219ac332866709721304261812f010608ec1614e0f8cd6196a6fdc00b0012001c7058dfa9c1b15dc32b4e0b81ca058412d87d7003602ec20780f90d861b0451389e104f63294222849b093e0b1c6c94a5581762952381c0fb0e060a826aac1bb06962f2269ac59b1a690b461688d549a570c746954e098c6a2b24222470f8d0e1c3a701c70d054138066df84e30de137d620b89409b9b115c22c836a97db12fc3334a07897e120a3fec4e112e919660dd8a070c65104e255866882270024003800b102219643a182650f2219a42e18df50f6e1e743d88a270eee1ebc5f680190c5600ac0148b650fe2104c1fe840302261e943fe85190a3615742c88ac10e8d104e40886590cd2170c0058009000e37d43dc87710f6e1e745f680190bfa0bcc70084d682271f5c3e889450d5a002c004800702262fb400c82590fae1f4400d8dcd198e165c2ca86b70d42104c05e818b04f9373608982590fa2006c66386b70a06062c20946599022380c32c85911b9a195a703c2b3041537366e6862b0cc2162415987e89b9b19747014659801600240038659093e37ea32cc00b0012001c5f680191bea1edc3ce87bb0d26196412385ff1b9a381626a82f69b9b002c0048007058e373232cc00b0012001c7028b650e421fc425c8659081e1fd2702c00b0012001c2458dfa8cb3002c00480070cb21ea46fa87af13c212ac5f680190fae1f4400d84b90fea10fc6158dad07ba25145b28c930fe1380e0058009000e32aa353c5eb0105044e0058009000e044c07380e10f6a1f7435387ad1a5f11745b946a780160024003811301c21f7407387b50132027c06f862b005600a46fa88110f622744215848b093a) (ReplayFast.packedGroup 6 0x39462198e469c9f139c4394e4d8cae15cc3324e4b861635aa724c8831c8f12744334bc78c661ebc4ac87b1144e096c0498091011e278c13d8183016207bc5e3810a9c8b0adc32e4e43948621ea720c10f0222028c07a4e3f890621ba71ec1c103dd38ee282862504f938e61cf8db707412eae16d8baa887b189c21e4d4f927e353a71bc2090b1938be14b8293029238ba71ac265052638ce16b82d900d538c613384eb052e0a4c28b851902920f34717c22f00d538b634487949c57179c3344e298a9e273a6adc99913c2356a713c1270909388e22d842e991710746454e1f8cb6195c16f85ba96ff2dfc4aa4e1b8a9638660e185369c27166c5524e0f969e26cc706c15701e1381e13484ed04ce20fc1328c17078e0c2418685350a7a071c592854b0b81380601180210a0d37ee00d82610d0537a627d8d9e9b9f373c2424de790a6003c008800d0ee536f60a480d69b73024c04781ef0c8207aa6d3c315086e058431a87b914423832696c2fb1a59061e18a84231a7a0bec31c87b91442058440987d501f203fc0718373077a0c8c39187290cfa1a7c0c380469b130c5421b80b101fe34ec1b98862994316442f9865d058a0bda390c6390f7228843d88a27039a0dc4307885308c21c844354a4589ee09c4049808f00b632846c4887709b618c44e387b10f6e06d43bb897303de14940c181b30f7e170c4ca81771489362631782710c661ebc4f084ed0bbe28cc43582af08ce219c334840f1b7132861a08ca110ee13b4690c5df0a693286047809506820e6c18a84f70126017426d86310f621edc3dd877712e61a4c28085050b22060c0f78ac3036a21ec29385c30be624fc19f865d08ce0b145458852800f001c6de4c2d800e36224fcc00713f116b600385ac9843001c6d34c1b800e328260cc0071841304e0038c1a9803001c6164079800e01e25edc00718012e5e0038c1880ef001c03b4039800e00e203dc00700f500ee003803a970f001c609403d800e00f241fc007107d16de00385b696cf001c5cb4b3f800e2f6a4c8c007170d16ee00385ba92cb001c4c84963800e2592035c00700d51abe00386ae92ab001c4aa4809800e258a390c6350f5e096c207855110ee136c35b460f810a1f5405d81610fda03fc6498699008d0ad61868307002a01c403a862b06b20d9443184c7090e2d1c15a82b90c1e220c32d86610b1d183e315860f0b221632307c2650c9e016c02c805d130e21ec201849d10ce10dc21780d708d2202433c8afb1b590b8e0038e010eba00f43908e07167e11943d482e30b2200dc6f486310f621ddc6fd839b0796183a59fcb3f0cb634840038b3f0cb60b8c7008d6b086e00ec01e862b0e4214e43b0875d0b2201e401b86310f621ddc4ca818316ce019406a879115e61d1c0f7861104ad2d9e00382e30e3e255259fc00705c638046b584370e3e2d9a390ce071c020b8c390846508d218ec6b58de70cb51c860038e0705c61c7c390865b167e0e4421b8b678292255259fc7210cb6380417185910e3e2d9c59f4de7886e05246f34d6b879a0cea5b3c5b916ce0cec21b4b3f800e1e943d4862b007600f400c8567080614f431885c31ad61eda390c0070f52380417185910c5600ec01c803d0c1a18c400c87b70f3a1c843da899f0f4a159c2018b3f0a791c860038e070f5238043ae82e30c1a006439086310f722884315843b1802198441f856708ce0e443b9843702c2383605887f09c0f001c171871f12aa001c171842f079a380419d831508661d742c8803d006e03540a487910cb6183c1cf8e0712d21edc3188d219a421ea2703c50116da136c3a385510ec1183e00382e300f6183c2054e018b520b8a390c007007200f422b87b505c6164438f84f71c02105c390848509060f1c4aa8141086e10cc19d89c31bf5380600384f705c61c7c70089550b5e0cec21b842f000e00e401e84570c5e03442394e01800e00f417185910c5600ec5fc87911c0210bc18a86350f621ddc2808b6d09b61d1c3b085510a713806003871f05c625545fc87910b5e00e401e84570f6a17bc2c88259006e01ec016871d0e22119c318877308161ec43d78777144e27846fd8437073602c40a087f504fa12140c887210e8e12b43538551087e038c6df87609bf7001c315803b007a0c541c885010a72384a6f4c00705c61c7c32d89630e85379e14480d69bb7001c6f342e38cae0b8c690c66b0f4d0b8e00380790cba34c4171862b00f61ea469084370b1a37561e283b49a6308847034d2192ee37ea171c00700ee19746ea86571bb61c7c6f4866b0f5218c43d88a271bf610dc698826f1b7a0b8c1e28d209a63001c16e82b505be34c26fdc2c504b202c4144827b0f2137a6003807700f619dc2668de788b6304a6edc71b0f4d3756242897b1b93050c0964c75843e082a4f1c25b13c52fe65fc8c750f5134be2768d038bbe14f263ac639000e1edc3ce85a90eba168c00c8bf90f521c7c4aa81330b2200b438e871118ea36b42fd8b8f07fa32ae12386a298eb001c6e58bf90f52168c00c85a90eba1c7c4aa8591000e18cc3dd86930f621ddc2e182e3007600f4016871d0e222f543b089950b8a060c14c80cf01aa1dcc3d68161150a32d25fcc0070e3e25541718e0f0f4d2e1614a8299054a06ba4adc3210632256a5b9c9a5069e0e941824b659672)) (q (ReplayFast.packedGroup 6 0x12ac6118ac3156a21ea726c07100e601d4589886f086e10bc27a84f30e3e031c42980dd10fe18c43d789e1014639346e68b1b10d5393658984e71306220c27680dd00e201d461184c7158634ec2b34b13886e13d4279871f014a18ac24385850586217a571c095011e0cd41cd4a7982560b024c1c0dd10fe270c02e8a79093a219c217898309ce395c439830b062a393426c807300e201d428285010b2621ec27684f50e3e028c066845119ee2b8c0c88b129c9b394453cc4e7130601cc038807509ea13cc38f8a7910ce124c437896b10bd312e23080eb0fb929e603a807300e2393467b805b09ea06cc53c80dd10fe18c43d884f30e3e260c21b80a5014612144378dcd189621aa6e6c4f309da3732625c4d9082e312a53cc87301ba21fc27688770c621edc4b987b10eee136404a8093011e017418a8e570a0214141c885910b26064443d885714f2186a726c87301ba21fc31887b10eee13cc27a871f09b20254049805d1cda393421b83151cae14041c885910b26396443d4e4d89e613d438f887309da21dc73689830c9e18ac039807100b6016403a805d10ce396c73781af1c9939be73689830c9e18ac039807100b6016403a8e6f0306393614c82eb12d63932737c0dd10fe18c43db89730f621ddc26c80950126023c5078ab7132e21ec2c888630ac60e6c55f861a9cdb260c039807100ea0294066848510ce3936249886e85a7289c169813b04fd1bae40980850faa1a9435086830dd609740fc86aa9c7f072c0f549839306221a568c63110fd260e4c1864f09da38fc56888631cda13cc27a871f01ba21fc43985910956136431887b10f5e1ddc4fa89e10a020c54730886b1a5a3932736c095011e13a42aa850b07360e842248c0e9c7f016c02e84e70b812b2620b8ac90c612b4627380dd06e2017472b849d09ea13cc433871f1cc229fe2178437018e11ca4c1ca7f15a212ac730849d10ce10bc21b80dd10fe21ac31887af13c21ec451380b106e201cc038807508e6034c0638cf7130621dc53986271bc529fe5688e3f10f629fc06e887f00e601c403a88630aaa15242b1887310ee215c730849d10d6219c217843708ce214c31884f509e61ec438f8777019a33dc0c88da7137538fe71f8e6b885e391a71fce3f1cc203742368473086e031c7354e6180e601c403a84b91c9f123c4374e3f9c9e037443f8e3f10d612ac26c85930c621ec43d7877713ea278428084f509e634b438f8e4d877a0dc4042807300e21f5403a849d0946219c1918437019a1ca467b8d9b00ad38fe69d8e4695a30c2c18a80dd10fe136402e84e710e6396c19d8ad110f629fc2b1839110ae10cc31887b10eee14140c8885b09ea033438f4ad181ba21fc18a84d90b26270c2804a7f812a024c30d86610c41037606e8e4e93af1a4c639499b895612b471f40dd9c9a1364039807100ea017427b80dd10f613b443b89d708b6119453f886b10c602c41a584f509e61c7c0668cf715a239842b0899b10ad2b4603a807300e2275c02e8e4d09ee29fc27a84f30e3e033467b80a509da21dc232886308b621ac1a5857915a2121c3ba886f1cd327843f04e61812a024c72cc61b0b9e221a4ebc86701ba21ec4eb8e4d0c7602540498e611cb21872730c0dd10f6275c726863b0c02195c72949d781ba21ec04a809313ae186c72cc5a31ca5275e06e887b012a024c2b98e610c41037627b805d01ba216c4eb88831cb2395c7348867086e0334735c4f509e61c7a734c9d71ca539667268b4188ca391a4ebce590cae15cc332888681bb13dc72684d90126023c02d827101ba13b427a89d710ee06cc22f845b151e218c43385010a0a2d042c881911106215c32b8e138c7e18ec0fa49d790ee037426c8813010a1f5427a84f30e3e025c4eb886315a2397c44185931c26283c280819303160c5c732c68309461a9272fce590cad2b4643b84f500b609c427b81b31c9a01cc2c88af31cbe215a4ebc87709ee39342328ad10aca18ec42b8af30b22164c32b888281bb13dc7268813010a1f5402e877d0efe275c38080dd14fe219c732886308be11ac4358853081e02ec24f849d0856220c27684f509e61c7c56880970c76256c32d82c504fd399602e8e4d09ee037453f88670efa1cec18f8e6510a6118c435840306ee0d2c5a44e6580ba393427b80dd14fe219c18f877d0e7609c42018c9d10ae13b427b8e4d00e6016c27a81b31cbf072c6dc4a7f88ca395c21b40dd8efa1cec4eb8775133209c427b8e4d09b2016c02c84ed09ea21dc0d98e5f10c6037422d846910d6214c1a584030a520df40da80411b72215a06ec05904e2397c43180b110ce037418f846314fe10aa72fc46b08ca0372726ce5f10ce10bc18584e710e6399443d8433062a393426c807300e201d427a871f019a33dc443866b1106164c2808e6792d21f244a84e659c9a19bc4434e6389ea1c7a730c6711ca5397e72688871cbb19ac7294e5b86160cfa72cc66b110d395609584869c9b39344434e53893a220a726ce4d16f621ea588c09501262c42726c4e71ca63934441862b00b6395442d84f509e61c7c5c280cd1c8d39564398e4d1106190c02e8e5510ae159424e8867085e395e185833a9cab164c26c81910a0625a43e4894e9ca73934729478590ee17bc15288570f0a15aa729c8830c8e016c02c82ed051e) (q (ReplayFast.packedGroup 6 0x39cc2424e9789be059c2814e95902602147164b039d1e218c43d840316061db47498e949c5b38b42e54e95910e058420984d696073a3c4318403036a01bc749853d068214dc5a887b306fa18cc0208b0310fd3a4e2ef88869a0701bc68188869d230d041af844510d53a3e0da806f110e3a3c43f854d0bbe14da747c06f110e18cc3d789e10bbe19a429e84ab06820d7c613886a9d1b037c07289b310d53a2e3d884db0eee14024f4c9e90541209e00a88269d13005406b4e87873e0c1c19f4e8580de18b23b7c04102c2092420184d70eda1dbc3718b510f3a077464e84ff15513a0e109821905ed342e1fd8d0a9d031a640224e7f89b6149a73ec171035d39ee2cb86a09cf3120c24283b314f618b273bc19104b60b2c586cb0d129d39d60378b3c9ce701c402c8e73002608240964e7380e6016c38f812b041539c6186836a9cdf19c46664e6d8a9e38fa731c0d71cb7029c3164e59816209ec069885a958b0b2c5624843865e210a728c5ed0b1134ae048808f00b2044408780a301b5333e2cc82470bf533264a48528989716442c34c238b4221ca576c095012617545764b49859a16643e14b4787be333a532c04114c91f7e18a87de962701bc242862d04ca2d1a558c18303b129ee0568b4704d61c7a50dc26505310f4e1e983df0bf1260e1d984828f9f02ec429417d85b62a72037c06f1691037618f89c480df260c44180dd10fe01bc31887b90f761dc434988870f9e164432e871b058a21ec0be8853096b0584004417d896a2c4c433888709ea13cc38f817d0a3e01cc03880751436312a004c00909ad1f3e273887301ba21fc5898867096a18c43dd86930f7228843d8877702fa136440980850faa14044b0899506420c64431846109ea13cc429871f012e127c0b087cf150a10a435280ff0d36011a25ac4e710e6037443f851f1626219c4c1888309b201cc03880750c621ec43bb84b510c6265c4b0831f0b2219741628a7b184633dc0c88857178e33242b34a7b858a037443f8b1310ce18c43d889d11306220c42987651ca1286e24584b910dd1d966be80bb143512d606e887f1626139c31887b712e61ec451389d1096a05f402e8e5b1306220c26c80950126023c1cc8341089a14a40da87650cba0b1453d8ab10376215c0f5818313c6216c611c9831b9a220a558c9831106037442f82db055d29ee1628b1310ce139c43988130122023c042807300e201643ea8075021e042c0588ab1051e33dc06d849f04f6025c313895b08551d9626c84e701ba21fc58986310f6e25cc02e8e5b012a023c1cc83410a52149418784f509ce21cc06e887f1626219c31887b10eee16444ca816709b2140418c89831106204c04287d50e3e168c04b887b0cfe1cbe2e28944896b05f422884b502fa113c187845101d6398a25ac4b500e203c225acb1310ce01cc0388075015212141edc48b10dd01be255817d0a3e01d4037847507b6113a23ac30f06d50f6e0be851f1626037403a847509ea13cc625871e80df29ec273887301ba21fc58988670c621ebc4ac87b10eee136403784b50a020c641ed816702d20a821edc7b712e60dc41ed83df102602143ea84f509e61c7c04b894687b705f421d84d910261f54292852707b60d4c0b3872d0cfe13d427980970e3d12d603780dd10fe2c4c43386310f6e25cc26c8813010a1f5410b84b50a4a0f6c65a44b587be204c0428c23128901be27384d901ba21fc4398b1310ce271418c83710c621edc4b9817d0876204c042806f0a4a0f6c1a9872f0d6101be1ef843b1626219c409808500de1d9424584b49847260c4418591184621ec664c71b110d308e589886709ce21cc04287d516e7165c6494a7b89ce21cc06e887f1626219c31887b712e612ac0be851f09b201d406f845108ae0d04187836b070e1494294846107be214c5b989c5063229ea5b9c1b51626219c27388731026024c04780850faa060c0f78cc910ad05f6273887301ba21fc589886709b2204c04287d510d6103c31887b10f6e1ebc3bb89d10e7225cc4f089a502fa218c4cb8961063e0d2c10b842b1a5604ec351417d80ea147c5b984e71626017472d8095011e0e6c0be839896e70c3c1b7417d90d6260c441817d1846164432e8b731ca3216c6e6c2db10bd2dce4c188830b22197416280dd10fe278c273887301ba21fc58988670c621ebc4f087b712e61ec44e887b9081e136440980850faa13fc10b818b08560f0405e80b70d4a1a84341873f09162dca611c4e710e6037443f8b1310ce18c43d88a270eee1364409808500e601c43ea80750a02265427a84f30e3e025c6118dcd19ed308e273818301ba147c4c18883184615a4726cac3110d308e049808f184607aa6e6c95b085204f45624c2396260374151847082fb147c039817d03952c4e06e887f09ce21cc4c1888309b201cc038807516260c541858c23086602c427a871f019a33dc31987b10eee289c28085910cba0b145624c23910e260c44184e710e6037443f84ed10ee2c4c18a84d90c621ec43bb85010b221974162850503061eec34987b712e6017472b846710a60e44049808f158621ec0b08ca105ee149c12481b514e92c4e04a808f00ea13b42798e4d16260e6c69d836e96272c4c4c18883086e10bc27a84f30e3e031c42980dd10fe01d431887b90ee2028c43184731b9a) (ReplayFast.packedGroup 6 0x18c43d889f509461f540428d9b0d42204c2e286ac839f06dc43b84db0012220c2c98501141e060c07b807300e201d40e78cf715e60e6442b44d3902602143ea82cb1b1e39920e7c887036e21dc26d80091106164c2808315141e060c27b8095011e05840e7885709a606ec59988630daa0e8457d87848dab0c540db887709b602540478a8f0c821194435839b10ce03941a0840f1b85134e2f781b709ee19143238b410ad5073e44384db0126023c15281eb0c8a191c0da8565151e218c4358403069614a43c487810ee2187a004c887001221fc3358657039e16440db887709b603dc039807100ea33dc57989950a02215c0c18399873213dc049808f00b201740f78db90aca218c18f88670866209c06b4399836e01bc03981cb03a305ec31641cf910e19ac0c3cdcd0cb500260db88770c621ee451087b712e6136c0e7800903a214940c385911b9a19720c3c1b710ee136c4ca81870a0107460e781b710ee18c43dd86930f7228843db89730c5e13dc2f784db0126023c0b08ca1132a14040c18315030e14a40da8437085e369c058886b01fe11640e8856714e9002631887bb0d2601cc038807519ee00241cc816119410e6603a807300e233dc0e781b710ee18c43dc8a210f6e25cc2f784db15e62654280885703060e64294818782c2061c6c4886a87330c540db862f09ee024c04781b503de159c69d8da710d500260e78423036e21dc31887b712e61e7426d8813010a14945c780090a0217e417d840307fa31f41914009836e21dc31887b70f3a2e3c4b984db0a4a39fc3dd86930f721dc451080850faa16442cb865d058a05840048d93053e2a320e7c07300e201d443384d30b86073c67b860f0b220e62307c6310f6e1e742fc83fd13350e6631887b1144e274455d80bb0eca13fc13f41cf836e21dc31887b70f3a134c2e18b8f12e6136c29288670f761a4c3dc8771010a1f5413881cf0b22165c32e82c502c2002424f8d92839f06dc43b86310f6e25cc26d8525068239fc433879d0c5e03dc04a808f132a258428085f90bf63a5c431831506320ff410781cf032a0e6436a84710e5610ec1a944d390ce01bc039807100ea134c42d8c030c5a2a541328c1707660f6a298c06f00e6016c32e858905b6300c10544d390ce06dc43b86310f62289c4e884db102602143ea80bb0fea134c4318961063e16542cb8a9889a706dc43b86310f62289c43384d30f7228841b8853115e6183a298c37110ce06dc31887b914421ec4513862f09ee17bc0378095011e16442c382e9073615a40e6860e89a7219c0db88770c621ebc4f087b712e6221c26d806f00e601c403a805d068214942e284d30dd60d5c2988cf7133616442c48e730b0d266e0db8877102602143ea8995032632d2375c87709b601bc03a88631ce2312c4b044d390d6103c269453180de0d5c59e44d3868201cc038807510d60dbc21f830d133506de07b84d310c627b4375885b15aa21fc57485510c661ebc4f085311c760d7c0db886b0c4e039474841b795aa21fc26988630c661ebc4ac81b706be2a0c4354e3b80de14f403982b1038e004c0bd81711321340e00b81c68a6314c42978d0295d32b544f684d310c6221c07b84f70bbe3a1a56ac8870bbe27b426988630a9a1bac42d888709ee01bc04a808f00ba14d41ac833f07422b542a6806f0a6a0d6454a853701ee01cc0e3801302e2264431f866495ab221c4f6886709a6218c375885b0a9a0a9472e86448dd727b443384d310c606dc443806f0bbe1bac43f8ae90a9a21ac29a840f01ca096c1508ad51d211bae44385df13da219c05d84d310c606dc07b84f70c5e3a1c2a8854910ae21ec0c886330f621edc3dd8777144e280c6af8e3b04fe2b940eb83190422189412f849f0dd53a1e0378095011e017429a8a3306b211c419f83a095db3a1c1d04abd84b60a824f6c9ed10fe134c43181b712ce096474689e5054127b6269886309ee221c0378095011e01cc02d805d0a9a2bb4232864307420e7c33583270b82177c2c485371982308421944d3836e13dc443805b00ba0dc4269887b157a21fc59988570a9e3a3c2e0806f00e6016c03a805d0bbe16242c385370a6a0c340e08cc106d21c7c1da812b13d93a3e55e887f110e381e3358ddc9667058420180850faa0104124876f03b61b9c50186e314421cec38c879b01fe32741be8a8b0bfe04e418e82191b252af644384d310f6100c0b086390f721dc45db84d68c3f2af426b45d5854209644b344d3836e221c07b80950126023c039805b0baa2bb443f84d30cda220c31c87b10f5e1ddc4fa89590c3e215c2a5861b16662c0c747818303ea0abc70389669d1f204c04287d50a0e140c3e88653063a189426f82cf05421a84070867c96070b34329461f89a6221c576887f0c721ee451087b7140605843368883036e010412180fd01fe076404c8191093a02143ea84a109461a1c35f80c289a7221c576887f0baa01bc04a809300e6187c2a5885709a614f40e3817b12cd134e1a08041036e18dc3db87af0f72280c39c89e1144207641be819109a6216c4358365152a259a576c66f15d906de7478863036a01bc749853d0a6e0d04581854b0a8e215c43f81b7008218dc3db87b90e7228841be837b07f60c5c6418e99902602143ea80e1128d134e0728c2709a603f2739c3b50972))))) (q (q (q (ReplayFast.packedGroup 6 0x216c16d8bab04ca0a4c0f3c173035d061e443818705a6217c336887b020a215c124887f008a18c43db8a030f62289c004885300de0244047807104b606440eb89e304fa06d40dd82c5016221dc08481110bbe14f459d844b01e9041642f804505a6079c42d82db04ca041414941e7910e061c16981e7036a21fc02286310f5e25643db879d0f62289c336887b0012214c4098091011e02143ea825b0542037c08480b10fda09ec16282c905de30ac3b341e790be011443f84f70126023c039807100b601d40f58183020a33dc0d987bf13c609ac5df4105830621fc16986310f621ddc16d82650cba16444ca8b04808b217c43f8887030e0b4c31887b714061e74336887b0012214c4098085020a216c15182db10ae197412485910bfe17ec55483d51d2a1ab40dd8697008a076a0dbc70f05a9041643f86310f62289c4e887af09ee09c412d82ad039a04144338ca303ce06dc43182b50aa221dc4b484db04b6221c0c382d310fe18c43d88a2719461ebc4ac87b712e62744336887b0012214c4098091011e02143ea85950b2e209c35286a1016202dc08580df05421ab40de85c50d060d3429242b5812a023c02e8aec836f1edc39c87b113a21ddc0c3888705a619b443d8009010a1f5418f840306fe06dc6a2804283cf096c443818705a621fc31887b1144e328c13882ad039a1edc39c89d10f5e19b443d8009010a1f5441389610b2a165c34086990086079c556886283cf221c169887f0e422912082c887030e0b4c13882ad039a096c43f86310f6e1ce43d88a270cda21ec0048853102602140f382c513c63964219845d08ce21ac4318403020a13fc1bb837f068e2e5402141e785a6221c0c38271055a21fc31887b70f3a1ec43bb866d10f6002442988130faa19742c88105056a079c5e382c705920bbc69485fe820b0b4c3db87390f3a1ec43bb8887030e19b443d800910a6119c0828863080617e421b83150a02342c26d8e94856b0b4c32e88870b2201bc2178433062a140426d88770bbe259c29e8c21056a19a2169c18705a617bc33c42d385a621ec44181870012214c037861b17fe182430684f713361274343886713da353a4cdc00910a6034c7234687893a219c069843685a7220c039807100ea33dc43d861b133621fc16582d30322215c2b1886309fe18e43dd86930f6e1ce42cd859d001202143ea84a30d521a0437a86990496010c4ce42d390fe18e43d88a270b36167400480850faa0b4c13c827f0d0e097c24e86bf018129ee4a78cf694eb08242c4461b9336221c04a80930b22173c30d499b90fe18c43d889f50ca6217c1658a7510b5061e43f8187039e266a53ac2651d09285606982989337220c375807300e201d43c2ccf70f030b2c3e1418790fe1e04431807500e601c40c38cf70012214c12d86330f62289c3c2899b10ce27b62338432933701d4039807119ee393443d86330f62289c12d8813010a1f54651899b0cbe0b144f1827b0326062c4b0859509f61a8464786f09337096c31987b1144e328c4e887af0b2225a641389618eee02dc40980850faa126c21485070a02064c0c584dd12b9209e6518813010a1f543fa87ed04fa126c6fc86a08f0b01d4039807119ee02c450a478190fe393443d84030cae16443c08857179a2d723c0c87f0cb60b1432b85910012214c039807100ea1e04433878519ee18cc3d88777144e209c43b84db0a020c5412d8e59086d209e6ee88868f0b1e0443388870cae164400488530122023c15180d30222042422e80df10d62a840c18631156e1ebc31184db13c2110c43b85df1c2d1e064e188870cae16444b084db0c1f377443b41b7863e002440987d512c22db400584df09ba010c05b8bc2801306dc441807300e201d400481cf059633da004c60f036e220c375894300111bae4438593162221ea36ac5931b5d06de307865b1b9a183c443800912d21edc318887f0efe196c162866709561c04039807100ea33dc58080090efe1c046c7877513c206dc43b8813010a1f540c5825b04f602c405d886716e221ac6df8c268c1f00244b487b7110e183c3358ad08c1f00244b487c90f6e221c039807100ea220c318887f0cde21ec0e7895119ed073e03783170c59002642f88870c1e073c0db887709b6002443d86d50cde21fc03786eb1656216a375c8830596278a36ac8871622140a269c3511b69073e44381b7001221ec0e7860f11060584037808500e601c43ea80750c5a0c5c67b81910326062c16586d50942128c34086f304961c5c37d84d305f229ec2428e61095627dc43587eb10fe34fc5af88628dab01cc03880751c9d092e12582f68c1f0024726887a839f002443d888715863922004c1b710ee136c00488830b26140418a8a0f030617bc03781cf0cf218b430788571cd6024c0478e128c1f06441ccc85b062f099442f41cf836e21dc26d80091106164c2808315110e01cc0388075039e21fc18b849d091e219c437843701620e6425c8b12873318c43dc8a210f5e27844ac886b01ca03e426884d5158e111c6d6852308790c5e0db88770012220c31887b1144e27d426d85930a02283c039807100ea33dc6cd818b09420e6418b84d28733002444181b710ee18c43d889f50946366c3db897309b6164c28080850faa015c39483990c1e149417d83228733002444181b710ee) (ReplayFast.packedGroup 6 0xcbc1a641858126145a06dc0b304f9025602081dc811f023c048c00910e601bc0498514811f0024439806f011e21ac048887f0aa6156c2a0887b10ae21dc1a580950126146c0d1828301b610fc2078867021f043c21b40db801221cc039805b0eb627844b9818501b50a0e039807100ea12ac2568b1310dd0256048887f001221cc0378095001221cc2ad8ad71d09036e1a584030e660df43cb806f0b12170c68085fc8123002443980910a8a036c2878887001221cc037807300b6177c2c487f902e60616598820a81b70024439806f01290246004887300de024404ac51b0127002443985910b5214c2048c091001221cc31783710ade06a40c1807500e601c467b89e3058a024c16588828127002468288728123023c43588770696002443985ef0aae215c31c81bb10261f543db87af12e625644f085290a56188c31284e3168e17246e3878e811f036c43d800910e6154c43f853f10ee155c42b809310b606140dd806f011e037c31b87af12b22e0c150408f801221cc03780950a360244047862d05160a0c0844185801221cc03780950a36060c43f88530082277a049c0db001221cc43d855310fe18dc3d88a27012a01bc12d809310ce146c4b68436812b0024611409390f6221c2e786650c1a108c43d809501261874334866d097233cc44140db801221cc037805b08060c5c43f855b0a82215c06d87170f3606141248b5d0bfa16442e189630a3605cc2c4418590ee215c7118867080606144298813010a1f54124816116ba17f474185c519690616004887300de024404782a708c604445ae85910a36043e145862c81b70c5c43f800910e6156c2a08e2301b62b7438386e30e9a388c433800910e6156c42b810f10a60104566410f801221cc2ad88570a8221dc0dd8091011e0a9c2318111021e02c406f82a10c4a189c294842b06e62b3206dc70710ee215c1b88091011e01cc038805900ea33dc12d81bb030a0a8442980df08c6042c06d8453002a0daa18bc7eb062d14c60228882862f14c42c8800910e601bc343865d0a36060c162806f00e601c403a862d050e0c5a343c4030eda220c34384d7093a05844338c7b10a51a1e037807300e201d4255848f1cf221ba298c79b080601142fc8883001221cc2e1806f00b601642d485891a0a14c41728105856618b2022ce47001221cc082887f0d0e011421b832f0ab601bc31686eb0e3e09b442f46eb801221cc049808f033a05ec0f74687820a21fc02286eb0d0e01bc02c8e628dd7002443986b58ab6183a343c00910e6156c049808f0dd504164ee807500e601c40828a7a8733034c142c2a3052d041673a8105008a0024439806f0126023c0398059002a005c1978399085e10dc22e80d7035218b41428e3e87330024439832f0c5e0114037842f086e0e640d480d30a3215742394399801221cc1978437085e0054082807300e2016403a80d708ce0db440b8e4e820b011400488730732041400a832f0d0e21fc03a807300e200244398b2519ee01bc2a28519030610dc05886b48d0f388c3434105910e0e64022800910e615140378075020a0da46904105808a221c387871f001221cc2a2806f0e4221fc0828d208e43396c5b84105808a0e641a0870f0e3e218c31a87b70e72041443d840306ee0c5421b80a712cd1c3e00488730a8a024c047819d1c791bae0d48a808d0f002443980750d0e10dc197871f06d22622343c00910e601643438469085a2c9406b4687801221cc2a2805913de273c15480d68c372dc405189928c1f11a4225c2a90c910e66022800910e61514037833515c614641ac819d069b1c7c42f821184da18b20c3c2150422075a022c045030e01cc0388075091e21bc037862d10be0024439806f00b609b413582650e3e06b419788170a36146421785a1070e15ba0c3c8870bbe061a18bc9e319ed061e039806f001221cc31683170a6e14fc0c3887a862f05ec0e34187808a21fc31987b113ea01bc316818710ae011443f86330f6e1e7404284a310261f546158b5c830f0b441cc41058012290c439404590ae0024439806f00e604140c388770a8201141a0853905ab07440e342b582e2071a022c857020a061c43b800910e6390c42b8105030e21dc00488730a82116c4d78863008a214c020806f00e601d4201837d16a21e6c2fc85c318c214dc6818368830f116c435800910e626bc431804510a601041a582b510f6100c39b818685a7380c3c542b5801221cc2a980950126221c3378b58830f100c3cd8b5c820b215c0228853001221cc4d78863020a154c0c3887a830b06ec12d840300821b8c3838b5103b20a8464e837d030a0bec1a48e98830f100c02080850faa061a082c00910e626bc4318857008a214c02080850faa041443d8403030f05841248b5d0f361e843d186e316a21dc434981dd193a0df426b82f702ba08541de8d92820b2d84443404580e601c403a8b0708d233dc4a782cb0f8e1bec219825b1cb100267428317020a0114443866b0cb60b1432b859100ea01cc0388cf704b213dc02d805905ca09ac0d9800910ae2dac3074105808a221c44181870cde21ec2c98104830f220c375810580ea01cc0388cf704b213dc02d82cb10be09ac0d9800910ae06445864009808a00244298093011e01cc1548e6d03e9011602282d309ee016c082885f030e)) (q (ReplayFast.packedGroup 6 0x3a4673a876695f309a457c4e8f88ae113c23180749d1b0f1418483389d0f215c52b84568fb71a3c3ed4e859c862344563888a9cf31eac73ac49d0f5939ce530843314f60334738cd0b08a5219e43388b69cdb033403c4e6b8706399618383689cc70a8c14a4e618c2a158c0d882e70461397e00680189cbb02947254e5b80ce01a41754d55924e22bc47588991aaa2422224c44906d1396633a86468407080c0c04e538c6a236a6bec8db119e35f44454e4d8c6624da725c141025939260cd8180954f243c4968aa711e1391e1c8843283a3074429e4e4391a2103c4674e3f87220e0c2274e3d893a23da71dc3c5039d38de24e88fc9c6b352c49c4e3384aa19cc30e4a6784b6299a718c927069623aa0e4c1c9030138be275805a9c4319dc32b4e1f89e218b270dc2df00d5385e1328d0c9c2701ac1d58b069c1309942c485a515d225a654a89688153054c05480f49c0706440ec49b7936e39fa673c00f19cd009613280249bf710dc0588cea843b187430b8233043a155c12a4873833621ca4eec9dd12a137e6316826704d200f26e6c62b052d36fe27285350a7a15140e34db989da177c5194daf89ca15140ce898e9b4f09246a747df8f3a1ce42fc87df06ed36560af81611c41364e34c80429b1f11745304d8981a638926a7cbcd1551351627285450a6d35065a789b30986130442b478d8cda2f0a2cfc0570f1a167a4b0c45912c134c60b082cb12a2092a695c3b30b0d342e1b2803c9a071c8429c4d0186ca14f2673c00d00221e9a671c5e30bc2215a660c6d90d4932861d989ee990f0d941b3800d007931fe008800d001e1ed263ac6790ccd318e0f981f1044a095a625c5e50cd126464c880d900ca06ba617c5e90bd6215a616cb0508ad30ae0bd817503dd308e13482670f4d308607287d486370eec18d4c1d881e382260dc6150c1a08c260ccb711c4605241e6806a982f12142418123075601aa609c2dd17b13006232855f16c12f1e0ce85189787196c32b85b98b72001a5dfc53718c614e25ddc205001d2e5e2f58664972b123c4864b7f977624325b7c2c516012d9e32e8b5f85be2d6616e806a9683196c32b82df13f12cfe3368b2c95ef0a4c57b8298967b1994333823b07ea003259dcb3b09e613d43a34b3b8b0e163411d85d115012ce606389ec801300247174b33801238d2596c0091c3d2c760048e30800f002400349f9801227e22d6c0090b5925f6004897c9627002460c4b118012304a586c00918012c1e0048b96801f0024007400d80120032008c00900212c160048c2e8b6f00242db4aed80122d9a574c009167d16ee00485ba931b00244c6496580122592025c00900950136004804c80d7002403546af80121aba4aac00912a92026004880895c7103c4a042198326265410c827895af0024022800d0022003c01e853a95ab168c2c54ad1845606ca566c22d05312b0e004801119c52ab600484bd097e2dba550c67f0d0209740314a99801206a46d58519079a38ba54bc99912b22a6c31282a0952b00247194a8f801225542c44a81801200446734a7b814603c2533c1bb09b60644282877f0dd21c040eb82ef04f12916315853917ee290e11e81c6947335042224a2b801200340088bf893df16342c3823b0415277e004800f001a00443a149af80122dfc32b49a38a2a14741d084eb009206b24cec3eb061a0ed24cdc551134526262f5866890bf054c42f496d8a7e14da4b4c123058125861ad844e92b7122c45d488787fa17e2441c1bb037a06522edc5db0cc503be077807690ff0f8c67c487b81ca222243bc21d04a921ce0e081f090d7236446a88a30daa235a433c8d50322228a431c8d90b26235242fc0a90259216e18f8b2c90af00240068c2c90a7136c280484396a20dda413c48310270f8c1e1840a8fff0ba424147ed81da11423eac0bb155d0bb60a482ec8f9f13042f286628f1f103c1a5831f0806350453947678012003c008800d0f551cde482890911520b2c2c98b6a8e4308f4022c00900891c7e004814100d51c3e3128dfa8dd7008459c46878042256a2ecc0351b7d16d60198c7e8a630c2c421450f8c56299a285c7ff190d0f5e2da8b1c86070c0c1eb434d8bb2386a18bc4f11839073e27a8e36830b08e4660417387d639c2049c50b1c9502460bf8d30810b05cc63a407581523652039c009001e0034008876080e328e4037c009001a0044007883e80b3031c0574045801e306a004c05910c60024439806f008a15642ae85550a8621fc42b887b10ee092431987b71406024c0dd81d70306146c18a83350722021202ec1ad0a350116022888300ea01cc03881cf19ee0024439806f04b60c5c43f86350f62289c048818500ea01cc03881cf19ee002443981830a260172042c07500e601c40e78cf710fe219c31a87b110ae0ab40428d2b0f9d0c5e02288830126397a145c335086d021651389d100ea01cc03881cf19ee204c04287d50856189c24d849f152e09f2141c16101ca28ac07c4045808a164402c8863001221cc0378515093a0cd4433408f85962c0202ecabb04f1016e135862c80b30024439808f00ba0cbc145806f00b601643168b3d050609ac172405d81260a2c047837100de01cc02e8339002e0c242c68d310c590a2e1458e8504d6217a145c0930506219c32e8e528507023c004887300de) (ReplayFast.packedGroup 6 0x3b8614c8293054e03625a2c4871a222d12754ceaf17520fcc1b54e6b925624344988b2f11dd35f603b89de997b1cec3d04bbd8e7232725ddccbd1201030606088de93970344219416d876205b242fcc0300f11afe19a8e348d3b2eec0ad4151876205421cac26704d23ab403d833f80f2277a0adc5890e423aa42f6414d9c6e24d20a3c8dd093a233a060c33f02b6197416286570e361444284831512a6053425f84b90cc239ac3168ecd0b0e162476c8259078a1ef41108091000e01ac0c28079026605240a3809701560e5419c856f0846073477080f711b2236c31c87b70e721a740608ceb1dca22f234ec7b70e721afc34e804313950e561c88395066a35f20a6c953067e056c32e82c50e36142418a8485176a120c0a183c510be01ac0038edf1d7e05343168259177a0dac4df88db11b218e446887b70e72233459788d69dcb22e459788c29dc3013415781ea977b0e441ca8335177a35f645b810b1af93b764838ac7112d084e2fe82130bf13a664478c73114d2c4e08e806a82b7056c25f8c75097e044a550c00d02423b7c03549b980321ed43d487a50ec218c4201834b1371056e0ad8e9912a60cfc19a86791541272e4e588cc936b26d43f14aa19bba199c33284ab0972170c2f3800d155a003c63f80730f4a18c41a58d5b0f5d056e19f85090b9e3a644a98ecd066a155c0278511062a18b40898ba909561d0c04b80a704d202ac0068433055a3b7c23988dd02122c4c0ad813311b618d43d887b70f5e1ee4513873913c21dc466b88d10fce209446688a3116e34fc2508cdb1542251276dc00f1d213b5e47c88f314e62382105c065024201e41054e99867e254c74c867912a619942f38e93801e3a4a74fc49d11e53a6628485550b9e3b3474c4e85897a3a7c3d54e618a1218b2729ccc10329161609d880287ef01bc18b883e867f0fdc2c286570cee0fdc19f8d1105d235441c8843301620eac32e82c5000e12fc730857f116e18b412c8d3999d6236a671c0e70bb121ee27a8b3c867f0fdc2c28ce30ace0e441ca8383067e197419884330cae3a6c1628007016239740a4867705ca373c25c8661044e08847668ec711b634e459c800d047e18e40da87b10f5e289c4ac827b054221ec45e4d3999d61e4259ec0a300710cfe19f82e900ce120c2438e1510be12ac59e84b902c6042c46d86310f5e27847424ce38b0a2fa476b8edb0ae23a6c1c8838319c6303676c84cc962f161c11d858c87ef161418a8e531db60fdc49b86310f621ddc4928d39162d2cf619f82e900ce01a42438d1110be30340098453180e13342c580810415276e4e18b5a87ef0c542c28e531db6159c1c88edd07060e341fb8b3d11b60cc425f84331dc2276a771c5e71865276e0588ee300d6276c18a8777144e2d6c2f3824d03f63b7c11f81e304623b1c1628ee51dd23b9c13d88c89dd309ec4604ee78b2636a2772c27b11892d6e0068b5a9dc7032c31887b10eee2d6c2f38ecd00f13b8621980cd01aa01ac31887b10eee2d6c2f38ca700f12d6e3b38073001e1d745ad8018967b12fc19f82e900ce121c6068ebf0bce162c33c8b3c9dbb16147298edb1dba159c3ff83310722120c1d884331d36398403e85ec9dbf179c0fd85889dbb161463a4edb8aa22fa42768d5106763b0c2c3848700ce178c0aa8ebe9db33b6c5da4e538b0a15c42b4839107063b5c67183151db23b6c7298be9099a13b47564edb89da2fa46ee84bf0cc234bc2c4823900dd3b6624285850ae215a41c88ed7062a10cc74d80a500ee300c729ce5311ba1ec443188d510ce1ddc2834ce389da2fa422789b30976215c67185890a7a07ec0c24ed789da2fa419f82e900d216346888bbb13dd3b562f581c30a793b4e1338e1e9da319e433245858b0a1c6c46f4ecf88a6028c5c34ecd89ea2eec2c44e3389ea07fc2c64a079a220eac03e8ebd090a055c0578a071c653af608e8127140e01aa2c2c58511bd3a9e46d88d510ce235c319897992f226ea70ac4831c2a121a730c4851d361c7c0528a07994e01da2c2ca070722173c33285850c562ffc2c482e902fe10cc05387428b0b044c25f85cf0cca281c2b1839111ba18b426c84f51d7a3b347538331086601ac72e8e610b0a121a753c3151c6e3a9c46a4ecd9d9a10cc06687429d9b0cfc17480691cb6121c0d78ec59cba0a6275ec067067e10cc0658742940f3b142e783151aa20cec19e8ec30ada161c2438a0700ce12ac25c862b181a397404b843308e6396c73188db0c621ec43db87af0eee289c39c89e119ae3af2765c90d125629cc4774ebd9d8e1f9c41288d5119a234446e88b711ae3af410c8d3f037a3b2633e8d569d8f096c45b4ec58a9213b46ee8d5117fd38560aa8e5c821b04444198e1502193b0e6a884829d8306444644ebf801a04b275ec8db11aa233446888d70696271a759c2651d653aee2a9855f06753ae6100858c962f24944998b1712713ade2ab856306753ad6316826d04d62e1a759c26b03610fde25e85e507ed3ac62e785889d5f12e42274ea384ca3a8a756c62d180609a403b4e9f80f23a7a755c8d101ca222a754c18100f13a9e43389c49d4b300c03b4ea3952a0a62750c55f0a9a17b274fc00d002239d274ecbef00193a667468e9906713a6e24184851aa239747234e9980d227ba74ac00d07da3952749c011001a))) (q (q (ReplayFast.packedGroup 6 0x3042af8ec081232fa4060831502b602444bc82e9071a14442c18e55090e34443d4807900f60adc319858b0f6217b43bb86610cae2d6a288c3151d0a0f145af8979183e07f475f438d97d2024417480c102b625e418a838d0b06197472a8ebe871b2fa404882e90182056c4bc831502da0e3472a8c050b0e198432f8ebe871b2fa404882e90182056c4bc83150902197415e826d1d7d0ba6060815b12f20ba41c68eb7078a395424382b71de6162a1c6c2e90182056c4bc809117d205dc2b6838d0a2125e60e784811491144616285110b0639543d4879116761d1a2c1c62b09022d2a288c3151d0a0f145af85111d0a120460682c30402081c2c1806b029225e45038e9485d302440ad84ab17d2030418a89b905d23adc2b183c51caa34443d487110e3a01e43b087a50eba01ec31987b70f5e1ce44f087a7097231fc1a58b8d1a7e271c1bb83fb12e926e61358bae85d32fa4048856d07060e440ad80c102ee0c54174851183fa25e2174cea909020ba415e843304da3b3c5ed409182b62fa406083150a1214440b680910aae15745dc8e85078a3a142408a491372307e7428481149205b470f82c30402081c03581490f4e307c74a4e1f84da0acc03c8e5097732ee430589b9897207f44dc460b9cc23012048c5110a12056c5f480c10122182c2aa8e1f177309ac1048bb90301387e0b68e1f1d0f3aa4730c481181a0af270fc4ab0b9e12fc25c81fd1d9a1ed43d487610e8e1e941a586310f6e1ebc4b989e11536188c539460b81223414284816d0a22056c5f480c10ade0cd430540918a12056c0608e6101223a142408a491c3d3a1624382b70b190246284816d0182173c25f81fd0b123b3403c809114b53986288850902b62fa4060856f066a0ccc5af816d0c17182c60284811cc229261358a48983f055c057460b897e07f4742826b183d07f625f826d0256387474a415b97d2030418a896b0906121460b8ee7078a0ec4094820103fa182c75b815b057609ac3d4807913b5056e100812912d625ec1158e8702b613d43d34e87825238ae71589db1585182e0fe81770182305c10084850252120c1d88be9062a15a474382bb144a3acc30582309d0f25ac4bd822b12f213d460fcb0d183e003a4bcc7a90f221d743b087470c6a06444bc41fd8182305c10084850252120c1d8896b17d2142428885890b8607f42ae8edb057608c4135824d1d0e1ea43b087a50f6a18cc1a587b70f5e25cc4f08ef58a560a7c5eb4edb92f618b20fec0c1182e080428485890a223b9c242812909060ec44b58be903fa08c430582370ade0cd476d41fd8182120c1d884850252305c10085090b121c842888ee712d62fa44bd81fd0f563bd419a8e749deb14242c4856f1de7173c3d34ef194e6188c2944e73890612141e2812300d52fa60608be90fae39cc776c26b0412003c775c12905853b9e0608c171db30b7432e4ec19aa23aa672a87a69ce738ec06084ed1cc308443d34e3b97d23b642ef838317520da270fca5b181b09b43d34bd987e20fd429e405b89e2016a101c4f10406071400741fd83fa06020f1c1e3047d2d1676088b296771d740c889e2949308241614177968a0304132831514962f647308b3b072210b422d863b0c82354419d8ec3052e18b472a8d1100d205dc0d787a500f21d743d5807b0f6a2f6c2a7856100e6199400c834b0b86164c5244b3b818209944b38b450866033453080c117b239846068d511d86121c59d8e1f1c762f6a70fc4b706d601d42294b3b8956344421980cd14c2292c1328ea90c5a13640e787a50eba1eac3b087730f6a0d2c61387570eb61ddc4b98ee7153600642b08b3a981b03547754bd981822d14132831517b20e442168c0d1aa239544b3856d04ca073c3d4803d00721d743b084db138a060c1428473137e1e9a606c511066e3a8a5eccb45086603540608bd91cc203347758ec31aa2344470f803d00f639cc6064e1f84ca387a730c2651cc12f665a28433019a035453080c117b20f141988d11090612ac71d87a90ee63bb4777cb8717b53bb63b0807b00f21e947548eed18fd38ee0608b450866035471d8bd984ca2f62776c0e517193bae132833117b32a545ec806a83d7095c0f54b4581822d145258e55039e39e271ece3d12453afe3d4807900f601dc4ed42038406003a72dc5cf1c2530162c38b170bd92d1613283c505d22a5428882bb14263a8c100871e94cf22dc46a88a314ce235a584c0811809286670a84328a5b300c3d340c18182237a1cacb1702da2c22060c0c114320e542a0854d1aa20cec19e8067168a385431684330a5a396a50cca9101810e560608147072a286475f486b90d622da774c57f0c593afe6a8833b1d86019c24384bf097a385475f84330bce396e31d8664943323740608147072a15941c88ee91cb610cc05888d510ce235c46c88b7141e0b2c50c4ee98abe3aec33781131aa2019c2438665097e12f42ee8ebe9cb73ba46a8833b0ad6019c72d82a5168a385414a4ee991ba159418a88d51146235c46c886309b614043bb87991582170c332863d180620cc3a14d559aaa23121cac0c1028e14242a9862d072a156418a8eeb04b23aa421980b1119a237446b88d9116e23441a5840305963ba2775c63b0cce199425f84bd0bce0034007826e9dd3339413d4e9f9d3e2432772c49d1261) (ReplayFast.packedGroup 6 0x12e406f8e9f194a111c6b688f8996b0f7c65a42d785ae233c16b81510f1a127446e42d785ae019c77342d782a23ba414982d69dd302442e7806b1d6e184c33242d7812215b4774806b02a21e342e78ca704020b5c781895f1cf13c7607580389e3703444f647458b2a1a843fa827d191e13fc21541518e8a054478cc6770cae3c5446f4f179c2a10da343c4db0d0d3c56404865a8d0f265434385008d3f1a7c3944f139a1a10ca781c2010c153bfe095807a9a7b119c2174d2b876601e267ec4db156d2f864aa865c8f7b16c43de824d151e16341f785ec92d3048c5f0896899f319747318abf819e25523c0c223182d05463a2893302a2249449c8593126e2afc3c088ca957f1d140a88925127224b426d89370ace2afc44f81610c621ec43dc877714422bac67c890f093a240469e87f099f3127469d8900957f0544492892d09b624e43a289370ace18c43d8877715d624f46a5427584ea1412553c01b12911d163a28f03199a1834309809111be3adc5af474591be05444928eff09561d142b188f1126e18c43d88939125a136c3bb867315d61ebc4f087b712e6289c4fa884d101e221455f88cb0596366c67c890f154e29cc69f802908363b2267cc4b70976339c12885d3040e34ac30e8cf90b152afe49289370c62136c71a87b712e6388455f852c8e8b05442b68371116a24e477f84ab124a24b426d8937101e22142f787eb0c721db43d887b70eee289c4b98aeb19fa352c202889f127a119c46582cb032209fc0588430880b058425084a309ae1a043a2840507aa0f42530c46714c13c462d281ce9e07196c306865c9dff237c60b85a71dfe25ac2428f030f4d3c3e5748dd28fd71fac49b4f0d846618724e6c505139a2c02213c777144e109c3784f0b85ba080475c862b05813c2613a88029a5716444a747a9961a34ac3d48ae91e0f0ecc6dd4f058c4625d42944f038252374a55fc3b31b762afa77dc08d010e21a41a5837c8527169c77d41a585ae069413282929e03354421b4dd389ea374c780800e9943005c2798ca09e03174c7664abf89e60ecc1898abf160d27264e48634839f0eac0e74eff89e60ecc6e98dfd177125a6132896900d53bf627a8dfd001d3bee16b8253040206941184d2b961a1ea42798d2a9df304ac136896b13fe0b0c77bc4bb040e0032586c4f504d62c3277ac8b71bd6228a723ce9501aa391a779cd3d04fd3bc674a806a9ddf16941d5840706620f3a725c4851306388421b8ebd1c952a060068a8087a30f442924ee98756101c1e74e1b9d7e304c70d4ee7952a099475fc2bd0576048c75f4edb800e1972581c59d16053b3e06f80f8902b13cc40a4ec587821402760c08b010e06ec0ed4ebf840201aa75dc035006614a275bc3ab079d2bae18a8aeb0121079e10f81e69d670c842cd85009d0f10dc2338d0c9c43033421b4c05980a34120a8ce870b5205447104c05845616a427381a3000e0eac4f741519d0e14342d98151180a139c28d81ab034627bc68283ab000d3016743850d0b66139c28d8c050cad24f6233893c9d531384292438788ae0e1c2284cff8d3633fa750c34b1de93a1e74388de9d2b035421b4dc789c6371a286c50d01213a1e0a885ab0b5a3a1c0918265152a2f841604e8782a224dc2c886330f6227d449c8e85929e232a70fce1f11dd39861a58a730a52103c5a54e1f893a238266ece9512d5176e25e85da983f23bc1a5890c980b139c2ab860914f31fe42c4460b84da29e20a8c4e71c3e33740a88c05076612041d58a49183e182a66ec0911c3e3374273896b1cc2068460b4e61812238ec03d80790bda39462c48201182d38ee1d983130b0e0fcc602423d847a17b270fc0910aae2cc42738dd31bfa339c0948a490a362fa63fc8be903592b0e0068ac29bfb174c6fe47dd8022215c3ee4dd3876217442c34d23885e10dc0698472981b127449c4be984560afa5dcc011025212225d7c8f11a4624ca5acc4b112e92d5e20188e0969706ec4534b3b8df6023a101cea304ca087c10149798b9e24fa4a1c76f113914f611d82390a791a762348a608cbf12f406080108a23372476245099506223a1c6c8bb0322229a185c65d06562d62048c09106120c2c0ad42b79daa15c2101ca95057507ae2078a7282ef071c5ec415b9a2205b458b8010818319bc5bb4091812203040bb815b12d6120c2428c1712f604a411581eb1dd219a20f5c3c51d760ec406087a709ea080c34e415b82ee0244060897902b60b7c16e865700d619ac31d83c51caa3bba0adc0c112f2056c2558177058a024418a81eb1c7612e40fe87610f6a00643d585110eba136c2c989430a0107ae06089791d5207ac060897901220fb42c18d510a9a387c31641eb818225e404885090a8205b470f8a5a82ef0244060817713720adc32e81eb12d6120c2428c17007201e403b803700f600f43d581230402289422b82e90cce374c31d863d1c82035c2198e7485d317b475085411aa107ae25582b7018226e40488177071a38ec25c81fd0ec21ed400c8791007601e401b87ab0a221d7432f848705d218ac15d87bf0402160433286d50c7a07ac3a34a078572163232fc75d1aa2159436a87468a230c542ad85590e8e1e94201834b03760ddc399899913c23bc21c6c0c113723a1a174cb570b190ade06089b902b702445bd80910aa6)) (q (ReplayFast.packedGroup 6 0x3cd61df83249e67022404582f6998716a46614f318a2a0ccc14943058da20c1421f84b107493cbe24e88c89e5b127444e4f2b80ea121277ac4e70b52145477a8516980b139c2d48c050a2d379679588de96fb379449244098ce22df21f4c62107d21022795ce79028d3ca61b589be9547106c5514b1d83462c72793cdc111653c960c18b009e47139c2d085150a2e3a3468c464d85521932790ca0303ad3c7e5ae82471b293bd67468ee9962e02142c64ebd873e0e846db83f30cd120060ba8516872f0aa4400414186820fe41cb40d9814a050406c43ad88c6112a089c3ad0226237c73cc66b0ccd38fe6ad87970bf9379646588f1116a295444f4cbd9d6e3b6a5e1c671178516e62dc865a875b0eb446b452d816e37921d6c113075a237c286852d028d306e65e837c875b044c0a383ad08b6237c60d8e3f085d0eb646e8ebd075a044c73c856510d539e646e88d51cf2237c4688593119a100c33485c317462c8a73ccebd11b1306e73c8112875b044c0a383ad0a1a14b475e83ad028e143474a8c1a899313ac2644c1b8a1a16b460d43ad828e044c77a8565075a3b0c296cee9085d0eb677a81470226159476181130aca3a6c74a83ad1c4214b21d6c815075a0db277ac14702263af477a856a9dfb02442174ef598063bd40488331064e1704117822d15f21d0a77ac465085d020e2018249010614aa72fc9750a5538ee0078e5e9837139c28d8e3b0356068c4f783b118362ca403c4c1b8bda306a73cce791dd318ec3334ec9863e23c2762c225044e0a62585cac116162b7a3b0c00d0ec13af60898a1111bd043606982a708d2043274dc45b1cf12bfe57f87829ceb39d474784849d0f00540784e79889e39d60b984829c6f260c71b41138226236a2dfc5bf0342146a6f7c8cf116e1f544454dd991a2083444543ad80fe00541d6812d09110a4e68284850456050c035411382260324149856909ce16a4286851b1b93060c31a87b714060e1e46b88d9114609246f7429382260a4c28685a909ce376428d81a91a0a0b940a1848485270a4c064856702261214241857f075615d431680910cba3b6c12c80ad1b920e1c2bc8e87085d396e1d585869c930ef4762457d9182136c461429382a2044c1498151022639247638ba90af3235446b88cf11a2136c5714293890a260c4a9848307563b6c4aa85790afa04740908bf9001e06fc1494e49890a078c4c18483023a0eac4aa8ebc97d717945f54def9bde228a71bce2700ed37660d38c9e9adb1384271867f0bb233b421f4c1b89ce306a550cecd154201e241dc00f106f003473a42eb876220ea089c1130cce0542110c6af04420baa1c3c48502a60e1a304c00d001e37643ae429384ce3922089c6790193044c0a88dfd022603240a88f1f0a1a24d471b85550aae1822064c11302a2032441b84ab097a12fc25c8e5b0c621ebc4f085550b420a4c77e8d6c9cb705442aa85570a1a182241bc113106e0322728c96b00ed20de0a884e70b9e168472840c9822605446fe815101922de2304c4b909ce173c2d08e9b0b1103260a88f1f022615542ab850d0c1a182425c84bf097a139c2c485871d9a0ecc74d86311cf21ebc00689e103f6396c06488369d37348c41b4dfd8b661c6a60dc589010a146a089cc1b0226054478f8aad05270a4c3068b768527081c2ee82931bf91ea655685dd03fa1ea23c0c3b10f0133363368ccc9cbb106c4a44c1b8226236a40dce2100f11e1643a8efb10c11d8600780110eb9185612d8dfa853b14a414e86b6880b243444e820d82c21fc2089c11315d2101409181510b9e169c2d18591041a305c4a98487097e07f41d986130f0a1d9a309cb0d00f1101608985a30b220834202456d91aa235c26d8ef4880b18c446e82d78f6227d44a788b683c73a6c0d8c4050909044e0a88b790226024410681510b9e19b430982d705ce06c42b68761097a12fc6e9815b1d6e277c03c81e300d6032c21b41e38c2a306c0fd81e28ec30b5c3098113012205442e78983090a3adc3b041b182a219b410682d705ce044c0488563103612f425f8dd30362056c4ef8eef00f2306c0358121019610c40a5846702c9306e0fd8c1a9037044c77782d7012205442e78983090a1d8675e84059cba10da16bc1510cda083416b8563163212ac25f84b91ba618c43d887b70f5e1ee44fa8a2712e627843b88c4d03fa056c3d287910ec200b43ae87110f6a1eac1a58a730596096c6cd84db1a7e14a420d827902ce3b2216bc20d02a218d420287b1182e289c0fe815b097e374c3c8875d0e8e1eac165881a822705445bc811302a219b40a3415b89e60ecc0ad411382a21c6c0a885cf05ae2c3477481231e46081c08984bd097e07f47904b5382562d4c305481b84b6206a791c5890c560b0a790c0111d213c7e08981509c8f12f425f89de880b054416bc5cf04021624149c58b0b06044a106c1510b9e082c16b8091041a3a542b1809102a20a4c0348ee88527173c03582931a4612e4725420d85ae15b4777820d1c8e01aa106c15105ae15b404886310f721dc43db89731dde173c1068ca71dce24f477783710f1a173c2f784371c42392c70a84ab076631343b987ab0e221d843ae84db080935b6006801118fe01cc3d681eb0f490b5e0a885cf05ae082e3068664819339e4064820b1cf209a424280af0956) (q (ReplayFast.packedGroup 6 0x17c002876d0f36045c19280a0872f32ac2fe43258f1e0e5c70f4117839a103c202889f0176058408b87490ea626644f086cb0e020bfc6b1868f0faa03fc07180470d2e19f4271825d0a4e059c5724117913e058405d81cd09ee0c943ad875f12e61b2c17f8116864b28240e684f7113e02ec0b08a0509360c5436d83250f12288407f8087008e1a7c34c8d2d1926133c1098932864b058405d81cd09ee0bfc34f832501fe1ca436186dd144e096c5d88a7115ca0b1c0cb44058f1e1014284875e880b1e3c20287530a131b2c28444058f1e1014214c78914421422202c78f080a103c6b184f705fe3cb424e8161140a24c44408b8b18fa3cd2202c0c10cde176c24e8bed0ecd001620280051195045e50280ff09361a7a002cadd05fe017c20289f716a21d340ee84771412045c002834b03d62f5c77d8b590a550bfe1a78ea8800b103c4fb8d630e9a282424f84f704b6126c002842b016e22d44428d5e822f017c3a68a0915ba27dc5a88117069607ac52e8bd71df614ac25887fc822f077402f8405184202861cb88f0800b2b745d8840f05fe10a419280050e46039c05086cd022d30863628c21113d1a7e023869f0649101602f81dd0c5e3cec2028c0b8f1e3cba35cc34b181510163178f3b03ba1e3c35c85ef00be30a4440880b0e0e10144598d5f0376039c55e44059102202c56e89f716a21b142078405072e23bc7658e6b06962f5c25882ff1cbd30a624e805e90b70c541bd42ff869e0bfc29246b980be1ae461481dc8db7154c68e46b990b618bc79d81dd0f1e1b6c02f86b9093a24c42a98f451e45357e56e81b90376176429546b98c5e3cec0ee805f0f1e1ae236dc6db03ba017c614cc0d17d7102449946db80be07743178f3b0f1e1b6c42dc8c5018219bc2ed8bed19ed1b6e35c8ba50cde3b9235cc6c50a131274202c89d0176101202fc1dd0c5e3cec47c88bb0d72017c38b879b0a121714480878f10b623fc25084a305962fac36d88a7049238145ae46db872e1b6a5f5c82d10ca1fbc47087a399562aa236dc82d10ca1fbc447816119560bda284c6b9120220b43f7878f11fe216c66785f9094634a202fc1dd0d7222ec371870716a227dc56e86db0c5e3cec47c89010f1e216c47f85c50a12229c12482cb11f2017c5f588e115521e8c614869309a20bda614c8e111f23b5c3118e6097d703dc453882d10ca0dc45a58d6103b5017e165805f1d3114263178f3b0ab623e4480861309ce17bc28482a9072e23845ab834b06fa0ddc01f831518c614640b881ca8a13170c209888f04b6309c29185088db707743178f3b11f21b6c4804b738ec612a236dc6b90db622ea3dac4a3094232aa36dc78f10b623fc36d8061114d1b6e3c788ff05961ed425186da90b71644273861317d63d747a347b5848e16645cc478f8cd62d0236dc2cb0942073443287ef09ee1aa436d8add0df62c045d881968d7323ec48080c10cde176c5f68f4683bb1ae446586b9124a1ae40ee890e8cbf0eac0e78e550f69077635c892d0cbe3d9435c885b0f1e0dc40ee48059ace21520eec4db081e3d8c4078885116a09240ee879b100a12c44a28b73099e2d72402c2490322136c2078f63093e20142e28c291abe369679e86a298531dd43bf89e10dd210fc29181d6900b127c12481dd0f36136c2078f631b4a2e3c2fe8597185107760c884db081e3d8c5aa874d0dc61bec6af88051e7e077405d8e8090b73d9432f86b91ed21e3e26d840f1ec6203c44288f10f1e216c25887350eee3cfc4a2485b8696216a7b4cf650cbe1ae41b88f59039a136c2078f63101e221444f80bb02c23da425889450d5a1a5c02380ff0d861ddc79f4f69913e03947b3c7d51aee329232fc65f0d7224ca7b2c6b9120136966d28af28d731ae43178f3b0cd63c5678a86569ec700d401880331b851ae63178f3b0d72232c30989531eba33da35cce350c5e3cec35c8f6192a6184c7ae87669ebf3d743b086138c2609b40958e1c9ebb04a45248f5a8d73197c24e86b89eb701f425f8bb91ca13d66235844b8aca112a5dcc3b317711ae647b86b911f5184e2f382070c2613cc1d9858e8d7323e426d88f3105a21943f789510f8e2d54507818b15ba096c35c84190836176434185250b8a1ac232fc62f1e76197c508c6711659197e32f8e34907709b45ee8db105da02ba32fc0c10cde176c50884bf0cbe20ec3b34f578766082403b4f5583522c7438dc1f503e208d40e545b98b721c6a68ec4e71a392fee45a889f1e9606ec0728bfa9ea719ac4d74f3b9e76236a7a8c12102953cee79d88df097e12f40a3866b1e9f277c7a6c5e70cc93d2e563889e9e8f00340088f469e930034008800f0f492e961548ba49e8f003c3d64c57960209ec0c58c569e8b157c2358b6087970f2c2054f43957a14842224f41842e2c0279fcc931e7b165c0c989949e77379446d4d6d8c4635b26cac0891b293c2e2d88f0a8e8b165c3a248059412201278fc01d1e3d1f4e53987d296b700445ad496992d201aa5c8ce0117213ce653088b68f9b38043e642e987de0ba26cac01d1b29074627881d0952f06ec54b460980221822101c069040536be00b8dae948b005c5224a2b801e28aa79bc4b90905184e2f3861283fb07f44b54c19845e3062588c4f5162116fe27585be88930fc422443d789ca0f5a6eac3091ba9) (ReplayFast.packedGroup 6 0x2b5a11ec3f107ea14d2030c00500b6018410882d5047a04a45068076847b0014316821114e22ebc78a84cd0c760e52030c00500b6001459582d514e22eb42a78541047a0184094883b173601da030c00d0022018211ec7d70bc6081c2c78481076608f44d1406199ee01bc3b38a810032170c3048060975f13346858720975b0b545388005175a13343908ef91a152eb60028b2b14e204a45d3c83b15ca2e6e1d98d109077055c41d42378bc6081c2c78985076600f211ac237046a14da11dc239047614da16aca71000a02045ec83f107ea14d42a782d4971708042d3858896fb019c5f84ae5807600f429c494b86c6252a538c00515ca29c25acc011001e1e3a572c96b090a2b9427784f10f1d2b96316826b1a163a3a538c00515ca29c25a9c25b11811dee48088f1119622d444f877b12492b964b585e113062c3403d4a71800a13b4538896b000a1f7c4c18ae50a9a2d4c01e8b0d0bc6003a5a9cd0307ed2b961b483f70bc63a4a538c97b09da0012522c3591489071629b81c502f23bac56b497b8c5a305c4bd8a558b621972390c5390e4214d2523c3ef07d614d2502c53707e614e24ffcb6b1501268e15e860b04d601e24c2c26d148d260600b8c7892c701a41e3896292d3096c53849658a3208b428a4837921a24ac4778f2711391f7e0f5812912d6292403b41eb80fa01fc5dc4005800a07ac25c8de50fbe117c757845106b61ff430988568ffb01fc7ae47df800a07ac25c8e748fab24cc2c989248f4b1fec41c88710d451e3e01e803908ad1d1e3d687470f4a1d743b9878f0f211ef65e18e3483d738d473781ea8c43188430b823704a91e3e12d8a548ea72e1c0788bac8e9f0b144e6474984d63452205c39f073a0f24205472389b626542828591062a32f2381c55b054a3d520f5c1eb11bd1c066ca84d68d3f3cac228468f8cba0f3c5af451d81761c0a204c30d090507ae00281eb04ca300c5fe8ef90f4d07ae480849d03d508f6117840883d707ac002823d12721a3c316851d08be0e52347c62b0d1e04ac23a89ff05823bdc5a9468f89ea13cc3d3451d8a3a18b412c8b7c8a3b118c1ca862d17fa13d45c380eb025611d422889ff1dee182a11ec0050a3a08f449c465f88be0cf62b28642847b3c5400281eb047a18ac27984f5067a117c5c3812b057a11d65af83ab1ca90cf600281eb047a13d4279804d067a197c31f8b87025627fc20684750d1e114c227860b02ae081c42b465f89ea13cc315865f025627fc20682bd0d1f2d7c32a8eb68cbf2e1c01d80790c76318a11ec62d04d60e5431d863f08be013438d87bf036601942d88eb90f7a2a3c1d8823d03e5147649c82a908c619242b283950c5a2ff427a8b8701d604ac22989ff06d50e56135826d170e0ecc0ad8dbb12a907ae480849d03d6296c136826b0f560ecc27383950a3a121a0f5c1eb0bb716a45b345bf83ce0aea28ec1230b5914263378b80805700ac545440584ca13d410484051c121744007812905823c4454a442982562d4c2148488880b174c1038e08800b18bc79d800504ca10143098bfd1ea63d844a9846f1eb620da237c6131eba003a202c62f1e76001471a826518261012214c3ab152910264c085c0880b292c2d78968864b12fc728431b80ca06ac4b241eb89ce16ac1d5839483bb16a452541d58a36024428b41078c26040e4a98f5d18fd00160028e9f000a07743178f3b0b5234140ad865f16bd00163178f3b000a24b4050c61312a6017e7ae8072800b18bc79d81dd000a028402f8103093a170c0838931018219bc4c285db097e1d9a083c5c30b8a041a0c6c2c71a51041e4648107113a096c42488811016104c0ea88b3049206ec4a28c9300c6063479086fc83ab07341928403069607ac3ad81178e7233fc358410781ca104c7b3410380be12743178f3b03ba001449c80a18b86139c2d480a10b0e162474682010412258a050c5a909ce15640ea8514800b18bc79d81dd022e0284002879b00be0c6c24e834b0f1e103c4598dc10376324444e852b12621e242a98b61018219bc36885db0c8a07ac3b38103020e12ac5d3431b8c5e3cec0ee81170f1e0284002805f093a202c459884911de156418d89310cde3d14155864486371e6c38b8ac1049217f424f84d51d0634a208bc8cb03ba028402f80050f36045c6068beb080617f412488b4822f017c08b8c0c843f0b2c63941178142001402f81dd0c5e3cec5f588b5049223c412d879b081e17f408b84cf17f5045e3cd82490bfa0fe456085910ab211ac08b81d586662d9a08bc9a30a2a14741d0822b043e16fc274860b006d0286050805f03ba18bc79d8c0b119602860ee855b00be00143cd876d0c5e3cec050837103aa11bc18d8b610f1e156c21481168637227c0b08cdb06e2127c24e89390936102428441d58696156c3178f3b080a1e3c5d2866f06361d243a7899913c2356c39c82ff0a562e6c2588efb03aa25d218dc34b081e282424f81170f121cec3688efb0636358c0f584b1072e3b9208bc34b14ba14ac08b829f1735045e26c875b093a045c498439788060e5a202c49f06960dc42ad84050f121cec368831b03d612c4284840918191426442884d101e24cc6558bae880b2214407834b05fe2974295840503d62d645cd440589b21d6c24e8939081224cc08bc4030fbd02863178f3b03ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c6954609810609be4b385df09da1d24309826d099220fc0508bb8821b12f425f894a820f029c137410382c2225207ac66f18a902e66db840a814312f425f801081072c2c33580831ec2020c05084b913261ff430987490992215a050c0b91a3e020c05c8e2f161619bc3098a5b0142041c08684c9039609b41328f4902c6004438e87110daa0d2c00c82cb080603d42ad86b518c6379c31f80e5085e0c541bb8a390e66106c4ac89e1020503d6717810d0c2613243378a5b04da004400c8403020e0d2c13286d502c603d412c84e71502092434f877308d20514720810b0c7a02c463c827b062a3392214caa30d41040e0728d9101ca36d44a48abc817302e42328083161619bc3098749021a040c36a82cb09923d7c039800d0c1200440b1825b007a102c2b289fe82072c2c041866f01721d24086861308ca099434e8b790c5a2ff426c84291ebe01cc006860918fe379c540871d0e2203940dd81030542189c13082630bb2370a081c7050eee36a205cc083017211a43098749021a051408182a91c82058c264c4bd0bca0ec43c0848909e63bfa081cb0b010602e434e87490daa132423480a104b60b2c3a4810d0c2619bc39b876b0b26040c5b588a482070d2c081895315011b560868613064a33dc27984bd0bca1e02264cb0b08d2020c3a4810d028a184c34e866f124e2424718891f118a040c45782a91c82058c25e85e507621e04244812b109d058e0068011006d05160b181450865043603f8f5a8207136c12d8a9b03222bfa05cc083161619bc02680b90c261d240e584c90daa0284309810312a63d747a441038c26040c4a98f5b1bcd040e3098103021a164c3b5c9531ebd04360b084030c261dac1658a31094612844a981fd1eba3d7c00884db005a1c744c8810d0b8a1ddc6d2476b82c2100c2be88c110421f8c42c8991021a170c3bb8501062a0c9427983b3062619a41f8836c864b184c192879119ee04ac4d146d58c26254c7ae800d00220062264c265054a18b4631863b142210ba086c76b0f32336c3da8aa88173020c585866f0992043405080b90daa22a445688a509b6164c5d989568dab0924400869f11721b54473480191121b5444a469f837601040ed86e70e761ae408340b98c2612f425f8f5f18fe379c7a480b915010436026808304ca18b4309874917fa0c94214810d00e510a625e842900f5043663f810d1e9113264938899121223ac48f88af0173136c52e4083961619bc33580b902261324234869d0c920aa446e808313263a6c0808e25066a21aa041c4c90172044c234864905522c2c337866b0d3a23744358d1f11a2235c46c88cd11460d2c0dd86690b86020a264c0b90992116c34f44c9961619ac46e80b9099211944008b791e261212400c4650172044c585866f0096209c75e44c990c6132405c811309ce18b433485e70bca277c24284e7023a049c2d6880104dd132626484e71652254c1b688170e85218e585866f11b202e443186690b86234446b88cd17d62352225c015002e09bc5fe40b9961619bc33584bd097e198405c844b11b909360fd824d047d112e34e846912ba112c68f886a92bb1a74234895d09ce18b421980c701a209bc2d68ecc92bb11a44158a1881732c2c33784b911b219ac25584bd097e198405c8d1f175902e646e88d910c62eb43f3882510ba234446b888b11aa277c0b084db174622dc25089510f8e1f2c5f88bfb16aa27dc34980b901662a140c585011a5a25725d1c46518062e8a5d6c8d111ae2334606888a96f3119450b4b0b975a2c2c535833d16f22fb430987490cce19944a980a1095612e42e1800d1bce3d24008816118fe00642018d5d0eda135a606c1610696100c6138c0b962a135a5fdcec70f8e1bec50688b697e33b1c3e386fb1bc622da5f5c4db12ad2c2e5bc8bad17da3c5430987491616199c3328953014212ac25c85c30ece0034540801119ee041c00c82490daa3d7c4d38f4917b30d2c2018e3e96172eb43a486131e2a2fb45bc82650c5a2ff452d84d90cca254c05085c30ece00345408609161600625d7c46905552eb6333866512a612fc5d3c5e713bd2e8e21784330a6239b25c5cd5114e2162a40dc8151035043654082650c5a296c26c810d14ba379a538cd510126163a535c4691be1069615281a494bb0b4c3138dc09423024c0484a0d859609e219ec465067927f63bb84031ac9269e2ac89a6934712f44fe499197462972169c34b037603941698a9a8bc7178c70c42eb8bc20baa4a5c3690e410ce64c78c79035a01a419c4943948e0c34390483b932220ba16ac5e30b1d071603087fd00c2001416a84b9097a07142a683171076252a2f5c8b3128623ba18bc017001e0da42f583169297018416a8005097a184c00887ff808a00f469741c580c20b5425e8005038a1ffc41dc6130019207e153881e838b13c4135800f0bd607123ffc06105aa12f400286130ef700442768ae48bd317ac03c835917ed0b560308005131225ac16a805b000a1504276896b000a01844c485e90bbe01ba2f4c00500f61ffc4a542d585aa003c00280610bd219a216ac061000a13b457282d51312004216ac5e906c614d2030c00509da018211bcbbb0ef50186538800500c2151c11e823714d63bb211bc00514e201842a3823d14222cac2e68c951716384c0918ba7046e) (ReplayFast.packedGroup 6 0x24304805f066a0c9c0378315012207fe2c888d511ae079609f88da806f017c193806f097e12f425c84671e36255432b80910cc202e4766803680df12fc25e84ed0bbe0fdc037883f07060ada0e4c923147a24aa0d8c4c91eba00320cfc03b0303179c5b140098602017c01d89531306120c24283ab10261dcc5308e951c4234ec21b806b01621e4414181b100ee2ed427a8267033e07fc089836f193e07240c0839b036a07940048e4b0b86235446d89b711ad0a0e01d812905062b0a3c8c07d0c2604b23b9c3010ed6017a21ec55d178d0c0625c8301086e02c402f842f08ce00ec3b94301897e12f425c84ab0076184c2378aad014201140068c7f007a1c743888d2f0c2601cc31887af13c2256402f842f08ce379c5638c2708360c0421e835112911dce3b988da8f03029c17147738c621ee45108dd88c13182478a476b9a7a3532141cc7f0506379a39bc4e50c590ade15b8a6889133b6c0038acc88630c34607436d86b20c4a16bcb890cb90ade27784f100f10a4e2338430835b073457b405f835a00ec02f88da835b017c01d81a18c26054e2648f5d1585020e46688d51646234202fc05f035a2c6202fc1ad01061cdc0d0805f056e054c0d680830226300c149803b05ae1f720a9c07f02a50b5e33c87ce852738dc14942b7834200ec0d6805f01061cdc4a9876b0ee60db431887b10eee1e0415b88eb05ae239c27388171d590b5e2c982d710a5049e0938488856f18c43db8739056d1e06041805f11ad1dce63f8f49001a003c03980110696006420186310f6e1ce41bb831503611dae01d81ad0342017c04181130ed618c43db873905ae39aa3b5cc051d86348a264c5e50762262c2644153930612141b58153137d068602f81a1035a00ec63a41a1810606b4089848509060a4c1d5811d1c6e01ac4aa84f50cba06841628d510c5a09646fd88b680bf1cdc041805f0ed6170c2f28f5d10ae00447948f490c621edc3d7897313c23a8463f405f81061dac2f2805e8ed706b460b81090ec716c476c47378076020c0d686130226179c03e829316c51c061de8376852706c476183370526330a15bc8d111b20d2c20182b685af0c5469141ad807606b416b87a911b50b5e318873701060b5c18a870111991cde25c84ab0f721dc4626808305ae0c543b187010fce1cda3b1c08305ae0c5438088d68e97235c31887b10eee1c8e42988d48e0312fc25e84b90956184c2378cdd01423d240398c7f0e3a1c44380469f84820bda16bc4bd035a020c01d8ccd09720db425f84ab102a348c34f863106da205446e82d70b22374c4ef8a7f00f11a7e309846f001a3d240398c7f19ee1d9c12d871d0e2200b41a5863505961ec43db87af144e25cc4f0827914e6188c3e18529042e059c34f41ad807606b455684a98c26236a137c34b0e6626644f08d5b14e634fc22385c51e0906b60d6826f095212f425f803b0cf2300c7a680a1001a35f2254c03b097212fc25e80830c2611bc050800d1e9201cc63f80190696100c31887b70e720ade5e58d22835b020c25e84bf007609bc33c8f4f097e12f425c84ab0c2611bc050800d1e9201cc63f8cf70ece1c74388802d00320d2c31a825b035a1ebc09d84a11ab6171415b426f84de319c32b865b12aa050c0a48f01090d09be3278c11007612e404184ab084611dc304826f1a460c543b184a9119a18c43db87390f0a1ee43b887b10eee1d2c3f988311212241420184db10a61c8c724837709ae085c1a48a888e9718c43db87390f0a1d2c38044a9907a21d447489070952249a3b1c50d180912a620186310f6e1ee43ce87390ee20ddc68b83470d121d8c3ca84a90b9634ca137c609097212ac041803b0ee60eac3b58473085e10cc41584e71a0a14340a4826e8ed7020c25584b90cc218243b983ab0766235c3c083151aa2139c68285a90a1a145c16281830ed6278c45c4781886e031c068895500d6329c3a14773919a385421b831511ae1dae31887b70e721e143d88a271d8e26d439bc8d10e0318c43d789e10f6e25cc39c834b171a34fc53983771ab6027c31183d51991182633084bf0c2633743a480a105c618b470d85830b5e162c722848688930d2c0728a871b222f5c311841b0b8a332215bcb490d45068627581a10a2d09be4fc806b0cba08ac28b413f9d1618c2086c2a31531020e30480828153248c4648deb1165020e0548bb512ce177c276826f097a12fc041893b06d20fdc28680a7086d02a65da85df09da09bc01d84bd097e01bc09f834d055a02a408642ad8bbe13b415683b306d234bc11c8ddd0c1a1622156c4ed17fe377209fc4bd097e13b42ef806f04de00ec09f82b70e4104fe1b48307089210ba084c663007619e2054c04f002a13bc4a18bf71c2a121c1838431025a02a469182ad08e604fc084431791aa228c73b88b6810712f425f831709ca020c197810c88931124183830d1e2d01be25e84bf00dd1b5613582e28d3f2a8c6ab4429894610a229ecaa911711466380837c835b0b2c6754083897e12f401d84e512ca146408687211a4606b4050898d0386351201dc53d08ca020c2a684ed0bbe259c29a853706b205ec01d80a7086514f6041853d0c1312e45da453d810613b42ef8bb5097a12fc304806f1cca14f46308a710b111826304808312ce177c27684bd097e0c5c03784371c2a)) (q (ReplayFast.packedGroup 6 0x18d43d789e1194a00247a3878d19ee18d43d7825b01ce1ec44f08d6d0cf502e605084bf097a003400780091e8e18c438e8711097231fc25587af13c23294692802d093e277c05c876109ce16a45a0865d16be198472d40b986a2136c24d80b8831303240c44199808a34ba0c4c0a1097e12f40c0c00d001e1ffa064c0c9093a03a2064c0c9001200146ee866b0c2623720bdc4ed0a9e178a0b1c40f0f621ebc37889e109c634946718ca4819303a40648009095612e43098f3b0c621ebc4f087b90ee23134085ce430fce235c468843f0886039c2ec84e304c22b8a064c009021633340a681630682333425c84ab001203a4064863482c713b42f384bd0972325460a82ac825b0024467410b8216048633c8ddc821712a431880e90c26236425c861311a21ebc4f084ed0bce184c25f84bd095634941a08d2f1daa06d411c85890b1e16a41d9862d07ee09a43db8a031146219c6f940e98012184c46740c98f5e27846928e9e8173039c35185d90b2e062455b40ad868e1e8a054c1830e3501be2a88bd280bf2d5c47d405981d2016201dc4ed00e1002601d8b19001100ee25f84bd097212ac01d805f001203242e78ccd00de02a455680a115ae215c3b3800f02c6303c0568de701a6119c0a2810a815b003c0b18ad700e6058431a87b10f721eec3bb87710d26135c1fc839b1c720c5419a876110a61644328869f071502a6037805f14c200ec25c800901923bbc2e78c0301520c9c03c8269019a10cc0568121017102b6574806b049e0e2a054cc030c2612e402f84371c42206c70a85e9086101be037805f06020c9c19a83150076002466684bf097a12e406485cf155a33dc56b800d0ece003c63f80730ec2096c388802d0e3a18d426d813f138a1ec42cd859d031610a4378406f8012017c01d80c91dde173c05681811e3600242e7805f1dde00ec06480ad030233340bd82e706020c9c19a84bf02ca0abc096806f00f2374c2c888d511ae136c0548b7504a206fc1c781f2815302a446d418195d201ac1278618815b05ec01d88db097e017c0048301064e06640b28ccd02f60b9c0c08335097200ec06485cf033e04b4037807909ea02b20cfc05f00120c04666817b05ce0cd418a8eef15d201ac0fd8edf046213640c189c511a9066659c8f1b1e1e01e20c0ceef0c22093c6e9806b00f23c6c0b2812c82f7017c1808327066a0c5425f84bd097212ac01d80090192173c66684770f52184c23781b11ebe0c9456b876718fe01cc388802d0e3a18d426d825b05961ebc3dc813f19d6278c4f0859b0b3a04ec66f818b0d421cfc33e8aa3069e0c12056c2af05ce18c43dc8a211bb202c40a584810b1e2c5c11c8591015a15b2096c12119f504262338d8c8193152406440a9862e02a205cc0f3015d02b60f687bf047d00de4028858801302b408480091c4e3a72004c05f00120cc401b8109015a067c0098e370171042602f8009006e0c9c7528009006e02b4096803b00be0cd4193833102122fbc5da83151586270c5ad412d80be0c9c198810917de0cd403e86130bce01e476682670b8208b428884848213017c01d8edb000e29844aa8bf901aa099c14c829503360ac2056c03700be002419884b9097a12fc0568269019a00342f38b3901e602bc240812100d630cc117822d15f102e6066805f1db6001c59c81651ea22552056c4bf097a00dc02f800906620c9c19a8315007601bc05680b913b62ab205cc05f00120c9c42f8036815b3b6c6018bf8806f04b405c8037015a1794713800c815b02b405c8108825b00ec05680b9030102b605c80370026017c0048335062a00ec2428e3703fa2ce40f180ad014a259c2198393025902e6004831500be0cd425e8037097e0034309817b007602e446d88d90e9623542c988dc817312f425f800d0bce02e20bdc4bd006e12fc00685e70c2612ac009800900be00ec59c80b911b63b1c19a83150c6a1d2c3d88591144e197404882c5025a05ec1c98d4882f71eec34987b90ee2231425a888882872a2c445412d855e236c3a585910cba2b4438d8a668173017c2768967014e10cc1c083910a6900de01b8bef0076017c0048037176a0cc4193812d02863d7403b81e500ca236c05c80d702f502e602f800902863d7401b8bb50076119c3f680b882f70cc40f28113066a0c5431887b10f6e1ddc4b988d702f6170c0ff81b511ba21ac0cc8393086506660cc81f083ff39fc46a41f1855e07c20f2cb13090902e60898335062a119c05c80491d4d05ee65385910e45050e096803b00be002419a8037176a0c9c18a8e2a825b00ec02f8009066a00dc5da8331064e0c54242812d0252047403b811300d6255427a865d1d8e0b14113822b0c5a05ec0a182af03da299a0a1c9ed1e7202c469c412d806e12140048bb500be0cc419a8315007604b4091814303c904b60358763025900de01d8009062a017c19a832700de00dc10284bf097a391c2f3807903fe3b32102c4bf097a184c2378f5f155a01cc3b380190b2604fa01bc03b00be0024193806f097e12f4304803705062e9c18a8335056e10cc193820512aa3b3419f42b79b7a079646a88d70cba16440f24205864e0cd418a842d07260abc46d89df0c621ec451387771d8e059403c820509ea3b342c785910902052c16282b70306268453342b78a0e09e446042838076) (ReplayFast.packedGroup 6 0x151c322828f05020c6c11a8d6b0126005c1cac307191908d611a80691d8a0fa218dc43705fd08d631083c907d2395c11a825485ff1ef4004866f0b720ca2176c547192a13b46fc42d7977600241eb82ff11e5095e5f989028217042c0d18c9a82170b5c12b836505ae095c183810a84af13942a3811304ae0bb2085c3950a8e0b5c18d866f0ce21394592851505da180c08581c71612102419443d785fe2e7218dc2d709ca151c18d83d7065e3bc21cac2d709ca151c55c864505da0c1c5a68a62870b24e448d849312010bb62728c4502250b5e2a384e516522b9212bcb810c0636aa0efc561139d05566d882ed057903ae54a83311b11035e0ab844e81470e1407583ad08de19ac22d864902aa028c02689cf07e6388c5b88d510902077c16b830706ce0cec033806901ae186c05384cb00fa095c29981ee85af114c16b844e83bf077c1ca833b1cae2f9a1cac06700d2035c00981b2870b03ac22d8e23066e0cbc5b88cc3034e067403580cb170d0d6e0ce8cc282ab388c07583ad08de0e14097899f06b619ac4c9839509960554198832711be0dbe5af836f05790e5609783310cd6116c46f83951c350e1607583ad08b6273c097832707e60fdc6cb8385085201945b88b3d14f601f412b8c2b1a2910a61fb861b08b6035c21943f788b60b5e0ab83f6825f116c22440eb88de156c2148d8f08b603ac7118b7101a2031c03583cd06562e1c3a482d681d719ac22d84b108a6113c07580ed00ca255477e806512aa04bc26583ed1e1612a2258c0691ae2388a254c44b1c662e1a214ce230a9e159421484308903344c219443188b610c2237c45b067a3224535854f089310bc21484319b0a264a214c45b07ee01fe03f815714ae365a1fbca7b08650fce2b086711911028e70789b3014610ca1c5c7b31c9a096c49289390df60e2c1658279032222d42b086488717249437d82a9116a064458082c5059624e432d86fb124a0aa445a819116020b2c49c825b04fa02c41c584690dc619c431e89330492100c0eb81b5037624b4276853915ea0d04421438b87161faa1c7c5951cf50e2e480838b093a39bc49c438b86e20684492893316aa24045a8874d110a2134407840306fe0e2c65889970b2a165c311849f0a5a10aa1c5c74d16aa2214426880f0322064c1c585010c46127c215849b0a590e2e37d8885101e16442c989391926197434c82c512d2010a1c3cadd13ee11221c0c73313c21f921b7c26d0da90da60c885931b450d1621184691b66290219fc3450692251a194ccf318dd0c962a78644862f055c180431386b20ca41cd43058c560c4a180c4c7001213320a8c00902a10bfe208840f12050b9e318893481b7097c06d42dd81aa10ca15bca5b01aa308c156c32f086d0a0e0dd897e849f0aa4705423f987a018603088de8463122c48042058c4e098c13085d9088907fe480890f1482388c286864883fb099414a8b3301aa08b403541fb816207cc07c8d770d4d07ce48d8061019a2cac02d84ef0f4d07c627385a91dea07c41f9852f0bda05cc58b41f189ce161c2c4830d02e63a342a2851b1bf21fe201cc44f08a6130426180ab0072215c2f3850e836317942ef836a8343240476489248313139c6d541798b4e212c30c40a1802238ea00cc5451b55002600480a100322ed400241538a9e2ae2093c30d06d1028609380a111b5049e05081a08227139429f853481930fac24140a192a607c400c80c902a605e40898009175206c405084e70311028600c800901922ea40508153033e07cc79b89e70766037c07681270c6a1ee45108dee83e705e400c80c91752170c0a9834103e5049e7568c030afe049c3c741f391aa272446b41b18aea120a0cfc00d16b1054e60b85b104020b74305895f13721e3a064c15300123cec00480c902a6051a0bcc019176904b60bc81c6819303240a988d0819300640a980090192177c089812d09ce16a40c4ccc31e623bd2096c0c90bbe00240a9812d033e11dc31887af13c21ee43d8885d11ae06c40c441eb90ce0e1a0a9c0a102a607ac0f8c01902b319a40ac866683d7028400c81f112a619a463f81eb025229244bd80770b0226120f8c01903e2139c4bd41f1819217942e181f10c621ec43db87af12e6278400c80a1176a07ec0f982ff13a228240068011001e1d840d8871d09b62a9c73f41fb80e607ce0f58129149201dc60b84751e0507c60508019001203242f287df1e8d06fe0df86a083db13c441741b186a206c20f2c25b15c5078e01a80310bee20c20dfc6ad0cfa039c40841b1896234920cfc0350062307441840a18032002405089890009042e272896c8143179c5d4861301422342074c5230541028600c80a10bba19a2050c0a1003231d2050c0a10032184c08980e900fa02042f384e70b522f7c76f8ca115421212074c61310ba11dc00480a101d2184c79d88d7081e18c43d789e11ac61ec43dc810b0962062634486b10e822744504840f0876235426d849b0af2006c130870f0bb20c64182410b801210ec05080e91e7618c43d789e10215032600c86688143262400cc009097a12fc06480a1008a0034007803d003234bc00240b98a8213943904019897e12f4064800f014200340048e91019212f425f818900e62ab400484bd097e3d1c25c8c7f001e0284006871d0e2200b425580b90032))) (q (q (ReplayFast.packedGroup 6 0xf1e2c4858f078e0ed21f4c2650576079c10482990c5a13cc03b80a505790f9e5078a371be50d9e21f8445095a2fca147c28f086508f61b3823d1b2d07fe0ff8c24801f09245ae8591001d0f5e1eb890086df1594030890108ca19241a680611202119415488df085e10cc19883271a1a0dba1ebc00518750186211848b00c2246a1a6c01111bd0bfe51a8667172e0a1e261800c84a7032c03b4251930625ac03b422d89c232020d5c3350879053e0a7814a830b114c143844e82ef145c28a81ab066e01aa03dc4e50e6e2ca403d40d782ee003203dc0d700f5051e27685df045a34ba02cc4ed078e267402c41199c021fea03dc2671ce101e6276800d1286374203bc07700f601e400640598aea14d201ec8df007a168c49c85911c9a1ec44fa848f1236169432982cb1dce232a01ec03d0a961734276861711be0f5c2e6854b007a1864129806b023224e449b82510482185c27685890b0e0f8c43f800d023618d43dd8693028e0af4162814905ee058424e889f1202119c02c84391eae37520a3c4ed0b9a161c2c4826d1eae051a08cc5cd0a9600f430c825309da16241778b2d030900f62a585cd09da19cc2d185890b0e0bbc29a81c1061a00f408c80690422061208cc54b0ce6168c27685cd0b12161c177853503820d34523800d023201ac17f88de82330c3401e806700ca04644ce818508ea12141368bdc87af0f0c2c3411d823a121a0a3c4ed028d0f3609e8744879322840dd89c686370d7460a42ef89da361a175c00912050b8e2768b0685bb2454247893082db35442418d11060205b41e682ea8273385470b84868007062c00187f504f204e4629422d830a163a016c4c3098200b2101c03100662af20eec55d147d06e6501873915962f8c1bd40d98be60bda05cc327085d00460ee8010802701a424440118022004c13282db141602941018b84802302e413282db149600440dc829501b20b042bd862c837307740088a4b04ca0b6c15281b91dc2019c032822d0c5906e60f38baa8023292c0088a4b05ba2552008c01105b618fc2d781fc8333225c4938ab511d106062178433079a1c7a05cc26505b60a9c14a80cf12aa292a04ac45b06be15345a7807387ce102a008c2db0cb5003e04a8cb319390036673800f0022003401e802d033201ca016cce701722b0c31b87b10022003c006800907e6289c008800f001a06043ae80b9158600b454081b919ee096c31b819104f21edc50181bb05de075a0dcca2b001a0044007831a830300244378011001e00340c083c8833f16a42738d1a830306041eb876683131ebc4ac81bb0f6e25cc2938625054214ac0dc8ce283030044006800f05c6296a050c54509ca14e2022c7cd0de100b6016876707ae339a016cce7005a31fc05c8ac3001e0044006803d10ae277c31a87b90ee20fa43d689eb133e067c6f38f49095605845298b3f014100b6008800f001a01143d5802d13be33dc008800f001a2fe4525402d99ce06046738011001e003412d80b91586002443784170e3a1c4401686350f621ebc378895913c2138427184b3128a19fc0738f42808b02e45618ce70c621ebc4f0800910de003c008800d007a1c74388802d008a34bc03984b30d5a062416682cf092e1a820c4c00d001e004405c8ac319ce002443786310f6227d4513844919ee1c7438887c30932125c2c886a11692167405087610aae0622224c71d0e22096c165894f0932125c13c82170d4110a6259841706960a2458f440984b625020c0c18100e502e6008800f001a339c00480b90602393c73c87aa87e7211c3b343db8ec6305a0c0c011030102e6007800d002200f46ed83f308be118c21483db081202e42a787471b9620ea1edc00f002200346ed83db0f5910a61f9800f001a00446ed87ad0c820f6e1ed800d001e1dea204c00f002200346ed83db0f590fce0078011001a2e1a1edc00507b50fa6673800907b50f9652e86231b810f5e0048e4e8793122c3d643958a8e325218dca4b0e850bfe0328201151d06360c682f6852f0a5c32342ed855237c414bca5f0c910a260738975192e14a2143c44d02ae1c8206bc26714de342c06b428189ca318411aca430a7108b63158a951d461c7c2bd82c0844b21b4004888483e70e0435c41ed89da2caa0a3cc950b9a26742c340f3984a24e2049c547012632541b282ec8127024c1528a930a8e273c0798469065207140a340f3812614241528a9301e607b40f981fb838a0ca20f9c1a51272123c0f9891b1ce610da0f6c0930a12237a079c0f30a8e024c28482a5152624e424e890116f2013443988df098a099431684ef14b22f6a049c10b0a8e0bfc5e18093001203d43378b6118020a9c6448171001218bc25184a1091e2da441a87f7122221b444988ab120601040b080e501fa1b0c36389f50e7233bc58186a282e32274459891911de24340b08b1b008203946bc410f8d9603f2049c2ff0126151c2178ed305da13bc1ca409385fe024c08784690846290444f834502c2237c0fd8a1a821f0bfc22d84650a8e042c0b8801709de3234183810e82e313b45df8e7d02e2089411683e51919024e17f846508b6042c2a380930c7e08d41488287045620bc0f68e7d002e2efa11ac4ed0a8e0bfc049863f021620cc11a82890c5908d614b8dcd04ce10dc646830715c9024e17f84650216) (ReplayFast.packedGroup 6 0x322423488d103e6222a0f5c8df00120a5c23284cd1116178c34688b710ce07ac30486e10cb6289c5b745e38bc6237a266c8df0012234c26685ab8cd6089a266c29711be119432380f70012234c15589af044d0b960dd85aa840b08141504297800a30fa048c09111a60aa414b88df0cd633a4264429781221822113c48f11b907d646687e511a102461548009000a182c234829708d2272c15484cd085e10cc50c895504560b940488227198607d40248d508c171a7400245218c4a148415046098fb22372213c18b084e36622fbc3d30d5917b625482988bd3165c0c78cb08bc719ac2f0c8dd0bbb00243ec415d96ba057469445d188be285c025854d06be01ca2d6c597058e064c6d044278c46189c21341778b5a05da2dcc66b0cc916ae26d84c68b4f100c498459b9d761a8a01cc009007114f63128dc68727136c1c94079802e01e20a3c5df028d00ee2ef803a85c7173417141318bbe2b62066c009188d01de0668076823f047c03b4125824a01da063c0c700ed03160628076825704ac03b40a7814e01da055c0ab00ed02960528076812f025c03b4015802a04c21b5c9390b863b42173c5a904d223fc2d4853918d909a62d485a104d224d417389310b220dac22e8459097e19e447784030c721edc3dc879d0ee22aac30f893886d70b9c29c85ab0b52139c2178335065e24e4316803906d6130462543ad979a2aaa173c5a90a720ab4134890d075a227448c84170d2a0b9a1d6c5a904d224d429c82ad1232243420b85ad0c721ebc4f08ecb06520344233869085bb14f431b42ad923212b448642698b5214e419482678362156c29c85ab0b42139c68f8267075a116c217832f086211343168ded0071099e0d886b51a3e099c29c85ad026616a42d082dd16fe09a43fb886d117e2464489883511ca224c1658161070e1c5c3b684a105ee336c6554269882e12b413489f70eda166c15688ee8b3712b420184d7091e12fa205c40b11bd06c62d481b104ce16842c8859b1266232c49c894f0f921e74224459b8b4206c41c2c5a90a720e1433a89a6836314e42d481b1065115e6582844e805b00b433344bf82c22272221ca7311c906c613385ad03622034232833518b60aaa0d8c5390b56139c221862d08b610bc218832f0156376c01c817f133a06c42c744438b4216a42d6853904ce110c23489ca888716445bf84bf106e110c25f8837055a12b445589131b82224a221cd55097e09a43ab875b13ea1e744a784b911410ab624788e484d33b742218a7301ca2232133ca5b04ce09a403b85ad0af20354156458188ca0ca22bfcb2917fa01da2bcc5a90a720ca2038c5e300e114e629c800911bd14e62d68123090e0ecc136ca5b04d709ac1364071801a17840384223895a14e20a3c4ed0446051a2b6c72b06a914f63db87af031225cc4ac89e11536188c3128dc7168e1ac229cc915001224ca297cd510a5d14ce04885311ad514be2988d6b0b0d14b612d84db1909143e0dd8e028997143c265893281d709940758dc48a4711ac1f9451180c61be4121450f9262143c78a88d88a1f19ac49944cd88d210cc0688be0867326ac5d2854109ca32b4234868b067231a41e844cb8012123c48a4281802e0d94140444d814619d4644424f88d2093a1fac3f51465112645a8c5f11e10f3e1b28bf684570524115829105c90da6154832486b71d6426b42e992a20b2c1b487c683e317942f3800c83d319ac19440f183d239bc27385a9065a1504078800503e2319c335863b033f0ba42d484e702e6067c6c1858685d3113c22981571812132c1f6858683e303c41968e6f002226bc335863b03e2296c227845304d23832078c32d0b5239bc6338a5b0cd6388c2a084e7065e10c40558ddb02fe03c42c6858900fa0ba2196c1e919860cb41ad845b14b605d43c0843286b7139c2d4851519863bd474680111a3107a62ad81e9065b13a42d48cc30a2a0cb4184844c8423005c00a845f06ae113c22981570ea507a62ad821101463bd40e080a31cde00142ad8ba108be139c2d48cc30a2a07a47748333133a01ca108c4e70ab608441ad80768383028c27284cd04220f3c03b8daf0382266a1e7c4cd0022028c2ad84e5002e0d945fb83f509ca11242d4832d14da258c1e744cd89ca156c05184cd18c20fd477a44cd8146156c1af8ef48993122c46744c786962cd453944c58dd218a225fc6270c46105c47288ab11260b4c48944bd921e105c48d40af815e01da1fac45f0a9a0d7c4a683f5030912e6124853c846b08d429a447584ce11d225acc4104530024465401989ca0a940d4801903ea08a40d489d280e701cc22744b18ab62ae2254c26704d201da1b1c24905050ce62728c790c8a0aac654828106720d8c732448987ea0c0223ac26504d227bc184807688df139c2d08c64889b139c2ed8ee8889315042ed8ef4887b153c1d6426d84da01da0d3c01709e22efa065c5150a2e0cdc19781a7033a01ac03b80cb086510e66ea83ef0b11102e49284e70e92296c1368077065e145464c85ad12723c1c61243f38c92191c2af8674818703f407f809901850f465028539177e39944c043cd8ba2174c00640db8c6a1ec451389d10176165c06d88030eca189c1e640db81761fd427f80db04fe04f46eb43938b8a0f442fc438984ca0b02182c2a903de01341c483930609)) (q (ReplayFast.packedGroup 6 0x35c0308271034208dc61e8e35038a16ac00241a1916a035c44f88f1008206840e789391cde16a4499826f02c21cf436586e90d2603fc532827718e5073e0d084e7116a035c44f827111e2010403081cf0b2209bc39e86e905a615041e88517036a2ac2137c0d7113e23c4030890f116a0c2c49984030d7209bc64e430b916a23c406b889f00820184196890e839f193c0d088b511e2035c44f804100c2243c0e7873b06160cb6122885b0db50c2e499840301e61ae464e853904df182449641cf8c9e0684273827111e21e840e7893301e62aac29c85c314f207520e7c1a109ce22d406b889f04e2018447885a108de1fe42c485cd05a5068647888b501ae227c030890f124a06440d081cf05a622d40c880d7113e23c4020806109da151c31682ef04b206d40ec86df12b212e2122c34106960e5449641cf92720104442880f109a24cc20180f30106073c39d86b906fe0df44968315068213b440a8404839f164c0c8877d0f421bfc3e8850316da0914251862509be0c74352827d01661a0a0d8c8f1116a18ec22441a19cde24cc532819f8ad61b9a06bc8f1047e11a434e88cb033e39bc49c88df01ae13dc1c587c70596194c2c880f302b610cc21780c7039e0cea06bc23f033e249434e88cb116a01847378939121e23c433d84e70b4211bc49681830ff206ec1a580d7011d067e11f869d119622d4234806111e2243c442880f1266100c124819f125a06ec1a58111124a139c0d881a10a36075418a8c3504de0dda0ffc32f04d9068645a824903061fe40eb85890dc6170c3cd8c90833f08fc34e88cb08d213b433d84f70c52020c2028145886610bc06880f192aa0c2a06bc5890f0e1bf2030c04f01e20184480869d1196118c45a81a1127239bc499824901ae24b4088892519320cb477e819e822306ec0c8852d197d035e04184ed08c63c5475a874906ca365c4f5823502ae18f40a280d702221f5c06889548343237c0d080f100c2240434e88cb08c607fc27282811d6907fe32784630c52151c3e28620834303c403089010d3a232c45a846311e224b40d089250322136c29686e10f06143c58782cb06e627320d0c0f100c2240421d81ff1c462dc40808430833f0cb42a084e70b5239bc0cf40f187ee22d40788e6f1c6903c644f890111e22214407884d1266100c71a80f1124a06843b78c9d0e6a2d443bb879b0bd232d4648468b94a624ca1fbc45b0d16365c1fb84528d1722d444f88f100820d04478889f1c462dc418a80b106f61cf43658a4c886b116c6cb845302ae10d2169c2d3125919ee4928541081519c6063843285a7243c33886230c4e0b4a338c90f01ca0d2c0dd8a871b861d7c312870d09710fbe2c4858d07de0ed232ccaab1265190607189468c7715ac3d04609862a09a22eec2c518e50c06040807d060226222dec75b0f3a2d74459824f065116664718ab5112115be5b48ab5112515ae02081610806288439d80ff1afe32722b4c90f097a30d41ad44b99506243a202c26b0c590f9600483288793099439b4245848a166455442818a820a02134c54118b108a6773840507561694243815b025507ae135873681eb13ac0f5406992ee09fa02ec0690b7a0172060c8cb045222fc1f288c9114203d4463856b1186012c44480c10b86122c45d86370f6e1ebc3dd879d13c22c6c45e86650cda12e41348459118215a40398341079103064ad81bb0182319c4db88c0818306ec42c87e30cda18d43db87af0f76062432c879d12e6256445e8625097214ac06082a084d309a463384e70cda16243fc802719860cd42b743e5891e0f922b5c3e50aa60f9407a88c7111215ac45e80e514521a9a2b5c64f07ca03d44638889114221643f188210ad6231412488cb0c6a1edc3dd879d14061a4c54584b90bba12440db8d2907822d722eec35f030e06d469744b99112231442c87e3117212e41e084910bb915ae465866d1bb90f9611488be81eb0aac1f280f5117a232c00488bf0ad6116c4ad456b801222fc323866b0aa503d6444856b1172232c00480f5117e231420b84ad0c1115ae2a688230c8a22ec465849d0cd623221f2c3e5000a30e21f2c2ab07ca119432388cb001219ac45f8553891e23221f2c8a10556154c461888911720f9445e845b0c92191c2b5866f1195154e46181bb111221643f18821101a22e402083e5117a116c21789f30862154c06f88c515961b7c4ac8a970542098c130833e8c5324e44928629126510d653d8e87067610d2314c2e9116918862768eb48c3f052415f40c181be26c2016c66f018200b21abc357064e0422143c4c1050d0fc62348a2e81930fc4064461b8a8a054230bc4db0eee27d43788a0f04e6194a309c4fd1bed18462348e888107020c46f4609880605841ad408381060024469848f1c0e23722f1c465189d1776020824902c21b2c374869301fe29945458e8304ee19440db45ab8a823bd21fac54d07e906e602084e5140606e46358a64899b156451f408391be002446985ab010600244698c67044d0a5e2ee88de83d713a403b4091962a1f92041c8df0012234c2d581eb11be002414b808301461822041c29711be07ac19e88cd0122235c00488d311a23aac20b834b088a1d6c4b98afb010507ae46f800911a607ac737822683d7228c46f800911a60a5c46b88d903d623342b585ab0c86) (q (ReplayFast.packedGroup 6 0x2212078c4ed0b9a168c049c5890c3205e411982548017002c43e854710f2014c02a806d00a2024c3d281cd018a00dc371879b01e2220442e81179e2a03ce335805a81e3022c0468d74818b03c44b3400b8c661edc5018093039a00dc65c8183001603c414c82c5018903c6132885c818b18cc50f8f32801732e404981cd006e014c02a806d00a21e944b384a90162021c04486370f621ee43bb89d1144203fc42880d310ca002c2c884ff085610440ad886c8017022c046800b10c2152406288788197022416280d8812715042a188610a7e21e443e84ed0116021c04686370f6e1e74501873919720dfc0c183151726146a03cc00f00b7018402d8079126608fc049824f0a9e38a433d8643113e113427b867502c20dbc47884030ad210bc6a88480812708fc02d8061012624942ad826709ce032a049c093125a08fc03c805b00c2073427b84db01e60dbc4788117085e354424184871432301c091898b01e204aa08bc90f069624cc201884d110a246c25e8c3504521f9459b81610eb6171408b40f380f224cc49c8593125a136c049890f047e016c030842f062a14043be8a210e762cbc47880f30cea192a079c23f00b610cc058890f041a227a049c92d047e01e4499805b00c21134051855b0aca24e449288f10b26136c049842f0a662bac2e189fc8127018411f80a301e501e67378e351cde03cc46f805b00c239bc03c82ed113d01e602d843300c2016c07b81df0e92343412884870766160c202405b80c208fc211846908ca290444f88f1034a153c03c88cb012639bc49c8c2511be016c12882ef048a12ac6ef4093847e11a444f8161034a1194478845b00c224cc20184ed012618fc2b4862d034224e40e7816d11be10dc20283b30271068678a897c81270694030817b047e11944788933080611a444f8079119605842a7804d0846290422d832518c619d40da80e50ad22af446f870b0ec6305c3b8823480f301840d2854f0126054c33a817b09da004431680790341069611f8469034a08144654229923630d43f28b150d1506961a6823f08d2227c0b0892d08ca23c42118a4100c2203c4428939091e246c1148933070e237c3b681a5182e08d6255868a845324e4247891b0452237a03cc4a90766344403c4205925a227c40788850846116c2328345148223c40ea87690e261bdc3608733040a0584047893911be39bc34584ab07b630d2102c34b113e203c426888502c22a345428cdb128a1a041ff870083ab0d2c072895913c22af45438d9109a639720e7cd4b0ab613dc20541c589b624120d6c845100e251a0d4c4e71d61054610b8cc102a10656247822482ef123c436415189f635ea09ec2fd196d04361988dfa818b18c44e085fe801f3c6400788f1018a04f449286bf124a24e449b86310f6227d4247891b021a253c4658e35086e3a5407a8176827b24cc78c800f018a24dc09e86350f7228843d789e10f6e1e743d889f5127238d40a884a10946127418a88f1110a203c49e889f1a7610dc0b0890f01622c0c07f86a50d361c9c023832316ba133c696413d927224dc31a87b113ea237c3bb8885101e0544280850704e2099426f81830ca60b1409e82151c6a12840d68e5282a3277446540c5801e3c6449989390b26249427388f1018a38d2086c54302a1031649c8593124a164467a8a3f02a203ca007cf19126e24cc0ca8925018a164427381c51196043427385910c621edc39c8a030f3a100c0c181a9116a0924648800f03ae170c44f81b501e638d406984e706e2161c1d884371b1e399418a850d121e0ddc29d834b1259071649b86310f62289c49c82cb1e4a04360ea80f2818b24dc78c86310f6227d449c8e85032a249449b8f19126618c43db879d06e2112449c848f1236186c46f8265035207141518285021a2c7427480c4838b24dc78c89330c621edc3ce893915521ee43b88885101e213444f81610d16128c25083d31955065649b8f19126618c43d889f51272100c3db879d0b2619646d38aa9048e065418e87b90ee22214407884d0ca604f417a86a10bee1a2a0cac5930c621edc39c87b113ea1ddc1bb850110a6141c1ee84df0b96253c0ca86dd0f2906c6315825912e104760a4811d076602ba088c0d714b5021604280811ba903262738cc30b521fe428a84390b19018603080c90ab2044427381b10a2a0ccc2ed80828363018406483851cde044606480611a3e38d2064c0610192232c0d8823f08ca0444737855f12720b2c492892d09b622d40c8808f139a1bf418a8a0312e6143c587803f06820e72088c061047e119449281b1125a22d406488cb1266092408841b180c21534276862d01061d241358359046905761ac826a81930324030854d12ce035e52284a88193032413288de8193237c1eb80610192117c00883f3051e0fa2064c0610192035c008808281af0a9c29140c9921e22d4496892500c22214407884d0096227c0d0834d1272237c06b89330192101c54a8ebe8193157c00284651c7203241cf40d781ca06ec124859301ae0f9c3cb8713031e05720d0cc2511be004449c40d792b2278410240618342232c06b889f11e2018445a81c503620b4c27285411c6a0adc0bb41b1838a24e40d088cb01ae227c4928e35039e024c49985930361073e03088b501ae227c16988f0838b06841a688ca8343) (ReplayFast.packedGroup 6 0x54e0168684827300b433f410f805a1a0a085c02d0cf903ee0168005128903c601680050d6102ee002802d0d59024601680050d11023600286a880af001402b4089800a1a92043c0050d0101c600286a080db00142da4055800a25d201ac005129100ce002802d06960b72018c55109da01c2017cf1d08a100b6017884513ca00b441e803300621752017c02f13c201540368830805f1b0401a882900aa20c4016883d006600c40178819103e208412d82a10e161b44036c0310d4e03c2017c02f0062320a01ac84d00da0dc402a8831006200d40048835082e12b422080890eb501b60368055106200b441e802f006200d4420884d001219bc41a83f1082e12b440c8441021e1d7a036c055106200bc01a882d00da021c41c406d905a01b44208e6f093a2122036c5ef005a20f4046881900aa0ce4418882d005e00d4201806d06f20c5413480910b5219d2048c02d107a01540468819067200240f4408d86e203dc0268055106220b4207802d107a023441c8541012220840858019108220740dc875b1ac50246207802f006202ec07d86c113c2358a046c055106220b40178035010f0c7c1bd806d8e6627840364055805a20f40178031006a021c41c808d195e20a4048881900aa20b418f837b0e7a043e3658c8280ab024440c8055103a00b441e808d195e20a4019802f08b628bc420819f159501560488819005a20f40468033005e00c40a9854f1042322402a882c812300b441e808d010e20e4019802f0062118c577882104b6043c048881c821f153c3264091832227a2046c02d107a00cc0178031011a39bc42084ed0c5a0964048843d103a2b2c51182a0812302347378841005a20f427683f5005e00c440c816118a2043c39e408d811a2104337884c811b21242f780910ce9021e016883d0a821394019802f010e212473781c110822074140808d195e32244c7818318a226b40ec408d810e02344244087810e20d409c882104061c145138493158a33644164139805a20f41e4882481e3021c41a40898e72314202ac25b0a3900b60448033006a00b426d883902da14ac2e18665109900b601681391d7500b675d816d10721e2439d8055106203c4044802f006a2084016865f054a20a44f88ccb105900b675d878b103a015441880f10dd200cc017802c82db1e2c3748055106203c40448033005e04e441084b1103a00b65658841005a213209cc78b0e1a080a078c845109a18c40448033006a1edc4b98afb0a55032e4d48aca811300cc018803501121edc3d7897312b20a84312852881931164348408981123382062c6af04120882044c84d001219ac044883481230024247883480ab021c41a80550113123c424405580aa2114044808d8cd62132044c087106a105c0198031006a319c41c84db1b85015602a808780122132036c43b03c5015641a84171452358a029c2bd02362f82028c2090402049408d83a900d5007600e85df049e16e41f240478996243415688ef0b4e16f421f401d8a9e13b42ef85b902f614dc00e81b50a6a0d04004804700a2243448c803711922cac0414051808e153c2ef84ed0a6a0d0429b81b502f60074004848f1206020c0288b2b117d01465db8bc8808f177c2dc80091126123c44e4037895a2f2200ec28717690046002801d1a86011a005c005003a00bc3514005844a0014064886901120234008400590a200140058881091e0314043887d10da182c42c84691a8e002c44082cb1e6628b4562400b844a0014064886900a601b40288055018a142c043887d00162154442866b067a218404880368193021c43e800b10aa00140518195110100160628087000a21f2062c00b10aa021c43e854f011202344428225032a2204335836910a2031464488690023004420b835a811710dc19b832f000e17b2043c635044a221404387b90ee2313424784ab0e2a2202043c8790116023431987b70f7222143ce87710bfa170c33484ab1899018608f806a806f12b46264011895a0892005c00b10fa18c43db8a030021002e0058037000b0014062886c806f089403080c910c2014c036805100aa002c285803710d20e043c2403788d2032443081951102021c046803719ae0df418a83411c4a114c08086470cd62212030c0c910c2014c036805100aa002c2858195110239bc43c8087011221440f9886908b610bc03084310e7a037c08740c9832a220444280c90b8616e2064c19511022214335822500a601b402880550016142c73788791ad21e6c56e80c915c21e92064c9a7018b122c43240619b02335a01bc73d0dd20046029806d00a201540058ec10a15002e06280111102022c036805500a20234029806110f2002c3d285930bfe2164005879b0dc6359a005c0370022220400584ed0a2e14e40bb406180c2002c27681cd05de08ec09640618b9a13b40308aed10b901860058c95130e0c34135885c806f060c008888110b2022c04482cb05ee2cec38b4011802221c4276800b0b5200dc5258cc30b52145477483c51db500de0e6800b002221c401b8c6709da16a466180c90ff200242c485cd0ced00de633866b00c1004609c887d006e004442e403781e221e427b81cd0116023401b8a030dc61c643cd80ca827303c443c808b011a18cc3db87bb0f3a1a4c065c5ff1ad21644065865c81e3002c0e680f10cda))))) (q (q (q (ReplayFast.packedGroup 6 0x7c20c2c46909ce18b446e8cd104d505c623488ef1262011c4958009000a24343f2875b0e723604597404787ca011c23484ed0bbe14bc217407b83de22cc004889d097e01ec023832880f723bc49885a70012001449581f3065224341a28e230d8e0c545de404783de22cc47785a700f615042728009000a05c448683d118ee0c54023889d193a1d5439940478a8213940b881ef00f60f4463b832f066606d4477890d0012001420b82ad116624c42d388c910160ad412485170b222aa402385bd0f361e841a186a70dc61dc407381d71a2e123414241718a82139422d823d030a0d9475a808280f707bc00483e50d3a01ec0b841ef80120ca410f88dc83d313a41848514817b02dc05e82d283730d843cf41a18b8628f20cfc90d121e123c17540f383222762062c2cb04fe367c0588af50a0900ae1668e830f85006662e800580b600ac48c866b0cb60cfc48a80051156092402d802b123219ac00c8911058a03142c885af000e22fc0c88da30f362bf2062c05b00562a4448c402b8c9e00ac19440a389ea0312015c00511560064488833f122a0ba445f869d000a22ac00c8911067e245417488bf0492164c3fb88930146170c0798b5d08020ff401582cd059e0ada015c02b0ca503ce2c9879913ea194c04182c504ca2c3415d8bfd0afe01dc100834c814709245cc8083058a09945fe82bd057626e40528201170900b61648176800b001407980051e2a020a002c32900b60014449860f0ac2245400c8911049e244c26d82a9033e29ac33589190b2600b44ab8aab12061e6c3bc8e22805b0014449860f0ac2245400c891114d619ac48c859309461284154819f0806093c4898f59039a1fdc2e185c5005a240c1a580bb04421a5c5548043183500b67118b71086214bc298887a800b0064488862f0fee03dc051833d11ca06e44898005054a2e044f88647122a240c201834b00b607a40f785c30b8a26bc48c86630956068451d856f02c21db41b48b5513ee106474b802d088d06863c18add0eee1e6c4ca81a1041e2aa20f7c91500322fac48841e9803224442c885930cae2462002c019117e2444051833d11ca06e448980f703de2454097890302c2136c07b87f717e600143ba87690d823cf47248cdb151a07a20f7c1b91226006448880a3067a239407b87f71cde158448c8c890942128c481825702c200143e087690d822c0c66d81e9801603f2051c0a3117e2de407b81b903d204bc48141e98032244405188bf054a067c0dc89130fee03cc48c84a109463094284891502c209142c9876d0f36336c1108aa88147028c0dc89128147028c00c891103de245402d866b1232128425182cb02c2240c07b87f704ae07a438b879b05ee091c11081770b8a35ca0f4cb550d8a27dc79e80fd09a6002a051c0a31c46246418a81b9122607a448a81ef8cde016a0f4c0191222164c73388528373007402d419f8c5e23945b48b9e803300644728d1f03d100660f788bf06e207a434e804d00321c0c1b7805b0cde245400c891303de22fc0f4869d112622ac02082490376067c0ed401980b607bc45f81e90d3a224c1b8804d06de19bc48a8541003222ac02081b90d8e320c03d8256843f139c2ad801d04ce1454197840483d30dbc0f4805a83df07bc449836f00b619ac194846919a209b404141ef86de016c33589190cde24543fb80f702c2127447a837b1206095c0f782d1129e128c25084e702ee164404384cd02da03ec47284d7068e1db44fb8db483df016c0b0825b06de19ac48c82cb0cde24543e387cb0d8a1bec383869301fa2c04150821f05ee00fc0c181b5115609042ad81ee86f7016c1b7866b1232127447a845b06f61f1c37d8d4715890dee22d894f09ce16442178b7119a218b419b83ef02fe029a1b7c05b1bba0dbc1bcc6650bce0dce143866686df199c489890318ce246425586650b86173c48a836f11ca0d2c2018bd91ab6092412387690e66128428c436f934e33c21b4cc0b14e50d362738b84853b189c4cc89e1053901fe03f8430868b2dc471180b11d9e10c219fcb7b00b50cee2608960867301dc219407b8d3a116c03d4333810201f44a5432d93962552111c22312110c96197826a80bb151402e4157917e2eac469411d973604a4242826b02ae344409482bd1b620eac524811d00d50c7617c8076861704ac24342fd921624dc2568009122d0bd623f81df09220222177cbb1034a28f20e0c7af12b20704078429d853a1112176c44312250b765e288f8838b071448342d3821601c20eac8830a09001600281d4835b00140d64151800a0542016c02d000a190215bc005005a1a8a147c02d000a1cba06dc02d000a036a144c005071d000e0028002850b00140168cd2850300b4002833e831300140c44277800a00b4214426f800a00b4716418d805a0632134c005005a0a2212ac02d000a375a122c005070d058e0028162847f001472941bf805a00140df40ad800a00b4056423b800a3c7a11bc02d154508d60168005072d08ce0168c56845300142cd4225800a167a110c02d000a32aa102c005005a1a1a101c005005a35b20f1c02d15b506de00281b683bf00b464541d9805a001437541cf800a00b45b241c1805a14f20d2c0050bb1068601680051ab106560168c8e82f700146494179805a331a0bbc02d1a5105b6016800519d9) (ReplayFast.packedGroup 6 0x289c06d8f410449031600289170c6a1ec451387f71e82023e02b8b728053001448b891b0fee0b2c06286350f861ec43db84a3094227d43ce8973011e00a416889dd0806021c1478c7113c6054406b4029800a245c06286350f5e27843db89730f62289c16587c30b221284251864f11a609c448a85cf020e00a40408207144a162c2c48b7d0621041e002864f02b100a628f83710fee12ac143890305da34fc1a586230c4e106c29482790052085c169408f800a245c31a87b1144e16443d9864f11a6246c3fb89130bbe04c43eb83a3011e085c046808702b2199407d879309560a1c33c83fb120617bc1a385c707c1031667982cb0c9e001448b88d304e2239400c87b113ea289c4a78591024e24444ee89150b9e031448984ed0a920c6c098853506b226745be80dc818b001448b8cf311ca00643d889f509461fdc25089111b36015c3a0808d0dea0224393807113ba24544a787bb0d26289c3bb81ef09b604444558d310ac6224c23380c5031613fc083890306ae19c2083c237020e25040bdc25f021d044648888e5084606444dd80c5064611640884127824e296a06ec9b904d60af415d8125040e21ba06dc31f09b618c420180dd027e1edc0c881930e720dfc06d817b1b2507be27a8017080a234a0d1c5a903463b6c19b802683d70a04292412f952a0cdc28d8291086d02e605c812e83c302e419c414593c234fc1a58d5b088e17141344061828a031a028c2070402014400683a7075e01820e4c9031126095c5e841ab93f60ce20c6c0e7034906165608b5d07aa09ba0bace490015059e2f7800511ca159c5db8a52826b05844494111800a245c48887d111ca137428282fb120610642338166820f1ebc4f087b712e626941a783a50d6502fe2158585017d028605081eb020d02862a1833502220614531835902ea0784050410782220cd459281350516041c39b41858a86139451f81110b6e04d40c2835904a60a2a0c2c1110a860cd453184e5147e044c050860517c905c6255876b186904462a1811102e105d619a854309ca28fc189836d07c60f2a0b8c54309ca0cd45318c7902ea1cda0b3c6350f5e27841b3415b986224d209ac4eb035504be21784330662094c035412d823a056c135812b0586373c103800c81eb022c21680f50a35049e19281b081fb01bc2c440d7999e149c04481671c21026e2f38286812b123c495407f948e049a03dc58910ee1872039cb7706e5012e04d81350229011e09282bc806f0c8c282401d9272002400e80371a3e0ca201bc01d001200dc6008328806f0074004858101ae24c403f85c3008e00740048005006e273c46483e500e6012c0414073897e227440582ad121a105c58d849106b61d7c2fa86930319012e108833b12de09ac3a4800d012a387201bc037008e192406b889d1256248c498801d00120014459804b00f60aac0dd807301060d041f48a3b058a275c3c540d7806e011c06b801c80ff00dc023801d00fe227406bc46b1eb219241538170812b02945b8407f926201fc07b84bf006e0074491892b025e011c57382a511920f940048005101602541a081c90f061e2456e877714421dc43cd8f3d01ae2e3c25584af198a03ae07d80df151a021a06bc009000a202c051c49102ee135a04ac45f01ee113c4cf84c3050e01d45378e1d010501fe49180371256136c0048005121a2c6c07287570eb61d7c3bb879d12e61b2c5c78adf09220ca445980f7124600dc495801d06e22de446484bf1e7a004407e4037803a00dc0238f59001213b42ef85370a6a0d741ac83c700df08e4096403780fe19bc4988047003a0024002889d097e00dc2e882ad121a0f9420b8b7908ca22cc02580d711ba2c6c1ad875f07f21b2c34983a10fe231cc198833501620b142df8ea2806f01fc00e803707ca0d7c3378d971a820254330806f009500de44e890d09da177c46480470012001429b8535036a0d0401b407f803a00242f18328808f00742b288b30a9a24ac0dd855f126215644918009000a202c05182ad121a105c023801d0a9a157c2ac8565001205c4075808304ca01fc586882f01a631ba075c009000a028c4868417055a00742b288b30abe24c4124854d1256156449184db0b862b7c3c4878b15ba1b44374879b0fa617f434b83fd0175028e03f801d0aca157c2a685590012028c0b8808301d60ca20b8c8b31262092449581bb1246136c40588c9168a096c1418df30a22171437086df0eee289c4cc8af31602165416482288147007422f807f0aca22cc2af89310492153449581bb0ab2248c26d8009000a12fc09785c30106028c4648b451be6122c370852d11fd028e1f4826512de0b1416c82f701461c5c4178add14f62754294412f913a22cc124892b1246136c56f82830f1623745a286930bba0fa203fc63d06f200742b288b30abe153449581bb0ab2248c26d893100120014486841700f60a9c4648b4504b613146f9407b921a105c15688b30376202c023c89d097e2c6c1ad849107761d6c1fe8a0304860ada00ec01d0b9e00743378664803b007447780470b4e002400284bf00fe243420b807a80ff00240238329003a147c097407b855a0da4486401d92560f94023807b124624c400484ed003a177c2f5852f1c460ab2023c0090652011c0b8818500fe2dc427984f5018d01fe711852f00fe)) (q (ReplayFast.packedGroup 6 0x4d65868135027604f65fe80a5058504ee09a862b04ca09ac2c78309085e11a47448d0d0c3d04d6219843708ca07fc5c5412f9baa10da093c8b91922228200ec01d0223123c002410d891e0072082ca9503f90376279857b023e0b0206dc42f0c2210da06cc22105ee0b1c15b40d78106236a066c05b126d0316268847e80c3018421940c39a1e1fa40384029826e00a2045c43701160cdc2898eda817f2c341328aed0b4204bc2c38051142502d62e2888680bb02ec35d402b89ea29d2014ce4900e1001601488bf11a62cac00284e71221004678e89ea800b00140088328800b00a445f800504ca234a002c029117e001416d88d2800b2a7400888f5000a245c01588930c6a1eec34987b914421ec43bb8161005222fc48d87f7156601740c18a85053202c407c80770a020c8418c84250de205a404e849f03b208fa03bc62309fa200a02ec915002223d400289170c6a1edc3ce87b10eee33f4658891311ca0614455803100a6234a015c005122e004447a8029117e246c015805d0c6212743d887b70f7624643ce869311a6099416d8077054622ac05a878d122902d63fb824916ba0bdc0af815702ee07dc0c7821a80ef0a540678be080bb00a445f8591002202d419440338112095435e80be805700a40088cf3123222fc162865d157e22fc469826509ee009473181e702ad00460028917005222fc31987b10eee00ac0698011058a234c13280cd0532244c0c18a9f1375004601488bf0056034c002891700ba246400888ab0c661ec44fa84f712361fdc329859114c2363c21b88e5120635440988033122500ae002891700ba246400888ab0c661eec34987b914421ebc4f0895903de00a445f84230fee224c0b0802b00ee2a2c25184a10112021c35e80c30082074c47281e108b2240c0b681c880ef017448c8005122e18cc3dd869302c200ac3dc877114421ec43bb81ef005222fc21187f7058a0b3c4698265019a244c26d84a10ca2022467e85010e4e060c03b8299063a0c8a00cc0d31cc5004601488bf00ba2464002891701ae244c469826500321eec34987b90ee228840e681ef09461284062831500ee10dc05880d31126058407f802b0021031600c87b10eee214c2c9859d01b101de0028371062a10dc69180b101a6031403b862d1126037c187816101fe115c1ba8a4e81b31fdc25184a1010e1bcc469826500321eec34987b10eee136c0e688530a0a19440c1824b073204d206bc8d3019b00a40f688be80bb00a445f805d09b6244c0f688d280bb001448b8029117e18cc3dc8a2100ba234c14d80c5004a060c0be8ab6818b02c40698aaf1125017601488bf00ba164405aca4b11a501760028917123600a445f86330f621bc43bb8ab70a02060c09e805d11a5027e1de832280bb001448b878d122a18cc3dc8a210f6e25cc3ce842304ca009405880d31126058410680f9013e18b421084ed01f60e4c48940299236001448b87f711a600a448c80b51226096c02e8b3f122a031431988f50f5e033406c86b6819b001448b86330f62289c3bb85ad0f721dc427b891b1226234c26c80cd080a035c06d8327060e239429a8d4f05e6059a06dc25b000a245c3fb84371bf60b141648be101a2224c0b081771b5a135c1ef826e81b3001448b88d304b62cfc48a87f7018a23d431180d7000a245c31987b10eee140418a87b70f3a096c51385ad0f721dc451087f7086e37ec05882c505922f84068889302c203fc0ba817707a6135a06bc59109da177c4b3858905661972062c6350f621ddc5138ca30b5a035c21380c5032a0a2206bc6350f62289c65187770b5a109c0628623082a095428040c5884e289c378849b09ba184c05e880280bb00a448c805d0b52244205bc65d058a37ea02ec91b04e2234c0148919016a244c48884e50bbe04c43eb8589041236fc1f5899d1baa01745ef40b59236001448b88d30052246406286330f621ddc3fb80d7137202d405b82c705922aec2d485af0b62244426d85010a060c5413986f1027a036420d8415012e240c47a84f3037225bc4378437040e1c7c15f40d989b6140c0c5850102160ef403840b784b602d400289170c661ec43bb8ceb01b2037447a80b7040a24442d480da81bb001448b8d051bf6244418a885281b304cc5f040b5800a245c4698b3f122a18cc3db879d12e61fdc2e185e503e217e42fd80dd00a610041fe822105f203ec12c82c919d602d45d8813881af246c002891711a600a448c8b3f122a031431987b70f3a25cc3d88a270eee1fdc1628b5f076e035c2e18ac1155617e42fd83fd048e088407d86d70e4a278c12d8bb1032e328c26d8501027a0c8a06bc005122e234c58682df058a18cc3d8877701ae136427384f31222025c280831501b2185447a40d9893e081206bc8d3020a1aba062c029018a239406b8005122e18cc48c8a9d04b6001448b88d312322d7c1db87b1144e1fdc13c80d9021a23d206cc2170f62289c3d78ca300e2089426d818b01b1036e46980db1449041e290844481b7001448b88d3040e18cc3fb866909560a1c0b1890281b3065435b40c5818a035e16285910cba2462062c9191236035c1e080c481af001448b86350f761a4c3db89730fee057c666891501b204ec675862504ba097c0f540c5800a245c48c88d312361fdc06280d7167e245206bc6350f62) (q (ReplayFast.packedGroup 6 0xd0445d839b08ce0fe453e888880db020c46286390f761a4c3dc87710f5e27843db8a0311861f8c08088a10492078445e84b50fc21a9c259834f12b6119c4448161151612440718d0f00da123c0c381b683c3118406041d9891e0b9a0eac8a1118a2d7463885910b86139c2c486650ff2009c08f41d3820233544ad41cf866a256a0e5c7af09c227844cc8276839318d404140518c460142000c25d000106fe312829c802b11dc00a41b988ee0ed2002c487000906ce2428004825704ac002412382460012094c129000906b625d800483530ec40024197896e00120c7c3b3000904d61d580048007136c0ea40018002000a05ec1350249007e00f80bc8047008c12a4021804208fa0c2c4f3037106062778d0082fb18ac23a403d801200f20bbc6c9029905d62418004803b007417e416d803a06b20b3c01d06d500f600e803c82c70074691415b803a2bda0acc01d0561055e00e88b0829b00744034149803a19da09ec01d08e104ee00e82ae82670074497412f803a19ca092c01d1269047e00e8678822700744764109803a11ca052c01d1215027600e88fc810700744634081803a226a039c01d1251016600e8566809f00744904047803a15c201dc01d029900260048ccd065200ec0238073199a013c2e78009000a020427989790b0e0c3409d848f00122dfc002880b1256049402c809d0ac60422040c01d001233340ad8081001200140278ccd0076011c5bf84170106154a040c009000a013c666803b008e02542548081023e02940698a610732060c31887b10f5e1ddc4f08112824b307c09a41138012058c21b8c49062a26ea052c009000a3334023811f16fe123c04ec009000a105c1568acf1139020600e800902b6002400280950c621ec43bb86e516fe123c02cc6310f5e278425984170f6e280c3d88777124622cc248848d0fc21a9c26d834f128202740e7404780e633342e7800902ae020403e8ecd0226081c2c4858b0c5613cc70e80a5025e0ca201dc0730b9e0024089802b0fae00ec4b78c87008e016201dc0730b9e044c01584ed0fae04c401d807f1ade011e2a581c71a5d00ee03981130fae173c015813109da33340048549182a00ec1ac899d04d6011c2bf8b7c80ff01fc29a411f803a056a039c073022733342f040bf803a02fa039c009000a123c039405989da0162039c12500e618342e78ae912de044c0998591199a013c0048923023e04f402c892a827b202c0048005027a2cac464413d8c661ec43bb84db0a06096c0c581930de2077c2468088823f047c574412595d2049408fc62b09ea13cc2bd811f058504960898ccd009e00240028125091e248c486892b082e136c31889410f5e278414d86a6824b044c66685cf001200140928535068219a42558a29179e2e5209ac90d14521f82092c5cf0415044e00e8ccd026902fe247893480b301642eb800c810b2f041434083812a020c5fa89228107136c204405189ba137c0df404f803a021408981250b9e168401584e70b0e01440a480831a3a146c2aa8557009e2fa4509828d05b20a446f080bf08d9020e2e785a109ce161c0048082822700742e785a1010a139c0a48113164e11cc0a8826c8227021459f83e4810b139c2e785a10b0e049400481130aaa145c0428d1c8227173c27385a10b0e0524089887f027a049410e866d02b218c43d789e102c700240028b7f082e123c76541598012001424782ac82af173c1438668825b25bc0158207001a0a1c09641498b9e19a42e786650cda04940048005050e081c113413d89ce173c2d08587001204f41e183e310fe0ed42aa81e8827b04ec09285a10b9e19b410e413b803a04d6004815a8227044c29f807e825b0ebc1f58f1d08ad04962d081a8808f09ac0234121990e36fa08ec01d0241046e2e480910f29045e49c800f1266227c6c788cb04b604343d88a27022e02c4068827b0b762aea08bcd37113d043631a80cc801f00742f7800e8203002400240dd82be088206dc48d05e9020e6ea83ed1895007600e808280d7096c119405989da081c3eb805905a9007608b801d03f5016e316862b01b9007609a874900d60074092805a803b01ac5fe84f3057200742c683091a1201ac5fe82b909e600742c6830904ca036a00ec10d12aa1d240808135003a0474244825082230024088410d826a01ac08d805b83e2016a035c749026a059c5fe8265021a15dc2ba82bf045e2024096832b065e01ac2e081b30292261c2e986030c0e180421981cb0c8a0c145d7412d886e10bc0a48610821b04d40b38bfd021a04b421b832b02ae01aa096c13502ce04345fe82651d1211a4096820113f601aa096c4f30b1a0c24217410d8e9204340a4812d0cba0072086c13502ce04341848436821b04d40b384f30e92163409d800517fa0acc32e810c820304d43a48101027a047c0b3413d88b610bc0338327065e0c1c4e58434820304043a48135027a01ac5b8815902c6059e1358af10809058e09e806b0656388a0acc0a517fa13cc1d48a06827b04043a4845b040210bc5b8813d02af18ac13583091d71040622d81350ae615dc60c8b2b080a0afc0ab895515d2116c2178b71060e3434229844f0202026c72c415780ca06020a8c93f085d04d60a88135161a04ec00e41518b72016a09dc2070402047460b800d07da373c18582b917f9) (ReplayFast.packedGroup 6 0x19746b583071aa2004c0a3401582022f8406a8d0500aa016c065843709e60c1c3168075185a01f40b280150295034e32e89af0b460522065c1090865022e492813f125901fe06981c680ab19745f08d6b1d29006606589af0116052407a80d3026626bc69b80a50032001c1708655038e044c21b817d00a9019609885df00fd0156080843712ce0c5403987e51a4e2cba00cca610cba16445f080650202034c69b80a5082e0074099804f029a044c2018105003212a421b82f9062a3544183814700e6136c4ab834b098e171402a8a388033034c00c8a15035e005c6b58436820b044c08080d31a6e029420b804f04ca004c00c807305ca055a07ac05b01ad01d603a814f14dd016e16d826514962f842d7810501aa0564751819b00b5032e3c680cc8027363c069878d04ca032c00c80131cfa011c0d381ae811734142d4808b03460b6c003822b01ea06aa0e4c3cd15a9071e1988292836f136c2e289bc80d3146c0c18068833b130c143833b08b23b8c04d8ecd0171065e0d48174830f027447b82dd156d04ae0918187162204aa0c3c18f09e6161a0afc4e51641055610385e70b1102be0aa80ae808301040ed4151866a04cc03981dd0a36055c0c18362824b0b14165865d024905060d68197001904de2338a1c824f13c475a40fd82be0ada065c2db04ca285205ac161113101be0378d2e807f000c28f80830fc6040406588b9016a230409385490aa218cc46288a10f621edc3d787b90eee1e7450189e10ee2050401f88bd0fc20d0427685df1a5e06d4121813709ba34b4280859101f904de3f0841702a204dc5ae8c7105122d1c2b641518fc20ff420083550e5a037e2488086818301bc0e385890b1e005c2d783ed037100fe00180cb1172049c04186330f5e25642a8803f06be030427680df1975050600180cb1172049c04186330f5e25642a8803f095612d41af80c108c213b422a80df81be03b41508c2f0ea1049e00180cb1172040427685df1b72072429a88bd0f5e0d0473440b58202000c06580b5117101b6246806c8197000c5db80ca81ff18e43db879d04de2aaa065c0090196047c04188c50c721ee43b880030bbe13b428f87e30202294c24581611176222407488bd1a6e18b422e832d085e162449f817f018d03a631c87b90ee2100c09b8101091a1ebc4f087b70f3a1f841a380dd84de08d2065cddd000502d6050895a807f09644b380038106230c01f88c10012231431987b712e603a445c80030b8a28f405a88b680070024462803f1182020c31987bb0d261edc3ce87b10eee032c327857d0fc6040400180ff156e14042ff83b909aa0bdc54280dc81ff000c00488c5007e230404186330f6e1e7446187e30b2a165c07f815f010e0a3c26a85fc81ff0024462803f1182165c2ca80830c661eec34980cb0c9e1f8c08082f701bb12440db400381ba0024462803f1182020c31987b712e61ec43bb88c30afa1f8c080824701fe17cc4db8a3d01e21b64131803505f6000a07fc249048e020c31987b10eee2adc2808169077a124401040e98012231401f88c1010618cc3dc87710f6e1ce43ce88c30fc6040400585c30b8a104c064c403019204dc07f40298b8a0a3c05d8725013e214c2cb85f1005102d600488c5010618cc3db879d0196230c08080b506a2164445e895b1b162d9a06ec009118a00fc46080830c661ee43b887af12b21edc39c879d0f62230c2be81010de208b42088417117622f406e8127068203a445c833b08b2113c14384c30136024405a85c507fa16444db8c711d9a06d4450824d01710246048835281d31f8c074800a81230244398413d9b16116409e41278202107c093413d8e922d7c52a80b8824f002446288c3010600fc46086330f6e25cc51e85c514761f8c01a40ff81760a2455440dd820200fc2be80830012231446086330f621bc420b88bd082222ec46187b90ee21edc4b980df01ba0d0414f8a3a81c711e452940dd88ae267c4f584ab11722ad444440cb8aa6040201fc009007d012628a851b0aba1fe201fc083118a230c3f18101007e22e420186390f6e1ebc3dc879d0e7227843b887e5117a012400585c30cd212ac26b848b02c222ec22e88888017100c2fc85fd00160d241e0806d89220882005c403042631c41be800b06ed012604188c5007e22e431c87b90ee21edc39c879d0806040403681cd01960df41bb80490426002e1df8d9514a612bc248800a8093040401f81d909ce170c02481730b0d032e080803f1172230c04188c50c721ebc4f087e5117a1ee43b887b70f3a0d041a480cb03b20122065c4030fc617f406484ab089d032620184d7091a0372024c06d020200fc45c88c3010618e43d789e10fca22f42e184e708a6012428d819d0c5a02ac0a8895a80db040401f88b91186020c46286390f5e27843f288bd0f6e1ce43ce8403114207540938da7062a170c2c8837709ce0d04024c93f0b0e0f1401c862c807f038c04188c500da0124450803f118606ec0654049807e04040e780830092157444481610c721ebc3dc89e114421dc407f80b1027a03244ad413d917a12d43f0814109ad01b6071803f010601b431c80490f722224510816101fe02c40c3828b0279061e0c3810081c7040404181cf03a618e4036855d01c6061e22c895a81c71ee43b887af13c222f425a87e10916)))) (q (q (ReplayFast.packedGroup 6 0xdc40618303022a031200cc4ad0115005600a813d002600543a48019008211741968c7b0022295c18384c1005d004622e8011089e026c49f404180262cfc00a801900b2011c03987490266044c027814d000e00fc080804d010204ec0b080410eea1dfc4cc8693036e01aa020c04f00e6136c03a8f3d00c21644047876d0dc602440ab81bb04920102048c71b15a21972047c161029a01b603680d280c301cc26d8af30a0602a40ab4047802a04f40238013167e001c31987bb0d261ee43b88015007e0404030808e808f0054023806188ba1d24030404780262cfc00386330f621ddc02386e50f721dc45138015087600fc080809f11d6223447485ad09b6024402ac4af00a9027e31987b10eee1b94080809f0c661ec451387770b5a1ee43b887b712e6096c05a84db036e01d407e80e3128102d631987b90ee20664257848d0922142a04fc6330f721dc451087b712e61ec45138777016a2264493825b00da123426d8219017603ac07a408f91ce247c3fd810300da01ae246849101b1011e00a801300332cfc4b385df04d625bc1b283cf0302011c0e182870af211745a140158032007400980a5009e0054003803f0202023c039806b082e1d5c21f834f096630dc26d814d06e2108c58d818d01f602040c5872508ce0cb404f874f0cb901ae009801500320294047804f00e60074003803f167e04cc3bb8f3d09b6040420b814d00d62cdc2e280d480d7001c01f8b3f02661ddc79e814d02020d4406a4019802a004c003803f00d60064482808f120e071459f89090fe60dc40808423014503260c589c4814718d43d88a270eee16b4369825b0de208b4246849108f611f404480db0e4e062c04f89c481230584051408f811e05744b340298c6a1ebc4f0843f069e1ee43b887b10eee00a200cc0070026040431a87af13c21a9c3d8877701221b9400c891d0f5e278420b87b116a6039c10186f08033004c04880070c6a1ec400a806b0f5e2784080841701821bc426d80191db9030612d803e812318d43d789e10026040420b806b087e0d0400a808f860204045da85df09da34bc53b80c080d7001c00a8013007e040425584ad095e24143f9837102022ed448381c500ab18d43d8825b045a250420f809100a900560098b3f000e00fc0808015029a044c02780a502660074047806b00e5023e20b84030fca0d2c26d83690eae2cdc24687770b8a3cf407e406b803a04040528417009e01ac3b689f71b3a30dc21f8d3f01ce0d1c0b6406b84b6147c0808b3f0266100c027814d0846123468b84d702c2259c13582f9011e0d1c03587090f3a0372047c41708062f3c569875b0f3a1ce41bb837d09f208ec554406b84b6040420b8341068e34bc0da8abd01f60bc40738179140201aa03fc34f01ce00a417740758b2a2a9200ac013167e005403a87fb11ce2414045891e80eb001c0098b3f0c661ec400a8777007e01d4372807e8117040456480e880ff18cc3dc87710f6e25cc3d88a270eee040403f88e31212241c2468a530b5a06dc07e407f8c661ebc4f08101082e1f84718825b1282136c07488e880eb004c0038b3f0c661ec400a87b90ee21edc3ce86d3144e1ddc01f8101084605dc03a88e312121664246840314a616b407b825b0002124417882f3019201c40448ceb0bfa0f6436681df009611fa03ac1770c661ebc4f087b1144e040420b849112ce09646ff86f1006b12340284015800e004c59f86330f721dc43db87390f3a1ec451387770f7600fc0808223095a12bc3f988e3120a16b45db81c5120e002c14786ed01e207e412d822d0de2107c0ef803503161aaa009c8df019a00540098d8b16be116469d865d086601d418a83270b22094c093808a802b249408687b90ee228843d789e10f62289c009807f002a243c20b8f4b0033119c00c407f921e203c00388cb0846193c03f80d1113e058412d80e51bfe2a3404740d188ce04dc2198b5f01a201d206fcf150292168c32e807d16bd01fe00384ab0366048c03a8b5f066205c2009c8df00fe001c32780131196037c08b40f58956115c1a0811b0a49037e06688f102c218d43dc877100da1ec45138925101e096c6ff80d5891a034a05dc0bb0185034e06f80fa818f0f6406d401380fe001c00981ad02823c5410381490392168c09a8b66811f343c0474013802606cc0ba845d1a1a3c0203fc8df00f2168c32e8b5f05be033403e86350f5e2784478890f002a1f9420b892d0b9a0b8c015807f1e963544063843680ff13cc1d4858680fb04d4002805b825604a41e64019826e0cb45b340139aa605d2003c0190026001c02d807f00fa1e346c786390f6e25cc3d782db11a2032e08084ad0fce2364466814501d101b61fd84af09ad016e009800705b6006403e810100da362c31a87af13c2016a036c01305b601f43c68019058a236444586390f7228843ed87bb0d261dc4080816105ee233452984af00d901f600982db11bd004e03e801280b7222c58d88d080272f8406a865d0b223414009801900b610dc18a832709520a640c188d51386141a03eca61002501d603a81490cb501d62dd865c80ab00d44e34015895a243a009c0d3002a363c0b18d050cba16442d1801901a6363c31c87b10eee04643d789e102020c54009805510a623a44938907095a03a202ac8e7120a1f9448e40139a0a) (ReplayFast.packedGroup 6 0x4421188b5032218cc3d8877713ea366c2518d3501121c9c5c8812f0b2213b42e685890b0e024c2a4887f1e1a01ea008c001002223fc247810112010046245810100f2000401d801100122402008c0011c7a002431a87b1144e27d400f80231b3600744da80130021007631a87b10c4a189c00e401389be004a011c0011271004e26e84a50025007e0008f2e803b1ddc4e889f5084e1bc46cd84a704be008c13a842a8033015c038872902160c8c064401782462ba402d40118c6e1ec421386310f6227d46cd8777094e3acc03881951282097c0118f09138900360a08197036604a4006400b918a249c12d8c42800300440008ccd00910006024810109160002003c12d0b11000600c800711f623e400b8049007e18d43d88a27003e26d43dc877114421ebc4f087b70e721e7400081010b52139c0128ceb04f2060c661803102d6009c270801d111e00b40058155119d00b6248802c8017040447982870cd2170c0f8800b01da23841c1839108a500c600080070092040400b803f003218d43d887b70f3a25cc3dc8771003e289c4da88f9004a09e40c18cc309ce16a447d87390c5a06c4467803104d6170c49f40318a4e002c5a5855d11c100b625684b31636337c02e402580020b14682401f802e03040244019800201246fe80490202122c00c800109ca005c02480070b52177c0988d071d1a057c016401d82c2011c087813901e200941fe84d68033012400388fb0fde18d43d789e10002139408082d711e612b400c843f11c20d042a18d2080230044024400180920004008c007009a0402000c0170092001c004803f02020074000848b0c6a1edc4b987b1144e1ddc47b82dd11f223ec12d8041005e1bc4051841700a9000631a87b90ee21ec43698a270eee007401f81010022104447b849100821074208862308f211f423d8e4901b60224000818b0e4e012c01b40118202122c0084013803e01dc13e4011803a23dc01f825b0c6a1ec437888cf020200fc31a87af13c2002447d87b1144e096c6ff803511e6177c3db8a0312de00442488042802300c400981b50021010e31a87af12b227843dc87710f62289c12d8dff006a23cc3db873900be2384246825b1bfe01c4044804b03c61a6c0218099157a2c340da8181012d010e12d80f314a2010c27e837e806b124401a404183260b1c58040178092040400380170099009625780fa802f0124080848b000e005c2738b2b119d005e00b80490202001c2644017802e01242458100802f001c31887af13c2009416b8016804b0b6c024826500a607c40428668802f292c2d8859105b62f84003804904ca040447984ad158e223c67c80cf004a060c0d78187002e0102024c049000e08c2026c48b0139012606f88de805b16a42c485870ff23a34013401d82ee1f8a00ac25b03ca08b4271810f01ce041a009c35f17a90046453838d1be5001e00380130022020c00a8dfd003a0cd42d484e7004e01240c185890b8604cc0ee815704920284039814d04b605440dd81d70dc21b8c513879b1b3e018c01685fc803b00440038013002a37f406b84e70b52013400e8405065e0614206868f1a0a0ea45af401d80e6044c09981010106029400e841714e61d5c3ad8a270e72049459783150a36060c779404d89ce05542ef806112de00ac0904015819a004600a8013009a004419a80a11bfa16a4273802703ba3722008c04d000e005401f801309ce01640278b8300ca139c31686330fce1ee43b887b70e721e742d4810111ae233400585c30b12161c334817f02e612ac5298161016e004444540658c661ebc4f0810103ea235a030c4e70bbe162409880651ade1514037404f800e005402680591d8e004c2d487e7119a18c400c804f11a1016600a8009009a2362027c7bb0d261ec4513801309ca01340038015007e1974162827904f6060c05885171a6e15140a182491145006600c8100809b001c00a803f0026139c2d4865d058a2d7c19b8437016201a200ac01511bd011e05980e101f100e612e817a802b005400980790b6619745af833704b602da00ac0071195004e009801501ad004e00a801311a900be26d804c802700540038ec7005e004c01f80470012112c31987b10f6e1ddc51389730dca37fc02788d9020200e446b404f89b6235a01cc039009a233201cc1011b16116419d8039037202e42d8819d1dc61144077800c80730cec0808d8b0372116427a862d02fe00e42c783410341013603a81b701a5011e00a8007005e004c01f863502ee1ec43db87af0f721ddc4b98771001223644f081010846234406588d7095a1f84353837109b601fa017c02f002a2352017c007002a004c225802f12ce010405580a70202105c3118ec7001200fc46c86330f621ee43bb8a270ee21f9c6ff88d1136634dc026402f800e0054009844b09da002428f803f020200bc3168041012e02ac4d98ec7008e2362026c8cd111601d4025c16100d9011e31987b10fce366437884dd03c6054c36787b1144e37fc3f386d3119a011c13d8de901fe012c1d684af018d011e164848d00e100be00380150026112c763803f0082025c017404192ce13b42ef810102fe0744547858f00ce0fac0dc402f8c6a1ec437884dd02ee36640a986cf03c6289c6ff87b90ee21ebc4f087b712e61b4c004810111a2032c25687e10922)) (q (ReplayFast.packedGroup 5 0x5c02a82bc8007000c002c049001d000e01380030022001431987b712e60064011801d005e136c01f8ade8007009c0198015004e001c01480030066013400286330f6e1e74018803b001e013c029802500aa010401683b7092202b2003c0030066001401386330f6e25cc3ce87af0f620064018803b008e00d4208802b000e00bc01c82fe800f1ddc26d839310a61adc00d831904c204e407d4003804e003c2c8802b000e002c001802e801700cc0138029082e18cc3d780190076136c35b826104c606940df4007804e00ac00785910032002c26c84db005e177c00381308017001401386330066011c01a8411006200642cb85950f6227443d7803b01ee006c35b8261092a002a015c0270045000e02784ed0bbe00ac0014027800a123c0134033800a009a001c57f0005002e005803280b707b400140598712000a010c00b0041015e0ad800280ab2a5400140539b8a000a027c265000501361518002800b0024007800500932cc400140058046123c6a58003001e01246c781631aa2005c0024049804a00f2023cd8f0005009e0808078801f0a5c007402594c2000a00ac48b0069002e1388002800300040664003809e000c013801d0045000e0128001004a000c080800b009e00ec01780350c6a10443d887af12b22784026802909660054078400b801600940018101004e013c01d802f006218d412d804d0052105c02382e709ce012401681dd002101360268024809f0444012404d804e012e01c837880931ec40c486f10b8a0702023cdf5039618da021c28f176100060808001017d010600080bc807f00040b3403d800238d201dc001101500e6000811e806f000444e4035800223fa018c001126100be000892a805b000447740298002243200cc0011245004600088b2801f000446e400b8002002c4918111124a002e000800f004a040404a8001004a00fc080800f0022108c26d80270c661ec43db87af0eee1e744b989e10dca002c4988f3d023e00bc1bc819f09221f8420b84ad069e1bc4014825f171e0062005c00f004e18cc3d887770dca009401f81010c661ec44fa849909b61ddc00984a101120234377800b0c4e077c0c581bd03f205ba013c009004b01e4000893911be123c00b80050366063c0d4826b004a050418b8a49015d009670e88de803f169403e400b8016164c30b40138b3a194c10a8502801f004c00785ef003b000408e40138026044400740138002003c0048930801f003c00088cb127224cc00988f10c621ec43bb89f5144e128c01e8001127224946cd880f116a064469a87d1011200e4506401392660dc401e8001101e249449989391196) (q (ReplayFast.packedGroup 3 0x8c31987af13c20404001803700222c6c0144007800e016c0074007822201e401e800f000e123c027801f002e015402c81e700ad001e0038101001a002c0e680090c6a1ebc4f084970932004c48f891d120a2d2425987a4802718d43d887770dca040424c84970f5e27843db897313ea004c26d81c5124e2d2402840138202126424b85030026008404381690d6e105c4848043120d001e03c800d0016073400386350f62125c24c877713ea24b43728653059a2494487808909b6105c36c8044801b002c31987b1091e27d432982c5001e013c5e0800c8017044400540118012012a005c48f0faa001e007804f003e) (ReplayFast.packedGroup 0 0x8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464316 : (runProg 6 (evenMask 217) (s2464316,get4 s2464316 0) p2464316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h31 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u32 (R u31 (R u27 Z1535 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1539 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1540 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1541 27) 31) 32)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464316 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u117 Z1039 117),(R u48 Z2025 48),Z2886⟩,⟨⟨(R u71 Z313 71),Z4011,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1296,Z2317,Z3320⟩,⟨⟨Z556,(R Z4122 u63 63),Z556,Z556⟩,(R u1 Z1655 1),(R (R Z2562 u52 52) u58 58),Z3570⟩,⟨Z840,Z1827,(R u117 Z2739 117),Z3784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3947,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1091 70),Z2086,Z2911⟩,⟨⟨Z391,Z4032,Z391,Z391⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u48 (R u46 Z2343 46) 48),Z3372⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1710,Z2610,Z3629⟩,⟨Z878,Z1851,(R u117 Z2780 117),Z3831⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,Z1163,(R Z2192 u44 44),Z3098⟩,⟨⟨Z443,Z4056,Z443,Z443⟩,(R Z1479 u125 125),Z2425,Z3432⟩,⟨(R u70 Z664 70),Z1746,Z2675,Z3670⟩,⟨Z928,(R u46 (R u6 Z1925 6) 46),Z2805,Z3873⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3991,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 (R u27 Z1231 27) 57),Z2258,Z3245⟩,⟨⟨(R u27 Z477 27),Z4102,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1525,(R u57 Z2502 57),Z3509⟩,⟨(R u48 (R u32 Z758 32) 48),Z1783,Z2691,Z3735⟩,⟨Z980,Z1979,(R u117 Z2844 117),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u117 Z1048 117),(R Z2059 u112 112),Z2890⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1301,(R (R Z2328 u105 105) u125 125),Z3328⟩,⟨⟨Z574,Z4128,Z574,Z574⟩,(R u65 Z1673 65),Z2570,Z3577⟩,⟨Z852,Z1834,(R (R u117 Z2748 117) u125 125),Z3791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3955,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1099 70),(R u46 Z2135 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1421,(R u46 Z2354 46),Z3378⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1722,(R (R Z2618 u52 52) u59 59),Z3641⟩,⟨Z886,(R u117 Z1884 117),(R u117 Z2784 117),Z3837⟩⟩,⟨⟨⟨Z187,Z3975,Z187,Z187⟩,(R u32 Z1181 32),Z2201,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z453,Z4061,Z453,Z453⟩,(R u32 Z1493 32),(R Z2431 u112 112),Z3437⟩,⟨(R u70 Z676 70),Z1752,Z2679,Z3707⟩,⟨(R Z949 u91 91),(R u70 Z1944 70),(R (R (R Z2830 u23 23) u53 53) u63 63),Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3995,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),Z2265,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z501,Z4107,Z501,Z501⟩,(R Z1530 u96 96),(R u121 Z2522 121),Z3515⟩,⟨(R u1 Z800 1),Z1794,Z2695,Z3758⟩,⟨Z991,(R u71 Z1994 71),Z2849,(R Z3912 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3938 u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),(R u57 Z2070 57),Z2900⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4022,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1312,(R u48 (R u46 Z2333 46) 48),Z3337⟩,⟨⟨Z579,Z4133,Z579,Z579⟩,(R u65 Z1685 65),Z2583,Z3613⟩,⟨Z860,Z1839,Z2753,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R (R Z2165 u105 105) u110 110),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z421,Z4045,Z421,Z421⟩,(R (R Z1426 u91 91) u96 96),(R u48 Z2387 48),Z3385⟩,⟨⟨(R Z632 u69 69),Z4163,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1730,Z2627,Z3651⟩,⟨Z895,(R u117 Z1892 117),(R u117 Z2788 117),Z3859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3979,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1196,(R (R Z2219 u105 105) u123 123),(R u46 Z3178 46)⟩,⟨⟨Z460,(R Z4080 u29 29),Z460,Z460⟩,Z1499,(R u48 (R u46 Z2439 46) 48),Z3479⟩,⟨(R u71 Z721 71),Z1763,Z2683,Z3713⟩,⟨Z954,(R u7 Z1965 7),(R u117 Z2835 117),Z3897⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4001,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1269,(R Z2272 u112 112),Z3301⟩,⟨⟨(R Z521 u91 91),(R Z4112 u63 63),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 (R u31 Z1590 31) 32),(R u121 Z2529 121),Z3528⟩,⟨(R u65 Z821 65),Z1799,Z2699,Z3762⟩,⟨Z1001,(R u71 Z2002 71),Z2862,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u57 Z2078 57),Z2907⟩,⟨⟨(R u1 Z370 1),Z4028,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1320 u122 122),(R u46 Z2339 46),Z3352⟩,⟨⟨Z607,Z4138,Z607,Z607⟩,Z1701,(R Z2591 u122 122),Z3617⟩,⟨Z872,Z1847,Z2768,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3965,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R (R Z2169 u110 110) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z433,Z4051,Z433,Z433⟩,Z1471,Z2420,Z3408⟩,⟨⟨(R u6 Z650 6),(R Z4167 u63 63),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1741,(R Z2644 u123 123),Z3656⟩,⟨Z902,(R u6 Z1918 6),Z2793,Z3863⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3983,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1216,Z2251,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z469,(R Z4086 u29 29),Z469,Z469⟩,Z1513,Z2488,Z3491⟩,⟨(R Z735 u95 95),Z1775,Z2687,Z3719⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1974 7),Z2839,Z3902⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4007,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1291 u28 28) u58 58),(R u46 Z2277 46),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4117,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1640,Z2547,Z3564⟩,⟨(R u65 Z830 65),(R Z1821 u44 44),(R u117 Z2732 117),Z3778⟩,⟨(R (R (R (R Z1028 u5 5) u23 23) u29 29) u53 53),Z2011,(R (R Z2880 u52 52) u64 64),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R u48 Z2028 48),Z2887⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4012,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1297,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3321⟩,⟨⟨Z563,Z4123,Z563,Z563⟩,(R u1 Z1659 1),(R (R Z2563 u52 52) u58 58),Z3572⟩,⟨Z845,Z1828,(R u117 Z2742 117),Z3786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3948,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1093 70),Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z396 65),(R Z4034 u29 29),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1415,(R u48 (R u46 Z2345 46) 48),Z3373⟩,⟨⟨Z616,Z4151,Z616,Z616⟩,Z1715,Z2613,Z3632⟩,⟨Z880,Z1852,(R u117 Z2781 117),Z3832⟩⟩,⟨⟨⟨Z162,Z3972,Z162,Z162⟩,(R u32 Z1174 32),(R (R Z2193 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z446,Z4057,Z446,Z446⟩,(R (R Z1480 u95 95) u125 125),Z2427,Z3433⟩,⟨(R u70 Z667 70),Z1748,Z2676,Z3683⟩,⟨Z931,(R u70 Z1935 70),Z2806,Z3874⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3992,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u27 Z1232 27) 57),Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,Z1526,(R u57 Z2503 57),Z3510⟩,⟨(R (R Z789 u96 96) u112 112),Z1784,Z2692,Z3749⟩,⟨Z981,(R u71 Z1988 71),(R u117 Z2845 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),(R Z2061 u112 112),Z2892⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4018 u29 29),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1303,(R u48 (R u46 Z2330 46) 48),Z3331⟩,⟨⟨Z575,Z4129,Z575,Z575⟩,(R u65 Z1676 65),Z2573,Z3578⟩,⟨Z854,Z1836,(R (R u117 Z2750 117) u125 125),Z3792⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3956,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z408 65),Z4039,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1422 u91 91) u96 96),Z2382,Z3380⟩,⟨⟨Z625,Z4156,Z625,Z625⟩,Z1724,(R (R Z2619 u52 52) u59 59),Z3642⟩,⟨Z889,(R u117 Z1886 117),(R u117 Z2785 117),Z3841⟩⟩,⟨⟨⟨Z188,Z3976,Z188,Z188⟩,(R Z1186 u23 23),Z2205,(R Z3103 u123 123)⟩,⟨⟨Z454,(R Z4062 u63 63),Z454,Z454⟩,(R u32 Z1494 32),(R Z2432 u112 112),Z3439⟩,⟨(R Z682 u110 110),Z1754,Z2680,Z3708⟩,⟨(R Z950 u91 91),(R u70 Z1947 70),(R (R (R Z2832 u23 23) u53 53) u63 63),Z3879⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3996,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1260 121),Z2269,Z3291⟩,⟨⟨Z504,Z4109,Z504,Z504⟩,(R Z1531 u96 96),(R u121 Z2523 121),Z3517⟩,⟨(R u1 Z802 1),Z1795,Z2696,Z3759⟩,⟨Z998,(R u71 Z1997 71),Z2850,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),(R u57 Z2072 57),Z2902⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4023,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1317 u122 122),(R u46 Z2335 46),Z3339⟩,⟨⟨Z580,Z4134,Z580,Z580⟩,(R Z1687 u105 105),Z2586,Z3614⟩,⟨Z863,Z1840,Z2764,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z424,Z4046,Z424,Z424⟩,Z1459,Z2393,Z3386⟩,⟨⟨Z633,(R Z4164 u63 63),Z633,Z633⟩,Z1731,Z2636,Z3652⟩,⟨Z896,(R u117 Z1895 117),Z2790,Z3860⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3980,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1202,(R (R Z2220 u105 105) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,(R Z4081 u29 29),Z463,Z463⟩,Z1500,(R u48 Z2444 48),Z3486⟩,⟨(R u71 Z723 71),Z1768,Z2684,Z3715⟩,⟨Z957,(R u7 Z1967 7),(R u117 Z2836 117),Z3898⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4002,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1274,(R Z2274 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z525 u91 91),Z4113,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 (R u31 Z1595 31) 32),(R u121 (R u117 Z2531 117) 121),Z3546⟩,⟨(R u65 Z824 65),Z1803,(R u117 Z2727 117),Z3763⟩,⟨Z1002,(R u71 Z2003 71),Z2863,Z3919⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z1079,(R u57 Z2080 57),Z2908⟩,⟨⟨(R u1 Z373 1),Z4029,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u31 (R u27 Z1334 27) 31),(R u48 (R u46 Z2340 46) 48),Z3353⟩,⟨⟨Z609,(R Z4139 u63 63),Z609,Z609⟩,Z1704,(R Z2592 u122 122),Z3619⟩,⟨Z873,Z1848,Z2770,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3966,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),Z2170,Z3095⟩,⟨⟨Z437,Z4052,Z437,Z437⟩,(R (R Z1476 u95 95) u125 125),Z2421,Z3412⟩,⟨(R u46 (R u6 Z651 6) 46),Z1742,(R Z2645 u123 123),Z3658⟩,⟨(R u27 Z907 27),(R u46 (R u6 Z1920 6) 46),Z2794,Z3864⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3984,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 (R u27 Z1220 27) 57),Z2252,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z472,(R Z4087 u29 29),Z472,Z472⟩,Z1514,(R u57 Z2490 57),Z3495⟩,⟨Z739,Z1777,Z2688,Z3721⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1976 7),Z2840,Z3903⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4008,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1292 u28 28) u58 58),(R u46 Z2281 46),Z3317⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4119,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u1 Z1644 1),Z2548,Z3566⟩,⟨(R u65 Z832 65),(R (R Z1823 u44 44) u52 52),(R u117 Z2733 117),Z3780⟩,⟨(R u117 Z1034 117),(R u48 Z2016 48),(R (R Z2881 u52 52) u64 64),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u117 Z1043 117),Z2034,Z2888⟩,⟨⟨Z315,(R Z4013 u63 63),Z315,Z315⟩,Z1298,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3323⟩,⟨⟨Z569,Z4125,Z569,Z569⟩,Z1661,(R (R Z2565 u52 52) u58 58),Z3574⟩,⟨Z847,Z1829,(R u117 Z2745 117),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3951 u29 29),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1095 70),(R u46 Z2122 46),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z399 65),Z4036,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1416,(R u46 Z2346 46),Z3375⟩,⟨⟨Z618,(R Z4152 u63 63),Z618,Z618⟩,Z1716,(R (R Z2615 u52 52) u59 59),Z3633⟩,⟨Z882,(R (R Z1876 u5 5) u53 53),(R u117 Z2782 117),Z3833⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,Z1176,(R (R Z2194 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z450,Z4059,Z450,Z450⟩,Z1481,(R Z2429 u112 112),Z3434⟩,⟨(R u70 Z670 70),Z1749,Z2677,Z3690⟩,⟨Z937,(R u70 Z1938 70),Z2812,Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3993,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),Z2263,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨(R u27 Z484 27),Z4104,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1528 u96 96),(R u121 Z2516 121),Z3512⟩,⟨(R (R Z790 u96 96) u112 112),Z1786,Z2693,Z3754⟩,⟨Z985,(R u71 Z1991 71),(R u117 Z2846 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R Z2062 u112 112),Z2896⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4020,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1306,(R u48 (R u46 Z2331 46) 48),Z3333⟩,⟨⟨Z577,Z4130,Z577,Z577⟩,(R u65 Z1679 65),Z2579,Z3579⟩,⟨Z856,Z1837,(R (R u117 Z2751 117) u125 125),Z3817⟩⟩,⟨⟨⟨Z88,Z3957,Z88,Z88⟩,(R u70 Z1102 70),Z2158,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z411 65),Z4041,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1423 u91 91) u96 96),(R u48 Z2383 48),Z3382⟩,⟨⟨(R Z627 u69 69),(R Z4157 u63 63),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1725,Z2621,Z3644⟩,⟨Z892,Z1889,(R u117 Z2786 117),Z3854⟩⟩,⟨⟨⟨Z189,(R Z3977 u63 63),Z189,Z189⟩,Z1190,Z2214,(R Z3104 u122 122)⟩,⟨⟨Z457,(R Z4078 u29 29),Z457,Z457⟩,(R u32 Z1496 32),(R Z2433 u112 112),Z3441⟩,⟨(R u71 Z714 71),Z1758,Z2681,Z3710⟩,⟨Z951,(R u70 Z1950 70),(R u117 Z2833 117),Z3881⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3997,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1261 121),(R Z2270 u112 112),Z3292⟩,⟨⟨Z507,Z4110,Z507,Z507⟩,(R Z1533 u96 96),(R u121 (R u117 Z2525 117) 121),Z3519⟩,⟨(R u1 Z806 1),Z1797,Z2697,Z3760⟩,⟨Z999,(R u71 Z1999 71),Z2857,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),(R u57 Z2074 57),Z2903⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4025,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1318 u122 122),(R u46 Z2336 46),Z3341⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z4136,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,Z1693,(R Z2588 u122 122),Z3615⟩,⟨Z866,Z1841,Z2765,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z427,(R Z4047 u63 63),Z427,Z427⟩,Z1460,(R (R Z2408 u15 15) u63 63),Z3390⟩,⟨⟨(R u6 Z638 6),Z4165,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1733,(R Z2641 u123 123),Z3653⟩,⟨Z898,(R Z1900 u69 69),Z2791,Z3861⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3981,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1210 u96 96),(R Z2221 u123 123),Z3199⟩,⟨⟨Z466,(R Z4083 u29 29),Z466,Z466⟩,(R Z1506 u29 29),(R u48 (R u46 Z2450 46) 48),Z3488⟩,⟨(R u71 Z727 71),Z1769,Z2685,Z3716⟩,⟨(R Z972 u28 28),(R u7 Z1968 7),Z2837,Z3900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4003,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1277,(R Z2275 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z526 u91 91),Z4114,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1601 32),(R u121 (R u117 Z2532 117) 121),Z3550⟩,⟨(R u65 Z826 65),Z1812,(R u117 Z2729 117),Z3775⟩,⟨Z1003,(R u71 Z2004 71),Z2869,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3945,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1086 70),(R u57 Z2081 57),Z2909⟩,⟨⟨(R u1 Z382 1),Z4030,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u27 Z1336 27),(R u48 (R u46 Z2341 46) 48),Z3355⟩,⟨⟨Z610,Z4147,Z610,Z610⟩,Z1705,(R Z2593 u122 122),Z3620⟩,⟨Z875,Z1849,Z2771,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1155 71),Z2185,Z3096⟩,⟨⟨Z440,Z4053,Z440,Z440⟩,(R (R Z1477 u95 95) u125 125),Z2422,Z3415⟩,⟨(R u46 (R u6 Z653 6) 46),Z1743,(R Z2646 u123 123),Z3660⟩,⟨(R u27 Z913 27),(R u46 (R u6 Z1923 6) 46),Z2796,Z3866⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3987 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1225 57),Z2253,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z473,(R Z4088 u29 29),Z473,Z473⟩,Z1516,(R u57 Z2496 57),Z3496⟩,⟨(R u32 Z751 32),Z1778,Z2689,Z3722⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1977 7),Z2841,Z3904⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4009,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1293 u28 28) u58 58),(R u46 Z2283 46),Z3318⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4120,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u1 Z1649 1),Z2551,Z3568⟩,⟨(R u65 Z834 65),(R (R Z1824 u44 44) u52 52),(R u117 Z2736 117),Z3782⟩,⟨Z1035,(R u48 Z2019 48),(R (R Z2884 u52 52) u64 64),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1045 117),Z2049,Z2889⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4014 u63 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1300,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3327⟩,⟨⟨Z572,Z4126,Z572,Z572⟩,(R u65 Z1670 65),(R (R Z2567 u52 52) u58 58),Z3575⟩,⟨Z849,Z1833,(R (R u117 Z2747 117) u125 125),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3952 u29 29),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1097 70),Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z402 65),Z4037,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1417,(R u46 Z2348 46),Z3376⟩,⟨⟨Z619,Z4154,Z619,Z619⟩,Z1721,(R (R Z2616 u52 52) u59 59),Z3635⟩,⟨Z884,(R u117 Z1881 117),(R u117 Z2783 117),Z3835⟩⟩,⟨⟨⟨Z164,Z3974,Z164,Z164⟩,(R u32 Z1178 32),(R (R Z2195 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z451,Z4060,Z451,Z451⟩,(R u32 Z1492 32),(R Z2430 u112 112),Z3436⟩,⟨(R u70 Z673 70),Z1751,Z2678,Z3699⟩,⟨(R Z945 u91 91),(R u70 Z1941 70),(R (R (R Z2828 u23 23) u53 53) u63 63),Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3994,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),Z2264,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨(R u27 Z490 27),Z4106,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1529 u96 96),(R u121 (R u117 Z2519 117) 121),Z3514⟩,⟨(R u1 Z795 1),Z1789,Z2694,Z3756⟩,⟨Z986,(R u71 Z1993 71),(R u117 Z2847 117),(R Z3911 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3937 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1069 6),(R u57 Z2067 57),Z2899⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4021,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1307,(R u48 (R u46 Z2332 46) 48),Z3335⟩,⟨⟨Z578,(R Z4131 u63 63),Z578,Z578⟩,(R u65 Z1682 65),Z2580,Z3602⟩,⟨Z858,Z1838,(R (R u117 Z2752 117) u125 125),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3052⟩,⟨⟨(R Z417 u105 105),Z4044,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1424 u91 91) u96 96),(R u48 Z2384 48),Z3384⟩,⟨⟨(R Z628 u69 69),Z4162,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1727,Z2626,Z3645⟩,⟨Z894,(R u117 Z1890 117),(R u117 Z2787 117),Z3858⟩⟩,⟨⟨⟨Z190,(R Z3978 u63 63),Z190,Z190⟩,Z1193,(R (R Z2217 u105 105) u123 123),Z3158⟩,⟨⟨Z459,(R Z4079 u29 29),Z459,Z459⟩,(R u32 Z1497 32),(R u48 (R u46 Z2437 46) 48),Z3446⟩,⟨(R u71 Z717 71),Z1760,Z2682,Z3712⟩,⟨Z952,(R Z1952 u110 110),(R u117 Z2834 117),Z3896⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3998,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,(R Z1263 u91 91),(R Z2271 u112 112),Z3295⟩,⟨⟨Z513,Z4111,Z513,Z513⟩,(R u32 (R u31 Z1589 31) 32),(R u121 Z2528 121),Z3524⟩,⟨Z814,Z1798,Z2698,Z3761⟩,⟨Z1000,(R u71 Z2000 71),Z2859,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3942,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R u57 Z2076 57),Z2906⟩,⟨⟨Z368,Z4026,Z368,Z368⟩,(R Z1319 u122 122),(R u46 Z2337 46),Z3351⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u29 29),Z4137,(R (R (R Z604 u5 5) u15 15) u29 29),(R (R (R Z604 u5 5) u15 15) u29 29)⟩,Z1696,(R Z2589 u122 122),Z3616⟩,⟨Z868,Z1846,Z2766,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z431,(R Z4049 u29 29),Z431,Z431⟩,Z1462,Z2419,Z3405⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R Z4166 u63 63),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1736,(R Z2642 u123 123),Z3654⟩,⟨(R u27 Z900 27),Z1905,Z2792,Z3862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3982,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1213 u96 96),(R (R Z2222 u105 105) u123 123),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z468,(R Z4084 u29 29),Z468,Z468⟩,Z1512,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3489⟩,⟨(R u71 Z730 71),Z1774,Z2686,Z3718⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1971 7),Z2838,Z3901⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4004,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1286,Z2276,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z527,Z4116,Z527,Z527⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2541,Z3563⟩,⟨(R u65 Z828 65),(R (R Z1820 u44 44) u52 52),(R u117 Z2730 117),Z3776⟩,⟨Z1004,Z2005,Z2875,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3946,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1089 70),(R u57 Z2083 57),Z2910⟩,⟨⟨(R u1 Z383 1),(R Z4031 u63 63),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u31 (R u27 Z1339 27) 31),(R u48 (R u46 Z2342 46) 48),Z3359⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,Z1707,Z2594,Z3621⟩,⟨Z876,Z1850,(R Z2778 u53 53),Z3830⟩⟩,⟨⟨⟨Z141,Z3968,Z141,Z141⟩,(R Z1158 u95 95),(R (R Z2191 u44 44) u59 59),Z3097⟩,⟨⟨Z442,Z4054,Z442,Z442⟩,(R (R Z1478 u95 95) u125 125),Z2424,Z3417⟩,⟨(R u70 Z661 70),Z1744,Z2674,Z3661⟩,⟨Z925,(R u6 Z1924 6),Z2797,Z3868⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3988 u29 29),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1226 57),Z2257,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z474,(R (R Z4089 u29 29) u63 63),Z474,Z474⟩,Z1517,(R u57 Z2497 57),Z3508⟩,⟨(R u48 (R u32 Z755 32) 48),Z1780,Z2690,Z3724⟩,⟨Z979,(R u7 Z1978 7),(R u117 Z2843 117),Z3905⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4010,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2302 u61 61),Z3319⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4121,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u1 Z1650 1),Z2560,Z3569⟩,⟨(R u65 Z835 65),(R (R Z1825 u44 44) u52 52),(R u117 Z2738 117),Z3783⟩,⟨(R u117 Z1037 117),(R u48 Z2022 48),(R (R Z2885 u52 52) u64 64),Z3927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464316 ok2464316)
