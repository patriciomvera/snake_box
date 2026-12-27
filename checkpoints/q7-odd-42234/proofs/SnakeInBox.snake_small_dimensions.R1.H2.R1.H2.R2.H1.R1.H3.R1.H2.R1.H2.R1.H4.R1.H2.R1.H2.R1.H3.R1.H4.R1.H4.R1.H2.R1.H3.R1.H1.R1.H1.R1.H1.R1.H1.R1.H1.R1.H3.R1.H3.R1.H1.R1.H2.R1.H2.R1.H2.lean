import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 15704342535) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 69825364418639)) (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 139650057355316) (lf 128105521225897) (lf 128105521225897)) (lf 8412670172896167501956) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 4228177943) (lf 12470386349580669698066) (lf 1851570))) (node (node (node (lf 73733) (lf 3195157) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 14227767313) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969645944864) (lf 6376103969)) (node (node (lf 1319057) (lf 3195197) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 131407277777095)) (node (node (lf 963857191810515078) (lf 3490145) (lf 963857191810515078) (lf 963857191810515078)) (lf 401449) (lf 6241755205) (lf 15906726093)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 94902964506261946789871642) (lf 1761367) (lf 17248919741))) (node (node (node (lf 1630343) (lf 3244315) (lf 1630343) (lf 1630343)) (node (lf 6912548903) (lf 92369177608216) (lf 6912548903) (lf 6912548903)) (lf 13624713411) (lf 7181459491)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 15436824678) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154308) (lf 128108608430249)) (node (node (lf 119309428007049) (lf 3359083) (lf 119309428007049) (lf 119309428007049)) (lf 12148170915) (lf 5302214727) (lf 61030076833839)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 118761685827734) (lf 141304358756543))) (node (node (node (lf 1286289) (lf 3375401) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 1603340847750594628)) (node (node (lf 83418980840616371454885892) (lf 3162443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15906349229) (lf 128106595131529) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 3539313) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740181) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 1117012018828214424) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 140202699612375)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14631256122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 1892455)) (node (node (lf 2080563219) (lf 3178845) (lf 2080563219) (lf 2080563219)) (lf 16040452267) (lf 129207314800843) (lf 1941613)) (node (node (lf 10805813403) (lf 3408255) (lf 10805813403) (lf 10805813403)) (lf 170427658059798) (lf 46734814781461) (lf 3080313))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 1785873) (lf 99517413531813) (lf 99517413531813)) (lf 175926021586976) (lf 193520355475488)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (lf 118211393151171) (lf 127008828350631)) (node (node (lf 1261021641035644936) (lf 3375461) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97318323159184) (lf 14027432139) (lf 1067481769849749676)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 52232641372183) (lf 1933500))) (node (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912598055) (lf 116558433779736) (lf 6912598055) (lf 6912598055)) (lf 15235375299) (lf 15369789635)) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 1477224663142137864) (lf 136904835670185)) (node (node (lf 7969822186296669536392) (lf 3506539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 837768498751226002) (lf 7449862223) (lf 110621361574202983892762670)) (node (node (lf 2214846489) (lf 15704563818) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 119311441764505) (lf 140754602934462))) (node (node (node (lf 1417349) (lf 3506473) (lf 1417349) (lf 1417349)) (node (lf 1333088032240467976) (lf 128654135607336) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 125907571876035) (lf 1603340847750348836)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 7969930299079227113608) (lf 13355938164155175485482)) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447589) (lf 663631) (lf 7315529777)) (node (node (lf 2886000675) (lf 13422362631) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 122060489179290) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 11274616849) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044462) (lf 140202699579599)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 84023517438318590189256710) (lf 3211615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8781505959783715651750) (lf 1053962173263995074) (lf 59930565189709)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 1531270608053633044) (lf 141303956185273))) (node (node (node (lf 1105927) (lf 3375385) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 15435874321) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 6913040483)) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 7896134315035445444742) (lf 1044962122311188646)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 15906513101) (lf 7449960527)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 1540282755446259734) (lf 210015244632158))) (node (node (node (lf 7379382255801213173892) (lf 3195173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 15504007331)) (node (node (lf 46731190509587) (lf 3293511) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 1117020816129196200)) (node (node (lf 17044376608787) (lf 3285391) (lf 17044376608787) (lf 17044376608787)) (lf 33538661720085) (lf 16040730831) (lf 140203773485263)) (node (node (lf 2214830105) (lf 17046741118) (lf 2214830105) (lf 2214830105)) (lf 33539064504349) (lf 136903762026697) (lf 3162371))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (lf 117111747322053) (lf 130307497681093)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (lf 4228243499) (lf 8560262142083443753096) (lf 130307900334283)) (node (node (lf 981886983818403986) (lf 3375481) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163571364) (lf 663625) (lf 1657385143260282928)) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 6241820701) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3424531) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 12482723857) (lf 55528894341157) (lf 55528894341157)) (lf 4228358193) (lf 1144036915530088606)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 14631370824) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 118208171532435) (lf 3375457) (lf 118208171532435) (lf 118208171532435)) (lf 401455) (lf 7315497035) (lf 13429720636300764741676)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 136351858458792) (lf 14497259668) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3490073) (lf 581639) (lf 581639)) (node (lf 2751782947) (lf 16643981329) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3391811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 128657222615126) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 128108608659657)) (node (node (lf 119309428007063) (lf 3424615) (lf 119309428007063) (lf 119309428007063)) (lf 417811) (lf 5436465227) (lf 7449927727)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 122609976533143) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 1035923583082487942) (lf 98967321215016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412161093) (lf 1876069)) (node (node (lf 46732801155093) (lf 3424585) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 128106595147913) (lf 61030211084331)) (node (node (lf 1270046982769180699) (lf 3441009) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 11363464594523139899412) (lf 14966972615) (lf 1144045712696983758)) (node (node (lf 88521290514576) (lf 10200743943) (lf 88521290514576) (lf 88521290514576)) (lf 103916399665325) (lf 1117012018962530504) (lf 3227907))) (node (node (node (lf 647185) (lf 3391789) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 125356405981236) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449600047) (lf 1486246156383649867) (lf 131407411962027)) (node (node (lf 4093878299) (lf 3473785) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 5704933443) (lf 811059)) (node (node (lf 15235063971) (lf 15301640199) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 8523604055) (lf 3260681))))) (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 15704580202) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 69825364418591)) (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 109963645616186) (lf 128104984289417) (lf 128104984289417)) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 2080579607) (lf 3473751) (lf 2080579607) (lf 2080579607)) (lf 16040468655) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 3416479) (lf 6241361941) (lf 6241361941)) (lf 1396149972701069334) (lf 1744981) (lf 2039929))) (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 175926021685296) (lf 6376005665)) (node (node (lf 1450129) (lf 3244349) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 139651399532616) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 131407277777063)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 7315497029) (lf 15906726061)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 52232641470535) (lf 2097388))) (node (node (node (lf 1122313) (lf 3277083) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 98966247473176) (lf 3154436131) (lf 3154436131)) (lf 15235326147) (lf 106993846205060452603936802)) (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 15705260138) (lf 4094042157) (lf 4094042157)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 6789122479188201341064) (lf 3391851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 6375989323) (lf 69826438324271)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 122060220711062) (lf 140203773386943))) (node (node (node (lf 1417361) (lf 3408169) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 14631108648) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 1603340847750594596)) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488486564) (lf 128107668971721) (lf 109411845445267746617638954)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995749) (lf 5436465229) (lf 7449976913)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 12685058221) (lf 122610245001371) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 17046757502) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 122610245099679)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 125356808634426) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 61029808365639)) (node (node (lf 47830836371475) (lf 3244381) (lf 47830836371475) (lf 47830836371475)) (lf 12819226791) (lf 129207314768067) (lf 7315742821)) (node (node (lf 10537361557) (lf 3441023) (lf 10537361557) (lf 10537361557)) (lf 170428463366166) (lf 51132995510293) (lf 3080313))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 1786001) (lf 125905692598437) (lf 125905692598437)) (lf 175925887369248) (lf 193520355377184)) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 126458065109076) (lf 102816082649251) (lf 102816082649251)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 1261025489527685128) (lf 3391845) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1466419) (lf 13758980293) (lf 1957999)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 1540282755446358086) (lf 17181802684))) (node (node (node (lf 79791760605864921497911300) (lf 3391779) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1017924579749298371) (lf 15369789603)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 119310502125765) (lf 1117020816129425608)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 14027448523) (lf 140203773485287)) (node (node (lf 2214846489) (lf 16643981317) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 136903762043081) (lf 140203706269886))) (node (node (node (lf 1679493) (lf 3522857) (lf 1679493) (lf 1679493)) (node (lf 1333091880732508168) (lf 136350717116456) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 117111747289283) (lf 130307766132963)) (node (node (lf 99516339658901) (lf 3391821) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 8560226109437932765320) (lf 131407546245347)) (node (node (lf 120409073868947) (lf 3506547) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447573) (lf 5436448841) (lf 202317522370640)) (node (node (lf 3422871587) (lf 13422878792) (lf 3422871587) (lf 3422871587)) (lf 516155) (lf 14698496154) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 139650796044446) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3506487) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58826892337187) (lf 139650460008506) (lf 58826892337187) (lf 58826892337187)) (lf 56630687883331) (lf 1612349146651181126)) (node (node (lf 87421443301523) (lf 3277151) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 1679437) (lf 59930565189677)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 1531274456545656852) (lf 141303956054201))) (node (node (node (lf 73735) (lf 3408153) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 15436226662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5570601027) (lf 7181475939)) (node (node (lf 3422740499) (lf 3506497) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 14631485526) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 15906480325) (lf 7449960495)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 122610110881991) (lf 210015244632126))) (node (node (node (lf 7379454313395251101828) (lf 3227941) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 15772442819)) (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 128107132035271) (lf 1117020815994978472)) (node (node (lf 32437673631771) (lf 3342703) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 13893198023) (lf 140203773485231)) (node (node (lf 270365) (lf 1187847) (lf 270365) (lf 270365)) (lf 4094074925) (lf 119311307448473) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 116560312827956) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 130307497681061)) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468971) (lf 1663051) (lf 130307900334251)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 114912791199888) (lf 202317522141232)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 516143) (lf 1567303803253391388) (lf 3178761)))) (node (node (node (node (lf 1597603) (lf 3490067) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 12483436602) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358177) (lf 1144036915530023070)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217821735768159698950) (lf 131407277777123)) (node (node (lf 711652314142883974) (lf 3408225) (lf 711652314142883974) (lf 711652314142883974)) (lf 3288703017) (lf 5436448837) (lf 15906726117)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 136351858458776) (lf 118761551593620) (lf 140754200232120))) (node (node (node (lf 1122439) (lf 3522841) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 16644186232) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 6913024067)) (node (node (lf 10134659219) (lf 3424579) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 136353804124246) (lf 3288703019) (lf 3288703019)) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 3457383) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 5436465223) (lf 8523735119)) (node (node (lf 14966579355) (lf 1785861) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 122060287959238) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3211559) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 102265856147496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 46732801187861) (lf 3457353) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 114912455598217) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136010772) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 88521290481808) (lf 10201653272) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665309) (lf 977398781112287384) (lf 3252619))) (node (node (node (lf 385055) (lf 3457325) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 126455917625396) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 3539285) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91277957943850287122169894) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 4228276263) (lf 5704933395) (lf 679987)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 6376054815) (lf 3293449))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 12913288357382309134366)) (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 1062975421309026468)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 6241624093) (lf 3359103) (lf 6241624093) (lf 6241624093)) (lf 170428463464486) (lf 51132995625029) (lf 3080313))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 14362001425) (lf 125905692565667) (lf 125905692565667)) (lf 175926021685280) (lf 6241787937)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 3539297) (lf 18143619768341) (lf 18143619768341)) (lf 797232803100295312) (lf 7315628109) (lf 15906676941)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 52232641470487) (lf 17181802684))) (node (node (node (lf 40134926082057) (lf 3391773) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 102264782405656) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 15504023779)) (node (node (lf 12013756563) (lf 3293509) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 16644784248) (lf 7315267629) (lf 7315267629)) (lf 1477220814650114056) (lf 136904835899561)) (node (node (lf 7969714099905612644488) (lf 3441003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 6375989319) (lf 69826438291535)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 119311441764553) (lf 140754603065566))) (node (node (node (lf 1679505) (lf 3424553) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 97926681115943859833552900) (lf 1603336999258325028)) (node (node (lf 117108257235091) (lf 3244363) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 128107668906121) (lf 13355938164705535279146)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995733) (lf 5436465225) (lf 7449976881)) (node (node (lf 3422855203) (lf 12482723847) (lf 3422855203) (lf 3422855203)) (lf 12685058205) (lf 14899962058) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 10200743953) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 126456320278586) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 5838659603) (lf 3277149) (lf 5838659603) (lf 5838659603)) (lf 16040452263) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 12684861595) (lf 3473791) (lf 12684861595) (lf 12684861595)) (lf 1396149972701069334) (lf 1531274456545771588) (lf 3080313))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 15301640209) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 193520221159456)) (node (node (lf 3422724115) (lf 3408193) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 128657088397396) (lf 129204361715875) (lf 129204361715875)) (lf 127008023044291) (lf 1071984270166999238)) (node (node (lf 1261025489527668744) (lf 3424613) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 434227) (lf 15906480331) (lf 7449960551)) (node (node (lf 86441664369572614550798358) (lf 12483338298) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 1540282755446358038) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3522851) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 14630977560) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 15772475619)) (node (node (lf 46730922074131) (lf 3227975) (lf 46730922074131) (lf 46730922074131)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147973) (lf 1117020816129425576)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 14027448519) (lf 131407411994831)) (node (node (lf 270367) (lf 16644087928) (lf 270367) (lf 270367)) (lf 4094124061) (lf 119311441666201) (lf 17249067257))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 1333091880732491784) (lf 139649252048936) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 125907840311491) (lf 128108474425541)) (node (node (lf 117108525703317) (lf 3195219) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 8560262138234951729288) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973625493) (lf 5436448841) (lf 202317522370608)) (node (node (lf 3422904355) (lf 14227767303) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 122060489179290) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 1144019321196232862) (lf 1144036915530088654)) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 56630687948871) (lf 1612349146651181094)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (lf 3288719401) (lf 5436448843) (lf 7315693645)) (node (node (lf 846764701413228692) (lf 1089543) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614182553) (lf 119311307415701) (lf 136904835801273))) (node (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 15704342545) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644342851) (lf 6778806339)) (node (node (lf 5570224147) (lf 3522881) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489772093574) (lf 1071983720075411622)) (node (node (lf 101715094462601) (lf 3359079) (lf 101715094462601) (lf 101715094462601)) (lf 483379) (lf 1062963875027697860) (lf 8523735143)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 122610110881943) (lf 210015244501054))) (node (node (node (lf 237585) (lf 3309861) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 136349643374616) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505150531) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3375433) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 128107668906183) (lf 1925227)) (node (node (lf 32437539397651) (lf 3375473) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 14966972619) (lf 140203773452495)) (node (node (lf 270361) (lf 1105937) (lf 270361) (lf 270361)) (lf 4094074909) (lf 136903762026649) (lf 3195139))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 117659824472116) (lf 128105521160359) (lf 128105521160359)) (lf 125908377215173) (lf 125909316706469)) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243495) (lf 43435877294147) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3424633) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 114912791167120) (lf 202317387923504)) (node (node (lf 11476967587) (lf 1785863) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 873787397950718084) (lf 3522835) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 13422362641) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228259873) (lf 1144036915261587614)) (node (node (lf 663569) (lf 3522875) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 126457259802696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 128108608643271)) (node (node (lf 963853893275631750) (lf 3440993) (lf 963853893275631750) (lf 963853893275631750)) (lf 3288703017) (lf 6241787981) (lf 130307900350669)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 136351858360472) (lf 14295793812) (lf 136904768684216))) (node (node (node (lf 1237127) (lf 3162395) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 17046683665) (lf 3154452519) (lf 3154452519)) (lf 97322144410151951708749891) (lf 6913024035)) (node (node (lf 10403094675) (lf 3490115) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 119307280490633) (lf 3506535) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 6376005711) (lf 8523735087)) (node (node (lf 12819095703) (lf 1785989) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 999917878962077846) (lf 141304358887647))) (node (node (node (lf 630829) (lf 3227943) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 55531981545509)) (node (node (lf 83417800140907063963435012) (lf 3490121) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992677) (lf 128107668906181) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 88521156264080) (lf 11274616839) (lf 88521156264080) (lf 88521156264080)) (lf 12685107381) (lf 1117012018962530456) (lf 3260675))) (node (node (node (lf 647215) (lf 3440943) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 128654940913716) (lf 128105521160357) (lf 128105521160357)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 4093911069) (lf 3539321) (lf 4093911069) (lf 4093911069)) (lf 4228276247) (lf 5839151171) (lf 203416228479026)) (node (node (lf 12013854883) (lf 15435874311) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 8523604047) (lf 3326217))))) (node (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 122610245099727)) (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 5838675991) (lf 3539287) (lf 5838675991) (lf 5838675991)) (lf 12819226795) (lf 129206509461699) (lf 1071985919098699946)) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 170428463464470) (lf 51132995624981) (lf 3080313))) (node (node (node (lf 565253) (lf 3326229) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 14362484822) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969645944864) (lf 193520355475536)) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 14631469140) (lf 129204227498147) (lf 129204227498147)) (lf 127008023060679) (lf 131407143526599)) (node (node (lf 1261025489527685140) (lf 3309923) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 97318457409680) (lf 100344827939109294114947140) (lf 15906676909)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 47834326425623) (lf 2097340))) (node (node (node (lf 79790579942186610048679940) (lf 3359007) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912532515) (lf 109961363914776) (lf 6912532515) (lf 6912532515)) (lf 15235342531) (lf 15772459235)) (node (node (lf 801725406134829203) (lf 3342661) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009381) (lf 17047437438) (lf 4094009381) (lf 4094009381)) (lf 1477224663142154248) (lf 128108474212521)) (node (node (lf 7969822190145161576596) (lf 3457387) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 7449731143) (lf 69826438291503)) (node (node (lf 2214846493) (lf 15704342533) (lf 2214846493) (lf 2214846493)) (lf 1548349) (lf 136903762043093) (lf 140754603065534))) (node (node (node (lf 1286277) (lf 3457321) (lf 1286277) (lf 1286277)) (node (lf 1333091880732508196) (lf 126455112319016) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 117111478853827) (lf 13134568224772871192612)) (node (node (lf 117108525670547) (lf 3293515) (lf 117108525670547) (lf 117108525670547)) (lf 3288719403) (lf 8560262142083443769540) (lf 13355929156955920744490)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (lf 99517816152213) (lf 5436465225) (lf 7449747505)) (node (node (lf 6644080675) (lf 12483354682) (lf 6644080675) (lf 6644080675)) (lf 851282596235411612) (lf 14899962010) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 10201735192) (lf 55528357404707) (lf 55528357404707)) (lf 105015844126878) (lf 140202699612319)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 128655343566906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834057990211) (lf 56631493189671)) (node (node (lf 5838725143) (lf 3342685) (lf 5838725143) (lf 5838725143)) (lf 16040583343) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 1531274456545771540) (lf 141303956185305))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 15302008932) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 1859683)) (node (node (lf 5570207763) (lf 3440961) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 127008023109831) (lf 1071984270166999206)) (node (node (lf 84122774184073) (lf 3457381) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 14027432133) (lf 8523735147)) (node (node (lf 10805829787) (lf 13422362629) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 1540278906820018198) (lf 69826438225983))) (node (node (node (lf 6198790635083801870468) (lf 3178789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 15504007363)) (node (node (lf 29139004465171) (lf 3260743) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 110514274869385) (lf 1049465172316979368)) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 14966989007) (lf 131407411994799)) (node (node (lf 2214830105) (lf 17046683653) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 136903762043033) (lf 17249059064))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 102266661453876) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 128108474425509)) (node (node (lf 117110136316053) (lf 3342675) (lf 117110136316053) (lf 117110136316053)) (lf 3154468903) (lf 8560262142083443769480) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 663629) (lf 1657385143260282928)) (node (node (lf 6644129827) (lf 14228185172) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 6241820749) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3391763) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 139650795946142) (lf 1004422578034032798)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 1612345298024710182)) (node (node (lf 118208171548823) (lf 3342687) (lf 118208171548823) (lf 118208171548823)) (lf 3288719401) (lf 5167996997) (lf 7315693613)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 101716906541208) (lf 14497259716) (lf 140754200363224))) (node (node (node (lf 319495) (lf 3473689) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 6778806307)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 126458199326806) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 119307280507017) (lf 3408231) (lf 119307280507017) (lf 119307280507017)) (lf 417827) (lf 1695823) (lf 7449927759)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 119311441649815) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3326245) (lf 368657) (lf 368657)) (node (lf 1035920284480454790) (lf 139648178307096) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042021443) (lf 8634112179769926238370)) (node (node (lf 46731190542357) (lf 3408201) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 119310502125705) (lf 61030211084387)) (node (node (lf 1270031589472165906) (lf 3408241) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1387137825643986964) (lf 16040714443) (lf 140203773452463)) (node (node (lf 725166411895472272) (lf 1187975) (lf 725166411895472272) (lf 725166411895472272)) (lf 11658617006051033448476) (lf 136903761928345) (lf 3219847))) (node (node (node (lf 385041) (lf 3326251) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 14631206964) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3473749) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468967) (lf 1486230763086635074) (lf 131407411962059)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 5839167571) (lf 811091)) (node (node (lf 12013838499) (lf 1785991) (lf 12013838499) (lf 12013838499)) (lf 1040447) (lf 6376054863) (lf 3227913)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 13422960712) (lf 99517145063587) (lf 99517145063587)) (lf 4094042145) (lf 6376104017)) (node (node (lf 1187977) (lf 3178813) (lf 1187977) (lf 1187977)) (node (lf 10994736881380318609451) (lf 128656283091016) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118210990497987) (lf 128108608643239)) (node (node (lf 963857191877664902) (lf 3473761) (lf 963857191877664902) (lf 963857191877664902)) (lf 401453) (lf 7315529805) (lf 130307900350637)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 118761551593620) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3195163) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 7181459523)) (node (node (lf 12013707411) (lf 3178821) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 15302606948) (lf 4094009387) (lf 4094009387)) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 119309428007061) (lf 3539303) (lf 119309428007061) (lf 119309428007061)) (lf 12550840499) (lf 7449747535) (lf 69826438324327)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 122060287959190) (lf 141304358887615))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 116559507521576) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 83418980732527781374738436) (lf 3539273) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218149) (lf 119310502109321) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 3506545) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 1117012018962432152) (lf 3293443))) (node (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 136351522422836) (lf 128104447385737) (lf 128104447385737)) (lf 8412670172895966150788) (lf 1062977070778040516)) (node (node (lf 1677910035) (lf 3408215) (lf 1677910035) (lf 1677910035)) (lf 11879702695) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 3422871575) (lf 5839151123) (lf 1859763)) (node (node (lf 15235080355) (lf 15436144742) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 8523603999) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x267c1c980fd1332264c0128021003e2c844d1832104da218c3f388f317fa26cc077814900a61af460e8bf496431b1435f8c1b137e270c4d78c73186a308a497cc85181a267c1c983f70f3a17544d98bfd16423192432c9b7181a267c1c985cf0f3632144db8c0d133e0e4c2e7879d01fa009401083f7125e268c190826d10c2218c43288690fe21f9c3f487ed130a23cc45788dd0f6a3174214492f8d8a1afc49789bf13860e04318873517ca31ca63fcb6b12512fd636186bd18fe2fd2497c6c50d7e26fc4e18c730e6a24bc3d987eb131931fe4e18c7f137d22864c088a0994f18e4652c48d0d25328e3238780994300940118c9d865a2f4a621c53d188531760138023004217d431186210b2626cc2df85c30b8a120c62e4c0d981a32744e54c9f870210a264ec02300421e244bd87ed107220560ea812c8fcb01fc3f28814981b041c6064c9b8f7210a464cc7670c55325e2b8862a992b31dc3d84c93926a261c46a4c918efe1c02647c16b0bd931366268592991b23cc4c1891a977b009c0108bbc99171dec2c84c2391ae30ea60bc6250991303661189b7182e0fa46458c0d139d322e61183f7182f008c01081d5025a20d43f488af182d322621f84b2984732141fb8c22990f1aa43c04c23936e03f401380230042308c2e589af03aa04b441a88370fd21fac48e88db0ae218ac26185f50906170a611cc23190b1f344e74c23936e03f46114c838bea18aa611c023004207540968c23106132061ee87a898ff318c6394c7d82d60f12435c7ef10d531ee3a287b098f325dc4324c77975e24a263acbcb16d131ce0138025173d31c623a867e98df0c645c24c6d8e6a31ae318869298d318c434b4c678c621cd434a4c658bf21ed2631cc3510c531863088c5f8eaa1f1262ec4c3135d316e25386ac98b318a462bc7b118ab2ebc48c4c53804a008c010812d06b631466208832989f0c2c0494c4d91ea18b4625c7e912392c8659089849893120c3494c47988222b2622c8390fda25ec3c44c438a7e1ec25fac02500421b245fa4c419306220261fc5f5187b2e643d84c3b804e008461cc571099130de46b8c35930624aa619cb0110c130c6491883897032e043d94c2f96d62462616c4710b2d30ae4458c29930e22aa613c7e912e9309620b8307078520f64bf883c98471fc44c28be30f6930864578c1f8fd225d43c34c1d8482270a60dc6c9177530663da85490f65305e2128c15878e1e9a609c33f077d20fe4c0883e982300940108c0f864209b2606c7c9181718244dd4c09980221fa603c50b0bd530163c48bb10f69300e39d87b098031fc44c287b497ff0f741df4bfd804e008c5fdc5770b21219e3f5886697f3181c28485ec97ef1c9c0394bf584d2268a5f9c5f50f612fc62e3879c97df171c3cd4bed8bea1ed25f5c5cb0f2d2fa646b84c897cf2c0443f4be592561a543f3893697c717d42df4b9b9736219a5f0c60b0b852f7e57d888a97bb1cac3574bdb96e60d4a444c7ef11112f665ea88f297af26143d94bd58fce25cc3c44bd38f1625cc5e8c98311020d5a5e7c7ed11f12f3624185c0979716445e4c92f12ba23da5e3c357178b23e45e1c923110d2f0646b8bbf930623ca5dec5710e6a13243d98baf11a92eee1c8879c97730d5c5dbc665176b2cac4424bb38e6a1e343d98bb192e22ebe4c38984975b1e345d5c69317532dac4b84ba78cca2d0e5a1878a974b25d45d1c97712b12e8630485c2973f18c43324b9d91b62e6e4ae897897332bec4c24b9792de217244bc7f1112d2e56012802306ad2e4e2538b76972311d42784b8f971621a25c2c07f170a20325c6c6b70f2d2e2e3f688dc97131f4c41e8156970f12542d585490d252e163eb883f02ad2e0e4808b8192ee262a5bfc4a70d612df640788cd92de23325bdc48d09892de624a85aa96ef17142e04b758d721ac25b9c78b16832d044404b71894e172c2e04b6f908621ce4a8887296db0cb412083570d2e21fc5b5c98712692da622e866496cf18c43314b658b8e16fa5b1c32d130a262c3f887e910fe22ac4478355084a04941c34b6185ce0a6a5afc6830d0214cc23c4b558ab62d525aec7570ab6024a5adc2b10e0d2d66319870b0dc12d5e12786bf0d6125064c3894096ab0c3c0494b538ca200725a8c52d05aa01ca5a7c2ab07892d3629687a296970ec42f34b4985420f025a3c6510f012d163258780968724ac5a0c98312e52cfe087810d16752cf6448893b92ba24ea59dc24704922ba6574800896730d4c1038684966f030c3c04b35881a184c3e54b3381920d5a598c3bf165f07042f34b2d82d6179a595c7eb125d2ca60838386964f1f9c4408354964b19343c04b238faa0022590c7f111e12c7e342867f0d8a08c2583c00904322c1a58ec3e115e92c6e380870705c214b40394b198f9a1f2258bc80d162b017c3eb880096271cb434a4b118fa6034c587c7d100112c36329850b0e092c2e06d8b0980122c1e02f87d112fe1ffa582c78b070a2c0e4b88b01930e222a57fc7cd0f892bf63e687c695f71fc457cc9710f092bde49a869295eb1c8c390807295e71424578c60d0bc92bbe20087b295db129c2dd449d893a2bae282844a95d301fc3ea898110192b9e406807e95cb03240634ae392c6261c4b84ae18886110437f4adf81de166a56ec02b017a062c0b6808100e5) (ReplayFast.packedGroup 6 0xa3c11b8391072a285c507821104320cb43858d4b1a9a289c083877d071210cc2bb857f1116288c00487f10ba21f444188a1f0fa61f6c22d8d049a9b172c2e38a1f08ba288a6a5c92b0cc135261fb8d47870a35065c0888e8faf1f5c51b892b164534f63d083bc9a6f1cac3564d1587ee0e2a591c633101b1c2c33047d78fc228dc32c806500c61ca432f844d14660974495863313a626643c289750fd225643eb880d1a2a287c67c84510ae2288c3ba876b0b922c8c3998a0f03c2092c07f8d318012216c3eac9810fa93456052809f0d82129c2754b2385821e144ba87e912b224744b887f11116197c31989d31332025467c845b08a215c4511876b0b921cc43978733141e28fc68a810307d201fc40587d30ffe017c0e88d48901b1e144bd87ed107225d43f48959115e25c43f8888b0cbe28cc12e89431256081c31989d31332028c04f880d16460a3c3608a1f0ae21dd41608389065a34c2591c25d13a626641c4832d142e34c41c782c705822176507884783aa10aa406c65f1466097410389d31332028c04f8095046e078414486c1143e33e422d857114461dd43b585c905820bb4507824b10b21f4c3ff884f00be086c3edc0d503a2049a3ebc78512ea1fa44ac89710fe2211c32f8a3304ba081c4e989990146027c04a8a27101a08dc0f082890d82287c22d84510ae21dd43b582c105da1cc4125885910b621743e987d70fb61ffc3ea880f00be002403f81d3021a05442fd83f5035920365138207089a197c3c289710fe2222c47e8d37020e283c086810f01fa25d43f48959123a22bc3c18943110218cc4e98999012a34f41c283e91a820e3c50b821104320fdc1f98a3f1a86351c20e8d490ed615c42b48a1f00fe174c4068a230fae115c5914d498e561d9c64187ca9a8f1db43ba842b0e62146c6a2c1d3162f2c5c03f4d43878e1ea26a0c0a30142027c14781430d82032450f85d90ae203bc3ba8a171a7f10641aa4d3d84ba274c4cc832d06fa34c469dc2c71a730b042114d37944e34dc5078d390b5a17d42fc8a3f1a760e3c1c4832d142d34ee051809f050a0a3c351869f0f961e041f4832b071934e63bd83889a6f289c3c180a5013e048c2ef83890d8213ac3bd8d35890616ba699c1070b5d34c60f283350672086c42787d30fa221b400484310dbe33ce67986e69a1b0b1c160842a81c304ac3e981cf103e0382462c10707111f8651b86330e161cb43f04801992613023f0c25d1256081c4e989990146027c04a86611a1a28ec3c2897112ea25ec3f887e90fda24d44ac88390d2a1a4c3b5876d046e0784217851b097614ec16082851002285c10d838f109e214442a8a0f0fa61f5c3f08d0f0fa21fd446280090096118406681289a1b11343448d0d143e117451185c7144e2bde24685710ed625544c38af69a1b0294051809f010a020c4eb85cb0d920a2468684ea900323cc44089d3133202543c2897112ea1fc43f4888b126a256434a86930ed61db4217851b097614ec69887d70faa2004460800900be118419980d10af60d540c2858e9a630ba44e98095101a232c03f84971a5f0fd40878d2d865a0e1a695c6e90dc2146427b4d298e7e32c2693c1cd07ea10a2692c391051d348e38487a29a4308dc68d4d1f8aee289a68ec0d506a92fee06c8bfa9a371a5457dcafb126934660ea862a9a2f0f242124d1593a6266404a83850716079419c810315d1344e1ee87a69a2307540954d0f93a6266404a80ff02062cea686c25b003612da685c32f07920d4a684c70b19f1341e3048a2a9a0b1ffc02f4d03842e2da267ac5f519e934061448a1299ff006c2874cfd8aee33ee06c858e99f311743304cf788ba2d0c3304cf58bca28aa679c2f3053533c61998b0e99df2f2c3304b0f8fa62c3a676c48d0b5533ae3c280d919d325ec5e7858e99cf03641aa4ce5976a198a3dbc3f10f6d23864bf88e099c71104295847e99c31fc44c28aee99bf030c08d4cdd8a6214bc33f4cdb84a61ac266cc2530d5d335e322868299ab01140964cd3957a171c5584cd1894a1ab2667c5c90b8133362fa8c22999711a43414cc9996a26ca663c24d051533165ec85909987257446d4c0b90ca302c65089a699831c2433f4cbf846e1ad265bc4830d69302e6058865181a267c65b878912e625e43f387eb11e6236c5fe89b30ba630ec4d74cbd846e0e1265dc40118c92dee013802116f532de606899f136e173465b89ae99730bb42144cb790ca1e244bc87eb11b630ea65ac78917fa2efc4b94c0b90ca30344cf878912e225cc3f887e7130a23cc6058bfd136632ce0778598981703f460589b699630fdc3d94caf8c5e08dc3574cad87261e6a62ec3930f31304632686ac96431e84340486593963174606899f10ca269c65689b718222c82656cc0d133e173c3cd8c0d133e21944d38c11804a008c1ca89a3065a0d5c44087e710c63042642c7090ee131764e58c5d10ca269c0128023065a0d5c43f87f1130a3214655c5f9184531764e58c5d136d32a65da835a98bb30344cf85cf10ca269c07e802500460cb41ab887f0fe22614605c5bf0bea308c60589ce98470fdc3da4c1d8bf231945facb830b5524064bb890097cb261c47e492f8ae223d4625862690cb2194606899f072624bc590c79b0baa175c4d989af17fa23cc3f38c22925f2194497878f181a)) (q (ReplayFast.packedGroup 6 0x37961c28de39316223e4bb888e9bc3262c6efc9771271377610b8353176a2da2674cce90f15376e39a872f146628dc6ecc64d0dfd375e3c489711bab1fc44c28c229ba718c412386949ba30f241d24dcf891a15c42d588fd0fe224643134dcd80c626740fb82309b9724146a8c92311252b8e5718d509b9304fc09c80c692c71fc44b1877c9b8f005c00c86569b8b23fc4c189649b87029404f808513ae01944ce84b708fe13aa5a9c9d7133a193c5a94dc183aa1e243148c4b989625d26dfc21706b536f635b8a33048236ee190826a9b73041c0ea85ad11fa1fc448c86289b6f07543144db597ca25c26d9cdab06a936c61ee840e9b5f0c843b64da5947e28dc0708da49b5b15dc2c64be797ce0e1a6d5cbe510fd36a639787b09b4f120c2754da58bf218cc3858c958e5e32543314d55876205b263ac1070b5922060708a370c6603246aa8a0f1102288c49585cf0bae289c50f857708ba31d26d1cb4316d124ae51d8a3701c21f9e319878512e61f9c4958da18e16198a440c0c90c6617540778a3b142e1e144b987e7110224ac33187091b3f350c1ad4d9d87221e626cdc5770b1d1ffe02f84f711c21ffa6ccc5771b2f1df4571cae30f1536563e687a69b27075464b4d918c66198a6c7c50f0bd9355651b870b1aaa28ec0708a370c6636365a186629aab048c042806500c226746838a270b8e3552683ca370e16341a6c5c0170032195c3c048b5932210943f7c7ef1169361628785ea9a0f038451b86331b0a341c6c4c9850fe2361e49486629b0b196403280630e521e8a6c1c72d0d25360639f86929aff0f1c064836b06b6285a683c7cd147e222e39784218bf21ec2070ca370c66081c07087e71066223445689370fda28ec683888b1426085c50b8421067e35861ee8370884318cc103888b1426085c50b8a1b084203246a98a271ac2283c2ea85d71446287c2bb845d0b2223c43f889631aa135865098a1b084203246a98d79144d354e2e585cf143e283c0ea8cd48843081c050809f06ea0de419583c707d60e1c1c280fd04be050c21081d5141d341e3f68a3b01c21f9c46b88ad111a20cc10387951a0e285c1c883931426283c6a98a1b07d60cd41c38385020e08dc12f82610482289c51985cb1a9a287c26281d50906108409686b1078e03243bf83769aa71fb451d80e10fce22346838a170726283c4198207067e358451381071aa635c26b0c0e10fce22343f68a3b1a0e285c19f8393141e0e445098833040e172c50f81d5008a04b46a9c0c91a9f0f741bb4d078f2a1e4c10380a3013e085c50983950512283c11b832d07120e1408383e907ee289c51f8d070f912f5622e8c389607090434a48db84be1db2445c0a3013e0a1414782370d7e2c4c51948398ae21daa406c5710ee91fb65ea80e08fd7123434b47d78e7e1a52070ca3712ca1f5c509880d14763584070839d0f1625d43f488af12e21fc44458217142e18cc1ae83c7040e354c1ee877b14360fac3e9c38504be108a070c80d14762c0c3eb8a130f1625e43f588db12e21fc444587d3042e285c4b28207146e18cc0708a0f01de174c1bb8a1f06560cfc6a78a1b07d60e1c1c285a704c235b426240e1901a28ec58187d714261e2c4bd87ed107225c43f8888b0fa6160c10b8a17041625941038a370c66274c4cc8d7f06ee0cac6a7857d0afe041c1c480091ae2098407087d09aff203451d8b031afb1e2c4bd87ed107235ee0648d79820e35c26bbc451090a13126bac57d161d35ce2fa85e49ae307540934d618fa6203451d8b030b421f5c5098217142e081c4798a0f0f1625c44bd87f10fda222c41c8d6106e20de419580c9020e0e2413081289ac31f4c581880d14761f5c5098207042e285c2d088f31ac2283a6b7c1070251357e0838d5787d60e1a479c0a1013e02044eb80ef06ea050c1a181208fa7203458187d71426085c50b820b042a259449588f3146e288c38887d29aab03d400c80bd0a1e17ac51547d38c66288c2bb8d4f0b42081c2ee87d30b1e03246a983748fa718cc2bb8d4f13a6266404a85f100be1ffc3e987d11aa6355422b8d569aa704fc6a98376960724ac51b8633144e2c0c3858d5e960720343eb8a27073a2c0a6b6c44d0b3935ae38487a89ad3090434b4d5f8b9a172450f8cf914452c0e3eb8a13101a28ec10b8a170416085449588f3040e28dc4e98999012a357c50785cd0b92287c511845d0e222c0c06485931acf16446b2c5f11ac715e42bd8b089607028404f814306f20dd407e83dd0656286c1f5878b16060e1a6afc7d71426203451d8217142e19646af8d61878e0f7450d81d50f1a25d43f483eb115e10926afc06500c6357639487a897af0fdc5eb4ba386820d0c00e47118c661c4422f8660901b24ac51b8633174620326adc3870256356644589871061355631985771a9e1644064837497471f5c509820b042a25944798a370c66274c4cc80951a9a289c5d18a1f0ba2175c5118a0f08be115c2bb8d550b1e17c402f87ff0fa61f446abc00906721df26aac9d31332025406680d716112e8e3eb8a1308ba288c2ea8a0f008a3534513865f0ae22e8a6a9c3dd1436354619a877c974707545d14d4f86561df26a5c7cd0f452e8e083832102561dd43f0cba310691f5e4b28207146e18cc4e989990146027c04a87e114661f5c51d86bf0512) (ReplayFast.packedGroup 6 0x11fe017847e88f700bc23d4481805e120211ac02d046908ce0168232846300b411841d78142075a7a4c02b1e913b462958ed099c700bc6714f9d8d8a1e7269ac38b070e08dc3bd8d350d653e6e10f822905691f46318863b0c7a002410e87d112fe213a7ccc779066e086c33142cf859e0c9a7cbc5090bc93e5670f87b29f271ac411b8d469f231424326874d0dfd3e3e21f86b09f1b3154315494792ba251a7c5c46919ad3e2620387b29f0f01340a64f85846e120c3584f838dea17aa441c97711053e061a383be9287260c4a14f7f88e61a1a7bec71d0dfe14ac33f4f7b83760efa7bcc2a90779202e405807e9eef0b5415a4f75891a3c42232c4c7099210bc2324f7385f20bdc1c24f7188123dbe2ff87b49edb35ac3ba480780be24544034f6b8eee19827b4c76d1ecf307c4ac4f6580863d8e189828e92b7256c4ae891e9ec30cb408383891b9616c27afc2371ebb03f41c44f5b8fea1f563ea8008992332441de48c392de230a7acc2eb05d20e127abc3c707793d5639a84209ea70f1c7a8c0c906a93d3e3bd8c74918326044604f4d8d921e627a5c70b15591e7e36485d70f3d3d2605e818b01f13d1e0fa82349e8b01340a14f4383fa07ec1de4f41856a0ef279fc72b1e7b120c3564f3b9c3e1db279cc04d0bae052a79bc10714913cd611b82869e672e0c63a4f318bae1e72797c74b0f953cb6123863d0d293cae36485cb0f3d3ca639f87b09e4f0ac41de4f25893e1702791c33f07793c8622686649d0b0d1c7424f1f8bea16ea78ec49f0b753c6e30487ca83af06bc0c481d69e3307143154f119e221a4a78bc6c50f3138763b589359c3a24d278ac6c91be53c4e364879c8a0f141c2254f118eee16ba787c98b0f613c36239867e9e170f141de818d16353c2603f880b0fe53c1e3848774919325fc4644f058cc619a431a8460927325dc49c86949e070cd420083a49e0301bc03687289dff1e9c614c5e70bca0b840c68b4d00e5104e0de81c116c91046209808d082123f60ea8c75084a30a447e4efd891a1e146da85b09df738845774b81970224e277cc5f70c5614ec2d54ef780de01c41f34ba98f0e2ea434b4ef586ea0dc40c980f496bf2d7c779c02f0d053bc619a8eef87d60e12776c3e50f4d25964b2877c9dd708843404ec584823b143494ee98372179a627c03f189d3b9e20587c69dcb00ac017859a9dc727dc0494ee198a20d5276fc5c70b313b4e10b8ed31c093b7650380929db7006476cc01b1cf13b5e318863315a13b560c685ea901725fc4054ed3976a0d4a768c4410a1d3b3e56285d115313b363498c7f0cc137163be8dc50b553b2e015802f0b393b2610983d306620d4a763c32f06a53b1659e8384978311742608bc10b193b0e1038b66930f07542124985930e26146554ec18e123afe19087749c6b029404f8483091a38d275ec2410d313aee6e687809d73255475bc3210ee53ad620787ca9d670cfc3c04ba3933a275c5d14e638ba2398a47ac97711e93ac63a587c49d5f07546ea8628925b25dc4964bd7930e2f5a756c4691d113aae19587809d3f262c41ac9771069354674f898c91bb354446e4ea9884a30ac1c34ea78dfa17b246cc97711b13a962e28aec9c630fa47184ea38c721cfc5814ea197be0e2a44ac8b711292eae3c2863117553a7e49d86929d3b1bf41e24e9b8e6a1cbc519864d146d3a661f58a1a9d2f0fdc51f4e9581020184749c0c502d93a463b38428973b2e742604e8f803212b408d85c29d1b1cac3b54e8b88ba164a744c99d13ae2e8c3c049758f0a25d44bb8e87931632c2735c62f16a639ac5194e8581820efa741c72d146d3a062b88e7f83aa18b273ec5ab0d2639ee49d89029cf30d243c04ded9bda25dc4ac8dae9bdb24e46f64e779cb622c273aca130d9213ba739cc6d1bc21ed26edc72b1bb539c66f087b09cdf0c84385880c9cdb05145074e6b8e6a1a4a734c3f71a59399e19f8ca29ccb1adc3574e638d862e42730c4ad0b75397e3978e211b512e46052809f172139764c687731cb725744ad4e59891a395e2b884c09cab0d0c3c04bc38c8a08b435d868291f323e45e183549ca72f642c64e51891a31aa727c74b146e0384726c70b1b21392e39a848d1c932fd43d84e47820e31d41fb8dcb070d1fb651b870b0fda3642722c7790709390e1c38b3f0709203e407807e9c8312342d74e3f819203f40a14e3d98aa18a271dcde3070d38e631689219246248271bc08113ae03bc074811a9b1f00640b58d8e9c6b13a450f47e98fd2032444183549c6708b41ce4e3181fa0e1a37dc6fb0a1d3866050809f0726175470c4e2f81fa16b2716cbe5123138ae2fa8dd69c531cd43d84e279bc21a62712c7790d29388e04089d7026202ec08d4e218ed6387e4c28e1d930e255270dc7610dfd3866077814c9c2f1cd461e4e15964a28ca709c6bf1425384639686390d252f3607e8bcc9c1f0cb41a94e078192381a706c3e90eda1cac3e34e0b81d20dda704c39901de0e72703c44d0b35381610b8b669c0711342744e018b9e283a3f8c7f1130a37f26ffc5cf195937f61fb87b89bf71c243304b7d96fa01fa6fccde91897312c3c24dd59baa24626fbc0a5013e37d625386bd0b9613ba6f9c5cb0f3937c63c38a3a9bdf03641ab4ded8d861b245178a131bd718c45814de98ae2189a6f3c3f71846))) (q (q (ReplayFast.packedGroup 6 0x209280ec33520090b3610a83cb06360a54166501b8ae2131a80cc6bd0f2d405e04e80990c553b8e2eb879a945728ac77144bb924216ac25d86269ffb26ec4fa8a2914c62b1410b87891ffa25ca80ac3c920270c844b7500988c6002446344bb887614ec2c7858d01a612ec28d9008a02318c43198aab0e962ab2807c6310c662b043a58ac2a01b0cbc44c500b8fb22102166c7130599402623188bf11922c3c31e8498a00f20b4407500591322622801c5330f45400601c854109323ffe00488d29ffb0cbc5df8c4111320d5c76386350c6e036c06983cf161e34147fdc5ef08be16327fcc7d911c93fde1f88c0913793fd641f8ae6937b0f244de4ff3958e3fc62fc8ab29fdf0cd41c24fed85461c0a7f5c6110c2600527f4c54f0ab213ba7f3cfcf088e1702785c2b11e153f962b78569162d3f8e5478fe187d60e927efc5ad020e294a7eec1070b613f6e0dd816e9fb301141364fd784a61ad27eac0910aaa3f4e383897f05653f46043808b0c2d3f3e020803d0b813f360df811e9f97153c2ba4fc98ab212da3ebc6390fad3f1e56c8ad51f8b1cb436f4fc3837605b27e0c085010218727dfc881145d3ef649188eb1f7718cc3304ef3805a3bca7dcc4010f693ede2b88045098d3ed654683351f6710041d146158c2a157430d808d037e1d8435085c09f6315743b08faf811a18727d6c6550c330d043c046158c32023c30a4fab8116021c30e4fa98ca61e027d3cdcb07113e960df81209f47193c3564f9986821e040fc83709e8f0dcc1bc83410465014e04f8052941705b42f54a07939a28ec0394a038c8e11bc285859d0dfe25fc2f5871d15b927fe005800d069127ee0838a4c93cf005c1a189e693ef1abc35a84d50da527ce037816c93df00b4015837893d7010401f86b492ef07d44bb49e781d2278e1ba837305ba08ca4efc50b0a06276e23d859693af17444eac6bd0f3926f6197821706a5265e1f584229327142c22549838ba22606361879c92ff1bfc16a870692ef0b44118496f866a0fac120838512db30ac211496b848209ac63a804892d308545b34967865a3e6200ec9b9003925764da895c92a327344a8492793a2249a491c9c9124524564d88914920b26a448248ef934223ba476c9c511d923ae4e088ea91cf269447348e3935a238a468c9bd11a1024e4ce8092919f267446748bd933622f201dc029007500c64ca80309153007c4544965805a3d1a167c2fd059d014e0148052809f00a4027405180520142024c0970091011e04b80468097025c025404980660122023c033008d012e019804a8127265c0494015802a024a009c013012500460088092803b27cc00e495d93de00724a8ca070039249e505801c9247280c00e491593d60072482c9e3003923be4ed801c91db27fc00e48eb93f60072473c9df0039238e4f3801c91a327dc00e48cf93ae007245ec9d500390226044801c810f021c00e40418082007201fc03f003900ee01d801c806300c400e48a993260072045c08b003900f601e801c80bf22a402f40099152002243bc8a910ed215e45488568ffb22a43fe48279152209a03fc91500fd1f7e48a87de9177245447348b9922a23423fdc9150ff520164a888048fc725443f147dd92a21f7245bc951119d1fe64a887f88fb325bc3ec485392de214a416c96f1059208e4b788228fef25bc3fb45819302160244ec98111c521be4c0886e90a32604428482193022082436c97f10d921664bf8858905325fc414484b92ee212a40ec9771039204e4bb88129133260c4b245279306149a21ec983087920664c1881883e3260c0f841879306061a05cc983017121f64c18898902f22dc40b4811916e204243dc8b7113920ee45b883a9037248c40d41ad924606b2404c923101121e64918904859b2574166477d92da1df2426c96b0ef9212e4b3877c909325a43be4643924e190a2c0c8ed0b01211647785808a4f23ac293443d917210f240ec8bb0879206e45e843c85f721f417d42cd90f60b3240cc879059907c642581f0902f21340f841ad909206b20c3c845030d02e640b80b89027206405c4811903a02e2404c81b017101fe409807e900b204403f405f9012017a401c80300bd1f8e402805e80131f8c00447df8fbe00223eec7dd00111f663ec800896b719545ad4ecd8c623b3259fc035167d2cee01b8b3a9f4303146c54e8f802a3a3a3e8c0250fa12ea63188ba89efb191c7be4f9f8e5a329a3cfc3950f3d3ce61ca8f3897ff0cfc5ff4cdb8ca2336a5aec04116b9044601a811081bf008c06f421b804a086a10ec0250439092e01b824a892f00e424b449b8072126a24cc0390931118e013846288c3009c2304b578ca22d5a024c0210091011e01080468097008402540dd804603726f9c6c31be53d1e1688f46859f028c1674c898082322266fc03d19bd15d60528574896f010425b44b1808212c225ac041096912ce02084b288fb00bc23e40538076014a2b9c0a50ae503ce01580f281ef00ac07b40f5805603d207cc02b01f10c9605183248653028c19441db8142076a027c03b009d077605081dc80a300ec0284b6185762d825aac04116a9046e01e811a823f00f408f411d807a047212cc03f04b1095601f8254824300f40904479805e11e207dc02b01f50c9e051832683b302840ec4257807e095a12dc03f04b5) (ReplayFast.packedGroup 6 0x3644c390bb988e0d527d9c655054e1c0227ac3f10f6a26443f7898910fa262c44183c907e227744d18a111d8e42dc7d984f4a17315dc2d650b787923fd60e684249f670f3c19782bd1f65149e0838a4089eb262c44190b1131221f419783f107923fd41d283a31d8e0d5405581e302ae210442188530fb21f8c10e84570bde13d438a856f0a4d42ce2f890b2a16b15dc42550b383a618a2858c32f07a2424e06d83549feb26443f7898910fa262c441832f07e20f241d283a306aa108c055815705ce3fd256ec1e721262b72857c015002200fa28cc6e10a321ba284dc6470e3e1a1281fc04509912b761cf8add13a228fc5368ab115b61e9c3d18c29078e0b848568acf0e36426c1f34add95ba40fc55750a98e2a15bc3b5503f94be27b4510903f0bfe17f4851c7871dff25cc4be8c4110fa1fbc19783f10792428a56ed0a90f4e1e8c17083c71d960e7c81e8fb90bea3bfc2f385e500ca021451d8add215a1674517871b1da142b610b8b731d8d42ae10b8668a15329ac5cc8ecb142630a4853c5f51f71424e84981e6a07b26443f7898910fa262c441832f07e20f2481e5093873e424c51f8ed51561424e8498a23136a40fc852c5f518512e161798b84a1470d541d28423130e10940558175062a428606f8823101d30a63d38c290f4540fe19783f1079240fc3da5093873e424c76ac7a70f460b847658eff1daa1c6c3928073213706340c985eb0b3a42562aa8ed0a1271e9c3d182e1073e01841f34ed58f4e1e8c1708ecb1dfe3b540c98073169a17ac05e8fc29dab0b8476585990b3a1744299847b00e6110476a41e783ce29da82cc2411bcd3ff643d899083cf079c5634bb9887e170a132c5cf0f2e1adc80a8ad483cf0cbc132905914c62ee484985ff0bfa2a9c4dd89f514523ff455f878912e625c45df8c41175e4254573880f21362264837909d0b1a163c21a80d30fb2079c685509d8be217bc58a506f865e41ba84dcaa713ea26ec2bc857b0fb20824685509394c62a9c3c48971175e3ff455f90531b522b0a7fec78912e6310461a8783065e085c7fe908d86ae41563bb85890cc92ee619790551f7217fc2fe8aa7137627d45148ac517722afc84a8ae71016230484e8a4d01b242348498bc719f6084c47b88fb198622241aa83d11a0a426c2e58a99008a116484fc56b0991424e06c832f0c4217c42f78d05079e084c1ad887f110e258c5e78c310b22335421a8462a11b17f42ff85f5065e1ddc2bc857b211a424a84ec5cf21371e5c35b90999582425e39a8aeea12727d44dd87d5041220fc514832f01b20d5c849887f110e172c44b8bcf18622a642c98cd508b2074458a8157079e3c0a84ac4030f661d0c8298ac2a12728a44fa89bb0f2e16fc2dd86c30d6e03f42418a991582011483f8697025220ec49f508d8eee28a44fa89bb0bea187c31085870be217bc2c29091211a29342e787970b761adc2418b6d1581423684683570b96221c54c8c3119a9424610482131ac542363cb85bf0b761b0c07e84831532049c02284c317cf330c41b4bb9945227d44dd85fd0bfe0cbc5dc8aef080226f41e4887f1602225c4b183871ee60e9431a863715ce02c43ea4bb98bea0cbc5dc908d149a173c5f385bea11b085c06c8357110a221c49d8bcf0b26117454c85cb203216ec560848318d92ee63bb82170b0e16145dc508b976a0d5a5e3c0d9178e33ea82acac5131a396c4c59055154e422c55f908d0d6e1b0c5608a990e6a423e2b88eb6a11b28a44fa89bb110620d447a832f0f2e173c2e58a4d153203641ab835519aa082410983d10c4233ec2c9908708b23412845c98b110626f2844c44d0d6e335a843c5790af62c3a839c5ef20e53fde2fa80fd16c9099653b8ac704ca41645318ff720422afa4a6c05f12993fde55f8ff7065e17d45628b6517cf03f41f88be7137942165808386a10710bc24d50818e16397e2b88e5ea0cb1c2c2b8872f0ed5409e2e387969c0f28c44fe8b16863b085c61a8c410cca381c1ab4265a04e17d48329059158e17fc2fe8a6314ee2b148298ac304ca3a94560873f0f0e33844b84265a0a62b0c51489f5137619642c18a990f1225cc4bc8c411cb6330c2b8872f065e1dcc3b5831d062e1c3440588bf1a0a11941e8826506a541fe11f823b15d1409e8138ac6a0fb0f241aa507b8b92165a83cc2071a1541de39f8c3ca04f419481350758f0a2b12839c56b0c4d41c6341867f05be08c2837c3cf20db084c1a95065a0ca4162835c321108d41a62b8898d20cf396c75b50658b8e1e5c2cb86770f45418e2b88a9ea0c32384682505f8ae2410225dc5771316263c47a89010976212a82ec9210c4d416682c8ac6a0b71cd462b8de8a0b329dc7f9905514c5415e226820719ad41561978c2308020f244c589911106223c3f787d31d8d414e38d87a2a0a3006c0f98b5ea09f15dc725504d98ca261c825c7ef132141267dc84010482378c7f750478c7241162468e7ca0870c8421150418d6e1b0c54e503f931626244c8888310fa1fbc81ec355074a261c2128175015606640ab80df1046210281dc401070d40e631c873f113240de4c487b0a06b207c06f50338ab612c2818c6450d6e1ab2817caa3205b0c84406502b8e1e3412814c70f1629409e562878912e240965d78fb8a047191433f502196e626f280fc0df0fba)) (q (ReplayFast.packedGroup 6 0x190c7dc517d846e32da8bdd1690bd545e60dd85eaa2ef18ac28e8628a2eb14843135169831602f40794eff8a8e1302321c643065e0e7c2fa8eff158a179c0a7840122d20cbc1e48987074a45ce43e88aca2d32b142fc8abb0bea29542e4916922df310487c4eff8f1225cc43e85f5065e3bfc53185e7029e0fc46e84eff8f1225cc2fe85ff0c86160c200916f13ea28a477f5171808a131c84184c8a2df21f42fa916d865e179c0a78dd0a03700e4019901b13d145a676585970b32179c2f280c9031602f40b684410a560d540478081078e143c57a87a898971ae462d4b858c6e18d42928b0895bb0cbc1aa83a50746034c0d28b848c87190c4fa8a2914c62a9c56e8ac48c87312c3218fb8a2c71c6c3d44643865e17d43218a6b14be179c0a789dd134628442fe85ff08021ecc8b18c1f1135458e1d483a5057e0bcc851d09d15cd190e2fe85ff0c86428c8b182648c8717f42ff90a30c3e17e42fa832f0c86025c51c8a0d144a1e1c200897912e2330c58083871fde03f41208a3121ea45a42e1516b8906131a8b4c483098e2872625cfb9065e17fc2fe85f9189628444d189dd14d6297c3c4840115de43844b98971177e310458090071fde3dcc06c8cfb15ce0d5c0f0910a989717f42ff8c4b2146436e2008264989717f42ff8c4b214728844f690a3155d312e62586438bf217f42ff864308022bbc1e490da8c870cbc3c38971160210043218035006e0e32321c78712e631043214d1d8e361a121e8c32f07a234728b3c5bf0b86127c2f04265865e09928b2c2630d31312e04e80991472312c31651638f5e2bba8b0d15b1e0540ee19a903a960b0904582515f942e004400a8013120945763228c70a2b706840588156a2b3159424484c6a2af159424484c2a2ab06ac2fb8ae6a2a725f43c451518fc624325b9cb7306a9453e00988e6a29b004c4a8514b90fa0e928a4c0a90afe16b28a3c73f15a545160648598a28715943154c0d804600846068128a283132450e513f910e30c4094513d88ea165a89dcec720de082458451398afe02c42d6513788de165a89ac19d0c5144ce36e829ca26315ec069858ea22b24ec42450a58a8e16aa5fac60117ea31ea0f3c80b222a2b9a0bac1e702ea2a0452c8401214944be32686b4a25b18cc53e512b8e6a29ea894c72f14f9449e06b812ca14b1e9c1e390a50f6a26443f79042a14b285c4d490a4a24b120c260512390162b9c84e910b19d2163422f84571a0a03443ea5121848229ea88fc45d0989447622e910b1ca5446e0548386a233085488bc80b15ce427488b910b19d1445e06b80cd222b341422987d4a22718dc31a87d4a22317e485c510f83520e1a886d09d19f6442e2bc857b0fa943b62e585be982f221c6188bcf110a330c59580d9008a11748768c1719a944263238680a20f191481884ad16bd44164058ae7101e1f64682909d08a5440e0fd82b2a2031f640d0884102ad43e64468989070e1ed487bc0fd17c542fe431826695bb1e244b98c4107e2190e3218d0a82eb2b740f390bf065e0fac0ba8a5704cb0f2485e417587d629b487c8adb147a28244e78583065e0f241328abd0aee05d4858906f1d8e0d54103820901a643dc88089bd159d4406317839f21fe434476d8b5ea1ff1adc8098ad4a1a3175c86850f787920cbc4258963113622bc47883a5216e43da0bac3c9065e21fc4438c411602225c5e788ad070e0e141d290b7084a108c086823902ea0c6c87bd0f702ad09961e48265159e26f462088ad21fb0c844cb50fb8aee2af247cc8f91b35361e4b18d86a1f328f450489cf065e1e244b9897d177e310443e87ef216241bc1e48d0b06aa082406990f707d642dc0ab83a4a1ef210442187d90fc617bc22950f58b9a129c2e050f3812e026c13650f18c662b5a876c45d0b1a1ddc5b450e585da0bdc13347438f1225cc5df90e48c871e244b88baf0f6a17f42ff87b312e63104858887d177e0824012832f21da21f45df82130412085c012832f0bde4274848880715ce22643a1874705e6190c21a83a306a21642876d0e121da15e42c690ef886a2262876c7dd0fb2210c407815705e60ea2875c78912e62efc6748593210e117c68250e9878e053c1d250e790162b9c682909d08be164a872c80b101e2b9c682909d08a61f64870c57b01a633a2229c57908a6163286dc32f140a28e486d887f1602225c1c3900701620e9286dc32f21620d5406990da8fa725c44be8b010fde1f4a86dca051472401c86d888ca00f0e1c7b990070221436e43e83a5170a0e8a867c44d0d0921ce4c5888320de42c41978b9513221fbc4c4887d184e0fc41e490b708460e941d18ec706aa0c540f180d30f0a055c502884110861f6443990c1053943360698590a17f42fc86690db065e43842fa87af219e226c3d383c7074a053c2f350e38c9a1c02870d0bf21b6433c4c58fb8a1bf117433450dd8b96406286dd0c3042e0e7c7dc85f521ba436c3d150dd80c2018c1f387a6a1b743646144b6f82ae2dbc14e50d993821c6c39789c8a1af1cbc56550d58c662ae2869c0d91d1543463618796a19f220c68550cd95de430c85f50cb8792410a861c98b13221fbc86150c98bae4062863c5cb09e143163b6876b062e3f92861c883111e0fc41e484231d8e097c7f750c18af218fc42550bf9426269485284f4a17b) (q (ReplayFast.packedGroup 6 0x3b543d3926d8f460f7c1f0853300e549ae0b185eaa4d317d42d55267887e12da932c5f71fb92ede1968bb706a54986241848d24c12c9e1c38b271119498e1f58a92a4c313b4551525f877e0b4c1e2525d9ece1daa92dc2ef03d20a6a92ccc1307860c1c7bb5257845a1a0292ac62f243a1982929c781017e0d1402052518c661cbc330924f9b5e493661a8956a3ef18cc8fb8e4ca4970e1c91783f5101549264968883248f198c922c77906a51ede3db8e1f1b5d490e8fb8660a48318dc198884a960f0844583523f8c6e0cc444c523b807248ea91ec5c70b7548ee58a9232a47324d43b65237836e046a91ac64f0ca2248a919c545246306ac573522f870e0bd41c4522d8afa12142d7522b81960ccc1aa52298d8e01342764b138c722c4a7e9c77f1fa5489e23891c6a44b004c00a803ca44715f43ea52218b821564644521f8ab6322290ec44d0b2d486e1ab8bb5173d450604e8097228148660648b72a42f03645b9521596820d52909c1e3057a0a72908c73b09123922907c0d30fb144fe011802110ca2e5489f899ea41b20ec483520b8c66212a904c57714bd481e17083e6a40b133421f847aa4071bfc2228553096148066ef8901210547fe2bb8c749c9b085c7264bc5978a16428fec7b11b521cd456851fb964647e663b8da8a3ef2cac42451f59cb61daa8d8c09d2361100e20191f38e7a1eca5fbc72517ed47c622e8b22a3df43cc10b8a2ca3db116426051eb807200d42d751e98e5e1eca588cb111a09479622f87152155312e3228c4aa30f26f455f5083891a3fd634987770b5513d67fa8ae682eb13d45408a59073e05d41f88321230e17d42ff85fd0bf229dc53a91e514e215c484191e79cba1eca841c57114b229d41908a1513c22a04395873d0e5e1cd43f28a7d14f6234c32685e50f02142428590831486173c20885bf0186045c482915f040207f4188870105b60ca2841d1e1008a22bc46c9082a3cb172c2dd8483094e29ec75ec7350f66262c6ef8ebca30f0fc43da89910fde263472d8a59064228544f089a7084610a41e683cb039a461c2b8880d0ee61c24395873d0e5e1cd439d8a7d14f62b9c3268701162a25dc38a8a790d6e1a028c3c3f10f6a26443f78a59064210a40e6842307960f348f0898d1cb6262c63c8a1513c2269c53891870ee615bc7f28b150fea012411e826aa30f28544f089a70e7a1cec8c38ae7235e29e458a91e38e2a1dd28f0c1d50851477e1208feea3bb1c5c3b651db8c7a08ec34a51878e561cbc39a8a7d14f6193438d86b9230e1c028e7c597231f11048aec52b08f505d63e78174a1ff179c820d1690b393c661f889868fa71ae48ae44f589ea29b40ba87d307920c848ed8a6d06420f248ee8a6d07923b1c103832f06aa032478c85f5147a28244e7918f1562339c52b91df115e22ac44791e120822b6438d864721fe1a02820c8f5065e0d5406990b11d8e081c83790c1239e258c89d858d0c5e18e4226845920821a0a8f0c577157a173c2df80fd1aad477e87e8a6ca31f463c5364f1994da0c841e48f1923b72b3c8ee89bca3a71c5438b90898fee200a78cca6d06420f248ee8a6d07923b1c103832f06aa03248ed8ab119ce295c190908915b21c6c32386810f1e1e44361899700a62a8c459814d0ae2248478c508994da42c41e4832f06aa3b1c8ef8209040e034c837832123c6478451e8a09139e474c4b1891d0c7223d456a90890b19478e53683c9065e0d5406990b120de28f450489cf239e47864558996a3bf29b419083c9147a28244e78587212215bc31391d9132d476e53683210792476c8eecc41115a265a8edca6d07920cbc1aa80c9231d47663f78924a35b46b4260518f864216742cc85d514ae211c45788d9231d475e0cf862ca3ab15bc291876aa39f161c8e7864112c5474e8e786270ade34148438b0f23a318fc4b151cf8bde161c40189630c7e1f623e9c4f514da2b6c19783c90f0e25cc6208d0b07d61f4a8e6c4852365472e0e981830c514726064859ca38f17142cb51c5815204428c7c44d08ea463c5514b33840e2cca8e1c5c90b3147068898662a37f175c4c051bd8a4a1daa8ddc073237314ac2f551b78ae229728dac09b132d354634086850d8611e263dc7450916354463d51b38afa16aa8d8c09b0ee546be04e8fe4a35b2f9446a503d8d6e1e72321c5b11206330c80d44f58c860cbc8618a1113ba0fc41e4903d14be13d42fa85fd0bf229841328a410b9e16fc07e90f9070e310443e889521622b744c887b2a07b190c861839f207a17d42fc8a6314c2171c5b285e70b3206dc060916901da05b281ec3f10f6a160c81e51ab8b9e1e728d4c483234f15dc2d5444f808a113a8d0c6bd18b5430e86191a0a34b232c24b49d58bae27528d1c2371fdd46861978fb90bfe0fc41e483210f66108c39e872f115e22b4441887d20de0d5476383a5074602ac0bb820916dd467e2b88772889f40fc263844f09352bb62e58aeca33b0fc4865519b8a9a15ca8cccfc30bd5465e2e8913ca2f345e42f251958d0a464e4bb8704a30f25dc34048738be2036c6cd46438c86461c5cc8a6b10e62aba8c8c19b070d463e2b8903ea31b2b5c3198acca3170fc48c4c3c9130d461e2c1903d0c8546162b88de902fe18aa8c1c56d0e1a1daa8c0c6550f0145fe1e38d6aa107131c841903e8c87) (ReplayFast.packedGroup 6 0x2c2bb859d12b94b4e195823725a30fdc1c252cf87560f9a966d08712c619742c852cb8b160d5a964c1d10c594b1e765895ca58b003c006800b03364ae63c28950a507085c6c6521b838206ec1e0519ba5024a0c0ec4add8f6a306456e4ef381fa07140a14bb5907e456a4ffc00f001a002c0cd8dd712a127be007800d0016066c4a881d5089f3084212419b833626a477989ef067e27fc4e889ad001e00340058bb5251226d41958995003e113c4d292c10d7e1b1436488ed138226c4318873508ba15c45778efb13161c5c4968ddf1096199479690d9a10e213c10d444f833626a477989ef067e27fc4e889ad07d60f1c5da9289136a1684195899b132a0c84211896f115e22b445589c5111e236443e8baf070e0e945778c191ee2100c07e80b1200e203c5b888cd136215c42274ef3833626a419f89ad176a4a244da877f001e00340058393072223bc47383eb21b2172c3ca89b11de6270422e83210ae2478481f90f7971622ca86cd0d90f22066c4d4835d0f4d43665da9289136a1dfc77989c1033626a419f89ad07d6003c006800b0722239c1c988ef23360c844d891e10ae2011422e88af13932364264419b976a272486c89a10b9e422c3c8919b033626c2845c067005600a40a68149022e07620cdcbb5251226d4005800d001e27242b884b921b226842e787cd13a21684195877f13362654779879d13820e54473821706420fdc84580d301b643dc1a983d3243624a44998c3516021fbc4ab838708521dcc0cd873b200d486e10b899b132a007c8f292af16d145be31a8637161d43de195916ea117085c195908b258943664e48bb5251226d43bf921b21b2172c3c789b11de611744e050d98016003400790d9122a466c5da9289136a0364005800d001e0cac36186c90d7a270447388ed042e0c841ab888510ce4aca86cd21b001e27245da9289136a075406c87cd13a21dfc035802d08ba15c44e090f71aa2257c38490d90ed5486e00789c9176a4a244da81d501b21f344e8832b0efe00bc035802d243626c42b892b913823544341870921b21e3c3b590f712bd4ae61958bb5251226d4005800d001e272406c921b13624ae43c9878f2582239c60bc217182e0d5a960c069005200b4145828f05fe0c9a95ccbb5251226d44e480d903aa0cac90d89b10ae231342f785f10f9a27444cd8995003e43dc49892b90422086468290870b220fdc5df90f8a1ef30c4490812721ee18aa90dc00f001a002c2e5919b0d861b2435e89c111ce23b410b921a93932ed44e48797001e002c00685cf11de4a244da85cb01b226c41a5834906564b0439587a7078e0eac85e87c707ee2742960c32b0ae21e8c3d3870925814b164d8832b256b085c95c49c9801e003400592b513821b144738bb50d6e23b43bf802d00d64a246a8871b13921cb431c870924730c8412092390d294b061e3835523ea221295cc45d16d20d5c3bb8bc4a56b4ad44d88bb5251226d422e800b001a003c95c86bf11da18c495e88ef01b24b04961cd230cc14b06195893311124afe60a8354a57b173c95dc3950f354ae695a89b1176a4a244da800b001a003c19588e7042e4ae44998889182a0d4a95cc45d1a4642aa95ac00b001a003c19586c30d921af44e088e711da085c95a89331c0a1c243d283c706a622141208867256f0c8413352b590d60c84959c24104cd4ac63bb8590a55f18d4956c63716114aae72d880ca55318c4246884d10f234ca6d9c57701b236cc63a52a7842e0c8492492a5915e108a6e7c5771b9d466e017802900d613b48cd84f0a5470cfc4d452a18d7a12c294fc2f9162d4a7689882190422036c94dc45f08ae2c22754c32111cd2ed675489d11372003c006800b25362ed4482529b9d9626d42bb85f90656391c4d08067005600a4007800d00160e4c611898b120242e407e8143252e23425dacea913a226e476589b50aee17e41958e471342019c0158029001e003400588d1252e4a6c0a181450f261e8c3d38709078e2ed294dcfa502424a660db85e6a52f07640d792810bcd4a560e28628a527411c4e4528f8e9a3f4a93fc5550bd53aa63e687a7078e1e8c38489b91d9626d42bb8067001e0034005929313fe0cfc1d589050f923e949408bb511de041c0ea8c75251e241a5dac32b0efe00ac014800f001a002c0a281430f2a175c1ca8ef31362239c4e0821708ba0d4c5da866893ff019c007800d001627fc1ae927f1d5223ba949c7cd0f4e003c006800b0bea2bfc3e488d107560c3c948c5e70372103a947c32b001e0034005883b112a049c1c380d907d64a364d4928b867e238a944c5c71dc93aa63e689ad0656003c006800b07d63aa42fa928b25120072945c99d001e00340058107070e224c43c90b912ba3b544685289801e003400592878c122342942d1d908493aa64ff89ef135a0fac1e387cd0f321e6c195800f001a002c57f87c9061e103c04781bd1d5200742e585c30d4212ca754c1d5020e3aa2941c1b30f9149fe3e6879b005600a4005927f0b9e3e940a19281836a076293fcaff0f920c3c20781bd0366050a6c8c2191b211c7e38f871d00e549f60778372a4f70f1c1bb52798b5e39ec34b4c939926131a93bc241020e12340228d331206241c433883b112a09ac095841d071549d6249849515d149ce1f183e500e549c644a877ca4df))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c787932582239c1908cd5085230c44594be38016003c006931d003a4a244da9321065a4c8c85e83d507a61f344e880d903aa4c7c07e810301fe4c949938be30c514c9e196899b132a007c48e8919124a23d4441888f175e1fbc1ab8385183210a40f0831903cd4c964cd8995001e003400f800b213a23442e085bf0ab217d4305809305ca3f94573862b18aa3062991c00b001e003498e801d26424a244da832d182a42f2990c19b00ce003c006800b07d20fac1fb88e313a21f343e387c90c1218443098fdb01260c241e2531f8016003c006931d003a4a244da80d903aa0cb40938833106231045808355070e0f1c1fb8d9513a14c76007800d00164b1c98dc10703aa0cb44cd801f01b215dc093883310622efc6208b0117ca33f41aa8387245e42e42d785ef0be24c661e9923aa62f1e6c3cb86c5072d305e06c8c16a62b04a46ac8388a62712347b0531184aa1ad2987c0d9258d1026204838703521ed2986c40902060e1a28ec45b0a3a13026dac7891b6a16ba452c7e311494c2e59f90b8a613121457453078c623712982c43109ed4c0e44a8388a60349d431e8898a5ff1acc4e252fd99da23b289ac5fb22694bee08785aca5f318ec59f52f782d2234297ac96312e1346e1208d1aa5cf17944684f6f87de42da202c4051edd05f6214817d08454b1618c8f730ee54a3628d851d1b5927fe4f7842502fe05ec6cd49ef830a06046cd419ba5ce0cac007800d00164b144b88b0113fe0e1c07e838513de265400f819b0ae2245496a928d235e043c081801d13424bbe2e685bea51b27fc007800d00164b144be87ef03a610941e683d525194b5611b8069005200b4172823d04920c9c4d289c50d820a220cdc9ff258a25f43f789791cb6066c3ba8809a2fe108a0cdc06725de002c007800d11a24a5c0cd92c512f6248476589b51336007c973909d105625c4580832b13fe0e1411b838701fa2f944048995005600a401683131eb20c844d2828925ea18ac0e681d515ce268408881450b424b542d585d9092a1b044e252f5a5de003c006800b033625449628ecb136a266c00f92e7213a0cac4b88b0113fe0e1c4be87ef132a06a43108ae7084a15241e38d6b24b94bbe007800d0016066c4a892c512f6248476589b525ce0cac4b88b0113fe0e1c07e838512e631045df88090efe266c4ca802f005600a400f802d0c5a189c0e2819f03aa074c4d0814325ea3d64190841f134a0e3c482835303c2079c2a485f724ba044438492ef10554bd69628971160225e472d832b0efe266c4ca802f003e00b43b987751ee615243848ae725df1a1458a871513814b9e4ff92c512fa1fbc18f92ef084527fe006800b001e0fdc4e889ef07d20fac471833f120a0fd41f987cb0e564b144bc8e5b12e6310461a89710efe00bc0168ecb136a4b9c2b4857113fe24544e086830d0a1b1c3848daf11cd4b9e1fb89d113de0fa43e5872b258a25ec49089791cb61dcc979841d25ce18aa4ffc99b132a2b9c40589fea5e725ec49089791cb61dcc20e862c93ff2024195899b132a007c4ff91130e2e1c544b18d052216036c1088356a5d71cec2fe87b093ff20241958995003e444c4b186630422442a4f7c9ef13a217d44ff49ef801e0034005877f005e00b497587090d0a2704385892313de1e8a978c3af056527be3d483c7001e0034005877f00ce00ac014806b0f7a4a0438086ff075e155428689ad0692183c30483eb06ba04844f7814313414bae007800d00164b144bd89210bea4bac0e986290be24b1a975c32b001e003400592c512f2396c4b88b0125da019c940897d0fde2f944b98c41177e4bac18f880d0eea15a4977842b0c4a2344007800b001a245402e85f510120cac4cd8995005600a400f860f0c1226e409092d518ea16b42d589a1021e0514573880f0ba6208446089b50b1e163406e842f06a61f641078462a5df003c006800b07960f4c94652eb801e00340058ecb11a226d430492eb0aee26e2976c3191ee61db2975c00f001a002c0cd8951258a25ec490897117ca17d44cd8995003e183c3068609012626e417285ad0b56043c7f2925d0c4e151c5738ecb213a26d2908c60124214ba63ab80929a3b15c43164809801e00340058809021a03fc00e89a11a3a4b964ae92e18b923b9268ec80901fe268405480fd1a3a003c006800b258a25cc620832b00ce00ac01488d10f4e0f1c1aa929713520d740a14d1d801e0034005880901fe2684086801d015202d407e877f005e01ac01692e1258a27444b98bbf0b22234430485bf0b8617942e685530a1e26c422e8d1d138134fe41e815890130cac40492c512e22c041c392c512f2396c4b98c411d9626d43d18709001e003400583e906560fdc1f589d111c61f1c19f872b120a1db40698d3ea547034c1aa48099d9626d42bd832b001e003400592c512e22c041c38be512f64b844e892e50b5a007446886090bce053c1f5880911c6034c95152e586564b144b88b01070e4b844e892e525cf0fa42fa87cb0e56003c006800b0336254430f88d124ba1c243d483eb1696238a972cecb136a0cac007800d0016066c4a892c512e22c041c390e113520cfc1f589aca5c72c540d48ae6a5c31eb40cd87cea5bf08641e98352a5bb0bdc1648b16a5b7101c96ccf730f654b5e1578700a5ab00bc015800f001a) (ReplayFast.packedGroup 6 0x20fc4078159119a3aa48ac8dad085e2cec24c51599336007c310909d07a64476686835296db266c00f835516da366a754c0d3102134761ea8355030634724d6c1c503b206cc4cec1af193125be1ea81d3089d06c622989b90df62684196899b132a003c006800b07d60f240d8895d12de17542e9895113621e24227897312f225c44be81d3039a31046618b010fde3b1c1aa8fef070e108c054825f1eb2037c40f882510161fe4023915892df002c007800d03621e96772895c8363003c006800b0df62684229899d036226b44e6839511ce0d2c0348067073e0f9c1e483eb0f9a1e94384832112de4c9a4d6c34b00d2019c1cf83e707920fac22989b90df6268401580290f12113c4b881c516024c740a2499d869601a4033839f07ce26743c48d95139926764ce834b00d2019c1cf83e71b2926761e4897318823b1c22989b907d625c45808fef03c208dc697832d212625f43f78be50aee160c4cd89950052003c006801f001600b44a885d908460c4c1608f5904be1d0c4d285f7051216ac360849511d9114e37d89a1001e0034005899d0b9e25443c4897d0fde114c4d683eb0792345c0e28ea888a7003c006800b08a64bdc229800f001a002c88e81c10bce234288ec453011a066c034800d078a0efc15a83c7223a0fdc94389d0a23b1bec4d0845325c226d4196800f001a002c4ce85cf12a21e244b98c4106aa034c1a9897d0fde25c458081970b42266c00f8c99070e108c0e281110582447484e882aa50f1bec4d08453022e4b844da832d001e0034005899d0b9e25443c4897318820d540698353212625f43f78971160225e449d8e5b0b9a26c40cb86130f96070c395874b038a23b42b88c9908563cb475b92c52659422e007800d00161f3495c4c998336003c006800b084a345c1e3931a933b1bec4d08453022e019c014802b028a4a042df482f8b92166a229c6fb1342003c006800b25ca114c4e883f70df62684196899b132a003c006801f001626742e7882f12a21e244b8897d175e2c043f78f710f6a1ecc60c86211ee610945738b6d87a642724cec00b001a003c22989d107ee019c0ec86fb13420cb40158029028a03f41c3888d111e22544c5897d0f6a1ecc2fa92b9186a1bec4d0908b13a20cb40cd800f001a002c1ca87810b76239c317848311321cbc4918ca30c9a2704476821720aa2db2417c5a113420cb44cd8995001e003400585cf12a21e248708971175e2c047b887b31832401a229c00f001a002c94386fb1342019c0ec899d25e60f1c98f8453139a173c3e68aff0f922d542dd445387aa0f4c37d89a125c226d4196834b005600a4016878308a61e24189841f12e22c041c3838501fa08dc0a281430b9a0e644178288916f4224023482f81fa0cb43c4897116023d644bd892112f224ec0cd899b132a003c006801f00161e042e1862f0d3a120c25988ed0a6e091c349874303523262229c7830b421bec4d0832d0696266c0158029003e1e244b9897912e225ec4be8bbf1882330c58089210fde0e1c1c2842901fa07340a281430b9a0e644d8825d08a6000c2bd80d321c216441ab85ef08ba200c261c8530439114e4cd8995003e0444415882f213a2c543fc88b70ad641cc22c8453008e1f5426182470a8a126a979c06703b21bec4d0832d06962654007800d003e002c75483e907e60fd499087cb12a21cac97488ed0f0e25cc4bc8c411cb624ec1a983551e5a4bcc8458ee5073226d412e909301a64cb43b68773059246ba996c78712f624844bc893b1336265400f841d063e3f943a187d10c56151434952f38f0e25e46618e5b12e631044cd8995003e17342e489b1136a15c484992f30ee6162c18f84c109161d0a754c5a10df62684196899b005600a4007800d003e002c754838701fa05142e785c912a226d43c4897312fa31043f7835306aa1094211911d058202a40e6909d10560442754c00f001a002c4478895115e25f421192b9001e003400585cf21160e54754511d884a073421185a10df62684196834b132a00ac014800f001a007c00580fd028a050c2e785cd0b920e644a889b1136a09743c490e112e625c40888c41160220ac1a9838510a20b040f0911d04394ba63aa92e8a63f066c034800f001a002c1f483eb11c60ef498f87caa6570c3c20b5329855e102c1e25327938a2e3495389c0a1270f5484952c1932a007c1c081e125814c9630084890b554b661fb832d25b14c8e0e281449a2f0fac68b531f8612024c3a882b4a63b1684196819b001e003400580fd024206dc1c381bd07d64c6e1df88e2970b266c4ca801f1b5a19a45c28664836300ac014800b029205340d88120a61f18c447652c78d7e1e72960d22d0fa92f8e3ea92328df7003c006800b17c625441a5812307360cb4014802d03aa1e244b8897b12fa2c0461887ef0df60e14214823706260a144738263261e04b237dc00b001a003c96383f3133626541fa800f001a002c5f189510df637040ea878912f62484316853d100a244c1fb931b0c091bee005800d001e0fac47183f713a20fd41f983e917c62544196819b1336265400f806b1d9626d498d92170bde17c400e83c707a6234458a8609077a2b9c2f287cb0a6e1bea66ac5f722852f8e005800f001a4c7400e8be30b9626c49909289136a03640ea832d217a0f1c3d3800f001a)) (q (ReplayFast.packedGroup 6 0x26e403589d10bf20fdc37d89a1065a266c4ca802b0052007c01783250f1227342ea85d7136a26c42bb86ef111a224c4478bbf188221e449088af131627fc85c932520e634e43dc80fd021e2c540a18ae7038a32e2377c32d0df62684017806b13a201a41fb8067005600a41c380fd028607140ec81af0dde26443f78c988ddf019c017802b0df62684014832d08a626e403589d107ee0e1c07e814303b206bc0e2810d070a34bc1928789139a17544da85770bae26c403485f90336266c4ca800f001a007c0058cbb0f72238c7b983bf19320f1c457888312020d4c99285ab03c24c22192c06900d627441fb86fb13420cb4033802b005225c44be8b010fde0e1c07e8143036707144ce81d8805f114c4dc806b13a2003c006800b0dde06cc22989b900d627442fc83f70df62684196802f001e0034005802d0baa175c1ca8795136a26c44738577064a0e1c1c2810d0482271466b89c108ba085c3d2872b0f72262c4c8892d11ea220c3f789ff20da2e123d2c6b30d5e120c3178dc4864b224c4478879131633b42d587b9138a120c39586b28367114c4dc806b13a20fdc1968237070a223c049c98b195501a603589d107ee1bec4d0832d005600a4007800d00161e9404681bd0366050c034823704aa0e141ca889522a62542034c7a503661bec4d08029005606f40a1808d08a626e403589d100d2003c006800b01260c941ca86ef92a206c63c4898512e1024e3d281b30df62684014802b037a05140a18197011e114c4dc806b13a20fdc2fc832d13362654007800d003e002c37789b1036217541ca89b511ce024c2bb872b0f72262c4c78883111e2404490906d21260e149929073047a2c5a3d2c45300d61bec4d08067005600a400581d90242105c995814502860244180830b01271bbc04989b08363114c0d846ef88a626e403589d10bf20fdc37d89a1065a0d2c014800f001a002c01685d70ba625441cc89b50f120a242bb89710d822ebc5808be511da1ee41c286910b55024e22986fb1342003c25c84b1012626941ca81b19d961762049c06b13a20fdc22989b90696003c006800b04ba0e643ca86b311da123475e406b88a626e437d89a1005600a4007800d001606c4471806b0f4a2c6444888931cb621e45b689b50dde15dc205840d012604840a281430bae0e543c987951362239c12a908b0f8a17d42ac8ced25fd422e395908e96db01ac37d89a10baa3b92377cb6d0016003c00681b111c601ac3d286fb134200ac014908b028a1bbc0a1508b963222544be800b08a63e9484587c88ddf1e4c3e386ef0f912db658c889310f2002c007800d00d61e9422989b90df626840158029024205140a185d50bae1e4c4da89b10f8e1f242bb92e90bea4bf258cc06b0f4a1bec4d0802b00522c640a281430f261e9c005800f001a06c4471806b0f4a00ac37d89a100522c640a181450bae0e5447389b10baa26d43ca879308a626e4697832d13362654017801f005a0f1c5b683e9081610341c3838501260434120823d0a6e27145738cd71382444c6ee4b6d936a15dc007800d00161f1c3e4872b0aba17d437792e9012623b43a992928ddf066c034800d011a06ec1e287a30dde0ad258cc06b0016114c0908fa5037a2c623d2c0670f9a466a035c06b0016003c00687a50016003c00681b112a2114c4dc878912e22c044be87ef00d626b496a8be512e631045df832d1336265400f8577212644741c490b90b5e4a1c8aa8b6d22b2034c6d692c108b24c641a9511d88a626e42bb800b001e00340d888e312a21e244b88b0112fa1fbc03589ad07d24b54697897b12422f944b98c410df62684196819b13362654033802b0052007c07e810d0702051497081c503b206bc77c8629077e2b9c1e3911d213926b637d89a1065a019c0158029070e03f44d68144a5ab1bec4d0832d005600a41f98f59245e10a407e932280d7114c4dc800f001a002c4a8878912f624844b88be516021bec4d0832d06963b2c4da806b04ba0e6496a92f707e608f41c252f7865a114c4dc878912e63104836909312e22c04697897b12422efc005800f001a06c4471899b132a007c5738743213a2c540018239251a0e141c492e10c4d4b562bb802b005217dc77c8ef3217141b61e9906c80d7114c76585d9001e003400589510f1225c4580832d00d60fcc96a838480d7269419684531372003c006800b12a21e244b98c411d9626d484985d912e22c04697897d0fde06c4471819b00d200a4016806b070e0e1408682371a724bdc0f0824706a627141e386c105120b3c193930188160ef297bc5770f1225c45f2899b132a007c3a185f70b5649d4698c48f1a62092a69cc3d31a720d4a035c4531d96176425c832d1372003c006800b12a21e244b989b50aee25c45808d2f17ca06c4471899b132a007c1f49287021a0e0497085ab090601ac98088eca5cb205c1e9829e80d700bc014800f001a01ac00586c109d62344972860f0c1a4ba404992f384a21aca972c7cb0eaa15ca970c3e90f1225f43f78979127625cc6208bbf0336266c4ca8069001e003400585f50b52455446891591b5a4b844e287cb25d21d5c3a58169056a0f12970c995003e1a5c31e84350fa94a1e196845313721e244b98c41212615dc4b88b011a5e25f43f78be5177e266c4ca801f071242e42d791550bee) (ReplayFast.packedGroup 6 0xec2b892870b3a113433b86b111da200631c848d1002360a943c77f0b2a03c40c987a70f261e3c193828d20e13f46005808b23761c6c392850f119e2fdc01e804125d24bdc9438b7708ea3f442ce52f78016022c8dd871b0e4a143c4678bf71f9e16647e8c18b0bd63f42943c00b122a46ec38d89230e121dfc01f80410f0a25e472d92870b3a19dc35888ed25e31cb441c5287801646ec3c2897b12421e0c4678bf701da4a1c2ef52e9801646ec392808b0e36143c97352e1801646ec384808b119e196446885e70bca14b42878af5031616742cc847b16864b0296bc52d0a1d4b562e980f2a583002c3bf803f0082113426e86610d624c3a95cc2e10e523c0423885970b3a174c95ac36501e54aa600592a8a37746ec46852b18a561432955c2d325e14a4e16c8326a377002c04387a925261e8c46792ab0f9a25443c2897318824ac42ce91bb069249cc1f2852b233146ee00583df07620f848dd52b1878e0cac064836506aa2412955c00b010e022c3e7861d2553171c7e752938bce2d2c944c18d02d94a1e005803d0082170c6678b770bea23bc6c98914a4630b44159519b8016466a5edc32d17b5470629e9230a2a72e646944f539ea6454c4a851598e961ad28a9c78d001625c458089791cb625cc61a871b11d63d4c4a888cf15ea05cc3848031117a22a48ac925d0eda36bc854856906320c7c682880722a621544b3924aa2b3002c8ac8f5312a21c6c47588cf15ea1c24005878712fa1fbc4bd8c3112e62efc61a872b07ca05cc01f8041006222f4454912f11da2d9c39b820706ee032407580f111de25740ea8d0d0e72049c08190e6a2b3002c7a98951119e2bd438d88eb0e421c243bf833f11c6456449384010f0e25c45d787b323371cac39a89eb11d94566005833f11c60cac3bf80870112022c01888bd1152103c1f5878712e625e44b88c351cb62c045f292ed070a0e1c8a9872b1fa627ac3e5850d11da17d430486310e6e1a4400e86610b5610cc721515380161e1c4bc8e5b02e600f401d8031115249743b68daf0ae20c7c4738915235e040c08788ef003a0e3c07585cd02913d4e00588cf15ea0f946ca8f52a1cb0dcc1bb839104653d4e005803f119e2bd41f287210e461c6c3848087011200ec4938417064e0fdc7a990e506e60dc40c5823317fe0a3447186bf0d9223b448a8735223b15c477d50e580160f94020803b01160e4c1c888ef11ce08cc190837701e211fc3d387930ae613a48f0891521174aac4584f538016233c57a892707ca0cac7a98361072623bc3d3800b0f263f3c2cc801d12ba17e42bb8e469ea7002c493832b007e0fdc3918089064e233c57a83e50e3623ac384803b006222f44548eed1ea60324075836711de0a140ea88e70642478445788b1115624b441a888f1cb62ebc093812d25da4c341c28c1901fe2b9c13091c09ea7002c01e803f11d600ec7a3828d0f1e1afc3648fcf0b3205244768915003a2574477857725513b963978cb09d97180c1fd87b89d7b17e43134b0788be115c5834d358f523d4c2ce4cb9970e124c27c881a993316bc2a285ac970b2d9c4b48b84847f08fc8728694979708545c2c20b16112db62bb8591042e2c6422b835706b61de419989ef0cc61f64165880296330844198835693a3041c09349cd8aee266e06c899a938b19343a792d693831d2c3e3499b88ba2f2c4cd49b987a608641ad49b58c1616fa4d8c4b30b8526b618d821504cd26a661a8b68864b011419249a587d21f224d0c30d0f8d267648091109337085c95a877916d1265639f87b28f4b114431a86648df70c4c2114325890e13120f5c1cd162d06ce18c91ae833715dc44c406b8aee16ba017c5e50aba1bfa016c7510c1a1f2a015c19d033e1ed200fc2f5003d00a60f581e106a5007e1748422801f0ce42bd8898801b11749588cf88017003c006800b005e2544035801f135200ac014802d0f1225c44be8b010fde06cc1e38423084a0c4c19081c503aa26944d0838f02860a1407e8237071501ae005800d001e01aa034c62d00cf1da4215402f803e26a4007800d001600bc1f58068805f003c006800b003e26a40cd802b005a0dd41c988ef0722239c1bb83c7005e0c9400e92890b9626d44d881d5008a15c421288af116620d446c8921025a019c2644325801e0034005801f1352066c015802d06ea0e444738321072623bc1bb83c7020e0c944b68386864b003c006800b003e0c944d446ef878e261a229c88f120234d2017c00b001a003c00f89a9005e0c9619a806980d2238a0d9c01f1352066c015802d06ed00be007800d001600bc035c3eb11c6007c4d48069833600ac0168d4e805f007c4d4819b0056003c006800b005a00bc4478895115e25f43c389cd06ea0ddc1c883c72086239a017c00f001a002c01788af184e4ae40178385070e03f400f89a9033600ac007800d001600b41ba83910726239c4778241020e271400e8b711dca26c44da80451166248445788d9106a07540968571207e019e2c5862c805f0e1c07e801f1352066c0158029001e0034005802d06ee0f1c21281c5028a0754477401f80d627441fb801f005e019c4c887ef1359019e22989b900d632ac4e8402f803e01a422989b900d627442fc83f70df62684033802b0052224c4478879115e3b2c4da90b901fa06cc0a2401f88a6))) (q (q (ReplayFast.packedGroup 6 0xcd41f5838701fa05141b0936ca6e316849b3878307321e344bc8e5b078e284c9b7c33f26db029404f806300ca1ea41908709101a287c27784a126da2c94394536d8c8a3a229b5c6450f014da60428083010216849b3838f22be3d7c1ea83d3078e1e1c4b88b011a5e0cb4031806526d61ea438487290c9a4da29b5c3c70c8a35ac9b4c78712e22c044bc8e5b13a6266497691af24ba1dd43958419197a1aba7afc78712e22c044b98c41065a028c050809f17b60d5410380c905123d7c0a253678142027c040935e880f101c39e87b8a6cb0cdc11c92d098072ebc601536387661ea26cfc0c91b3d39b6050809f0aee164406480d91cd94d862cb8a22a6bf052c0a680bb02414d762f38a2aa6b717945155359849e0a229abc6650ef20d5a672c21719ca26f2791c3dd1e454d5638586dea2bb2b848ae535395263a8c547535187d60cd44cb917307454d3e1588704a6930dd41b8819326914d3619f837107b70f641ed8072a6970d04325837506e21a0434181930a664d261708072a68f1f944a953458bf21ec42d5854709314d0e3a987caa3e70bac8f953418d7e2eea7facb6b17ca3fd299fc3910726013a99ec16303293da61908f68a677182c0b385e6a673171c2cb527d867e49f2776ceed15e949164968883248a199299bc2510d5d4cd67528b93266706fc08d53318c42113a997c027004a19a2996c00f066e1f62993c65b248932fe2008aef070a1cac65f532581d203c40b7527fa4fe179a646c0db216632346cd5323941e004c00a801111dd4c1e1969306a6430cb41c2531f8ade17bc75e531d832603ca98dc72d14f94c668658a86a61f477c1c283870482041c528530994b229ec8098a6ea3bf2adc8ef8a86a5ff17ac51552fd8146027c144879505094bde0ea878d12fa1fbc978cd4308494b8618f8b169afb11346be859ca36710bc8d952c1889a160c8e4842f0f1a25ec61881d513a62664093812d0b52040425e8dc10a42118445f88c7161e1ff4105804aa57311342ce80c9025a471c25e8a1ea4df1c243b292698f520f1c2154ba98f1a25ec618897318822efc12e84b9253a283c2e692b9144d217632c834b0146027c031885d24d228cc3188785175225cc4bc8237186a24ec1448693040e08d44b2872b16ce07e438487010fd949a63c1834b0f1a25cc4b88c3516022f943f6864d0e96316c3578a27046e0e6c19683850ba60fa451187cb0aee49a242ec48310ba28cc3c68973186a1fb4326874b0d59217604f80a5090613ac226865901460194318878512e625e44be8c3512761fbc33086650e12081c0708289046e1a54395876515c211fc3d485d3078e2172005c00b24dd49b6005926ca4e7002c9395225801648925fbc00b17ed1c7e005871ea4a7002c9294c29801630a2857c00b215d3c2e0058f0a8113002c0444fab80163eaa043c00b010d00f6005803c8117002c045403f801600fa7e7c00b1f9d0106005804093d7002c4f54fe780163f9a77ac00b1de92d460058b50963f002c58f4073801601ca58dc00b16352bd60058af4963b002c58e52b98f1225c419685770d8228cc3188962a53b274c04a8999251703640ea8b19137204b488692878fea012a8ddc609145545663608a32940f111424189d3012a020403180611332021403285f50efe12842568a1f0c2e289c2f58e9507620eec19f8a170f4e1ea43e687bd0e12281c3838df90f1215c451b925d12f225c44bd87330e62396c6618b0112421dd42608d2f230a0c7c2908b1696eb1dfc5ba4fd18efe4562746d29d1b3530be0058fd111d60104746928b185e17444a891bb0e1200ec3c28973186a4b042758531250d30be005803f00821dfc74686b111da4a2c7e888eb122a4ae43d392e112a24aa42ea87cd003a23bc493848d0ae207542fc8c6d185e18aa970c00b23763f44973859d007e01043bf8e8d0d6223b44758709011200ec3c28973186a2d9c10392e100da03c44828e0511ce0c9c14452e1801600fc020877f1d1a1ac4476878512f2396c48a91bb0e12233c57a92f112454ae600591bb1fa24b9c2ce8915007e01043bf8e8d0d6223b4945803d119e064c1b28af501e6248c66785d5003a254495acafb1f3d3a369458fd123763a342e885d50f1e4b9c95a87a69d1b002c9458fd12376233c74687a725c213742ce819315ea4ae2970cfd123761c2497052b58b3a064c95a52e78a6611ea970c00b122a25443bf803f00821b2c2b886b50f0a1cac8fa89789d1b002c4a88fd123761c243bf803f007a01043c289791cb64b8400e8b77122a1b2c2b88e8d0d694b86005928b12a23f4447592e10f0a25ec618877f0b423eac3de89eb0d96174c26e88ef1af61672945c00b1fa223ac8dd8709008200ec46785990b2e1134299847b25ce2bd495c89230f4e4a1c277928b12a24ba65a18b22a517002c7e7801d0efe021c01e803b0f9a1b243c881d9124e239c0a5919b0bf21edc94580f2a5cf002c8dd85970a663f4423d844d0b3223ac3848041007603b4078819311de24143d3928709de4b9c4998b2b0fde25e43c289510f9a1b2449388e706420fdc8f052e78cc242ac31888e70d8223b2943c00b011615ca7e8c00b2376022c38d87250a1e3f4497b92e6a08f1cb48234fd180163f444a89197122a4aa400e91bb0e36248c4678bf70e4e1dfc01f80410112) (ReplayFast.packedGroup 6 0x19404286eb145e191c324850f0106020467a8d1f8bea4d6a67accf5147e15c43758a2f0c8a28cc3238a370e5a2d4c3e687a30e121dac4ac895f1bbe24847cf862b144e07547004cf58ae21bac51786451466191c51b872d00ca0214324850f16a618bc4e98095133233d43d88c7b131626344c78ddf1cb624847cf87d723061dac3b986270c56289c38782e902fe173c58a8a0f03922b9a654c0e90b39320e2bb90448dd732a450b86590106020403180651a9a1e8c3d387290dd60f746418a3f081e1f1a641cca9142e35343d383dd14361e8c3848c83144e347c51980a3013e3a6c577898b131a377c72d8c6d18ce36bc24682371426287c3648391051935366418a271a3e28cc32c8b53014a027c032878f0f9a28fc74d85f92702262c4808ddf18da420c2418a1f0ba24e142754d1f9906289c32c8b5300c601946d24c838cb22d4c317806300ca172c2e38a1f1446320c519864d146e1ca438593751d36352c51f4c8396a6172c50f85710b8e288c2e78a0f1952285c3178d1f125224c45d789211a9a4e249ba872b0e6a28fc3e281d51905353638487a30f521f341ee8a3f14363a6c5774d1f96a635346548a170efe18bc051809f0cc2199438482070f461ea43c9878f0f9a0f741ba828f147e286c0648a131d362bbc74f8d52995319645a9862f0146027c031834b1952357432686551a3e08d46a686610cca1c2410b8a130f461e4c3c7828e9abb28dc0708da09a3f289c5198ca90696196403286531a3e287c9b8848d1aba018c03087a30f521f3451f83e71d3631b42fc8de126f535761a58b530c5e020c04080850e121bc4330845d144617542ce916925fd347e519865916a617446e186c90f1e284c6918e04995319645a989d3012a2664032893112662f3c4448ca91a3e288c6ae8a1f0b96175c5138a0f0aee33f406c85f10b22341c32686550ca6233c6e180a70f1e2c1c3d38dbf878e0d6a6aec06516a619646548d1f144624c45c5806308ba357450785cf144e15c4260848d146636963268da50e52352a6aec06516a619646548d1f14461174499888912622e2c5e7834b01b216443bd8571207e284c6df864d1aba03841ac4dbf8cb2018c0328a331b7e28dc394870b27121e8a6dfc65916a6020c0318655046a096c97e4d1f8ba24dc42ce4ca992622e2c5e7892916d60d2c32c8b530c5e018c0308fbf0c9a195451982351952287c68f85c70baa289c507848d0ae21a5c2638237008a4bf45094d1f80c20d2c6548a1f0192288c07d845d0b9e347c2c84ca98bae174407d4b53814a028c04f80830102018c042806520fe288c2cb8599088603249c18a2f08f636fc326865116a61af451b80e909de457c11a86a91aba0a245098e4d042e32a26dfc06520fe288c2cb8443270611ec5178599019211346df80a5013e020c0408085146639ac32a88cf01d2457c3e68a3f26fe4e044c5892d1106377c9ab8c6d042e39d2735d383146636fc51b8dc7270e1cb49c18a2f0e16019483f8a230b2e110c23d80a5013e4dfc6d4898b131a377c72d8e6b1b5e39d62418e74a70741fc5118597088616640418081010a0194323864b0a1e233c05e92fea6f3186c2df4e3d83aa38f283fd07f145e36fc31793792706287c9ba8e9b270d4e2631793750e6a4e1a9c1c0650b0641fc9c28a2f1b7e4e0c9c3c7cd147d4e0e9bf9383127626349c05385888611fa9c1c0a5013e13c4274869d090631b451953819d361ec29bfc0830102021403285f50bf2289c2dd85bf19ea111c515850f0bce195406088cea6f341fc51785831b7e020c040808500ca1c243858a370f9a1ea432686550ca628fc1e38a33119e11fc74d937918da24ec4c68aef14364dec2fa937d965a28aa9bdc6550ca6233c3bf8083010202143dc83e9145605ac74e85eaa6f3120c71a8a270b7617042fa8115141e0fdc0ea88b50f714dde0b585eaa6c3096c144507f9b7e4d843ce8647146e1914519862f014a027c3e68a3f26ee284c190907f143e13c4277867109061ea46c083c7127e1fbc1fb8422a6ef192c32280a3013e020c040808507220e5412d915f141e0fdc1968289217a19cc6a1507f8ae219145198647146e1cb43258649119e029c31789d3012a2664190877312b225546ef8baf1b021a546d48487091617fc83f53618c8a28cc3238a370e5a18bc36186c5143e284c92ac3210ae21dcc4ac8ded9bbe2c0a6dfc7971b7e19ac3d14dbfa6c228fc3cd879701060204031808500ca28bc74d87a70f460f1c38487290c9a194c6f6915f26ee288c2cb859924aa11ec06489330d9222246df8a12a6ef28bc042808301021e5c3cd87a30e124d8451f8e9b00c60194394864d1bda457c51986530c5e029404f858308fe4dd450f86c909d2284c2418e0518fe31b29bac57108ba1dac9b9d24d0cc14dc6221847a9bdb28cc1c88a131bda1b3a9b0c7970106020403180650f4e1e8c33587290dd61f1c6d887a70f361e8c03180650f2e19ac39486eb0f8e0fa45178709078e020c040808522be4a9c1968a13072a1b24507936f217a4d829b7c44325cd357603186450c9a0f1c0328d5ca6db3d0c12a5369a6d2284c19087830b424d9c1cc936d0f1a25e44be8e5b0fde265c50d83dd26dd4db69b4936d26e2286a9b6c5a126ce1e0c9b483990f1a25c458089791cb60f1c50980a1013e)) (q (ReplayFast.packedGroup 6 0x19845b3845703c2369450781451d3e233c05380e30d9a2c3c8af825d109e0864583896721253a7e5a9806300ca19543944da589723a340418081010a369432a8a370e7e39d26d2cb53145e1bac51d8d3514461e144b98c350e122d9c0f0862f0cc2115c17b897b18621a244e980951332233c05386cd0faa1cdc12e87f515ce012c08181cb0255343e74685bb0b7e111c6874da1839618a2687cd0f010602040428065119e19546d04d0f810602040428da4922317d47468b53145e1bac51d86891a6a288c31780850f0a25cc61a8911143e2da46e18d0f0b75370e22384b29a1f3a343448d3516a628bc375808501c2178432a8653102e233a488cd0f16a628bc3758a3b1a6a288c3c28971160225e449d8973186a18bc25c92e31222198422b8e9f1b864b240f081e50711370e3958d35144617d40418081010a4dfc6e18a3f0f961cb451b8655081e4df446752c992f224ec25c8e9f0a9225f43f785f51d1a16845a98a2f0c5e274c04a80830102266404280e10caa194c46780a70faa1f6446584970d2e0bdc40792c91456446637885e49d3f17d474685a116a628bc31789d313321a4c34a84830a8a125c0f085bb119603843ea86550ca6029c4674911a5c61bac51d8d3514461e144be87ef12f224ec4b98bbf0bea3a3431789d3012a266438482c912221a4c34a84830a8a07842dd85cd141e4b24124911692232d4c51787150a921c243758a3b0f0a25f43f7897b124225e449d85f51d1a168431789d3012a446434b84830b763a7c48892c915ce1d1c30252e389722d4c51786eb147634d4511878512f624844bc893b0bea3a342d0862f174e363422f845725c61a5c34a84830a8a125c2dd8e9f11954b8e5a9862f0dd628ec5178d8d0e1234d45118ba708ae117c25c878512fa1fbc4bd892112f224ec74685a113a6025488c86930a8a125c46692c90492203a964c7a9078e06ac0cf8424a2330bdc88c81ab033e1c243d483c70eca109a88cc5490b42274c04a8ae7100a244c74f937f0c093a7e2e68a0f1a6a288c5a98a2f012a26643b18717213a4b2458a4d0f96a628bc3758a3b1a6a288c3c28979127625cc5df85f51d1a1a24317808501fa06a42df85c30906111c25984d50d261a5c2e6854905ee283c74f8ba708ae343a74fc2371a6a288c3758a3b16a628bc4e980a3013e02544cc820703c20a2488c8a129d1b2d4c51786eb147634d4511862f13a602544cc8a270aee1e144b9897912e230d45df8cc312762f945c38e8d143e2da467c845d091a33b41648dad0b221a4c34b85af0a3a060c17b92e29d1b02143448e9f16a634d40329385014a027c2758e8d09d14d7606085e69d3f111c25b4e8d96a628bc3758a3b1a6a288c513878512fa1fbc4bc893b12e62efc317809513323a7c74687090f520f1c9ae8a1707ba286c1f589ff08460b149c18dad174e149440188531d360c8434a81e104354e0e7468b530e121ea41e38a2f0dd628ec69a8a23144e1e144be87ef07ba286c1f58423058a25cc5df89ff0c5e25e449d857712e22f945c38b0113a602544cc845727060cf472153839a6a288c5a98a2f08ae117c38487a907ba286c3758a3b144e1e144b985770c5e274c04a899910061f6419d8898a6bb1c243d483c70dd628ec9ae8bdaa6f70b14211535d96a628bc3758a3b1a6a288c3c2897117ca25e449d8973177e25ec2bb862f13a602544cc80e10cbe0b2410886d51b5a164429280db01a632e64018d050fb2238465c4e8d96a628bc3758a3b1a6a288c513878512e631045df8c350c5e274c04a808301022664042866116ce038432a8653119e029c9ae8e8d22bd4d765a982070dd61a2436686eb1a6a028c04f8285071e1772746ce8d160e162c0c2907e9d3f1a2404181ff04b53a6e38487650f520f1c2114d358dd628ec5a98a2f0c5e020c04080851a6a11342218e9b0b32032474f8655119e03a48af878712e630d462086610e121ea49adc3c720ff0cb41aa5045846e0a227e0c72d1f7f1c2c7664e9f946e34d42268b53145e1bac9748a3a9d372d4c69a844d0dd628ec517862f1d3603845d34e9b96a628bc3758a3b0c9a28cc69a844d0c5e1e144b98c350cc21c243d483c70cca081c4be87ef12f224ec03293710ba6283c26e80a3013e0754937842b0d2a0c8411b8d009a6b0204041808514562d4c2ce8a2f0b2e220432a8653119e039450786eb14760214041808101d2457c3c2897d0fde25cc62080bd0efe17ac37886fd1a6a1ea419783c714360f14735c3e9130d2d4e03280850c8e1924287808301024d6c3238a370c8a28cc3758a3b16a6289c74d8e6b256a284c3638a1e9d371914324808516a612dc51385f50dd628ec5198647146e18bc052809f012a266439692b5143e13ac23a8a230f0a15dc4bc89711cfa24ec5f28493092a4c2c34a4b538bea2d4c4c58083010202149c08e75a37628fa735c62f0c8a28cc3758a3b0c8e28dc3968d1a9c0305ac1e14dc3889a029404f8649088e28bc274845d143d3696060935c9b43143c9ad48178b9a04544d8429f93a602544cc88031a0a1f644368331053e205a6a9c25b050935362ce8cf581ca177a5a9c6eb183e28ea375c0a5013e02145a986eb145e19143248cf5143e172c36184b709d619c46a68d4b1f8135363758a2f0c8e192404280650a1e020c040935a99eb) (q (ReplayFast.packedGroup 6 0x7342b78623235e287c40582c707a637dc2eb88bf1e0a285c7178a26a377020c04080e1010a28ac9d28633184628dc2fa85e50bce142c8dd8780a74b1cd4519872b274e1cbc51b93a50362284c1fb80830f5a020420b80e1010a457c0ba821714364ea49d587010f524eb61d78780a757284c19080e101061c243d0866326da30d435789570d7a203450f53a98f461e9c38483c7254d4e9e51d81b11426020c0408085274a457c10b928322fe2f6a9d2c081010602145158c230bea3a529d1c72f1f2b3e546d7539f8c6237b29ccc0a3013e018c144828d072208d29b3c0a3013e0a3c0f9828ca2d70204030916b002e0ac40b6516b8106018c467816b0565326e22284b28f4b25d451d41b184ba0fdc4e9809513324d9c51d878712e625c44bd897d186a2ebc58089210fde30640d881d51936109421482c30632202c4078ae7109e2e5c65887350eca259c1c392d101fe092c88981e11b1906c651d878712e22ebc4bc8cc307ee06c451187b3141e0fdc60c825d13a6025439e8cab144e17249cc8a1f1ee2308c2b8880b0bea1fcc2dd804722d506c651d87a50362289a3d2c78712e22ebc12e85a10f4a287c3d9939981c21cac39a8a330d82316a64dc3f70bfe073464d47a58f0e25c45d78c1912f2330c4b98bbf186a15c422e84c90982011c3f987f511921e945d9849a8f4b117404a89990c6a10e43d28cf90b1a0b2484e53678f5a196407080a30142027c0418063010a4e645119367273e283c1ca85cf029a4e4c5dd8c1b0d7e287c51987610e6a18c49ba87090e1628dc38087a906de0f748818284a73f4d9c32c939914460fdc4e98095010602044cc808503aa4e7c2fa85fd0bfe28ac9d288af123a109421482c306322b9c84e862d0ae23f9450f83d527454e96091808111b24e942b8845d0982120c2e1935d02354e96441883511ea097450f929d27471b242e58bbb142d4e7e0ea825d07ee02544cc8c231316263c4c8892d111e24843f790b30c561094214856f0ad20b0c3b4938f10064c344298966a73b0fdc48389010fde24744c58c9aa6cf19649cc8a23144e17e42bb9367141e31d4049c90101254d9e32c93991446289c2bb825d07ee048c1ca93670bae287c22e939f27394e8684e87f4a73f17e40708baf17ca1ee467685ab0e5628cc24186bf0d594e762b885f913a60254478891912aa22ac46a89ff0c564c7c26484c1039a011c24487f3271e202c39e8772a7334e6450f85711c6e289c9ce8a0f0baa0e549b3539d8bf20fdc0ea8c01273724643154e378146027c041806300ca4ce42e38edf08f6006c21f85c11c4638dc3ce82351aa71afc6a9539987ee0384052809f0106020403080850ba2306c364915f09de1e741968483072a283c9cc8a271dbe03cc05f8780a73317e45948dcb1fb94e5e064835501de285a9cac2f715cd4e4e050809f00c205340a580bb01f138be2bb80a1013e0e4c717814aa7231aec509538f93a602544cc92e186324b829c6c31f0ed94e2e2bb8e529c6b25c45f28973177e028404f8e351b3616bc064938981fa05129c1cb3b0d2d4e0638486fea6ff1adc3cc4ddb81c20194395872f146e376c380850b12ee35427c4c73d1f11180e08286030b5942962a490a4a6fb0fe43a387b2981f011460752e3889a330274ac0e10bce1e0419f8e94a593081c13451bb818a3a547b0c345119d3a7e29e85490ed53a361fb8b289ceb142c2f24e0d85661c1a6bfc04b025934d670684229a1f0c842154cf79b6227025a9c35d0f0124ae07080830102021435f92fd0d5a36c411b84831ec2457a488c6b50d5a09d4369481781b2283a375c3dd1ad503863758a3b1a6a288c5a98a2f102e287c0708a330c9a28dc317870b19ed205e40b80e1146601945a98d35270a029404f84f10d3a13a240bc0e1146619345a98a2f0dd624aa070c6eb147624443c2897b12fa24843f780e10e121ea41e38817141e265e0ea8b84902f265c3758a3b16a628bc3c28973186a343c51f87ed0caa194c4678e8d0d12020c04080852376205a5c2c0670c5503865a98a2f0dd628ec69a8a23132e1e144be87ef12f624846188973186a2444746862f13a602544cc866119f22d9c22f8457143e03842e686550ca6283c46780a7216607546e08b851a1a162c401812d0fee012a687c6eb14761e144b88baf12224e024cbcd0f1d1a2d4c51786eb14761a2469a8a230c5e020c04080850f0a25cc4b88c351602265c50f8dc316d233e422e85c10e1203f43d483c71afe39d48af821714261b2c7af4e7587ba286c6d2c3351aad35fe1e386eb147634d4511878512fa1fbc4b98bbf1d1a020c0408085141e322c50b83dd14363c6473a4c8ba42e036464549978dd628ec69a8b53145e1e144be87ef12f624844bc893b12e631045df8d0f12223a3403293850c5e0294051809f09d2120c2dc86930d2e08dc6d287a9078e35fc74f824114260a141038d8d17b61d9450b83c707ba265c50d4e9f941e0f1c37581d5084a0fac50d83dd073535fe1e38d3514462d4c51789d30142027c04a8083010201844cc8085029605140648d7f06d6457c07c90b306aa029c3bd8b070b2136963178b53145e1bac51d8d3514461e144bc893b00ca4e14052809f09d2120c34b86931a1e3a342dc844709e225cc6208c350d12274c0508095010602044cc80850e12) (ReplayFast.packedGroup 6 0x287c64d938119f11aae51385770d5524ae07088db893e3a22355c483010602040428a27096e1a8e2d584451a3d0a7e0918e03143e38dc14f8a170d5628ec49586c10f1225cc4b88c3517ca1a8c6ae84a711b6289c3bd81072799236e3558a3b1c06287c3c489711602236c25388c5144d357607086b501060e7412a801703fa07cc77a46a38d461a846ae492b8d5628ec71b8e03143e06c451f81230cb2029404f93c10e9628dc3c48973186a1fb49e28b228d571aac1958e2e8d5724ac9e58e03143e37dc51386bd1c6e1964052809f0106019408393c30d560954275801b08fd4f2e71b8e03143e1af414f8a1711b606c451f865901c2029404f80650d5a128423f84f112561af407086ad09422e8c3578a231bee289c2bb812301060954083801703e64f3477a89070f2622543e383e907154d5e35e83911a0f1f343cc429f9c6e288c7018a1f11b606c451f80e11a0e1d2c14f8a3b1bee1af451386ad0aee041c19683891b964f3214fc1b1147e341c3a586d51c6e288c06c8e03143e236c09186590f064f043608a13042e1e244b9897912fa30d45df8c4110ce47949ab835b1bde099c22b82c30ef21dec1978333062e163c2f8829ea7830384052809f00ca1ab462d84a10bba11fc2784d079c6e380c50f80a5013e28dc3198d0714764f0450986c10f121c2c4b98c350cc21fb49e24d078cb2029404f80651bee1af45138d07275f4ebc27853c19686393271bce371476380c50f88db01c24f043c5897116023aac1c453a9865a0e22782c50b145538de70193cb143d384e2e893c69c07380c51d88db1c26284c495c6bf0cb206c451f80e100c601943e687a70f2e1e643d187290e9627043e286af0d5a17d42d9826f1256289a709c1d50ae202544cc804506424eac135886910ce31e46188b8b11622564096903f098e211c8f087750ee6060422d82cb05f248ea701c1b1147e15c40ea878d12f625f449087ef0c5617d470187090e1628dc3a587cb07d24bc2701c57103aa1e344bd89210c5617d4316897d0fde25c458089791cb606c451f88db13a602543b587751d3e1cac18c831f0f960fa421281851fde0e2c99083d702063c124a7c9d3012a266408180ff15d1236e11b80e11c061ad424186af11b6287c3448659012a26642b88e13123a256471b8a3b0da61e2412e897312f230d46208cc30982116c4a78a370e161f9c92e877527320b0417b824b10b6214458a89670436074468e494f91b608dc07081b1147e380c35a808500ca253c38486ff0e021114258916b8a1a18248b585e6a73318dc0f08662a68f274c04a921c929f06c446d8a1f0ae2384c48e89591c6e28ec11b80e11c061ad4241878912f2330c92e82f7115e130422d894ea43b4d1c3a4494f8eea28fc36a8689012a26640ea831f0c5618b42fa8e9f0f961d241f4894f2752109271bce1312b2236c7018e37036228fc8e4c7091a9538de11b80e10d5e1afc509902d143d384e46d8a1f0ae208dc0708e030d6a120c35788d9184e131c3c480451c2628ea701c1b1147e236c50f82370cb20384042872b0e9628dc2b886330e161dac4ac892d184e380c68487891426288c51d86bf1c6e1ac49cc801b0961380e02286330ae224b441a88d9184e342481f87891446113451d9339144e041c8e481289abb03840d88a3f014a027c70148db81c206c451f823701060204042806511b63574449889510f225f43c48a3b1bee1af451386af0d621d2c24184a114563f742878d7291b706c451f80e1046e041c51384a71bee1ac435a8a3b0d821cac3a5878d142628dc4bc870b0fce396c46d4d5d836228fc0708237014a027c90e87790ef6357451d878d12e625c461a8be5279a380e35a874b146e1fb470192e8a79b120c25385af144d357607081b1147e029404f8df70d7a289c35786b10e96120c51b85af0e1623fc61a8d5d0cc24f1622684f0a43b03840d88a3f046e1a249178387243a0fa451193c314764f143c6897312f225c45df8e5b17ca4f3451384a70d621ad4360872b0e96284c51b825f279f1c2c3b653cd83c2274c04a89990aee42e464c85fb101e445c5cb821504954f0e51180e1036228fc6fb86bd144e1abc35885770e96120c51b85af0c66226447f521d81c206c451f838707d24f2c51d878d12e22f949e1878d12e630d451b87ed243a4ba29e5c1b1147e17449e4c6bd278f1f343cb53c581c206c451f878d12e22f943f38a3727871d2c3e586b50bea120c2538fdd144d4f0607e81071726289a9dfc5f11a094ef62b4873b24b94eee4b993b98c624ede61a8660a76b0cb459449db8032276a9d9c01901e54ec66f087b89ed73dac2c653af89de10fc23f53ab808a075419085710c56247448f8c7911b2396c136903f0cbe203277fc2c5059610aa28fc5250a3e18b22b2c5651dfd450e2fe9142a753061458a53a7962a4e963fa80489f2b18c434a4e2f81c21e023d2c1f3046506c60d88a131c5e2e045198f950f4946ee38b8d0497030fdc318824117021a527cace2f0362284c1fb83211f2a22c44558e5b175e1dcc3dc85710bf2287c6fb8a269f2b06c450983211c5e0fdc21183c70f521c247ca4f0591422b9a717c735146606c450991bb1316309c3c38a3b13221fbc4c68e5b120224b41fb89d3012a2664190873b0e7a3a6c8f0817d0852108c75f880d141e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc61a86590396283c4e98063133201943d487090e524bb42b2865b046e09d49908f5f07ea0f4c1ea8419235e1dd22b2c6d512e22c044bc8cc31cb625cc61a81b10396283c2e485d3027e289c50f8d2f0ae21dac2ce844d0cc2159431893468cb7018c32d81b1147e019432c87a90e52072c50780e1140e1efc2cb85990f0203941a283b5185e11043834a078f52018c0d88a3f00ca1964394870901c2165c2cc844d0cc218c4519874b164a1ad49298a070f9533de077859c91e703f45d0465b947623cc50f80850106020467b915f0396283c196878712e631046ae865b14461eae2e985988cb70214041808122be1e1c4b98c41065a274c04a899921263a643d583c717b60d5410c82111c061c5432d8d05210e226274cc32d0f0e25cc6209093177e25c43848e4f9be2380e61a89d3012a26640698e031c6e117c22b8b0717b636341e992ac9c6f2efc61a8f6a9c07034c4e98095133217bc2c586690cc208641088635161137c684989d3012a266458c89b906ae43ac2f792cd1a09357604280830102457c06492be99ef1e9c1e383dd143633dc50981cb141e0e3c50d80a3013e1e344b88b011aba0dbc6bfc2851afb08dc7784d5d8142072c507838f1e8a342607e8da49a030e3c2e980ef1f0d33de3c2897d16871fbc87e48f3947615c43d1870911e6284c7b38ebe91e7196451d87a7078e018c03287a30e521c240e58a0f010602040428b43144623cc8af878d12e630d46208cf7146618c4330844d065a4e5c2ce4cf7836228fc3d3806300c227041f383ab164923ce5a18a23036228fc3d187090396283c050809f071e03bc0a681430b9203f451388f3040e1e146c6897312e21ddc3188c3517ca16b45198e4f0bea1f125a1cb43036228fc32c87a30e12340450b806300ca1ca43d38083010233e43188cf71465340622e85710f1a25cc4bc8c35177e330c26489db88ba072c4e9899919f242ac00686370c6a24ae02380d31eb51da60e6829f87ea10920e5c769039624cc3f787a7078e0754212829f07ba3a6214fc769036228fc0e58b2b12f21e1451d89330fde07543d383c7084a0fa43e485f508560bac4448083010202148af8e0f039624cc444922b12522f9414f8a3313a602544cc8211065a0fd41aa80c901b2288c76f8a2724ea3f723b4c1cb165625e40d88a3f0f9a37c2355c49524c90986051809f01061b249b041cb836228fc0e58a3b0f9a1e8c1308709053e28cc318812301060204042915f1c0a2d9c3308a13040e1aac32c80a3013e0184032828925fa1b2450f845d144616644ed80f28d570a7c070808304b60e060fe878084c307540d88a3f0f9a1e8c3d383c70e12020c04083dd143636c419a83eb0f8e109439588af1162223c72d8b291b5e1dac5138a130ae20e447958a1e83970a7c519878512fa1fbc4bd8c3112f224ec31881cb0702075413086930d561c243d483c707ba3a6421246ab853e28cc3188b670ed21982130c1cb053e28cc3c2897d0fde25ec618897912761e0c32c86310146027c0ea926f16ce1984103844d0ed21a5c11b859d0b2e35f40648a27025a171413086cb1a010e063c2897d0fde020c040808522be0e0435581d524dd1aae04280830102457c0e5829f14661e144bd8c3112f224ec3188e0516ce198450982070d561a5c3b4c1d525824ae451346ab889a0a7c3c186590146027c11b82890d96471c6be8a268703072c2c1829f14661e144bd8c3112f224ec72d863113a602544cc8f950d2642a41c08b670cc21dac3b69399043210bc2b8856905d2118445f88c7161e202c02f81090fb50e0614f8a330f0a25e472d90a9127618c43498f9512fa1fbc4bd8921186202544cc87090e2e1ea41e381d5170a007c4c3923b07021f6a0e5c0830102021451186ab0e561da48af81cb0e1224aa0e5c29f14661e144bc893b1f2a396c3188cf90ed61db42b482e9039524ae3c2897318822efc6a180d91916197c1ad4769853e28cc3c289791cb61aac39590a9127618c43498f95144625f43f7897b124202544cc834b12561c2438b87a9078e07545c2801f25ee10ac91d87690be218b2495c29f14661e144bc893b0c621a4c2418f951446396c3c18123014a027c5b38cf90cc21dac3b69399143e113422b85690582097c10d84e9109e177446485a1092d1aae511829f146618c407080a5013e020c04080850d5624ac50b8d091aba198422684e90fda3eb43c08ba3067e3c147e94d6781c2020c03187a90e020f747d682b29abb1c243d483dd14360fac97b4d09853e28cc3c2897919861e0c32c863101c2028c04f808300c6287c3658d0919f22da42b8845d146e1c24103903f0e021ea450983dd22060a22495ca23053e28cc3c2897318822efc31889d3012a266406c8b191256287c67c845d1d161c5438b8d6692570a7c519878512e6310451186ab12f630c45df84b91256381494e492b8972288c14f878512f630c44b98c41177e1e0c32c80e1014a027c384870b146e1bfc67184eb0d9a097494e46ab94460a7c519878512e22f944bc893b036228fc31880e101060204042806509061a5c34982f70e6e1cb451b86ab1aba12e424f892b22be072c384870122d61bfa0e5c29f14661e144b98c4101b22c644bd8c31177e274c04a89991c0a2d9c10c910d222e1fd40e58d7e9abb28cc31880e1010a) (ReplayFast.packedGroup 6 0x219c4b98bbf012a26641908ebf101a09b494693a69b0725cc5df8dad089a0214041808122be33f450785a10b061e0c0d88a2f1c6a1c6c6c18a369c6b06c451780e10cfe1a14363827d0bb24e4a6c1c973177e36b422685a112f224ec2c18783036228bc07080a5013e388c34182211b0628cc3c08347119e4da42ec8da7894213aa6c1c973177e36b422685770b4225e449d85830f06029404f8e351b06369c2ec4e238362388c5174e1992e62efc6cd80db1b5a11344bc893b188206c451780e106a6081c34186850e3628dc70c8a131c471b1c35d8a1f1f3e28ca70cc959123a22bc4e980951332084c1908ebf08461db49468569226a4a7a70acc41065e0f2444c8435065e11340d88a2f01c2274c04a899906a6081c34186850e3628dc31c8a330d761ae45098a1f08b244ea2dbc0611a4a03e4050809f01020e549c985b70285380e146936704b537c60d88a2f0146027c11081fd051134960d88a2f0d8a028c04f8d249ac30e3c1ba4c9d947602140418081036228bc5e1915f01c21aec34182070b3a032464e4d5d836228bc35d80a3013e08849ac4d53868e3d82692c22d1a492f760d88a2f010a2f742ce846f119e12c45ab4bdd836228bc0308bdd0baa16545e180f297bb06c451786bb00c240f45dd839501e52f5676f80bb16c9285e2fa85f9144e3b7c2e3879d1c462d92503c3f72641276e16382c304cd26b65ed915e929f07f412a48818702095242ec1f304a9159611b8bdc87570324618812c862f4c0c49f427592b23afa134c241065a15c40228c79111e23641358269071240fc2638317041210bc245894e83974db435741b19c5e0eac42e83651ad60eac0d88a3f04ea072c50785650f9a32b22b2c3ab0682020c42e83670aca095406481cb141e09d470c8a2317460cfc0d88a3f0b9e175c4408a27143e15dc22e859111ee2cac330863114661d2c7e884451fa521760e58a0f04ea0eac1c983430142027c0408143029a16de2e78120875709d40d88a3f0f9a1e9c1e387a30e120214041808122be0cac32c806300c201941f38345075608d42b28a131da628cc4e087288acb09d40e58a0f0146027c04183951aa60a3a13ac2750cb2018c2b2885d07d20fac50d85b7142e0f74791833f06e222960fa82328b6f06c451f885d07d6286c1f4856514260c8451d82750f0a25e44338973188230d40e58a0f01c2028404f8081065a085c726826717b60d5c51b823704820f1c0648a33028605343a586b51d0a16dc090485d8aca284c51d82750f0a25c458089731882072c50780a1013e020c040808510ba457c1968217070e38fc1ab485d94761e144be87ef0aca284c1908423078e10a4693827512e22c044bc8e5b12e62efc32c81cb141e274c04a80631e8e1ea406480ef0e12288c75f8daf0a7e18942c78d9b0ef615ec8034565947609d43c28971160225cc61a885d1436159411b89ad070a4c8419588a5142e081c6b049ad90ba286c13a83e913b6285c1ee833f135a0dc24edc3f507e6159411b8a3b04ea1e144b88b0112f2396c4b98c410396283c4e980a1013e02544cc832d071203f40a180c913720d541e383d508323f947b6456590ba286c13a8a3b0f0a25cc61a86590146027c041808100c602141428207114a15941f489ad22be08d44b28bdb068a3d5a4d6c20714761e144b98c350106018c1ee833f043e3c8c3d482b50e122d9c70a48a58ef20cb433186eb142d159604f80a304ea0a14103828d10ba286c51d878512e22c044b98c41177e30d40e58a0f01420e1c07e814301920d5c50b83dd01de159242eca3b04ea1e144b88b0112e631045df8c350396283c05180a1013e0fac19a8385070e08dc07e828d050a050c10380c91a16285c077836f0acb1ea45118709001a2d9c8ac8a1e84eb28ec3c2897d0fde25c458089731882072c50780a30142027c0418081010a09d450d833507d60e141c3823701fa2294509838f22be342c1e48d17040e08441aa801f03a60a2406480a9028a26b42b2885d143d26b60e58a0f0cb2288c06f85d3103e1b2c42c8689049522964be87ef12f2396c4e98095133243f4190823d078e0f2c1e68d270f523f947604275873e28ec0d8878512fa1fbc4bc88671cb619640e58a0f13a60254031806504ea285c1c783dd14261ea419087090e521dd43b6880d0daa14fc2b78d27114a4d1c40582410fe6012413548a5864225f43f7897910ce02544cc83f3047a108c0be89ad0fdb22941eb427594761e144b98c41177e25c432c834b065a0e6412e82751446424c3f6885d143e276c3608a33140e393a5d4cc4909d1281e318832d14761e144b98c41212625c4580897912762efc0e58a0f13a6028404f809513321c5438b8df11006341406480d3028a03f41c4924b048e1cdc3ec849189221a4a4edc0a5013e01949d7485d92f2330c4b98bbf186a072c04a899908ba15c426489db23a6011a3f6c32d14761e144b98c4121260d2c1cc825d12f2330c5df8971039602544cc8df11c061c5438b8b150fea011c2b28bd5143d15960d88a3f14762ea442e427586960e6412e832d14761e144b88b0112f2330c72d8973188230d40e58a0f13a6025413a83c717b64e5c2cc87ed0b92174c5138a1f1a5e15c496285650cbe130426484890cb73c24023427586960e641968a3b0f0a25c458089791cb6)) (q (ReplayFast.packedGroup 6 0x113407089d3012a020c0408063133201941958ba3068e030c8af8a1b05661e141f587050e0225e44b8897d0a1a1cac72d8cc312762c043f78ba1258a130479690b724ea289a4d6c26301c2020c031874b15c21c046928b2486bb285c3d48a171a9628ec5a9870d0e1e06c4517857101c2020c0408085078e0d745198d4514261aec3409257040e26b26a2c9d3012a2664190878d12f225f472d87ef1d6e10ac399873117bb07346a2435d836228bc2b88263089a038403180610e5a18e43c289791cb6330c49d8eb709921a5411b835d08de1e045d18d5286bb284c3c2897318822efc1e38263089a0384051809f012a020c0408999010a288c3c08da706560a141ae915f1916424c45b4b538ae22d4c64e8a3296a7285c3d48571036228bc070878512f2369c72d86811d7e4e4250bc57104c611340d88a2f01c2388c33b8a37142e28ec3c289791a3e330c395872d09823cf45194a179c4628dc03287090ae2098c25c81b1145e020c0428b530f9a1d7c5ee8b530f9a28fc0d88a2f04c6388c51b86770e12285c72f4b53836228bc13186770f322d4c3d34d539aa60f9a5a9c263010a388c76880e101060204031806116a60f9c3c083b125fd2f7623c843f17b9349610088cf068e0aca5eed03117ba28ca68fc7090ae24972351c0cb06ad09d676885e484c7098c0d88a2f01c219fc38486a31476347c519827517861e1450989791cb640b213ac275144e347c51980e1036228bc131867f0d4628ec2b887090d06081c050809f01060204042915f0f0a25cc4bc8c411cb61dac39586ad0d5e12b40f988cf20e21e04137832b018602fc0a1859d141e37bc5114d1f81c206c451782630cfe1a8c51d85711c4628dc3848c9d8e5a4972351c0e1036228bc131867f0ae2388c51b87090d06020c04286a314661d7464e8bdd01c21f343d3879906d23aea64ec0e100c601846928bdd0f9a1e043d392cf0f8d2f7631c872d010602040428a3f0ed6255c4aa8943175e1b7c6d484f31a3d1a8e13a8a272672288c07081b1145e098c33f8e230d06081c0418081010a1a8c8af8bdd1aba388425688cf193a28fc3af86af04de1e7451b872f065a020c040808500ca173c2d98a0f01b20d5c43f8baf15de286c6c78a2a993b038403180610f9a1e043d3834707cd2f7607081b1145e3aec34146a381c206c451782630cfe1c24341820704ea289c5e18a13064220344ac8c791fb2283c2dbc5cf07261e7213ac263097206c451780e10b4219fc3848e23146e15c435182751ace1f3464e879718ba176a13ac4b904c6168413a8a3301c206c451786830d4636f433f8e23040e020c040808522be41c41968e21090612c400c8bdd144616dc2bb8a0f01b234cc6d583569c4306c451780e101060214358903104de1d7c70ec7cd1e2d36f60708085003607cc25886b0993b03840d88a2f0f9a1e9c34185970b3a17543c080bf06ce4c72351c0e1036228bc131867f0ae209d451984b9193a1a8a6b3ca3f0e5e38844454c9d81c206c451786830b3a1e041b381f7193a41c2351ca3b0e12168407080830102021451185770f0a25e44b88e5b17ca1dac39586ad09061a8c258427584c606c451780e10cfe1c247118a3704d315c43968e1d1f3d098e0d88a2f01c209a45138d6714761b1435b8a131466123413182750d0a089c6e68e350b5615dc5118dbd0b3938d60d88a2f0106018c4818be512763e7c74c8e35146d37360418081010a17d474a8a2a84eb15c43848e23146e3e7c6ef827484c7359c51d8269144e06c451786c514261adc5198e4f147e12342b880e1010602146e686850e12388c51b875d0e5a18e47cf87cd15fe24f449f8ddf0f8e17d45c5889512b20fa473e84c70ede1dec13183849b9b06c451786c51b993a66246857111aa131c4aa80e11f3e28dc380872b22ca1dca727c48d0ae217e439a8ff51d7137366e68e2e9c6b399c1594e2383621c6c5174e198ef24b42599cb330b3909a60d88a2f01c2018c2b88d6714761b1435b8a13146609a4457891d12b238641908ebf0ee61c24395872d163e1a1451b81f50e0138665198a132672288c2b88e19141e274c04a89990642075475f87731a4e18b477f87370e72428a70cc1b1145e0384050809f0726173c0a68ebf0e1238563428dbd86ce1e02134cd67147606c451786c50d6e4ce41348ddf111e31e447a9339144606c451786c51426385450780451b7938560d88a2f0d8a284c35b8a330482028404f83930b9e05340a580c901fa0e243bc877b0d2e164425e8dbc84d3223c5198a130972028404f808301020184042915f065a09041348389141e03f42e7814501f2170400c84b29acf307c6b38709036228bc07087a90d0a369e10383c701c2020c04080850f020d8c4d64d6792b215c43b58775036228bc39580e100c601841908a130d7628cc3968a370e361c048b18d67275a0f9a6c1c085010602048af8973177e33f45078d9b01b636b422685770b4244c44bc893b0b061e0c4ac81b1145e03844e980a5013e02544cc8e151436393c71a8d830e361de421a8a371c3218e4711864107a628cc3ec87811aba200c1a38459119e369c50f4e4f836228bc070808314260c84406876d143e1cac727871b146e1cb451987810d72253c3574e4f8e5606c451780e10cfe1a1435c897714661c047414e3f92f2) (ReplayFast.packedGroup 6 0x283e35b8a0e8e271c4c6c8475b80c2062c03947598eb202443ad4a2f8ef24cb2513c7ad02e9288e0128bca943f00945834a1b807249d2509c34b02e9283e625910693a7270c70349998c664d52467c4372001205e2ae8fd48ce318e46c04367813a47021aec0392465098e3288fd684c319549a741cb8e9644ba0d8c3052205047e2a98c9a81c319c49b740a584024aaa051c1f5246102860609236813f193491a409580c2004c008801511d90216668808380c2004400a801313d502060308c4e80c7004c857406180c6287c0d88a2f01c2018436186c70d7228ec5098a3306421e1c4bc8e5b10ce098c1208267040e1a14226847509ba0982032c2310d090186042808301020d748af8063143e06c451780e10146028404f832d039628ec030878912e625e44b8897b12fa2efc6208e5b16022f9449087ef06ce288c849811f0246173451385771a5e029422685911b5a03242f780650d021c2404a8351102e188431290b901fa050c1cc8289046e4c8420e8774902f3be49c7842a812b0214041808106ba457c3c48971160234bc2bb832d12e63104849897b12422f944bc8e5b13a6028c04f809513320d4c1e98e3f213a284c144823726420fcc20d8ef915cd0196042808301020d748af81b1145e081c33e8064814b0214041808106ba457c0e58a3b00c21e244b88b0100c6287c1b38a23023e17345138d2f0aee0cb44b98c41212625f43f78be5184e06c451780e113a6029404f809513321a0c33f84eb040e1c2424183531b0616ac1e985ef213a17dc310938f15ce0fcc2144367810a020c040835d22be072c51d878912e631041968063143e06c451780e108ea2ccc341411f86ba072c1cd8a0f010a020c040915f14761e244b98c41065a06c451780e10146027c06c8def040e1a0c147844d06ce284a030c1cb14760214041808106ba457c0318a1f036228bc052809f09e213bc5c8844d14461e244b98bbf00c2129c5139369023e39b2030c1cb036228bc0318a1f1722029404f84f1089a0984042808301020d748af8a3b0f1225cc620846909de0cb405180a100c2499c692839b102e051406480f906ae005c1039360902f038408a88cf1be21e02130c085010602041ae915f1476288c3c4897314260e641b39393102d072e1ae8063143e06c451780e1014a027c7318d45040e1a047118a3704c2283c2eb939309de0e542418a130642072c5198263126a38420e5c261141e0d740d88a2f00c6287c73185d727260e540708d45040e1a047118085010602045c687cd0f42105c0ba875f0396286a130c0e1036228bc6a282070d061134042808301020d748af8063143e398c51180d903aa09842e58a270aee041c2c88a3f824e20ec47d426181c206c45178d45040e1a0c0318a1f1cc6288c04280a5013e13bc1308a2724ce285c9c38b8c84c3048c07081b1145e35141038681010a020c040835d22be018c50f8e631446028c04f8df31bee4c5c1cb82610f9a1e841448df103f628fc20b83bd07ee099450d4d45836228bc042808301020d748af8063143e398c511832d01c2029404f8d53115e28ac6a28a0f01b207546f78d17110e286c6188127020e289c2e5878109e20d1c1a28469119d35166a9898b12b206c45178063143e398c1ae85d727260e545098d45146637dc5c68a270f9a28fc1fb85f911161ee451b8e231bb5354e042808301020d748af81b1145e018c50f8e6314460cb4050809f1106223c70783571bde0f1c0648a0f0bae05143d380fd0f9a3a5c1c34d4586420214041808106ba457c196824104c6099c6a58861147e2c049684d25836228bc0318a1f0d8e028c04f80831c052e7631c8d1a91b711d42ce436798822efc042808301020d748af89d3012a26642c885930ef617bc2f8909106ad0d760d88a2f00c6287c1ae8a3b173a0d9c5138063143e0384052809f1a8a236c2754c4583aa041c622812686cf06c45178063143e03846928d53144611d4717868306ce16726a9cd2506ba28ec0318a1f014a027c2bb878912e22f946a284eb090637342d54d45836228bc0318a1f01c23ab2692c35d147606c45178063143e2e7636386b90f1a284c519897912fa0c8472d87ef04c61ea41e383dd21fa286a1aec1b1145e018c50f835d144e34948df8b9c9a4b289c1c98b9d941e06c45178063143e398c51185770106020450b8a3f0f9a1e9c1e383dd1b62286c3e483eb0bea23f250bc10703aa17e49ce911086bb06c45178063143e1b0c07080a5013e172c75684f084c71c247118e830ed901966a1835280c706c4517826300ca11bc1ae8a1701c2018c03087a90f461f3c5ce86b70d021e0474481f707ce0d1c4674b9d86ba28fc5198735010a12e41318c89036228bc50b80650f461f3c3d4846f0ae211345d18a270b8e2e7476f4ba38bf212342608ff511a92e76070806300c217043c08e8901763d841f349ad868a1e02032c26300ca12e423c84410032285c07080830102021451587a90f0202040308d550bd50d7650b835d1a9628ea1aec1b1145e098c1ae846f173a038403180610f023a244d6834507cd0d7650b835d146e2e7413184b901c2020c03284790036110438292ab0f012e7650b87a8935b098c0d88a2f01c211bc4d6878096a712345ce8784935b233c0538a1706ba28dc4d68a33010a12e41318c890ae2))) (q (q (ReplayFast.packedGroup 6 0x29f49748a78a8070f84039519ba3361cd4397809f11d9500619f9168a7ff2cec1c24e9587b63a529fec30b082d4fee0db80c102414fe6385863324854fde246857709822e2c42653f595f63e529f9c34707890ffe1fe83ff15cd4fc632285c10b7e15646e151278026449a6b3c6391acd2c2e5b491310b262c2c2c64d4f867e353a9f7d27f1da217aa9f6d34d06ed486690c859ca7d71e9c3d1871b17ee06340c9927f0bd63b442ce53e99b5a2aca703c21f1c0d4f9e19e8962a7cb1e041a0834300814f8e3bf8374a7c3191435686b50d7609529efc94110614f7608c85c2a7b7191435d93d984422d7a9ebc3211ecd4b8e72d8cc30ed64b8c26053d58b9232ca45bc1d303aa22da9e9c7f5008d388e71184289ecf3d9c40653d18d6a1acc32286d2a79b191435d86aea6c3129c9b053cb99c613aa9e2c6130c22018a960c64525814f0e726870b249d3a262e28e88a7831b049124f7784063dda9d8c01509523faa9d7c26514a148963aa9224a75b12b402053a7919a200a9cec4ad0d694e5e1e48a92a24f004400a8926863734ec18d826c839f073c8935393819a288a9c8c74f0e9a36429c7c85310054e1e2858f60a7030054008801300394dee8ee80830d3a170a9b7c80b0fe6012a610cc2123c14db61168a66a6d30a3414582d7064d4d9e328864f00793bd677a80f500da08ca9b0c6c10d653fae7f585c2a6b3014c2ec8148a6ab050c0c481d890b3078417782bd10b14d3e0fe81f705114d361a18341124d4d2e0838d5ca69315dc6e251eda51a47b26dac5771b694d1e2f385e502c6140c039533f8f122b3242cc24b10b20872996cc5d195a175c367531b8846311c1a94f7987be3de298bcd27235d39c611086828faf1cfc73887d6a3c30c848f05307843e0dc2819c6af20661ac2981c04f09d14bfe1f583a2a5fb0ab400952f78d8212c297ac6391b2d4b9635a86af0d7212c2967c7570f8d2b8e31c8ae2a59b2fdc3d452c5878606e40b752c18d72021295cc7a9255b0f84955c3df00e54a863d387a3253f0f845fb529d8212492a704c3711c120dda680ca7b1556299c5288d01153949d6165937a82e3174c2cb84710b321d6c15c926f08ce241489e8a7901da11340a78a6f02e205b47e18c29011e1794768865515ea0a9c3d48701078e1cac94e8a7f0f9a49d4540529d8e56077c50a89a724ea2a043a58a7b0c621e145d3901307d625e410d844f1cb621540e990a9100d49d65779273931221f47814f4587be0a941de43b987723d12937c0e50f550186030933ea4db01849a4526580c24d32928c0612695002e030800aa46f0184936523580c249ca5fbc06117ed1c7e030871e985301846144ed580c23b52785c0611e15004e030801280230184008401580c200527f5c0611fd52d760308b5c96a301845a8404f80c2013a028c06100a12d560308b5480e701840394b1b80c22c6a57ac06115e92c760308b1ca46715e42bd8b3aa46308645b382cb06a5489625286b2a3bb01840318011002a004c02086b2a3a7200c0a9880ea3830b7411a51ad8ca2193c4a8516b8c92192c4a8516585be0dda8a6c061002a453276ec0610c1a183c76e4ec98faa3b2458a51598a6616728a7c5b91f9944d63bc8388a25f0fdc1c343db80c20f6a88ac2e105be0de2883c64f0ca2239a881c0610d7a13ac27385d7009d43ae0308af50e0142de2dd85c30b9a046a857c06100e613fc2f2509180c20f841ef83ad00e6140c2f4502d80c200548a750018aae17927f2c0bb02353f6620583bd06121f2a7bdc1c11ef53f5e1208631042e19944948933160221ac444838504ce10641a94fd58efe1ac47d18fd3861a09527e8c7351f0f4ec46334f6d8bf2391a7b5c061002200547a94f618e0a1bfc18482b29ebf0c7c8ee4f5b80c2004c008801511c53d5637f8f550e053d5e1f58e429eab19547a2c30705653bb60308eed0f453cf649d898d1ea93cae2fc8e4a9cf712347cf8e7b0b613c1633f868709e2192c02682309da7154c222850c90231afc3574155962a1f54068815510212dfe3608b7e9d770d1c1a289049d731d5c3e54dab836e36aa756c5ff15cd3a660e08ee89d2f1ae43574e9582c60f0a744c4a30b753a0e31992f490b321644274e6d8482091c10d4e638c721b7a2b6c56d08b613024b3cd051006202c429896725d9397e02685dc9caf15dc19a92f49c7f0e547c34e35820e290a717c401066a0e32089c113010d38862bb8e2114e9388e0e691ae9c43182453b4e07849e0a2a701c0a7161d37de39f8b809be34a843574ddb8a1612c26e6ce3711ad36f622e848d1d9936ce19a8a6e9b632a2c10b8a5a9b5703040b64b9180c21f245c887c49b4f117472b4d9180c200449124d8f8c6219826c1d31b14f52c2e2bc8211161514a62a585290ae536060e28f389acf44547084d5d81b235c26aac1d903b6063c02681489aa70cb42bb8631260e1df442488991a8a12542498889127623fc1f583f307ea42e4407807f021a2cfc3ec88751f2a084439692e506a535162bb8dc50efa125424988951c8534962bb848d08ba15c48d68cec99a30c3c3ae4cbf865a041c06c81d5165235640934c4f89da13bc297847e97970c041464b91837a2d52599c04d051d2c1e186806380c2018a51dc335197d289e12e8a26946f1c2c9284a138f5a284a519c32d1b65) (ReplayFast.packedGroup 6 0x338c03794af0bd527ce5198a548d3f2aa49748aac84f35064a5f84150c1a182476885eb299e1a7c3d485990f46063426e85df0f7a3a4ca5a847b0da6502c3c0825100e23bdc15b838f062209e49f1469fa8f211fc23e89f300de01c436087571d260ca4131869ea9e71bfc1848704a9e32bbc54554ef8e6a53b67dc8a8c856711fc671806f00e217ac8bc8dab1f86005c2e08fb10c3a1c0c04882b2a9d702343b094ca85471d4c1518700a9d3059c04354e78d823e44326918f08f652e437f85eb00de1d3c0dd94b4a9c7538c79754e59f6601caa71c64d1f22270430787bd03961c041828082a9c319347c885bb1726182c6c893910e021ad415181b0a9bf19347c8847f19c601c4382917925fa3d82a6ec75704a21ad2a6dc7cb29ae1792a6cc341168d52cea6294b2a9af155c76854d58b8202ec7e754d38caa4bf438054d18caa0a9c38254cb82ba059ca658072a99f1794a6185eaa99b179c7aa875b017a532e7d98086a993511c1bb4db3865a36caa63cab9296e3192a62d3ef0b32530e0dd9446a983169444c54bf8bca52cc67154bd84ae0adc18854bb87e22a2aa5cd18f0bc952de1f88a8ea96b00440b654b38bca3d54a58c08f1da152be7d0816c8d3f0adc188869f0f01505610b9414a3cf479ca56c7350e5e2b42647cc8f01154e168dc938515522c8c5565385a372504c9c2938b16462b5aa55c40b0c1a0052a54c2a90e09529e2fc8ab8a94b1e041a383451f9d435686a8ab4a8931dfc32a9448a94718242dd515d867e4572a2bcadb15ae29aca2b8ad2a627296c5498a6f15062a345438a45048217e49895487a90e2af2a50c421150d527e61591e0a93b07043038081002a0c3c35a549b86820d0c7e75499955a2ac44ca8aaaa91339540b65481950a2ac45098a72a8d70e94a33c87d280d512e72a8fad010d51260638086a88318bc35a941ea70b2aa49c58acca37324c45958bcf12f21e145578dad157528de5338a371591466619a8d98a2bb0f6c1bb4415882a1ea41ef83e1075a46e40394a0b8d7a1d8220ad199141619b4a288e99082a51442f3915d289605b220ac4150f4545767cb8010882b1f0420a4a0b9d32282c2074f558bca179c8c794472881282e50591991eaa3a64187940f22ba13742cc944728ce179a90aca9315021e1c19792149eab338ca24940f2822179440b855d270a01c47aa541199c651aaa07c30f1fda3d528ccca0b233219eca40941129121e8c3d483df07c201cc295940f0f82105a6f0cde113295226048830706023b449bb85eb01120eb40b1846d2911525e008855526ed525659694690bc9382e1a18e0aa927170c2dd85cf01414d4e546935314b552463af8082a25344a4540548f8a56110423c548d95222b6c5098a7ea3bf477c5305411a8221042a45ca9114fe0cbc1d2548985c601caa43ca87142629d2a42cad915462af456a848d0aee18e43968e7ca8bb30344cf5411a8ba5042a41d42d150e31d45225481811e3b44a244dd1865e3742a3fcab115262b6455e8ad515022b6c19786391b3151f60ba8a92a823179c2f281b91da202442075199a3325042a34ced10882022aa08d4691d324fbc3d194470b3213748c794110bc951ee6d88a6e986f30dc81f5477a8ee17a2a3cc4cd28e951dea238598a8eb10fc2585473951e2a2c9748a90a8db0e3c1b95469a8d2338ca0787a30f8251b4a248416a6231afc988547184822c4aa36d46919c6282c2f5816b076e51b4044546f911e34b2a36c4430f0151ae2f589f3802a00444f9847ea8d3338c2f29467a8ba1042a32cacf16462b62a2ec7c10f45511e05e9446a8231f042084a0ba8223a64009945d14164666a0693ee9417504474c8013060e0c3c8cc864b0e023b449f7944b1415518e2d984b0a3334664a2ec65528a1466604691990036005c9f7816d288e01bca20847aa333504400d919928ba192c33d946128c6004c0b481c10bd23b4428182b108f21c0435c8760a8c70d1418582ab04095186205840d002551768cc8ce328b9517ea2d8adaa8bb1ea41d685eaa8b72b3c9748ad8a8b329945648acb28af26546f08ea2a89f2ab45548aab1bee297a8ccc01b002e513c336847f19c601bc8cc85e4a89f5044a278ed128a2004c0e094511dd2004aa2ac7b50f661cd4a11545395222a1490b8a44a8a30c3c1838700a89f282ca26c5eb289706343d44a0b941651260e081b90bd1282e00b8a0aa88f062c0b6544594f629d45408f3d287d510e10f82048fd72af456a87eb1545510626e8598900315c4400543f94f629d453e8f9f14e10e061c086b4a8235044a1ec091011e103aa1dca67151a432c53d54398292052c0c780f8a86f099453f54358c721a52a19ca8d14f646245285431955a18e4555542f8e5a2e72a16ca870aee2a12a15c4dd099a16eaa14cacb156a2b2454d848d0ce1451e8a38ad6a60f0e44983542787220dc27ebc32d1fad50962fc8ab4a84717e455b5047a08e2af2a10cad5156e299c5688a511116412c8f0504795462b648238ad4946f28dc568541f9dae2b2c31c8ac884b309641025411a822506aa0ec5f91575506e048808f082d50663e787a2a82f0dc41bb838f01e950563198ba6a8272ad45918ab8a8231834a0784fb2571503e2f4940d875a1ea2a05cb470d95502632589aca80f22344b9878514aa4ed455d540594fe)) (q (ReplayFast.packedGroup 6 0x1a7e3c38973177e1a7c6458a5325d2293a7a2c3451e8a538a83bc2790cda525484a937712a2248c475844d25d119b613c866d135a41daa71c5e50bce14ac0b18072a0ef09e4a4a909526ee25444918f9111da17d4a719077124d538e13c94951f2230e4304816b02c600744a888ed12464ad448a84732ada01ca7c8c279082a558c7c889c529c60d1415880132acf05a41e254e3aac6538c32682792ace55d613c956d268d559e2fa95672adf0d1c3c054e39f221054a71874b099a3c6c258556792a2249c8cd8c3ca4472b9c2bf9222aac32b5c5658a7d2ac229a2ab1d56704f210549f7816902d6558cab8956e9e7736a43978f3aaae715642ae86b4aae319444d6556f889a52542fa956eaac71134a6d86090c1a51e4ab1865100261d5ca05556f91d6248c8fd8926aacf09e4336956727dd55b61ef87a8aad70a941025569868a556aab3c78107621ea2ab2cacf14da3f5c540542195aa0fdca104f2b9e562a7aa0ac951120a23ac47394151245558e4a888eb25d2248aab0c21717b5557e473955d92461cac9e1555b8112022c0439490947f041c51f4d0f9a1e29a2aacc2b1078951661fb9458aaaf3f3c7d55541a56a248aa9dcc8104f137de55b8a611bee2ae233dc6ff29e61d8213cc44d04f2550433d87a9078e54ec77b847b0d921af498481752aab2a2c52d8fd7151954ee13c87a30f1e1ea491a852b2aa219ec13c87a907ca48d429595310f461e4423e86c90f02533ca9d93e2aaa705d4a908a8b14b629bc39793c29f5f02447d75551a99e1662a29c735170119eeaa082790cda1adc36286c300a619ec9f587a908ee1e043c78791078e48d419585992a9a064c05f802f00e64a5c61780f328a6052c7d985e701fa4c24a43872b0bea554452d8a8d048237f41fb8de326415546577898b111e355aa43ca9315aa404c5365485a90a2ac26f2cde515dd393ea3e948702ea2a0c52d8e4f1519553e5818a58aa9b533c9f78ed12a97023ca23554994f654bc52c55479b5e299aaa2cad1202629a270dd4f3005e386aaa1c66d0f0155066a58278aa7f2b2453389bd14f554f60fb8780aa7707e44f1553987d650ea98cd31914c154de8098a608cf709e4361866d291e19ec6a8806f2a6b54c43c0553386ee0dc41c980f4aa6317ac8bc8e92aa5f09047784d5f866a357a13cc279283154b61f88a82aa571ed4a5b873f2a3954a65cc95279f7236a454755259b56179aa2bca910802515aa17cadb15b22b54a178a6caa4752b461e5521951e284c53e551f9716257aa8ec3f1151939665478a831cb22a32a8dd41d15b554660db85c2a1f743ec55854efa9de1ec2a8ac1610bcd54360c48e92aa0b51bc4c554eb81da1662a73c5c90142170a017c509005d519e2fc8a86a8a753aca2347f9831a3a4a13cc2790cda1ea43fc95051872063474987809cb33e7c5434c398bce17ac3068ed08ff309e43d483c70f4619ec3368415089a2bcc72c860f0c121ef4a3c878129a61bfc38094e3065614ac14882cf05a6029491a8073036202240b981930322029c061945308f21b442c1825d28d6048c3fc8a9115422b4c55d8571091a0fac260950d07451fe63c6897919861fe406f8b732a2a29d23fcc979198625cc43e881f104a20f43fc804718720e9c1d181a302ad514e26e84e108ea1b1c0a2930929ce0faca3383a29cb32bcc36a82790f520f1c3368659082a11342f38f2f0bca053c0c6852b1b5601cc91a82b905460b4ca5a90eb032e06bc0b3872b010e1e040ef832b28a61b44259825d174239645488aa115a62aec2b8848d07d6130446b887d2915545e1f58dd09cb31e344b88b0112f2330c72d91b11cb22a1c54b89b7156e29d42b883eb1aae541e5b984c1070a02a42458487167539664bc8cc32a0e2a0c72c8a8caa0f25cc4bc8c4110fa330ca8a8353043a213c4369506aa2b29c472c8a7aa8d701441cd8284a8a7053c26e84e108ea1b1ca158f4926120514a2983eb28d5544e55b8c7514a13f7e7ef8ab8aa232a44a87ca6b20262b4aa86c89711a90b163b982c50ed5542e524906b14bd54266878a66aa0f0e9c1d282f105395416307808f04e9540e0088161054601ca61ccc39150554065ca89a6a9ff24ec6b454fd8732050aa7dc48d1ad153e654383eb23bd53de5558aa519da2a52a7ac0d91989539ea298a6ea9c32e9c3308717271f4e3c10d54df998a060c72954cd86422992a57d41f28230cd444c540b8106098c4f542798f461f3c13c917919c6463c26e85990192023c76885030f520f1c91a9205032e105430794e32946179ca66816722d21cac37b808702e21e040ef832b16e6272c51c8a91159a2b4c55d863106aa221443f893b16021a543498d571c6b0924159c10d143509e613c841528161b2c26e84e1099a0acc3d484710b321e8c7aa83c7246a0324a2381930f9e0f9c93f86090f7a0b6416994d31b6638d45488a7f12a249bc1f583551882501a71ad41124de0044188878d046e25cc4b88c4116020d541c48e3514e950465b9890491fb02ec01e42b388fe338c03785e50bd6533c6d585f50566053c306860928221d4c38187a905220f1c0ec8145295e2a4455d8aaf14aa15dc1f588fca95f1e144b88be512e621f4a418335074d502e13c84151f22537ca7386d31eaa137426694e129c6187213cd4bf04f21b2c26e94c508fe) (q (ReplayFast.packedGroup 6 0x576c4ca898b131226344c8892d1bbe250c72d87ef0cc2198cadc8f2d0dbe1dac28d8d3b0a76086c98288bb10a9592e3e78eec9f07058c7c18e94ac932bbca33564781d62bd261fc7cf1dda52b461f8c28ac8b0fa4791564392fe4d1aa4dc00f16753c7678e949aa12f425c52256418ba632cab1fcd0527cf421c9f38b0eaad70d14ab5563d96161992b1dc307077d58e61978962ac6f13cc2f4563585420ef2846cc351882423444c4d659b8e55ba585c32f04222c2c6b28898ac6753d4023563187be0aa4a54877f078558be1e48422ac5b17e454b562b829e3742b14c777167e1a5ab13cfb914dd589604e8097144a12342635623891a3f72b10c2491f292c2e22e8c35177e2c2ab0fc5930b1a036c6b1561d87b208a419f8370ac37022c2875619a31e16729c3c01b0ca64e1a130c50304c13a5619f8e9500e5585e30582af00213c2e32a83451e151d163a284950d255736329850b2b995856024826cac270cf450d56118132026c214560f82ea2a2a816c0112059583629d8692a80758147bc9402ac0b0efc1de81632c09582e91a87a8ac1303f409349938ca6264ab03c5250cc158161548072ac0700e401b8696ac03140c29a4dfb889a37ec13c44f5962a1fb427a48a585a22292affd09d2bfb074c31655fb8a864c12afcc5450b4610e424b4d9f9b3e1672afbc0db07aa0d6aa17c59d0ba645a2694cbaf1a51347eafb8d1e96831e245a08d0aa23b50645fb83e52bdd347e88e942f0d8e2a8c56a8ad90e5a447456d8d1f283150be88e942eabeb57d48b1511da23a57de38d9418abeb0b7438d8647044e48d42818f60ab5325cc4bc89431cb6515c36f863910722a72a2bd0630ed54476a5695f10cee56a45698a9128ae2b5c19a84010d8e18e45778aa1131626244c6888f1bbe21f44a18e5b2b721a547969183090e122c12495f52bee1c2488e55f7845a28e450289cb0d0a45ac05387d911ca13dc36f870f23a6350c1d255f5952228e44e58a7f03430cd46e88d57034202c459d55f3ab4a1daaad4d5f10f0a25c45d795dd080256a2af8d41917ee0f84af7c7cf0f4d57b64a3898c95bf174c56f55eb81d60de2af4c63b0d25579e74f854512b2377c3384b9d951a296c5ce8a8eabcb002442255e38b8613542df55e181e216720cfc1a9033e04aa33bc67704f1577e0a7948aabbb52b43d955db87ee2b6aa4bd4971659570eae18af0abb30b748b155d792ee1c02aeac0e30739574e596808a9d47090475194a7865a2cf49684c01975e3004a118995294d57461a283c5062205a40094e01868e380233dc50b08961bfc2ad867aab9f0c343b055cd893e112aae5c5e70bca058c27f807292eb52b44ba52d58b3a4b542cb449d893a022aae4c2790d094536008914c9c8315dc72055c7823e170a4d8c0151b2226c2ae2c5970b3a03bc2ef55c38a0a022aae0c505002956fe60983c3060e0ad2adec7812b771924325803cab732b4c3388ad6aa3f547c81f55b79cee3afaadac01502d217b2ad9d19f154556c611c8742ab5f24b448e55ad8bee2cfaad5c40124c556a65478a931a522a32a7ec05329f9569e5308ab715720904a1a55a58ae22a52ad1c3db067e54caad0c24114bd3f068ae833f05a23f02acfc041007a16f2acec6b70d7a1202acdcad514da2b645499471167a54baaccca5f155a2aa49e18a72ab2f554ca3e5595ab0a4c42ac9c2d3062156465418a5d2a5e2a72ac7c309060a1ad2ac6c60d0c1e4b3c00a558b839a2b9a5a4c3df169109e613c80190882110cac4c7a90bd645e43c083b12511561e303860b002956162ae875e939b2a7c5348ab914fa2ab44e68a52ab072314524558187d62a2aa95d52b0f6155fe38586330e5e4dd2aa1ca73042e297a7a2cad7159a1c2c7a252ab8f5211ac955466d8cda2a7aa9dd0b30ffd4dcea6e86d2a3f3041c9d44fc187b60ef27a2cad7159a47e47dd466d955a2b4455c84158aee33b2017d179005e53cc00a427984f21ea420a83df29c510563d48f450cda09e4a9d8415089a17d484a93770bd645e40b183b107660f7c3d187cd0f1e1e443c09543250218bcaab8b4703fe1d647e0860700260c4418983290d924dcaab2ce1f1bf94dceab2957f15aa2a8c56785710e161cb49b98772aaff5594a5687b1131a396c79d87730e1615c454d556595b2418ca568e5d0f613f061ef8073089a04847e0847d01f21384364814928425594a569459289e37dc2bb87b1131624046ef884b21720dfc7ca4fc1889a1664238931d26be010cabd8fc115aa2a741fb8571180223542644fc1a8522a8c55e8acf091a3f02a14d4ad0f62262c4968ddf164650a2abdcad115b22a7c55c94ad2af33cf46525575960629927c8cab91466294a7a2d5750f5219b413c84152af60f841ef87a300e61f343c7852b26ee555a505c76114161adc8c7466d8cda3e4413c84151e8a55ec3d495791d3a4ddc2f5808901160ecc38187612afb1ef43d1557b84c2178caac4e9d8efe178c74e5579aaee14ac9564f27868a3c9aabbc5eb07661c12ab1c473255955661a29558a0ef183c1a3816b2652525a7a2d5750cd927ce12683108d3f15dc81c466da83209e461c816302d241dc1a280170cda3e44a9d8415089a1b2c26e84e1099a528c7a285f50c1a004c15583bd078e0f7c03981d908e203e49fd9405028a1a7c55789f31575) (ReplayFast.packedGroup 6 0x18240de81b9221a17b28bad52f14c9454e6bc8a52a22f0f241979218a21b578cae3503785224bfa7fcc40b1e1602227aacf551e8b179ca23859c805f194c285802e9d4f05ac7538e009ae70d847d44cfb871e33ec0a44d1f871e053467dc27f06f133ae30487c498871034a308015002225725f9c11500790ee63e083b90bd92ea630485cd2b3e0454af14b7d81da1eaa0d6c93b1cb61ce47ca82e90ed9054638a8d0516320d5c843865f0b21016e02d8d1f159e2b543188adb141228f436584b90d9a09743e78b7d15b21c2c396815115021e249748d8d24ba25cc4bc897112f6113410882190ac215bc2b48bbf1882396c49d8b0118621db47088319090610bc0d68ab108c2471c45f8abd038f34bc40541ad9412273c51e84b904ba448c9458a57009a13a42e68d2f1579054656c872d159e1c2c56d8a09139e28f41a5837b15621e144b9897912f61f9c61a8e5b12765194388876d0ed63844589845706320c7c2b481e10436213c42a88c9161e202c403849702a2071c1fa85fb021e06b25becacf15aa18c45048a3d1dda2a043c48973186a37ec3d1870915ea101c6c68d8f02e62a4c1e49215019214ec2ce8ab08a77034c50f44e38e2a587a270cff909ed0dee3d387a307ba48d4299852d05df533c2ce405b9a3e1b2c25c805b145a27e45648acd05de507c565878512e625e44b8893b175e19c45898f29132a4bac2ff82f50fca234cafc837b11310bbe02d8d1f15921cd456687cf0f1225c45d78aef1516101ca0c405b9a3e1b3436584b900b614ec53f84e314aa0bbca0c8f0115ae1c2c569825d0f9e2df455784e10f4e50741708f4500e60f9c226852d26ee4b525bec1d50e1628e450289cb01b22df47948f3b1316262418f88350c0604b484e9286916b22d44ca4b7d8e161cd451c8a05139617d42f284f3133225144a38943125a23d46ef898d12ae2d9c3898c670f661dac10882f5221a0d9a301cc35177e310471b8b6719f644c450f877b21250bbe02d8ad30a760bbca0c44e18e6a17148e3859909c245a45d48bf30bcd0f4631883d085df1b5453f87cf05de101e58e87a687a32d9c50f866086bb15dc81b42ef95220f24177405b9a3e5064384805b13fa1e1c4b9897912e230d44a18e5b175e0d74a0f94ad15a2198492e876d133236a43d9851b188647cc982889d06cd0d7629d805b14f6138c528878712e22c045d7897318822efc68f86cb28321c249de835d15560f443d885f52846179c2e2965c87a3016ca0c8d1f0d9612e429d84e314f629443c38973177e31044b88baf16021c249de835d15562bd40b98be513fa28c439e83d10eee18d42038ab70b8a16640c995ee880f4d143018b7c87a329ec9de878712f624844b98c35138627f46c68dfb0cc208648e3859d284645a42f3927f0c3a065c8d7917513a50d7639189c313fa28c406c8b1907a22a349a385f5065a101c98692171bde0b1c88b405b9a3e1b3436584b90a76138ca0c870904ba33aca56915306ba160c02d878483471664b2d859680b725cc4bc897b034635cc61a893b1862016c5298d8f18da074406a842f025a1184025965f8ffa231a1aec785295a18c44bc89710346396c5d7876b06ba17c430f8f29155959768b48598acb745a49f74ceb9a3e1b3436584b90a765064384825d15ea05cc675878503471cd4318897312f230d472d893b18e62d9c6c791b10eda1dac8ea960318da319c108821905d215a402f8803085e46bc46388d30fb217fc230849701a6068a675c631225628544d387851b1a25cc4bc8c351cb624ec3b690a918ce0b049cc938e86bb33aca568a1514fa29cc3c2897312f225c461a89431c6e396c49d8baf0e2226643b68c6d23fa2654975930523e622741ae515394fa35cc3c24ceb8f0a25cc61a8c73188225e44b8893b175e580c636965b19d6454c5564ceb81b233ac58c910b23fa232cafc565ba2a6294a1e8c32f080a100c1e892eb242e37bc1638742acb3179caf180c12511595e29485730aa21bfab2ac2a91c013b0e38591fd0fae3cec4c58237062624b47618284aca72cfc63341a388be0cb43188577206e30d45b38219143e1f8c08680b9108644440ac89010346262c3dc5037a01a40da6b9c97312e2250c5d789991b5213cc6b95651821a287ab25c493167d25d60b5808a89c714ec68f86cb09c625d45028a3915a629fc56b870b2c96174c2e68aaf283a2aec7a291fd0aee262c4c79039125a24841998b672166287ab25c97509c62b5c3858ad3295a347c36586cd009a2ea4aed8994ab73174c2cb497589c625d2a50c77b0b1d138e29d86d509c62b4caf783c70f9e0bbc58e87a285df1cd43188a7f140a272c54883f1065e2bbc4c589891106377c425887d18ce31b421c948b074602dc0f482ef0fbe21d49098e0e9753262c4c6892d1bbe396cadc4add8a160222271c53b1a3e1b2caf783c728321c2457a8b1d03261eac56e8d1f0d961b343c2804d2c96138c39a804d0f0e25cc4bc8971186a24ec5d78ba915de1734a504add946227f453d8aab2a3a2a34197878716e625cc4b880db188221f45d78add15dd593e28192acac9b18c46c6564b8e6a25cc4bc8c351cb624ecadcc76b0ac22ea631887351bf62ea261fcaf50f5122ee39182cf064643ac38285570ec114ee61f834b1a3e1b3412e964b15ae1c2c56987350c62))))) (q (q (q (ReplayFast.packedGroup 6 0x13cca9c866f0f521c245ce878d12e625e44b889431cb62c0491186df0c72551a337c14f0ff22e741f5866eaa73093467d969109ca443436886771e8a1caca9c85e50aae179cb489122aa732e743c38db312e625e44b8897d188224ec58087ef2a02569c91196a72d4218e4a9c56a1960258e46cc857d07d65a82b54cd0b14f95a9e53d86392d4d56a65338a690c72297c53093bd14b1528e5428a6f1aba2912886c24d09ca19dc67d96911e8a1cac36385e70bca053ca2384f30aae1d7458383030cf25aa4116910d0efe1a1438495a90f194436b59878d12f224ec1f58e588cf31b1c02d85e5023e179c88694a31b56178409c8137031a0a1433c87a8ad6f155c2874cfb80b6093427294bf19f65adcb5c4e158b3a57845fb8e14ad6f179427985e7029e19dc3e583e91d3259cc207866f06560d041a187f901121ea421687090f1a25cc4bc897110fa250c72d893b160253e45ce922307523324b508fc51b32299c36e8daea4472b44a978a688cdf1e0433783c70f1a25cc4be887d0fde488cb5b56b98f0e25cc4be887d0fde5ae2a5ec01b297a5702b5dcbf70f521a1416e83e6ad73179c0a785e50f960fa474c943d2d721e040628e93069201bc67f56b98cd61ea41e396b7074a0cbc8218a58ad6f410c52d4cfb80b6179427985e7049a1394a5f87cb0d8e19dc0a796a92b8a176411693fb07d23a6420794472d661dfc195834106861fe4342808919f61c24216878d12f225c44bd893b160230c472c945d2d6a25c45808979127625cc43e83a92b521b74b528d992d415ad655c8b2914a55ace1bb83c70f1a25cc4bc887d1276488c72c56b183aa294ab54d68d07d61e1460f89792d1a226c49d8dd1287d5a7e00d86491cf15a66b17943ea97f016c78d91f30bce1794a23910d1b560304a1e80a100de0634add91230a1e1ea43c0811f003619e4a51834902720de26bfcdb31131139612684e52d221b2c2f385e509e6155c8918f551afd485600f9214a247578c6d580c100de42dc24f850e9caf1f9c54544e58d9a0934365805b2d321794b5684f30f0a25cc4b8897b12862c0461884e51aff35fc3c289731286507c72b96af23325a7a6bfc78512e6250c61a941f15162a34547870b16461f9c3969123057a1b8a272c5e50bce52fc1a584b904ba507c2c18f550b2e1674b20808d035e139406491532d465aa43d4836f06d64a4c6bf56af956a5a944cc56a989e61c2436f96a51f8a35e468056a58e5a2adab51ca871af22912b4fcaa92d3e2aaab50caab154a5a94b5451238f0a25c45f28979127625cc5df8027283e2a2c4f28a8d14322a145478a87285a1c2c22b872d1e5a06b45898b8722462cfc2fd85acad330934a0f86cb00b652fc2f3814f285e36ccb569699078e1ea438496a107925a9ab50c78712e6310461a8db3283e2a2c5378a87285a5a846c68351021a02e2b4cc78712e631045df8c351b665a645428a6f28e65a8c2c58b72ad331e1c4b9887d1b665a62b50ca8b13ca2a3450c8a85151e29bc38596a0ad5b179caf191f31b565964b55cf010f515aa655589ed1442390c55256a794e6366453a4e57a83e395ab52c4951c2147ce8f98f1aad472a2c4f28a8d14322a145478a6f0e1644c4b50d09307a14f3e53c8d83279d5a7e3968998aa93458c2f382dd25670634039424d849a1b34323871b0cee1a1410395f50f0e25e443392b312e22c044b98c411a165522959ca8d14b60c84959424d849a19dc84dc71b0c8e426c342822d22c60f9c0c685e6ad3b140c2f2424d849a1b2c2f385e5029e1bdc28186ed0f0209e43d4960b065603141e392892d021e1c4b9887d285e510cb4cd699074950bea1785968233578cb4e81191b212dbe211842505ce06645b7569dab9a00f4af1569bac16581e28186fe9c631484b0346f594f218c453d424d80b6093402d86cb0f0a25c4580897310fa5a5c6d986f528865a642f3814f1ba229e453d8a731c6229d2b4cc3eb28872a2c5468a85150e38c63188d988deb36cc718424d8bce39d457985e50a06582c57a86f10dea05740b08f5300260934a214e31abc638c478d56978bce3d5473a85e502ba140c57a94caad2b3adc53455bda6ba56f2b49c55b0aae112c0455691811e02343ae568f8142179ab46ca8d15062a1c95a8a8ea607127c85b45dd8bba4c0a1fec3fd2d114ace9598a5aad170b44586509b8456426ab44c63b0c7a1f5450d91550b555a1e25194a2973b2e74546872d151d59be323966eaa07534ca8180889f8b18e47e2497f8a1225fab42c49509263d5ab41c4952c953d5e19a8f56ad03179c0db95e2a8870d04a21567faa5e2b4ab3ec48d2a5e2cf46b4567b881e3c6ab3cc0ed0bbd59de0d78189296959d654295a11fdd44868908a58a993342c8378f6f216208243a1466f8cde53242f356738bce16740dc9446ace3191ca28966f8e02028c34256438a12590ab36c57f2cd717ec59d55df87d2577a72bcaad15721e1472b8a8eacd328c4b128a1caccf004c00a88eaaccb0cb490c559fab3e2a6ab31c0190a1d5986251965b9aca42daaf7c69706fe258aae3cab51af2293a8a9d1531571567e5648aa9082a2ad2a0eca95152e29c49dec5772c714d165468a87150650b467652ff95922a6c6528ab4a50f2aac5528e511529488e19a83a4a42b310419783c91ede22640149222a3e7) (ReplayFast.packedGroup 6 0x4c9e3d386792469046612693272db60462b6cca8514e60fac5248aef2d9f0f245b141198232583ca3e945382ea296ca2996dcac5b2a045518a6d182e295a993c1191b660934b16825d0d925b3454689c313fa28c45558ad5159229ec55b8a9d080215dc65d9211131626344c8892d11ea220c447884b1cb61fbc1e48ffb13fe34e4697932712cd5b36b1e8a8b15362b3c5548ab508025b62b1ed6cd06ba2a4c55e8aa321f62ac4692848d0ae2369c5e088df0c421fbc68b562d82325b3cb6e50db951629e45678aa921b6293a779c265148d2e8e47a88d9120224842c88ef309910d763188735250e5b84b16835d0e2e1c5422e857117462a1c4db8a2513e22bbc4c58989125a58f2b70ca752dae29c2b16d2870c624dd41aeca83152e58b41ae5287954a3cf494356dd82ea2a3208cc24d02321b241c896dd2bc62a345558ad515922a7455b9423080211742b8857718ca262c4c788f511b2240449085910992544c779d1110c5603240218ef2abc70974b6f41198d9e578c25c8a8d15562b545648a67066a1004b70811915a24e8e38593a2adc32b5451889fd13862adca1194550aee262c4c788f518f2240442589211ff6444463a86350c6e04343ea87f5064242cc0248a2304d95b7e1a596cd15362b3ca128aa9209e2ad2b66c6312d9a2af45518ab124c611742468da711ae235446f8c3516d61fbc3308e9b0d255b3639a96df150e5b3454156df8e6a18c4577898b125a23644808ddf2cd2580c94386930d2a31ccb6f962d152e5a0c85c56df925a11745b486610592078419a90d910955b7612696db8d925afab6cc57718395b5e2fc8d24adab5804b0556cd9e7a3942af1c24d0d9e5b54b6795e30b9617942dd84450aa65496287806f2a49445616f91152d9a0dc2b6ac1192d9f5b3c5498a8b28a6296ab67d6d120925b3ca2996d38642273c50494872a5e0f2c1e68891111e396c0d688af262f4c5c75f47b78e6a17e43db56d194da2994904873515de18c480e5049959e509482456cf8e12350c80956cd817e03d2957c0d3255d5b2e4ac8772ad93569c59e91de92db25b499056c7926e51c20d0c3eb03415b161088b6ead87004447556c188ba490ab5fc5e70bca047ca4956bd8616096ab37c735159d426e6ef909b2b4d55ee3258618a10753c45674f1da95a1cb456c4c93ab4a3bea37ecc930d2519eeabd8ab90eee3caa194c6470d0a19ec11782271ec214241948e5501110ca63b0966e85af377c4808aa50bf2420a12bc45d15450466367824d0b9616ec24f84a31e3a578ca158fad0f02179408c825711fa1bdc37e841106220ca416b82d906ed599e0089666973b15dc5ce56b9985654ba6eeca6114ea0cbc6ee56b383e600fa60ec48d183948269048a60935326a446b56ad88022a12b4bc5bb023e1792b3eca9f0e7e2a8aa5fcaad0e7e2ac284dc88f1bbe3294ac84ba9952a59f452f4155866a18c42bb88490efa490c49d845f08ae1a4c34a8f2d092a092459f815515cd19e639287a2849b093484d8ad7175219dcb4b825d0d8e2a84a5f96911e8a2abc85190010eba2c1c1818678ad4f08ac17150a38ae22b4c3968639147228144e58abb194e12342bb893d1bbe39f45c5892112b217ec2fb84c70ee6460c16288b70632428c31654bf849a426c5d496970d8e2a842b8825d15a62b5c3968a910cee28e450289cb07d652fc55d8ca7091a24dc49e8ddf10fa2e2c4908959098e1dac3b99183058a22dc384831919aa18b431585fb0bce1ea4573814f078e4274a4595c5155d5a863868d04ad2f0934535909b1522596456b5681865e432c3f7877cacb32b4cb3f9547967a51c284dcba90cee09345488ad30c8e1c6c34295f514fe0f2484d901314d5448e84e913097530934aa38a91159a2b5c3858ba92d222b4c31886cb0bce17947aa84f30aae2abc7e2894522460cd43375547849a2ea402d87530ea24534b4b9681049a2ea402d87530ea245345698acd0d962a44aa38abb14fe0f2419787530ea245340cb872b0c6228e450289cb0bce1794a74815d0a061bb40ef807304f20ae4a1783eb2cb22abc5938a1b1d9a1a4c22b845f126e1f6462090b110055a061268ba900b61d4c3a8914d2d025a5e7d694e99cea53a42f356818e1209e41268ba900b61d4c3a8914d15a62b3431886cb152229fc19795470bce053ca178aaf0cde0fac44d8dd0acb30c6412484231f2a2dac4555637977e33f2aa3d6810d9554e61f58264a9970cbc3be884910f6251c6e88fc5029e58da8f9c0db0a752ea602d824d15222ea41f58acd15ae1c2c569872d0d9628e450289cb0bca13cc7e289451286223c6ef89570ed615a4b568abb1c220cd42498e42a373215c10d510da87a3c6a4a0c94112a92c9e08680d3164d2ea602d85e50a06179c5798e750d9a093461491b923e62bd43d0816112a22ea40c58341043e0dda5d4c24d00b62bcc2f38a9107d60cd40a78e752d2e2abc5698acd0c621b2c51c8a0514fe0f241328a55175244328f9d4cb2a0645325d4c63123e6578c5d494d301fa36ac384838702e6223461a8c410cc22d9c29d8354a3730934548805b07d60cd40a79697155e2b4c56686310d961bc43e58ee90f520f1cb2c910d8cde226c1d24cfba3720f425cec335109519be85a8aba89cb1c9c1128684849b09342728cfb0e565a4488685e70bca)) (q (ReplayFast.packedGroup 6 0x36fe5428a87148a29bc06c8bfb11f622246df9162a90b1c6c3238681040e5c2457795ab13165b8c44189011a1642d296ecbc12dca093496e8b9d28a7514cb0752dd97825b947fecffd21b546fe197963c9ffb36cc7b695ab2e125154b71898b132215dc42587ef0c6250ca5e0d6e50312093455e8ab115aa273c5048a3d1ffa49845678631237e2f0455185f10bde1234692845d1b4e17dc2fd88d711aa30d45b58b690cc21fac96e8e50a37f09340c48ffd24c212e48df8f3187263cc2930c6470e3657d434051bfadca295c87d8ab1157a45b6567909b83aa28f44e78a9324c6357c083888d1126223c5df8c31115e3fec09589ff084a4784b7a4ffdadca0624126947d2e662e747fe86470e365c527fed6e5049a51f4b998b9d15aa0974b664b9d872a3cc20c4d6e5049a2e740c485cf235616fc2dd9697072a0e4c24f84a32e3e565a7dacac915563d96568972d1539326e1f88aef1ffa37422a1cabd15aa282451e8ad915461cb431c848d1f3e15c4a4286fd1bbe17dc2fd89592b660c8418c865a83135b945ce824d0312150ca568c9b151a270c4fe8a3115562adca8e942315a22bbc2bb8335131626244c7890110fa248488885ab263e42cc087810d0bce053c1d283a907960a5c14c880313a6123c3ec4f35a83e226264dcb9d03120e4c64d91bf19360934b728b9d0312150c1c98f35045a426a79ac5e5291e1a0c343877f0e4a49b26c0c39305ae46fc54a4c9b849a5b945ce81890a865cdc43dc5d70bca14a4b7d454387262af456a8ad90e5a18e42a1887b12b2566c1169705154612342b895b31eca1bf243dc3931bbe3e7c8df8aa28a872a4c19a8ad515b218e487d8abd159e566c38592432bc6359c22685d7009a49820c4d6e51b6621ecb8e96e510f652b45ce85432b562bbc32c898b1312220c447887d031229ec1e48a272642383c42c8fb483135b9443d94ad15de262443e95ab031245b453a4189973a5b9443d95ab295a2bbc4c589910fde36cc63785430aee52b45778989128621f44c5888f0bce17940a793fb09e60e941e387a90e122fdc7e2818924463ce47954c6f911e36cc539967505ae355c68b8a9501fa360243dcdb3157a2ac456a8a93139e282451e8ad921f6498c540863907923514b1c877d0bee17ec47888ab10f627fc68b83a50c4231ba5cecc9b2dca2e74ba28a92973b5b945ce95ab1e6a51544c887ef2e7e292cb71974323c20f1c530822d07225cf2b9fd6e52b563cd4a2a898b111e5d042bb83351abe5c6c5284f7f8f423dfc91a573d86f25bb42f350b59486041c8884f35957a2b5452b8ad921f618e485a4b9d973a326e2f396f12d7d2e76b728c9b283e0934b9e94ad2e8a2bbcb9f898b00e2223cb05974105be0b6c5ce8a4f1abe2ad25cecaef1316377c5ce8ab71bee319c1c88f34ae8b2a1ca168a45151e17e4799888aae7f5b94a0f973d295a2bbc4c58991111e1fbcb9f83c72e822e74ba1cf1914955d065528d5f14915cfe3d497390bc95cf655e8a9314ae43ec85ac3351b5749c46af4c9ba16a179c2f28fa12e7601b46d5816d0b7e170c04785cb193542d6b72941f2e6652b485a571d951a2a1ca16971cae775ce43d4818d07cd42d6b998db31eda5c24ad590b4ae7314b43945737abc6426ab9aca51149e592c7ca4e3d954a292455685f91c7a222ab99cab1250e2a4ab98cab706ba2ad25e0cbc1156158f61f890b595de42d4b715287957a273c5048a3d14ae5c5c5404543a95a565c1ca825d283e36cc577898b1096150c026963d250d150ea568aef13221fbc4c489431316377cb988577156e26dc5128ab914ea2ad4b578f951d863dbc2a19232ae632aac5528aad155217e4761563d8aee2adcb1e8ab497832b3c55e8ad521f62f04551528795562ac4a5f9287155141268248a64ae5f513c558562dac5a2b3ab96c70b26e93db6543942d15263db452256e3adc629d2b95caa514e62924b94d18918564ed279bcf3715495c9e6f1903aae3f5c7c2f25725864225b2b8fd35d1da2143cadd971eae473d8c21348b583aa22d2b90c4b317415c7e296867e9aeb15fc6ba5251844e494216bc73505ad5c6eb8d8a529c7f175c71f571d951e5c6e2fc90389c8b09047228b02ae33081c1bc4c6f91f2108c0698c6eae2f0f24197857703aa03641328ce711f20fbc1f6887f110e31045f28921115a3be42158ae7063e4272b8ac67f0d02523c11582211ec15c4e75f831f116d5c46447884b0c72488ab87c22716bd5c36a47970ba9e6028c3825709954a2ac4539970794920fc48c5904b18c95c161c991beae0746bc3165701a87a1f2ab7fc395237d5bf66158d5eadf7338c27384450aa612dab7cc4830ac2139ab7bc65f06b15ae6b5c91e0adeb012c1e59088ade706b444850b5a16a262ab78c5cb014216fab77cfb9201a262280ed01d1f715bb605e818b01e95bae1ca879cadd3498cb73ca5704ca2a02126c24d02323b543c785990bce165c0c5827915ea553208cc24d02325b963e68c28adc72a1c552826514955b861328a4eadb715dc5e0c48d0ae22f02a1dd43b188e54fab24cab514ea29849e18ab8a3cf29e43858a7ca0bf36bc52c4119849a04643618e4f2d2e1e3c6144e4f8d8a1b0c72786c30d8a19dc194959b21360fdc533905f0642479a84dd4ad0cf618e484d898b2c92308a194c71b0651) (q (ReplayFast.packedGroup 6 0x577c09187cd154a2aa480a95a5152a1234b1e8aad0f461c2457a8173112d53de009895c912f2a9454a848d13da26cc510832f07d6225ca7b8e7d11fe241c39b8c35112a198422893fe912f0f24197857d0afe407c442887f12762c0444b8ff50d2e1cdc0d0501f9c1e0d54108901eac7b1cb4385876b1fea255280ac79f202a297ab18cc352585377654b83c91bb957ee1e4832f19ce26f452055df86960facb9555bf8032006c1a455538a6215ca951c57d0926371229dcd0525462c3a1fec18915a614ec31c8ad70c622a4408c834b07fa554aad5c0db0be2163aab4cffb0cde2c5484e80db0b1d19be38b821916cd14ee0c48ad315762a441a583fd154212345578577140a28e44e581190cde1b54aa9845d1b4e5b6c46b8bbf0b22034c0c1853aaaa73cc4566552d8eee5a22a86c7ad2aa5532e1a394ca916f026445b54db8e4658c2a4ec4ad2939512632994489d530ccc7544ceb8e9633ac32689c118c21f1430980810d6a020c183870728a214b476953ff870e043c08693fe92cf4cbc4b341518e2e054227ad61109e92db65fe8b6c9a3b074c68e54b380425c4a862d1b1218925ae676896a9fc31dec7f05355a88e4d527c1d4b30b2d300e7c1807282e359040b846018c02300a5fac49517e9436601290d8a9971dfcab44a0b8aae282aa62c33f2b7d52aea628596916f008445b43818ca20e029bdcd9126f532362f88c8ca4b30cfc92c4fc180e23f02a4ec64f29394f6e00d93da9fab006c7ea4f6b80263daaa42c6090bc9518e1968d569d5315ec7544ff98ea63fe278ec6891e3941de83b8b2ca8470704a55530786824c1a74bc6451d2d4ebe1cf95aa89cb192c27253058a2e57ea96ec55928c54ac628b93048ff30ec43fc41af835e543275dc33f1d75490622092b0848b2c546828ae7048a2c3a918d1d508c5485616082c91a1a188c3ba444f87de0734227481d8f0a25cc6208d0b040e25f43f78f6f12f624844bc893b186a0cbc1e48b7301b6034c4b889f1144a26dc40e8491156a3ff455c96391c222c4c2bc858700521f544658ae72bf215a43134491a4620f4410887150e86341439b8491161d442604c809b0855413e343868317ee1924325951512453ff638d910899f71e244be87ef12f224ec4b983c913da28844d98aab155a50c47088b13092a48521fec189049a272c5028a3915a62abc55d8a7f0aee0cbc1e4866f11f233ec31786310c7618f4566871b0d0219fc103844d06a621fc4438c41112e2f945e788ad0b223dbc06987dd1086055c1fe948a91f3036c2f888f89e6717ec0e68628848b1ce4122869499f71b5467d86470e361a04779c67f08e6552267dc3c9065e2abc55d857715a628e450289cb159a14ec0698355110a21fc4438c41165624ec5f28bcf115a2e1c2c88f6f19f62d9c38b881d21cd33ee10c865f035a439a29dc3c90aee14ec442887f110e3104595893b17ca2f3c45683d1170e3fec7b787171a0a202c40ec739003e1a5229dc3c9065e15dc1aa8ec70432084429d881d0e2a17bc67d481d8792341458a88e1161e124c40e88af1ede206c49e86970d26007c756c73715cd206e43c881b0b5617dc27c481d892624046ef881d170e13e2337c189155e2aec2bb8a7f065e2b5c56986392c7221fc494866f11360f24513835521623b1c069820719723ab438483eb29953ab60c4824d0d0e179caef94da99732b4c51c8a05159a1c2c1e84bbd81a615dc7fd9231042214ec65c474787f21d1c3dc4a27939628145698aaf157629fc56d951b0aee0cbc1e483f11f72262c4c4898f1202212c43e8921222218ec31e948b2166456c89c900a8e831d04124943490c317e47944189849a06244308a2724c22ef4b5f4deb98aa2bba5dec5cb0f3a1794030852919c613c2585c7350c624dd438b85710f662ef4585898d131e278450a8a431cb624840ea87730c5a18ac8a183191aa342747564b0b8e6a18c49ba87150e2e11743d98bbd1316262449688d916d2450480d8b0a978354b47798a70944f06241268861144e5afa5d1cab12dd22a4a513c5cb0b7e16ec3ce85e5093e14a42818a2719c6431c09a968e944f191c38d8d510f02030c495c1f706912186b728189049a2f044308f311256289c5468aab156e5474a118a9d15923ccc2b8857728aa11741c9898b1746263a513c1892dca2f04430824d1e6224ac513873515de262c6ef95e32dbe37ac8244f3383125b945e08861049a3cc43c18d62944f2a145438a832dae2a2a495cffd02465cc41ae8a8d138627f45558a7b2a3a508c54e8ac90aee289ca2a857108ba262c47a88d9120249042c884c9239a24aa1aed73106ba2aa4a12904f15353cc6323871b0cfe5c343404861849a2184798824d031221849308bc12dca1e0c6b18a8d150e50b452287350bf23ccc6fe4d63ab562e74a2a8aab156e508c4c585771202544a5cec73515de262c4c68991111e377c72d87ef2e822e744db8a2513e22ad4ba183351e5a42a431883cb079a358c4254b9d8e6a2bbc4c78921131624042bb8ddf111e1cd42fc9111202e16ac43284951abe5cd2430cbc12dca062412692dd0c8e1c6c33f868108e6081cb2b8dbf173a175c4bb87010e0a1cac2ab926709de010c0ba8a8714b617e41908dfd175e21841364dbf8c8e1c6c33f8681040e11346df94852e1244ac39a83f1275d) (ReplayFast.packedGroup 6 0x2a145458d25150626763e68d6691bb26744c547b783de23745a181890bea1edc53a8abd1846262c447952f14c23db46b181b52bc51ede7a681ef031223745a18dcb0aee4ebc2fa87b71c9e4984acd8c2317ea262c4c7888f1202248488885ab202e21942499015866a4ffa5cecde318451ede7a681ef031223745a18dcb1f6217d48248d252da240545ce83930f6e1c24b4d877f0caa194c4f180e31f551ede3db96d2973b15dc5ce909b14ad4056acd8f1d17013d360f7818911ba2d0c6e58f4d1edb0e440c48faf1c9e08b4928825b050e4a4c193837105b61dfc92b4f4d83de062446e8b431b96578c784c577097206d45ce916d14ad372e2bb85f5150236cc8029626968706242fa860d0c1e1f345a18a751dda4c9c55c8ab50e5a5a243858a97247229846b3c3911e992d0e5a18eed264e359c9968dca9daf289c5274dcb8aee289c50689d914824c8c172896a9acf0e443cc86c90aee373c50e89af153e0cd46b38899254612546c0c8ff126e42e46a2cb3f16252d0e2bb8a1513c2457c172896b14b2289c521879f1e2e29c46928a78944f31d46e58d5e92d70c84a9788911126223c433893b10f222bc5c3896b1a4e3c2246ec1890bea07bc53988dd15623ee44c58a271552223c6c09740944f2ac41f885f51fa219647dc898b05ae2a546b181b52b4123760c485f50f9a3bb49938aad15521cb43858a2711ba48e43648a5e944f2a9454a95a5091a58f246ec3eb18ba1e6452497410722223c52f88af23c10ff64cc871109ed07be0f78ad311ba18e456b8631159a18bc548832f155e2aec2bb8a051472272c1fe85f50696289c1e4860d0c1e3b743a982e50e36534c151938712a2029c1f59013168622ac43f8d390fa2383a5a1cb0117ca34bc99085ab048e286a46ec1ef155e2aec54883fd15a60cbc5028a39139617d480a47bb959e1c6c56c467b82c206521aec7350f7507be1fe85f50cf61ddc3bc835d13fa2aac4e18ab7151a0f2446e8ad52a3a3ee4646898b1312240443e91110b560e941d1843b2272456c0f7900a91bb2a341e48a3113862aac4fe87790c5e17d4306860f0f9a0254b8b8c8d14a2237456494f71e2e43445688a67153a18fc32083210ae22d0c2f787a30e121dd44ac888320da14ea5a1c3c91bd22d0c49248dd94622a344e189fd2e2e294417283c90ef20d2c32c86371dae1d4c3e383e9164e50ec889825d0f3e1fd442d8a9d008e092c2b8845d26422374264435d9eda1ddc2fa835d1a8a2a1a1aecf6d1f5e18e4318862f06963ec40ba835d156a2ae43628f2b8e363ff4051870086bb3db41a581750eee46fc31c86310ef217d494381b506ba1b147988f2b15b10d761ae8acea50f0d2c0ba928721b63ee4362898b131e23d448089211b7e2ff48f590172e2e5c6a8dfca85154a2ac40ba970907e206d460e8a949edb183c30686390c6218bc2fa8f6d0f9a4d148df8a8b151e53dc7ad5345956a2ae4a7b9380a37f46fc3e686390c6218bc9a283c929fe3c5ca7b9544a9ff1f34318901314ca1e7c6e78a9aa68b004400a801311d6414c49151bf8f9a46fc31c86310c5e4d14a7b8a531402271c51a9716a9ef1c6c3a994510f8d4d1652789f9137e28b4b8b51bf802200540099323117a00c445497169edb18c4a188aa90f9a414a33dc3fd0cf62adc5558577151a17d47b696ef15a93db655b860f0c1a02541728a8d155628c44e189fd0bea1f34b8b8a511eda434478b8a9d14ce323419785772c723714b40891910fe12241f7907320de274a7b6ca31151a270c4fe971714a232342bb87cd012a0f24197834b15923db456887530f8e0fac5938081060250ec1ca879f153a15c422e8bb7040e084410c82850086132446b88d5177e2f947fd91cd16113db6197963923ee24a453391f10f3e2a726a9ca33264531be63a8a56912f004400a94f68cf70ff42fa867b150e50b444b8c6f1a8b2a4c39a8a1913560cb41fb8dfd1316223c4808d2f070a0e1c2d58249048e0aca637c5f50f9a2a1c5428c6f1516434478b93451506296c481848d29fd31be50c89ab13ca354a44bc897065a3db244bca850bea291454387cd146519ee1fe8897065e17d41a58c6f02ea35140da91bf152e289455e89b713e215c439a97311f725bbc1e48e4f131626344c785791e62220c6ef8e5b124219ec34a9183058a42cca9bc0290a7546fe6a281230aee5bbc55185431a4a2b3c7278f30836b175c02686c91fd218740df81b51e7135161a592870e6a46fa637c3fd112e17d4306860f18de35143e683c92c623c5ca9b5631956a0f243e69381202629841ca879f152e15c422e8bb7040e5a2455c87530f8e0204180828500861324b1888d6ad131cb4b964d459a8a0f242bb87cd21a23c5cb44848d1cfa1cac39687c72a8a1c6c207864728a15a268098a5c9b9f1054480891d1206330c72d848d1a4a15c46e78a2d0bde1e8c263862b0e1252cc40656578022005400989149a8b1f346a283c9202628444d189dd1aa629926a2c79f1a89577e69c88b69a8b0cbc1f595df13f226fc5168d44abbf34944d78a1d13d2354a637c3fd112e17d41a58c6f065e44fc5d48a0d13b240561f58d4498df0facb714a33982a28ca5d4c3c91465225e2fa834b112e2ac41f88fb92e12262c4c887ef18dd225e55287cd2bbe225c8688ba91e2f0e5478b48978bea)))) (q (q (ReplayFast.packedGroup 6 0x507c14f8acb15922aa455a8a790e5a09a454d879f14ca36bc4ac8ddf2ae91e7e3e6879f134a293a14fc78302321f343d18407283e1c241cf829f1b0629ec53a8a7318fe48e452c4c7f94f6360c6de8a71134e278450a8a7d283e1e7c52181d50ed222bc48e8959279e42a43b5831f063215a451f85f109ea0fd48d74a3f83aa3ccc8d780d7147e366a3b4c1070aee24b441a89011bbe19844e88c7519323e5422b80cd2cd50a7e3c181190f9a1e8c2038709202a507c3e68769136e28944f88ab715725a24b528a972c924f0c3cf8a4b03aa28cc457891d12b21db43b5831f063215a430185f10f4e46bc1e3829e8c07075406c86030c5220cc6ae812d03524dba519c8f5106a220c9454769a02a507c3e6839f209222bc48e894512b21da45688a3314ce0c8460a8d34946731fc2f785f114662a742b8972d23e21dd4399873112520c7c5808d2f13a528ce3e6879f14a2269665f89a5146531fe3e68c7f153a5cb47c88de898ff15dc3cf8a51213636e23b4c7cd1b9e1da463f8e6b0ad215bc04e857718a6189430f85f10f4e0f1c687872d27861db473e89a3063e124c02f880711d221d427b86e324b61a5449b8c3506320a6c00183d098ff39ac2bb8c531e6631fc1e983d51fae46bc19696f325d93f5e0138fd7134539ae75f876b0e5a29a263fd1091a6a0c7c18c83211346494453447698aee314c3e68e6b0bde17c43d383c70ed226bc54f8c7f0e5a44e618c876c9b9f1f348b08dce9f2317d489c4c7f8be217bc2bb8c53143a2a7c396876d0ed60c7c2b4861f18fd1da612e84b90f3e34d418f83190ed1314e01c8035006e49e23b4d1090ed203640ea898718a62c543fa9155009618ac7c8812d1ff220c40828be521711da64cf8769250d39aeb6d8f331cd61e7c4d789e9143a45b454f4e6b9e6646fc47888f716d62cac0d6960318e619bc94381d51cd618b2943ca0d14a649463968ff90ed546fe5fe8cfd141a294c4ec916d8e5a1db43b5831f06323fe28b0c5f51b7a44e63958afea13732fc4d2c5f513494126a0f87cd125a23d441a888311b224045fe904913fa28c45688e4d23e2299c54e928b0f3e2942824c5772b561f34702866123d6198c824858b26b61e9a824ccfd2262287cb348a110f3e283280ac7cd154a2aac4d989ed155a1cb480a9599115e24744ac876d0ed60c7c18c95a50f3e292479b832d1cd61e9c1e3898707ea46bc0c18ee10fb539ae0ea8f330c5246bc2fa83d51cd61f2280acddf111e20d45528a2113662ab47cf872d1c222c4c54a9599092a124c3cf8a491a5e2cec0ea80cb13a131fe73e880700be124c43a88e909ee1b8c14d925b00061a5463f83d09ff315a439686310aee2b9c8d7886f113a036c64695ab19de4c1447886e316d6496c5894f4d9e9a0d1c0b593289f4f102ca30840d002a5b0a7b6c5d70d925baa7afc50b2b693d363a982af1ff2194c2858706838f18c43498f09092a071c45f4c438816310a784c631194a1a4c854849308c1393e31885771cfa125448e895913164c7c3a38ecb10163d7c6824e35911e24046979321070e38d42d547b7821e0aca08cc7b71522046455d8adb2a362b4c557857717ea3ee44c5888f120216ac24983f115a628e44e590149b5708b40f7d25118dd04663db81ef14fe2b4c08c862f0c6218e45668ad712d71c6cafa95c924c104663db81ef14fe2abc08c8abb0aee2a445698a05147236ac12686770bea3b74172896b14d61b1c5508fcb21462b5c38d96d49b572a4419a8abb0aee498456b965914d6393c6d58a549c9f0974116838f24a231bc0268dbfa1462a82637c28f05160bfc12d415583aa357c6ac89d082331edc0f78a7f155e2b3455d8c6f0bea04642fd85f50aee2a445698a051472272c19a83eb109a1df44248bcf112a1fbc4a3967f1abe29ac52a838f02aa2b5c6df80c901d6163c2c88af50c4211743d48aa1078e0dbc02697229b7f36fc1a183411cea25420aac72d0e162d6414a815498df1edc5578a91159a2b4c5028a39139631bc55d4dbf86e65a7491a4c6f8aee0cd44268849254637145e7887912422cac49d84951ff642e4859810f021a2cfc1228f950e2e1ce45b3820f143530765368a5718de09040838fa68f6f06242fa81ef0f6e1ddc60e89fd1556270c5188ab7151a29ec6df8ad51f72262c4c4898f1322223c480887d12421fbc88885ab263e42cc21d810d1c3a2b247b68a6726ca43f43ec83cb1005387631b916f0fb2341442083cb22c136fe70e8a7a983b1edc3bb81890bea07bc3188639183a2a1c5378a8b151e32b45498e4b15061b0c9304cad8f9a3bb260ec7b70c7218c43bc8777031217d40f78cad1b7e3074727926115b254ac4c58f6d2e2130765548ab5159e52ec60e8a9b1e1241226dfc189150205d437a8a7d1c9e3cc40da8dbe995b0624306860f195a38763e68eed264e507a656c6390c5e1bd453e915f0f9a53da5a1ca2714a51ede0c485f503de1edc5558ab7151a15dc5a1901d15a92d0e5558a8d031217d455b857714f60cd45138a510f9a3bb49938cad15a22b242eb870b2d822a723dbc1ef0f6e29bc5438a85143226aca1681890bea2d0c549873507ee1ee44c589011bbe44442d584950926372e59f8694968706242fa8b4314b6372c54587cd264d372e3e68eed151e1cb46b1c70b24712d0e1c88e1d150e) (ReplayFast.packedGroup 6 0x47ac47a8bfd2b56377c46c888f0cb20cb46978f2d18a617bc409859101923164b348aa31a4b17e41fb8e3498b30e5402681b50bae179c9fd81489027377c7968577086a162c2319009117e043469f881298a7377c796832d0d8a15dc48091eb11ea2ff444786590b1a44c46cd844d086a316480480c9013207148ea8c531c7e255420d8aa3175e30649ff4d03906a4d2c6814d0f8096597c2314d0391ea2ff4480888f0aee295c50685f91a1d31fe2468fb698b32c3c45f9009246215bc71c895e98af19647969008886b124c21a869298a7377c480888f110634bc70782070d0618bc3498695170e124c59d495b8f06046414f806690f7377c8ed888f048234bc34c932107e6286a3f5c60f081a1f223a2c32d19cd0b5e033878302322aac16b898b0fd610843a242d780ce0b5c3c1811915561fae39a8745853e2ac216bc0670f060464555829f1562223c53982d72b42281a16bc0670f060464555829f15620b5c54a8a731eda29240ea85f9106a19643a2887b12b61fac51089b3100e017c4a5890f0e3217cc36a8e3c92b7315c8bb487b9dfe1fc44554745949220d43a287eb820e1f6a3a2c5f9144226cc52481d510f61d141e9805f121e17cc62c47458bf229240ea887b04ba19643f5831f0e8921ee2b7917712b61daa3f5c76d1cee10aa3a2ca2113661f8c412880710aa24044478883065a383c1aa821d2292091c06f81232b050a7e3e692a0820b0b247074067853e019c50a89e1134e29ec53a8a7314f21bd45408577225617e473e8105123a42cc7274105892612544d38a150209019e14f874500ce2b3c56494252cde3c3c55a8577145a26fc6de8ac883a317c40e88628820b24046ef96532221019e3a2829f020a26dc51289f1156e2af4318873500ce15c49ba87090e2a1c5c3cf892d1a060fe23cfc91d12b21dcc18c86030bfe17f457395ff25c1180e4c58959123a1fac31543f988ba15c4318892d11ea220c46c8b691b4e132410884872c3e17c484e87a91a0a1fd41e38b0f2456011a033c105156e0a7c55e87350e8a019c5c08a60847f140c130879e80cf2af454b823f1316314c2fe85f504ba256448e88af156e1cd44f88a2507f2074c2f883d50c5a21ec52580670c0521ee364887a87f32af42fe85ff156e1cd485489f1144a26dc97087730eda188c38b91af07f210a2629cab71c522af23cfd377003908fe55b8abd0e6a27c451289b7125a31e44418ddf0cde08fc5308217064247948ed8b9f04da115cafb8b151a0a1fd45878049066637ba11fca9704ba1b2411f81b510f508fe4f88a25136e28cc52541058e8a0a7c08289c313fa2b542fc8c8d047e299c190879f18fe24744ac8c53263e203439e873b1a4931fe22e8217125a49148bf90de8f3f299c56a85f9191a28c44fe89c30f3e262c63f4d258e2e1d8c4e98cf1839a18aa63fcc2315a9314e4c58959064217e476587b90ee636bc1fc8717235d1e7e19082170aee24b447a8c79110624048f28b6d04da16ac06980d900921fcc3fa916f1d9210bc332423f95aa17e464689fd1386097411f85710f3e24744ac898b263e18ac0e687eb0e7a1cec4e98bc9863e1c5c40647eb8f7210743b9479f88ba15dc49688f511b224045fd85910992473406980470fe645bc587821116d108fe56a85f9153a3db47c88a50820b18c43a28577053e314c692879f020a17e439a8c8d047e247480b8e4e820b1fac25c81048f3f2ff45e48c72847f24b463c8c73047e0d3e8f78a10847f223c31885770bf21cd43cf8e7c820b18c42bb8c53139e28f453683211b9e22bc48e8959020a17dc2fd823f0e722b9c1a787150e2e1d8c84e95fd16290d3e19086310aee381475f89291262187c3118963179e10ac1a78d9a847f0c8463f87730e12188c93441058642373c48e82170c6215dc6298c8d020a1ce439b823f1c0a47943378763162a562c315423f925224cc5f2886b0b561a441334105991a0c846e78959042e18c42bb8c5318fe42a43b98e7d0e2e15a42498b151a0a1fd4678886311fe24dc11f826d21722b9c082804899e3226491f8cf09b9f085c318857718a624b447a8c79110647945b6956904da03649d24d258c621d142bb8c53053e373c80a891d0fd617e439a8c8d1a4a405c4d78e4e8fd718c42bb8c53139e28f45518d251fae17dc2fd88d711aa30d45df8b6b2ad21fac9ca8e50a02b18c42bb892d11b224046ef8c732cd22e1c7eb8aa3222231b4b258c669faf12346d34dcf8c621d142bb8c53053e1e0c25c8dcf115e24744ac8f6d1fae17e439a8c8d202e393c4328e6b133d3f5e12e86310aee314c4e78a3d14ae03640ea8fd70bee17ec80a873915ce202c3f9804b025a20cc824cc35177e55a280ac5f703aa18c42bb8c532152180c38b90150be20f5403450158bf617dc0ea80d91a0a2c5440587f50632012c3b9812d0c3e58dc41946038ed61db430f83190c053f5e52b8f91820e39ae6ae920d2171373e25c825d0c6215dc629892d120231cc7b68dcf0bf2444439a8577120218c46ef8b8704ba314c3498e6b202e256c8d84e6b9bbe28ccb9a4dcf947a28cc52b4dbd911e2404687c5ab0f3f12543cf4745853e2a945558aa90e8a2ac263fd24f1c091d1639a85f90c6228844d98dfd1316223c6ef8c6d0e8a1e7e249832d07ee4ffa14fc78302321f343d18709080e)) (q (ReplayFast.packedGroup 6 0xb5c0338d5517f21e0464285cb1a1d2fe63bf8e1902d636f45fc83c32c2e3a9a70cc6550ca6239c70c8926990b38143c0832b2c5a32141a3834511ce386647688eb23362e02702c5cf1a1e1e047d486551f9e04540b58dbd0b7e2fe4b0b8e009aab019c6aa88ba9b9f172c6cac6c90f2d22ee45d8407880e1e8a45dc06705ae22ec3bf86530caa36542e58fcf02d636f47008ea7077e0abc30584169b7b4ab428193769b2b019c16b88bb0caa194c028847d1b2a1e4c7e7816b17f215d46e18dbd0b8216ec70081bf055e36426cac6550ca61dfc6ca816b17f215d46de8e011d4e0efc4b282cf0c164ff41424dbda55a1e84b004d959f9e00fc044878f26d122ee3c083451a1e1e3c3c985cb00a231bc4b2823500da1c8ca5488bb21d61424ae7828c9b1311742b893750e2a1c5c3cf892d11ea23645b484c90422011c9d0961e9aab0e542e7879d0d92343c3c08fa90caa3f3c08a816b0b822fe42594d0f868a0d1c7e78c858a1600bc9358af485af0b5c4cac71b257106d67cd88a480cf1e0c08c8067147e06d455b8c85157218e455e87830232019c19f83dd047e2ad43858df707ee509c4ca82071b1132b6103866696f338941c24b2f89ee4c145bc41b58f06046403381b5147f0f746ca41b5836a2cbc656941f0f06046403383dd260e320451f870918032b545368f1d247128fe59781b500ce1e0c08c83dd260e32b469f8017283e0cfc64087091e0254cc10381f51e460fa46c48c00836b32b459787830232019c19f83dd147e371c0da8d0f02c654cc692c23305be3202600c5f91a49150e5548ab1155a4e8c52f41b5995a2cbc51f86570f06046403383dd283e0cfc1c8942706e6081c11494c51902572cb7687090bea3ebc0da81231f36150c79194ad07d21ee4600898b12522404331959e9a7f51645674d25a95a1ee2687c33f298a0f0c038806d114a568a681cb8114bd32b60338cad190b1e0c08c8067147e194c32a8c02983b229411982dd1c01300e19f83dd180659547bc8089010e105a601cc810e42300a597c783023208fc0334a3f8f0604647598066926b36bc52e487187b601cc0b194c48e3b51c449a8dae8a3351c452042d78c8e1c742818e1a847f0a7c73383dd19022fdc392872702c63a545ff925905562cbc20b41018d0a09e434040678f060464033829f02022af40338aa514ea2adc4f88a25136e1e0c08c839f09ca0fdc196823f157218e44ca898b13122644441888f2182250c00787ef21264c8469c8249048e1f6443888030536146211fc71b22c600bc11f92ac8203019c3c1811905ae040453d829f0f06046456a8a3f0e5652b4323871b0dfe140c95c4a3f95aa17e46468a3113fa270c2bb842107ee0cb44c5898d131e264447a8883111e240472d89210fde34bc99083870b564c7c69c810d100628fc12183190fb218942178dac947f28c44e188030b5627f44e991af091e3be431387d90c4a107c0144625884610a41e38625190a1ea2080c0670f060464272810090f715dc1968d2f12c60d54407863b0c7a483a272c29f0e56196439687351e3a1eec32384e50dfe1c04a4782a905622c7a1dcc3b90e0d139638d86470d86340c33f4435a4be0ad2080c7830232019c14f8435131621ec080843513162564272857108421dcc1908a6c89cb040421a82d700ce1e0c08c898b084229b41908a09139e2a8c1968959123a22bc2bb8daf0ee6139452b8c1d03aa187c62b8eff147d13964ac83210ee615846d787090d86175c2728d0388e64ae2272cf050cfe1a1c27882dd05a213943248e0100753166384891d115e18943d483c717090406033878302320a7c0804c5787e60c642144101820210d44c5887b88422a02080c06705ae10d44c5895902021e0c08c829f10f530362b8881290f710843628c0d11e22dac43d4c0d8aee56ac210848d09721b1443d893d127e2e2c43c889523da105469785f712b728f450489cf25c256ca43dca3d139e12341368ca50d3221ec20a95ad1e2121ee31789030ae24b8a0acc84302b104063c1811900ce0b5c21a89591316040414f84212dfe2a8a409d2e10ee5040612e8577053e204c06c81d510f623c447d8b6b17ca20ec444826d23d630346ae812d0202012c3f98b0f0c7a0cc434a81e11bdd21ee40981d501b2097432c895b1206241c49d883b04da21ea4adcbfd04ba196440980d903aa33f45fd85ef12b624f4618812d012e012c68787f52366314e84e861f0589256e0ea80d904ba19641368d0f08c604b4463883310ae31041968f2d19ce37bc1e9821c9027108452b443585ae019c4ad84351502377c447881314b2553c1208e18902715dc48085f919da29c436185ab0906444407e8813216921ee67e8bfb025a17bc6874813872a01342eb8f39245213bc6aa8473011e15ca21acddf04da0b5c4ad890111b223d4033878302320e7c5fe8c53086a123420a8f752c4a56b434c426d892657a2109c7f31a0a0124109826c886b15dc48091eb11ea2ff4ad58ddf111e19641968d2f1e5a10d42f788130b22034c62b887b04824b4451e4c57865a29b45088d24886b15dc48091eb11ea2ff46ef858d226210d462b80590ade475443d895f14da248475e4c5385ae23d45fe8ddf12022364629848d082a32947ba96250d3217dc97c4c5380ce0b5c4ad87830232340c1cf85771202) (q (ReplayFast.packedGroup 6 0xf243188aa308ba2edc10c8571147a28244e793750e121c541fc88af123a256468b8f6f2166256c45b848b0df9315662a8aab136627b4b568aa914e62a143188fd10e6a5bbc1238c9b1ce610e405b95e498ab36cc62a8ac929da547454e8a7b1316263c4c8845d0ae2220c46c89210fde18ac26490732bbd31566d9873518aa3ee44c58989131a263c4c88883111e23646ef887d1cb624843f78d2514e229e422e857120e613241628d41916e18aa692c3f10e6a0f2464d83a31a2e518c7078f2d03a602c469d8b6e98ab1cd44d589e514322a0c5378a8b0c623622628c9ab13ca296c52283211b5e47840ea81d10ee63bfc1fd91ae989f05d4272ca83211e296a16bc06326d107b6a8e8a5114f6099454640f785ae019c07b941f1aca07b42e785cb071a52b460a84e52e5e34fc5c08c4f2d122972272c0670b9652b460a85cf09ca17d48fe898b1312263c5fcc92d1bbe24845fc4c4f953e294c534906308ba547c84749358e165a2449a4c15a83e3ed25fcc051283e22d4b018bcd17f22924ad281d513012fe680b800f21661c2cb448ec307a20e445384bcdad62418c31548b59596293c54d871d83aa15c44c044e58e3a019a1c6c4e5156107b616b80f7283e019c0f688b50bea182c08d85c109062d8469f838d089352b48fe898b131a377c72d8c6b08922b425b0d41f04ba2d8456a8ab1159e273c5048a3d14ae2b642728f1d2d12306c3498a81126e24f45df8c4118624a2a5b0c25d295a47f44c588f5106a220c6ef89b117762d845558c6d15512d86a56941f16c22f3425c8c6d138627f45188a51251629ea5e6c6931ec92d863498ac89363507c36486931f6922d6b4785be90e313b42218c4e84ef2a7c52993ab14d108fe5658a9b14ca41a46d442299bc219c20f6c0f705ae019c0f68aab15522ac455694bf0e16513c1fb8395293246ac4c686c91cb657ca0f6c2d701ee507c03381ed1a7e08fc1148277071b2b545368ad91e3a358a13bc5f510e209dc19f83dd071a34941b84871872609da224ca67088f1c2c6d742779a7e52b4a0f91fd131209dc00789910fde0fdcb08898d1cb6262c441892d0e16417c6d786631f760cb484989dd143d09de5688b8114d108a62dd849f1f9e09dc114838d87ba3e6213bc393045308a45408ad514da2b6478e93c2847f34fca0f86cf09ca1e74a56839307ee08a42fa91fd1316223c6ef8f652a9e1a4c5e68d2c84530fdc2df80fd045234b4890838a845352b46a041ed85ae03dca0f839f00ce0e548d586c909ca52b413b833f07ba3e64a368781284e3f3c7f380eb045210b407e8871215e320428985f50e1247f411f898b1312263444789431cb6515c37083f70eda1dac18f853909ee23a443b925b16c207b41c6427785ae03dca0f8067072a46ac36484e5295a1d6413b88b50036112422184471fce16ec07e85f51f9647f44c5898d111e396c4f9870928ae0fdc4d849f38f5214d495648b58efe1394a5687590cae080cb4b85f50c0e182c8fe80131b86262c4c685c1111e396c07e88b5283e17ac7a4816303b2053414189f307d20eb43d4870928ae26c66968a7b14e25a2453c48b58bea47f44c5888f283e13cc2f1823f078a479c1f48d2c84ef52b4033839523561b24a0f8781068a3f3cb4b85f52b0e47f44c4898d1286396c71287091e0208fca2b80f9252e13cc370814d0bd60a441418277076e0c42272d41f15aa2b3c551968915b108fea5691fd131226344a18e5b0dbe515a07bc2d700ce03dc324864b047e3f3c60a88b515562ac4a5f84e50bea1ec44c887ef09ca181c52483f726ee261c28783c70e4a1ea211fc0f70c9619243bf823f05ae019c2e785cb136205ac59693770c0e16d428780c700de03ea4d8c923124e23b40458089010e23bc48a89b103aa15c42fa89818c56315479448b581ee192c324823f05ae019c7e784e50bea2fe460a839713021e749f8866b01fa1ea41e388b515022b545368aa314ae0cb4120804501b24c5260ac6490c963f3c0b584e50c0e1dfc08a93f1018e37cc361813b26ee3b4429490c697f3019c16b80f70c92192c7e784e50c0e17d43bf823f0d8a3e741ca937725ae05ac9bb87a91da20f1c1f0868701f6081c06380fd116a2a0452b8e0f18a2357245ad1fd13162fe41968a7b14fa290c1fb88b497f3223c89744e5a6ba16fa07bc23f05ae019c3c0832b068a0d1c07b8aab15622574a5f83f70f66351c4c695a11cb61b145fc8d030b961c24af940f780ce1e041a3823f05ae305427285cf01ee1c7430581db1c3236f47124e19868e0d144918ebb11ce249c75188ec8e3b172cb5f44e5982a019c3c08347068a0b5c70c85f50f020d1c1a28fcf065608fc32c8e250e122fdc0b185eb088a170407e8e2915aa29b43dd84e50e3938a6a568dfd07ee38ea712d5890f52386e27f92ac9c333f3c2dd8e05888a179260ac0670f020d1c11f86c517f2173c2e580f7182a5afc30581db1a0636f65fb83e12679340e33f87a908da4ab260ac0510d8a0d1c1a2832b1d7600fc493808911de0fdc9b490bd0f2630525fcc6c50f020d1c1a28f9d0f2e3f3c1ca80f717f2182c0ed811b0b8210fc33f8bf70f424cf25fcc5bb0b7e111445dc0a10bd90b5e16b833f1f5a3ea460142d780ce0b5c5fc8aab15522ac439a8e051176340a6aac30305193216299848097f3) (ReplayFast.packedGroup 6 0x2b5453696b914ad07b605b81ed03a2013c03380f70312182c30385f529de514c4c5898d131e2644496888f11b2396c49087ef07ca1cd458586f1080245d47e88e730906097cac885cb0b8213bc08d8fe519be005c3c089e31b8e1e44776425fa15218c42b8919f08ba2da416284c90c56097c45b41ed816e03dc0f6947d0652566a0f6c0b703a2013c03380f70312182c30385f529de262c4c6898f1322223c72d89210fde07b41f2838d0b961b0c930871d0802488c2778483045113be27784ed0a5e15ca38ec735150a3d6c1728c50871b03dc05b81d1031217d4a7789910fde0e341f2d51d14ce4784528438d83a203dc05b81890bea53bc4c5888f131a396cac8898f12421cd42b8862b211e075452041ed871a0e5c0f68df30e6a313a0e8c0b701ee019c2e781d107ca2a4ca3e8ad514da521cacd83932e0a54bc1908241078e3eb43ce8acf111a22443188c3510ce24ec6fd869704ce5734241820729aa4fb21f2c1d100ce173c05b80f7031217d41f2945307261e741a594ef13221fbc4c489431316377c447892d13621cd43788b0b080245d46368fd10c6200e438e92230e162d649d18b6727320a5486c901c8e3b3eb438e4b0bad5a2aa4ad08fd0936354745338a8d064240ec21480fd038a170426c814a8e3b1cd4378917518da18c45db46f194b62e0454543e581ee06242fa94ef1316377c0e880b70d865c141f281752a425b74a388a5a87cb191c7fe878103ee576411841d180ce173c05b80f703a251f4acd83930f3a1b3c194c64712d5074605b80f7031217d403381d10d9e16dca77898b111e5644496838d2c1e11740ba96dd28f62e7a0e8c0f7016e06242fa94ef1316223cac8898d1cb6014c7e580670b9e104430581d107261e7433b957b06521d64a5685710ed61dcc38483130f52582c1f283e30a6a0764a5e814d11fa052a0e8c0f7016e06242fa94ef1316223cac8898f1242377c02980670c0e1bc42e781d10e363cc43c887a28de305d49a9438d95565ab4b3a41d18ae218ac0e2814d0296533c08a95bb01f21e0403781930692458c67f40b781ee06242fa8067071a172c60d86f1174653bc4c58991111e377c3f780b703a2436a05bc0f700ce0e342e58c1b0de22e8c36481890bea02da0e8cdb303a207b463684830b8203f489740b7a9de26443f7898f1242262443e898b0e3a074405b81ec83a35ab45248a7323122a1205bc1d1016d256e427821c83a3074480b883528ba223c6d981d522ee18ac2b4895b0802462c21489e1261a4b824adc1d50c5615a48bb81d1202e20d4a2e8ddf111e220c6d989e514de2a3ca518def218218e41fb930d01fe34ec12240b7906a51744478db3148a290c4ec8a5308020f247818fef28c642cc860903922b602dc123900a8e3b3ff41039163078e36cc4c5899111061fbc1a98a6f1e32290a378c6c907f30e548d5438d81ee06242fa83f90e3a1bc41c68c23295a262c4c4898f17f23052378c0f7031217d41fc86f10e3a01447e5825d16163eb477683910f1e31bc103895b15aa2ac452b8aa3159e18c40ea857116d256bc315495b9362256c55596ad1492569439a87b903aa3e324adc34b1792256ca768c931539256e68f8929175e3ee44ad4d1f8c622d9c3328709089a5b525e4cbc914a126c6564966f1a3e293a38ec05113621c745b0c6c5072236aa378c3f900ce03dc0c4860b0bea1bc46928b610906170408d8cdf1b1534967ce83910e3b2e8ca9389910fde1c745248a73150a075468b471daa4e26443f7898f1242263472d898b295a07b46928bcd0e3a2f065e08a829a4b220c6d98a451486267c50689d914a6291c1f58de7079234e48499183048e430429d46f181ee26c41fc81891f960974033860b0bea2c2c5dd86f11526498c56a8ab1139e282451e8a5715462b3c0ea833508ba15c4318862b123a2494496888f11b21fbc33083871b4e109421487150206122c1e692e08de31bc452495a5150a07547c68fb88de31bc4a768a9d19262942378c34b17921cd468f895b07e239cc24185c10142337c2f587810de2315268fca9b29e2324e0ea85711f192f2639a8a45212e27645278a4707d62f22585cba316162aac39a96d89617436c0f6895b17820fc458549b18d8a3cc21fcc0f703123f2c12e85f500ce173c1ca91ab25763e741fc838d23fa52b44c58c151bbe26c424185c101fa347c5548aad150a1c2c6494d1fa3fa262c447903b12b525364a1870b16b22d9c14a90d911310fe6091825d0b421b541fc8fad129a2b545588aa3159e18c468f891d125a23646fd8da7090617044c98115124d347e2b8862b038a315457a87a101d6347a62ac2792da92f2622e85711f0e3bec318898b048e1c5c80e892d21b219924a6c94d15562b24a768a9d131626344c7845d0ae2236472d89210c5613248398bc9116d25364a696ad1552569454287351df61c247398279090617044c9811512b9253636a873512b63ee41f8898b131a263c4968e5b124225343188e73176f120c2e08115007a37ec4c9494da36226fc54d857120e642cc77d82c5129a1c624adc73515062a2c22e85710c6237f43019375131e236438a87171242350426443f998aa2a4c9318ad51562273c5048a3d15462a0456783f90e6e256c44788d926421a446d3495b879222bc48e8f6f084641cc85992e087f3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae2603d121180d371e0b18f4903b20512603c0fb03122edc317864f0c9a191404f8041007e2574044808b2cce1acc395972d1e8624525dbd03904be2d5475c801484bf1d5425586ac81f7062412f8c070c9e194432680fb02d2070494942778c8a129c2e588710b821e7409a804e847f291c7828a5281f7062407d86bd180e1914787816b0c9a19443bf825f216a3ebc38e81890d7a301c3228f0f0d3a1afc326862f04be17d41ee92ad1b8e4ddc1f48b4d0a861e3c2e080fd022a2edc2a1823f04ee39bc8944277847e1ee413b898b28de3f9a6e3c1890d7a301c3228f0f18fa0a440b5877f24be1a7435f864d0c5e097c2fa937709e65ce43d1878f0b8204546e38ab1176f2edc5404dc7847e371c8948f111cdf09dc1968f249b8f09dc1fb87b32bda1ba211fd0d7047d0dae5a6937681f7062460386450c9a1944327877f0c5e097c2fa8dc709061a9c2ac804123ba18740b584a70b7216cc38e80c70f3a0f1c064836b032603ec9bb839509e639bc1488c7d07d24a7c5408ad914da2b3c951c70b254d4a7e611898b253e4a8c894529f9846262c46c92691312250c36f92a323cd39be94f912921ae4a8c4ac898b18462b645518e6f14d94a8e441907ea53f566494f8ad915465cb4567529f9846262c4c488d912861ba49344dc78312301c32686510c9e1dfc12f8dc70122022c0b590b5882e0f126e3cdc7010242d43594dc79b8e47743598089060a31f26e3d5850612371a949c08d010e0d1c1e2520f84aa55ca4cdd0fb133538962ac855d0d59301e0c49571031255bc9078e25011a05a40438c070ebe4a7c9499310a53f483c71281892ade021c7649293888a45e2934cecb155938960c487812ade097c21a8e25080e18743c78d0e9c4b062412f956f086a556ca48861d275a5274ac78e25078249a49564e25831255bc2f18e2508964a1e299959ca4d313fc2f552598b6612b4a52525187ee4e8a21ac61d275a38f21e2c43507890bfe18182ff0d5d493e56791f11545491618283090d5d483e12f8189012255cc2ac855d0d5a1afc440520d956a4ed4527520b957a2a049da8a56a37f117454b8cfd148d4606ac18aa4a2db05a42f350d7a1ae2b3a8b0c48f161d425e2849096a2430d14863cb4703114306319872f2135425e3a68b5a9f6b410c5364b559c7a02045aa86ae84bf3ed484b825ea16b0c3c3af50af8e5e1c2c319909b8dbe57b43d950978f020edc2f35039807e010435850158bca179c0b48e3d088a0102765cecb1595402e252910295d712ac5754fb5965a062432786510c9a19147da8f0f0d7e3d0a751c015002626c212fc18904be2cb42f38ea31f6f193c32889b09d471e041a293ad2925097e0c4825f1d46193c32895d29d47097c0c48fb71d464026048808f2b8217927f3ca7314e244a4b964fd1865a29e24cdcab115462a045368a5713362b3a7dbcb2d0e9a39d4785808a9d931ac4356830d0ebd393e35f82510d61097e12f8ec91c9e3ed60c4864d0ca2193c59685e5292a3c3c020852922053de62508fd49e231cbc5564e4f83122d2c78886bd1c9d3d96357825303f6559c8ee4f1196963b2412f8053165a06243c08c290bce393c195833f0f1e058c9fd879101f2052478889cd1e4a1cbc5584f258e5e58b2788d599139a58b4b24857719563c44905898a9d93062435f8ec91e4a193c328864d1e872cb42f29495008200ec29484ea9e4b062435f8b4b1c9d39262fc8e489e232ad456794251c8e293a727c7810bca179c72794ca96971e049a38b4b0e461ea2764c25f03123b245968f0f8ca2193c317809f124e257447589151e0b1cbcb964ec99d920622775c63326e93b2e6d38a9e9d931afc5968d030bca179c727c44502d238f63588b070d59340e35f84b116ae38f212fc1890c8a1adc68194090f020d1c4d893ad0d621ab412f8fd504a2155c285875e9c7f062435b8799171a19142ed83931e2e38fc00d90710f0211b47274ec3803639d4a4a4e3f8c8a12c471f8b5e9a07062435b86451a06179475dc5570aa61ab2753c6af0ab61ac266fccdf253e19fa74ac64527b62cb42f385e502c61424a348c509a07062468186b71d293a8ea6587809d2b1914733ce670bce058c5fb867f28125252733c71b22c6558c33f4d0383121adc6814e4f88f251d47ea4d038c8a2cb42f3816317ee1a0433f8d0328ea38feb5986b09c7b12c401f86b09c7717b40b583b71b7a1e02714c6390dc1386627f85349bc3192432580889b8f31f40444dbd8c92192c0454dab9dd61274234808a98fb0d1c63e4cdf8d0641c44bb8cde9b170fdc1968d8984821cd46a34d63a6d2096c1108f4325260a3a692c291062133fe55a8a9b159253ec53249cd939a2b2a66fc3450779334600d907099272cb415582a12b960222628cc4f0cfe14b40394b1f80e214b458f4c4f8d060b7c33f4c17811a023c7af4bf9872a3e725c8c7cd17212f26b7683768313019c05b8609031218243e68aff080e1f243f58cd116aa155c12f4bb7865a58b25c0c9c7140228d458b4b0b937e27e45168b169363010401e85c291772574473891511d623bc1c689048e3b58ec1e1452f95362a74b3e8b8114b90f96324864b12b90e361968c1686533f3c08d8f2484bf524c2f641ed868a46020e8c0d9025903de2dd85bf023e22ea05bc0f7016e07440f68a9324c6) (ReplayFast.packedGroup 6 0x131a16bc2d726224cb4a5c53118c8a11bca0493110f014cb616b860d0c1e425478794751c7a193c0709377011255f48ee479ba3ba17945968f5e84bf193c12f42d78f360b5c98fc6452812313c3c095cb26230d1c81c42d78f3639bc09485970bce16742f28b2d2b8a177c0b4813f027a570416b8f5f9d761944ae142d79e1e4774b33915f05ae557a3cdc60d0c1e3c3c3cd88ef8c1e18340948645189e1a0c7738e3d2b8a08c4a488b5d0f8709449e6479b8252165c2ce85df027e04a42ef95c50c1a183c78781290b3a039409e8f5f0f361f0c58388ee9ebf3f2c2fa87bd23ba0b94044864f250e1e0435789f3065609443848adda0824a0c3198f5f15b94a0e56b8a9f27ae29a2820cacd15364f5c5324f5f8b062e4453589a3142229a452c921925d20f5429085f3121a0f4c3f14b91864225d44ac880d15424a0c5384add9a063d7c3198add17220c7c3198975042a25643f3880d15413d7e56b8df9153d340e5668df915352b7656e8027004a2e9c4e54add95ba2e465358df914b92b761908975123a256480b86270c5236bc406853f0ade07340e989e9162d25d64968c270cc61e1c10b8a7e825304a42e893c9265904a6094860916ca2e4491e47e1aa4a1792094d32d025219343a587e115ba18343078975010651d4ac79031272a1c0256ec74b0c9a3cbca4c8e750962072c356838106164c424bac1290fc24cb4592874b0c9a183430792d701061674a6780bf15b91f86996835f964a1d2c32681ed1e9a0d1c4ba89eb29223d7a094d32d02521f8432286b70f020a7c1af846f1dce52642f3947525f20314358808d1a06253a773c60d0c1e4be21afc68306be07dc2ce87eb817e0d223f0c7eb297204a43f5931f1dce463c996860d0c1e51d471e937127de55440378793296a1d5c3f04ee78fd652e409487eb263e3b9c9969571231e1834307947526ee410298fc791001541063cb8e3d0f7a193c01f86b29dcf1fac094879300151fae2cb87eb02521e4c76a4af1a7024c8c0aa8f5a8fc34c7c3e287c70c1e103c18587e116a91fae3f58af10b2d341e0e9842495e304a43c98c288fd704a43f5859691df56343e388eb2abe24123f5c60f0c1a4cb4ab885d50f261e543cd87570f862d7471e877f11de0f141c890408f373b9c8ee43d9867e45741ec82d1078504a699681290f36191435b846f0f024fbc062903903fa3a9ca3a86b08f37341c094918f265a1e6c8bc85d500a255c4a4a8af10fd651d4a65479b8f9a1e6aa65d32d2ae2463c9bb88ef0eae102c044958d0f1e3e8aa5fcee90f9552f62228fa2a9770facb7e91e0a95312c435654998eaa5c02883c64f096104a60948d069fcf074c8d74d078f9a3b524f3c64f0f0104a699695710252191435b903d0f023acc3cc85d5068e41c487f87bd00a24f34ae1860f04a20b5a094d49902524cb4028860d0c1e1fac9968fe711df183c30685f52cce4c8c81693ab2cad1fae35f92c70f321ef416b825110221f86359864f25b904a6a4c8d07265a55c43f58eb313ce193c04f91070b3a245400e88ef11d60c840648571008a041c38587750fc204a23f5c7cd0fd55276327808a8fd74cb4737931f0fd61f243e29461165a599c00a902d2aba457a683d32d0d7e341aa4cc5d50b2d515ea29935ea36f515c3b5876d20be533472691b6a4cf499c27754918c1a183c00a532d8f9a4cb2a43cebf14cd51be2ea8bf892eb18343a885092c8617b43298974a8b3004400a803aa8a707640c78598a89f08446ba543b87d63d6a9fdd65d0bcd404e81690131eb5355600c801b06923ea2583c2d7160e35525e5d43d081e02045e553f18baa32ca413c827121d4fb62e88c1aa74b18c457b532da65a4e862038ed4a72b463c0708706a65b4cb43068c28a577175495d534b87225872996d32d0eba1f14307934b00224cda18bc3170ef649da9b7ca4f1516055455a535b94a22adc0aa8a8ca6a7038413c532da65a1f1c2058ed4a65b4cb49a5c5d5268b002c2cb532d86120c3c9969336a67b4c741e0533786f61e9c005931d0b394cb663e8ed49b2b17446ca53299872167298fc60d18bd35a6926876a862f12341208107062e35a298ace251d7617b2982c74f266d4be62588e3c88f32d7c838823100e211e2943cebb088a38f292fc189250e09e277acef513c542d63a78706980f010401f808920721acc326875e947f03ec51f87cd0fd528fe07d8189180e18243068a3f0d7a4b5c85a925ea5af006c00984b10eae098a92fc0fb180e062451f86bd0d7e1adc3068fe724bd4a7e52e821714e1497e00a8063112e599cb2b902d008215c40e5892322431c2c8f8924d1d7d28fe07d8c070c1a06247878a3f216b00447f3c40b1ecb1f349674f4987262752787c651068a004ca3087571ec928fe07d8c070c1a062451f8645207238f4759801516ba10fc3578d5384a241c251fc0fb180e18340c48a3f0f9a354c20592ce9aa7005444b91dd2cce595c81c872b0c5e5cb404f4a3f81f6301c30686090bea06247829381002a225c8ee9039008200ec3de88710bae28fc6a989049e0b1d5c04484a11f45301e0c48f0f180e55c40c486bd0d6e03ec782869b15fd3c16787818901f639bc78280150106225cb3396570e561d2c7a1c9231e4b18ccb964f0581f63c140c44f0f831203ec73780111e0b1d5457f4e6f8816)) (q (ReplayFast.packedGroup 6 0x1e244b9897b188221f444c892106aa2e541d38299162627f455b91cb1aea40d26a6d5c50b3a533c07680e52d762fdc324864b0f523bdcb0d490b84063f2c30481eb02524fac3e094091216113484a846f26ee2456491801d122a2004476490b8b3a165c2ef80ed01ca2fdc2b389f31c3602242f183c48407080c30781eb12162b749f74d038f461e9c1bd8ca19e02481a56ecfa114074a24b558fc29217080c30481eb02520eeeae2835f0f0a5a344bc893b222e50fa177c7a7078e0d7c3c2897312f2310449d907f287d080e09481eb07760bbc3bf8a030406110c32b82ab077a0f1c0ff93710a261134304860d0bea160c79192370f7a0d7cae88785062625cc4bc897112fa30d46618be50fde5014a099669065a32845ed842b16e603248a4817b0b32177c09180df104a208c3f1890b043217cc681420383d60bbc50182e502520eec30485f50b3a165c06485df027e04f4101835e9407183c30694910026195a1afcad7159a1c2c3cd4203ab8a1dfc365878512e625e4620893b287e0cb41aa8357078e081c3d483bd0e12080c6378adc85df04a40f583bb06be1ef417788efa46e1e9a177c12903d60bbc1ddc60f0c1a1824a11840b28c23b7404a938100225504b2b435f85de4fbc0b1909526ee113409481eb0c121e0470d92ab0776524423587090e520b6c188823706be1e6e5508abb15ae09a4569435fa83e1e144b98979186a24ec3308ac916262b2a177c1eb0c12183425a81290f0216742cb8d650bbe386c07694910896178c27f8b4900e507ae0f582ef06be18243cd8f2f0c9a2bcc2f39673037219dc5aa479b85de07ac3048d4d06bf1d2c32686091cde590c59a937a85df0d7c0f586090f360bbc477494192821daa477c6450f0217942f394d7279203147a293ad2a310bbe32287810c1250241a389b108de0bbc98f479b86be07ac3cd8f1b0c8a1e0430485e50bce4b9cb3981b9018a4dec33b8f5e8f370bbc3cd435f86be07ac30485e50bce463c7a2933b036e3edc5f085bf095a01042e48781068243fa1afc1eb06be18243cd8755165a3edc2f3901502d23c3a3cdc6091cde2cd43cd435f83d618242f285e7231e0bbc1af86a12a323d521afc6091db10bbe30485e70bca39bc99641eb86be0bbc0f588ef1e5e39d43a5864d15e659cc25886770d5923be1778b250e9619340f5860d0c1e23bc50184b1281619dc05f859c86bf0bbc0f5835f1a9b52e4b398f2e86bf183430782ef0c9a1d2c7ac81eb02520d7c9b98e3c86bf12c421f835f0b2d0bbe73c86451a9a0bbc0f581290bca4ca475d8ed09cf304a417781eb0bca463cae28e78a81b193c32880869cf317948c785e70b3a3d14b9d80bd011e01c4287801b0c9e39e28dbd1b70f0e2b5c56692dd94d64f0c53f51b792e625e461a8e5b236d35366a686770c8a1e0417781eb025217942f380c52ce63d143e593c925ba021a9e4c01b03ee5adc2968684a653179cae28f4502ba5aea973c5e5012202347688f449db359cc3e54d4d82520bbc2f2918f2b8a179c0f5859d1eaa59cc05e973b011e1f2c038869b1db2143a177cd4d11de0bba883c75704a21abc88386b291df183430792d70c8a23bc2378ee685df3534306860f25ae0bbc32792e70c1e1834b2b91dd0022248c2b89328a5cf04a40f594ab0bbe1834177864f0962353430792d70eae022435980e5046e09442ce844d25ce1ea41e3947327922a8456b8acd14d615c43858ebf1cee43f29e4d4730f1a25c45808ef0a6a752cc3ba42ef9a9a183c30681eb1dce38f4943843f05dd3536094860d0c1e4b5c0f58d4d1dba5244b2b8011124615c49948f5926a657142ce8905299e0cb490c850f078e14b43d4532982523b74306860f0e561ef47c193eb2ccd3e0e385925c9a9b183430792d703d604a4994864f0c8a4d4c7c18d4d01114ca6306860f25ae07ac09494ab0f020d7ca6e86d325ba30bc05f80c526514b7600c846f2b8a0d221afd2dd087e111417741eb86be07aa7acc60d0c1e020a67ac0e907b11a963278aeb00290b5e327844b0bd61a941dd831083d70b5c0f58cf50c8a50243c083471cde17942f395c302d200547ac4cf583d652e467a532d965a05a4ae08f5899eb33d40f582d70bca179c5968f599c361e04328869b2c361f2c296940c9c370d146174cf583d639bc3278aeb22da00520f5c60d0c1e4b5c0f586450f020d1c67a9491185d33d60f586450f020d1c094860f0c1a4b5c7e5808908de16742cb85df01da159e5fb87a91c3627ca0f5c60d05ae04a436981eb28f209e49a992e729ba52420f5c1290c1e183496b85f50ace3b74a4896670022595c49188bd115200c42b887e71bf218cc385878512e625e44b8897b2b8a30d472d8b011242457c71887750ed64614315832d04323d6439881ea8acf04a4307860d25ae159c044816b265233d42cb45678252102cae282d70da609443ab82e504ba3f2c2fa842d0c9e537424184450bd6165c2ce878113e6177c064832b07761c24091831106260c8c39485131a82159c7b38a9a8acf1e144bd8921202e25cc620950112f2330c72d8943186a160c988921916320f542b3880d153d159e1cf86331f761c4c401880700be1fdc461887511d2011c230829b098e159c95886e6a62320345384d4195422b5c5668a7f0ae220344ac895f125a236449087131a82) (ReplayFast.packedGroup 6 0x32043d483c7255a0f8423892d50b3a49bc064878912e625ec6208c3120fe177e53a8d7914850a86360828683d7102c304813d097204a42c187091e0207ac1a59641067e3c8c1ee8bff03ae0a84155816b00e602243c08513085a18bc327915901921e344bd8c3122a6571c6c685df040e097470445df8f1a25ec61882250f1a25e449d8e5b12e630d47dd8d8d08c2231c42b844f8e5a2c4c3b682c11cd908966808d79156d07ae307860d027a07ac101850f255a4ddc4858088840711c4296942f0bd507ae00c846725a904f6094813d13be07ac227824d0406177c76c8e750bca179c281815d02ce01cc38f822512a13b660f58129027a2b4c56686310bbe023c550857113be2a4422782030bca2f74a5c8abb2b8a123453f832f1db21cac3768af71ca224dc49e8c41171616743d484c101920f1cb7b4ed9840604f42278e750252179c0b389510caa1794281815d00e60a9c87545df83d6277c227824d0bbe080a75ac1b90f9504f609e89df0406113c0f5824d1f5a53a42ef4e9d82ce17b267fc8531cd92f7673a85e7096606dc5d04b7b8ae20b148cf863127ea42a434982e91a0a122c405413d93be07ac227824d0406179c2f285df0a060574a74816700e62bd432a87a9044a0f1c16c82dd231e1e042ce8597065607f4079813d24320a2498449df8406113c4c9d34712a71c8cab649058a4213022efcf45297211dcaa48ffc889f04a430481eb0c1a12d42fa8203089e272c51c8aa11dba2b4c55d8f4d0ea612342b88749098211342ef4749891a23545b58be51fea33b48e685b10e6e58a22efc59d0b2e264ca6785df0a060394076808915ea5392227c203089e4fac3d187a715ea06340c996190bd5113e7e581290c1207ac307860d0bea080c36a85830f5a1ef448a844f2b8a1134482918f0e92533caa885df0f0a25cc4b88c351602254c54d8d8f1a3e1c2410386ff0efe3584ac849538f0a25e4661966912f624844b98c3512a626dc4f89381156a37a417285710c62363c68f8e31098218ac164848b17b9254e3c28979198659a45bd8cfe8e9327f45188a9d156e02541728748920b19dc93047498ae237e43c2897912f6396c6618921098246143158489039a1f9448789530be61d248de444f84062454307860d0c1217d40f58129089e140c48285df0b2e16644ef864722c619dc5cac1930cad2416101812903d617d4304860d0c1e1ef448a844f0a06142c0918b95120a11348c7864722c61c6c33b8681078e081c74e8bdb14e124162ce80e501da2bd40398fb312092e562c18a7b151a2e542269116889f55442ef8583299e16742268123172a3ad44f48a1d152e29c454196570f0a0f2419782e512e225ec2278b7317ca24848e5914901be207c4058737092a3fd275ac583299e16742268123172a3a763c28979198659a44be87ef12e22c044b98c411b66540467f8a8714ea518c2b88f6f07d60f24a834cff8f0a25c45f289791276330c2468efd239a33b42608ff5016a043c3bb853f27052e564fe8a31153a2adc53d8a8d012a15c41e48789065e0b946fc844f16e625e44b8818319862f9426091490912428248ac7bd0f82183c7a6949703da5244617878128063a74390870326c617aa37ec48d020e34cc9168f750eee1dec2bf87370d2e2ca432dc3f516750eb6a459173130d080e1d6820303d604a42f385e5023e33fc5508ad315ae1cb42b886391472281455d879b091a3e7c387870d0dfa24f46ef8b8b12422564260919f211e113418c88b72b8a16743158cd522d217ec091865a8acf2ae454f8e5115950eee53d8dd11519089632582250d010eb60f582030bca047c2f38cff0252159c10185e503d60eb412683bb172a535c768808f1d69195e5fb80730f520b7434043bba31e0eea1d6c2030252159c2f385e503d62cb40b181692b82386c5a88f5f075a1e043d4862f01c21c245fb95c50b3a165c365865722d21e140ff813f027a25e49b48e5b127646dc48a872d1db13d7eae083bd255a13ec04a93812cae004caa04b5187662d443d44cffa9ce5a5a2bac40b0f95159e048857504061794768808d0bce07ac094859d0b2e3d140c580bd0816324c79180f30b9204fc09e8cff0ace2fdc6f080890d0a19fc11086d099ff102c0468091283e1b2c3c2897912761f2c3958b07236e33fc38589149db32a745688ac90e161f9c2b88f67290e081c7b14e798f0a25e4661966912f6248472d8973186a507c4e189fd153a2b4456485710e1637e48c28f830eea18ac71887311a9b07349704b95ab8a16742cb94cf0bbe03b40728c510c92192c482c8e3222e24125a9d3bb0f092bee3068163032617ac38e94910a1d24565688ab9153e53ec534490b868a004c1559461077920067fa8af88407242c10181290c1207aca5585df1a9a113448a8aa115762b5c4008ad2922b04a43048203121652ac2ef8d4d27de11dc237844d03d62becabd960b122a05845fb4afb82521824101890b2956177c6a6846f089a4fac3de87c10c1e18340f58afb122a004c5a281fd04020c44189968d0f120fac4bc897d12761fbcb4c4afb82521824101890b2956177c6a693ef029e11dc226812327d61ef43e0860f0c1a17d40f58583014e03140b080110f022fdc039862f0f520f1c16982d906225a3457d8ad115722a7c8318b5295f72bec11b943f065e))) (q (q (ReplayFast.packedGroup 6 0xa940f581d7044a04f4238844d02522b5c566870b067e3d7c2f2964129c63b4452a89f71d12032455d8d79276e20ca112c1d7054a07ac094813d15be295456b8acd0e160cfc2f383dd1902471c2ce85e519522bec0b4852d1576032427995c12d6e45346bc89510aa620cc1c089431f8a2b4a0ebc2a5027a2bc423883db08ce113419f834b03d612e409485830bce32042f29641292a538c0eb870905be143c2ab855313ee38247448381019209743c6897312f630d461882251b1e571a5bac40b2c692bee649930095e304a40f582a515f604f456f833f1ebe0d2c1cf84b90b06179c1ee8c81238e16742f2816903ae1c24b9c82d505be0324279878d05720ef4704897312f225ec205825d128630c4ae082252b8e454c5788d8d03be086c427886d035b1cb40d6829b0dc92bee19f87810ca2193c578cc810bca32a4296961a854b07ac09e82a508ea2bc2371c20717a50a960f582a50dc52bc62f38b2d02c64b52371c129159a29fc56b870b0c6628e44e5813d0bce50bc2f28b2d13be058c2268467292a3b44a6b8b51255a386c29b8e890aa60ef455d838107d22b4c19686610e5a24a47668b0109264ffa152c1eb0bca04f459685e702c64b54a6b94951da2154c1c083451ebe3a2429b94e3054a11344ef92ad077a1ea43c383e90e1225cc4bc8971186a24ec580866128262b2c4df8a2d13f20bf67e88ac91c861cb413641eb85fa1b8c0f5813d08ea1674094913d0ba629540648fbc8dc707ac578812905fa3b742058ad7027a07ac23a913d0b3a336c2e980c922d20a4452a85eb09e61b8c1a3936b0e3a2b4c1e3872d0252182455d85f503aa27444198835128622bc48e8b850dc91b8e09e913d0ba611d42ce91690bd613cc0948a551dba102c66d830505560a44064860915762b5c96a89df12a24c7457d844516ea2b4c31c872d0f521c240ea86e327be274217ec1eb15e20bf2622d381188a4c8a578c609027a44f42e98475195257842ce80c90c1e183470a8bf71bc2320457842fd83d604f423a859d227a174c8b485eb0c1a0bf46a9850f00325a7a6a9c7251a01146635c8cd71d2e07cc6a942fd83d64fac3e0813d08ea167489e85d322d2183c306940905fa52440088e1b07890bf609e81eb08ea1674064913d0ba6182417e878912f630c48a942fd827a07ac9f587c108ea336c17e8305052218242ce913d0ba645a42f5860f0f7a50246a984f3019204a46b7834701ce1e045fb862f07361e244b9897912f6367c4a1893b1862146477086e89b3f1b1c143820708ea25cc62089431b3e360c3744d6f83d6182409e913d0ba611d42ce91690bd613cc30793eb0f7a50246a987c119b60a4417e8305019204a496a89df263a2bec3d4832b0e120e6c3c6897312f225ec4a1893b186235bc28c86e51dc335e4b5245198a3229426b7c97b186225cc62086c7050e0a34103804306ae29d46b78a4299b731f466d4d538d72191474b8d53258107ae7d99095027a11c42338ee1025207ac30793ef1eea5534749d60b1e021ca474989f69f673b8409e8adf03d604a452a8609157632a42ce80c91f663edc0948fbd952218240aa8aba9f6f04a456b8ad30e5a1674064813d15be2954566870b02523b74205860915763c8c14881d513a220cc4a18e289f6703248d68781067e05545484ee1825207ac770813d08ce11c484a8f7502522a44aa693ef029e29fc09e87ab075b29541e483eb07593dd6307860d26ee2544956890a9dc304a40f58acd14fe2b5c38586331dc204a456b8a91065e17d409e94ab0b3a174c06494cf14aa13cc1e481d506aa22144438c41128e248445686df0c561d9c2154ee183d604a476e840b14fe182455d813d0b2e1674a1785d3019217ac5a48a552e7207543d483c7065a3b844e841eb827a07ac3de82029ec715049584cdb8b2e16742e991692679080e1bd87a30f4e080c170872899b31c7c66c42d38e3e280a0f5c60f0c1a18242fa813d0972160c0f582d32922004400993811eb6599c49188a900621c2c319878512e625c44bd8c3512862f944908661089a46cc28d8461117e23242ce94cf09e61b9c36f8fc505321cc46ba84990b551b36319944f2c710b4e09e82d30d9a0d0c65480e908e24fbc0b0807313ef582c91a91648d9b07ac307813d29561b3423393ef09ba132c0448cdb15b91b36094813d05a6590430781eb03b652ac304859d299e590429484f301920d2c25c85830f1a25c44bd8b011862571c8a996a313ee1c2c7b1825d0d9a11147e44f638f1a25ec618822512e6250c7e249f79db21c7c6be89f68a37148428d86269db31b041288f050ca21aba501c4a108950b4e0f5813d140649bc76c844d08e255349f78599018a058426e84df00e618240948789073650144b9897128e630d458094131dfa0b4c3308f5f8c5e1e02169c7090f521e8c1e382d905ba0b4c3e090ad06220a3c11b91f914813bf6ac0920c9db30064306859d299e143c736c52d1a033bdc3d44a0383d6183c6808a0327dd35ee94496aa9a0304f42ce92d503265aaa366c6cd009e13aa4efc06f08e24b520f5c60f0c1a182409e81eb2922004400993812cce248c385878512e625ec61a8c311f7a11344ef96410b3a35ec99149df889a183c3068011292204f470d859d25aa01bc57d48578f021c7e3278651011107ae0f58609027a) (ReplayFast.packedGroup 6 0x22438f8fa30d5e4a1ca3a82370bd604846e388570656337c4f989cd0e12076e0ed8aa1159a29ac9d58a5483b71e144b98971186a2c048c0904123e24a7c3f3400d8c1e1834304800d25ae0d145a286ca801b102c7e5803f0c1218342fa81db04f24ae403885130a6a386427985e3096202249f9834705220b3c182871d078e1e04317800d0da20a1612e828515422b5c8518aae850b1e144b9897912e2250c49d8be5287e19b41a7828501fa42e4b5286e8850b031c0648284869f2a9454a8f9f15550036317864527a208d40068a3915422b5c5668aaf0ae247c4385845d126230d45c5892112ae13249a9862a801b0d1c00642ad952e47c455a40df9492569468c400d8f0a25cc61a897117ca029ca358123069e003406480c701fa037c2c590b92825037e0c180df104e17ca006c78512e62efc61a8481055a0a14538800d14f112061428a72869f1e144bd892112e6250c313906305af1b9c3b186e8855b479c142c32d16e5076e20587c70f42076c0b58f8083b7102c3e387a1007e02241428bf703b61b2c0388b4905b62dd424085e305ad0a162168709081600fc30482e50bea3c040b1866b0bd60efc1e084f3088a0cac14883050d6a1e6c3c2897312f225c44bd8bbf1882250c661893b16022f9449095012cd250fc33686e52d4a34bc1118577217242948f58ae7050a043484e87d507a61904106802903e10a166cd80c9252a0652111ca9504d22aaa0edc7090c1200fc2ec840b0c1e17d45fb80730da61b2cb9c85130a66097438f88570896048416b848306260a041418d4128721e144bc8e5b26221dd4ad28571152e3e4452341d7811a0244797864d16a906de690828882e310343e5416d84a204f6026828882530d3c50a403f83ae04f41118471007e05c4094801729d205b20b8c03f027a088c23881d70c1218343078129068603a4008875324de3f3406385e302c201cc7f682e105be382a0b6c0e9027a582c91a926f03b619ec57a4129807e04f4111847108ce075cb058fad1ea500fe0b6803f002e04f41118475089a075c09485e729d241dc9378f55018a02f459285990b8a137c0b8416d83ae183401f860f00221d4c7a686090bea005c111813d025249bc0b681b71b6611d42268789050a25cc3848c410f5209e41e38171055a137c266d14506a90eb652794cd108d0ab64be87ef12f624844cb8a428407211c5224171873605c40dbca7f15222aec52a83eb2e5105c614287090f520f1c8e08c6f26120ab4aaa416d827a193459280bf0b32132c26e86ac807f075c01f8f97025204f41118475007e080c2388467089a075c2f3816d02d2057404381b7049a01cc57a86550f5236cc1e382d905ba1e040fe817122d20e6c2cc82870b8a4c24aaa950f055b1e144b9897118822c04763825929f2085c6af8a4082e309342f385d30f5605c42df80c924ce2dcc026951082db00fc2f38223040604f42388475089a075c094816d02c62df40c693fb0f521c242e2828514fe2a445668ad307d627aa142c78512e625c461a8b0104b2363c55b8a5114f62a34083946284b33bf453c416d80e6254c0b64203827a11c4233847503ae3cbc326874b15e63a645aa9205281500fe0948609027a075c111846704b211d4307860d089a080c1d68915073613342cc84df007e1ef43a98b070f4e02541e39012807f113423a84cd0b32137c1cd847108ce0ab40398af50f52534c1e382d905ba23b401f8089050a404a266c0c9263a4dbc9ad87a90e121332156c46708ea11342ca84df07360ab453f8a91159a2b4c4a894d307d61c244f5d3b9280d0ab66d9878512e22c041569381264650ec59442ad8f0a25c45808973188230d46d981db01120ab432a94d30e0e1c242f18195078e27ac1038cc72612555477e8b532a7d27ae334835314f12456094860904460eb40eb8203027a11d42338259089a09e426e87090b3203249b7935b099b2d4c48a43ad827a075c23382590c1e183430485d316fa2bd43d182790f7a499ca69803a84b3183c306864d0e96502c7ac89eb099a3362111c3ad03ae04f45798e750bca179c281852915e25904af08ca9238e167403980c9170a31147a29673010e3cbc32a834104460a9c12684b704b20814275827324da582a622c12902d231148a64b85811a3d340b64af1875a2e1256fc6c71ce10eb630481d7027a04a42cb859d0ba6080ca678503075a578457a960a875b03241d6891595222aec0aa8a548bbf02fc61743ad8f0a25ec61896a3222e177a101c915080d07ae9f5820283af04f40f581d7075a2b7c23a8c4e95bf04a457881d7075a2a44094813d15be29548e3859d157603240aa4af1827a2bc423a81eb03ae0eb4627c4712a9a179c2f294b11d252bc61d681d703d6179c7a28af10bca13cc2ce80c9027a471cb398ca91e8a2b7ca0687cb1c2a1e0439583650f521c243c4897312f6250c61895c722a618cc36f43ad8252075c6498a9114fe313caa681eb027a179c3d5814f0759324e09e8c4f08ea075caa6844d03d604a42f385990bca4b9c3d585c509be1374768973b011e01b40b6801719261e144b8839b280a096c58094731dfa4da497492229927313c0f585e51da2075ca4c4c4f83d62e125e9c6b90c8a313a5c2c2a502792bc6b488eb4854b56e487f41d7827a0a940eb84752bc208965fb8c8083af)) (q (ReplayFast.packedGroup 6 0x3401f86090bea1d5c0b6814915ae29fc5488aaf065e0f240c88acd1d2e08dc1288a6b07d65c920c8cabb0aee1d5c31991f71b8a29ac2418212829305b43ab800d007e1824307860d0bea064435c8e970c8a08dc12882531c7a36cc1cc87871e0a25c45808be50a321e0426784cb017e030c1c2814907d6520a104c6332c7106462fa878512f6248480b89730eae06441048a7d14f238843198d7e84131e144be87ef12e22f944b98c41177e0b9410489c714022ae45658a8f2d5215dc43991a707920cbc10882191ff6341458a8f6f16e62b9c069916084131e144b88be512e630d417282090d82094435786b30c5e120c8d38a87065e58e41e494130b122dca104c97d0fde25e472d8973188208244df89f9156a2a2c5328c8d1ede41bca6491af04b31cc475b420992e630d44b886330fce39346d892092c7106463c2897d0fde25ec4908973186a0b944d989ed155a29cc5548a8505061c4c7b786291fce189a0b6c757001a00fc30485f50412064456b8a7f15762b345578259159a1c2c01f8aaf14fe28e450289cb08161d5c25c8a6b0d823b640b5834718fa4ddc38e8291059e259427983c702da295451981d5115e24744a2862b08561d9c37242599c9a085c190892912662f94435888904ce08dc2bb85ab09061ad43bf871f02d61c741e38e0e8413183c30686b91e1e3c141a3936a832300fc2fa86090f0a25ec490901712e22f944bc886712e631045df8c350eae003414082830bde06445008ab914fa2b2c2bb85ab0906082453482138d824bca104c21706422db4133858b046e51045d34191807e17d430482830be21e144b88be512e630d420587570c1e18340c88f0f1e0a029c63e83050d66120c10491a7282508262c285ab0509064601f85f50c120a0c2f885ef08161d5c25c86c10412113412c81911ebd08263c2897117ca25e44338973177e30d4a098b23199215dc85c85ab13f229e453294cd0b2203f42418bfb04260324069820902d60d1c063420984c61c7ca0a86b5085a08dc587820904cd0966360803f0bea1824141878512f2396c4b98c4108161d5c226858b0322096442b816b0e3a0f1c83f91e71d7e296212cc78512e6250c205825910ad0a0e3c2897117ca25cc61a8757097226cc4f68aa5155a29cc554863325d2393471887e7042246cc52f84611db2380c45f4281807e17d4304878512f624844b88be512e6250c2058757001a183c30682811e1e3c1463e93770522491418284f30c5e1acc24182830c4e0b5c8d38ab8850b27c453a8ab5143e1f9a141c97b124225cc4a18aad05ae189a140c00d0eae102c304803f270a11340c885f50f0a25ec49089730d82189c42b828102d61c741e395608503250c20588571ebe096663e9377052213cc16b422388ae288a0c8c77f068e0d1404484a105a61ad42f184ff060a4ab41e0400d807e18242fa85d9001a064408c968d0f0a25e44b8897b198624ec5f28921287e19b41e4832f069e088c5b992171bf215c4064858b0b0e18ac2648ae3038a010c55b8a51271242e2111ca9d0c7250720d6caa115ae2b345578de92b5e47c20c8c60d0c12183c3ab800d032206b43e0830b03b61aec32287a727a21e043fc84b1088a17aa0edc7a719421e8a0c8c7570c1a182430792d7220e064432286ad28ea41c20c8c6090c1a441c3078757001a00fc2fa822300a617643c0864f09621acc11b8db3073206449af89cd04b2076c44a870b12fa4cfa0c8c1d903225aaa12ccdb3139a096438581da84471834304860f25ae1dfc7738019069106b630686090c1e4b5c00681ad0cee1914b5d878100de0d2400c80c51b0906b630686090c1e4b5c3ab800d007e1b4c12881ad044609443c0871f0c9e1ea477b850f0bd605841f383232b25088e36982510eae17d43848f012502088c18882d5056d088e36985d906260a04141935f044629fc5488abb155e2ea452a42239b661e144b9897912e225ec61a8bbf1cb62c045f2892104b2520c5e693111f760f24ba08b730b1646fa0d6c77f0d6a12c422280190bd635eca98400d85ca18242fa803f001a1cac3de8757073e1e9c95083c7255a0d7ca0f8785182a144c4b9897912f630d46208943198624ec4909669287e159c34a92ff0d260d3c0148c730e2642cc682886d11c20a6c38581958dca3d8c7dd400d881600fc304860d0bea00342408195003205ac1a38c7d26ee143c61c871d052213cc29683c70f0235943178687050a25da0cac481001a065430484810c1a102c3e38fcb007e183c2fa862f0efe37841af878512e625e44b8897b186a250c661893b17ca2484b34943f0cda567c73c834f216606b495687a1044627cc70c85e3169e0222111c44308f906b663987130e223414470886d1276580c1cf87a912161c2404486610cc633e41e8842d04222a5c2bd8b2f0359065625a85eb18721e04279840b1692182401f82e50bea0cac1a2808909fe4ab403992b90e520f040b987090d060a443cd82070f1225cc4bc897112f631044a1893b16022f944909501287e19b480b835306ae1b941e980c92d4a06541118d2f038a15dc8bb8ef923d62c5a25ac6090c1a12d401f85e302c61e041a283b101121ea42258bf719091206006840b0c1a1824240801918fa12c418286b289031834304860f25ae00348838053081600fc2ec8fcb0bea) (q (ReplayFast.packedGroup 6 0x1d5c859810b05060cd4ac08d99070a0d7e11b944085071e14141897282170b945458e570e1647c459187111506115c1098a5b14463afc10a810b235d0a0e319941081bf00fc2fa86090f0a25ec490901712e22c04307860d154a2a141418aa90c8a0c8c54a80df0f02030c7d243238c8a1ae471e82d789424f9206fc645007e2a143ab86090c1e18342fa84b90ae2176496b80df0c5607143c083eb06560d0c1c2895d052708dc35a93cd088a014ca678144850727b44d9878512f624844b88be5160225e472d8973186a1a243858b230a3646cc0cd8461117e231c14188c912e22f944b989430b5a16c46ba849905321cc42a086e4850727b44d981a7866a0fac0868385273200220cdcdf9230a20342f9831f22a10526205833f17fe05ac42b400d807e1824006814903362b5c53f811908160e7c569872d0c7200fc55785f50c122aec6468577147228144e584b905ca39f424981f1177e250c0ca865925421ef40d385ad1206241c72d893b112a2c4c11b835f041b124c24a85772496091c69788bf143648c486641a78cb22efc39685770c7239f42498495147228144e582e5065a2cfc087810d1626286c573893d127e377c4608921112a256491881a71b5a0a4c84e41f18e5a15dc31c8e7d0926125451c89cb1b010656566870b15a61cb451c89cb186a250c65c87130e22000c02f880711d221d414d8194834f12545df8c8d1a5e043450d8ae703e2083484e8b15251a189a0cdc03f0bea182400684b9029205b40cd81a705062adc4db8a2513e22ae45438a750f0a18e419783c915c625cc4b8897b16e615ec2bc8c411242161c8e5881d0c4e1b1c2b7913b2b510a0e0cd8149007e18240d385770bea1e144b9897912e225ec5df887d12762f944908bfd234e42e48f59017050629f46c18a7b04da50d424a8b3e85072c04439828315a25a1454742838bea2f9485c82830aee2a341e4832f2c722dcc21d864101a61f64420915b07d60eea0d3caa514e633ec542419b807e18240a485f50f0a25e44b8897b12762f944909017033629cc53e89a71b0629ec53a826d1fea50d424a930a833700fc2fa86090f0a25ec490901712e22f94580897302920b940d38aad138e280455c8ad1234e42e40cd87790d1e0e14697810d2a59066e3048ab9007e2ab4196819a834f00fc2fa86090f0a25ec4909017186225e449d8e5b12e6250c6208bbf184e102c00684b9029205b432c82e505ae069c55b89b713e25a9431c8b131c2242cc11b92a10f7a502424084b51aba292c191835f09ba15a431384430c550c8e241878512f224ec4b98bbf081610b4191808901823a140618c39078e569c9148bdb0d8e01346e4820718dd137624b88cb11a623043f29231039a1634315909d18b24e3225ac78512e631044a189791cb618e44bd89210bea42cc2409409046e2efc07e832306be12d42b482470c4e18ac3b982c50bde107c29d4323885a10bc19144b589720b9424b88cb11a6091c3f281090fa9120611b82d30e121c3438787a91a0a0f1c0149086834f00fc30481490bea003425c816d05ae1e144b98bbf12e22f942fa90b9234e2ff44bd8921202e25e449d8283034d0d7e199833105a62c3c386902a834f1e144b98bbf10e625c45f285f52172469c2bb91eb17fa25ec490901712fa1fbc4bc8e5b188212e419681a706be15a43988ef9091e189c221c773058a107c2f7953686bf1e144b9897117ca42e42bb897d0fde25ec4908b0112f2396c6208bbf065a069c2b487311df21dcc20e8384834f03f48d3857723d62ff41729409065a069c24c842d23660c8e044859102d60d1c57241a79196234c3f28f33034e34e484e42d7807e17d43c2897b1242405c4b88be512f224ec30489b313da2a94555872d1626384424a826d05ae0c4659f85ac85af1e144bc893b0e5a09b44bd89211cb625cc4a18c410ef60b5c1ea91cb16e50b5e39682d70eda49747e2831f0ade1ffa16bc7090e1a1c3c3d48d05078e00a46ba42d38eda1b841898d2482db0b9415b878512f6248480b89791276396c4b98c3512e2507c0b68a7314fa27844d38d8323ce29bc53d8a7914ea4f3c34a90a904da42cc18f93992c7d05b63c2897b1242405c4b88be512f224ec4b98c41177e30d4a0f816d155a271c5008ab915962b4454796a910e60f241978bbd16e505b63c2897b1242405c4b88b0112f224ec72d941f02da0b4c55a93bd15150b4e3c2897318822efc61a89710fce2c8c16989f1150e47cc197907c85a72f942bb91eb217256acb2842b785ca0a163c2897b1242405c4b88be512f224ec72d8973186a507c1428a7314fa27844d38d8323ce29ec53c8a75279e1a54854826d1fea42cc24a90b9063e4b849cc8d0502162c3a142c78512f6248480b897117ca25cc5df8c35050a2ab44e38a0115722b2c56888730aee469c85c866f092a3fec2498d051702042c91f8b0e850b1e144bd8921202e25c45f28b0112f224ec72d816d050226fc55a8ac9234e42e4141d68316250a063c2897b124225e449d8973186a1c2c59187130e224cbc22b8191156e5a947088f83216615a468288c9092d06463f382110f0a25cc61a870b265e1c443898b23073e25c45f28943177e15dc8f591a7217247cc4398a1f1a0a042c43688e121ce0a6c398819482db27b45528aa915564ba439681c68293) (ReplayFast.packedGroup 6 0x18cc3578a79299a08dc1e4896c8cf70fac6e2877d0906225465e86b28cdb17d43ab825110223db46d9862f0426120c1f593492dc519ae35e87570bea2a1c5378a8b0c661c2c3358db114b6198c190892912662f944358267046e46a4359466b950e17d47c88f6d1489196e00e865b14ea2ad454390d51bb9196e2bb8db30cb629c454d91f714b9196e2c5865b0c6629e453294cd079215c487e935111621b6c36e91f48cb736cc2bb858b0b2a29e453283eb2d0116562bb870b2d81162e5458a5b048b15c48904149807e003451f81890c1a18242fa8aad150a05241228567807e0624307860d0d6e19145aa8f64848b2aa4319870b154a1d5c1f58245152a1af47a48a491e6e114c45787cd23c2359c52f4245866a2a9455489ed144212e42b8801d14be3afc4ac895f120224848e69185125a212c33186610afe146c51141498eae29cc1e481490d6e1914357823704a20facb928a5e829329cc55486330e16052454a8a7307920fac953972b1eda297a0a4c4b919ca297c00ec6bf220d003600e8609007e052408c840b001a0914149c33f0f02162c8b542458bea2b4c01f860915762abc2bb8ad70e5a18e473e8483023207c461a8c8315422b343858d8f0cc6113414941498c120074006803f0bea09140a48ab7136e28944f88aa515725a943c2897912f6396c49d89211626384411b8481264e1f043de82d3952e2adc3c289791276396c4b98943157218e4ad3822d0d8e3dfc3d4870905a51206859857120e6467c24584808a3315ec2bc908722161f644658519092e15a431382c50bde200a28cc57120e60b1468241ef845a1e244b88be52a260e3c02681ee829300341228659003a0d2c01f82e50bea05245568785140228d4568857712e225ec5f289210b5a469c67690b3092a124c21dc78512f624844b88be518ea043c0868ae71042230406e8cc50a36118a0a4c2450c12007400682e50bea10ec2bb878512e625e44b8897b177e396c5f2892117fa16b48d391eb202e052431c810f0ace137a0a4c609003a10ec2fa878512e22f944bd8921202e25cc5df8bfd12f224ec72d8245001a0b940a485188b1705ac5ff41498f0a25c45f291a70aee16b44b98bbf17fa25e449d81490acf12e43c2897b124225c45f289791cb615dc1a59513216612642b487311d6e1dcc5338313045a1b1c1c78b32893315dc3c2897117ca16b4086810f18ea47ac8d38ae7101e208446680dd093246cc66245198aee47ac8d385ad021e052426fd0b3153a41cc24484b50e1e274a21dc01d007e17d4555872d100212542498785144226cc4bc897112762c045f28b13062228844d983618afe1dec32d93fe848b182400e803f0bea507c3c2897312f225ec61a8e5b1276248480b8245156e26dc5528ab92d4a2ad4a099689216638447c190a90e16115c2b4876d092e0c7c9d34245807e17d400e878512f6248480b897117ca25e449d8973177e507c006834b05ca098c2bb8bfd234e42e48f5836115a22b2c8598b871ff6083e249810f021a091450d8717041e3632149c20705250d8600e803f0f0a25c45f285f5001a0d2c13190b9234e25cc5df8bfd0aee25ec490901712f224eca0f836102922b221b0c01d007e18243c2897117ca17d4006834b04c642e48d3848312e62efc5fe8577035a25ec490901712f224ec61a941f0fce2c8c103844d08ae0d84a08832386462a321b0c01d05260032191cb871a890a4e205833f0c1a00fc1ee8bff1a9e35941b887a902c603d409f813b2aa613a2131c78512f224ec72d8973186a2ab45558aa90e161f9c591872d16263c246d7876d2732231c18f91b8835b1e144bd8921202e25c45f28979127625cc61a941f2b3e39e43368c73069e15dc8d390b902932e1c2498d44803b00340a4801d152206b401f8aaf0c122aec2bb860f0c1a17d432283230bb22a842b8878107d6289c52a829314d6014c1908263038a18ac8ec842885271aec8834263868604840a2836126bd06b601f801d0c1200340a48a9115ae2b343858633155e2aec3ab85f501bf037c0d68aa084471c4433186612166088a0d6c5771472281419a884d12c637149218879124224a4241851b08ae42e48598663042604345118a6a81bf2b5c566870b155e2aec2bb8a39140a272c25c91f1035a24a44988c350bde17c45f2892112ae12d42d5401d801a05243ab803f0c120b9430785f50f0a25cc4b8897b12fa30d45df8b0117ca24843f7801d155a2ae454790b30aee469c85c848301fa098c19a83eb1fbe043c1c282370d6a18bc3bf871f0c8a038c56580c71ff63a4c03880df153e084c534823324f643f206fcb69091234ec5c0401d801a05243ab803f0c12183c30685f50f0a25c44bd8b011242405c06f843b150e42cc26f86450646176496b8a970ae21e04315832b068607140ea83eb003a048452582930709137e4f8878512fa1fbc4b88b0112e630d41a58ab521aa504c38587e70e22137622b8443986a0cd41f5800f11320e1469d8a232732436221dc00d0292037c3c2897117ca17d43ab91a7090625ec49090171602183c306843b0c8a0c8c71e94dd0d6a1e0433b82370686502c22584ff2c161c247788442896b15c4244880d09033534315444395064f5c52d443b8f0a25c45f290b9234e120c2bb91eb12e62efc5fe897b12422c044bc8e5b186a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4b3387bd0d761e9c81683c72085069e0d38edc8d1f1b0427541a78c1e18343049381007e225c2fa878912e22f9485c810f12f624848598b0112f2396c4b98c352922004400980630082072c49188bd0062069c39587bd2542599c38587111f0636bc3b68569063e259a0d3d0b9021a004c8ee93e12cce1f9c8f887111646595c8d986c1144640b2006c03f034e0624006868f0f9a2702368c64d0d7e4c12347c03f031219343a9860f0c1a1824185830716aa072c38386bd1bb510ee3c2897117ca469c249857712f224ec5c390b9041e10ea2f1c57712e625c444c8be50c7a469c3db90b88b2b165455241a7801a069c368868f0c5e1dfc32386530caa022401f85f50c120b940068f4d02321e144b88be512f6248480b876312fa1fbc58089791276396c4b9887d18822efc61a80a70fa200e42f18ab7136e2ad485983eb066a54bc1c38eef29f2091c348848121521244a7087c1085e1c5c58445e3807200fc2fa860905ca00347a68119202e1d8c05387530aee2ff485c80fd2166209cb4285f52a260fac19a80e3018e053c2f1816115ea1ea438183c705220e82413d0b9007236ccb428a7b07d6043c3ff8eee8fa300fc2fa860905ca00347a681190f0a25c45f2897b1242405c3b1897d0fde2c044bc893b198625cc6208c35234e2adc4db89f1156a0fac19a952f070e3bbc34990b31b4e53e412384910fa11a3e36881a70d1d1fe638d95c91ff91a3e3fc8039007e17d430482e5001a3d3408c878512e22f944bd8921202e1d8c4be87ef160225e449d8e5b12e6310461a8753104e2adc4db90b307d60cd4a978fef070e53e4123868f0d2212042488a7512d62ad4b4d87090f81124654b8335136e0f2470783551ede207405484910d8e2ad2413c039007e17d430482e5001a3d3408c878512e22f944bd8921202e1d8c5808973177e2ff4b42878512f624842fa90b312e22f9485c8973177e2ff42bb803912fa1fbc58089791cb631043a98f4d05ca0fac19a8fef021a043c3ff8a7b12d62b24b4d8ffb0e1212d424c85690a8e49723ffc039079234e486580291a621d0a3fcc03f0bea1824172800d1e9a04643c2897117ca25ec49090170ec625f43f78b0112f224ec4b98c41186a469c55b89b713e20fac19a952f1fde0e1c85982470f3629d44b58ab50c621a4c3e8ce9b0f832d9c6c78d3b0a364e3a3cdc33507d60f2470783551ede34e405487430fa21cdc3494763a85a26ac5468a870b5616b4086810f143618f419b8d988da300347a68609007e069c08c82e50bea2a945558595950a134e4f68a2113660fac19a878d12e22c045f28fef070e091c086810f14363fd42d587370afa3d5a0d3c1a7001a00fc5578609157615dc7a68a910c9a1d4c2fa84d31232255445588d52166165453594dd090609422cacf4d15221d4c172856684a319349828251279a1b045668da71541159e1f58a0513960c8486590fd1a4e29fc1e5969b235e3b02269cbe516022aec2d583eb0906468c0e541a78f0a159c4bd8921001a18243a98f4d05ca17d42ca8a87216618244f889b712fa1fbc4b88b0112f2330c72d864d0c1a0fac7f7823703961abc0d38483156a369c54b86c109a60b345308c550642410c38487750cdb349c32dc3cb235d1656006897117ca19343a98f4d0c1e18342fa91a70906072ca6e8237060a1c04383871b0a161e04a05832b068625c4580897910ce3bbc2c5ca5b28f64ada2b3c03f001a3d34542878512e22c042c584830acd162e6be81ca8acf00fc0068f4d150a182455289ed144226cc32687530bea159c92287010e121c6c0cd8aa88acf00343a98f4d12e22c0401f8a850c122a944f68a211366193430685f507d63fbc11b81cb034e2aa40cd8709005e5a6c25886c10291069e38d8e97005e12c20cdc97117ca16ac2be87770b6225ec4908b0112f2396c4b98c350cc2069c28d88c703361182166cabb14ea4084530422395222a3c5458a8328f618cc6d14149955e2a145548a732042297a00eca27148100360068567029200fc0068a3f031218242fa822315722b2c5478577003a0b347a48b42859b2ae45478a351402271c53e82cd14d25c5c7b68a52803b182455c803f147e2a3c51a8a01138e0624172860d0bea2a7c00e8a6906420fac19a86d123922032166c321065e0f2410b931b07d23d92111c00d007e0624304860d0c1e28fc0a4865b069617d42c586bd1e9216543b182cd144a27c455a8a611496088c7b242cd8aee3b5c3ab82e50599088e385863307d22d548f0871f115e22cc053892d1242088a166c70b0c6615dc1f58335144e19b44248a41133e27644578959059a0c84693817d0cd51d8ea1689ab14322a1c5458a5b29062914319870b064223fc483890103aa36e461a87ef123a10ac8bb85f10cc61ba616387ec8b2b003401f93570311162e3ab82e5003a162c2ca8ab5152e091453046dba49a2032368c95912c2223c48087ef070e0e148e691a71a4e043411c848915d116562ca8a9b14ca53341f583350cda22bc4ac880d0cf73a6c847466d8aee223c480884b070a469c317917c8b2b1c2c3198577066a16543be884b109226bc4f48a5d0fde24744ac82cd0642349c859866ba35e3afa2c5c58b1505196e3ab85f50cb61af4335866d1b660fac33d8a75156a29841e492a28cf70fac2bb867b0c5e) (ReplayFast.packedGroup 6 0x215e3c289791cb646c449d826d0aee25c45f291eb12e62efc5fe865905ca18e46538b87104f17ec3f28ae7118e48c4629938a90030b945188ad114f617ec2fb887309be2a741888a670fa336bc75b870f235d137e8c18c0c8567037c0a485770f0a25c45f291eb12e62efc5fe897b12422c044bc893b035a102c0068575061231f46f08f230e563d3417285ad0b56405c26f87d114fa34bc79682b28fa30514a1a44df8f0a25ec490901712e22c0453d832d1a5e1e144bd892121662b444b98bbf17fa25e472d8c4105ca137c1888a670f6f41b48d78eb6835b05242058f4d0aee037c01f82e5283e1e144b9897912e230d45df893b17ca2ff48f587b70e560c2479181ad056e2e1c34a87c18aee28d45658a7d0bf655a45734695a83e1e144bc893b12e630d45df8bfd0aee25c45f291eb056e1a546528693170e17ec2bb878512e22f948f589791cb646c403f8ae7101e21543c289791cb646c42d4893b04da15dc4b88be523d625cc5df8bfd160251c47968a2f0f7a083453c47bd8f0a25f43f789791cb625cc5df8c350fce55a490a821a856f28c45688ac90e220ada3dbc40b0b2b00343e54493960221ec53e42b795a22b2453d85fb0bee1c4c4398b16835b16840d684b9056d052601f849301be003412681490bee2abc2ca87b7007e2a149308ffd14e6081c5a047b7807e2abc5428aab13da28844d98aad0e5a183e3c6897912e224ec580826d1ead168e396878512e625e44a1893b1c2209b42d18d2b11320a64b094595807e2abc06f8493150a003412681490bee288417289ed0bf6203c3fb8aab13661684046809115521e140e3897912e21d4c6618b012e820faca978d5f1eae0cd47779675008e10b46bb8237096e2a5402685670f960c041838bcb281e0a24383838f0e4607e411a45678a524f2a249c2e5007e037c5558aaf001a3d34a1881c7007e3d34556840b0e5a1e1495a8979152a24ec34a8575061231f46f095a106231b1c73341c795562ab43968aaf13da2884554878504c61c2c4bc897116a6396c49d8b01038d05260a480df007e2aac55785a105ca16520a4c0df007e2aac5578f4d155a1cb44008a2113662abc3c2897912e224ec5808be516260516249849506c20c4206fc0910b421d5c0068eb9061639bc085820f029215dc1f482e501be17ec2fb81451396281451c8a91159a2b9c19a860f014e444c4b188f11156159a307c5f70bf60b945028a39101e1fdc57380910b421d5c185820f159a272c18383e9011a1c7c04492d709723b6453583210c1e22b44ab842902fa188c8f184d48c1f0c8450289cb0aee2efc6208ffb137a0db453f88af068231e444782051abe081cb0a460d8aee25cc4be8bbf0fde159e7fd836c828b17dc2fd80910b421d5c185820f07d20b940a280a703cd0db64ff84d483cf17dc2fd85770f1225cc4b8897d177e21f45808be50fde2ff48f589ff2c222014573880b1086055c1b683351fde13646af81e71a0913661e5842305760e820f3c805104a1e244b98c41177e01742f78ce903ce03740f08d0a89ab58449708b150796108a1b6c78912fa1fbc4bc8e5b12e62efc5458ffb22262c5490a87171b19051604885a10eae0c2c10783e90d120b94046871f01121ad40ef92d7090612e476c8db518160512128c3cb162905163c2897d0fde25c4580897910ce25cc5df80350aee043408389ff2c2201fc573880f10be1fdc02481451fde092c18d909d03cd0516b088a8b14b63fec18d8b148217193c70286b481bf05242d0800d1d720c2c3ab8e6f007e02440a28019041e042c5488acd04a2120c0e58ad728821c2c06f42519d7239bc5488335012216843ab830b028a00641078acd0aee0b942d58903120e240472d8cc30fde2474859836d15ae1934128856714d50db63198dc482171d5c3c4897312e225ec5df8be512422ff48d390170906072ca20878912e22f948d38483217225ec49090b30aee47ac4bc8e5b12e630d48cc810b151d05162bb85a11d720c1c18583e90eae39bc046809102421c7c35a8b55090638142d58089041e12c447f890710f23b6426a84d918821fbc4bd878515222b345358a27064226f452a842914fe07141a0814b028a0db410246098c9a069ea8a90ea829316840068eb9060e0c2c1f487571cde00fc1728091155e26cc51089ed150a0cd40a48019014e083c5548789034e25cc4b885fb0bee2c04573838722265302107c64525c9069e19a89ed144226cc32c878712e625c45808387034e066c24185a70396510444c41a78e121c2c8718aac829316843ab8eb906161c7c35a8e6f012200fc2f2844512ba12c476c8e970c320522018c6b70c8a38f2006c0310f9a0034a48860f0c1a00440098063008200fc0c481cb124628fc7ad88970c124e042bb85f5081e289c3e393230e564324b2b8e3f1e4a599a018c00d0c1a183c0d380951dba5244307860d0022004c01f88970f0a25e449d88bd115218249c085f512e22f9485c810d234e1254249810f16762c4c491897b12422c0401890b31eae3d6c10796670c8e1c6c95087a9255a1ef4b03420f821a1254249810f16761e144bc893b12e62efc2bb86311ff6083c39c8f94834f0034307860d1dba069c7ad83352922183c30680110026018c02081cb124600fc44b860927020fac3c48d9912fa18bc31987ef0106)) (q (ReplayFast.packedGroup 6 0x1fbc72d8973188218e44f88a25136e20741978f6f2126122c26f41a1956e2ae401f8aa50f0a25e449d8b13046e38444bd89211862396c4b98943186a18e4b5289f1136e569c19a8f2d001e22642bc87d911ca0b8c0d08a75264e08b42ba831306060c048cf82d28aeb26dc4f8910b119628941438289071e010c0288a4b0972073cafc851883431e144b98335113215e44b88b0110fa28944db881d09160682171d6a5156a5abc7c1853907f90ade5438ab9007e2a944f88a25136e024475c875707d20c2c0858335041e1e2486a8ab512e625c44be870b0fce4ba461a887d16021fbc69d845f08ae3fbc2f39399029e4f9c1d283cd1a090a8e15b82a3001a1e244bc8e5b12760b8c59683232812022421dd5cb00e21c9c95c432388163c6c3958091001a3d345968e6f011a507c3498483174216ec85b811b0d9604dc09c8b03160e29a449a957485c7003415982a301be39bc15b878912f624844b88b0112f224ec72d89731882102c7a682e5136e28944f88ab914ea18e4b52832d0d26569c8498575061231f41408ab51bc20c4454b85710902460c24582c52476443c26f42818f1225cc61a870b23e23e0c1e882810c3e438215bc2a3001a0acc737840b1e9a037c55b8a7b1e361e243958309060625cc4bc8971186a310472d8b01165a2b44172808d065a424c15b940901124c0c54e85710ed61c24ae5908f07be0b8c1158a66856f0cb44fe8a3113862b243f38b230e263e0c8548a1f1a0a15a494e91ae854700fc00682b31cde3d3406f8aa515562ab4a188a730f121cb4596897912761a4c2418ba101fa1cb43c4897912761a4c241897b124225c45808e5b12e631044f68a211366023485b832d070e2a541fa848b1a3a137a13ac5f70c7618f43ea810d1c8236d43458826832b209c0a2416d8bf64bea0a4c5770f0a25c45f291eb12e62efc5fe8c3514622b445648a7b056e064206fc0df001a0654126816d0292096604680910ea6191c38d8f7d05464e1ca8185e6829300fc2d080df0292065408c816d001a093412c878512e625c46208b01064610ec13a82072d5208b491142758122003413a904e887715dc5714323807e168406f81490aee04643c2897117ca47ac4b98bbf17fa25e449d8e5b0cb20b9450c8e59151e12e431c872d170e09b441383230b5909665468ad113fa28c44e1857705ca1e140f8c971160225e472d897307d60cd4777838711320434087863f0c821f5442d8ae7049615a412c416d807e168406f819502321e144be87ef12f2396c0b6809d013646c450c877507d63a6a0b6c2e5007e168406f8149032a0034126811902da1b5421d84930aee1e144b88be523d625cc5df8bfd160225ec0f885fb0bee1f9440788e90c1a079e2fb83eb1eae00140f3460d977e2ff42bb85a1151618c47fd9443001e168e19b8a2f1436115c40d41f185ca00fc2d080df029204642bb878512e22f948f58973177e2ff458081f0892715dc3c2897117ca47ac4be87ef160225e472d8973177e28c45468ac91ff60fac19a8d5f1dde0e1c5288237021e04340f385ab06da15a424485471d6e1dcc54e8a67062601341c7828c86db2ff41b68ae688771e144b98bbf17fa25f43f7897b124225c45f28b01188206b421d84930132285468b8a18892717dc2fd8db30aee1e144b88be523d625cc5df8bfd0b422b9ca2185a3092629e22d1c78512fa1fbc4b88b0112f2396c4b98c412162342c90a8743048e3bba21dc57723d6168480b81f18b565a143b141ad9b6615dc5188a8d14f60fac7778d2f079242c459381e70ffe16aa0b6c0df283e00fc2d081490aee065408c878512e22f948f589791276330c4b98bbf05ca06b45c381f1146a2a3c5658ffb1fae05b421d85fb15ce25cc5df8bfd09270fac306443b869628d42bb897117ca47ac4b98bbf17fa25ec49082e5216610ea0b6c5770b421e144bc893b283e25c45f28b8723d625cc5df8bfd186a0b943e0816c83e305242bb803f0b42037c0ca81190f0a25e449d941f12e22f940d68b8723d625cc5df8bfd1cb60b9439691b103e20d2c24985fb00fe1f9442a88e90b462a2c72b870b089d124e3c289791cb61cb48d8893b1c222c4c4b98bbf17fa25c45f28b01028907c62d0878512f2396c39691b112763e7c2bb941f12e22f945c391eb12e62efc5fe82e502da17ec3f28ae711d2168c545904914dd06b62bb878512e652bc54641958292037c172800d1e9a06b456b82b314fe06542ba8309081631f46f082b315a63d3456b85a105ca07c42fd849314d65b1c53f8a6b140a272c2bb8bbf188256ac190872d065a51c48368ddf235e5b2a249cad704ba0c446df41f1881631f46f082b314fe3d3456b86390e5a28e450289cb0aee0b9473e8c8303e2323424a8aa118820c44535849315ce0cb4a38906d127a46bc84e905c8927551c697419595a61cb451c8a0513960e7c2bb8acd0e1606542fd85f715ce41244ab90a90ed61db418f92e11ff256ac5e78948832b2b4c31c872d073e15dc73e819503e10ace19f83dd15f506565df95ab032906b60d6840b001a15d41848c7d1bc23c8c39581491e9a15dc06f878512e625e44b88bbf1cb62f945fe91eb056620042bb878512e22f948f58973177e2ff44bc893b1cb631042058f231e9a0b948d8885714fa17ec2fb887314fa124c79683d30e85) (ReplayFast.packedGroup 6 0x13cc768867f0e1225047e2410b811a024401f8eb90eae0684322830b0d6a042c9e687e10bce4f941cc80530b7e4d542f041d795222b5c1f58335007e2abc502808d01222b34319870b03ae2b4c396968924722a8410f87e1174216fc24185cd1c22295449b893f04ca30d444a8385048e253210fc0192605075e56b803f155e024475c875703420c2c550810b23e21f844988ba1171606de2418da68343024475c8757094e0c2c5d0810b0fc1061e01f8141155e00341598a7f01be2aec596832d030e23dc41b888521260684a04843b12a10686737803f155e2b4c7a68ad70e5a18e40488b2d147228144e5808d159a1c2cb4493c315424a2c98190b714aa179c04484830b9a053c4858e111d9a16fc1e3893f01fa383c7548a1e830f0034737814101be102c3e5830306122b4c7a68ad715762cb401f8aaf1cb624ec191947114d650244a895cb07be1c9cb534141843e003404882a3030e1d4c0d0824d04b206dc78d83e906160c0473a81d702820adc0d39119281e140c006824d0f0a25c458084910f0a25c4580897318820cd4a97838701fa2e842df84b30776173453295fb2c162962248c335070e03f45d085bf09660eec2e68a67184229420a0c00d0ea63c6c73a830706020c2c1f4824d04b2077c32a90eb02e61e047d6832b03ee1e1c4b9897112fa310458087ef02821e1c4b98c412a0225f43f78971160225e449d961105ca0244a978fef070e00dc07e8ba10b7e120c259879b09ae0a2452c414183ee0caca9f9433070e4d3c14380fd028216fa10fc00d01220a8c0c387530342093412c81b71e360fa418583011cea075c01f8a8d15161e14318897312f225ec61a893b1862087c15b81a72232503c294850319c612449ae8ba089232a34126848309661a5c1208a5b077616fc27880fd022a010c6888a448777173426b828d2c160e6a10fca8b011a024432a94d30e12363467c87811f5a081ca3d8a83269e0a1c026839a83af00fc1268aab150a2aa419a8789160a25cc4b88a5f186a2c041c380fd174216fc25985cd09a2135c14682890736081c68f41b7801a0a8c0c380df0ea600fc0d0824d04b22a945438ab5156e1e144b98c35188225e449d897d0fde0fac19a897116020e1c1c2821f056e075c5828a61198618c49a18301034e4464a0783a1152e15c46d3845d0992368c3488043040e06da1d0cce30a52159c72f84e6834f1d4c3e58307034d0ade73a8088843f0fac19a8b0514c218c44f88a25136e0b9404680910caa4bf4a6990eb0e1205cc6c78d8d19f2117c69d849119fe200a0ebc0911c0a12da0d0c00d030e1d4c36a82a301be0b9401f8eb90c9a075c1f4830b060e39d435a90eb0e021824044848302e61c2438d81df0342129c3c08fad0bce0cac0a7878512e63104a80897d0fde25ec49089791986396c43e81af043e584426c901b056e0f247b783a10e8646bc14e8e9f10ea189c2f78806856f29c46d38a78843f28845548a952b4a29cc406856d098e52cc68b41af950a2a2c6d38a8283430b9404889b713e22a1c25887850d8225e44be8a611cb61fbc87e83210cda3afa0c3c2a3034200340d7824d012200fc0c38aad151e2b4419a878507d62c144b8897d14d22c043f78385070e08dc07e8ba10b7e38142f384b30b9a135c52996b104ca10a453e8313051208b410f8fa10111061e3c282a3034206bc4bc893b12e6250c0068091049a061c26e82b70776384424185e5174213cc76884e0877725c4580897310fa02340488335070e03f45d085bf1c0a179c259814f288e17341dd83a514a24f941e38c210efe4db41bb42b792f224ec5468e1109060adc5d0832b2b7913764bc893b07d21f2c1f584dc89c34d74add8cc11f891376395824d011a024454686391c22346c2418a5b174216ec9ae811b026e04e4583418792e22c044bc893b12e6250c00684dd049a0b94046941f0d161b6478d83e906160c040c3872d1c22120c2f28ba10b7613cc9ae811b133204dc09c828d22e9061e4be87ef12e22c044b98c35138628c44fe8ac909c20cd400787e725d21c443988899070a34ec0f084570b12161484387d91a0a474c0e983cd030d1b66006809109ba1a2ca0f8971160225e449d897312860934046872b07d6138470884830bca2e842dd84f326ba046c4cc813702722c1c8ba44e192e22c044b98943186a270c4fe8ac9066a003c3f38f8325d21c444cc838503c215a422b84e08d1725e449d8973186a023454682e31c22120c5d0935d216d137601f8aab150a0fac19a878d056f25e44b8893b160238441c3848311e506be0d082a3011a0244006803f1d721d5c1f4830b02161f842f38ba10b7e511c24184a70bc206bc15b878512f2330c26e9268835f19149e6878127ca06bca7e44dd8f0a25cc61a82e312fa1fbc4b88b0112f2330c72d814f0c7a0d2c80d84dd0ae247c434584c7211e010c532838f26a9137643e8c3515360cd4319870b0fce1c441d283cd143a1374974468b92e630d41718979198621f40a7857123e2131c021833526aa0ea41c786d9208118f63c48973186a21f41718dd114e247c453c42e3950647c454542b7829e2a145568a952b4a0cd43c6897312f221f472d8cc31ba20ea42638a7300864d541c78a5f1d6e1b6475f41a18546037c0068a87056e09340d042d38f0a25e449d8e1112fa))) (q (q (ReplayFast.packedGroup 6 0x25f43f789791cb6075c399831910121db20ebc78712fa1fbcb08897b186225c45808979198625cc6208bbf00a6406c0eb83211842410c214817d07a607140e6935f15ce51745238b150e1a4f5a0ebd61114c229744d189ff1a5e0cb45738d39213a2c5422c938a834f26cc51089ed154a2ab4ad28a9514e6297c75b896f065a34bc9eb873320da1c3458b41418d763a5209fc187081a00f40a0813f0eaa00440d3413f860e061c2068141056e00fc01e83e905660e7c0eb834b027e2b3455a8a2d159626fc532878512e625e44be8bbf1cb61fbc4ff8daf0607410c386870f0fd904fe1a5840d07d20e7c09f89cb140a28e48a68abb15ae29ac29b86330e1636bc4ac8961125a23d43f787110cc627fc69d8322827f0d2c1f4839f0f0a25cc4bc897d186a2efc72d87ef23620e0429b84a5027e271c5008ab914d242a44ff8f690e2e0c8a09fc3dd067e1f9c7c18b23040e15842268d4f06e2177409d813f09d1075e0c3840d02820adc18383e92c92075c56689f9137e29947e88a790f0a25bc4b9897912e2310472d8b0120da3adc9908d2f06bd075e1838187081a050415b81d725ba2b5a0ebc307001a061c2068141056e00fc01e83e9056659242bb8785196a25cc4bc8971186a2efc72d8b0117ca0c0c0eb816d23d60c24439832d2ac229a4b4a838507a60d7e11e91ae864713d43f6831508450c1e0c3840d02820adc1f4830715ae2b3439986330e160c8c19f83dd1d6646b43288c1d1a9e57541b8432394d60c8450289cb14fe25d495388af12b20f4c1ea9316860f061c2068141056e00fc01e83e9056612e41cf86890f0a25e44b8897d1cb62f943f7832306960c1cb338ab5145a27e45658a65299a14dc2bb816d0e66410c0be8429093201fc31188a70eea1c3c1eb430786460d2c0c3840d02820adc01f803d07d20acc3c2897d0fde25e44338973177e30d41cf8381094a0c1c4e38a35157229a42bb89ff20863fec3f687171a76276c1af8662860f12941ee833f0f0a25cc61a87e71646081c2268d4f06e20e740718306870310341f4839f28c24e040088015205a22a42bb89ff117a248c8218ffb0dd21f9a191c00d030e10340a082b7007e00f41f482b30f0a25f43f78971160225e4433897318822efc09483232cce2ad44fc8acb137e29947e88a790a6e27fc697873320da56c41c243238f0a25f43f78971160225cc5df8c3507d20c0c29b8309157255845348a7d13fe34bc1e9832d23ca3dcc5c04309a5d2113459684a5060f0e04a4e849c86071034a308011002a457c8168e4d12450ade01e800d007e1b048ee825f094a09f41d08c8e85670e7c55789b31442225c5568aa90e161f9c3c3897912e225f472d8b010fde34ec159834b0606297c19090431d7e05f42b787ec856729ccaa19321046e4f020a0c187081a00f401f81410e561d5413fc01101bd096615b83452012022a0a0c00d04b20cfc0a0803d030e10348ee825f165a0aca13ec651049e3a9a0a0c03f0bb2061c206803d0da6096419f83dd060609f41e181b51a9e0dc4064838f04fe1e1455d8ad7159a05042bb86330e1633ba13fc97312f630d461891532b8e47c454b8d79148d09f619f816302d60764a0b827d04fe0dcc9af96ec86070f7419f8aaf154a2ab455487850fce25ec1038c310603353c1b880c9071e35e452442a3957629fc65f8a5484b300fc01e800d030e0fa420682590bce10340b583b7056e0a8c8a642b7a0120ace5a3808a85471034a3080151f4e595c491845d25d1096655789b3144227b45528897155a2aa454a8a730f0a14dc38592e912de25c47b3845b160234bc970421fa36230ec22e8da7181a1224a094187801a2cb40c3821f28121ae43228eb3062240e42348cde843f061c00687cb165a00f48b681a683af479c82f41a78eaa1cac8a68b5d002a004cb33945912461c2c9748f6924ba113481685610d1d061e00687cb0eaa1cac01e818722da0686322914d002a595c97c87850ae21aec4bc90672059061e0068b2d007a00fc8b680de82832a8422e8acc82172abc55695a51f062aa206fc897002a004cb2b8f432ccd00f6006803f007a06243ab8afe807b037c0a08abb02161d4c78d803d0c8e1c6ca28403d81be050455d810b001a061c54883eb007e2abc046803d034217942dd90b70a0617340d38a5522320994b058a7e834300f4006814101be2aec0c38a91066a0fac08581a1049a2b3401f848303ae16fc07e85e50a52338c2788043043e29ac0268a5503aa356a10fcad32cfe0904448893b18d1075e01e8187001a050406f8abb15220cd41f5810b034209343a98f1b1cea0c1c180830b007e2abc2e68a5504ca29fc7d68951034e44643818503077629aca4f967e807b0504566800d01be2aec0c38a91066a0fac08581a115a618c4126803f0ea63c6c73a87c5011a0244b4b84b30bc22e8409b8115026604e401e8bcb29a629ac38487230f423d1c5c841a1959a00fc3a98f1b060e0c2c5488aaf0c12072c15b8483094e3eb455085e714fe369c0a783c92296235a085c141030e2a441f58335001a037c55d803f155e02340488ad703ae042c1268ad30c721cb40d0821f0fc2179c5d085bf0906132c2e68a5504ca29fc9f2916b02c22fdc343822d1d8a29aa0d0cad3049a2b5c0488aa10ae206843f0972083431cb404886490bca) (ReplayFast.packedGroup 6 0x25f43f78971160225e449d961105fa01ee3c4897d0fde58444b98bbf13fe30d41cf87e70e22075c69d807b0bf6064427a41b38eba05c42bb9667012a457c0b687130e5a21cc0d941a195562aa40e3872d2c4101ae01c803500d627c20a0d611065e0f247b78dd12c5e58e45b980ab063218fc3208ae8827f087c09f8a9107d60cd455d803f155e003401e94990282068414c9327058229ac19082b705ae25644b0888f0fde0e1c211842901fa0f1c0e282090f7e070c0ae92cc85af29ac1908a910c8a0c0c3b9857115421ae416b86b0860729ac19083eb046e09540fe81f31fde22344478bbf115e108c8f08625078e29541bb80c901d60c1c2c942b7801a00f40d0872b04110a6656b8a9107d60cd42bb8a39140a272c0cb8a7f05c60f2453588f9164e0c84865968126a222c431f8641052a1b7472d8b0f2d42431213fc80b161e043464c421f86060cd409f8141001a00f4a4c81a1043e0c0c1f5878912fa1fbc4b88b0112f2396c0cb86891dde0e1c01b8c0b04121cac184932705821efc13f829914c109fe3c4897116020e1c07e8eef006e25f43f7961112f2396c4b9887d177e065c2bb89ff04fe07c414b82b718ad0c263c4897d0fde065c32c868905c60c2498c8a7486131e244b88b011dde00dc4be87ef2c2225e472d897310fa31045df857713fe09fc0f8823d033629620d0c6450022004c0418bb70e561ae40d04303828219147558302860f2fdc8674303807a04fc00694991eb6065c5478a8713ca26ac01f942d043e1e244be87ef12e22c044bc8e5b12e62efc0a0830713fe0e1418182c114b608f4104872b0fa10c0e3c4897116020e144b98bbf12fa1fbc4ff8197143227944d58be5188229bc1718d3914b608f411c8303214a1d0a183c197151e27944d589791cb619141f483f30f961cac18182c114b636bc75b84e50e121c3c35c867f235e1134a6f42c18c8a1aec92b82c10bcd0c0e0cb89e5135625e472d897318822efc537887305c61edc52d42e38c8a1aec2f3815d17ee340432b42c182ba2fda10fc03f027e2a1419a83eb007a0034a4c889702821964344878912e625e44b8897d188221f472d8b010fde0e140cd821f14e50ade1d481c5029e070a10fc237007e065c4f689b30c8a1e04abd834312ba0824395821f14be0a661909043047a3adc0be865a843f191435d8f8f1785082600694be83370f2468590cb10b20e8a0a0c03f027e0034a4c8689007a05044e58a05147245345578abb15ae2b3454881970aee0cd4319870b109a21245e78b2b1ff647c419a8577109625144268879179e1df43f7889507d60e1c111810d0dc21b7c14b8299119e0db40c3c5f7234d050601f813f001a526401e8141030e066c0cb8209140228d455c8a8f159615dc1f583350f1225cc4bc897112fa30d45df8e5b19862c045f287ef1ff60e14b5a89ff046e088c10f8a9f04fe0134360838f26d109fe1f58a01138e29a4b4a9043047a196a111c33507d615dc7b990a506d9082601e800d2932066c0cb814106961a243c4897312e225f45df887d16021fbc111872b04fe2ad45458a2d13f226fcac0820884ff1e244bc8e5b12e6250c38587e725d23e0c8d882b30eda36bc2b482c10632203c3f2885311d2086c95881e30dc9088e01e800d293252fc0cd42098aee27fc19a8387070a07c46cc810d052e090c31f91010751075e3c4897d0fde1f9c69d8973186a1c2c99787112c2225c45f289791cb62efc2bb89ff03662c5439990a515cd066e9c08011002a004c7ad9667066a1e242bb8e831245061e4d98a2113da2a945428aad07d62aa419a87870c661c2c4b8896316020e1c2d285a70335050601f800d29321a2401e8db30f1225cc4b88c412a020504111872b030e08240cb81d704fe2a3c1e495610d820b8a13fc78912fa1fbc4bc8e5b12e6310461a909304fe34e4b0882b683af36cc4b98c412a0225c458089791cb629d453791e714fa278450a857703ad0b8e6d9878912e63104a80897d0fde25c458089791cb630d4849827f1a72584415b8a8f2d6a5aa4b178fef009a081c1899044856f25f43f789791cb60acc0d98ab5151615dcb17831903e106ce3858f8303661db213fd581056609fc1f58a8e856700e401a8db513e109fe3858f830e261db417591ae84134e04008801500263d6cb33915f0aee0824491418782821e244b98c3504fe065c0c383eb05470b8c5474223807a003494887ca83af4bb40f8418782821e244be87ef034e061c12e90cb0445069e538940508ba29e20c3c78912f2330c80d897d0fde25cc5df9611030e2ae45478ecb15962a7c2bb962f09123fec18c836c830f1e244b98c411b66424c4be87ef2c2234e44bc8cc32036540443e8c3505c618f4b1783c91a160c641d18355235e0a64069874302ae1cc44208f83098505066d9878912e63104a808971160227b45528a85155a0fac5548a731abe25bc1c387e707921b34086903516e504fe006803d007e061c1f4840d027e4a8432287bf01064b0429b81411d660e640eb81a705462aba0ebc0530bb24d7c0ec818f165a04849ac41a78bb20e643c3897312f225c44be8bbf1882396c58087ef034e58440eb89c714022ae45348a7d250627fc697932124ea08f4ad841d78f0e25f43f78973177e0e7cb0881d714ea29c44d38a5913fe0c0c9eb41d78f0e)) (q (ReplayFast.packedGroup 6 0x81c6a7837101920e3c6cd8a550be207543b4895903ad02e65df853715a61cb455d803f155e28e450289cb0172240c4838e5b127622540358e110e823cb46978a1b22462b9a05ccabb007e2abc2bb8bbf2b5614dc569872d02320e7c51c8a05139600340b680b90cb2051453590a302b22a840a483e9030e224472d893b00d6075c3a091af0e1a204a0c3c32d18822efc39693ff04da24fc6ef87ef12b2087a0a2c24128e22cf40a2415994d6428c3638aa0828b15dcad5872d16264c846ef8959041102e61968c350aee2b4c51c89cb159a32e43378711021a034c3f18159017101ee3ae81712299012609f803f00922ab455c8ad10f1225c45f2807b027b12540c3407b807e2ab43c48971160225e449d8ad100f63cb4136813d04920fcc5bc413d8aee25c45f2816d12f2396c4bd897315a228d450089c715ce203c44e87d5145e04f400785e30cb209d203dc03f155a15dc3c4897117ca05b44b98ad1146a28044e3800d0e561ce4573880f104201ec3e583e903221a4434685af06fe226209ecbbf0aee2b4451a8a01138e507c5658899001e3fec2d1407b8f1225c45f289791cb625cc5df8c350aee0cb4ab48d9904ea178a024c13f007e0034024824d00f626dc4f88aa5150e5a9455b82d3066a0fac3c2863914ea2c14b6492f512e625e44bd8579186a396c49d8c3112423cb47088b13129a442c11b8ab5119608b42ba8313233e1dcc2b4849680f701ec159813d02831e144bc8e5b0e5a46c42bb863912e22f9449d8b8704da2c4c95a8973177e2ff40b68249167e2b9c85c8851104e1c2c3f39049089d04f63c28973177e2ff44be87ef12e22f9458089791cb621f4159857714622a340f883eb066a05b47f7807d0e660c6462b823d13fe050479a87730c46299c26f8a7b03de2a7203dc9b3144227b45558a850e5a183c03e85f709a5012609f803f007a003402489b7144a27c455296a5156e1e1431c897312f225ec68d8c351cb624ec6188a611c222c4c11b824900d604f429b807b14ea0cfc1ee8145045a353c1b880c9071e292c0ea812702062b9c919909d19d105167088ab528261c2c3f391f108ae113c24b88b910a901eeb528ab7007e2a943c289791cb601ac49d8f2d0c72346c5308973188227c451289b7007a0034196909305021d0c03d8ab4827b1d740b8938080f700fc552878512fa1fbc4bd892112e22c044bc8e5b13e228944db819707ea349c9c08d2d0626040c0d48a4b09022a5c363813d165a0884ae1406b863e1c3c3b6404980d604fc01f807b0f1a25e44bd893b1862062c159803f19921e344bc893b12e22f944bd8c31031615dc5808e5b00921cb431c8ca7170e0512068d17708520c7c27a4049807e33243c6897312f224ec4b88be512f630c40c5857712fa1fbc72d8bbf06960e7c01e800d146203440b68537009206544ff81d70e1a1c3c3f692e1084506561ee833f07d208245ff817303a627bc0b59509045a505a024c5770f1a25c45f2816d146225f43f78b0112f2219c4b98bbf007e33241ee833f06960e7c006872b0e662b9c407882111421fdc5cb87cb07d227fc0c88195208630841eb82cb06364f5c024419594ce092c116833706e22ca41c78a5083231e344b98bbf12fa1fbc4ff857712e22f940b68b0112f2396c1c2838b067228bc08380dd19d233142f791b31d364b8430f877483170f7419f8aab16265684116830080f701ac1a5813f007e098c159803f0696098c0ca85370f0a25cc5df8bfd12e22f9458089791276396c03d92b5028b1cb48d88b1304da38442bb816d28e23cb4124814515ce0644413407b8f0a25cc5df8bfd12e22f942bb83dd067e28c4564816d0fce01ec10383e907e6353c5ff8ae70192062c0b58ce9282e427410a8a66832b1e144b98bbf17fa25c45f28b0112f224ec72d8577283e00f4006875d01a205c43968e1116262e1cb3391b1028a2c0c796824900f645540c8c8510f7905263e58557165a17a46de81c681a31d740b8809480d704fc006878912f224ec4b88b01029206445f2806b12e62efc5fe86591cb600f40d08537036646c4068828514f64ad4708826d162609240ca42858f1225cc5df897d0fde25e472d853712e22f945808c41043f27fc8d88bfd0aee05b4196932109be075c69c870d162a4b8402f8ae70ee610a431288c70486188cb0f91b3246103468d88bfd0aee05b410485f12b56366c53d80d1041b09b459d8b12841346c45fe857702da0fcc57381d70e1a40a20ebd1b117fa1db43b5928d25c106ce006803d027e1e244b98bbf12f2396c49d897116022f940a48659032201ac0d0853717fa25f43f7897b12423104395872d0e66360c518832d1a5e21cc573880f172e06cc0eb87cb07d24c8469c824b213a46bc014862d083e1dd20ebd06d0cd5071e6d5816317ed06ce36b8d9883432ff42bb875d02e2004c0088015012a457c45e832d256a1cb431c8e1104da2c4c5c3824903ad064601f89b314422aac539872d1c2209b4a388b131a5e0d3c24a8a5f1676029c1f28310829300fc3c48979127604fc0d0803f0f1225c45f2806b19922c044bc893b1cb625cc5df8c35007a00340d98537032205248d881c715923f4453c92b51c2209b458983f303af2cfc10641c78f1225e472d8973186a1c2c8f8876d06321a54142414985f21cb40a441918f12) (q (ReplayFast.packedGroup 6 0x59ea085c17100fa023c003800d0216598407bc03f0bc203da085c07d000e042c2e696868217003403e800702e200fc3c289711602042c0c883e9035a2e842dd80fd027204cc69681a707ba0cfc1b941ad801a154c2f2419180fa001c00690011e35042e5568aab0e5a042a0b8c007001a01f42578ba1011e526409e8b2d023504f62578ba1022a096203ec00d007a001c0d08e99001a00f4003807d032206b4126803f1e36075c0b88647027905c603e800d007e001c78d803d032206840d9948517c2142c07e811704121e246d9897112f62c046188170838f0fac0c341b3835a01f4006803f000e3c6c395803d0322068424181c7093e07c4104878912f225f449d87ef03ce06ca104d44b1f5a1bdc74e89b083e3045c97741e783ce07bc5d686310dea5604b7041ef87d650ca0f3ca8b17562a320e3c1ad038e01f20ebc6ed0bc9071e003800d007a2f740d041b3955631ac55441ad801a00f4003807d034203e674c8f2e80fb001c006803d03423ba401e80071e3600343ae872b00fa068401f81b3035a1f842f38ba10b7e053cb3b816702ba129c35393ad0bc2186407c878929fa25cc43e82e3038e545c0d341c7951e2a2c7928a82835b00f40038f1b001a1d740d681a0836700f40038f1b001a1d74395807d034200fc0d687e11742120c35084a70d4e569454a878d02164b8c4bc41ad895a4a645f041a180223a8a0c8d3470e460aa41ef8e01161a064479389b080fb001c01e800d165a01f40c8c40d28c200544d8407d801a00f40038f1b0eba45b46c88b5d174100b65e985e0800f0034003802d0316001c016800d007e01f408c803d0c9a3cbc8a681b91cea0fa43a58a91007e2abc2f684f30342512c53f83350c9a2aec2bb83c911f2064459381ac8343068456641ad879231041a98355177e193451c8a0513963fec4de8a6b043208448f98d0529d22c3c8b7824f196e10f20c8c335111a22b477790cb046e29ac35792f70d6901f60068007005a01f40c5c7512e01061e5399189149101f603e802d150e001c0068335030e191c3c4897312e231045808eef046e062c126896b1ffa41e453a418b8e9639d4107418780fa2ad40068007005a00f49c0803f0f0a25e472d89711602061c55b824d1276330c5438335032e2a944f88a25136e0fac77791df1cea12dc0c58a97074245e20c5cda708ba122c348923329be2dea0c3ca87066a1d2c3268e751dde08dc35a86af09621b04a2582cc80fb001c006802d007e06cc3a5824d00fa191c38d813d9ffa3bcc798407d800e00340d9874b007e00b40e382b3049a1cac36a878512e62efc5fe813d066a15dc4b88be502da25f43f78b0112f2396c62083eb1dde58444ff819115923fec0d6807d0486062c0c341ad892606b20c5cbfd03ae13e438b9060827b15dc3c2897117ca05b45808979127625ec4b98a19151a2a2c09e826d1f2a062c59d83391c85071e01f878512f224ec3a5872b136628844f68a8515562aa48088693092a183a0d9c595005a00f474c840e83431c6cb3886771e5506561f5961083231e144b88be5027a25cc5df8bfd160225ec0c58fef0c1e092434881e7234d062e1f583f315ce203c44e860c830f2efc5fe8a31151a0fac5648bbf13fe21f42bb8ffb0446061c31a84571b5a10f4312848f25c1061e19a8387021a1f7409f884302ae13620b8cd57294500b6003803d001a00b4041caf3229a305c206818702e100b6003803d001a2bcc0419381081a00b43e59381182e061e0b495591696021c37c8c7c8107003400380830c8e2d2a041c00703221d443958187001a00f4041878512e625e44b8893b17ca062c20681a10129062e006803d010606540c581a184da2efc5fe8577002200540099667027a05b445e863129363e520cac18b01290646006800703221f2c8489162832300340b88007030e00f43c289710f960644579800d212215dc01e8fa70c62258c196915f1ed61ea20c8c17101062bcc04a4187807a003401f81870ea2310c44b818b982e05a4aac8b2d010d061e006803d007e05c4579889681073cbc3a5864d081a1f140418509212e25fc1dc4149866a2a3a0a2c6331b2d04fe4018d050fb209fc086922e81a32c3c3ec8d0510820a541e78157074d02e60be8e2280931e040a285ec800f003401e813f009200fc08c807b0a6e2aec557857715a62b5c51c8a05139602e444688ff126e255c0b6947114d6001c53f83dd067e1cb470887411e5a09b40688a1b02e6029c19c941727fe3e6cb22400795ae2b4c01f8aaf0aee05b4006803d00f614dc51c8a0513960cb400388fb1112424c068414582d636f2068c72d00d61d048d78ae70ed61c3458a40078a6e15dcad5832d02da1cb41048006817314dc01f811915a62aec61a8bbf017205244818907120224ec3f7891d073e00fc5578a05139605143a085fb039a0fd485980d0829300fc557857715a605b40a2ca7f0e5a00fc5578a39140a272c0a488911cb624ec0358f9f0e8209b44078ae7118642740a292311b590566116838f06e1052653f839f007e2abc51c8a0513960514566829307d205240b9822482931cb40038339066e083449f8ddf0fde256403581d7220a1c3418c87ed0845001e39693ff070a0014003826d049244146ef895900d505161ee833f0e5a18e451c8a0513961c2c91c866314d6) (ReplayFast.packedGroup 6 0x11c40648631255a049c3d488330e124eda0f5cab1157a334c99c86770f3906d65498a810b420f241f581a68367295c0ea81070b4228f450489cf036a06cc5498d5f02aa289c4468893111e03242fb85fb186a30c443c8921115e04ac2d78c5723c210944078ae714da0f1c0c087f70722135402583790a3e12f4103822d0cd22b3a0d9ca5703aa0f7407d837b0f5206cc0f383910f2629b42cc91e1019222bc41a812683cf0cfc1b9926501e20b7c03941b381f60f743d485a10a5a14cc39085e50b2e16742fa85d10366411a0dac3e924c60cfc7918bff07ba03ec0b1816b044a4cdc5a887a90bca2bd416a8faf0e5206d429983710f26165a0ebca3f158d06ce56380fb01d23accab8864f124d06b6125885b10be1f5403f857d0bee123c2d541a7a416295c44788af130d066e323871b1e62066c2ad86a10ec2047ca79419b8c8e1bfc3808445023e523c35d868527ca25da0c8c1891511062e0038a8882e307f43bf8ea70d5e1d3c37691790025054eb459386828300fc614813d800e1f3a09cc007033504660ce9190807f00fc09c813d000e17d456d91fd131e24844c68e5b1316377c4418ad715a618e439695db04523cb40038adb147228144e587cf27d64a849938aaf02322a4453f85a12dde42c428c413d827200fc32c85f5000e1f3c9f592a1264e05c46d9818b0e5a1e1c97a8639187a25e44bd947f1562273c5048a3d1cb624ec49085a1175a42cc7968518827300fc2fa80070272272c5028a3915ae2b6caed8acd15a61cb438591fd04523e1c79d90c113122634124831f0a8210dc43e89431cb62d643b5851509ee23a443b87e500be496c0a983cd1e0504e601f81390bea001c09e85a12a46507c2fa800715aa2ac44e78a3d15b22b3ca2d87851e3a5a245d68f8308be115c4bc897b0ad2396c490849700d642cc9d3413d8f0a25c45d791fd15aa2ac45048ad902822af209cc0070f9e04f41bd81eb0f4e23bc95685970b3a2d3406485eb05de17248b4403f807e04e40c8419b8c0e129c7644191800e1a242fa819115b62a44a93898b13122644441888f10fa1fbc3e78335000e576c32c87a7264e0f1c53f83a321fa0d4c42c93208323196434485f5000e44740c5cdb30f0e25cc4b8897d188221f45d78b010fde549c9318a931502066c1c24139807e001caf841378086132201fc1370272001c2fa818b000e17d401f834b02e21c2c0c889cb14722abc56d95db1522549c39791fb1e76430418f8efb131e117c22b8539124254ea0c8c5f52a521c2c31980070bea2ac45048a3d28b62a4c3c2845f08ae1f9c4b9897112f625f458089210fde42cc221403f82e200fc0c5417195b254a456b403f8e1605c456d8a7f152247ec1e4803e82e31c2c3c392e912e200fc5d79527272e2a0209cc0070f9e17d43d187090f4e0f743e787a7078e04e401fc171155a280451a8ad7159629f45ed832d007d05c60b8818b959a2b3c86b8c3c82e318cc0b88aaf15b629fc6d4832d1316262444c88830b120d520b8c6330f0e36344b9897112f631045d789211b52405c5588a09150247cc83f41679562095c5674137826e04f600387cf1a0504e6a2f8139027a36a48fd898b183e2b3209ecc3d15ad04e6a2f872f1bae2b5a09bc0070f9e17d40f5837b11de50643d385970b3a1c241e392ad01922d348bc85eb26ee0ec41d991690b923ebc3528fab0ca204dc1038205049e46dc94190410e5e18cc5c88a6c826f04f409b813915ae418c92e413d959a2f6c53c41398fce18cc64a8ada826f44a486b835b110a310459589730cc61e148784133925a47c2085c22f0d0103e635d925681ef2f0c5454083802a0044009892280fb2264657838480f71d5c3e240498c8a4f9201fd1f316e500f635f8d9c801b11142584007801a5b94003402d955a2aa4ad289411331001e016800d0092062c024802d00fa001c01e800d229a2a4401f8aaf00f62e84a428117037a142c52a8f1b041254e453f407b952201ec126914d007e2abc1f5808324c23cc453f81f104ca2952041ca9107d6120c03d8ad3229a00fc5578acd0c62020c3958693127a2e2c6d38aa103e2127c52a8209286d020e8a68e991e3501ee07c914c809300b4003800d021601f40068007007a45347748f1b0eba1cac56b802d00922b34322878100f62e8408b968e80f719147748f1b007e1a8425384ad0bce2d7c9f281671255012601f8aaf1e4a2a840f884a72d1e2e82016c07d007e2abc003803d001a020c56b80f7281200b40b8813317422b4c07e86390e5a012427d85050aae4ab4b0d88fd1e3638040b5811507d20ad40c88a54809350240998ad302e216ec5d0808f0bda38ec024816b01423c6c3bf90b7026e04e4b498aa10cee358c92a8a6a805b001ca04800d007a01f4041803f229a2cb403d8169275a25442f68ba10b76572c7688117005903de0418ad7159a18cc01f8aaf01ee2e848b6813d15a65a24b2d8aa0827b453409e968e83230f6453f832d1aba421441840f781062b5c319803f155e03dc569807b2d12128c55040f7895e45b48a6407d80fa001c00680f70217400488640f7821601f4003800d011e05c407b8b2d216d03de003800d00fa042c0b88ba1007a502409980f7022a570a0b8c55b0aa638ec78d4133895e1d549f0410b80fa2bcc03e8007001a023c01e810b2002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4400a80312702234400391270bf2466c83487b08063004c00880150082018c954895d09ea172c2e79657264615c427080df09f200c435f88eb117640b422e849d1dea40fc041833f11aa072c0d088e3175e429c89340df8026005400892a901bd138627a801300220054954879501bf138427a85cb0022004c00a92a90082018c60380310d661d2c39580de89f3004c00a80112552138227ac0150022004c7e744e989ce449a18bc3170eee49da273c007145513860c48a2a89bb450c1fb842508520b0c62b85710c56354431644d9891a3cf463644d78bea07ba258c4b10985134e1f491e089a316e40df8e3c899b0c8410b83f718460cb46f3898b263608e4496888310960f4c1ea91e506ae18d458844c39546160c5e080fb153112c60038a98893b11742b88c3723e1109e2b893ab207e237c46c87ef12b247843d7908e880b0fc460c840508064b844058d0507961c5c84584268933129c6fa91a10aa23b2224ac6452062124e7e986b089231dfc1ed915d0eb60f0c38e86f31eed007619a801d14c2416455b401d866a391c00e905914a1123e55e848194ae289c54944599452001c51e444fa0ba263a221c7352af217e43bb8e4a887b40c42568c4b0c8a1adc50781f304de11e2128c3cd04a110ee76986fe886b18a40ea8a4c885f52f42078ebb2951103e328940d0e3e022c8ee43e5950e0eee2fc83bb19550f7e6558de31abd0eee4c5888f12020eea1ecd4692aae021ca4a9476879f01140ea8835111e23640959365098e40fc8b880ff085e3ffa1ddcf4f1d190ede2fc8c651706469a1d8d0fb000e090a1b6c3c3077a06e4995434f87ee498a188c9fb15650c1e07885988487090c55342d7a75e3fba162c32d05ad08d645f88c71016017c2a382c483df308c1fb9504817f0c441b683f9069e1f342e3879d03de0c1c0288bbb26723b7c8c7835f046a0c2421f84af08f601bc03880f317aa02fc30d808d064e321c14443a79b66379a184c5c1061216ea11ac26f046a11ec9b88f8e846b01bc03880f3002e08d2188c36d07f20d3c3e685c703de0c1c0288bbb267211dc2378edf06222d942e08559074e08ac110807301ce3f3a1d3c46f0c8a3ff4340909517ee1c9c1af80e726d6186c7e7934f011a0c9a188c8fd1fca088413e824f011a3ff43af93cc83df0db41fc81ef267211d418843a185c6295c5408a9303aa345c615946285c752b4658898b111e0e820f7c1ef26710b5e1e490bb1a2d07be1b683f90b8e2eec191834f0f9a119c23883a716ee2d9424184a30bea0ec430d841303760b5ca0f82d305c6308ca56898b1322377c3f783b90d2607ba171c44d159e2b5456c8f1d1f7d0b5e1918b7709461f345b284830762186c0dd841308e2119c2e3859901920b5c169d2ad05a60efa16bcb650bea0c8c5bb8483076e36cc5b281bb15022a4c93182e307920b5ca2487e9115d0ec62fa832308e21f342e3859906be182c0649169212a0ec46d983b715022a4c93183c921760b5a1dbd4ef131626446ef87ef07724ebc0f783b71ce629e21dcca8b18da2a321dbd4ef1316220c6d9907c8763343c9568c252c090e9e1b683f90b8e2eec1918467073248f426783a700da3b7c5ea931d11fa3f940468327269e1ea43c086551e010e9e1cc8bd50b8e03cc2cc43a19b6644ba1ccc5c7061306fc184438195022a4c931946318560b5a191c5c706450db61a786c50d921afc1b693d506ff1f342e3837f26723b7c226831b01da039407e80730a6611ac7e7839907022b3c5518ad515b215c478e870b1ad2363a1ccc1ed1a010e061c094ad111e3a1a1c0d4ad074e0e845eb895486ff1f342e383810b8216ec07e8115022e17d41bf8399295a47f44c5898d111e396c1d383a1874220e21d3ce6914e10e8673491e687332b3c551839915a90dfe0368af506fe0e7613c859686ff01b457a8fdb0c361554a6d837e873315c456c8f1d0e161dac4ac892d1f76113499c438180e2481499c437f9aaa53447e7436da6721afc364831186220c6a1afd17b0b310c6e2e3831a869f171c6ca902725761afc191c59706220c6e9108b648623171c184808f037e322491e43099fca1662183d335172602ec2cc43038e2a46ea180c4b902ce2b3c4968ab111b223d451e8a09139e15c4264830121be2da438a87170eee56ac9578590860323d44968a3d1412273c10b821104320c0433087772b5616447fd92ae8603220c47a8a3d1412273c38487152c3e42743d487f5078e1d14023420984122b1a17ec189158d0bbe6ef8901111e1bf2171c5d108ce1e049a68a8106562a4c93183c905ae22bc44184cc85af0f248c48fb51eda295a169c3471c350b360eb8a928583121c2458ae8856f10bc24b42b38c822262154d3b51ab235e214cc6bf0f310a4e70f8aee850b2ac4b5685428503435c841427f9d76143a13acab121f61642131c4a108d213aa12cc07317ee3c3212bc77f0895093630b80070c39016e003805a848715dc559422786661a8a005c0f10b322b1c11395e101e201bc00592350f260dca113d34d08de5782111c777062d087e05b86450d6e335c11387811caa4d347ea844515d6083e2f291790869083608a9367275a1ad2104c141258e06220a0cac707220e5407d8ba280cf019c3e784070281019e0ea81070b422b5403385d1232e165c2cc8acf089a) (ReplayFast.packedGroup 6 0x3a022fbc6b718a117b61a38086834f16840d345e98036194481945e18cea1672115c6590daa1eec323867f08ee16645ca916280e7191c2ee867f0d0211dc237822b044201cc04380e70b31177632c86d50f75176692085570e01089e75386b1206651d466841518f1225cc6208bbf01b21c5c1138cc519161dec0a8422781b22c6432f822706b6061494d44558e6e58343b543758faa115458a42d3958e160c54082d30d7e0e445dd8067154601442b88e070702179ca4996ed090612b49d6934d1caa0dd4317820700922a8c2c18acf02ce26a426043818c0e182c2d98b0725e60042169c3b1157a0284169432781f20e441168727051e0bfc19342d3891e06cc7f942a985fa2af40338aa30ae20e542ea879d17f22b3c2cb8ad50c62123422684c111ae30d46fd8ac680cf1b242ee8ab1017e174415489d700ce0134a2b808f24ce165a033c5dd15620aa44eb85d9017e2af452b8ac700ce06d2154c5d91502177455885d1017e2af41ca8a57020e0e042cb859908e2119c064916905520fa416945dd8b0605042c185d9158e062407d89d5174517662ec93ed156117661c88f15157a160c2bb85d91fe602dc4ea81b28bb30e4478a8abd0aee160c17e89d51e2a028424745b99e2a01422d7c48717c5105e7578a4c878703640ea89f5145226ec2ff85fd0e6a0fdc19690bd07aa0f4c1e1858f11f62efc3f7891b18ae5c0a1e1d2331a8d06e61e183bd0372105a2d5cc610b4e103420580108b4f31843e492cf0b47184c008459582060f54970441594e2105453a457581ce021a2b6c189158115861968dee8ab72b54536952f152515469b4808d160d150e23a8ade89a3170426885ba845f1a0433f822f08ee01ca28cd20f002114567128e3c8a0b1934048874d1c1913ee35696931d9113e62e185bf094e178227ac64d00224a1c947408b8efe0d041a1955a81132afc3f38ac2810f021c0458089002105460c2815089df142430385e489d32af40038ab289cf2a346af8a5089c3001c5624491a6723b7c3c0918f08f7533ca0085ea88270cd454343078e563e4a0d8c1b10e0d0b5608183f5070d0b4601a8037275107d635f8a1283cf219c6618dbb1f0a13120b7c7650855057e8c38a6281bf2ad476b8a8a817750f43e3855d0f9102861ee833f1a261f3405080170032079c344815f01be02ec07481f506e6439403087910f2601c42cd8cf508f605949338091082d02ee0af80df1a26079c34480f501421f340b7833f07ba0c1cb7680bb0e3a1e041688417011e3dec9ee85bf0b96370a112c45d148d057e19f80a1002e328c16a815f04490b5619f83dd07860b54a6241e781ea0cfc3c081e70c8a2b020f3c1e7067e02843c080f5002e05bc1ee81f5060e5bb41e182d5298a193456042d585aa3202183c0a1002e0cfc1ee90e500e227da0fac0df014203d468987cd067e0f7470585c7017e104c452841707860244060937883cf03d455981e70142344c19f83dd01d20dcc3c9859883cf05bc68987cd03ea03d60508019002e344c3e680fb165a4ddc6548c032129037e0508017067e0f745ff80bd1f824392050c16f067e0f7464080a103ce037c1b980f52dda3c041e186f30f010b4655981f5958e2a9c50b8a4c81bf344c0f380a1147e32043e6833f07ba0e4406f953300de01b4248878081bf0cfc1ee82df114a08cc79183c306da037c00d81f9037201bc78084170e0e024428641e783ce3204393871b07ba0cfc050816f2dda2d14a6241e7867e32046a786730f0102866408d1307ba02845fb872501e2079c6a787930cfa167a050c0a119020b440fa8c81060e1ca42998596860f0c1c57a41f59a260b3c0b7833f07ba1e4c3c785d106e2079c02881f5114a1c8415a830505190b4668980a119021f3419f83dd1e460f0c0dc82d106e6079c992852d0a66179499c8faf082d11265288d9315390b4619f83c30f26165c2cc85330eb5028664087091a261f340b7833f07ba01c4036872305aa1c9c9a581e71e460f0c06f804f0f221e4c0b480a10b2e105c3c09371012218bc38f926709de34fc5b284830bea1124600416f87ba1e9c19f83dd07260dcc075927d147e038c06f837103ea0b443e6816f011a0ad457a8c8082df0cfc0b7871d082e304a06fc33f07ba037a136caa71b362aca06fd2c51e4502562e384a70d7a3a94041cfe909dd018e7a58aa880831dec3bb8b030f5e2c12018c71b0c8e465200ac6bb0c8a1ac2008c01109d1004e5fb87270e360f847a04011802202541fb803117664532008c3f700c625c45d780df002247a40414011802a004c00880410c9a502a0d0c7212c0d037e3d680df002a004c008872b0d361d7c5778dfd11c617d45a588d081bf1eb400980150022301a031c0310f0a453201dc2410f66351c4c587791bd900c627380632cae004c0088015224e00ec04a87350022004c00a80632cae00ec018809480771af4603403180624e0489385f900c6595c3d8898b125a00ec6ef80de807700c49c08013002a0044020803b0eee15dc4ae88d10ba213bc36188eb1bf6165a06fc031270209b42fc80630026004400a88bd11521ec45fa898b120216b46e5965700624e0400980150022010401d86312cce1b0c27785d718ea4c8a031c0312702018c04a84e70886449a031c0130022005403188e70d7e139c60340638026)) (q (ReplayFast.packedGroup 6 0x2964540912b07ee00ea12dc735065a0fdc6a3824114c5080619683f72635066e3a887530021047e36e8a788237130c54a40c38282191c38d81bd0d6e030c0c4811b20a61f343c7803183361c6c323811f0062487c37f419b8b7617040df86150c36155437f411b818606f40508eed0f9a1e3c0cd8ca30b7617041a19332818706f438d905319461f3499c86b70c8e11bc18d80c32552080408d87050e02023450541bd82823ff40de81fb0b8e328c12cc1f70bbe16620fdc6470e3619fc7fe8f31291e02848c941bd8c8e09620a0c6c507f2050432481fb037a096638d8ffd0cfe11b4220861683f7006c00c85cb093e16ec2e081bf065106f605f832703122a9c05f86c507f20c9c0c481410c9201445b08ac1085a2b0c0de877b149a29dc54c89bb13ea28a406c85710e5a07540fd85ef0be2096441b8885123e35746f7862b01fa081c2fa8bb90d05096639686391cb624ec4a392e300d62c4c2458d0511c2421c0f48d2a83f707542b88e81189a247448f883525c612f409641bd8d8a0fe405f832703120504324805116c22b0c56081bd14ee29340ea80d9153216443968571089a19fc384876b12b220d46ef812d097a38420decbbf123623ec41d88f71cb61b141fc80bf064e06240a0864900a22d845618ac1137627d45148a4d153229dc3968d5d03aa15c4740919f0c56460c97185f10a8a06a49704141837a050436280bf0c8e3ff413796b31e2a55bc79841bd82820c9c36282cf0f5a06f46e78f1504de0964208830b2d7a0d1432581fb164206e212cc1411e2a09bc6e786c504b6192c0fd81fd04b234f4340425b82823c5413986c507f2172c04184a3017e0c9c0c4825b010e09ec046830527e6186cb7841bd8d8a02fc0de82058c964f620dec7ad05c61b141fc8051064e081405f8c6f040e0aac0de42e3864e08140a080bf03121b141fc826f16be192c12d96bd010e024404683050966186c2e1949301fa4fcc1d042cf864e050405f81890d8a056c56387cd0f3209bc5af864b04b65af44d04259864e081405f86c507f2192c1108ffd04b22d7a0a0c6c507f20c9c1028141037a02fc0c48a77149a075406c82c515110aae0c494ad1962262c441856084f70c9c10280bf03121b141fc8f150b960964323871b1ffa19fc13d970b08e63b4c0414259817e373c3e6834f02b606242e582e31586577407e898b132217046ef87ef090619c4a1942058d8a0fe45b083910b7106f605f832703122a9a0a0c0bf064e062436283f90282191c9508aa7017e06240508ac30f9a29dc4dd89f5145229345608ac70e5a06f42ff85fd078617bc2f892e1040a12c48cf8d2912a908162fa90ed01fa35746ac8e68837b2b1c560872d149a03640ea8a29137609748fe84171302262c4c685ef0be215c441a8e5b025a012c035908882b7373c3e68066828302fc19381890d8a55bc043834504420814ab58ffd0d062d7c3408291059e0aac6e78f150b96096423987090f420a243e681410a22133c26d8759295a056c008855f0bea47f44c48943158238a4561415b82b63dec1df81bd0b790c9e05f8645064e55bc26e808727b614d61278b7e89bb0c9c2d580a1017e1b1432283f9003612b47d184d10d62393c29a84dc8b571f342d545358c8a183c38d846d19ba2c7c29a44dd8ec61d7c0478e8e864f191436283f9017e137435890311c9e2d5c26880511e620c9c3b185c31db62cdc04344dd817e1b141fc84a70c8a12b45af8207045a1da473287951b661cac26e86131bde29bc1f5879b000e5b9c3728aee8f3736cc6f78a768c27290c6858a4489bb129c4438c3128ba310445689210f2a184c50c89e51506291454481d5000e137454946138f2a1cac3cd8b5d0f9a184c3e483e9000e29dc62088ad231229323cdc87f175e0d3c57796e68f2b29cc54283c9038e311c7634769894e02fc32286c5095a2d7c116820727b6021c1fc823704de0a647ce85b30f9a1e0419580c50bce1da46208aa70ac329342b08a768efb5b9c5494769911a4b445634763a78a56123b0c343275a124a39bc9c11d62070405d824c864b011422e8bcf18622e2c2c881cf064a4e4a393c34f150e292c53a96cf18451c0e1a78a77154e099454446fd87e22a2237cc0c7010d02de05b85eb0bce1554287864f1db51bde8968a788deb1f1c0e087c48de72a4c1978a80871b2a9c53b8abf149a2a641c68a628dd30e441b944d18b961af42538aed0aba1342372c781065626443f7898f12422a0453989a713c228540ba860d1a92290c11b81d516fe137453846dd94e247c453946d988de1a12112c22514911b365458a83084e296a249c4930d5918260ea86088c470d0431146a7871e57aa352c00722391a8e52786bd142e2ad42e584a71836013c041444f889e3ee2350ca7514ee17e40038a808d3723744454697800e29da34ac051064f19141934083810616ea348c01b0c965c3a347c3eb15111a2e1908a628cef5c2c75d924081f3191411680f917ee1e84af546758d8a3672336c64b046119ae1a08343010d042e393810a8cd3120c00a465b8c8a41c43cc83972192125423c84ab28e918fe3e487c72d2218f62ae824c8c470cfc1a18f610882021a30ccab1150a0fc47a48a4923c2297c1c88f152e81185e32389952e150a4e149908e8c1f1adc4ca8f308c1b1afc1fc4609a50a) (ReplayFast.packedGroup 6 0x1c07d834f038e07645b8811a83b31df4558411ba1b6308c4c6898f1cb6248408d90651799071e1a78db304425b8c611898b1322240442587ef290615dc0e34161800e027c07d806f21b6037c00c84f31cda5adc28785550aa6179c06085c3069e0584b7183c70f521c240da81a7a18203cc5564161813e062400380fb069e5b8cacb81a70d7e1acc11b85f9074d01be06f809f0312001c07d86451caa1e0406285eb0bce02dc84a806f0bed048606f8019013e062409086b70c8a4c9c33c879904fe05841cb41218f461e9c1708c29013e062400380fb03b65ce4394803d22f214cc29881d921ba04820ecc09f0312001c07d81db007a1e8c3d382e12e7217ac0a78c290bea1c241e381d884430ec4247420593162624496887d1e060a8a0ecc131034607640ffcad914ae2a8c567849d14d9076609892731845068e55895a51e223bea098ca8f150a29145458a5b093a2a0a090d00b0c39037e04f81890262037c00380fb2a6a027c0c481210d6e04c406f81a31c4a17920d1c09f0312037c09081a3003604c40b0804f00de1adc2b981d90f0237d40fb8b5e83b3037c2f280df22f209320d1c6b70262021c8bc85e50a2a3894256824c82c3027c0c486b7064e45e42f28e250499052e35b801b040a088413e824f16ae2b7c40884cf0ebe0bfc144412181be0484780944c8263193c3288086825f01bc780960a8243037c04f8189000e03eca98812113ce021a090c0df000e027c07d9531218d03d67e585e481e72ae450b8a5281bf001c04f818901e6037c27f808701ea1ea407d81211ded03ce07a809f03121adc35f800701e6582c27f80870243022c5a340f5813e0624003852d01be1afc35b87291e020b843d38791222a03ce04f800701f6565a06fc0df297a103c13f40e7895a3e8a06fc5570ebe5adc046871f250d027e0038583013e3b5406f8597267216742ea878f0ba2533c27980f50f521c240798bf701e2039c87f85f51f5e5614217812115b2334c551826915a90486a5691fd1312263c4a18921179a398c22440f3813e037c2ce94cf01ea1ea429685970baa04848b480f30261048606f85970ba21754028809f1daa1e3c07a87a90b3a533c296872905be1e4c16d828f0e1213cc99c8007195249b47cc8329069e34fcacd90c106d503d606f85970baa1744028809f0b3a533c76a87930f1e4ce400387a101c21a1c07a8ca92c160d9427f8781010e07fc5a3828b2b36508469f852f09b237da07ad4cf22d204c477b80f3a4fe598a070c19305ba0dbc1f340df813e3b54003954d27de166476f814f0baa1e3c3c985d100a2037c23b80f301c248d40c6944507ce0b7416c828f01e9038600393ef01e611bc028814f2a9a1ea40708bf70cfa1e040b08379185e51140fe828b01eb566c98994ad1935037e04f954d0b3217449f7918f22f2179456e809f2a9a16642e8918f0bca3b5476f9179049a157400385f527de17543c9878f029e11342c18e250c5e03849b887a9078e3bdc9f1820701be2b645478ab907be294a06fc007069e037c5498cd30902295c7f0810708a6226a06fcc23131221f407a80df1fc22a2a07ac98b125a1c2c33340f388de11dc32290330cae1e040fe8161185d027e07a800701e629f456c81210baa165c2cc80c901da0d1c565809f017e29a410b83f7065a2f4487c409f81ea03cc09085d50b2e1664076834715960394226800715b22ae42fc809f283e47f4568898b09b224b43308a9f0e12277c95c409f824217542cb93ef02d2166407280f3000e55c404f8087292a10fc7d795950a290486079800715b203d40d196b10b8e174455c90630bf2375431540f381ea001c09085c70baa04bc2ce90ff22d23ebc93f861d1d32052c079931d026201b41e094090569052e00b830a826303cc98e96aa825f0c1409085d10f1e17542e38343000e11349f7816302d605a41a3918f0bca17d47d7824d2b0a156409891fd131e24840974131aae23e8c043412f889247ec45a4121868603d400385970b3211349f7816302d245a40ec83470296048409780bf1e72463c2f285f5285104be69f870b146e0fdc6c78c772bb904862cc80f50b2e4fbc8b4812f026203f40038305068605ac0b4816303b20d1c0a5812126be46ac1bf84d72855048653c925114b202fc09094448297165c9f78163068e05a418281d90b3203d48b4816b0686001cab8949507b217d43278467087e14543c886bf00a6052c07e81ef14b2494453c434381ea001c54083430b2e16649f7816302d645a41a38acf074229b413d93c315463c742338ad52ae2021a1d0c0bf072a4b1c1544343800e0c142c185c70baa1e3c2e88cd314ae2a8c0ea83a115aa55c41a143a1800e15c407a82691f3e1c24385893d0f522b3c49092ad0c5611dc2fa90fe86d72b6455c8ad1153e418ca5685f92402180a090c1211e710d1e23b8bf725710d0e18580870c9e1e04194843f28d23b0c8bc85148653021c32780070b3a13ec222847a8617001c0b58347165a49fc7d7861d1d320f12182ca3f268a1e9c2ea92ad06d64cda171c395053101ee3e48c5f00f6103400842cf8c5638b463a42ab8f9a269214fca63014229dc14f8abf1c9a24cc3f787cd055629349e1872b09a61f1a155ca63014229dc8648a9904f64a8455f427b86421c2c36d8e4c84df4344526403b8d12))) (q (q (ReplayFast.packedGroup 6 0x86c0ef8f610f021404335434984ba011436981e6840729145418a8b08ba331406680c929be160c3c2897d0fde1e0c151834b135628644f2862f0c6e18d4318916f151a0c0c86f820706920f1c91a851314464e3c18f820286931ea41bc8377190a19ac25682570dda24421a0ca450b0650b466280cd29be0d2c12e89ab1432582c289834116d253840f28d96868326ac50c89e522de3414181831f1ecd03de542878512e630d4151864d15162a1454180f7068e0d0477643478c9a2a2c3bb87810cc22a243358709005d0d0666280c90682081c86f87090f020d8c3d44341871e35841bc83410cd61e8491a83e30a023d8207bc44d08ba03da1a2c5cb1836013c35e84a701050d0e38b83d30432491a015c5ff005618a2194c5ff1b410c7619980d306ad0c2e3bb877b21190c1e0c58a92860b444c331866104220dd217fc7170e2a1d94693817d162d02e61908d2702fa02e440583031d7d0b7e0df9390853f001c14f42dd8f5a1c9a16dc57d06c10b4e3188454855b006c27a428b8c665a22142c165252505ae3a58dd881d3001c807408781d2021a0b2c165010d0396072808681c7038c043411d82d6021a05ec0bd010d029e05380868033006408e4281894617342de427f94ee284c544427d94c63624560403b807629ea134ce551f52021a11fd58f216906c6284874d03623a9a042d305010908865498a8308862a1a10fc3450bd90216008874d010900fe25385cd007e16ea107c5850cc10816295865683ff0cb4318831c838f0e4c77141a38fa611d45fb80ed0b3d052e2ea8017029316640768c3e82730cb410b8d86826719343a589c11d621cdc37a840b0a3209342aa8b5a825f2e3478b86b70c8a43442ea8c5d0cb64144113411f8d7a43d40458115822a4d9a08dc5cf196503ee00d84ad092903ce35e84a7060e316a06fc1c116a903460c4809f002e13bc3688010818b074c31540c18baa0e54963409f8b9e045c4da408b89a2316a037c3410ec1012654b8ab52afe2ae2016c175018e51f200bc017005a027c0c4800701f60124306806f0d6e19149b585b72b7e2d7c0fb847880df001c04f80fb002e01240c4860d005a01bc060808b00c6068c54240c1869e24a461a8baf12ae0a0438591e9016f40bc536408b869e0a8c92781c70e5e47c4134406f802e00b404f818900921834029800701f60d3c2e78ad9151e2b2c5348aad153e0304149845d21f2565c39d873d186a2efc43e8393025e01bc2c880c9252e0532037ca8f138e28d450087770af215ec33086650e121c5c38a820b0f521f641e391d31fc5012600b802d013e001c07d834f00de022c024942d0242262c49680c50aee02dc55c40c580c6068a05bc57705590126003809f01f6005c016806f01160d3c06280b7013e005c0168189009201bc00380fb01160d3c06280c10d7e037c4df89f9145a2aa454d8281156a50942b883b70d36262c4c4901d089e120c242810f021a24b443e862f0c8217c42f78ec901a2047c0479315025e522206fc34f0c66401409040c5940228d44e38a8f15962ab454f9063298e2ae42fc83b708ba262c4c4901d089e121447a890110fa17c42f785910b5a452470e40c182920cd405bca85151655fc541408b95b22a4c1d88335011501be00b809f031201241718395000e03ec07c864502961e041a480c50bd639b405b4049800e005c016809f031203ec1a7806f01821adc32280c702ea1a442498e5500921114255820e818f2a3c52d8a830e5e41a48f440c1869e03045478a8b2746296a060c0c121ae09a454d40c1850a0d3c09081c70182262c0998a68818304840e3898d1322396c3f7832105263a6c406406f800e005c016809f01f62b6454983b1066a01bc045cacf02ce4fe2037c00701f651f40c486b70c8a087c348948f092617942ac9474805b027c0c4800701f63d247b6834f1b6600b4acb948102ea19645378a5b13562794543947d2a420484397898d13220c842fc84bb1cb61fbc312402d813e062435e8aed04ee04e200bc09f0312001c07d80df0032046c045834f002e0e4401680671e2a01bc0a780bd03fe0f1c374406f800e027c07d818901be01bc08d801901160d3c00b802d00ce0e4478a812113221fbc4c5888f018217ac06384f3019203cc9b741ff8242262443e8f03034f2a14098ca45142e2a1a079c34f0c32069c38580f2824347a4a63402d813e062408d801726820e4435f80c1000e03ec06f806f0032022c72a834b00a2176c1c085e50bce170c279814f017a120c35486e9051a0f1c189834f005a0b4c558402d8242018c788802c8243081495288d923d23b2a00bc09f0312037c090806f0236001c00c808b1caa18bc00b80fb03fe1e3c3c989e3299e5bb42f385f50aaa143c29687a9078e08840b08131184626443f783ad2a163c6411f4221809e0d3c13b85670442120c13e828483ff013c003809f01f60d3c317818903fe1af413b887109060a1413e8abd03670ec40d9427d8d4603cc1db93a314c107fe0988161069e071c14281ff21ae09a61498a6483ff08fc0ec957f14d1076622e8426838f2a6c54f93a314b9030604f818901be01bc08d800701f603f406085eb0bce338c29485f51f9a453c2da9341220604c40b09727184505860ff8ab0823701bc06f81610bd6179406280c10f0218bc2fa809f0312) (ReplayFast.packedGroup 6 0x5c2c33f94eb040907ce0c880c114b60c8407b8a6f28f608041e3814b151103de9f880f7072201840bfca4503aa296c068819106420d64543809515060114740891d124a20d463c87ef0256327c6dd40f78322275c5418571148a034407b8a5b0d7e4d042e38a8703162a4c75e85f9123a24644808baf1fba549c21084830c9a34da07bca45031606444eb8a83152615c40c88689135627941a783bb23c203dc1e788ae81a3062c5498a8901a22a1476a817f0f42052c52280170e36064432682d90776296c54382a3092105fe0688a850322062c549817f03e62a2400b864d0a4a144c3d4960b078e29bc1a782d914b60c84953896d151608dc35b919706a306f411342d99526064406082d882ff06440b9817f030a060c54480170c9a2bd43c0802f065619ac1a78a6f2176109211ac5d1203107ce0688a8503e62a0c11a8a4505460d4452d42a3948a064412e804f012a0f9211ac19101a22a143d680c11e92296c5378db3069e0c8411a82a30ad21cec72e8c18854706440688a850182296c19089ab143227941518429084618841e98b1515ce08f46f342a3915e223c968823d054508d60c88d27115e223c8978d2f01fa2dc454341f381a22a140c8857101ee0e0411a80c10baa0dbc1bf8191097213943978a8f0c9a15c452d8ebf0e121cf439589ab143227941b58ae715162c5435b903d1cca1a0415c839303e608c21b7c4b90322034454282350182296c19089250fde0dba11ac38101a22a1407b8a45046a0d4605f83e4846b15c425c89ab1432279452d84e51d7e011439e8351124a237c1bf84c706d608d42324351808a0c840ea883b10d61fbc0968c0f108e3bfc1a887ec8703034454280f70ae226ac50c89e512b2257c4b088d912421fbc1bf92e1070229140ea862b0bea17e45439339247a1134892438189720dbe0c880d1150a03042ea87ad069e031c21183c7029103de25c873b01ee13944aa873b0bfa1fc2098c73b0bfa12e4ab284e481ef17f42b88191018202fc5228a8703aa18049cd40d1832226ac50c89e50b0617bc2f88a89000e005c5498131150615c41b18a8b01ee24a44988c35125a24844ab836f150e0dfc1b591430e76075427280d114890dfe2ff8cf086d715c49708c0d0eea1cf41b5436f97ca15c42fc8601234e180c31584b50e7a07341b5c80b06050d8e35b8f308263064400b864d000e2a4c2c189ab143227941b18a8b01162a1ca1685f902623d247b68a6f099a296a098c0071526064400b864d0262022e35e808a86c7064435e80170c9a001c549858322c61fe493083c706c60c9c7b681a686c729bc10380071526296c1908200844319ac3c041e7808a191443381e720ae303a0c8c22103210d863618c70862f005c544427988ea554c2b98c710d0e01c43364221844209e45468361232e296c1208a8327e22914022831703aa36ec543886907563b7a1b0ca8d0442296c537818b1b162a4a110c221017e2a1a110c221072a29141acc3bb060d088613c86c517e22a1c13c8983031616841108a8c86af1924043427983162a4c54687351512064454686f104f20b6605f83e514890a3eb85810084f306241a4804d8baa53ac1ca80170296165c2cc955115ea03841f3827905b23ff4147804d231d0d269f88188864b0844185923e8547202c48485f283631524176880a82e3117438b831f1c6e255c40640f795122a0c54589ab143206c453780f715220a8c86f82190bde4efc5458a6f15060a8c86f8219135628642f7909d02e10a8e54589ab14321c5438b85f1213a0c0c0b8c7f502e103de0d88a6f15062a2c22e89ab1432279407b82a30eee1dec84385870cc20c0c0c28b7285472a0c3c28979198606c45378a8b08ba26ac4f294df198a53d406982a32156198486f916f04321fcc1928047213d0a8e54587150e2e0c920d8ca890546160c0d88709005e11f407a41b185462a245418a8b08ba160c3308d8f21be1ddc54682070362006c0178fa90a1639d43918c850a0a45e412684ad04ad06c6335858308fa3bb40038a9315062a2c22e80f515ea1e841bb80c901d633145228a91284e1b320b8c58303120a8c3268a83151611744d589e514de0d2438487232156198452d916f0d7e1b440d88f5b0f0245e40b8850b014d0d265378a8305462a2c22e89ab13ca1ea41e383490cca1ddc3bc916f01a62f141ac4349878e29bc2c181890c9a2a0c2b8800715262a2c22e89ab14322794a3d82170da21e0419580a5069e1c0485e872b008e27243cf4325950628644d585711512001c5498b150fea34141518a8b08ba160c4f280f70f0a421c4bc8971198a330c5d78be5064a13245b486610e1200bc23e80f514de085cb1940f5ac165b5428180f4868319ac1bb43258c6218d468288c922de369c97580a92222126a101c717042a437a07bca8b150618dc5b4820b14b60844537858308ba19843c28979127607840c58a9318ce2a3407b870906822a0c3c28971175e25e449d82a3151611744d58a1913ca080c3bb857b068e2da45448a8d000e2a4c1dc8e170e6a319c3d981e105ea16ba101ca83148a1e144be87ef12e22c044bc893b12f61e0c1518a8b08ba0d2c4d58a1913ca394ca6f8cc504062da43308e310e121c5cb0587ed100e21541a48a8d064a086c0f081e51f2a0e24092816e869301c41a5864d0692)) (q (ReplayFast.packedGroup 6 0x303c8f0908f01520bd41058549220908ae2e3822b247a0e642e0422b94da295c55180452672120c5518a57089a131476f88df019220ec40a4223959e1adc1154095957a088c55e8107091a09046999279120e1de444a809484bf1c0438285570a190956395828d08761ab2129c25d002e0acc0408a990d860fdc1968d4704fa08dc32286b101e6120c1db8ab2826b129c24c8ec9026a3894140413b8d8611d45f8813b105d07060bf895e8273113413c408181020a3409c84e8835f2304231415f812202341268e6e8273005c1298081051a057c09c8ac71c260ec209cc72b02be06bc0408253054604e457f93c715fa1f342e881c10f32093404885591c4a489412f854f0ca2095413984eb200611fa09cc2a304a602040d7828d15b23fcc03390d714da18cc385813915023d2405084808547094c0d7828d02be1cac3229031094a2b1c13bcaff01be2bf2129c72b02be06bc0408277000e1e0c57f93c715fa1f342fa83e90382093404885370ab2389405d86b3206218bc32880a1046e095417185db04a61dec1c28893124209ee7678d931499094e2ed825315722ad451289b713e22a5c5258a750e1615c419681d50c56247448f8925125a223c72d87ef1f760e0c3ba898708b61652129c2531d9e15c40ea82ce84a7290c1969271264105fe02281d50ae230c45c5812d207e05860648d6c823f156457f4095918a2af2040c15f01021e643e682768103047c0bf81af051a057c395809504f60e440408a5704a6435c151816081034f1c3e68aff15fa1bd463085b3010109ee0af81af0e5609dc9e387cd15fe2bf42d585c70f46318406f83070ce6283a13bc28d056502560ad8c5b012a09da129c1410c8a312c8188a6d0d5e2a8c2418237008a15c42638b8f1b75047e0bf81af02be1cac073828d023e0e541c985cf002e4f1c5408aa314da09ec567864520621abc257843d04a6023444042538c3600445b2825317e505fe146817e835f0a341508007035d02560278094853f193c3288086851b005c146415f802e2b0c397815e851b1cbc561415f802e057c0d7cac1002e0a320afc0170d7a2a6439582b315fe0a7c3e686b70d7e17d400b815f1bfe298c55f93ab1499057e39582b3053e1f340d786bf0d6e005c53b802d0e562bf41f4801702be432c531415f805a005c457888302bd0c1e3e681da853f0acc39587cd0dea2bfc35f824d002e2b0c14f80ba848b2b0c54c8a63157e091455342d987924c6a159c017158d0a8e551870b14da0a8c13d8a808547171c551857114da046c52b8309008a120c26388d912b202da150cf1d15a90a363968ac282ff05fc56c40fb8d6e03ea13cc6b72045095e32687810cd601bc28584ad24be095a0b4c1690e3a179c2f58555002105a60b48b30846b11d436185d109e213b42a68278840b087c9b541fd8c960d5a092c33f19022fdc39280f122ba17843c0405b8f060e6c1cf878712e625c44be812518822c043f780071a160d3c0ba82d7040e58bc11b831328d60a8402d8286824b25cc620897116020e7c6d983c906aa25f43f794631a2e04945264071894e07f2032c0710e4a01920fec6450d721ac424981fd168907ce2fa8f2e835f1f143e3840b0261069e0ba8a3f005900ee3d6803a83471a74256822083231ce4756418b949a0364553417f800e2b0a098c6110b45020604086b2822b182c303801081ef378c65d40d182ea00b2063c3370565027e2e085bb022e045428a40618cba4b2a016c0f7150a03440c88689135628644f2802d0d6e1afc35e8a8b14b62a0c22e832102e201843bb87790c66163447888f711f62efc47a8b011cb61fbc48d908f1a4e37a42a48f73013e4872030c307032200b435e8a8301ee2a1435b8a8b01a205c435f8a5b135628644f2813100c2027e1fb88af12b2423c39e80b880c30fdc0c8802d0d7e1af406380f7150a2a0c35b8a8b08ba034449688f50cca16341a3947a805b00b452281f3013e00b452280f7032205fc2e590dd094e1f340418061009e09cc5bf864d002e1c0a0bfc02d013e062c52280d115063a0449287ef12322ebc48e88f501ee2a14549834f23d247845478a5b01860e4454590d314dd027e0168a4501ee03440c8879d0f321f34549834f03aa069c2e58a8300a23a0448e8919124a223c5d787ef23d247842148a8f14b60c4c326878125a60a32016c0d1032200b453785b718ba3d245438a830ae21f345498ebd130a2462016c17f065a03dc0c885cf0c1a1e5c3e68a93069e00b413b80f2805b06442e787970f9a0d3c306834b01ee2a140688a83005a19340de8a8b08ba2a2404f84ef1eb638f43a7924509061c040d787091b9905fe07b8a8501a22a1c0d185d7150608d42b88a8b08ba2a246d68007177e05fc54941a3840a1e741ca87970696068c11ac0f71e620c5a102c0f7285a2a1c1968a8501a206444d58a1913ca43247b687cd14b62a4c65585f9099a12ea0bfc91b1d7903de0bf80f7148a02fc0f9c359150d05fe07b804f02fd068e5418a8714b603440c883210f9a2a4c2b885f92a1a189c326891d123e31e472d858b09ca203411b872b0e12480c35a40f7832203dc11a87cd152607cc099c5d5034503de54181910182296c2ea80f714de081454987cd171a2a2c13d8a8f19d604ca102c5d5032203041fb80c70c9a07cc35b8ffd0e36) (q (ReplayFast.packedGroup 6 0x29b456a872b09e6129c10981150bc900fe2bd845715b2273c50481a7210e002442788e9007d06ce2b4819f8e623e0a01fc45715b218cc3858adb147a282495883fd1f8e1b9c399803f052a2b9c52b821b07de30820bfc4570f0a25e472d897312862efc38586331b1a0cec19e94a1001217c4474929b057a01ac3738731256105862c4828280b704d454987cf15b62a04a3e86f3079205fc558878712e631041aa80c902c21eac02d416195461f3c09a8a8128fa2b6c379817f15622a4c3c38973188205848298acf0daa0f241aa80c912fa1fbc7b789791986396c61a8a3d141216742b8844d09821e8c3848d8f1ece20e418c85472439058656c81350f9e2a04a3e8adb0de605fc5588a930792067c56792e902c22dca0cfd3eb158d05fe12e8a9307922b6c4e78a090f1225cc4bc8c411cb624ec685835501a605fc567819f15aa06cc8298ad905422b8c035908712b506ce56781e11626414c56c419f95260f244b98c4106aa034c4b88b0120a62b640d9819f03c20b5a0cfcb01139e28240d3819e836725f43f78c270632007c1f68733052e0bea0d3c7d5221647420cfc68904ba216c12582d682ff2a4c56d878912e631048588d0b186a28f44e78a090686084450f81530bde34148b792c282a72efc2718e36826b1f3c09a840715b104d63e78adb026a4a84567414d8efe0cac59c4135826a344c5404135865a1e1c4b98c4112e218cc1cf8a3d139e28244b18135015e4afa09ad2e90c661e1c4b88963086625ec49089791cb625cc4a18c410e16363410882190fbe002443a88c7026a04048498d1d08c104d68ea851719e504063198807100621d43ec843119e6266205bc5030e4255da036c6470202054c03680a584b21e02036c5c71daa191c1b085d500a200b4080970b0a0614242c180070f261e3cafa95490f02195c3d48faf065607dc052806d0e0208c43958551046e02dc0da81ea816f0d3c6f24045823a17acb27816880631934759401d8d86002c00e8031024202dc09a80450076298c25c8253029901166f986c30089053653983f7065a362c555864501e504d61cb8df2816f002c361801d0062048405b8aa715662b0c188869a816f00c47f9800b0d860074090828d0972308c4c689911cb61fbc05b813514be0fdc1908624826b298c1298a768243191c7fe871b12ee19fc2ec8704816f175c0188ff30d86002c611898b131e23d44808921154e2acc6d6844d0c4e5be48d340a38d862faa022c645026900c60d3801d8d86028400e9261002d007605097050d8600c4022862f0c8a002c146802d009e32c4560898b1bbe00742e58c49010500761218ff30039011611086c3014200c4b82804f0146002c14680448147172c24f8082808b0d3c090898d131e264472d89210fde01143458624808b3fcc21a40318c8e3ff438d970b0cfe490423984690122028c12f400b801600c436182b30c8e011434080b7014257d456340b794da002c01886c305660c8432380450d02081c33f84731502265401686f30455011601885dd056500c600580450ba22b3c05b8ad514da00c4540832103fd03d610f8780816f002c35e8031056619343c08175005a07b410f84a10925011601881d728f900c601882b300161af45928f790cd500c60058a6d0062295c050855b069e527a018cac72c820622005c0451502053452b8aa300622af453682b300162b3c9d58ff303662a8c5368acf275617d405b85e50e12463c07a400b8566011454080a1029a295c5518a6d0c8e1c6c09c800b045e05fc35b88930ab504e6159836305f901160a68031069601144cd8095958e28fc0c48363002d0116159819f0c8e29b40a68a5706962a8c022803103821c2409c88df10d6025435b82270d0208dc9644139829a295c5518031157a29b42b88c7f027240fa0e0c19f14da2a8c0a68a5700622af40e08b8b0ae231fc81f871b027304e456a41c1833e191c1a58aa312be2b1c41c871b0e56575c080419f954629b40a68a57159e085c0cf40b7954629b40e080b6833f303c0bf8868812b025456a414d829a4fc45408a6d0baa00c45518abd147a273c15985710642067c56a8241091a07fc56786470e3607ec3428101089a3fcc3a484c083f729b4190820712ee099c3808c790e562564847419f856605349f88175005a067c56341cf8b32165c07681bd95ea4aaa0cfc64d0baa53ac0a587810b2e2bd4abb8441043d0536558803102462a8c55e8a6d147a273c15982fd00a62b3c0b38ac7147e00b41a7947d0696046c2f785f1029a30d45df820304ea200c41180dd01523694448888f1cb622bc33d80b6829b2a8c5368a3d139e282444688ad11ae255c16b8da7016e423c11e848905fd046e6d688f111ee2efc5808cc3123636946d385a91bd1014e35b81fa8063014c0cf81cf1562046c54085cf14da0acc19086d5029a2b540ff8acf0f7606f41ce803083ff090410b81ff217d053653683210566046c540832d0b9e088c10b814d005a08ae1a782d8829b19342e78407294a07b4256923d199e124c0df879128a614640a689c501da2bd20e7c58305662b1c51f818904ae51f2018c1bd0d6e191c38d8030833f08ac5368a5703aa2ac45518045147a273c50482b30ae2030c5678167275640fc46b88df11b230d45df883b10d61fbc4ac8203039e3444096819f1b76) (ReplayFast.packedGroup 6 0x6e202ccde91531015e35f864d0e961ab408f8276804301540108033162d015602a811b1472016c50880571452005c9d08059141a0d240a585d5009a4ab43d08599039e0984072405980b228941dd845880b3015408d8a3900b6284405f807280af015408d80731471015622c805b1422046c51c809b00f201dc03a80590132015402b8167014a288404b8a15014228641f8809d144a050478a8b0b143a11748a090f70851027604c809d016e3e346324097814a025c51040a588b2016c508811b1472030405f8a0d0776289204bc16708b2026404e8097144a02dc31589250fde029204bc05b1422046c51c809700f201dc03a80590132015402b81411e2a18345858a1d141a117406c914117ce04b20b3c45900b6284408d8a390136025c04c8391072a285450683f7065a10a44578835111e3a3451280bf03a228820aac59d08ee11bc91a834082531b1c11683710efe332c33540b78bf2116202dc05b023628e202dc155143a01d403b805700f2015402c805b13a628a422c80170e6a04a41498a2d1432458c32380b72559055622c825d0f5a04a4516813da32e0072094c07500ee015c03c805500b2016c4e9873523624e7c4ac4073831228a202dc05b00e604a451c41399cee10a208ec46f19ed042e233859680e701cc08e8a15027228e402b807900b201dc02a807500b62e0412e809b012e0274085813d0c8a1ae450e878712f2396c4338cc304d608dc26391410906113434287090ede1cac9e8410b80ae01e402c807700aa01d402d8b81021604f603c807700ea016402a8057161647bc6318e4c82171914085413980b604a600b8a28823b046c51c805b0142286408e89610fde065208ec0812361046e3c4897d0fde58441fb845880e7081c039410b813602740398787040e25e43408e5b1e0d02961fb961080e71e1c5cd90f280b701cc516864d00b61c6c33f80a50216188c9b540a584ba016c0398a2d012a414c09e8120812b414c38d8ffd0c9a1f3408d812112ee025458680a5003a014a08dc64d0e3619fc7fe80a124c219da04ac71b1ffa19344bb87010e9e2174326871b0cfe1ac4265835080e7025451c809b0132046c0508a1900e610a41f8845880e7016c326809b012e22bc4588c791cb601ca08dc65904ba026c04e812910ce31e44588959221245fc3ba409580b6193404d80970f0e25e472d886700e746c42b2826a80b7016c51c805700b201d403b807900aa01cc585825d0136026404a8a150252218c434886718f2310449088b112b226f450c811b080d025602d8a390136025c04a823704d621a44338c79124222c44ac809b01323bb408dc7cd085246c480b87af0015025602d8a390d7a28743268097013a02544348c791716256426384830d6a1cac8d8409580b628e402b805900ea01dc03c805500e62c2c879811b164a1af4335811d1986247c3d387cd0f1e405c005809503d5047619f8a19143a193404b809d2282131c32f84830d6a072c005872b1df5046e35e8a1d0c9a025c04e8b25067e19ac1b28a1902364504263844d08ba120c51086b50896166c376878f0f45046e1e388df0fde46d202dc78712f2219c02d40958c9a025202dc07304ba04a4592805b0cd5025625686b50b760b7c2e0405b80b61c240178a2880b7026c04e805a80e71adc35c8a1d1472193404d8097013a1e2c4bc8e5b10ce330c87984c9040e1134783868480cf476c11d8c690a8e125a005c00b012a0acc08d807301824d04111865900ce2b1c2cb918f06bd01ce08d82b3012a002c08e8acf0d8a01ca08ec13902360acc04a800b0cb2019c5638597231e17942f595511f62058c5ad81bd023904e608d80bf0015046e04a82090015025604a82b302361e4c9d08ac6823704e400582b30da202542e88aa30baa295c0aa8a8103aa1afc028858319a64da411b8107158e4ea40da889312a64d1c490811a82ab002c09c86bf05661b4432680a10f0208bc5634139812a175409c8213150104e6563809505663bb43c785d10baa01442c18cd31f5a2b5415980a124c22b3c3188a9300160e4452b8c6f02aa357c10380c9111a167461a8f20823717d464b40958016019c11882270b9e02544578abd06962a8c558800b04ba273c5048a3d05520acc35f864d158e28fc54986f302721e041e493af159e059cadf90331a2e08dc7b7842311f2046c16b831f0bde224445b92e11986455a04acaa3012a0c02118ca81158e002c0c48a3f0d7e0acc32693050f0208be335822b8a1645e4156422794ae2ac406c81d5058a0b32109cad514ae273c51e85830b8e17446698aa303fe246445581d51a2e2a4c1598c970bea264c7f9420b8a16087a0ffc48d020e2c045f293a91a6648b4b1186ab2cd907ee1038ec683ef28144e58ae881bf389406f41eb8bf228920ebc00713e9070621990ee834f1e144b98bbf2262394cad5929a82ff48d41bb80c917b2164a0b0c471243105168bc824d0bc9016e3c28ba50ee900fe3e78adb00b600fc0a286590f0a25cc61a816102ce3bb4a3241618f9e016c1bd8ac6828b4c9c567403f807e2b1a09ac72b046e3a5a08ac6370676258a01fc05b069604d454987cf15b628f44e78a090d4a3bb41bd8acf15b22ac438586330f0a36344b9897912e230d44a1893b28ca05840bf8145076206cc01f81e103c6082c5898b590dce))))) (q (q (q (ReplayFast.packedGroup 6 0x2a64029829280df0074050802d0f5a0504531806f15320a4c040805327e2030a029c0810e6a014c560406f828204f200ec7ad14ee01bc0a08a63003a01ec6c58ac0803b050409d801c80f71914037814100f6298c53b8a99211e1e044b087ef233a00b407d821e80f7020439a8ac10d6e0482037c06f1582191435b807b0e5602047be871b04a901ee0378ac10f5a3fcc5598a7700f60254060824307ee0cb46fe8e491316120c4478cbd002902561dd8a4c80f701bc56087ad1fe6298c3d8898d1cb6423c54c801d046a04cc027406f94ee096c39a86890f5a3fcc55983bb1bfa29344c596ff28de240412182f4807701bc00583f700f60254560803b0e6a050433a87b30622541453b409580f62934037800b012a028e1dd8ab2812b1adc03d8a4d00de002c1fb80a315320c9c04a8a631586079c4c691e880f702ec03d8ac081773c5c037800b00771a2453183651b1600b4050803a80f701ec5c6406f80de037c3e287c9061e414c3ae92a1017501be5c6806f00f7173c097406f81be1f2403d802d26fe2e3435b864507d229340dd8ab30b8e2a9c1328a77072201bc3c041bb83aa0cd459494bb111e298c45786751a2e29da06fd053010209bc5c6937f0c8a1adc06f85f515861e0c4dd87c70b4e18f4559812f032e06ec4fd8a4d05b619d453b8e6b154e3b3c13d891d123e20d44808e5b0fb63f74244826085b7293435b864514c60e5ca5d802d18260da41ed8cd70a661a02137c5f520a62b0c560863901020d9c31f83e906d6298c16d925511562a648f0826e86d70d9c559905315861e0c3628f170cea1e5c526831114ee39ac73d8ecf154d0d9e8298081158618e40518a9924aa05045314365866a100413e43619f723fdc81d435f80be231a18dcedf26720324b04831a86b3238404943578136252c38c4351a436186a09dc0bf046a04ec027428f8e360a3a1a3c0870b31044e08986f8812302443c0894f1d4d0d065258d93152d02360468a74827704ec11a425184a2047a19ec5f50bca2b12127c24f0bd1019635d806481c30384342433bac4e2a0218cc4290586084a18bca771e462a22183c6390e6a579c3d8898b1312377c4a186930a823f12181c08106050c16078815486071cbc56b43018e7244e217fc4e12a350bf60e981cd1712024a17dc02d014229da17acac119da2a62177c4e7156d02160428a9685bf0f5468342db96d62c0472242d98296024a168c45d16d219841648282859f02dc04941ff83de29da0fbc98b0ef224e202ac05503fd069e02a81f6806700cc02a81a682a701540198152820301540198100832300cc02a8190859b00cc02a836a858b015401983048363015401981b08173015401980b884a301541284151806601540a842c180aa0c0a15fc05500660dd215ec03300aa0b02159c05500664872154c05500661012151c03300aa4a6a0d6c03300aa06b2150c0550066133214bc05505dd0a5602a803316f50a3602a85e2850701549c7428180aa0b6a09fc03300aa04fa13bc03309a909d60198055220909ae02a803309690986019805509bd097e0198d7484b3015471a42538066015429d424d8066407a125c05500661e7a11dc03300aa28ca118c03300aa4b82117c03327cd08a602a803307a1089e01980552515088e02a803307fd084e02a87ec841300cc02a8a2283d700cc1b341d78066442a0e8c033210d073e02a909c837b00cc88941b9806601543a141b5806646ba0cac03300aa401a004c033001105e601987d482cf00cc3ec414b80662c3a08fc03300aa2b9a08dc03300aa203a05bc0550066202a052c03300aa1f9204fc03300aa201204ec0550fc5026e02a880680bf015402f409980aa200a04bc0551629024e02a8d04811b0eec52140858776291a03fcddf1202588c7288a4e80f30cd454840778d821934042403980aa00cc43e833515de3ee4200903b25b610242a4900700fe02d4058887511323c0c1d482bf226500de1d183a902f2456a019c08d0066024c50240358d82129c2e6809e806700cc5f28079007227c2019c831012e27a403c89f100ee27f401b8035006627647a489e1065a0e24447898b03ae32ac5044039806a00e42d885f9011900ce01980351a21025e03c89f103ae282425c8035007217e4321408b87261adc07c8c5c80f301dc4fe8037006600d44fa80170c9a1e0419580790c1a27746dd8c33071101e603b89fd13ea005c326808b006600d44ec81d52036237c41d812a80ef01dc4f88079006e00e404b862f0c7218c450089f90e36026c34c872b01321cd450440998f8e1f14a288130812f025c04c9602812f580c04d89f9127a2e2c03b89f1012e01e4019803913c202746e7839113d22fbc88f89ec813b580c49f89dd10d600dc0198dba813724fc435809700f200dc019809913c219d46dd89dc812f28140468093806e00d45ef8d1480f301e45028037006a1e1c4bc89711276024a03cc09703ae01e44fc8a09006e00e4a538c68812f025c4f0407980f202360eb8a0880f301e404689dc813324fc44a82d0811b00dc01980390119025e01b80390f9a028450489e50e6a389c5774093960244d4b01408d8e6a1a6449f886b1b7501e603b814113e101de4fa80071412024c0038a090bf200d401c85b080eb1cfc1148437213501ce20683bf1e4e3ea40b2405b811a) (ReplayFast.packedGroup 6 0x29dc10b805307ee0c849d1820115860f1c32687a900f61c2415086210c3e56dc21440598016160c02a806f014200b4041824300b20d942e78f490b6e2a640d185710b7617d422740a380aa298c00e8abf27462b0a041c00b00de02840168401066a007455f8083158618cc80291e88107002c03780a1005a100419a8055003a2afc1b2864d01062a647a480f3149a2acc7f98a26810711742c688f111ee2ebc5808cc3036e28ea037c00b003a015455f8a6307ee014c9d18ac30c9a01bc03dc05514c629dc00e8abf042e0cb42c18243061603cc87c85cf071901be02a8a6314ee002c00e8abf04fe014c1fb93a31586193410b832d13760a845e385f51fe629342e78e6101e90166526805514c6007455f83f123c222ac5d781d915320d1484c405580f6002c02c8a991eda293403786bf00aa2a9c50b8ab30b963c5425385c1010616ec0df82730c3615749b0407b80b22a647b68a4d00de1afc02a80a3154d01660378055154e007455f80590f9a015c6918ac301023baa02cc06f0d7e01ec1fc8a4d03aa002c02a8aa700b217bc2f8801d157e26ec1fb80bb0bfa17fc1188139059902ee00583f700de1afc03d83f9149a075402a8aa70ae2007455f845d23f618ac561891d1232193446c8baf1b4e3cfc3dc407b801601545538571003a2afc22e80590bde17c403786bf13762acc1218ff323f62b0c32683f700f624644aa837f24220b3203dcbaf17ca1ee479f91a680df02ec5608055154e01bc54c8f6d149a01ec051c7ad0f9a056c6ce8ab3055629da03dca991eda293402a8aa704ba007455f89bb00161cd403d8929126224cc5d78bcf18622224577822705f501ee0058055154e2a647b68a4d00b2007455f825d137601ec53b83911e2a028a03dc7350bde17c411d866f1316092c04985690c3e0d743a383fb016d01be02a8aa700b217bc2f880bb003a2afc560863104ba26ec2b8806f0f9a002c26c873515664dd41fc87090e2e0b0452687a904960f1c496888311b2377c5b48da718ce0784243807a8177007455f8ac10c620154553805904ba26ec3648a9908ba15c42f885ef00de1f34005873526ea1c2438b82c10f52092c04c83c7125a220c46c8ddf0fee2da46d384c918ce0784243804700f70b44915814a80df007455f8055154e1174318857105162b0c776840714ee1e8c3d3802d065e1c241e393f71b1e2acc49992bd1112339c526405580aa293405d92ba80ab01bc6ca8a9900f62b0402a839117de2acc69180cb1dda0202065c01d274a2afa02ac01d14ee2afc0378d95153201ec560812300b20c8c55981d50ae218c409189bb13f601544948919115620c43378e3119aa18ac62b87db025617ec010407b80de365454c812300b200f435f8a77204e2acc18883bb0016015c00e8abf158618cc19681d501021c2c41c895912be24b441a888f12421c4c71887db025634bc9178cd5004101be05f8ab3077601ba02cc059154e035c95d8a4d1b2a2a6403d86bf1582007455f8e8103aa247441a80d915661364065800a81b31afc6ca831a81973a0449287ef123a377c00e8abf1ca21cac57e87a707d21bba03dc059154e035c6ca8a99003a2afc95d8a4d00f629dc12e89bb204e2acc18883bb1d020cb4005891d125a20d44478901052e35e49da8d2f245e4ea456080cb07d227040d68ac30e164e6206bc059154e02ee00e8abf017e1f34559800b077629341ca80c10176136456040bb8f062a647678f1280f7016455380bf00f6016455393ed153215c405087cd005a002c7f9844e80f7016455393ed15320e4400e8abf17de0a645598ac10c623bb456180810e162bda02cc059149a007455f8f6d1532117403d87cd001602ec560860d27d23fcc49740bb803a2afc0b88571137618c4b6d873515664dd42e78715049623646d3905b09063c7a03dc059149a3db454c801d157e0b8c95e8ac12db62aca02cc07b14ee02840168391003a2afc4dd8059007a4b1c3e6800b012a2a642e580a2812b075422e85711d02313448d891901ae38dc5d787150551016603d8a77014200b41c88ac1012a2acc78a8a9900b2002c39a8deb1d01016603d8a77072202545598f15153201642fa825d15fe1cac2b8801d157e11745608631137607547408c4d26ea247406b8715125a377c6e982d0812b0164560807b14ee007455f85a12db63fcc4ce8a9880b32b0403d8a77014200b400e8abf012a262c02c8ab32db62a646b387cd1f72002a02ccac1012a247403d8a7707223c5402c4095803a2afc318807b14ee02840168391137624b447a88d9012a2acc78a8a9908ba2da47458da71b1e081c06480d709161c5438b8379012e0f1c1118608812b24048ff407b81b2007455f807b15323a2c5df891b1d0101ee06c801d157e01ec47888fb177e2c0441d88890fde246c4dc8095156603644e893b508361d1204ac9bb02b60ca40ea83f718ae18b416f81b480f712e400e8abf04ba26ec67e8ab302b608ec0ea83f7115e24744c5862d1d221eca01dd0251231007601d801d00df1f34005405395821cd453183f7048209f40fb87b2803b00ec00e80a10dfa01bc5598c651316377c02986c5072208b403d8f7f025101ee362822d1ffa2b0c1c88ab300762a647cf8ac101f21a52029c01d01421bf40378ab318ca26443f7802d14c64784526970527e2)) (q (ReplayFast.packedGroup 6 0x1cb464e806f12e625e42b78569000a02bc4a18e5b16e63f1403583d502ed01be31c87870e5a32744b989790ade15a44a1893b1f8a1b847088b13086e13dc0f480fa80bf007456280ab15122b1c4dd8ac300be1e1c4b9897912e225ec4be8c411cb62c0449087ef060201bc1f4840b081a0b7c5158537065a34b49908d3901fa091c04b809b11320a0455993b1043e063c44c8c350cc20704082409b8c761a340a5876b0ade024a04bc78712e202d40848963036a1a3492e406f958e007456280ab15122b0c02f878712f2396c180897b124224ec4b98c351376025c79380cf01360f4c1ea8d430e361c843918abf0c62198433182d3089a0d3444c81c1020a15fc2bd80a715662a9c329806f166a28ac2ce82af0eb60f02082c6310cc6084433082c50452052c004811f108a024c2fd851a81370cb4067801d158a1e1c4b98c3516e604140898aa701a608a455f871b0135044e00e8ac522c6486455f844d1b1d04160b98c3e819f007456280ab15121e1c4bc8e5b060224ec4dd872b0ea2066c3b5876d02a6065c039856f0ad208c4216811f06560f545b980cf1e5a05e204bcac7003a2b140558a891586017c3c389791cb60c0449d8973188230d44dd83c7255a144c04b872b033636bc41c876b0eda065c2b4831f0462047c42888c117b60cb4796821d212618c433081c108c1025e00e8ac501562a2478583e1255a2c741e38ac70f0e25ec4908973186a025c31786470ca61f2c55f80a70bea198422681052cca2a9a082d0b30451025e0558a891e160f1c58d86ff055e0ebc1d984fd0a0214ac008801d158a0cb45b992190192044c0c5405f80be2a648bf801d158a1e1c6b5832d003a2b140558a89255a144c4b98c4113760d4c04b8161154d025e1648973188225c4849809306ae18c41088096813702ac5448c91003a2b140558a89055e1e1c4b88b0113761f2c2fa813102760a34559409783a2258a02fd17f003a2b143c4897d0fde25ec49089791986396c04b805f0a4a15ac291851f1cfe189c26484c1039a12342a28605122e1ff40528047062a108c17c8eb6812f0074562878912fa1fbc4bd892112f224ec4dd82df03a610ac1758571192e05bc31681ab03062dcc3bc83310666064202fc01d158a26ec02f878912e631040a8810506ad017e00e8ac50f1225cc62089bb020a15c43c4897d0fde25ec49089791276396c04d805f012e252c48781390e3217cc14a91d71bf1068e0c58165806a2a620a9cf27043e0efc1de8165055e28aa0a8c45d0c621e142b88da316a625cc4bc8217043208446618153099205440e793d2813f181404f8912833f15c43c28f6712f6107c71c419da8122a220ccc1991f5a29da0ccc655015626b45444191857a1a4a0c7cca3157d06260e48103024d05ee8f491631585042e085834682ef0d6427b41718b1a164c064971920a905a61088d8c82c74e6419b838482b74bb416a82b282af06d40108e310c5902ae1f580aa8293007454c86cb03e6325a054c0a91b4902ae1e4801d158a01544be87ef084a0cbc4b98c4106aa05ec86584231a72342c43e89bb074637440f1819901560b9c5b781571082210c429809d013e08742b1819e82530f2419788af115a220c43e83550746374417981a5015605dc094412b8b22537c06e404f894e170a022c04f040a0112027c6b908ea013c66b84a1025609c400a4045809e11d45e1804511b61fac9b5413d8bea0a947f9404f8d72191489e85d3009e11d466b8c7102562fdc2ce953d0ae904ae23a86b90c8a31c41318a030a96554a022c64b0a8500be203802f043e0112041c47b025500be04187a1005d04ae285864d1cea167440b843f047e0042000c005000204aa09dc24907e60e1208cc97d0fde25c458083f50232109209cc765032204ce211819d085501064b88baf07ee3064611897912764df40998b050082046c3bc8339105a57bc2d4811082670904750412f87ee2e649988c22805725ec4908971175e00aa07dc16711c9003675d800c803303ecb7681c3003223f2095c35f08c504860c48645024104a60ab883f023d048651f871b051e523c13c40fb831e077207cc72b1822020207bc73d047a351a050c0f72075014e050818900a5037e0bc91a481b74e74a52401b803612ac9f040d990de047a06bc0d301b60b62065c0a3156d02ee0518a6080db1c6c03640a38bf2002c050c0070039020e61f816324d6082c0b4406f8952141a02ad075003b007455f805514c6014c3e6832100de2b0c040870b27861db453b89610fde020c12287a7078e211c0e38a4c810701bc561801d157e01545318081278629dc050802d0e160c843b689610fde0fac8f093f1149901be02987cd0f4e0154531832100a61f3400e8abf078e01bc3848721246a29dc10b9249115e256469a406f9a96014a02cc73b023d014e02a800b14c6014c00e8abf07ee4e8c561864d00b22a9c03788af1156223c5d78cab0f6a2acc2fa93391dbe0d8491e843f24a600b2037c05514c6002c00e8abf27462b0c1908059154e47842118a4d078e17540a4405980160154531801d157e26ec02c85f100de028401684010146020c8f090fd149a0f1c1c987a9187e1c8c0758f4681070c8403d8401116222ac72d8baf1f723e2460c861f016e0b0475f407b9ee2412c693406f803a2afc02a8a631376) (q (ReplayFast.packedGroup 6 0x7440ef80290cd6038c5f9946d21ea298c0338ac08053173400e8ac50f1225c4580849f1a121702010c005154e0074562878912e62efc61a8001078e2b1c1e582c70596006c064858f0eee363200dca7715120cfc15c86591a9e51b445287a514c608cc18b896903f251845608755094a1ad200acbbf186a16342c987770af60374412809d058e0b2c333400981de51b2002c01d158a2b1c0008a77000a18bc3bc86310c6603a45608ac30f0200c43c4866b151225c41f58b011fde0e1c11b939d03960c4421f8cf6800b0074562800114ee1e1c4bd8c31000a0cac19b833506722a24004837d002a353c10386eb1b19005606480ef1ae22932004ca7707ba0074562878712fa1fbc4bd8c3112e630d44dd86eb1b1a19841038d3b1a9e382406480ef04ba293410d81d5025a213c42a814b0ff611440254005803a2b140008a7713760014384870b158606640048c8115110026384878712e622644be87ef12e22c0443e8c3507d63bc46d280b5001219940e092f100271c5438b81d305fa0b041d481e9029500263c389711602369405a80fd1de20fac4be87ef12f624844b9887d0b06081c0f08015085a052c00482c10026074c62b40158cd6021c1bb90e90df100260048844802702d42be825f021e16940bc82c1023e15a40624005803a2b140008a770f0e25cc44c897d0fde25ec4908971160225e472d8c350b0626ec9768d8d0cc2081c0e0800515120fac6d28d3b02c602d40a58009109e22fc422821b0b4a4f5c28d8460800b0074562878712f630c44bc893b1cb6160c19f8d4f019203bc52681d5031235e409380b50f02160414f811f05a62b02000cac7003a2b144dd80ab1512017c560832d000200143c38aa712e2006c4b18015002605a200dc01d158a1e1c4b98c41186a0d0c4bd8921186225c458089791cb619645638ac1065a02ac544862f0c6603a456180f500261e04976801b15c2119c21f93951532072c35683b51ece08dc0a4841d2641006e561832d003a2b144dd859d243203241e383d5187e03b452681d5031206d492e862b0a920aca00ac01d158a02ac544832d0f0e25c458089791cb625cc61a89bb000a2a9c3bb801325da19840e080151586006c328864f014e00240b388451a5e06cc08d401b865a1e0400e8ac501562a2410f8ac30cb21e1c4b98c350eee19842268c410686250c4dd8005154e0d2c2ce859724320f1c1ea87a91e024ecc2e485d315662a642bf845b0201005600e8ac50f0e25cc61a8661089a25e472d832d12e22c049768c41068625ec4908c311376167490c80c9078e0f5461f80ed149a0754096818902ae06d474f862a80271c243858ac30c9a1d2c5928701075e1ea2002c78912e630d462090930686004c192800503a20b02009c78912e631048498c3506860c9400287770af60a8c3304005864a31045df88991ff600cc31a806101ae3312000cac700be2b040558abf004200140ce8abf17ee007456280ab151201544bc8e5b0002011454c820527ae20e4237913714c61cac2ce86bb01ce59e2000cabf17ee05cc38d8ac3003a2b140558a8900aa25f43f7897b124225c458089791cb625cc6208bbf065a2a9c00a8e0f0232081c00d8001063e34e483680651ece0fa4531815f1532004c35d8f8b043d006e196835501a601742b785ef0c4e18b42fa801b26420fa420e87cb0e561dc200dc9bb0052007c74f8274802b00745628aa7157e01544bd892112e22c044bc8e5b07a600042b785ef033e18b454c841b083e4c8409a877080032a9c00e8ac5157e01544b88b0112e631045df8645065a26ec0498099019e214c21680010296031c12184ad0036298c00a94dd046e3d747f5401b803a2b1412e93d700e22a62000c00301a60c742bd8591043a4f5c0004005803a2b1402f8ac1157e2b1c02a897318820cb44dd806f012e144c0578aa701f60f4c002801a81f701544b98c410c8a0cb47078355040e034c340801b0d7641b453140af88ee1ea41e39218812f02ac95c8a8880df02ac0ce8abe80cb0074562831f07a641b47b383550346298a010c05f15822afc56380ab15120d2c384806f00ca2b0c387870d033a006e1a580ab15120194561805512f624844bc88671cb625cc6208645015e025c067801b05ca057c73787c318964e742fa8a63153208dc64b908f1b7607340e987310041006e00d93e0819f02ac1028a888037006c21f801126d6053420683c724361f2a04bcac300aa25ec61889791cb625cc620832d01562a244dd872b0eaa1d5c008840d050a10b404b8aa7212602640b380c7048612b409885c301fa045c6ae8a4c815f1914057956d056902be0af8e6f24b2563a032c6450e9605ac4e2870105624f842a98ed3248201947be406f8e1202ac5448abf0c8a01bc561874b02d6271438082b1014e11149f0406f957e1c24037832d01562a244dd870f0e1a01544b989791882226472d86d7000a2a9c04b8204800b001400190931a86094a04bc645008a11bc54c867f211e1aec531406f865a007456280ab151202bc2bd8205154e1b8c04d405f803a2b144dd805f00de1e1c396870f0e161c344bc89711cb624ec5808e11065a4bd421c874128e23cb404b80b5015e34b45b983f507aa10640da87728137192436c40978296213c049821d07aa2f6a037c32d003a2b144dd878725ea) (ReplayFast.packedGroup 6 0x319455987b30e56306416f8f71000a2a244dd8123032a000c05a81b911322a9c31785c901b5002600e8ac515f200045d783f700023dc40048a4d000a1ed43d981d5003a2b141a5878912f625f449087ef085210940d882c3113e0f5c0c287670c5900260028a89067e0d2c00087ad003a2b1409183f707ba005409280091c1222945318787062e0db402d897128364ff45d783511ee2308c0208ff315821724a6c820d0b7d005600e8ac5000a00044dd8aa70f1225c44be8baf16021fbc7b88c2319561ecc60c8015003633a42f886210bde0c64097401b8036207c01080dd0302341a010c0ad2235006e41480b7238a0bdc1c540158ef615ec0ca4005800a0074562800107e21e244b9897112f625f40158baf160224843f78aef18ca00541f889bb03aa3c64214862d07960f3417681b4802b306419a803900060652002c01d158a00041f88c05003a2b1400283cd07960f1c1f887ad137617d47f985f90bfe17f4310878912e625e44b8897d186a330c5d787ef15de10a417681b1023e046c04981cf119a14942908aa702f62afc6c78ac11d4a2a64718851d0c6a126a002c3f117324cc47dc4001800a2afc0008a77003a2b144dd80151512006c1e392350a261e2419a83eb12e625c44be887d16021fbc6d283a3074a109421182bb01620bf200dc0210efe0cac3358029149a006c531822d00620c145fb809a806329340ea801d158a0fac4dd878912e225ec4be8b0112421fbc6d2842918ae109407e831102060c7c1e681b50c5617d48b34029823a00a4531822d0d4e4b32014c01d158a2a9c1f5842d13760c843c38b0512e625e44b8897d15822efc72d8cc316022f943f78ef121fa349c0be8237047a08e41e581b51d6e1cac74b939d0d6a2a645598243090647b409f4021803a2b143c68029149a05645318971160254bc01040299376075400d8a63045a0ddc8b180c915860fac02a897912e225ec4be893b160230c43f78ef11b4a04b40c48c57085208dc07f804306260a2435d86c715822a6412382bd1c21006e00e8ac507d6308200ac00114ee001455f801d07ba0cfc562878912f2219c00a8a4d02b2298c190801b040e099c1208021a6d62b0200dc3dd067e0ddc07592cc802b00745628005157e000453b83dd024a2a9c3c4897d0fde0cfc1cf89bb0246075400d8015058610a41f48c132dda353c719837280370754091801d158a1e244be87ef067e109483583e914c6304c1168bc8802b00542f885ef042500563c4897d0fde075462b897b124230c44b98bbf0c5a3a042b4856f042606042c994a1031207040d7811e800b00745628015149a1e2c4be87ef12f624844b88b0103aa000453b8005067e2a241f58ef11b4a357c212842905d2040c1e580291b6e18b429e809e800b00745628015149a1e2c4be87ef03aa000453b8005078e0f743478424800b35ac0028aa7003a2b1400a8a4d0f1625f43f7897b186225e472d8973186a07540008a771376006c1038d0d06ee032409380fd0042198422f84570062090c2bb85851b8217d474f81a909f21814560891706020292018c89919d2079405985f104120a0a010c7770cba331200dc005154e00745628015149a1e2c4b88b0112f2396c4b98c350cb22b1cb2690df1b1a02243f38ac115321ddc3bc80e90036298c360807700fa01cc347401b9b5e3afc29f815a802b0074562800114ee005400d878512e625e44be8e5b0fde0084544833f07ba00c41c78a6313760c846d78ebf208610ac09982f907d2074c18b81b50522085440c4031803a2b1432c837306e203ac1038c3f0111008600a8005154e0074562801b0f0a25f43f78971160225cc43e8c3513760cd41f58da5084a108c1d283a302c6074c05882bb16de1c4417e401b958e000453b87150e12005400e8ac50f0a25cc43e801b0c5e1de431980e91586320438090371511006e0028aa7002a0074562878512f624844be87ef0036090c01085790aee15ec3bd89711602048c00e8ac51376046438b8099105a059c0888389048e08e40f08ac114c6368c0b2402183a617c4034401b800a00745628aa70f0a25f43f7897b124225cc5df8015024600044dd8ffb1132003c19b802107e61c5c00d81d3216617c4a6f862d08ae05e40f540219ff6109493a81d300370264151882302550056000800514ee0f1c00e8ac5154e196456389bb0f1225cc61a80150be217bc3d4870900422a6401483cb058e006cb238088805300745628001078e1ea43848005154e17bc2f8878912e630d44b889bb0426024c01481150c6e083a014c86d107a0074562878912e22c044bc8e5b12e621f461a89bb0052198422b822e80531de431983eb1b4a4bb414e8036804333e486f93d70c6e0b1c1414015800a2a9c00e8ac50f1225cc5df8c35000229dc0918ac71376008400a805d0a263fec22f87770af6164c06e881f1046074445181df07ae00a454c871519f100a6553801d158a1e244b98243186a00a43358bf302fe43d41038b9f158100864bd892112e62efc1e38aa7079a06048598a890b2609b42fa833f08ba3f6454c85cd03e216ec2518010802b0014553801d158a1e244b88b0112e6000453b83c7024626ec00a845d08ae2a6401082130132024c41188cd006202a406e403195322a9c00e8ac50f1225e449d8973177e26ec2c78d9b04da)))) (q (q (ReplayFast.packedGroup 6 0x1eb47f985ff0bfa005c011802d07d6223c00580191b660f244418355004240ec091804d032a47145528c9b1056424c5da4013806e005c0058019004636cc44792d1005a40ec07e80130792220c763821104320fac1aa80210192007446c80291f720b744c88b63072a1fbc7b782df1a2e007c8e281b5038a3db44158143152e0afc09b40178016004c011802d0792220c763821107d6223c00c8db306aa0084968801d0052097401b80a3006232ec4c489910fde0b7c00b80330b0609342be86352019005e0058023005a0fac1e48cbb13221fbc21183131a2e07144418ec7111e00646d992d1046e40ec07e820706aa03240148395028e0a1c2ea86bf00a5004e009800b004600b41e483eb0052097401b80191b662ad4a1289bf077632ec0508de7149e262c4c48991021e0434480887d0fde0e8c00f81e91eda2a6c0d687352401004e011802d07d600e400b8fb90026262a00bc0370f5a00a400c80231fe6009400b81211eda5b8a009c00b0032008c6d9888f25a208dc4418039005a0f241f58029006e3ee416e899100261fbc37d40398016008c01683c907d600a412e8037003236cc3c180a3197602844c58989132221946f3888310fa1fbc11b83a3084607a41898013007a00ce65d89910fde0f2400f898b12020284086810f07d600cc2bb803880271b14011802d072a07ec143400b803200dc53a86a1004600a46d9801314f20104005833b011a379c4c5946f1eda08dc4808a73082a469c3348a7a8083006434b40138f0600ac00c803714ea1a844d38023005a0fac0148db3011a589c6f380a11eda262c4c4898d131e0434538890110fa396c490857109b247348c2862b14f6030453983b720e6004c135403d8002005e011806d002d00e612c81ac806f00e401b868900a500de01c856d0052008c01680191b6600dc01c800700160d3c306803d0282436c02089a714e2290c04a80490be217bc2fe85ff059a39dc02a4041804600b400c8db3006e00e4003800b069e183401e814121b61afc3c183c9227e099452382250002005c27786d50da200440cb8041131626244c8888310fa0c943f78355212634e46e883a301a62dba020c023005a2bbc7dc8c19080603e409480b70906345c16f82c11b4e18846e6403d94e626cc54a818714920f2445981d500922d8c4909143007704a45774039817e00a201bc0070032008c0168175017e014c00c802300160d3c2e58db301e6129c32685c10b7603f42fa801703fd00ceb838aa480630fc48264029800e00640204025802e3fc200cc001002e006402980250ba23eb40854025804a006401480bf01863eb43678edf17e235cc04340299dda1f3401280290046002c028801916c20d3c0429455131626344c78991111e396c49087ef05de1cd4018807f068100c6011802d014617f42ff9425136e292c85480548053008c0168eed0f9a002c01280190052021405d8033019500a60058023069e2e74018402580320d2400040198032009401d86bf006e4fc401440378032009401d80390d7e00da01dc72b0102193407382208073171ca6c8edf061212b4043403780520062012c019008a00943068029807200a2012c02900320d140288023005a193401283910d7e015c368878100164da43358aef046e12b4156898b111e38bc07e8be10001009600c8045007100663c1802b004600b402583f10032298419089b7082601ec07b802514960e4c7a493f1152e2a94149872b01021cec3268363023e2ad400081a1246a00dc457895921fa0f2c05c403788ba24b447a8203039e05c2012c023005a0fc420980f7064201ec3d691e1115e22b4455800118f2223c43e8baf002e0b5c81d8aef23d2306432682370e56047c357883f10de1af401b8a972426303a00cc04b004600b44db8391007a1afc3e6800b00762a940218f491496104c20881d5009217d47f885fd0bfe005c326926100ee2ad4047802518ae3c6402a811f078e15bc2f7845f0e2a4c1c3168c4d003224740668379125a06f465640258016008c01688af1156223c5d782d7196228ec11b872b0942009202ac1d518ae094478c404983aa308c4c5898f1322223c49087ef261a18ac8bb8c571e3215a41284043809600ec552803d0f9a002c9a086bf0bb6022c024864d0da200043c080430cd500ee01e87cd00161afc02593f127da093c01d85f51fe2005c32682691cea19aa01dc023005a00ec1a0404b8002011400b864d0b421e04335850b00960154368804280ab168404881448097005c285864d24be2bac0a240458002008c9f880170c9a53643c0866b0a1645e40414043804608aa020c02301a100e612b800080671cd41494031804600b419a930f2076149ca7c402f81b20a6a015c0070011008e0118029802e0002012cdf1096d001e0038000804700040f6802e803b008c012835a803700b4548401583fa000a004c00b15b500163999138800716740aa84770cfa582a000c00100aa25c45d78cb10002000c39a8ac0800700041fb801d0002002453b805512e22ebc3da85f518ca2acc60c897d0fde0b7c7b8897b12422c044bc8cc312e631044dd832d25b234b469c80b701fa024c0018a4d03aa13e475285c31532120c2b589050c59000e000801d158a002453b805512e22c04503823712fa1fbc4b98c41065a34e46968baf25b2) (ReplayFast.packedGroup 6 0x396c4c4898b1bbe0004010800b0b4218e4019803f001e18e441c83071c2201d479680de80232bbc009400b805201c495080448013000c014800500320034181806d0002008400b8f25060e002c2d08009131626244968ddf12863eec7088fc5056e232c44e92b08017005c01480190c7201b4011804b10c21f5c0288f3b23f626244c781e9063e24840054005801a000c18180110012262c4c6888f1cb60014322806d1b5e20e401b802516fe312c01f823700ae013c1c540058012263c490898d1cb6262c480800d000600a4181806d00020084011804b0aee42cc019806b000a1dac0b681b480274a8400d4011801a000c014830300da000402080170012262c4c4898d131e24b472d8921088e00dc4a186df09e61b840108f25004a3eec331806b000a1dac226845703c614e4005807300aa029c02180270bfe42ca005c0210046012c2bb869b2166226405980268013000c0068303007e1eca001c785001a25c45d78ee5000600b400694b700f9000e01692a100720004384800b073e0034004839f0f1225c45d7800312e22ebc4bc8e5b12e6250c006801112e22ebc4b98c35265e30d46208343177e3e247b892eb064a047c0dc81d72b55004600686f714fa44a46c686e125d647a47b8806b03c600ba005c3dd00ed00265568063155229cc31987871b1a25cc4bc8971043208444a18e5b175e36a48f4872f1d3e06ac024400395963b945674001800e0044000802d20a5000600980090006007c03680290056006c1f880150032002c31c8c9b2136053c2798000802b00ac00886450062004c00480670b9200b400e80150f4d00c600980090056006c1f88003003e0f24008802318ca00c44c4801d10fa00f40a780690b3a03b4b5d402b80de0042009c00700f50046003800d0022014c2e280030056007c009801b07920fc42cc80c900b617d4032405ba38e119c2e2859900ce489c030814f288e02f43ad805f19361954153807880a7000c015801f0026006c1e483f10022012c0118fb9209a262c00e88830ba6000c00f801b07921664064805c805738ac008802b0b8a1664009800300c2511c0f891688057000c3c48973002625c45d7887d184617d4350946700c20fc4b1540138022004c043807e8027014c567801312f6248461889731882004455e89cf00062a042c1802b00b6295c0ea832d020e4b7c3ed808080a7021c008805300ff1714001805b00fd014e02980110046016c1dd801c80a70044001808700b6014c2e2807f810a471a029c0110f1225c45d7805280b7016c956807680a7308c015c00300ee4ab4238813c8023000c044801100fe2a0400486f315262b3c1e4801312e625ec5b98c4112424b7c4e78a810b0600ac0298a570bea075406a80808057470c015907a80ff000c04480530bea00446d9834f00fe007c00d83c91f722d8c4c5801d11063d448e14011801a02240018053010e17d403f8033004a007c00b806d00520104045898b131e24b441a89210022023400e40118006007c83d844d00ee199c1e392ad0432144c008408d8b060754315808d025a03248e5859d0102113410c8666811b12fc7dd408b807e1ed2043c02d080d02063149177010101fe04480031c56014e043806100a6172403f4089811600b404687a70f46022457a408d8006076a045c02d001a101c045807b8f1225c45d7802d001a333403d408b804a005c014804b210102260c9818d0b3a463c0004087a39e014a042c59922d201a203fd1692c3101260178b588007001c001804907ba0d3c03f406780ce166203fc00d0f1a2ec403f406980024254030406780d2019c2cb4083805a3bb2024c00700ed00ae8c78068802b006c1e383031e323384455400380063bb4003802c800700ac001801700520fdc85784f30f5a00b43d383f7078e0f74024801a8007000c00a812501e22fdcb0587a908ee0382040c5f3013a243203fc7ad005a01f65f6807b8f461e9c170805300c22d3495940598e7a016203cc72b21d501de01687a680e7193c256844a80e3008c025869e805f0bc4017406f805a4a82036c0070e1200e2034c05329860002033d0951da2552c0304049800201240a792730f690196604805da0fe007a02dc5d31859004600486330cb200cc2e492272386165c012918f08d6014c02480e500b6017400882e500ce0064794899118f600fc3f780650849019e32894a480cb074c0e682ce809f03f402740018bd60002030c5e70001017e0ae800080bb182c000405b8c0e0002013c0270545015e186876280ab194429a40538bca0002028d4ad003200a400b8f292bda2d62026cdb30036007c7dc83c903de379c4c4899110fa1fbc01e83a305be108c05882bb03d22dba005c00b228d012e00582fe8093002c19e4045801601e2021c00b034d0106005918c807f002caed403d8016522a01dc00b291900e60059418806f002c53540338016272a016c00b0f9d00a60058ad6804b002c550402380162aea010c00b155d007e0058a7e803b002c52a401980162b4a00bc00b1599004e3c38008801b00fc005c7830056002c011802d07920fac0148037003236cc009889b115e262c1d1918b28aa31945778291149607d4395808101f20e5432689d5001a1c1a009c00b004600b41e483eb006e005c00985fd003a292c4c38b630075007601b80290026)) (q (ReplayFast.packedGroup 2 0x5c0008021000600b40068005001200fc03d80030daa00b400684070099002600f873500321cf439d8033009617fc3d7840700b202dc00d803b0fe60f2413290c30252011c2118425003a0b7c13b87670eca188401a845f004a38dc5f440058106000e0018005003201b40068303005a00a40048011131a) (q (ReplayFast.packedGroup 1 0x21f44c58883000a007c00b80010042000c36a802d080e0b7c00d832f0792374402e8d3906a60e8c06996c48013002400687b3001701ec01f400980f6) (ReplayFast.packedGroup 0 0x7000600b4829807b001600244c887ef1312))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h48 h52 h56 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3969,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),Z2399⟩,⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4062,Z995,Z995⟩,Z1745,(R Z2589 u122 122)⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,(R u71 Z1144 71),Z1884,(R Z2748 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1339 27),(R Z2086 u45 45),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3413,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3993,Z875,Z875⟩,(R u32 (R Z1608 u28 28) 32),(R u48 Z2439 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3599,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4110,Z1032,Z1032⟩,Z1775,Z2626⟩,⟨⟨(R Z526 u91 91),Z3762,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u56 (R u32 Z1181 32) 56),(R u6 Z1923 6),(R u126 Z2787 126)⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1449,Z2170,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3445,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z907 27),Z4015,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),(R Z4134 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1820 u44 44) u52 52),Z2683⟩,⟨⟨Z573,Z3801,Z573,Z573⟩,(R u121 Z1251 121),(R u7 Z1971 7),Z2819⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R (R Z2220 u105 105) u123 123),Z3247⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3508,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4038,Z954,Z954⟩,Z1715,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z446,Z3661,Z446,Z446⟩,(R u70 Z1103 70),Z1841,(R Z2722 u61 61)⟩,⟨⟨Z613,Z3832,Z613,Z613⟩,Z1298,Z2011,(R Z2857 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1517 126),(R Z2275 u112 112),Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3977,Z847,Z847⟩,(R u27 Z1553 27),Z2420⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,(R Z4081 u45 45),Z1000,Z1000⟩,Z1751,Z2594⟩,⟨⟨(R u27 Z486 27),Z3742,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1152 71),Z1892,Z2753⟩,⟨⟨(R u70 Z661 70),Z3882,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2126,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,(R Z3997 u45 45),Z882,Z882⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4116,Z1039,Z1039⟩,Z1783,Z2636⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3775,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1215 u96 96) u120 120),(R u70 Z1935 70),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),Z2188,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z163,Z3465,Z163,Z163⟩,⟨(R u27 Z916 27),Z4021,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1685 65),(R u121 Z2522 121)⟩,⟨⟨Z421,Z3642,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1825 u44 44) u52 52),Z2693⟩,⟨⟨Z577,Z3808,Z577,Z577⟩,(R Z1263 u91 91),(R u7 Z1978 7),Z2832⟩,⟨⟨(R u32 Z745 32),Z3930,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1482 32),Z2253,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3514,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4043,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1722,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,(R u7 Z1116 7),Z1847,(R Z2726 u61 61)⟩,⟨⟨Z622,Z3839,Z622,Z622⟩,Z1306,(R u56 (R u48 Z2019 48) 56),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z804 1),Z3955,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,(R (R Z2326 u110 110) u125 125),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3981,Z854,Z854⟩,(R (R Z1582 u91 91) u96 96),Z2425⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1758,Z2613⟩,⟨⟨Z496,Z3752,Z496,Z496⟩,Z1158,(R Z1903 u69 69),Z2759⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R (R Z2141 u44 44) u58 58),Z3096⟩⟩,⟨⟨⟨Z88,Z3432,Z88,Z88⟩,⟨Z892,Z4003,Z892,Z892⟩,(R u1 Z1647 1),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3617,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4122,Z1048,Z1048⟩,Z1794,(R Z2644 u123 123)⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R u56 Z2809 56)⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3489,Z189,Z189⟩,⟨Z931,Z4026,Z931,Z931⟩,Z1696,(R u121 Z2529 121)⟩,⟨⟨Z428,Z3649,Z428,Z428⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,(R Z2698 u120 120)⟩,⟨⟨Z581,Z3823,Z581,Z581⟩,Z1286,(R u71 Z1994 71),Z2846⟩,⟨⟨(R u48 Z752 48),Z3938,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1487,Z2263,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z4051,Z980,Z980⟩,Z1730,Z2573⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,(R u7 Z1124 7),Z1851,Z2732⟩,⟨⟨(R Z631 u69 69),Z3858,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1317 u122 122),(R u56 (R u48 Z2028 48) 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z814,Z3959,Z814,Z814⟩,(R u32 Z1538 32),(R u48 Z2342 48),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3405,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3987,Z863,Z863⟩,(R u32 Z1589 32),(R Z2431 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,(R Z4104 u45 45),Z1022,Z1022⟩,Z1769,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z513,Z3758,Z513,Z513⟩,(R u56 (R u32 Z1172 32) 56),(R u6 Z1915 6),(R Z2778 u62 62)⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3437,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z900 27),Z4009,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1655 1),(R u57 Z2499 57)⟩,⟨⟨Z391,Z3623,Z391,Z391⟩,⟨Z1057,Z4127,Z1057,Z1057⟩,Z1799,Z2676⟩,⟨⟨Z563,Z3787,Z563,Z563⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1962 7),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2214,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u91 91),Z4032,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1704,Z2541⟩,⟨⟨Z437,Z3654,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1835,Z2704⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3828,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1294 u58 58),(R u71 Z2002 71),(R Z2853 u120 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3943,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1512,(R Z2270 u112 112),Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3528,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4056,Z990,Z990⟩,Z1741,Z2580⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,(R u7 Z1130 7),(R (R Z1876 u5 5) u45 45),Z2739⟩,⟨⟨(R u6 Z641 6),Z3862,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z828 65),Z3965,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),(R u48 Z2388 48),Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3970,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2401⟩,⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,Z4078,Z996,Z996⟩,Z1746,(R Z2591 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3721,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1146 71),Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3875,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u27 Z1343 27) u28 28),Z2117,Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3994,Z876,Z876⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3601,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4112,Z1034,Z1034⟩,Z1777,Z2627⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,Z1190,(R u6 Z1924 6),(R u126 Z2788 126)⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),Z2181,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z141,Z3446,Z141,Z141⟩,⟨(R u27 Z909 27),Z4016,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1676 65),Z2511⟩,⟨⟨(R u65 Z408 65),Z3635,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),(R Z4135 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1821 u44 44),Z2687⟩,⟨⟨Z574,Z3803,Z574,Z574⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2821⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,(R Z1479 u125 125),(R (R Z2222 u105 105) u123 123),Z3257⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3509,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,(R Z4039 u45 45),Z957,Z957⟩,Z1716,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z450,Z3663,Z450,Z450⟩,Z1105,Z1842,Z2723⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,Z1300,(R u56 Z2014 56),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1525 126),Z2317,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3978,Z849,Z849⟩,Z1575,Z2421⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z4083,Z1001,Z1001⟩,Z1752,Z2606⟩,⟨⟨Z487,Z3745,Z487,Z487⟩,(R u71 Z1153 71),Z1895,(R u56 Z2754 56)⟩,⟨⟨(R u70 Z664 70),Z3883,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2135,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,(R Z3998 u45 45),Z884,Z884⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3614,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4117,Z1041,Z1041⟩,Z1784,Z2639⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3776,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1216,(R u70 Z1938 70),Z2806⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,(R (R Z2191 u44 44) u59 59),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨Z164,Z3479,Z164,Z164⟩,⟨Z921,Z4022,Z921,Z921⟩,(R Z1687 u105 105),(R u121 Z2523 121)⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1827,(R Z2694 u120 120)⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,Z1269,(R u71 Z1988 71),Z2843⟩,⟨⟨(R u48 Z746 48),Z3933,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1483 32),Z2257,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3515,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4045,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1724,Z2568⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,(R u7 Z1118 7),Z1848,Z2727⟩,⟨⟨Z625,Z3840,Z625,Z625⟩,Z1307,(R u48 Z2022 48),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3956,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1535 27) 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3982,Z856,Z856⟩,(R (R Z1583 u91 91) u96 96),Z2427⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3578,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1011,Z4089,Z1011,Z1011⟩,Z1760,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z501,Z3754,Z501,Z501⟩,Z1163,Z1905,Z2760⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R (R Z2143 u44 44) u58 58),Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z4004,Z894,Z894⟩,(R u1 Z1649 1),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z382 1),Z3618,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),(R Z4123 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,(R u57 Z1226 57),(R u70 Z1950 70),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2201,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3491,Z190,Z190⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1698,(R u121 Z2531 121)⟩,⟨⟨Z431,Z3651,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1831,(R Z2699 u120 120)⟩,⟨⟨Z583,Z3825,Z583,Z583⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3940,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1492 32),Z2264,Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z4052,Z985,Z985⟩,Z1731,Z2574⟩,⟨⟨Z468,Z3708,Z468,Z468⟩,(R u7 Z1126 7),Z1852,Z2733⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,(R Z1318 u122 122),(R (R Z2061 u112 112) u120 120),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2354 u45 45) u62 62),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3988,Z866,Z866⟩,(R u32 Z1590 32),(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1772,Z2621⟩,⟨⟨(R Z521 u91 91),Z3759,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1174 32),(R u6 Z1918 6),(R u126 Z2784 126)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2167 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3439,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z4010,Z902,Z902⟩,(R u1 Z1656 1),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3625,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4129,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1800,Z2677⟩,⟨⟨Z567,Z3789,Z567,Z567⟩,(R u57 Z1234 57),(R u7 Z1965 7),(R u56 Z2814 56)⟩,⟨⟨(R u71 Z727 71),(R Z3921 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3500,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z4034,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1705,Z2548⟩,⟨⟨Z440,Z3656,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1838,Z2707⟩,⟨⟨Z609,Z3829,Z609,Z609⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2003 71),(R Z2854 u120 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3944,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1513,(R Z2271 u112 112),Z3322⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3531,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z4057,Z991,Z991⟩,Z1742,Z2583⟩,⟨⟨Z473,Z3715,Z473,Z473⟩,Z1132,Z1880,Z2742⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1333 27),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R u48 Z2389 48),Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3973,Z840,Z840⟩,Z1550,(R Z2408 u45 45)⟩,⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4079,Z998,Z998⟩,Z1748,(R Z2592 u122 122)⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,(R u71 Z1148 71),Z1889,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3880,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2122,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3417,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3995,Z878,Z878⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2450 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4113,Z1035,Z1035⟩,Z1778,Z2630⟩,⟨⟨Z528,Z3764,Z528,Z528⟩,(R Z1210 u96 96),(R u6 Z1925 6),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),Z2183,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z161,Z3452,Z161,Z161⟩,⟨Z911,Z4018,Z911,Z911⟩,(R u65 Z1679 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z411 65),Z3639,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),(R Z4137 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1823 u44 44) u52 52),Z2688⟩,⟨⟨Z575,Z3805,Z575,Z575⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z2823⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,(R Z1480 u125 125),Z2251,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3510,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4041,Z963,Z963⟩,Z1718,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z451,Z3665,Z451,Z451⟩,Z1110,Z1845,(R Z2724 u61 61)⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,Z1301,(R u48 Z2016 48),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z800 1),Z3951,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u126 Z1526 126),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3979,Z850,Z850⟩,Z1576,Z2422⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4084,Z1002,Z1002⟩,Z1754,Z2607⟩,⟨⟨(R u27 Z490 27),Z3746,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1155 71),(R Z1900 u69 69),(R u56 Z2756 56)⟩,⟨⟨(R u70 Z667 70),Z3884,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z4001,Z886,Z886⟩,Z1640,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3615,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4118,Z1043,Z1043⟩,Z1786,(R Z2641 u123 123)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3778,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1941 70),(R u56 Z2807 56)⟩,⟨⟨Z709,Z3912,Z709,Z709⟩,Z1457,(R (R Z2193 u44 44) u59 59),Z3211⟩⟩,⟨⟨⟨Z187,Z3486,Z187,Z187⟩,⟨Z925,(R Z4023 u45 45),Z925,Z925⟩,Z1693,(R u121 Z2525 121)⟩,⟨⟨Z425,Z3645,Z425,Z425⟩,⟨Z1079,Z4150,Z1079,Z1079⟩,Z1828,(R Z2695 u120 120)⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,Z1274,(R u71 Z1991 71),Z2844⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3934,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1484 32),Z2258,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4047,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1725,Z2570⟩,⟨⟨Z460,Z3699,Z460,Z460⟩,(R u7 Z1120 7),Z1849,Z2729⟩,⟨⟨(R Z627 u69 69),Z3841,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1309,(R u56 Z2023 56),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z809 1),Z3957,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1536 32),(R (R Z2328 u105 105) u125 125),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3983,Z858,Z858⟩,(R Z1584 u96 96),(R Z2429 u112 112)⟩,⟨⟨Z315,Z3579,Z315,Z315⟩,⟨Z1013,Z4102,Z1013,Z1013⟩,Z1763,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,(R u32 Z1168 32),(R u6 Z1909 6),(R u56 Z2765 56)⟩,⟨⟨(R Z682 u110 110),Z3897,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1421,Z2158,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3434,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z4005,Z896,Z896⟩,(R u1 Z1650 1),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z383 1),Z3619,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1797,(R Z2646 u123 123)⟩,⟨⟨Z561,Z3784,Z561,Z561⟩,(R u57 (R u27 Z1229 27) 57),(R Z1952 u110 110),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2203,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3495,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),Z4029,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1699,(R u121 Z2532 121)⟩,⟨⟨Z433,Z3652,Z433,Z433⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1833,Z2700⟩,⟨⟨Z586,Z3826,Z586,Z586⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1999 71),Z2849⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3941,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1493 32),Z2265,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4053,Z986,Z986⟩,Z1733,Z2577⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,(R u7 Z1127 7),Z1853,Z2736⟩,⟨⟨(R u6 Z635 6),Z3860,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1319 u122 122),(R (R Z2062 u112 112) u120 120),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z824 65),(R Z3961 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1540 27) 32),Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3410,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3991,Z868,Z868⟩,(R u32 Z1595 32),(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3596,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4107,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,Z2623⟩,⟨⟨(R Z524 u91 91),Z3760,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u56 Z1176 56),(R u6 Z1920 6),Z2785⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3441,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z903 27),Z4013,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1661,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3629,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1803,Z2681⟩,⟨⟨Z568,Z3791,Z568,Z568⟩,(R u57 Z1235 57),(R u7 Z1967 7),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z729 71),(R Z3922 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R Z2218 u105 105),Z3245⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3501,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4036,Z951,Z951⟩,Z1707,Z2551⟩,⟨⟨Z442,Z3658,Z442,Z442⟩,(R u70 Z1100 70),Z1839,Z2713⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,Z1296,(R u71 Z2004 71),(R Z2855 u120 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3945,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u126 Z1514 126),(R Z2272 u112 112),Z3323⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3539,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4058,Z992,Z992⟩,Z1743,Z2586⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,(R u71 Z1139 71),Z1881,Z2745⟩,⟨⟨(R u6 Z647 6),Z3864,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1334 27),(R u57 Z2078 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z832 65),Z3967,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R u48 Z2390 48),Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3974,Z845,Z845⟩,(R u27 Z1552 27),Z2419⟩,⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3724,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1150 71),Z1890,(R Z2752 u125 125)⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2124,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3420,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3996,Z880,Z880⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z368,Z3603,Z368,Z368⟩,⟨Z1037,(R Z4114 u45 45),Z1037,Z1037⟩,Z1780,Z2632⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3773,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1213 u96 96) u120 120),Z1926,(R u126 Z2797 126)⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),Z2185,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z162,Z3460,Z162,Z162⟩,⟨(R u27 Z913 27),Z4020,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1682 65),(R u121 Z2519 121)⟩,⟨⟨(R Z417 u105 105),Z3641,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1074 6),(R Z4139 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1824 u44 44) u52 52),Z2689⟩,⟨⟨Z576,Z3806,Z576,Z576⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2824⟩,⟨⟨(R u48 Z743 48),Z3929,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1481,Z2252,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3512,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4042,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1721,(R Z2566 u58 58)⟩,⟨⟨Z454,Z3668,Z454,Z454⟩,(R u7 Z1113 7),Z1846,(R Z2725 u61 61)⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,Z1303,(R u56 Z2017 56),(R u56 Z2869 56)⟩,⟨⟨(R u1 Z802 1),Z3952,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1528 u96 96),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3980,Z852,Z852⟩,(R (R Z1581 u91 91) u96 96),Z2424⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4085,Z1003,Z1003⟩,Z1757,Z2610⟩,⟨⟨(R u27 Z493 27),Z3749,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1156 71),(R Z1901 u69 69),(R u56 Z2757 56)⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R (R Z2140 u44 44) u58 58),Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z4002,Z889,Z889⟩,(R u1 Z1644 1),Z2488⟩,⟨⟨(R u1 Z377 1),Z3616,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4120,Z1045,Z1045⟩,Z1789,(R Z2642 u123 123)⟩,⟨⟨Z555,Z3780,Z555,Z555⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z714 71),Z3915,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R (R Z2194 u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨Z188,Z3488,Z188,Z188⟩,⟨Z928,Z4025,Z928,Z928⟩,Z1695,(R u121 Z2528 121)⟩,⟨⟨Z427,Z3647,Z427,Z427⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1829,(R Z2696 u120 120)⟩,⟨⟨Z580,Z3820,Z580,Z580⟩,Z1275,(R u71 Z1993 71),Z2845⟩,⟨⟨(R u32 Z751 32),Z3937,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1486,Z2259,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4049,Z979,Z979⟩,Z1727,Z2571⟩,⟨⟨Z463,Z3706,Z463,Z463⟩,(R u7 Z1122 7),Z1850,Z2730⟩,⟨⟨(R Z628 u69 69),Z3854,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,(R u56 (R u48 Z2025 48) 56),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u1 Z811 1),Z3958,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),(R u48 Z2340 48),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3403,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3984,Z860,Z860⟩,(R (R Z1585 u91 91) u96 96),(R Z2430 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z4103,Z1019,Z1019⟩,Z1768,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,(R u56 Z1170 56),(R u6 Z1912 6),(R u56 Z2766 56)⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3436,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z4006,Z898,Z898⟩,(R u1 Z1653 1),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3620,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4126,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1798,Z2675⟩,⟨⟨Z562,Z3786,Z562,Z562⟩,(R u57 (R u27 Z1231 27) 57),Z1958,(R u56 Z2812 56)⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,Z2205,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3496,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u91 91),Z4031,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1701,Z2537⟩,⟨⟨Z434,Z3653,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1834,Z2701⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3827,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2000 71),Z2850⟩,⟨⟨(R Z787 u112 112),Z3942,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1506 u62 62),Z2269,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3525,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,(R Z4054 u45 45),Z987,Z987⟩,Z1736,Z2579⟩,⟨⟨Z471,Z3712,Z471,Z471⟩,(R u7 Z1129 7),(R (R Z1874 u5 5) u45 45),Z2738⟩,⟨⟨(R u6 Z638 6),Z3861,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z826 65),(R Z3962 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2387 48),Z3353⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z873,Z3992,Z873,Z873⟩,(R u32 Z1601 32),(R u48 Z2437 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3598,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1028 u5 5),Z4108,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1774,Z2624⟩,⟨⟨(R Z525 u91 91),Z3761,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u56 (R u32 Z1178 32) 56),(R u6 Z1921 6),Z2786⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2169 u110 110) u122 122),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z4014,Z905,Z905⟩,(R u65 Z1670 65),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3632,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),(R Z4133 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1812,Z2682⟩,⟨⟨Z569,Z3792,Z569,Z569⟩,(R u121 Z1249 121),(R u7 Z1968 7),Z2817⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R (R Z2219 u105 105) u123 123),Z3246⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4037,Z952,Z952⟩,Z1710,Z2560⟩,⟨⟨Z443,Z3660,Z443,Z443⟩,(R u70 Z1102 70),Z1840,(R Z2721 u61 61)⟩,⟨⟨Z612,Z3831,Z612,Z612⟩,Z1297,Z2005,(R Z2856 u120 120)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,(R u126 Z1516 126),(R Z2274 u112 112),Z3325⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z4060,Z993,Z993⟩,Z1744,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z477 27),Z3718,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1142 71),Z1883,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1336 27),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z834 65),Z3968,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),(R u48 Z2392 48),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
